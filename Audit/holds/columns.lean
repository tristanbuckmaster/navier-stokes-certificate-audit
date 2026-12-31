import Audit.Common.Assumptions
import Audit.Common.Library

/-!
# `holds/columns.py`: the rounding to 32 bits and its cost

Page: `columns.md`. Functions here: `exact_columns` (the step of lines 25-27) and `rounding_of_columns` (the step of line
79). `M` is the rounded arithmetic of IEEE 754; `M.rn32` rounds to 24 digits.

Outside Lean (exact tests and glue of the same functions): which cells are asked, the tests of lines 24 and 28, the choice of
the modes with `l ≥ 0`, the comparison of the bits, the tiling test of lines 65-66. The fact that the fields are 0 on the
cells that are left out is by hand.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace holds.columns

/-! ## The operations -/

/-- The conversion of a 64-bit number to 32 bits (IEEE 754): rounded to nearest with 24 digits, infinite from `2^128` on.
A number of 32 bits is held as the equal 64-bit number. -/
noncomputable def float32 (M : ArithModel) : Float64Val → Float64Val
  | .finite v _ =>
      if |M.rn32 v| < (2 : ℝ) ^ (128 : ℤ) then lit M (M.rn32 v)
      else if 0 < M.rn32 v then .posInf else .negInf
  | x => x

/-- `astype(np.complex64)`: each part by itself. -/
noncomputable def astype32 (M : ArithModel) (z : ComplexF) : ComplexF := (float32 M z.1, float32 M z.2)

/-- NumPy's modulus of a complex number (`Assumptions.md`, section 8, L7). Only what is used: a finite result comes
from finite parts, and in the normal range it is not smaller than the modulus by more than the factor `1 - 4e-4`. -/
def numpy_abs (z : ComplexF) : Prog Float64Val := Prog.any fun r => NonNegOrInf r ∧
  (r.IsFin → z.IsFin ∧ ((2 : ℝ) ^ (-1022 : ℤ) ≤ ‖z.val‖ → (1 - 4 / 10 ^ 4) * ‖z.val‖ ≤ r.val))

/-- Python's `sum` of `n` floats that are not negative (`Assumptions.md`, section 8, L10): relative error `(n + 10) u`. -/
def python_sum {n : ℕ} (x : Fin n → Float64Val) : Prog Float64Val := Prog.any fun r =>
  (∀ i, NonNegOrInf (x i)) → NonNegOrInf r ∧
    (r.IsFin → (∀ i, (x i).IsFin) ∧ (1 - ((n : ℝ) + 10) * u) * ∑ i, (x i).val ≤ r.val)

/-- `x ** .5` of a float that is not negative: at most 1 ulp. -/
def python_sqrt (x : Float64Val) : Prog Float64Val := Prog.any fun r =>
  NonNegOrInf x → NonNegOrInf r ∧ (r.IsFin → x.IsFin ∧ (1 - 2 * u) * Real.sqrt x.val ≤ r.val)

/-- `x ** 2` of a float: at most 1 ulp in the normal range. Python stops if a finite `x` has a square that is too large;
here the result may then be `+∞`, which claims nothing. -/
def python_square (x : Float64Val) : Prog Float64Val := Prog.any fun r => NonNegOrInf r ∧
  (r.IsFin → x.IsFin ∧ ((2 : ℝ) ^ (-1022 : ℤ) ≤ x.val ^ 2 → (1 - 2 * u) * x.val ^ 2 ≤ r.val))

/-- `np.pi`. -/
noncomputable def pi_double : ℝ := 884279719003555 / 2 ^ 48

/-! ## `exact_columns`, lines 25-27, for one name -/

/-- One name (b, Xb or Xc). `d k i` is the entry `i` of the array of the mode `k` (both signs of a mode are in the list),
`err2` the number that `HoldSplines.columns` gave, `r2 = box[1]`. Returns the rounded entries and the new `err2`.
The program stores only the modes with `l >= 0`; the others are their conjugates. -/
noncomputable def exact_columns (M : ArithModel) {K : ℕ} {N : Fin K → ℕ} (d : (k : Fin K) → Fin (N k) → ComplexF)
    (err2 r2 : Float64Val) : Prog (((k : Fin K) → Fin (N k) → ComplexF) × Float64Val) := do
  let m ← Prog.each fun k => Prog.each fun i => numpy_abs (d k i)
  let s ← Prog.each fun k => Assume.torch.sum M fun i => M.mul_rn (m k i) (m k i)
  let energy ← python_sum s
  let p := M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn energy (lit M 4)) (lit M pi_double)) r2) (lit M (1001 / 1000))
  let a ← python_sqrt err2
  let b ← python_sqrt p
  let t := M.add_rn (M.add_rn a (M.mul_rn (lit M ((2 : ℝ) ^ (-24 : ℤ))) b)) (lit M (1 / 10 ^ 30))
  let e ← python_square t
  pure (fun k i => astype32 M (d k i), e)

/-- `mu_K(V) = (4 pi r2 Σ |V|^2)^(1/2)`. -/
noncomputable def mu (r2 : ℝ) {ι : Type} [Fintype ι] (V : ι → ℂ) : ℝ :=
  Real.sqrt (4 * Real.pi * r2 * ∑ i, ‖V i‖ ^ 2)

/-- The statement. `C` are the exact coefficients. The hypothesis `splines_error` is conclusion 3 of
`HoldSplines.columns` (`holds/splines.md`); `Λ ≤ 10^233` is the warning of the page (no line tests it). -/
def exact_columns.Contract : Prop :=
  ∀ (M : ArithModel) (K : ℕ) (N : Fin K → ℕ) (d : (k : Fin K) → Fin (N k) → ComplexF) (err2 r2 : Float64Val)
    (C : (k : Fin K) → Fin (N k) → ℂ) (Λ : ℝ),
    (∀ k, 0 < N k) → ∑ k, N k ≤ 2 ^ 40 → NonNegOrInf err2 → r2.IsFin → 0 ≤ r2.val → r2.val ≤ 2000 →
    1 ≤ Λ → Λ ≤ 10 ^ 233 →
    (splines_error : err2.IsFin → (∀ k i, (d k i).IsFin) →
      mu r2.val (fun q : (k : Fin K) × Fin (N k) => (d q.1 q.2).val - C q.1 q.2)
        ≤ 97 / 100 * Real.sqrt err2.val + Λ / 10 ^ 266 + 1 / 10 ^ 150) →
    ∀ out, out ∈ exact_columns M d err2 r2 →
      NonNegOrInf out.2 ∧ (out.2.IsFin →
        err2.IsFin ∧ (∀ k i, (d k i).IsFin) ∧
        Real.sqrt err2.val
            + (2 : ℝ) ^ (-24 : ℤ) * mu r2.val (fun q : (k : Fin K) × Fin (N k) => (d q.1 q.2).val)
            + 99 / 100 / 10 ^ 30
          ≤ Real.sqrt out.2.val * (1 + 8 * u) ∧
        ((∀ k i, (out.1 k i).IsFin) →
          mu r2.val (fun q : (k : Fin K) × Fin (N k) => (out.1 q.1 q.2).val - C q.1 q.2) + 98 / 100 / 10 ^ 30
            ≤ Real.sqrt out.2.val * (1 + 8 * u)))

/-! ## `rounding_of_columns`, line 79, for one name -/

/-- `sum(e[name] for _, e in err2) ** .5 * (1 + 1e-9)`; `e K` is the number of the cell `K` for this name. -/
noncomputable def rounding_of_columns (M : ArithModel) {n : ℕ} (e : Fin n → Float64Val) : Prog Float64Val := do
  let T ← python_sum e
  let R ← python_sqrt T
  pure (M.mul_rn R (M.add_rn float64One (lit M (1 / 10 ^ 9))))

/-- The statement. `m K` stands for `mu_K (C' - C)` of the cell `K`; `cell` is conclusion 3 of `exact_columns`.
At most 8000 cells have columns (data check `checks/data_conditions.py:335`). -/
def rounding_of_columns.Contract : Prop :=
  ∀ (M : ArithModel) (n : ℕ) (e : Fin n → Float64Val) (m : Fin n → ℝ),
    n ≤ 8000 → (∀ K, NonNegOrInf (e K)) → (∀ K, 0 ≤ m K) →
    (cell : ∀ K, (e K).IsFin → m K + 98 / 100 / 10 ^ 30 ≤ Real.sqrt (e K).val * (1 + 8 * u)) →
    ∀ ρ, ρ ∈ rounding_of_columns M e → ρ.IsFin →
      (∀ K, (e K).IsFin) ∧
      (1 + 9 / 10 ^ 10) * Real.sqrt (∑ K, (m K + 98 / 100 / 10 ^ 30) ^ 2) ≤ ρ.val ∧
      (0 < n → (1 + 9 / 10 ^ 10) * (Real.sqrt (∑ K, m K ^ 2) + 98 / 100 / 10 ^ 30) ≤ ρ.val)

/-! ## Proofs -/

/-! ### The conversion to 32 bits -/

/-- Rounding to 24 digits: relative error `2^-24`, near 0 an absolute error `2^-150`. -/
lemma rn32_error (M : ArithModel) (x : ℝ) :
    |M.rn32 x - x| ≤ (2 : ℝ) ^ (-24 : ℤ) * |x| + 2 ^ (-150 : ℤ) := by
  have two : (2 : ℝ) ≠ 0 := two_ne_zero
  have p0 : ∀ e : ℤ, (0 : ℝ) < 2 ^ e := fun e => zpow_pos two_pos e
  have a0 : 0 ≤ (2 : ℝ) ^ (-24 : ℤ) * |x| := mul_nonneg (p0 _).le (abs_nonneg _)
  -- the nearest multiple of `2^k`
  have near : ∀ k : ℤ, |(round (x / 2 ^ k) : ℝ) * 2 ^ k - x| ≤ 2 ^ (k - 1) ∧
      |(round (x / 2 ^ k) : ℝ)| ≤ |x| / 2 ^ k + 1 / 2 := by
    intro k
    have h := abs_sub_round (x / 2 ^ k)
    rw [abs_sub_comm] at h
    have e : (round (x / 2 ^ k) : ℝ) * 2 ^ k - x = ((round (x / 2 ^ k) : ℝ) - x / 2 ^ k) * 2 ^ k := by
      rw [sub_mul, div_mul_cancel₀ _ (p0 k).ne']
    constructor
    · rw [e, abs_mul, abs_of_pos (p0 k), zpow_sub_one₀ two]
      calc _ ≤ 1 / 2 * (2 : ℝ) ^ k := mul_le_mul_of_nonneg_right h (p0 k).le
        _ = 2 ^ k * 2⁻¹ := by ring
    · have h1 := abs_sub_abs_le_abs_sub (round (x / 2 ^ k) : ℝ) (x / 2 ^ k)
      rw [abs_div, abs_of_pos (p0 k)] at h1
      linarith
  have fin : ∀ (n e : ℤ), |n| ≤ 2 ^ 24 - 1 → -149 ≤ e →
      |(n : ℝ) * 2 ^ e - x| ≤ (2 : ℝ) ^ (-24 : ℤ) * |x| + 2 ^ (-150 : ℤ) →
      |M.rn32 x - x| ≤ (2 : ℝ) ^ (-24 : ℤ) * |x| + 2 ^ (-150 : ℤ) := fun n e hn he h =>
    (M.rn32_nearest x _ ⟨n, e, hn, he, rfl⟩).trans h
  rcases lt_or_ge |x| (2 ^ (-126 : ℤ)) with small | big
  · obtain ⟨err, size⟩ := near (-149)
    refine fin (round (x / 2 ^ (-149 : ℤ))) (-149) ?_ le_rfl ?_
    · have h1 : |x| / 2 ^ (-149 : ℤ) < 2 ^ 23 := by
        rw [div_lt_iff₀ (p0 _), ← zpow_natCast, ← zpow_add₀ two]
        exact small.trans_le (zpow_le_zpow_right₀ one_le_two (by norm_num))
      have h2 : |(round (x / 2 ^ (-149 : ℤ)) : ℝ)| < 2 ^ 24 - 1 := by
        have h3 : (2 : ℝ) ^ 23 + 1 / 2 < 2 ^ 24 - 1 := by norm_num
        linarith only [size, h1, h3]
      exact le_of_lt (by exact_mod_cast h2)
    · refine err.trans (le_add_of_nonneg_of_le a0 (le_of_eq (by norm_num)))
  · have xpos : 0 < |x| := lt_of_lt_of_le (p0 _) big
    set e := Int.log 2 |x| with he
    have low : (2 : ℝ) ^ e ≤ |x| := by
      have h := Int.zpow_log_le_self (b := 2) (R := ℝ) one_lt_two xpos
      simpa [he] using h
    have high : |x| < 2 ^ (e + 1) := by
      have h := Int.lt_zpow_succ_log_self (b := 2) (R := ℝ) one_lt_two |x|
      simpa [he] using h
    have e126 : -126 ≤ e := by
      have h := big.trans_lt high
      rw [zpow_lt_zpow_iff_right₀ one_lt_two] at h
      omega
    obtain ⟨err, size⟩ := near (e - 23)
    have err' : |(round (x / 2 ^ (e - 23)) : ℝ) * 2 ^ (e - 23) - x|
        ≤ (2 : ℝ) ^ (-24 : ℤ) * |x| + 2 ^ (-150 : ℤ) := by
      refine err.trans (le_add_of_le_of_nonneg ?_ (p0 _).le)
      rw [show e - 23 - 1 = -24 + e by ring, zpow_add₀ two]
      exact mul_le_mul_of_nonneg_left low (p0 _).le
    have h1 : |x| / 2 ^ (e - 23) < 2 ^ 24 := by
      rw [div_lt_iff₀ (p0 _), ← zpow_natCast, ← zpow_add₀ two]
      exact high.trans_le (le_of_eq (by congr 1; push_cast; ring))
    have h2 : |(round (x / 2 ^ (e - 23)) : ℝ)| < 2 ^ 24 + 1 :=
      lt_of_le_of_lt size (by linarith)
    have h3 : |round (x / 2 ^ (e - 23))| < 2 ^ 24 + 1 := by exact_mod_cast h2
    set n := round (x / 2 ^ (e - 23)) with hn
    by_cases c : |n| ≤ 2 ^ 24 - 1
    · exact fin n (e - 23) c (by omega) err'
    · have c' : |n| = 2 ^ 24 := by omega
      have half : ∃ m : ℤ, |m| ≤ 2 ^ 24 - 1 ∧ n = 2 * m := by
        rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 2 ^ 24)).1 c' with h | h
        · exact ⟨2 ^ 23, by norm_num, by rw [h]; norm_num⟩
        · exact ⟨-2 ^ 23, by norm_num, by rw [h]; norm_num⟩
      obtain ⟨m, hm, nm⟩ := half
      refine fin m (e - 22) hm (by omega) (le_trans (le_of_eq ?_) err')
      congr 2
      rw [nm, show e - 22 = (e - 23) + 1 by ring, zpow_add_one₀ two]
      push_cast; ring

/-- A finite converted number: the word was finite and the error is that of 24 digits. -/
lemma float32_error (M : ArithModel) (y : Float64Val) (h : (float32 M y).IsFin) :
    |(float32 M y).val - y.val| ≤ (2 : ℝ) ^ (-24 : ℤ) * |y.val| + 2 ^ (-150 : ℤ) := by
  rcases y with ⟨v, hv⟩ | _ | _ | _
  · unfold float32 at h ⊢
    by_cases c : |M.rn32 v| < (2 : ℝ) ^ (128 : ℤ)
    swap
    · simp only [if_neg c] at h
      split_ifs at h <;> exact h.elim
    simp only [if_pos c] at h ⊢
    have d : IsFloat64Unbounded (M.rn32 v) := by
      obtain ⟨n, e, hn, he, hx⟩ := M.rn32_mem v
      exact ⟨n, e, le_trans hn (by norm_num), le_trans (by norm_num) he, hx⟩
    have e : (lit M (M.rn32 v)).val = M.rn (M.rn32 v) := roundRNVal_val M h
    rw [e, rn_of_unbounded M d]
    exact rn32_error M v
  all_goals exact absurd h (by simp [float32, Float64Val.IsFin])

/-- One complex entry. -/
lemma astype32_error (M : ArithModel) (z : ComplexF) (h : (astype32 M z).IsFin) :
    ‖(astype32 M z).val - z.val‖ ≤ (2 : ℝ) ^ (-24 : ℤ) * ‖z.val‖ + 2 ^ (-149 : ℤ) := by
  have h1 := float32_error M z.1 h.1
  have h2 := float32_error M z.2 h.2
  set α := (2 : ℝ) ^ (-24 : ℤ) with hα
  set β := (2 : ℝ) ^ (-150 : ℤ) with hβ
  have β2 : (2 : ℝ) ^ (-149 : ℤ) = 2 * β := by
    rw [hβ, show (-149 : ℤ) = -150 + 1 by norm_num, zpow_add_one₀ two_ne_zero, mul_comm]
  have α0 : 0 ≤ α := by positivity
  have β0 : 0 ≤ β := by positivity
  have N0 := norm_nonneg z.val
  have re : |z.val.re| ≤ ‖z.val‖ := Complex.abs_re_le_norm _
  have im : |z.val.im| ≤ ‖z.val‖ := Complex.abs_im_le_norm _
  have nz : ‖z.val‖ ^ 2 = |z.val.re| ^ 2 + |z.val.im| ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq_abs, sq_abs]; ring
  have nd : ‖(astype32 M z).val - z.val‖ ^ 2 =
      |(float32 M z.1).val - z.1.val| ^ 2 + |(float32 M z.2).val - z.2.val| ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq_abs, sq_abs]
    simp only [astype32, ComplexF.val, Complex.sub_re, Complex.sub_im]
    ring
  have e1 : z.val.re = z.1.val := rfl
  have e2 : z.val.im = z.2.val := rfl
  rw [e1] at re nz
  rw [e2] at im nz
  rw [β2]
  refine le_of_pow_le_pow_left₀ two_ne_zero (add_nonneg (mul_nonneg α0 N0) (by positivity)) ?_
  rw [nd]
  have s1 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  have s2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
  refine (add_le_add s1 s2).trans ?_
  have key : α ^ 2 * (|z.1.val| ^ 2 + |z.2.val| ^ 2) = α ^ 2 * ‖z.val‖ ^ 2 := by rw [nz]
  have m1 := mul_le_mul_of_nonneg_left (add_le_add re im) (mul_nonneg (mul_nonneg zero_le_two α0) β0)
  nlinarith [key, m1, sq_nonneg β]

/-! ### Euclidean length -/

noncomputable def l2 {ι : Type} [Fintype ι] (f : ι → ℝ) : ℝ := Real.sqrt (∑ i, f i ^ 2)

lemma l2_nonneg {ι : Type} [Fintype ι] (f : ι → ℝ) : 0 ≤ l2 f := Real.sqrt_nonneg _

lemma l2_add_le {ι : Type} [Fintype ι] (f g : ι → ℝ) : l2 (fun i => f i + g i) ≤ l2 f + l2 g := by
  have e : ∀ f : ι → ℝ, l2 f = ‖(WithLp.toLp 2 f : EuclideanSpace ℝ ι)‖ := by
    intro f
    rw [EuclideanSpace.norm_eq]
    simp [l2, sq_abs]
  rw [e, e, e]
  exact norm_add_le (WithLp.toLp 2 f : EuclideanSpace ℝ ι) (WithLp.toLp 2 g)

lemma l2_mono {ι : Type} [Fintype ι] {f g : ι → ℝ} (h0 : ∀ i, 0 ≤ f i) (h : ∀ i, f i ≤ g i) : l2 f ≤ l2 g :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (h0 i) (h i) 2)

/-- `‖V i‖ ≤ α ‖W i‖ + β` for every entry. -/
lemma l2_le_affine {ι : Type} [Fintype ι] {f g : ι → ℝ} {α β : ℝ} (α0 : 0 ≤ α) (β0 : 0 ≤ β)
    (f0 : ∀ i, 0 ≤ f i) (h : ∀ i, f i ≤ α * g i + β) :
    l2 f ≤ α * l2 g + Real.sqrt (Fintype.card ι) * β := by
  refine (l2_mono f0 h).trans ((l2_add_le _ _).trans (le_of_eq ?_))
  congr 1
  · unfold l2
    simp only [mul_pow]
    rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq α0]
  · unfold l2
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq β0]

lemma mu_eq {ι : Type} [Fintype ι] {r2 : ℝ} (r0 : 0 ≤ r2) (V : ι → ℂ) :
    mu r2 V = Real.sqrt (4 * Real.pi * r2) * l2 (fun i => ‖V i‖) := by
  unfold mu l2
  rw [Real.sqrt_mul (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) r0)]

/-! ### Rounded steps -/

lemma nonNegOrInf_lit (M : ArithModel) {x : ℝ} (x0 : 0 ≤ x) : NonNegOrInf (lit M x) := by
  unfold lit roundRNVal
  split_ifs with h1 h2
  · exact nonNegOrInf_of_fin trivial (rn_nonneg M x0)
  · exact ⟨by simp, fun h => h.elim⟩
  · have : x = 0 := le_antisymm (not_lt.1 h2) x0
    rw [this, rn_zero, abs_zero] at h1
    exact absurd omegaMax_nonneg h1

/-- A literal in the normal range. -/
lemma lit_ge (M : ArithModel) {x : ℝ} (small : x ≤ 2 ^ (600 : ℤ)) (normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ x) :
    (lit M x).IsFin ∧ (1 - u) * x ≤ (lit M x).val ∧ (lit M x).val ≤ (1 + u) * x := by
  have x0 : 0 ≤ x := le_trans (by positivity) normal
  have h : |x| ≤ omegaMax := by
    rw [abs_of_nonneg x0]
    exact le_omegaMax_of_le_two_zpow (small.trans (zpow_le_zpow_right₀ one_le_two (by norm_num)))
  obtain ⟨f, v⟩ := lit_val M h
  exact ⟨f, v ▸ rn_ge_of_normal M normal, v ▸ rn_le_of_normal M normal⟩

lemma mul_lower (M : ArithModel) {a b : Float64Val} (f : (M.mul_rn a b).IsFin) {x y : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y)
    (hx : x ≤ a.val) (hy : y ≤ b.val) : (1 - u) * (x * y) - etaMin / 2 ≤ (M.mul_rn a b).val := by
  have prod : x * y ≤ a.val * b.val := mul_le_mul hx hy y0 (x0.trans hx)
  rw [mul_rn_val M f]
  exact le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_left prod one_sub_u_nonneg) _)
    (rn_ge M ((mul_nonneg x0 y0).trans prod))

/-! ### `exact_columns` -/

lemma numpy_abs_exists (M : ArithModel) (z : ComplexF) : ∃ r, r ∈ numpy_abs z := by
  classical
  by_cases hz : z.IsFin
  · refine ⟨lit M ‖z.val‖, nonNegOrInf_lit M (norm_nonneg _), fun f => ⟨hz, fun normal => ?_⟩⟩
    have e : (lit M ‖z.val‖).val = M.rn ‖z.val‖ := roundRNVal_val M f
    rw [e]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (rn_ge_of_normal M normal)
    rw [u_eq]; norm_num
  · exact ⟨.posInf, ⟨by simp, fun h => h.elim⟩, fun h => h.elim⟩

lemma python_sum_exists (M : ArithModel) {n : ℕ} (x : Fin n → Float64Val) : ∃ r, r ∈ python_sum x := by
  obtain ⟨r, hr⟩ := Assume.torch.exists_sum M x
  refine ⟨r, fun nn => ?_⟩
  obtain ⟨a, b⟩ := Assume.torch.sum_lower M hr nn
  refine ⟨a, fun f => ?_⟩
  obtain ⟨c, d⟩ := b f
  refine ⟨c, le_trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun i _ => (nn i).2 (c i))) d⟩
  have h1 : 1 + ((n - 1 : ℕ) : ℝ) * (-u) ≤ (1 + -u) ^ (n - 1) :=
    one_add_mul_le_pow (by have := u_lt_one; linarith) _
  have h2 : ((n - 1 : ℕ) : ℝ) * u ≤ ((n : ℝ) + 10) * u := by
    refine mul_le_mul_of_nonneg_right ?_ u_nonneg
    have : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
    linarith
  rw [sub_eq_add_neg 1 u]
  linarith

lemma python_sqrt_exists (M : ArithModel) (x : Float64Val) : ∃ r, r ∈ python_sqrt x := by
  rcases x with ⟨v, hv⟩ | _ | _ | _
  · refine ⟨lit M (Real.sqrt v), fun _ => ⟨nonNegOrInf_lit M (Real.sqrt_nonneg _), fun f => ⟨trivial, ?_⟩⟩⟩
    have e : (lit M (Real.sqrt v)).val = M.rn (Real.sqrt v) := roundRNVal_val M f
    rw [e]
    change (1 - 2 * u) * Real.sqrt v ≤ _
    have le : (1 - 2 * u) * Real.sqrt v ≤ (1 - u) * Real.sqrt v :=
      mul_le_mul_of_nonneg_right (by linarith [u_nonneg]) (Real.sqrt_nonneg _)
    by_cases h : 0 < v
    · refine le.trans (rn_ge_of_normal M (Real.le_sqrt_of_sq_le ?_))
      have h1 : etaMin ≤ v := by
        obtain ⟨n, hn⟩ := exists_int_mul_etaMin hv.1
        have n0 : (0 : ℝ) < n := pos_of_mul_pos_left (hn ▸ h) etaMin_nonneg
        have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (show (0 : ℤ) < n by exact_mod_cast n0)
        rw [hn]
        exact le_mul_of_one_le_left etaMin_nonneg n1
      refine le_trans ?_ h1
      rw [etaMin_eq, ← zpow_natCast, ← zpow_mul]
      exact zpow_le_zpow_right₀ one_le_two (by norm_num)
    · have z : Real.sqrt v = 0 := Real.sqrt_eq_zero'.2 (not_lt.1 h)
      rw [z, mul_zero, rn_zero]
  · exact ⟨.posInf, fun _ => ⟨⟨by simp, fun h => h.elim⟩, fun h => h.elim⟩⟩
  · exact ⟨.posInf, fun h => absurd h (by simp [NonNegOrInf])⟩
  · exact ⟨.posInf, fun _ => ⟨⟨by simp, fun h => h.elim⟩, fun h => h.elim⟩⟩

lemma python_square_exists (M : ArithModel) (x : Float64Val) : ∃ r, r ∈ python_square x := by
  classical
  by_cases hx : x.IsFin
  · refine ⟨lit M (x.val ^ 2), nonNegOrInf_lit M (sq_nonneg _), fun f => ⟨hx, fun normal => ?_⟩⟩
    have e : (lit M (x.val ^ 2)).val = M.rn (x.val ^ 2) := roundRNVal_val M f
    rw [e]
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith [u_nonneg]) (sq_nonneg _)) (rn_ge_of_normal M normal)
  · exact ⟨.posInf, ⟨by simp, fun h => h.elim⟩, fun h => h.elim⟩

/-- A result exists, for every input. -/
theorem exact_columns.exists_result (M : ArithModel) {K : ℕ} {N : Fin K → ℕ} (d : (k : Fin K) → Fin (N k) → ComplexF)
    (err2 r2 : Float64Val) : ∃ out, out ∈ exact_columns M d err2 r2 := by
  unfold exact_columns
  refine Prog.exists_bind (Prog.exists_each fun k => Prog.exists_each fun i => numpy_abs_exists M _) fun m _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun k => Assume.torch.exists_sum M _) fun s _ => ?_
  refine Prog.exists_bind (python_sum_exists M s) fun energy _ => ?_
  refine Prog.exists_bind (python_sqrt_exists M _) fun a _ => ?_
  refine Prog.exists_bind (python_sqrt_exists M _) fun b _ => ?_
  exact Prog.exists_bind (python_square_exists M _) fun e _ => Prog.exists_pure _

/-- The numbers of the modes add up to at least one mode and the rest. -/
private lemma one_part {K : ℕ} {N : Fin K → ℕ} (pos : ∀ k, 0 < N k) (k : Fin K) : N k + K ≤ (∑ j, N j) + 1 := by
  have h : ∑ j, (1 + if j = k then N k - 1 else 0) ≤ ∑ j, N j := by
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with c
    · subst c; have := pos j; omega
    · have := pos j; omega
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ k] at h
  simp at h
  have := pos k
  omega

theorem exact_columns.contract : exact_columns.Contract := by
  intro M K N d err2 r2 C Λ pos total err2nn r2f r0 r2000 Λ1 Λtop splines_error out result
  unfold exact_columns at result
  obtain ⟨m, hm, result⟩ := Prog.mem_bind.1 result
  obtain ⟨s, hs, result⟩ := Prog.mem_bind.1 result
  obtain ⟨energy, henergy, result⟩ := Prog.mem_bind.1 result
  dsimp only at result
  obtain ⟨a, ha, result⟩ := Prog.mem_bind.1 result
  obtain ⟨b, hb, result⟩ := Prog.mem_bind.1 result
  obtain ⟨e, he, result⟩ := Prog.mem_bind.1 result
  rw [Prog.mem_pure] at result
  subst result
  dsimp only
  have u0 := u_nonneg
  have um := one_sub_u_nonneg
  have eta0 := etaMin_nonneg
  have mm : ∀ k i, m k i ∈ numpy_abs (d k i) := fun k i => Prog.mem_each.1 (Prog.mem_each.1 hm k) i
  have mnn : ∀ k i, NonNegOrInf (m k i) := fun k i => (Prog.mem_any.1 (mm k i)).1
  have sqnn : ∀ k i, NonNegOrInf (M.mul_rn (m k i) (m k i)) := fun k i =>
    nonNegOrInf_mul_rn M (mnn k i) (mnn k i)
  have ss := fun k => Assume.torch.sum_lower M (Prog.mem_each.1 hs k) (sqnn k)
  have ssnn : ∀ k, NonNegOrInf (s k) := fun k => (ss k).1
  obtain ⟨enn, esum⟩ := Prog.mem_any.1 henergy ssnn
  have l4 : NonNegOrInf (lit M 4) := nonNegOrInf_lit M (by norm_num)
  have lpi : NonNegOrInf (lit M pi_double) := nonNegOrInf_lit M (by unfold pi_double; positivity)
  have lc : NonNegOrInf (lit M (1001 / 1000)) := nonNegOrInf_lit M (by norm_num)
  have rnn : NonNegOrInf r2 := nonNegOrInf_of_fin r2f r0
  set m1 := M.mul_rn energy (lit M 4) with hm1
  set m2 := M.mul_rn m1 (lit M pi_double) with hm2
  set m3 := M.mul_rn m2 r2 with hm3
  set p := M.mul_rn m3 (lit M (1001 / 1000)) with hp
  have n1 : NonNegOrInf m1 := nonNegOrInf_mul_rn M enn l4
  have n2 : NonNegOrInf m2 := nonNegOrInf_mul_rn M n1 lpi
  have n3 : NonNegOrInf m3 := nonNegOrInf_mul_rn M n2 rnn
  have pnn : NonNegOrInf p := nonNegOrInf_mul_rn M n3 lc
  obtain ⟨enn2, eprop⟩ := Prog.mem_any.1 he
  refine ⟨enn2, fun efin => ?_⟩
  obtain ⟨tfin, esq⟩ := eprop efin
  set c24 := lit M ((2 : ℝ) ^ (-24 : ℤ)) with hc24
  set c30 := lit M (1 / 10 ^ 30) with hc30
  set t1 := M.mul_rn c24 b with ht1
  set s1 := M.add_rn a t1 with hs1
  set t := M.add_rn s1 c30 with ht
  have T1 := add_rn_isFin_args M tfin
  have T2 := add_rn_isFin_args M T1.1
  have T3 := mul_rn_isFin_args M T2.2
  obtain ⟨ann, aprop⟩ := Prog.mem_any.1 ha err2nn
  obtain ⟨errfin, age⟩ := aprop T2.1
  obtain ⟨bnn, bprop⟩ := Prog.mem_any.1 hb pnn
  obtain ⟨pfin, bge⟩ := bprop T3.2
  have P1 := mul_rn_isFin_args M pfin
  have P2 := mul_rn_isFin_args M P1.1
  have P3 := mul_rn_isFin_args M P2.1
  have P4 := mul_rn_isFin_args M P3.1
  obtain ⟨sfin, ege⟩ := esum P4.1
  have sq := fun k => (ss k).2 (sfin k)
  have mfin : ∀ k i, (m k i).IsFin := fun k i => (mul_rn_isFin_args M ((sq k).1 i)).1
  have md := fun k i => (Prog.mem_any.1 (mm k i)).2 (mfin k i)
  have dfin : ∀ k i, (d k i).IsFin := fun k i => (md k i).1
  refine ⟨errfin, dfin, ?_⟩
  -- the energy
  set S : ℝ := ∑ k, ∑ i, ‖(d k i).val‖ ^ 2 with hS
  have S0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  set Nt := ∑ k, N k with hNt
  have KN : K ≤ Nt := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun k (_ : k ∈ Finset.univ) => Nat.one_le_iff_ne_zero.2 (pos k).ne'
    simpa [← hNt] using h
  have sqge : ∀ k i, (1 - 8 / 10 ^ 4) * ‖(d k i).val‖ ^ 2 - etaMin ≤ (M.mul_rn (m k i) (m k i)).val := by
    intro k i
    have m0 : 0 ≤ (m k i).val := (mnn k i).2 (mfin k i)
    have v0 : 0 ≤ (M.mul_rn (m k i) (m k i)).val := (sqnn k i).2 ((sq k).1 i)
    rcases le_or_gt ((2 : ℝ) ^ (-1022 : ℤ)) ‖(d k i).val‖ with big | small
    · have h := (md k i).2 big
      have y0 : 0 ≤ (1 - 4 / 10 ^ 4) * ‖(d k i).val‖ := mul_nonneg (by norm_num) (norm_nonneg _)
      have h' := mul_lower M ((sq k).1 i) y0 y0 h h
      have c : (1 - 8 / 10 ^ 4 : ℝ) ≤ (1 - u) * ((1 - 4 / 10 ^ 4) * (1 - 4 / 10 ^ 4)) := by rw [u_eq]; norm_num
      have c' := mul_le_mul_of_nonneg_right c (sq_nonneg ‖(d k i).val‖)
      linarith only [h', c', eta0]
    · have h1 : ‖(d k i).val‖ ^ 2 ≤ etaMin := by
        refine (pow_le_pow_left₀ (norm_nonneg _) small.le 2).trans ?_
        rw [etaMin_eq, ← zpow_natCast, ← zpow_mul]
        exact zpow_le_zpow_right₀ one_le_two (by norm_num)
      have h2 : (1 - 8 / 10 ^ 4) * ‖(d k i).val‖ ^ 2 ≤ ‖(d k i).val‖ ^ 2 :=
        mul_le_of_le_one_left (sq_nonneg _) (by norm_num)
      linarith only [h1, h2, v0]
  have bern : ∀ n : ℕ, 1 - (n : ℝ) * u ≤ (1 - u) ^ n := by
    intro n
    have h : 1 + (n : ℝ) * (-u) ≤ (1 + -u) ^ n := one_add_mul_le_pow (by have := u_lt_one; linarith) n
    rw [sub_eq_add_neg 1 u]; linarith only [h]
  have NtR : (Nt : ℝ) ≤ 2 ^ 40 := by exact_mod_cast total
  have KR : (K : ℝ) ≤ Nt := by exact_mod_cast KN
  have tiny : (2 ^ 40 + 10) * u ≤ 123 / 10 ^ 6 := by rw [u_eq]; norm_num
  set A : ℝ := 1 - ((Nt : ℝ) - K) * u with hA
  have NKu : ((Nt : ℝ) - K) * u ≤ (2 ^ 40 + 10) * u :=
    mul_le_mul_of_nonneg_right (by linarith only [NtR, (Nat.cast_nonneg K : (0 : ℝ) ≤ K)]) u0
  have A0 : 0 ≤ A := by rw [hA]; linarith only [NKu, tiny]
  set Q : Fin K → ℝ := fun k => ∑ i, (M.mul_rn (m k i) (m k i)).val with hQ
  have Q0 : ∀ k, 0 ≤ Q k := fun k => Finset.sum_nonneg fun i _ => (sqnn k i).2 ((sq k).1 i)
  have sQ : ∀ k, A * Q k ≤ (s k).val := by
    intro k
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Q0 k)) (sq k).2
    refine le_trans ?_ (bern (N k - 1))
    have h := one_part pos k
    have h' : ((N k - 1 : ℕ) : ℝ) ≤ (Nt : ℝ) - K := by
      have : N k - 1 + K ≤ Nt := by have := pos k; omega
      have c : ((N k - 1 : ℕ) : ℝ) + (K : ℝ) ≤ Nt := by exact_mod_cast this
      linarith only [c]
    have := mul_le_mul_of_nonneg_right h' u0
    rw [hA]; linarith only [this]
  have Ebig : (1 - 923 / 10 ^ 6) * S - 2 ^ 40 * etaMin ≤ energy.val := by
    set B : ℝ := 1 - ((K : ℝ) + 10) * u with hB
    have B0 : 0 ≤ B := by
      have h := mul_le_mul_of_nonneg_right (show (K : ℝ) + 10 ≤ 2 ^ 40 + 10 by linarith only [KR, NtR]) u0
      rw [hB]; linarith only [h, tiny]
    have h1 : A * ∑ k, Q k ≤ ∑ k, (s k).val := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ => sQ k
    have h2 : B * (A * ∑ k, Q k) ≤ energy.val := (mul_le_mul_of_nonneg_left h1 B0).trans ege
    have h3 : (1 - 8 / 10 ^ 4) * S - (Nt : ℝ) * etaMin ≤ ∑ k, Q k := by
      have h4 : ∀ k, (1 - 8 / 10 ^ 4) * (∑ i, ‖(d k i).val‖ ^ 2) - (N k : ℝ) * etaMin ≤ Q k := by
        intro k
        have h5 := Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) => sqge k i
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul] at h5
        exact h5
      have h6 := Finset.sum_le_sum (s := Finset.univ) fun k (_ : k ∈ Finset.univ) => h4 k
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at h6
      have c : (∑ k, (N k : ℝ)) = (Nt : ℝ) := by rw [hNt, Nat.cast_sum]
      rwa [c, ← hS] at h6
    have AB : 1 - 123 / 10 ^ 6 ≤ B * A := by
      have p : 0 ≤ (((K : ℝ) + 10) * u) * (((Nt : ℝ) - K) * u) :=
        mul_nonneg (mul_nonneg (by positivity) u0) (mul_nonneg (by linarith only [KR]) u0)
      have q : ((Nt : ℝ) + 10) * u ≤ (2 ^ 40 + 10) * u := mul_le_mul_of_nonneg_right (by linarith only [NtR]) u0
      have e : B * A = 1 - ((Nt : ℝ) + 10) * u + (((K : ℝ) + 10) * u) * (((Nt : ℝ) - K) * u) := by
        rw [hA, hB]; ring
      rw [e]; linarith only [p, q, tiny]
    have AB1 : B * A ≤ 1 := by
      have a1 : A ≤ 1 := by
        have := mul_nonneg (show (0 : ℝ) ≤ (Nt : ℝ) - K by linarith only [KR]) u0
        rw [hA]; linarith only [this]
      have b1 : B ≤ 1 := by
        have := mul_nonneg (show (0 : ℝ) ≤ (K : ℝ) + 10 by positivity) u0
        rw [hB]; linarith only [this]
      exact mul_le_one₀ b1 A0 a1
    have h7 : B * A * ((1 - 8 / 10 ^ 4) * S - (Nt : ℝ) * etaMin) ≤ energy.val := by
      refine le_trans ?_ h2
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 A0) B0
    have h8 : B * A * ((Nt : ℝ) * etaMin) ≤ 2 ^ 40 * etaMin :=
      (mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg _) eta0) AB1).trans
        (mul_le_mul_of_nonneg_right NtR eta0)
    have h9 : (1 - 123 / 10 ^ 6) * ((1 - 8 / 10 ^ 4) * S) ≤ B * A * ((1 - 8 / 10 ^ 4) * S) :=
      mul_le_mul_of_nonneg_right AB (mul_nonneg (by norm_num) S0)
    have h10 : (1 - 923 / 10 ^ 6) * S ≤ (1 - 123 / 10 ^ 6) * ((1 - 8 / 10 ^ 4) * S) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by norm_num) S0
    rw [mul_sub] at h7
    linarith only [h7, h8, h9, h10]
  -- the product under the root
  have pi1 : (1 - u) * Real.pi ≤ pi_double := by
    have h := Real.pi_lt_d20
    have h1 : Real.pi - pi_double ≤ u * 3 := by
      unfold pi_double; rw [u_eq]; norm_num at h ⊢; linarith only [h]
    have h2 := mul_le_mul_of_nonneg_left Real.pi_gt_three.le u0
    linarith only [h1, h2]
  have pif : IsFloat64 pi_double := by
    have e : pi_double = ((884279719003555 : ℤ) : ℝ) * 2 ^ (-48 : ℤ) := by
      unfold pi_double; rw [zpow_neg, div_eq_mul_inv]; norm_num
    rw [e]; exact isFloat64_dyadic (by norm_num) (by norm_num) (by norm_num)
  have pid4 : pi_double ≤ 4 := by unfold pi_double; norm_num
  have pid0 : 0 ≤ pi_double := by unfold pi_double; positivity
  have v4 : (lit M 4).val = 4 := by
    have h4 : IsFloat64 4 := by
      have e : (4 : ℝ) = ((4 : ℤ) : ℝ) := by norm_num
      rw [e]; exact isFloat64_int (by norm_num)
    have h : |(4 : ℝ)| ≤ omegaMax := h4.2
    rw [(lit_val M h).2, rn_of_isFloat64 M h4]
  have vpi : (lit M pi_double).val = pi_double := by
    rw [(lit_val M pif.2).2, rn_of_isFloat64 M pif]
  obtain ⟨-, cge, cle⟩ := lit_ge M (x := 1001 / 1000)
    (le_trans (show (1001 : ℝ) / 1000 ≤ 2 ^ (1 : ℤ) by norm_num)
      (zpow_le_zpow_right₀ one_le_two (show (1 : ℤ) ≤ 600 by norm_num)))
    (le_trans (zpow_le_zpow_right₀ one_le_two (show (-1022 : ℤ) ≤ -100 by norm_num)) (by rw [zpow_neg]; norm_num))
  set lcv := (lit M (1001 / 1000)).val with hlcv
  have lc0 : 0 ≤ lcv := le_trans (mul_nonneg um (by norm_num)) cge
  have lc2 : lcv ≤ 2 := cle.trans (by rw [u_eq]; norm_num)
  have pge : 4 * Real.pi * r2.val * S - 2 ^ 56 * etaMin ≤ p.val := by
    set r := r2.val with hr
    have E0 : 0 ≤ energy.val := enn.2 P4.1
    have g1 : (1 - u) * (energy.val * 4) - etaMin / 2 ≤ m1.val :=
      mul_lower M P3.1 E0 (by norm_num) le_rfl v4.ge
    have g2 : (1 - u) * (m1.val * pi_double) - etaMin / 2 ≤ m2.val :=
      mul_lower M P2.1 (n1.2 P3.1) pid0 le_rfl vpi.ge
    have g3 : (1 - u) * (m2.val * r) - etaMin / 2 ≤ m3.val :=
      mul_lower M P1.1 (n2.2 P2.1) r0 le_rfl le_rfl
    have g4 : (1 - u) * (m3.val * lcv) - etaMin / 2 ≤ p.val :=
      mul_lower M pfin (n3.2 P1.1) lc0 le_rfl le_rfl
    have um1 : 1 - u ≤ 1 := one_sub_u_le_one
    have c1 : 0 ≤ (1 - u) * pi_double ∧ (1 - u) * pi_double ≤ 4 :=
      ⟨mul_nonneg um pid0, (mul_le_of_le_one_left pid0 um1).trans pid4⟩
    have c2 : 0 ≤ (1 - u) * r ∧ (1 - u) * r ≤ 2000 :=
      ⟨mul_nonneg um r0, (mul_le_of_le_one_left r0 um1).trans r2000⟩
    have c3 : 0 ≤ (1 - u) * lcv ∧ (1 - u) * lcv ≤ 2 :=
      ⟨mul_nonneg um lc0, (mul_le_of_le_one_left lc0 um1).trans lc2⟩
    -- put the four bounds into each other
    set k1 := (1 - u) * pi_double with hk1
    set k2 := (1 - u) * r with hk2
    set k3 := (1 - u) * lcv with hk3
    have G2 : k1 * m1.val - etaMin / 2 ≤ m2.val := le_trans (le_of_eq (by rw [hk1]; ring)) g2
    have G3 : k2 * m2.val - etaMin / 2 ≤ m3.val := le_trans (le_of_eq (by rw [hk2]; ring)) g3
    have G4 : k3 * m3.val - etaMin / 2 ≤ p.val := le_trans (le_of_eq (by rw [hk3]; ring)) g4
    have H1 := mul_le_mul_of_nonneg_left g1 c1.1
    have H2 := mul_le_mul_of_nonneg_left ((sub_le_sub_right H1 _).trans G2) c2.1
    have H3 := mul_le_mul_of_nonneg_left ((sub_le_sub_right H2 _).trans G3) c3.1
    have H4 := (sub_le_sub_right H3 _).trans G4
    set c := k3 * k2 * k1 * ((1 - u) * 4) with hc
    have c0 : 0 ≤ c := mul_nonneg (mul_nonneg (mul_nonneg c3.1 c2.1) c1.1) (mul_nonneg um (by norm_num))
    have cup : c ≤ 2 * 2000 * 4 * 4 := by
      have h4 : (1 - u) * 4 ≤ 4 := mul_le_of_le_one_left (by norm_num) um1
      exact mul_le_mul (mul_le_mul (mul_le_mul c3.2 c2.2 c2.1 (by norm_num)) c1.2 c1.1 (by norm_num)) h4
        (mul_nonneg um (by norm_num)) (by norm_num)
    have eexp : k3 * (k2 * (k1 * ((1 - u) * (energy.val * 4) - etaMin / 2) - etaMin / 2) - etaMin / 2) - etaMin / 2
        = c * energy.val - (etaMin / 2) * (k3 * k2 * k1 + k3 * k2 + k3 + 1) := by rw [hc]; ring
    rw [eexp] at H4
    have loss : (etaMin / 2) * (k3 * k2 * k1 + k3 * k2 + k3 + 1) ≤ etaMin * 2 ^ 15 := by
      have h1 : k3 * k2 ≤ 2 * 2000 := mul_le_mul c3.2 c2.2 c2.1 (by norm_num)
      have h2 : k3 * k2 * k1 ≤ 2 * 2000 * 4 := mul_le_mul h1 c1.2 c1.1 (by norm_num)
      have h3 : k3 * k2 * k1 + k3 * k2 + k3 + 1 ≤ 2 ^ 16 := by
        have : (2 : ℝ) * 2000 * 4 + 2 * 2000 + 2 + 1 ≤ 2 ^ 16 := by norm_num
        linarith only [h1, h2, c3.2, this]
      exact (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (le_of_eq (by ring))
    have clow : 4 * Real.pi * r ≤ c * (1 - 923 / 10 ^ 6) := by
      have h1 : (1 - u) * ((1 - u) * Real.pi) ≤ k1 := mul_le_mul_of_nonneg_left pi1 um
      have h2 : (1 - u) * ((1 - u) * (1001 / 1000)) ≤ k3 := mul_le_mul_of_nonneg_left cge um
      have pi0 := Real.pi_pos.le
      have h3 : (1 - u) * ((1 - u) * (1001 / 1000)) * ((1 - u) * r) * ((1 - u) * ((1 - u) * Real.pi))
          * ((1 - u) * 4) ≤ c := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right h2 c2.1) h1
          (mul_nonneg um (mul_nonneg um pi0)) (mul_nonneg c3.1 c2.1)) (mul_nonneg um (by norm_num))
      have K1 : 1 ≤ (1 - u) ^ 6 * (1001 / 1000) * (1 - 923 / 10 ^ 6) := by rw [u_eq]; norm_num
      have base : 0 ≤ 4 * Real.pi * r := mul_nonneg (mul_nonneg (by norm_num) pi0) r0
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h3 (by norm_num : (0 : ℝ) ≤ 1 - 923 / 10 ^ 6))
      refine (le_mul_of_one_le_left base K1).trans (le_of_eq (by ring))
    have h1 := mul_le_mul_of_nonneg_left Ebig c0
    have h2 := mul_le_mul_of_nonneg_right clow S0
    have h3 : c * (2 ^ 40 * etaMin) ≤ 2 * 2000 * 4 * 4 * (2 ^ 40 * etaMin) :=
      mul_le_mul_of_nonneg_right cup (mul_nonneg (by positivity) eta0)
    have h4 : (2 : ℝ) * 2000 * 4 * 4 * 2 ^ 40 + 2 ^ 15 ≤ 2 ^ 56 := by norm_num
    have h5 := mul_le_mul_of_nonneg_right h4 eta0
    rw [mul_sub] at h1
    linarith only [H4, loss, h1, h2, h3, h5]
  -- the roots and the sum
  set X := mu r2.val (fun q : (k : Fin K) × Fin (N k) => (d q.1 q.2).val) with hX
  have X0 : 0 ≤ X := Real.sqrt_nonneg _
  have XS : X ^ 2 = 4 * Real.pi * r2.val * S := by
    rw [hX, mu, Real.sq_sqrt (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) r0)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)), hS, Fintype.sum_sigma]
  set τ : ℝ := 2 ^ (-509 : ℤ) with hτ
  have τ0 : 0 ≤ τ := by positivity
  have ττ : τ ^ 2 = 2 ^ 56 * etaMin := by
    rw [hτ, etaMin_eq, ← zpow_natCast, ← zpow_mul, ← zpow_natCast (2 : ℝ) 56, ← zpow_add₀ two_ne_zero]
    norm_num
  have p0 : 0 ≤ p.val := pnn.2 pfin
  have rootp : X - τ ≤ Real.sqrt p.val := by
    have h1 : X ^ 2 ≤ (Real.sqrt p.val + τ) ^ 2 := by
      have h2 := Real.sq_sqrt p0
      have h3 := mul_nonneg (Real.sqrt_nonneg p.val) τ0
      rw [XS]
      nlinarith only [h2, h3, ττ, pge]
    have h4 := le_of_pow_le_pow_left₀ two_ne_zero (add_nonneg (Real.sqrt_nonneg _) τ0) h1
    linarith only [h4]
  have u2 : 0 ≤ 1 - 2 * u := by rw [u_eq]; norm_num
  have bge' : (1 - 2 * u) * X - τ ≤ b.val := by
    refine le_trans ?_ bge
    have h1 := mul_le_mul_of_nonneg_left rootp u2
    have h2 : (1 - 2 * u) * τ ≤ τ := mul_le_of_le_one_left τ0 (by linarith only [u0])
    rw [mul_sub] at h1
    linarith only [h1, h2]
  have b0 : 0 ≤ b.val := bnn.2 T3.2
  have a0 : 0 ≤ a.val := ann.2 T2.1
  obtain ⟨-, c24ge, -⟩ := lit_ge M (x := (2 : ℝ) ^ (-24 : ℤ))
    (zpow_le_zpow_right₀ one_le_two (by norm_num)) (zpow_le_zpow_right₀ one_le_two (by norm_num))
  have v24 : c24.val = 2 ^ (-24 : ℤ) := by
    have h : IsFloat64 ((2 : ℝ) ^ (-24 : ℤ)) := isFloat64_zpow (by norm_num) (by norm_num)
    rw [hc24, (lit_val M h.2).2, rn_of_isFloat64 M h]
  obtain ⟨-, c30ge, -⟩ := lit_ge M (x := 1 / 10 ^ 30)
    (le_trans (show (1 : ℝ) / 10 ^ 30 ≤ 2 ^ (0 : ℤ) by norm_num)
      (zpow_le_zpow_right₀ one_le_two (show (0 : ℤ) ≤ 600 by norm_num)))
    (le_trans (zpow_le_zpow_right₀ one_le_two (show (-1022 : ℤ) ≤ -200 by norm_num)) (by rw [zpow_neg]; norm_num))
  rw [← hc30] at c30ge
  have c240 : (0 : ℝ) ≤ 2 ^ (-24 : ℤ) := by positivity
  have t1ge : (1 - u) * ((2 : ℝ) ^ (-24 : ℤ) * b.val) - etaMin / 2 ≤ t1.val :=
    mul_lower M T2.2 c240 b0 v24.ge le_rfl
  have t10 : 0 ≤ t1.val := by
    have h : NonNegOrInf c24 := nonNegOrInf_lit M c240
    exact (nonNegOrInf_mul_rn M h bnn).2 T2.2
  have c300 : 0 ≤ c30.val := le_trans (mul_nonneg um (by norm_num)) c30ge
  have s1ge : (1 - u) * (a.val + t1.val) ≤ s1.val :=
    Common.one_sub_mul_le_add_rn M T1.1 (add_nonneg a0 t10)
  have s10 : 0 ≤ s1.val := le_trans (mul_nonneg um (add_nonneg a0 t10)) s1ge
  have tge : (1 - u) * (s1.val + c30.val) ≤ t.val :=
    Common.one_sub_mul_le_add_rn M tfin (add_nonneg s10 c300)
  set E := Real.sqrt err2.val with hE
  have E0 : 0 ≤ E := Real.sqrt_nonneg _
  set Y := E + (2 : ℝ) ^ (-24 : ℤ) * X + 1 / 10 ^ 30 with hY
  set τ2 : ℝ := 2 ^ (-500 : ℤ) with hτ2
  -- from here on these are only letters: `linarith` must not look inside the powers of two
  clear_value X τ τ2 Y E
  have tbig : (1 - 5 * u) * Y - τ2 ≤ t.val := by
    have h1 : (1 - u) * ((2 : ℝ) ^ (-24 : ℤ) * ((1 - 2 * u) * X - τ)) - etaMin / 2 ≤ t1.val := by
      refine le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left bge' c240) um) _) t1ge
    have h2 : (1 - u) * ((1 - 2 * u) * E
        + ((1 - u) * ((2 : ℝ) ^ (-24 : ℤ) * ((1 - 2 * u) * X - τ)) - etaMin / 2)) ≤ s1.val :=
      le_trans (mul_le_mul_of_nonneg_left (add_le_add age h1) um) s1ge
    have h3 := le_trans (mul_le_mul_of_nonneg_left (add_le_add h2 c30ge) um) tge
    refine le_trans ?_ h3
    have k1 : 1 - 5 * u ≤ (1 - u) * ((1 - u) * (1 - 2 * u)) := by rw [u_eq]; norm_num
    have k2 : 1 - 5 * u ≤ (1 - u) * ((1 - u) * ((1 - u) * (1 - 2 * u))) := by rw [u_eq]; norm_num
    have k3 : 1 - 5 * u ≤ (1 - u) * (1 - u) := by rw [u_eq]; norm_num
    have K1 := mul_le_mul_of_nonneg_right k1 E0
    have K2 := mul_le_mul_of_nonneg_right k2 (mul_nonneg c240 X0)
    have K3 := mul_le_mul_of_nonneg_right k3 (show (0 : ℝ) ≤ 1 / 10 ^ 30 by positivity)
    have loss : (1 - u) * ((1 - u) * ((1 - u) * ((2 : ℝ) ^ (-24 : ℤ) * τ) + etaMin / 2)) ≤ τ2 := by
      have um1 : 1 - u ≤ 1 := one_sub_u_le_one
      have w : ∀ z : ℝ, 0 ≤ z → (1 - u) * z ≤ z := fun z z0 => mul_le_of_le_one_left z0 um1
      have z1 : 0 ≤ (2 : ℝ) ^ (-24 : ℤ) * τ := mul_nonneg c240 τ0
      have z2 : 0 ≤ (1 - u) * ((2 : ℝ) ^ (-24 : ℤ) * τ) + etaMin / 2 :=
        add_nonneg (mul_nonneg um z1) (div_nonneg eta0 zero_le_two)
      refine (w _ (mul_nonneg um z2)).trans ((w _ z2).trans ?_)
      have q1 : (2 : ℝ) ^ (-24 : ℤ) * τ ≤ τ := mul_le_of_le_one_left τ0 (by rw [zpow_neg]; norm_num)
      have q2 : etaMin ≤ τ := by
        rw [etaMin_eq, hτ]; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
      have q3 : τ2 = 2 ^ 9 * τ := by
        rw [hτ2, hτ, show (-500 : ℤ) = 9 + -509 by norm_num, zpow_add₀ two_ne_zero]; norm_num
      have q4 := w _ z1
      have s1 : (1 - u) * ((2 : ℝ) ^ (-24 : ℤ) * τ) ≤ τ := q4.trans q1
      have s2 : etaMin / 2 ≤ τ := (half_le_self eta0).trans q2
      refine (add_le_add s1 s2).trans ?_
      rw [← two_mul, q3]
      exact mul_le_mul_of_nonneg_right (by norm_num) τ0
    have expand : (1 - u) * ((1 - u) * ((1 - 2 * u) * E
          + ((1 - u) * ((2 : ℝ) ^ (-24 : ℤ) * ((1 - 2 * u) * X - τ)) - etaMin / 2))
          + (1 - u) * (1 / 10 ^ 30))
        = (1 - u) * ((1 - u) * (1 - 2 * u)) * E
          + (1 - u) * ((1 - u) * ((1 - u) * (1 - 2 * u))) * ((2 : ℝ) ^ (-24 : ℤ) * X)
          + (1 - u) * (1 - u) * (1 / 10 ^ 30)
          - (1 - u) * ((1 - u) * ((1 - u) * ((2 : ℝ) ^ (-24 : ℤ) * τ) + etaMin / 2)) := by ring
    have Yexp : (1 - 5 * u) * Y
        = (1 - 5 * u) * E + (1 - 5 * u) * ((2 : ℝ) ^ (-24 : ℤ) * X) + (1 - 5 * u) * (1 / 10 ^ 30) := by
      rw [hY]; ring
    rw [expand, Yexp]
    exact sub_le_sub (add_le_add (add_le_add K1 K2) K3) loss
  have Ylow : 1 / 10 ^ 30 ≤ Y := by
    rw [hY]
    exact le_add_of_nonneg_left (add_nonneg E0 (mul_nonneg c240 X0))
  have τ2small : 4 * τ2 ≤ u * (1 / 10 ^ 30) := by
    have h1 : τ2 ≤ 2 ^ (-200 : ℤ) := by rw [hτ2]; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
    have h2 : 4 * (2 : ℝ) ^ (-200 : ℤ) ≤ u * (1 / 10 ^ 30) := by rw [u_eq, zpow_neg, zpow_neg]; norm_num
    exact (mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 4 by norm_num)).trans h2
  have τ20 : 0 ≤ τ2 := by rw [hτ2]; positivity
  have uY := mul_le_mul_of_nonneg_left Ylow u0
  have t30 : 1 / 2 * (1 / 10 ^ 30) ≤ t.val := by
    have h1 : 3 / 4 ≤ 1 - 5 * u := by rw [u_eq]; norm_num
    have h2 := mul_le_mul h1 Ylow (by positivity) (le_trans (by norm_num) h1)
    have h3 : τ2 ≤ 1 / 4 * (1 / 10 ^ 30) := by
      have : u * (1 / 10 ^ 30) ≤ 1 / 10 ^ 30 := mul_le_of_le_one_left (by positivity) u_lt_one.le
      linarith only [τ2small, this, τ20]
    linarith only [h2, h3, tbig]
  have t0 : 0 ≤ t.val := le_trans (by positivity) t30
  have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ t.val ^ 2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) t30 2)
    refine le_trans (zpow_le_zpow_right₀ one_le_two (show (-1022 : ℤ) ≤ -202 by norm_num)) ?_
    rw [zpow_neg]; norm_num
  have eg := esq normal
  have rootE : (1 - 3 / 2 * u) * t.val ≤ Real.sqrt e.val := by
    refine Real.le_sqrt_of_sq_le (le_trans ?_ eg)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by rw [u_eq]; norm_num) (sq_nonneg _)
  have main : Y ≤ Real.sqrt e.val * (1 + 8 * u) := by
    have k0 : 0 ≤ 1 - 3 / 2 * u := by rw [u_eq]; norm_num
    have k8 : 0 ≤ 1 + 8 * u := by linarith only [u0]
    have h1 := (mul_le_mul_of_nonneg_left tbig k0).trans rootE
    have h2 := mul_le_mul_of_nonneg_right h1 k8
    refine le_trans ?_ h2
    have K : 1 + u ≤ (1 - 3 / 2 * u) * (1 - 5 * u) * (1 + 8 * u) := by rw [u_eq]; norm_num
    have Y0 : 0 ≤ Y := le_trans (show (0 : ℝ) ≤ 1 / 10 ^ 30 by positivity) Ylow
    have K' := mul_le_mul_of_nonneg_right K Y0
    have loss : (1 - 3 / 2 * u) * (1 + 8 * u) * τ2 ≤ 4 * τ2 := by
      refine mul_le_mul_of_nonneg_right ?_ τ20
      rw [u_eq]; norm_num
    have expand : (1 - 3 / 2 * u) * ((1 - 5 * u) * Y - τ2) * (1 + 8 * u)
        = (1 - 3 / 2 * u) * (1 - 5 * u) * (1 + 8 * u) * Y - (1 - 3 / 2 * u) * (1 + 8 * u) * τ2 := by ring
    rw [expand]
    linarith only [K', loss, τ2small, uY]
  constructor
  · rw [hY] at main
    have : (99 : ℝ) / 100 / 10 ^ 30 ≤ 1 / 10 ^ 30 := by norm_num
    exact le_trans (add_le_add le_rfl this) main
  -- the rounded entries
  intro cfin
  have err := splines_error errfin dfin
  have cardN : Fintype.card ((k : Fin K) × Fin (N k)) = Nt := by simp [hNt]
  set c : ℝ := Real.sqrt (4 * Real.pi * r2.val) with hc
  have c0 : 0 ≤ c := Real.sqrt_nonneg _
  have muC : mu r2.val (fun q : (k : Fin K) × Fin (N k) => (astype32 M (d q.1 q.2)).val - (d q.1 q.2).val)
      ≤ (2 : ℝ) ^ (-24 : ℤ) * X + 1 / 10 ^ 36 := by
    rw [hX, mu_eq r0, mu_eq r0, ← hc]
    have h := l2_le_affine (ι := (k : Fin K) × Fin (N k))
      (f := fun q => ‖(astype32 M (d q.1 q.2)).val - (d q.1 q.2).val‖)
      (g := fun q => ‖(d q.1 q.2).val‖) (α := (2 : ℝ) ^ (-24 : ℤ)) (β := (2 : ℝ) ^ (-149 : ℤ))
      c240 (by positivity) (fun _ => norm_nonneg _) (fun q => astype32_error M _ (cfin q.1 q.2))
    rw [cardN] at h
    have h' := mul_le_mul_of_nonneg_left h c0
    refine h'.trans ?_
    have small : c * Real.sqrt Nt * (2 : ℝ) ^ (-149 : ℤ) ≤ 1 / 10 ^ 36 := by
      have h1 : c ≤ 2 ^ 8 := by
        rw [hc, Real.sqrt_le_left (by positivity)]
        have h2 : 4 * Real.pi * r2.val ≤ 4 * 4 * 2000 :=
          mul_le_mul (mul_le_mul_of_nonneg_left Real.pi_le_four (by norm_num)) r2000 r0 (by norm_num)
        exact h2.trans (by norm_num)
      have h2 : Real.sqrt Nt ≤ 2 ^ 20 := by
        rw [Real.sqrt_le_left (by positivity)]
        exact NtR.trans (by norm_num)
      have h3 := mul_le_mul (mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)) (le_refl ((2 : ℝ) ^ (-149 : ℤ)))
        (by positivity) (by positivity)
      refine h3.trans ?_
      rw [zpow_neg]; norm_num
    have e : c * ((2 : ℝ) ^ (-24 : ℤ) * l2 (fun q : (k : Fin K) × Fin (N k) => ‖(d q.1 q.2).val‖)
          + Real.sqrt Nt * (2 : ℝ) ^ (-149 : ℤ))
        = (2 : ℝ) ^ (-24 : ℤ) * (c * l2 (fun q : (k : Fin K) × Fin (N k) => ‖(d q.1 q.2).val‖))
          + c * Real.sqrt Nt * (2 : ℝ) ^ (-149 : ℤ) := by ring
    rw [e]
    exact add_le_add le_rfl small
  have tri : mu r2.val (fun q : (k : Fin K) × Fin (N k) => (astype32 M (d q.1 q.2)).val - C q.1 q.2)
      ≤ mu r2.val (fun q : (k : Fin K) × Fin (N k) => (astype32 M (d q.1 q.2)).val - (d q.1 q.2).val)
        + mu r2.val (fun q : (k : Fin K) × Fin (N k) => (d q.1 q.2).val - C q.1 q.2) := by
    rw [mu_eq r0, mu_eq r0, mu_eq r0, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    refine le_trans (l2_mono (fun _ => norm_nonneg _) fun q => ?_) (l2_add_le _ _)
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  have rest : 97 / 100 * E + Λ / 10 ^ 266 + 1 / 10 ^ 150 ≤ E + 1 / 10 ^ 32 := by
    have h1 : Λ / 10 ^ 266 ≤ 1 / 10 ^ 33 := by
      rw [show (266 : ℕ) = 233 + 33 by norm_num, pow_add, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact mul_le_mul_of_nonneg_right Λtop (by positivity)
    have h2 : (1 : ℝ) / 10 ^ 33 + 1 / 10 ^ 150 ≤ 1 / 10 ^ 32 := by
      have h3 : (1 : ℝ) / 10 ^ 150 ≤ 1 / 10 ^ 33 :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
      have h4 : (1 : ℝ) / 10 ^ 33 + 1 / 10 ^ 33 ≤ 1 / 10 ^ 32 := by norm_num
      linarith only [h3, h4]
    have h5 : 97 / 100 * E ≤ E := mul_le_of_le_one_left E0 (by norm_num)
    refine (add_le_add (add_le_add h5 h1) le_rfl).trans ?_
    rw [add_assoc]
    exact add_le_add le_rfl h2
  have last : (1 : ℝ) / 10 ^ 36 + 1 / 10 ^ 32 + 98 / 100 / 10 ^ 30 ≤ 1 / 10 ^ 30 := by norm_num
  rw [hY] at main
  have err' := err.trans rest
  generalize (2 : ℝ) ^ (-24 : ℤ) * X = cX at muC main
  linarith only [tri, muC, err', last, main]

/-- The hypotheses of `exact_columns.contract` can hold: one mode with one entry 0, `r2 = 0`, `Λ = 1`. -/
example : ∃ (N : Fin 1 → ℕ) (d : (k : Fin 1) → Fin (N k) → ComplexF) (err2 r2 : Float64Val)
    (C : (k : Fin 1) → Fin (N k) → ℂ) (Λ : ℝ),
    (∀ k, 0 < N k) ∧ ∑ k, N k ≤ 2 ^ 40 ∧ NonNegOrInf err2 ∧ r2.IsFin ∧ 0 ≤ r2.val ∧ r2.val ≤ 2000 ∧
    1 ≤ Λ ∧ Λ ≤ 10 ^ 233 ∧
    (err2.IsFin → (∀ k i, (d k i).IsFin) →
      mu r2.val (fun q : (k : Fin 1) × Fin (N k) => (d q.1 q.2).val - C q.1 q.2)
        ≤ 97 / 100 * Real.sqrt err2.val + Λ / 10 ^ 266 + 1 / 10 ^ 150) := by
  have z : float64Zero.val = 0 := rfl
  refine ⟨fun _ => 1, fun _ _ => (float64Zero, float64Zero), float64Zero, float64Zero, fun _ _ => 0, 1,
    fun _ => Nat.one_pos, by norm_num, nonNegOrInf_zero, trivial, z.ge, by rw [z]; norm_num, le_rfl,
    one_le_pow₀ (by norm_num), fun _ _ => ?_⟩
  simp only [z, mu, mul_zero, zero_mul, Real.sqrt_zero]
  positivity

/-! ### `rounding_of_columns` -/

/-- A result exists, for every input. -/
theorem rounding_of_columns.exists_result (M : ArithModel) {n : ℕ} (e : Fin n → Float64Val) :
    ∃ ρ, ρ ∈ rounding_of_columns M e := by
  unfold rounding_of_columns
  refine Prog.exists_bind (python_sum_exists M e) fun T _ => ?_
  exact Prog.exists_bind (python_sqrt_exists M _) fun R _ => Prog.exists_pure _

theorem rounding_of_columns.contract : rounding_of_columns.Contract := by
  intro M n e m few enn m0 cell ρ result ρfin
  unfold rounding_of_columns at result
  obtain ⟨T, hT, result⟩ := Prog.mem_bind.1 result
  obtain ⟨R, hR, result⟩ := Prog.mem_bind.1 result
  rw [Prog.mem_pure] at result
  subst result
  have u0 := u_nonneg
  have um := one_sub_u_nonneg
  obtain ⟨Tnn, Tprop⟩ := Prog.mem_any.1 hT enn
  obtain ⟨Rnn, Rprop⟩ := Prog.mem_any.1 hR Tnn
  set f := M.add_rn float64One (lit M (1 / 10 ^ 9)) with hf
  have F := mul_rn_isFin_args M ρfin
  obtain ⟨Tfin, Rge⟩ := Rprop F.1
  obtain ⟨efin, Tge⟩ := Tprop Tfin
  refine ⟨efin, ?_⟩
  set δ : ℝ := 98 / 100 / 10 ^ 30 with hδ
  have δ0 : 0 < δ := by rw [hδ]; positivity
  set Q := ∑ K, (m K + δ) ^ 2 with hQ
  have Q0 : 0 ≤ Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set q := Real.sqrt Q with hq
  have q0 : 0 ≤ q := Real.sqrt_nonneg _
  have qq : q ^ 2 = Q := Real.sq_sqrt Q0
  have u8 : 0 < 1 + 8 * u := by linarith only [u0]
  -- the sum
  set B : ℝ := 1 - ((n : ℝ) + 10) * u with hB
  have B0 : 1 - 8010 * u ≤ B := by
    have h := mul_le_mul_of_nonneg_right (show (n : ℝ) + 10 ≤ 8010 by
      have : (n : ℝ) ≤ 8000 := by exact_mod_cast few
      linarith only [this]) u0
    rw [hB]; linarith only [h]
  have B1 : 0 ≤ 1 - 8010 * u := by rw [u_eq]; norm_num
  have each : ∀ K, (m K + δ) ^ 2 ≤ (e K).val * (1 + 8 * u) ^ 2 := by
    intro K
    have h := cell K (efin K)
    have h' := pow_le_pow_left₀ (add_nonneg (m0 K) δ0.le) h 2
    rwa [mul_pow, Real.sq_sqrt ((enn K).2 (efin K))] at h'
  have sum : Q ≤ (∑ K, (e K).val) * (1 + 8 * u) ^ 2 := by
    rw [hQ, Finset.sum_mul]
    exact Finset.sum_le_sum fun K _ => each K
  have T0 : 0 ≤ T.val := Tnn.2 Tfin
  have QT : (1 - 8010 * u) * Q ≤ T.val * (1 + 8 * u) ^ 2 := by
    have h1 : (1 - 8010 * u) * (∑ K, (e K).val) ≤ T.val :=
      (mul_le_mul_of_nonneg_right B0 (Finset.sum_nonneg fun K _ => (enn K).2 (efin K))).trans Tge
    calc (1 - 8010 * u) * Q ≤ (1 - 8010 * u) * ((∑ K, (e K).val) * (1 + 8 * u) ^ 2) :=
          mul_le_mul_of_nonneg_left sum B1
      _ = ((1 - 8010 * u) * ∑ K, (e K).val) * (1 + 8 * u) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  -- the root
  have rootT : (1 - 8010 * u) * q ≤ Real.sqrt T.val * (1 + 8 * u) := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) u8.le) ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt T0, qq]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ Q0) QT
    rw [sq]
    exact mul_le_of_le_one_left B1 (by linarith only [u0])
  have u2 : 0 ≤ 1 - 2 * u := by rw [u_eq]; norm_num
  have R0 : 0 ≤ R.val := Rnn.2 F.1
  -- the factor
  have c9 : |(1 : ℝ) / 10 ^ 9| ≤ omegaMax :=
    le_trans (by rw [abs_of_nonneg (by positivity)]; norm_num) one_le_omegaMax
  have cge : (1 - u) * (1 / 10 ^ 9) ≤ (lit M (1 / 10 ^ 9)).val := by
    rw [(lit_val M c9).2]
    refine rn_ge_of_normal M (le_trans (zpow_le_zpow_right₀ one_le_two (show (-1022 : ℤ) ≤ -100 by norm_num)) ?_)
    rw [zpow_neg]; norm_num
  have one : float64One.val = 1 := rfl
  have fge : (1 - u) * (1 + (1 - u) * (1 / 10 ^ 9)) ≤ f.val := by
    have h := Common.one_sub_mul_le_add_rn M F.2 (by
      rw [one]; linarith only [cge, show (0 : ℝ) ≤ (1 - u) * (1 / 10 ^ 9) from mul_nonneg um (by positivity)])
    rw [one] at h
    exact le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl cge) um) h
  have f00 : 0 ≤ (1 - u) * (1 + (1 - u) * (1 / 10 ^ 9)) := by rw [u_eq]; norm_num
  have f0 : 0 ≤ f.val := f00.trans fge
  have ρge : (1 - u) * (R.val * f.val) - etaMin / 2 ≤ (M.mul_rn R f).val :=
    mul_lower M ρfin R0 f0 le_rfl le_rfl
  have ρ0 : 0 ≤ (M.mul_rn R f).val :=
    (nonNegOrInf_mul_rn M Rnn (nonNegOrInf_add_rn M nonNegOrInf_one
      (nonNegOrInf_lit M (by positivity)))).2 ρfin
  have main : (1 + 9 / 10 ^ 10) * q ≤ (M.mul_rn R f).val := by
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · have z : Q = 0 := by
        rw [hQ]; subst h0; simp
      rw [hq, z, Real.sqrt_zero, mul_zero]; exact ρ0
    have qδ : δ ≤ q := by
      rw [hq]
      refine Real.le_sqrt_of_sq_le ?_
      have h := Finset.single_le_sum (f := fun K => (m K + δ) ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ (⟨0, hn⟩ : Fin n))
      exact (pow_le_pow_left₀ δ0.le (le_add_of_nonneg_left (m0 _)) 2).trans h
    -- `R >= k q`
    set k : ℝ := (1 - 2 * u) * (1 - 8010 * u) / (1 + 8 * u) with hk
    have k0 : 0 ≤ k := div_nonneg (mul_nonneg u2 B1) u8.le
    have Rk : k * q ≤ R.val := by
      refine le_trans ?_ Rge
      rw [hk, div_mul_eq_mul_div, div_le_iff₀ u8]
      have h := mul_le_mul_of_nonneg_left rootT u2
      calc (1 - 2 * u) * (1 - 8010 * u) * q = (1 - 2 * u) * ((1 - 8010 * u) * q) := by ring
        _ ≤ (1 - 2 * u) * (Real.sqrt T.val * (1 + 8 * u)) := h
        _ = (1 - 2 * u) * Real.sqrt T.val * (1 + 8 * u) := by ring
    have prod : (k * q) * ((1 - u) * (1 + (1 - u) * (1 / 10 ^ 9))) ≤ R.val * f.val :=
      mul_le_mul Rk fge f00 R0
    have h := le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_left prod um) _) ρge
    refine le_trans ?_ h
    have K : 1 + 95 / 10 ^ 11 ≤ (1 - u) * (k * ((1 - u) * (1 + (1 - u) * (1 / 10 ^ 9)))) := by
      rw [hk, u_eq]; norm_num
    have K' := mul_le_mul_of_nonneg_right K q0
    have e1 : (1 - u) * (k * q * ((1 - u) * (1 + (1 - u) * (1 / 10 ^ 9))))
        = (1 - u) * (k * ((1 - u) * (1 + (1 - u) * (1 / 10 ^ 9)))) * q := by ring
    have small : etaMin / 2 ≤ 5 / 10 ^ 11 * δ := by
      have h1 : etaMin ≤ 2 ^ (-200 : ℤ) := by
        rw [etaMin_eq]; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
      have h2 : (2 : ℝ) ^ (-200 : ℤ) / 2 ≤ 5 / 10 ^ 11 * δ := by rw [hδ, zpow_neg]; norm_num
      exact (div_le_div_of_nonneg_right h1 zero_le_two).trans h2
    have h3 := mul_le_mul_of_nonneg_left qδ (show (0 : ℝ) ≤ 5 / 10 ^ 11 by positivity)
    rw [e1]
    linarith only [K', small, h3]
  refine ⟨main, fun hn => le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) main⟩
  -- Minkowski: the common amount comes out of the root
  have h : Real.sqrt (∑ K, m K ^ 2) + δ ≤ q := by
    set s := Real.sqrt (∑ K, m K ^ 2) with hs
    have s0 : 0 ≤ s := Real.sqrt_nonneg _
    have ss : s ^ 2 = ∑ K, m K ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [hq]
    refine Real.le_sqrt_of_sq_le ?_
    have cross : s ≤ ∑ K, m K := by
      have S0 : 0 ≤ ∑ K, m K := Finset.sum_nonneg fun K _ => m0 K
      rw [hs, Real.sqrt_le_left S0]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun K _ => m0 K
    have expand : Q = ∑ K, m K ^ 2 + 2 * δ * ∑ K, m K + (n : ℝ) * δ ^ 2 := by
      rw [hQ, Finset.sum_congr rfl fun K _ => show (m K + δ) ^ 2 = m K ^ 2 + 2 * δ * m K + δ ^ 2 by ring,
        Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 := mul_le_mul_of_nonneg_left cross (show 0 ≤ 2 * δ by linarith only [δ0])
    have h2 := le_mul_of_one_le_left (sq_nonneg δ) n1
    rw [expand, add_sq, ss]
    linarith only [h1, h2]
  exact h

/-- The hypotheses of `rounding_of_columns.contract` can hold: one cell with the number 1. -/
example : ∃ (e : Fin 1 → Float64Val) (m : Fin 1 → ℝ), (1 : ℕ) ≤ 8000 ∧ (∀ K, NonNegOrInf (e K)) ∧ (∀ K, 0 ≤ m K) ∧
    (∀ K, (e K).IsFin → m K + 98 / 100 / 10 ^ 30 ≤ Real.sqrt (e K).val * (1 + 8 * u)) := by
  refine ⟨fun _ => float64One, fun _ => 0, by norm_num, fun _ => nonNegOrInf_one, fun _ => le_rfl, fun _ _ => ?_⟩
  have one : float64One.val = 1 := rfl
  rw [one, Real.sqrt_one, zero_add, one_mul]
  have h : (98 : ℝ) / 100 / 10 ^ 30 ≤ 1 := by norm_num
  linarith only [h, u_nonneg]

end holds.columns

#print axioms holds.columns.exact_columns.contract
#print axioms holds.columns.exact_columns.exists_result
#print axioms holds.columns.rounding_of_columns.contract
#print axioms holds.columns.rounding_of_columns.exists_result
