import Audit.Common.Assumptions
import Audit.Common.Fields
import Audit.Common.Library
import Audit.arith.fma_products
import Audit.Common.BallExpr
import Audit.orbit.torus

/-!
# `orbit/box.py`: the part with the rows and the test fields

Page: `box.md`. Functions here: `row_square`, `upper_end`, `cell_tangent`, `test_field_analysis`, `analyse_samples`,
`pair_with_tests`, `cell_linear`, and at the end `parseval_program`, `cell_centre`, `add_pairing`, `cell_quadratic`. For
`cell_tangent`, `test_field_analysis`, `pair_with_tests`, `cell_linear`, `cell_centre` and `cell_quadratic` only the
step of the function that `LEAN_SCOPE.md` names is here. The docstring of each names the lines.

`l2 f` is the Euclidean length of a finite family of real numbers.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd1b Common
open NSOrbit.OutsideFactsV2 (SumTree)
open NSOrbit.OutsideFactsV3 (IsSumTreeResult)

namespace orbit.box

/-! ## To be replaced by `Audit/Common` -/

/-- An array divided by a number of Python on the card (`Assumptions.md`, section 8, L5): either the product with the
rounded inverse, or the rounded quotient. To be replaced by `Audit/Common`. -/
def torch_div_number (M : ArithModel) (x c : Float64Val) : Prog Float64Val :=
  Prog.any fun r => r = M.mul_rn x (M.div_rn float64One c) ∨ r = M.div_rn x c

theorem torch_div_number.exists_result (M : ArithModel) (x c : Float64Val) : ∃ r, r ∈ torch_div_number M x c :=
  ⟨_, Or.inr rfl⟩

/-! ## Euclidean length -/

noncomputable def l2 {ι : Type} [Fintype ι] (f : ι → ℝ) : ℝ := Real.sqrt (∑ i, f i ^ 2)

lemma l2_nonneg {ι : Type} [Fintype ι] (f : ι → ℝ) : 0 ≤ l2 f := Real.sqrt_nonneg _

lemma l2_eq_norm {ι : Type} [Fintype ι] (f : ι → ℝ) : l2 f = ‖(WithLp.toLp 2 f : EuclideanSpace ℝ ι)‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [l2, sq_abs]

lemma l2_add_le {ι : Type} [Fintype ι] (f g : ι → ℝ) : l2 (fun i => f i + g i) ≤ l2 f + l2 g := by
  rw [l2_eq_norm, l2_eq_norm, l2_eq_norm]
  exact norm_add_le (WithLp.toLp 2 f : EuclideanSpace ℝ ι) (WithLp.toLp 2 g)

lemma l2_mono {ι : Type} [Fintype ι] {f g : ι → ℝ} (h : ∀ i, |f i| ≤ g i) : l2 f ≤ l2 g := by
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  rw [← sq_abs (f i)]
  exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2

lemma l2_const_mul {ι : Type} [Fintype ι] {c : ℝ} (hc : 0 ≤ c) (f : ι → ℝ) : l2 (fun i => c * f i) = c * l2 f := by
  unfold l2
  simp only [mul_pow]
  rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

lemma l2_const {ι : Type} [Fintype ι] {c : ℝ} (hc : 0 ≤ c) :
    l2 (fun _ : ι => c) = Real.sqrt (Fintype.card ι) * c := by
  unfold l2
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hc]

lemma l2_le_add_const {ι : Type} [Fintype ι] {f g : ι → ℝ} {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : ∀ i, |f i| ≤ c * g i + d) : l2 f ≤ c * l2 g + Real.sqrt (Fintype.card ι) * d := by
  refine (l2_mono h).trans ((l2_add_le _ _).trans ?_)
  rw [l2_const_mul hc, l2_const hd]

/-! ## Small facts of the rounding -/

lemma sqrt_etaMin : Real.sqrt etaMin = (2 : ℝ) ^ (-537 : ℤ) := by
  have h : etaMin = ((2 : ℝ) ^ (-537 : ℤ)) ^ 2 := by
    rw [etaMin, ← zpow_natCast, ← zpow_mul]; norm_num
  rw [h, Real.sqrt_sq (by positivity)]

/-! The small numbers are compared through `t = 2^-537`: then `η = t²`. -/

lemma pow2_le {a b : ℤ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ 2 ^ b := zpow_le_zpow_right₀ one_le_two h

lemma pow2_add (a b : ℤ) : (2 : ℝ) ^ (a + b) = 2 ^ a * 2 ^ b := zpow_add₀ two_ne_zero a b

lemma etaMin_eq_sq : etaMin = (2 : ℝ) ^ (-537 : ℤ) * 2 ^ (-537 : ℤ) := by
  rw [← pow2_add, etaMin]; norm_num

lemma etaMin_le_t : etaMin ≤ (2 : ℝ) ^ (-537 : ℤ) / 10 ^ 6 := by
  have h : (2 : ℝ) ^ (-537 : ℤ) ≤ 1 / 10 ^ 6 :=
    (pow2_le (show (-537 : ℤ) ≤ -20 by norm_num)).trans (by norm_num)
  have h2 := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 2 ^ (-537 : ℤ) by positivity)
  rw [etaMin_eq_sq]; linarith

lemma le_omegaMax_of_le {x : ℝ} (h : x ≤ 2 ^ (600 : ℤ)) : x ≤ omegaMax := by
  have h2 := (isFloat64_zpow (e := 600) (by norm_num) (by norm_num)).2
  rw [abs_of_nonneg (by positivity)] at h2
  exact h.trans h2

lemma lit_exact (M : ArithModel) {x : ℝ} (hx : IsFloat64 x) : (lit M x).IsFin ∧ (lit M x).val = x := by
  obtain ⟨h1, h2⟩ := lit_val M (x := x) hx.2
  exact ⟨h1, h2.trans (rn_of_isFloat64 M hx)⟩

lemma rn_ge (M : ArithModel) (x : ℝ) (hx : 0 ≤ x) : (1 - u) * x - etaMin / 2 ≤ M.rn x := by
  have h := (abs_le.mp (abs_rn_sub_le M x)).1
  rw [abs_of_nonneg hx] at h
  linarith

lemma rn_le (M : ArithModel) (x : ℝ) (hx : 0 ≤ x) : M.rn x ≤ (1 + u) * x + etaMin / 2 := by
  have h := (abs_le.mp (abs_rn_sub_le M x)).2
  rw [abs_of_nonneg hx] at h
  linarith

lemma nonNegOrInf_sq (M : ArithModel) (x : Float64Val) : NonNegOrInf (M.mul_rn x x) := by
  cases x with
  | finite v hv =>
    have e : M.mul_rn (.finite v hv) (.finite v hv)
        = M.mul_rn (Float64Val.finite v hv).abs (Float64Val.finite v hv).abs := by
      have ha : (Float64Val.finite v hv).abs.IsFin := isFin_abs_iff.2 trivial
      rw [mul_rn_finite M (a := .finite v hv) (b := .finite v hv) trivial trivial, mul_rn_finite M ha ha, val_abs, abs_mul_abs_self]
    rw [e]
    exact nonNegOrInf_mul_rn M (nonNegOrInf_abs _) (nonNegOrInf_abs _)
  | posInf => exact nonNegOrInf_mul_rn M ⟨by simp, fun h => h.elim⟩ ⟨by simp, fun h => h.elim⟩
  | nan => exact nonNegOrInf_mul_rn M ⟨by simp, fun h => h.elim⟩ ⟨by simp, fun h => h.elim⟩
  | negInf =>
    have e : M.mul_rn .negInf .negInf = .posInf := by rw [M.mul_rn_eq]; simp [ieeeMul]
    rw [e]
    exact ⟨by simp, fun h => h.elim⟩

/-! ## Sums of squares: what is lost, and what very small numbers cost

`Acc M m z X s`: the stored `s` is at least `(1-u)^m X - z η`. -/

def Acc (M : ArithModel) (m : ℕ) (z X : ℝ) (s : Float64Val) : Prop :=
  NonNegOrInf s ∧ (s.IsFin → (1 - u) ^ m * X - z * etaMin ≤ s.val)

lemma Acc.mono {M m m' z X s} (h : Acc M m z X s) (hm : m ≤ m') (hX : 0 ≤ X) : Acc M m' z X s :=
  ⟨h.1, fun f => le_trans (sub_le_sub_right
    (mul_le_mul_of_nonneg_right (one_sub_u_pow_anti hm) hX) _) (h.2 f)⟩

lemma acc_zero (M : ArithModel) : Acc M 0 0 0 float64Zero :=
  ⟨nonNegOrInf_zero, fun _ => by simp [float64Zero, Float64Val.val]⟩

lemma acc_square (M : ArithModel) (x : Float64Val) : Acc M 1 (1 / 2) (x.val ^ 2) (M.mul_rn x x) := by
  refine ⟨nonNegOrInf_sq M x, fun f => ?_⟩
  rw [mul_rn_val M f, pow_one, ← sq]
  have := rn_ge M (x.val ^ 2) (sq_nonneg _)
  linarith

lemma acc_sum (M : ArithModel) {n m : ℕ} {z X : Fin n → ℝ} {y : Fin n → Float64Val} {r : Float64Val}
    (hr : r ∈ Assume.torch.sum M y) (hy : ∀ i, Acc M m (z i) (X i) (y i)) (hz : ∀ i, 0 ≤ z i) :
    Acc M (m + (n - 1)) (∑ i, z i) (∑ i, X i) r ∧ (r.IsFin → ∀ i, (y i).IsFin) := by
  obtain ⟨h1, h2⟩ := Assume.torch.sum_lower M hr fun i => (hy i).1
  refine ⟨⟨h1, fun f => ?_⟩, fun f => (h2 f).1⟩
  obtain ⟨hf, hs⟩ := h2 f
  refine le_trans ?_ hs
  have h3 : ∑ i, ((1 - u) ^ m * X i - z i * etaMin) ≤ ∑ i, (y i).val :=
    Finset.sum_le_sum fun i _ => (hy i).2 (hf i)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 (pow_nonneg one_sub_u_nonneg (n - 1))
  refine le_trans ?_ h4
  have hz' : 0 ≤ (∑ i, z i) * etaMin :=
    mul_nonneg (Finset.sum_nonneg fun i _ => hz i) etaMin_pos.le
  have h5 : (1 - u) ^ (n - 1) * ((∑ i, z i) * etaMin) ≤ (∑ i, z i) * etaMin :=
    mul_le_of_le_one_left hz' (pow_le_one₀ one_sub_u_nonneg (by linarith [u_nonneg]))
  rw [mul_sub, pow_add, mul_comm ((1 - u) ^ m), mul_assoc]
  linarith

lemma acc_add (M : ArithModel) {m1 m2 : ℕ} {z1 z2 X1 X2 : ℝ} {a b : Float64Val}
    (ha : Acc M m1 z1 X1 a) (hb : Acc M m2 z2 X2 b) (h1 : 0 ≤ X1) (h2 : 0 ≤ X2) (w1 : 0 ≤ z1) (w2 : 0 ≤ z2) :
    Acc M (max m1 m2 + 1) (z1 + z2) (X1 + X2) (M.add_rn a b) ∧ ((M.add_rn a b).IsFin → a.IsFin ∧ b.IsFin) := by
  refine ⟨⟨nonNegOrInf_add_rn M ha.1 hb.1, fun f => ?_⟩, fun f => add_rn_isFin_args M f⟩
  have hab := add_rn_isFin_args M f
  have va := (ha.mono (le_max_left m1 m2) h1).2 hab.1
  have vb := (hb.mono (le_max_right m1 m2) h2).2 hab.2
  have st := one_sub_mul_le_add_rn M f (add_nonneg (ha.1.2 hab.1) (hb.1.2 hab.2))
  refine le_trans ?_ st
  have h4 := mul_le_mul_of_nonneg_left (add_le_add va vb) one_sub_u_nonneg
  refine le_trans ?_ h4
  have hz : 0 ≤ (z1 + z2) * etaMin := mul_nonneg (add_nonneg w1 w2) etaMin_pos.le
  have h5 : (1 - u) * ((z1 + z2) * etaMin) ≤ (z1 + z2) * etaMin :=
    mul_le_of_le_one_left hz (by linarith [u_nonneg])
  rw [pow_succ']
  nlinarith

/-- A loop `acc += t` from 0, the term `t` of the step `a` standing for `X a`. -/
lemma acc_fold (M : ArithModel) {α : Type} (l : List α) (step : Float64Val → α → Prog Float64Val) (D : ℕ)
    (z X : α → ℝ) (Good : α → Prop) (hz : ∀ a, 0 ≤ z a) (hX : ∀ a, 0 ≤ X a)
    (hstep : ∀ acc, ∀ a ∈ l, ∀ r ∈ step acc a, ∃ t, Acc M D (z a) (X a) t ∧ (t.IsFin → Good a) ∧ r = M.add_rn acc t)
    {r : Float64Val} (hr : r ∈ l.foldlM step float64Zero) :
    Acc M (D + l.length) (l.map z).sum (l.map X).sum r ∧ (r.IsFin → ∀ a ∈ l, Good a) := by
  refine Prog.foldlM_inv (fun l₁ t => Acc M (D + l₁.length) (l₁.map z).sum (l₁.map X).sum t ∧
    (t.IsFin → ∀ a ∈ l₁, Good a)) l float64Zero r ?_ ?_ hr
  · intro l₁ x l₂ t t' hl hI ht'
    obtain ⟨s, hs, hg, rfl⟩ := hstep t x (by rw [hl]; simp) t' ht'
    have pX : 0 ≤ (l₁.map X).sum := List.sum_nonneg fun y hy => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hy; exact hX a
    have pz : 0 ≤ (l₁.map z).sum := List.sum_nonneg fun y hy => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hy; exact hz a
    obtain ⟨h1, h2⟩ := acc_add M hI.1 hs pX (hX x) pz (hz x)
    refine ⟨?_, fun f a ha => ?_⟩
    · have e : max (D + l₁.length) D + 1 = D + (l₁ ++ [x]).length := by
        rw [List.length_append, List.length_singleton]; omega
      rw [e] at h1
      simpa [List.map_append, List.sum_append] using h1
    · rcases List.mem_append.1 ha with ha | ha
      · exact hI.2 (h2 f).1 a ha
      · rw [List.mem_singleton.1 ha]; exact hg (h2 f).2
  · exact ⟨by simpa using (acc_zero M).mono (Nat.zero_le D) le_rfl, fun _ a ha => by simp at ha⟩

/-- `(1-u)^m (1+(m+1)u)^2 ≥ 1` for small `m u`. -/
lemma one_le_factor {m : ℕ} (hm : (m : ℝ) * u ≤ 1 / 1000) : 1 ≤ (1 - u) ^ m * (1 + (m + 1) * u) ^ 2 := by
  have u0 := u_nonneg
  have b := bernoulli_one_sub_u m
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have u1 : u ≤ 1 / 1000 := by unfold u; norm_num
  have h1 : 1 + 2 * ((m : ℝ) + 1) * u ≤ (1 + (m + 1) * u) ^ 2 := by nlinarith [sq_nonneg (((m : ℝ) + 1) * u)]
  have h2 : 1 ≤ (1 - (m : ℝ) * u) * (1 + 2 * ((m : ℝ) + 1) * u) := by
    have : (m : ℝ) * u * ((m + 1) * u) ≤ 1 / 1000 * ((m + 1) * u) :=
      mul_le_mul_of_nonneg_right hm (by positivity)
    nlinarith [mul_nonneg m0 u0]
  exact h2.trans (mul_le_mul b h1 (by positivity) (pow_nonneg one_sub_u_nonneg _))

/-- The last form of `row_square`: the root of the exact sum against the root of the stored one. -/
lemma Acc.sqrt_le {M m z X s} (h : Acc M m z X s) (f : s.IsFin) (hX : 0 ≤ X) (hz : 0 ≤ z)
    (hm : (m : ℝ) * u ≤ 1 / 1000) :
    Real.sqrt X ≤ (1 + (m + 1) * u) * Real.sqrt s.val + 101 / 100 * Real.sqrt (z * etaMin) := by
  have u0 := u_nonneg
  have u1 : u ≤ 1 / 1000 := by unfold u; norm_num
  set c : ℝ := 1 + (m + 1) * u with hc
  have c0 : 0 ≤ c := by positivity
  have c1 : c ≤ 101 / 100 := by rw [hc]; nlinarith
  have s0 : 0 ≤ s.val := h.1.2 f
  have ze : 0 ≤ z * etaMin := mul_nonneg hz etaMin_pos.le
  have h1 : (1 - u) ^ m * X ≤ s.val + z * etaMin := by linarith [h.2 f]
  have h2 : X ≤ c ^ 2 * (s.val + z * etaMin) := by
    calc X ≤ ((1 - u) ^ m * c ^ 2) * X := le_mul_of_one_le_left hX (one_le_factor hm)
      _ = c ^ 2 * ((1 - u) ^ m * X) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (sq_nonneg c)
  have h3 : Real.sqrt (s.val + z * etaMin) ≤ Real.sqrt s.val + Real.sqrt (z * etaMin) := by
    rw [Real.sqrt_le_left (by positivity), add_sq, Real.sq_sqrt s0, Real.sq_sqrt ze]
    nlinarith [mul_nonneg (Real.sqrt_nonneg s.val) (Real.sqrt_nonneg (z * etaMin))]
  calc Real.sqrt X ≤ Real.sqrt (c ^ 2 * (s.val + z * etaMin)) := Real.sqrt_le_sqrt h2
    _ = c * Real.sqrt (s.val + z * etaMin) := by rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq c0]
    _ ≤ c * (Real.sqrt s.val + Real.sqrt (z * etaMin)) := mul_le_mul_of_nonneg_left h3 c0
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right c1 (Real.sqrt_nonneg _))

/-! ## `row_square`, lines 293-296 -/

/-- `row_square`: the rounded squares of each row and their sum in an unknown order. -/
noncomputable irreducible_def row_square (M : ArithModel) {m n : ℕ} (rows : Fin m → Fin n → Float64Val) :
    Prog (Fin m → Float64Val) :=
  Prog.each fun i => Assume.torch.sum M fun k => M.mul_rn (rows i k) (rows i k)

theorem row_square.exists_result (M : ArithModel) {m n : ℕ} (rows : Fin m → Fin n → Float64Val) :
    ∃ r, r ∈ row_square M rows := by
  rw [row_square_def]
  exact Prog.exists_each fun _ => Assume.torch.exists_sum M _

/-- What the callers use: the sum of squares as an `Acc`, and the squares are finite if it is. -/
lemma row_square.acc (M : ArithModel) {m n : ℕ} {rows : Fin m → Fin n → Float64Val} {s : Fin m → Float64Val}
    (result : s ∈ row_square M rows) (i : Fin m) :
    Acc M n (n / 2) (∑ k, (rows i k).val ^ 2) (s i) ∧
      ((s i).IsFin → ∀ k, (M.mul_rn (rows i k) (rows i k)).IsFin) := by
  rw [row_square_def] at result
  have h := acc_sum M (m := 1) (z := fun _ => 1 / 2) (X := fun k => (rows i k).val ^ 2) (result i)
    (fun k => acc_square M (rows i k)) (fun _ => by norm_num)
  refine ⟨?_, h.2⟩
  have hz : ∑ _k : Fin n, (1 / 2 : ℝ) = n / 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [hz] at h
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    refine ⟨h.1.1, fun f => ?_⟩
    have := h.1.1.2 f
    simpa using this
  · have e : 1 + (n - 1) = n := by omega
    rw [e] at h
    exact h.1

private lemma tree_upper (M : ArithModel) (T : SumTree) (hl : ∀ v ∈ T.leafVals, NonNegOrInf v) :
    NonNegOrInf (T.evalRN M) ∧ 1 ≤ T.leafVals.length ∧ ((T.evalRN M).IsFin →
      0 ≤ (T.leafVals.map Float64Val.val).sum ∧
      (T.evalRN M).val ≤ (1 + u) ^ (T.leafVals.length - 1) * (T.leafVals.map Float64Val.val).sum) := by
  induction T with
  | leaf v =>
    have h := hl v (by simp [SumTree.leafVals])
    exact ⟨h, by simp [SumTree.leafVals],
      fun hf => by simpa [SumTree.leafVals, SumTree.evalRN] using h.2 hf⟩
  | add t1 t2 ih1 ih2 =>
    obtain ⟨a1, b1, c1⟩ := ih1 fun v hv => hl v (by simp [SumTree.leafVals, hv])
    obtain ⟨a2, b2, c2⟩ := ih2 fun v hv => hl v (by simp [SumTree.leafVals, hv])
    refine ⟨nonNegOrInf_add_rn M a1 a2, by simp [SumTree.leafVals]; omega, fun hf => ?_⟩
    have hab := add_rn_isFin_args M hf
    obtain ⟨e1, f1⟩ := c1 hab.1
    obtain ⟨e2, f2⟩ := c2 hab.2
    have hstep : (M.add_rn (t1.evalRN M) (t2.evalRN M)).val ≤ (1 + u) * ((t1.evalRN M).val + (t2.evalRN M).val) := by
      rw [add_rn_val M hf]
      exact rn_add_le M (isFloat64Unbounded_val hab.1) (isFloat64Unbounded_val hab.2)
        (add_nonneg (a1.2 hab.1) (a2.2 hab.2))
    simp only [SumTree.leafVals, List.map_append, List.sum_append, List.length_append]
    refine ⟨add_nonneg e1 e2, le_trans hstep ?_⟩
    have hs : t1.leafVals.length + t2.leafVals.length - 1 = (t1.leafVals.length + t2.leafVals.length - 2) + 1 := by omega
    have one : (1 : ℝ) ≤ 1 + u := by linarith [u_nonneg]
    have g1 := le_trans f1 (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one (show t1.leafVals.length - 1 ≤
      t1.leafVals.length + t2.leafVals.length - 2 by omega)) e1)
    have g2 := le_trans f2 (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one (show t2.leafVals.length - 1 ≤
      t1.leafVals.length + t2.leafVals.length - 2 by omega)) e2)
    rw [hs, pow_succ', mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [mul_add]
    exact add_le_add g1 g2

private lemma sum_upper (M : ArithModel) {n : ℕ} {x : Fin n → Float64Val} {r : Float64Val}
    (h : r ∈ Assume.torch.sum M x) (hx : ∀ i, NonNegOrInf (x i)) (hf : r.IsFin) :
    r.val ≤ (1 + u) ^ (n - 1) * ∑ i, (x i).val := by
  rcases h with h | ⟨rfl, rfl⟩
  · obtain ⟨T, hp, rfl⟩ := h
    have ht := tree_upper M T fun v hv => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (hp.mem_iff.1 hv); exact hx i
    have hlen : T.leafVals.length = n := by rw [hp.length_eq, List.length_ofFn]
    have hsum : (T.leafVals.map Float64Val.val).sum = ∑ i, (x i).val := by
      rw [(hp.map _).sum_eq, List.map_ofFn, List.sum_ofFn]; rfl
    have := (ht.2.2 hf).2
    rwa [hlen, hsum] at this
  · simp [float64Zero, Float64Val.val]

/-- `row_square`. `s ≥ 0`, or `+∞`, or not a number. A finite `s` has finite entries, is the sum of the squares up to the
rounding, and gives the length of the row. `small`: the row is shorter than `2·10^8` (callers, `box.md`). -/
theorem row_square.contract (M : ArithModel) {m n : ℕ} {rows : Fin m → Fin n → Float64Val} {s : Fin m → Float64Val}
    (result : s ∈ row_square M rows) (small : n ≤ 2 * 10 ^ 8) (i : Fin m) :
    NonNegOrInf (s i) ∧ ((s i).IsFin → (∀ k, (rows i k).IsFin) ∧
      |(s i).val - ∑ k, (rows i k).val ^ 2| ≤
        ((1 + u) ^ n - 1) * ∑ k, (rows i k).val ^ 2 + 101 / 100 * n * 2 ^ (-1075 : ℤ) ∧
      l2 (fun k => (rows i k).val) ≤
        (1 + (n + 1) * u) * Real.sqrt (s i).val + Real.sqrt n * 2 ^ (-537 : ℤ)) := by
  obtain ⟨hacc, hsq⟩ := row_square.acc M result i
  refine ⟨hacc.1, fun f => ?_⟩
  have u0 := u_nonneg
  have nR : (n : ℝ) ≤ 2 * 10 ^ 8 := by exact_mod_cast small
  have nu : (n : ℝ) * u ≤ 1 / 1000 := le_trans (mul_le_mul_of_nonneg_right nR u0) (by unfold u; norm_num)
  set X := ∑ k, (rows i k).val ^ 2 with hX
  have X0 : 0 ≤ X := Finset.sum_nonneg fun k _ => sq_nonneg _
  have fin : ∀ k, (rows i k).IsFin := fun k => (mul_rn_isFin_args M (hsq f k)).1
  have e1075 : etaMin / 2 = (2 : ℝ) ^ (-1075 : ℤ) := by
    rw [etaMin, show (-1074 : ℤ) = -1075 + 1 by norm_num, zpow_add_one₀ two_ne_zero]; ring
  have res := result
  rw [row_square_def] at res
  have up := sum_upper M (res i) (fun k => nonNegOrInf_sq M (rows i k)) f
  have sq_up : ∑ k, (M.mul_rn (rows i k) (rows i k)).val ≤ (1 + u) * X + n * (etaMin / 2) := by
    have : ∀ k, (M.mul_rn (rows i k) (rows i k)).val ≤ (1 + u) * (rows i k).val ^ 2 + etaMin / 2 := fun k => by
      rw [mul_rn_val M (hsq f k), ← sq]; exact rn_le M _ (sq_nonneg _)
    refine (Finset.sum_le_sum fun k _ => this k).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have pow101 : (1 + u) ^ (n - 1) ≤ 101 / 100 := by
    have h1 : ((n - 1 : ℕ) : ℝ) * u ≤ 1 / 1000 :=
      le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n 1) u0) nu
    have := one_add_u_pow_le (n - 1) (h1.trans (by norm_num))
    linarith
  have bern_lo : 1 - (n : ℝ) * u ≤ (1 - u) ^ n := bernoulli_one_sub_u n
  have bern_hi : 1 + (n : ℝ) * u ≤ (1 + u) ^ n := one_add_mul_le_pow (by linarith) n
  have low : (1 - u) ^ n * X - n / 2 * etaMin ≤ (s i).val := hacc.2 f
  have nη : 0 ≤ (n : ℝ) * (etaMin / 2) := mul_nonneg (Nat.cast_nonneg _) (by linarith [etaMin_pos])
  have high : (s i).val ≤ (1 + u) ^ n * X + 101 / 100 * (n * (etaMin / 2)) := by
    have h1 := up.trans (mul_le_mul_of_nonneg_left sq_up (pow_nonneg (by linarith) (n - 1)))
    rcases Nat.eq_zero_or_pos n with hn | hn
    · have X00 : X = 0 := by
        rw [hX]; subst hn; simp
      rw [X00] at h1 ⊢
      simp only [hn, CharP.cast_eq_zero, zero_mul, mul_zero, add_zero] at h1 ⊢
      exact h1
    · have e : (1 + u) ^ (n - 1) * (1 + u) = (1 + u) ^ n := by
        rw [← pow_succ]; congr 1; omega
      have h2 := mul_le_mul_of_nonneg_right pow101 nη
      have h3 : (1 + u) ^ (n - 1) * ((1 + u) * X + n * (etaMin / 2))
          = (1 + u) ^ n * X + (1 + u) ^ (n - 1) * (n * (etaMin / 2)) := by rw [← e]; ring
      linarith
  refine ⟨fin, ?_, ?_⟩
  · rw [← e1075, abs_le]
    have h2 : (2 - (1 + u) ^ n) * X ≤ (1 - u) ^ n * X :=
      mul_le_mul_of_nonneg_right (by linarith) X0
    have e3 : (n : ℝ) / 2 * etaMin = n * (etaMin / 2) := by ring
    constructor <;> nlinarith
  · have h := hacc.sqrt_le f X0 (by positivity) nu
    have e : l2 (fun k => (rows i k).val) = Real.sqrt X := rfl
    rw [e]
    refine h.trans (add_le_add le_rfl ?_)
    have h1 : Real.sqrt (n / 2 * etaMin) = Real.sqrt n * Real.sqrt (1 / 2) * 2 ^ (-537 : ℤ) := by
      rw [show (n : ℝ) / 2 * etaMin = n * (1 / 2) * etaMin by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (Nat.cast_nonneg _), sqrt_etaMin]
    have h2 : Real.sqrt (1 / 2) ≤ 100 / 101 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    rw [h1]
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ Real.sqrt n * 2 ^ (-537 : ℤ) by positivity)
    nlinarith [h3]

/-! ## `upper_end`, lines 302-305 -/

/-- `upper_end`: `max(h, 0) + |l|`, then `+ r`, then times `1 + 2^-50`, each rounded once. The maximum hands on "not a
number" (`Assumptions.md`, section 8, L6). -/
noncomputable def upper_end (M : ArithModel) (b : RealBall) : Float64Val :=
  M.mul_rn (M.add_rn (M.add_rn (fmaxZero b.hi) b.lo.abs) b.rad) float64OneAddPow2Neg50

private lemma fmaxZero_fin {h : Float64Val} (f : (fmaxZero h).IsFin) :
    (fmaxZero h).val = max h.val 0 ∧ (h.IsFin ∨ h = .negInf) := by
  cases h with
  | finite v hv =>
    refine ⟨?_, Or.inl trivial⟩
    simp only [fmaxZero, fmaxNaN, float64Zero]
    split_ifs with c
    · simp only [Float64Val.val]; exact (max_eq_right c).symm
    · simp only [Float64Val.val]; exact (max_eq_left (le_of_lt (not_le.1 c))).symm
  | posInf => simp [fmaxZero, fmaxNaN, float64Zero, Float64Val.IsFin] at f
  | nan => simp [fmaxZero, fmaxNaN, float64Zero, Float64Val.IsFin] at f
  | negInf =>
    refine ⟨?_, Or.inr rfl⟩
    simp [fmaxZero, fmaxNaN, float64Zero, Float64Val.val]

/-- `upper_end`: the five conclusions of the page. `p` is `max(h,0) + |l| + r`. The last part: a ball with `h = -∞` and
finite `l`, `r` gives a finite number if `|l| + r ≤ 2^1023` (without a bound the sum can overflow). -/
theorem upper_end.contract (M : ArithModel) (b : RealBall) (x : ℝ) (encloses : Encloses b x) :
    let v := upper_end M b
    let p := max b.hi.val 0 + |b.lo.val| + b.rad.val
    NonNegOrInf v ∧
    (v.IsFin → max x 0 ≤ v.val ∧ b.rad.val ≤ v.val ∧ v.val ≤ (1 + 12 * u) * p + 2 ^ (-1073 : ℤ) ∧
      ((2 : ℝ) ^ (-1022 : ℤ) ≤ p → (1 + 4 * u) * max x 0 ≤ v.val)) ∧
    ((¬ b.lo.IsFin ∨ ¬ b.rad.IsFin ∨ b.hi = .posInf) → ¬ v.IsFin) ∧
    (b.hi = .negInf → b.lo.IsFin → b.rad.IsFin → |b.lo.val| + b.rad.val ≤ 2 ^ (1023 : ℤ) → v.IsFin) := by
  intro v p
  have u0 := u_nonneg
  have c50 : float64OneAddPow2Neg50.IsFin := trivial
  have c50v : float64OneAddPow2Neg50.val = 1 + 8 * u := by
    change (1 : ℝ) + 2 ^ (-50 : ℤ) = 1 + 8 * u
    unfold u; norm_num
  -- what a finite result says about the words
  have words : v.IsFin → (M.add_rn (M.add_rn (fmaxZero b.hi) b.lo.abs) b.rad).IsFin ∧
      (M.add_rn (fmaxZero b.hi) b.lo.abs).IsFin ∧ b.rad.IsFin ∧ (fmaxZero b.hi).IsFin ∧ b.lo.IsFin := by
    intro f
    have h2 := (mul_rn_isFin_args M f).1
    have h1 := add_rn_isFin_args M h2
    have h0 := add_rn_isFin_args M h1.1
    exact ⟨h2, h1.1, h1.2, h0.1, isFin_abs_iff.1 h0.2⟩
  have main : v.IsFin → 0 ≤ v.val ∧ max x 0 ≤ v.val ∧ b.rad.val ≤ v.val ∧
      v.val ≤ (1 + 12 * u) * p + 2 ^ (-1073 : ℤ) ∧
      ((2 : ℝ) ^ (-1022 : ℤ) ≤ p → (1 + 4 * u) * max x 0 ≤ v.val) := by
    intro f
    obtain ⟨f2, f1, fr, fm, fl⟩ := words f
    obtain ⟨mv, hh⟩ := fmaxZero_fin fm
    have r0 : 0 ≤ b.rad.val := encloses.1.2 fr
    have fa : b.lo.abs.IsFin := isFin_abs_iff.2 fl
    have m0 : 0 ≤ (fmaxZero b.hi).val := by rw [mv]; exact le_max_right _ _
    have l0 : 0 ≤ |b.lo.val| := abs_nonneg _
    have hp : p = (fmaxZero b.hi).val + |b.lo.val| + b.rad.val := by rw [mv]
    have p0 : 0 ≤ p := by rw [hp]; positivity
    have xp : x ≤ p := by
      rcases hh with hh | hh
      · have e := encloses.finite fr hh
        have h1 := (abs_le.mp e.2.2).2
        have h2 : b.hi.val ≤ max b.hi.val 0 := le_max_left _ _
        have h3 : b.lo.val ≤ |b.lo.val| := le_abs_self _
        change x ≤ max b.hi.val 0 + |b.lo.val| + b.rad.val
        linarith
      · have w := encloses.2
        obtain ⟨hi, lo, rad⟩ := b
        obtain ⟨r, hr, e1⟩ := exists_finite_of_isFin fr
        obtain ⟨l, hl, e2⟩ := exists_finite_of_isFin fl
        simp only at e1 e2 hh
        subst e1 e2 hh
        simp only [WideValidReal] at w
        refine w.2.trans ?_
        change r ≤ max (0 : ℝ) 0 + |l| + r
        rw [max_self]
        have := abs_nonneg l
        linarith
    have v1 : (M.add_rn (fmaxZero b.hi) b.lo.abs).val = M.rn ((fmaxZero b.hi).val + |b.lo.val|) := by
      rw [add_rn_val M f1, val_abs]
    have v2 : (M.add_rn (M.add_rn (fmaxZero b.hi) b.lo.abs) b.rad).val
        = M.rn ((M.add_rn (fmaxZero b.hi) b.lo.abs).val + b.rad.val) := add_rn_val M f2
    have v3 : v.val = M.rn ((M.add_rn (M.add_rn (fmaxZero b.hi) b.lo.abs) b.rad).val * (1 + 8 * u)) := by
      change (M.mul_rn _ _).val = _
      rw [mul_rn_val M f, c50v]
    set s1 := (M.add_rn (fmaxZero b.hi) b.lo.abs).val with hs1
    set s2 := (M.add_rn (M.add_rn (fmaxZero b.hi) b.lo.abs) b.rad).val with hs2
    have s10 : 0 ≤ s1 := by rw [v1]; exact rn_nonneg M (add_nonneg m0 l0)
    have s2r : b.rad.val ≤ s2 := by
      rw [v2]; exact le_rn_of_le M (isFloat64Unbounded_val fr) (by linarith)
    have s20 : 0 ≤ s2 := le_trans r0 s2r
    have vs : s2 ≤ v.val := by
      rw [v3]
      exact le_rn_of_le M (isFloat64Unbounded_val f2) (le_mul_of_one_le_right s20 (by linarith))
    have um : IsFloat64Unbounded (fmaxZero b.hi).val := isFloat64Unbounded_val fm
    have ul : IsFloat64Unbounded |b.lo.val| := by
      have := isFloat64Unbounded_val fa; rwa [val_abs] at this
    have ur : IsFloat64Unbounded b.rad.val := isFloat64Unbounded_val fr
    have us1 : IsFloat64Unbounded s1 := isFloat64Unbounded_val f1
    have upper : v.val ≤ (1 + 12 * u) * p + 2 ^ (-1073 : ℤ) := by
      have a1 : s1 ≤ (1 + u) * ((fmaxZero b.hi).val + |b.lo.val|) := by
        rw [v1]; exact rn_add_le M um ul (add_nonneg m0 l0)
      have a2 : s2 ≤ (1 + u) * (s1 + b.rad.val) := by
        rw [v2]; exact rn_add_le M us1 ur (add_nonneg s10 r0)
      have a3 : v.val ≤ (1 + u) * (s2 * (1 + 8 * u)) + etaMin / 2 := by
        rw [v3]; exact rn_le M _ (mul_nonneg s20 (by linarith))
      have a4 : s2 ≤ (1 + u) ^ 2 * p := by
        have : s1 + b.rad.val ≤ (1 + u) * p := by
          rw [hp]; nlinarith [mul_nonneg u0 r0]
        calc s2 ≤ (1 + u) * (s1 + b.rad.val) := a2
          _ ≤ (1 + u) * ((1 + u) * p) := mul_le_mul_of_nonneg_left this (by linarith)
          _ = (1 + u) ^ 2 * p := by ring
      have a5 : (1 + u) * (s2 * (1 + 8 * u)) ≤ ((1 + u) ^ 3 * (1 + 8 * u)) * p := by
        have h1 := mul_le_mul_of_nonneg_right a4 (show 0 ≤ (1 + 8 * u) * (1 + u) by positivity)
        nlinarith [h1]
      have a6 : (1 + u) ^ 3 * (1 + 8 * u) ≤ 1 + 12 * u := by unfold u; norm_num
      have a7 : etaMin / 2 ≤ (2 : ℝ) ^ (-1073 : ℤ) := by
        have e : (2 : ℝ) ^ (-1073 : ℤ) = etaMin * 2 := by
          rw [etaMin, show (-1073 : ℤ) = -1074 + 1 by norm_num, pow2_add, zpow_one]
        rw [e]; linarith [etaMin_pos]
      have := mul_le_mul_of_nonneg_right a6 p0
      linarith
    have large : (2 : ℝ) ^ (-1022 : ℤ) ≤ p → (1 + 4 * u) * max x 0 ≤ v.val := by
      intro hbig
      have a1 : (1 - u) * ((fmaxZero b.hi).val + |b.lo.val|) ≤ s1 := by
        rw [v1]; exact rn_add_ge M um ul (add_nonneg m0 l0)
      have a2 : (1 - u) * (s1 + b.rad.val) ≤ s2 := by
        rw [v2]; exact rn_add_ge M us1 ur (add_nonneg s10 r0)
      have one : 0 ≤ 1 - u := one_sub_u_nonneg
      have a4 : (1 - u) ^ 2 * p ≤ s2 := by
        have : (1 - u) * p ≤ s1 + b.rad.val := by
          rw [hp]; nlinarith [mul_nonneg u0 r0]
        calc (1 - u) ^ 2 * p = (1 - u) * ((1 - u) * p) := by ring
          _ ≤ (1 - u) * (s1 + b.rad.val) := mul_le_mul_of_nonneg_left this one
          _ ≤ s2 := a2
      have k1 : 1 ≤ (1 - u) ^ 2 * (1 + 8 * u) := by unfold u; norm_num
      have k2 : 1 + 4 * u ≤ (1 - u) ^ 3 * (1 + 8 * u) := by unfold u; norm_num
      have a5 : ((1 - u) ^ 2 * (1 + 8 * u)) * p ≤ s2 * (1 + 8 * u) := by
        have := mul_le_mul_of_nonneg_right a4 (show 0 ≤ 1 + 8 * u by positivity)
        nlinarith [this]
      have a6 : p ≤ s2 * (1 + 8 * u) := (le_mul_of_one_le_left p0 k1).trans a5
      have a7 : (1 - u) * (s2 * (1 + 8 * u)) ≤ v.val := by
        have h0 : 0 ≤ s2 * (1 + 8 * u) := mul_nonneg s20 (by linarith)
        have h1 := (abs_le.mp (rn_rel_err_of_ge M (x := s2 * (1 + 8 * u))
          (by rw [abs_of_nonneg h0]; exact hbig.trans a6))).1
        rw [abs_of_nonneg h0] at h1
        rw [v3]; linarith
      have a8 : ((1 - u) ^ 3 * (1 + 8 * u)) * p ≤ v.val := by
        have := mul_le_mul_of_nonneg_left a5 one
        nlinarith [this]
      have a9 := mul_le_mul_of_nonneg_right k2 p0
      have a10 : max x 0 ≤ p := max_le xp p0
      have a11 := mul_le_mul_of_nonneg_left a10 (show 0 ≤ 1 + 4 * u by positivity)
      linarith
    refine ⟨le_trans s20 vs, ?_, le_trans s2r vs, upper, large⟩
    rcases le_or_gt ((2 : ℝ) ^ (-1022 : ℤ)) p with hbig | hsmall
    · have := large hbig
      have : max x 0 ≤ (1 + 4 * u) * max x 0 := le_mul_of_one_le_left (le_max_right _ _) (by linarith)
      linarith
    · have e1 : s1 = (fmaxZero b.hi).val + |b.lo.val| := by
        rw [v1]
        refine rn_of_unbounded M (isFloat64Unbounded_add_of_small um ul ?_)
        rw [abs_of_nonneg (add_nonneg m0 l0)]
        exact lt_of_le_of_lt (by rw [hp]; linarith) hsmall
      have e2 : s2 = p := by
        have e3 : s1 + b.rad.val = p := by rw [e1, hp]
        rw [v2, e3]
        refine rn_of_unbounded M ?_
        rw [← e3]
        refine isFloat64Unbounded_add_of_small us1 ur ?_
        rw [e3, abs_of_nonneg p0]; exact hsmall
      exact max_le (xp.trans (e2 ▸ vs)) (le_trans s20 vs)
  refine ⟨?_, fun f => ?_, ?_, fun hn fl fr small => ?_⟩
  · refine ⟨fun e => ?_, fun f => (main f).1⟩
    have h2 : NonNegOrInf (fmaxZero b.hi) := by
      refine ⟨fun e' => ?_, fun f => by rw [(fmaxZero_fin f).1]; exact le_max_right _ _⟩
      revert e'
      cases b.hi with
      | finite v hv => simp only [fmaxZero, fmaxNaN, float64Zero]; split_ifs <;> simp
      | posInf => simp [fmaxZero, fmaxNaN, float64Zero]
      | nan => simp [fmaxZero, fmaxNaN, float64Zero]
      | negInf => simp [fmaxZero, fmaxNaN, float64Zero]
    have h3 : NonNegOrInf v := nonNegOrInf_mul_rn M
      (nonNegOrInf_add_rn M (nonNegOrInf_add_rn M h2 (nonNegOrInf_abs _)) encloses.1)
      (nonNegOrInf_of_fin c50 (by rw [c50v]; linarith))
    exact h3.1 e
  · exact (main f).2
  · rintro h f
    obtain ⟨-, -, fr, fm, fl⟩ := words f
    rcases h with h | h | h
    · exact h fl
    · exact h fr
    · rw [h] at fm; simp [fmaxZero, fmaxNaN, float64Zero, Float64Val.IsFin] at fm
  · have z : fmaxZero b.hi = float64Zero := by rw [hn]; simp [fmaxZero, fmaxNaN, float64Zero]
    have r0 : 0 ≤ b.rad.val := encloses.1.2 fr
    have top : IsFloat64Unbounded ((2 : ℝ) ^ (1023 : ℤ)) := isFloat64Unbounded_zpow (by norm_num)
    have ovf : (2 : ℝ) ^ (1023 : ℤ) * (1 + 8 * u) ≤ omegaMax := by
      have e1 : (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (52 : ℕ) * 2 ^ (971 : ℤ) := by
        rw [show (1023 : ℤ) = 52 + 971 by norm_num, zpow_add₀ (two_ne_zero' ℝ)]; norm_num
      have e2 : (2 : ℝ) ^ (1024 : ℤ) = 2 ^ (53 : ℕ) * 2 ^ (971 : ℤ) := by
        rw [show (1024 : ℤ) = 53 + 971 by norm_num, zpow_add₀ (two_ne_zero' ℝ)]; norm_num
      have e3 : u = 1 / 2 ^ (53 : ℕ) := by unfold u; norm_num
      have gen : ∀ P : ℝ, 0 ≤ P → 2 ^ (52 : ℕ) * P * (1 + 8 * (1 / 2 ^ (53 : ℕ))) ≤ 2 ^ (53 : ℕ) * P - P := by
        intro P h
        ring_nf
        linarith
      unfold omegaMax
      rw [e1, e2, e3]
      exact gen _ (zpow_nonneg zero_le_two _)
    have low : (2 : ℝ) ^ (1023 : ℤ) ≤ omegaMax :=
      le_trans (le_mul_of_one_le_right (zpow_nonneg zero_le_two _) (by linarith)) ovf
    have fa : b.lo.abs.IsFin := isFin_abs_iff.2 fl
    have al : IsFloat64Unbounded |b.lo.val| := by
      have := isFloat64Unbounded_val fa; rwa [val_abs] at this
    have s1 : abs ((0 : ℝ) + abs b.lo.val) ≤ 2 ^ (1023 : ℤ) := by
      rw [zero_add, abs_abs]; linarith
    have f1 : (M.add_rn float64Zero b.lo.abs).IsFin := by
      rw [add_rn_isFin_iff]
      refine ⟨trivial, fa, ?_⟩
      rw [val_float64Zero, val_abs]
      exact (abs_rn_le_of_abs_le M top s1).trans low
    have v1 : (M.add_rn float64Zero b.lo.abs).val = |b.lo.val| := by
      rw [add_rn_val M f1, val_float64Zero, val_abs, zero_add, rn_of_unbounded M al]
    have s2 : |(M.add_rn float64Zero b.lo.abs).val + b.rad.val| ≤ 2 ^ (1023 : ℤ) := by
      rw [v1, abs_of_nonneg (add_nonneg (abs_nonneg _) r0)]; exact small
    have f2 : (M.add_rn (M.add_rn float64Zero b.lo.abs) b.rad).IsFin := by
      rw [add_rn_isFin_iff]
      exact ⟨f1, fr, (abs_rn_le_of_abs_le M top s2).trans low⟩
    have v2 : |(M.add_rn (M.add_rn float64Zero b.lo.abs) b.rad).val| ≤ 2 ^ (1023 : ℤ) := by
      rw [add_rn_val M f2]; exact abs_rn_le_of_abs_le M top s2
    change (M.mul_rn (M.add_rn (M.add_rn (fmaxZero b.hi) b.lo.abs) b.rad) float64OneAddPow2Neg50).IsFin
    rw [z, mul_rn_isFin_iff]
    refine ⟨f2, c50, abs_rn_le_omegaMax M ?_⟩
    rw [c50v, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + 8 * u)]
    exact (mul_le_mul_of_nonneg_right v2 (by linarith)).trans ovf

/-! ## `cell_tangent`, lines 397-398 and 471-473: root weights, Gram rows and their error length -/

/-- `root_w[c > 0]`: the weights `W⁺` for the component 0, `W⁺ q̂` for the components 1 and 2. -/
def side (c : Fin 3) : Fin 2 := if c = 0 then 0 else 1

/-- `cell_tangent`, the step of the Gram rows for one tangent. `K` pieces of nodes, piece `k` with `size k` nodes; `nS`
samples; `C` components that are present, component number `slot c`. `W` are the two balls of the weights, `y` the balls
of the components at the samples. Result: the root weights (line 398), the rows (471) and the error length (472-473, and
the root at 489). The quotient of line 398 is an array divided by a number of Python (L5). -/
noncomputable irreducible_def cell_tangent (M : ArithModel) {K C nS : ℕ} {size : Fin K → ℕ} (slot : Fin C → Fin 3)
    (W : Fin 2 → (k : Fin K) → Fin (size k) → RealBall)
    (y : (k : Fin K) → Fin C → Fin (size k) → Fin nS → RealBall) :
    Prog ((Fin 2 → (k : Fin K) → Fin (size k) → Float64Val) ×
      ((k : Fin K) → Fin C → Fin (size k) → Fin nS → Float64Val) × Float64Val) := do
  let root ← Prog.each fun w => Prog.each fun k => Prog.each fun ν => do
    let q ← torch_div_number M (upper_end M (W w k ν)) (lit M nS)
    pure (M.mul_rn (M.sqrt_rn q) float64OneAddPow2Neg50)
  let f := fun k c ν s => M.mul_rn (y k c ν s).hi (root (side (slot c)) k ν)
  let t := fun k c ν s => M.mul_rn
    (M.add_rn (M.add_rn (y k c ν s).lo.abs (y k c ν s).rad) (M.mul_rn (y k c ν s).hi.abs (lit M (2 ^ (-52 : ℤ)))))
    (root (side (slot c)) k ν)
  let e2 ← ((List.finRange K).product (List.finRange C)).foldlM (fun acc p => do
    let s ← row_square M (t p.1 p.2)
    let total ← Assume.torch.sum M s
    pure (M.add_rn acc total)) float64Zero
  pure (root, f, M.sqrt_rn e2)

theorem cell_tangent.exists_result (M : ArithModel) {K C nS : ℕ} {size : Fin K → ℕ} (slot : Fin C → Fin 3)
    (W : Fin 2 → (k : Fin K) → Fin (size k) → RealBall)
    (y : (k : Fin K) → Fin C → Fin (size k) → Fin nS → RealBall) : ∃ r, r ∈ cell_tangent M slot W y := by
  rw [cell_tangent_def]
  refine Prog.exists_bind (Prog.exists_each fun _ => Prog.exists_each fun _ => Prog.exists_each fun _ =>
    Prog.exists_bind (torch_div_number.exists_result M _ _) fun _ _ => Prog.exists_pure _) fun root _ => ?_
  refine Prog.exists_bind ?_ fun _ _ => Prog.exists_pure _
  generalize (float64Zero : Float64Val) = a
  generalize (List.finRange K).product (List.finRange C) = l
  induction l generalizing a with
  | nil => exact Prog.exists_pure _
  | cons x l ih =>
    rw [List.foldlM_cons]
    refine Prog.exists_bind ?_ fun b _ => ih b
    exact Prog.exists_bind (row_square.exists_result M _) fun _ _ =>
      Prog.exists_bind (Assume.torch.exists_sum M _) fun _ _ => Prog.exists_pure _

/-- A root weight: `s² ≥ w / nS`, and `0 ≤ s ≤ 2^513`. -/
private lemma root_bound (M : ArithModel) {b : RealBall} {w : ℝ} {nS : ℕ} {q : Float64Val} (hn : 0 < nS)
    (hn' : nS < 2 ^ 18) (w0 : 0 ≤ w) (enc : Encloses b w)
    (floor : b.rad.IsFin → (2 : ℝ) ^ (-1000 : ℤ) ≤ b.rad.val)
    (hq : q ∈ torch_div_number M (upper_end M b) (lit M nS))
    (f : (M.mul_rn (M.sqrt_rn q) float64OneAddPow2Neg50).IsFin) :
    let s := (M.mul_rn (M.sqrt_rn q) float64OneAddPow2Neg50).val
    0 ≤ s ∧ w / nS ≤ s ^ 2 ∧ s ≤ 2 ^ (513 : ℤ) := by
  intro s
  have u0 := u_nonneg
  have nR : (0 : ℝ) < nS := by exact_mod_cast hn
  have nR' : (nS : ℝ) ≤ 2 ^ 18 := by exact_mod_cast hn'.le
  have c50v : float64OneAddPow2Neg50.val = 1 + 8 * u := by
    change (1 : ℝ) + 2 ^ (-50 : ℤ) = 1 + 8 * u
    unfold u; norm_num
  have hs := mul_rn_isFin_args M f
  have hz := hs.1
  have hqf := sqrt_rn_isFin_args M hz
  obtain ⟨lf, lv⟩ := lit_exact M (x := (nS : ℝ)) (isFloat64_natCast (by omega))
  -- the quotient
  have div : (upper_end M b).IsFin ∧
      |q.val - (upper_end M b).val / nS| ≤ (2 * u + u ^ 2) * |(upper_end M b).val / nS| + etaMin := by
    have hb0 : (lit M (nS : ℝ)).val ≠ 0 := by rw [lv]; exact nR.ne'
    rcases hq with rfl | rfl
    · have h1 := mul_rn_isFin_args M hqf.1
      have h2 := div_rn_val M (a := float64One) trivial lf h1.2
      refine ⟨h1.1, ?_⟩
      have h3 := mul_rn_abs_err M hqf.1
      have one : float64One.val = 1 := rfl
      rw [h2, lv, one] at h3
      have ni : (2 : ℝ) ^ (-1022 : ℤ) ≤ |(1 : ℝ) / nS| := by
        rw [abs_of_pos (by positivity)]
        refine le_trans ?_ (one_div_le_one_div_of_le nR nR')
        exact (pow2_le (show (-1022 : ℤ) ≤ -18 by norm_num)).trans (by norm_num)
      have h4 := rn_rel_err_of_ge M ni
      set ρ := M.rn (1 / (nS : ℝ)) with hρ
      set x := (upper_end M b).val with hx
      rw [abs_of_pos (show (0 : ℝ) < 1 / nS by positivity)] at h4
      have h5 : |x * ρ - x / nS| ≤ u * |x / nS| := by
        have e : x * ρ - x / nS = x * (ρ - 1 / nS) := by ring
        rw [e, abs_mul]
        refine (mul_le_mul_of_nonneg_left h4 (abs_nonneg _)).trans_eq ?_
        rw [abs_div, abs_of_pos nR]; ring
      have h6 : |x * ρ| ≤ (1 + u) * |x / nS| := by
        have := abs_sub_abs_le_abs_sub (x * ρ) (x / nS)
        linarith
      have h7 := mul_le_mul_of_nonneg_left h6 u0
      have h8 := abs_sub_le (M.mul_rn (upper_end M b) (M.div_rn float64One (lit M nS))).val (x * ρ) (x / nS)
      have e0 := etaMin_pos
      nlinarith [h3, h5, h7, h8]
    · have h1 := div_rn_isFin_left M hqf.1
      refine ⟨h1, ?_⟩
      rw [div_rn_val M h1 lf hqf.1, lv]
      have h3 := abs_rn_sub_le M ((upper_end M b).val / nS)
      have h4 : u * |(upper_end M b).val / nS| ≤ (2 * u + u ^ 2) * |(upper_end M b).val / nS| :=
        mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg u]) (abs_nonneg _)
      have := etaMin_pos
      linarith
  obtain ⟨vf, dq⟩ := div
  obtain ⟨-, hv, -⟩ := upper_end.contract M b w enc
  obtain ⟨-, vr, -, vlarge⟩ := hv vf
  have rf : b.rad.IsFin := by
    have h2 := (mul_rn_isFin_args M (show (M.mul_rn _ _).IsFin from vf)).1
    exact (add_rn_isFin_args M h2).2
  set v := (upper_end M b).val with hvdef
  have flo := floor rf
  have big : (2 : ℝ) ^ (-1022 : ℤ) ≤ max b.hi.val 0 + |b.lo.val| + b.rad.val := by
    have h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-1000 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
    have h2 := le_max_right b.hi.val 0
    have h3 := abs_nonneg b.lo.val
    linarith
  have v4 : (1 + 4 * u) * w ≤ v := by
    have := vlarge big; rwa [max_eq_left w0] at this
  have vmin : (2 : ℝ) ^ (-1000 : ℤ) ≤ v := flo.trans vr
  have v0 : 0 < v := lt_of_lt_of_le (by positivity) vmin
  have vn : (2 : ℝ) ^ (-1018 : ℤ) ≤ v / nS := by
    rw [le_div_iff₀ nR]
    refine le_trans (mul_le_mul_of_nonneg_left nR' (by positivity)) (le_trans (le_of_eq ?_) vmin)
    rw [show (2 : ℝ) ^ 18 = 2 ^ (18 : ℤ) by norm_num, ← pow2_add]; norm_num
  have vn0 : 0 < v / nS := div_pos v0 nR
  rw [abs_of_pos vn0] at dq
  have eta_small : etaMin ≤ u / 8 * (v / nS) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left vn (div_nonneg u0 (by norm_num)))
    have e : u / 8 = (2 : ℝ) ^ (-56 : ℤ) := by unfold u; norm_num
    rw [e, ← pow2_add]; exact pow2_le (by norm_num)
  have q_lo : (1 - 22 / 10 * u) * (v / nS) ≤ q.val := by
    have h1 := (abs_le.mp dq).1
    have h2 : (2 * u + u ^ 2) * (v / nS) + etaMin ≤ 22 / 10 * u * (v / nS) := by
      have h3 : 2 * u + u ^ 2 + u / 8 ≤ 22 / 10 * u := by unfold u; norm_num
      have := mul_le_mul_of_nonneg_right h3 vn0.le
      linarith
    linarith
  have q0 : 0 ≤ q.val := hqf.2
  have q_big : (2 : ℝ) ^ (-1020 : ℤ) ≤ q.val := by
    refine le_trans ?_ q_lo
    refine le_trans ?_ (mul_le_mul_of_nonneg_left vn (show 0 ≤ 1 - 22 / 10 * u by unfold u; norm_num))
    rw [show (-1020 : ℤ) = -2 + -1018 by norm_num, pow2_add]
    exact mul_le_mul_of_nonneg_right (by unfold u; norm_num) (by positivity)
  have sq_big : (2 : ℝ) ^ (-510 : ℤ) ≤ Real.sqrt q.val := by
    refine Real.le_sqrt_of_sq_le ?_
    refine le_trans (le_of_eq ?_) q_big
    rw [← zpow_natCast, ← zpow_mul]; norm_num
  have p510 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-510 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
  set z := (M.sqrt_rn q).val with hzdef
  have zv : z = M.rn (Real.sqrt q.val) := sqrt_rn_val M hz
  have z_lo : (1 - u) * Real.sqrt q.val ≤ z := by
    have h1 := (abs_le.mp (rn_rel_err_of_ge M (x := Real.sqrt q.val)
      (by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact p510.trans sq_big))).1
    rw [abs_of_nonneg (Real.sqrt_nonneg _)] at h1
    rw [zv]; linarith
  have z0 : 0 ≤ z := by rw [zv]; exact rn_nonneg M (Real.sqrt_nonneg _)
  have sv : s = M.rn (z * (1 + 8 * u)) := by
    change (M.mul_rn _ _).val = _
    rw [mul_rn_val M f, c50v]
  have z_big : (2 : ℝ) ^ (-1022 : ℤ) ≤ z := by
    refine le_trans ?_ z_lo
    refine le_trans ?_ (mul_le_mul_of_nonneg_left sq_big one_sub_u_nonneg)
    refine (pow2_le (show (-1022 : ℤ) ≤ -1 + -510 by norm_num)).trans ?_
    rw [pow2_add]
    exact mul_le_mul_of_nonneg_right (by unfold u; norm_num) (by positivity)
  have s_lo : (1 - u) * (z * (1 + 8 * u)) ≤ s := by
    have h0 : 0 ≤ z * (1 + 8 * u) := mul_nonneg z0 (by positivity)
    have h1 := (abs_le.mp (rn_rel_err_of_ge M (x := z * (1 + 8 * u))
      (by rw [abs_of_nonneg h0]; exact z_big.trans (le_mul_of_one_le_right z0 (by linarith))))).1
    rw [abs_of_nonneg h0] at h1
    rw [sv]; linarith
  have s_lo2 : ((1 - u) ^ 2 * (1 + 8 * u)) * Real.sqrt q.val ≤ s := by
    have := mul_le_mul_of_nonneg_left z_lo (show 0 ≤ (1 - u) * (1 + 8 * u) from
      mul_nonneg one_sub_u_nonneg (by positivity))
    nlinarith [this, s_lo]
  have k0 : 0 ≤ (1 - u) ^ 2 * (1 + 8 * u) := mul_nonneg (sq_nonneg _) (by positivity)
  have s0 : 0 ≤ s := le_trans (mul_nonneg k0 (Real.sqrt_nonneg _)) s_lo2
  refine ⟨s0, ?_, ?_⟩
  · have h1 := pow_le_pow_left₀ (mul_nonneg k0 (Real.sqrt_nonneg _)) s_lo2 2
    rw [mul_pow, Real.sq_sqrt q0] at h1
    have h2 := mul_le_mul_of_nonneg_left q_lo (sq_nonneg ((1 - u) ^ 2 * (1 + 8 * u)))
    have h3 : (1 + 4 * u) * (w / nS) ≤ v / nS := by
      rw [← mul_div_assoc]; exact (div_le_div_iff_of_pos_right nR).2 v4
    have h4 : 1 ≤ ((1 - u) ^ 2 * (1 + 8 * u)) ^ 2 * (1 - 22 / 10 * u) * (1 + 4 * u) := by unfold u; norm_num
    have wn : 0 ≤ w / nS := div_nonneg w0 nR.le
    have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ ((1 - u) ^ 2 * (1 + 8 * u)) ^ 2 * (1 - 22 / 10 * u) from
      mul_nonneg (sq_nonneg _) (by unfold u; norm_num))
    have h6 := mul_le_mul_of_nonneg_right h4 wn
    calc w / nS = 1 * (w / nS) := (one_mul _).symm
      _ ≤ _ := h6
      _ = ((1 - u) ^ 2 * (1 + 8 * u)) ^ 2 * (1 - 22 / 10 * u) * ((1 + 4 * u) * (w / nS)) := by ring
      _ ≤ _ := h5
      _ = ((1 - u) ^ 2 * (1 + 8 * u)) ^ 2 * ((1 - 22 / 10 * u) * (v / nS)) := by ring
      _ ≤ _ := h2
      _ ≤ _ := h1
  · have qf := isFloat64_val hqf.1
    have q_up : q.val ≤ 2 ^ (1024 : ℤ) := by
      have h1 := (le_abs_self q.val).trans qf.2
      have h2 : omegaMax ≤ (2 : ℝ) ^ (1024 : ℤ) := by
        unfold omegaMax; exact sub_le_self _ (by positivity)
      exact h1.trans h2
    have sq_up : Real.sqrt q.val ≤ 2 ^ (512 : ℤ) := by
      rw [Real.sqrt_le_left (by positivity)]
      refine q_up.trans (le_of_eq ?_)
      rw [← zpow_natCast, ← zpow_mul]; norm_num
    have z_up : z ≤ 2 ^ (512 : ℤ) := by
      rw [zv]; exact rn_le_of_le M (isFloat64Unbounded_zpow (by norm_num)) sq_up
    rw [sv]
    refine rn_le_of_le M (isFloat64Unbounded_zpow (by norm_num)) ?_
    have h1 : z * (1 + 8 * u) ≤ 2 ^ (512 : ℤ) * 2 :=
      mul_le_mul z_up (by unfold u; norm_num) (by positivity) (by positivity)
    refine h1.trans (le_of_eq ?_)
    rw [← zpow_add_one₀ two_ne_zero]; norm_num

private lemma product_small {a σ t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 2 ^ (512 : ℤ)) (σ0 : 0 ≤ σ)
    (σ1 : σ ≤ 2 ^ (513 : ℤ)) (h : a * (2 * u) * σ ≤ (1 + 4 * u) * (t + etaMin / 2 * (1 + σ))) :
    a * σ ≤ 2 ^ (600 : ℤ) := by
  have u0 := u_nonneg
  have e0 := etaMin_pos
  have e513 : (2 : ℝ) ^ (513 : ℤ) = 2 * 2 ^ (512 : ℤ) := by
    rw [show (513 : ℤ) = 1 + 512 by norm_num, pow2_add, zpow_one]
  have big : (1 : ℝ) ≤ 2 ^ (512 : ℤ) := one_le_zpow₀ one_le_two (by norm_num)
  have small : etaMin * 2 ^ (512 : ℤ) ≤ 1 / 4 := by
    rw [etaMin, ← pow2_add]
    exact (pow2_le (show (-1074 : ℤ) + 512 ≤ -2 by norm_num)).trans (by norm_num)
  have big600 : (2 : ℝ) ^ (512 : ℤ) * 16 ≤ (2 * u) * 2 ^ (600 : ℤ) := by
    have e : (2 : ℝ) * u = 2 ^ (-52 : ℤ) := by unfold u; norm_num
    rw [e, ← pow2_add, show (16 : ℝ) = 2 ^ (4 : ℤ) by norm_num, ← pow2_add]
    exact pow2_le (by norm_num)
  have u4 : 1 + 4 * u ≤ 2 := by unfold u; norm_num
  have u2 : 0 < 2 * u := by unfold u; norm_num
  rw [e513] at σ1
  clear e513
  generalize (2 : ℝ) ^ (512 : ℤ) = P at *
  generalize (2 : ℝ) ^ (600 : ℤ) = Q at *
  have h1 : etaMin / 2 * (1 + σ) ≤ 1 := by
    have h2 : etaMin / 2 * (1 + σ) ≤ etaMin / 2 * (3 * P) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have h3 : (1 + 4 * u) * (t + etaMin / 2 * (1 + σ)) ≤ 2 * (2 * P) := by
    have h4 : 0 ≤ t + etaMin / 2 * (1 + σ) :=
      add_nonneg t0 (mul_nonneg (by linarith) (by linarith))
    exact mul_le_mul u4 (by linarith) h4 (by norm_num)
  have e : (2 * u) * (a * σ) = a * (2 * u) * σ := by ring
  have h6 : P * 4 ≤ 2 * u * Q := by linarith
  refine le_of_mul_le_mul_left ?_ u2
  rw [e]
  exact h.trans (h3.trans (le_trans (le_of_eq (by ring)) h6))

private lemma entry_tiny {σ : ℝ} (σ0 : 0 ≤ σ) (σ1 : σ ≤ 2 ^ (513 : ℤ)) :
    (1 + 4 * u) * (etaMin / 2 * (1 + σ)) + etaMin / 2 ≤ 2 ^ (-560 : ℤ) := by
  have u0 := u_nonneg
  have e0 := etaMin_pos
  have e513 : (2 : ℝ) ^ (513 : ℤ) = 2 * 2 ^ (512 : ℤ) := by
    rw [show (513 : ℤ) = 1 + 512 by norm_num, pow2_add, zpow_one]
  have eP : etaMin * 2 ^ (512 : ℤ) = 2 ^ (-562 : ℤ) := by
    rw [etaMin, ← pow2_add]; norm_num
  have eQ : (2 : ℝ) ^ (-560 : ℤ) = 4 * 2 ^ (-562 : ℤ) := by
    rw [show (-560 : ℤ) = 2 + -562 by norm_num, pow2_add]; norm_num
  have small : etaMin ≤ 2 ^ (-562 : ℤ) := by
    rw [etaMin]; exact pow2_le (by norm_num)
  have u4 : 1 + 4 * u ≤ 101 / 100 := by unfold u; norm_num
  have h5 : (0 : ℝ) ≤ 2 ^ (-562 : ℤ) := by positivity
  rw [e513] at σ1
  clear e513
  rw [eQ]
  clear eQ
  generalize (2 : ℝ) ^ (512 : ℤ) = P at *
  generalize (2 : ℝ) ^ (-562 : ℤ) = Q at *
  have h2 : etaMin / 2 * (1 + σ) ≤ etaMin / 2 + Q := by
    have := mul_le_mul_of_nonneg_left σ1 (show 0 ≤ etaMin / 2 by linarith)
    nlinarith [this]
  have h3 : 0 ≤ etaMin / 2 * (1 + σ) := mul_nonneg (by linarith) (by linarith)
  have h4 := mul_le_mul u4 h2 h3 (by norm_num : (0 : ℝ) ≤ 101 / 100)
  linarith

/-- The roundings of the error entry `t` against `(|l| + r + 2u|h|) σ`. -/
private lemma entry_chain {l r H σ a bb c t : ℝ} (l0 : 0 ≤ l) (r0 : 0 ≤ r) (H0 : 0 ≤ H) (σ0 : 0 ≤ σ)
    (a0 : 0 ≤ a) (b0 : 0 ≤ bb) (a_lo : (1 - u) * (l + r) ≤ a) (b_lo : (1 - u) * (H * (2 * u)) - etaMin / 2 ≤ bb)
    (c_lo : (1 - u) * (a + bb) ≤ c) (t_lo : (1 - u) * (c * σ) - etaMin / 2 ≤ t) :
    (l + r + H * (2 * u)) * σ ≤ (1 + 4 * u) * (t + etaMin / 2 * (1 + σ)) := by
  have u0 := u_nonneg
  have e0 := etaMin_pos
  set S := l + r + H * (2 * u) with hS
  have S0 : 0 ≤ S := add_nonneg (add_nonneg l0 r0) (mul_nonneg H0 (by positivity))
  have c_S : (1 - u) ^ 2 * S - (1 - u) * (etaMin / 2) ≤ c := by
    have h5 : (1 - u) * S - etaMin / 2 ≤ a + bb := by
      have e : (1 - u) * S = (1 - u) * (l + r) + (1 - u) * (H * (2 * u)) := by rw [hS]; ring
      linarith
    have h6 := mul_le_mul_of_nonneg_left h5 one_sub_u_nonneg
    nlinarith [h6, c_lo]
  have key : (1 - u) ^ 3 * (S * σ) ≤ t + etaMin / 2 * (1 + σ) := by
    have h5 := mul_le_mul_of_nonneg_right c_S σ0
    have h6 := mul_le_mul_of_nonneg_left h5 one_sub_u_nonneg
    have h7 : (1 - u) * ((1 - u) * (etaMin / 2) * σ) ≤ etaMin / 2 * σ := by
      have h8 : (1 - u) * (1 - u) ≤ 1 := mul_le_one₀ (by linarith) one_sub_u_nonneg (by linarith)
      have := mul_le_mul_of_nonneg_right h8 (show 0 ≤ etaMin / 2 * σ from mul_nonneg (by linarith) σ0)
      nlinarith [this]
    nlinarith [h6, h7, t_lo]
  have k4 : 1 ≤ (1 + 4 * u) * (1 - u) ^ 3 := by unfold u; norm_num
  have h5 := mul_le_mul_of_nonneg_left key (show 0 ≤ 1 + 4 * u by positivity)
  have h6 := mul_le_mul_of_nonneg_right k4 (mul_nonneg S0 σ0)
  nlinarith [h5, h6]

/-- A number whose square is finite is below `2^512`. -/
private lemma square_small (M : ArithModel) {t : Float64Val} (sqf : (M.mul_rn t t).IsFin) (t0 : 0 ≤ t.val) :
    t.val ≤ 2 ^ (512 : ℤ) := by
  by_contra hgt
  push Not at hgt
  have h5 : (2 : ℝ) ^ (1024 : ℤ) ≤ t.val * t.val := by
    have h6 := mul_le_mul hgt.le hgt.le (by positivity) t0
    refine le_trans (le_of_eq ?_) h6
    rw [← pow2_add]; norm_num
  have h7 := le_rn_of_le M (isFloat64Unbounded_zpow (show (-1074 : ℤ) ≤ 1024 by norm_num)) h5
  have h8 := (mul_rn_isFin_iff M).1 sqf
  have h9 : omegaMax < (2 : ℝ) ^ (1024 : ℤ) := by
    unfold omegaMax; exact sub_lt_self _ (by positivity)
  exact absurd (lt_of_lt_of_le h9 (h7.trans ((le_abs_self _).trans h8.2.2))) (lt_irrefl _)

private lemma product_finite (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin)
    (h : |a.val| * b.val ≤ 2 ^ (600 : ℤ)) (b0 : 0 ≤ b.val) : (M.mul_rn a b).IsFin := by
  rw [mul_rn_isFin_iff]
  refine ⟨ha, hb, le_omegaMax_of_le ?_⟩
  have h5 : |a.val * b.val| ≤ 2 ^ (600 : ℤ) := by rwa [abs_mul, abs_of_nonneg b0]
  have u600 : IsFloat64Unbounded ((2 : ℝ) ^ (600 : ℤ)) := isFloat64Unbounded_zpow (by norm_num)
  exact abs_le.2 ⟨le_rn_of_le M (isFloat64Unbounded_neg u600) (abs_le.1 h5).1,
    rn_le_of_le M u600 (abs_le.1 h5).2⟩

/-- The error of the row entry, without the tiny numbers: `S` covers `u|h| + |l| + r`. -/
private lemma entry_error (M : ArithModel) {h s : Float64Val} {F l r : ℝ} (f : (M.mul_rn h s).IsFin)
    (σ0 : 0 ≤ s.val) (e : |F - (h.val + l)| ≤ r) :
    |(M.mul_rn h s).val - F * s.val| ≤ (u * |h.val| + (|l| + r)) * s.val + etaMin / 2 := by
  have vf : (M.mul_rn h s).val = M.rn (h.val * s.val) := mul_rn_val M f
  have e1 := abs_rn_sub_le M (h.val * s.val)
  rw [abs_mul, abs_of_nonneg σ0] at e1
  have e2 : |h.val * s.val - F * s.val| ≤ (|l| + r) * s.val := by
    have e3 : |h.val - F| ≤ |l| + r := by
      have h5 : |h.val - F| ≤ |F - (h.val + l)| + |l| := by
        have := abs_add_le (-(F - (h.val + l))) (-l)
        rw [abs_neg, abs_neg] at this
        refine le_trans (le_of_eq (congrArg abs ?_)) this
        ring
      linarith
    rw [← sub_mul, abs_mul, abs_of_nonneg σ0]
    exact mul_le_mul_of_nonneg_right e3 σ0
  rw [vf]
  have h5 := abs_sub_le (M.rn (h.val * s.val)) (h.val * s.val) (F * s.val)
  nlinarith [h5, e1, e2]

/-- One entry of a Gram row: `h` the high word, `l` the low word, `r` the radius, `s` the root weight, `F` the exact
value. If the square of the error entry `t` is finite, the row entry is finite and `|f - F s| ≤ (1+4u) t + 2^-560`. -/
private lemma gram_entry (M : ArithModel) {b : RealBall} {F : ℝ} {s : Float64Val} (enc : Encloses b F)
    (s0 : s.IsFin → 0 ≤ s.val) (s1 : s.IsFin → s.val ≤ 2 ^ (513 : ℤ)) :
    let t := M.mul_rn (M.add_rn (M.add_rn b.lo.abs b.rad) (M.mul_rn b.hi.abs (lit M (2 ^ (-52 : ℤ))))) s
    (M.mul_rn t t).IsFin → t.IsFin ∧ (M.mul_rn b.hi s).IsFin ∧
      |(M.mul_rn b.hi s).val - F * s.val| ≤ (1 + 4 * u) * t.val + 2 ^ (-560 : ℤ) := by
  intro t sqf
  have u0 := u_nonneg
  have e0 := etaMin_pos
  have tf : t.IsFin := (mul_rn_isFin_args M sqf).1
  have h1 := mul_rn_isFin_args M tf
  have sf : s.IsFin := h1.2
  have h2 := add_rn_isFin_args M h1.1
  have h3 := add_rn_isFin_args M h2.1
  have h4 := mul_rn_isFin_args M h2.2
  have lf : b.lo.IsFin := isFin_abs_iff.1 h3.1
  have rf : b.rad.IsFin := h3.2
  have hf : b.hi.IsFin := isFin_abs_iff.1 h4.1
  have r0 : 0 ≤ b.rad.val := enc.1.2 rf
  have σ0 := s0 sf
  have L52 : (lit M (2 ^ (-52 : ℤ))).val = 2 * u := by
    rw [(lit_exact M (isFloat64_zpow (by norm_num) (by norm_num))).2]
    unfold u; norm_num
  have va : (M.add_rn b.lo.abs b.rad).val = M.rn (|b.lo.val| + b.rad.val) := by rw [add_rn_val M h2.1, val_abs]
  have vb : (M.mul_rn b.hi.abs (lit M (2 ^ (-52 : ℤ)))).val = M.rn (|b.hi.val| * (2 * u)) := by
    rw [mul_rn_val M h2.2, val_abs, L52]
  have l0 : 0 ≤ |b.lo.val| := abs_nonneg _
  have H0 : 0 ≤ |b.hi.val| := abs_nonneg _
  have a0 : 0 ≤ (M.add_rn b.lo.abs b.rad).val := by rw [va]; exact rn_nonneg M (add_nonneg l0 r0)
  have b0 : 0 ≤ (M.mul_rn b.hi.abs (lit M (2 ^ (-52 : ℤ)))).val := by
    rw [vb]; exact rn_nonneg M (mul_nonneg H0 (by positivity))
  have a_lo : (1 - u) * (|b.lo.val| + b.rad.val) ≤ (M.add_rn b.lo.abs b.rad).val := by
    have ul : IsFloat64Unbounded |b.lo.val| := by
      have := isFloat64Unbounded_val h3.1; rwa [val_abs] at this
    rw [va]; exact rn_add_ge M ul (isFloat64Unbounded_val rf) (add_nonneg l0 r0)
  have b_lo : (1 - u) * (|b.hi.val| * (2 * u)) - etaMin / 2 ≤
      (M.mul_rn b.hi.abs (lit M (2 ^ (-52 : ℤ)))).val := by
    rw [vb]; exact rn_ge M _ (mul_nonneg H0 (by positivity))
  have c_lo : (1 - u) * ((M.add_rn b.lo.abs b.rad).val + (M.mul_rn b.hi.abs (lit M (2 ^ (-52 : ℤ)))).val)
      ≤ (M.add_rn (M.add_rn b.lo.abs b.rad) (M.mul_rn b.hi.abs (lit M (2 ^ (-52 : ℤ))))).val := by
    rw [add_rn_val M h1.1]
    exact rn_add_ge M (isFloat64Unbounded_val h2.1) (isFloat64Unbounded_val h2.2) (add_nonneg a0 b0)
  have c0 : 0 ≤ (M.add_rn (M.add_rn b.lo.abs b.rad) (M.mul_rn b.hi.abs (lit M (2 ^ (-52 : ℤ))))).val :=
    le_trans (mul_nonneg one_sub_u_nonneg (add_nonneg a0 b0)) c_lo
  have tv : t.val = M.rn ((M.add_rn (M.add_rn b.lo.abs b.rad) (M.mul_rn b.hi.abs (lit M (2 ^ (-52 : ℤ))))).val
      * s.val) := mul_rn_val M tf
  have t_lo : (1 - u) * ((M.add_rn (M.add_rn b.lo.abs b.rad) (M.mul_rn b.hi.abs (lit M (2 ^ (-52 : ℤ))))).val
      * s.val) - etaMin / 2 ≤ t.val := by
    rw [tv]; exact rn_ge M _ (mul_nonneg c0 σ0)
  have t0 : 0 ≤ t.val := by rw [tv]; exact rn_nonneg M (mul_nonneg c0 σ0)
  have Sσ := entry_chain l0 r0 H0 σ0 a0 b0 a_lo b_lo c_lo t_lo
  have H1 : |b.hi.val| * (2 * u) * s.val ≤ (1 + 4 * u) * (t.val + etaMin / 2 * (1 + s.val)) :=
    le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (add_nonneg l0 r0)) σ0) Sσ
  have ff : (M.mul_rn b.hi s).IsFin :=
    product_finite M hf sf (product_small t0 (square_small M sqf t0) σ0 (s1 sf) H1) σ0
  refine ⟨tf, ff, ?_⟩
  have e4 := entry_error M (F := F) (l := b.lo.val) (r := b.rad.val) ff σ0 (enc.finite rf hf).2.2
  have cover : u * |b.hi.val| + (|b.lo.val| + b.rad.val) ≤ |b.lo.val| + b.rad.val + |b.hi.val| * (2 * u) := by
    nlinarith [mul_nonneg u0 H0]
  have e5 := mul_le_mul_of_nonneg_right cover σ0
  have tiny := entry_tiny σ0 (s1 sf)
  generalize (2 : ℝ) ^ (-560 : ℤ) = Z at tiny ⊢
  nlinarith [e4, e5, Sσ, tiny]

/-- The count of the roundings: the depth of the loop is at most the length of the row plus 1. -/
private lemma depth_le {K C nS : ℕ} {size : Fin K → ℕ} (hK : 0 < K) (hC : 0 < C) (hn : 0 < nS)
    (hs : ∀ k, 0 < size k) :
    nS + Finset.univ.sup size - 1 + K * C ≤ (∑ k, C * size k * nS) + 1 := by
  haveI : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  obtain ⟨k0, -, hk0⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty size
  have h1 : size k0 + (K - 1) ≤ ∑ k, size k := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0)]
    have : (Finset.univ.erase k0).card • 1 ≤ ∑ k ∈ Finset.univ.erase k0, size k :=
      Finset.card_nsmul_le_sum _ _ _ fun k _ => hs k
    rw [Finset.card_erase_of_mem (Finset.mem_univ k0), Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this
    omega
  have h2 : ∑ k, C * size k * nS = C * nS * ∑ k, size k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [h2, hk0]
  have L1 := hs k0
  obtain ⟨L, hL⟩ : ∃ L, size k0 = L + 1 := ⟨size k0 - 1, by omega⟩
  obtain ⟨n', hn'⟩ : ∃ n', nS = n' + 1 := ⟨nS - 1, by omega⟩
  obtain ⟨K', hK'⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  have h3 : L + K ≤ ∑ k, size k := by omega
  have h4 : C * nS * (L + K) ≤ C * nS * ∑ k, size k := Nat.mul_le_mul_left _ h3
  have h5 : L ≤ C * nS * L := Nat.le_mul_of_pos_left _ (Nat.mul_pos hC hn)
  have h6 : nS + K * C ≤ C * nS * K + 1 := by
    obtain ⟨p, hp⟩ : ∃ p, K * C = p + 1 := ⟨K * C - 1, by have := Nat.mul_pos hK hC; omega⟩
    have : C * nS * K = (p + 1) * nS := by rw [← hp]; ring
    rw [this, hp, hn']
    have : p * n' + (n' + 1 + (p + 1)) ≤ (p + 1) * (n' + 1) + 1 := by ring_nf; omega
    omega
  rw [hL, show nS + (L + 1) - 1 = nS + L by omega]
  have h7 : C * nS * (L + K) = C * nS * L + C * nS * K := by ring
  omega

/-- The end of the bound of a Gram row: `T` the length of the error entries, `x` the root of the computed sum. -/
private lemma tangent_tail {n : ℕ} {L T q e : ℝ} (nsmall : n ≤ 2 * 10 ^ 8) (n1 : 1 ≤ n) (e0 : 0 ≤ e) (q0 : 0 ≤ q)
    (sq_e : q ≤ (1 + 2 * u) * (e + etaMin))
    (tl : T ≤ (1 + ((n : ℝ) + 2) * u) * q + 101 / 100 * Real.sqrt (n / 2 * etaMin))
    (main : L ≤ (1 + 4 * u) * T + Real.sqrt n * 2 ^ (-560 : ℤ)) :
    L ≤ (1 + ((n : ℝ) + 9) * u) * e + Real.sqrt n * 2 ^ (-536 : ℤ) := by
  have u0 := u_nonneg
  have nR : (n : ℝ) ≤ 2 * 10 ^ 8 := by exact_mod_cast nsmall
  have sn : 1 ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by rw [one_pow]; exact_mod_cast n1)
  have half : Real.sqrt (n / 2 * etaMin) ≤ Real.sqrt n * (71 / 100) * 2 ^ (-537 : ℤ) := by
    have h1 : Real.sqrt (n / 2 * etaMin) = Real.sqrt n * Real.sqrt (1 / 2) * 2 ^ (-537 : ℤ) := by
      rw [show (n : ℝ) / 2 * etaMin = n * (1 / 2) * etaMin by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (Nat.cast_nonneg _), sqrt_etaMin]
    have h2 : Real.sqrt (1 / 2) ≤ 71 / 100 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    rw [h1]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)) (by positivity)
  have fac : (1 + 4 * u) * (1 + ((n : ℝ) + 2) * u) * (1 + 2 * u) ≤ 1 + ((n : ℝ) + 9) * u := by
    have h1 : (n : ℝ) * u ≤ 1 / 1000 := le_trans (mul_le_mul_of_nonneg_right nR u0) (by unfold u; norm_num)
    have u1 : u ≤ 1 / 1000 := by unfold u; norm_num
    nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) u0) u0,
      mul_le_mul_of_nonneg_right h1 u0, mul_le_mul_of_nonneg_right u1 u0, pow_nonneg u0 3]
  have c4 : (0 : ℝ) ≤ 1 + 4 * u := by positivity
  have c2 : (0 : ℝ) ≤ 1 + ((n : ℝ) + 2) * u := by positivity
  have step1 : (1 + 4 * u) * T ≤ (1 + ((n : ℝ) + 9) * u) * (e + etaMin)
      + (1 + 4 * u) * (101 / 100 * (Real.sqrt n * (71 / 100) * 2 ^ (-537 : ℤ))) := by
    have h1 := tl.trans (add_le_add (mul_le_mul_of_nonneg_left sq_e c2)
      (mul_le_mul_of_nonneg_left half (by norm_num)))
    have h2 := mul_le_mul_of_nonneg_left h1 c4
    have h3 := mul_le_mul_of_nonneg_right fac (add_nonneg e0 etaMin_pos.le)
    nlinarith [h2, h3]
  have tiny : (1 + ((n : ℝ) + 9) * u) * etaMin + (1 + 4 * u) * (101 / 100 * (Real.sqrt n * (71 / 100) * 2 ^ (-537 : ℤ)))
      + Real.sqrt n * 2 ^ (-560 : ℤ) ≤ Real.sqrt n * 2 ^ (-536 : ℤ) := by
    have h1 : (1 + ((n : ℝ) + 9) * u) * etaMin ≤ Real.sqrt n * (2 * etaMin) := by
      have h2 : 1 + ((n : ℝ) + 9) * u ≤ 2 := by
        have : ((n : ℝ) + 9) * u ≤ 1 :=
          le_trans (mul_le_mul_of_nonneg_right (by linarith : (n : ℝ) + 9 ≤ 3 * 10 ^ 8) u0) (by unfold u; norm_num)
        linarith
      refine (mul_le_mul_of_nonneg_right h2 etaMin_pos.le).trans ?_
      exact le_mul_of_one_le_left (by linarith [etaMin_pos]) sn
    have h3 : 2 * etaMin + (1 + 4 * u) * (101 / 100 * (71 / 100 * 2 ^ (-537 : ℤ))) + 2 ^ (-560 : ℤ)
        ≤ (2 : ℝ) ^ (-536 : ℤ) := by
      have e : (2 : ℝ) ^ (-536 : ℤ) = 2 * 2 ^ (-537 : ℤ) := by
        rw [show (-536 : ℤ) = 1 + -537 by norm_num, pow2_add, zpow_one]
      have e2 : (2 : ℝ) ^ (-560 : ℤ) ≤ 2 ^ (-537 : ℤ) / 10 ^ 6 := by
        rw [show (-560 : ℤ) = -23 + -537 by norm_num, pow2_add, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      have u4 : 1 + 4 * u ≤ 101 / 100 := by unfold u; norm_num
      have h5 := etaMin_le_t
      have t0 : (0 : ℝ) ≤ 2 ^ (-537 : ℤ) := by positivity
      rw [e]
      have h6 := mul_le_mul_of_nonneg_right u4
        (show (0 : ℝ) ≤ 101 / 100 * (71 / 100 * 2 ^ (-537 : ℤ)) by positivity)
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg (n : ℝ))
    nlinarith [h1, h4]
  linarith [step1, tiny, main]

/-- `cell_tangent`, the Gram rows. Conclusions 1: `root² ≥ w / nS`, so `Σ root² (Σ q_i F_i)²` is an upper sum (the step of
conclusion 4 of the page). Conclusion 2: the row `f` has the error length `e`, as `add_pairing` asks.
`samples_le`: `nS < 2^18` (data check `defect/ranges.py:80`: at most `404²` samples).
`len`: the row is shorter than `2·10^8` (test `:546`). `floor`: the radius of a weight made by a kernel is at
least `2^-1000` (`arith/kernels/balls.cuh:118-123`). `pieces`: `node_chunks` makes no empty piece. -/
theorem cell_tangent.contract (M : ArithModel) {K C nS : ℕ} {size : Fin K → ℕ} (slot : Fin C → Fin 3)
    (W : Fin 2 → (k : Fin K) → Fin (size k) → RealBall)
    (y : (k : Fin K) → Fin C → Fin (size k) → Fin nS → RealBall)
    (w : Fin 2 → (k : Fin K) → Fin (size k) → ℝ) (F : (k : Fin K) → Fin C → Fin (size k) → Fin nS → ℝ)
    (samples : 0 < nS) (samples_le : nS < 2 ^ 18) (pieces : ∀ k, 0 < size k)
    (len : (∑ k, C * size k * nS) < 2 * 10 ^ 8)
    (w_nonneg : ∀ a k ν, 0 ≤ w a k ν) (w_encl : ∀ a k ν, Encloses (W a k ν) (w a k ν))
    (floor : ∀ a k ν, (W a k ν).rad.IsFin → (2 : ℝ) ^ (-1000 : ℤ) ≤ (W a k ν).rad.val)
    (y_encl : ∀ k c ν s, Encloses (y k c ν s) (F k c ν s))
    {root : Fin 2 → (k : Fin K) → Fin (size k) → Float64Val}
    {f : (k : Fin K) → Fin C → Fin (size k) → Fin nS → Float64Val} {e : Float64Val}
    (result : (root, f, e) ∈ cell_tangent M slot W y) :
    (∀ a k ν, (root a k ν).IsFin → 0 ≤ (root a k ν).val ∧ w a k ν / nS ≤ (root a k ν).val ^ 2) ∧
    (e.IsFin → (∀ k c ν s, (f k c ν s).IsFin) ∧ 0 ≤ e.val ∧
      l2 (fun i : Σ k : Fin K, Fin C × Fin (size k) × Fin nS =>
          (f i.1 i.2.1 i.2.2.1 i.2.2.2).val -
            F i.1 i.2.1 i.2.2.1 i.2.2.2 * (root (side (slot i.2.1)) i.1 i.2.2.1).val)
        ≤ (1 + (((∑ k, C * size k * nS : ℕ) : ℝ) + 9) * u) * e.val
          + Real.sqrt ((∑ k, C * size k * nS : ℕ) : ℝ) * 2 ^ (-536 : ℤ)) := by
  rw [cell_tangent_def] at result
  obtain ⟨root', hroot, result⟩ := Prog.mem_bind.1 result
  obtain ⟨e2, he2, result⟩ := Prog.mem_bind.1 result
  rw [Prog.mem_pure] at result
  simp only [Prod.mk.injEq] at result
  obtain ⟨rfl, rfl, rfl⟩ := result
  have u0 := u_nonneg
  have rootfacts : ∀ a k ν, (root a k ν).IsFin →
      0 ≤ (root a k ν).val ∧ w a k ν / nS ≤ (root a k ν).val ^ 2 ∧ (root a k ν).val ≤ 2 ^ (513 : ℤ) := by
    intro a k ν fr
    obtain ⟨q, hq, h⟩ := Prog.mem_bind.1 (hroot a k ν)
    rw [Prog.mem_pure] at h
    rw [h] at fr ⊢
    exact root_bound M samples samples_le (w_nonneg a k ν) (w_encl a k ν) (floor a k ν) hq fr
  refine ⟨fun a k ν fr => ⟨(rootfacts a k ν fr).1, (rootfacts a k ν fr).2.1⟩, fun ef => ?_⟩
  set t := fun k c ν s => M.mul_rn
    (M.add_rn (M.add_rn (y k c ν s).lo.abs (y k c ν s).rad) (M.mul_rn (y k c ν s).hi.abs (lit M (2 ^ (-52 : ℤ)))))
    (root (side (slot c)) k ν) with ht
  have e2f := (sqrt_rn_isFin_args M ef).1
  have e20 := (sqrt_rn_isFin_args M ef).2
  have ev : (M.sqrt_rn e2).val = M.rn (Real.sqrt e2.val) := sqrt_rn_val M ef
  have e0 : 0 ≤ (M.sqrt_rn e2).val := by rw [ev]; exact rn_nonneg M (Real.sqrt_nonneg _)
  -- the loop
  set D := nS + Finset.univ.sup size - 1 with hD
  set pairs := (List.finRange K).product (List.finRange C) with hpairs
  have nodup : pairs.Nodup := (List.nodup_finRange K).product (List.nodup_finRange C)
  have univ : pairs.toFinset = Finset.univ := by
    ext p; simp [hpairs, List.product, List.mem_flatMap]
  have lsum : ∀ g : Fin K × Fin C → ℝ, (pairs.map g).sum = ∑ p, g p := fun g => by
    rw [← List.sum_toFinset g nodup, univ]
  have llen : pairs.length = K * C := by
    rw [← List.toFinset_card_of_nodup nodup, univ]; simp
  have fold := acc_fold M pairs _ D (fun p => (size p.1 : ℝ) * nS / 2)
    (fun p => ∑ ν, ∑ s, (t p.1 p.2 ν s).val ^ 2)
    (fun p => ∀ ν s, (M.mul_rn (t p.1 p.2 ν s) (t p.1 p.2 ν s)).IsFin)
    (fun p => by positivity) (fun p => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (by
      intro acc p _ r hr
      obtain ⟨sq, hsq, hr⟩ := Prog.mem_bind.1 hr
      obtain ⟨tot, htot, hr⟩ := Prog.mem_bind.1 hr
      rw [Prog.mem_pure] at hr
      have hs := fun ν => row_square.acc M hsq ν
      have h := acc_sum M (m := nS) (z := fun _ => (nS : ℝ) / 2) (X := fun ν => ∑ s, (t p.1 p.2 ν s).val ^ 2)
        htot (fun ν => (hs ν).1) (fun _ => by positivity)
      have hz : ∑ _ν : Fin (size p.1), (nS : ℝ) / 2 = (size p.1 : ℝ) * nS / 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      rw [hz] at h
      have hle : nS + (size p.1 - 1) ≤ D := by
        have h1 : size p.1 ≤ Finset.univ.sup size := Finset.le_sup (Finset.mem_univ p.1)
        have h2 := pieces p.1
        omega
      refine ⟨tot, h.1.mono hle (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _), ?_, hr⟩
      intro ft ν s
      exact (hs ν).2 (h.2 ft ν) s)
    he2
  obtain ⟨acc, good⟩ := fold
  have gp : ∀ k c ν s, (M.mul_rn (t k c ν s) (t k c ν s)).IsFin := fun k c ν s =>
    good e2f (k, c) (by rw [← List.mem_toFinset, univ]; exact Finset.mem_univ _) ν s
  have entry := fun k c ν s => gram_entry M (y_encl k c ν s) (s := root (side (slot c)) k ν)
    (fun fr => (rootfacts _ k ν fr).1) (fun fr => (rootfacts _ k ν fr).2.2) (gp k c ν s)
  refine ⟨fun k c ν s => (entry k c ν s).2.1, e0, ?_⟩
  set n := ∑ k, C * size k * nS with hn
  set T : (Σ k : Fin K, Fin C × Fin (size k) × Fin nS) → ℝ := fun i => (t i.1 i.2.1 i.2.2.1 i.2.2.2).val with hT
  have hsum : ∀ g : (k : Fin K) → Fin C → Fin (size k) → Fin nS → ℝ,
      ∑ i : (Σ k : Fin K, Fin C × Fin (size k) × Fin nS), g i.1 i.2.1 i.2.2.1 i.2.2.2
        = ∑ p : Fin K × Fin C, ∑ ν, ∑ s, g p.1 p.2 ν s := fun g => by
    rw [Fintype.sum_sigma, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun c _ => Fintype.sum_prod_type _
  have card : Fintype.card (Σ k : Fin K, Fin C × Fin (size k) × Fin nS) = n := by
    rw [Fintype.card_sigma, hn]
    exact Finset.sum_congr rfl fun k _ => by simp [mul_assoc]
  have rhs0 : 0 ≤ (1 + ((n : ℝ) + 9) * u) * (M.sqrt_rn e2).val + Real.sqrt n * 2 ^ (-536 : ℤ) :=
    add_nonneg (mul_nonneg (by positivity) e0) (by positivity)
  by_cases empty : K = 0 ∨ C = 0
  · have : IsEmpty (Σ k : Fin K, Fin C × Fin (size k) × Fin nS) := ⟨fun i => by
      rcases empty with h | h
      · exact (Fin.cast h i.1).elim0
      · exact (Fin.cast h i.2.1).elim0⟩
    have : l2 (fun i : Σ k : Fin K, Fin C × Fin (size k) × Fin nS =>
        (M.mul_rn (y i.1 i.2.1 i.2.2.1 i.2.2.2).hi (root (side (slot i.2.1)) i.1 i.2.2.1)).val -
          F i.1 i.2.1 i.2.2.1 i.2.2.2 * (root (side (slot i.2.1)) i.1 i.2.2.1).val) = 0 := by
      simp [l2]
    rw [this]; exact rhs0
  · push Not at empty
    have hK : 0 < K := Nat.pos_of_ne_zero empty.1
    have hC : 0 < C := Nat.pos_of_ne_zero empty.2
    have hm : D + pairs.length ≤ n + 1 := by
      rw [llen, hD, hn]; exact depth_le hK hC samples pieces
    have zs : (pairs.map fun p => (size p.1 : ℝ) * nS / 2).sum = (n : ℝ) / 2 := by
      rw [lsum, Fintype.sum_prod_type, hn, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    have Xs : (pairs.map fun p => ∑ ν, ∑ s, (t p.1 p.2 ν s).val ^ 2).sum = ∑ i, T i ^ 2 := by
      rw [lsum, hsum fun k c ν s => (t k c ν s).val ^ 2]
    rw [zs, Xs] at acc
    have acc' : Acc M (n + 1) (n / 2) (∑ i, T i ^ 2) e2 := acc.mono hm (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have nR : (n : ℝ) ≤ 2 * 10 ^ 8 := by exact_mod_cast len.le
    have nu : ((n + 1 : ℕ) : ℝ) * u ≤ 1 / 1000 := by
      push_cast
      exact le_trans (mul_le_mul_of_nonneg_right (by linarith : (n : ℝ) + 1 ≤ 3 * 10 ^ 8) u0)
        (by unfold u; norm_num)
    have n1 : 1 ≤ n := by
      have h1 : 1 ≤ C * size ⟨0, hK⟩ * nS := Nat.mul_pos (Nat.mul_pos hC (pieces _)) samples
      rw [hn]
      exact h1.trans (Finset.single_le_sum (f := fun k => C * size k * nS) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ (⟨0, hK⟩ : Fin K)))
    have tl := acc'.sqrt_le e2f (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity) nu
    have tl' : l2 T ≤ (1 + ((n : ℝ) + 2) * u) * Real.sqrt e2.val + 101 / 100 * Real.sqrt (n / 2 * etaMin) := by
      have e : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
      rw [e] at tl; exact tl
    have main : l2 (fun i : Σ k : Fin K, Fin C × Fin (size k) × Fin nS =>
        (M.mul_rn (y i.1 i.2.1 i.2.2.1 i.2.2.2).hi (root (side (slot i.2.1)) i.1 i.2.2.1)).val -
          F i.1 i.2.1 i.2.2.1 i.2.2.2 * (root (side (slot i.2.1)) i.1 i.2.2.1).val)
        ≤ (1 + 4 * u) * l2 T + Real.sqrt n * 2 ^ (-560 : ℤ) := by
      have := l2_le_add_const (ι := Σ k : Fin K, Fin C × Fin (size k) × Fin nS) (g := T) (c := 1 + 4 * u)
        (d := 2 ^ (-560 : ℤ)) (by positivity) (by positivity) (fun i => (entry i.1 i.2.1 i.2.2.1 i.2.2.2).2.2)
      rwa [card] at this
    refine main.trans ?_
    have sq_e : Real.sqrt e2.val ≤ (1 + 2 * u) * ((M.sqrt_rn e2).val + etaMin) := by
      have h1 := rn_ge M (Real.sqrt e2.val) (Real.sqrt_nonneg _)
      rw [← ev] at h1
      have h2 : 1 ≤ (1 + 2 * u) * (1 - u) := by unfold u; norm_num
      have h3 := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg e2.val)
      have h4 := mul_le_mul_of_nonneg_left (show (1 - u) * Real.sqrt e2.val ≤ (M.sqrt_rn e2).val + etaMin by
        linarith [etaMin_pos]) (show 0 ≤ 1 + 2 * u by positivity)
      nlinarith [h3, h4]
    exact tangent_tail len.le n1 e0 (Real.sqrt_nonneg _) sq_e tl' le_rfl

/-- The assumptions of `cell_tangent.contract` hold for zero data. -/
example : ∃ (M : ArithModel) (W : Fin 2 → (k : Fin 1) → Fin ((fun _ => 1) k) → RealBall) (w : ℝ),
    (∀ a k ν, Encloses (W a k ν) w) ∧ (∀ a k ν, (W a k ν).rad.IsFin → (2 : ℝ) ^ (-1000 : ℤ) ≤ (W a k ν).rad.val) ∧
    Encloses ⟨float64Zero, float64Zero, float64Zero⟩ (0 : ℝ) ∧ (∑ _k : Fin 1, 1 * 1 * 1) < 2 * 10 ^ 8 := by
  obtain ⟨M⟩ := arith_exists
  have r : IsFloat64 ((2 : ℝ) ^ (-1000 : ℤ)) := isFloat64_zpow (by norm_num) (by norm_num)
  refine ⟨M, fun _ _ _ => ⟨float64Zero, float64Zero, .finite _ r⟩, 0, fun _ _ _ => ?_, fun _ _ _ _ => le_rfl, ?_,
    by simp⟩
  · exact Encloses.of_finite trivial trivial trivial (by simp [float64Zero, Float64Val.val])
      (by simp [float64Zero, Float64Val.val])
  · exact Encloses.of_finite trivial trivial trivial (by simp [float64Zero, Float64Val.val])
      (by simp [float64Zero, Float64Val.val])

/-! ## `test_field_analysis` and `cell_linear`: the error length of a row of complex balls -/

/-- One entry: the exact number against the high words, by the computed modulus of the low words plus the radius. -/
private lemma mid_error (M : ArithModel) {a : ComplexBall} {z : ℂ} (enc : EnclosesC a z) {m : Float64Val}
    (hm : m ∈ Assume.cuda.abs M (a.lo, a.ilo)) (ft : (M.add_rn m a.rad).IsFin) (hh : a.hi.IsFin) (hi : a.ihi.IsFin) :
    ‖ComplexF.val (a.hi, a.ihi) - z‖ ≤ (1 + 602 / 100 * u) * (M.add_rn m a.rad).val + 2 ^ (-998 : ℤ) := by
  have u0 := u_nonneg
  have h1 := add_rn_isFin_args M ft
  have rf := h1.2
  obtain ⟨lf, lf', -, -, dist⟩ := enc.finite rf hh hi
  have hm2 := (hm.2 h1.1).2
  set L := ‖ComplexF.val (a.lo, a.ilo)‖ with hL
  have L0 : 0 ≤ L := norm_nonneg _
  have r0 : 0 ≤ a.rad.val := enc.1.2 rf
  have m0 : 0 ≤ m.val := hm.1.2 h1.1
  have near : ‖ComplexF.val (a.hi, a.ihi) - z‖ ≤ L + a.rad.val := by
    have e : ComplexF.val (a.hi, a.ihi) - z
        = -(z - ⟨a.hi.val + a.lo.val, a.ihi.val + a.ilo.val⟩) - ComplexF.val (a.lo, a.ilo) := by
      apply Complex.ext <;> simp [ComplexF.val] <;> ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg]
    linarith
  refine near.trans ?_
  have t_lo : (1 - u) * (m.val + a.rad.val) ≤ (M.add_rn m a.rad).val := by
    rw [add_rn_val M ft]
    exact rn_add_ge M (isFloat64Unbounded_val h1.1) (isFloat64Unbounded_val rf) (add_nonneg m0 r0)
  set t := (M.add_rn m a.rad).val with ht
  have rL : (1 - u) * L - etaMin / 2 ≤ M.rn L := rn_ge M L L0
  have m_lo : (1 - 4 * u) * ((1 - u) * L - etaMin / 2) - 2 ^ (-1000 : ℤ) ≤ m.val := by
    have h2 := (abs_le.mp hm2).1
    have h3 := mul_le_mul_of_nonneg_left rL (show 0 ≤ 1 - 4 * u by unfold u; norm_num)
    linarith
  have t0 : 0 ≤ t := le_trans (mul_nonneg one_sub_u_nonneg (add_nonneg m0 r0)) t_lo
  have k : 1 ≤ (1 + 602 / 100 * u) * ((1 - u) ^ 2 * (1 - 4 * u)) := by unfold u; norm_num
  have e999 : etaMin / 2 + 2 ^ (-1000 : ℤ) ≤ (2 : ℝ) ^ (-999 : ℤ) := by
    have e : (2 : ℝ) ^ (-999 : ℤ) = 2 * 2 ^ (-1000 : ℤ) := by
      rw [show (-999 : ℤ) = 1 + -1000 by norm_num, pow2_add, zpow_one]
    have h : etaMin ≤ (2 : ℝ) ^ (-1000 : ℤ) := by rw [etaMin]; exact pow2_le (by norm_num)
    rw [e]; linarith [etaMin_pos]
  have main : ((1 - u) ^ 2 * (1 - 4 * u)) * (L + a.rad.val) ≤ t + 2 ^ (-999 : ℤ) := by
    have h2 : ((1 - u) * (1 - 4 * u)) * L + (1 - u) * (1 - 4 * u) * a.rad.val
        ≤ m.val + a.rad.val + (etaMin / 2 + 2 ^ (-1000 : ℤ)) := by
      have h3 : (1 - u) * (1 - 4 * u) * a.rad.val ≤ a.rad.val :=
        mul_le_of_le_one_left r0 (by unfold u; norm_num)
      have h4 : (1 - 4 * u) * (etaMin / 2) ≤ etaMin / 2 :=
        mul_le_of_le_one_left (by linarith [etaMin_pos]) (by linarith)
      nlinarith [m_lo]
    have h5 := mul_le_mul_of_nonneg_left h2 one_sub_u_nonneg
    have h6 : (1 - u) * (etaMin / 2 + 2 ^ (-1000 : ℤ)) ≤ 2 ^ (-999 : ℤ) :=
      (mul_le_of_le_one_left (add_nonneg (by linarith [etaMin_pos]) (by positivity)) (by linarith)).trans e999
    nlinarith [h5, h6, t_lo]
  have h7 := mul_le_mul_of_nonneg_left main (show 0 ≤ 1 + 602 / 100 * u by positivity)
  have h8 := mul_le_mul_of_nonneg_right k (add_nonneg L0 r0)
  have h9 : (1 + 602 / 100 * u) * 2 ^ (-999 : ℤ) ≤ (2 : ℝ) ^ (-998 : ℤ) := by
    have e : (2 : ℝ) ^ (-998 : ℤ) = 2 * 2 ^ (-999 : ℤ) := by
      rw [show (-998 : ℤ) = 1 + -999 by norm_num, pow2_add, zpow_one]
    rw [e]
    exact mul_le_mul_of_nonneg_right (by unfold u; norm_num) (by positivity)
  nlinarith [h7, h8, h9]

/-- A row of `N` complex entries with errors `≤ (1+6.02u) t + 2^-998`, and `S` the rounded sum of the `t²`. -/
private lemma row_error (M : ArithModel) {ι : Type} [Fintype ι] {N d : ℕ} {z : ℝ} {S : Float64Val} {δ t : ι → ℝ}
    (acc : Acc M d z (∑ i, t i ^ 2) S) (f : S.IsFin) (card : Fintype.card ι = N) (dN : d ≤ N + 1) (z0 : 0 ≤ z)
    (zN : z ≤ N / 2) (small : N ≤ 10 ^ 8) (hδ : ∀ i, |δ i| ≤ (1 + 602 / 100 * u) * t i + 2 ^ (-998 : ℤ)) :
    l2 δ ≤ (1 + ((N : ℝ) + 9) * u) * Real.sqrt S.val + Real.sqrt N * (3 / 4) * 2 ^ (-537 : ℤ) := by
  have u0 := u_nonneg
  have NR : (N : ℝ) ≤ 10 ^ 8 := by exact_mod_cast small
  have dR : (d : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast dN
  have du : (d : ℝ) * u ≤ 1 / 1000 :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith : (d : ℝ) ≤ 2 * 10 ^ 8) u0) (by unfold u; norm_num)
  have h1 := l2_le_add_const (g := t) (c := 1 + 602 / 100 * u) (d := 2 ^ (-998 : ℤ)) (by positivity)
    (by positivity) hδ
  rw [card] at h1
  have h2 := acc.sqrt_le f (Finset.sum_nonneg fun _ _ => sq_nonneg _) z0 du
  have half : Real.sqrt (z * etaMin) ≤ Real.sqrt N * (71 / 100) * 2 ^ (-537 : ℤ) := by
    have h3 : Real.sqrt (z * etaMin) ≤ Real.sqrt (N * (1 / 2) * etaMin) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith) etaMin_pos.le)
    have h4 : Real.sqrt (N * (1 / 2) * etaMin) = Real.sqrt N * Real.sqrt (1 / 2) * 2 ^ (-537 : ℤ) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (Nat.cast_nonneg _), sqrt_etaMin]
    have h5 : Real.sqrt (1 / 2) ≤ 71 / 100 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    rw [h4] at h3
    exact h3.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 (Real.sqrt_nonneg _)) (by positivity))
  have l2t : l2 t ≤ (1 + ((N : ℝ) + 2) * u) * Real.sqrt S.val
      + 101 / 100 * (Real.sqrt N * (71 / 100) * 2 ^ (-537 : ℤ)) := by
    have e : l2 t = Real.sqrt (∑ i, t i ^ 2) := rfl
    rw [e]
    refine h2.trans (add_le_add (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_left half (by norm_num)))
    have h6 : ((d : ℝ) + 1) * u ≤ ((N : ℝ) + 2) * u := mul_le_mul_of_nonneg_right (by linarith) u0
    linarith
  have fac : (1 + 602 / 100 * u) * (1 + ((N : ℝ) + 2) * u) ≤ 1 + ((N : ℝ) + 9) * u := by
    have h1 : (N : ℝ) * u ≤ 1 / 1000 := le_trans (mul_le_mul_of_nonneg_right NR u0) (by unfold u; norm_num)
    have u1 : u ≤ 1 / 1000 := by unfold u; norm_num
    nlinarith [mul_le_mul_of_nonneg_right h1 u0, mul_le_mul_of_nonneg_right u1 u0]
  have c6 : (0 : ℝ) ≤ 1 + 602 / 100 * u := by positivity
  have h7 := mul_le_mul_of_nonneg_left l2t c6
  have h8 := mul_le_mul_of_nonneg_right fac (Real.sqrt_nonneg S.val)
  have tiny : (1 + 602 / 100 * u) * (101 / 100 * (71 / 100 * 2 ^ (-537 : ℤ))) + 2 ^ (-998 : ℤ)
      ≤ (3 / 4 : ℝ) * 2 ^ (-537 : ℤ) := by
    have e2 : (2 : ℝ) ^ (-998 : ℤ) ≤ 2 ^ (-537 : ℤ) / 10 ^ 6 := by
      rw [show (-998 : ℤ) = -461 + -537 by norm_num, pow2_add, div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact (pow2_le (show (-461 : ℤ) ≤ -20 by norm_num)).trans (by norm_num)
    have u6 : 1 + 602 / 100 * u ≤ 101 / 100 := by unfold u; norm_num
    have t0 : (0 : ℝ) ≤ 2 ^ (-537 : ℤ) := by positivity
    have h6 := mul_le_mul_of_nonneg_right u6
      (show (0 : ℝ) ≤ 101 / 100 * (71 / 100 * 2 ^ (-537 : ℤ)) by positivity)
    linarith
  have h9 := mul_le_mul_of_nonneg_left tiny (Real.sqrt_nonneg (N : ℝ))
  nlinarith [h1, h7, h8, h9]

/-! ## `test_field_analysis`, lines 508-515 -/

/-- `torch.where(exact, 0., torch.nan)` of line 515. -/
noncomputable def zero_or_nan (p : Prop) : Float64Val :=
  open Classical in if p then float64Zero else Float64Val.nan

/-- `test_field_analysis`, the step for one test field, component and node, and the matrix. `Kc` chunks of keys, chunk
`k` with `size k` keys; `b` the balls of the weighted amplitudes; `T` the balls of `torus_matrix` (`P` samples, `nk`
keys). Result: the high words `Ẑ` (511), the error `e²` (512, and 515: "not a number" if the test fails) and the matrix
`D` (high words of `T`). Line 514: `max(|low| + radius) < 2u`. -/
noncomputable irreducible_def test_field_analysis (M : ArithModel) {Kc P nk : ℕ} {size : Fin Kc → ℕ}
    (b : (k : Fin Kc) → Fin (size k) → ComplexBall) (T : Fin P → Fin nk → ComplexBall) :
    Prog (((k : Fin Kc) → Fin (size k) → ComplexF) × (Fin P → Fin nk → ComplexF) × Float64Val) := do
  let low ← Prog.each fun k => Prog.each fun m => Assume.cuda.abs M ((b k m).lo, (b k m).ilo)
  let e2 ← (List.finRange Kc).foldlM (fun acc k => do
    let s ← row_square M (fun (_ : Fin 1) m => M.add_rn (low k m) (b k m).rad)
    pure (M.add_rn acc (s 0))) float64Zero
  let dist ← Prog.each fun s => Prog.each fun j => do
    let a ← Assume.cuda.abs M ((T s j).lo, (T s j).ilo)
    pure (M.add_rn a (T s j).rad)
  let largest ← Assume.torch.max fun i : Fin (P * nk) => dist (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  pure (fun k m => ((b k m).hi, (b k m).ihi), fun s j => ((T s j).hi, (T s j).ihi),
    M.add_rn e2 (zero_or_nan (largest.lt (lit M (2 ^ (-52 : ℤ))))))

theorem test_field_analysis.exists_result (M : ArithModel) {Kc P nk : ℕ} {size : Fin Kc → ℕ}
    (b : (k : Fin Kc) → Fin (size k) → ComplexBall) (T : Fin P → Fin nk → ComplexBall) (nonempty : 0 < P * nk) :
    ∃ r, r ∈ test_field_analysis M b T := by
  rw [test_field_analysis_def]
  refine Prog.exists_bind (Prog.exists_each fun _ => Prog.exists_each fun _ => Assume.cuda.exists_abs M _)
    fun low _ => ?_
  refine Prog.exists_bind ?_ fun _ _ => ?_
  · generalize (float64Zero : Float64Val) = a
    generalize List.finRange Kc = l
    induction l generalizing a with
    | nil => exact Prog.exists_pure _
    | cons x l ih =>
      rw [List.foldlM_cons]
      refine Prog.exists_bind ?_ fun c _ => ih c
      exact Prog.exists_bind (row_square.exists_result M _) fun _ _ => Prog.exists_pure _
  refine Prog.exists_bind (Prog.exists_each fun _ => Prog.exists_each fun _ =>
    Prog.exists_bind (Assume.cuda.exists_abs M _) fun _ _ => Prog.exists_pure _) fun _ _ => ?_
  exact Prog.exists_bind (Assume.torch.exists_max nonempty _) fun _ _ => Prog.exists_pure _

/-- `test_field_analysis`: conclusions 2 and 3 of the page. `N` is the number of keys. The finiteness of the high words
of `Ẑ` and of `D` is not implied by `e²`. `keys_le`: at most `10^8` keys (callers). `chunks`: no chunk is empty. -/
theorem test_field_analysis.contract (M : ArithModel) {Kc P nk : ℕ} {size : Fin Kc → ℕ}
    (b : (k : Fin Kc) → Fin (size k) → ComplexBall) (T : Fin P → Fin nk → ComplexBall)
    (Z : (k : Fin Kc) → Fin (size k) → ℂ) (E : Fin P → Fin nk → ℂ)
    (chunks : ∀ k, 0 < size k) (keys_le : (∑ k, size k) ≤ 10 ^ 8)
    (b_encl : ∀ k m, EnclosesC (b k m) (Z k m)) (T_encl : ∀ s j, EnclosesC (T s j) (E s j))
    {amp : (k : Fin Kc) → Fin (size k) → ComplexF} {D : Fin P → Fin nk → ComplexF} {e2 : Float64Val}
    (result : (amp, D, e2) ∈ test_field_analysis M b T) :
    NonNegOrInf e2 ∧ (e2.IsFin →
      ((∀ k m, (amp k m).IsFin) →
        l2 (fun i : Σ k : Fin Kc, Fin (size k) => ‖(amp i.1 i.2).val - Z i.1 i.2‖)
          ≤ (1 + (((∑ k, size k : ℕ) : ℝ) + 9) * u) * Real.sqrt e2.val
            + Real.sqrt ((∑ k, size k : ℕ) : ℝ) * 2 ^ (-536 : ℤ)) ∧
      (∀ s j, (D s j).IsFin → ‖(D s j).val - E s j‖ ≤ 201 / 100 * u)) := by
  rw [test_field_analysis_def] at result
  obtain ⟨low, hlow, result⟩ := Prog.mem_bind.1 result
  obtain ⟨S, hS, result⟩ := Prog.mem_bind.1 result
  obtain ⟨dist, hdist, result⟩ := Prog.mem_bind.1 result
  obtain ⟨largest, hmax, result⟩ := Prog.mem_bind.1 result
  rw [Prog.mem_pure] at result
  simp only [Prod.mk.injEq] at result
  obtain ⟨rfl, rfl, rfl⟩ := result
  have u0 := u_nonneg
  set t := fun k m => M.add_rn (low k m) (b k m).rad with ht
  set N := ∑ k, size k with hN
  have fold := acc_fold M (List.finRange Kc) _ (Finset.univ.sup size) (fun k => (size k : ℝ) / 2)
    (fun k => ∑ m, (t k m).val ^ 2) (fun k => ∀ m, (M.mul_rn (t k m) (t k m)).IsFin)
    (fun k => by positivity) (fun k => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (by
      intro acc k _ r hr
      obtain ⟨sq, hsq, hr⟩ := Prog.mem_bind.1 hr
      rw [Prog.mem_pure] at hr
      have h := row_square.acc M hsq 0
      exact ⟨sq 0, h.1.mono (Finset.le_sup (Finset.mem_univ k)) (Finset.sum_nonneg fun _ _ => sq_nonneg _), h.2, hr⟩)
    hS
  obtain ⟨acc, good⟩ := fold
  have lsum : ∀ g : Fin Kc → ℝ, ((List.finRange Kc).map g).sum = ∑ k, g k := fun g => by
    rw [← List.ofFn_eq_map, List.sum_ofFn]
  set z : Float64Val := zero_or_nan (largest.lt (lit M (2 ^ (-52 : ℤ)))) with hz
  have z_nn : NonNegOrInf z := by
    rw [hz]; unfold zero_or_nan; split_ifs
    · exact nonNegOrInf_zero
    · exact ⟨by simp, fun h => h.elim⟩
  refine ⟨nonNegOrInf_add_rn M acc.1 z_nn, fun ef => ?_⟩
  change (M.add_rn S z).IsFin at ef
  change ((∀ k m, (ComplexF.IsFin ((b k m).hi, (b k m).ihi))) → _ ≤ _ * Real.sqrt (M.add_rn S z).val + _) ∧ _
  have hf := add_rn_isFin_args M ef
  have test : largest.lt (lit M (2 ^ (-52 : ℤ))) := by
    by_contra h
    have : z = Float64Val.nan := by rw [hz]; unfold zero_or_nan; rw [if_neg h]
    rw [this] at hf
    exact hf.2
  have z0 : z = float64Zero := by rw [hz]; unfold zero_or_nan; rw [if_pos test]
  have eS : (M.add_rn S z).val = S.val := by
    rw [add_rn_val M ef, z0]
    have : S.val + float64Zero.val = S.val := by simp [float64Zero, Float64Val.val]
    rw [this]
    exact rn_of_unbounded M (isFloat64Unbounded_val hf.1)
  constructor
  · intro ampf
    rw [eS]
    have gp : ∀ k m, (M.mul_rn (t k m) (t k m)).IsFin := fun k m => good hf.1 k (List.mem_finRange k) m
    have zsum : ((List.finRange Kc).map fun k => (size k : ℝ) / 2).sum = (N : ℝ) / 2 := by
      rw [lsum, ← Finset.sum_div, hN, Nat.cast_sum]
    have Xsum : ((List.finRange Kc).map fun k => ∑ m, (t k m).val ^ 2).sum
        = ∑ i : Σ k : Fin Kc, Fin (size k), (t i.1 i.2).val ^ 2 := by
      rw [lsum, Fintype.sum_sigma]
    rw [zsum, Xsum, List.length_finRange] at acc
    have card : Fintype.card (Σ k : Fin Kc, Fin (size k)) = N := by
      rw [Fintype.card_sigma, hN]; simp
    have dN : Finset.univ.sup size + Kc ≤ N + 1 := by
      rcases Nat.eq_zero_or_pos Kc with h | h
      · subst h; simp
      · haveI : Nonempty (Fin Kc) := ⟨⟨0, h⟩⟩
        obtain ⟨k0, -, hk0⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty size
        have h2 : (Finset.univ.erase k0).card • 1 ≤ ∑ k ∈ Finset.univ.erase k0, size k :=
          Finset.card_nsmul_le_sum _ _ _ fun k _ => chunks k
        rw [Finset.card_erase_of_mem (Finset.mem_univ k0), Finset.card_univ, Fintype.card_fin, smul_eq_mul,
          mul_one] at h2
        have h3 := Finset.add_sum_erase Finset.univ size (Finset.mem_univ k0)
        omega
    have h := row_error M (δ := fun i : Σ k : Fin Kc, Fin (size k) =>
        ‖ComplexF.val ((b i.1 i.2).hi, (b i.1 i.2).ihi) - Z i.1 i.2‖) (t := fun i => (t i.1 i.2).val)
      acc hf.1 card dN (by positivity) le_rfl keys_le (fun i => by
        rw [abs_of_nonneg (norm_nonneg _)]
        exact mid_error M (b_encl i.1 i.2) (hlow i.1 i.2) (mul_rn_isFin_args M (gp i.1 i.2)).1
          (ampf i.1 i.2).1 (ampf i.1 i.2).2)
    refine h.trans (add_le_add le_rfl ?_)
    have h4 : (3 / 4 : ℝ) * 2 ^ (-537 : ℤ) ≤ 2 ^ (-536 : ℤ) :=
      (mul_le_of_le_one_left (by positivity) (by norm_num)).trans (pow2_le (by norm_num))
    have h5 := mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg (N : ℝ))
    linarith
  · intro s j Df
    change ComplexF.IsFin ((T s j).hi, (T s j).ihi) at Df
    change ‖ComplexF.val ((T s j).hi, (T s j).ihi) - E s j‖ ≤ _
    obtain ⟨⟨i0, hi0⟩, hall⟩ := hmax
    set i := finProdFinEquiv (s, j) with hi
    have ei : finProdFinEquiv.symm i = (s, j) := by rw [hi, Equiv.symm_apply_apply]
    have le : (dist s j).le largest := by
      rcases hall with hnan | hall
      · rw [hnan] at test
        simp [Float64Val.lt] at test
      · have := hall i
        dsimp only at this
        rwa [ei] at this
    obtain ⟨a, ha, hd⟩ := Prog.mem_bind.1 (hdist s j)
    rw [Prog.mem_pure] at hd
    have nn : NonNegOrInf (dist s j) := by
      rw [hd]; exact nonNegOrInf_add_rn M ha.1 (T_encl s j).1
    have L52 := lit_exact M (x := (2 : ℝ) ^ (-52 : ℤ)) (isFloat64_zpow (by norm_num) (by norm_num))
    obtain ⟨lv, hlv, el⟩ := exists_finite_of_isFin L52.1
    have lvv : lv = 2 * u := by
      have := L52.2
      rw [el] at this
      simp only [Float64Val.val] at this
      rw [this]; unfold u; norm_num
    rw [el] at test
    have fin : (dist s j).IsFin ∧ (dist s j).val < 2 * u := by
      have nn1 := nn.1
      revert le test nn1
      cases dist s j <;> cases largest <;> simp [Float64Val.le, Float64Val.lt, Float64Val.IsFin, Float64Val.val]
      intro h1 h2
      linarith
    have ft : (M.add_rn a (T s j).rad).IsFin := hd ▸ fin.1
    have h := mid_error M (T_encl s j) ha ft Df.1 Df.2
    rw [← hd] at h
    refine h.trans ?_
    -- the tested number is a double below `2u`, so it is at most `2u (1 - u)`
    have below : (dist s j).val ≤ 2 * u - 2 ^ (-105 : ℤ) := by
      have hu : IsFloat64Unbounded (dist s j).val := isFloat64Unbounded_val fin.1
      have pos : 0 ≤ (dist s j).val := nn.2 fin.1
      obtain ⟨mm, ee, hm, he, hx⟩ := hu
      by_contra hc
      push Not at hc
      have h1 := fin.2
      have e2u : 2 * u = (2 : ℝ) ^ (-52 : ℤ) := by unfold u; norm_num
      rw [e2u] at h1 hc
      rw [hx] at h1 hc
      have mm0 : (0 : ℝ) ≤ mm := by
        have := pos
        rw [hx] at this
        exact (mul_nonneg_iff_of_pos_right (by positivity)).1 this
      have mmR : (mm : ℝ) ≤ 2 ^ 53 - 1 := by
        have : mm ≤ 2 ^ 53 - 1 := (le_abs_self _).trans hm
        exact_mod_cast this
      rcases le_or_gt ee (-105) with h2 | h2
      · have h3 : (mm : ℝ) * 2 ^ ee ≤ (2 ^ 53 - 1) * 2 ^ (-105 : ℤ) :=
          mul_le_mul mmR (zpow_le_zpow_right₀ one_le_two h2) (by positivity) (by norm_num)
        have h4 : ((2 : ℝ) ^ 53 - 1) * 2 ^ (-105 : ℤ) = 2 ^ (-52 : ℤ) - 2 ^ (-105 : ℤ) := by norm_num
        linarith
      · -- both sides are whole multiples of `2^-104`
        obtain ⟨k, hk⟩ : ∃ k : ℕ, ee = -104 + (k : ℤ) := ⟨(ee + 104).toNat, by omega⟩
        have e3 : (mm : ℝ) * 2 ^ ee = ((mm * 2 ^ k : ℤ) : ℝ) * 2 ^ (-104 : ℤ) := by
          rw [hk, zpow_add₀ two_ne_zero, zpow_natCast]; push_cast; ring
        have e4 : (2 : ℝ) ^ (-52 : ℤ) = ((2 ^ 52 : ℤ) : ℝ) * 2 ^ (-104 : ℤ) := by push_cast; norm_num
        have e5 : (2 : ℝ) ^ (-105 : ℤ) = (1 / 2) * 2 ^ (-104 : ℤ) := by norm_num
        rw [e3] at h1 hc
        rw [e4] at h1
        rw [e4, e5, ← sub_mul] at hc
        have p : (0 : ℝ) < 2 ^ (-104 : ℤ) := by positivity
        have c1 := lt_of_mul_lt_mul_right h1 p.le
        have c2 := lt_of_mul_lt_mul_right hc p.le
        obtain ⟨q, hq⟩ : ∃ q : ℤ, q = mm * 2 ^ k := ⟨_, rfl⟩
        obtain ⟨r, hr⟩ : ∃ r : ℤ, r = 2 ^ 52 := ⟨_, rfl⟩
        rw [← hq, ← hr] at c1 c2
        have c3 : q < r := by exact_mod_cast c1
        have c4 : (q : ℝ) ≤ (r : ℝ) - 1 := by
          have h5 : q ≤ r - 1 := by omega
          exact_mod_cast h5
        linarith
    have k : (1 + 602 / 100 * u) * (2 * u - 2 ^ (-105 : ℤ)) + 2 ^ (-998 : ℤ) ≤ 201 / 100 * u := by
      have h1 : (2 : ℝ) ^ (-998 : ℤ) ≤ 2 ^ (-105 : ℤ) := pow2_le (by norm_num)
      have h2 : (1 + 602 / 100 * u) * (2 * u - 2 ^ (-105 : ℤ)) + 2 ^ (-105 : ℤ) ≤ 201 / 100 * u := by
        unfold u; norm_num
      exact le_trans (add_le_add le_rfl h1) h2
    have h2 := mul_le_mul_of_nonneg_left below (show 0 ≤ 1 + 602 / 100 * u by positivity)
    linarith

/-- The assumptions of `test_field_analysis.contract` hold for one key, one sample and zero balls. -/
example : ∃ b : ComplexBall, EnclosesC b 0 ∧ (∀ _k : Fin 1, 0 < 1) ∧ (∑ _k : Fin 1, 1) ≤ 10 ^ 8 := by
  refine ⟨⟨float64Zero, float64Zero, float64Zero, float64Zero, float64Zero⟩, ?_, fun _ => Nat.one_pos, by simp⟩
  refine ⟨nonNegOrInf_zero, ?_⟩
  have f0 : IsFloat64 (0 : ℝ) := by simpa using isFloat64_natCast (n := 0) (by norm_num)
  simp only [WideValidComplex, float64Zero]
  refine ⟨le_rfl, ?_, ?_, ?_⟩ <;> simp [partErrSq, WidePart, WideSizeCond, f0]

/-! ## `analyse_samples`, lines 519-527 -/

/-- `analyse_samples`. `R` nodes, `nS` samples, `K` keys. `y` the balls of the real function at the samples, `D` the
matrix of `test_field_analysis` (columns: key, then real or imaginary part). Line 522: the product `@` of
`arith/fma_products.py`, then the quotient by `nS`. Lines 523-524: the two root mean squares. Line 525: the allowance;
`n**.5` is a power of Python (relative error `2u`). Line 526: the square. -/
noncomputable irreducible_def analyse_samples (M M0 : ArithModel) (lastError : List Bool → Prog ℤ) {R nS K : ℕ}
    (y : Fin R → Fin nS → RealBall) (D : Fin nS → Fin (K * 2) → Float64Val) :
    Prog ((Fin R → Fin (K * 2) → Float64Val) × (Fin R → Float64Val)) := do
  let P ← arith.fma_products.product M0 lastError (k := .real) (fun ν s => ((y ν s).hi : Float64Val)) D
  let amp ← Prog.each fun ν : Fin R => Prog.each fun c : Fin (K * 2) =>
    torch_div_number M (P ν c) (lit M nS)
  let sr ← row_square M fun ν s => M.add_rn (y ν s).lo.abs (y ν s).rad
  let qr ← Prog.each fun ν => torch_div_number M (sr ν) (lit M nS)
  let sh ← row_square M fun ν s => (y ν s).hi
  let qh ← Prog.each fun ν => torch_div_number M (sh ν) (lit M nS)
  let pw ← Lib.rel True (2 * u) (Real.sqrt ((K * 2 : ℕ) : ℝ))
  let allowance := M.mul_rn (M.mul_rn pw (M.add_rn (M.mul_rn (lit M (101 / 100)) (lit M nS)) (lit M 4)))
    (lit M (2 ^ (-53 : ℤ)))
  let err2 := fun ν =>
    let z := M.add_rn (M.sqrt_rn (qr ν)) (M.mul_rn (M.sqrt_rn (qh ν)) allowance)
    M.mul_rn z z
  pure (amp, err2)

theorem analyse_samples.exists_result (M M0 : ArithModel) {lastError : List Bool → Prog ℤ}
    (one : (0 : ℤ) ∈ lastError [true]) (two : (0 : ℤ) ∈ lastError [true, true]) {R nS K : ℕ}
    (y : Fin R → Fin nS → RealBall) (D : Fin nS → Fin (K * 2) → Float64Val)
    (room : arith.fma_products.ceil_div R 64 * arith.fma_products.ceil_div (K * 2) 64 < 2 ^ 31) :
    ∃ r, r ∈ analyse_samples M M0 lastError y D := by
  rw [analyse_samples_def]
  refine Prog.exists_bind (arith.fma_products.exists_product M0 one two (k := .real) _ _ room) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun _ => Prog.exists_each fun _ =>
    torch_div_number.exists_result M _ _) fun _ _ => ?_
  refine Prog.exists_bind (row_square.exists_result M _) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun _ => torch_div_number.exists_result M _ _) fun _ _ => ?_
  refine Prog.exists_bind (row_square.exists_result M _) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun _ => torch_div_number.exists_result M _ _) fun _ _ => ?_
  exact Prog.exists_bind (Lib.exists_rel (by linarith [u_nonneg])) fun _ _ => Prog.exists_pure _

/-- A quotient by a number of Python: two roundings and one loss below the normal numbers. -/
lemma div_number (M : ArithModel) {x q : Float64Val} {n : ℕ} (hn : 0 < n) (hn' : n ≤ 2 ^ 52)
    (h : q ∈ torch_div_number M x (lit M n)) (f : q.IsFin) :
    x.IsFin ∧ |q.val - x.val / n| ≤ (2 * u + u ^ 2) * |x.val / n| + etaMin := by
  have u0 := u_nonneg
  have e0 := etaMin_pos
  have nR : (0 : ℝ) < n := by exact_mod_cast hn
  have nR' : (n : ℝ) ≤ 2 ^ 52 := by exact_mod_cast hn'
  obtain ⟨lf, lv⟩ := lit_exact M (x := (n : ℝ)) (isFloat64_natCast (by omega))
  rcases h with rfl | rfl
  · have h1 := mul_rn_isFin_args M f
    have h2 := div_rn_val M (a := float64One) trivial lf h1.2
    refine ⟨h1.1, ?_⟩
    have h3 := mul_rn_abs_err M f
    have one : float64One.val = 1 := rfl
    rw [h2, lv, one] at h3
    have ni : (2 : ℝ) ^ (-1022 : ℤ) ≤ |(1 : ℝ) / n| := by
      rw [abs_of_pos (by positivity)]
      refine le_trans ?_ (one_div_le_one_div_of_le nR nR')
      exact (pow2_le (show (-1022 : ℤ) ≤ -52 by norm_num)).trans (by norm_num)
    have h4 := rn_rel_err_of_ge M ni
    set ρ := M.rn (1 / (n : ℝ)) with hρ
    rw [abs_of_pos (show (0 : ℝ) < 1 / n by positivity)] at h4
    have h5 : |x.val * ρ - x.val / n| ≤ u * |x.val / n| := by
      have e : x.val * ρ - x.val / n = x.val * (ρ - 1 / n) := by ring
      rw [e, abs_mul]
      refine (mul_le_mul_of_nonneg_left h4 (abs_nonneg _)).trans_eq ?_
      rw [abs_div, abs_of_pos nR]; ring
    have h6 : |x.val * ρ| ≤ (1 + u) * |x.val / n| := by
      have := abs_sub_abs_le_abs_sub (x.val * ρ) (x.val / n)
      linarith
    have h7 := mul_le_mul_of_nonneg_left h6 u0
    have h8 := abs_sub_le (M.mul_rn x (M.div_rn float64One (lit M n))).val (x.val * ρ) (x.val / n)
    nlinarith [h3, h5, h7, h8]
  · have h1 := div_rn_isFin_left M f
    refine ⟨h1, ?_⟩
    rw [div_rn_val M h1 lf f, lv]
    have h3 := abs_rn_sub_le M (x.val / n)
    have h4 : u * |x.val / n| ≤ (2 * u + u ^ 2) * |x.val / n| :=
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg u]) (abs_nonneg _)
    linarith

private lemma rms_div {S X η c : ℝ} {a : ℝ} (S0 : 0 ≤ S) (X0 : 0 ≤ X) (aR : 0 < a) (η0 : 0 ≤ η)
    (h1 : Real.sqrt X ≤ c * Real.sqrt S + 101 / 100 * Real.sqrt (a / 2 * η)) :
    Real.sqrt (X / a) ≤ c * Real.sqrt (S / a) + 101 / 100 * Real.sqrt (1 / 2 * η) := by
  have sa : 0 < Real.sqrt a := Real.sqrt_pos.2 aR
  rw [Real.sqrt_div X0, Real.sqrt_div S0, div_le_iff₀ sa]
  have e : a / 2 * η = (1 / 2 * η) * a := by ring
  rw [e, Real.sqrt_mul (mul_nonneg (by norm_num) η0)] at h1
  refine h1.trans (le_of_eq ?_)
  field_simp

private lemma rms_quot {z q : ℝ} (z0 : 0 ≤ z) (q0 : 0 ≤ q) (dq : |q - z| ≤ (2 * u + u ^ 2) * |z| + etaMin) :
    Real.sqrt z ≤ (1 + 11 / 10 * u) * (Real.sqrt q + Real.sqrt etaMin) := by
  have u0 := u_nonneg
  have e0 := etaMin_pos
  rw [abs_of_nonneg z0] at dq
  have h4 := (abs_le.mp dq).1
  have h5 : z ≤ (1 + 11 / 10 * u) ^ 2 * (q + etaMin) := by
    have k : 1 ≤ (1 + 11 / 10 * u) ^ 2 * (1 - (2 * u + u ^ 2)) := by unfold u; norm_num
    have h6 : (1 - (2 * u + u ^ 2)) * z ≤ q + etaMin := by linarith only [h4]
    calc z ≤ ((1 + 11 / 10 * u) ^ 2 * (1 - (2 * u + u ^ 2))) * z := le_mul_of_one_le_left z0 k
      _ = (1 + 11 / 10 * u) ^ 2 * ((1 - (2 * u + u ^ 2)) * z) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h6 (sq_nonneg _)
  have h6 : Real.sqrt (q + etaMin) ≤ Real.sqrt q + Real.sqrt etaMin := by
    rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), add_sq, Real.sq_sqrt q0,
      Real.sq_sqrt e0.le]
    have := mul_nonneg (Real.sqrt_nonneg q) (Real.sqrt_nonneg etaMin)
    linarith only [this]
  have c0 : (0 : ℝ) ≤ 1 + 11 / 10 * u := by positivity
  calc Real.sqrt z ≤ Real.sqrt ((1 + 11 / 10 * u) ^ 2 * (q + etaMin)) := Real.sqrt_le_sqrt h5
    _ = (1 + 11 / 10 * u) * Real.sqrt (q + etaMin) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq c0]
    _ ≤ _ := mul_le_mul_of_nonneg_left h6 c0

private lemma rms_combine {a x y w r H t η : ℝ} (a0 : 0 ≤ a) (aR' : a ≤ 10 ^ 6) (r0 : 0 ≤ r) (t0 : 0 ≤ t)
    (η0 : 0 ≤ η) (ηt : η ≤ t / 10 ^ 6)
    (h2 : x ≤ (1 + (a + 1) * u) * y + 101 / 100 * H) (h3 : y ≤ (1 + 11 / 10 * u) * (w + t))
    (h7 : w ≤ (1 + 101 / 100 * u) * (r + η)) (half : H ≤ 71 / 100 * t) :
    x ≤ (1 + (a + 9 / 2) * u) * r + 2 * t := by
  have u0 := u_nonneg
  have au : a * u ≤ 1 / 1000 := le_trans (mul_le_mul_of_nonneg_right aR' u0) (by unfold u; norm_num)
  have u1 : u ≤ 1 / 1000 := by unfold u; norm_num
  have c1 : (0 : ℝ) ≤ 1 + (a + 1) * u := add_nonneg zero_le_one (mul_nonneg (by linarith only [a0]) u0)
  have c2 : (0 : ℝ) ≤ 1 + 11 / 10 * u := by positivity
  have fac : (1 + (a + 1) * u) * ((1 + 11 / 10 * u) * (1 + 101 / 100 * u)) ≤ 1 + (a + 9 / 2) * u := by
    have p1 := mul_le_mul_of_nonneg_right au u0
    have p2 := mul_le_mul_of_nonneg_right u1 u0
    have p3 := mul_le_mul_of_nonneg_right p1 u0
    have p4 := mul_le_mul_of_nonneg_right p2 u0
    nlinarith only [p1, p2, p3, p4, u0]
  have b1 : (a + 9 / 2) * u ≤ 1 / 100 :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith only [aR'] : a + 9 / 2 ≤ 2 * 10 ^ 6) u0) (by unfold u; norm_num)
  have b2 : (a + 1) * u ≤ 1 / 100 :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith only [aR'] : a + 1 ≤ 2 * 10 ^ 6) u0) (by unfold u; norm_num)
  have h11 := h3.trans (mul_le_mul_of_nonneg_left (add_le_add h7 (le_refl t)) c2)
  have h12 := h2.trans (add_le_add (mul_le_mul_of_nonneg_left h11 c1) (mul_le_mul_of_nonneg_left half (by norm_num)))
  have h13 := mul_le_mul_of_nonneg_right fac (add_nonneg r0 η0)
  have b3 : (1 + (a + 9 / 2) * u) * η ≤ (101 / 100) * η :=
    mul_le_mul_of_nonneg_right (by linarith only [b1]) η0
  have u2 : 1 + 11 / 10 * u ≤ 1001 / 1000 := by unfold u; norm_num
  have b4 : (1 + (a + 1) * u) * ((1 + 11 / 10 * u) * t) ≤ (101 / 100) * ((1001 / 1000) * t) :=
    mul_le_mul (by linarith only [b2]) (mul_le_mul_of_nonneg_right u2 t0) (mul_nonneg c2 t0) (by norm_num)
  linarith only [h12, h13, b3, b4, ηt, t0]

/-- A root mean square: `√(Σt²/a) ≤ (1+(a+9/2)u) rr + 2·2^-537`. -/
private lemma rms (M : ArithModel) {a : ℕ} {t : Fin a → ℝ} {S q : Float64Val} (ha : 0 < a) (ha' : a ≤ 10 ^ 6)
    (acc : Acc M a (a / 2) (∑ s, t s ^ 2) S) (hq : q ∈ torch_div_number M S (lit M a)) (f : (M.sqrt_rn q).IsFin) :
    S.IsFin ∧ 0 ≤ (M.sqrt_rn q).val ∧
      Real.sqrt ((∑ s, t s ^ 2) / a) ≤ (1 + ((a : ℝ) + 9 / 2) * u) * (M.sqrt_rn q).val + 2 * 2 ^ (-537 : ℤ) := by
  have u0 := u_nonneg
  have e0 := etaMin_pos
  have hqf := sqrt_rn_isFin_args M f
  obtain ⟨Sf, dq⟩ := div_number M ha (ha'.trans (by norm_num)) hq hqf.1
  have aR : (0 : ℝ) < a := by exact_mod_cast ha
  have aR' : (a : ℝ) ≤ 10 ^ 6 := by exact_mod_cast ha'
  have au : (a : ℝ) * u ≤ 1 / 1000 := le_trans (mul_le_mul_of_nonneg_right aR' u0) (by unfold u; norm_num)
  have rv : (M.sqrt_rn q).val = M.rn (Real.sqrt q.val) := sqrt_rn_val M f
  have r0 : 0 ≤ (M.sqrt_rn q).val := by rw [rv]; exact rn_nonneg M (Real.sqrt_nonneg _)
  refine ⟨Sf, r0, ?_⟩
  have X0 : 0 ≤ ∑ s, t s ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have S0 : 0 ≤ S.val := acc.1.2 Sf
  have q0 : 0 ≤ q.val := hqf.2
  have h2 := rms_div S0 X0 aR e0.le (acc.sqrt_le Sf X0 (by positivity) au)
  have h3 := rms_quot (div_nonneg S0 aR.le) q0 dq
  rw [sqrt_etaMin] at h3
  have h7 : Real.sqrt q.val ≤ (1 + 101 / 100 * u) * ((M.sqrt_rn q).val + etaMin) := by
    have h8 := rn_ge M (Real.sqrt q.val) (Real.sqrt_nonneg _)
    rw [← rv] at h8
    have k : 1 ≤ (1 + 101 / 100 * u) * (1 - u) := by unfold u; norm_num
    have h9 := mul_le_mul_of_nonneg_right k (Real.sqrt_nonneg q.val)
    have h10 := mul_le_mul_of_nonneg_left (show (1 - u) * Real.sqrt q.val ≤ (M.sqrt_rn q).val + etaMin by
      linarith only [h8, e0]) (show 0 ≤ 1 + 101 / 100 * u by positivity)
    rw [one_mul] at h9
    rw [mul_assoc] at h9
    exact h9.trans h10
  have half : Real.sqrt (1 / 2 * etaMin) ≤ 71 / 100 * 2 ^ (-537 : ℤ) := by
    rw [Real.sqrt_mul (by norm_num), sqrt_etaMin]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  exact rms_combine aR.le aR' r0 (by positivity) e0.le etaMin_le_t h2 h3 h7 half

/-- `Σ_{s<N} e^{-2πi d s/N}` for `|d| < N`. -/
lemma root_sum (N : ℕ) (d : ℤ) (hd : |d| < N) :
    ∑ s : Fin N, Complex.exp (-(((2 * Real.pi * (d * s.val) / N : ℝ) : ℂ) * Complex.I))
      = if d = 0 then (N : ℂ) else 0 := by
  have N0 : (N : ℂ) ≠ 0 := by
    have : 0 < N := by
      rcases Nat.eq_zero_or_pos N with h | h
      · rw [h] at hd; exact absurd hd (not_lt.2 (by simp))
      · exact h
    exact_mod_cast this.ne'
  split_ifs with h
  · simp [h]
  set ζ := Complex.exp (-(((2 * Real.pi * d / N : ℝ) : ℂ) * Complex.I)) with hζ
  have term : ∀ s : Fin N, Complex.exp (-(((2 * Real.pi * (d * s.val) / N : ℝ) : ℂ) * Complex.I)) = ζ ^ s.val := by
    intro s
    rw [hζ, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  rw [Finset.sum_congr rfl fun s _ => term s, Fin.sum_univ_eq_sum_range (fun i => ζ ^ i)]
  have ne : ζ ≠ 1 := by
    intro h1
    rw [hζ, Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    have h2 : (-(d : ℂ) / N) * (2 * Real.pi * Complex.I) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [← hn]; push_cast; ring
    have h3 := mul_right_cancel₀ Complex.two_pi_I_ne_zero h2
    rw [div_eq_iff N0] at h3
    have h4 : -d = n * (N : ℤ) := by exact_mod_cast h3
    have h5 : (N : ℤ) ∣ d := ⟨-n, by linear_combination -h4⟩
    exact h (Int.eq_zero_of_abs_lt_dvd h5 hd)
  have pw : ζ ^ N = 1 := by
    rw [hζ, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    exact ⟨-d, by push_cast; field_simp⟩
  rw [geom_sum_eq ne, pw, sub_self, zero_div]

/-- The harmonics of keys that are different and small against the grid are orthogonal over the samples. -/
private lemma orthogonal (N1 N2 : ℕ) (j k : ℤ × ℤ) (hj : 2 * |j.1| < N1 ∧ 2 * |j.2| < N2)
    (hk : 2 * |k.1| < N1 ∧ 2 * |k.2| < N2) :
    ∑ s : Fin (N1 * N2), orbit.torus.entry N1 N2 j (finProdFinEquiv.symm s).1.val (finProdFinEquiv.symm s).2.val
        * (starRingEnd ℂ) (orbit.torus.entry N1 N2 k (finProdFinEquiv.symm s).1.val (finProdFinEquiv.symm s).2.val)
      = if j = k then ((N1 * N2 : ℕ) : ℂ) else 0 := by
  have h1 : |j.1 - k.1| < N1 := by
    have := abs_sub j.1 k.1; omega
  have h2 : |j.2 - k.2| < N2 := by
    have := abs_sub j.2 k.2; omega
  have term : ∀ s1 s2 : ℕ, orbit.torus.entry N1 N2 j s1 s2 * (starRingEnd ℂ) (orbit.torus.entry N1 N2 k s1 s2)
      = Complex.exp (-(((2 * Real.pi * (((j.1 - k.1 : ℤ) : ℝ) * s1) / N1 : ℝ) : ℂ) * Complex.I))
        * Complex.exp (-(((2 * Real.pi * (((j.2 - k.2 : ℤ) : ℝ) * s2) / N2 : ℝ) : ℂ) * Complex.I)) := by
    intro s1 s2
    unfold orbit.torus.entry
    rw [← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  rw [← finProdFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply, term]
  rw [Fintype.sum_prod_type]
  dsimp only
  rw [← Finset.sum_mul_sum, root_sum N1 _ h1, root_sum N2 _ h2]
  by_cases e : j = k
  · subst e; simp
  · rw [if_neg e]
    have : j.1 - k.1 ≠ 0 ∨ j.2 - k.2 ≠ 0 := by
      by_contra h
      push Not at h
      exact e (Prod.ext (by omega) (by omega))
    rcases this with h | h
    · rw [if_neg h, zero_mul]
    · rw [if_neg h, mul_zero]

/-- Bessel's inequality over the samples. -/
private lemma bessel {K a : ℕ} (E : Fin a → Fin K → ℂ)
    (orth : ∀ k l, ∑ s, E s k * (starRingEnd ℂ) (E s l) = if k = l then (a : ℂ) else 0) (r : Fin a → ℝ) :
    ∑ k, ‖∑ s, (r s : ℂ) * E s k‖ ^ 2 ≤ a * ∑ s, r s ^ 2 := by
  set c : Fin K → ℂ := fun k => ∑ s, (r s : ℂ) * E s k with hc
  set g : Fin a → ℂ := fun s => ∑ k, (starRingEnd ℂ) (c k) * E s k with hg
  set X := ∑ k, ‖c k‖ ^ 2 with hX
  have X0 : 0 ≤ X := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have nsq : ∀ w : ℂ, ((‖w‖ ^ 2 : ℝ) : ℂ) = (starRingEnd ℂ) w * w := fun w => by
    rw [Complex.conj_mul']; push_cast; ring
  have h1 : (X : ℂ) = ∑ s, (r s : ℂ) * g s := by
    have : (X : ℂ) = ∑ k, (starRingEnd ℂ) (c k) * c k := by
      rw [hX]; push_cast
      exact Finset.sum_congr rfl fun k _ => by rw [Complex.conj_mul']
    rw [this]
    simp only [hg, hc, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun k _ => by ring
  clear_value c
  have h2 : ∑ s, ‖g s‖ ^ 2 = a * X := by
    have h3 : ((∑ s, ‖g s‖ ^ 2 : ℝ) : ℂ) = ((a * X : ℝ) : ℂ) := by
      have e1 : ((∑ s, ‖g s‖ ^ 2 : ℝ) : ℂ)
          = ∑ k, ∑ l, (starRingEnd ℂ) (c k) * c l * ∑ s, E s k * (starRingEnd ℂ) (E s l) := by
        have e2 : ∀ s, ((‖g s‖ ^ 2 : ℝ) : ℂ)
            = ∑ k, ∑ l, (starRingEnd ℂ) (c k) * c l * (E s k * (starRingEnd ℂ) (E s l)) := by
          intro s
          rw [nsq, mul_comm]
          have e3 : (starRingEnd ℂ) (g s) = ∑ l, c l * (starRingEnd ℂ) (E s l) := by
            rw [hg]; simp only [map_sum, map_mul, Complex.conj_conj]
          rw [e3]
          change (∑ k, (starRingEnd ℂ) (c k) * E s k) * _ = _
          rw [Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
        rw [Complex.ofReal_sum]
        rw [Finset.sum_congr rfl fun s _ => e2 s, Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => by rw [Finset.mul_sum]
      rw [e1]
      simp only [orth, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [hX]; push_cast
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [Complex.conj_mul']; ring
    exact_mod_cast h3
  have h4 : X ≤ ∑ s, |r s| * ‖g s‖ := by
    have h5 : ‖(X : ℂ)‖ ≤ ∑ s, |r s| * ‖g s‖ := by
      rw [h1]
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun s _ => ?_))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg X0] at h5
  have h6 : (∑ s, |r s| * ‖g s‖) ^ 2 ≤ (∑ s, r s ^ 2) * (a * X) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun s => |r s|) (fun s => ‖g s‖)
    simp only [sq_abs] at this
    rwa [h2] at this
  have h7 : X * X ≤ (a * ∑ s, r s ^ 2) * X := by
    have h8 := pow_le_pow_left₀ X0 h4 2
    calc X * X = X ^ 2 := by ring
      _ ≤ _ := h8.trans h6
      _ = _ := by ring
  rcases X0.eq_or_lt with h | h
  · rw [← h]; exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · exact le_of_mul_le_mul_right h7 h

/-- Real part (`p = 0`) or imaginary part. -/
def part (p : Fin 2) (z : ℂ) : ℝ := if p = 0 then z.re else z.im

private lemma l2_parts {K : ℕ} (w : Fin K → ℂ) :
    l2 (fun p : Fin K × Fin 2 => part p.2 (w p.1)) = l2 (fun k => ‖w k‖) := by
  unfold l2
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply]
  simp [part, sq]

private lemma rn_down (M : ArithModel) {x : ℝ} (hx : (2 : ℝ) ^ (-60 : ℤ) ≤ x) : (1 - u) * x ≤ M.rn x := by
  have x0 : 0 ≤ x := le_trans (by positivity) hx
  have h : (2 : ℝ) ^ (-1022 : ℤ) ≤ |x| := by
    rw [abs_of_nonneg x0]; exact (pow2_le (by norm_num)).trans hx
  have h2 := (abs_le.mp (rn_rel_err_of_ge M h)).1
  rw [abs_of_nonneg x0] at h2
  linarith only [h2]

/-- The sum `1.01 nS + 4` of line 525 as computed. -/
private lemma allowance_sum (M : ArithModel) {a : ℕ} (nonempty : 0 < a) (samples : a ≤ 10 ^ 6)
    (alf : (M.add_rn (M.mul_rn (lit M (101 / 100)) (lit M a)) (lit M 4)).IsFin) :
    (1 - u) ^ 3 * (101 / 100 * a + 4) ≤ (M.add_rn (M.mul_rn (lit M (101 / 100)) (lit M a)) (lit M 4)).val := by
  have u0 := u_nonneg
  have e0 := etaMin_pos
  have aR : (0 : ℝ) < a := by exact_mod_cast nonempty
  have a1 : (1 : ℝ) ≤ a := by exact_mod_cast nonempty
  have h4 := add_rn_isFin_args M alf
  have l101 := lit_val M (x := 101 / 100) (le_omegaMax_of_le (by
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 101 / 100)]
    exact le_trans (by norm_num : (101 : ℝ) / 100 ≤ 2 ^ (1 : ℤ)) (pow2_le (by norm_num))))
  have la := lit_exact M (x := (a : ℝ)) (isFloat64_natCast (by omega))
  have l4 := lit_exact M (x := (4 : ℝ)) (by simpa using isFloat64_natCast (n := 4) (by norm_num))
  have pos : ∀ x : ℝ, (2 : ℝ) ^ (-60 : ℤ) ≤ x → (1 - u) * x ≤ M.rn x := fun x hx => rn_down M hx
  have one : 0 ≤ 1 - u := one_sub_u_nonneg
  have half : (1 : ℝ) / 2 ≤ 1 - u := by unfold u; norm_num
  have c101 : (1 - u) * (101 / 100) ≤ (lit M (101 / 100)).val := by
    rw [l101.2]
    exact pos _ (by norm_num)
  have m1 : (1 - u) ^ 2 * (101 / 100 * a) ≤ (M.mul_rn (lit M (101 / 100)) (lit M a)).val := by
    rw [mul_rn_val M h4.1, la.2]
    have h7 : (1 - u) * (101 / 100) * a ≤ (lit M (101 / 100)).val * a := mul_le_mul_of_nonneg_right c101 aR.le
    have h8 : (1 : ℝ) / 2 ≤ (lit M (101 / 100)).val * a := by
      refine le_trans ?_ h7
      have h9 : (1 : ℝ) / 2 * (101 / 100) * 1 ≤ (1 - u) * (101 / 100) * a :=
        mul_le_mul (mul_le_mul_of_nonneg_right half (by norm_num)) a1 (by norm_num)
          (mul_nonneg one (by norm_num))
      linarith
    refine le_trans ?_ (pos _ (le_trans (by norm_num) h8))
    have := mul_le_mul_of_nonneg_left h7 one
    nlinarith [this]
  have m10 : 0 ≤ (M.mul_rn (lit M (101 / 100)) (lit M a)).val :=
    le_trans (mul_nonneg (sq_nonneg _) (by positivity)) m1
  have s : (1 - u) ^ 3 * (101 / 100 * a + 4) ≤
      (M.add_rn (M.mul_rn (lit M (101 / 100)) (lit M a)) (lit M 4)).val := by
    have h7 := one_sub_mul_le_add_rn M alf (add_nonneg m10 (by rw [l4.2]; norm_num))
    rw [l4.2] at h7
    refine le_trans ?_ h7
    have h8 : (1 - u) ^ 2 * (101 / 100 * a + 4) ≤ (M.mul_rn (lit M (101 / 100)) (lit M a)).val + 4 := by
      have : (1 - u) ^ 2 * 4 ≤ 4 := by
        have : (1 - u) ^ 2 ≤ 1 := pow_le_one₀ one (by linarith)
        linarith
      nlinarith [m1]
    have := mul_le_mul_of_nonneg_left h8 one
    nlinarith [this]
  exact s

/-- The allowance of line 525 is not smaller than `√(2K) (1.01 nS + 4) u`, but for a factor `1 - 8u`. -/
private lemma allowance_lo (M : ArithModel) {pw al : Float64Val} {a K : ℕ} (nonempty : 0 < a) (samples : a ≤ 10 ^ 6)
    (K0 : 0 < K) (Ka : K ≤ a) (hpw : pw ∈ Lib.rel True (2 * u) (Real.sqrt ((K * 2 : ℕ) : ℝ)))
    (hal : al = M.mul_rn (M.mul_rn pw (M.add_rn (M.mul_rn (lit M (101 / 100)) (lit M a)) (lit M 4)))
      (lit M (2 ^ (-53 : ℤ)))) (alf : al.IsFin) :
    (1 - 8 * u) * (Real.sqrt 2 * Real.sqrt K * (101 / 100 * a + 4) * u) ≤ al.val := by
  have u0 := u_nonneg
  have e0 := etaMin_pos
  have aR : (0 : ℝ) < a := by exact_mod_cast nonempty
  have aR' : (a : ℝ) ≤ 10 ^ 6 := by exact_mod_cast samples
  have a1 : (1 : ℝ) ≤ a := by exact_mod_cast nonempty
  have KR : (1 : ℝ) ≤ K := by exact_mod_cast K0
  have KR' : (K : ℝ) ≤ 10 ^ 6 := le_trans (by exact_mod_cast Ka) aR'
  set sK := Real.sqrt K with hsK
  have sK0 : 0 ≤ sK := Real.sqrt_nonneg _
  have sK1 : 1 ≤ sK := Real.le_sqrt_of_sq_le (by rw [one_pow]; exact KR)
  have sK3 : sK ≤ 1000 := by
    rw [hsK, Real.sqrt_le_left (by norm_num)]; exact KR'.trans (by norm_num)
  have s2K : Real.sqrt ((K * 2 : ℕ) : ℝ) = Real.sqrt 2 * sK := by
    push_cast; rw [mul_comm, Real.sqrt_mul (by norm_num)]
  have s2 : 141 / 100 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have s2' : Real.sqrt 2 ≤ 142 / 100 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have pwval : pw.IsFin ∧ |pw.val - Real.sqrt ((K * 2 : ℕ) : ℝ)| ≤ 2 * u * |Real.sqrt ((K * 2 : ℕ) : ℝ)| := by
    have big : (1 : ℝ) ≤ |Real.sqrt ((K * 2 : ℕ) : ℝ)| := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      refine Real.le_sqrt_of_sq_le ?_
      rw [one_pow]; push_cast; linarith
    refine hpw trivial (Or.inr (le_trans ?_ big)) ?_
    · exact (zpow_le_one_of_nonpos₀ one_le_two (by norm_num))
    · rw [abs_of_nonneg (Real.sqrt_nonneg _), s2K]
      have h3 := mul_le_mul s2' sK3 sK0 (by norm_num : (0 : ℝ) ≤ 142 / 100)
      refine h3.trans ?_
      have h4 := le_omegaMax_of_le (x := 2 * (142 / 100 * 1000))
        (le_trans (by norm_num : (2 : ℝ) * (142 / 100 * 1000) ≤ 2 ^ (12 : ℤ)) (pow2_le (by norm_num)))
      linarith
  rw [hal] at alf
  have h3 := mul_rn_isFin_args M alf
  have l53 := lit_exact M (x := (2 : ℝ) ^ (-53 : ℤ)) (isFloat64_zpow (by norm_num) (by norm_num))
  have pos : ∀ x : ℝ, (2 : ℝ) ^ (-60 : ℤ) ≤ x → (1 - u) * x ≤ M.rn x := fun x hx => rn_down M hx
  have one : 0 ≤ 1 - u := one_sub_u_nonneg
  have half : (1 : ℝ) / 2 ≤ 1 - u := by unfold u; norm_num
  have s : (1 - u) ^ 3 * (101 / 100 * a + 4) ≤
      (M.add_rn (M.mul_rn (lit M (101 / 100)) (lit M a)) (lit M 4)).val := allowance_sum M nonempty samples (mul_rn_isFin_args M h3.1).2
  set S := (M.add_rn (M.mul_rn (lit M (101 / 100)) (lit M a)) (lit M 4)).val with hS
  have S4 : 4 ≤ S := by
    refine le_trans ?_ s
    have h7 : 4 ≤ (1 - u) ^ 3 * (101 / 100 * 1 + 4) := by unfold u; norm_num
    refine h7.trans (mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg one 3))
  have pw_lo : (1 - 2 * u) * (Real.sqrt 2 * sK) ≤ pw.val := by
    have h7 := (abs_le.mp pwval.2).1
    rw [abs_of_nonneg (Real.sqrt_nonneg _), s2K] at h7
    linarith
  have two : 0 ≤ 1 - 2 * u := by unfold u; norm_num
  have R1 : 1 ≤ Real.sqrt 2 * sK := by
    have := mul_le_mul s2 sK1 zero_le_one (Real.sqrt_nonneg 2)
    linarith
  have pw1 : (1 : ℝ) / 2 ≤ pw.val := by
    refine le_trans ?_ pw_lo
    have h7 : (1 : ℝ) / 2 ≤ 1 - 2 * u := by unfold u; norm_num
    exact h7.trans (le_mul_of_one_le_right two R1)
  have m2 : (1 - u) * (pw.val * S) ≤ (M.mul_rn pw (M.add_rn (M.mul_rn (lit M (101 / 100)) (lit M a)) (lit M 4))).val := by
    rw [mul_rn_val M h3.1]
    refine pos _ (le_trans (by norm_num : (2 : ℝ) ^ (-60 : ℤ) ≤ 1 / 2 * 4) ?_)
    exact mul_le_mul pw1 S4 (by norm_num) (le_trans (by norm_num) pw1)
  set m := (M.mul_rn pw (M.add_rn (M.mul_rn (lit M (101 / 100)) (lit M a)) (lit M 4))).val with hm
  have m1' : 1 ≤ m := by
    refine le_trans ?_ m2
    have h7 : (1 : ℝ) / 2 * 4 ≤ pw.val * S := mul_le_mul pw1 S4 (by norm_num) (le_trans (by norm_num) pw1)
    have := mul_le_mul half h7 (by norm_num) one
    linarith
  have e53 : (2 : ℝ) ^ (-53 : ℤ) = u := rfl
  have alval : al.val = M.rn (m * u) := by
    rw [hal, mul_rn_val M alf, l53.2, e53]
  have m3 : (1 - u) * (m * u) ≤ al.val := by
    rw [alval]
    refine pos _ ?_
    have h7 : (2 : ℝ) ^ (-60 : ℤ) ≤ 1 * u := by unfold u; norm_num
    exact h7.trans (mul_le_mul_of_nonneg_right m1' u0)
  have chain : (1 - u) ^ 5 * (1 - 2 * u) * (Real.sqrt 2 * sK * (101 / 100 * a + 4) * u) ≤ al.val := by
    have p1 : (1 - 2 * u) * (Real.sqrt 2 * sK) * ((1 - u) ^ 3 * (101 / 100 * a + 4)) ≤ pw.val * S :=
      mul_le_mul pw_lo s (mul_nonneg (pow_nonneg one 3) (by positivity)) (le_trans (by norm_num) pw1)
    have p2 := (mul_le_mul_of_nonneg_left p1 one).trans m2
    have p3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right p2 u0) one
    refine le_trans (le_of_eq ?_) (p3.trans m3)
    ring
  have k : 1 - 8 * u ≤ (1 - u) ^ 5 * (1 - 2 * u) := by unfold u; norm_num
  refine le_trans (mul_le_mul_of_nonneg_right k ?_) chain
  have : 0 ≤ Real.sqrt 2 * sK * (101 / 100 * a + 4) := by positivity
  exact mul_nonneg this u0

/-- The exact part of `analyse_samples`: the four errors of a coefficient. `h` the high words, `lr` what bounds
`|h - F|`, `d` the computed harmonics, `P` the product, `amp` the quotient. -/
private lemma coef_total {a K : ℕ} (nonempty : 0 < a) (samples : a ≤ 10 ^ 6) (Ka : K ≤ a) (h lr F : Fin a → ℝ)
    (d E : Fin a → Fin K → ℂ) (P amp : Fin K × Fin 2 → ℝ) (En : ∀ s k, ‖E s k‖ = 1)
    (orth : ∀ k l, ∑ s, E s k * (starRingEnd ℂ) (E s l) = if k = l then (a : ℂ) else 0)
    (hF : ∀ s, |h s - F s| ≤ lr s) (Derr : ∀ s k, ‖d s k - E s k‖ ≤ 201 / 100 * u)
    (Perr : ∀ p, |P p - ∑ s, h s * part p.2 (d s p.1)|
      ≤ arith.fma_products.gamma a * ∑ s, |h s * part p.2 (d s p.1)| + 2 * (a : ℕ) * etaMin)
    (Pfin : ∀ p, |amp p - P p / a| ≤ (2 * u + u ^ 2) * |P p / a| + etaMin) :
    l2 (fun p => amp p - part p.2 (((a : ℂ))⁻¹ * ∑ s, (F s : ℂ) * E s p.1))
      ≤ Real.sqrt ((∑ s, lr s ^ 2) / a)
        + Real.sqrt K * ((∑ s, |h s|) / a) * ((10001 / 10000 * (a : ℝ) + 41 / 10) * u) + 2 ^ (-1000 : ℤ) := by
  have u0 := u_nonneg
  have e0 := etaMin_pos
  have aR : (0 : ℝ) < a := by exact_mod_cast nonempty
  have aR' : (a : ℝ) ≤ 10 ^ 6 := by exact_mod_cast samples
  have KR' : (K : ℝ) ≤ 10 ^ 6 := le_trans (by exact_mod_cast Ka) aR'
  set sK := Real.sqrt K with hsK
  have sK0 : 0 ≤ sK := Real.sqrt_nonneg _
  have sK3 : sK ≤ 1000 := by
    rw [hsK, Real.sqrt_le_left (by norm_num)]; exact KR'.trans (by norm_num)
  have s2K : Real.sqrt ((K * 2 : ℕ) : ℝ) = Real.sqrt 2 * sK := by
    push_cast; rw [mul_comm, Real.sqrt_mul (by norm_num)]
  have s2' : Real.sqrt 2 ≤ 142 / 100 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  set μ := (∑ s, |h s|) / a with hμ
  have μ0 : 0 ≤ μ := div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) aR.le
  set H := Real.sqrt ((∑ s, h s ^ 2) / a) with hH
  have μH : μ ≤ H := by
    refine Real.le_sqrt_of_sq_le ?_
    have h3 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun s => |h s|)
    simp only [sq_abs, Finset.card_univ, Fintype.card_fin] at h3
    rw [hμ, div_pow, div_le_div_iff₀ (by positivity) aR]
    have := mul_le_mul_of_nonneg_right h3 aR.le
    nlinarith [this]
  obtain ⟨A, hA⟩ : ∃ A : Fin K → ℂ, A = fun k => ((a : ℂ))⁻¹ * ∑ s, (F s : ℂ) * E s k := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Fin K → ℂ, B = fun k => ((a : ℂ))⁻¹ * ∑ s, (h s : ℂ) * E s k := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : Fin K → ℂ, C = fun k => ((a : ℂ))⁻¹ * ∑ s, (h s : ℂ) * d s k := ⟨_, rfl⟩
  have gA : ∀ k, ((a : ℂ))⁻¹ * ∑ s, (F s : ℂ) * E s k = A k := fun k => by rw [hA]
  simp only [gA]
  set ρ := Real.sqrt ((∑ s, lr s ^ 2) / a) with hρ
  have ainv : ‖((a : ℂ))⁻¹‖ = (a : ℝ)⁻¹ := by
    rw [norm_inv, Complex.norm_natCast]
  -- (a) the high words in place of F
  have la : l2 (fun p : Fin K × Fin 2 => part p.2 (B p.1 - A p.1)) ≤ ρ := by
    rw [l2_parts (fun k => B k - A k)]
    have diff : ∀ k, B k - A k = ((a : ℂ))⁻¹ * ∑ s, ((h s - F s : ℝ) : ℂ) * E s k := by
      intro k
      simp only [hB, hA]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      refine congrArg _ (Finset.sum_congr rfl fun s _ => ?_)
      push_cast; ring
    have bes := bessel E orth (fun s => h s - F s)
    have r_le : ∑ s, (h s - F s) ^ 2 ≤ ∑ s, lr s ^ 2 := by
      refine Finset.sum_le_sum fun s _ => ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hF s) 2
    unfold l2
    rw [hρ]
    refine Real.sqrt_le_sqrt ?_
    have e2 : ∑ k, ‖B k - A k‖ ^ 2 = (a : ℝ)⁻¹ ^ 2 * ∑ k, ‖∑ s, ((h s - F s : ℝ) : ℂ) * E s k‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [diff, norm_mul, ainv, mul_pow]
    rw [e2]
    have h3 := mul_le_mul_of_nonneg_left (bes.trans (mul_le_mul_of_nonneg_left r_le aR.le))
      (sq_nonneg ((a : ℝ)⁻¹))
    refine h3.trans (le_of_eq ?_)
    field_simp
  -- a mean of `|h| · v` with `‖v‖ ≤ c`
  have mean_le : ∀ (v : Fin a → ℂ) (c : ℝ), (∀ s, ‖v s‖ ≤ c) → ‖((a : ℂ))⁻¹ * ∑ s, (h s : ℂ) * v s‖ ≤ μ * c := by
    intro v c hv
    rw [norm_mul, ainv]
    have h3 : ‖∑ s, (h s : ℂ) * v s‖ ≤ (∑ s, |h s|) * c := by
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hv s) (abs_nonneg _)
    refine (mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 aR.le)).trans (le_of_eq ?_)
    rw [hμ]; ring
  have const_k : ∀ (g : Fin K → ℝ) (c : ℝ), 0 ≤ c → (∀ k, |g k| ≤ c) → l2 g ≤ sK * c := by
    intro g c c0 hg
    refine (l2_mono hg).trans_eq ?_
    rw [l2_const c0, Fintype.card_fin]
  -- (b) the computed harmonics in place of the exact ones
  have lb : l2 (fun p : Fin K × Fin 2 => part p.2 (C p.1 - B p.1)) ≤ sK * (μ * (201 / 100 * u)) := by
    rw [l2_parts (fun k => C k - B k)]
    refine const_k _ _ (mul_nonneg μ0 (by positivity)) fun k => ?_
    rw [abs_of_nonneg (norm_nonneg _)]
    have e : C k - B k = ((a : ℂ))⁻¹ * ∑ s, (h s : ℂ) * (d s k - E s k) := by
      simp only [hC, hB]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun s _ => by ring)
    rw [e]
    exact mean_le _ _ fun s => Derr s k
  have dnorm : ∀ s k, ‖d s k‖ ≤ 1 + 201 / 100 * u := by
    intro s k
    have h3 := norm_le_norm_add_norm_sub' (d s k) (E s k)
    rw [En] at h3
    linarith [Derr s k]
  have lC : l2 (fun p : Fin K × Fin 2 => part p.2 (C p.1)) ≤ sK * (μ * (1 + 201 / 100 * u)) := by
    rw [l2_parts C]
    refine const_k _ _ (mul_nonneg μ0 (by positivity)) fun k => ?_
    rw [abs_of_nonneg (norm_nonneg _), hC]
    exact mean_le _ _ fun s => dnorm s k
  -- (c) the product
  set w : Fin K × Fin 2 → ℝ := fun p =>
    P p / a - part p.2 (C p.1) with hw
  set γ := arith.fma_products.gamma a with hγ
  have au : (a : ℝ) * u ≤ 1 / 10 ^ 9 := le_trans (mul_le_mul_of_nonneg_right aR' u0) (by unfold u; norm_num)
  have γ0 : 0 ≤ γ := by
    rw [hγ, arith.fma_products.gamma]
    exact div_nonneg (mul_nonneg aR.le u0) (by linarith)
  have γle : γ ≤ (1 + 2 / 10 ^ 9) * (a * u) := by
    rw [hγ, arith.fma_products.gamma, div_le_iff₀ (by linarith)]
    have au0 : 0 ≤ (a : ℝ) * u := mul_nonneg aR.le u0
    have h3 : 1 ≤ (1 + 2 / 10 ^ 9) * (1 - (a : ℝ) * u) := by
      have h4 : (1 + 2 / 10 ^ 9 : ℝ) * (1 - 1 / 10 ^ 9) ≤ (1 + 2 / 10 ^ 9) * (1 - (a : ℝ) * u) :=
        mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
      exact le_trans (by norm_num) h4
    have h5 := mul_le_mul_of_nonneg_left h3 au0
    nlinarith [h5]
  set σ : Fin K → ℂ := fun k => ((a : ℂ))⁻¹ * ∑ s, ((abs (h s) : ℝ) : ℂ) * (Complex.mk (abs (d s k).re) (abs (d s k).im)) with hσ
  have σpart : ∀ k (p : Fin 2), part p (σ k) = (∑ s, |h s * part p (d s k)|) / a := by
    intro k p
    have e : ((a : ℂ))⁻¹ = (((a : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    simp only [hσ, e]
    unfold part
    split_ifs with hp
    · subst hp
      rw [Complex.re_ofReal_mul, Complex.re_sum, div_eq_inv_mul]
      refine congrArg _ (Finset.sum_congr rfl fun s _ => ?_)
      rw [Complex.re_ofReal_mul, abs_mul]
    · have hp1 : p = 1 := by omega
      subst hp1
      rw [Complex.im_ofReal_mul, Complex.im_sum, div_eq_inv_mul]
      refine congrArg _ (Finset.sum_congr rfl fun s _ => ?_)
      rw [Complex.im_ofReal_mul, abs_mul]
  have Cpart : ∀ k (p : Fin 2), part p (C k) = (∑ s, h s * part p (d s k)) / a := by
    intro k p
    have e : ((a : ℂ))⁻¹ = (((a : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    simp only [hC, e]
    unfold part
    split_ifs with hp
    · subst hp
      rw [Complex.re_ofReal_mul, Complex.re_sum, div_eq_inv_mul]
      refine congrArg _ (Finset.sum_congr rfl fun s _ => ?_)
      rw [Complex.re_ofReal_mul]
    · have hp1 : p = 1 := by omega
      subst hp1
      rw [Complex.im_ofReal_mul, Complex.im_sum, div_eq_inv_mul]
      refine congrArg _ (Finset.sum_congr rfl fun s _ => ?_)
      rw [Complex.im_ofReal_mul]
  have w_le : ∀ p, |w p| ≤ γ * part p.2 (σ p.1) + 2 * etaMin := by
    intro p
    have h3 := Perr p
    have e : w p = (P p - ∑ s, h s * part p.2 (d s p.1)) / a := by
      rw [sub_div, hw]
      simp only [Cpart]
    rw [e, abs_div, abs_of_pos aR, div_le_iff₀ aR, σpart]
    refine h3.trans (le_of_eq ?_)
    field_simp
  have lσ : l2 (fun p : Fin K × Fin 2 => part p.2 (σ p.1)) ≤ sK * (μ * (1 + 201 / 100 * u)) := by
    rw [l2_parts σ]
    refine const_k _ _ (mul_nonneg μ0 (by positivity)) fun k => ?_
    rw [abs_of_nonneg (norm_nonneg _)]
    have e : σ k = ((a : ℂ))⁻¹ * ∑ s, (h s : ℂ) * ((if 0 ≤ h s then (1 : ℂ) else -1) * (Complex.mk (abs (d s k).re) (abs (d s k).im))) := by
      simp only [hσ]
      refine congrArg _ (Finset.sum_congr rfl fun s _ => ?_)
      split_ifs with c
      · rw [abs_of_nonneg c, one_mul]
      · rw [abs_of_neg (not_le.1 c)]; push_cast; ring
    rw [e]
    refine mean_le _ _ fun s => ?_
    have n1 : ‖((Complex.mk (abs (d s k).re) (abs (d s k).im)) : ℂ)‖ = ‖d s k‖ := by
      rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq]
      simp [sq_abs]
    have n2 : ‖(if 0 ≤ h s then (1 : ℂ) else -1)‖ = 1 := by split_ifs <;> simp
    rw [norm_mul, n1, n2, one_mul]
    exact dnorm s k
  have card2 : Fintype.card (Fin K × Fin 2) = K * 2 := by simp
  have s2Kle : Real.sqrt ((K * 2 : ℕ) : ℝ) ≤ 2 * 1000 := by
    rw [s2K]
    exact mul_le_mul (s2'.trans (by norm_num)) sK3 sK0 (by norm_num)
  have lc : l2 w ≤ γ * (sK * (μ * (1 + 201 / 100 * u))) + 2 * 1000 * (2 * etaMin) := by
    have h3 := l2_le_add_const (g := fun p : Fin K × Fin 2 => part p.2 (σ p.1)) (c := γ) (d := 2 * etaMin) γ0
      (by linarith) w_le
    rw [card2] at h3
    exact h3.trans (add_le_add (mul_le_mul_of_nonneg_left lσ γ0) (mul_le_mul_of_nonneg_right s2Kle (by linarith)))
  -- (d) the quotient
  set δ : Fin K × Fin 2 → ℝ := fun p =>
    amp p - P p / a with hδ
  have ld : l2 δ ≤ (2 * u + u ^ 2) * (l2 w + l2 (fun p : Fin K × Fin 2 => part p.2 (C p.1)))
      + 2 * 1000 * etaMin := by
    have c2 : (0 : ℝ) ≤ 2 * u + u ^ 2 := by positivity
    have h3 : ∀ p, |δ p| ≤ (2 * u + u ^ 2) * |P p / a| + etaMin := fun p => Pfin p
    have h4 := l2_le_add_const (g := fun p : Fin K × Fin 2 => |P p / a|)
      (c := 2 * u + u ^ 2) (d := etaMin) c2 e0.le h3
    rw [card2] at h4
    have h5 : l2 (fun p : Fin K × Fin 2 => |P p / a|)
        ≤ l2 w + l2 (fun p : Fin K × Fin 2 => part p.2 (C p.1)) := by
      have e : l2 (fun p : Fin K × Fin 2 => |P p / a|)
          = l2 (fun p : Fin K × Fin 2 => w p + part p.2 (C p.1)) := by
        unfold l2
        congr 1
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [sq_abs, hw]; ring
      rw [e]
      exact l2_add_le _ _
    exact h4.trans (add_le_add (mul_le_mul_of_nonneg_left h5 c2) (mul_le_mul_of_nonneg_right s2Kle e0.le))
  -- together
  have split : l2 (fun p : Fin K × Fin 2 => amp p - part p.2 (A p.1))
      ≤ l2 δ + l2 w + l2 (fun p : Fin K × Fin 2 => part p.2 (C p.1 - B p.1))
        + l2 (fun p : Fin K × Fin 2 => part p.2 (B p.1 - A p.1)) := by
    have e : (fun p : Fin K × Fin 2 => amp p - part p.2 (A p.1))
        = fun p => δ p + w p + part p.2 (C p.1 - B p.1) + part p.2 (B p.1 - A p.1) := by
      funext p
      have sub : ∀ x z : ℂ, part p.2 (x - z) = part p.2 x - part p.2 z := fun x z => by
        unfold part; split_ifs <;> simp
      rw [sub, sub, hδ, hw]; ring
    rw [e]
    refine (l2_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (l2_add_le _ _).trans (add_le_add ?_ le_rfl)
    exact l2_add_le _ _
  set κ := (10001 / 10000 * (a : ℝ) + 41 / 10) * u with hκ
  have κ0 : 0 ≤ κ := mul_nonneg (by positivity) u0
  have total : l2 (fun p : Fin K × Fin 2 => amp p - part p.2 (A p.1))
      ≤ ρ + sK * μ * κ + 2 ^ (-1000 : ℤ) := by
    have br : 201 / 100 * u + γ * (1 + 201 / 100 * u) * (1 + (2 * u + u ^ 2))
        + (2 * u + u ^ 2) * (1 + 201 / 100 * u) ≤ κ := by
      have au0 : 0 ≤ (a : ℝ) * u := mul_nonneg aR.le u0
      have k1 : (1 + 201 / 100 * u) * (1 + (2 * u + u ^ 2)) * (1 + 2 / 10 ^ 9) ≤ 10001 / 10000 := by
        unfold u; norm_num
      have k2 : 201 / 100 * u + (2 * u + u ^ 2) * (1 + 201 / 100 * u) ≤ 41 / 10 * u := by unfold u; norm_num
      have h3 : γ * ((1 + 201 / 100 * u) * (1 + (2 * u + u ^ 2)))
          ≤ (1 + 2 / 10 ^ 9) * (a * u) * ((1 + 201 / 100 * u) * (1 + (2 * u + u ^ 2))) :=
        mul_le_mul_of_nonneg_right γle (by positivity)
      have h4 := mul_le_mul_of_nonneg_right k1 au0
      rw [hκ]
      nlinarith [h3, h4, k2]
    have tiny : (1 + (2 * u + u ^ 2)) * (2 * 1000 * (2 * etaMin)) + 2 * 1000 * etaMin ≤ (2 : ℝ) ^ (-1000 : ℤ) := by
      have e : (2 : ℝ) ^ (-1000 : ℤ) = 2 ^ (74 : ℤ) * etaMin := by rw [etaMin, ← pow2_add]; norm_num
      have h1 : (1 + (2 * u + u ^ 2)) * (2 * 1000 * 2) + 2 * 1000 ≤ (2 : ℝ) ^ (74 : ℤ) := by unfold u; norm_num
      rw [e]
      have h2 := mul_le_mul_of_nonneg_right h1 e0.le
      linarith
    have c2 : (0 : ℝ) ≤ 2 * u + u ^ 2 := by positivity
    have h3 := ld.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add lc lC) c2) le_rfl)
    have h4 := mul_le_mul_of_nonneg_left br (mul_nonneg sK0 μ0)
    refine split.trans ((add_le_add (add_le_add (add_le_add h3 lc) lb) la).trans ?_)
    have e : (2 * u + u ^ 2) * (γ * (sK * (μ * (1 + 201 / 100 * u))) + 2 * 1000 * (2 * etaMin)
          + sK * (μ * (1 + 201 / 100 * u))) + 2 * 1000 * etaMin
        + (γ * (sK * (μ * (1 + 201 / 100 * u))) + 2 * 1000 * (2 * etaMin)) + sK * (μ * (201 / 100 * u)) + ρ
        = sK * μ * (201 / 100 * u + γ * (1 + 201 / 100 * u) * (1 + (2 * u + u ^ 2))
            + (2 * u + u ^ 2) * (1 + 201 / 100 * u))
          + ((1 + (2 * u + u ^ 2)) * (2 * 1000 * (2 * etaMin)) + 2 * 1000 * etaMin) + ρ := by ring
    rw [e]
    exact (add_le_add (add_le_add h4 tiny) (le_refl ρ)).trans (le_of_eq (by ring))
  exact total

private lemma coef_root {z e t : ℝ} (t0 : 0 ≤ t) (tt : etaMin = t * t) (z0 : 0 ≤ z) (e_nn : 0 ≤ e)
    (e_lo : (1 - u) * (z * z) - etaMin / 2 ≤ e) : z ≤ (1 + 101 / 100 * u) * (Real.sqrt e + 71 / 100 * t) := by
  have u0 := u_nonneg
  have e0 := etaMin_pos
  have c0 : (0 : ℝ) ≤ 1 + 101 / 100 * u := by positivity
  have k : 1 ≤ (1 + 101 / 100 * u) ^ 2 * (1 - u) := by unfold u; norm_num
  have h4 : z ^ 2 ≤ (1 + 101 / 100 * u) ^ 2 * (e + etaMin / 2) := by
    have h5 := mul_le_mul_of_nonneg_right k (sq_nonneg z)
    have h6 : (1 - u) * z ^ 2 ≤ e + etaMin / 2 := by rw [sq]; linarith only [e_lo]
    have h7 := mul_le_mul_of_nonneg_left h6 (sq_nonneg (1 + 101 / 100 * u))
    rw [one_mul, mul_assoc] at h5
    exact h5.trans h7
  have h7 : Real.sqrt (e + etaMin / 2) ≤ Real.sqrt e + 71 / 100 * t := by
    have h8 : etaMin / 2 ≤ (71 / 100 * t) ^ 2 := by
      rw [tt]; nlinarith only [mul_nonneg t0 t0]
    have h9 : (0 : ℝ) ≤ 71 / 100 * t := mul_nonneg (by norm_num) t0
    rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) h9), add_sq, Real.sq_sqrt e_nn]
    have h10 := mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg e)) h9
    linarith only [h8, h10]
  have h10 := Real.le_sqrt_of_sq_le h4
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq c0] at h10
  exact h10.trans (mul_le_mul_of_nonneg_left h7 c0)

private lemma coef_join {a rr rh al ww z : ℝ} (a0 : 0 ≤ a) (aR' : a ≤ 10 ^ 6) (rr0 : 0 ≤ rr) (ww0 : 0 ≤ ww)
    (ww_lo : (1 - u) * (rh * al) - etaMin / 2 ≤ ww) (z_lo : (1 - u) * (rr + ww) ≤ z) :
    (1 + (a + 6) * u) * rr + (1 - u) ^ 2 * al * rh ≤ (1 + (a + 15 / 2) * u) * (z + etaMin) := by
  have u0 := u_nonneg
  have e0 := etaMin_pos
  have au : a * u ≤ 1 / 1000 := le_trans (mul_le_mul_of_nonneg_right aR' u0) (by unfold u; norm_num)
  have u1 : u ≤ 1 / 1000 := by unfold u; norm_num
  have c75 : (0 : ℝ) ≤ 1 + (a + 15 / 2) * u := add_nonneg zero_le_one (mul_nonneg (by linarith only [a0]) u0)
  have k2 : (1 : ℝ) ≤ 1 + (a + 15 / 2) * u := le_add_of_nonneg_right (mul_nonneg (by linarith only [a0]) u0)
  have h8 : (1 - u) ^ 2 * al * rh ≤ (1 - u) * (ww + etaMin / 2) := by
    have e : (1 - u) ^ 2 * al * rh = (1 - u) * ((1 - u) * (rh * al)) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith only [ww_lo]) one_sub_u_nonneg
  have k1 : 1 + (a + 6) * u ≤ (1 + (a + 15 / 2) * u) * (1 - u) := by
    have p1 := mul_le_mul_of_nonneg_right au u0
    have p2 := mul_le_mul_of_nonneg_right u1 u0
    nlinarith only [p1, p2, u0]
  have h11 := mul_le_mul_of_nonneg_right k1 rr0
  have h12 : (1 - u) * ww ≤ (1 + (a + 15 / 2) * u) * (1 - u) * ww := by
    rw [mul_assoc]
    exact le_mul_of_one_le_left (mul_nonneg one_sub_u_nonneg ww0) k2
  have h13 : (1 - u) * (etaMin / 2) ≤ (1 + (a + 15 / 2) * u) * (etaMin / 2) :=
    mul_le_mul_of_nonneg_right (by linarith only [u0, k2]) (by linarith only [e0])
  have h9 : (1 - u) ^ 2 * al * rh ≤ (1 + (a + 15 / 2) * u) * (1 - u) * ww
      + (1 + (a + 15 / 2) * u) * (etaMin / 2) := by
    rw [mul_add] at h8
    exact h8.trans (add_le_add h12 h13)
  have h14 := mul_le_mul_of_nonneg_left z_lo c75
  have h15 : (1 + (a + 15 / 2) * u) * (etaMin / 2) ≤ (1 + (a + 15 / 2) * u) * etaMin :=
    mul_le_mul_of_nonneg_left (by linarith only [e0]) c75
  linarith only [h9, h11, h14, h15]

/-- The end of the bound of a coefficient: all that is rounded. -/
private lemma coef_final {a ρ sK μ H rr rh al ww z e t κ : ℝ} (a1 : 1 ≤ a) (aR' : a ≤ 10 ^ 6) (sK0 : 0 ≤ sK)
    (sK3 : sK ≤ 1000) (μ0 : 0 ≤ μ) (μH : μ ≤ H) (rr0 : 0 ≤ rr) (rh0 : 0 ≤ rh)
    (hκ : κ = (10001 / 10000 * a + 41 / 10) * u) (ht : t = (2 : ℝ) ^ (-537 : ℤ))
    (rh_le : H ≤ (1 + (a + 9 / 2) * u) * rh + 2 * t) (ρle : ρ ≤ (1 + (a + 6) * u) * rr + 201 / 100 * t)
    (cover : κ * (1 + (a + 9 / 2) * u) * sK ≤ (1 - u) ^ 2 * al) (ww0 : 0 ≤ ww)
    (ww_lo : (1 - u) * (rh * al) - etaMin / 2 ≤ ww) (z_lo : (1 - u) * (rr + ww) ≤ z) (z0 : 0 ≤ z) (e_nn : 0 ≤ e)
    (e_lo : (1 - u) * (z * z) - etaMin / 2 ≤ e) :
    ρ + sK * μ * κ + 2 ^ (-1000 : ℤ) ≤ (1 + (a + 9) * u) * Real.sqrt e + 2 ^ (-535 : ℤ) := by
  have u0 := u_nonneg
  have e0 := etaMin_pos
  have t0 : 0 ≤ t := by rw [ht]; positivity
  have κ0 : 0 ≤ κ := by rw [hκ]; exact mul_nonneg (by linarith) u0
  have z_up := coef_root t0 (show etaMin = t * t by rw [ht]; exact etaMin_eq_sq) z0 e_nn e_lo
  have au : a * u ≤ 1 / 1000 := le_trans (mul_le_mul_of_nonneg_right aR' u0) (by unfold u; norm_num)
  have u1 : u ≤ 1 / 1000 := by unfold u; norm_num
  have c45 : (0 : ℝ) ≤ 1 + (a + 9 / 2) * u := add_nonneg zero_le_one (mul_nonneg (by linarith) u0)
  have μle : μ ≤ (1 + (a + 9 / 2) * u) * rh + 2 * t := μH.trans rh_le
  have h3 : sK * μ * κ ≤ (1 - u) ^ 2 * al * rh + sK * κ * (2 * t) := by
    have h4 := mul_le_mul_of_nonneg_left μle (mul_nonneg sK0 κ0)
    have h5 := mul_le_mul_of_nonneg_right cover rh0
    nlinarith [h4, h5]
  have h6 : sK * κ * (2 * t) ≤ t / 1000 := by
    have k1 : κ ≤ 2 / 10 ^ 10 := by
      rw [hκ]
      refine (mul_le_mul_of_nonneg_right (show 10001 / 10000 * a + 41 / 10 ≤ 11 * 10 ^ 5 by linarith) u0).trans ?_
      unfold u; norm_num
    have h7 := mul_le_mul sK3 k1 κ0 (by norm_num : (0 : ℝ) ≤ 1000)
    have h8 := mul_le_mul_of_nonneg_right h7 (show 0 ≤ 2 * t by linarith)
    refine h8.trans ?_
    linarith
  have h10 := coef_join (le_trans zero_le_one a1) aR' rr0 ww0 ww_lo z_lo
  have c75 : (0 : ℝ) ≤ 1 + (a + 15 / 2) * u := add_nonneg zero_le_one (mul_nonneg (by linarith) u0)
  have h16 := h10.trans (mul_le_mul_of_nonneg_left (add_le_add z_up le_rfl) c75)
  have fac : (1 + (a + 15 / 2) * u) * (1 + 101 / 100 * u) ≤ 1 + (a + 9) * u := by
    have p1 := mul_le_mul_of_nonneg_right au u0
    have p2 := mul_le_mul_of_nonneg_right u1 u0
    nlinarith [p1, p2]
  have h17 := mul_le_mul_of_nonneg_right fac
    (show 0 ≤ Real.sqrt e + 71 / 100 * t from add_nonneg (Real.sqrt_nonneg _) (by linarith))
  have h18 : (1 + (a + 9) * u) ≤ 1 + 1 / 1000 := by
    have : (a + 9) * u ≤ 1 / 1000 :=
      le_trans (mul_le_mul_of_nonneg_right (by linarith : a + 9 ≤ 2 * 10 ^ 6) u0) (by unfold u; norm_num)
    linarith
  have h19 := mul_le_mul_of_nonneg_right h18 (show (0 : ℝ) ≤ 71 / 100 * t by linarith)
  have h20 : (1 + (a + 15 / 2) * u) * etaMin ≤ 2 * etaMin := by
    refine mul_le_mul_of_nonneg_right ?_ e0.le
    have : (a + 15 / 2) * u ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_right (by linarith : a + 15 / 2 ≤ 2 * 10 ^ 6) u0) (by unfold u; norm_num)
    linarith
  have h21 : (2 : ℝ) ^ (-1000 : ℤ) ≤ t / 1000 := by
    rw [ht, show (-1000 : ℤ) = -463 + -537 by norm_num, pow2_add, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact (pow2_le (show (-463 : ℤ) ≤ -20 by norm_num)).trans (by norm_num)
  have h22 : etaMin ≤ t / 10 ^ 6 := by rw [ht]; exact etaMin_le_t
  have h23 : (2 : ℝ) ^ (-535 : ℤ) = 4 * t := by
    rw [ht, show (-535 : ℤ) = 2 + -537 by norm_num, pow2_add]; norm_num
  rw [h23]
  generalize (2 : ℝ) ^ (-1000 : ℤ) = q at h21 ⊢
  linarith only [ρle, h3, h6, h16, h17, h19, h20, h21, h22, t0]

/-- A mean is at most the root mean square. -/
private lemma mean_le_root {a : ℕ} (aR : (0 : ℝ) < a) (h : Fin a → ℝ) :
    (∑ s, |h s|) / (a : ℝ) ≤ Real.sqrt ((∑ s, h s ^ 2) / a) := by
  refine Real.le_sqrt_of_sq_le ?_
  have h3 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun s => |h s|)
  simp only [sq_abs, Finset.card_univ, Fintype.card_fin] at h3
  rw [div_pow, div_le_div_iff₀ (pow_pos aR 2) aR]
  have h4 := mul_le_mul_of_nonneg_right h3 aR.le
  have e : (a : ℝ) * (∑ s, h s ^ 2) * a = (∑ s, h s ^ 2) * (a : ℝ) ^ 2 := by ring
  exact h4.trans (le_of_eq e)

/-- The first root mean square of line 523 covers what the words `lo`, `rad` can cost. -/
private lemma rest_le (M : ArithModel) {a : ℕ} {y : Fin a → RealBall} {F : Fin a → ℝ} {rr : ℝ} (aR : (0 : ℝ) < a)
    (samples : a ≤ 10 ^ 6) (y_encl : ∀ s, Encloses (y s) (F s))
    (tf : ∀ s, (M.add_rn (y s).lo.abs (y s).rad).IsFin) (radf : ∀ s, (y s).rad.IsFin) (rr0 : 0 ≤ rr)
    (rr_le : Real.sqrt ((∑ s, (M.add_rn (y s).lo.abs (y s).rad).val ^ 2) / a)
      ≤ (1 + ((a : ℝ) + 9 / 2) * u) * rr + 2 * 2 ^ (-537 : ℤ)) :
    Real.sqrt ((∑ s, (|(y s).lo.val| + (y s).rad.val) ^ 2) / a)
      ≤ (1 + ((a : ℝ) + 6) * u) * rr + 201 / 100 * 2 ^ (-537 : ℤ) := by
  have u0 := u_nonneg
  have aR' : (a : ℝ) ≤ 10 ^ 6 := by exact_mod_cast samples
  have au : (a : ℝ) * u ≤ 1 / 1000 := le_trans (mul_le_mul_of_nonneg_right aR' u0) (by unfold u; norm_num)
  obtain ⟨t, ht⟩ : ∃ t : Fin a → ℝ, t = fun s => (M.add_rn (y s).lo.abs (y s).rad).val := ⟨_, rfl⟩
  have rr_le' : Real.sqrt ((∑ s, t s ^ 2) / a) ≤ (1 + ((a : ℝ) + 9 / 2) * u) * rr + 2 * 2 ^ (-537 : ℤ) := by
    rw [ht]; exact rr_le
  have c0 : (0 : ℝ) ≤ 1 + 101 / 100 * u := by positivity
  have nn : ∀ s, 0 ≤ |(y s).lo.val| + (y s).rad.val :=
    fun s => add_nonneg (abs_nonneg _) ((y_encl s).1.2 (radf s))
  have t_lo : ∀ s, |(y s).lo.val| + (y s).rad.val ≤ (1 + 101 / 100 * u) * t s := by
    intro s
    have h3 := one_sub_mul_le_add_rn M (tf s) (add_nonneg (by rw [val_abs]; exact abs_nonneg _)
      ((y_encl s).1.2 (radf s)))
    rw [val_abs] at h3
    have k : 1 ≤ (1 + 101 / 100 * u) * (1 - u) := by unfold u; norm_num
    have h4 := mul_le_mul_of_nonneg_right k (nn s)
    have h5 := mul_le_mul_of_nonneg_left h3 c0
    rw [one_mul, mul_assoc] at h4
    rw [ht]
    exact h4.trans h5
  have h3 : Real.sqrt ((∑ s, (|(y s).lo.val| + (y s).rad.val) ^ 2) / a)
      ≤ (1 + 101 / 100 * u) * Real.sqrt ((∑ s, t s ^ 2) / a) := by
    rw [← Real.sqrt_sq c0, ← Real.sqrt_mul (sq_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    rw [← mul_div_assoc, Finset.mul_sum]
    refine (div_le_div_iff_of_pos_right aR).2 (Finset.sum_le_sum fun s _ => ?_)
    rw [← mul_pow]
    exact pow_le_pow_left₀ (nn s) (t_lo s) 2
  have h4 := h3.trans (mul_le_mul_of_nonneg_left rr_le' c0)
  have fac : (1 + 101 / 100 * u) * (1 + ((a : ℝ) + 9 / 2) * u) ≤ 1 + ((a : ℝ) + 6) * u := by
    have u1 : u ≤ 1 / 1000 := by unfold u; norm_num
    have p1 := mul_le_mul_of_nonneg_right au u0
    have p2 := mul_le_mul_of_nonneg_right u1 u0
    nlinarith only [p1, p2, u0]
  have h5 := mul_le_mul_of_nonneg_right fac rr0
  have h6 : (1 + 101 / 100 * u) * 2 ≤ 201 / 100 := by unfold u; norm_num
  have h7 := mul_le_mul_of_nonneg_right h6 (show (0 : ℝ) ≤ 2 ^ (-537 : ℤ) by positivity)
  generalize (2 : ℝ) ^ (-537 : ℤ) = q at h4 h7 ⊢
  refine h4.trans ?_
  have e : (1 + 101 / 100 * u) * ((1 + ((a : ℝ) + 9 / 2) * u) * rr + 2 * q)
      = (1 + 101 / 100 * u) * (1 + ((a : ℝ) + 9 / 2) * u) * rr + (1 + 101 / 100 * u) * 2 * q := by ring
  rw [e]
  exact add_le_add h5 h7

/-- The allowance covers the errors (b), (c), (d). -/
private lemma cover_allow {a sK al : ℝ} (a1 : 1 ≤ a) (aR' : a ≤ 10 ^ 6) (sK0 : 0 ≤ sK)
    (alv : (1 - 8 * u) * (Real.sqrt 2 * sK * (101 / 100 * a + 4) * u) ≤ al) :
    (10001 / 10000 * a + 41 / 10) * u * (1 + (a + 9 / 2) * u) * sK ≤ (1 - u) ^ 2 * al := by
  have u0 := u_nonneg
  have s2 : 141 / 100 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have k1 : 1 + (a + 9 / 2) * u ≤ 1001 / 1000 := by
    have : (a + 9 / 2) * u ≤ 1 / 1000 :=
      le_trans (mul_le_mul_of_nonneg_right (by linarith only [aR'] : a + 9 / 2 ≤ 2 * 10 ^ 6) u0)
        (by unfold u; norm_num)
    linarith only [this]
  have k2 : (999 : ℝ) / 1000 ≤ (1 - u) ^ 2 * (1 - 8 * u) := by unfold u; norm_num
  have k3 : (10001 / 10000 * a + 41 / 10) * (1001 / 1000) ≤ 999 / 1000 * (141 / 100 * (101 / 100 * a + 4)) := by
    linarith only [a1]
  have c1 : (0 : ℝ) ≤ 10001 / 10000 * a + 41 / 10 := by linarith only [a1]
  have c2 : (0 : ℝ) ≤ 101 / 100 * a + 4 := by linarith only [a1]
  have h3 : (10001 / 10000 * a + 41 / 10) * (1 + (a + 9 / 2) * u)
      ≤ ((1 - u) ^ 2 * (1 - 8 * u)) * (Real.sqrt 2 * (101 / 100 * a + 4)) := by
    refine (mul_le_mul_of_nonneg_left k1 c1).trans (k3.trans ?_)
    exact mul_le_mul k2 (mul_le_mul_of_nonneg_right s2 c2) (mul_nonneg (by norm_num) c2)
      (le_trans (by norm_num) k2)
  have h4 := mul_le_mul_of_nonneg_right h3 (mul_nonneg u0 sK0)
  have h5 := mul_le_mul_of_nonneg_left alv (sq_nonneg (1 - u))
  refine le_trans (le_of_eq (by ring)) (h4.trans (le_trans (le_of_eq (by ring)) h5))

/-- `analyse_samples` with the harmonics as a matrix `E` with orthogonal columns. -/
private lemma analyse_core (M M0 : ArithModel) (lastError : List Bool → Prog ℤ) {R a K : ℕ}
    (y : Fin R → Fin a → RealBall) (D : Fin a → Fin (K * 2) → Float64Val)
    (F : Fin R → Fin a → ℝ) (E : Fin a → Fin K → ℂ) (nonempty : 0 < a) (samples : a ≤ 10 ^ 6) (Ka : K ≤ a)
    (En : ∀ s k, ‖E s k‖ = 1)
    (orth : ∀ k l, ∑ s, E s k * (starRingEnd ℂ) (E s l) = if k = l then (a : ℂ) else 0)
    (matrix : ∀ s k, (D s (finProdFinEquiv (k, 0))).IsFin → (D s (finProdFinEquiv (k, 1))).IsFin →
      ‖ComplexF.val (D s (finProdFinEquiv (k, 0)), D s (finProdFinEquiv (k, 1))) - E s k‖ ≤ 201 / 100 * u)
    (y_encl : ∀ ν s, Encloses (y ν s) (F ν s))
    (last : ∀ l s, s ∈ lastError (l ++ [false]) → s ≠ 0) (kept : ∀ s, s ∈ lastError [false, true] → s ≠ 0)
    {amp : Fin R → Fin (K * 2) → Float64Val} {err2 : Fin R → Float64Val}
    (result : (amp, err2) ∈ analyse_samples M M0 lastError y D) (ν : Fin R) :
    NonNegOrInf (err2 ν) ∧ ((err2 ν).IsFin →
      (∀ s, (y ν s).hi.IsFin ∧ (y ν s).lo.IsFin ∧ (y ν s).rad.IsFin) ∧
      ((∀ c, (amp ν c).IsFin) →
        l2 (fun p : Fin K × Fin 2 => (amp ν (finProdFinEquiv p)).val -
          part p.2 (((a : ℂ))⁻¹ * ∑ s, (F ν s : ℂ) * E s p.1))
          ≤ (1 + ((a : ℝ) + 9) * u) * Real.sqrt (err2 ν).val + 2 ^ (-535 : ℤ))) := by
  rw [analyse_samples_def] at result
  obtain ⟨P, hP, result⟩ := Prog.mem_bind.1 result
  obtain ⟨amp', hamp, result⟩ := Prog.mem_bind.1 result
  obtain ⟨sr, hsr, result⟩ := Prog.mem_bind.1 result
  obtain ⟨qr, hqr, result⟩ := Prog.mem_bind.1 result
  obtain ⟨sh, hsh, result⟩ := Prog.mem_bind.1 result
  obtain ⟨qh, hqh, result⟩ := Prog.mem_bind.1 result
  obtain ⟨pw, hpw, result⟩ := Prog.mem_bind.1 result
  rw [Prog.mem_pure] at result
  simp only [Prod.mk.injEq] at result
  obtain ⟨rfl, rfl⟩ := result
  dsimp only
  have u0 := u_nonneg
  have e0 := etaMin_pos
  obtain ⟨al, hal⟩ : ∃ al, al = M.mul_rn (M.mul_rn pw (M.add_rn (M.mul_rn (lit M (101 / 100)) (lit M a)) (lit M 4)))
    (lit M (2 ^ (-53 : ℤ))) := ⟨_, rfl⟩
  rw [← hal]
  obtain ⟨z, hz⟩ : ∃ z, z = M.add_rn (M.sqrt_rn (qr ν)) (M.mul_rn (M.sqrt_rn (qh ν)) al) := ⟨_, rfl⟩
  rw [← hz]
  refine ⟨nonNegOrInf_sq M z, fun ef => ?_⟩
  have zf := (mul_rn_isFin_args M ef).1
  have zf' := zf
  rw [hz] at zf'
  have h1 := add_rn_isFin_args M zf'
  have rrf := h1.1
  have h2 := mul_rn_isFin_args M h1.2
  have rhf := h2.1
  have alf : al.IsFin := h2.2
  have aR : (0 : ℝ) < a := by exact_mod_cast nonempty
  have aR' : (a : ℝ) ≤ 10 ^ 6 := by exact_mod_cast samples
  have a1 : (1 : ℝ) ≤ a := by exact_mod_cast nonempty
  have accr := row_square.acc M hsr ν
  have acch := row_square.acc M hsh ν
  obtain ⟨srf, rr0, rr_le⟩ := rms M nonempty samples accr.1 (hqr ν) rrf
  obtain ⟨shf, rh0, rh_le⟩ := rms M nonempty samples acch.1 (hqh ν) rhf
  have tf : ∀ s, (M.add_rn (y ν s).lo.abs (y ν s).rad).IsFin := fun s => (mul_rn_isFin_args M (accr.2 srf s)).1
  have hif : ∀ s, (y ν s).hi.IsFin := fun s => (mul_rn_isFin_args M (acch.2 shf s)).1
  have lof : ∀ s, (y ν s).lo.IsFin := fun s => isFin_abs_iff.1 (add_rn_isFin_args M (tf s)).1
  have radf : ∀ s, (y ν s).rad.IsFin := fun s => (add_rn_isFin_args M (tf s)).2
  refine ⟨fun s => ⟨hif s, lof s, radf s⟩, fun ampf => ?_⟩
  rcases Nat.eq_zero_or_pos K with K0 | K0
  · have : IsEmpty (Fin K × Fin 2) := ⟨fun p => (Fin.cast K0 p.1).elim0⟩
    have l0 : ∀ g : Fin K × Fin 2 → ℝ, l2 g = 0 := fun g => by simp [l2]
    rw [l0]
    exact add_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) (by positivity)
  have KR' : (K : ℝ) ≤ 10 ^ 6 := le_trans (by exact_mod_cast Ka) aR'
  obtain ⟨sK, hsK⟩ : ∃ sK, sK = Real.sqrt K := ⟨_, rfl⟩
  have sK0 : 0 ≤ sK := by rw [hsK]; exact Real.sqrt_nonneg _
  have sK3 : sK ≤ 1000 := by
    rw [hsK, Real.sqrt_le_left (by norm_num)]; exact KR'.trans (by norm_num)
  have alv := allowance_lo M nonempty samples K0 Ka hpw hal alf
  rw [← hsK] at alv
  -- the product
  have prod := arith.fma_products.product.contract M0 lastError hP (show a < 2 ^ 50 by omega) last kept
  let Q : Fin R → Fin (K * 2) → Float64Val := P
  have Pfin : ∀ c, (Q ν c).IsFin ∧
      |(amp ν c).val - (Q ν c).val / a| ≤ (2 * u + u ^ 2) * |(Q ν c).val / a| + etaMin :=
    fun c => div_number M nonempty (samples.trans (by norm_num)) (hamp ν c) (ampf c)
  have Dfin : ∀ s c, (D s c).IsFin := fun s c =>
    (((prod ν c 0 (by simp [arith.kernels.fma_product.width, arith.fma_products.is_complex_of])).finite
      (Pfin c).1 s).2).1
  have Perr : ∀ c, |(Q ν c).val - ∑ s, (y ν s).hi.val * (D s c).val|
      ≤ arith.fma_products.gamma a * ∑ s, |(y ν s).hi.val * (D s c).val| + 2 * (a : ℕ) * etaMin := by
    intro c
    have b := prod ν c 0 (by simp [arith.kernels.fma_product.width, arith.fma_products.is_complex_of])
    have one := b.one_real (fun s => Or.inl (by
      simp [arith.fma_products.as_complex, float64Zero, Float64Val.val])) (Pfin c).1
    have e1 : arith.fma_products.size_sum false 0
        (fun q => arith.fma_products.as_complex (k := .real) ((y ν q).hi : Float64Val))
        (fun q => arith.fma_products.as_complex (k := .real) (D q c)) = ∑ s, |(y ν s).hi.val * (D s c).val| := by
      simp [arith.fma_products.size_sum, arith.kernels.fma_product.width, arith.kernels.fma_product.term,
        arith.kernels.fma_product.factors, arith.fma_products.as_complex]
    have e2 : arith.fma_products.exact_sum false 0
        (fun q => arith.fma_products.as_complex (k := .real) ((y ν q).hi : Float64Val))
        (fun q => arith.fma_products.as_complex (k := .real) (D q c)) = ∑ s, (y ν s).hi.val * (D s c).val := by
      rw [arith.fma_products.exact_sum_real]; rfl
    rw [← e1, ← e2]
    exact one
  have partD : ∀ s (p : Fin K × Fin 2), part p.2 (ComplexF.val (D s (finProdFinEquiv (p.1, 0)),
      D s (finProdFinEquiv (p.1, 1)))) = (D s (finProdFinEquiv p)).val := by
    intro s p
    obtain ⟨k, i⟩ := p
    unfold part
    dsimp only
    split_ifs with hi
    · rw [hi]; rfl
    · have h1 : i = 1 := by omega
      rw [h1]; rfl
  have total := coef_total nonempty samples Ka (fun s => (y ν s).hi.val)
    (fun s => |(y ν s).lo.val| + (y ν s).rad.val) (F ν)
    (fun s k => ComplexF.val (D s (finProdFinEquiv (k, 0)), D s (finProdFinEquiv (k, 1)))) E
    (fun p => (Q ν (finProdFinEquiv p)).val) (fun p => (amp ν (finProdFinEquiv p)).val) En orth
    (fun s => by
      have e := ((y_encl ν s).finite (radf s) (hif s)).2.2
      have h5 : |(y ν s).hi.val - F ν s| ≤ |F ν s - ((y ν s).hi.val + (y ν s).lo.val)| + |(y ν s).lo.val| := by
        have := abs_add_le (-(F ν s - ((y ν s).hi.val + (y ν s).lo.val))) (-(y ν s).lo.val)
        rw [abs_neg, abs_neg] at this
        refine le_trans (le_of_eq (congrArg abs ?_)) this
        ring
      linarith)
    (fun s k => matrix s k (Dfin _ _) (Dfin _ _))
    (fun p => by
      simp only [partD]
      exact Perr (finProdFinEquiv p))
    (fun p => (Pfin (finProdFinEquiv p)).2)
  rw [← hsK] at total
  refine total.trans ?_
  -- the computed quantities
  obtain ⟨rr, hrr⟩ : ∃ rr, rr = (M.sqrt_rn (qr ν)).val := ⟨_, rfl⟩
  obtain ⟨rh, hrh⟩ : ∃ rh, rh = (M.sqrt_rn (qh ν)).val := ⟨_, rfl⟩
  rw [← hrr] at rr0 rr_le
  rw [← hrh] at rh0 rh_le
  have ρle := rest_le M aR samples (y_encl ν) tf radf rr0 rr_le
  have wv : (M.mul_rn (M.sqrt_rn (qh ν)) al).val = M.rn (rh * al.val) := by rw [hrh]; exact mul_rn_val M h1.2
  have zv : z.val = M.rn (rr + (M.mul_rn (M.sqrt_rn (qh ν)) al).val) := by
    rw [hz, hrr]; exact add_rn_val M zf'
  obtain ⟨ww, hww⟩ : ∃ ww, ww = (M.mul_rn (M.sqrt_rn (qh ν)) al).val := ⟨_, rfl⟩
  rw [← hww] at wv zv
  have al0 : 0 ≤ al.val := by
    refine le_trans (mul_nonneg (by unfold u; norm_num) ?_) alv
    have : 0 ≤ Real.sqrt 2 * sK * (101 / 100 * a + 4) := by positivity
    exact mul_nonneg this u0
  have ww0 : 0 ≤ ww := by rw [wv]; exact rn_nonneg M (mul_nonneg rh0 al0)
  have ww_lo : (1 - u) * (rh * al.val) - etaMin / 2 ≤ ww := by
    rw [wv]; exact rn_ge M _ (mul_nonneg rh0 al0)
  have z_lo : (1 - u) * (rr + ww) ≤ z.val := by
    rw [zv]
    refine rn_add_ge M ?_ ?_ (add_nonneg rr0 ww0)
    · rw [hrr]; exact isFloat64Unbounded_val rrf
    · rw [hww]; exact isFloat64Unbounded_val h1.2
  have z0 : 0 ≤ z.val := le_trans (mul_nonneg one_sub_u_nonneg (add_nonneg rr0 ww0)) z_lo
  have ev : (M.mul_rn z z).val = M.rn (z.val * z.val) := mul_rn_val M ef
  have e_nn : 0 ≤ (M.mul_rn z z).val := by rw [ev]; exact rn_nonneg M (mul_nonneg z0 z0)
  have e_lo : (1 - u) * (z.val * z.val) - etaMin / 2 ≤ (M.mul_rn z z).val := by
    rw [ev]; exact rn_ge M _ (mul_nonneg z0 z0)
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (10001 / 10000 * (a : ℝ) + 41 / 10) * u := ⟨_, rfl⟩
  rw [← hκ]
  have κ0 : 0 ≤ κ := by rw [hκ]; exact mul_nonneg (by positivity) u0
  have cover : κ * (1 + ((a : ℝ) + 9 / 2) * u) * sK ≤ (1 - u) ^ 2 * al.val := by
    rw [hκ]; exact cover_allow a1 aR' sK0 alv
  have μ0 : 0 ≤ (∑ s, |(y ν s).hi.val|) / (a : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) aR.le
  have μH := mean_le_root aR fun s => (y ν s).hi.val
  exact coef_final a1 aR' sK0 sK3 μ0 μH rr0 rh0 hκ rfl rh_le ρle cover ww0 ww_lo z_lo z0 e_nn e_lo

/-- `analyse_samples`: with `A k = (1/nS) Σ_s F(s) e^{-i j_k·a_s}`, the coefficients `amp` are within
`(1+(nS+9)u) √err2 + 2^-535` of `A`. `samples`: at most `10^6` (`defect/ranges.py:80`). `keys`: different, and `nS` samples
resolve them (test `:503-504`). `matrix`: conclusion 3 of `test_field_analysis`. `last`, `kept`: what `cudaGetLastError`
returns (contract of `product`). -/
theorem analyse_samples.contract (M M0 : ArithModel) (lastError : List Bool → Prog ℤ) {R N1 N2 K : ℕ}
    (y : Fin R → Fin (N1 * N2) → RealBall) (D : Fin (N1 * N2) → Fin (K * 2) → Float64Val)
    (F : Fin R → Fin (N1 * N2) → ℝ) (key : Fin K → ℤ × ℤ)
    (nonempty : 0 < N1 * N2) (samples : N1 * N2 ≤ 10 ^ 6)
    (keys : Function.Injective key) (resolved : ∀ k, 2 * |(key k).1| < N1 ∧ 2 * |(key k).2| < N2)
    (matrix : ∀ s k, (D s (finProdFinEquiv (k, 0))).IsFin → (D s (finProdFinEquiv (k, 1))).IsFin →
      ‖ComplexF.val (D s (finProdFinEquiv (k, 0)), D s (finProdFinEquiv (k, 1)))
        - orbit.torus.entry N1 N2 (key k) (finProdFinEquiv.symm s).1.val (finProdFinEquiv.symm s).2.val‖
        ≤ 201 / 100 * u)
    (y_encl : ∀ ν s, Encloses (y ν s) (F ν s))
    (last : ∀ l s, s ∈ lastError (l ++ [false]) → s ≠ 0) (kept : ∀ s, s ∈ lastError [false, true] → s ≠ 0)
    {amp : Fin R → Fin (K * 2) → Float64Val} {err2 : Fin R → Float64Val}
    (result : (amp, err2) ∈ analyse_samples M M0 lastError y D) (ν : Fin R) :
    NonNegOrInf (err2 ν) ∧ ((err2 ν).IsFin →
      (∀ s, (y ν s).hi.IsFin ∧ (y ν s).lo.IsFin ∧ (y ν s).rad.IsFin) ∧
      ((∀ c, (amp ν c).IsFin) →
        l2 (fun p : Fin K × Fin 2 => (amp ν (finProdFinEquiv p)).val -
          part p.2 ((((N1 * N2 : ℕ) : ℂ))⁻¹ * ∑ s, (F ν s : ℂ) *
            orbit.torus.entry N1 N2 (key p.1) (finProdFinEquiv.symm s).1.val (finProdFinEquiv.symm s).2.val))
          ≤ (1 + (((N1 * N2 : ℕ) : ℝ) + 9) * u) * Real.sqrt (err2 ν).val + 2 ^ (-535 : ℤ))) := by
  have Ka : K ≤ N1 * N2 := by
    have N10 : (0 : ℤ) < N1 := by
      have : 0 < N1 := Nat.pos_of_mul_pos_right nonempty
      exact_mod_cast this
    have N20 : (0 : ℤ) < N2 := by
      have : 0 < N2 := Nat.pos_of_mul_pos_left nonempty
      exact_mod_cast this
    let g : Fin K → Fin N1 × Fin N2 := fun k =>
      (⟨((key k).1 % (N1 : ℤ)).toNat, by
          have h3 := Int.emod_lt_of_pos (key k).1 N10
          have h4 := Int.emod_nonneg (key k).1 N10.ne'
          omega⟩,
       ⟨((key k).2 % (N2 : ℤ)).toNat, by
          have h3 := Int.emod_lt_of_pos (key k).2 N20
          have h4 := Int.emod_nonneg (key k).2 N20.ne'
          omega⟩)
    have inj : Function.Injective g := by
      intro j k h
      have same : ∀ (n x y : ℤ), 0 < n → 2 * |x| < n → 2 * |y| < n → (x % n).toNat = (y % n).toNat → x = y := by
        intro n x y n0 hx hy h
        have h3 := Int.emod_nonneg x n0.ne'
        have h4 := Int.emod_nonneg y n0.ne'
        have h5 : x % n = y % n := by omega
        have h6 : n ∣ x - y := Int.ModEq.dvd h5.symm
        have h7 : |x - y| < n := by
          have := abs_sub x y; omega
        have := Int.eq_zero_of_abs_lt_dvd h6 h7
        omega
      simp only [g, Prod.mk.injEq, Fin.mk.injEq] at h
      exact keys (Prod.ext (same _ _ _ N10 (resolved j).1 (resolved k).1 h.1)
        (same _ _ _ N20 (resolved j).2 (resolved k).2 h.2))
    have := Fintype.card_le_of_injective g inj
    simpa using this
  refine analyse_core M M0 lastError y D F _ nonempty samples Ka (fun s k => ?_) (fun k l => ?_) matrix y_encl last kept
    result ν
  · simp only [orbit.torus.entry]
    rw [← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  · have h := orthogonal N1 N2 (key k) (key l) (resolved k) (resolved l)
    by_cases e : k = l
    · subst e
      rw [if_pos rfl] at h ⊢
      exact h
    · rw [if_neg e]
      rw [if_neg fun c => e (keys c)] at h
      exact h

/-- The assumptions of `analyse_samples.contract` hold for one sample, the key `(0, 0)` and zero data. -/
example : ∃ (lastError : List Bool → Prog ℤ) (D : Fin (1 * 1) → Fin (1 * 2) → Float64Val),
    (∀ s k, ‖ComplexF.val (D s (finProdFinEquiv (k, 0)), D s (finProdFinEquiv (k, 1)))
        - orbit.torus.entry 1 1 (0 : ℤ × ℤ) (finProdFinEquiv.symm s).1.val (finProdFinEquiv.symm s).2.val‖
        ≤ 201 / 100 * u) ∧
    (∀ l s, s ∈ lastError (l ++ [false]) → s ≠ 0) ∧ (∀ s, s ∈ lastError [false, true] → s ≠ 0) ∧
    Encloses ⟨float64Zero, float64Zero, float64Zero⟩ (0 : ℝ) := by
  refine ⟨fun l => if l = [true] ∨ l = [true, true] then pure 0 else pure 1,
    fun _ c => if c = 0 then float64One else float64Zero, fun s k => ?_, fun l s h => ?_, fun s h => ?_, ?_⟩
  · have k0 : k = 0 := Subsingleton.elim _ _
    subst k0
    have e0 : finProdFinEquiv ((0 : Fin 1), (0 : Fin 2)) = 0 := by decide
    have e1 : finProdFinEquiv ((0 : Fin 1), (1 : Fin 2)) = 1 := by decide
    rw [e0, e1]
    have v : ComplexF.val (float64One, float64Zero) = 1 := by
      apply Complex.ext <;> simp [ComplexF.val, float64One, float64Zero, Float64Val.val]
    have t : orbit.torus.entry 1 1 (0 : ℤ × ℤ) (finProdFinEquiv.symm s).1.val (finProdFinEquiv.symm s).2.val = 1 := by
      simp [orbit.torus.entry]
    simp only [one_ne_zero, if_true, if_false, v, t, sub_self, norm_zero]
    exact mul_nonneg (by norm_num) u_nonneg
  · have ne : ¬ (l ++ [false] = [true] ∨ l ++ [false] = [true, true]) := by
      rintro (h | h) <;> · have := congrArg List.getLast? h; simp at this
    dsimp only at h
    rw [if_neg ne, Prog.mem_pure] at h
    omega
  · dsimp only at h
    rw [if_neg (by decide), Prog.mem_pure] at h
    omega
  · exact Encloses.of_finite trivial trivial trivial (by simp [float64Zero, Float64Val.val])
      (by simp [float64Zero, Float64Val.val])

/-! ## `pair_with_tests`, lines 534-535 -/

/-- `pair_with_tests`, the step: the error length of each row, the rounded root of the rounded sum of its `err2` over
components and nodes (`R` rows of `amp`, `J` rows of the test fields, `P` pieces in a row). -/
noncomputable irreducible_def pair_with_tests (M : ArithModel) {R J P : ℕ} (err2 : Fin R → Fin P → Float64Val)
    (z2 : Fin J → Fin P → Float64Val) : Prog ((Fin R → Float64Val) × (Fin J → Float64Val)) := do
  let z_err ← Prog.each fun j => do
    let s ← Assume.torch.sum M (z2 j)
    pure (M.sqrt_rn s)
  let amp_err ← Prog.each fun i => do
    let s ← Assume.torch.sum M (err2 i)
    pure (M.sqrt_rn s)
  pure (amp_err, z_err)

theorem pair_with_tests.exists_result (M : ArithModel) {R J P : ℕ} (err2 : Fin R → Fin P → Float64Val)
    (z2 : Fin J → Fin P → Float64Val) : ∃ r, r ∈ pair_with_tests M err2 z2 := by
  rw [pair_with_tests_def]
  refine Prog.exists_bind (Prog.exists_each fun _ => Prog.exists_bind (Assume.torch.exists_sum M _)
    fun _ _ => Prog.exists_pure _) fun _ _ => ?_
  exact Prog.exists_bind (Prog.exists_each fun _ => Prog.exists_bind (Assume.torch.exists_sum M _)
    fun _ _ => Prog.exists_pure _) fun _ _ => Prog.exists_pure _

/-- One row: from the bounds of its pieces to the bound of the row. -/
private lemma joined (M : ArithModel) {P : ℕ} {e : Fin P → Float64Val} {s : Float64Val} {δ : Fin P → ℝ} {A B : ℝ}
    (hs : s ∈ Assume.torch.sum M e) (nn : ∀ p, NonNegOrInf (e p)) (f : (M.sqrt_rn s).IsFin) (small : P ≤ 10 ^ 8)
    (δ0 : ∀ p, 0 ≤ δ p) (A0 : 0 ≤ A) (A1 : A ≤ 1 + 1 / 10 ^ 9) (B0 : 0 ≤ B)
    (B1 : Real.sqrt P * B ≤ 9 / 10 ^ 158)
    (piece : (∀ p, (e p).IsFin) → ∀ p, δ p ≤ A * Real.sqrt (e p).val + B) :
    (∀ p, (e p).IsFin) ∧ l2 δ ≤ (1 + 2 / 10 ^ 8) * (M.sqrt_rn s).val + 1 / 10 ^ 157 := by
  have u0 := u_nonneg
  have e0 := etaMin_pos
  have sf := sqrt_rn_isFin_args M f
  obtain ⟨-, h⟩ := Assume.torch.sum_lower M hs nn
  obtain ⟨ef, low⟩ := h sf.1
  refine ⟨ef, ?_⟩
  have PR : (P : ℝ) ≤ 10 ^ 8 := by exact_mod_cast small
  have Pu : (P : ℝ) * u ≤ 1 / 1000 := le_trans (mul_le_mul_of_nonneg_right PR u0) (by unfold u; norm_num)
  set X := ∑ p, (e p).val with hX
  have X0 : 0 ≤ X := Finset.sum_nonneg fun p _ => (nn p).2 (ef p)
  have acc : Acc M P 0 X s := by
    refine ⟨?_, fun _ => ?_⟩
    · exact (Assume.torch.sum_lower M hs nn).1
    · rw [zero_mul, sub_zero]
      exact le_trans (mul_le_mul_of_nonneg_right (one_sub_u_pow_anti (Nat.sub_le P 1)) X0) low
  have h1 := acc.sqrt_le sf.1 X0 le_rfl Pu
  rw [zero_mul, Real.sqrt_zero, mul_zero, add_zero] at h1
  set err := (M.sqrt_rn s).val with herr
  have ev : err = M.rn (Real.sqrt s.val) := sqrt_rn_val M f
  have err0 : 0 ≤ err := by rw [ev]; exact rn_nonneg M (Real.sqrt_nonneg _)
  have h2 : Real.sqrt s.val ≤ (1 + 101 / 100 * u) * (err + etaMin) := by
    have h3 := rn_ge M (Real.sqrt s.val) (Real.sqrt_nonneg _)
    rw [← ev] at h3
    have k : 1 ≤ (1 + 101 / 100 * u) * (1 - u) := by unfold u; norm_num
    have h4 := mul_le_mul_of_nonneg_right k (Real.sqrt_nonneg s.val)
    have h5 := mul_le_mul_of_nonneg_left (show (1 - u) * Real.sqrt s.val ≤ err + etaMin by linarith)
      (show 0 ≤ 1 + 101 / 100 * u by positivity)
    nlinarith [h4, h5]
  have h6 : l2 δ ≤ A * l2 (fun p => Real.sqrt (e p).val) + Real.sqrt P * B := by
    have h7 := l2_le_add_const (f := δ) (g := fun p => Real.sqrt (e p).val) (c := A) (d := B) A0 B0
      (fun p => by rw [abs_of_nonneg (δ0 p)]; exact piece ef p)
    rwa [Fintype.card_fin] at h7
  have h8 : l2 (fun p => Real.sqrt (e p).val) = Real.sqrt X := by
    unfold l2
    rw [hX]
    exact congrArg _ (Finset.sum_congr rfl fun p _ => Real.sq_sqrt ((nn p).2 (ef p)))
  rw [h8] at h6
  have c1 : (0 : ℝ) ≤ 1 + ((P : ℝ) + 1) * u := by positivity
  have h9 := h1.trans (mul_le_mul_of_nonneg_left h2 c1)
  have h10 := mul_le_mul_of_nonneg_left h9 A0
  have fac : A * ((1 + ((P : ℝ) + 1) * u) * (1 + 101 / 100 * u)) ≤ 1 + 2 / 10 ^ 8 := by
    have h11 : 1 + ((P : ℝ) + 1) * u ≤ 1 + 12 / 10 ^ 9 := by
      have : ((P : ℝ) + 1) * u ≤ 12 / 10 ^ 9 :=
        le_trans (mul_le_mul_of_nonneg_right (by linarith : (P : ℝ) + 1 ≤ 10 ^ 8 + 1) u0) (by unfold u; norm_num)
      linarith
    have h12 := mul_le_mul_of_nonneg_right h11 (show 0 ≤ 1 + 101 / 100 * u by positivity)
    have h13 := mul_le_mul A1 h12 (mul_nonneg c1 (by positivity)) (by norm_num)
    refine h13.trans ?_
    unfold u; norm_num
  have h14 := mul_le_mul_of_nonneg_right fac (add_nonneg err0 e0.le)
  have tiny : (1 + 2 / 10 ^ 8) * etaMin + 9 / 10 ^ 158 ≤ (1 : ℝ) / 10 ^ 157 := by
    have h1 : etaMin ≤ (1 : ℝ) / 10 ^ 160 := by
      have h2 : etaMin ≤ ((2 : ℝ) ^ (-200 : ℤ)) ^ 3 := by
        rw [etaMin, ← zpow_natCast, ← zpow_mul]; exact pow2_le (by norm_num)
      exact h2.trans (by norm_num)
    have h3 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 + 2 / 10 ^ 8 by norm_num)
    refine (add_le_add h3 le_rfl).trans ?_
    norm_num
  nlinarith [h6, h10, h14, B1, tiny]

/-- `pair_with_tests`: the error lengths that the call of `add_pairing` needs for its first assumption. `δ i p` is the
length of the error of the piece `p` of the row `i`, and `A`, `B` are the constants of the piece: of `analyse_samples`
(`A = 1+(nS+9)u`, `B = 2^-535`), or of `test_field_analysis` (`A = 1+(K+9)u`, `B = √K 2^-536`). `short`: a row has less
than `2·10^8` entries (test `:546`). -/
theorem pair_with_tests.contract (M : ArithModel) {R J P : ℕ} (err2 : Fin R → Fin P → Float64Val)
    (z2 : Fin J → Fin P → Float64Val) (short : P ≤ 10 ^ 8) (err2_nn : ∀ i p, NonNegOrInf (err2 i p))
    (z2_nn : ∀ j p, NonNegOrInf (z2 j p))
    {amp_err : Fin R → Float64Val} {z_err : Fin J → Float64Val}
    (result : (amp_err, z_err) ∈ pair_with_tests M err2 z2) :
    (∀ i (δ : Fin P → ℝ) (A B : ℝ), (∀ p, 0 ≤ δ p) → 0 ≤ A → A ≤ 1 + 1 / 10 ^ 9 → 0 ≤ B →
      Real.sqrt P * B ≤ 9 / 10 ^ 158 → ((∀ p, (err2 i p).IsFin) → ∀ p, δ p ≤ A * Real.sqrt (err2 i p).val + B) →
      (amp_err i).IsFin → (∀ p, (err2 i p).IsFin) ∧ l2 δ ≤ (1 + 2 / 10 ^ 8) * (amp_err i).val + 1 / 10 ^ 157) ∧
    (∀ j (δ : Fin P → ℝ) (A B : ℝ), (∀ p, 0 ≤ δ p) → 0 ≤ A → A ≤ 1 + 1 / 10 ^ 9 → 0 ≤ B →
      Real.sqrt P * B ≤ 9 / 10 ^ 158 → ((∀ p, (z2 j p).IsFin) → ∀ p, δ p ≤ A * Real.sqrt (z2 j p).val + B) →
      (z_err j).IsFin → (∀ p, (z2 j p).IsFin) ∧ l2 δ ≤ (1 + 2 / 10 ^ 8) * (z_err j).val + 1 / 10 ^ 157) := by
  rw [pair_with_tests_def] at result
  obtain ⟨z', hz, result⟩ := Prog.mem_bind.1 result
  obtain ⟨a', ha, result⟩ := Prog.mem_bind.1 result
  rw [Prog.mem_pure] at result
  simp only [Prod.mk.injEq] at result
  obtain ⟨rfl, rfl⟩ := result
  constructor
  · intro i δ A B δ0 A0 A1 B0 B1 piece f
    obtain ⟨s, hs, h⟩ := Prog.mem_bind.1 (ha i)
    rw [Prog.mem_pure] at h
    rw [h] at f ⊢
    exact joined M hs (err2_nn i) f short δ0 A0 A1 B0 B1 piece
  · intro j δ A B δ0 A0 A1 B0 B1 piece f
    obtain ⟨s, hs, h⟩ := Prog.mem_bind.1 (hz j)
    rw [Prog.mem_pure] at h
    rw [h] at f ⊢
    exact joined M hs (z2_nn j) f short δ0 A0 A1 B0 B1 piece

/-- The assumptions of `pair_with_tests.contract` hold for zero data. -/
example : NonNegOrInf float64Zero ∧ (1 : ℕ) ≤ 10 ^ 8 := ⟨nonNegOrInf_zero, by norm_num⟩

/-! ## `cell_linear`, lines 847-848 and 860-865 -/

/-- `cell_linear`, the step `as_rows` (lines 847-848) for one row of `N` complex entries: the high words, and the rounded
root of the rounded sum of `(|low| + radius)²`. -/
noncomputable irreducible_def cell_linear (M : ArithModel) {N : ℕ} (b : Fin N → ComplexBall) :
    Prog ((Fin N → ComplexF) × Float64Val) := do
  let low ← Prog.each fun i => Assume.cuda.abs M ((b i).lo, (b i).ilo)
  let s ← row_square M (fun (_ : Fin 1) i => M.add_rn (low i) (b i).rad)
  pure (fun i => ((b i).hi, (b i).ihi), M.sqrt_rn (s 0))

theorem cell_linear.exists_result (M : ArithModel) {N : ℕ} (b : Fin N → ComplexBall) :
    ∃ r, r ∈ cell_linear M b := by
  rw [cell_linear_def]
  refine Prog.exists_bind (Prog.exists_each fun _ => Assume.cuda.exists_abs M _) fun _ _ => ?_
  exact Prog.exists_bind (row_square.exists_result M _) fun _ _ => Prog.exists_pure _

/-- The mean over the two angles. -/
noncomputable def torus_mean (g : ℝ → ℝ → ℝ) : ℝ :=
  ((2 * Real.pi) ^ 2)⁻¹ * ∫ a1 in (0 : ℝ)..2 * Real.pi, ∫ a2 in (0 : ℝ)..2 * Real.pi, g a1 a2

lemma exp_integral (n : ℤ) :
    ∫ a in (0 : ℝ)..2 * Real.pi, Complex.exp (Complex.I * (n : ℂ) * (a : ℂ))
      = if n = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  split_ifs with h
  · simp [h]
  · have c : Complex.I * (n : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.2 h)
    rw [integral_exp_mul_complex c]
    have e : Complex.exp (Complex.I * (n : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [Complex.exp_eq_one_iff]
      exact ⟨n, by push_cast; ring⟩
    rw [e]; simp

private lemma wave_mean (c : ℂ) (m : ℤ × ℤ) :
    ∫ a1 in (0 : ℝ)..2 * Real.pi, ∫ a2 in (0 : ℝ)..2 * Real.pi,
        c * (Complex.exp (Complex.I * (m.1 : ℂ) * (a1 : ℂ)) * Complex.exp (Complex.I * (m.2 : ℂ) * (a2 : ℂ)))
      = if m = 0 then c * (((2 * Real.pi) ^ 2 : ℝ) : ℂ) else 0 := by
  simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const, exp_integral]
  by_cases h : m = 0
  · rw [if_pos h, h]; simp [sq]
  · rw [if_neg h]
    have : m.1 ≠ 0 ∨ m.2 ≠ 0 := by
      by_contra c
      push Not at c
      exact h (Prod.ext c.1 c.2)
    rcases this with h | h <;> simp [h]

/-- Parseval over a half list: the mean of the product of the two real functions is the sum of the stored coefficients,
each with its multiplicity. -/
theorem parseval (K : List Label) (half : HalfList K) (A Z : Label → ℂ)
    (A0 : (0 : Label) ∈ K → (A 0).im = 0) (Z0 : (0 : Label) ∈ K → (Z 0).im = 0) :
    torus_mean (fun a1 a2 => modeSum K A (a1, a2) * modeSum K Z (a1, a2))
      = ∑ k ∈ K.toFinset, (k.mult : ℝ) * ((A k).re * (Z k).re + (A k).im * (Z k).im) := by
  set S := K.toFinset with hS
  set w : ℤ × ℤ → ℝ → ℝ → ℂ := fun m a1 a2 =>
    Complex.exp (Complex.I * (m.1 : ℂ) * (a1 : ℂ)) * Complex.exp (Complex.I * (m.2 : ℂ) * (a2 : ℂ)) with hw
  have ms : ∀ (C : Label → ℂ) a1 a2, modeSum K C (a1, a2) = ∑ k ∈ S, (k.mult : ℝ) * (C k * w k a1 a2).re := by
    intro C a1 a2
    unfold modeSum
    rw [hS, List.sum_toFinset _ half.1]
    refine congrArg _ (List.map_congr_left fun k _ => ?_)
    simp only [hw]
    rw [← Complex.exp_add]
    congr 4
    ring
  set G : ℝ → ℝ → ℂ := fun a1 a2 => ∑ k ∈ S, ∑ l ∈ S,
    ((((k.mult : ℝ) * (l.mult : ℝ) / 2 : ℝ) : ℂ) * (A k * Z l) * w (k + l) a1 a2
      + (((k.mult : ℝ) * (l.mult : ℝ) / 2 : ℝ) : ℂ) * (A k * (starRingEnd ℂ) (Z l)) * w (k - l) a1 a2) with hG
  have wadd : ∀ k l a1 a2, w (k + l) a1 a2 = w k a1 a2 * w l a1 a2 := by
    intro k l a1 a2
    simp only [hw, Prod.fst_add, Prod.snd_add, Int.cast_add, mul_add, add_mul, Complex.exp_add]
    ring
  have wsub : ∀ k l a1 a2, w (k - l) a1 a2 = w k a1 a2 * (starRingEnd ℂ) (w l a1 a2) := by
    intro k l a1 a2
    have e : (starRingEnd ℂ) (w l a1 a2) = w (-l) a1 a2 := by
      simp only [hw, map_mul, ← Complex.exp_conj, Complex.conj_I, Complex.conj_ofReal, map_intCast, Prod.fst_neg,
        Prod.snd_neg, Int.cast_neg, neg_mul, mul_neg]
    rw [e, sub_eq_add_neg, wadd]
  have prod : ∀ a1 a2, modeSum K A (a1, a2) * modeSum K Z (a1, a2) = (G a1 a2).re := by
    intro a1 a2
    rw [ms, ms, Finset.sum_mul_sum, hG, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have pr : ∀ X Y : ℂ, X.re * Y.re = ((X * Y).re + (X * (starRingEnd ℂ) Y).re) / 2 := by
      intro X Y
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    have e1 : A k * Z l * w (k + l) a1 a2 = (A k * w k a1 a2) * (Z l * w l a1 a2) := by rw [wadd]; ring
    have e2 : A k * (starRingEnd ℂ) (Z l) * w (k - l) a1 a2
        = (A k * w k a1 a2) * (starRingEnd ℂ) (Z l * w l a1 a2) := by simp only [wsub, map_mul]; ring
    have re3 : ∀ (r : ℝ) (x y : ℂ), ((r : ℂ) * x * y).re = r * (x * y).re := fun r x y => by
      rw [mul_assoc, Complex.re_ofReal_mul]
    rw [Complex.add_re, re3, re3, e1, e2, mul_mul_mul_comm, pr]
    ring
  have wc1 : ∀ m a1, Continuous fun a2 => w m a1 a2 := fun m a1 => by simp only [hw]; fun_prop
  have wc2 : ∀ m, Continuous fun a1 => ∫ a2 in (0 : ℝ)..2 * Real.pi, w m a1 a2 := fun m => by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 (2 * Real.pi)
    simp only [hw, Function.uncurry]; fun_prop
  have Gc : ∀ a1, Continuous fun a2 => G a1 a2 := fun a1 => by
    simp only [hG, hw]; fun_prop
  have Gc2 : Continuous fun a1 => ∫ a2 in (0 : ℝ)..2 * Real.pi, G a1 a2 := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 (2 * Real.pi)
    simp only [hG, hw, Function.uncurry]; fun_prop
  have re1 : ∫ a1 in (0 : ℝ)..2 * Real.pi, ∫ a2 in (0 : ℝ)..2 * Real.pi, (G a1 a2).re
      = (∫ a1 in (0 : ℝ)..2 * Real.pi, ∫ a2 in (0 : ℝ)..2 * Real.pi, G a1 a2).re := by
    have inner : ∀ a1, ∫ a2 in (0 : ℝ)..2 * Real.pi, (G a1 a2).re = (∫ a2 in (0 : ℝ)..2 * Real.pi, G a1 a2).re :=
      fun a1 => Complex.reCLM.intervalIntegral_comp_comm ((Gc a1).intervalIntegrable _ _)
    simp only [inner]
    exact Complex.reCLM.intervalIntegral_comp_comm (Gc2.intervalIntegrable _ _)
  have integral : ∫ a1 in (0 : ℝ)..2 * Real.pi, ∫ a2 in (0 : ℝ)..2 * Real.pi, G a1 a2
      = ∑ k ∈ S, ∑ l ∈ S,
        ((if k + l = 0 then (((k.mult : ℝ) * (l.mult : ℝ) / 2 : ℝ) : ℂ) * (A k * Z l) * (((2 * Real.pi) ^ 2 : ℝ) : ℂ) else 0)
          + (if k - l = 0 then (((k.mult : ℝ) * (l.mult : ℝ) / 2 : ℝ) : ℂ) * (A k * (starRingEnd ℂ) (Z l))
              * (((2 * Real.pi) ^ 2 : ℝ) : ℂ) else 0)) := by
    set T : ℂ → ℤ × ℤ → ℝ → ℝ → ℂ := fun c m a1 a2 => c * w m a1 a2 with hT
    have Ti : ∀ c m a1, IntervalIntegrable (fun a2 => T c m a1 a2) MeasureTheory.volume 0 (2 * Real.pi) :=
      fun c m a1 => (continuous_const.mul (wc1 m a1)).intervalIntegrable _ _
    have To : ∀ c m, IntervalIntegrable (fun a1 => ∫ a2 in (0 : ℝ)..2 * Real.pi, T c m a1 a2)
        MeasureTheory.volume 0 (2 * Real.pi) := fun c m => by
      simp only [hT, intervalIntegral.integral_const_mul]
      exact (continuous_const.mul (wc2 m)).intervalIntegrable _ _
    have two : ∀ (c d : ℂ) (m n : ℤ × ℤ),
        (∫ a1 in (0 : ℝ)..2 * Real.pi, ∫ a2 in (0 : ℝ)..2 * Real.pi, (T c m a1 a2 + T d n a1 a2))
          = (if m = 0 then c * (((2 * Real.pi) ^ 2 : ℝ) : ℂ) else 0)
            + (if n = 0 then d * (((2 * Real.pi) ^ 2 : ℝ) : ℂ) else 0) := by
      intro c d m n
      simp only [intervalIntegral.integral_add (Ti c m _) (Ti d n _)]
      rw [intervalIntegral.integral_add (To c m) (To d n)]
      simp only [hT, hw]
      rw [wave_mean, wave_mean]
    have Si : ∀ (k l : ℤ × ℤ) (c d : ℂ) a1, IntervalIntegrable (fun a2 => T c (k + l) a1 a2 + T d (k - l) a1 a2)
        MeasureTheory.volume 0 (2 * Real.pi) := fun k l c d a1 => (Ti _ _ a1).add (Ti _ _ a1)
    have So : ∀ (k l : ℤ × ℤ) (c d : ℂ), IntervalIntegrable
        (fun a1 => ∫ a2 in (0 : ℝ)..2 * Real.pi, (T c (k + l) a1 a2 + T d (k - l) a1 a2))
        MeasureTheory.volume 0 (2 * Real.pi) := fun k l c d => by
      simp only [intervalIntegral.integral_add (Ti c (k + l) _) (Ti d (k - l) _)]
      exact (To _ _).add (To _ _)
    set c1 : Label → Label → ℂ := fun k l => (((k.mult : ℝ) * (l.mult : ℝ) / 2 : ℝ) : ℂ) * (A k * Z l) with hc1
    set c2 : Label → Label → ℂ := fun k l =>
      (((k.mult : ℝ) * (l.mult : ℝ) / 2 : ℝ) : ℂ) * (A k * (starRingEnd ℂ) (Z l)) with hc2
    have GT : ∀ a1 a2, G a1 a2 = ∑ k ∈ S, ∑ l ∈ S, (T (c1 k l) (k + l) a1 a2 + T (c2 k l) (k - l) a1 a2) :=
      fun a1 a2 => by simp only [hG, hT, hc1, hc2]
    have in1 : ∀ a1, ∫ a2 in (0 : ℝ)..2 * Real.pi, G a1 a2
        = ∑ k ∈ S, ∑ l ∈ S, ∫ a2 in (0 : ℝ)..2 * Real.pi, (T (c1 k l) (k + l) a1 a2 + T (c2 k l) (k - l) a1 a2) := by
      intro a1
      simp only [GT]
      rw [intervalIntegral.integral_finset_sum]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [intervalIntegral.integral_finset_sum]
        exact fun l _ => Si k l _ _ a1
      · intro k _
        have := IntervalIntegrable.sum S fun l (_ : l ∈ S) => Si k l (c1 k l) (c2 k l) a1
        simpa only [Finset.sum_fn] using this
    simp only [in1]
    rw [intervalIntegral.integral_finset_sum]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [intervalIntegral.integral_finset_sum]
      · exact Finset.sum_congr rfl fun l _ => two _ _ _ _
      · exact fun l _ => So k l _ _
    · intro k _
      have := IntervalIntegrable.sum S fun l (_ : l ∈ S) => So k l (c1 k l) (c2 k l)
      simpa only [Finset.sum_fn] using this
  have e : ∀ a1 a2, modeSum K A (a1, a2) * modeSum K Z (a1, a2) = (G a1 a2).re := prod
  unfold torus_mean
  simp only [e]
  rw [re1, integral, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have kK : k ∈ K := List.mem_toFinset.1 hk
  have pi0 : ((2 * Real.pi) ^ 2 : ℝ) ≠ 0 := by positivity
  have only : ∀ l ∈ S, l ≠ k →
      ((if k + l = 0 then (((k.mult : ℝ) * (l.mult : ℝ) / 2 : ℝ) : ℂ) * (A k * Z l) * (((2 * Real.pi) ^ 2 : ℝ) : ℂ) else 0)
        + (if k - l = 0 then (((k.mult : ℝ) * (l.mult : ℝ) / 2 : ℝ) : ℂ) * (A k * (starRingEnd ℂ) (Z l))
            * (((2 * Real.pi) ^ 2 : ℝ) : ℂ) else 0)) = 0 := by
    intro l hl ne
    have lK : l ∈ K := List.mem_toFinset.1 hl
    have h1 : k - l ≠ 0 := fun c => ne (sub_eq_zero.1 c).symm
    have h2 : k + l ≠ 0 := by
      intro c
      have e1 : -k = l := neg_eq_of_add_eq_zero_right c
      have k0 : k = 0 := half.2 k kK (e1 ▸ lK)
      apply ne
      rw [← e1, k0, neg_zero]
    rw [if_neg h2, if_neg h1, add_zero]
  rw [Finset.sum_eq_single_of_mem k hk only, sub_self, if_pos rfl]
  by_cases k0 : k = 0
  · subst k0
    have a0 := A0 kK
    have z0 := Z0 kK
    rw [add_zero, if_pos rfl]
    simp only [Label.mult_zero, Nat.cast_one, mul_one, Complex.add_re, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, a0, z0]
    rw [inv_mul_eq_iff_eq_mul₀ pi0]
    ring
  · have kk : k + k ≠ 0 := by
      intro c
      apply k0
      have h1 := congrArg Prod.fst c
      have h2 := congrArg Prod.snd c
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] at h1 h2
      exact Prod.ext (by simp only [Prod.fst_zero]; omega) (by simp only [Prod.snd_zero]; omega)
    have m2 : k.mult = 2 := if_neg k0
    rw [if_neg kk, zero_add, m2]
    simp only [Nat.cast_ofNat, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im]
    rw [inv_mul_eq_iff_eq_mul₀ pi0]
    ring

/-- `cell_linear`. Part 1 (lines 847-848): the row and its error length, as `add_pairing` asks for them. Part 2 (lines
860-865): the scalar product of the rows of `A` and of `mult · W · g · ζ` (real and imaginary part of each slot `c`, node
`ν`, key `k`) is the sum over the nodes of `W` times the means of the products over the angles, with `g = (1, q̂, q̂)`. The
same holds for `A*`, with `-(i/2)(k₁-k₂) A` in place of `A`. `short`: the row has less than `2·10^8` doubles (test
`:546`). `real0`: the stored coefficients at the key 0 are real (data check `_half_families`). -/
theorem cell_linear.contract (M : ArithModel) {N : ℕ} (b : Fin N → ComplexBall) (z : Fin N → ℂ)
    (short : N ≤ 10 ^ 8) (encl : ∀ i, EnclosesC (b i) (z i))
    {mid : Fin N → ComplexF} {err : Float64Val} (result : (mid, err) ∈ cell_linear M b) :
    (err.IsFin → (∀ i, (mid i).IsFin) →
      l2 (fun i => ‖(mid i).val - z i‖) ≤ (1 + 12 / 10 ^ 9) * err.val + 3 / 10 ^ 158) ∧
    (∀ (slots nodes : ℕ) (K : List Label), HalfList K → ∀ (W : Fin nodes → ℝ) (g : Fin slots → Fin nodes → ℝ)
      (A Z : Fin slots → Fin nodes → Label → ℂ), (∀ c ν, (0 : Label) ∈ K → (A c ν 0).im = 0) →
      (∀ c ν, (0 : Label) ∈ K → (Z c ν 0).im = 0) →
      ∑ c, ∑ ν, ∑ k ∈ K.toFinset, ((A c ν k).re * ((k.mult : ℝ) * W ν * g c ν * (Z c ν k).re)
          + (A c ν k).im * ((k.mult : ℝ) * W ν * g c ν * (Z c ν k).im))
        = ∑ ν, W ν * ∑ c, g c ν *
            torus_mean (fun a1 a2 => modeSum K (A c ν) (a1, a2) * modeSum K (Z c ν) (a1, a2))) := by
  rw [cell_linear_def] at result
  obtain ⟨low, hlow, result⟩ := Prog.mem_bind.1 result
  obtain ⟨s, hs, result⟩ := Prog.mem_bind.1 result
  rw [Prog.mem_pure] at result
  simp only [Prod.mk.injEq] at result
  obtain ⟨rfl, rfl⟩ := result
  constructor
  · intro ef midf
    have u0 := u_nonneg
    have e0 := etaMin_pos
    have sf := sqrt_rn_isFin_args M ef
    have acc := row_square.acc M hs 0
    set t := fun i => M.add_rn (low i) (b i).rad with ht
    have gp : ∀ i, (M.mul_rn (t i) (t i)).IsFin := acc.2 sf.1
    have h := row_error M (δ := fun i => ‖ComplexF.val ((b i).hi, (b i).ihi) - z i‖) (t := fun i => (t i).val)
      acc.1 sf.1 (Fintype.card_fin N) (Nat.le_succ N) (by positivity) le_rfl short (fun i => by
        rw [abs_of_nonneg (norm_nonneg _)]
        exact mid_error M (encl i) (hlow i) (mul_rn_isFin_args M (gp i)).1 (midf i).1 (midf i).2)
    refine h.trans ?_
    set S := (s 0).val with hS
    have ev : (M.sqrt_rn (s 0)).val = M.rn (Real.sqrt S) := sqrt_rn_val M ef
    set err := (M.sqrt_rn (s 0)).val with herr
    have err0 : 0 ≤ err := by rw [ev]; exact rn_nonneg M (Real.sqrt_nonneg _)
    have h2 : Real.sqrt S ≤ (1 + 101 / 100 * u) * (err + etaMin) := by
      have h3 := rn_ge M (Real.sqrt S) (Real.sqrt_nonneg _)
      rw [← ev] at h3
      have k : 1 ≤ (1 + 101 / 100 * u) * (1 - u) := by unfold u; norm_num
      have h4 := mul_le_mul_of_nonneg_right k (Real.sqrt_nonneg S)
      have h5 := mul_le_mul_of_nonneg_left (show (1 - u) * Real.sqrt S ≤ err + etaMin by linarith)
        (show 0 ≤ 1 + 101 / 100 * u by positivity)
      nlinarith [h4, h5]
    have NR : (N : ℝ) ≤ 10 ^ 8 := by exact_mod_cast short
    have c1 : (0 : ℝ) ≤ 1 + ((N : ℝ) + 9) * u := by positivity
    have fac : (1 + ((N : ℝ) + 9) * u) * (1 + 101 / 100 * u) ≤ 1 + 12 / 10 ^ 9 := by
      have h6 : 1 + ((N : ℝ) + 9) * u ≤ 1 + ((10 : ℝ) ^ 8 + 9) * u := by
        have := mul_le_mul_of_nonneg_right (show (N : ℝ) + 9 ≤ 10 ^ 8 + 9 by linarith) u0
        linarith
      refine (mul_le_mul_of_nonneg_right h6 (by positivity)).trans ?_
      unfold u; norm_num
    have h7 := mul_le_mul_of_nonneg_left h2 c1
    have h8 := mul_le_mul_of_nonneg_right fac (add_nonneg err0 e0.le)
    have sN : Real.sqrt N ≤ 10 ^ 4 := by
      rw [Real.sqrt_le_left (by norm_num)]; exact NR.trans (by norm_num)
    have h9 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right sN (show (0 : ℝ) ≤ 3 / 4 by norm_num))
      (show (0 : ℝ) ≤ 2 ^ (-537 : ℤ) by positivity)
    have tiny : (1 + 12 / 10 ^ 9) * etaMin + 10 ^ 4 * (3 / 4) * 2 ^ (-537 : ℤ) ≤ (3 : ℝ) / 10 ^ 158 := by
      have h1 : (2 : ℝ) ^ (-537 : ℤ) ≤ 1 / (3 * 10 ^ 161) := by
        rw [show (-537 : ℤ) = (-179) * 3 by norm_num, zpow_mul]; norm_num
      have h2 := etaMin_le_t
      have h3 : etaMin ≤ (2 : ℝ) ^ (-537 : ℤ) := by
        have t0 : (0 : ℝ) ≤ 2 ^ (-537 : ℤ) := by positivity
        linarith
      have h4 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 1 + 12 / 10 ^ 9 by norm_num)
      refine (add_le_add h4 le_rfl).trans ?_
      have t0 : (0 : ℝ) ≤ 2 ^ (-537 : ℤ) := by positivity
      have h5 : (1 + 12 / 10 ^ 9) * (2 : ℝ) ^ (-537 : ℤ) + 10 ^ 4 * (3 / 4) * 2 ^ (-537 : ℤ)
          ≤ 8000 * 2 ^ (-537 : ℤ) := by linarith
      refine h5.trans ((mul_le_mul_of_nonneg_left h1 (by norm_num)).trans ?_)
      norm_num
    nlinarith [h7, h8, h9, tiny]
  · intro slots nodes K half W g A Z A0 Z0
    have p := fun c ν => parseval K half (A c ν) (Z c ν) (A0 c ν) (Z0 c ν)
    simp only [p]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring

/-- The assumptions of `cell_linear.contract` hold for a row of zero balls. -/
example : ∃ b : Fin 1 → ComplexBall, (∀ i, EnclosesC (b i) 0) ∧ (1 : ℕ) ≤ 10 ^ 8 ∧ HalfList [0] := by
  refine ⟨fun _ => ⟨float64Zero, float64Zero, float64Zero, float64Zero, float64Zero⟩, fun _ => ?_, by norm_num,
    halfList_zero⟩
  refine ⟨nonNegOrInf_zero, ?_⟩
  have f0 : IsFloat64 (0 : ℝ) := by simpa using isFloat64_natCast (n := 0) (by norm_num)
  simp only [WideValidComplex, float64Zero]
  refine ⟨le_rfl, ?_, ?_, ?_⟩ <;> simp [partErrSq, WidePart, WideSizeCond, f0]

/-! ## `parseval_program` (line 290) and `cell_centre` (lines 1064-1068): sums of squares are integrals -/

/-- `e^{i m·a}` at the angles `a = (a1, a2)`. -/
noncomputable def wave (m : ℤ × ℤ) (a1 a2 : ℝ) : ℂ :=
  Complex.exp (Complex.I * (m.1 : ℂ) * (a1 : ℂ)) * Complex.exp (Complex.I * (m.2 : ℂ) * (a2 : ℂ))

/-- On the `N1 × N2` equally spaced angles the mean of `H` is its mean over the torus, and the integrals exist. -/
def SampleExact (N1 N2 : ℕ) (H : ℝ → ℝ → ℝ) : Prop :=
  Continuous (fun p : ℝ × ℝ => H p.1 p.2) ∧
    (∑ s : Fin N1 × Fin N2, H (2 * Real.pi * (s.1 : ℕ) / N1) (2 * Real.pi * (s.2 : ℕ) / N2)) / ((N1 * N2 : ℕ) : ℝ)
      = torus_mean H

lemma torus_mean_sum {ι : Type} (J : Finset ι) (H : ι → ℝ → ℝ → ℝ)
    (hH : ∀ j ∈ J, Continuous fun p : ℝ × ℝ => H j p.1 p.2) :
    torus_mean (fun a1 a2 => ∑ j ∈ J, H j a1 a2) = ∑ j ∈ J, torus_mean (H j) := by
  have c1 : ∀ j ∈ J, ∀ a1, Continuous fun a2 => H j a1 a2 := fun j hj a1 =>
    (hH j hj).comp (continuous_const.prodMk continuous_id)
  have c2 : ∀ j ∈ J, Continuous fun a1 => ∫ a2 in (0 : ℝ)..2 * Real.pi, H j a1 a2 := fun j hj =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hH j hj) 0 (2 * Real.pi)
  have inner : ∀ a1, ∫ a2 in (0 : ℝ)..2 * Real.pi, ∑ j ∈ J, H j a1 a2
      = ∑ j ∈ J, ∫ a2 in (0 : ℝ)..2 * Real.pi, H j a1 a2 := fun a1 =>
    intervalIntegral.integral_finsetSum fun j hj => (c1 j hj a1).intervalIntegrable _ _
  unfold torus_mean
  simp only [inner]
  rw [intervalIntegral.integral_finsetSum (fun j hj => (c2 j hj).intervalIntegrable _ _), Finset.mul_sum]

lemma SampleExact.sum {ι : Type} {N1 N2 : ℕ} (J : Finset ι) (H : ι → ℝ → ℝ → ℝ)
    (h : ∀ j ∈ J, SampleExact N1 N2 (H j)) : SampleExact N1 N2 (fun a1 a2 => ∑ j ∈ J, H j a1 a2) := by
  refine ⟨continuous_finsetSum J fun j hj => (h j hj).1, ?_⟩
  rw [torus_mean_sum J H fun j hj => (h j hj).1, Finset.sum_comm, Finset.sum_div]
  exact Finset.sum_congr rfl fun j hj => (h j hj).2

lemma SampleExact.add {N1 N2 : ℕ} {H K : ℝ → ℝ → ℝ} (h : SampleExact N1 N2 H) (k : SampleExact N1 N2 K) :
    SampleExact N1 N2 (fun a1 a2 => H a1 a2 + K a1 a2) := by
  have := SampleExact.sum (N1 := N1) (N2 := N2) (Finset.univ : Finset (Fin 2)) ![H, K] (fun j _ => by
    fin_cases j
    · exact h
    · exact k)
  simpa [Fin.sum_univ_two] using this

lemma SampleExact.const_mul {N1 N2 : ℕ} {H : ℝ → ℝ → ℝ} (c : ℝ) (h : SampleExact N1 N2 H) :
    SampleExact N1 N2 (fun a1 a2 => c * H a1 a2) := by
  refine ⟨continuous_const.mul h.1, ?_⟩
  have e : torus_mean (fun a1 a2 => c * H a1 a2) = c * torus_mean H := by
    unfold torus_mean
    simp only [intervalIntegral.integral_const_mul]
    ring
  rw [e, ← h.2, ← Finset.mul_sum, mul_div_assoc]

private lemma sample_one (N : ℕ) (m : ℤ) (hm : |m| < N) :
    ∑ s : Fin N, Complex.exp (Complex.I * (m : ℂ) * ((2 * Real.pi * (s : ℕ) / N : ℝ) : ℂ))
      = if m = 0 then (N : ℂ) else 0 := by
  have h := root_sum N (-m) (by rwa [abs_neg])
  simp only [neg_eq_zero] at h
  rw [← h]
  refine Finset.sum_congr rfl fun s _ => congrArg _ ?_
  push_cast
  ring

/-- One harmonic with `|m1| < N1`, `|m2| < N2` is sampled exactly. -/
lemma sampleExact_wave {N1 N2 : ℕ} (N1pos : 0 < N1) (N2pos : 0 < N2) (c : ℂ) (m : ℤ × ℤ) (h1 : |m.1| < N1)
    (h2 : |m.2| < N2) : SampleExact N1 N2 (fun a1 a2 => (c * wave m a1 a2).re) := by
  have cw : Continuous fun p : ℝ × ℝ => c * wave m p.1 p.2 := by unfold wave; fun_prop
  refine ⟨Complex.continuous_re.comp cw, ?_⟩
  have c1 : ∀ a1, Continuous fun a2 => c * wave m a1 a2 := fun a1 => cw.comp (continuous_const.prodMk continuous_id)
  have c2 : Continuous fun a1 => ∫ a2 in (0 : ℝ)..2 * Real.pi, c * wave m a1 a2 :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' cw 0 (2 * Real.pi)
  have mean : torus_mean (fun a1 a2 => (c * wave m a1 a2).re) = (if m = 0 then c else 0).re := by
    have inner : ∀ a1, ∫ a2 in (0 : ℝ)..2 * Real.pi, (c * wave m a1 a2).re
        = (∫ a2 in (0 : ℝ)..2 * Real.pi, c * wave m a1 a2).re :=
      fun a1 => Complex.reCLM.intervalIntegral_comp_comm ((c1 a1).intervalIntegrable _ _)
    have outer : ∫ a1 in (0 : ℝ)..2 * Real.pi, (∫ a2 in (0 : ℝ)..2 * Real.pi, c * wave m a1 a2).re
        = (∫ a1 in (0 : ℝ)..2 * Real.pi, ∫ a2 in (0 : ℝ)..2 * Real.pi, c * wave m a1 a2).re :=
      Complex.reCLM.intervalIntegral_comp_comm (c2.intervalIntegrable _ _)
    have w : ∫ a1 in (0 : ℝ)..2 * Real.pi, ∫ a2 in (0 : ℝ)..2 * Real.pi, c * wave m a1 a2
        = if m = 0 then c * (((2 * Real.pi) ^ 2 : ℝ) : ℂ) else 0 := wave_mean c m
    unfold torus_mean
    simp only [inner]
    rw [outer, w]
    have pi0 : ((2 * Real.pi) ^ 2 : ℝ) ≠ 0 := by positivity
    split_ifs with h
    · rw [Complex.re_mul_ofReal]
      rw [mul_comm c.re, inv_mul_cancel_left₀ pi0]
    · simp
  have samples : ∑ s : Fin N1 × Fin N2,
      c * wave m (2 * Real.pi * (s.1 : ℕ) / N1) (2 * Real.pi * (s.2 : ℕ) / N2)
        = (if m = 0 then c else 0) * ((N1 * N2 : ℕ) : ℂ) := by
    unfold wave
    rw [← Finset.mul_sum, Fintype.sum_prod_type]
    dsimp only
    rw [← Finset.sum_mul_sum, sample_one N1 m.1 h1, sample_one N2 m.2 h2]
    by_cases h : m = 0
    · rw [h]; simp
    · rw [if_neg h, zero_mul]
      have : m.1 ≠ 0 ∨ m.2 ≠ 0 := by
        by_contra c
        push Not at c
        exact h (Prod.ext c.1 c.2)
      rcases this with h | h <;> simp [h]
  have N0 : (((N1 * N2 : ℕ)) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.mul_pos N1pos N2pos).ne'
  rw [mean, ← Complex.re_sum, samples, ← Complex.ofReal_natCast, Complex.re_mul_ofReal, mul_div_assoc,
    div_self N0, mul_one]

/-- The real function of the coefficients as a sum of waves. -/
lemma modeSum_waves (K : List Label) (nodup : K.Nodup) (A : Label → ℂ) (a1 a2 : ℝ) :
    modeSum K A (a1, a2) = ∑ k ∈ K.toFinset, (k.mult : ℝ) * (A k * wave k a1 a2).re := by
  unfold modeSum
  rw [List.sum_toFinset _ nodup]
  refine congrArg _ (List.map_congr_left fun k _ => ?_)
  simp only [wave]
  rw [← Complex.exp_add]
  congr 4
  ring

private lemma wave_add (k l : ℤ × ℤ) (a1 a2 : ℝ) : wave (k + l) a1 a2 = wave k a1 a2 * wave l a1 a2 := by
  simp only [wave, Prod.fst_add, Prod.snd_add, Int.cast_add, mul_add, add_mul, Complex.exp_add]
  ring

private lemma wave_sub (k l : ℤ × ℤ) (a1 a2 : ℝ) :
    wave (k - l) a1 a2 = wave k a1 a2 * (starRingEnd ℂ) (wave l a1 a2) := by
  have e : (starRingEnd ℂ) (wave l a1 a2) = wave (-l) a1 a2 := by
    simp only [wave, map_mul, ← Complex.exp_conj, Complex.conj_I, Complex.conj_ofReal, map_intCast, Prod.fst_neg,
      Prod.snd_neg, Int.cast_neg, neg_mul, mul_neg]
  rw [e, sub_eq_add_neg, wave_add]

/-- The square of the real function of a half list is sampled exactly by `N_i` points if `2 |k_i| < N_i`. -/
lemma sampleExact_square {N1 N2 : ℕ} (N1pos : 0 < N1) (N2pos : 0 < N2) (K : List Label) (nodup : K.Nodup)
    (resolved : ∀ k ∈ K, 2 * |k.1| < N1 ∧ 2 * |k.2| < N2) (A : Label → ℂ) :
    SampleExact N1 N2 (fun a1 a2 => modeSum K A (a1, a2) ^ 2) := by
  have e : (fun a1 a2 => modeSum K A (a1, a2) ^ 2) = fun a1 a2 => ∑ k ∈ K.toFinset, ∑ l ∈ K.toFinset,
      (((k.mult : ℝ) * (l.mult : ℝ) / 2) * ((A k * A l) * wave (k + l) a1 a2).re +
        ((k.mult : ℝ) * (l.mult : ℝ) / 2) * ((A k * (starRingEnd ℂ) (A l)) * wave (k - l) a1 a2).re) := by
    funext a1 a2
    rw [modeSum_waves K nodup, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    have pr : ∀ X Y : ℂ, X.re * Y.re = ((X * Y).re + (X * (starRingEnd ℂ) Y).re) / 2 := by
      intro X Y
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    have e1 : A k * A l * wave (k + l) a1 a2 = (A k * wave k a1 a2) * (A l * wave l a1 a2) := by
      rw [wave_add]; ring
    have e2 : A k * (starRingEnd ℂ) (A l) * wave (k - l) a1 a2
        = (A k * wave k a1 a2) * (starRingEnd ℂ) (A l * wave l a1 a2) := by simp only [wave_sub, map_mul]; ring
    rw [e1, e2, mul_mul_mul_comm, pr]
    ring
  rw [e]
  refine SampleExact.sum _ _ fun k hk => SampleExact.sum _ _ fun l hl => ?_
  have rk := resolved k (List.mem_toFinset.1 hk)
  have rl := resolved l (List.mem_toFinset.1 hl)
  have a1 := abs_add_le k.1 l.1
  have a2 := abs_add_le k.2 l.2
  have s1 := abs_sub k.1 l.1
  have s2 := abs_sub k.2 l.2
  refine SampleExact.add (SampleExact.const_mul _ ?_) (SampleExact.const_mul _ ?_)
  · refine sampleExact_wave N1pos N2pos _ _ ?_ ?_
    · simp only [Prod.fst_add]; omega
    · simp only [Prod.snd_add]; omega
  · refine sampleExact_wave N1pos N2pos _ _ ?_ ?_
    · simp only [Prod.fst_sub]; omega
    · simp only [Prod.snd_sub]; omega

/-- The mean of the square over the torus is the sum of the squared moduli with their multiplicities; a coefficient at
the key 0 that is not real makes the sum only larger. -/
lemma torus_mean_square (K : List Label) (half : HalfList K) (A : Label → ℂ) :
    torus_mean (fun a1 a2 => modeSum K A (a1, a2) ^ 2) ≤ ∑ k ∈ K.toFinset, (k.mult : ℝ) * ‖A k‖ ^ 2 ∧
    (((0 : Label) ∈ K → (A 0).im = 0) →
      torus_mean (fun a1 a2 => modeSum K A (a1, a2) ^ 2) = ∑ k ∈ K.toFinset, (k.mult : ℝ) * ‖A k‖ ^ 2) := by
  have nsq : ∀ z : ℂ, z.re * z.re + z.im * z.im = ‖z‖ ^ 2 := fun z => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have eq : ∀ B : Label → ℂ, ((0 : Label) ∈ K → (B 0).im = 0) →
      torus_mean (fun a1 a2 => modeSum K B (a1, a2) ^ 2) = ∑ k ∈ K.toFinset, (k.mult : ℝ) * ‖B k‖ ^ 2 := by
    intro B B0
    have h := parseval K half B B B0 B0
    simp only [← sq (modeSum K B _)] at h
    rw [h]
    exact Finset.sum_congr rfl fun k _ => by rw [nsq]
  refine ⟨?_, eq A⟩
  set B := Function.update A 0 ((A 0).re : ℂ) with hB
  have same : ∀ a, modeSum K B a = modeSum K A a := by
    intro a
    unfold modeSum
    refine congrArg _ (List.map_congr_left fun k _ => ?_)
    by_cases h : k = 0
    · subst h; simp [hB]
    · rw [hB, Function.update_of_ne h]
  have h := eq B (fun _ => by simp [hB])
  simp only [same] at h
  rw [h]
  refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  by_cases h : k = 0
  · subst h
    rw [hB, Function.update_self, Complex.norm_real]
    exact pow_le_pow_left₀ (norm_nonneg _) (Complex.abs_re_le_norm _) 2
  · rw [hB, Function.update_of_ne h]

private lemma sum_keys {n : ℕ} (keys : Fin n → Label) (half : HalfList (List.ofFn keys)) (g : Label → ℝ) :
    ∑ k ∈ (List.ofFn keys).toFinset, g k = ∑ i, g (keys i) := by
  rw [List.sum_toFinset g half.1, List.map_ofFn, List.sum_ofFn]
  rfl

/-- The formula of `parseval_program`, line 290: `((Re a)² + (Im a)²) c w`. `a` has the axes node, key; `c` the axis
key; `w` the axis node. -/
def parseval_formula {N K : ℕ} (a : BallArr .complex (Fin N × Fin K)) (c : Fin K → RealBall) (w : Fin N → RealBall) :
    _root_.BallExpr (Fin N × Fin K) .real :=
  .mul (.mul (.add (.mul (.re (.leaf a)) (.re (.leaf a))) (.mul (.im (.leaf a)) (.im (.leaf a))))
    (.leaf (k := .real) fun i => c i.2)) (.leaf (k := .real) fun i => w i.1)

/-- `parseval_program`: what the generated kernel computes at each node and key. `keepLow` is the switch of the
kernels. The partial sums of the kernel are sums of these balls (contract of `FusedKernel.run`). -/
noncomputable def parseval_program (M : ArithModel) (keepLow : Bool) {N K : ℕ} (a : BallArr .complex (Fin N × Fin K))
    (c : Fin K → RealBall) (w : Fin N → RealBall) : BallArr .real (Fin N × Fin K) :=
  (parseval_formula a c w).eval M keepLow

/-- `parseval_program` with the multiplicities of `parseval_sums` (line 1084). `keys`: no key twice, never both `j` and
`-j ≠ 0` (`plan_families`). `A p k` is the exact amplitude of the key `k` at the point `p` of the cell, `node ν` the point
of the node `ν`, `W ν` the number that the weight ball encloses. `G p` is the mean over the torus of the square of the real
function with the amplitudes `A p`. Conclusions: (1) the balls enclose `t ν k = |A|² mult W`; (2) with a real amplitude at
the key 0 the sum of all `t` is `Σ_ν W_ν G`; (3) without it, and `W ≥ 0`, the sum is not below `Σ_ν W_ν G`; (4) weights
that bound integrals from above: the sum bounds `∫ G`; (5) signed weights with relative error `E`: the sum is within
`E ∫ G` of `∫ G`. -/
theorem parseval_program.contract (M : ArithModel) (keepLow : Bool) {N nk : ℕ} {P : Type} [MeasurableSpace P]
    (keys : Fin nk → Label) (half : HalfList (List.ofFn keys)) (node : Fin N → P) (A : P → Label → ℂ)
    (a : BallArr .complex (Fin N × Fin nk)) (c : Fin nk → RealBall) (w : Fin N → RealBall) (W : Fin N → ℝ)
    (a_encl : ∀ ν k, EnclosesC (a (ν, k)) (A (node ν) (keys k)))
    (c_encl : ∀ k, Encloses (c k) ((keys k).mult : ℝ)) (w_encl : ∀ ν, Encloses (w ν) (W ν)) :
    let t : Fin N × Fin nk → ℝ := fun i => ‖A (node i.1) (keys i.2)‖ ^ 2 * (keys i.2).mult * W i.1
    let G : P → ℝ := fun p => torus_mean (fun a1 a2 => modeSum (List.ofFn keys) (A p) (a1, a2) ^ 2)
    BallArr.Encloses (parseval_program M keepLow a c w) (fun i => (t i : ℂ)) ∧
    ((∀ p, (0 : Label) ∈ List.ofFn keys → (A p 0).im = 0) → ∑ i, t i = ∑ ν, W ν * G (node ν)) ∧
    ((∀ ν, 0 ≤ W ν) → ∑ ν, W ν * G (node ν) ≤ ∑ i, t i) ∧
    (∀ (μ : MeasureTheory.Measure P) (Adm : (P → ℝ) → Prop), UpperRule W node μ Adm → Adm G →
      ∫ p, G p ∂μ ≤ ∑ i, t i) ∧
    (∀ (μ : MeasureTheory.Measure P) (Adm : (P → ℂ) → Prop) (E : ℝ), SignedRule W node μ Adm E →
      Adm (fun p => (G p : ℂ)) → (∀ p, (0 : Label) ∈ List.ofFn keys → (A p 0).im = 0) →
      |∑ i, t i - ∫ p, G p ∂μ| ≤ E * ∫ p, G p ∂μ) := by
  intro t G
  have G0 : ∀ p, 0 ≤ G p := fun p => by
    unfold G torus_mean
    have pi0 : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    exact mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (intervalIntegral.integral_nonneg pi0 fun _ _ =>
      intervalIntegral.integral_nonneg pi0 fun _ _ => sq_nonneg _)
  have tsum : ∑ i, t i = ∑ ν, W ν * ∑ k, (((keys k).mult : ℝ) * ‖A (node ν) (keys k)‖ ^ 2) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by unfold t; ring
  have real0 : (∀ p, (0 : Label) ∈ List.ofFn keys → (A p 0).im = 0) → ∑ i, t i = ∑ ν, W ν * G (node ν) := by
    intro h
    rw [tsum]
    refine Finset.sum_congr rfl fun ν _ => congrArg _ ?_
    unfold G
    rw [(torus_mean_square _ half (A (node ν))).2 (h _), sum_keys keys half fun k => (k.mult : ℝ) * ‖A (node ν) k‖ ^ 2]
  have lower : (∀ ν, 0 ≤ W ν) → ∑ ν, W ν * G (node ν) ≤ ∑ i, t i := by
    intro h
    rw [tsum]
    refine Finset.sum_le_sum fun ν _ => mul_le_mul_of_nonneg_left ?_ (h ν)
    refine (torus_mean_square _ half (A (node ν))).1.trans_eq ?_
    exact sum_keys keys half fun k => (k.mult : ℝ) * ‖A (node ν) k‖ ^ 2
  refine ⟨?_, real0, lower, ?_, ?_⟩
  · refine _root_.BallExpr.eval_encloses M keepLow _ ⟨⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩, trivial⟩, trivial⟩ ?_
    have ha : BallArr.Encloses (k := .complex) a (fun i => A (node i.1) (keys i.2)) := fun i => a_encl i.1 i.2
    have hre : (_root_.BallExpr.re (.leaf (k := .complex) a)).Denotes fun i => ((A (node i.1) (keys i.2)).re : ℂ) :=
      ⟨_, ha, fun _ => rfl⟩
    have him : (_root_.BallExpr.im (.leaf (k := .complex) a)).Denotes fun i => ((A (node i.1) (keys i.2)).im : ℂ) :=
      ⟨_, ha, fun _ => rfl⟩
    have hc : BallArr.Encloses (k := .real) (fun i : Fin N × Fin nk => c i.2) (fun i => ((keys i.2).mult : ℂ)) :=
      fun i => ⟨by simpa using c_encl i.2, by simp⟩
    have hw : BallArr.Encloses (k := .real) (fun i : Fin N × Fin nk => w i.1) (fun i => (W i.1 : ℂ)) :=
      fun i => ⟨by simpa using w_encl i.1, by simp⟩
    refine ⟨_, _, ⟨_, _, ⟨_, _, ⟨_, _, hre, hre, fun _ => rfl⟩, ⟨_, _, him, him, fun _ => rfl⟩, fun _ => rfl⟩,
      hc, fun _ => rfl⟩, hw, fun i => ?_⟩
    have e : ‖A (node i.1) (keys i.2)‖ ^ 2 = (A (node i.1) (keys i.2)).re * (A (node i.1) (keys i.2)).re
        + (A (node i.1) (keys i.2)).im * (A (node i.1) (keys i.2)).im := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [t]
    rw [e]
    push_cast
    ring
  · intro μ Adm rule adm
    exact ((rule.2 G adm G0).2).trans (lower rule.1)
  · intro μ Adm E rule adm h
    obtain ⟨e, he, rule⟩ := rule
    obtain ⟨int, inte, eq⟩ := rule _ adm
    have intR : MeasureTheory.Integrable G μ := by
      simpa using int.re
    have inteR : MeasureTheory.Integrable (fun p => G p * (1 + e p)) μ := by
      have := inte.re
      simpa using this
    have eqR : ∑ ν, W ν * G (node ν) = ∫ p, G p * (1 + e p) ∂μ := by
      have h1 : (∫ p, (G p : ℂ) * (1 + (e p : ℂ)) ∂μ) = ((∫ p, G p * (1 + e p) ∂μ : ℝ) : ℂ) := by
        rw [← integral_complex_ofReal]
        exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p => by push_cast; ring)
      rw [h1] at eq
      exact_mod_cast eq
    have diff : ∫ p, G p * (1 + e p) ∂μ - ∫ p, G p ∂μ = ∫ p, (G p * (1 + e p) - G p) ∂μ :=
      (MeasureTheory.integral_sub inteR intR).symm
    rw [real0 h, eqR, diff, ← Real.norm_eq_abs, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.norm_integral_le_of_norm_le (intR.const_mul E) (Filter.Eventually.of_forall fun p => ?_)
    have e1 : G p * (1 + e p) - G p = G p * e p := by ring
    rw [e1, Real.norm_eq_abs, abs_mul, abs_of_nonneg (G0 p), mul_comm E]
    exact mul_le_mul_of_nonneg_left (he p) (G0 p)

/-- The formula of the kernel of `cell_centre`: `|F|² = F₀² + q̂ F₁² + q̂ F₂²` (`weighted_square`), times the weight. -/
def centre_formula {ι : Type} (F : Fin 3 → BallArr .real ι) (q wt : BallArr .real ι) : _root_.BallExpr ι .real :=
  .mul (.add (.add (.mul (.leaf (k := .real) (F 0)) (.leaf (k := .real) (F 0)))
      (.mul (.leaf (k := .real) q) (.mul (.leaf (k := .real) (F 1)) (.leaf (k := .real) (F 1)))))
    (.mul (.leaf (k := .real) q) (.mul (.leaf (k := .real) (F 2)) (.leaf (k := .real) (F 2)))))
    (.leaf (k := .real) wt)

/-- `cell_centre`, the step of lines 1064-1068: what the kernel of one order computes at each node and sample. `F`
the balls of the three components at the samples (a component that is formally 0 is the exact ball 0; the program leaves
its term out), `q` of `q̂`, `wt` of the weight. The partial sums of the kernel are sums of these balls, and `add_sums`
divides their sum by the number of samples (line 1068). -/
noncomputable def cell_centre (M : ArithModel) (keepLow : Bool) {ι : Type} (F : Fin 3 → BallArr .real ι)
    (q wt : BallArr .real ι) : BallArr .real ι :=
  (centre_formula F q wt).eval M keepLow

/-- `cell_centre`. The nodes come in `Bk` blocks, block `b` with `size b` nodes; together they give each node of the
slab once. `node` is the point of a node; `W` the number that its weight ball encloses; `q p` is `q̂` at `p`. The
component `c` at the point `p` is the real function with the amplitudes `Af c p` on the half list `K`, and the balls of
the components enclose it at the samples `a_s = (2π s1/N1, 2π s2/N2)`. `resolved`: `2 |k_i| < N_i` (`plan_centre`,
item 5). `G p` is the mean over the torus of `|F|²`. Conclusions: (1) the balls enclose `t = |F(ν, a_s)|² W_ν`; (2) the
mean over the samples at a node is `G`; (3) with weights that bound integrals from above, the sum over the blocks, nodes
and samples, divided by the number of samples, bounds `∫ G`. -/
theorem cell_centre.contract (M : ArithModel) (keepLow : Bool) {Bk N1 N2 : ℕ} {size : Fin Bk → ℕ} {P : Type}
    [MeasurableSpace P] (N1pos : 0 < N1) (N2pos : 0 < N2) (K : List Label) (nodup : K.Nodup)
    (resolved : ∀ k ∈ K, 2 * |k.1| < N1 ∧ 2 * |k.2| < N2) (node : (Σ b : Fin Bk, Fin (size b)) → P)
    (Af : Fin 3 → P → Label → ℂ) (q : P → ℝ)
    (F : Fin 3 → BallArr .real ((Σ b : Fin Bk, Fin (size b)) × (Fin N1 × Fin N2)))
    (qb wt : BallArr .real ((Σ b : Fin Bk, Fin (size b)) × (Fin N1 × Fin N2)))
    (W : (Σ b : Fin Bk, Fin (size b)) → ℝ)
    (F_encl : ∀ c ν s, Encloses (F c (ν, s))
      (modeSum K (Af c (node ν)) (2 * Real.pi * (s.1 : ℕ) / N1, 2 * Real.pi * (s.2 : ℕ) / N2)))
    (q_encl : ∀ ν s, Encloses (qb (ν, s)) (q (node ν))) (w_encl : ∀ ν s, Encloses (wt (ν, s)) (W ν)) :
    let sq : P → ℝ → ℝ → ℝ := fun p a1 a2 => modeSum K (Af 0 p) (a1, a2) ^ 2 +
      q p * modeSum K (Af 1 p) (a1, a2) ^ 2 + q p * modeSum K (Af 2 p) (a1, a2) ^ 2
    let t : (Σ b : Fin Bk, Fin (size b)) × (Fin N1 × Fin N2) → ℝ := fun i =>
      sq (node i.1) (2 * Real.pi * (i.2.1 : ℕ) / N1) (2 * Real.pi * (i.2.2 : ℕ) / N2) * W i.1
    let G : P → ℝ := fun p => torus_mean (sq p)
    BallArr.Encloses (cell_centre M keepLow F qb wt) (fun i => (t i : ℂ)) ∧
    (∀ p, (∑ s : Fin N1 × Fin N2, sq p (2 * Real.pi * (s.1 : ℕ) / N1) (2 * Real.pi * (s.2 : ℕ) / N2))
      / ((N1 * N2 : ℕ) : ℝ) = G p) ∧
    (∀ (μ : MeasureTheory.Measure P) (Adm : (P → ℝ) → Prop), UpperRule W node μ Adm → Adm G → (∀ p, 0 ≤ q p) →
      ∫ p, G p ∂μ ≤ (∑ b : Fin Bk, ∑ ν : Fin (size b), ∑ s, t (⟨b, ν⟩, s)) / ((N1 * N2 : ℕ) : ℝ)) := by
  intro sq t G
  have exact : ∀ p, SampleExact N1 N2 (sq p) := fun p =>
    ((sampleExact_square N1pos N2pos K nodup resolved (Af 0 p)).add
      ((sampleExact_square N1pos N2pos K nodup resolved (Af 1 p)).const_mul (q p))).add
      ((sampleExact_square N1pos N2pos K nodup resolved (Af 2 p)).const_mul (q p))
  refine ⟨?_, fun p => (exact p).2, fun μ Adm rule adm q0 => ?_⟩
  · have hF : ∀ c : Fin 3, BallArr.Encloses (k := .real) (F c) (fun i =>
        (modeSum K (Af c (node i.1)) (2 * Real.pi * (i.2.1 : ℕ) / N1, 2 * Real.pi * (i.2.2 : ℕ) / N2) : ℂ)) :=
      fun c i => ⟨by simpa using F_encl c i.1 i.2, by simp⟩
    have hq : BallArr.Encloses (k := .real) qb (fun i => (q (node i.1) : ℂ)) :=
      fun i => ⟨by simpa using q_encl i.1 i.2, by simp⟩
    have hw : BallArr.Encloses (k := .real) wt (fun i => (W i.1 : ℂ)) :=
      fun i => ⟨by simpa using w_encl i.1 i.2, by simp⟩
    refine _root_.BallExpr.eval_encloses M keepLow _
      ⟨⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial, trivial⟩⟩, ⟨trivial, trivial, trivial⟩⟩, trivial⟩ ?_
    refine ⟨_, _, ⟨_, _, ⟨_, _, ⟨_, _, hF 0, hF 0, fun _ => rfl⟩,
      ⟨_, _, hq, ⟨_, _, hF 1, hF 1, fun _ => rfl⟩, fun _ => rfl⟩, fun _ => rfl⟩,
      ⟨_, _, hq, ⟨_, _, hF 2, hF 2, fun _ => rfl⟩, fun _ => rfl⟩, fun _ => rfl⟩, hw, fun i => ?_⟩
    simp only [t, sq]
    push_cast
    ring
  · have G0 : ∀ p, 0 ≤ G p := fun p => by
      unfold G torus_mean
      have pi0 : (0 : ℝ) ≤ 2 * Real.pi := by positivity
      refine mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (intervalIntegral.integral_nonneg pi0 fun a1 _ =>
        intervalIntegral.integral_nonneg pi0 fun a2 _ => ?_)
      exact add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg (q0 p) (sq_nonneg _)))
        (mul_nonneg (q0 p) (sq_nonneg _))
    refine ((rule.2 G adm G0).2).trans_eq ?_
    rw [← Fintype.sum_sigma (fun ν : Σ b : Fin Bk, Fin (size b) => ∑ s, t (ν, s)), Finset.sum_div]
    refine Finset.sum_congr rfl fun ν _ => ?_
    unfold G
    rw [← (exact (node ν)).2]
    simp only [t]
    rw [← Finset.sum_mul, mul_div_assoc', mul_comm]

/-! ## `add_pairing` (lines 540-557) -/

/-- The library assumption on `torch.linalg.vector_norm` of a row of float64 (L5 of `Audit/Common/Assumptions.md`):
the result is `+∞`, not a number, or `≥ 0`; if it is finite, the numbers of the row are finite, and for a row of fewer
than `2·10⁸` entries it is the Euclidean length up to the relative error `4·10⁻⁷`, and up to `10⁻¹⁵⁷` for squares that
are too small. -/
def vector_norm {n : ℕ} (x : Fin n → Float64Val) : Prog Float64Val :=
  Prog.any fun r => NonNegOrInf r ∧ (r.IsFin → (∀ k, (x k).IsFin) ∧ (n < 2 * 10 ^ 8 →
    (1 - 4 / 10 ^ 7) * l2 (fun k => (x k).val) - 1 / 10 ^ 157 ≤ r.val ∧
    r.val ≤ (1 + 4 / 10 ^ 7) * l2 (fun k => (x k).val) + 1 / 10 ^ 157))

lemma vector_norm.exists_result {n : ℕ} (x : Fin n → Float64Val) : ∃ r, r ∈ vector_norm x :=
  ⟨.posInf, ⟨by simp, fun h => h.elim⟩, fun h => h.elim⟩

/-- The radius of one call for one entry, lines 548-549 and 553, each operation rounded: `ea`, `ec` the error lengths,
`la`, `lc` the computed lengths of the two rows, `n` their number of entries. -/
noncomputable def pairing_rad (M : ArithModel) (n : ℕ) (ea ec la lc : Float64Val) : Float64Val :=
  M.add_rn (M.mul_rn (M.add_rn (M.mul_rn ea (M.add_rn lc ec))
      (M.mul_rn la (M.add_rn ec (M.mul_rn (M.mul_rn (M.mul_rn (lit M (101 / 100)) (lit M n))
        (lit M ((2 : ℝ) ^ (-53 : ℤ)))) lc))))
    (M.add_rn float64One (lit M (1 / 10 ^ 6)))) (lit M (1 / 10 ^ 290))

/-- Lines 556-557 for one entry: the new middle and the new radius. -/
noncomputable def pairing_step (M : ArithModel) (n : ℕ) (mid ea ec la lc : Float64Val)
    (acc : Float64Val × Float64Val) : Float64Val × Float64Val :=
  (M.add_rn acc.1 mid,
    M.mul_rn (M.add_rn (M.add_rn acc.2 (pairing_rad M n ea ec la lc))
      (M.mul_rn (lit M ((2 : ℝ) ^ (-52 : ℤ))) (M.add_rn acc.1 mid).abs)) float64OneAddPow2Neg50)

/-- `add_pairing`. `a`, `c`: the rows, `err_a`, `err_c` their error lengths. `rows` names the rows of the table that
change, `acc` is the table `(middle, radius)` before the call (zeros for a new key). `M0`, `lastError`: the matrix
product `@` of `arith/fma_products.py`. -/
noncomputable irreducible_def add_pairing (M M0 : ArithModel) (lastError : List Bool → Prog ℤ) {R J n Nout : ℕ}
    (a : Fin R → Fin n → Float64Val) (err_a : Fin R → Float64Val) (c : Fin J → Fin n → Float64Val)
    (err_c : Fin J → Float64Val) (rows : Fin R → Fin Nout)
    (acc : Fin Nout → Fin J → Float64Val × Float64Val) :
    Prog (Fin Nout → Fin J → Float64Val × Float64Val) := do
  Prog.require (n < 2 * 10 ^ 8)
  let mid ← arith.fma_products.product M0 lastError (k := .real) (fun i l => (a i l : Float64Val))
    (fun l j => (c j l : Float64Val))
  let len_a ← Prog.each fun i => vector_norm (a i)
  let len_c ← Prog.each fun j => vector_norm (c j)
  pure (Function.extend rows (fun i j => pairing_step M n (mid i j) (err_a i) (err_c j) (len_a i) (len_c j)
    (acc (rows i) j)) acc)

theorem add_pairing.exists_result (M M0 : ArithModel) {lastError : List Bool → Prog ℤ}
    (one : (0 : ℤ) ∈ lastError [true]) (two : (0 : ℤ) ∈ lastError [true, true]) {R J n Nout : ℕ}
    (a : Fin R → Fin n → Float64Val) (err_a : Fin R → Float64Val) (c : Fin J → Fin n → Float64Val)
    (err_c : Fin J → Float64Val) (rows : Fin R → Fin Nout) (acc : Fin Nout → Fin J → Float64Val × Float64Val)
    (short : n < 2 * 10 ^ 8)
    (room : arith.fma_products.ceil_div R 64 * arith.fma_products.ceil_div J 64 < 2 ^ 31) :
    ∃ r, r ∈ add_pairing M M0 lastError a err_a c err_c rows acc := by
  rw [add_pairing_def]
  refine Prog.exists_bind (Prog.exists_require short) fun _ _ => ?_
  refine Prog.exists_bind (arith.fma_products.exists_product M0 one two (k := .real) _ _ room) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun i => vector_norm.exists_result _) fun _ _ => ?_
  exact Prog.exists_bind (Prog.exists_each fun j => vector_norm.exists_result _) fun _ _ => Prog.exists_pure _

/-- `10⁻²⁹⁰`, kept as one number: powers above 256 are not computed by `norm_num`. -/
private lemma eta_ten : etaMin ≤ 1 / 10 ^ 290 * (1 / 10 ^ 30) := by
  have h : (10 : ℝ) ^ 320 ≤ 2 ^ 1074 := by
    calc (10 : ℝ) ^ 320 ≤ 10 ^ (3 * 107) := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ = (10 ^ 3) ^ 107 := pow_mul _ _ _
      _ ≤ (2 ^ 10) ^ 107 := pow_le_pow_left₀ (by positivity) (by norm_num) _
      _ = 2 ^ (10 * 107) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ 1074 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have e : (1 : ℝ) / 10 ^ 290 * (1 / 10 ^ 30) = 1 / 10 ^ 320 := by
    rw [one_div_mul_one_div, ← pow_add]
  have e2 : etaMin = 1 / (2 : ℝ) ^ 1074 := by
    unfold etaMin
    rw [zpow_neg, one_div]
    rfl
  rw [e, e2]
  exact one_div_le_one_div_of_le (by positivity) h

private lemma eta200 : etaMin ≤ 1 / 10 ^ 200 :=
  eta_ten.trans (by
    rw [one_div_mul_one_div, ← pow_add]
    exact one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num))

private lemma ten290 : (1 : ℝ) / 10 ^ 290 ≤ 1 := by
  rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)

private lemma nni_lit (M : ArithModel) {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 2 ^ (600 : ℤ)) : NonNegOrInf (lit M x) := by
  obtain ⟨f, v⟩ := lit_val M (x := x) (le_omegaMax_of_le (by rwa [abs_of_nonneg x0]))
  exact nonNegOrInf_of_fin f (v ▸ rn_nonneg M x0)

private lemma small_le (x : ℝ) (h : x ≤ 2) : x ≤ 2 ^ (600 : ℤ) :=
  h.trans (le_trans (by norm_num : (2 : ℝ) ≤ 2 ^ (1 : ℤ)) (pow2_le (by norm_num)))

private lemma nni_rad (M : ArithModel) {n : ℕ} (hn : n < 2 * 10 ^ 8) {ea ec la lc : Float64Val}
    (h1 : NonNegOrInf ea) (h2 : NonNegOrInf ec) (h3 : NonNegOrInf la) (h4 : NonNegOrInf lc) :
    NonNegOrInf (pairing_rad M n ea ec la lc) := by
  have l101 : NonNegOrInf (lit M (101 / 100)) := nni_lit M (by norm_num) (small_le _ (by norm_num))
  have ln : NonNegOrInf (lit M n) := by
    obtain ⟨f, v⟩ := lit_exact M (x := (n : ℝ)) (isFloat64_natCast (by omega))
    exact nonNegOrInf_of_fin f (by rw [v]; exact Nat.cast_nonneg _)
  have l53 : NonNegOrInf (lit M ((2 : ℝ) ^ (-53 : ℤ))) :=
    nni_lit M (by positivity) (pow2_le (by norm_num))
  have l6 : NonNegOrInf (lit M (1 / 10 ^ 6)) := nni_lit M (by norm_num) (small_le _ (by norm_num))
  have l290 : NonNegOrInf (lit M (1 / 10 ^ 290)) := nni_lit M (by positivity) (small_le _ (le_trans ten290 (by norm_num)))
  unfold pairing_rad
  refine nonNegOrInf_add_rn M (nonNegOrInf_mul_rn M (nonNegOrInf_add_rn M
    (nonNegOrInf_mul_rn M h1 (nonNegOrInf_add_rn M h4 h2)) (nonNegOrInf_mul_rn M h3 (nonNegOrInf_add_rn M h2
      (nonNegOrInf_mul_rn M (nonNegOrInf_mul_rn M (nonNegOrInf_mul_rn M l101 ln) l53) h4))))
    (nonNegOrInf_add_rn M nonNegOrInf_one l6)) l290

private lemma val0 {x : Float64Val} (h : NonNegOrInf x) (f : x.IsFin) : 0 ≤ x.val := h.2 f

private lemma mul_lo (M : ArithModel) {a b : Float64Val} (ha : NonNegOrInf a) (hb : NonNegOrInf b)
    (f : (M.mul_rn a b).IsFin) : (1 - u) * (a.val * b.val) - etaMin / 2 ≤ (M.mul_rn a b).val := by
  have h := mul_rn_isFin_args M f
  rw [mul_rn_val M f]
  exact rn_ge M _ (mul_nonneg (val0 ha h.1) (val0 hb h.2))

private lemma add_lo (M : ArithModel) {a b : Float64Val} (ha : NonNegOrInf a) (hb : NonNegOrInf b)
    (f : (M.add_rn a b).IsFin) : (1 - u) * (a.val + b.val) ≤ (M.add_rn a b).val := by
  have h := add_rn_isFin_args M f
  rw [add_rn_val M f]
  exact rn_add_ge M (isFloat64Unbounded_val h.1) (isFloat64Unbounded_val h.2)
    (add_nonneg (val0 ha h.1) (val0 hb h.2))

/-- The chain of roundings of the radius, as inequalities between real numbers. -/
private lemma rad_real {A C e f ν η d pa k s2 s3 pc s4 F t r v290 : ℝ} (A0 : 0 ≤ A) (C0 : 0 ≤ C) (e00 : 0 ≤ e)
    (f00 : 0 ≤ f) (ν0 : 0 ≤ ν) (η0 : 0 ≤ η) (d0 : 0 ≤ d) (ηd : η ≤ d * (1 / 10 ^ 30)) {s1 : ℝ}
    (F0 : 0 ≤ F) (kv : (1 - u) ^ 3 * (101 / 100 * ν) ≤ k) (h_s1 : (1 - u) * (C + f) ≤ s1)
    (h_pa : (1 - u) * (e * s1) - η / 2 ≤ pa) (h_s2 : (1 - u) * (k * C) - η / 2 ≤ s2)
    (h_s3 : (1 - u) * (f + s2) ≤ s3) (h_pc : (1 - u) * (A * s3) - η / 2 ≤ pc) (h_s4 : (1 - u) * (pa + pc) ≤ s4)
    (h_F : (1 - u) ^ 2 * (1 + 1 / 10 ^ 6) ≤ F) (F2 : F ≤ 11 / 10) (h_t : (1 - u) * (s4 * F) - η / 2 ≤ t)
    (h_v : (1 - 2 * u) * d ≤ v290) (h_r : (1 - u) * (t + v290) ≤ r) :
    (1 + 9 / 10 ^ 7) * (e * (C + f) + A * (f + 101 / 100 * ν * C)) + d / 2 - A * η ≤ r := by
  have u0 := u_nonneg
  have w0 : 0 ≤ 1 - u := one_sub_u_nonneg
  set y := f + 101 / 100 * ν * C with hy
  have y0 : 0 ≤ y := by positivity
  have p1 : (1 - u) ^ 2 * (e * (C + f)) - η / 2 ≤ pa := by
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_s1 e00) w0
    have e1 : (1 - u) ^ 2 * (e * (C + f)) = (1 - u) * (e * ((1 - u) * (C + f))) := by ring
    linarith
  have q2 : (1 - u) ^ 4 * (101 / 100 * ν * C) - η / 2 ≤ s2 := by
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right kv C0) w0
    have e1 : (1 - u) ^ 4 * (101 / 100 * ν * C) = (1 - u) * ((1 - u) ^ 3 * (101 / 100 * ν) * C) := by ring
    linarith
  have q3 : (1 - u) ^ 5 * y - η / 2 ≤ s3 := by
    have h := mul_le_mul_of_nonneg_left (add_le_add_right q2 f) w0
    have m1 : (1 - u) ^ 4 ≤ 1 := pow_le_one₀ w0 (by linarith)
    have m2 := mul_le_mul_of_nonneg_right m1 f00
    have h2 : (1 - u) ^ 4 * y ≤ f + (1 - u) ^ 4 * (101 / 100 * ν * C) := by rw [hy]; linarith
    have h3 := mul_le_mul_of_nonneg_left h2 w0
    have e1 : (1 - u) ^ 5 * y = (1 - u) * ((1 - u) ^ 4 * y) := by ring
    have h4 : (1 - u) * (η / 2) ≤ η / 2 := by
      have := mul_le_mul_of_nonneg_right (show 1 - u ≤ 1 by linarith) (show 0 ≤ η / 2 by linarith)
      linarith
    linarith
  have p3 : (1 - u) ^ 6 * (A * y) - A * η / 2 - η / 2 ≤ pc := by
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left q3 A0) w0
    have e1 : (1 - u) * (A * ((1 - u) ^ 5 * y - η / 2))
        = (1 - u) ^ 6 * (A * y) - (1 - u) * (A * η / 2) := by ring
    have h4 : (1 - u) * (A * η / 2) ≤ A * η / 2 := by
      have := mul_le_mul_of_nonneg_right (show 1 - u ≤ 1 by linarith)
        (show 0 ≤ A * η / 2 by positivity)
      linarith
    linarith
  set R := e * (C + f) + A * y with hR
  have R0 : 0 ≤ R := by positivity
  have m26 : (1 - u) ^ 6 ≤ (1 - u) ^ 2 := pow_le_pow_of_le_one w0 (by linarith) (by norm_num)
  have p4 : (1 - u) ^ 7 * R - A * η / 2 - η ≤ s4 := by
    have h1' : (1 - u) ^ 6 * R - A * η / 2 - η ≤ pa + pc := by
      have := mul_le_mul_of_nonneg_right m26 (show 0 ≤ e * (C + f) by positivity)
      have e1 : (1 - u) ^ 6 * R = (1 - u) ^ 6 * (e * (C + f)) + (1 - u) ^ 6 * (A * y) := by rw [hR]; ring
      linarith
    have h := mul_le_mul_of_nonneg_left h1' w0
    have e1 : (1 - u) * ((1 - u) ^ 6 * R - A * η / 2 - η)
        = (1 - u) ^ 7 * R - (1 - u) * (A * η / 2 + η) := by ring
    have h4 : (1 - u) * (A * η / 2 + η) ≤ A * η / 2 + η := by
      have := mul_le_mul_of_nonneg_right (show 1 - u ≤ 1 by linarith)
        (show 0 ≤ A * η / 2 + η by positivity)
      linarith
    linarith
  have p5 : (1 - u) ^ 10 * (1 + 1 / 10 ^ 6) * R - 6 / 10 * (A * η) - 2 * η ≤ t := by
    have h1' := mul_le_mul_of_nonneg_right p4 F0
    have h2' := mul_le_mul_of_nonneg_left h_F (show 0 ≤ (1 - u) ^ 7 * R from mul_nonneg (pow_nonneg w0 _) R0)
    have h3' := mul_le_mul_of_nonneg_left F2 (show 0 ≤ A * η / 2 + η by positivity)
    have h4' : (1 - u) ^ 9 * (1 + 1 / 10 ^ 6) * R - (A * η / 2 + η) * (11 / 10) ≤ s4 * F := by
      have e1 : (1 - u) ^ 7 * R * ((1 - u) ^ 2 * (1 + 1 / 10 ^ 6)) = (1 - u) ^ 9 * (1 + 1 / 10 ^ 6) * R := by ring
      have e2 : ((1 - u) ^ 7 * R - A * η / 2 - η) * F
          = (1 - u) ^ 7 * R * F - (A * η / 2 + η) * F := by ring
      linarith
    have h := mul_le_mul_of_nonneg_left h4' w0
    have e1 : (1 - u) * ((1 - u) ^ 9 * (1 + 1 / 10 ^ 6) * R - (A * η / 2 + η) * (11 / 10))
        = (1 - u) ^ 10 * (1 + 1 / 10 ^ 6) * R - (1 - u) * ((A * η / 2 + η) * (11 / 10)) := by ring
    have h4 : (1 - u) * ((A * η / 2 + η) * (11 / 10)) ≤ (A * η / 2 + η) * (11 / 10) := by
      have := mul_le_mul_of_nonneg_right (show 1 - u ≤ 1 by linarith)
        (show 0 ≤ (A * η / 2 + η) * (11 / 10) by positivity)
      linarith
    have Aη : 0 ≤ A * η := by positivity
    linarith
  have big : 1 + 9 / 10 ^ 7 ≤ (1 - u) ^ 11 * (1 + 1 / 10 ^ 6) := by
    have b := bernoulli_one_sub_u 11
    have h := mul_le_mul_of_nonneg_right b (show (0 : ℝ) ≤ 1 + 1 / 10 ^ 6 by norm_num)
    refine le_trans ?_ h
    unfold u; norm_num
  have h := mul_le_mul_of_nonneg_left (add_le_add p5 h_v) w0
  have e1 : (1 - u) * ((1 - u) ^ 10 * (1 + 1 / 10 ^ 6) * R - 6 / 10 * (A * η) - 2 * η + (1 - 2 * u) * d)
      = (1 - u) ^ 11 * (1 + 1 / 10 ^ 6) * R - (1 - u) * (6 / 10 * (A * η) + 2 * η)
        + (1 - u) * (1 - 2 * u) * d := by ring
  have h4 : (1 - u) * (6 / 10 * (A * η) + 2 * η) ≤ 6 / 10 * (A * η) + 2 * η := by
    have := mul_le_mul_of_nonneg_right (show 1 - u ≤ 1 by linarith)
      (show 0 ≤ 6 / 10 * (A * η) + 2 * η by positivity)
    linarith
  have h5 := mul_le_mul_of_nonneg_right big R0
  have h6 : d / 2 + 2 * η ≤ (1 - u) * (1 - 2 * u) * d := by
    have s : (9 : ℝ) / 10 ≤ (1 - u) * (1 - 2 * u) := by unfold u; norm_num
    have := mul_le_mul_of_nonneg_right s d0
    have c : d * (1 / 10 ^ 30) ≤ d * (1 / 10) := mul_le_mul_of_nonneg_left (by norm_num) d0
    linarith
  have Aη : 0 ≤ A * η := by positivity
  linarith

/-- What the rounded radius is at least: with `R = e (C + f) + A (f + 1.01 n u C)`, `rad ≥ (1 + 9·10⁻⁷) R + 5·10⁻²⁹¹`
up to the loss `A η` of the one small product that is multiplied again. -/
private lemma rad_lo (M : ArithModel) {n : ℕ} (hn : n < 2 * 10 ^ 8) {ea ec la lc : Float64Val}
    (h1 : NonNegOrInf ea) (h2 : NonNegOrInf ec) (h3 : NonNegOrInf la) (h4 : NonNegOrInf lc)
    (fin : (pairing_rad M n ea ec la lc).IsFin) :
    ea.IsFin ∧ ec.IsFin ∧ la.IsFin ∧ lc.IsFin ∧
    (1 + 9 / 10 ^ 7) * (ea.val * (lc.val + ec.val) + la.val * (ec.val + 101 / 100 * (n * u) * lc.val))
      + 1 / 10 ^ 290 / 2 - la.val * etaMin ≤ (pairing_rad M n ea ec la lc).val := by
  have u0 := u_nonneg
  have e0 := etaMin_pos
  have w0 : 0 ≤ 1 - u := one_sub_u_nonneg
  have l101 : NonNegOrInf (lit M (101 / 100)) := nni_lit M (by norm_num) (small_le _ (by norm_num))
  obtain ⟨lnf, lnv⟩ := lit_exact M (x := (n : ℝ)) (isFloat64_natCast (by omega))
  have ln : NonNegOrInf (lit M n) := nonNegOrInf_of_fin lnf (by rw [lnv]; exact Nat.cast_nonneg _)
  have l53 : NonNegOrInf (lit M ((2 : ℝ) ^ (-53 : ℤ))) := nni_lit M (by positivity) (pow2_le (by norm_num))
  obtain ⟨l53f, l53v⟩ := lit_exact M (x := (2 : ℝ) ^ (-53 : ℤ)) (isFloat64_zpow (by norm_num) (by norm_num))
  have l6 : NonNegOrInf (lit M (1 / 10 ^ 6)) := nni_lit M (by norm_num) (small_le _ (by norm_num))
  have l290 : NonNegOrInf (lit M (1 / 10 ^ 290)) :=
    nni_lit M (by positivity) (small_le _ (le_trans ten290 (by norm_num)))
  unfold pairing_rad at fin ⊢
  set s1 := M.add_rn lc ec with hs1
  set pa := M.mul_rn ea s1 with hpa
  set k1 := M.mul_rn (lit M (101 / 100)) (lit M n) with hk1
  set k := M.mul_rn k1 (lit M ((2 : ℝ) ^ (-53 : ℤ))) with hk
  set s2 := M.mul_rn k lc with hs2
  set s3 := M.add_rn ec s2 with hs3
  set pc := M.mul_rn la s3 with hpc
  set s4 := M.add_rn pa pc with hs4
  set F := M.add_rn float64One (lit M (1 / 10 ^ 6)) with hF
  set t := M.mul_rn s4 F with ht
  have n1 : NonNegOrInf s1 := nonNegOrInf_add_rn M h4 h2
  have npa : NonNegOrInf pa := nonNegOrInf_mul_rn M h1 n1
  have nk1 : NonNegOrInf k1 := nonNegOrInf_mul_rn M l101 ln
  have nk : NonNegOrInf k := nonNegOrInf_mul_rn M nk1 l53
  have n2 : NonNegOrInf s2 := nonNegOrInf_mul_rn M nk h4
  have n3 : NonNegOrInf s3 := nonNegOrInf_add_rn M h2 n2
  have npc : NonNegOrInf pc := nonNegOrInf_mul_rn M h3 n3
  have n4 : NonNegOrInf s4 := nonNegOrInf_add_rn M npa npc
  have nF : NonNegOrInf F := nonNegOrInf_add_rn M nonNegOrInf_one l6
  have nt : NonNegOrInf t := nonNegOrInf_mul_rn M n4 nF
  have r1 := add_rn_isFin_args M fin
  have r2 := mul_rn_isFin_args M r1.1
  have r3 := add_rn_isFin_args M r2.1
  have r4 := mul_rn_isFin_args M r3.1
  have r5 := mul_rn_isFin_args M r3.2
  have r6 := add_rn_isFin_args M r4.2
  have r7 := add_rn_isFin_args M r5.2
  have r8 := mul_rn_isFin_args M r7.2
  have r9 := mul_rn_isFin_args M r8.1
  have r10 := mul_rn_isFin_args M r9.1
  have eaf : ea.IsFin := r4.1
  have ecf : ec.IsFin := r6.2
  have laf : la.IsFin := r5.1
  have lcf : lc.IsFin := r6.1
  refine ⟨eaf, ecf, laf, lcf, ?_⟩
  have e00 := val0 h1 eaf
  have f00 := val0 h2 ecf
  have A0 := val0 h3 laf
  have C0 := val0 h4 lcf
  have nR : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  -- the factor `1.01 n u`
  have kv : (1 - u) ^ 3 * (101 / 100 * (n * u)) ≤ k.val := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · rw [h0]; simpa using val0 nk r8.1
    have n1R : (1 : ℝ) ≤ n := by exact_mod_cast hpos
    have v101 : (1 - u) * (101 / 100) ≤ (lit M (101 / 100)).val := by
      obtain ⟨_, v⟩ := lit_val M (x := 101 / 100) (le_omegaMax_of_le (by
        rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 101 / 100)]; exact small_le _ (by norm_num)))
      rw [v]
      exact rn_down M ((pow2_le (show (-60 : ℤ) ≤ 0 by norm_num)).trans (by norm_num))
    have half : (1 : ℝ) / 2 ≤ 1 - u := by unfold u; norm_num
    have v101' : (1 : ℝ) / 2 ≤ (lit M (101 / 100)).val := by linarith
    have v1 : (1 - u) * ((lit M (101 / 100)).val * n) ≤ k1.val := by
      rw [hk1, mul_rn_val M r9.1, lnv]
      refine rn_down M ((pow2_le (show (-60 : ℤ) ≤ -1 by norm_num)).trans ?_)
      have := mul_le_mul v101' n1R zero_le_one (by linarith)
      norm_num at this ⊢; linarith
    have k1half : (1 : ℝ) / 4 ≤ k1.val := by
      have h := mul_le_mul v101' n1R zero_le_one (by linarith)
      have := mul_le_mul half h (by norm_num) w0
      linarith
    have v2 : (1 - u) * (k1.val * u) ≤ k.val := by
      have eu : (2 : ℝ) ^ (-53 : ℤ) = u := rfl
      rw [hk, mul_rn_val M r8.1, l53v, eu]
      refine rn_down M ?_
      have : (1 : ℝ) / 4 * u ≤ k1.val * u := mul_le_mul_of_nonneg_right k1half u0
      refine le_trans ?_ this
      have e55 : (1 : ℝ) / 4 * u = 2 ^ (-55 : ℤ) := by unfold u; norm_num
      rw [e55]; exact pow2_le (by norm_num)
    have a1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right v101 nR) w0
    have a2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (a1.trans v1) u0) w0
    refine le_trans (le_of_eq ?_) (a2.trans v2)
    ring
  have h_s1 : (1 - u) * (lc.val + ec.val) ≤ s1.val := add_lo M h4 h2 r4.2
  have h_pa : (1 - u) * (ea.val * s1.val) - etaMin / 2 ≤ pa.val := mul_lo M h1 n1 r3.1
  have h_s2 : (1 - u) * (k.val * lc.val) - etaMin / 2 ≤ s2.val := mul_lo M nk h4 r7.2
  have h_s3 : (1 - u) * (ec.val + s2.val) ≤ s3.val := add_lo M h2 n2 r5.2
  have h_pc : (1 - u) * (la.val * s3.val) - etaMin / 2 ≤ pc.val := mul_lo M h3 n3 r3.2
  have h_s4 : (1 - u) * (pa.val + pc.val) ≤ s4.val := add_lo M npa npc r2.1
  have v6 : (1 - u) * (1 / 10 ^ 6) ≤ (lit M (1 / 10 ^ 6)).val := by
    obtain ⟨_, v⟩ := lit_val M (x := 1 / 10 ^ 6) (le_omegaMax_of_le (by
      rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 6)]; exact small_le _ (by norm_num)))
    rw [v]
    exact rn_down M ((pow2_le (show (-60 : ℤ) ≤ -20 by norm_num)).trans (by norm_num))
  have r11 := add_rn_isFin_args M r2.2
  have h_F : (1 - u) ^ 2 * (1 + 1 / 10 ^ 6) ≤ F.val := by
    have h := add_lo M nonNegOrInf_one l6 r2.2
    have one : float64One.val = 1 := rfl
    rw [one] at h
    refine le_trans ?_ h
    rw [sq, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ w0
    linarith
  have F2 : F.val ≤ 11 / 10 := by
    have : F.val = M.rn (1 + (lit M (1 / 10 ^ 6)).val) := by
      rw [hF, add_rn_val M r2.2]; rfl
    obtain ⟨_, v⟩ := lit_val M (x := 1 / 10 ^ 6) (le_omegaMax_of_le (by
      rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 6)]; exact small_le _ (by norm_num)))
    have l1 := rn_le M (1 / 10 ^ 6) (by norm_num)
    have l0 : (0 : ℝ) ≤ M.rn (1 / 10 ^ 6) := rn_nonneg M (by norm_num)
    have l2' := rn_le M (1 + M.rn (1 / 10 ^ 6)) (by linarith)
    have u1 : u ≤ 1 / 1000 := by unfold u; norm_num
    have η1 : etaMin ≤ 1 / 1000 := by
      unfold etaMin
      exact (pow2_le (show (-1074 : ℤ) ≤ -10 by norm_num)).trans (by norm_num)
    rw [this, v]
    nlinarith
  have F0 : 0 ≤ F.val := le_trans (by positivity) h_F
  have h_t : (1 - u) * (s4.val * F.val) - etaMin / 2 ≤ t.val := mul_lo M n4 nF r1.1
  have h_r : (1 - u) * (t.val + (lit M (1 / 10 ^ 290)).val)
      ≤ (M.add_rn t (lit M (1 / 10 ^ 290))).val := add_lo M nt l290 fin
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = 1 / 10 ^ 290 := ⟨_, rfl⟩
  have d0 : 0 ≤ d := by rw [hd]; positivity
  have ηd : etaMin ≤ d * (1 / 10 ^ 30) := by rw [hd]; exact eta_ten
  have v290 : (1 - 2 * u) * d ≤ (lit M (1 / 10 ^ 290)).val := by
    obtain ⟨_, v⟩ := lit_val M (x := 1 / 10 ^ 290) (le_omegaMax_of_le (by
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 10 ^ 290)]; exact small_le _ (le_trans ten290 (by norm_num))))
    rw [v, ← hd]
    have h := rn_ge M d d0
    have c : (1 : ℝ) / 10 ^ 30 ≤ u := by unfold u; norm_num
    have := mul_le_mul_of_nonneg_left c d0
    linarith
  have key := rad_real (val0 h3 laf) (val0 h4 lcf) (val0 h1 eaf) (val0 h2 ecf) (mul_nonneg nR u0) e0.le d0 ηd F0 kv
    h_s1 h_pa h_s2 h_s3 h_pc h_s4 h_F F2 h_t v290 h_r
  rwa [hd] at key

/-- The true error of one entry, in terms of the computed lengths `A`, `C` and the error lengths `e`, `f`; `δ` is the
loss by small squares. -/
private lemma pairing_err {δ A C e f na nc ν g η2 T : ℝ} (δ0 : 0 ≤ δ) (A0 : 0 ≤ A) (C0 : 0 ≤ C) (e0 : 0 ≤ e)
    (f0 : 0 ≤ f) (nc0 : 0 ≤ nc) (g0 : 0 ≤ g) (ν0 : 0 ≤ ν) (ν1 : ν ≤ 1 / 10 ^ 7)
    (ha : na ≤ (1 + 41 / 10 ^ 8) * A + 101 / 100 * δ) (hc : nc ≤ (1 + 41 / 10 ^ 8) * C + 101 / 100 * δ)
    (hg : g ≤ (1 + 1 / 10 ^ 6) * ν)
    (hT : T ≤ ((1 + 2 / 10 ^ 8) * e + δ) * (nc + ((1 + 2 / 10 ^ 8) * f + δ))
      + na * (((1 + 2 / 10 ^ 8) * f + δ) + g * nc) + η2) :
    T ≤ (1 + 44 / 10 ^ 8) * (e * (C + f) + A * (f + 101 / 100 * ν * C))
      + 101 / 100 * δ * ((A + 2 * e) + (C + 2 * f)) + 4 * δ ^ 2 + η2 := by
  obtain ⟨k1, hk1⟩ : ∃ k : ℝ, k = 1 + 41 / 10 ^ 8 := ⟨_, rfl⟩
  obtain ⟨k2, hk2⟩ : ∃ k : ℝ, k = 1 + 2 / 10 ^ 8 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = (1 + 1 / 10 ^ 6) * ν := ⟨_, rfl⟩
  rw [← hk1] at ha hc
  rw [← hk2] at hT
  rw [← hG] at hg
  have k10 : 0 ≤ k1 := by rw [hk1]; positivity
  have k20 : 0 ≤ k2 := by rw [hk2]; positivity
  have G0 : 0 ≤ G := by rw [hG]; positivity
  have G1 : G ≤ 2 / 10 ^ 7 := by rw [hG]; linarith
  have Na0 : 0 ≤ k1 * A + 101 / 100 * δ := by positivity
  have Nc0 : 0 ≤ k1 * C + 101 / 100 * δ := by positivity
  have s1 : ((k2 * e) + δ) * (nc + (k2 * f + δ)) ≤ (k2 * e + δ) * ((k1 * C + 101 / 100 * δ) + (k2 * f + δ)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have s2 : na * ((k2 * f + δ) + g * nc)
      ≤ (k1 * A + 101 / 100 * δ) * ((k2 * f + δ) + G * (k1 * C + 101 / 100 * δ)) := by
    refine mul_le_mul ha (add_le_add le_rfl (mul_le_mul hg hc nc0 G0)) ?_ Na0
    exact add_nonneg (by positivity) (mul_nonneg g0 nc0)
  have c1 : k1 * k2 ≤ 1 + 44 / 10 ^ 8 := by rw [hk1, hk2]; norm_num
  have c2 : k2 * k2 ≤ 1 + 44 / 10 ^ 8 := by rw [hk2]; norm_num
  have c3 : k1 * k1 * G ≤ (1 + 44 / 10 ^ 8) * (101 / 100 * ν) := by
    have h : k1 * k1 * (1 + 1 / 10 ^ 6) ≤ (1 + 44 / 10 ^ 8) * (101 / 100) := by rw [hk1]; norm_num
    have := mul_le_mul_of_nonneg_right h ν0
    rw [hG]; linarith
  have c4 : k2 * (101 / 100) + k2 ≤ 202 / 100 := by rw [hk2]; norm_num
  have c5 : k1 + 101 / 100 * G * k1 ≤ 101 / 100 := by
    have : 101 / 100 * G * k1 ≤ 101 / 100 * (2 / 10 ^ 7) * k1 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left G1 (by norm_num)) k10
    have h : k1 + 101 / 100 * (2 / 10 ^ 7) * k1 ≤ 101 / 100 := by rw [hk1]; norm_num
    linarith
  have c6 : k2 + 101 / 100 * k2 ≤ 202 / 100 := by rw [hk2]; norm_num
  have c7 : 101 / 100 + 1 + 101 / 100 + 101 / 100 * G * (101 / 100) ≤ 4 := by linarith
  have t1 := mul_le_mul_of_nonneg_right c1 (show 0 ≤ e * C by positivity)
  have t2 := mul_le_mul_of_nonneg_right c2 (show 0 ≤ e * f by positivity)
  have t3 := mul_le_mul_of_nonneg_right c1 (show 0 ≤ A * f by positivity)
  have t4 := mul_le_mul_of_nonneg_right c3 (show 0 ≤ A * C by positivity)
  have t5 := mul_le_mul_of_nonneg_right c4 (show 0 ≤ δ * e by positivity)
  have t6 := mul_le_mul_of_nonneg_right c5 (show 0 ≤ δ * C by positivity)
  have t7 := mul_le_mul_of_nonneg_right c6 (show 0 ≤ δ * f by positivity)
  have t8 := mul_le_mul_of_nonneg_right c5 (show 0 ≤ δ * A by positivity)
  have t9 := mul_le_mul_of_nonneg_right c7 (sq_nonneg δ)
  linear_combination hT + s1 + s2 + t1 + t2 + t3 + t4 + t5 + t6 + t7 + t8 + t9

/-- The radius pays the error: `T` the true error, `ν = n u`. If one of the two rows is tiny, the other one has the
length and the error length `L` at most, and `7 δ L` is not paid here. -/
private lemma pairing_pay {A C e f ν L T η Z : ℝ} (A0 : 0 ≤ A) (C0 : 0 ≤ C) (e0 : 0 ≤ e) (f0 : 0 ≤ f) (ν0 : 0 ≤ ν)
    (ν1 : ν ≤ 1 / 10 ^ 7) (η0 : 0 ≤ η) (η1 : η ≤ 1 / 10 ^ 200) (L1 : 1 ≤ L)
    (ta : e + 101 / 100 * ν * A < 2 / 10 ^ 149 → C ≤ 101 / 100 * L ∧ f ≤ L)
    (tc : f + 101 / 100 * ν * C < 2 / 10 ^ 149 → A ≤ 101 / 100 * L ∧ e ≤ L)
    (hT : T ≤ (1 + 44 / 10 ^ 8) * (e * (C + f) + A * (f + 101 / 100 * ν * C))
      + 101 / 100 * (1 / 10 ^ 157) * ((A + 2 * e) + (C + 2 * f)) + Z) :
    ∃ lc : ℝ, 0 ≤ lc ∧ lc ≤ 7 * L / 10 ^ 157 ∧
      (¬ e + 101 / 100 * ν * A < 2 / 10 ^ 149 → ¬ f + 101 / 100 * ν * C < 2 / 10 ^ 149 → lc = 0) ∧
      T + A * η ≤ (1 + 5 / 10 ^ 7) * (e * (C + f) + A * (f + 101 / 100 * ν * C)) + Z + lc := by
  set x := e + 101 / 100 * ν * A with hx
  set y := f + 101 / 100 * ν * C with hy
  set R := e * (C + f) + A * y with hR
  have x0 : 0 ≤ x := by positivity
  have y0 : 0 ≤ y := by positivity
  have R0 : 0 ≤ R := by positivity
  have L0 : 0 ≤ L := by linarith
  have ν2 : 101 / 100 * ν ≤ 1 := by linarith
  have R1 : (A + e) * y ≤ R := by
    have h : 101 / 100 * ν * C ≤ C := by
      have := mul_le_mul_of_nonneg_right ν2 C0; linarith
    have h2 := mul_le_mul_of_nonneg_left (show y ≤ C + f by rw [hy]; linarith) e0
    rw [hR]; linarith
  have R2 : (C + f) * x ≤ R := by
    have h : 101 / 100 * ν * A ≤ A := by
      have := mul_le_mul_of_nonneg_right ν2 A0; linarith
    have eq : R = C * x + f * (A + e) := by rw [hR, hy, hx]; ring
    have h2 := mul_le_mul_of_nonneg_left (show x ≤ A + e by rw [hx]; linarith) f0
    rw [eq]; linarith
  have big : ∀ s t : ℝ, 0 ≤ s → s * t ≤ R → 2 / 10 ^ 149 ≤ t → s ≤ R * (10 ^ 149 / 2) := by
    intro s t s0 h ht
    have h2 := (mul_le_mul_of_nonneg_left ht s0).trans h
    have e1 : s = s * (2 / 10 ^ 149) * (10 ^ 149 / 2) := by ring
    rw [e1]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have tiny : (10 : ℝ) ^ 149 / 2 * η ≤ 1 / 10 ^ 40 := by
    have := mul_le_mul_of_nonneg_left η1 (show (0 : ℝ) ≤ 10 ^ 149 / 2 by positivity)
    refine this.trans (by norm_num)
  have Lη : η * (101 / 100 * L) ≤ 1 / 10 ^ 40 * (L / 10 ^ 157) := by
    have h := mul_le_mul_of_nonneg_right η1 (show 0 ≤ 101 / 100 * L by positivity)
    have h2 : (1 : ℝ) / 10 ^ 200 * (101 / 100 * L) ≤ 1 / 10 ^ 40 * (L / 10 ^ 157) := by
      have c : (1 : ℝ) / 10 ^ 200 * (101 / 100) ≤ 1 / 10 ^ 40 * (1 / 10 ^ 157) := by norm_num
      have := mul_le_mul_of_nonneg_right c L0
      linear_combination this
    exact h.trans h2
  -- what is left of the terms with `δ`
  have pos : 0 ≤ L / 10 ^ 157 := by positivity
  have Aη0 : 0 ≤ A * η := by positivity
  by_cases hx1 : x < 2 / 10 ^ 149 <;> by_cases hy1 : y < 2 / 10 ^ 149
  · obtain ⟨c1, c2⟩ := ta hx1
    obtain ⟨a1, a2⟩ := tc hy1
    refine ⟨7 * L / 10 ^ 157, by positivity, le_rfl, fun h => absurd hx1 h, ?_⟩
    have Aη : A * η ≤ 1 / 10 ^ 40 * (L / 10 ^ 157) := by
      have := mul_le_mul_of_nonneg_right a1 η0
      linarith
    have d : 101 / 100 * (1 / 10 ^ 157) * ((A + 2 * e) + (C + 2 * f))
        ≤ 101 / 100 * (1 / 10 ^ 157) * (602 / 100 * L) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have d2 : 101 / 100 * (1 / 10 ^ 157 : ℝ) * (602 / 100 * L) = 101 / 100 * (602 / 100) * (L / 10 ^ 157) := by ring
    have e7 : 7 * L / 10 ^ 157 = 7 * (L / 10 ^ 157) := by ring
    rw [e7]; linarith
  · obtain ⟨c1, c2⟩ := ta hx1
    refine ⟨7 * L / 10 ^ 157, by positivity, le_rfl, fun h => absurd hx1 h, ?_⟩
    have s := big (A + e) y (by positivity) R1 (not_lt.1 hy1)
    have Aη : A * η ≤ 1 / 10 ^ 40 * R := by
      have h1 := mul_le_mul_of_nonneg_right (show A ≤ R * (10 ^ 149 / 2) by linarith) η0
      have h2 := mul_le_mul_of_nonneg_left tiny R0
      linear_combination h1 + h2
    have d : 101 / 100 * (1 / 10 ^ 157) * ((A + 2 * e) + (C + 2 * f))
        ≤ 101 / 100 * (1 / 10 ^ 157) * (2 * (R * (10 ^ 149 / 2)) + 301 / 100 * L) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have d2 : 101 / 100 * (1 / 10 ^ 157 : ℝ) * (2 * (R * (10 ^ 149 / 2)) + 301 / 100 * L)
        = 101 / 100 * (1 / 10 ^ 8) * R + 101 / 100 * (301 / 100) * (L / 10 ^ 157) := by ring
    have e7 : 7 * L / 10 ^ 157 = 7 * (L / 10 ^ 157) := by ring
    rw [e7]; linarith
  · obtain ⟨a1, a2⟩ := tc hy1
    refine ⟨7 * L / 10 ^ 157, by positivity, le_rfl, fun _ h => absurd hy1 h, ?_⟩
    have s := big (C + f) x (by positivity) R2 (not_lt.1 hx1)
    have Aη : A * η ≤ 1 / 10 ^ 40 * (L / 10 ^ 157) := by
      have := mul_le_mul_of_nonneg_right a1 η0
      linarith
    have d : 101 / 100 * (1 / 10 ^ 157) * ((A + 2 * e) + (C + 2 * f))
        ≤ 101 / 100 * (1 / 10 ^ 157) * (2 * (R * (10 ^ 149 / 2)) + 301 / 100 * L) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have d2 : 101 / 100 * (1 / 10 ^ 157 : ℝ) * (2 * (R * (10 ^ 149 / 2)) + 301 / 100 * L)
        = 101 / 100 * (1 / 10 ^ 8) * R + 101 / 100 * (301 / 100) * (L / 10 ^ 157) := by ring
    have e7 : 7 * L / 10 ^ 157 = 7 * (L / 10 ^ 157) := by ring
    rw [e7]; linarith
  · refine ⟨0, le_rfl, by positivity, fun _ _ => rfl, ?_⟩
    have s1 := big (A + e) y (by positivity) R1 (not_lt.1 hy1)
    have s2 := big (C + f) x (by positivity) R2 (not_lt.1 hx1)
    have Aη : A * η ≤ 1 / 10 ^ 40 * R := by
      have h1 := mul_le_mul_of_nonneg_right (show A ≤ R * (10 ^ 149 / 2) by linarith) η0
      have h2 := mul_le_mul_of_nonneg_left tiny R0
      linear_combination h1 + h2
    have d : 101 / 100 * (1 / 10 ^ 157) * ((A + 2 * e) + (C + 2 * f))
        ≤ 101 / 100 * (1 / 10 ^ 157) * (4 * (R * (10 ^ 149 / 2))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have d2 : 101 / 100 * (1 / 10 ^ 157 : ℝ) * (4 * (R * (10 ^ 149 / 2))) = 101 / 100 * (2 / 10 ^ 8) * R := by ring
    linarith

/-- `Σ |f g| ≤ |f| |g|` in Euclidean lengths. -/
lemma sum_abs_mul_le {ι : Type} [Fintype ι] (f g : ι → ℝ) : ∑ i, |f i * g i| ≤ l2 f * l2 g := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => |f i|) (fun i => |g i|)
  simpa [l2, abs_mul, sq_abs] using h

private lemma l2_le_of_sub {ι : Type} [Fintype ι] (f g : ι → ℝ) : l2 g ≤ l2 f + l2 (fun i => f i - g i) := by
  have h := l2_add_le f (fun i => -(f i - g i))
  have e : (fun i => f i + -(f i - g i)) = g := by funext i; ring
  have e2 : l2 (fun i => -(f i - g i)) = l2 (fun i => f i - g i) := by
    unfold l2
    exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
  rwa [e, e2] at h

/-- The dot product of the stored rows against the exact rows. -/
private lemma dot_split {ι : Type} [Fintype ι] (a c α γ : ι → ℝ) :
    |∑ l, α l * γ l - ∑ l, a l * c l|
      ≤ l2 (fun l => a l - α l) * (l2 c + l2 (fun l => c l - γ l)) + l2 a * l2 (fun l => c l - γ l) := by
  have e : ∑ l, α l * γ l - ∑ l, a l * c l
      = -(∑ l, (a l - α l) * γ l) - ∑ l, a l * (c l - γ l) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  have h1 := (Finset.abs_sum_le_sum_abs (fun l => (a l - α l) * γ l) Finset.univ).trans (sum_abs_mul_le _ _)
  have h2 := (Finset.abs_sum_le_sum_abs (fun l => a l * (c l - γ l)) Finset.univ).trans (sum_abs_mul_le _ _)
  have h3 := mul_le_mul_of_nonneg_left (l2_le_of_sub c γ) (l2_nonneg (fun l => a l - α l))
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg]
  linarith

/-- The new radius covers the old radius, the radius of the call and the rounding of the new middle. -/
private lemma step_radius (M : ArithModel) {P rad mn : Float64Val} (hP : NonNegOrInf P) (hr : NonNegOrInf rad)
    (fin : (M.mul_rn (M.add_rn (M.add_rn P rad) (M.mul_rn (lit M ((2 : ℝ) ^ (-52 : ℤ))) mn.abs))
      float64OneAddPow2Neg50).IsFin) :
    P.IsFin ∧ rad.IsFin ∧ mn.IsFin ∧
    (1 + 4 * u) * (P.val + rad.val) + 19 / 10 * u * |mn.val| - 2 * etaMin ≤
      (M.mul_rn (M.add_rn (M.add_rn P rad) (M.mul_rn (lit M ((2 : ℝ) ^ (-52 : ℤ))) mn.abs))
        float64OneAddPow2Neg50).val ∧
    P.val ≤ (M.mul_rn (M.add_rn (M.add_rn P rad) (M.mul_rn (lit M ((2 : ℝ) ^ (-52 : ℤ))) mn.abs))
      float64OneAddPow2Neg50).val := by
  have u0 := u_nonneg
  have e0 := etaMin_pos
  have w0 : 0 ≤ 1 - u := one_sub_u_nonneg
  obtain ⟨l52f, l52v⟩ := lit_exact M (x := (2 : ℝ) ^ (-52 : ℤ)) (isFloat64_zpow (by norm_num) (by norm_num))
  have l52 : NonNegOrInf (lit M ((2 : ℝ) ^ (-52 : ℤ))) := nonNegOrInf_of_fin l52f (by rw [l52v]; positivity)
  have nw := nonNegOrInf_mul_rn M l52 (nonNegOrInf_abs mn)
  have n5 := nonNegOrInf_add_rn M hP hr
  have n6 := nonNegOrInf_add_rn M n5 nw
  have c50 : float64OneAddPow2Neg50.val = 1 + 8 * u := by
    show (1 : ℝ) + 2 ^ (-50 : ℤ) = 1 + 8 * u
    unfold u; norm_num
  have n50 : NonNegOrInf float64OneAddPow2Neg50 := nonNegOrInf_of_fin trivial (by rw [c50]; positivity)
  have r1 := mul_rn_isFin_args M fin
  have r2 := add_rn_isFin_args M r1.1
  have r3 := add_rn_isFin_args M r2.1
  have r4 := mul_rn_isFin_args M r2.2
  have mnf : mn.IsFin := isFin_abs_iff.1 r4.2
  have grows : P.val ≤ (M.mul_rn (M.add_rn (M.add_rn P rad) (M.mul_rn (lit M ((2 : ℝ) ^ (-52 : ℤ))) mn.abs))
      float64OneAddPow2Neg50).val := by
    have h1 : P.val ≤ (M.add_rn P rad).val := by
      rw [add_rn_val M r2.1]
      exact le_rn_of_le M (isFloat64Unbounded_val r3.1) (le_add_of_nonneg_right (val0 hr r3.2))
    have h2 : (M.add_rn P rad).val
        ≤ (M.add_rn (M.add_rn P rad) (M.mul_rn (lit M ((2 : ℝ) ^ (-52 : ℤ))) mn.abs)).val := by
      rw [add_rn_val M r1.1]
      exact le_rn_of_le M (isFloat64Unbounded_val r2.1) (le_add_of_nonneg_right (val0 nw r2.2))
    have h3 : (M.add_rn (M.add_rn P rad) (M.mul_rn (lit M ((2 : ℝ) ^ (-52 : ℤ))) mn.abs)).val
        ≤ (M.mul_rn (M.add_rn (M.add_rn P rad) (M.mul_rn (lit M ((2 : ℝ) ^ (-52 : ℤ))) mn.abs))
          float64OneAddPow2Neg50).val := by
      rw [mul_rn_val M fin]
      refine le_rn_of_le M (isFloat64Unbounded_val r1.1) (le_mul_of_one_le_right (val0 n6 r1.1) ?_)
      rw [c50]
      linarith
    exact h1.trans (h2.trans h3)
  refine ⟨r3.1, r3.2, mnf, ?_, grows⟩
  have h5 := add_lo M hP hr r2.1
  have h6 := add_lo M n5 nw r1.1
  have hw := mul_lo M l52 (nonNegOrInf_abs mn) r2.2
  have hm := mul_lo M n6 n50 fin
  rw [c50] at hm
  have e52 : (lit M ((2 : ℝ) ^ (-52 : ℤ))).val = 2 * u := by rw [l52v]; unfold u; norm_num
  rw [e52, val_abs] at hw
  set s5 := (M.add_rn P rad).val
  set w := (M.mul_rn (lit M ((2 : ℝ) ^ (-52 : ℤ))) mn.abs).val
  set s6 := (M.add_rn (M.add_rn P rad) (M.mul_rn (lit M ((2 : ℝ) ^ (-52 : ℤ))) mn.abs)).val
  have P0 := val0 hP r3.1
  have r0 := val0 hr r3.2
  set p := P.val + rad.val with hp
  have p0 : 0 ≤ p := add_nonneg P0 r0
  have m0 := abs_nonneg mn.val
  set m := |mn.val|
  have q : (1 - u) ^ 2 * p + (1 - u) ^ 2 * (2 * u * m) - etaMin / 2 ≤ s6 := by
    have h := mul_le_mul_of_nonneg_left (add_le_add h5 hw) w0
    have h4 : (1 - u) * (etaMin / 2) ≤ etaMin / 2 := by
      have := mul_le_mul_of_nonneg_right (show 1 - u ≤ 1 by linarith) (show 0 ≤ etaMin / 2 by linarith)
      linarith
    have e1 : (1 - u) * ((1 - u) * p + ((1 - u) * (2 * u * m) - etaMin / 2))
        = (1 - u) ^ 2 * p + (1 - u) ^ 2 * (2 * u * m) - (1 - u) * (etaMin / 2) := by ring
    linarith
  have c1 : 1 + 4 * u ≤ (1 - u) ^ 3 * (1 + 8 * u) := by unfold u; norm_num
  have c2 : 19 / 10 * u ≤ (1 - u) ^ 3 * (1 + 8 * u) * (2 * u) := by unfold u; norm_num
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right q (show (0 : ℝ) ≤ 1 + 8 * u by positivity)) w0
  have t1 := mul_le_mul_of_nonneg_right c1 p0
  have t2 := mul_le_mul_of_nonneg_right c2 m0
  have e1 : (1 - u) * (((1 - u) ^ 2 * p + (1 - u) ^ 2 * (2 * u * m) - etaMin / 2) * (1 + 8 * u))
      = (1 - u) ^ 3 * (1 + 8 * u) * p + (1 - u) ^ 3 * (1 + 8 * u) * (2 * u) * m
        - (1 - u) * (1 + 8 * u) * (etaMin / 2) := by ring
  have h4 : (1 - u) * (1 + 8 * u) * (etaMin / 2) ≤ 3 / 2 * etaMin := by
    have c : (1 - u) * (1 + 8 * u) ≤ 3 := by unfold u; norm_num
    have := mul_le_mul_of_nonneg_right c (show 0 ≤ etaMin / 2 by linarith)
    linarith
  linarith

/-- The true error of the pairing of two stored rows and the matrix product. -/
private lemma true_err {n : ℕ} {x z α γ : Fin n → ℝ} {m g Ex Ez η2 : ℝ} (g0 : 0 ≤ g)
    (merr : |m - ∑ l, x l * z l| ≤ g * ∑ l, |x l * z l| + η2)
    (ha : l2 (fun l => x l - α l) ≤ Ex) (hc : l2 (fun l => z l - γ l) ≤ Ez) :
    |∑ l, α l * γ l - m| ≤ Ex * (l2 z + Ez) + l2 x * (Ez + g * l2 z) + η2 := by
  have h1 := abs_sub_le (∑ l, α l * γ l) (∑ l, x l * z l) m
  have h2 : |∑ l, x l * z l - m| ≤ g * (l2 x * l2 z) + η2 := by
    rw [abs_sub_comm]
    exact merr.trans (add_le_add (mul_le_mul_of_nonneg_left (sum_abs_mul_le x z) g0) le_rfl)
  have Ex0 : 0 ≤ Ex := (l2_nonneg _).trans ha
  have h3 := mul_le_mul ha (add_le_add (le_refl (l2 z)) hc) (add_nonneg (l2_nonneg _) (l2_nonneg _)) Ex0
  have h4 := mul_le_mul_of_nonneg_left hc (l2_nonneg x)
  have split := dot_split x z α γ
  have e1 : g * (l2 x * l2 z) = l2 x * (g * l2 z) := by ring
  have e2 : l2 x * (Ez + g * l2 z) = l2 x * Ez + l2 x * (g * l2 z) := by ring
  linarith

/-- A tiny row in terms of the computed numbers is tiny in exact terms. -/
private lemma tiny_row {n : ℕ} {A e lx : ℝ} (A0 : 0 ≤ A) (e0 : 0 ≤ e) (empty : n = 0 → lx = 0)
    (la : lx ≤ (1 + 41 / 10 ^ 8) * A + 101 / 100 * (1 / 10 ^ 157))
    (h : e + 101 / 100 * ((n : ℝ) * u) * A < 2 / 10 ^ 149) : e < 2 / 10 ^ 149 ∧ lx < 1 / 10 ^ 132 := by
  have u0 := u_nonneg
  have ν0 : 0 ≤ (n : ℝ) * u := mul_nonneg (Nat.cast_nonneg _) u0
  have p : 0 ≤ 101 / 100 * ((n : ℝ) * u) * A := by positivity
  refine ⟨by linarith, ?_⟩
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · rw [empty h0]; positivity
  have un : u ≤ (n : ℝ) * u := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hpos
    have := mul_le_mul_of_nonneg_right this u0
    rwa [one_mul] at this
  have h1 : u * A ≤ 2 / 10 ^ 149 := by
    have := mul_le_mul_of_nonneg_right un A0
    have q : (n : ℝ) * u * A ≤ 101 / 100 * ((n : ℝ) * u) * A := by
      have := mul_nonneg ν0 A0; linarith
    linarith
  have h2 : A ≤ 2 / 10 ^ 133 := by
    have c : (1 : ℝ) / 10 ^ 16 ≤ u := by unfold u; norm_num
    have := (mul_le_mul_of_nonneg_right c A0).trans h1
    have e1 : A = 10 ^ 16 * (1 / 10 ^ 16 * A) := by ring
    rw [e1]
    refine (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq (by ring)
  refine lt_of_le_of_lt la ?_
  have := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 1 + 41 / 10 ^ 8 by norm_num)
  refine lt_of_le_of_lt (add_le_add this le_rfl) (by norm_num)

/-- The last step for one entry: old middle and radius, the product `m`, the new middle `mn` and radius `P'`. -/
private lemma pairing_final {S lam P P' rad m mn M0 D R A η d Z loss : ℝ}
    (hS : |S - M0| ≤ (1 - 3 / 10 ^ 7) * P + lam) (madd : |mn - (M0 + m)| ≤ u * |M0 + m|)
    (Pnew : (1 + 4 * u) * (P + rad) + 19 / 10 * u * |mn| - 2 * η ≤ P')
    (radlo : (1 + 9 / 10 ^ 7) * R + d / 2 - A * η ≤ rad)
    (pay : |D - m| + A * η ≤ (1 + 5 / 10 ^ 7) * R + Z + loss) (Zd : Z + 2 * η ≤ (1 - 3 / 10 ^ 7) * (d / 2))
    (P0 : 0 ≤ P) (rad0 : 0 ≤ rad) (R0 : 0 ≤ R) (A0 : 0 ≤ A) (η0 : 0 ≤ η) :
    |S + D - mn| ≤ (1 - 3 / 10 ^ 7) * P' + lam + loss := by
  have u0 := u_nonneg
  have u1 : u ≤ 1 / 1000 := by unfold u; norm_num
  have mn0 := abs_nonneg mn
  have s0 := abs_nonneg (M0 + m)
  have h1 : |M0 + m| ≤ |mn| + |mn - (M0 + m)| := by
    have := abs_sub_abs_le_abs_sub (M0 + m) mn
    rw [abs_sub_comm (M0 + m)] at this
    linarith
  have h2 : |M0 + m| * (1 - u) ≤ |mn| := by
    have e : |M0 + m| * (1 - u) = |M0 + m| - u * |M0 + m| := by ring
    linarith
  have round : |M0 + m - mn| ≤ 101 / 100 * u * |mn| := by
    rw [abs_sub_comm]
    refine madd.trans ?_
    have c : (1 : ℝ) ≤ 101 / 100 * (1 - u) := by linarith
    have h3 : |M0 + m| ≤ 101 / 100 * |mn| := by
      have h4 := mul_le_mul_of_nonneg_left c s0
      have e : |M0 + m| * (101 / 100 * (1 - u)) = 101 / 100 * (|M0 + m| * (1 - u)) := by ring
      linarith
    have := mul_le_mul_of_nonneg_left h3 u0
    linarith
  have total : |S + D - mn| ≤ ((1 - 3 / 10 ^ 7) * P + lam) + |D - m| + 101 / 100 * u * |mn| := by
    have e1 : S + D - mn = (S - M0) + (D - m) + (M0 + m - mn) := by ring
    rw [e1]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hS le_rfl)) round)
  refine total.trans ?_
  have θ0 : (0 : ℝ) ≤ 1 - 3 / 10 ^ 7 := by norm_num
  have h3 := mul_le_mul_of_nonneg_left Pnew θ0
  have h4 : P + rad ≤ (1 + 4 * u) * (P + rad) := by
    have := mul_nonneg u0 (add_nonneg P0 rad0)
    linarith
  have h5 := mul_le_mul_of_nonneg_left h4 θ0
  have h6 : 101 / 100 * u * |mn| ≤ (1 - 3 / 10 ^ 7) * (19 / 10 * u * |mn|) := by
    have c : (101 : ℝ) / 100 ≤ (1 - 3 / 10 ^ 7) * (19 / 10) := by norm_num
    have := mul_le_mul_of_nonneg_right c (mul_nonneg u0 mn0)
    linarith
  have h7 := mul_le_mul_of_nonneg_left radlo θ0
  have h8 : (1 + 5 / 10 ^ 7) * R ≤ (1 - 3 / 10 ^ 7) * ((1 + 9 / 10 ^ 7) * R) := by
    have c : (1 : ℝ) + 5 / 10 ^ 7 ≤ (1 - 3 / 10 ^ 7) * (1 + 9 / 10 ^ 7) := by norm_num
    have := mul_le_mul_of_nonneg_right c R0
    linarith
  have h9 : (1 - 3 / 10 ^ 7) * (A * η) ≤ A * η := by
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) - 3 / 10 ^ 7 ≤ 1 by norm_num) (mul_nonneg A0 η0)
    linarith
  have h10 : (1 - 3 / 10 ^ 7) * (2 * η) ≤ 2 * η := by
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) - 3 / 10 ^ 7 ≤ 1 by norm_num) (show 0 ≤ 2 * η by positivity)
    linarith
  linarith

/-- `add_pairing`, lines 540-557. `out` is the table after the call. The rows that `rows` does not name stay. For the
entry of the row `i` of `a` (row `rows i` of the table) and the row `j` of `c`:
(1) the radius stays `+∞`, not a number, or `≥ 0`;
(2) if the new radius is finite, then the old entry, the new middle, the error lengths and both rows are finite;
(3) and then: let `α`, `γ` be exact rows whose distance from the stored rows is what `pair_with_tests` and the callers
give; let `L ≥ 1` bound the length and the error length of the other row, in a call in which one row is tiny (error
length below `2·10⁻¹⁴⁹` and length below `10⁻¹³²`). Then there is a loss `loss ≤ 7·10⁻¹⁵⁷·L`, and `loss = 0` if
neither row is tiny, such that: every `S` within `P` of the old middle gives `S + Σ α γ` within `P' + loss` of the new
middle (conclusion 1 of the page), and, sharper, every `S` within `(1 − 3·10⁻⁷) P + lam` of the old middle gives
`S + Σ α γ` within `(1 − 3·10⁻⁷) P' + lam + loss` of the new middle. Also `P ≤ P'`. `inj`: `rows` names distinct rows
(a block of neighbouring rows, or all of them); the program does not test it. -/
theorem add_pairing.contract (M M0 : ArithModel) (lastError : List Bool → Prog ℤ) {R J n Nout : ℕ}
    {a : Fin R → Fin n → Float64Val} {err_a : Fin R → Float64Val} {c : Fin J → Fin n → Float64Val}
    {err_c : Fin J → Float64Val} {rows : Fin R → Fin Nout} {acc out : Fin Nout → Fin J → Float64Val × Float64Val}
    (result : out ∈ add_pairing M M0 lastError a err_a c err_c rows acc) (inj : Function.Injective rows)
    (last_reported : ∀ l s, s ∈ lastError (l ++ [false]) → s ≠ 0)
    (kept : ∀ s, s ∈ lastError [false, true] → s ≠ 0)
    (err_a0 : ∀ i, NonNegOrInf (err_a i)) (err_c0 : ∀ j, NonNegOrInf (err_c j))
    (P0 : ∀ i j, NonNegOrInf (acc (rows i) j).2) :
    (∀ o, o ∉ Set.range rows → out o = acc o) ∧
    ∀ i j,
      NonNegOrInf (out (rows i) j).2 ∧
      ((out (rows i) j).2.IsFin →
        (acc (rows i) j).1.IsFin ∧ (acc (rows i) j).2.IsFin ∧ (out (rows i) j).1.IsFin ∧ (err_a i).IsFin ∧
        (err_c j).IsFin ∧ (∀ l, (a i l).IsFin) ∧ (∀ l, (c j l).IsFin) ∧
        (acc (rows i) j).2.val ≤ (out (rows i) j).2.val ∧
        ∀ (α γ : Fin n → ℝ) (L : ℝ),
          l2 (fun l => (a i l).val - α l) ≤ (1 + 2 / 10 ^ 8) * (err_a i).val + 1 / 10 ^ 157 →
          l2 (fun l => (c j l).val - γ l) ≤ (1 + 2 / 10 ^ 8) * (err_c j).val + 1 / 10 ^ 157 →
          1 ≤ L →
          ((err_a i).val < 2 / 10 ^ 149 → l2 (fun l => (a i l).val) < 1 / 10 ^ 132 →
            l2 (fun l => (c j l).val) ≤ L ∧ (err_c j).val ≤ L) →
          ((err_c j).val < 2 / 10 ^ 149 → l2 (fun l => (c j l).val) < 1 / 10 ^ 132 →
            l2 (fun l => (a i l).val) ≤ L ∧ (err_a i).val ≤ L) →
          ∃ loss : ℝ, 0 ≤ loss ∧ loss ≤ 7 * L / 10 ^ 157 ∧
            (¬ ((err_a i).val < 2 / 10 ^ 149 ∧ l2 (fun l => (a i l).val) < 1 / 10 ^ 132) →
              ¬ ((err_c j).val < 2 / 10 ^ 149 ∧ l2 (fun l => (c j l).val) < 1 / 10 ^ 132) → loss = 0) ∧
            (∀ S : ℝ, |S - (acc (rows i) j).1.val| ≤ (acc (rows i) j).2.val →
              |S + ∑ l, α l * γ l - (out (rows i) j).1.val| ≤ (out (rows i) j).2.val + loss) ∧
            ∀ S lam : ℝ, |S - (acc (rows i) j).1.val| ≤ (1 - 3 / 10 ^ 7) * (acc (rows i) j).2.val + lam →
              |S + ∑ l, α l * γ l - (out (rows i) j).1.val|
                ≤ (1 - 3 / 10 ^ 7) * (out (rows i) j).2.val + lam + loss) := by
  rw [add_pairing_def] at result
  simp only [Prog.mem_bind, Prog.mem_require, Prog.mem_each, Prog.mem_pure] at result
  obtain ⟨_, short, mid, hmid, len_a, hla, len_c, hlc, rfl⟩ := result
  refine ⟨fun o ho => Function.extend_apply' _ _ _ (by simpa [Set.mem_range] using ho), fun i j => ?_⟩
  have eq : Function.extend rows (fun i j => pairing_step M n (mid i j) (err_a i) (err_c j) (len_a i) (len_c j)
        (acc (rows i) j)) acc (rows i) j
      = pairing_step M n (mid i j) (err_a i) (err_c j) (len_a i) (len_c j) (acc (rows i) j) := by
    rw [inj.extend_apply]
  rw [eq]
  have na := (hla i).1
  have nc := (hlc j).1
  have nrad := nni_rad M short (err_a0 i) (err_c0 j) na nc
  have u0 := u_nonneg
  have e0 := etaMin_pos
  set old := acc (rows i) j with hold
  have oP : NonNegOrInf old.2 := P0 i j
  unfold pairing_step
  dsimp only
  constructor
  · obtain ⟨l52f, l52v⟩ := lit_exact M (x := (2 : ℝ) ^ (-52 : ℤ)) (isFloat64_zpow (by norm_num) (by norm_num))
    have l52 : NonNegOrInf (lit M ((2 : ℝ) ^ (-52 : ℤ))) := nonNegOrInf_of_fin l52f (by rw [l52v]; positivity)
    have n50 : NonNegOrInf float64OneAddPow2Neg50 := nonNegOrInf_of_fin trivial (by
      show (0 : ℝ) ≤ 1 + 2 ^ (-50 : ℤ); positivity)
    exact nonNegOrInf_mul_rn M (nonNegOrInf_add_rn M (nonNegOrInf_add_rn M oP nrad)
      (nonNegOrInf_mul_rn M l52 (nonNegOrInf_abs _))) n50
  intro fin
  obtain ⟨Pf, radf, mnf, Pnew, grows⟩ := step_radius M oP nrad fin
  have mnargs := add_rn_isFin_args M mnf
  obtain ⟨eaf, ecf, laf, lcf, radlo⟩ := rad_lo M short (err_a0 i) (err_c0 j) na nc radf
  have prod := arith.fma_products.product.contract M0 lastError hmid (show n < 2 ^ 50 by omega) last_reported kept
  have b := prod i j 0 (by simp [arith.kernels.fma_product.width, arith.fma_products.is_complex_of])
  have af : ∀ l, (a i l).IsFin := fun l => ((hla i).2 laf).1 l
  have cf : ∀ l, (c j l).IsFin := fun l => ((hlc j).2 lcf).1 l
  refine ⟨mnargs.1, Pf, mnf, eaf, ecf, af, cf, grows, fun α γ L ha hc L1 ta tc => ?_⟩
  have midf : (mid i j : Float64Val).IsFin := mnargs.2
  have one := b.one_real (fun s => Or.inl (by
    simp [arith.fma_products.as_complex, float64Zero, Float64Val.val])) midf
  have e1 : arith.fma_products.size_sum false 0
      (fun q => arith.fma_products.as_complex (k := .real) (a i q : Float64Val))
      (fun q => arith.fma_products.as_complex (k := .real) (c j q : Float64Val)) = ∑ l, |(a i l).val * (c j l).val| := by
    simp [arith.fma_products.size_sum, arith.kernels.fma_product.width, arith.kernels.fma_product.term,
      arith.kernels.fma_product.factors, arith.fma_products.as_complex]
  have e2 : arith.fma_products.exact_sum false 0
      (fun q => arith.fma_products.as_complex (k := .real) (a i q : Float64Val))
      (fun q => arith.fma_products.as_complex (k := .real) (c j q : Float64Val)) = ∑ l, (a i l).val * (c j l).val := by
    rw [arith.fma_products.exact_sum_real]; rfl
  have merr : |(Float64Val.val (mid i j)) - ∑ l, (a i l).val * (c j l).val|
      ≤ arith.fma_products.gamma n * ∑ l, |(a i l).val * (c j l).val| + 2 * (n : ℕ) * etaMin := by
    rw [← e1, ← e2]
    exact one
  obtain ⟨alo, ahi⟩ := ((hla i).2 laf).2 short
  obtain ⟨clo, chi⟩ := ((hlc j).2 lcf).2 short
  set x := fun l => (a i l).val with hx
  set z := fun l => (c j l).val with hz
  set A := (len_a i).val with hA
  set C := (len_c j).val with hC
  set e := (err_a i).val with he
  set f := (err_c j).val with hf
  set ν := (n : ℝ) * u with hν
  have A0 : 0 ≤ A := na.2 laf
  have C0 : 0 ≤ C := nc.2 lcf
  have e00 : 0 ≤ e := (err_a0 i).2 eaf
  have f00 : 0 ≤ f := (err_c0 j).2 ecf
  have ν0 : 0 ≤ ν := mul_nonneg (Nat.cast_nonneg _) u0
  have nR : (n : ℝ) ≤ 2 * 10 ^ 8 := by exact_mod_cast short.le
  have ν1 : ν ≤ 1 / 10 ^ 7 / 4 := by
    have := mul_le_mul_of_nonneg_right nR u0
    refine this.trans ?_
    unfold u; norm_num
  have gam : arith.fma_products.gamma n ≤ (1 + 1 / 10 ^ 6) * ν := by
    unfold arith.fma_products.gamma
    have den : 0 < 1 - ν := by linarith
    rw [← hν, div_le_iff₀ den]
    have h := mul_le_mul_of_nonneg_left (show ν ≤ 1 / 10 ^ 7 by linarith) ν0
    have e1 : (1 + 1 / 10 ^ 6) * ν * (1 - ν) = ν + (ν * (1 / 10 ^ 6) - ν * ν * (1 + 1 / 10 ^ 6)) := by ring
    have h2 := mul_le_mul_of_nonneg_left (show ν * (1 + 1 / 10 ^ 6) ≤ 1 / 10 ^ 6 by nlinarith) ν0
    linarith
  have gam0 : 0 ≤ arith.fma_products.gamma n := by
    unfold arith.fma_products.gamma
    exact div_nonneg ν0 (by rw [← hν]; linarith)
  have len : ∀ {l X : ℝ}, 0 ≤ l → 0 ≤ X → (1 - 4 / 10 ^ 7) * l - 1 / 10 ^ 157 ≤ X →
      l ≤ (1 + 41 / 10 ^ 8) * X + 101 / 100 * (1 / 10 ^ 157) := by
    intro l X l0 X0 h
    have c : (1 : ℝ) ≤ (1 - 4 / 10 ^ 7) * (1 + 41 / 10 ^ 8) := by norm_num
    have h1 := mul_le_mul_of_nonneg_right c l0
    have h2 := mul_le_mul_of_nonneg_left (show (1 - 4 / 10 ^ 7) * l ≤ X + 1 / 10 ^ 157 by linarith)
      (show (0 : ℝ) ≤ 1 + 41 / 10 ^ 8 by norm_num)
    have h3 : (1 + 41 / 10 ^ 8 : ℝ) * (1 / 10 ^ 157) ≤ 101 / 100 * (1 / 10 ^ 157) := by norm_num
    linarith
  have la := len (l2_nonneg x) A0 alo
  have lc := len (l2_nonneg z) C0 clo
  -- the true error
  have ηs : etaMin ≤ 1 / 10 ^ 200 := eta200
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = 1 / 10 ^ 290 := ⟨_, rfl⟩
  have d0 : 0 ≤ d := by rw [hd]; positivity
  have ηd : etaMin ≤ d * (1 / 10 ^ 30) := by rw [hd]; exact eta_ten
  have nη : 2 * (n : ℕ) * etaMin ≤ d * (1 / 10 ^ 20) := by
    have := mul_le_mul nR ηd e0.le (by positivity)
    have c : d * (4 * 10 ^ 8 / 10 ^ 30) ≤ d * (1 / 10 ^ 20) := mul_le_mul_of_nonneg_left (by norm_num) d0
    linarith
  have T1 := true_err gam0 (merr.trans (add_le_add le_rfl nη)) ha hc
  have T2 := pairing_err (show (0 : ℝ) ≤ 1 / 10 ^ 157 by positivity) A0 C0 e00 f00 (l2_nonneg z) gam0 ν0
    (by linarith) la lc gam T1
  have empty : ∀ g : Fin n → ℝ, n = 0 → l2 g = 0 := fun g h0 => by
    subst h0; simp [l2]
  have tinyX := fun h => tiny_row (n := n) A0 e00 (empty x) la h
  have tinyZ := fun h => tiny_row (n := n) C0 f00 (empty z) lc h
  have bound : ∀ X l : ℝ, X ≤ (1 + 4 / 10 ^ 7) * l + 1 / 10 ^ 157 → l ≤ L → X ≤ 101 / 100 * L := by
    intro X l h hl
    have := mul_le_mul_of_nonneg_left hl (show (0 : ℝ) ≤ 1 + 4 / 10 ^ 7 by norm_num)
    have c : (1 : ℝ) / 10 ^ 157 ≤ 1 / 1000 := by norm_num
    linarith
  obtain ⟨loss, loss0, loss1, lossz, pay⟩ := pairing_pay (η := etaMin) (L := L)
    (Z := 4 * (1 / 10 ^ 157) ^ 2 + d * (1 / 10 ^ 20)) A0 C0 e00 f00 ν0
    (by linarith) e0.le ηs L1
    (fun h => by
      obtain ⟨h1, h2⟩ := tinyX h
      obtain ⟨k1, k2⟩ := ta h1 h2
      exact ⟨bound C (l2 z) chi k1, k2⟩)
    (fun h => by
      obtain ⟨h1, h2⟩ := tinyZ h
      obtain ⟨k1, k2⟩ := tc h1 h2
      exact ⟨bound A (l2 x) ahi k1, k2⟩) (T2.trans_eq (by ring))
  suffices main : ∀ S lam : ℝ, |S - old.1.val| ≤ (1 - 3 / 10 ^ 7) * old.2.val + lam →
      |S + ∑ l, α l * γ l - (M.add_rn old.1 (mid i j)).val|
        ≤ (1 - 3 / 10 ^ 7) * (M.mul_rn (M.add_rn (M.add_rn old.2 (pairing_rad M n (err_a i) (err_c j) (len_a i)
          (len_c j))) (M.mul_rn (lit M ((2 : ℝ) ^ (-52 : ℤ))) (M.add_rn old.1 (mid i j)).abs))
          float64OneAddPow2Neg50).val + lam + loss by
    have one : ∀ S : ℝ, |S - old.1.val| ≤ old.2.val →
        |S + ∑ l, α l * γ l - (M.add_rn old.1 (mid i j)).val|
          ≤ (M.mul_rn (M.add_rn (M.add_rn old.2 (pairing_rad M n (err_a i) (err_c j) (len_a i)
            (len_c j))) (M.mul_rn (lit M ((2 : ℝ) ^ (-52 : ℤ))) (M.add_rn old.1 (mid i j)).abs))
            float64OneAddPow2Neg50).val + loss := by
      intro S hS
      refine (main S (3 / 10 ^ 7 * old.2.val) (hS.trans_eq (by ring))).trans ?_
      have g := mul_le_mul_of_nonneg_left grows (show (0 : ℝ) ≤ 3 / 10 ^ 7 by norm_num)
      refine add_le_add ?_ le_rfl
      refine (add_le_add le_rfl g).trans_eq ?_
      ring
    exact ⟨loss, loss0, loss1, fun hna hnc => lossz (fun h => hna (tinyX h)) (fun h => hnc (tinyZ h)),
      one, main⟩
  intro S lam hS
  have Zd : 4 * (1 / 10 ^ 157 : ℝ) ^ 2 + d * (1 / 10 ^ 20) + 2 * etaMin ≤ (1 - 3 / 10 ^ 7) * (d / 2) := by
    have sq : (1 / 10 ^ 157 : ℝ) ^ 2 = d * (1 / 10 ^ 24) := by
      rw [hd, div_pow, one_pow, ← pow_mul, one_div_mul_one_div, ← pow_add]
    have c : d * (4 / 10 ^ 24 + 1 / 10 ^ 20 + 2 / 10 ^ 30) ≤ d * ((1 - 3 / 10 ^ 7) * (1 / 2)) :=
      mul_le_mul_of_nonneg_left (by norm_num) d0
    rw [sq]
    linarith
  rw [← hd] at radlo
  exact pairing_final hS (add_rn_rel_err M mnf) Pnew radlo pay Zd (oP.2 Pf) (nrad.2 radf) (by positivity) A0 e0.le

/-- The loss of `add_pairing` for one entry over all its calls in the parts `parts` (the 8 parts of a pass).
`s p t` is the entry `(middle, radius)` of the part `p` after `t` calls, `d p t = Σ α γ` of call `t`, `loss p t` its loss.
`step` is what `add_pairing.contract` gives for one call, and `L` bounds the lengths in the calls with a tiny row. If
the number of calls times `L` is at most `2·10¹⁰⁹`, the sums of the exact numbers, of the middles and of the radii
satisfy `|Σ d − Σ M| ≤ (1 − 3u) Σ R + 10⁻⁴⁶`. This holds in the table "gram" (at most `14,256` calls in the certified run,
`L = 10¹⁰⁰`; page `orbit/box.md`),
where it is the second case of `Sound.gram` (`Audit/defect/defect.lean`; the other half of that case is the data check
on the summed radius), and in the five tables with test fields (fewer than `2·10¹¹` calls, `L = 10⁹⁸`). `join_parts`
adds the tables of the parts as exact fractions. -/
theorem add_pairing.loss {π : Type} (parts : Finset π) (N : π → ℕ) (s : π → ℕ → Float64Val × Float64Val)
    (d loss : π → ℕ → ℝ) (L : ℝ) (start : ∀ p ∈ parts, s p 0 = (float64Zero, float64Zero))
    (step : ∀ p ∈ parts, ∀ t < N p, (s p (t + 1)).2.IsFin → (s p t).2.IsFin ∧
      ∀ S lam : ℝ, |S - (s p t).1.val| ≤ (1 - 3 / 10 ^ 7) * (s p t).2.val + lam →
        |S + d p t - (s p (t + 1)).1.val| ≤ (1 - 3 / 10 ^ 7) * (s p (t + 1)).2.val + lam + loss p t)
    (fin : ∀ p ∈ parts, (s p (N p)).2.IsFin) (calls : (∑ p ∈ parts, (N p : ℝ)) * L ≤ 2 * 10 ^ 109)
    (small : ∀ p ∈ parts, ∀ t < N p, loss p t ≤ 7 * L / 10 ^ 157)
    (radius : ∀ p ∈ parts, 0 ≤ (s p (N p)).2.val) :
    |∑ p ∈ parts, ∑ t ∈ Finset.range (N p), d p t - ∑ p ∈ parts, (s p (N p)).1.val|
      ≤ (1 - 3 * u) * ∑ p ∈ parts, (s p (N p)).2.val + 1 / 10 ^ 46 := by
  have chain : ∀ p ∈ parts, ∀ m ≤ N p, (s p m).2.IsFin →
      |∑ t ∈ Finset.range m, d p t - (s p m).1.val|
        ≤ (1 - 3 / 10 ^ 7) * (s p m).2.val + ∑ t ∈ Finset.range m, loss p t := by
    intro p hp m
    induction m with
    | zero =>
      intro _ _
      rw [start p hp]
      simp [float64Zero, Float64Val.val]
    | succ m ih =>
      intro hm f
      obtain ⟨f', h⟩ := step p hp m (by omega) f
      have := h _ _ (ih (by omega) f')
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      refine this.trans_eq (by ring)
  have one : ∀ p ∈ parts, |∑ t ∈ Finset.range (N p), d p t - (s p (N p)).1.val|
      ≤ (1 - 3 * u) * (s p (N p)).2.val + (N p : ℝ) * (7 * L / 10 ^ 157) := by
    intro p hp
    refine (chain p hp _ le_rfl (fin p hp)).trans (add_le_add ?_ ?_)
    · refine mul_le_mul_of_nonneg_right ?_ (radius p hp)
      unfold u; norm_num
    · refine (Finset.sum_le_sum fun t ht => small p hp t (Finset.mem_range.1 ht)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum one).trans ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  refine add_le_add le_rfl ?_
  have e : (∑ p ∈ parts, (N p : ℝ)) * (7 * L / 10 ^ 157)
      = ((∑ p ∈ parts, (N p : ℝ)) * L) * (7 / 10 ^ 157) := by ring
  rw [e]
  refine (mul_le_mul_of_nonneg_right calls (by positivity)).trans ?_
  norm_num

/-- The assumptions can all hold. -/
example : ∃ (M M0 : ArithModel) (lastError : List Bool → Prog ℤ) (out : Fin 1 → Fin 1 → Float64Val × Float64Val),
    out ∈ add_pairing M M0 lastError (n := 1) (fun (_ : Fin 1) _ => float64Zero) (fun _ => float64Zero)
      (fun (_ : Fin 1) _ => float64Zero) (fun _ => float64Zero) (fun i => i)
      (fun _ _ => (float64Zero, float64Zero)) ∧
    (∀ l s, s ∈ lastError (l ++ [false]) → s ≠ 0) ∧ (∀ s, s ∈ lastError [false, true] → s ≠ 0) ∧
    NonNegOrInf float64Zero := by
  obtain ⟨M⟩ := arith_exists
  let lastError : List Bool → Prog ℤ := fun l => if l = [true] ∨ l = [true, true] then pure 0 else pure 1
  have one : (0 : ℤ) ∈ lastError [true] := by simp [lastError]
  have two : (0 : ℤ) ∈ lastError [true, true] := by simp [lastError]
  obtain ⟨out, h⟩ := add_pairing.exists_result M M (lastError := lastError) one two (n := 1)
    (fun (_ : Fin 1) _ => float64Zero) (fun _ => float64Zero) (fun (_ : Fin 1) _ => float64Zero)
    (fun _ => float64Zero) (fun i => i) (fun _ _ => (float64Zero, float64Zero)) (by norm_num) (by decide)
  refine ⟨M, M, lastError, out, h, fun l s hs => ?_, fun s hs => ?_, nonNegOrInf_zero⟩
  · have h1 : l ++ [false] ≠ [true] := fun e => by
      have := congrArg (fun x => false ∈ x) e
      simp at this
    have h2 : l ++ [false] ≠ [true, true] := fun e => by
      have := congrArg (fun x => false ∈ x) e
      simp at this
    simp only [lastError, h1, h2, or_self, if_false, Prog.mem_pure] at hs
    omega
  · have h1 : ([false, true] : List Bool) ≠ [true] := by decide
    have h2 : ([false, true] : List Bool) ≠ [true, true] := by decide
    simp only [lastError, h1, h2, or_self, if_false, Prog.mem_pure] at hs
    omega

/-! ## `cell_quadratic` (lines 679-805): the product bound (lines 740, 754-756) and the row errors of the second-order
tests (lines 782-788, 799-800) -/

/-- `cell_quadratic`, the matrix `bound` of pass Q. The slab comes in `Bk` blocks, block `b` with `size b` nodes, each
with `ns` samples. `w` the balls of the weights `"ow"`, `curl i`, `vel l` the balls of `|ω_i|²` and `|U_l|²` at the
samples (outputs of `sq_kernel`). For each block: `upper_end` (lines 740, 754, 755), one rounded product for line 754,
the matrix product `@` and the quotient by `ns` (line 756), one rounded addition into `bound`. -/
noncomputable irreducible_def cell_quadratic (M M0 : ArithModel) (lastError : List Bool → Prog ℤ) {Bk k ns : ℕ}
    {size : Fin Bk → ℕ} (w : (b : Fin Bk) → Fin (size b) → RealBall)
    (curl vel : (b : Fin Bk) → Fin k → Fin (size b) → Fin ns → RealBall) : Prog (Fin k → Fin k → Float64Val) :=
  (List.finRange Bk).foldlM (fun bound b => do
    let P ← arith.fma_products.product M0 lastError (k := .real)
      (fun i (q : Fin (size b * ns)) => (M.mul_rn (upper_end M (curl b i (finProdFinEquiv.symm q).1
        (finProdFinEquiv.symm q).2)) (upper_end M (w b (finProdFinEquiv.symm q).1)) : Float64Val))
      (fun (q : Fin (size b * ns)) l => (upper_end M (vel b l (finProdFinEquiv.symm q).1
        (finProdFinEquiv.symm q).2) : Float64Val))
    let D ← Prog.each fun i => Prog.each fun l => torch_div_number M (P i l) (lit M ns)
    pure fun i l => M.add_rn (bound i l) (D i l)) (fun _ _ => float64Zero)

/-- The error length of the row of one tangent of `curl_mid` (lines 785-788 and the root in line 801): `b c ν s` the
ball of the component `c` of `R ω_l` at the node `ν` and the sample `s`. -/
noncomputable irreducible_def cell_quadratic.curl_error (M : ArithModel) {m ns : ℕ}
    (b : Fin 3 → Fin m → Fin ns → RealBall) : Prog Float64Val := do
  let total ← (List.finRange 3).foldlM (fun acc c => do
    let q ← row_square M (fun ν s => M.add_rn (b c ν s).lo.abs (b c ν s).rad)
    let t ← Assume.torch.sum M q
    pure (M.add_rn acc t)) float64Zero
  pure (M.sqrt_rn total)

/-- The error length of one row of `cross_mid` (lines 799-800 and the root in line 802): `b` the balls of the three
components at all nodes and samples, in one row. -/
noncomputable irreducible_def cell_quadratic.cross_error (M : ArithModel) {N : ℕ} (b : Fin N → RealBall) :
    Prog Float64Val := do
  let q ← row_square M (fun (_ : Fin 1) i => M.add_rn (b i).lo.abs (b i).rad)
  pure (M.sqrt_rn (q 0))

theorem cell_quadratic.exists_result (M M0 : ArithModel) {lastError : List Bool → Prog ℤ}
    (one : (0 : ℤ) ∈ lastError [true]) (two : (0 : ℤ) ∈ lastError [true, true]) {Bk k ns : ℕ}
    {size : Fin Bk → ℕ} (w : (b : Fin Bk) → Fin (size b) → RealBall)
    (curl vel : (b : Fin Bk) → Fin k → Fin (size b) → Fin ns → RealBall)
    (room : arith.fma_products.ceil_div k 64 * arith.fma_products.ceil_div k 64 < 2 ^ 31) : ∃ r, r ∈ cell_quadratic M M0 lastError w curl vel := by
  rw [cell_quadratic_def]
  generalize (fun _ _ => float64Zero : Fin k → Fin k → Float64Val) = start
  induction List.finRange Bk generalizing start with
  | nil => exact ⟨start, rfl⟩
  | cons b l ih =>
    rw [List.foldlM_cons]
    refine Prog.exists_bind ?_ fun _ _ => ih _
    refine Prog.exists_bind (arith.fma_products.exists_product M0 one two (k := .real) _ _ room) fun _ _ => ?_
    exact Prog.exists_bind (Prog.exists_each fun _ => Prog.exists_each fun _ => torch_div_number.exists_result M _ _)
      fun _ _ => Prog.exists_pure _

theorem cell_quadratic.curl_error.exists_result (M : ArithModel) {m ns : ℕ}
    (b : Fin 3 → Fin m → Fin ns → RealBall) : ∃ r, r ∈ cell_quadratic.curl_error M b := by
  rw [cell_quadratic.curl_error_def]
  refine Prog.exists_bind ?_ fun _ _ => Prog.exists_pure _
  generalize float64Zero = start
  induction List.finRange 3 generalizing start with
  | nil => exact ⟨start, rfl⟩
  | cons c l ih =>
    rw [List.foldlM_cons]
    refine Prog.exists_bind ?_ fun _ _ => ih _
    refine Prog.exists_bind (row_square.exists_result M _) fun _ _ => ?_
    exact Prog.exists_bind (Assume.torch.exists_sum M _) fun _ _ => Prog.exists_pure _

theorem cell_quadratic.cross_error.exists_result (M : ArithModel) {N : ℕ} (b : Fin N → RealBall) :
    ∃ r, r ∈ cell_quadratic.cross_error M b := by
  rw [cell_quadratic.cross_error_def]
  exact Prog.exists_bind (row_square.exists_result M _) fun _ _ => Prog.exists_pure _

private lemma productNonNeg_of {a b : Float64Val} (ha : NonNegOrInf a) (hb : NonNegOrInf b) :
    FmaLemmas.ProductNonNeg a b := by
  have nn : ∀ v : Float64Val, v = .posInf ∨ v = .nan → NonNegOrInf v := by
    rintro v (rfl | rfl) <;> exact ⟨by simp, fun h => h.elim⟩
  have side : ∀ x : ℝ, 0 ≤ x → NonNegOrInf (if x = 0 then Float64Val.nan else if 0 < x then .posInf else .negInf) := by
    intro x x0
    split_ifs with h1 h2
    · exact nn _ (Or.inr rfl)
    · exact nn _ (Or.inl rfl)
    · exact absurd (lt_of_le_of_ne x0 (Ne.symm h1)) h2
  rcases a with ⟨x, hx⟩ | _ | _ | _ <;> rcases b with ⟨y, hy⟩ | _ | _ | _ <;>
    first
    | exact absurd rfl ha.1
    | exact absurd rfl hb.1
    | exact mul_nonneg (ha.2 trivial) (hb.2 trivial)
    | exact nn _ (Or.inr rfl)
    | exact nn _ (Or.inl rfl)
    | exact side _ (ha.2 trivial)
    | exact side _ (hb.2 trivial)

private lemma nni_div (M : ArithModel) {x q : Float64Val} {n : ℕ} (hn : 0 < n) (hn' : n ≤ 2 ^ 52)
    (hx : NonNegOrInf x) (h : q ∈ torch_div_number M x (lit M n)) : NonNegOrInf q := by
  obtain ⟨lf, lv⟩ := lit_exact M (x := (n : ℝ)) (isFloat64_natCast (by omega))
  have nR : (0 : ℝ) < n := by exact_mod_cast hn
  have key : ∀ a : Float64Val, NonNegOrInf a → NonNegOrInf (M.div_rn a (lit M n)) := by
    intro a ha
    obtain ⟨y, hy, e⟩ : ∃ y hy, lit M n = .finite y hy := by
      cases h' : lit M n with
      | finite y hy => exact ⟨y, hy, rfl⟩
      | posInf => rw [h'] at lf; exact lf.elim
      | negInf => rw [h'] at lf; exact lf.elim
      | nan => rw [h'] at lf; exact lf.elim
    have y0 : 0 < y := by
      have : (lit M n).val = y := by rw [e]; rfl
      rw [lv] at this
      linarith
    rcases a with ⟨z, hz⟩ | _ | _ | _
    · rw [e, M.div_rn_fin z hz y hy y0.ne']
      have zy : 0 ≤ z / y := div_nonneg (ha.2 trivial) y0.le
      unfold roundRNVal
      split_ifs with h1 h2
      · exact ⟨by simp, fun _ => rn_nonneg M zy⟩
      · exact ⟨by simp, fun h => h.elim⟩
      · have h0 : z / y = 0 := le_antisymm (le_of_not_gt h2) zy
        rw [h0, rn_zero, abs_zero] at h1
        exact absurd omegaMax_nonneg h1
    · rw [e, M.div_rn_posInf_fin_ne y hy y0.ne', if_pos y0]
      exact ⟨by simp, fun h => h.elim⟩
    · exact absurd rfl ha.1
    · rw [M.div_rn_nan_left]
      exact ⟨by simp, fun h => h.elim⟩
  rcases h with rfl | rfl
  · exact nonNegOrInf_mul_rn M hx (key _ nonNegOrInf_one)
  · exact key _ hx

private lemma sqrt_nni (M : ArithModel) (v : Float64Val) : NonNegOrInf (M.sqrt_rn v) := by
  refine ⟨fun h => ?_, fun h => by rw [sqrt_rn_val M h]; exact rn_nonneg M (Real.sqrt_nonneg _)⟩
  rw [M.sqrt_rn_eq] at h
  rcases v with ⟨x, hx⟩ | _ | _ | _
  · dsimp only at h
    split at h
    · unfold roundRNVal at h
      split at h
      · cases h
      rename_i h3
      split at h
      · cases h
      rename_i h4
      have h5 : Real.sqrt x = 0 := le_antisymm (not_lt.1 h4) (Real.sqrt_nonneg _)
      exact h3 (by rw [h5, rn_zero, abs_zero]; exact omegaMax_nonneg)
    · cases h
  all_goals cases h

/-- One block of the matrix `bound`, one entry: the quotient of the product bounds the sum over the nodes. -/
private lemma quad_block (M M0 : ArithModel) (lastError : List Bool → Prog ℤ) {k m ns : ℕ}
    {a : Arr .real k (m * ns)} {b : Arr .real (m * ns) k}
    {P : Arr .real k k} (hP : P ∈ arith.fma_products.product M0 lastError a b)
    (last_reported : ∀ l s, s ∈ lastError (l ++ [false]) → s ≠ 0)
    (kept : ∀ s, s ∈ lastError [false, true] → s ≠ 0)
    (m0 : 0 < m) (ns0 : 0 < ns) (N5 : m * ns ≤ 5 * 10 ^ 7)
    (curl vel : Fin k → Fin m → Fin ns → RealBall) (W : Fin m → RealBall) (i l : Fin k) {D : Float64Val}
    (ea : ∀ q, (a i q : Float64Val) = M.mul_rn (upper_end M (curl i (finProdFinEquiv.symm q).1
      (finProdFinEquiv.symm q).2)) (upper_end M (W (finProdFinEquiv.symm q).1)))
    (eb : ∀ q, (b q l : Float64Val) = upper_end M (vel l (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2))
    (hD : D ∈ torch_div_number M (P i l) (lit M ns))
    (ncurl : ∀ i ν s, NonNegOrInf (upper_end M (curl i ν s))) (nvel : ∀ l ν s, NonNegOrInf (upper_end M (vel l ν s)))
    (nw : ∀ ν, NonNegOrInf (upper_end M (W ν))) :
    NonNegOrInf D ∧ (D.IsFin → ∀ (x y : Fin m → Fin ns → ℝ) (Wx : Fin m → ℝ),
      (∀ ν s, Encloses (curl i ν s) (x ν s)) → (∀ ν s, Encloses (vel l ν s) (y ν s)) →
      (∀ ν, Encloses (W ν) (Wx ν)) → (∀ ν, 0 ≤ Wx ν) → (∀ ν s, 0 ≤ x ν s) → (∀ ν s, 0 ≤ y ν s) →
      (∀ ν s, y ν s ≤ 10 ^ 20) →
      (1 - u) * (1 - (((m * ns : ℕ) : ℝ) + 1) * u) * (1 - 2 * u - u ^ 2) * ((∑ ν, Wx ν * ∑ s, x ν s * y ν s) / ns)
        - (m : ℝ) * 10 ^ 20 * etaMin ≤ D.val) := by
  have u0 := u_nonneg
  have e0 := etaMin_pos
  have w0 : 0 ≤ 1 - u := one_sub_u_nonneg
  have prod := arith.fma_products.product.contract M0 lastError hP (show m * ns < 2 ^ 50 by omega) last_reported kept
  have bp := prod i l 0 (by simp [arith.kernels.fma_product.width, arith.fma_products.is_complex_of])
  have na : ∀ q, NonNegOrInf (a i q : Float64Val) := fun q => by
    rw [ea]; exact nonNegOrInf_mul_rn M (ncurl _ _ _) (nw _)
  have nb : ∀ q, NonNegOrInf (b q l : Float64Val) := fun q => by rw [eb]; exact nvel _ _ _
  have Pnn : NonNegOrInf (P i l : Float64Val) := by
    refine bp.sign fun q s hs => ?_
    exact productNonNeg_of (na q) (nb q)
  have ns52 : ns ≤ 2 ^ 52 := by
    have : ns ≤ m * ns := Nat.le_mul_of_pos_left _ m0
    omega
  refine ⟨nni_div M ns0 ns52 Pnn hD, fun Df x y Wx xe ye we W0 x0 y0 yb => ?_⟩
  obtain ⟨Pf, Derr⟩ := div_number M ns0 ns52 hD Df
  have fins := bp.finite Pf
  have one := bp.one_real (fun q => Or.inl (by
    simp [arith.fma_products.as_complex, float64Zero, Float64Val.val])) Pf
  have e1 : arith.fma_products.size_sum false 0
      (fun q => arith.fma_products.as_complex (k := .real) (a i q))
      (fun q => arith.fma_products.as_complex (k := .real) (b q l))
      = ∑ q, |(Float64Val.val (a i q)) * (Float64Val.val (b q l))| := by
    simp [arith.fma_products.size_sum, arith.kernels.fma_product.width, arith.kernels.fma_product.term,
      arith.kernels.fma_product.factors, arith.fma_products.as_complex]
  have e2 : arith.fma_products.exact_sum false 0
      (fun q => arith.fma_products.as_complex (k := .real) (a i q))
      (fun q => arith.fma_products.as_complex (k := .real) (b q l))
      = ∑ q, (Float64Val.val (a i q)) * (Float64Val.val (b q l)) := by
    rw [arith.fma_products.exact_sum_real]; rfl
  have perr : |(Float64Val.val (P i l)) - ∑ q, (Float64Val.val (a i q)) * (Float64Val.val (b q l))|
      ≤ arith.fma_products.gamma (m * ns) * ∑ q, |(Float64Val.val (a i q)) * (Float64Val.val (b q l))|
        + 2 * ((m * ns : ℕ) : ℝ) * etaMin := by
    rw [← e1, ← e2]
    exact one
  have af : ∀ q, (Float64Val.IsFin (a i q)) := fun q => (fins q).1.1
  have bf : ∀ q, (Float64Val.IsFin (b q l)) := fun q => (fins q).2.1
  -- one term: the stored product against the exact one
  have term : ∀ q : Fin (m * ns),
      0 ≤ (Float64Val.val (a i q)) * (Float64Val.val (b q l)) ∧
      (1 - u) * (Wx (finProdFinEquiv.symm q).1 * (x (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2 *
          y (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2)) - 10 ^ 20 * etaMin / 2
        ≤ (Float64Val.val (a i q)) * (Float64Val.val (b q l)) := by
    intro q
    obtain ⟨ν, s, hq⟩ : ∃ ν s, finProdFinEquiv.symm q = (ν, s) := ⟨_, _, rfl⟩
    have av := af q
    have bv := bf q
    rw [ea, hq] at av
    rw [eb, hq] at bv
    have a0 := val0 (na q) (af q)
    have b0 := val0 (nb q) (bf q)
    refine ⟨mul_nonneg a0 b0, ?_⟩
    rw [ea, eb, hq]
    dsimp only
    have args := mul_rn_isFin_args M av
    have cu := ((upper_end.contract M _ _ (xe ν s)).2.1 args.1).1
    have wu := ((upper_end.contract M _ _ (we ν)).2.1 args.2).1
    have vu := ((upper_end.contract M _ _ (ye ν s)).2.1 bv).1
    rw [max_eq_left (x0 ν s)] at cu
    rw [max_eq_left (W0 ν)] at wu
    rw [max_eq_left (y0 ν s)] at vu
    have t := mul_lo M (ncurl i ν s) (nw ν) av
    have T0 : 0 ≤ (M.mul_rn (upper_end M (curl i ν s)) (upper_end M (W ν))).val :=
      val0 (nonNegOrInf_mul_rn M (ncurl i ν s) (nw ν)) av
    have h1 := mul_le_mul cu wu (W0 ν) (le_trans (x0 ν s) cu)
    have h2 : (1 - u) * (x ν s * Wx ν) - etaMin / 2
        ≤ (M.mul_rn (upper_end M (curl i ν s)) (upper_end M (W ν))).val := by
      have := mul_le_mul_of_nonneg_left h1 w0
      linarith
    have h3 := mul_le_mul_of_nonneg_left vu T0
    have h4 := mul_le_mul_of_nonneg_right h2 (y0 ν s)
    have h5 := mul_le_mul_of_nonneg_left (yb ν s) (show 0 ≤ etaMin / 2 by linarith)
    have e3 : (1 - u) * (Wx ν * (x ν s * y ν s)) = (1 - u) * (x ν s * Wx ν) * y ν s := by ring
    linarith
  set S := ∑ ν, Wx ν * ∑ s, x ν s * y ν s with hS
  have reindex : ∑ q : Fin (m * ns), Wx (finProdFinEquiv.symm q).1 *
      (x (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2 * y (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2)
      = S := by
    rw [Equiv.sum_comp finProdFinEquiv.symm (fun p : Fin m × Fin ns => Wx p.1 * (x p.1 p.2 * y p.1 p.2)),
      Fintype.sum_prod_type, hS]
    refine Finset.sum_congr rfl fun ν _ => ?_
    dsimp only
    rw [Finset.mul_sum]
  set T := ∑ q, (Float64Val.val (a i q)) * (Float64Val.val (b q l)) with hT
  have T0 : 0 ≤ T := Finset.sum_nonneg fun q _ => (term q).1
  have Tlo : (1 - u) * S - ((m * ns : ℕ) : ℝ) * (10 ^ 20 * etaMin / 2) ≤ T := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun q _ => (term q).2
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, reindex, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h
    exact h
  have Tabs : ∑ q, |(Float64Val.val (a i q)) * (Float64Val.val (b q l))| = T :=
    Finset.sum_congr rfl fun q _ => abs_of_nonneg (term q).1
  rw [Tabs] at perr
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ((m * ns : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hN] at perr Tlo ⊢
  have N0 : 0 ≤ N := by rw [hN]; exact Nat.cast_nonneg _
  have N7 : N ≤ 5 * 10 ^ 7 := by rw [hN]; exact_mod_cast N5
  have Nu : N * u ≤ 1 / 10 ^ 8 := by
    have := mul_le_mul_of_nonneg_right N7 u0
    refine this.trans ?_
    unfold u; norm_num
  have den : 0 < 1 - N * u := by linarith
  have gam : arith.fma_products.gamma (m * ns) ≤ (N + 1) * u := by
    unfold arith.fma_products.gamma
    rw [← hN, div_le_iff₀ den]
    have h : (N + 1) * (N * u) ≤ 1 := by
      have := mul_le_mul (show N + 1 ≤ 5 * 10 ^ 7 + 1 by linarith) Nu (mul_nonneg N0 u0) (by positivity)
      exact this.trans (by norm_num)
    have := mul_le_mul_of_nonneg_right h u0
    linarith
  have g1 : 0 ≤ 1 - (N + 1) * u := by
    have : u ≤ 1 / 1000 := by unfold u; norm_num
    linarith
  have Plo : (1 - (N + 1) * u) * ((1 - u) * S) - N * (10 ^ 20 * etaMin / 2 + 2 * etaMin)
      ≤ (Float64Val.val (P i l)) := by
    have h1 := (abs_le.1 perr).1
    have h2 := mul_le_mul_of_nonneg_right gam T0
    have h3 := mul_le_mul_of_nonneg_left Tlo g1
    have h4 : (1 - (N + 1) * u) * (N * (10 ^ 20 * etaMin / 2)) ≤ N * (10 ^ 20 * etaMin / 2) := by
      have := mul_le_mul_of_nonneg_right (show 1 - (N + 1) * u ≤ 1 by
        have := mul_nonneg (show 0 ≤ N + 1 by linarith) u0; linarith)
        (show 0 ≤ N * (10 ^ 20 * etaMin / 2) by positivity)
      linarith
    linarith
  have P0 : 0 ≤ (Float64Val.val (P i l)) := val0 Pnn Pf
  have nsR : (0 : ℝ) < ns := by exact_mod_cast ns0
  have ns1 : (1 : ℝ) ≤ ns := by exact_mod_cast ns0
  have mR : (1 : ℝ) ≤ m := by exact_mod_cast m0
  have Nm : N = m * ns := by rw [hN]; push_cast; ring
  have d0 : 0 ≤ 1 - 2 * u - u ^ 2 := by unfold u; norm_num
  have d1 : 1 - 2 * u - u ^ 2 ≤ 1 := by
    have := sq_nonneg u; linarith
  have Dlo : (1 - 2 * u - u ^ 2) * (Float64Val.val (P i l) / ns) - etaMin ≤ D.val := by
    have h := (abs_le.1 Derr).1
    rw [abs_of_nonneg (div_nonneg P0 nsR.le)] at h
    linarith
  have Qlo : (1 - (N + 1) * u) * ((1 - u) * (S / ns)) - (m : ℝ) * (10 ^ 20 * etaMin / 2 + 2 * etaMin)
      ≤ (Float64Val.val (P i l)) / ns := by
    rw [le_div_iff₀ nsR]
    refine le_trans (le_of_eq ?_) Plo
    rw [Nm]
    field_simp
  have h1 := mul_le_mul_of_nonneg_left Qlo d0
  have h2 : (1 - 2 * u - u ^ 2) * ((m : ℝ) * (10 ^ 20 * etaMin / 2 + 2 * etaMin))
      ≤ (m : ℝ) * (10 ^ 20 * etaMin / 2 + 2 * etaMin) := by
    have := mul_le_mul_of_nonneg_right d1 (show 0 ≤ (m : ℝ) * (10 ^ 20 * etaMin / 2 + 2 * etaMin) by positivity)
    linarith
  have h3 : (m : ℝ) * (10 ^ 20 * etaMin / 2 + 2 * etaMin) + etaMin ≤ (m : ℝ) * 10 ^ 20 * etaMin := by
    have := mul_le_mul_of_nonneg_right mR e0.le
    have me : 0 ≤ (m : ℝ) * etaMin := by positivity
    linarith
  have e3 : (1 - u) * (1 - (N + 1) * u) * (1 - 2 * u - u ^ 2) * (S / ns)
      = (1 - 2 * u - u ^ 2) * ((1 - (N + 1) * u) * ((1 - u) * (S / ns))) := by ring
  linarith

/-- `cell_quadratic`. `B` is the matrix `bound` of pass Q; `e_curl`, `e_cross` are error lengths of one row of
`curl_mid` and of `cross_mid` in one block.

(A) Each entry of `B` is `≥ 0`, `+∞` or not a number. If it is finite, then for all exact numbers that the balls of the
weights, of `|ω_i|²` and of `|U_l|²` enclose, with `W⁺ ≥ 0`, `|ω_i|², |U_l|² ≥ 0` and `|U_l|² ≤ 10²⁰`:
`B_il ≥ (1 − (C + c + 4) u) Σ_nodes W⁺ · mean of |ω_i|² |U_l|² − 10²⁰·2⁻¹⁰⁷³·(number of nodes)`, where `C` bounds the
number of samples in a block (line 718) and `c` is the number of blocks.

(B), (C) The error length is `≥ 0`, `+∞` or not a number. If it is finite, so are the low words and radii, and then
for exact numbers `F` in the balls with finite high words `h`: `|h − F| ≤ (1 + 2·10⁻⁸) err + 10⁻¹⁵⁷` in Euclidean
length. This is what `add_pairing.contract` asks of its rows. -/
theorem cell_quadratic.contract (M M0 : ArithModel) (lastError : List Bool → Prog ℤ) {Bk k ns C : ℕ}
    {size : Fin Bk → ℕ} {w : (b : Fin Bk) → Fin (size b) → RealBall}
    {curl vel : (b : Fin Bk) → Fin k → Fin (size b) → Fin ns → RealBall} {B : Fin k → Fin k → Float64Val}
    (result : B ∈ cell_quadratic M M0 lastError w curl vel)
    (last_reported : ∀ l s, s ∈ lastError (l ++ [false]) → s ≠ 0)
    (kept : ∀ s, s ∈ lastError [false, true] → s ≠ 0)
    (ns0 : 0 < ns) (block : ∀ b, 0 < size b ∧ size b * ns ≤ C) (C5 : C ≤ 5 * 10 ^ 7) (few : Bk ≤ 10 ^ 9)
    (ncurl : ∀ b i ν s, NonNegOrInf (upper_end M (curl b i ν s)))
    (nvel : ∀ b l ν s, NonNegOrInf (upper_end M (vel b l ν s))) (nw : ∀ b ν, NonNegOrInf (upper_end M (w b ν)))
    {m : ℕ} {curl_balls : Fin 3 → Fin m → Fin ns → RealBall} {e_curl : Float64Val}
    (curl_result : e_curl ∈ cell_quadratic.curl_error M curl_balls)
    {N : ℕ} {cross_balls : Fin N → RealBall} {e_cross : Float64Val}
    (cross_result : e_cross ∈ cell_quadratic.cross_error M cross_balls)
    (m0 : 0 < m) (curl_len : 3 * (m * ns) ≤ 2 * 10 ^ 8) (cross_len : N ≤ 2 * 10 ^ 8) :
    (∀ i l, NonNegOrInf (B i l) ∧ ((B i l).IsFin →
      ∀ (x y : (b : Fin Bk) → Fin (size b) → Fin ns → ℝ) (W : (b : Fin Bk) → Fin (size b) → ℝ),
        (∀ b ν s, Encloses (curl b i ν s) (x b ν s)) → (∀ b ν s, Encloses (vel b l ν s) (y b ν s)) →
        (∀ b ν, Encloses (w b ν) (W b ν)) → (∀ b ν, 0 ≤ W b ν) → (∀ b ν s, 0 ≤ x b ν s) →
        (∀ b ν s, 0 ≤ y b ν s) → (∀ b ν s, y b ν s ≤ 10 ^ 20) →
        (1 - ((C : ℝ) + Bk + 4) * u) * (∑ b, ∑ ν, W b ν * ((∑ s, x b ν s * y b ν s) / ns))
          - 10 ^ 20 * 2 ^ (-1073 : ℤ) * ((∑ b, size b : ℕ) : ℝ) ≤ (B i l).val)) ∧
    (NonNegOrInf e_curl ∧ (e_curl.IsFin →
      (∀ c ν s, (curl_balls c ν s).lo.IsFin ∧ (curl_balls c ν s).rad.IsFin) ∧
      ∀ F : Fin 3 → Fin m → Fin ns → ℝ, (∀ c ν s, Encloses (curl_balls c ν s) (F c ν s)) →
        (∀ c ν s, (curl_balls c ν s).hi.IsFin) →
        l2 (fun p : Fin 3 × Fin m × Fin ns => (curl_balls p.1 p.2.1 p.2.2).hi.val - F p.1 p.2.1 p.2.2)
          ≤ (1 + 2 / 10 ^ 8) * e_curl.val + 1 / 10 ^ 157)) ∧
    (NonNegOrInf e_cross ∧ (e_cross.IsFin →
      (∀ q, (cross_balls q).lo.IsFin ∧ (cross_balls q).rad.IsFin) ∧
      ∀ F : Fin N → ℝ, (∀ q, Encloses (cross_balls q) (F q)) → (∀ q, (cross_balls q).hi.IsFin) →
        l2 (fun q => (cross_balls q).hi.val - F q) ≤ (1 + 2 / 10 ^ 8) * e_cross.val + 1 / 10 ^ 157)) := by
  have u0 := u_nonneg
  have e0 := etaMin_pos
  have w0 : 0 ≤ 1 - u := one_sub_u_nonneg
  -- the square root of the sum of squares, against the exact distance
  have finish : ∀ {ι : Type} [Fintype ι] (hi lo rad : ι → Float64Val) (total : Float64Val) (lv : ℕ) (z : ℝ),
      Acc M lv z (∑ q, (M.add_rn (lo q).abs (rad q)).val ^ 2) total → 0 ≤ z → z ≤ 10 ^ 8 → lv ≤ 2 * 10 ^ 8 →
      (total.IsFin → ∀ q, (M.add_rn (lo q).abs (rad q)).IsFin) →
      NonNegOrInf (M.sqrt_rn total) ∧ ((M.sqrt_rn total).IsFin → (∀ q, (lo q).IsFin ∧ (rad q).IsFin) ∧
        ∀ F : ι → ℝ, (∀ q, |(hi q).val - F q| ≤ |(lo q).val| + (rad q).val) →
          l2 (fun q => (hi q).val - F q) ≤ (1 + 2 / 10 ^ 8) * (M.sqrt_rn total).val + 1 / 10 ^ 157) := by
    intro ι _ hi lo rad total lv z acc z0 z9 lv7 parts
    refine ⟨sqrt_nni M total, fun f => ?_⟩
    have tf := (sqrt_rn_isFin_args M f).1
    have addf := parts tf
    refine ⟨fun q => ⟨isFin_abs_iff.1 (add_rn_isFin_args M (addf q)).1, (add_rn_isFin_args M (addf q)).2⟩,
      fun F close => ?_⟩
    set X := ∑ q, (M.add_rn (lo q).abs (rad q)).val ^ 2 with hX
    have X0 : 0 ≤ X := Finset.sum_nonneg fun _ _ => sq_nonneg _
    obtain ⟨α, hα⟩ : ∃ α : ℝ, α = (lv : ℝ) * u := ⟨_, rfl⟩
    have α0 : 0 ≤ α := by rw [hα]; exact mul_nonneg (Nat.cast_nonneg _) u0
    have α1 : α ≤ 223 / 10 ^ 10 := by
      have : (lv : ℝ) ≤ 2 * 10 ^ 8 := by exact_mod_cast lv7
      rw [hα]
      refine (mul_le_mul_of_nonneg_right this u0).trans ?_
      unfold u; norm_num
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 + α / 2 + α ^ 2 := ⟨_, rfl⟩
    have c0 : 0 ≤ c := by rw [hc]; positivity
    have αs : α ^ 2 ≤ 5 / 10 ^ 16 := by
      have := pow_le_pow_left₀ α0 α1 2
      exact this.trans (by norm_num)
    have cle : c ≤ 1 + 112 / 10 ^ 10 := by
      have e : (1 : ℝ) + 223 / 10 ^ 10 / 2 + 5 / 10 ^ 16 ≤ 1 + 112 / 10 ^ 10 := by norm_num
      rw [hc]; linarith
    have root : Real.sqrt X ≤ c * Real.sqrt total.val + 101 / 100 * Real.sqrt (z * etaMin) := by
      have s0' : 0 ≤ total.val := acc.1.2 tf
      have zη : 0 ≤ z * etaMin := mul_nonneg z0 e0.le
      have a1 : 0 ≤ 1 - α := by
        have : (223 : ℝ) / 10 ^ 10 ≤ 1 := by norm_num
        linarith
      have low : (1 - α) * X ≤ total.val + z * etaMin := by
        have h1 := acc.2 tf
        have h2 := mul_le_mul_of_nonneg_right (bernoulli_one_sub_u lv) X0
        rw [← hα] at h2
        linarith
      have h3 : Real.sqrt (1 - α) * Real.sqrt X ≤ Real.sqrt total.val + Real.sqrt (z * etaMin) := by
        rw [← Real.sqrt_mul a1]
        refine (Real.sqrt_le_sqrt low).trans ?_
        rw [Real.sqrt_le_left (by positivity)]
        have p := mul_nonneg (Real.sqrt_nonneg total.val) (Real.sqrt_nonneg (z * etaMin))
        have q1 := Real.sq_sqrt s0'
        have q2 := Real.sq_sqrt zη
        linear_combination 2 * p + (-1 : ℝ) * q1 + (-1 : ℝ) * q2
      have h4 : 1 ≤ c * Real.sqrt (1 - α) := by
        have sq : 1 ≤ (c * Real.sqrt (1 - α)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt a1]
          have e : c ^ 2 * (1 - α) = 1 + (5 / 4 * α ^ 2 - 5 / 4 * α ^ 3 - α ^ 5) := by rw [hc]; ring
          have α2 : α ≤ 1 / 10 := by
            have : (223 : ℝ) / 10 ^ 10 ≤ 1 / 10 := by norm_num
            linarith
          have h5 : α ^ 3 ≤ α ^ 2 * (1 / 10) := by
            have := mul_le_mul_of_nonneg_left α2 (sq_nonneg α)
            linear_combination this
          have h6 : α ^ 5 ≤ α ^ 2 * (1 / 10) := by
            have h7 : α ^ 3 ≤ 1 / 10 := by
              have := pow_le_pow_left₀ α0 α2 3
              exact this.trans (by norm_num)
            have := mul_le_mul_of_nonneg_left h7 (sq_nonneg α)
            linear_combination this
          have := sq_nonneg α
          linarith
        have p : 0 ≤ c * Real.sqrt (1 - α) := mul_nonneg c0 (Real.sqrt_nonneg _)
        exact (one_le_sq_iff₀ p).1 sq
      have h8 := mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg X)
      have h9 := mul_le_mul_of_nonneg_left h3 c0
      have h10 := mul_le_mul_of_nonneg_right (show c ≤ 101 / 100 by
        have : (1 : ℝ) + 112 / 10 ^ 10 ≤ 101 / 100 := by norm_num
        linarith) (Real.sqrt_nonneg (z * etaMin))
      linear_combination h8 + h9 + h10
    have u1 : u ≤ 1 / 10 ^ 15 := by unfold u; norm_num
    have dist : l2 (fun q => (hi q).val - F q) * (1 - u) ≤ Real.sqrt X := by
      have h : ∀ q, |((hi q).val - F q) * (1 - u)| ≤ (M.add_rn (lo q).abs (rad q)).val := by
        intro q
        have af := add_rn_isFin_args M (addf q)
        have lof : (lo q).IsFin := isFin_abs_iff.1 af.1
        have h1 := mul_le_mul_of_nonneg_left (close q) w0
        have h2 := rn_add_ge M (isFloat64Unbounded_val af.1) (isFloat64Unbounded_val af.2)
        rw [← add_rn_val M (addf q), val_abs] at h2
        rw [abs_mul, abs_of_nonneg w0, mul_comm]
        refine h1.trans (h2 ?_)
        exact (abs_nonneg _).trans (close q)
      have := l2_mono h
      have e : l2 (fun q => ((hi q).val - F q) * (1 - u)) = l2 (fun q => (hi q).val - F q) * (1 - u) := by
        have c : (fun q => ((hi q).val - F q) * (1 - u)) = fun q => (1 - u) * ((hi q).val - F q) := by
          funext q; ring
        rw [c, l2_const_mul w0, mul_comm]
      rw [e] at this
      exact this
    have s0 : 0 ≤ total.val := acc.1.2 tf
    have sq0 := Real.sqrt_nonneg total.val
    have sv := sqrt_rn_val M f
    have rt := (abs_le.1 (abs_rn_sub_le M (Real.sqrt total.val))).1
    rw [abs_of_nonneg sq0, ← sv] at rt
    have small : Real.sqrt (z * etaMin) ≤ 9 / 10 ^ 158 := by
      rw [Real.sqrt_le_left (by positivity)]
      have h1 := mul_le_mul z9 (show etaMin ≤ (2 : ℝ) ^ (-1074 : ℤ) from le_rfl) e0.le (by positivity)
      refine h1.trans ?_
      have h2 : (2 : ℝ) ^ (-1074 : ℤ) ≤ 1 / 2 ^ 34 * (1 / 10 ^ 156 * (1 / 10 ^ 156)) := by
        have e : (1 : ℝ) / 2 ^ 34 * (1 / 10 ^ 156 * (1 / 10 ^ 156)) = 1 / (2 ^ 34 * (10 ^ 156 * 10 ^ 156)) := by
          rw [one_div_mul_one_div, one_div_mul_one_div]
        have h : (2 : ℝ) ^ 34 * (10 ^ 156 * 10 ^ 156) ≤ 2 ^ 1074 := by
          have h5 : (10 : ℝ) ^ 156 * 10 ^ 156 ≤ 2 ^ 1040 := by
            calc (10 : ℝ) ^ 156 * 10 ^ 156 = (10 ^ 3) ^ 104 := by rw [← pow_add, ← pow_mul]
              _ ≤ (2 ^ 10) ^ 104 := pow_le_pow_left₀ (by positivity) (by norm_num) _
              _ = 2 ^ 1040 := by rw [← pow_mul]
          have h6 := mul_le_mul_of_nonneg_left h5 (show (0 : ℝ) ≤ 2 ^ 34 by positivity)
          refine h6.trans (le_of_eq ?_)
          rw [← pow_add]
        rw [e, zpow_neg, ← one_div]
        exact one_div_le_one_div_of_le (by positivity) h
      have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 10 ^ 8 by positivity)
      refine h3.trans ?_
      have e1 : (9 / 10 ^ 158 : ℝ) ^ 2 = 81 / 10 ^ 4 * (1 / 10 ^ 156 * (1 / 10 ^ 156)) := by
        have p : (10 : ℝ) ^ 158 = 10 ^ 156 * 10 ^ 2 := by rw [← pow_add]
        rw [p]
        ring
      rw [e1, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have c1 : c ≤ (1 + 2 / 10 ^ 8) * (1 - u) * (1 - u) := by
      have h2 : (1 : ℝ) + 112 / 10 ^ 10 ≤ (1 + 2 / 10 ^ 8) * (1 - 1 / 10 ^ 15) * (1 - 1 / 10 ^ 15) := by norm_num
      have h3 : (1 - 1 / 10 ^ 15 : ℝ) ≤ 1 - u := by linarith
      have h4 := mul_le_mul (mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 1 + 2 / 10 ^ 8 by positivity)) h3
        (by norm_num) (mul_nonneg (by positivity) w0)
      linarith
    set L := l2 (fun q => (hi q).val - F q) with hL
    set s := Real.sqrt total.val with hs
    set E := (M.sqrt_rn total).val with hE
    have er : (1 - u) * s - etaMin / 2 ≤ E := by linarith
    have η : etaMin ≤ 1 / 10 ^ 200 := eta200
    have δ : (102 : ℝ) / 100 * (9 / 10 ^ 158) + 1 / 10 ^ 200 ≤ 1 / 10 ^ 157 * (1 - 1 / 10 ^ 15) * (1 - 1 / 10 ^ 15) := by
      norm_num
    have key : L * (1 - u) * (1 - u) ≤ ((1 + 2 / 10 ^ 8) * E + 1 / 10 ^ 157) * (1 - u) * (1 - u) := by
      have h1 := mul_le_mul_of_nonneg_right (dist.trans root) w0
      have E0 : 0 ≤ E := (sqrt_nni M total).2 f
      have h2 := mul_le_mul_of_nonneg_left (show (1 - u) * s ≤ E + etaMin / 2 by linarith) c0
      have h3 := mul_le_mul_of_nonneg_right c1 E0
      have h4 : c * (etaMin / 2) ≤ 1 / 10 ^ 200 := by
        have c2 : c ≤ 2 := by
          have : (1 : ℝ) + 112 / 10 ^ 10 ≤ 2 := by norm_num
          linarith
        have := mul_le_mul_of_nonneg_right c2 (show 0 ≤ etaMin / 2 by linarith)
        linarith
      have split : (c * s + 101 / 100 * Real.sqrt (z * etaMin)) * (1 - u)
          = c * ((1 - u) * s) + 101 / 100 * Real.sqrt (z * etaMin) * (1 - u) := by ring
      have h5 : 101 / 100 * Real.sqrt (z * etaMin) * (1 - u) ≤ 101 / 100 * (9 / 10 ^ 158) := by
        have h6 := mul_le_mul_of_nonneg_left (show 1 - u ≤ 1 by linarith)
          (show 0 ≤ 101 / 100 * Real.sqrt (z * etaMin) by positivity)
        have h7 := mul_le_mul_of_nonneg_left small (show (0 : ℝ) ≤ 101 / 100 by positivity)
        linarith
      have h8 : (1 : ℝ) / 10 ^ 157 * (1 - 1 / 10 ^ 15) * (1 - 1 / 10 ^ 15) ≤ 1 / 10 ^ 157 * (1 - u) * (1 - u) := by
        have h9 : (1 - 1 / 10 ^ 15 : ℝ) ≤ 1 - u := by linarith
        exact mul_le_mul (mul_le_mul_of_nonneg_left h9 (by positivity)) h9 (by norm_num)
          (mul_nonneg (by positivity) w0)
      have h10 : (101 : ℝ) / 100 * (9 / 10 ^ 158) ≤ 102 / 100 * (9 / 10 ^ 158) := by norm_num
      linarith
    exact le_of_mul_le_mul_right (le_of_mul_le_mul_right key (by linarith [show u ≤ 1 / 1000 by unfold u; norm_num]))
      (by linarith [show u ≤ 1 / 1000 by unfold u; norm_num])
  have close : ∀ (b : RealBall) (x : ℝ), Encloses b x → b.hi.IsFin → b.lo.IsFin → b.rad.IsFin →
      |b.hi.val - x| ≤ |b.lo.val| + b.rad.val := by
    intro b x h hf lf rf
    have e := (h.finite rf hf).2.2
    have t := abs_sub_abs_le_abs_sub (b.hi.val - x) (-b.lo.val)
    rw [abs_neg] at t
    have e2 : b.hi.val - x - -b.lo.val = -(x - (b.hi.val + b.lo.val)) := by ring
    rw [e2, abs_neg] at t
    linarith
  refine ⟨fun i l => ?_, ?_, ?_⟩
  · -- the matrix
    rw [cell_quadratic_def] at result
    let A : Fin Bk → ℝ → Prop := fun _ _ => True
    have inv : NonNegOrInf (B i l) ∧ ((B i l).IsFin →
        ∀ (x y : (b : Fin Bk) → Fin (size b) → Fin ns → ℝ) (W : (b : Fin Bk) → Fin (size b) → ℝ),
          (∀ b ν s, Encloses (curl b i ν s) (x b ν s)) → (∀ b ν s, Encloses (vel b l ν s) (y b ν s)) →
          (∀ b ν, Encloses (w b ν) (W b ν)) → (∀ b ν, 0 ≤ W b ν) → (∀ b ν s, 0 ≤ x b ν s) →
          (∀ b ν s, 0 ≤ y b ν s) → (∀ b ν s, y b ν s ≤ 10 ^ 20) →
          (1 - u) ^ (List.finRange Bk).length * ((List.finRange Bk).map fun b =>
              (1 - u) * (1 - 2 * u - u ^ 2) * (1 - ((C : ℝ) + 1) * u) *
                ((∑ ν, W b ν * ∑ s, x b ν s * y b ν s) / ns)).sum
            - ((List.finRange Bk).map fun b => (size b : ℝ) * 10 ^ 20 * etaMin).sum ≤ (B i l).val) := by
      refine Prog.foldlM_inv (fun l₁ t => NonNegOrInf (t i l) ∧ ((t i l).IsFin →
        ∀ (x y : (b : Fin Bk) → Fin (size b) → Fin ns → ℝ) (W : (b : Fin Bk) → Fin (size b) → ℝ),
          (∀ b ν s, Encloses (curl b i ν s) (x b ν s)) → (∀ b ν s, Encloses (vel b l ν s) (y b ν s)) →
          (∀ b ν, Encloses (w b ν) (W b ν)) → (∀ b ν, 0 ≤ W b ν) → (∀ b ν s, 0 ≤ x b ν s) →
          (∀ b ν s, 0 ≤ y b ν s) → (∀ b ν s, y b ν s ≤ 10 ^ 20) →
          (1 - u) ^ l₁.length * (l₁.map fun b => (1 - u) * (1 - 2 * u - u ^ 2) * (1 - ((C : ℝ) + 1) * u) *
              ((∑ ν, W b ν * ∑ s, x b ν s * y b ν s) / ns)).sum
            - (l₁.map fun b => (size b : ℝ) * 10 ^ 20 * etaMin).sum ≤ (t i l).val))
        (List.finRange Bk) _ B ?_ ?_ result
      · intro l₁ b l₂ t t' _ hI ht'
        simp only [Prog.mem_bind, Prog.mem_each, Prog.mem_pure] at ht'
        obtain ⟨P, hP, D, hD, rfl⟩ := ht'
        have blk := quad_block M M0 lastError hP last_reported kept (block b).1 ns0 ((block b).2.trans C5)
          (curl b) (vel b) (w b) i l (fun q => rfl) (fun q => rfl) (hD i l) (ncurl b) (nvel b) (nw b)
        refine ⟨nonNegOrInf_add_rn M hI.1 blk.1, fun f x y W xe ye we W0 x0 y0 yb => ?_⟩
        have args := add_rn_isFin_args M f
        have old := hI.2 args.1 x y W xe ye we W0 x0 y0 yb
        have new := blk.2 args.2 (x b) (y b) (W b) (xe b) (ye b) (we b) (W0 b) (x0 b) (y0 b) (yb b)
        have st := add_lo M hI.1 blk.1 f
        rw [List.length_append, List.length_singleton, List.map_append, List.map_append, List.sum_append,
          List.sum_append]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        set S := ∑ ν, W b ν * ∑ s, x b ν s * y b ν s with hS
        have S0 : 0 ≤ S / ns := div_nonneg (Finset.sum_nonneg fun ν _ => mul_nonneg (W0 b ν)
          (Finset.sum_nonneg fun s _ => mul_nonneg (x0 b ν s) (y0 b ν s))) (Nat.cast_nonneg _)
        set F := (l₁.map fun b => (1 - u) * (1 - 2 * u - u ^ 2) * (1 - ((C : ℝ) + 1) * u) *
          ((∑ ν, W b ν * ∑ s, x b ν s * y b ν s) / ns)).sum with hF
        set E := (l₁.map fun b => (size b : ℝ) * 10 ^ 20 * etaMin).sum with hE
        have E0 : 0 ≤ E := List.sum_nonneg fun z hz => by
          obtain ⟨c, -, rfl⟩ := List.mem_map.1 hz
          positivity
        have C1 : 0 ≤ 1 - ((C : ℝ) + 1) * u := by
          have : (C : ℝ) ≤ 5 * 10 ^ 7 := by exact_mod_cast C5
          have h := mul_le_mul_of_nonneg_right (show (C : ℝ) + 1 ≤ 5 * 10 ^ 7 + 1 by linarith) u0
          have c : (5 * 10 ^ 7 + 1) * u ≤ 1 := by unfold u; norm_num
          linarith
        have d0 : 0 ≤ 1 - 2 * u - u ^ 2 := by unfold u; norm_num
        set G := (1 - u) * (1 - 2 * u - u ^ 2) * (1 - ((C : ℝ) + 1) * u) * (S / ns) with hG
        have G0 : 0 ≤ G := by
          exact mul_nonneg (mul_nonneg (mul_nonneg w0 d0) C1) S0
        have Gle : G ≤ (1 - u) * (1 - (((size b * ns : ℕ) : ℝ) + 1) * u) * (1 - 2 * u - u ^ 2) * (S / ns) := by
          have h : (((size b * ns : ℕ) : ℝ)) ≤ C := by exact_mod_cast (block b).2
          have h2 : 1 - ((C : ℝ) + 1) * u ≤ 1 - (((size b * ns : ℕ) : ℝ) + 1) * u := by
            have := mul_le_mul_of_nonneg_right h u0
            linarith
          have h3 := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h2 (mul_nonneg w0 d0)) S0
          rw [hG]
          linear_combination h3
        have new' : G - (size b : ℝ) * 10 ^ 20 * etaMin ≤ (D i l).val := by linarith
        have sum := add_le_add old new'
        have h4 := mul_le_mul_of_nonneg_left sum w0
        have pw : (1 - u) ^ (l₁.length + 1) ≤ 1 - u := by
          rw [pow_succ]
          exact mul_le_of_le_one_left w0 (pow_le_one₀ w0 (by linarith))
        have h5 := mul_le_mul_of_nonneg_right pw G0
        have h6 : (1 - u) * (E + (size b : ℝ) * 10 ^ 20 * etaMin) ≤ E + (size b : ℝ) * 10 ^ 20 * etaMin := by
          have := mul_le_mul_of_nonneg_right (show 1 - u ≤ 1 by linarith)
            (show 0 ≤ E + (size b : ℝ) * 10 ^ 20 * etaMin by positivity)
          linarith
        have e3 : (1 - u) ^ (l₁.length + 1) * (F + G) = (1 - u) * ((1 - u) ^ l₁.length * F)
            + (1 - u) ^ (l₁.length + 1) * G := by rw [pow_succ]; ring
        linarith
      · refine ⟨nonNegOrInf_zero, fun _ x y W _ _ _ _ _ _ _ => ?_⟩
        simp [float64Zero, Float64Val.val]
    refine ⟨inv.1, fun f x y W xe ye we W0 x0 y0 yb => ?_⟩
    have h := inv.2 f x y W xe ye we W0 x0 y0 yb
    have toSum : ∀ g : Fin Bk → ℝ, ((List.finRange Bk).map g).sum = ∑ b, g b := fun g => by
      rw [Fin.sum_univ_def]
    rw [List.length_finRange, toSum, toSum, ← Finset.mul_sum] at h
    have inner : ∀ b, ∑ ν, W b ν * ((∑ s, x b ν s * y b ν s) / ns) = (∑ ν, W b ν * ∑ s, x b ν s * y b ν s) / ns := by
      intro b
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun ν _ => by ring
    simp only [inner]
    set Y := ∑ b, (∑ ν, W b ν * ∑ s, x b ν s * y b ν s) / ns with hY
    have Y0 : 0 ≤ Y := Finset.sum_nonneg fun b _ => div_nonneg (Finset.sum_nonneg fun ν _ => mul_nonneg (W0 b ν)
      (Finset.sum_nonneg fun s _ => mul_nonneg (x0 b ν s) (y0 b ν s))) (Nat.cast_nonneg _)
    have losses : ∑ b, (size b : ℝ) * 10 ^ 20 * etaMin ≤ 10 ^ 20 * 2 ^ (-1073 : ℤ) * ((∑ b, size b : ℕ) : ℝ) := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, Nat.cast_sum]
      have h2 : etaMin ≤ (2 : ℝ) ^ (-1073 : ℤ) := pow2_le (by norm_num)
      have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (∑ b, (size b : ℝ)) * 10 ^ 20 by positivity)
      linear_combination this
    have factor : 1 - ((C : ℝ) + Bk + 4) * u
        ≤ (1 - u) ^ Bk * ((1 - u) * (1 - 2 * u - u ^ 2) * (1 - ((C : ℝ) + 1) * u)) := by
      have bern := bernoulli_one_sub_u Bk
      have BkR : (Bk : ℝ) ≤ 10 ^ 9 := by exact_mod_cast few
      have CR : (C : ℝ) ≤ 5 * 10 ^ 7 := by exact_mod_cast C5
      have Bu : (Bk : ℝ) * u ≤ 1 / 1000 := by
        refine (mul_le_mul_of_nonneg_right BkR u0).trans ?_
        unfold u; norm_num
      have Cu : ((C : ℝ) + 1) * u ≤ 1 / 1000 := by
        refine (mul_le_mul_of_nonneg_right (show (C : ℝ) + 1 ≤ 5 * 10 ^ 7 + 1 by linarith) u0).trans ?_
        unfold u; norm_num
      have c3 : 1 - 3 * u ≤ (1 - u) * (1 - 2 * u - u ^ 2) := by
        have e : (1 - u) * (1 - 2 * u - u ^ 2) = 1 - 3 * u + (u ^ 2 + u ^ 3) := by ring
        have := pow_nonneg u0 3
        have := sq_nonneg u
        linarith
      have a0 : 0 ≤ 1 - 3 * u := by unfold u; norm_num
      have h1 : 1 - (3 + ((C : ℝ) + 1)) * u ≤ (1 - 3 * u) * (1 - ((C : ℝ) + 1) * u) := by
        have : 0 ≤ 3 * u * (((C : ℝ) + 1) * u) := by positivity
        linear_combination this
      have h2 := h1.trans (mul_le_mul_of_nonneg_right c3 (by linarith))
      have B0 : 0 ≤ 1 - (Bk : ℝ) * u := by linarith
      have h3 : 1 - ((C : ℝ) + Bk + 4) * u ≤ (1 - (Bk : ℝ) * u) * (1 - (3 + ((C : ℝ) + 1)) * u) := by
        have : 0 ≤ (Bk : ℝ) * u * ((3 + ((C : ℝ) + 1)) * u) := by positivity
        linear_combination this
      refine h3.trans ?_
      have h4 : 0 ≤ 1 - (3 + ((C : ℝ) + 1)) * u := by
        have : u ≤ 1 / 1000 := by unfold u; norm_num
        linarith
      exact mul_le_mul bern h2 h4 (pow_nonneg w0 _)
    have h7 := mul_le_mul_of_nonneg_right factor Y0
    linarith
  · -- the row of one tangent of `curl_mid`
    rw [cell_quadratic.curl_error_def] at curl_result
    simp only [Prog.mem_bind, Prog.mem_pure] at curl_result
    obtain ⟨total, htotal, rfl⟩ := curl_result
    let t : Fin 3 → Fin m → Fin ns → Float64Val :=
      fun c ν s => M.add_rn (curl_balls c ν s).lo.abs (curl_balls c ν s).rad
    have fold := acc_fold M (List.finRange 3) _ (ns + (m - 1)) (fun _ => ∑ _ν : Fin m, (ns : ℝ) / 2)
      (fun c => ∑ ν, ∑ s, (t c ν s).val ^ 2) (fun c => ∀ ν s, (t c ν s).IsFin) (fun _ => by positivity)
      (fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (fun acc c _ r hr => by
        simp only [Prog.mem_bind, Prog.mem_pure] at hr
        obtain ⟨q, hq, s, hs, rfl⟩ := hr
        have rs := fun ν => row_square.acc M hq ν
        have h := acc_sum M (m := ns) (z := fun _ => (ns : ℝ) / 2) (X := fun ν => ∑ s, (t c ν s).val ^ 2)
          hs (fun ν => (rs ν).1) (fun _ => by positivity)
        refine ⟨s, h.1, fun f ν k => ?_, rfl⟩
        exact (mul_rn_isFin_args M ((rs ν).2 (h.2 f ν) k)).1) htotal
    have nsum : ((List.finRange 3).map fun c => ∑ ν, ∑ s, (t c ν s).val ^ 2).sum
        = ∑ p : Fin 3 × Fin m × Fin ns, (t p.1 p.2.1 p.2.2).val ^ 2 := by
      rw [← Fin.sum_univ_def, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun c _ => (Fintype.sum_prod_type fun p : Fin m × Fin ns => (t c p.1 p.2).val ^ 2).symm
    have zsum : ((List.finRange 3).map fun _ => ∑ _ν : Fin m, (ns : ℝ) / 2).sum = 3 * ((m : ℝ) * ns) / 2 := by
      rw [← Fin.sum_univ_def]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    obtain ⟨acc, good⟩ := fold
    rw [nsum, zsum, List.length_finRange] at acc
    have mns : (m : ℝ) * ns ≤ 7 * 10 ^ 7 := by
      have h : 3 * ((m : ℝ) * ns) ≤ 2 * 10 ^ 8 := by exact_mod_cast curl_len
      linarith
    have lv : ns + (m - 1) + 3 ≤ 7 * 10 ^ 7 := by
      have h1 : ns + m ≤ m * ns + 1 := by
        obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le m0
        obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ns0
        ring_nf
        omega
      omega
    have res := finish (ι := Fin 3 × Fin m × Fin ns) (fun p => (curl_balls p.1 p.2.1 p.2.2).hi)
      (fun p => (curl_balls p.1 p.2.1 p.2.2).lo) (fun p => (curl_balls p.1 p.2.1 p.2.2).rad) total _ _ acc
      (by positivity) (by
        have h : 3 * ((m : ℝ) * ns) ≤ 2 * 10 ^ 8 := by exact_mod_cast curl_len
        linarith) (lv.trans (by norm_num)) (fun f p => good f p.1 (List.mem_finRange _) p.2.1 p.2.2)
    refine ⟨res.1, fun f => ?_⟩
    obtain ⟨parts, bound⟩ := res.2 f
    refine ⟨fun c ν s => parts (c, ν, s), fun F encl hif => bound (fun p => F p.1 p.2.1 p.2.2) fun p => ?_⟩
    exact close _ _ (encl _ _ _) (hif _ _ _) (parts p).1 (parts p).2
  · -- one row of `cross_mid`
    rw [cell_quadratic.cross_error_def] at cross_result
    simp only [Prog.mem_bind, Prog.mem_pure] at cross_result
    obtain ⟨q, hq, rfl⟩ := cross_result
    have rs := row_square.acc M hq 0
    have NR : (N : ℝ) ≤ 2 * 10 ^ 8 := by exact_mod_cast cross_len
    have res := finish (ι := Fin N) (fun i => (cross_balls i).hi) (fun i => (cross_balls i).lo)
      (fun i => (cross_balls i).rad) (q 0) N (N / 2) rs.1 (by positivity) (by linarith) cross_len
      (fun f i => (mul_rn_isFin_args M (rs.2 f i)).1)
    refine ⟨res.1, fun f => ?_⟩
    obtain ⟨parts, bound⟩ := res.2 f
    exact ⟨parts, fun F encl hif => bound F fun i => close _ _ (encl i) (hif i) (parts i).1 (parts i).2⟩

private lemma zeroBall_encloses : Encloses ⟨float64Zero, float64Zero, float64Zero⟩ (0 : ℝ) :=
  Encloses.of_finite trivial trivial trivial (by simp [float64Zero, Float64Val.val])
    (by simp [float64Zero, Float64Val.val])

private lemma nni_upper_zero (M : ArithModel) : NonNegOrInf (upper_end M ⟨float64Zero, float64Zero, float64Zero⟩) :=
  (upper_end.contract M _ 0 zeroBall_encloses).1

/-- The assumptions of `parseval_program.contract` can all hold. -/
example : ∃ (keys : Fin 1 → Label) (a : BallArr .complex (Fin 1 × Fin 1)) (c : Fin 1 → RealBall)
    (w : Fin 1 → RealBall), HalfList (List.ofFn keys) ∧ (∀ ν k, EnclosesC (a (ν, k)) 0) ∧
    (∀ k, Encloses (c k) ((keys k).mult : ℝ)) ∧ (∀ ν, Encloses (w ν) 0) := by
  have f0 : IsFloat64 (0 : ℝ) := by simpa using isFloat64_natCast (n := 0) (by norm_num)
  refine ⟨fun _ => 0, fun _ => ⟨float64Zero, float64Zero, float64Zero, float64Zero, float64Zero⟩,
    fun _ => ⟨float64One, float64Zero, float64Zero⟩, fun _ => ⟨float64Zero, float64Zero, float64Zero⟩,
    by simpa using halfList_zero, fun _ _ => ?_, fun _ => ?_, fun _ => zeroBall_encloses⟩
  · refine ⟨nonNegOrInf_zero, ?_⟩
    simp only [WideValidComplex, float64Zero]
    refine ⟨le_rfl, ?_, ?_, ?_⟩ <;> simp [partErrSq, WidePart, WideSizeCond, f0]
  · refine Encloses.of_finite trivial trivial trivial ?_ (by simp [float64One, float64Zero, Float64Val.val, Label.mult])
    simp only [float64Zero, Float64Val.val, abs_zero]
    exact mul_nonneg u_nonneg (abs_nonneg _)

/-- The assumptions of `cell_centre.contract` can all hold, with a rule for its third conclusion. -/
example : ∃ (K : List Label) (F : Fin 3 → BallArr .real ((Σ _b : Fin 1, Fin 1) × (Fin 1 × Fin 1)))
    (qb wt : BallArr .real ((Σ _b : Fin 1, Fin 1) × (Fin 1 × Fin 1))),
    (∀ ν s, Encloses (qb (ν, s)) 0) ∧ (∀ ν s, Encloses (wt (ν, s)) 0) ∧
    UpperRule (fun _ : Σ _b : Fin 1, Fin 1 => (0 : ℝ)) (fun _ => ()) (0 : MeasureTheory.Measure Unit)
      (fun _ => True) ∧ K.Nodup ∧ (∀ k ∈ K, 2 * |k.1| < ((1 : ℕ) : ℤ) ∧ 2 * |k.2| < ((1 : ℕ) : ℤ)) ∧
    (∀ c ν s, Encloses (F c (ν, s)) (modeSum K (fun _ => 0)
      (2 * Real.pi * (s.1 : ℕ) / ((1 : ℕ) : ℝ), 2 * Real.pi * (s.2 : ℕ) / ((1 : ℕ) : ℝ)))) := by
  refine ⟨[0], fun _ _ => (⟨float64Zero, float64Zero, float64Zero⟩ : RealBall),
    fun _ => ⟨float64Zero, float64Zero, float64Zero⟩, fun _ => ⟨float64Zero, float64Zero, float64Zero⟩,
    fun _ _ => zeroBall_encloses, fun _ _ => zeroBall_encloses,
    ⟨fun _ => le_rfl, fun G _ _ => ⟨MeasureTheory.integrable_zero_measure, by simp⟩⟩, List.nodup_singleton _,
    fun k hk => ?_, fun c ν s => ?_⟩
  · rw [List.mem_singleton.1 hk]; simp
  · have h : modeSum [0] (fun _ => 0)
        (2 * Real.pi * (s.1 : ℕ) / ((1 : ℕ) : ℝ), 2 * Real.pi * (s.2 : ℕ) / ((1 : ℕ) : ℝ)) = 0 := by
      simp [modeSum]
    rw [h]
    exact zeroBall_encloses

/-- The assumptions of `cell_quadratic.contract` can all hold. -/
example : ∃ (M M0 : ArithModel) (lastError : List Bool → Prog ℤ) (B : Fin 1 → Fin 1 → Float64Val)
    (e_curl e_cross : Float64Val),
    B ∈ cell_quadratic M M0 lastError (Bk := 1) (ns := 1) (size := fun _ => 1)
      (fun _ _ => ⟨float64Zero, float64Zero, float64Zero⟩) (fun _ _ _ _ => ⟨float64Zero, float64Zero, float64Zero⟩)
      (fun _ _ _ _ => ⟨float64Zero, float64Zero, float64Zero⟩) ∧
    (∀ l s, s ∈ lastError (l ++ [false]) → s ≠ 0) ∧ (∀ s, s ∈ lastError [false, true] → s ≠ 0) ∧
    e_curl ∈ cell_quadratic.curl_error M (m := 1) (ns := 1)
      (fun _ _ _ => ⟨float64Zero, float64Zero, float64Zero⟩) ∧
    e_cross ∈ cell_quadratic.cross_error M (N := 3) (fun _ => ⟨float64Zero, float64Zero, float64Zero⟩) ∧
    NonNegOrInf (upper_end M ⟨float64Zero, float64Zero, float64Zero⟩) := by
  obtain ⟨M⟩ := arith_exists
  let lastError : List Bool → Prog ℤ := fun l => if l = [true] ∨ l = [true, true] then pure 0 else pure 1
  have one : (0 : ℤ) ∈ lastError [true] := by simp [lastError]
  have two : (0 : ℤ) ∈ lastError [true, true] := by simp [lastError]
  obtain ⟨B, hB⟩ := cell_quadratic.exists_result M M (lastError := lastError) one two (Bk := 1) (ns := 1) (k := 1)
    (size := fun _ => 1) (fun _ _ => ⟨float64Zero, float64Zero, float64Zero⟩)
    (fun _ _ _ _ => ⟨float64Zero, float64Zero, float64Zero⟩)
    (fun _ _ _ _ => ⟨float64Zero, float64Zero, float64Zero⟩) (by decide)
  obtain ⟨e1, h1⟩ := cell_quadratic.curl_error.exists_result M (m := 1) (ns := 1)
    (fun _ _ _ => ⟨float64Zero, float64Zero, float64Zero⟩)
  obtain ⟨e2, h2⟩ := cell_quadratic.cross_error.exists_result M (N := 3)
    (fun _ => ⟨float64Zero, float64Zero, float64Zero⟩)
  refine ⟨M, M, lastError, B, e1, e2, hB, fun l s hs => ?_, fun s hs => ?_, h1, h2, nni_upper_zero M⟩
  · have h1 : l ++ [false] ≠ [true] := fun e => by
      have := congrArg (fun x => false ∈ x) e
      simp at this
    have h2 : l ++ [false] ≠ [true, true] := fun e => by
      have := congrArg (fun x => false ∈ x) e
      simp at this
    simp only [lastError, h1, h2, or_self, if_false, Prog.mem_pure] at hs
    omega
  · have h1 : ([false, true] : List Bool) ≠ [true] := by decide
    have h2 : ([false, true] : List Bool) ≠ [true, true] := by decide
    simp only [lastError, h1, h2, or_self, if_false, Prog.mem_pure] at hs
    omega

/-- The assumptions of `add_pairing.loss` can all hold. -/
example : ∃ (s : Unit → ℕ → Float64Val × Float64Val) (N : Unit → ℕ) (d loss : Unit → ℕ → ℝ),
    (∀ p, s p 0 = (float64Zero, float64Zero)) ∧
    (∀ p, ∀ t < N p, (s p (t + 1)).2.IsFin → (s p t).2.IsFin ∧
      ∀ S lam : ℝ, |S - (s p t).1.val| ≤ (1 - 3 / 10 ^ 7) * (s p t).2.val + lam →
        |S + d p t - (s p (t + 1)).1.val| ≤ (1 - 3 / 10 ^ 7) * (s p (t + 1)).2.val + lam + loss p t) ∧
    (∀ p, (s p (N p)).2.IsFin) ∧ (∑ p, (N p : ℝ)) * 10 ^ 98 ≤ 2 * 10 ^ 109 ∧
    (∀ p, ∀ t < N p, loss p t ≤ 7 * 10 ^ 98 / 10 ^ 157) ∧ (∀ p, 0 ≤ (s p (N p)).2.val) := by
  refine ⟨fun _ _ => (float64Zero, float64Zero), fun _ => 1, fun _ _ => 0, fun _ _ => 0, fun _ => rfl,
    fun _ _ _ _ => ⟨trivial, fun S lam h => ?_⟩, fun _ => trivial, by norm_num, fun _ _ _ => by positivity,
    fun _ => le_of_eq rfl⟩
  simpa using h

end orbit.box
