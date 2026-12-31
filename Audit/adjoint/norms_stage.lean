import Audit.adjoint.decimal_up
import Audit.Common.Assumptions
import NSOrbit.Statements.OutsideFactsV3
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# `adjoint/norms_stage.py`

Page: `norms_stage.md`. Here: `_decimal_up`, and the one step of `merge` that calculates (lines 124-135: the exact test
of κ, the row bound `g3` over the box, the decimals upwards).

Outside Lean: the stored parts are read and put side by side (lines 104-121), the tests of `norm_bounds` (line 123),
and the mathematics of `g3`: that a row entry bounds the norm `v_c(∇W_i)` of the page up to `4.5e-30`, that `far`
bounds the second difference up to `1e-21`, and the triangle inequality over the cells. The theorem takes numbers `v`
and `F` with these bounds.
-/

open NSOrbit NSOrbit.KitFloat Common
open NSOrbit.OutsideFactsV2 (leafPairs)
open NSOrbit.OutsideFactsV3 (IsMatmulRealResult)

namespace adjoint.norms_stage

/-- `adjoint.norms_stage._decimal_up`, lines 96-99. The text `inf` of a number that is too large gives no result. -/
noncomputable def _decimal_up (M : ArithModel) (a : Float64Val) : Prog ℚ := do
  Prog.require (a.IsFin ∧ 0 ≤ a.val)
  adjoint.decimal_up.written M a

/-- `_decimal_up`: a result means that `a` is finite and `≥ 0`; the fraction `D` is not below `a`, and `D > 0`. -/
theorem _decimal_up.contract (M : ArithModel) (a : Float64Val) (D : ℚ) (out : D ∈ _decimal_up M a) :
    a.IsFin ∧ 0 ≤ a.val ∧ a.val ≤ (D : ℝ) ∧ 0 < D := by
  obtain ⟨_, ⟨fa, a0⟩, out⟩ := out
  have b := (adjoint.decimal_up.written_bound M out).2 a0
  have u0 := u_nonneg
  have t : (0 : ℝ) < 1 / 10 ^ 300 / 4 := div_pos (one_div_pos.2 (pow_pos (by norm_num) _)) (by norm_num)
  have m : a.val ≤ (1 + 84 * u) * a.val := le_mul_of_one_le_left a0 (by linarith)
  refine ⟨fa, a0, by linarith, ?_⟩
  have : (0 : ℝ) < (D : ℝ) := lt_of_lt_of_le t (by linarith)
  exact_mod_cast this

/-- For a finite `a` in `[0, 2^1000]` there is a result. -/
theorem _decimal_up.exists_result (M : ArithModel) (a : Float64Val) (fa : a.IsFin) (a0 : 0 ≤ a.val)
    (size : a.val ≤ (2 : ℝ) ^ (1000 : ℤ)) : ∃ D, D ∈ _decimal_up M a := by
  obtain ⟨D, hD⟩ := adjoint.decimal_up.written.exists_result M fa (by rwa [abs_of_nonneg a0])
  exact ⟨D, (), ⟨fa, a0⟩, hD⟩

/-! ## Library steps of `merge` -/

/-- A power of NumPy with a positive exponent `p`, of an array entry or a single number (`Assumptions.md`, section 8,
L7): a finite result comes from a finite argument, and then its error is at most `1e-8` of the value, and `2^-1021` for
results near 0. Infinity and "not a number" are handed on. -/
def npPow (x : Float64Val) (p : ℝ) : Prog Float64Val :=
  Prog.any fun f => (NonNegOrInf x → NonNegOrInf f) ∧
    (f.IsFin → x.IsFin ∧ (0 ≤ x.val → |f.val - x.val ^ p| ≤ x.val ^ p / 10 ^ 8 + (2 : ℝ) ^ (-1021 : ℤ)))

theorem npPow.exists_result (M : ArithModel) (x : Float64Val) (p : ℝ) : ∃ f, f ∈ npPow x p := by
  by_cases h : x.IsFin ∧ 0 ≤ x.val
  · have y0 : 0 ≤ x.val ^ p := Real.rpow_nonneg h.2 p
    by_cases f : (lit M (x.val ^ p)).IsFin
    swap
    · exact ⟨.posInf, fun _ => by simp [NonNegOrInf, Float64Val.IsFin, Float64Val.val],
        fun c => absurd c (by simp [Float64Val.IsFin])⟩
    have v : (lit M (x.val ^ p)).val = M.rn (x.val ^ p) := roundRNVal_val M f
    refine ⟨lit M (x.val ^ p), fun _ => nonNegOrInf_of_fin f (by rw [v]; exact rn_nonneg M y0),
      fun _ => ⟨h.1, fun _ => ?_⟩⟩
    rw [v]
    refine (abs_rn_sub_le_of_nonneg M y0).trans (add_le_add ?_ ?_)
    · have : u ≤ 1 / 10 ^ 8 := by rw [u_eq]; norm_num
      exact (mul_le_mul_of_nonneg_right this y0).trans (le_of_eq (by ring))
    · rw [etaMin_eq]
      have a : (2 : ℝ) ^ (-1074 : ℤ) ≤ 2 ^ (-1021 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
      have b : (0 : ℝ) ≤ 2 ^ (-1074 : ℤ) := zpow_nonneg zero_le_two _
      linarith
  · by_cases f : x.IsFin
    · refine ⟨.nan, fun n => absurd (n.2 f) (fun c => h ⟨f, c⟩), fun c => absurd c (by simp [Float64Val.IsFin])⟩
    · exact ⟨x, id, fun c => absurd c f⟩

/-- `UP = 1 + 1e-9` (`adjoint/adjoint_defect.py:26`). -/
noncomputable def UP (M : ArithModel) : Float64Val := M.add_rn (lit M 1) (lit M (1 / 10 ^ 9))

/-- `r`, line 133: `float(radius[i]) * UP` for `i < k`, and `0.0` for `W^s`. -/
noncomputable def rowWeights (M : ArithModel) {k n2 : ℕ} (radius : Fin k → ℚ) : Fin (k + n2) → Float64Val :=
  Fin.append (fun i => M.mul_rn (lit M (radius i)) (UP M)) (fun _ => float64Zero)

/-- `4 * math.pi * (1 + 1e-6)`, line 134. -/
noncomputable def fourPi (M : ArithModel) : Float64Val :=
  M.mul_rn (M.mul_rn (lit M 4) (lit M Real.pi)) (M.add_rn (lit M 1) (lit M (1 / 10 ^ 6)))

/-- `a @ b` of NumPy for two vectors: a sum of products in some order, each product rounded on its own or fused with an
addition (`Assumptions.md`, sections 2 and 5). The empty sum is 0. -/
def dot (M : ArithModel) {N : ℕ} (a b : Fin N → Float64Val) : Prog Float64Val :=
  Prog.any fun r => IsMatmulRealResult M a b r ∨ (N = 0 ∧ r = float64Zero)

private lemma tree_exists : ∀ (l : List (Float64Val × Float64Val)), l ≠ [] → ∃ t : DotTree, leafPairs t = l := by
  intro l
  induction l with
  | nil => exact fun h => absurd rfl h
  | cons p l ih =>
    intro _
    by_cases hl : l = []
    · exact ⟨.prod p.1 p.2, by rw [hl]; rfl⟩
    obtain ⟨t, ht⟩ := ih hl
    exact ⟨.add (.prod p.1 p.2) t, by change [(p.1, p.2)] ++ leafPairs t = p :: l; rw [ht]; rfl⟩

/-- A product `@` has a result. -/
lemma dot.exists_result (M : ArithModel) {N : ℕ} (a b : Fin N → Float64Val) : ∃ r, r ∈ dot M a b := by
  rcases Nat.eq_zero_or_pos N with h | h
  · exact ⟨float64Zero, Or.inr ⟨h, rfl⟩⟩
  · obtain ⟨t, ht⟩ := tree_exists (List.ofFn fun i => (a i, b i)) (by rw [Ne, List.ofFn_eq_nil_iff]; omega)
    exact ⟨_, Or.inl ⟨t, ht ▸ List.Perm.refl _, rfl⟩⟩

/-- `adjoint.norms_stage.merge`, lines 122-137, one step. `rows` is `tangent_l3` (`n` busy cells, `k + n2` directions),
`far` and `y` are the entries of `norm_bounds`. The results are the decimals of the entries `y` and of `g3`.
The product `@` is `dot` (fused steps allowed), the sum of the cubes a sum in some order. -/
noncomputable def merge (M : ArithModel) {k n2 n : ℕ} {ι : Type} (radius dbeta : Fin k → ℚ) (kappaBound : ℚ)
    (rows : Fin n → Fin (k + n2) → Float64Val) (far : Float64Val) (y : ι → Float64Val) : Prog ((ι → ℚ) × ℚ) := do
  Prog.require (∑ i, |dbeta i| * radius i ≤ kappaBound)
  let z ← Prog.each fun c : Fin n => dot M (rows c) (rowWeights M radius)
  let cube ← Prog.each fun c : Fin n => npPow (z c) 3
  let S ← Assume.torch.sum M cube
  let g0 ← npPow (M.mul_rn (fourPi M) S) (lit M (1 / 3)).val
  let g3 := M.mul_rn (M.add_rn (M.mul_rn g0 (UP M)) far) (UP M)
  let entries ← Prog.each fun i => _decimal_up M (y i)
  let d ← _decimal_up M g3
  pure (entries, d)

/-! ## Constants -/

private lemma eta_small : etaMin ≤ (2 : ℝ) ^ (-1070 : ℤ) := by
  rw [etaMin_eq]; exact zpow_le_zpow_right₀ one_le_two (by norm_num)

private lemma one_le_om (M : ArithModel) (x : ℝ) (x0 : 0 ≤ x) (x1 : x ≤ 16) :
    (lit M x).IsFin ∧ (lit M x).val = M.rn x := by
  refine lit_val M ?_
  have h : (16 : ℝ) ≤ omegaMax := by
    have h := two_zpow_le_omegaMax (e := 4) (by norm_num)
    exact le_trans (by norm_num) h
  rw [abs_of_nonneg x0]; exact x1.trans h

/-- `UP` is finite, between `1 + 9e-10` and `2`. -/
private lemma UP_bounds (M : ArithModel) : (UP M).IsFin ∧ 1 + 9 / 10 ^ 10 ≤ (UP M).val := by
  have u0 := u_nonneg
  obtain ⟨f1, v1⟩ := one_le_om M 1 zero_le_one (by norm_num)
  obtain ⟨f2, v2⟩ := one_le_om M (1 / 10 ^ 9) (by norm_num) (by norm_num)
  rw [rn_one] at v1
  have low : 99 / 10 ^ 11 ≤ M.rn (1 / 10 ^ 9) := by
    have h := rn_ge M (x := 1 / 10 ^ 9) (by norm_num)
    have : etaMin ≤ 1 / 10 ^ 20 := eta_small.trans (by
      have : (2 : ℝ) ^ (-1070 : ℤ) ≤ 2 ^ (-100 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
      exact this.trans (by norm_num))
    have k : 99 / 10 ^ 11 + 1 / 10 ^ 20 ≤ (1 - u) * (1 / 10 ^ 9) := by rw [u_eq]; norm_num
    linarith
  have high : M.rn (1 / 10 ^ 9) ≤ 1 := by
    have one : IsFloat64Unbounded (1 : ℝ) := isFloat64Unbounded_one
    exact (le_abs_self _).trans (abs_rn_le_of_abs_le M one (by rw [abs_of_nonneg] <;> norm_num))
  have fin : (UP M).IsFin := by
    refine (add_rn_isFin_iff M).2 ⟨f1, f2, abs_rn_le_omegaMax M ?_⟩
    rw [v1, v2, abs_of_nonneg (by linarith)]
    have : (2 : ℝ) ≤ omegaMax := two_le_omegaMax
    linarith
  refine ⟨fin, ?_⟩
  unfold UP at fin ⊢
  have s := one_sub_mul_le_add_rn M fin (by rw [v1, v2]; linarith)
  rw [v1, v2] at s
  have k : 1 + 9 / 10 ^ 10 ≤ (1 - u) * (1 + 99 / 10 ^ 11) := by rw [u_eq]; norm_num
  have m := mul_le_mul_of_nonneg_left (show (1 : ℝ) + 99 / 10 ^ 11 ≤ 1 + M.rn (1 / 10 ^ 9) by linarith)
    (one_sub_u_nonneg)
  linarith

/-- A rounded product of two numbers `≥ 0` from their lower bounds. -/
private lemma mul_low (M : ArithModel) {a b : Float64Val} (f : (M.mul_rn a b).IsFin) {x y : ℝ} (x0 : 0 ≤ x)
    (y0 : 0 ≤ y) (ha : x ≤ a.val) (hb : y ≤ b.val) :
    0 ≤ (M.mul_rn a b).val ∧ (1 - u) * (x * y) - etaMin / 2 ≤ (M.mul_rn a b).val := by
  have p0 : 0 ≤ a.val * b.val := mul_nonneg (x0.trans ha) (y0.trans hb)
  rw [mul_rn_val M f]
  refine ⟨rn_nonneg M p0, le_trans (sub_le_sub_right ?_ _) (rn_ge M p0)⟩
  exact mul_le_mul_of_nonneg_left (mul_le_mul ha hb y0 (x0.trans ha)) one_sub_u_nonneg

/-- The factor `4 π (1 + 1e-6)` as it is held. -/
private lemma fourPi_bounds (M : ArithModel) (f : (fourPi M).IsFin) :
    4 * Real.pi * (1 + 9 / 10 ^ 7) ≤ (fourPi M).val := by
  have u0 := u_nonneg
  have u1 : (0 : ℝ) ≤ 1 - u := one_sub_u_nonneg
  have eta : etaMin ≤ 1 / 10 ^ 30 := eta_small.trans (by
    have : (2 : ℝ) ^ (-1070 : ℤ) ≤ 2 ^ (-100 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
    exact this.trans (by norm_num))
  have p3 := Real.pi_gt_three
  have p4 := Real.pi_le_four
  unfold fourPi at f ⊢
  obtain ⟨f4p, fs⟩ := mul_rn_isFin_args M f
  obtain ⟨f4, fp⟩ := mul_rn_isFin_args M f4p
  obtain ⟨f1, f6⟩ := add_rn_isFin_args M fs
  have four : (lit M 4).val = 4 := by
    rw [(one_le_om M 4 (by norm_num) (by norm_num)).2]
    exact rn_of_unbounded M (by
      have h := isFloat64Unbounded_zpow (e := 2) (by norm_num)
      rwa [show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num] at h)
  have pie : (1 - u) * Real.pi - etaMin / 2 ≤ (lit M Real.pi).val := by
    rw [(one_le_om M Real.pi Real.pi_pos.le (by linarith)).2]
    exact rn_ge M Real.pi_pos.le
  have one : (lit M 1).val = 1 := by
    rw [(one_le_om M 1 zero_le_one (by norm_num)).2, rn_one]
  have six : 99 / 10 ^ 8 ≤ (lit M (1 / 10 ^ 6)).val := by
    rw [(one_le_om M (1 / 10 ^ 6) (by norm_num) (by norm_num)).2]
    have h := rn_ge M (x := 1 / 10 ^ 6) (by norm_num)
    have k : 99 / 10 ^ 8 + 1 / 10 ^ 30 ≤ (1 - u) * (1 / 10 ^ 6) := by rw [u_eq]; norm_num
    linarith
  have s := one_sub_mul_le_add_rn M fs (by rw [one]; linarith)
  rw [one] at s
  have s' : 1 + 98 / 10 ^ 8 ≤ (M.add_rn (lit M 1) (lit M (1 / 10 ^ 6))).val := by
    have k : 1 + 98 / 10 ^ 8 ≤ (1 - u) * (1 + 99 / 10 ^ 8) := by rw [u_eq]; norm_num
    have m := mul_le_mul_of_nonneg_left (show (1 : ℝ) + 99 / 10 ^ 8 ≤ 1 + (lit M (1 / 10 ^ 6)).val by linarith) u1
    linarith
  have piLow : Real.pi * (1 - 2 * u) ≤ (lit M Real.pi).val := by
    have : etaMin ≤ u := eta.trans (by rw [u_eq]; norm_num)
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ≤ Real.pi by linarith) u0
    linarith
  have pi0 : 0 ≤ Real.pi * (1 - 2 * u) := mul_nonneg Real.pi_pos.le (by rw [u_eq]; norm_num)
  have a := mul_low M f4p (x := 4) (y := Real.pi * (1 - 2 * u)) (by norm_num) pi0 four.ge piLow
  have a' : 4 * Real.pi * (1 - 4 * u) ≤ (M.mul_rn (lit M 4) (lit M Real.pi)).val := by
    have k : 4 * (1 - 4 * u) + 1 / 10 ^ 20 ≤ (1 - u) * (4 * (1 - 2 * u)) := by rw [u_eq]; norm_num
    have m := mul_le_mul_of_nonneg_left k Real.pi_pos.le
    have e : Real.pi * ((1 - u) * (4 * (1 - 2 * u))) = (1 - u) * (4 * (Real.pi * (1 - 2 * u))) := by ring
    have : etaMin / 2 ≤ Real.pi * (1 / 10 ^ 20) := by
      have := mul_le_mul_of_nonneg_right p3.le (show (0 : ℝ) ≤ 1 / 10 ^ 20 by norm_num)
      linarith
    have := a.2
    linarith
  have a0 : 0 ≤ 4 * Real.pi * (1 - 4 * u) :=
    mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (by rw [u_eq]; norm_num)
  have b := mul_low M f (x := 4 * Real.pi * (1 - 4 * u)) (y := 1 + 98 / 10 ^ 8) a0 (by norm_num) a' s'
  have k : 4 * (1 + 9 / 10 ^ 7) + 1 / 10 ^ 20 ≤ (1 - u) * (4 * (1 - 4 * u) * (1 + 98 / 10 ^ 8)) := by
    rw [u_eq]; norm_num
  have m := mul_le_mul_of_nonneg_left k Real.pi_pos.le
  have e : Real.pi * ((1 - u) * (4 * (1 - 4 * u) * (1 + 98 / 10 ^ 8))) =
      (1 - u) * (4 * Real.pi * (1 - 4 * u) * (1 + 98 / 10 ^ 8)) := by ring
  have : etaMin / 2 ≤ Real.pi * (1 / 10 ^ 20) := by
    have := mul_le_mul_of_nonneg_right p3.le (show (0 : ℝ) ≤ 1 / 10 ^ 20 by norm_num)
    linarith
  have := b.2
  linarith

/-! ## Cube roots -/

private noncomputable def cbrt (x : ℝ) : ℝ := x ^ ((1 : ℝ) / 3)

private lemma cbrt_nonneg {x : ℝ} (h : 0 ≤ x) : 0 ≤ cbrt x := Real.rpow_nonneg h _
private lemma cbrt_mono {x y : ℝ} (h : 0 ≤ x) (l : x ≤ y) : cbrt x ≤ cbrt y := Real.rpow_le_rpow h l (by norm_num)
private lemma cbrt_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : cbrt (x * y) = cbrt x * cbrt y := Real.mul_rpow hx hy
private lemma cbrt_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : cbrt (x + y) ≤ cbrt x + cbrt y :=
  Real.rpow_add_le_add_rpow hx hy (by norm_num) (by norm_num)

private lemma cbrt_cube {x : ℝ} (h : 0 ≤ x) : cbrt (x ^ 3) = x := by
  unfold cbrt
  rw [one_div]
  exact Real.pow_rpow_inv_natCast h (by norm_num : (3 : ℕ) ≠ 0)

private lemma cbrt_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ≤ y ^ 3) : cbrt x ≤ y :=
  (cbrt_mono hx h).trans (cbrt_cube hy).le

/-- Minkowski over the cells: a shift of every term by at most `δ` moves the cube root of the sum of the cubes by at
most `47 δ`, for at most `1e5` cells. -/
private lemma cube_shift {n : ℕ} (hn : n ≤ 100000) {w z : Fin n → ℝ} {d : ℝ} (w0 : ∀ c, 0 ≤ w c)
    (z0 : ∀ c, 0 ≤ z c) (d0 : 0 ≤ d) (h : ∀ c, w c ≤ z c + d) :
    cbrt (∑ c, w c ^ 3) ≤ cbrt (∑ c, z c ^ 3) + 47 * d := by
  have s0 : 0 ≤ ∑ c, w c ^ 3 := Finset.sum_nonneg fun c _ => pow_nonneg (w0 c) 3
  have le : ∑ c, w c ^ 3 ≤ ∑ c, (z c + d) ^ 3 :=
    Finset.sum_le_sum fun c _ => pow_le_pow_left₀ (w0 c) (h c) 3
  refine (cbrt_mono s0 le).trans ?_
  have mink := Real.Lp_add_le (p := 3) Finset.univ z (fun _ => d) (by norm_num)
  have pw : ∀ x : ℝ, 0 ≤ x → |x| ^ (3 : ℝ) = x ^ 3 := fun x hx => by
    rw [abs_of_nonneg hx]; exact Real.rpow_natCast x 3
  rw [Finset.sum_congr rfl fun c _ => pw _ (add_nonneg (z0 c) d0),
    Finset.sum_congr rfl fun c _ => pw _ (z0 c), Finset.sum_congr rfl fun _ _ => pw _ d0] at mink
  refine le_trans mink (add_le_add le_rfl ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine cbrt_le (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg d0 3)) (mul_nonneg (by norm_num) d0) ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg d0 3)
  have : (n : ℝ) ≤ 100000 := by exact_mod_cast hn
  exact this.trans (by norm_num)

/-- The held exponent `RN(1/3)` against the exact cube root. -/
private lemma cbrt_held (M : ArithModel) {b : ℝ} (lo : (2 : ℝ) ^ (-990 : ℤ) ≤ b) (hi : b ≤ (2 : ℝ) ^ (1024 : ℤ)) :
    cbrt b ≤ b ^ (lit M (1 / 3)).val * (1 + 1 / 10 ^ 12) := by
  have b0 : 0 < b := lt_of_lt_of_le (zpow_pos two_pos _) lo
  have v : (lit M (1 / 3)).val = M.rn (1 / 3) := (one_le_om M (1 / 3) (by norm_num) (by norm_num)).2
  rw [v]
  set t := M.rn (1 / 3) with ht
  have dt : |1 / 3 - t| ≤ u := by
    have h := abs_rn_sub_le_of_nonneg M (x := 1 / 3) (by norm_num)
    rw [abs_sub_comm, ← ht] at h
    have : etaMin ≤ u := eta_small.trans (by
      rw [u_eq]; exact zpow_le_zpow_right₀ one_le_two (by norm_num))
    linarith [u_nonneg]
  have lg : |Real.log b| ≤ 1024 := by
    have l2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
    have l20 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    have a := Real.log_le_log (zpow_pos two_pos _) lo
    have c := Real.log_le_log b0 hi
    rw [Real.log_zpow] at a c
    push_cast at a c
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have e : cbrt b = b ^ t * b ^ (1 / 3 - t) := by
    unfold cbrt
    rw [← Real.rpow_add b0]; ring_nf
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg b0.le _)
  rw [Real.rpow_def_of_pos b0]
  have x : |Real.log b * (1 / 3 - t)| ≤ 1024 * u := by
    rw [abs_mul]; exact mul_le_mul lg dt (abs_nonneg _) (by norm_num)
  have x1 : |Real.log b * (1 / 3 - t)| ≤ 1 := x.trans (by rw [u_eq]; norm_num)
  have h := Real.abs_exp_sub_one_le x1
  have : 2 * (1024 * u) ≤ 1 / 10 ^ 12 := by rw [u_eq]; norm_num
  have := (abs_le.1 h).2
  linarith

private lemma low990 : (2 : ℝ) ^ (-990 : ℤ) = ((2 : ℝ) ^ (-330 : ℤ)) ^ 3 := by
  rw [← zpow_natCast, ← zpow_mul]; rfl

/-- The step `** (1/3)`: from the sum of the cubes to `g0`. -/
private lemma root_step (M : ArithModel) {s S b g : ℝ} (s0 : 0 ≤ s) (S0 : 0 ≤ S) (b0 : 0 ≤ b) (g0 : 0 ≤ g)
    (hS : s ≤ S * (1 + 3 / 10 ^ 8) + (2 : ℝ) ^ (-995 : ℤ))
    (hb : 4 * Real.pi * (1 + 8 / 10 ^ 7) * S ≤ b + etaMin) (bhi : b ≤ (2 : ℝ) ^ (1024 : ℤ))
    (hg : |g - b ^ (lit M (1 / 3)).val| ≤ b ^ (lit M (1 / 3)).val / 10 ^ 8 + (2 : ℝ) ^ (-1021 : ℤ)) :
    cbrt (4 * Real.pi * s) ≤ g + (2 : ℝ) ^ (-328 : ℤ) := by
  have p3 := Real.pi_gt_three
  have p4 := Real.pi_le_four
  have p0 := Real.pi_pos
  have q0 : (0 : ℝ) ≤ 4 * Real.pi := by positivity
  have small : 4 * Real.pi * (2 : ℝ) ^ (-995 : ℤ) + 2 * etaMin ≤ (2 : ℝ) ^ (-990 : ℤ) := by
    have e : (2 : ℝ) ^ (-990 : ℤ) = 32 * 2 ^ (-995 : ℤ) := by
      rw [show (-990 : ℤ) = 5 + -995 by norm_num, zpow_add₀ (two_ne_zero' ℝ), show (2 : ℝ) ^ (5 : ℤ) = 32 by norm_num]
    have h1 : etaMin ≤ (2 : ℝ) ^ (-995 : ℤ) := by
      rw [etaMin_eq]; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
    have h2 : (0 : ℝ) ≤ 2 ^ (-995 : ℤ) := zpow_nonneg zero_le_two _
    have h3 := mul_le_mul_of_nonneg_right (show 4 * Real.pi ≤ 16 by linarith) h2
    linarith
  have main : 4 * Real.pi * s ≤ b * (1 - 7 / 10 ^ 7) + (2 : ℝ) ^ (-990 : ℤ) := by
    have a := mul_le_mul_of_nonneg_left hS q0
    have k : (1 : ℝ) + 3 / 10 ^ 8 ≤ (1 - 7 / 10 ^ 7) * (1 + 8 / 10 ^ 7) := by norm_num
    have c := mul_le_mul_of_nonneg_left k (mul_nonneg q0 S0)
    have d := mul_le_mul_of_nonneg_left hb (show (0 : ℝ) ≤ 1 - 7 / 10 ^ 7 by norm_num)
    have e : (1 - 7 / 10 ^ 7 : ℝ) * etaMin ≤ 2 * etaMin :=
      mul_le_mul_of_nonneg_right (by norm_num) etaMin_nonneg
    have e1 : 4 * Real.pi * (S * (1 + 3 / 10 ^ 8) + (2 : ℝ) ^ (-995 : ℤ)) =
        4 * Real.pi * S * (1 + 3 / 10 ^ 8) + 4 * Real.pi * (2 : ℝ) ^ (-995 : ℤ) := by ring
    have e2 : 4 * Real.pi * S * ((1 - 7 / 10 ^ 7) * (1 + 8 / 10 ^ 7)) =
        (1 - 7 / 10 ^ 7) * (4 * Real.pi * (1 + 8 / 10 ^ 7) * S) := by ring
    have e3 : (1 - 7 / 10 ^ 7) * (b + etaMin) = b * (1 - 7 / 10 ^ 7) + (1 - 7 / 10 ^ 7) * etaMin := by ring
    linarith
  have r : cbrt (4 * Real.pi * s) ≤ cbrt b * (1 - 2 / 10 ^ 7) + (2 : ℝ) ^ (-330 : ℤ) := by
    have h1 : 0 ≤ b * (1 - 7 / 10 ^ 7) := mul_nonneg b0 (by norm_num)
    have h2 : (0 : ℝ) ≤ 2 ^ (-990 : ℤ) := zpow_nonneg zero_le_two _
    refine (cbrt_mono (mul_nonneg q0 s0) main).trans ((cbrt_add h1 h2).trans (add_le_add ?_ ?_))
    · rw [cbrt_mul b0 (by norm_num)]
      exact mul_le_mul_of_nonneg_left (cbrt_le (by norm_num) (by norm_num) (by norm_num)) (cbrt_nonneg b0)
    · rw [low990, cbrt_cube (zpow_nonneg zero_le_two _)]
  have step : cbrt b * (1 - 2 / 10 ^ 7) ≤ g + (2 : ℝ) ^ (-330 : ℤ) := by
    have c0 := cbrt_nonneg b0
    have le1 : cbrt b * (1 - 2 / 10 ^ 7) ≤ cbrt b := mul_le_of_le_one_right c0 (by norm_num)
    rcases le_total ((2 : ℝ) ^ (-990 : ℤ)) b with big | tiny
    · have h := cbrt_held M big bhi
      set bt := b ^ (lit M (1 / 3)).val with hbt
      have bt0 : 0 ≤ bt := Real.rpow_nonneg b0 _
      have a := mul_le_mul_of_nonneg_right h (show (0 : ℝ) ≤ 1 - 2 / 10 ^ 7 by norm_num)
      have k : (1 + 1 / 10 ^ 12 : ℝ) * (1 - 2 / 10 ^ 7) ≤ 1 - 1 / 10 ^ 8 := by norm_num
      have c := mul_le_mul_of_nonneg_left k bt0
      have d := (abs_le.1 hg).1
      have e : bt * (1 + 1 / 10 ^ 12) * (1 - 2 / 10 ^ 7) = bt * ((1 + 1 / 10 ^ 12) * (1 - 2 / 10 ^ 7)) := by ring
      have f : (2 : ℝ) ^ (-1021 : ℤ) ≤ 2 ^ (-330 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
      linarith
    · have h2 : cbrt b ≤ (2 : ℝ) ^ (-330 : ℤ) := by
        refine cbrt_le b0 (zpow_nonneg zero_le_two _) ?_
        rw [← low990]; exact tiny
      linarith
  have two : (2 : ℝ) ^ (-330 : ℤ) + (2 : ℝ) ^ (-330 : ℤ) ≤ (2 : ℝ) ^ (-328 : ℤ) := by
    have e : (2 : ℝ) ^ (-328 : ℤ) = 4 * 2 ^ (-330 : ℤ) := by
      rw [show (-328 : ℤ) = 2 + -330 by norm_num, zpow_add₀ (two_ne_zero' ℝ), show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num]
    have h : (0 : ℝ) ≤ 2 ^ (-330 : ℤ) := zpow_nonneg zero_le_two _
    linarith
  linarith

/-! ## `merge` -/

/-- A tree of products and sums, fused or not, of numbers that are not negative: the result is not negative where it is
a number; a finite result comes from finite factors, and it loses at most the factor `(1 - u)^n` and `η / 2` for each of
the `n` products. -/
private lemma tree_low (M : ArithModel) : ∀ t : DotTree,
    (∀ x ∈ leafPairs t, NonNegOrInf x.1 ∧ NonNegOrInf x.2) →
    1 ≤ (leafPairs t).length ∧ NonNegOrInf (t.evalRN M) ∧ ((t.evalRN M).IsFin →
      (∀ x ∈ leafPairs t, x.1.IsFin ∧ x.2.IsFin) ∧
      0 ≤ ((leafPairs t).map fun x => x.1.val * x.2.val).sum ∧
      (1 - u) ^ (leafPairs t).length * ((leafPairs t).map fun x => x.1.val * x.2.val).sum
        - (leafPairs t).length * (etaMin / 2) ≤ (t.evalRN M).val) := by
  have u0 := u_nonneg
  have hu0 := one_sub_u_nonneg
  have hu1 := one_sub_u_le_one
  have e0 := etaMin_nonneg
  intro t
  induction t with
  | prod a b =>
    intro h
    obtain ⟨ha, hb⟩ := h (a, b) (by simp [leafPairs])
    simp only [DotTree.evalRN, leafPairs, List.length_singleton, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, pow_one, Nat.cast_one, one_mul]
    refine ⟨le_rfl, nonNegOrInf_mul_rn M ha hb, fun hf => ?_⟩
    obtain ⟨fa, fb⟩ := mul_rn_isFin_args M hf
    have p0 : 0 ≤ a.val * b.val := mul_nonneg (ha.2 fa) (hb.2 fb)
    refine ⟨fun x hx => ?_, p0, ?_⟩
    · rw [List.mem_singleton.1 hx]; exact ⟨fa, fb⟩
    · rw [mul_rn_val M hf]; exact rn_ge M p0
  | add t1 t2 i1 i2 =>
    intro h
    obtain ⟨n1, z1, c1⟩ := i1 (fun x hx => h x (by simp [leafPairs, hx]))
    obtain ⟨n2, z2, c2⟩ := i2 (fun x hx => h x (by simp [leafPairs, hx]))
    simp only [DotTree.evalRN, leafPairs, List.length_append, List.map_append, List.sum_append]
    refine ⟨by omega, nonNegOrInf_add_rn M z1 z2, fun hf => ?_⟩
    obtain ⟨f1, f2⟩ := add_rn_isFin_args M hf
    obtain ⟨g1, S1, l1⟩ := c1 f1
    obtain ⟨g2, S2, l2⟩ := c2 f2
    refine ⟨fun x hx => ?_, add_nonneg S1 S2, ?_⟩
    · rcases List.mem_append.1 hx with hx | hx
      exacts [g1 x hx, g2 x hx]
    have s := one_sub_mul_le_add_rn M hf (add_nonneg (z1.2 f1) (z2.2 f2))
    set n := (leafPairs t1).length
    set m := (leafPairs t2).length
    set A := ((leafPairs t1).map fun x => x.1.val * x.2.val).sum
    set B := ((leafPairs t2).map fun x => x.1.val * x.2.val).sum
    have p1 : (1 - u) ^ (n + m) ≤ (1 - u) * (1 - u) ^ n := by
      rw [← pow_succ']; exact pow_le_pow_of_le_one hu0 hu1 (by omega)
    have p2 : (1 - u) ^ (n + m) ≤ (1 - u) * (1 - u) ^ m := by
      rw [← pow_succ']; exact pow_le_pow_of_le_one hu0 hu1 (by omega)
    have q1 := mul_le_mul_of_nonneg_right p1 S1
    have q2 := mul_le_mul_of_nonneg_right p2 S2
    have a := mul_le_mul_of_nonneg_left (add_le_add l1 l2) hu0
    have loss : (1 - u) * ((n : ℝ) * (etaMin / 2) + (m : ℝ) * (etaMin / 2)) ≤
        (n : ℝ) * (etaMin / 2) + (m : ℝ) * (etaMin / 2) :=
      mul_le_of_le_one_left (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith))
        (mul_nonneg (Nat.cast_nonneg _) (by linarith))) hu1
    have ex : (1 - u) * (((1 - u) ^ n * A - (n : ℝ) * (etaMin / 2)) + ((1 - u) ^ m * B - (m : ℝ) * (etaMin / 2))) =
        (1 - u) * (1 - u) ^ n * A + (1 - u) * (1 - u) ^ m * B
          - (1 - u) * ((n : ℝ) * (etaMin / 2) + (m : ℝ) * (etaMin / 2)) := by ring
    have ex2 : (1 - u) ^ (n + m) * (A + B) - ((n + m : ℕ) : ℝ) * (etaMin / 2) =
        (1 - u) ^ (n + m) * A + (1 - u) ^ (n + m) * B - ((n : ℝ) * (etaMin / 2) + (m : ℝ) * (etaMin / 2)) := by
      push_cast; ring
    linarith
  | fma a b t ih =>
    intro h
    obtain ⟨ha, hb⟩ := h (a, b) (by simp [leafPairs])
    obtain ⟨_, z1, c1⟩ := ih (fun x hx => h x (by simp [leafPairs, hx]))
    simp only [DotTree.evalRN, leafPairs, List.length_cons, List.map_cons, List.sum_cons]
    refine ⟨by omega, nonNegOrInf_fma_rn M ha hb z1, fun hf => ?_⟩
    obtain ⟨fa, fb, ft⟩ := fma_rn_isFin_args M hf
    obtain ⟨g1, S1, l1⟩ := c1 ft
    have p0 : 0 ≤ a.val * b.val := mul_nonneg (ha.2 fa) (hb.2 fb)
    refine ⟨fun x hx => ?_, add_nonneg p0 S1, ?_⟩
    · rcases List.mem_cons.1 hx with hx | hx
      · rw [hx]; exact ⟨fa, fb⟩
      · exact g1 x hx
    rw [fma_rn_val M hf]
    refine le_trans ?_ (rn_ge M (add_nonneg p0 (z1.2 ft)))
    set n := (leafPairs t).length
    set A := ((leafPairs t).map fun x => x.1.val * x.2.val).sum
    have p1 : (1 - u) ^ (n + 1) ≤ 1 - u := by
      have := pow_le_pow_of_le_one hu0 hu1 (show 1 ≤ n + 1 by omega)
      rwa [pow_one] at this
    have q1 := mul_le_mul_of_nonneg_right p1 p0
    have a1 := mul_le_mul_of_nonneg_left (add_le_add (le_refl (a.val * b.val)) l1) hu0
    have loss : (1 - u) * ((n : ℝ) * (etaMin / 2)) ≤ (n : ℝ) * (etaMin / 2) :=
      mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg _) (by linarith)) hu1
    have ex : (1 - u) * (a.val * b.val + ((1 - u) ^ n * A - (n : ℝ) * (etaMin / 2))) =
        (1 - u) * (a.val * b.val) + (1 - u) ^ (n + 1) * A - (1 - u) * ((n : ℝ) * (etaMin / 2)) := by
      rw [pow_succ']; ring
    have ex2 : (1 - u) ^ (n + 1) * (a.val * b.val + A) - ((n + 1 : ℕ) : ℝ) * (etaMin / 2) =
        (1 - u) ^ (n + 1) * (a.val * b.val) + (1 - u) ^ (n + 1) * A - (n : ℝ) * (etaMin / 2) - etaMin / 2 := by
      push_cast; ring
    linarith

/-- `tree_low` for a product `@`. -/
private lemma dot_low (M : ArithModel) {N : ℕ} {a b : Fin N → Float64Val} {r : Float64Val} (h : r ∈ dot M a b)
    (ha : ∀ i, NonNegOrInf (a i)) (hb : ∀ i, NonNegOrInf (b i)) :
    NonNegOrInf r ∧ (r.IsFin → (∀ i, (a i).IsFin ∧ (b i).IsFin) ∧
      (1 - u) ^ N * ∑ i, (a i).val * (b i).val - (N : ℝ) * (etaMin / 2) ≤ r.val) := by
  change IsMatmulRealResult M a b r ∨ (N = 0 ∧ r = float64Zero) at h
  rcases h with ⟨t, perm, rfl⟩ | ⟨rfl, rfl⟩
  swap
  · exact ⟨nonNegOrInf_zero, fun _ => ⟨fun i => i.elim0, by simp [val_float64Zero]⟩⟩
  have len : (leafPairs t).length = N := by rw [perm.length_eq, List.length_ofFn]
  have sum : ((leafPairs t).map fun x => x.1.val * x.2.val).sum = ∑ i, (a i).val * (b i).val := by
    rw [(perm.map _).sum_eq, List.map_ofFn, List.sum_ofFn]; rfl
  have low := tree_low M t (fun x hx => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (perm.mem_iff.1 hx)
    exact ⟨ha i, hb i⟩)
  obtain ⟨_, nn, c⟩ := low
  refine ⟨nn, fun f => ?_⟩
  obtain ⟨fin, _, l⟩ := c f
  rw [len, sum] at l
  exact ⟨fun i => fin (a i, b i) (perm.mem_iff.2 (List.mem_ofFn.2 ⟨i, rfl⟩)), l⟩

/-- One row: the computed product `@` is not below the exact sum `Σ r_i row_i`, up to very small losses. -/
private lemma row_low (M : ArithModel) {k n2 : ℕ} (hk : k + n2 ≤ 1001) (radius : Fin k → ℚ)
    (rad : ∀ i, (2 : ℝ) ^ (-1000 : ℤ) ≤ (radius i : ℝ) ∧ (radius i : ℝ) ≤ 1)
    (row : Fin (k + n2) → Float64Val) (rown : ∀ i, NonNegOrInf (row i)) {z : Float64Val}
    (hz : z ∈ dot M row (rowWeights M radius)) :
    NonNegOrInf z ∧ (z.IsFin → (∀ i, (row i).IsFin) ∧ 0 ≤ z.val ∧
      ∑ i : Fin k, (radius i : ℝ) * (row (Fin.castAdd n2 i)).val ≤ z.val + 1001 * etaMin) := by
  have u0 := u_nonneg
  have u1 : (0 : ℝ) ≤ 1 - u := one_sub_u_nonneg
  have e0 := etaMin_nonneg
  obtain ⟨fUP, lUP⟩ := UP_bounds M
  have wn : ∀ i, NonNegOrInf (rowWeights (n2 := n2) M radius i) := by
    intro i
    unfold rowWeights
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      have r0 : (0 : ℝ) ≤ (radius j : ℝ) := le_trans (zpow_nonneg zero_le_two _) (rad j).1
      have om : |(radius j : ℝ)| ≤ omegaMax := by
        rw [abs_of_nonneg r0]; exact (rad j).2.trans one_le_omegaMax
      exact nonNegOrInf_mul_rn M (nonNegOrInf_of_fin (lit_val M om).1 (by rw [(lit_val M om).2]; exact rn_nonneg M r0))
        (nonNegOrInf_of_fin fUP (le_trans (by positivity) lUP))
    · rw [Fin.append_right]; exact nonNegOrInf_zero
  obtain ⟨zn, hz'⟩ := dot_low M hz rown wn
  refine ⟨zn, fun fz => ?_⟩
  obtain ⟨fp, low⟩ := hz' fz
  have frow : ∀ i, (row i).IsFin := fun i => (fp i).1
  have z0 : 0 ≤ z.val := zn.2 fz
  refine ⟨frow, z0, ?_⟩
  have pn : ∀ i, 0 ≤ (row i).val * (rowWeights (n2 := n2) M radius i).val :=
    fun i => mul_nonneg ((rown i).2 (fp i).1) ((wn i).2 (fp i).2)
  -- each product with a weight of a tangent
  have term : ∀ i : Fin k, (1 + 8 / 10 ^ 10) * ((radius i : ℝ) * (row (Fin.castAdd n2 i)).val) ≤
      (row (Fin.castAdd n2 i)).val * (rowWeights M radius (Fin.castAdd n2 i)).val := by
    intro i
    have fw := (fp (Fin.castAdd n2 i)).2
    have e : rowWeights (n2 := n2) M radius (Fin.castAdd n2 i) = M.mul_rn (lit M (radius i)) (UP M) := by
      unfold rowWeights; rw [Fin.append_left]
    rw [e] at fw ⊢
    have r0 : (0 : ℝ) ≤ (radius i : ℝ) := le_trans (zpow_nonneg zero_le_two _) (rad i).1
    have om : |(radius i : ℝ)| ≤ omegaMax := by rw [abs_of_nonneg r0]; exact (rad i).2.trans one_le_omegaMax
    have eta_r : etaMin ≤ u * (radius i : ℝ) := by
      have a : etaMin ≤ u * (2 : ℝ) ^ (-1000 : ℤ) := by
        rw [u_eq, etaMin_eq, ← zpow_add₀ (two_ne_zero' ℝ)]
        exact zpow_le_zpow_right₀ one_le_two (by norm_num)
      exact a.trans (mul_le_mul_of_nonneg_left (rad i).1 u0)
    have lr : (radius i : ℝ) * (1 - 2 * u) ≤ (lit M (radius i)).val := by
      rw [(lit_val M om).2]
      have h := rn_ge M r0
      linarith
    have r2 : (0 : ℝ) ≤ (radius i : ℝ) * (1 - 2 * u) := mul_nonneg r0 (by rw [u_eq]; norm_num)
    have w := mul_low M fw r2 (show (0 : ℝ) ≤ 1 + 9 / 10 ^ 10 by norm_num) lr lUP
    have w' : (radius i : ℝ) * (1 + 85 / 10 ^ 11) ≤ (M.mul_rn (lit M (radius i)) (UP M)).val := by
      have k : (1 + 85 / 10 ^ 11 : ℝ) + u ≤ (1 - u) * ((1 - 2 * u) * (1 + 9 / 10 ^ 10)) := by rw [u_eq]; norm_num
      have m := mul_le_mul_of_nonneg_left k r0
      have e1 : (radius i : ℝ) * ((1 - u) * ((1 - 2 * u) * (1 + 9 / 10 ^ 10))) =
          (1 - u) * ((radius i : ℝ) * (1 - 2 * u) * (1 + 9 / 10 ^ 10)) := by ring
      have e2 : (radius i : ℝ) * (1 + 85 / 10 ^ 11 + u) =
          (radius i : ℝ) * (1 + 85 / 10 ^ 11) + u * (radius i : ℝ) := by ring
      have := w.2
      linarith
    have row0 : 0 ≤ (row (Fin.castAdd n2 i)).val := (rown _).2 (frow _)
    have p := mul_le_mul_of_nonneg_left w' row0
    have k : (1 + 8 / 10 ^ 10 : ℝ) ≤ 1 + 85 / 10 ^ 11 := by norm_num
    have m := mul_le_mul_of_nonneg_left k (mul_nonneg r0 row0)
    have e3 : (radius i : ℝ) * (row (Fin.castAdd n2 i)).val * (1 + 85 / 10 ^ 11) =
        (row (Fin.castAdd n2 i)).val * ((radius i : ℝ) * (1 + 85 / 10 ^ 11)) := by ring
    linarith
  set w := ∑ i : Fin k, (radius i : ℝ) * (row (Fin.castAdd n2 i)).val with hw
  set P := ∑ i, (row i).val * (rowWeights M radius i).val with hP
  have P0 : 0 ≤ P := Finset.sum_nonneg fun i _ => pn i
  have sumP : (1 + 8 / 10 ^ 10) * w ≤ P := by
    have a := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => term i
    rw [← Finset.mul_sum, ← hw] at a
    have b : ∑ i : Fin k, (row (Fin.castAdd n2 i)).val * (rowWeights M radius (Fin.castAdd n2 i)).val ≤ P := by
      rw [hP, Fin.sum_univ_add]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => pn _)
    exact a.trans b
  have shrink : (1 - 2 / 10 ^ 13 : ℝ) ≤ (1 - u) ^ (k + n2) := by
    refine le_trans ?_ (bernoulli_one_sub_u _)
    have h : ((k + n2 : ℕ) : ℝ) ≤ 1001 := by exact_mod_cast hk
    have := mul_le_mul_of_nonneg_right h u0
    have : 1001 * u ≤ 2 / 10 ^ 13 := by rw [u_eq]; norm_num
    linarith
  have zP : (1 - 2 / 10 ^ 13) * P - 501 * etaMin ≤ z.val := by
    have c : ((k + n2 : ℕ) : ℝ) * (etaMin / 2) ≤ 501 * etaMin := by
      have : ((k + n2 : ℕ) : ℝ) ≤ 1001 := by exact_mod_cast hk
      have := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ etaMin / 2 by linarith)
      linarith
    have := mul_le_mul_of_nonneg_right shrink P0
    linarith
  have w0 : 0 ≤ w := Finset.sum_nonneg fun i _ =>
    mul_nonneg (le_trans (zpow_nonneg zero_le_two _) (rad i).1) ((rown _).2 (frow _))
  have a := mul_le_mul_of_nonneg_left sumP (show (0 : ℝ) ≤ 1 - 2 / 10 ^ 13 by norm_num)
  have b := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (1 - 2 / 10 ^ 13) * (1 + 8 / 10 ^ 10) by norm_num) w0
  have e : (1 - 2 / 10 ^ 13) * ((1 + 8 / 10 ^ 10) * w) = (1 - 2 / 10 ^ 13) * (1 + 8 / 10 ^ 10) * w := by ring
  linarith

/-- `merge`, lines 122-137. Assumed: the sizes of the data check (`k + n2 ≤ 1001`, `n ≤ 1e5`, `r_i ≤ 1`) and that the
radii are not below `2^-1000`; rows and `far` are not negative where they are numbers (test of `norm_bounds`). Then,
if the call returns `(e, d)`:
1. `Σ |dβ_i| r_i ≤` the bound of κ;
2. each entry `y_i` is finite and `≥ 0`, and its decimal `e_i` is not below it;
3. all rows and `far` are finite;
4. `d` is not below `(4π Σ_c (Σ_i r_i row_ci)^3)^(1/3) + far`, up to `2^-300`;
5. for all numbers `v_ci ≤ row_ci + 4.5e-30` and `F ≤ far + 1e-21`: `(4π Σ_c (Σ_i r_i v_ci)^3)^(1/3) + F ≤ d + 1.1e-21`.
-/
theorem merge.contract (M : ArithModel) {k n2 n : ℕ} {ι : Type} (hk : k + n2 ≤ 1001) (hn : n ≤ 100000)
    (radius dbeta : Fin k → ℚ) (kappaBound : ℚ) (rows : Fin n → Fin (k + n2) → Float64Val) (far : Float64Val)
    (y : ι → Float64Val)
    (rad : ∀ i, (2 : ℝ) ^ (-1000 : ℤ) ≤ (radius i : ℝ) ∧ (radius i : ℝ) ≤ 1)
    (rows0 : ∀ c i, NonNegOrInf (rows c i)) (far0 : NonNegOrInf far)
    (e : ι → ℚ) (d : ℚ) (out : (e, d) ∈ merge M radius dbeta kappaBound rows far y) :
    ∑ i, |dbeta i| * radius i ≤ kappaBound ∧
    (∀ i, (y i).IsFin ∧ 0 ≤ (y i).val ∧ (y i).val ≤ (e i : ℝ)) ∧
    ((∀ c i, (rows c i).IsFin) ∧ far.IsFin) ∧
    (4 * Real.pi * ∑ c, (∑ i : Fin k, (radius i : ℝ) * (rows c (Fin.castAdd n2 i)).val) ^ 3) ^ ((1 : ℝ) / 3)
      + far.val ≤ (d : ℝ) + (2 : ℝ) ^ (-300 : ℤ) ∧
    (∀ (v : Fin n → Fin k → ℝ) (F : ℝ),
      (∀ c i, 0 ≤ v c i ∧ v c i ≤ (rows c (Fin.castAdd n2 i)).val + 45 / 10 ^ 31) → F ≤ far.val + 1 / 10 ^ 21 →
      (4 * Real.pi * ∑ c, (∑ i : Fin k, (radius i : ℝ) * v c i) ^ 3) ^ ((1 : ℝ) / 3) + F
        ≤ (d : ℝ) + 11 / 10 ^ 22) := by
  have u0 := u_nonneg
  have u1 : (0 : ℝ) ≤ 1 - u := one_sub_u_nonneg
  have e0 := etaMin_nonneg
  have p0 := Real.pi_pos
  have p4 := Real.pi_le_four
  obtain ⟨fUP, lUP⟩ := UP_bounds M
  obtain ⟨_, test, out⟩ := out
  obtain ⟨z, hz, out⟩ := out
  obtain ⟨cube, hcube, out⟩ := out
  obtain ⟨S, hS, out⟩ := out
  obtain ⟨g0, hg0, out⟩ := out
  obtain ⟨ent, hent, out⟩ := out
  obtain ⟨d', hd, out⟩ := out
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Prog.mem_pure.1 out)
  have entries : ∀ i, (y i).IsFin ∧ 0 ≤ (y i).val ∧ (y i).val ≤ (e i : ℝ) := by
    intro i
    have c := _decimal_up.contract M _ _ (hent i)
    exact ⟨c.1, c.2.1, c.2.2.1⟩
  obtain ⟨f3, g30, g3d, -⟩ := _decimal_up.contract M _ _ hd
  set g3 := M.mul_rn (M.add_rn (M.mul_rn g0 (UP M)) far) (UP M) with hg3
  have f2 := (mul_rn_isFin_args M f3).1
  obtain ⟨f1, ffar⟩ := add_rn_isFin_args M f2
  have fg0 := (mul_rn_isFin_args M f1).1
  obtain ⟨fb, pw⟩ := hg0.2 fg0
  obtain ⟨f4pi, fS⟩ := mul_rn_isFin_args M fb
  -- the rows
  have rowc := fun c => row_low M hk radius rad (rows c) (rows0 c) (hz c)
  have zn : ∀ c, NonNegOrInf (z c) := fun c => (rowc c).1
  have cn : ∀ c, NonNegOrInf (cube c) := fun c => (hcube c).1 (zn c)
  obtain ⟨Sn, hS'⟩ := Assume.torch.sum_lower M hS cn
  obtain ⟨fcube, lowS⟩ := hS' fS
  have fz : ∀ c, (z c).IsFin := fun c => ((hcube c).2 (fcube c)).1
  have z0 : ∀ c, 0 ≤ (z c).val := fun c => ((rowc c).2 (fz c)).2.1
  have frows : ∀ c i, (rows c i).IsFin := fun c => ((rowc c).2 (fz c)).1
  have S0 : 0 ≤ S.val := Sn.2 fS
  -- the sum of the cubes
  have cubes : ∀ c, (z c).val ^ 3 * (1 - 1 / 10 ^ 8) ≤ (cube c).val + (2 : ℝ) ^ (-1021 : ℤ) := by
    intro c
    have h := ((hcube c).2 (fcube c)).2 (z0 c)
    rw [show ((z c).val ^ (3 : ℝ)) = (z c).val ^ 3 from Real.rpow_natCast _ 3] at h
    have := (abs_le.1 h).1
    linarith
  set s := ∑ c, (z c).val ^ 3 with hs
  have s0 : 0 ≤ s := Finset.sum_nonneg fun c _ => pow_nonneg (z0 c) 3
  have hsS : s ≤ S.val * (1 + 3 / 10 ^ 8) + (2 : ℝ) ^ (-995 : ℤ) := by
    have a := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => cubes c
    rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← hs] at a
    have shrink : (1 - 2 / 10 ^ 11 : ℝ) ≤ (1 - u) ^ (n - 1) := by
      refine le_trans ?_ (bernoulli_one_sub_u _)
      have h : ((n - 1 : ℕ) : ℝ) ≤ 100000 := by exact_mod_cast (le_trans (Nat.sub_le _ _) hn)
      have := mul_le_mul_of_nonneg_right h u0
      have : 100000 * u ≤ 2 / 10 ^ 11 := by rw [u_eq]; norm_num
      linarith
    have C0 : 0 ≤ ∑ c, (cube c).val := Finset.sum_nonneg fun c _ => (cn c).2 (fcube c)
    have b := (mul_le_mul_of_nonneg_right shrink C0).trans lowS
    have c : (n : ℝ) * (2 : ℝ) ^ (-1021 : ℤ) ≤ (2 : ℝ) ^ (-1000 : ℤ) := by
      have h : (n : ℝ) ≤ (2 : ℝ) ^ (17 : ℤ) := by
        have : (n : ℝ) ≤ 100000 := by exact_mod_cast hn
        exact this.trans (by norm_num)
      refine (mul_le_mul_of_nonneg_right h (zpow_nonneg zero_le_two _)).trans ?_
      rw [← zpow_add₀ (two_ne_zero' ℝ)]
      exact zpow_le_zpow_right₀ one_le_two (by norm_num)
    have big : (2 : ℝ) ^ (-995 : ℤ) = 32 * 2 ^ (-1000 : ℤ) := by
      rw [show (-995 : ℤ) = 5 + -1000 by norm_num, zpow_add₀ (two_ne_zero' ℝ), show (2 : ℝ) ^ (5 : ℤ) = 32 by norm_num]
    have h1000 : (0 : ℝ) ≤ 2 ^ (-1000 : ℤ) := zpow_nonneg zero_le_two _
    set C := ∑ c, (cube c).val with hC
    have k1 : (1 : ℝ) ≤ (1 + 3 / 10 ^ 8) * (1 - 2 / 10 ^ 11) * (1 - 1 / 10 ^ 8) := by norm_num
    have m1 := mul_le_mul_of_nonneg_right k1 s0
    have m2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a (show (0 : ℝ) ≤ 1 - 2 / 10 ^ 11 by norm_num))
      (show (0 : ℝ) ≤ 1 + 3 / 10 ^ 8 by norm_num)
    have m3 := mul_le_mul_of_nonneg_left (b.trans_eq (rfl : S.val = S.val)) (show (0 : ℝ) ≤ 1 + 3 / 10 ^ 8 by norm_num)
    have m4 : (1 + 3 / 10 ^ 8) * (1 - 2 / 10 ^ 11) * ((n : ℝ) * (2 : ℝ) ^ (-1021 : ℤ)) ≤ 2 * 2 ^ (-1000 : ℤ) := by
      have n0 : (0 : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ (-1021 : ℤ) := mul_nonneg (Nat.cast_nonneg _) (zpow_nonneg zero_le_two _)
      exact mul_le_mul (by norm_num) c n0 (by norm_num)
    have e1 : (1 + 3 / 10 ^ 8) * ((1 - 2 / 10 ^ 11) * (s * (1 - 1 / 10 ^ 8))) =
        (1 + 3 / 10 ^ 8) * (1 - 2 / 10 ^ 11) * (1 - 1 / 10 ^ 8) * s := by ring
    have e2 : (1 + 3 / 10 ^ 8) * ((1 - 2 / 10 ^ 11) * (C + (n : ℝ) * (2 : ℝ) ^ (-1021 : ℤ))) =
        (1 + 3 / 10 ^ 8) * ((1 - 2 / 10 ^ 11) * C)
          + (1 + 3 / 10 ^ 8) * (1 - 2 / 10 ^ 11) * ((n : ℝ) * (2 : ℝ) ^ (-1021 : ℤ)) := by ring
    linarith
  -- the base of the cube root
  have l4 := fourPi_bounds M f4pi
  have c0 : 0 ≤ (fourPi M).val := le_trans (by positivity) l4
  set b := M.mul_rn (fourPi M) S with hb
  have bm := mul_low M fb (x := 4 * Real.pi * (1 + 9 / 10 ^ 7)) (y := S.val) (by positivity) S0 l4 le_rfl
  have blow : 4 * Real.pi * (1 + 8 / 10 ^ 7) * S.val ≤ b.val + etaMin := by
    have k : (1 + 8 / 10 ^ 7 : ℝ) ≤ (1 - u) * (1 + 9 / 10 ^ 7) := by rw [u_eq]; norm_num
    have m := mul_le_mul_of_nonneg_left k (show (0 : ℝ) ≤ 4 * Real.pi * S.val from
      mul_nonneg (by positivity) S0)
    have e1 : 4 * Real.pi * S.val * (1 + 8 / 10 ^ 7) = 4 * Real.pi * (1 + 8 / 10 ^ 7) * S.val := by ring
    have e2 : 4 * Real.pi * S.val * ((1 - u) * (1 + 9 / 10 ^ 7)) =
        (1 - u) * (4 * Real.pi * (1 + 9 / 10 ^ 7) * S.val) := by ring
    have := bm.2
    linarith
  have b0 : 0 ≤ b.val := bm.1
  have bhi : b.val ≤ (2 : ℝ) ^ (1024 : ℤ) := by
    have h : |b.val| ≤ omegaMax := by
      have fb' := fb
      have v := mul_rn_val M fb
      rw [v]
      have := (mul_rn_isFin_iff M).1 fb'
      exact this.2.2
    refine (le_abs_self _).trans (h.trans ?_)
    unfold omegaMax
    exact sub_le_self _ (zpow_nonneg zero_le_two _)
  have gn : NonNegOrInf g0 :=
    hg0.1 (nonNegOrInf_of_fin fb b0)
  have g00 : 0 ≤ g0.val := gn.2 fg0
  have root := root_step M s0 S0 b0 g00 hsS blow bhi (pw b0)
  -- the last steps
  have UP0 : 0 ≤ (UP M).val := le_trans (by positivity) lUP
  have farv : 0 ≤ far.val := far0.2 ffar
  have h1 := mul_low M f1 g00 (show (0 : ℝ) ≤ 1 + 9 / 10 ^ 10 by norm_num) le_rfl lUP
  have k9 : (1 : ℝ) ≤ (1 - u) * (1 + 9 / 10 ^ 10) := by rw [u_eq]; norm_num
  have h1' : g0.val - etaMin / 2 ≤ (M.mul_rn g0 (UP M)).val := by
    have m := mul_le_mul_of_nonneg_left k9 g00
    have e1 : g0.val * ((1 - u) * (1 + 9 / 10 ^ 10)) = (1 - u) * (g0.val * (1 + 9 / 10 ^ 10)) := by ring
    have := h1.2
    linarith
  have s2 := one_sub_mul_le_add_rn M f2 (add_nonneg h1.1 farv)
  set h := M.mul_rn g0 (UP M) with hh
  set g := M.add_rn h far with hg
  have gn0 : 0 ≤ g.val := le_trans (mul_nonneg u1 (add_nonneg h1.1 farv)) s2
  have h3 := mul_low M f3 gn0 (show (0 : ℝ) ≤ 1 + 9 / 10 ^ 10 by norm_num) le_rfl lUP
  have last : g0.val + far.val - 2 * etaMin ≤ g3.val := by
    have k : (1 : ℝ) ≤ (1 - u) * ((1 - u) * (1 + 9 / 10 ^ 10)) := by rw [u_eq]; norm_num
    have m := mul_le_mul_of_nonneg_left k (add_nonneg h1.1 farv)
    have m2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right s2 (show (0 : ℝ) ≤ 1 + 9 / 10 ^ 10 by norm_num)) u1
    have e1 : (h.val + far.val) * ((1 - u) * ((1 - u) * (1 + 9 / 10 ^ 10))) =
        (1 - u) * ((1 - u) * (h.val + far.val) * (1 + 9 / 10 ^ 10)) := by ring
    have := h3.2
    linarith
  -- the exact sums of the rows
  set w : Fin n → ℝ := fun c => ∑ i : Fin k, (radius i : ℝ) * (rows c (Fin.castAdd n2 i)).val with hw
  have r0 : ∀ i, (0 : ℝ) ≤ (radius i : ℝ) := fun i => le_trans (zpow_nonneg zero_le_two _) (rad i).1
  have w0 : ∀ c, 0 ≤ w c := fun c =>
    Finset.sum_nonneg fun i _ => mul_nonneg (r0 i) ((rows0 _ _).2 (frows _ _))
  have shift := cube_shift hn w0 z0 (show (0 : ℝ) ≤ 1001 * etaMin by linarith)
    (fun c => ((rowc c).2 (fz c)).2.2)
  have q0 : (0 : ℝ) ≤ 4 * Real.pi := by positivity
  have c4 : cbrt (4 * Real.pi) ≤ 3 := cbrt_le q0 (by norm_num) (by linarith)
  have sw0 : 0 ≤ ∑ c, w c ^ 3 := Finset.sum_nonneg fun c _ => pow_nonneg (w0 c) 3
  have G : cbrt (4 * Real.pi * ∑ c, w c ^ 3) ≤ g0.val + (2 : ℝ) ^ (-328 : ℤ) + 141141 * etaMin := by
    rw [cbrt_mul q0 sw0]
    refine (mul_le_mul_of_nonneg_left shift (cbrt_nonneg q0)).trans ?_
    rw [mul_add, ← cbrt_mul q0 s0]
    refine add_le_add root ?_
    have : 47 * (1001 * etaMin) = 47047 * etaMin := by ring
    rw [this]
    exact (mul_le_mul_of_nonneg_right c4 (by linarith)).trans (le_of_eq (by ring))
  have tiny : (2 : ℝ) ^ (-328 : ℤ) + 141143 * etaMin ≤ (2 : ℝ) ^ (-300 : ℤ) := by
    have a : etaMin ≤ (2 : ℝ) ^ (-328 : ℤ) := by
      rw [etaMin_eq]; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
    have b' : (2 : ℝ) ^ (-300 : ℤ) = 268435456 * 2 ^ (-328 : ℤ) := by
      rw [show (-300 : ℤ) = 28 + -328 by norm_num, zpow_add₀ (two_ne_zero' ℝ),
        show (2 : ℝ) ^ (28 : ℤ) = 268435456 by norm_num]
    have c : (0 : ℝ) ≤ 2 ^ (-328 : ℤ) := zpow_nonneg zero_le_two _
    linarith
  have main : cbrt (4 * Real.pi * ∑ c, w c ^ 3) + far.val ≤ (d : ℝ) + (2 : ℝ) ^ (-300 : ℤ) := by
    linarith
  refine ⟨test, entries, ⟨frows, ffar⟩, main, fun v F hv hF => ?_⟩
  change cbrt (4 * Real.pi * ∑ c, (∑ i : Fin k, (radius i : ℝ) * v c i) ^ 3) + F ≤ (d : ℝ) + 11 / 10 ^ 22
  set a : Fin n → ℝ := fun c => ∑ i : Fin k, (radius i : ℝ) * v c i with ha
  have a0 : ∀ c, 0 ≤ a c := fun c => Finset.sum_nonneg fun i _ => mul_nonneg (r0 i) (hv c i).1
  have aw : ∀ c, a c ≤ w c + 45 / 10 ^ 28 * (1001 / 1000) := by
    intro c
    have h : a c ≤ ∑ i : Fin k, ((radius i : ℝ) * (rows c (Fin.castAdd n2 i)).val + 45 / 10 ^ 31) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 := mul_le_mul_of_nonneg_left (hv c i).2 (r0 i)
      have h2 := mul_le_mul_of_nonneg_right (rad i).2 (show (0 : ℝ) ≤ 45 / 10 ^ 31 by norm_num)
      linarith
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    refine h.trans (add_le_add le_rfl ?_)
    have : (k : ℝ) ≤ 1001 := by exact_mod_cast (le_trans (Nat.le_add_right k n2) hk)
    exact (mul_le_mul_of_nonneg_right this (by norm_num)).trans (by norm_num)
  have shift2 := cube_shift hn a0 w0 (show (0 : ℝ) ≤ 45 / 10 ^ 28 * (1001 / 1000) by norm_num) aw
  have sa0 : 0 ≤ ∑ c, a c ^ 3 := Finset.sum_nonneg fun c _ => pow_nonneg (a0 c) 3
  have A : cbrt (4 * Real.pi * ∑ c, a c ^ 3) ≤ cbrt (4 * Real.pi * ∑ c, w c ^ 3) + 7 / 10 ^ 25 := by
    rw [cbrt_mul q0 sa0, cbrt_mul q0 sw0]
    refine (mul_le_mul_of_nonneg_left shift2 (cbrt_nonneg q0)).trans ?_
    rw [mul_add]
    refine add_le_add le_rfl ((mul_le_mul_of_nonneg_right c4 (by norm_num)).trans (by norm_num))
  have s300 : (2 : ℝ) ^ (-300 : ℤ) ≤ 1 / 10 ^ 30 := by
    have : (2 : ℝ) ^ (-300 : ℤ) ≤ 2 ^ (-100 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
    exact this.trans (by norm_num)
  have num : (1 : ℝ) / 10 ^ 30 + 7 / 10 ^ 25 + 1 / 10 ^ 21 ≤ 11 / 10 ^ 22 := by norm_num
  linarith

/-- There is a result, and the assumptions of `merge.contract` can hold: no busy cell, numbers 0. -/
example (M : ArithModel) : ∃ e d,
    (e, d) ∈ merge M (k := 1) (n2 := 0) (n := 0) (fun _ => 1) (fun _ => 0) 0 (fun c => c.elim0) float64Zero
      (fun _ : Fin 1 => float64Zero) := by
  have hz : float64Zero.IsFin := isFin_float64Zero
  have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (1000 : ℤ) := zpow_nonneg zero_le_two _
  obtain ⟨D, hD⟩ := _decimal_up.exists_result M float64Zero hz (by simp [val_float64Zero])
    (by rw [val_float64Zero]; exact h2)
  obtain ⟨fUP, -⟩ := UP_bounds M
  have f4 : (fourPi M).IsFin := by
    have small : ∀ x : ℝ, 0 ≤ x → x ≤ 4 → (lit M x).IsFin ∧ |(lit M x).val| ≤ 8 := by
      intro x x0 x4
      obtain ⟨f, v⟩ := one_le_om M x x0 (by linarith)
      refine ⟨f, ?_⟩
      have eight : IsFloat64Unbounded (8 : ℝ) := by
        have h := isFloat64Unbounded_zpow (e := 3) (by norm_num)
        rwa [show (2 : ℝ) ^ (3 : ℤ) = 8 by norm_num] at h
      rw [v]; exact abs_rn_le_of_abs_le M eight (by rw [abs_of_nonneg x0]; linarith)
    have om : (1024 : ℝ) ≤ omegaMax := le_trans (by norm_num) (two_zpow_le_omegaMax (e := 10) (by norm_num))
    have mulf : ∀ (a b : Float64Val) (A B : ℝ), a.IsFin → b.IsFin → |a.val| ≤ A → |b.val| ≤ B →
        IsFloat64Unbounded (A * B) → A * B ≤ 1024 → (M.mul_rn a b).IsFin ∧ |(M.mul_rn a b).val| ≤ A * B := by
      intro a b A B fa fb ha hb hu hAB
      have p : |a.val * b.val| ≤ A * B := by
        rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
      have f : (M.mul_rn a b).IsFin :=
        (mul_rn_isFin_iff M).2 ⟨fa, fb, abs_rn_le_omegaMax M (p.trans (hAB.trans om))⟩
      exact ⟨f, by rw [mul_rn_val M f]; exact abs_rn_le_of_abs_le M hu p⟩
    have pw : ∀ m : ℤ, -1074 ≤ m → IsFloat64Unbounded ((2 : ℝ) ^ m) := fun m hm => isFloat64Unbounded_zpow hm
    obtain ⟨a1, b1⟩ := small 4 (by norm_num) le_rfl
    obtain ⟨a2, b2⟩ := small Real.pi Real.pi_pos.le Real.pi_le_four
    obtain ⟨a3, b3⟩ := small 1 zero_le_one (by norm_num)
    obtain ⟨a4, b4⟩ := small (1 / 10 ^ 6) (by norm_num) (by norm_num)
    have p64 : IsFloat64Unbounded ((8 : ℝ) * 8) := by
      have h := pw 6 (by norm_num)
      rwa [show (2 : ℝ) ^ (6 : ℤ) = 8 * 8 by norm_num] at h
    have m1 := mulf _ _ 8 8 a1 a2 b1 b2 p64 (by norm_num)
    have s : (M.add_rn (lit M 1) (lit M (1 / 10 ^ 6))).IsFin ∧
        |(M.add_rn (lit M 1) (lit M (1 / 10 ^ 6))).val| ≤ 16 := by
      have sm : |(lit M 1).val + (lit M (1 / 10 ^ 6)).val| ≤ 16 :=
        (abs_add_le _ _).trans ((add_le_add b3 b4).trans (by norm_num))
      have f : (M.add_rn (lit M 1) (lit M (1 / 10 ^ 6))).IsFin :=
        (add_rn_isFin_iff M).2 ⟨a3, a4, abs_rn_le_omegaMax M (sm.trans (le_trans (by norm_num) om))⟩
      refine ⟨f, ?_⟩
      have p16 : IsFloat64Unbounded (16 : ℝ) := by
        have h := pw 4 (by norm_num)
        rwa [show (2 : ℝ) ^ (4 : ℤ) = 16 by norm_num] at h
      rw [add_rn_val M f]; exact abs_rn_le_of_abs_le M p16 sm
    have p1024 : IsFloat64Unbounded ((8 : ℝ) * 8 * 16) := by
      have h := pw 10 (by norm_num)
      rwa [show (2 : ℝ) ^ (10 : ℤ) = 8 * 8 * 16 by norm_num] at h
    exact (mulf _ _ (8 * 8) 16 m1.1 s.1 m1.2 s.2 p1024 (by norm_num)).1
  have zero_pow : ∀ p : ℝ, p ≠ 0 → float64Zero ∈ npPow float64Zero p := by
    intro p hp
    refine ⟨id, fun _ => ⟨hz, fun _ => ?_⟩⟩
    rw [val_float64Zero, Real.zero_rpow hp, sub_self, abs_zero]
    have : (0 : ℝ) ≤ 2 ^ (-1021 : ℤ) := zpow_nonneg zero_le_two _
    linarith
  have b0 : M.mul_rn (fourPi M) float64Zero = float64Zero := mul_rn_zero_right M f4
  have u0 : M.mul_rn float64Zero (UP M) = float64Zero := mul_rn_zero_left M fUP
  have third : (lit M (1 / 3)).val ≠ 0 := by
    rw [(one_le_om M (1 / 3) (by norm_num) (by norm_num)).2]
    intro h
    have a := rn_ge M (x := 1 / 3) (by norm_num)
    rw [h] at a
    have : etaMin ≤ 1 / 10 := eta_small.trans (by
      have : (2 : ℝ) ^ (-1070 : ℤ) ≤ 2 ^ (-4 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
      exact this.trans (by norm_num))
    have : (1 / 5 : ℝ) ≤ (1 - u) * (1 / 3) := by rw [u_eq]; norm_num
    linarith
  refine ⟨fun _ => D, D, (), by simp [Prog.mem_require], fun c => c.elim0, fun c => c.elim0, fun c => c.elim0,
    fun c => c.elim0, float64Zero, Or.inr ⟨rfl, rfl⟩, float64Zero, ?_, fun _ => D, fun _ => hD, D, ?_, rfl⟩
  · rw [b0]; exact zero_pow _ third
  · rw [u0, add_rn_zero_zero M, u0]; exact hD

end adjoint.norms_stage

#print axioms adjoint.norms_stage._decimal_up.contract
#print axioms adjoint.norms_stage.dot.exists_result
#print axioms adjoint.norms_stage.merge.contract
