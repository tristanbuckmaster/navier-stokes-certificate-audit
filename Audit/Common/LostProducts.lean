import Audit.Common.Float

/-!
# `cell_bounds`, "Why" (m): what tiny results can lose

The numbers of `adjoint/adjoint_defect.md`, (m). `η0 = 2^-1074`.

* `LostProducts.lost_linear`: the columns VALUE and GRADIENT are not here; this is the other part (THETA to GROWTH,
  REMAINDER, ROUNDING): a loss of `2^-1040` in each held modulus and of `10 η0` in each square and product.
* `LostProducts.lost_any`: the same for any count of terms up to `10^20` (the column SHARP).
* `LostProducts.lost_product`, `lost_cell`: VALUE and GRADIENT, where a loss is multiplied by the other factor.

That each held number loses at most what these statements assume is NOT proved: `cell_bounds` has no Lean model for
these columns.
-/

open NSOrbit

namespace LostProducts

/-! Powers with an exponent above 256 are not evaluated by `norm_num`; they are written as products first. -/

private lemma ten_263 : (10 : ℝ) ^ 263 = 10 ^ 200 * 10 ^ 63 := by rw [← pow_add]
private lemma ten_301 : (10 : ℝ) ^ 301 = 10 ^ 200 * 10 ^ 101 := by rw [← pow_add]
private lemma ten_316 : (10 : ℝ) ^ 316 = 10 ^ 200 * 10 ^ 116 := by rw [← pow_add]
private lemma ten_327 : (10 : ℝ) ^ 327 = 10 ^ 200 * 10 ^ 127 := by rw [← pow_add]

private lemma two_neg (n : ℕ) : (2 : ℝ) ^ (-(n : ℤ)) = ((2 : ℝ) ^ n)⁻¹ := by
  rw [zpow_neg, zpow_natCast]

private lemma eta_le : etaMin ≤ 4941 / 10 ^ 327 := by
  have e : (2 : ℝ) ^ 1074 = 2 ^ 250 * 2 ^ 250 * 2 ^ 250 * 2 ^ 250 * 2 ^ 74 := by
    rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
  have h : etaMin = ((2 : ℝ) ^ 1074)⁻¹ := two_neg 1074
  rw [h, e, ten_327]
  norm_num

private lemma l_le : (2 : ℝ) ^ (-1040 : ℤ) ≤ 849 / 10 ^ 316 := by
  have e : (2 : ℝ) ^ 1040 = 2 ^ 250 * 2 ^ 250 * 2 ^ 250 * 2 ^ 250 * 2 ^ 40 := by
    rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
  have h : (2 : ℝ) ^ (-1040 : ℤ) = ((2 : ℝ) ^ 1040)⁻¹ := two_neg 1040
  rw [h, e, ten_316]
  norm_num

private lemma sqrt_add_le' {a b : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) : Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  nlinarith [Real.sq_sqrt a0, Real.sq_sqrt b0, mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

private lemma minkowski_const {ι : Type*} (s : Finset ι) (f a : ι → ℝ) {c : ℝ} (f0 : ∀ i ∈ s, 0 ≤ f i)
    (_a0 : ∀ i ∈ s, 0 ≤ a i) (c0 : 0 ≤ c) :
    Real.sqrt (∑ i ∈ s, f i * (a i + c) ^ 2)
      ≤ Real.sqrt (∑ i ∈ s, f i * a i ^ 2) + c * Real.sqrt (∑ i ∈ s, f i) := by
  have S0 : 0 ≤ ∑ i ∈ s, f i * a i ^ 2 := Finset.sum_nonneg fun i hi => mul_nonneg (f0 i hi) (sq_nonneg _)
  have T0 : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg f0
  have cs : ∑ i ∈ s, f i * a i ≤ Real.sqrt (∑ i ∈ s, f i * a i ^ 2) * Real.sqrt (∑ i ∈ s, f i) := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt s (fun i => Real.sqrt (f i) * a i) (fun i => Real.sqrt (f i))
    have e1 : ∑ i ∈ s, Real.sqrt (f i) * a i * Real.sqrt (f i) = ∑ i ∈ s, f i * a i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [mul_right_comm, Real.mul_self_sqrt (f0 i hi)]
    have e2 : ∑ i ∈ s, (Real.sqrt (f i) * a i) ^ 2 = ∑ i ∈ s, f i * a i ^ 2 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [mul_pow, Real.sq_sqrt (f0 i hi)]
    have e3 : ∑ i ∈ s, Real.sqrt (f i) ^ 2 = ∑ i ∈ s, f i :=
      Finset.sum_congr rfl fun i hi => Real.sq_sqrt (f0 i hi)
    rwa [e1, e2, e3] at h
  rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg c0 (Real.sqrt_nonneg _)))]
  have e : ∑ i ∈ s, f i * (a i + c) ^ 2
      = ∑ i ∈ s, f i * a i ^ 2 + 2 * c * ∑ i ∈ s, f i * a i + c ^ 2 * ∑ i ∈ s, f i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  have k := mul_le_mul_of_nonneg_left cs (show 0 ≤ 2 * c by linarith)
  have q1 := Real.sq_sqrt S0
  have q2 := Real.sq_sqrt T0
  have r : (Real.sqrt (∑ i ∈ s, f i * a i ^ 2) + c * Real.sqrt (∑ i ∈ s, f i)) ^ 2
      = Real.sqrt (∑ i ∈ s, f i * a i ^ 2) ^ 2
        + 2 * c * (Real.sqrt (∑ i ∈ s, f i * a i ^ 2) * Real.sqrt (∑ i ∈ s, f i))
        + c ^ 2 * Real.sqrt (∑ i ∈ s, f i) ^ 2 := by ring
  rw [r, q1, q2]
  linarith

/-- **(m), THETA to GROWTH, REMAINDER, ROUNDING, SHARP.** A term has the exact modulus `x`, the held modulus `y`, the
held square `sq`, the factor `f` after the square and the held product `h`. -/
theorem lost_linear {ι : Type*} (s : Finset ι) (x y sq f h : ι → ℝ) (card : s.card ≤ 3 * 80401 * 10 ^ 4)
    (x0 : ∀ i ∈ s, 0 ≤ x i) (y0 : ∀ i ∈ s, 0 ≤ y i) (sq0 : ∀ i ∈ s, 0 ≤ sq i)
    (f0 : ∀ i ∈ s, 0 ≤ f i) (f1 : ∀ i ∈ s, f i ≤ 81 / 10 * 10 ^ 88) (h0 : ∀ i ∈ s, 0 ≤ h i)
    (modulus : ∀ i ∈ s, x i ≤ y i + (2 : ℝ) ^ (-1040 : ℤ))
    (square : ∀ i ∈ s, y i ^ 2 ≤ sq i + 10 * etaMin)
    (product : ∀ i ∈ s, f i * sq i ≤ h i + 10 * etaMin) :
    Real.sqrt (∑ i ∈ s, f i * x i ^ 2) ≤ Real.sqrt (∑ i ∈ s, h i) + 1 / 10 ^ 263 + 1 / 10 ^ 112 := by
  have eta0 : 0 < etaMin := by unfold etaMin; positivity
  set l : ℝ := (2 : ℝ) ^ (-1040 : ℤ) with hl
  have l0 : 0 < l := zpow_pos two_pos _
  set c : ℝ := Real.sqrt (10 * etaMin) + l with hc
  have c0 : 0 ≤ c := add_nonneg (Real.sqrt_nonneg _) l0.le
  have each : ∀ i ∈ s, x i ≤ Real.sqrt (sq i) + c := by
    intro i hi
    have a : y i ≤ Real.sqrt (sq i + 10 * etaMin) := Real.le_sqrt_of_sq_le (square i hi)
    have b := sqrt_add_le' (sq0 i hi) (show 0 ≤ 10 * etaMin by linarith)
    have := modulus i hi
    linarith
  have s1 : Real.sqrt (∑ i ∈ s, f i * x i ^ 2) ≤ Real.sqrt (∑ i ∈ s, f i * (Real.sqrt (sq i) + c) ^ 2) := by
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (f0 i hi))
    exact pow_le_pow_left₀ (x0 i hi) (each i hi) 2
  have s2 := minkowski_const s f (fun i => Real.sqrt (sq i)) f0 (fun i _ => Real.sqrt_nonneg _) c0
  have e : ∑ i ∈ s, f i * Real.sqrt (sq i) ^ 2 = ∑ i ∈ s, f i * sq i :=
    Finset.sum_congr rfl fun i hi => by rw [Real.sq_sqrt (sq0 i hi)]
  rw [e] at s2
  set N : ℝ := 3 * 80401 * 10 ^ 4 with hN
  have N0 : 0 ≤ N := by rw [hN]; positivity
  have cardR : (s.card : ℝ) ≤ N := by
    rw [hN]; exact_mod_cast card
  have sumf : ∑ i ∈ s, f i ≤ N * (81 / 10 * 10 ^ 88) := by
    refine (Finset.sum_le_card_nsmul s f _ f1).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right cardR (by positivity)
  have rootf : Real.sqrt (∑ i ∈ s, f i) ≤ 14 * 10 ^ 48 := by
    rw [Real.sqrt_le_left (by positivity)]
    refine sumf.trans ?_
    rw [hN]; norm_num
  have sumsq : ∑ i ∈ s, f i * sq i ≤ ∑ i ∈ s, h i + N * (10 * etaMin) := by
    refine (Finset.sum_le_sum product).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right cardR (by linarith))
  have H0 : 0 ≤ ∑ i ∈ s, h i := Finset.sum_nonneg h0
  have s3 : Real.sqrt (∑ i ∈ s, f i * sq i) ≤ Real.sqrt (∑ i ∈ s, h i) + Real.sqrt (N * (10 * etaMin)) :=
    (Real.sqrt_le_sqrt sumsq).trans (sqrt_add_le' H0 (mul_nonneg N0 (by linarith)))
  have eta : etaMin ≤ 4941 / 10 ^ 327 := eta_le
  have r10 : Real.sqrt (10 * etaMin) ≤ 7030 / 10 ^ 165 := by
    rw [Real.sqrt_le_left (by positivity)]
    refine (mul_le_mul_of_nonneg_left eta (by norm_num : (0 : ℝ) ≤ 10)).trans ?_
    rw [ten_327]
    norm_num
  have rN : Real.sqrt (N * (10 * etaMin)) ≤ 4 / 10 ^ 157 := by
    rw [Real.sqrt_le_left (by positivity)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left eta (by norm_num : (0 : ℝ) ≤ 10)) N0).trans ?_
    rw [hN, ten_327]; norm_num
  have lbound : l ≤ 849 / 10 ^ 316 := by rw [hl]; exact l_le
  have cf : c * Real.sqrt (∑ i ∈ s, f i) ≤ (7030 / 10 ^ 165 + 849 / 10 ^ 316) * (14 * 10 ^ 48) :=
    mul_le_mul (add_le_add r10 lbound) rootf (Real.sqrt_nonneg _) (by positivity)
  have num : (4 : ℝ) / 10 ^ 157 + (7030 / 10 ^ 165 + 849 / 10 ^ 316) * (14 * 10 ^ 48)
      ≤ 1 / 10 ^ 263 + 1 / 10 ^ 112 := by
    rw [ten_316, ten_263]; norm_num
  -- added step by step: `linarith` does not treat the powers above 10^256
  refine (s1.trans (s2.trans (add_le_add (s3.trans (add_le_add le_rfl rN)) cf))).trans ?_
  rw [add_assoc, add_assoc]
  exact add_le_add le_rfl num

/-- The losses of the two sums of squares at a sample (`p₀`, `y₀` of the page). -/
noncomputable def p0 : ℝ := 4 * 10 ^ 10 * etaMin
noncomputable def y0 : ℝ := 4 * 10 ^ 7 * etaMin

/-- **(m), VALUE and GRADIENT, one sample.** `P = sum rho_i |W_i|^2` (or with the gradients), `Z = |zeta|^2`, and `Y`
bounds `|zeta|`, `|W_i|`, `R |grad W_i|`; `A`, `B` are the two held factors. -/
theorem lost_product {P Z Y A B : ℝ} (P0 : 0 ≤ P) (Z0 : 0 ≤ Z) (PY : P ≤ 1000 * Y ^ 2) (ZY : Z ≤ Y ^ 2)
    (A0 : 0 ≤ A) (B0 : 0 ≤ B) (hA : P - p0 ≤ A) (hB : Z - y0 ≤ B) :
    (1 - 2 / 10 ^ 12) * (P * Z) ≤ A * B + 5 / 10 ^ 301 * Y ^ 2 := by
  have eta0 : 0 < etaMin := by unfold etaMin; positivity
  have eta : etaMin ≤ 4941 / 10 ^ 327 := eta_le
  have p00 : 0 ≤ p0 := by unfold p0; positivity
  have y00 : 0 ≤ y0 := by unfold y0; positivity
  have PZ : 0 ≤ P * Z := mul_nonneg P0 Z0
  have small : 10 ^ 12 * p0 ≤ 5 / 10 ^ 301 := by
    unfold p0
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left eta (by positivity)) (by positivity)).trans ?_
    rw [ten_327, ten_301]
    norm_num
  have same : 10 ^ 12 * y0 * 1000 = 10 ^ 12 * p0 := by unfold p0 y0; ring
  have bad : ∀ k : ℝ, k ≤ 5 / 10 ^ 301 → P * Z ≤ k * Y ^ 2 →
      (1 - 2 / 10 ^ 12) * (P * Z) ≤ A * B + 5 / 10 ^ 301 * Y ^ 2 := by
    intro k k5 h
    have a : (1 - 2 / 10 ^ 12) * (P * Z) ≤ 1 * (P * Z) := mul_le_mul_of_nonneg_right (by norm_num) PZ
    have b := mul_le_mul_of_nonneg_right k5 (sq_nonneg Y)
    have c := mul_nonneg A0 B0
    linarith
  by_cases hP : 10 ^ 12 * p0 ≤ P
  swap
  · refine bad _ small ?_
    exact mul_le_mul (le_of_lt (not_le.1 hP)) ZY Z0 (mul_nonneg (by positivity) p00)
  by_cases hZ : 10 ^ 12 * y0 ≤ Z
  swap
  · refine bad _ small ?_
    have h := mul_le_mul PY (le_of_lt (not_le.1 hZ)) Z0 (mul_nonneg (by norm_num) (sq_nonneg Y))
    refine h.trans (le_of_eq ?_)
    rw [← same]; ring
  have a : (1 - 1 / 10 ^ 12) * P ≤ A := by
    have : p0 ≤ 1 / 10 ^ 12 * P := by
      have := mul_le_mul_of_nonneg_left hP (show (0 : ℝ) ≤ 1 / 10 ^ 12 by positivity)
      refine le_trans (le_of_eq (by ring)) this
    linarith
  have b : (1 - 1 / 10 ^ 12) * Z ≤ B := by
    have : y0 ≤ 1 / 10 ^ 12 * Z := by
      have := mul_le_mul_of_nonneg_left hZ (show (0 : ℝ) ≤ 1 / 10 ^ 12 by positivity)
      refine le_trans (le_of_eq (by ring)) this
    linarith
  have ab := mul_le_mul a b (mul_nonneg (by norm_num) Z0) A0
  have c : (1 - 2 / 10 ^ 12) * (P * Z) ≤ (1 - 1 / 10 ^ 12) * P * ((1 - 1 / 10 ^ 12) * Z) := by
    have e : (1 - 1 / 10 ^ 12) * P * ((1 - 1 / 10 ^ 12) * Z) = (1 - 1 / 10 ^ 12) ^ 2 * (P * Z) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (by norm_num) PZ
  have d : (0 : ℝ) ≤ 5 / 10 ^ 301 * Y ^ 2 := mul_nonneg (by positivity) (sq_nonneg Y)
  linarith

/-- **(m), VALUE and GRADIENT, one cell.** `h` are the held products of the two factors (each loses at most `η0`), `S1`
the held sum of the cell, which the additions make smaller by less than `2e-10` of itself ("Why" (l)). The conclusion
has the form that `dual_norm_bounds.Contract` assumes for `S1`. -/
theorem lost_cell {ι : Type*} (s : Finset ι) (W P Z A B h : ι → ℝ) {Y S1 : ℝ} (Y80 : |Y| ≤ 10 ^ 80)
    (W0 : ∀ i ∈ s, 0 ≤ W i) (sumW : ∑ i ∈ s, W i ≤ 101 / 100 * 10 ^ 64)
    (P0 : ∀ i ∈ s, 0 ≤ P i) (Z0 : ∀ i ∈ s, 0 ≤ Z i) (PY : ∀ i ∈ s, P i ≤ 1000 * Y ^ 2) (ZY : ∀ i ∈ s, Z i ≤ Y ^ 2)
    (A0 : ∀ i ∈ s, 0 ≤ A i) (B0 : ∀ i ∈ s, 0 ≤ B i) (hA : ∀ i ∈ s, P i - p0 ≤ A i) (hB : ∀ i ∈ s, Z i - y0 ≤ B i)
    (h0 : ∀ i ∈ s, 0 ≤ h i) (product : ∀ i ∈ s, A i * B i ≤ h i + etaMin)
    (sum : (1 - 2 / 10 ^ 10) * ∑ i ∈ s, W i * h i ≤ S1) :
    Real.sqrt (∑ i ∈ s, W i * (P i * Z i)) ≤ Real.sqrt ((1 + 1 / 10 ^ 9) * S1) + 1 / 10 ^ 38 := by
  have eta0 : 0 < etaMin := by unfold etaMin; positivity
  have eta : etaMin ≤ 4941 / 10 ^ 327 := eta_le
  set k : ℝ := 1 - 2 / 10 ^ 12 with hk
  have k0 : 0 < k := by rw [hk]; norm_num
  have Y2 : Y ^ 2 ≤ (10 ^ 80) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) Y80 2
  have each : ∀ i ∈ s, W i * (k * (P i * Z i)) ≤ W i * h i + W i * (etaMin + 5 / 10 ^ 301 * Y ^ 2) := by
    intro i hi
    have a := lost_product (P0 i hi) (Z0 i hi) (PY i hi) (ZY i hi) (A0 i hi) (B0 i hi) (hA i hi) (hB i hi)
    have b := product i hi
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by rw [hk]; linarith) (W0 i hi)
  have total := Finset.sum_le_sum each
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at total
  have e : ∑ i ∈ s, W i * (k * (P i * Z i)) = k * ∑ i ∈ s, W i * (P i * Z i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e] at total
  set E := ∑ i ∈ s, W i * (P i * Z i) with hE
  set H := ∑ i ∈ s, W i * h i with hH
  have H0 : 0 ≤ H := Finset.sum_nonneg fun i hi => mul_nonneg (W0 i hi) (h0 i hi)
  have tail : (∑ i ∈ s, W i) * (etaMin + 5 / 10 ^ 301 * Y ^ 2)
      ≤ 101 / 100 * 10 ^ 64 * (4941 / 10 ^ 327 + 5 / 10 ^ 301 * (10 ^ 80) ^ 2) := by
    refine mul_le_mul sumW (add_le_add eta (mul_le_mul_of_nonneg_left Y2 (by positivity))) ?_ (by positivity)
    exact add_nonneg eta0.le (mul_nonneg (by positivity) (sq_nonneg _))
  have S10 : 0 ≤ S1 := le_trans (mul_nonneg (by norm_num) H0) sum
  have num : (101 : ℝ) / 100 * 10 ^ 64 * (4941 / 10 ^ 327 + 5 / 10 ^ 301 * (10 ^ 80) ^ 2) ≤ k * (51 / 10 ^ 78) := by
    rw [hk, ten_327, ten_301]; norm_num
  have main : H ≤ k * ((1 + 1 / 10 ^ 9) * S1) := by
    have c : 1 ≤ k * (1 + 1 / 10 ^ 9) * (1 - 2 / 10 ^ 10) := by rw [hk]; norm_num
    have a := mul_le_mul_of_nonneg_right c H0
    have b := mul_le_mul_of_nonneg_left sum (show 0 ≤ k * (1 + 1 / 10 ^ 9) from mul_nonneg k0.le (by positivity))
    rw [one_mul] at a
    have e1 : k * (1 + 1 / 10 ^ 9) * (1 - 2 / 10 ^ 10) * H = k * (1 + 1 / 10 ^ 9) * ((1 - 2 / 10 ^ 10) * H) := by ring
    have e2 : k * (1 + 1 / 10 ^ 9) * S1 = k * ((1 + 1 / 10 ^ 9) * S1) := by ring
    linarith
  have Ele : E ≤ (1 + 1 / 10 ^ 9) * S1 + 51 / 10 ^ 78 := by
    refine le_of_mul_le_mul_left ?_ k0
    rw [mul_add]
    linarith
  have X0 : 0 ≤ (1 + 1 / 10 ^ 9) * S1 := mul_nonneg (by positivity) S10
  refine (Real.sqrt_le_sqrt Ele).trans ((sqrt_add_le' X0 (by positivity)).trans (add_le_add le_rfl ?_))
  rw [Real.sqrt_le_left (by positivity)]
  norm_num

/-- The hypotheses of `lost_cell` can hold together: one sample with all numbers 1. -/
example : Real.sqrt (∑ _i : Fin 1, (1 : ℝ) * (1 * 1)) ≤ Real.sqrt ((1 + 1 / 10 ^ 9) * 1) + 1 / 10 ^ 38 := by
  have p00 : (0 : ℝ) ≤ p0 := by unfold p0 etaMin; positivity
  have y00 : (0 : ℝ) ≤ y0 := by unfold y0 etaMin; positivity
  have eta : (0 : ℝ) ≤ etaMin := by unfold etaMin; positivity
  refine lost_cell Finset.univ (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1)
    (Y := 1) (S1 := 1) (by norm_num) (by simp) (by simp; norm_num) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by intro i _; linarith) (by intro i _; linarith) (by simp) (by intro i _; linarith)
    (by simp; norm_num)

/-! ## `cell_bounds`, "Why" (m): any count of terms -/

private lemma root_add {a b : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) : Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  nlinarith [Real.sq_sqrt a0, Real.sq_sqrt b0, mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

private lemma root_shift {ι : Type*} (s : Finset ι) (f a : ι → ℝ) {c : ℝ} (f0 : ∀ i ∈ s, 0 ≤ f i) (c0 : 0 ≤ c) :
    Real.sqrt (∑ i ∈ s, f i * (a i + c) ^ 2)
      ≤ Real.sqrt (∑ i ∈ s, f i * a i ^ 2) + c * Real.sqrt (∑ i ∈ s, f i) := by
  have S0 : 0 ≤ ∑ i ∈ s, f i * a i ^ 2 := Finset.sum_nonneg fun i hi => mul_nonneg (f0 i hi) (sq_nonneg _)
  have T0 : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg f0
  have cs : ∑ i ∈ s, f i * a i ≤ Real.sqrt (∑ i ∈ s, f i * a i ^ 2) * Real.sqrt (∑ i ∈ s, f i) := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt s (fun i => Real.sqrt (f i) * a i) (fun i => Real.sqrt (f i))
    have e1 : ∑ i ∈ s, Real.sqrt (f i) * a i * Real.sqrt (f i) = ∑ i ∈ s, f i * a i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [mul_right_comm, Real.mul_self_sqrt (f0 i hi)]
    have e2 : ∑ i ∈ s, (Real.sqrt (f i) * a i) ^ 2 = ∑ i ∈ s, f i * a i ^ 2 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [mul_pow, Real.sq_sqrt (f0 i hi)]
    have e3 : ∑ i ∈ s, Real.sqrt (f i) ^ 2 = ∑ i ∈ s, f i :=
      Finset.sum_congr rfl fun i hi => Real.sq_sqrt (f0 i hi)
    rwa [e1, e2, e3] at h
  rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg c0 (Real.sqrt_nonneg _)))]
  have e : ∑ i ∈ s, f i * (a i + c) ^ 2
      = ∑ i ∈ s, f i * a i ^ 2 + 2 * c * ∑ i ∈ s, f i * a i + c ^ 2 * ∑ i ∈ s, f i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  have k := mul_le_mul_of_nonneg_left cs (show 0 ≤ 2 * c by linarith)
  have q1 := Real.sq_sqrt S0
  have q2 := Real.sq_sqrt T0
  have r : (Real.sqrt (∑ i ∈ s, f i * a i ^ 2) + c * Real.sqrt (∑ i ∈ s, f i)) ^ 2
      = Real.sqrt (∑ i ∈ s, f i * a i ^ 2) ^ 2
        + 2 * c * (Real.sqrt (∑ i ∈ s, f i * a i ^ 2) * Real.sqrt (∑ i ∈ s, f i))
        + c ^ 2 * Real.sqrt (∑ i ∈ s, f i) ^ 2 := by ring
  rw [r, q1, q2]
  linarith

private lemma tiny {n : ℤ} (h : n ≤ -700) : (2 : ℝ) ^ n ≤ 1 / 10 ^ 200 := by
  have p : (10 : ℝ) ^ 200 ≤ 2 ^ 700 := by
    calc (10 : ℝ) ^ 200 ≤ 10 ^ 210 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ = (10 ^ 3) ^ 70 := by rw [← pow_mul]
      _ ≤ (2 ^ 10) ^ 70 := pow_le_pow_left₀ (by positivity) (by norm_num) 70
      _ = 2 ^ 700 := by rw [← pow_mul]
  refine (zpow_le_zpow_right₀ one_le_two h).trans ?_
  rw [show (-700 : ℤ) = -((700 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, one_div]
  exact inv_anti₀ (by positivity) p

/-- **(m) with any count of terms** (SHARP has up to `1000 * 3 * 201 * 10^4`, more than `lost_linear` allows): with at
most `10^20` terms and factors of sum at most `10^100` the losses of `2^-1040` in each modulus and of `10 η0` in each
square and product change the root by at most `1e-38`. -/
theorem lost_any {ι : Type*} (s : Finset ι) (x y sq f h : ι → ℝ) (card : s.card ≤ 10 ^ 20)
    (sumf : ∑ i ∈ s, f i ≤ 10 ^ 100) (x0 : ∀ i ∈ s, 0 ≤ x i) (sq0 : ∀ i ∈ s, 0 ≤ sq i) (f0 : ∀ i ∈ s, 0 ≤ f i)
    (h0 : ∀ i ∈ s, 0 ≤ h i) (modulus : ∀ i ∈ s, x i ≤ y i + (2 : ℝ) ^ (-1040 : ℤ)) (y0 : ∀ i ∈ s, 0 ≤ y i)
    (square : ∀ i ∈ s, y i ^ 2 ≤ sq i + 10 * etaMin) (product : ∀ i ∈ s, f i * sq i ≤ h i + 10 * etaMin) :
    Real.sqrt (∑ i ∈ s, f i * x i ^ 2) ≤ Real.sqrt (∑ i ∈ s, h i) + 1 / 10 ^ 38 := by
  have eta0 : 0 < etaMin := by unfold etaMin; positivity
  have eta : etaMin ≤ 1 / 10 ^ 200 := by
    unfold etaMin; exact tiny (by norm_num)
  set l : ℝ := (2 : ℝ) ^ (-1040 : ℤ) with hl
  have l0 : 0 < l := zpow_pos two_pos _
  have lb : l ≤ 1 / 10 ^ 200 := tiny (by norm_num)
  set c : ℝ := Real.sqrt (10 * etaMin) + l with hc
  have c0 : 0 ≤ c := add_nonneg (Real.sqrt_nonneg _) l0.le
  have each : ∀ i ∈ s, x i ≤ Real.sqrt (sq i) + c := by
    intro i hi
    have a : y i ≤ Real.sqrt (sq i + 10 * etaMin) := Real.le_sqrt_of_sq_le (square i hi)
    have b := root_add (sq0 i hi) (show 0 ≤ 10 * etaMin by linarith)
    have := modulus i hi
    linarith
  have s1 : Real.sqrt (∑ i ∈ s, f i * x i ^ 2) ≤ Real.sqrt (∑ i ∈ s, f i * (Real.sqrt (sq i) + c) ^ 2) := by
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (f0 i hi))
    exact pow_le_pow_left₀ (x0 i hi) (each i hi) 2
  have s2 := root_shift s f (fun i => Real.sqrt (sq i)) f0 c0
  have e : ∑ i ∈ s, f i * Real.sqrt (sq i) ^ 2 = ∑ i ∈ s, f i * sq i :=
    Finset.sum_congr rfl fun i hi => by rw [Real.sq_sqrt (sq0 i hi)]
  rw [e] at s2
  have cardR : (s.card : ℝ) ≤ 10 ^ 20 := by exact_mod_cast card
  have sumsq : ∑ i ∈ s, f i * sq i ≤ ∑ i ∈ s, h i + 10 ^ 20 * (10 * etaMin) := by
    refine (Finset.sum_le_sum product).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right cardR (by linarith))
  have s3 : Real.sqrt (∑ i ∈ s, f i * sq i)
      ≤ Real.sqrt (∑ i ∈ s, h i) + Real.sqrt (10 ^ 20 * (10 * etaMin)) :=
    (Real.sqrt_le_sqrt sumsq).trans (root_add (Finset.sum_nonneg h0) (mul_nonneg (by positivity) (by linarith)))
  have r1 : Real.sqrt (10 * etaMin) ≤ 1 / 10 ^ 99 := by
    rw [Real.sqrt_le_left (by positivity)]
    refine (mul_le_mul_of_nonneg_left eta (by norm_num : (0 : ℝ) ≤ 10)).trans ?_
    norm_num
  have r2 : Real.sqrt (10 ^ 20 * (10 * etaMin)) ≤ 1 / 10 ^ 89 := by
    rw [Real.sqrt_le_left (by positivity)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left eta (by norm_num : (0 : ℝ) ≤ 10))
      (by positivity)).trans ?_
    norm_num
  have r3 : Real.sqrt (∑ i ∈ s, f i) ≤ 10 ^ 50 := by
    rw [Real.sqrt_le_left (by positivity)]
    exact sumf.trans (le_of_eq (by rw [← pow_mul]))
  have cl : c ≤ 2 / 10 ^ 99 := by
    have : (1 : ℝ) / 10 ^ 200 ≤ 1 / 10 ^ 99 := by norm_num
    have e2 : (2 : ℝ) / 10 ^ 99 = 1 / 10 ^ 99 + 1 / 10 ^ 99 := by ring
    linarith
  have cf : c * Real.sqrt (∑ i ∈ s, f i) ≤ 2 / 10 ^ 99 * 10 ^ 50 :=
    mul_le_mul cl r3 (Real.sqrt_nonneg _) (by positivity)
  have num : (1 : ℝ) / 10 ^ 89 + 2 / 10 ^ 99 * 10 ^ 50 ≤ 1 / 10 ^ 38 := by norm_num
  refine (s1.trans (s2.trans (add_le_add (s3.trans (add_le_add le_rfl r2)) cf))).trans ?_
  rw [add_assoc]
  exact add_le_add le_rfl num

/-- One term, everything 0. -/
example : Real.sqrt (∑ _i ∈ ({()} : Finset Unit), (0 : ℝ) * 0 ^ 2)
    ≤ Real.sqrt (∑ _i ∈ ({()} : Finset Unit), (0 : ℝ)) + 1 / 10 ^ 38 := by
  have e : 0 ≤ etaMin := by unfold etaMin; positivity
  have l : (0 : ℝ) ≤ 0 + (2 : ℝ) ^ (-1040 : ℤ) := by
    rw [zero_add]; exact zpow_nonneg zero_le_two _
  refine lost_any ({()} : Finset Unit) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) ?_ ?_
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => l)
    (fun _ _ => le_rfl) (fun _ _ => ?_) (fun _ _ => ?_)
  · rw [Finset.card_singleton]; norm_num
  · rw [Finset.sum_const_zero]; positivity
  · change (0 : ℝ) ^ 2 ≤ 0 + 10 * etaMin
    rw [zero_pow two_ne_zero, zero_add]; linarith
  · change (0 : ℝ) * 0 ≤ 0 + 10 * etaMin
    rw [mul_zero, zero_add]; linarith

end LostProducts

#print axioms LostProducts.lost_linear
#print axioms LostProducts.lost_product
#print axioms LostProducts.lost_cell
#print axioms LostProducts.lost_any
