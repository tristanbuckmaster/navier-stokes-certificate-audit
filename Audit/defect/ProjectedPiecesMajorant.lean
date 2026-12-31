import Audit.Common.Library

/-!
# `defect/projected.py`, `log_majorant`: the three disc rules in exact arithmetic

Page: `projected.md`, `log_majorant`. **This is not the contract of `log_majorant`.** Proved here are only the exact
inclusions behind its three helpers, with no rounding:

* `reciprocal` (lines 156-159): `recip_disc`;
* `disc_product` (lines 169-171): `product_disc`;
* `bernstein_log` (lines 162-166): `bernstein_disc` (step 1 of *Why*, the exact bound of `|P_d|`).

The whole bound in exact arithmetic is in `ProjectedMajorantExact.lean`. **By hand:** that the held numbers lose at most
0.06 against it, so `|J| ≤ exp(M + 0.06)`.
-/

open Polynomial
open Polynomial.Chebyshev (T)

namespace defect.projected.log_majorant

/-- `reciprocal`: a disc of radius `δ` about `c` that does not contain 0. -/
theorem recip_disc {s c v : ℂ} {δ : ℝ} (h : ‖s - c‖ ≤ δ) (pole : 0 < ‖c‖ - δ) :
    s ≠ 0 ∧ ‖v / s - v / c‖ ≤ ‖v‖ * (δ / (‖c‖ * (‖c‖ - δ))) := by
  have δ0 : 0 ≤ δ := (norm_nonneg _).trans h
  have c0 : 0 < ‖c‖ := by linarith
  have c1 : c ≠ 0 := norm_pos_iff.1 c0
  have low : ‖c‖ - δ ≤ ‖s‖ := by
    have := norm_sub_norm_le c s
    rw [norm_sub_rev] at this
    linarith
  have s1 : s ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le pole low)
  refine ⟨s1, ?_⟩
  have e : v / s - v / c = v * ((c - s) / (s * c)) := by
    field_simp
  rw [e, norm_mul, norm_div, norm_mul, norm_sub_rev]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [mul_comm ‖c‖]
  exact div_le_div₀ δ0 h (mul_pos pole c0) (mul_le_mul_of_nonneg_right low c0.le)

/-- `disc_product`. -/
theorem product_disc {x y c d : ℂ} {ex ey : ℝ} (hx : ‖x - c‖ ≤ ex) (hy : ‖y - d‖ ≤ ey) :
    ‖x * y - c * d‖ ≤ ‖c‖ * ey + ‖d‖ * ex + ex * ey := by
  have e : x * y - c * d = c * (y - d) + d * (x - c) + (x - c) * (y - d) := by ring
  have ex0 : 0 ≤ ex := (norm_nonneg _).trans hx
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
  · rw [norm_mul]
    exact mul_le_mul hx hy (norm_nonneg _) ex0

/-- `T_j` at a point of the Joukowsky map. -/
lemma eval_T_joukowsky (w : ℂ) (w0 : w ≠ 0) :
    ∀ n : ℕ, (T ℂ (n : ℤ)).eval ((w + w⁻¹) / 2) = (w ^ n + (w⁻¹) ^ n) / 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | k + 2 =>
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      have e : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; ring
      have e1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
      rw [e, Polynomial.Chebyshev.T_add_two, eval_sub, eval_mul, eval_mul, eval_ofNat, eval_X, ← e1, h1, h0]
      have i : w * w⁻¹ = 1 := mul_inv_cancel₀ w0
      simp only [pow_succ]
      linear_combination ((w ^ k + (w⁻¹) ^ k) / 2) * i

/-- The number whose logarithm `bernstein_log` returns. -/
noncomputable def base (axis : ℝ) : ℝ := axis + Real.sqrt (axis * axis - 1)

/-- Each complex `ξ` is `(w + 1/w)/2` with `|w| = base(max(A, 1))`, `A = (|ξ-1| + |ξ+1|)/2`. -/
lemma joukowsky_of (ξ : ℂ) :
    ∃ w : ℂ, w ≠ 0 ∧ 1 ≤ ‖w‖ ∧ ξ = (w + w⁻¹) / 2 ∧ (‖ξ - 1‖ + ‖ξ + 1‖) / 2 = (‖w‖ + ‖w‖⁻¹) / 2 := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_eq_mul_self (ξ * ξ - 1)
  have prod : (ξ + z) * (ξ - z) = 1 := by linear_combination hz
  have key : ∀ w : ℂ, w ≠ 0 → 1 ≤ ‖w‖ → ξ = (w + w⁻¹) / 2 →
      ∃ w : ℂ, w ≠ 0 ∧ 1 ≤ ‖w‖ ∧ ξ = (w + w⁻¹) / 2 ∧ (‖ξ - 1‖ + ‖ξ + 1‖) / 2 = (‖w‖ + ‖w‖⁻¹) / 2 := by
    intro w w0 w1 e
    refine ⟨w, w0, w1, e, ?_⟩
    have a : ξ - 1 = (w - 1) * (w - 1) / (2 * w) := by
      rw [e]
      field_simp
      ring
    have b : ξ + 1 = (w + 1) * (w + 1) / (2 * w) := by
      rw [e]
      field_simp
      ring
    have n0 : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 w0
    have par : ‖w - 1‖ * ‖w - 1‖ + ‖w + 1‖ * ‖w + 1‖ = 2 * (‖w‖ * ‖w‖) + 2 := by
      have := parallelogram_law_with_norm ℝ w 1
      rw [norm_one] at this
      linarith
    rw [a, b, norm_div, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_two, ← add_div, par]
    field_simp
  have p1 : ξ + z ≠ 0 := left_ne_zero_of_mul_eq_one prod
  have m1 : ξ - z ≠ 0 := right_ne_zero_of_mul_eq_one prod
  have i1 : (ξ + z)⁻¹ = ξ - z := inv_eq_of_mul_eq_one_right prod
  have i2 : (ξ - z)⁻¹ = ξ + z := inv_eq_of_mul_eq_one_left prod
  by_cases big : 1 ≤ ‖ξ + z‖
  · refine key _ p1 big ?_
    rw [i1]
    ring
  · have n := congrArg (‖·‖) prod
    simp only [norm_mul, norm_one] at n
    have m : 1 ≤ ‖ξ - z‖ := by
      by_contra c
      have := mul_lt_mul'' (lt_of_not_ge big) (lt_of_not_ge c) (norm_nonneg _) (norm_nonneg _)
      linarith
    refine key _ m1 m ?_
    rw [i2]
    ring

lemma base_cosh {r : ℝ} (r1 : 1 ≤ r) : base ((r + r⁻¹) / 2) = r := by
  have r0 : 0 < r := by linarith
  have d : 0 ≤ (r - r⁻¹) / 2 := by
    have : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ r1
    linarith
  have e : (r + r⁻¹) / 2 * ((r + r⁻¹) / 2) - 1 = ((r - r⁻¹) / 2) ^ 2 := by
    field_simp
    ring
  unfold base
  rw [e, Real.sqrt_sq d]
  ring

lemma base_mono {a b : ℝ} (a1 : 1 ≤ a) (h : a ≤ b) : base a ≤ base b := by
  unfold base
  refine add_le_add h (Real.sqrt_le_sqrt ?_)
  have := mul_le_mul h h (by linarith) (by linarith)
  linarith

/-- `bernstein_log(ξ₀, e)` bounds a degree of each `T_j` on the disc of radius `e` about `ξ₀`. -/
theorem bernstein_disc {ξ ξ₀ : ℂ} {e : ℝ} (h : ‖ξ - ξ₀‖ ≤ e) (j : ℕ) :
    ‖(T ℂ (j : ℤ)).eval ξ‖ ≤ base (max ((‖ξ₀ - 1‖ + ‖ξ₀ + 1‖) / 2 + e) 1) ^ j := by
  obtain ⟨w, w0, w1, ew, ax⟩ := joukowsky_of ξ
  have moved : (‖ξ - 1‖ + ‖ξ + 1‖) / 2 ≤ (‖ξ₀ - 1‖ + ‖ξ₀ + 1‖) / 2 + e := by
    have a := norm_add_le (ξ₀ - 1) (ξ - ξ₀)
    have b := norm_add_le (ξ₀ + 1) (ξ - ξ₀)
    rw [show ξ₀ - 1 + (ξ - ξ₀) = ξ - 1 by ring] at a
    rw [show ξ₀ + 1 + (ξ - ξ₀) = ξ + 1 by ring] at b
    linarith
  have one : 1 ≤ (‖w‖ + ‖w‖⁻¹) / 2 := by
    have n0 : 0 < ‖w‖ := by linarith
    have e2 : (‖w‖ + ‖w‖⁻¹) / 2 - 1 = (‖w‖ - 1) ^ 2 / (2 * ‖w‖) := by
      field_simp
      ring
    have : 0 ≤ (‖w‖ - 1) ^ 2 / (2 * ‖w‖) := div_nonneg (sq_nonneg _) (by positivity)
    linarith
  have le : ‖w‖ ≤ base (max ((‖ξ₀ - 1‖ + ‖ξ₀ + 1‖) / 2 + e) 1) := by
    refine le_trans (le_of_eq (base_cosh w1).symm) (base_mono one ?_)
    rw [← ax]
    exact moved.trans (le_max_left _ _)
  refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) le j)
  have v := eval_T_joukowsky w w0 j
  rw [← ew] at v
  rw [v, norm_div, Complex.norm_two, div_le_iff₀ two_pos]
  refine (norm_add_le _ _).trans ?_
  rw [norm_pow, norm_pow, norm_inv]
  have inv1 : ‖w‖⁻¹ ≤ ‖w‖ := le_trans (inv_le_one_of_one_le₀ w1) w1
  have := pow_le_pow_left₀ (inv_nonneg.2 (norm_nonneg w)) inv1 j
  linarith

/-- The example of step 1: a sum `Σ c_j T_j` with `c_j ≥ 0`, `Σ c_j = 1`, of degree `≤ d`. -/
theorem bernstein_sum {ξ ξ₀ : ℂ} {e : ℝ} (h : ‖ξ - ξ₀‖ ≤ e) (d : ℕ) (c : ℕ → ℝ) (c0 : ∀ j, 0 ≤ c j)
    (c1 : ∑ j ∈ Finset.range (d + 1), c j = 1) :
    ‖∑ j ∈ Finset.range (d + 1), (c j : ℂ) * (T ℂ (j : ℤ)).eval ξ‖ ≤
      base (max ((‖ξ₀ - 1‖ + ‖ξ₀ + 1‖) / 2 + e) 1) ^ d := by
  set A := max ((‖ξ₀ - 1‖ + ‖ξ₀ + 1‖) / 2 + e) 1 with hA
  have b1 : 1 ≤ base A := by
    have : 1 ≤ A := le_max_right _ _
    unfold base
    linarith [Real.sqrt_nonneg (A * A - 1)]
  refine (norm_sum_le _ _).trans ?_
  have each : ∀ j ∈ Finset.range (d + 1), ‖(c j : ℂ) * (T ℂ (j : ℤ)).eval ξ‖ ≤ c j * base A ^ d := by
    intro j hj
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (c0 j)]
    refine mul_le_mul_of_nonneg_left ((bernstein_disc h j).trans ?_) (c0 j)
    exact pow_le_pow_right₀ b1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
  refine (Finset.sum_le_sum each).trans (le_of_eq ?_)
  rw [← Finset.sum_mul, c1, one_mul]

/-- The hypotheses of the four statements can be met: discs of radius 0 about 1, and the sum with one term `T_0`. -/
example : (‖(1 : ℂ) - 1‖ ≤ (0 : ℝ) ∧ (0 : ℝ) < ‖(1 : ℂ)‖ - 0) ∧ (∀ j : ℕ, (0 : ℝ) ≤ if j = 0 then 1 else 0) ∧
    ∑ j ∈ Finset.range (0 + 1), (if j = 0 then (1 : ℝ) else 0) = 1 := by
  refine ⟨by simp, fun j => by split_ifs <;> norm_num, by simp⟩

end defect.projected.log_majorant
