import Audit.Common.Float

/-!
# A library result within `c` units of the last place of the correctly rounded value

The tables of the CUDA guide state the error of a function as the number of doubles between the result and the correctly
rounded value `y = RN x`. Here: what this gives for the distance to the exact value `x`.

For `x` in the normal range and `y` in `[2^k, 2^(k+1))`, a result `r` with `|r - y| ≤ c * 2^(k-52)` has
`|r - x| ≤ (2c+1) u x`: 1 ulp gives `3u`, 2 ulp (`hypot`, the modulus of a complex number) `5u`, 3 ulp `7u`.
For `x < 2^-1022` the unit is `etaMin`.
-/

open NSOrbit NSOrbit.KitFloat

namespace Hand

theorem ulp_of_rounded (M : ArithModel) {x r c : ℝ} {k : ℤ} (hk : -1021 ≤ k) (hx : (2 : ℝ) ^ (-1022 : ℤ) ≤ x)
    (lo : (2 : ℝ) ^ k ≤ M.rn x) (c0 : 0 ≤ c) (cs : c ≤ 100) (h : |r - M.rn x| ≤ c * (2 * u * (2 : ℝ) ^ k)) :
    |r - x| ≤ (2 * c + 1) * u * x := by
  have u0 : (0 : ℝ) < u := by unfold u; positivity
  have us : u ≤ 1 / 1000 := by unfold u; norm_num
  have x0 : (0 : ℝ) < x := lt_of_lt_of_le (by positivity) hx
  have p0 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have err : |M.rn x - x| ≤ u * x := rn_rel_err_pos M hx
  have tri : |r - x| ≤ |r - M.rn x| + |M.rn x - x| := abs_sub_le _ _ _
  rcases le_or_gt ((2 : ℝ) ^ k) x with hxk | hxk
  · have e1 : c * (2 * u * (2 : ℝ) ^ k) ≤ c * (2 * u * x) := by
      apply mul_le_mul_of_nonneg_left _ c0
      exact mul_le_mul_of_nonneg_left hxk (by positivity)
    have e2 : c * (2 * u * x) + u * x = (2 * c + 1) * u * x := by ring
    linarith
  · have top : M.rn x ≤ (2 : ℝ) ^ k := rn_le_of_le M (isFloat64Unbounded_zpow (by omega)) hxk.le
    have y : M.rn x = (2 : ℝ) ^ k := le_antisymm top lo
    have f : IsFloat64Unbounded ((2 : ℝ) ^ k * (1 - u)) := by
      have e : (2 : ℝ) ^ k * (1 - u) = (((2 : ℤ) ^ 53 - 1 : ℤ) : ℝ) * (2 : ℝ) ^ (k - 53) := by
        rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
        unfold u
        push_cast
        rw [show ((2 : ℝ) ^ (53 : ℤ)) = 2 ^ (53 : ℕ) by norm_cast]
        rw [show ((2 : ℝ) ^ (-53 : ℤ)) = (2 ^ (53 : ℕ))⁻¹ by rw [zpow_neg]; norm_cast]
        field_simp
        norm_num
      exact ⟨(2 : ℤ) ^ 53 - 1, k - 53, by norm_num, by omega, e⟩
    have near := M.rn_nearest x _ f
    rw [y, abs_of_pos (by linarith : (0 : ℝ) < (2 : ℝ) ^ k - x)] at near
    have pu : (0 : ℝ) < (2 : ℝ) ^ k * u := mul_pos p0 u0
    have half : (2 : ℝ) ^ k * (1 - u / 2) ≤ x := by
      rcases le_or_gt ((2 : ℝ) ^ k * (1 - u)) x with g | g
      · rw [abs_sub_comm, abs_of_nonneg (by linarith : (0 : ℝ) ≤ x - (2 : ℝ) ^ k * (1 - u))] at near
        nlinarith
      · rw [abs_of_pos (by linarith : (0 : ℝ) < (2 : ℝ) ^ k * (1 - u) - x)] at near
        nlinarith
    have dy : |M.rn x - x| ≤ (2 : ℝ) ^ k * (u / 2) := by
      rw [y, abs_of_pos (by linarith : (0 : ℝ) < (2 : ℝ) ^ k - x)]
      nlinarith
    have cu : (2 * c + 1) * u ≤ 1 := by
      have : (2 * c + 1) * u ≤ 201 * (1 / 1000) :=
        mul_le_mul (by linarith) us u0.le (by norm_num)
      linarith
    have key : c * (2 * u * (2 : ℝ) ^ k) + (2 : ℝ) ^ k * (u / 2) ≤ (2 * c + 1) * u * x := by
      have s : (2 * c + 1) * u * ((2 : ℝ) ^ k * (1 - u / 2)) ≤ (2 * c + 1) * u * x :=
        mul_le_mul_of_nonneg_left half (by positivity)
      have t : (2 * c + 1) * u * ((2 : ℝ) ^ k * u) ≤ 1 * ((2 : ℝ) ^ k * u) :=
        mul_le_mul_of_nonneg_right cu pu.le
      nlinarith
    linarith

/-- Below `2^-1022` (also the first normal binade, whose unit is `etaMin` as well). -/
theorem ulp_of_rounded_small (M : ArithModel) {x r c : ℝ} (x0 : 0 ≤ x) (hx : x ≤ (2 : ℝ) ^ (-1022 : ℤ))
    (h : |r - M.rn x| ≤ c * etaMin) : |r - x| ≤ (c + 1) * etaMin := by
  have err : |M.rn x - x| ≤ u * |x| + etaMin / 2 := abs_rn_sub_le M x
  have tri : |r - x| ≤ |r - M.rn x| + |M.rn x - x| := abs_sub_le _ _ _
  have e : u * (2 : ℝ) ^ (-1022 : ℤ) = etaMin / 2 := by
    unfold u etaMin
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), eq_div_iff (by norm_num : (2 : ℝ) ≠ 0),
      ← zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  have ux : u * |x| ≤ etaMin / 2 := by
    rw [abs_of_nonneg x0, ← e]
    exact mul_le_mul_of_nonneg_left hx (by unfold u; positivity)
  have : (c + 1) * etaMin = c * etaMin + etaMin := by ring
  linarith

/-- The case of `hypot` and of the modulus of a complex number: 2 ulp give `5u`. -/
theorem modulus_five (M : ArithModel) {x r : ℝ} {k : ℤ} (hk : -1021 ≤ k) (hx : (2 : ℝ) ^ (-1022 : ℤ) ≤ x)
    (lo : (2 : ℝ) ^ k ≤ M.rn x) (h : |r - M.rn x| ≤ 2 * (2 * u * (2 : ℝ) ^ k)) : |r - x| ≤ 5 * u * x := by
  have := ulp_of_rounded M hk hx lo (by norm_num : (0 : ℝ) ≤ 2) (by norm_num) h
  linarith

end Hand

#print axioms Hand.ulp_of_rounded
#print axioms Hand.ulp_of_rounded_small
#print axioms Hand.modulus_five
