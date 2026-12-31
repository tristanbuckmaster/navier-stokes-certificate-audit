import Mathlib

/-!
# Elementary facts on rounded numbers

Neutral mathematics, used by `EnclosuresCellDeriv.lean` and `EnclosuresCellProof.lean`: bounds for a number near
another one, and a rounded product with a factor near `10^-13` that does not underflow.
-/

namespace sum_err

open Finset

theorem near_bounds (u b H : ℝ) (hu0 : 0 ≤ u) (hu : u ≤ 1 / 10 ^ 15) (h1 : (2 : ℝ) ^ (-60 : ℤ) ≤ H)
    (h2 : H ≤ 1) (h : |b - H| ≤ u * H) :
    0 < b ∧ (2 : ℝ) ^ (-61 : ℤ) ≤ b ∧ b ≤ 2 := by
  have ⟨hlo, hhi⟩ := abs_le.mp h
  have hpos61 : (0 : ℝ) < (2 : ℝ) ^ (-61 : ℤ) := by positivity
  have hpos60 : (0 : ℝ) < (2 : ℝ) ^ (-60 : ℤ) := by positivity
  have hH0 : 0 ≤ H := le_trans (le_of_lt hpos60) h1
  have hu_half : u ≤ 1 / 2 := le_trans hu (by norm_num)
  have huH : u * H ≤ (1 / 2) * H := mul_le_mul_of_nonneg_right hu_half hH0
  have hsplit : (2 : ℝ) ^ (-61 : ℤ) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-60 : ℤ) := by
    have h1' : (-61 : ℤ) = (-1 : ℤ) + (-60 : ℤ) := by norm_num
    rw [h1', zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    have h2' : (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 := by norm_num
    rw [h2']
  have hb : (1 / 2 : ℝ) * H ≤ b := by linarith
  refine ⟨by linarith, ?_, by linarith⟩
  rw [hsplit]
  exact le_trans (mul_le_mul_of_nonneg_left h1 (by norm_num)) hb

private lemma scaled_floor_coeff (u : ℝ) (hu0 : 0 ≤ u) (hu : u ≤ 1 / (9 * 10 ^ 15)) :
    700 * u * (1 + 11 * u) ≤
      81 / 100 * (1 - u) * (1 - 364 * u) * (1 - u) * (1 / 10 ^ 13) := by
  have hu6 : u ≤ 1 / 1000000 := le_trans hu (by norm_num)
  have hL : 700 * u * (1 + 11 * u) ≤ 700 * (1 / (9 * 10 ^ 15)) * (1001 / 1000) := by
    have h1 : 700 * u ≤ 700 * (1 / (9 * 10 ^ 15)) :=
      mul_le_mul_of_nonneg_left hu (by norm_num)
    have h2 : 1 + 11 * u ≤ 1001 / 1000 := by linarith
    exact mul_le_mul h1 h2 (by linarith) (by positivity)
  have hR1 : (999 / 1000 : ℝ) * (999 / 1000) ≤ (1 - u) * (1 - 364 * u) :=
    mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  have hR2 : (999 / 1000 : ℝ) * (999 / 1000) * (999 / 1000) ≤
      (1 - u) * (1 - 364 * u) * (1 - u) :=
    mul_le_mul hR1 (by linarith) (by norm_num) (mul_nonneg (by linarith) (by linarith))
  have hR : 81 / 100 * ((999 / 1000 : ℝ) * (999 / 1000) * (999 / 1000)) * (1 / 10 ^ 13) ≤
      81 / 100 * (1 - u) * (1 - 364 * u) * (1 - u) * (1 / 10 ^ 13) := by
    have h3 := mul_le_mul_of_nonneg_left hR2 (by norm_num : (0 : ℝ) ≤ 81 / 100)
    have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ 1 / 10 ^ 13)
    linarith [show 81 / 100 * ((1 - u) * (1 - 364 * u) * (1 - u)) * (1 / 10 ^ 13) =
      81 / 100 * (1 - u) * (1 - 364 * u) * (1 - u) * (1 / 10 ^ 13) by ring]
  have hC : 700 * (1 / (9 * 10 ^ 15 : ℝ)) * (1001 / 1000) ≤
      81 / 100 * ((999 / 1000 : ℝ) * (999 / 1000) * (999 / 1000)) * (1 / 10 ^ 13) := by
    norm_num
  exact le_trans hL (le_trans hC hR)

theorem scaled_floor (rn : ℝ → ℝ) (u : ℝ) (hu0 : 0 ≤ u) (hu : u ≤ 1 / (9 * 10 ^ 15))
    (rel : ∀ z : ℝ, (2 : ℝ) ^ (-1022 : ℤ) ≤ z → |rn z - z| ≤ u * z) (rn0 : rn 0 = 0)
    (e l S : ℝ) (e0 : 0 ≤ e) (ebig : e = 0 ∨ (2 : ℝ) ^ (-960 : ℤ) ≤ e)
    (llo : (1 - u) * (1 / 10 ^ 13) ≤ l) (lhi : l ≤ 1) (S0 : 0 ≤ S) (low : (1 - 364 * u) * S ≤ e) :
    0 ≤ rn (e * l) ∧ 700 * u * ((1 + 11 * u) * S) ≤ 81 / 100 * rn (e * l) ∧
    (rn (e * l) = 0 → S = 0) ∧ (rn (e * l) = 0 ∨ (2 : ℝ) ^ (-1010 : ℤ) ≤ rn (e * l)) := by
  have hu6 : u ≤ 1 / 1000000 := le_trans hu (by norm_num)
  rcases ebig with rfl | he
  · have hS0 : S = 0 := by
      by_contra hne
      have hSp : 0 < S := lt_of_le_of_ne S0 (Ne.symm hne)
      have hmul : 0 < (1 - 364 * u) * S := mul_pos (by linarith) hSp
      linarith
    simp [rn0, hS0]
  · have hl45 : (2 : ℝ) ^ (-45 : ℤ) ≤ l := by
      have hnum : (2 : ℝ) ^ (-45 : ℤ) ≤ (1 / 2 : ℝ) * (1 / 10 ^ 13) := by norm_num
      have h1 : (1 / 2 : ℝ) * (1 / 10 ^ 13) ≤ (1 - u) * (1 / 10 ^ 13) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      exact le_trans hnum (le_trans h1 llo)
    have hel1005 : (2 : ℝ) ^ (-1005 : ℤ) ≤ e * l := by
      have hsplit : (2 : ℝ) ^ (-1005 : ℤ) = (2 : ℝ) ^ (-960 : ℤ) * (2 : ℝ) ^ (-45 : ℤ) := by
        have h1 : (-1005 : ℤ) = (-960 : ℤ) + (-45 : ℤ) := by norm_num
        rw [h1, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      rw [hsplit]
      exact mul_le_mul he hl45 (by positivity) e0
    have hel1022 : (2 : ℝ) ^ (-1022 : ℤ) ≤ e * l :=
      le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1022 : ℤ) ≤ -1005)) hel1005
    have hrn_lo : (1 - u) * (e * l) ≤ rn (e * l) := by
      have ⟨hlo, _⟩ := abs_le.mp (rel (e * l) hel1022)
      linarith [show (1 - u) * (e * l) = e * l - u * (e * l) by ring]
    have h1006 : (2 : ℝ) ^ (-1006 : ℤ) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-1005 : ℤ) := by
      have h1 : (-1006 : ℤ) = (-1 : ℤ) + (-1005 : ℤ) := by norm_num
      rw [h1, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      have h2 : (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 := by norm_num
      rw [h2]
    have hrn1006 : (2 : ℝ) ^ (-1006 : ℤ) ≤ rn (e * l) := by
      rw [h1006]
      exact le_trans
        (mul_le_mul (by linarith : (1 / 2 : ℝ) ≤ 1 - u) hel1005 (by positivity) (by linarith))
        hrn_lo
    have hrn1010 : (2 : ℝ) ^ (-1010 : ℤ) ≤ rn (e * l) :=
      le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1010 : ℤ) ≤ -1006)) hrn1006
    have hrn_pos : 0 < rn (e * l) := lt_of_lt_of_le (by positivity) hrn1010
    have hmid : 700 * u * ((1 + 11 * u) * S) ≤ 81 / 100 * rn (e * l) := by
      have hel_S : ((1 - 364 * u) * S) * ((1 - u) * (1 / 10 ^ 13)) ≤ e * l :=
        mul_le_mul low llo (mul_nonneg (by linarith) (by positivity)) e0
      have hrn_S : (1 - u) * (((1 - 364 * u) * S) * ((1 - u) * (1 / 10 ^ 13))) ≤ rn (e * l) :=
        le_trans (mul_le_mul_of_nonneg_left hel_S (by linarith)) hrn_lo
      calc 700 * u * ((1 + 11 * u) * S)
          = (700 * u * (1 + 11 * u)) * S := by ring
        _ ≤ (81 / 100 * (1 - u) * (1 - 364 * u) * (1 - u) * (1 / 10 ^ 13)) * S :=
            mul_le_mul_of_nonneg_right (scaled_floor_coeff u hu0 hu) S0
        _ = 81 / 100 * ((1 - u) * (((1 - 364 * u) * S) * ((1 - u) * (1 / 10 ^ 13)))) := by ring
        _ ≤ 81 / 100 * rn (e * l) := mul_le_mul_of_nonneg_left hrn_S (by norm_num)
    exact ⟨le_of_lt hrn_pos, hmid, fun h => absurd h (ne_of_gt hrn_pos), Or.inr hrn1010⟩

end sum_err
