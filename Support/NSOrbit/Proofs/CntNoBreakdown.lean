import Mathlib

open scoped BigOperators ComplexConjugate Matrix

namespace NSOrbit

noncomputable def quadFormNB {I : Type*} [Fintype I] (E : Matrix I I ℂ) (x : I → ℂ) : ℝ := (star x ⬝ᵥ (E *ᵥ x)).re

theorem cnt_01_nb (I : Type) [Fintype I] (E : Matrix I I ℂ) (G : Matrix I I ℝ) (w r : I → ℝ)
    (h1 : E.IsHermitian ∧ Gᵀ = G ∧ ∀ i j, 0 ≤ G i j) (hw : ∀ i, 0 < w i)
    (h3 : ∀ i, w i * ∑ j, (‖E i j‖ + G i j) / w j ≤ r i) (x : I → ℂ) :
    ∑ i, ∑ j, G i j * ‖x i‖ * ‖x j‖ ≤ quadFormNB E x + ∑ i, r i * ‖x i‖ ^ 2 := by
  classical
  rcases h1 with ⟨hE_herm, hG_symm, hG_nn⟩
  let B : I → I → ℝ := fun i j => ‖E i j‖ + G i j
  have hB_nn : ∀ i j, 0 ≤ B i j := fun i j => add_nonneg (norm_nonneg _) (hG_nn i j)
  have hB_symm : ∀ i j, B i j = B j i := by
    intro i j
    have hE_ij : E j i = star (E i j) := by
      have h := congr_fun (congr_fun hE_herm j) i
      simpa [Matrix.conjTranspose_apply] using h.symm
    have hG_ij : G j i = G i j := by
      have h := congr_fun (congr_fun hG_symm i) j
      simpa [Matrix.transpose_apply] using h
    simp only [B, hE_ij, hG_ij, norm_star]

  have hamgm : ∀ i j : I,
      ‖x i‖ * ‖x j‖ ≤ (‖x i‖ ^ 2 * (w i / w j) + ‖x j‖ ^ 2 * (w j / w i)) / 2 := by
    intro i j
    have hwi : 0 < w i := hw i
    have hwj : 0 < w j := hw j
    have hsq : 0 ≤ (w i * ‖x i‖ - w j * ‖x j‖) ^ 2 := sq_nonneg _
    have hmul : 2 * (w i * w j) * (‖x i‖ * ‖x j‖) ≤
        2 * (w i * w j) * ((‖x i‖ ^ 2 * (w i / w j) + ‖x j‖ ^ 2 * (w j / w i)) / 2) := by
      have hrhs : 2 * (w i * w j) * ((‖x i‖ ^ 2 * (w i / w j) + ‖x j‖ ^ 2 * (w j / w i)) / 2) =
          (w i * ‖x i‖) ^ 2 + (w j * ‖x j‖) ^ 2 := by
        field_simp
      rw [hrhs]
      nlinarith
    exact le_of_mul_le_mul_left hmul (by positivity)

  have hB_bound : ∑ i, ∑ j, B i j * ‖x i‖ * ‖x j‖ ≤ ∑ i, r i * ‖x i‖ ^ 2 := by
    have hsum1 : ∑ i, ∑ j, B i j * ‖x i‖ * ‖x j‖ ≤
        ∑ i, ∑ j, (B i j * (‖x i‖ ^ 2 * (w i / w j)) + B i j * (‖x j‖ ^ 2 * (w j / w i))) / 2 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      have h := mul_le_mul_of_nonneg_left (hamgm i j) (hB_nn i j)
      linarith
    have hswap : ∑ i, ∑ j, B i j * (‖x j‖ ^ 2 * (w j / w i)) =
        ∑ i, ∑ j, B i j * (‖x i‖ ^ 2 * (w i / w j)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hB_symm j i]
    have hhalf : ∑ i, ∑ j,
        (B i j * (‖x i‖ ^ 2 * (w i / w j)) + B i j * (‖x j‖ ^ 2 * (w j / w i))) / 2 =
        ∑ i, (w i * ∑ j, B i j / w j) * ‖x i‖ ^ 2 := by
      calc ∑ i, ∑ j,
            (B i j * (‖x i‖ ^ 2 * (w i / w j)) + B i j * (‖x j‖ ^ 2 * (w j / w i))) / 2
          = (∑ i, ∑ j, B i j * (‖x i‖ ^ 2 * (w i / w j)) +
              ∑ i, ∑ j, B i j * (‖x j‖ ^ 2 * (w j / w i))) / 2 := by
            simp_rw [add_div, Finset.sum_add_distrib, ← Finset.sum_div]
        _ = ∑ i, ∑ j, B i j * (‖x i‖ ^ 2 * (w i / w j)) := by
            rw [hswap]; ring
        _ = ∑ i, (w i * ∑ j, B i j / w j) * ‖x i‖ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            ring
    calc ∑ i, ∑ j, B i j * ‖x i‖ * ‖x j‖
        ≤ ∑ i, (w i * ∑ j, B i j / w j) * ‖x i‖ ^ 2 := by rwa [hhalf] at hsum1
      _ ≤ ∑ i, r i * ‖x i‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact mul_le_mul_of_nonneg_right (h3 i) (sq_nonneg _)

  have hE_bound : -quadFormNB E x ≤ ∑ i, ∑ j, ‖E i j‖ * ‖x i‖ * ‖x j‖ := by
    have hre : -quadFormNB E x ≤ ‖star x ⬝ᵥ (E *ᵥ x)‖ := by
      unfold quadFormNB
      have h := Complex.abs_re_le_norm (star x ⬝ᵥ (E *ᵥ x))
      linarith [neg_abs_le (star x ⬝ᵥ (E *ᵥ x)).re]
    have htri : ‖star x ⬝ᵥ (E *ᵥ x)‖ ≤ ∑ i, ∑ j, ‖E i j‖ * ‖x i‖ * ‖x j‖ := by
      unfold dotProduct Matrix.mulVec
      calc ‖∑ i, star (x i) * ∑ j, E i j * x j‖
          ≤ ∑ i, ‖star (x i) * ∑ j, E i j * x j‖ := norm_sum_le _ _
        _ = ∑ i, ‖x i‖ * ‖∑ j, E i j * x j‖ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [norm_mul, norm_star]
        _ ≤ ∑ i, ‖x i‖ * ∑ j, ‖E i j * x j‖ := by
            refine Finset.sum_le_sum fun i _ => ?_
            exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
        _ = ∑ i, ∑ j, ‖E i j‖ * ‖x i‖ * ‖x j‖ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [norm_mul]; ring
    exact le_trans hre htri
  have hsplit : ∑ i, ∑ j, B i j * ‖x i‖ * ‖x j‖ =
      ∑ i, ∑ j, ‖E i j‖ * ‖x i‖ * ‖x j‖ + ∑ i, ∑ j, G i j * ‖x i‖ * ‖x j‖ := by
    simp_rw [B, add_mul, Finset.sum_add_distrib]
  linarith

end NSOrbit
