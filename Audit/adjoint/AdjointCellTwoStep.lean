import Audit.adjoint.AdjointCellTwoStepHelp

/-!
The theorem on the two-step transform. Lemmas: `AdjointCellTwoStepHelp.lean`.
-/

namespace TwoStep

open Finset

theorem two_step_error (N1 N2 J1 J2 : ℕ) (hN1 : 2 * J1 + 1 ≤ N1) (hN2 : 2 * J2 + 1 ≤ N2)
    (y : Fin N1 → Fin N2 → ℝ) (Y b α : ℝ) (hy : ∀ n1 n2, |y n1 n2| ≤ Y) (hY : 0 ≤ Y) (hb : 0 ≤ b) (hα : 0 ≤ α)
    (A : Fin N1 → ℕ → ℂ) (hA : ∀ n1, ∀ k, k ≤ J2 → ‖A n1 k - part1 y n1 (k : ℤ)‖ ≤ b)
    (B : ℤ → ℕ → ℂ)
    (hB : ∀ h ∈ Icc (-(J1 : ℤ)) J1, ∀ k, k ≤ J2 →
      ‖B h k - (N1 : ℂ)⁻¹ * ∑ n1 : Fin N1, rt N1 (-(h * ((n1 : ℕ) : ℤ))) * A n1 k‖ ≤
        α * Real.sqrt ((N1 : ℝ)⁻¹ * ∑ n1 : Fin N1, ‖A n1 k‖ ^ 2))
    (m : ℤ → ℕ → ℝ) (hm0 : ∀ h k, 0 ≤ m h k) (hm2 : ∀ h k, m h k ≤ 2)
    (hmneg : ∀ h : ℤ, h < 0 → m h 0 = 0) (hm00 : m 0 0 ≤ 1) :
    Real.sqrt (∑ k ∈ range (J2 + 1), ∑ h ∈ Icc (-(J1 : ℤ)) J1, m h k * ‖B h k - coeff y h (k : ℤ)‖ ^ 2) ≤
      Real.sqrt (2 * J2 + 2) * b + α * Real.sqrt N1 * (Y + Real.sqrt (2 * J2 + 1) * b) := by
  let E1 : ℤ → ℕ → ℂ := fun h k =>
    (N1 : ℂ)⁻¹ * ∑ n1 : Fin N1, rt N1 (-(h * ((n1 : ℕ) : ℤ))) * (A n1 k - part1 y n1 (k : ℤ))
  let E2 : ℤ → ℕ → ℂ := fun h k =>
    B h k - (N1 : ℂ)⁻¹ * ∑ n1 : Fin N1, rt N1 (-(h * ((n1 : ℕ) : ℤ))) * A n1 k
  have hsplit : ∀ h k, B h k - coeff y h (k : ℤ) = E1 h k + E2 h k := by
    intro h k
    dsimp [E1, E2]
    unfold coeff
    have hsub : ∑ n1 : Fin N1, rt N1 (-(h * ((n1 : ℕ) : ℤ))) * (A n1 k - part1 y n1 (k : ℤ)) =
        (∑ n1 : Fin N1, rt N1 (-(h * ((n1 : ℕ) : ℤ))) * A n1 k) -
          (∑ n1 : Fin N1, rt N1 (-(h * ((n1 : ℕ) : ℤ))) * part1 y n1 (k : ℤ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n1 _ => mul_sub _ _ _
    rw [hsub]
    ring
  have hle_sum :
      Real.sqrt (∑ k ∈ range (J2 + 1), ∑ h ∈ Icc (-(J1 : ℤ)) J1,
        m h k * ‖B h k - coeff y h (k : ℤ)‖ ^ 2) ≤
      Real.sqrt (∑ k ∈ range (J2 + 1), ∑ h ∈ Icc (-(J1 : ℤ)) J1, m h k * ‖E1 h k‖ ^ 2) +
      Real.sqrt (∑ k ∈ range (J2 + 1), ∑ h ∈ Icc (-(J1 : ℤ)) J1, m h k * ‖E2 h k‖ ^ 2) := by
    calc
      Real.sqrt (∑ k ∈ range (J2 + 1), ∑ h ∈ Icc (-(J1 : ℤ)) J1,
          m h k * ‖B h k - coeff y h (k : ℤ)‖ ^ 2)
          ≤ Real.sqrt (∑ k ∈ range (J2 + 1), ∑ h ∈ Icc (-(J1 : ℤ)) J1,
              m h k * (‖E1 h k‖ + ‖E2 h k‖) ^ 2) := by
            apply Real.sqrt_le_sqrt
            refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun h _ =>
              mul_le_mul_of_nonneg_left ?_ (hm0 h k)
            have htri : ‖B h k - coeff y h (k : ℤ)‖ ≤ ‖E1 h k‖ + ‖E2 h k‖ := by
              rw [hsplit h k]
              exact norm_add_le _ _
            have hnn := norm_nonneg (B h k - coeff y h (k : ℤ))
            have hnn1 := norm_nonneg (E1 h k)
            have hnn2 := norm_nonneg (E2 h k)
            nlinarith
      _ ≤ Real.sqrt (∑ k ∈ range (J2 + 1), ∑ h ∈ Icc (-(J1 : ℤ)) J1, m h k * ‖E1 h k‖ ^ 2) +
            Real.sqrt (∑ k ∈ range (J2 + 1), ∑ h ∈ Icc (-(J1 : ℤ)) J1, m h k * ‖E2 h k‖ ^ 2) :=
            double_weighted_l2_add_le (range (J2 + 1)) (Icc (-(J1 : ℤ)) J1)
              (fun k h => m h k) (fun k h => ‖E1 h k‖) (fun k h => ‖E2 h k‖)
              (fun k _ h _ => hm0 h k) (fun k _ h _ => norm_nonneg _)
              (fun k _ h _ => norm_nonneg _)
  have h1 : Real.sqrt (∑ k ∈ range (J2 + 1), ∑ h ∈ Icc (-(J1 : ℤ)) J1, m h k * ‖E1 h k‖ ^ 2) ≤
      Real.sqrt (2 * J2 + 2) * b :=
    bound_E1 N1 N2 J1 J2 hN1 y b hb A hA m hm2
  have h2 : Real.sqrt (∑ k ∈ range (J2 + 1), ∑ h ∈ Icc (-(J1 : ℤ)) J1, m h k * ‖E2 h k‖ ^ 2) ≤
      α * Real.sqrt N1 * (Y + Real.sqrt (2 * J2 + 1) * b) :=
    bound_E2 N1 N2 J1 J2 hN1 hN2 y Y b α hy hY hb hα A hA B hB m hm0 hm2 hmneg hm00
  linarith

end TwoStep
