import Audit.Common.Tensor
import Audit.Common.Assumptions
import Audit.Common.ZerosStay

/-!
# `adjoint/adjoint_defect.py`: the card's modulus of a complex number

The modulus stands in its own file, so that the parts of `cell_bounds` do not import `adjoint_defect.lean`.
`amplitudes` and `synthesis` of `adjoint_defect.lean` use it too. Its relative error is `5 u + 4 u^2`, as
`Assumptions.md` L1 says. The older form `adjoint.adjoint_defect.torch_modulus`, which asks `5 u`, stays in
`adjoint_defect.lean` for `norms.lean`.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace adjoint.adjoint_defect.parts

/-- PyTorch's modulus of one entry of a complex array on the card (`Assumptions.md`, section 8, L1). A finite result
comes only from two finite parts, and the modulus of 0 is 0. From `2^-1022` on the relative error is at most
`5 u + 4 u^2` (`hypot`: 2 ulp from the correctly rounded value), below it the absolute error is at most `3 eta`.
To be replaced by `Audit/Common`;
`holds/covers.lean` and `defect/projected.lean` have their own forms. -/
def torch_modulus (z : ComplexF) : Prog Float64Val := Prog.any fun r => NonNegOrInf r ∧
  (r.IsFin → z.IsFin ∧ (z.val = 0 → r.val = 0) ∧
    ((2 : ℝ) ^ (-1022 : ℤ) ≤ ‖z.val‖ → |r.val - ‖z.val‖| ≤ (5 * u + 4 * u ^ 2) * ‖z.val‖) ∧
    (‖z.val‖ < (2 : ℝ) ^ (-1022 : ℤ) → |r.val - ‖z.val‖| ≤ 3 * etaMin))

theorem torch_modulus.exists_result (z : ComplexF) : ∃ r, r ∈ torch_modulus z := by
  obtain ⟨M⟩ := arith_exists
  have notFin : (.posInf : Float64Val) ∈ torch_modulus z := ⟨⟨by simp, fun h => h.elim⟩, fun h => h.elim⟩
  by_cases hz : z.IsFin
  swap
  · exact ⟨_, notFin⟩
  by_cases hr : |M.rn ‖z.val‖| ≤ omegaMax
  swap
  · exact ⟨_, notFin⟩
  have fin : (lit M ‖z.val‖).IsFin := (roundRNVal_isFin_iff M).2 hr
  have v : (lit M ‖z.val‖).val = M.rn ‖z.val‖ := roundRNVal_val M fin
  refine ⟨lit M ‖z.val‖, nonNegOrInf_of_fin fin (v ▸ rn_nonneg M (norm_nonneg _)), fun _ => ⟨hz, ?_, ?_, ?_⟩⟩
  · intro h; rw [v, h, norm_zero, rn_zero]
  · intro h
    rw [v]
    have h1 := rn_rel_err_of_ge M (x := ‖z.val‖) (by rwa [abs_of_nonneg (norm_nonneg _)])
    rw [abs_of_nonneg (norm_nonneg z.val)] at h1
    have h2 : 0 ≤ u * ‖z.val‖ := mul_nonneg u_nonneg (norm_nonneg _)
    have h3 : 0 ≤ u ^ 2 * ‖z.val‖ := mul_nonneg (sq_nonneg _) (norm_nonneg _)
    linarith
  · intro h
    rw [v]
    have h1 := abs_rn_sub_le M ‖z.val‖
    rw [abs_of_nonneg (norm_nonneg z.val)] at h1
    have h2 : u * ‖z.val‖ ≤ etaMin / 2 := by
      rw [etaMin_half_eq_u_mul]; exact mul_le_mul_of_nonneg_left h.le u_nonneg
    linarith [etaMin_nonneg]


end adjoint.adjoint_defect.parts
