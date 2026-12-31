import Audit.holds.EnclosuresErrorsCore
import Audit.holds.EnclosuresErrorsGram
import Audit.holds.EnclosuresErrorsJac
import Audit.holds.EnclosuresErrorsSums
import Audit.holds.EnclosuresErrorsHelp

/-!
# `holds/enclosures.py`: `HoldErrors._quadrature`, the statements on its parts

Page: `enclosures.md`. The definitions and the statements are in `EnclosuresErrorsDefs.lean`. The theorem for the
function is `HoldErrors._quadrature.contract` in `EnclosuresErrorsRun.lean`.
-/

open NSOrbit NSOrbit.KitFloat Common Assume

namespace holds.enclosures

theorem HoldErrors._quadrature.parts : HoldErrors._quadrature.Contract :=
  ⟨HoldErrors._quadrature.jac.contract, HoldErrors._quadrature.core.contract, HoldErrors._quadrature.e2.contract,
    HoldErrors._quadrature.combination.contract, HoldErrors._quadrature.tail.contract,
    HoldErrors._quadrature.gram.contract⟩

namespace HoldErrors._quadrature

/-- The hypotheses of the statement on a combination of the holds can hold together: one piece, all numbers 0. -/
example : ∃ (I X W r : Fin 1 → ℝ) (y : Fin 1 → ℝ), (∀ p, 0 ≤ X p) ∧ (∀ p, 0 ≤ W p) ∧ (∀ p, 0 ≤ r p) ∧
    (∀ p, I p ≤ (Real.sqrt (X p) + Real.sqrt (∑ h, y h ^ 2) * r p * Real.sqrt (W p)) ^ 2) :=
  ⟨0, 0, 0, 0, 0, fun _ => le_rfl, fun _ => le_rfl, fun _ => le_rfl, fun _ => by simp⟩

/-- The hypotheses of the statement on `e2` can hold together: one piece, one component, one hold, the field 0, all
stored numbers 0, and a rule of 40 nodes (not the Gauss rule). The sizes `1 <= 10^10`, `1 <= 9`, `1 <= 1000` and
`40 <= 40` are clear. -/
example (M : ArithModel) : ∃ (x w : Fin 40 → ℝ) (J : Fin 1 → Fin (40 * 40) → Float64Val)
    (Dh : Fin 1 → Fin (40 * 40) → Fin 1 → Fin 1 → ComplexF) (rem : Fin 1 → Float64Val)
    (res : Fin 1 → Float64Val × Float64Val × Float64Val),
    Rule x w ∧
    (∀ _p : Fin 1, ∀ s : ℝ, -1 ≤ s → s ≤ 1 → 0 ≤ quadratic (fun _ => 0) s) ∧
    (∀ _p : Fin 1, Continuous (fun _ : ℝ × ℝ => (0 : EuclideanSpace ℂ (Fin 1 × Fin 1)))) ∧
    (∀ _p : Fin 1, ∀ s t : ℝ, -1 ≤ s → s ≤ 1 → -1 ≤ t → t ≤ 1 →
      ‖(0 : EuclideanSpace ℂ (Fin 1 × Fin 1)) - poly (fun _ _ => 0) s t‖ ≤ 0) ∧
    (∀ p v, ‖vec (Dh p v) - (0 : EuclideanSpace ℂ (Fin 1 × Fin 1))‖ ≤ 0) ∧
    (∀ p, (rem p).IsFin ∧ 0 ≤ (rem p).val ∧ 2 * 0 + 0 ≤ (rem p).val) ∧
    (∀ p v, NonNegOrInf (J p v)) ∧
    (∀ p v, (J p v).IsFin → quadratic (fun _ => 0) (x (finProdFinEquiv.symm v).1)
        * w (finProdFinEquiv.symm v).1 * w (finProdFinEquiv.symm v).2
        ≤ (J p v).val ∧ (J p v).val ≤ 10 ^ 12) ∧
    (∀ p, res p ∈ piece_sum M (Dh p) (J p) (rem p)) := by
  obtain ⟨x, w, rule⟩ := rule_exists
  have run : ∃ r, r ∈ piece_sum M (mc := 1) (H := 1) (fun (_ : Fin (40 * 40)) _ _ => (float64Zero, float64Zero))
      (fun _ => float64Zero) float64Zero := by
    have mz : M.mul_rn float64Zero float64Zero = float64Zero := by
      have h := err.mul_zero_spec M isFin_float64Zero isFin_float64Zero (by rw [val_float64Zero, mul_zero])
      exact err.eq_zero_of_val h.1 h.2
    have af : (M.add_rn float64Zero float64Zero).IsFin := (add_rn_isFin_iff M).2
      ⟨isFin_float64Zero, isFin_float64Zero, by
        rw [val_float64Zero, add_zero, rn_zero, abs_zero]; exact omegaMax_nonneg⟩
    have az : (M.add_rn float64Zero float64Zero).val = 0 := by
      rw [add_rn_val M af, val_float64Zero, add_zero, rn_zero]
    unfold piece_sum
    refine Prog.exists_bind (Prog.exists_each fun v => Prog.exists_each fun c => torch.exists_sum M _) fun h hh => ?_
    refine Prog.exists_bind (Prog.exists_each fun v => torch.exists_sum M _) fun f hf => ?_
    refine Prog.exists_bind (torch.exists_sum M _) fun g hg => ?_
    refine Prog.exists_bind (Lib.exists_rel (by linarith [u_nonneg])) fun F2 _ => ?_
    have hz : ∀ v c, (h v c).IsFin ∧ (h v c).val = 0 := fun v c => err.sum_zero M (hh v c) fun k => by
      show (M.add_rn (M.mul_rn float64Zero float64Zero) (M.mul_rn float64Zero float64Zero)).IsFin ∧
        (M.add_rn (M.mul_rn float64Zero float64Zero) (M.mul_rn float64Zero float64Zero)).val = 0
      rw [mz]; exact ⟨af, az⟩
    have fz : ∀ v, (f v).IsFin ∧ (f v).val = 0 := fun v => err.sum_zero M (hf v) (hz v)
    have gz : g.IsFin ∧ g.val = 0 := err.sum_zero M hg fun v =>
      err.mul_zero_spec M (fz v).1 isFin_float64Zero (by rw [val_float64Zero, mul_zero])
    refine Prog.exists_bind (Prog.exists_require (Or.inr gz)) fun _ _ => ?_
    exact Prog.exists_bind (torch.exists_sum M _) fun W _ => Prog.exists_pure _
  obtain ⟨r, hr⟩ := run
  have vz : vec (fun (_ : Fin 1) (_ : Fin 1) => ((float64Zero, float64Zero) : ComplexF)) = 0 := by
    have cz : ComplexF.val (float64Zero, float64Zero) = 0 := by
      apply Complex.ext <;> simp [ComplexF.val, val_float64Zero]
    unfold vec; simp only [cz]; rfl
  refine ⟨x, w, fun _ _ => float64Zero, fun _ _ _ _ => (float64Zero, float64Zero), fun _ => float64Zero, fun _ => r,
    rule, fun _ s _ _ => by simp [quadratic], fun _ => continuous_const, fun _ s t _ _ _ _ => by simp [poly],
    fun _ _ => by rw [vz, sub_zero, norm_zero], fun _ => ⟨isFin_float64Zero, by rw [val_float64Zero], by
      rw [val_float64Zero]; norm_num⟩, fun _ _ => nonNegOrInf_zero, fun _ _ _ => ?_, fun _ => hr⟩
  rw [val_float64Zero]
  exact ⟨by simp [quadratic], by norm_num⟩

end HoldErrors._quadrature

end holds.enclosures

#print axioms holds.enclosures.HoldErrors._quadrature.parts
