import Audit.cells.charges

/-!
# `RemainderCharges.field_constants`: the bounds of the true field

Page: `charges.md`, section `RemainderCharges.field_constants`, conclusion 2. The theorem joins `field_constants.contract`
with `field_constants.true_strain` and `field_constants.true_gradient`: the three returned numbers bound the strain, the
mean of the gradient and the rest of the gradient of every field that differs from the model by the errors of the model
and of the long part.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd3a Common cells.budgets

namespace cells.charges

theorem RemainderCharges.field_constants.contract_true (M : ArithModel) (L : ArithLibsV5) (cs : Bool) (x : CellBounds)
    (W folded classed harmonics : Finset (ℤ × ℤ)) (C : FieldConstants)
    (model : (C.lam.IsFin ∧ 0 ≤ C.lam.val) ∧ (C.g0.IsFin ∧ 0 ≤ C.g0.val) ∧
      (C.gPrime.IsFin ∧ 0 ≤ C.gPrime.val))
    (tested : x.Tested M) (no_perp : x.NoPerp) (one_part : x.hi.length ≤ 1) (no_classes : classed = ∅)
    (rerun :
      Watched M ((NSOrbit.Rnd3a.upward (.held C.lam + (.held x.eS + .held x.pS))
        + pySum cs (x.hi.map fun y => .held y.eS)).eval M L) ∧
      Watched M ((FloatExpr.held C.g0 + (.held x.eG + .held x.pG)).eval M L) ∧
      Watched M ((NSOrbit.Rnd3a.upward (.held C.gPrime + 2 * (.held x.eG + .held x.pG))
        + pySum cs (x.hi.map fun y => .held y.eG)).eval M L))
    {out : FieldConstants} (h : out ∈ RemainderCharges.field_constants M L cs x W folded classed harmonics C) :
    -- the strain, at one point
    (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (strain err long : E →L[ℝ] E),
      (∀ v, inner ℝ v (strain v) ≤ C.lam.val * ‖v‖ ^ 2) → ‖err‖ ≤ x.eS.val →
      ‖long‖ ≤ (x.hi.map fun y => y.eS.val).sum →
      ∀ v, inner ℝ v ((strain + err + long) v) ≤ out.lam.val * ‖v‖ ^ 2) ∧
    -- the gradient: `μ` is the mean over the angles; the long part has mean 0
    (∀ {α E : Type} [MeasurableSpace α] (μ : MeasureTheory.Measure α) [MeasureTheory.IsProbabilityMeasure μ]
      [NormedAddCommGroup E] [NormedSpace ℝ E] (grad err long : α → E), MeasureTheory.Integrable grad μ →
      MeasureTheory.Integrable err μ → MeasureTheory.Integrable long μ → ∫ a, long a ∂μ = 0 →
      ‖∫ a, grad a ∂μ‖ ≤ C.g0.val → (∀ a, ‖grad a - ∫ b, grad b ∂μ‖ ≤ C.gPrime.val) → (∀ a, ‖err a‖ ≤ x.eG.val) →
      (∀ a, ‖long a‖ ≤ (x.hi.map fun y => y.eG.val).sum) →
      ‖∫ a, (grad a + err a + long a) ∂μ‖ ≤ out.g0.val ∧
      ∀ a, ‖(grad a + err a + long a) - ∫ b, (grad b + err b + long b) ∂μ‖ ≤ out.gPrime.val) := by
  obtain ⟨-, -, lam, g0, gp, -⟩ := RemainderCharges.field_constants.contract M L cs x W folded classed harmonics C
    model tested no_perp one_part no_classes rerun h
  refine ⟨fun strain err long bound herr hlong => ?_, ?_⟩
  · exact RemainderCharges.field_constants.true_strain strain err long bound herr hlong lam
  · intro α E _ μ _ _ _ grad err long hm he hl mean0 h0 h1 herr hlong
    exact RemainderCharges.field_constants.true_gradient μ grad err long hm he hl mean0 h0 h1 herr hlong g0 gp

end cells.charges

#print axioms cells.charges.RemainderCharges.field_constants.contract_true
