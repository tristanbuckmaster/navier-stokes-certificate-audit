import Audit.cells.CellGeometryRowsRun
import Audit.cells.CellGeometryRowsY0Join

/-!
# `CellGeometry._own_rows`: contract

Page: `cell_geometry.md`, lines 746-798. The theorem is `CellGeometry._own_rows.contract`: the five conclusions of the
page for the exact matrices `rowData B Q q`, with the enclosures of a run without a report.

A run without a report exists for zero matrices (`CellGeometry._own_rows.exists_result`); it is NOT shown for
`rowData B Q q` itself. The fields of the mode and of the pressure have continuous first derivatives, and the rows
and moments of `_construct_theta` (conclusions 3 and 5 there) are hypotheses.
-/

open NSOrbit NSOrbit.KitFloat Common arith.backends arith.kernels.balls
open Polynomial (C derivative)
open MeasureTheory
open scoped Matrix Polynomial ComplexConjugate ComplexOrder Kronecker

namespace cells.cell_geometry

/-- **Contract of `CellGeometry._own_rows`.** A run without a report on balls that contain the test coefficients `F`
and the rows `V`, `S`, `FS`, `P` of a mode encloses the exact matrices (conclusion 1 for `phi`). If the columns of `F`
are independent, `Gamma`, `yV`, `yZ` are the integrals of conclusions 2, 3 and 4. Conclusion 5, for `y0`, is
`CellGeometry._own_rows.Contract`, proved in `CellGeometryRowsY0Join.lean`. -/
theorem CellGeometry._own_rows.contract (M : ArithModel) (ar : arith.MatrixCallsLong.Backend)
    (fits : arith.MatrixCallsLong.BackendFits ar) (dispatch : Bool) (smw : ℕ) {r1 r2 z1 z2 : ℝ} {axis : Bool}
    (B : Bases r1 r2 z1 z2 axis) {Q q m w : ℕ} (sz : Sizes Q q) (k : ℤ)
    {phi0 : Fin 3 → BallMat .complex ((q + 1) * (q + 1)) m}
    {F : Fin 3 → Matrix (Fin ((q + 1) * (q + 1))) (Fin m) ℂ} (eF : ∀ a, EnclosesMat (phi0 a) (F a))
    {V : Fin 3 → BallMat .complex (Q * Q) w} {Vx : Fin 3 → Matrix (Fin (Q * Q)) (Fin w) ℂ}
    (eV : ∀ a, EnclosesMat (V a) (Vx a)) {strain : Fin 3 → Fin 3 → BallMat .complex ((Q + 1) * (Q + 1)) w}
    {S : Fin 3 → Fin 3 → Matrix (Fin ((Q + 1) * (Q + 1))) (Fin w) ℂ} (eS : ∀ a b, EnclosesMat (strain a b) (S a b))
    {face : Fin 4 → Fin 3 → Fin 3 → BallMat .complex (q + 1) w}
    {FS : Fin 4 → Fin 3 → Fin 3 → Matrix (Fin (q + 1)) (Fin w) ℂ}
    (eFS : ∀ f a b, EnclosesMat (face f a b) (FS f a b)) {pres : Fin 4 → BallMat .complex q w}
    {P : Fin 4 → Matrix (Fin q) (Fin w) ℂ} (eP : ∀ f, EnclosesMat (pres f) (P f)) {out : OwnRows Q m w}
    (returned : out ∈ CellGeometry._own_rows M ar dispatch smw k axis (rowData B Q q) phi0 V strain face pres)
    (no_report : out.fault = false) :
    ((∀ a, EnclosesMat (out.phi a) (phiE F a)) ∧ EnclosesMat out.Gamma (gammaE (rowData B Q q) F) ∧
      EnclosesMat out.y0 (y0E k axis (rowData B Q q) F Vx S FS P) ∧
      EnclosesMat out.yV (yVE (rowData B Q q) F Vx) ∧ EnclosesMat out.yZ (yZE (rowData B Q q) F S)) ∧
    ((∀ y, (∀ a, F a *ᵥ y = 0) → y = 0) →
      (gammaE (rowData B Q q) F).PosDef ∧
      (∀ i j, gammaE (rowData B Q q) F i j =
        ∑ a, ∫ p, (p.1 : ℂ) * conj (phiF B (F a) i p) * phiF B (F a) j p ∂mu2 r1 r2 z1 z2) ∧
      (∀ (x : Fin w → ℂ) (U : Fin 3 → ℝ × ℝ → ℂ),
        (∀ a, MemLp (U a) 2 (mu2 r1 r2 z1 z2)) → (∀ a, Vx a *ᵥ x = coefV B (U a) Q) →
        ∀ i, (yVE (rowData B Q q) F Vx *ᵥ x) i =
          ∑ a, ∫ p, (p.1 : ℂ) * conj (phiF B (F a) i p) * U a p ∂mu2 r1 r2 z1 z2) ∧
      (∀ (x : Fin w → ℂ) (DZ : Fin 3 → ℝ × ℝ → ℂ), (∀ a, MemLp (DZ a) 2 (mu2 r1 r2 z1 z2)) →
        (∀ a, S a 2 *ᵥ x = coefV B (DZ a) (Q + 1)) →
        ∀ i, (yZE (rowData B Q q) F S *ᵥ x) i =
          1 / 2 * ∑ a, ∫ p, (p.1 : ℂ) * conj (phiF B (F a) i p) * DZ a p ∂mu2 r1 r2 z1 z2)) ∧
    CellGeometry._own_rows.Contract := by
  refine ⟨CellGeometry._own_rows.arithmetic M ar fits dispatch smw k axis (rowData B Q q) eF eV eS eFS eP returned
    no_report, fun indep => ?_, CellGeometry._own_rows.pairing_y0⟩
  have h := CellGeometry._own_rows.rows B (w := w) (rowData B Q q) rfl sz F indep
  exact ⟨h.1, h.2.1, fun x U hU hc => h.2.2.1 Vx x U hU hc, fun x DZ hD hc => h.2.2.2 S x DZ hD hc⟩

end cells.cell_geometry

#print axioms cells.cell_geometry.CellGeometry._own_rows.contract
