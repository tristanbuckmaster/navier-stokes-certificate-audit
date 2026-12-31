import Audit.cells.CellGeometryThetaJoin
import Audit.cells.CellGeometryThetaAnalysis
import Audit.cells.CellGeometryThetaUnused
import Audit.cells.CellGeometryRowsContract

/-!
# `CellGeometry._construct_theta`: the contract, and `_energies`, `_scalar_forms`, `_own_rows` behind it

Page: `cell_geometry.md`, lines 204-268. `CellGeometry._construct_theta.contract` is the statement of
`CellGeometryThetaStatement.lean` for all sizes; `thetaUnused` (conclusion 6) is in `CellGeometryThetaUnused.lean`.

`CellGeometry._construct_theta.energies`: the matrices that this function returns are those that `_energies` needs, so
its inequalities hold for every mode. `CellGeometry._construct_theta.own_rows`: the same for `_own_rows`.

A run without a report of `_construct_theta` itself is not shown here. The fields of a mode have continuous first
derivatives.
-/

open NSOrbit NSOrbit.KitFloat Common arith.backends arith.kernels.balls
open Polynomial (C derivative)
open MeasureTheory
open scoped Matrix Polynomial ComplexConjugate ComplexOrder Kronecker

noncomputable section
namespace cells.cell_geometry

/-- **The contract of `_construct_theta`.** -/
theorem CellGeometry._construct_theta.contract : CellGeometry._construct_theta.Contract :=
  CellGeometry._construct_theta.contract_of thetaAlgebra thetaFree thetaAnalysis

/-- A stream function for `k = 0`, and a vector `x` with the boundary numbers, exist for every mode. -/
theorem CellGeometry._construct_theta.mode_numbers {r1 r2 z1 z2 : ℝ} {axis : Bool} (B : Bases r1 r2 z1 z2 axis)
    (q : ℕ) (k : ℤ) (U : Fin 3 → ℝ × ℝ → ℂ) (s sr sz : Fin 3 → Fin 3 → ℝ × ℝ → ℂ) (pr : ℝ × ℝ → ℂ)
    (mode : ModeFields r1 r2 z1 z2 k U s sr sz) :
    ∃ ψ, (k = 0 → IsStream r1 r2 z1 z2 axis U ψ) ∧
      ∃ x : Fin (24 * q + 42) → ℂ, BoundaryNumbers q axis k (modeNumbers B U s pr ψ) x := by
  have stream : ∃ ψ : ℝ × ℝ → ℂ, k = 0 → IsStream r1 r2 z1 z2 axis U ψ := by
    by_cases h : k = 0
    · subst h
      obtain ⟨ψ, hψ⟩ := thetaStream r1 r2 z1 z2 axis B.hb.lt B.hc.lt B.on_axis U s sr sz mode
      exact ⟨ψ, fun _ => hψ⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  obtain ⟨ψ, hψ⟩ := stream
  obtain ⟨x, hx⟩ := thetaBoundary q (modeNumbers B U s pr ψ).bdry
  exact ⟨ψ, hψ, x, fun e he _ => hx e he⟩

/-- **`_construct_theta`, then `_scalar_forms` and `_energies`.** Runs without a report on the tables of the bases of
the cell. The matrices of `_energies` enclose the exact ones, and for every mode, every vector `x` of its boundary
numbers and suitable `y, ξ` the three inequalities hold on `w = (y, ξ, x)`. -/
theorem CellGeometry._construct_theta.energies (M : ArithModel) (ar : arith.MatrixCallsLong.Backend)
    (fits : arith.MatrixCallsLong.BackendFits ar) (dispatch : Bool) (smw : ℕ) {r1 r2 z1 z2 : ℝ} {axis : Bool}
    (B : Bases r1 r2 z1 z2 axis) (same : axis = false → B.W = B.b) {Q q xq : ℕ} (sz : Sizes Q q) (hQ : 1 ≤ Q)
    (k : ℤ) (hk : axis = true → k = 0)
    {th : ThetaOut Q q (Theta.wd Q q xq axis k)}
    (th_returned : th ∈ CellGeometry._construct_theta M ar dispatch smw (thetaData B Q) q xq axis k)
    (th_ok : th.fault = false)
    {forms : BallMat .real ((Q + 1) * (Q + 1) + (1 * (q + 1) + 1 * (q + 1) + 2 * (q + 1)))
        ((Q + 1) * (Q + 1) + (1 * (q + 1) + 1 * (q + 1) + 2 * (q + 1))) ×
      (Fin (Q + 1) → Fin (Q + 1) → Arb) × Bool}
    (scalar : forms ∈ CellGeometry._scalar_forms M ar dispatch smw (scalarData B Q q) axis)
    (scalar_ok : forms.2.2 = false)
    {out : Energies (Theta.wd Q q xq axis k)}
    (returned : out ∈ CellGeometry._energies M ar dispatch smw hQ k Jrot forms.1 forms.2.1
      (lamv axis (kof r1 r2) Q) (lamv false (kof z1 z2) Q) th.strain th.face_strain th.omega)
    (no_report : out.fault = false) :
    let S := thetaS (thetaData B Q) q xq axis k
    let FS := thetaFS (thetaData B Q) q xq axis k
    let Om := thetaOm (thetaData B Q) q xq axis k
    let Mx := Mmat (scalarData B Q q) axis
    let Gx := GthetaM (scalarData B Q q) axis
    let E := formM Mx Gx (Xab S FS)
      (fun ab => Nten k Jrot S (finProdFinEquiv.symm ab).1 (finProdFinEquiv.symm ab).2)
    let Eo := formM Mx Gx (Xo Om FS) (Nvec k Jrot Om)
    let T := topM hQ (lamv axis (kof r1 r2) Q) (lamv false (kof z1 z2) Q) S
    (EnclosesMat out.E E ∧ EnclosesMat out.E_omega Eo ∧ EnclosesMat out.top T ∧
      E.PosSemidef ∧ Eo.PosSemidef ∧ T.PosSemidef) ∧
    ∀ (U : Fin 3 → ℝ × ℝ → ℂ) (F Fr Fz : Fin 3 → Fin 3 → ℝ × ℝ → ℂ) (pr ψ : ℝ × ℝ → ℂ),
      ModeFields r1 r2 z1 z2 k U F Fr Fz → (k = 0 → IsStream r1 r2 z1 z2 axis U ψ) →
      ∀ x : Fin (24 * q + 42) → ℂ, BoundaryNumbers q axis k (modeNumbers B U F pr ψ) x →
      ∃ yxi : Fin (nY Q q xq axis (decide (k = 0)) + nXi Q q xq axis (decide (k = 0))) → ℂ,
        let v : Fin (Theta.wd Q q xq axis k) → ℂ := Fin.append yxi x
        ∀ N, Q + 1 ≤ N →
        -- 1.
        (Cells.qf E v + ∑ ab : Fin (3 * 3),
            (rlow axis r1 * tailSum N Q (fun j l => (lamv axis (kof r1 r2) j + lamv false (kof z1 z2) l) *
                ‖coefM B (F (finProdFinEquiv.symm ab).1 (finProdFinEquiv.symm ab).2) j l‖ ^ 2) +
              (if axis then 0 else r2⁻¹ * tailSum N Q (fun j l =>
                ‖coefM B (Nfun k Jrot F (finProdFinEquiv.symm ab).1 (finProdFinEquiv.symm ab).2) j l‖ ^ 2))) ≤
          ∑ ab : Fin (3 * 3),
            (en r1 r2 z1 z2 Polynomial.X 1 (Fr (finProdFinEquiv.symm ab).1 (finProdFinEquiv.symm ab).2) +
              en r1 r2 z1 z2 Polynomial.X 1 (Fz (finProdFinEquiv.symm ab).1 (finProdFinEquiv.symm ab).2) +
              ∫ p, ‖Nfun k Jrot F (finProdFinEquiv.symm ab).1 (finProdFinEquiv.symm ab).2 p‖ ^ 2 / p.1
                ∂mu2 r1 r2 z1 z2)) ∧
        -- 2.
        (Cells.qf Eo v + ∑ a : Fin 3,
            (rlow axis r1 * tailSum N Q (fun j l => (lamv axis (kof r1 r2) j + lamv false (kof z1 z2) l) *
                ‖coefM B (curlF F a) j l‖ ^ 2) +
              (if axis then 0 else r2⁻¹ * tailSum N Q (fun j l => ‖coefM B (Nvfun k Jrot (curlF F) a) j l‖ ^ 2))) ≤
          ∑ a : Fin 3,
            (en r1 r2 z1 z2 Polynomial.X 1 (fun p => Fr (a + 2) (a + 1) p - Fr (a + 1) (a + 2) p) +
              en r1 r2 z1 z2 Polynomial.X 1 (fun p => Fz (a + 2) (a + 1) p - Fz (a + 1) (a + 2) p) +
              ∫ p, ‖Nvfun k Jrot (curlF F) a p‖ ^ 2 / p.1 ∂mu2 r1 r2 z1 z2)) ∧
        -- 3.
        ∑ a : Fin 3, ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => Q ≤ p.1 ∨ Q ≤ p.2),
            ‖coefM B (U a) p.1 p.2‖ ^ 2 ≤
          Cells.qf T v + (min (lamv axis (kof r1 r2) Q) (lamv false (kof z1 z2) Q))⁻¹ *
            ∑ a : Fin 3, ∑ b : Fin 3, tailSum (N + 1) Q (fun j l => ‖coefM B (F a b) j l‖ ^ 2) := by
  intro S FS Om Mx Gx E Eo T
  obtain ⟨-, enc, modes⟩ := CellGeometry._construct_theta.contract M ar fits dispatch smw r1 r2 z1 z2 axis B same
    Q q xq k sz hk
  have e := enc th th_returned th_ok
  have main := CellGeometry._energies.contract M ar fits dispatch smw B sz hQ k Jrot (S := S) e.1 (FS := FS)
    e.2.2.2.1 (Om := Om) e.2.2.1 scalar scalar_ok returned no_report
  refine ⟨main.1, fun U F Fr Fz pr ψ hm hψ x hx => ?_⟩
  obtain ⟨yxi, -, mode, -⟩ := modes U F Fr Fz pr ψ hm hψ x hx
  refine ⟨yxi, fun N hN => ?_⟩
  have h := main.2 _ F Fr Fz mode N hN
  exact ⟨h.1, h.2.1, h.2.2 U hm.vel⟩

/-- **`_construct_theta`, then `_own_rows`.** Runs without a report; `F` are independent test columns that are
divergence free. For every mode with a pressure `pr`, every vector `x` of its boundary numbers and suitable `y, ξ`,
the rows `y0`, `yV`, `yZ` on `w = (y, ξ, x)` are the integrals of the page. -/
theorem CellGeometry._construct_theta.own_rows (M : ArithModel) (ar : arith.MatrixCallsLong.Backend)
    (fits : arith.MatrixCallsLong.BackendFits ar) (dispatch : Bool) (smw : ℕ) {r1 r2 z1 z2 : ℝ} {axis : Bool}
    (B : Bases r1 r2 z1 z2 axis) (same : axis = false → B.W = B.b) {Q q xq m : ℕ} (sz : Sizes Q q)
    (k : ℤ) (hk : axis = true → k = 0)
    {th : ThetaOut Q q (Theta.wd Q q xq axis k)}
    (th_returned : th ∈ CellGeometry._construct_theta M ar dispatch smw (thetaData B Q) q xq axis k)
    (th_ok : th.fault = false)
    {phi0 : Fin 3 → BallMat .complex ((q + 1) * (q + 1)) m}
    {F : Fin 3 → Matrix (Fin ((q + 1) * (q + 1))) (Fin m) ℂ} (eF : ∀ a, EnclosesMat (phi0 a) (F a))
    {out : OwnRows Q m (Theta.wd Q q xq axis k)}
    (returned : out ∈ CellGeometry._own_rows M ar dispatch smw k axis (rowData B Q q) phi0 th.vel th.strain
      th.face_strain th.pres_cols)
    (no_report : out.fault = false)
    (indep : ∀ y, (∀ a, F a *ᵥ y = 0) → y = 0)
    (divfree : ∀ (i : Fin m) (p : ℝ × ℝ), p.1 ∈ Set.Icc r1 r2 → p.2 ∈ Set.Icc z1 z2 →
      deriv (fun x : ℝ => (x : ℂ) * phiF B (F 0) i (x, p.2)) p.1 + ik k * phiF B (F 1) i p +
        (p.1 : ℂ) * deriv (fun y : ℝ => phiF B (F 2) i (p.1, y)) p.2 = 0)
    (on_axis_form : axis = true → ∀ a : Fin 3, a ≠ 2 → ∀ i, ∃ g : ℕ → ℕ → ℂ, ∀ p : ℝ × ℝ,
      phiF B (F a) i p = (p.1 : ℂ) * ∑ j ∈ Finset.range Q, ∑ l ∈ Finset.range (q + 1),
        g j l * (((B.b j).eval p.1 * (B.c l).eval p.2 : ℝ) : ℂ))
    (top0 : ∀ j i, F 0 (finProdFinEquiv (j, Fin.last q)) i = 0)
    (top2 : ∀ l i, F 2 (finProdFinEquiv (Fin.last q, l)) i = 0) :
    (gammaE (rowData B Q q) F).PosDef ∧
    ∀ (U : Fin 3 → ℝ × ℝ → ℂ) (s sr sz : Fin 3 → Fin 3 → ℝ × ℝ → ℂ) (pr prr prz ψ : ℝ × ℝ → ℂ),
      ModeFields r1 r2 z1 z2 k U s sr sz → C1Field pr prr prz → (k = 0 → IsStream r1 r2 z1 z2 axis U ψ) →
      ∀ x : Fin (24 * q + 42) → ℂ, BoundaryNumbers q axis k (modeNumbers B U s pr ψ) x →
      ∃ yxi : Fin (nY Q q xq axis (decide (k = 0)) + nXi Q q xq axis (decide (k = 0))) → ℂ,
        let w : Fin (Theta.wd Q q xq axis k) → ℂ := Fin.append yxi x
        (∀ i, (y0E k axis (rowData B Q q) F (thetaV (thetaData B Q) q xq axis k)
            (thetaS (thetaData B Q) q xq axis k) (thetaFS (thetaData B Q) q xq axis k) (thetaP Q q xq axis k) *ᵥ w) i =
          ∑ a : Fin 3, ∫ p, conj (phiF B (F a) i p) *
            (-(s a 0 p + (p.1 : ℂ) * sr a 0 p) -
              (![ik k * s 0 1 p - s 1 1 p, ik k * s 1 1 p + s 0 1 p, ik k * s 2 1 p] a) -
              (p.1 : ℂ) * sz a 2 p +
              (p.1 : ℂ) * (1 / 2 * U a p + 1 / 2 * ((p.1 : ℂ) * s a 0 p + ((p.2 - z1 : ℝ) : ℂ) * s a 2 p)) +
              ![(p.1 : ℂ) * prr p, ik k * pr p, (p.1 : ℂ) * prz p] a) ∂mu2 r1 r2 z1 z2) ∧
        (∀ i, (yVE (rowData B Q q) F (thetaV (thetaData B Q) q xq axis k) *ᵥ w) i =
          ∑ a, ∫ p, (p.1 : ℂ) * conj (phiF B (F a) i p) * U a p ∂mu2 r1 r2 z1 z2) ∧
        (∀ i, (yZE (rowData B Q q) F (thetaS (thetaData B Q) q xq axis k) *ᵥ w) i =
          1 / 2 * ∑ a, ∫ p, (p.1 : ℂ) * conj (phiF B (F a) i p) * s a 2 p ∂mu2 r1 r2 z1 z2) := by
  obtain ⟨-, enc, modes⟩ := CellGeometry._construct_theta.contract M ar fits dispatch smw r1 r2 z1 z2 axis B same
    Q q xq k sz hk
  have e := enc th th_returned th_ok
  have rows := CellGeometry._own_rows.contract M ar fits dispatch smw B sz k eF
    (Vx := thetaV (thetaData B Q) q xq axis k) e.2.1 (S := thetaS (thetaData B Q) q xq axis k) e.1
    (FS := thetaFS (thetaData B Q) q xq axis k) e.2.2.2.1 (P := thetaP Q q xq axis k) e.2.2.2.2.1 returned no_report
  obtain ⟨gam, -, yV, yZ⟩ := rows.2.1 indep
  refine ⟨gam, fun U s sr szz pr prr prz ψ hm hpr hψ x hx => ?_⟩
  obtain ⟨yxi, -, mode, vel, p0, p1, p2, p3⟩ := modes U s sr szz pr ψ hm hψ x hx
  refine ⟨yxi, ?_, ?_, ?_⟩
  · exact rows.2.2 r1 r2 z1 z2 axis B Q q m _ k sz hk F divfree on_axis_form top0 top2 U s sr szz pr prr prz
      (fun a => hm.vel a) hm.grad hpr _ _ _ _ _ vel mode.coef mode.left mode.right mode.bottom mode.top
      p0 p1 p2 p3
  · exact yV _ U (fun a => memLp_rect (hm.vel a).cf) vel
  · exact yZ _ (fun a => s a 2) (fun a => memLp_rect (hm.grad a 2).cf) (fun a => mode.coef a 2)

/-! ### The hypotheses hold together -/

lemma modeFields_zero (r1 r2 z1 z2 : ℝ) (k : ℤ) :
    ModeFields r1 r2 z1 z2 k (fun _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ => 0) := by
  have c : C1Field (fun _ => 0) (fun _ => 0) (fun _ => 0) :=
    ⟨continuous_const, continuous_const, continuous_const, fun _ _ => hasDerivAt_const _ _,
      fun _ _ => hasDerivAt_const _ _⟩
  refine ⟨fun _ => c, fun _ _ => c, fun p _ _ => by simp, fun p _ _ => by simp, fun a b => ?_⟩
  have z : (fun p : ℝ × ℝ => Nfun k Jrot (fun _ _ _ => (0 : ℂ)) a b p / ((Real.sqrt p.1 : ℝ) : ℂ)) =
      fun _ => 0 := by
    funext p
    simp [Nfun]
  rw [z]
  exact MemLp.zero'

/-- The hypotheses of the contract hold together, on an axis cell and off the axis (`Q = 4`, `q = 2`), with the zero
mode. -/
theorem CellGeometry._construct_theta.exists_example (axis : Bool) :
    ∃ (B : Bases (if axis then 0 else 1) 2 0 1 axis) (_ : axis = false → B.W = B.b) (_ : Sizes 4 2)
      (ar : arith.MatrixCallsLong.Backend) (_ : arith.MatrixCallsLong.BackendFits ar)
      (U : Fin 3 → ℝ × ℝ → ℂ) (s sr sz : Fin 3 → Fin 3 → ℝ × ℝ → ℂ) (pr ψ : ℝ × ℝ → ℂ)
      (_ : ModeFields (if axis then 0 else 1) 2 0 1 0 U s sr sz)
      (_ : IsStream (if axis then 0 else 1) 2 0 1 axis U ψ)
      (x : Fin (24 * 2 + 42) → ℂ), BoundaryNumbers 2 axis 0 (modeNumbers B U s pr ψ) x := by
  have hr : (if axis then (0 : ℝ) else 1) < 2 := by cases axis <;> norm_num
  obtain ⟨B0⟩ := Bases.exists_ (r1 := if axis then 0 else 1) (r2 := 2) (z1 := 0) (z2 := 1) (axis := axis) hr
    one_pos (fun h => by simp [h]) (fun h => by simp [h])
  have pick : ∃ B : Bases (if axis then 0 else 1) 2 0 1 axis, axis = false → B.W = B.b := by
    cases axis
    · exact ⟨{ B0 with W := B0.b, hW := B0.hb }, fun _ => rfl⟩
    · exact ⟨B0, fun h => by cases h⟩
  obtain ⟨B, same⟩ := pick
  obtain ⟨ar, -, fits⟩ := arith.MatrixCallsLong.BackendFits.exists_backend true
  have hm := modeFields_zero (if axis then 0 else 1) 2 0 1 0
  obtain ⟨ψ, hψ, x, hx⟩ := CellGeometry._construct_theta.mode_numbers B 2 0 _ _ _ _ (fun _ => 0) hm
  exact ⟨B, same, ⟨le_rfl, le_rfl⟩, ar, fits, _, _, _, _, _, ψ, hm, hψ rfl, x, hx⟩

end cells.cell_geometry
end

#print axioms cells.cell_geometry.CellGeometry._construct_theta.contract
#print axioms cells.cell_geometry.CellGeometry._construct_theta.energies
#print axioms cells.cell_geometry.CellGeometry._construct_theta.own_rows
#print axioms cells.cell_geometry.CellGeometry._construct_theta.exists_example
