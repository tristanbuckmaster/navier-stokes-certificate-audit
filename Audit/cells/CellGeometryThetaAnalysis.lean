import Audit.cells.CellGeometryThetaTraces

/-!
# `CellGeometry._construct_theta`: the numbers of a mode satisfy the relations, and a stream function exists

`thetaAnalysis : ThetaAnalysis` and `thetaStream : ThetaStream` (`CellGeometryThetaStatement`).
-/

open NSOrbit NSOrbit.KitFloat Common arith.backends arith.kernels.balls
open Polynomial (C derivative)
open MeasureTheory
open scoped Matrix Polynomial

noncomputable section
namespace cells.cell_geometry

theorem thetaRel_mode {r1 r2 z1 z2 : ℝ} {axis : Bool} (B : Bases r1 r2 z1 z2 axis)
    (same : axis = false → B.W = B.b) {Q q : ℕ} {k : ℤ} (sz' : Sizes Q q) (ax : axis = true → k = 0)
    {U : Fin 3 → ℝ × ℝ → ℂ} {s sr sz : Fin 3 → Fin 3 → ℝ × ℝ → ℂ} {pr ψ : ℝ × ℝ → ℂ}
    (hm : ModeFields r1 r2 z1 z2 k U s sr sz) (hψ : k = 0 → IsStream r1 r2 z1 z2 axis U ψ) :
    ThetaRel (thetaData B Q) q axis k (modeNumbers B U s pr ψ) where
  dr_off := by
    intro h a j l hj _
    subst h
    exact rel_dr_off hm B sz' a j l hj
  dr_axis0 := by
    intro h j l hj _
    subst h
    exact rel_dr_axis0 hm B sz' (ax rfl) j l hj
  dr_axis1 := by
    intro h j l hj _
    subst h
    exact rel_dr_axis1 hm B sz' (ax rfl) j l hj
  dr_axis2 := by
    intro h j l hj _
    subst h
    exact rel_dr_axis2 hm B sz' j l hj
  dz a j m _ hm' := rel_dz B hm sz' a j m hm'
  polar a j l hj _ := rel_polar B hm sz' a j l hj
  s21 k0 j l := rel_s21 hm B k0 j l
  div j l := rel_div hm B j l
  trace := by
    intro j a i hi
    cases axis
    · exact rel_trace_off hm B (same rfl) sz' _ a i hi
    · exact rel_trace_axis hm B sz' _ a i hi
  psiR k0 i hi := rel_psiR B hm (hψ k0) i hi Q
  psiZ k0 j := rel_psiZ B hm (hψ k0) sz' j
  sideR_z i _ a l hl := rel_sideR_z B hm i a l hl sz'
  sideR_t i hi a l _ := rel_sideR_t B hm i hi a l Q
  sideR_div i hi l _ := rel_sideR_div B hm i hi l
  sideZ_r j a l hl := rel_sideZ_r B hm j a l hl sz'
  sideZ_t j a l _ := rel_sideZ_t B hm j a l
  sideZ_div j l _ := rel_sideZ_div B hm j l

/-- **The three matrices are invertible, and the numbers of a mode satisfy the relations.** -/
theorem thetaAnalysis : ThetaAnalysis := by
  intro r1 r2 z1 z2 axis B same Q q k sz' ax
  exact ⟨thetaData_good B sz', fun U s sr sz pr ψ hm hψ => thetaRel_mode B same sz' ax hm hψ⟩

/-- **A stream function exists.** -/
theorem thetaStream : ThetaStream := by
  intro r1 r2 z1 z2 axis rlt zlt on U s sr sz hm
  have h0 := hm.vel 0
  have h2 := hm.vel 2
  have eq : ∀ x ∈ Set.Icc r1 r2, ∀ y ∈ Set.Icc z1 z2,
      U 0 (x, y) + (x : ℂ) * s 0 0 (x, y) + (x : ℂ) * s 2 2 (x, y) = 0 := by
    intro x hx y hy
    have p := (hm.polar (x, y) hx hy).2.1
    have d := hm.div (x, y) hx hy
    have i0 : ik 0 = 0 := by
      unfold ik
      rw [Int.cast_zero, mul_zero]
    rw [i0, zero_mul, zero_add] at p
    linear_combination (x : ℂ) * d - p
  obtain ⟨ψ, dr, dz, zero⟩ := poly.potential r1 r2 z1 z2 rlt zlt (U 0) (U 2) (s 0 0) (s 2 0) (s 0 2) (s 2 2)
    h0.cf h2.cf h0.cr h2.cz h0.dr h0.dz h2.dr h2.dz eq
  exact ⟨ψ, ⟨fun p h1 h2 => dr p.1 h1 p.2 h2, fun p h1 h2 => dz p.1 h1 p.2 h2, fun h z _ => zero (on h) z⟩⟩

end cells.cell_geometry
end

#print axioms cells.cell_geometry.thetaAnalysis
#print axioms cells.cell_geometry.thetaStream
