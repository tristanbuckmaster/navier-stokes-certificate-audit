import Audit.cells.CellGeometryMoments

/-!
Fields with continuous first derivatives, and two small facts that several files of `cell_geometry` use.
-/

open NSOrbit NSOrbit.KitFloat Common arith.backends arith.kernels.balls
open Polynomial (C derivative)
open MeasureTheory
open scoped Matrix Polynomial ComplexConjugate ComplexOrder Kronecker

noncomputable section
namespace cells.cell_geometry

/-- A field with continuous first derivatives. -/
structure C1Field (f fr fz : ℝ × ℝ → ℂ) : Prop where
  cf : Continuous f
  cr : Continuous fr
  cz : Continuous fz
  dr : ∀ x y, HasDerivAt (fun s => f (s, y)) (fr (x, y)) x
  dz : ∀ x y, HasDerivAt (fun s => f (x, s)) (fz (x, y)) y

/-- `Σ_j c_j mom(L b_j, P) = mom(L V, P)` when `V = Σ c_j b_j`. -/
lemma mom_rep {r1 r2 z1 z2 : ℝ} {n : ℕ} (L V R : ℝ[X]) (c : Fin n → ℝ) (p : Fin n → ℝ[X])
    (hV : V = ∑ j, c j • p j) {f : ℝ × ℝ → ℂ} (hf : MemLp f 2 (mu2 r1 r2 z1 z2)) :
    mom r1 r2 z1 z2 (L * V) R f = ∑ j, (c j : ℂ) * mom r1 r2 z1 z2 (L * p j) R f := by
  rw [hV, Finset.mul_sum]
  simp_rw [mul_smul_comm]
  rw [mom_sum_left _ _ _ _ hf]

lemma mom_rep_right {r1 r2 z1 z2 : ℝ} {n : ℕ} (L V : ℝ[X]) (c : Fin n → ℝ) (p : Fin n → ℝ[X])
    (hV : V = ∑ j, c j • p j) {f : ℝ × ℝ → ℂ} (hf : MemLp f 2 (mu2 r1 r2 z1 z2)) :
    mom r1 r2 z1 z2 L V f = ∑ j, (c j : ℂ) * mom r1 r2 z1 z2 L (p j) f := by
  rw [hV, mom_sum_right _ _ _ _ hf]

namespace Bases

variable {r1 r2 z1 z2 : ℝ} {axis : Bool} (B : Bases r1 r2 z1 z2 axis)

include B

lemma lw_nonneg : ∀ x ∈ Set.Icc r1 r2, 0 ≤ (lw axis).eval x := fun _ hx => lw_eval_nonneg B.r1_nonneg hx.1

end Bases

end cells.cell_geometry
end
