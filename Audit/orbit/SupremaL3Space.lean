import Audit.orbit.SupremaL3Sums
import Audit.orbit.SupremaL3

/-!
# `orbit/suprema.py`, `cell_lp`: conclusion 3, the integral in space

Page: `suprema.md`, section `cell_lp`. `cell_lp.azimuth` has one time and one radius. Here is the integral over the cell,
its mirror image and the azimuth, in the form that `l3_bounds.Contract` takes.
-/

open MeasureTheory
open scoped ENNReal

namespace orbit.suprema

/-- **Conclusion 3 of `cell_lp` in space.** `μ` is the measure `R² dR dx` on the cell, `Bool` the cell and its mirror
image, `φ` the azimuth. `g` is `|∇H_l|`, `G z` the bound `G_l^{p/2}` at the point `z` as a function of the one angle of
the family, `c z σ + k φ` that angle at the azimuth `φ`, `k ≠ 0`. The integral on the right is `I_{p,l}`. -/
theorem cell_lp.space {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [SFinite μ] {p : ℝ}
    (g : (Z × Bool) × ℝ → ℝ≥0∞) (G : Z → ℝ → ℝ) (c : Z → Bool → ℝ) {k : ℤ} (k0 : k ≠ 0)
    (per : ∀ z, Function.Periodic (G z) (2 * Real.pi)) (cont : ∀ z, Continuous (G z)) (nonneg : ∀ z a, 0 ≤ G z a)
    (int : Integrable (fun z => (2 * Real.pi)⁻¹ * ∫ a in (0 : ℝ)..2 * Real.pi, G z a) μ)
    (le : ∀ z σ φ, g ((z, σ), φ) ^ p ≤ ENNReal.ofReal (G z (c z σ + k * φ))) :
    ∫⁻ x, g x ^ p ∂((μ.prod Measure.count).prod (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
      ≤ ENNReal.ofReal (4 * Real.pi * ∫ z, ((2 * Real.pi)⁻¹ * ∫ a in (0 : ℝ)..2 * Real.pi, G z a) ∂μ) := by
  have two : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have inner : ∀ y : Z × Bool, ∫⁻ φ in Set.Ioc 0 (2 * Real.pi), g (y, φ) ^ p
      ≤ ENNReal.ofReal (∫ a in (0 : ℝ)..2 * Real.pi, G y.1 a) := by
    rintro ⟨z, σ⟩
    have cc : Continuous fun φ : ℝ => G z (c z σ + k * φ) := (cont z).comp (by fun_prop)
    refine (lintegral_mono fun φ => le z σ φ).trans (le_of_eq ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal ((cc.intervalIntegrable _ _).1) (ae_of_all _ fun φ => nonneg _ _),
      ← intervalIntegral.integral_of_le two, turn (per z) (cont z) _ k0]
  have mean0 : ∀ z, 0 ≤ (2 * Real.pi)⁻¹ * ∫ a in (0 : ℝ)..2 * Real.pi, G z a := fun z =>
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg two fun a _ => nonneg z a)
  calc _ ≤ ∫⁻ y, (∫⁻ φ in Set.Ioc 0 (2 * Real.pi), g (y, φ) ^ p) ∂(μ.prod Measure.count) := lintegral_prod_le _
    _ ≤ ∫⁻ y : Z × Bool, ENNReal.ofReal (∫ a in (0 : ℝ)..2 * Real.pi, G y.1 a) ∂(μ.prod Measure.count) :=
      lintegral_mono inner
    _ ≤ ∫⁻ z, (∫⁻ _ : Bool, ENNReal.ofReal (∫ a in (0 : ℝ)..2 * Real.pi, G z a) ∂Measure.count) ∂μ :=
      lintegral_prod_le _
    _ = ∫⁻ z, ENNReal.ofReal (4 * Real.pi * ((2 * Real.pi)⁻¹ * ∫ a in (0 : ℝ)..2 * Real.pi, G z a)) ∂μ := by
      refine lintegral_congr fun z => ?_
      rw [lintegral_count, tsum_fintype, Fintype.sum_bool,
        ← ENNReal.ofReal_add (intervalIntegral.integral_nonneg two fun a _ => nonneg z a)
          (intervalIntegral.integral_nonneg two fun a _ => nonneg z a)]
      congr 1
      have : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp
      ring
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (int.const_mul _)
        (ae_of_all _ fun z => mul_nonneg (by positivity) (mean0 z)), integral_const_mul]

end orbit.suprema

#print axioms orbit.suprema.cell_lp.space
