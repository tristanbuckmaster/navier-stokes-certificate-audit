import Audit.Common.ExteriorForm.Setting

/-!
# `v_z = 0` on `z = 0` from the symmetry of the class (`ExteriorForm.md`, (E2) and step 5)

The fields of the class keep their form under `(θ, z) → (−θ, −z)`, `(v_r, v_θ, v_z) → (v_r, −v_θ, −v_z)`. The map
takes the label `(n, l)` to `(−n, l − n)`, so it fixes each label `(0, l)`, and the `v_z` of such a label is odd in
`z` (page). Here: a representative that is odd in `z` and is the integral of `fz` along the lines from `z = 0` is what
`Lines` asks. So `v_z = 0` on the plane is not a hypothesis of its own.

The representative itself (a field of (E2) has one that is regular on lines) is on the page, step 5, by hand.
-/

namespace Common.ExteriorForm

open MeasureTheory Set
open Common.CellForm

/-- A function that is odd in `z` and continuous along the lines up to the plane vanishes on the plane. -/
theorem ZeroOnPlane.of_odd {H : ℝ} {f fz : ℝ → ℝ → ℂ}
    (h : ∀ᵐ r : ℝ, H < r → (∀ z, f r (-z) = -f r z) ∧ ∀ b : ℝ, 0 < b →
      IntervalIntegrable (fun z => fz r z) volume 0 b ∧ f r b - f r 0 = ∫ z in (0:ℝ)..b, fz r z) :
    ZeroOnPlane H f fz := by
  filter_upwards [h] with r hr Hr b hb
  obtain ⟨odd, line⟩ := hr Hr
  have a := odd 0
  rw [neg_zero] at a
  have z0 : f r 0 = 0 := by linear_combination a / 2
  refine ⟨(line b hb).1, ?_⟩
  rw [← (line b hb).2, z0, sub_zero]

/-- `Lines`, with the condition on `z = 0` replaced by the symmetry of the class. -/
theorem Lines.of_flip {H₀ : ℝ} {U : Fld}
    (h : ∀ l : ℤ, ∀ j : Fin 3, ∃ f : ℝ → ℝ → ℂ,
      (∀ᵐ x ∂muA (outside H₀), f x.1 x.2 = hat U.v (0, l) x j) ∧
      LineRegular H₀ f (fun r z => hat U.s (0, l) (r, z) (j, 0)) (fun r z => hat U.s (0, l) (r, z) (j, 2)) ∧
      (j = 2 → ∀ᵐ r : ℝ, H₀ < r → (∀ z, f r (-z) = -f r z) ∧ ∀ b : ℝ, 0 < b →
        IntervalIntegrable (fun z => hat U.s (0, l) (r, z) (j, 2)) volume 0 b ∧
        f r b - f r 0 = ∫ z in (0:ℝ)..b, hat U.s (0, l) (r, z) (j, 2))) :
    Lines H₀ U := by
  intro l j
  obtain ⟨f, eq, reg, odd⟩ := h l j
  exact ⟨f, eq, reg, fun j2 => ZeroOnPlane.of_odd (odd j2)⟩

end Common.ExteriorForm
