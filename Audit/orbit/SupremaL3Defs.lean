import Audit.Common.Assumptions
import Audit.Common.Library
import Audit.orbit.suprema

/-!
# `orbit/suprema.py`, `l3_bounds`: definitions and statement

Page: `suprema.md`. The theorem is in `SupremaL3.lean`.
-/

open NSOrbit NSOrbit.KitFloat Common MeasureTheory
open scoped ENNReal

namespace orbit.suprema

/-- A power `v ** (1/p)`, `p = 2, 4`, of an array on the card: the page assumes a relative error below `2e-9`
(`Assumptions.md`, section 8, L5). `y` is the exact power. The power of 0 is 0. Only the lower side of this error is taken;
no upper bound of the root is used. -/
def torch_root (v : Float64Val) (y : ℝ) : Prog Float64Val := Prog.any fun r => NonNegOrInf r ∧
  (r.IsFin → v.IsFin ∧ (1 - 2 / 10 ^ 9) * y ≤ r.val ∧ (v.val = 0 → r.val = 0))

/-- `l3_bounds`, lines 248-253. `sum(...)` of arrays adds one after the other, starting with the whole number 0. The test
of line 254 stops the call if `o` is not finite. -/
noncomputable def l3_bounds (M : ArithModel) {L : ℕ} (acc2 acc4 : Fin L → Float64Val) :
    Prog (Float64Val × Float64Val) := do
  let r2 ← Prog.each fun l => torch_root (acc2 l) (Real.sqrt (acc2 l).val)
  let r4 ← Prog.each fun l => torch_root (acc4 l) (Real.sqrt (Real.sqrt (acc4 l).val))
  let a2 := (List.ofFn r2).foldl M.add_rn float64Zero
  let a4 := (List.ofFn r4).foldl M.add_rn float64Zero
  let o := M.mul_rn (M.mul_rn (M.mul_rn a2 a4) a4) (M.add_rn float64One (lit M (1 / 10 ^ 8)))
  Prog.require o.IsFin
  pure (o, a2)

/-- The statement. `present l`: the cell has the family `l`. `I2 l`, `I4 l` are the exact integrals `I_{p,l}` of the page.
`sums` is what `cell_lp` concludes (conclusions 1 and 2), and `absent` is its statement on the other families.
The three conclusions: the bound of `o` (and `o = 0` for a cell without families, `o ≥ 2^-1003` otherwise), the integral
of the third power, and the second array. In the integral `g l` is `|∇H_l|` on the cell, its mirror image and the azimuth,
with the measure `R^2 dR dx dφ`; its hypotheses are conclusion 3 of `cell_lp`. -/
def l3_bounds.Contract : Prop :=
  ∀ (M : ArithModel) (L : ℕ) (acc2 acc4 : Fin L → Float64Val) (present : Fin L → Prop) (I2 I4 : Fin L → ℝ),
    L ≤ 102 → (∀ l, 0 ≤ I2 l) → (∀ l, 0 ≤ I4 l) → (∀ l, NonNegOrInf (acc2 l) ∧ NonNegOrInf (acc4 l)) →
    (sums : ∀ l, present l →
      ((acc2 l).IsFin → (1 - 181 * 10 ^ 5 * u) * I2 l ≤ (acc2 l).val ∧ (2 : ℝ) ^ (-1002 : ℤ) ≤ (acc2 l).val) ∧
      ((acc4 l).IsFin → (1 - 181 * 10 ^ 5 * u) * I4 l ≤ (acc4 l).val ∧ (2 : ℝ) ^ (-1002 : ℤ) ≤ (acc4 l).val)) →
    (absent : ∀ l, ¬ present l → acc2 l = float64Zero ∧ acc4 l = float64Zero ∧ I2 l = 0 ∧ I4 l = 0) →
    ∀ out, out ∈ l3_bounds M acc2 acc4 →
      out.1.IsFin ∧
      (∑ l, Real.sqrt (I2 l)) * (∑ l, Real.sqrt (Real.sqrt (I4 l))) ^ 2 ≤ out.1.val ∧
      ((∀ l, ¬ present l) → out.1.val = 0) ∧
      ((∃ l, present l) → (2 : ℝ) ^ (-1003 : ℤ) ≤ out.1.val) ∧
      (∀ (Ω : Type) [MeasurableSpace Ω] (ν : Measure Ω) (g : Fin L → Ω → ℝ≥0∞), (∀ l, AEMeasurable (g l) ν) →
        (∀ l, ∫⁻ x, g l x ^ (2 : ℝ) ∂ν ≤ ENNReal.ofReal (4 * Real.pi * I2 l)) →
        (∀ l, ∫⁻ x, g l x ^ (4 : ℝ) ∂ν ≤ ENNReal.ofReal (4 * Real.pi * I4 l)) →
        ∫⁻ x, (∑ l, g l x) ^ (3 : ℝ) ∂ν ≤ ENNReal.ofReal (4 * Real.pi * out.1.val)) ∧
      out.2.IsFin ∧ (1 - 1 / 10 ^ 8) * ∑ l, Real.sqrt (I2 l) ≤ out.2.val

end orbit.suprema
