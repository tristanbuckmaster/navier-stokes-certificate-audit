import Audit.Common.Float

/-!
# The sign of a diagonal entry of a matrix product

Holds, line 741: a diagonal entry of `Y @ Y.T` with a real `Y`. The assumption on the form of a matrix product
(`Common/Assumptions.md`, section 5, row "Matrix products"; P4) says that an entry is a sum, in some order, of its own
rounded products. On the diagonal each product is a square. Here: whatever the order, and whether a product is rounded
alone or fused with one addition, a finite result is not below 0. This is the conjunct `diag` of
`holds.enclosures.err.cublas`, so it is no assumption of its own.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace holds.enclosures

/-- The numbers that a sum of squares, rounded to nearest, can give: any tree. -/
inductive SquareSum (M : ArithModel) : Float64Val → Prop
  | empty : SquareSum M float64Zero
  | square (y : Float64Val) : SquareSum M (M.mul_rn y y)
  | add {a b : Float64Val} : SquareSum M a → SquareSum M b → SquareSum M (M.add_rn a b)
  | fused {a : Float64Val} (y : Float64Val) : SquareSum M a → SquareSum M (M.fma_rn y y a)

theorem SquareSum.nonneg {M : ArithModel} {r : Float64Val} (h : SquareSum M r) : r.IsFin → 0 ≤ r.val := by
  induction h with
  | empty => intro _; rw [val_float64Zero]
  | square y =>
    intro f
    rw [mul_rn_val M f]
    exact rn_nonneg M (mul_self_nonneg _)
  | add _ _ iha ihb =>
    intro f
    have args := add_rn_isFin_args M f
    rw [add_rn_val M f]
    exact rn_nonneg M (add_nonneg (iha args.1) (ihb args.2))
  | fused y _ ih =>
    intro f
    have args := fma_rn_isFin_args M f
    rw [fma_rn_val M f]
    exact rn_nonneg M (add_nonneg (mul_self_nonneg _) (ih args.2.2))

#print axioms SquareSum.nonneg

end holds.enclosures
