import Audit.Common.BallExpr

/-!
# `BallBackend.evaluate` (`arith/backends.py`, lines 228-229) for any expression

`evaluate(X)` is `X.evaluate()`: the expression is computed entry by entry by one fused kernel. The model is
`BallExpr.eval` on the places of the matrix; a factor or term that is broadcast is a leaf that does not depend on one of
the two indices. `evaluate` of a sum and of a difference, with the radii of the terms, is in `arith/backends.lean`.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace arith.backends

variable {k : Kind} {m n : ℕ}

/-- `BallBackend.evaluate` of an expression of a matrix with `m` rows and `n` columns. -/
noncomputable def BallBackend.evaluate_expr (M : ArithModel) (keepLow : Bool) (e : BallExpr (Fin m × Fin n) k) : BallMat k m n :=
  fun i j => e.eval M keepLow (i, j)

/-- **Conclusion 1 of `evaluate` for any expression**: the result encloses the exact value of the formula. -/
theorem BallBackend.evaluate_expr.contract (M : ArithModel) (keepLow : Bool) (e : BallExpr (Fin m × Fin n) k)
    {X : Fin m × Fin n → ℂ} (proper : e.Proper) (h : e.Denotes X) :
    EnclosesMat (BallBackend.evaluate_expr M keepLow e) (Matrix.of fun i j => X (i, j)) :=
  fun i j => BallExpr.eval_encloses M keepLow e proper h (i, j)

end arith.backends

#print axioms arith.backends.BallBackend.evaluate_expr.contract
