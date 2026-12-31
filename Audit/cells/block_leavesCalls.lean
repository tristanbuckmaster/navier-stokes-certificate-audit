import Audit.cells.block_leaves
import Audit.Common.MatrixCallsBatch

/-!
# `CellLeaves.run` with the four functions that it calls

`hermitian_ball` is `hermLower`, the two products are `batch_plain` and `batch_adj`, and `batch_from_ball` is the
function of `elimination.lean`. So `contract` of `block_leaves.lean` holds with no hypothesis on a called function.
-/

open NSOrbit NSOrbit.KitFloat Common
open arith.kernels.balls (EnclosesLow)
open scoped Matrix

namespace cells.block_leaves

variable {nb a b : ℕ}

theorem batch_plain_product (M : ArithModel) {m k n : ℕ} :
    PlainProduct (arith.MatrixCalls.batch_plain M (nb := nb) (m := m) (k := k) (n := n)) :=
  fun _ _ _ hP X Y hX hY z => (arith.MatrixCalls.batch_plain.contract M hP X Y hX
    (fun z => arith.MatrixCalls.enclosesLowMat_of_enclosesMat (hY z)) z).1

theorem batch_adj_product (M : ArithModel) {m k n : ℕ} :
    AdjointProduct (arith.MatrixCalls.batch_adj M (nb := nb) (m := m) (k := k) (n := n)) :=
  fun _ _ _ hP X Y hX hY z => arith.MatrixCalls.batch_adj.contract M hP X Y
    (fun z => arith.MatrixCalls.enclosesLowMat_of_enclosesMat (hX z))
    (fun z => arith.MatrixCalls.enclosesLowMat_of_enclosesMat (hY z)) z

/-- **`CellLeaves.run`, the step for an uncoupled leaf**, with the called functions. Assumed: `b < 2^22` (memory),
`clamp` hands on "not a number" (L6), `torch.frexp` splits `v = m 2^e` with `1/2 <= m < 1` (L11), and the ball map
encloses `T`. -/
theorem CellLeaves.run.contract_calls (M : ArithModel) (clampNaN : Float64Val) (hL6 : clampNaN = .nan)
    (frexpExp : ℝ → ℤ) (hFrexp : ∀ v : ℝ, 0 < v → v < 2 ^ frexpExp v)
    (hL11 : ∀ v : ℝ, 0 < v → (2 : ℝ) ^ (frexpExp v - 1) ≤ v) (order : b < 2 ^ 22) (n_cols : ℕ)
    {X : Fin nb → BallMat .complex a a} {T : Fin a → Fin b → ℝ} {Tb : Option (BallMat .complex a b)}
    (map : ∀ B, Tb = some B → EnclosesMat B (cmap T))
    {Y : Fin nb → Matrix (Fin a) (Fin a) ℂ} (Y_hermitian : ∀ z, (Y z).IsHermitian)
    (X_below : ∀ z i j, j < i → EnclosesLow (X z i j) (Y z i j))
    (X_diag : ∀ z i, EnclosesLow (elimination.zeroImag (X z i i)) (Y z i i))
    {out : Fin nb → PairMat .complex b b}
    (h : (out, false) ∈ CellLeaves.run elimination.hermLower (arith.MatrixCalls.batch_plain M)
      (arith.MatrixCalls.batch_adj M) (fun B => elimination.batch_from_ball M clampNaN frexpExp B n_cols) X T Tb) :
    ∀ z, (out z).LowerFin → ∀ v : Fin b → ℂ, Cells.qf (out z).herm v ≤ Cells.qf (Y z) (cmap T *ᵥ v) :=
  CellLeaves.run.contract _ _ _ _ (fun _ _ hH below diag => elimination.hermLower_low hH below diag)
    (batch_plain_product M) (batch_adj_product M)
    (fun _ _ hH below diag _ hout => elimination.batch_from_ball.contract M clampNaN hL6 frexpExp hFrexp hL11 order
      hH below diag hout)
    map Y_hermitian X_below X_diag h

end cells.block_leaves

#print axioms cells.block_leaves.CellLeaves.run.contract
#print axioms cells.block_leaves.CellLeaves.run.contract_calls
