import Audit.Common.Lengths.KeysOrder
import Audit.Common.Lengths.Result

/-!
# The rows of the velocity, for the operands in either order

`velocity_rows` and `velocityW_rows` (`Result.lean`) are about the velocity formulas in the written order. A generated
kernel sorts the operands of each addition and multiplication (`arith/balls.py:561-562`). Here the same two kinds of
rows for any balls of the sets `velS` of `KeysOrder.lean`.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd1b Common arith.kernels.balls orbit.tables orbit.box

namespace Common.Lengths

variable (M : ArithModel) (kl : Bool) (C : Cell)

private lemma velS_size (it : Fin C.Nt) (ix : Fin C.Nx) (K : Key C.Nt C.Nx) (H : KeyData M C it ix K) (c : Fin 3)
    (v : BallOf .complex) (hv : v ∈ Order.velS M kl K it ix c) : BoundC v (3 * 10 ^ 26) := by
  have h := ((Order.values_of_one_key_any_order M kl C it ix K H).2 c).1 v hv
  refine Bnd.mono (k := .complex) h ?_
  exact mul_le_of_le_one_right (by norm_num) (sig_range C it H.e).2

/-- **The rows of the kind `velocity`**, the operands in either order. -/
theorem velocity_rows_any_order {N : ℕ} (small : N ≤ 10 ^ 8) (it : Fin N → Fin C.Nt) (ix : Fin N → Fin C.Nx)
    (K : Fin N → Key C.Nt C.Nx) (comp : Fin N → Fin 3) (H : ∀ i, KeyData M C (it i) (ix i) (K i))
    (v : Fin N → BallOf .complex) (hv : ∀ i, v i ∈ Order.velS M kl (K i) (it i) (ix i) (comp i))
    {z : Fin N → ComplexF} {err : Float64Val}
    (result : (z, err) ∈ cell_linear M (fun i => (v i : ComplexBall))) :
    l2 (fun j => (realRow z j).val) ≤ RowKind.velocity.limit ∧
      (err.IsFin → err.val ≤ RowKind.velocity.limit) :=
  velocity_rows_of_size M small v
    (fun i => velS_size M kl C (it i) (ix i) (K i) (H i) (comp i) (v i) (hv i)) result

/-- **The rows of the kind `velocityW`**, the operands in either order. -/
theorem velocityW_rows_any_order {N : ℕ} (small : N ≤ 10 ^ 8) (it : Fin N → Fin C.Nt) (ix : Fin N → Fin C.Nx)
    (K : Fin N → Key C.Nt C.Nx) (comp : Fin N → Fin 3) (H : ∀ i, KeyData M C (it i) (ix i) (K i))
    (v r : Fin N → BallOf .complex) (hv : ∀ i, v i ∈ Order.velS M kl (K i) (it i) (ix i) (comp i))
    (hr : ∀ i, r i ∈ AnyOrder.mul M ({v i} : Set (BallOf .complex)) ({(K i).wb M} : Set (BallOf .real)))
    {z : Fin N → ComplexF} {err : Float64Val}
    (result : (z, err) ∈ cell_linear M (fun i => (kappaRow M kl (r i) : ComplexBall))) :
    l2 (fun j => (realRow z j).val) ≤ RowKind.velocityW.limit ∧
      (err.IsFin → err.val ≤ RowKind.velocityW.limit) :=
  velocityW_rows_of_size M small _ (fun i => kappaRow_size M kl (K i) (H i).j1 (H i).j2
    (velS_size M kl C (it i) (ix i) (K i) (H i) (comp i) (v i) (hv i)) (hr i)) result

end Common.Lengths
