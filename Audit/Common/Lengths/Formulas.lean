import Audit.Common.Lengths.Jets

/-!
# The formulas of the velocity, `R·curl` and the slots, for one key

`orbit/defect_program.py:73-215` (`DefectFormulas`), written by hand in the ball operations of `Common/BallExpr.lean`.
**No theorem says that these trees give the exact formulas** (`Denotes`): a wrong sign or index would not be seen by
the size bounds. Not written out: the batch that holds only the pressure (there the slot is one of the terms below), and
the short cuts of `arb` for the factors `0` and `±1`, which are exact and enlarge nothing. For the
factors 2 and 4 in `dx_q` and `2 x` in the second curl the program takes `scale2` (`arith/balls.py:395-412`); here they
are products with the ball of the number. The sets of `KeysOrder.lean` hold both (`timesNum`), and `rows` uses the sets.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd1b Common arith.kernels.balls

namespace Common.Lengths

variable (M : ArithModel) (kl : Bool)

local notation:65 x " ⊕ " y => BallOf.add M x y
local notation:70 x " ⊗ " y => BallOf.mul M x y
local notation "neg" => BallOf.neg
local notation "iu" => BallOf.timesI

/-- The balls of one node and one key that are not jets: `q`, `x`, `r`, the values of the grid, the number `w` and the
number `k` of the key, `1/k`. -/
structure NodeBalls where
  q : BallOf .real
  x : BallOf .real
  r : BallOf .real
  K : BallOf .real
  K1 : BallOf .real
  K2 : BallOf .real
  Z0 : BallOf .real
  ki : BallOf .real

/-! ### The phase (lines 97-122) -/

/-- The jet of one scalar with the phase: `S a` the raw jets at one order in `x`. -/
noncomputable def phased (s0 s1 s2 z : BallOf .complex) (S : Fin 7 → BallOf .complex) : Fin 7 → BallOf .complex :=
  let three : BallOf .real := numBall M 3
  let P1 : BallOf .complex := S 1 ⊕ (s0 ⊗ S 0)
  ![S 0,
    P1,
    (S 2 ⊕ (BallOf.scale2 M kl (two M) s0 ⊗ S 1)) ⊕ ((s1 ⊕ (s0 ⊗ s0)) ⊗ S 0),
    ((S 3 ⊕ ((three ⊗ s0) ⊗ S 2)) ⊕ ((three ⊗ (s1 ⊕ (s0 ⊗ s0))) ⊗ S 1)) ⊕
      (((s2 ⊕ ((three ⊗ s0) ⊗ s1)) ⊕ ((s0 ⊗ s0) ⊗ s0)) ⊗ S 0),
    S 4 ⊕ (z ⊗ S 0),
    ((S 5 ⊕ (s0 ⊗ S 4)) ⊕ (z ⊗ P1)) ⊕ (BallOf.scale2 M kl (half M) s1 ⊗ S 0),
    S 6 ⊕ (z ⊗ S 0)]

/-- The coefficient of `κ` in the jets (lines 86, 98, 107): only the rows 4, 5, 6, only through `z'`. -/
noncomputable def phasedK (zk s0 : BallOf .complex) (S : Fin 7 → BallOf .complex) : Fin 3 → BallOf .complex :=
  ![zk ⊗ S 0, zk ⊗ (S 1 ⊕ (s0 ⊗ S 0)), zk ⊗ S 0]

/-! ### `dx_q` (lines 128-132) -/

/-- `q F[b] - 2b x F[b-1] - b(b-1) F[b-2]`. -/
noncomputable def dq (q x : BallOf .real) (F : ℕ → BallOf .complex) (b : ℕ) : BallOf .complex :=
  if b = 0 then q ⊗ F 0
  else if b = 1 then (q ⊗ F 1) ⊕ (neg ((numBall M 2 ⊗ x) ⊗ F 0))
  else ((q ⊗ F b) ⊕ (neg ((numBall M (2 * b) ⊗ x) ⊗ F (b - 1)))) ⊕
    (neg ((numBall M (b * (b - 1)) : BallOf .real) ⊗ F (b - 2)))

/-! ### `spherical` (lines 136-154) -/

/-- The numbers of the velocity that the slots read: `U[a][b]`, `V`, `W` and the three time derivatives. -/
structure Values where
  U00 : BallOf .complex
  U01 : BallOf .complex
  U02 : BallOf .complex
  U10 : BallOf .complex
  U11 : BallOf .complex
  V00 : BallOf .complex
  V01 : BallOf .complex
  V10 : BallOf .complex
  V11 : BallOf .complex
  V20 : BallOf .complex
  W00 : BallOf .complex
  W01 : BallOf .complex
  W02 : BallOf .complex
  W10 : BallOf .complex
  W20 : BallOf .complex
  t0 : BallOf .complex
  t1 : BallOf .complex
  t2 : BallOf .complex

/-- `azim(a, b)` of a key with `k ≠ 0`. -/
noncomputable def azim1 (q x ki : BallOf .real) (U V : ℕ → ℕ → BallOf .complex) (a b : ℕ) : BallOf .complex :=
  (iu ki) ⊗ ((U (a + 1) b ⊕ BallOf.scale2 M kl (two M) (U a b)) ⊕ (neg (dq M q x (V a) (b + 1))))

/-- `k ≠ 0`: the fields are `u_r`, `u_theta`; the third component comes from the divergence. -/
noncomputable def values1 (q x ki : BallOf .real) (F : Name → ℕ → ℕ → BallOf .complex) : Values :=
  let U := F .ur
  let V := F .utheta
  let W := azim1 M kl q x ki U V
  ⟨U 0 0, U 0 1, U 0 2, U 1 0, U 1 1, V 0 0, V 0 1, V 1 0, V 1 1, V 2 0, W 0 0, W 0 1, W 0 2, W 1 0, W 2 0,
    U 4 0, V 4 0, W 4 0⟩

/-- `k = 0`: the fields are `psi`, `omega`, `swirl`. -/
noncomputable def values0 (q x r : BallOf .real) (F : Name → ℕ → ℕ → BallOf .complex) : Values :=
  let U := fun a b => neg (dq M q x (F .psi a) (b + 1))
  let V := fun a b => neg (F .psi (a + 1) b ⊕ BallOf.scale2 M kl (two M) (F .psi a b))
  let o := F .omega
  let sw := F .swirl
  let W := fun (c : ℕ → BallOf .complex) a b => (r ⊗ c b) ⊕ sw a b
  ⟨U 0 0, U 0 1, U 0 2, U 1 0, U 1 1, V 0 0, V 0 1, V 1 0, V 1 1, V 2 0,
    W (o 0) 0 0, W (o 0) 0 1, W (o 0) 0 2,
    W (fun b => o 0 b ⊕ o 1 b) 1 0,
    W (fun b => (o 0 b ⊕ BallOf.scale2 M kl (two M) (o 1 b)) ⊕ o 2 b) 2 0,
    U 4 0,
    neg (F .psi 5 0 ⊕ BallOf.scale2 M kl (two M) (F .psi 4 0)),
    (r ⊗ o 6 0) ⊕ sw 4 0⟩

/-- The time derivatives of the coefficient of `κ` (`k ≠ 0`); `G a b`: the `κ`-jets of the rows 4, 5, 6 (here `a`). -/
noncomputable def timed1 (q x ki : BallOf .real) (G : Name → ℕ → ℕ → BallOf .complex) : Fin 3 → BallOf .complex :=
  ![G .ur 4 0, G .utheta 4 0, azim1 M kl q x ki (G .ur) (G .utheta) 4 0]

/-- The same for `k = 0`. -/
noncomputable def timed0 (q x r : BallOf .real) (G : Name → ℕ → ℕ → BallOf .complex) : Fin 3 → BallOf .complex :=
  ![neg (dq M q x (G .psi 4) 1),
    neg (G .psi 5 0 ⊕ BallOf.scale2 M kl (two M) (G .psi 4 0)),
    (r ⊗ G .omega 6 0) ⊕ G .swirl 4 0]

/-! ### The slots (lines 156-212) -/

/-- Slots 0 to 2: the velocity. -/
def velocity (v : Values) : Fin 3 → BallOf .complex := ![v.U00, v.V00, v.W00]

/-- Slots 3 to 5: `R·curl`. -/
noncomputable def curl (q x qinv : BallOf .real) (ik : BallOf .complex) (v : Values) : Fin 3 → BallOf .complex :=
  ![(neg (dq M q x (fun b => if b = 0 then v.W00 else v.W01) 1)) ⊕ (neg (ik ⊗ v.V00)),
    ((ik ⊗ (qinv ⊗ v.U00)) ⊕ (neg v.W10)) ⊕ (neg v.W00),
    (v.V10 ⊕ v.V00) ⊕ v.U01]

/-- The `g` of the second curl. -/
noncomputable def curl2 (q x qinv : BallOf .real) (ik : BallOf .complex) (v : Values) : Fin 3 → BallOf .complex :=
  let c := curl M q x qinv ik v
  let c0x : BallOf .complex :=
    (neg (dq M q x (fun b => if b = 0 then v.W00 else if b = 1 then v.W01 else v.W02) 2)) ⊕ (neg (ik ⊗ v.V01))
  let c1D : BallOf .complex := ((ik ⊗ (qinv ⊗ v.U10)) ⊕ (neg v.W20)) ⊕ (neg v.W10)
  let c2D : BallOf .complex := (v.V20 ⊕ v.V10) ⊕ v.U11
  let c2x : BallOf .complex := (v.V11 ⊕ v.V01) ⊕ v.U02
  ![(neg ((q ⊗ c2x) ⊕ (neg ((numBall M 2 ⊗ x) ⊗ c 2)))) ⊕ (neg (ik ⊗ c 1)),
    (ik ⊗ (qinv ⊗ c 0)) ⊕ (neg c2D),
    c1D ⊕ c0x]

/-- `r⁻¹ dP`; `P00, P10, P01` the jets of the pressure. -/
noncomputable def pressure (qinv : BallOf .real) (ik P00 P10 P01 : BallOf .complex) : Fin 3 → BallOf .complex :=
  ![P10, neg P01, ik ⊗ (qinv ⊗ P00)]

/-- Slots 12 to 14. -/
noncomputable def full (q x qinv rinv : BallOf .real) (ik : BallOf .complex) (v : Values)
    (P00 P10 P01 : BallOf .complex) (i : Fin 3) : BallOf .complex :=
  (![v.t0, v.t1, v.t2] i ⊕ ((rinv ⊗ rinv) ⊗ curl2 M q x qinv ik v i)) ⊕ (rinv ⊗ pressure M qinv ik P00 P10 P01 i)

end Common.Lengths
