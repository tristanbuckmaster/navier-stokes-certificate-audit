import Audit.cells.CellGeometryThetaExpr

/-!
# `CellGeometry._construct_theta`: tables, free numbers, numbers on the boundary

Page: `cell_geometry.md`, lines 204-268; program lines 288-560. Line numbers without a file belong to
`cells/cell_geometry.py`.
-/

open NSOrbit NSOrbit.KitFloat Common arith.backends arith.kernels.balls
open Polynomial (C derivative)
open MeasureTheory
open scoped Matrix Polynomial

noncomputable section
namespace cells.cell_geometry

/-! ### The tables -/

/-- What the function reads of its three `IntervalBasis` objects (:302, :303, :377), `N = Q + 4`: `R`, `D`, `Cm`,
`bLo`, `bHi` are `R`, `D`, `C`, `val_lo`, `val_hi` of `RB`; `Dz`, `cLo`, `cHi` belong to `ZB`; `RW`, `DW`, `wLo`,
`wHi` to `RW`. -/
structure ThetaData (Q : ℕ) where
  r1 : ℝ
  r2 : ℝ
  R : Matrix (Fin (Q + 4)) (Fin (Q + 4)) ℝ
  D : Matrix (Fin (Q + 4)) (Fin (Q + 4)) ℝ
  Cm : Matrix (Fin (Q + 4)) (Fin (Q + 4)) ℝ
  bLo : ℕ → ℝ
  bHi : ℕ → ℝ
  Dz : Matrix (Fin (Q + 4)) (Fin (Q + 4)) ℝ
  cLo : ℕ → ℝ
  cHi : ℕ → ℝ
  RW : Matrix (Fin (Q + 4)) (Fin (Q + 4)) ℝ
  DW : Matrix (Fin (Q + 4)) (Fin (Q + 4)) ℝ
  wLo : ℕ → ℝ
  wHi : ℕ → ℝ

/-- The tables of the bases of a cell. (`R` is formed as `(a + b)/2 + (h/2) X` in the program: `Bases.R_eq`.) -/
def thetaData {r1 r2 z1 z2 : ℝ} {axis : Bool} (B : Bases r1 r2 z1 z2 axis) (Q : ℕ) : ThetaData Q where
  r1 := r1
  r2 := r2
  R := mT r1 r2 (lw axis) B.b (LinearMap.mulLeft ℝ Polynomial.X) (Q + 4)
  D := mT r1 r2 (lw axis) B.b derivative (Q + 4)
  Cm := Matrix.of fun i j => ip r1 r2 1 (B.W i) (B.b j)
  bLo := fun j => (B.b j).eval r1
  bHi := fun j => (B.b j).eval r2
  Dz := mT z1 z2 1 B.c derivative (Q + 4)
  cLo := fun l => (B.c l).eval z1
  cHi := fun l => (B.c l).eval z2
  RW := mT r1 r2 1 B.W (LinearMap.mulLeft ℝ Polynomial.X) (Q + 4)
  DW := mT r1 r2 1 B.W derivative (Q + 4)
  wLo := fun j => (B.W j).eval r1
  wHi := fun j => (B.W j).eval r2

/-- `column(v[:n])`. -/
def colV (v : ℕ → ℝ) (n : ℕ) : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun i _ => v i

namespace ThetaData

variable {Q : ℕ} (d : ThetaData Q) (q : ℕ) (axis : Bool)

/-- `to_p`, :396-397. The number `q_z` of :323 is `mTheta q axis + 1`. -/
def toP : Matrix (Fin Q) (Fin (q + 2)) ℝ :=
  if axis then eye Q (q + 1) * (corner (d.RW * d.Cm) (q + 2) (q + 1))ᵀ else eye Q (q + 2)

/-- `R_low`, :407. -/
def Rlow : Matrix (Fin Q) (Fin (Q + 1)) ℝ := corner d.R Q (Q + 1)

/-- `Dz_adj`, :408. -/
def DzAdj : Matrix (Fin (Q + 1)) (Fin Q) ℝ := (corner d.Dz Q (Q + 1))ᵀ

/-- The matrix that :413 inverts. -/
def Rsq : Matrix (Fin Q) (Fin Q) ℝ := corner d.R Q Q

/-- `pad_r * R_inv`, :413, :414, :425. -/
def padInv : Matrix (Fin (Q + 1)) (Fin Q) ℝ := eye (Q + 1) Q * d.Rsq⁻¹

/-- `last_col`, :415. -/
def lastCol : Matrix (Fin Q) (Fin 1) ℝ := d.Rsq⁻¹ * Matrix.of fun (i : Fin Q) (_ : Fin 1) => ent d.R i Q

/-- `fill_Q`, :416-417. -/
def fillQ : Matrix (Fin (Q + 1)) (Fin (Q + 1)) ℝ := Matrix.of fun i j =>
  if j.val = Q then (if h : i.val < Q then -d.lastCol ⟨i, h⟩ 0 else 1) else 0

/-- `corner_Q` and `rest`, :422-423. -/
def cornerQ (Q : ℕ) : Matrix (Fin (Q + 1)) (Fin (Q + 1)) ℝ :=
  Matrix.of fun i j => if i.val = Q ∧ j.val = Q then 1 else 0

def restQ (Q : ℕ) : Matrix (Fin (Q + 1)) (Fin (Q + 1)) ℝ := 1 - cornerQ Q

/-- `tr(block(I + R D, Qn, Qn))`, :435. -/
def IRD : Matrix (Fin (Q + 1)) (Fin (Q + 1)) ℝ := (corner (1 + d.R * d.D) (Q + 1) (Q + 1))ᵀ

/-- `tr(block(2 I + R D, Q, Q))`, :439. -/
def IIRD : Matrix (Fin Q) (Fin Q) ℝ := (corner ((2 : ℝ) • 1 + d.R * d.D) Q Q)ᵀ

/-- `tr(block(D, Q, Qn))`, :444. -/
def Dadj : Matrix (Fin (Q + 1)) (Fin Q) ℝ := (corner d.D Q (Q + 1))ᵀ

/-- `r_in_Rw`, :379: `r = rho_0 W_0 + rho_1 W_1`. -/
def rhoW (i : ℕ) : ℝ := ent d.RW i 0 * (1 / d.wHi 0)

/-- `lead`, :390. -/
def lead : Matrix (Fin 1) (Fin (1 + 1)) ℝ := Matrix.of fun _ => ![1 / d.rhoW 0, -d.rhoW 1 / d.rhoW 0]

/-- The entries of `F`, :482 and :486. -/
def FN (j m : ℕ) : ℝ :=
  if axis then -ent (d.R * d.D) m j
  else (if j = m then 1 else 0) - ∑ i : Fin Q, ent d.D i j * ent d.R i m

def F : Matrix (Fin (mTheta q axis + 1)) (Fin (Q + 1)) ℝ := Matrix.of fun j m => d.FN axis j m

/-- The first of the unknown columns, :484 and :489: `1` on an axis cell, else `0`. -/
def firstCol : ℕ := if axis then 1 else 0

/-- The matrix that :491-492 inverts. -/
def Fsq : Matrix (Fin (mTheta q axis)) (Fin (mTheta q axis)) ℝ :=
  Matrix.of fun i m => d.FN axis (i + 1) (m + firstCol axis)

/-- `-F_inv * pick`, :493-494. -/
def solveF : Matrix (Fin (mTheta q axis)) (Fin (mTheta q axis + 1)) ℝ :=
  -(d.Fsq q axis)⁻¹ * Matrix.of fun (i : Fin (mTheta q axis)) (c : Fin (mTheta q axis + 1)) =>
    if c.val = i.val + 1 then (1 : ℝ) else 0

/-- `into_l0`, :495-497. -/
def into (Q q : ℕ) (axis : Bool) : Matrix (Fin ((Q + 1) * (Q + 1))) (Fin (mTheta q axis)) ℝ :=
  Matrix.of fun r i => if r.val = (i.val + firstCol axis) * (Q + 1) then 1 else 0

/-- `high`, :502, with `n = Qn`, and its corner `block(high, Q, Q)`, `n = Q`. -/
def high (Q q : ℕ) (axis : Bool) (n : ℕ) : Matrix (Fin Q) (Fin n) ℝ :=
  Matrix.of fun i j => if i.val = j.val ∧ mTheta q axis + 1 ≤ i.val then 1 else 0

/-- The matrix that :506 inverts: `block(Dz_adj, Q, Q, 1, 0)`. -/
def DzSq : Matrix (Fin Q) (Fin Q) ℝ := Matrix.of fun i l => ent d.Dz l (i + 1)

/-- `Dz_inv * block(I, Q, Qn, 1, 0)`, :507. -/
def DzInv : Matrix (Fin Q) (Fin (Q + 1)) ℝ :=
  d.DzSq⁻¹ * Matrix.of fun (i : Fin Q) (m : Fin (Q + 1)) => if m.val = i.val + 1 then (1 : ℝ) else 0

/-- `tr(block(ZB.D, qn, qn))`, :533. -/
def DzSide : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ := (corner d.Dz (q + 1) (q + 1))ᵀ

/-- `tr(block(RW.I + RW.R * RW.D, q + 2, qn))`, :544. -/
def IRDW : Matrix (Fin (q + 1)) (Fin (q + 2)) ℝ := (corner (1 + d.RW * d.DW) (q + 2) (q + 1))ᵀ

/-- `r_side`: `r_1` for `i = 0`, `r_2` for `i = 1`. -/
def rEnd (i : Fin 2) : ℝ := if i = 0 then d.r1 else d.r2

/-- What the proof needs of the tables: the three inverses exist, `c_0` is a constant that is not 0. -/
structure Good : Prop where
  detR : IsUnit d.Rsq.det
  detF : IsUnit (d.Fsq q axis).det
  detDz : IsUnit d.DzSq.det
  c0 : d.cLo 0 = d.cHi 0
  c0_ne : d.cHi 0 ≠ 0
  dc0 : ∀ l, ent d.Dz l 0 = 0
  on_axis : axis = true → d.r1 = 0

end ThetaData

/-! ### The free numbers `y`, `ξ`, lines 309-363 -/

/-- The free numbers, by the key of the dictionary `coeff` and the place in its table. The table has the rows `j` and
the columns `l`; a trace has one index. Sides: 0, 1, 2, 3 are L, R, B, T. `strain a` is `('strain', a, 1)`. -/
inductive FreeKey
  | vel (a : Fin 3) (j l : ℕ)
  | strain (a : Fin 3) (j l : ℕ)
  | trace (f : Fin 4) (a : Fin 3) (i : ℕ)
  | sr (a : Fin 3) (j l : ℕ)
  | sz (a : Fin 3) (j l : ℕ)
  | sth (a : Fin 3) (j l : ℕ)
  deriving DecidableEq

/-- `kind = 1`: the number is one of the `ξ`. -/
def FreeKey.isXi (q xq : ℕ) : FreeKey → Bool
  | .vel _ j l => decide (j < q + 1 + xq ∧ l < q + 1 + xq)
  | .strain a j l => decide (j < q + 1 + xq ∧ l < (if a = 1 then q + 2 + xq else q + 1 + xq))
  | .trace _ _ i => decide (i < q + 1 + xq)
  | _ => false

/-- The places of one call of `free` that are not `fixed`, in the order of its two loops (:313-321). -/
def freeTable (nj nl : ℕ) (fixed : ℕ → ℕ → Bool) (key : ℕ → ℕ → FreeKey) : List FreeKey :=
  (List.range nj).flatMap fun j => ((List.range nl).filter fun l => !fixed j l).map fun l => key j l

/-- All free numbers, in the order of lines 326-348. `k0` is `k == 0`. -/
def freeKeys (Q q : ℕ) (axis k0 : Bool) : List FreeKey :=
  (if k0 then
    freeTable (Q + 1) (Q + 1) (fun j l => l == 0 && (if axis then decide (1 ≤ j ∧ j ≤ q) else decide (j ≤ q)))
        (.strain 1) ++
      freeTable (Q + 1) (Q + 1) (fun _ _ => false) (.strain 0)
  else freeTable Q Q (fun _ _ => false) (.vel 0) ++ freeTable Q Q (fun _ _ => false) (.vel 2)) ++
  (List.finRange 3).flatMap fun a =>
    let whole : Bool := axis && decide (a.val < 2)
    ((if axis then [1] else [0, 1] : List (Fin 4)).flatMap fun f =>
        freeTable 1 (if whole then Q + 1 else Q) (fun _ l => decide (l ≤ q)) fun _ l => .trace f a l) ++
      (([2, 3] : List (Fin 4)).flatMap fun f =>
        freeTable Q 1 (fun j _ => decide (j < mTheta q axis + 1) || (k0 && a == 2 && f == 3)) fun j _ => .trace f a j) ++
      (if whole then [] else
        freeTable (Q + 1) (Q + 1) (fun j l => decide (l < Q) && !(axis && j == Q)) (.sr a)) ++
      (if k0 && a == 2 then [] else freeTable (Q + 1) (Q + 1) (fun j _ => decide (j < Q)) (.sz a)) ++
      (if !k0 && !(a == 1) then freeTable (Q + 1) (Q + 1) (fun j l => decide (j < Q) && decide (l < Q)) (.sth a)
        else [])

section Columns

variable (Q q xq : ℕ) (axis k0 : Bool)

def yKeys : List FreeKey := (freeKeys Q q axis k0).filter fun e => !e.isXi q xq

def xiKeys : List FreeKey := (freeKeys Q q axis k0).filter fun e => e.isXi q xq

/-- `n_y`, `n_xi` (:350) and `n_vars` (:352), with `n_x = 24 q + 42`. -/
def nY : ℕ := (yKeys Q q xq axis k0).length

def nXi : ℕ := (xiKeys Q q xq axis k0).length

abbrev nVars : ℕ := nY Q q xq axis k0 + nXi Q q xq axis k0 + (24 * q + 42)

/-- A column, if the number is one. -/
def colOf (w c : ℕ) : Option (Fin w) := if h : c < w then some ⟨c, h⟩ else none

/-- The column of a free number (`counts` numbers each of the two kinds in the order of the list); none for a place
that is `fixed`. -/
def freeCol (e : FreeKey) : Option (Fin (nVars Q q xq axis k0)) :=
  if e ∈ freeKeys Q q axis k0 then
    colOf _ (if e.isXi q xq then nY Q q xq axis k0 + (xiKeys Q q xq axis k0).idxOf e
      else (yKeys Q q xq axis k0).idxOf e)
  else none

end Columns

/-! ### The numbers `x` on the boundary: `skeleton_layout`, lines 129-140 -/

/-- `vel f a i`, `grad f c i`, `pres f i` on the side `f`; `corner j i c`: `z`-end `j`, `r`-end `i`, `c = 3` is `ψ`. -/
inductive BdryKey
  | vel (f : Fin 4) (a : Fin 3) (i : ℕ)
  | grad (f : Fin 4) (c : Fin 2) (i : ℕ)
  | pres (f : Fin 4) (i : ℕ)
  | corner (j i : Fin 2) (c : Fin 4)

/-- The first number of a side, and its number `n_vel`. -/
def faceStart (q : ℕ) : Fin 4 → ℕ := ![0, 6 * q + 5, 12 * q + 10, 18 * q + 18]

def nVel (q : ℕ) (f : Fin 4) : ℕ := if f.val < 2 then q + 1 else q + 2

def posX (q : ℕ) : BdryKey → ℕ
  | .vel f a i => faceStart q f + a.val * nVel q f + i
  | .grad f c i => faceStart q f + 3 * nVel q f + c.val * (q + 1) + i
  | .pres f i => faceStart q f + 3 * nVel q f + (2 * q + 2) + i
  | .corner j i c => 24 * q + 26 + (8 * j.val + 4 * i.val + c.val)

/-- The number at the place `e` of `x`. -/
def xAt (q : ℕ) (x : Fin (24 * q + 42) → ℂ) (e : BdryKey) : ℂ := (colOf (24 * q + 42) (posX q e)).elim 0 x

/-- The column of a number of `x`. -/
def xCol (Q q xq : ℕ) (axis k0 : Bool) (e : BdryKey) : Option (Fin (nVars Q q xq axis k0)) :=
  colOf _ (nY Q q xq axis k0 + nXi Q q xq axis k0 + posX q e)

/-- The sides `r = r_1, r_2` are `0, 1`; the sides `z = z_1, z_2` are `2, 3`. -/
def faceR (i : Fin 2) : Fin 4 := ![0, 1] i

def faceZ (j : Fin 2) : Fin 4 := ![2, 3] j

end cells.cell_geometry
end
