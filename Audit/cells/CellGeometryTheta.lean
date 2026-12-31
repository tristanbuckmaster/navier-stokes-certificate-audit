import Audit.cells.CellGeometryThetaData

/-!
# `CellGeometry._construct_theta`: the definition

Page: `cell_geometry.md`, lines 204-268; program lines 288-560.

`Theta.fieldsModes` (`k ≠ 0`, :455-469) and `Theta.fieldsZero` (`k = 0`, both kinds of cells, :470-514) are the
matrices `v_a`, `s_ab` as expressions, `Theta.sideR'`, `Theta.sideZ'` (:524-552) the side moments. The exact matrices
`thetaV`, `thetaS`, `thetaOm`, `thetaFS`, `thetaP` and the rounded program `CellGeometry._construct_theta` are two
readings of the same expressions (`MExp`).
-/

open NSOrbit NSOrbit.KitFloat Common arith.backends arith.kernels.balls
open scoped Matrix

noncomputable section
namespace cells.cell_geometry

namespace Theta

section Steps

variable {Q : ℕ} (d : ThetaData Q) (q xq : ℕ) (axis : Bool) (k : ℤ)

/-- The number of columns, `n_vars`. -/
abbrev wd (Q q xq : ℕ) (axis : Bool) (k : ℤ) : ℕ := nVars Q q xq axis (decide (k = 0))

/-- An expression with `n_vars` columns. -/
abbrev E (Q q xq : ℕ) (axis : Bool) (k : ℤ) (m : ℕ) : Type := MExp (wd Q q xq axis k) m

/-- `var` for a list and for a table of places, :362-363. -/
def varL {n : ℕ} (key : ℕ → FreeKey) : E Q q xq axis k n := .sel fun i => freeCol Q q xq axis (decide (k = 0)) (key i)

def varT {n n' : ℕ} (key : ℕ → ℕ → FreeKey) : E Q q xq axis k (n * n') :=
  .sel fun r => freeCol Q q xq axis (decide (k = 0)) (key (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2)

/-- `x_var`, :365-366. -/
def xVar {n : ℕ} (key : ℕ → BdryKey) : E Q q xq axis k n := .sel fun i => xCol Q q xq axis (decide (k = 0)) (key i)

/-- `corner(i, j, a)`, :371-373. -/
def corn (i j : Fin 2) (a : Fin 4) : E Q q xq axis k 1 :=
  if axis = true ∧ i = 0 then .zero 1 else xVar q xq axis k fun _ => .corner j i a

/-- `moment[f][a]` on the side `r = r_i`, :375 and :384-389. -/
def momR (i : Fin 2) (a : Fin 3) : E Q q xq axis k (q + 1) :=
  let e : E Q q xq axis k (q + 1) := xVar q xq axis k fun l => .vel (faceR i) a l
  if k = 0 ∧ a = 0 ∧ ¬(axis = true ∧ i = 0) then
    .rows (Fin.cast (Nat.add_comm q 1))
      (.vcat (.act (Matrix.of fun _ _ => d.cHi 0 / d.rEnd i) (.sub (corn q xq axis k i 0 3) (corn q xq axis k i 1 3)))
        (.rows (fun l : Fin q => l.succ) e))
  else e

/-- `moment[f][a]` on the side `z = z_j`, :375 and :390-394. -/
def momZ (j : Fin 2) (a : Fin 3) : E Q q xq axis k (q + 2) :=
  let e : E Q q xq axis k (q + 2) := xVar q xq axis k fun l => .vel (faceZ j) a l
  if k = 0 ∧ a = 2 then
    .rows (Fin.cast (Nat.add_comm (q + 1) 1))
      (.vcat (.act d.lead (.vcat (.sub (corn q xq axis k 1 j 3) (corn q xq axis k 0 j 3))
          (.rows (fun _ : Fin 1 => (1 : Fin (q + 2))) e)))
        (.rows (fun l : Fin (q + 1) => l.succ) e))
  else e

/-- `z_face`, :399-401. -/
def zFace (j : Fin 2) (a : Fin 3) : E Q q xq axis k Q :=
  .add (.act (d.toP q axis) (momZ d q xq axis k j a)) (varL q xq axis k fun i => .trace (faceZ j) a i)

/-- `r_face`, :403-405. -/
def rFace (i : Fin 2) (a : Fin 3) (n : ℕ) : E Q q xq axis k n :=
  .add (.act (eye n (q + 1)) (momR d q xq axis k i a)) (varL q xq axis k fun l => .trace (faceR i) a l)

end Steps

section Shapes

variable {w : ℕ}

/-- `n` rows as the rows `(0, l)`, and as the rows `(j, 0)`. -/
def asR {n : ℕ} (e : MExp w n) : MExp w (1 * n) := .rows (Fin.cast (one_mul n)) e

def asZ {n : ℕ} (e : MExp w n) : MExp w (n * 1) := .rows (Fin.cast (mul_one n)) e

/-- `resize` for sizes that differ, lines 279-286. So it is in all calls of this function. -/
def resize {n1 n2 : ℕ} (m1 m2 : ℕ) (e : MExp w (n1 * n2)) : MExp w (m1 * m2) := .onZ (eye m2 n2) (.onR (eye m1 n1) e)

/-- `lowest_l`, :477-479: the rows `(j, 0)`. -/
def lowest {n nl : ℕ} (e : MExp w (n * (nl + 1))) : MExp w n := .rows (fun j => finProdFinEquiv (j, 0)) e

/-- `N_of`, :518-522. -/
def nOf (k : ℤ) {n : ℕ} (m : Fin 3 → MExp w n) : Fin 3 → MExp w n :=
  ![.add (.scale 0 k (m 0)) (.neg (m 1)), .add (.scale 0 k (m 1)) (m 0), .scale 0 k (m 2)]

/-- `times_r`, :410-411. -/
def timesR {Q : ℕ} (d : ThetaData Q) (e : MExp w ((Q + 1) * (Q + 1))) : MExp w (Q * Q) :=
  .onR d.Rlow (resize (Q + 1) Q e)

end Shapes

section Fields

variable {Q : ℕ} (d : ThetaData Q) (q xq : ℕ) (axis : Bool) (k : ℤ)

/-- `solve_r`, :419-427. -/
def solveR (rhs : E Q q xq axis k (Q * Q)) (key : ℕ → ℕ → FreeKey) : E Q q xq axis k ((Q + 1) * (Q + 1)) :=
  let extra : E Q q xq axis k ((Q + 1) * (Q + 1)) := varT q xq axis k key
  .add (.add (resize (Q + 1) (Q + 1) (.onR d.padInv rhs))
    (.onZ (ThetaData.restQ Q) (.onR d.fillQ extra))) (.onZ (ThetaData.cornerQ Q) extra)

/-- `strain_r`, :431-445. `va` is `v[a]`. `sigma` is read only for `a < 2` on an axis cell, `va` only otherwise. -/
def strainR (a : Fin 3) (va : E Q q xq axis k (Q * Q)) (sigma : E Q q xq axis k ((Q + 1) * (Q + 1))) :
    E Q q xq axis k ((Q + 1) * (Q + 1)) :=
  if axis then
    if a.val < 2 then
      .sub (.onR (colV (fun j => d.bHi j * d.r2) (Q + 1)) (asR (rFace d q xq axis k 1 a (Q + 1)))) (.onR d.IRD sigma)
    else solveR d q xq axis k
      (.sub (.onR (colV (fun j => d.bHi j * d.r2 ^ 2) Q) (asR (rFace d q xq axis k 1 a Q))) (.onR d.IIRD va)) (.sr a)
  else
    .add (resize (Q + 1) (Q + 1)
      (.sub (.sub (.onR (colV d.bHi (Q + 1)) (asR (rFace d q xq axis k 1 a Q)))
        (.onR (colV d.bLo (Q + 1)) (asR (rFace d q xq axis k 0 a Q)))) (.onR d.Dadj va)))
      (varT q xq axis k (.sr a))

/-- `strain_z`, :447-453. -/
def strainZ (a : Fin 3) (va : E Q q xq axis k (Q * Q)) : E Q q xq axis k ((Q + 1) * (Q + 1)) :=
  .add (resize (Q + 1) (Q + 1)
    (.sub (.sub (.onZ (colV d.cHi (Q + 1)) (asZ (zFace d q xq axis k 1 a)))
      (.onZ (colV d.cLo (Q + 1)) (asZ (zFace d q xq axis k 0 a)))) (.onZ d.DzAdj va)))
    (varT q xq axis k (.sz a))

/-- `v` and `s`. -/
structure Fields (Q w : ℕ) where
  v : Fin 3 → MExp w (Q * Q)
  s : Fin 3 → Fin 3 → MExp w ((Q + 1) * (Q + 1))

/-- `k ≠ 0`, :455-469. `1 / (i k) = i (-1 / k)`. -/
def fieldsModes : Fields Q (wd Q q xq axis k) :=
  let no : E Q q xq axis k ((Q + 1) * (Q + 1)) := .zero _
  let v0 : E Q q xq axis k (Q * Q) := varT q xq axis k (.vel 0)
  let v2 : E Q q xq axis k (Q * Q) := varT q xq axis k (.vel 2)
  let s00 := strainR d q xq axis k 0 v0 no
  let s22 := strainZ d q xq axis k 2 v2
  let s11 : E Q q xq axis k ((Q + 1) * (Q + 1)) := .sub (.neg s00) s22
  let v1 : E Q q xq axis k (Q * Q) := .scale 0 (-1 / (k : ℚ)) (.sub (timesR d s11) v0)
  { v := ![v0, v1, v2]
    s := ![![s00, solveR d q xq axis k (.sub (.scale 0 k v0) v1) (.sth 0), strainZ d q xq axis k 0 v0],
      ![strainR d q xq axis k 1 v1 no, s11, strainZ d q xq axis k 1 v1],
      ![strainR d q xq axis k 2 v2 no, solveR d q xq axis k (.scale 0 k v2) (.sth 2), s22]] }

/-- `flux`, :483 and :487-488. -/
def flux : E Q q xq axis k (mTheta q axis + 1) :=
  let first (i : Fin 2) : E Q q xq axis k 1 := .rows (fun _ : Fin 1 => (0 : Fin (q + 1))) (momR d q xq axis k i 0)
  if axis then .act (colV (fun j => d.bHi j * d.r2) (mTheta q axis + 1)) (first 1)
  else .sub (.act (colV d.bHi (mTheta q axis + 1)) (first 1)) (.act (colV d.bLo (mTheta q axis + 1)) (first 0))

/-- `dz_low`, :480. -/
def dzLow : E Q q xq axis k (mTheta q axis + 1) :=
  .act (d.cHi 0 • eye (mTheta q axis + 1) Q) (.sub (zFace d q xq axis k 1 2) (zFace d q xq axis k 0 2))

/-- `T1 = s[1][1]`, :475 and :494-498. -/
def t1 : E Q q xq axis k ((Q + 1) * (Q + 1)) :=
  let T0 : E Q q xq axis k ((Q + 1) * (Q + 1)) := varT q xq axis k (.strain 1)
  .add T0 (.act (ThetaData.into Q q axis) (.act (d.solveF q axis)
    (.add (.add (.act (d.F q axis) (lowest T0)) (flux d q xq axis k)) (dzLow d q xq axis k))))

/-- `top_face`, :503-504, from `s[2][2]`. -/
def topFace (s22 : E Q q xq axis k ((Q + 1) * (Q + 1))) : E Q q xq axis k Q :=
  .add (.add (zFace d q xq axis k 1 2) (.act ((1 / d.cHi 0) • ThetaData.high Q q axis (Q + 1)) (lowest s22)))
    (.act (ThetaData.high Q q axis Q) (zFace d q xq axis k 0 2))

/-- `k = 0`, :470-514. -/
def fieldsZero : Fields Q (wd Q q xq axis k) :=
  let s01 : E Q q xq axis k ((Q + 1) * (Q + 1)) := varT q xq axis k (.strain 0)
  let v1 : E Q q xq axis k (Q * Q) := .neg (timesR d s01)
  let s11 := t1 d q xq axis k
  let v0 := timesR d s11
  let s00 := strainR d q xq axis k 0 v0 s11
  let s22 : E Q q xq axis k ((Q + 1) * (Q + 1)) := .sub (.neg s00) s11
  let v2 : E Q q xq axis k (Q * Q) := .onZ d.DzInv
    (.sub (.sub (.onZ (colV d.cHi (Q + 1)) (asZ (topFace d q xq axis k s22)))
      (.onZ (colV d.cLo (Q + 1)) (asZ (zFace d q xq axis k 0 2)))) (resize Q (Q + 1) s22))
  { v := ![v0, v1, v2]
    s := ![![s00, s01, strainZ d q xq axis k 0 v0],
      ![strainR d q xq axis k 1 v1 (.neg s01), s11, strainZ d q xq axis k 1 v1],
      ![strainR d q xq axis k 2 v2 (.zero _), .zero _, s22]] }

/-- `v`, `s` in the three branches. -/
def fields : Fields Q (wd Q q xq axis k) :=
  if k = 0 then fieldsZero d q xq axis k else fieldsModes d q xq axis k

/-- `omega = curl_of(ev, s)`, :559. The program and `CellGeometry._construct_theta` below use `curl_of` on balls. -/
def omega (c : Fin 3) : E Q q xq axis k ((Q + 1) * (Q + 1)) :=
  .sub ((fields d q xq axis k).s (c + 2) (c + 1)) ((fields d q xq axis k).s (c + 1) (c + 2))

/-! ### The sides, lines 524-552 -/

/-- `face_strain` on `r = r_i`, :526-538. -/
def sideR' (i : Fin 2) : Fin 3 → Fin 3 → E Q q xq axis k (q + 1) :=
  if axis = true ∧ i = 0 then fun _ _ => .zero _
  else
    let m1 (a : Fin 3) : E Q q xq axis k (q + 1) :=
      .act ((1 / d.rEnd i) • (1 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)) (nOf k (momR d q xq axis k i) a)
    let m2 (a : Fin 3) : E Q q xq axis k (q + 1) :=
      .sub (.sub (.act (colV d.cHi (q + 1)) (corn q xq axis k i 1 a.castSucc))
        (.act (colV d.cLo (q + 1)) (corn q xq axis k i 0 a.castSucc))) (.act (d.DzSide q) (momR d q xq axis k i a))
    ![![.sub (.neg (m1 1)) (m2 2), m1 0, m2 0],
      ![xVar q xq axis k fun l => .grad (faceR i) 0 l, m1 1, m2 1],
      ![xVar q xq axis k fun l => .grad (faceR i) 1 l, m1 2, m2 2]]

/-- `radial_moment`, :540-544. -/
def radial (j : Fin 2) (a : Fin 3) : E Q q xq axis k (q + 1) :=
  .sub (.sub (.act (colV (fun i => d.wHi i * d.r2) (q + 1)) (corn q xq axis k 1 j a.castSucc))
    (.act (colV (fun i => d.wLo i * d.r1) (q + 1)) (corn q xq axis k 0 j a.castSucc)))
    (.act (d.IRDW q) (momZ d q xq axis k j a))

/-- `face_strain` on `z = z_j`, :546-552. -/
def sideZ' (j : Fin 2) : Fin 3 → Fin 3 → E Q q xq axis k (q + 1) :=
  let n1 (a : Fin 3) : E Q q xq axis k (q + 1) :=
    .rows (fun l : Fin (q + 1) => l.castSucc) (nOf k (momZ d q xq axis k j) a)
  let rm := radial d q xq axis k j
  ![![rm 0, n1 0, xVar q xq axis k fun i => .grad (faceZ j) 0 i],
    ![rm 1, n1 1, xVar q xq axis k fun i => .grad (faceZ j) 1 i],
    ![rm 2, n1 2, .sub (.neg (rm 0)) (n1 1)]]

/-- `face_strain`, sides L, R, B, T. -/
def faceStrain (f : Fin 4) : Fin 3 → Fin 3 → E Q q xq axis k (q + 1) :=
  ![sideR' d q xq axis k 0, sideR' d q xq axis k 1, sideZ' d q xq axis k 0, sideZ' d q xq axis k 1] f

/-- `pres_cols`, :555. -/
def presCols (Q : ℕ) (f : Fin 4) : E Q q xq axis k q := xVar q xq axis k fun i => .pres f i

end Fields

end Theta

/-! ### The exact matrices -/

section Exact

variable {Q : ℕ} (d : ThetaData Q) (q xq : ℕ) (axis : Bool) (k : ℤ)

def thetaV (a : Fin 3) : Matrix (Fin (Q * Q)) (Fin (Theta.wd Q q xq axis k)) ℂ :=
  ((Theta.fields d q xq axis k).v a).exact

def thetaS (a b : Fin 3) : Matrix (Fin ((Q + 1) * (Q + 1))) (Fin (Theta.wd Q q xq axis k)) ℂ :=
  ((Theta.fields d q xq axis k).s a b).exact

def thetaOm (a : Fin 3) : Matrix (Fin ((Q + 1) * (Q + 1))) (Fin (Theta.wd Q q xq axis k)) ℂ :=
  thetaS d q xq axis k (a + 2) (a + 1) - thetaS d q xq axis k (a + 1) (a + 2)

def thetaFS (f : Fin 4) (a b : Fin 3) : Matrix (Fin (q + 1)) (Fin (Theta.wd Q q xq axis k)) ℂ :=
  (Theta.faceStrain d q xq axis k f a b).exact

def thetaP (Q q xq : ℕ) (axis : Bool) (k : ℤ) (f : Fin 4) : Matrix (Fin q) (Fin (Theta.wd Q q xq axis k)) ℂ :=
  (Theta.presCols q xq axis k Q f).exact

end Exact

/-! ### The program -/

/-- The fields that the function sets, and the mark of the fault word. -/
structure ThetaOut (Q q w : ℕ) where
  strain : Fin 3 → Fin 3 → BallMat .complex ((Q + 1) * (Q + 1)) w
  vel : Fin 3 → BallMat .complex (Q * Q) w
  omega : Fin 3 → BallMat .complex ((Q + 1) * (Q + 1)) w
  S : BallMat .complex (3 * 3 * ((Q + 1) * (Q + 1))) w
  V : BallMat .complex (3 * (Q * Q)) w
  Omega : BallMat .complex (3 * ((Q + 1) * (Q + 1))) w
  face_strain : Fin 4 → Fin 3 → Fin 3 → BallMat .complex (q + 1) w
  pres_cols : Fin 4 → BallMat .complex q w
  fault : Bool

open Classical in
/-- **`_construct_theta`**, lines 288-560: the rounded steps, for all sizes and any tables `d`. The numbers `n_y`,
`n_xi`, `n_vars` are `nY`, `nXi`, `nVars`; the columns stand in the order `y, ξ, x`. -/
def CellGeometry._construct_theta (M : ArithModel) (ar : arith.MatrixCallsLong.Backend) (dispatch : Bool) (smw : ℕ)
    {Q : ℕ} (d : ThetaData Q) (q xq : ℕ) (axis : Bool) (k : ℤ) : Prog (ThetaOut Q q (Theta.wd Q q xq axis k)) := do
  let v ← Prog.each fun a => ((Theta.fields d q xq axis k).v a).run M ar dispatch smw
  let s ← Prog.each fun a => Prog.each fun b => ((Theta.fields d q xq axis k).s a b).run M ar dispatch smw
  let fs ← Prog.each fun f => Prog.each fun a => Prog.each fun b =>
    (Theta.faceStrain d q xq axis k f a b).run M ar dispatch smw
  let pr ← Prog.each fun f => (Theta.presCols q xq axis k Q f).run M ar dispatch smw
  let om := curl_of M fun a b => (s a b).1
  pure
    { strain := fun a b => (s a b).1
      vel := fun a => (v a).1
      omega := om
      S := stackRows fun ab : Fin (3 * 3) => (s (finProdFinEquiv.symm ab).1 (finProdFinEquiv.symm ab).2).1
      V := stackRows fun a => (v a).1
      Omega := stackRows om
      face_strain := fun f a b => (fs f a b).1
      pres_cols := fun f => (pr f).1
      fault := decide (∃ a, (v a).2 = true) || decide (∃ a b, (s a b).2 = true) ||
        decide (∃ f a b, (fs f a b).2 = true) || decide (∃ f, (pr f).2 = true) }

end cells.cell_geometry
end
