import NSOrbit.Statements.Rnd4aDefsA

open scoped BigOperators Classical
open NSOrbit.Rnd4a

namespace NSOrbit
namespace Rnd4c
noncomputable section

def toFloat (M : ArithModel) (r : ℝ) : Float64Val := roundRNVal M.rn M.rn_mem r
def fEq (a b : Float64Val) : Prop := a = b ∧ a ≠ .nan
def truthy : Float64Val → Prop | .finite x _ => x ≠ 0 | _ => True
def clampMin (x c : Float64Val) : Float64Val := if x = .nan then .nan else if ltF x c then c else x
def clampMax (x c : Float64Val) : Float64Val := if x = .nan then .nan else if ltF c x then c else x
def libValue (M : ArithModel) (f : ℝ → ℝ) : Float64Val → Float64Val
  | .finite x _ => toFloat M (f x) | _ => .nan
def libValue2 (M : ArithModel) (f : ℝ → ℝ → ℝ) : Float64Val → Float64Val → Float64Val
  | .finite x _, .finite y _ => toFloat M (f x y) | _, _ => .nan
abbrev CF : Type := Float64Val × Float64Val
def CF.val (z : CF) : ℂ := ⟨z.1.val, z.2.val⟩
def CF.IsFin (z : CF) : Prop := z.1.IsFin ∧ z.2.IsFin
def libCValue (M : ArithModel) (f : ℂ → ℂ) (z : CF) : CF :=
  match z.1, z.2 with
  | .finite x _, .finite y _ => (toFloat M (f ⟨x, y⟩).re, toFloat M (f ⟨x, y⟩).im)
  | _, _ => (.nan, .nan)
def libCValue2 (M : ArithModel) (f : ℂ → ℂ → ℂ) (z w : CF) : CF :=
  match z.1, z.2, w.1, w.2 with
  | .finite x _, .finite y _, .finite a _, .finite b _ =>
    (toFloat M (f ⟨x, y⟩ ⟨a, b⟩).re, toFloat M (f ⟨x, y⟩ ⟨a, b⟩).im)
  | _, _, _, _ => (.nan, .nan)

def cabs (M : ArithModel) (L : ArithLibsV5) (site : ℕ) (z : CF) : Float64Val :=
  match z.1, z.2 with
  | .finite x _, .finite y _ => toFloat M (L.hypot site x y)
  | .nan, _ | _, .nan => .nan
  | _, _ => .posInf

def piDouble : ℝ := 884279719003555 / 2 ^ 48

def raisedModuliC (M : ArithModel) (L : ArithLibsV5) (site : ℕ) (v : CF) (floor : Float64Val) : Float64Val :=
  if truthy v.1 ∨ truthy v.2 then clampMin (cabs M L site v) floor else float64Zero
def raisedModuliR (v floor : Float64Val) : Float64Val :=
  if truthy v then clampMin v.abs floor else float64Zero

structure Disc where
  c : CF
  r : Float64Val
def Disc.InDisc (d : Disc) (z : ℂ) : Prop :=
  d.c.IsFin ∧ d.r.IsFin ∧ ‖z - d.c.val‖ ≤ d.r.val
def Disc.InDiscOrInf (d : Disc) (z : ℂ) : Prop := d.r = .posInf ∨ d.InDisc z

def Disc.mk' (M : ArithModel) (L : ArithLibsV5) (site : ℕ) (c : CF) (rho : Float64Val) : Disc :=
  let size := cabs M L site c
  let inf := toFloat M (4 / 10 ^ 15)
  ⟨c, M.add_rn (M.mul_rn (M.add_rn rho (M.mul_rn inf size)) (M.add_rn float64One inf))
    (toFloat M (1 / 10 ^ 140))⟩
def Disc.add (M : ArithModel) (L : ArithLibsV5) (site : ℕ) (a b : Disc) : Disc :=
  Disc.mk' M L site (M.add_rn a.c.1 b.c.1, M.add_rn a.c.2 b.c.2) (M.add_rn a.r b.r)
def Disc.addReal (M : ArithModel) (L : ArithLibsV5) (site : ℕ) (a : Disc) (o : Float64Val) : Disc :=
  Disc.mk' M L site (M.add_rn a.c.1 o, a.c.2) a.r
def Disc.sub (M : ArithModel) (L : ArithLibsV5) (site : ℕ) (a b : Disc) : Disc :=
  Disc.mk' M L site (M.sub_rn a.c.1 b.c.1, M.sub_rn a.c.2 b.c.2) (M.add_rn a.r b.r)
def Disc.subReal (M : ArithModel) (L : ArithLibsV5) (site : ℕ) (a : Disc) (o : Float64Val) : Disc :=
  Disc.mk' M L site (M.sub_rn a.c.1 o, a.c.2) a.r

def Disc.mul (M : ArithModel) (L : ArithLibsV5) (sCmul sA sB sMk : ℕ) (a b : Disc) : Disc :=
  let sa := cabs M L sA a.c
  let sb := cabs M L sB b.c
  let raw := M.mul_rn (M.add_rn (M.add_rn (M.mul_rn sa b.r) (M.mul_rn sb a.r)) (M.mul_rn a.r b.r))
    (M.add_rn float64One (toFloat M (1 / 10 ^ 14)))
  Disc.mk' M L sMk (libCValue2 M (L.cmul sCmul) a.c b.c) raw

def Disc.mulReal (M : ArithModel) (L : ArithLibsV5) (sMk : ℕ) (a : Disc) (o : Float64Val) : Disc :=
  let raw := M.mul_rn (M.mul_rn a.r o.abs) (M.add_rn float64One (toFloat M (1 / 10 ^ 14)))
  Disc.mk' M L sMk (M.mul_rn a.c.1 o, M.mul_rn a.c.2 o) raw

def Disc.inv (M : ArithModel) (L : ArithLibsV5) (sSz sDiv sMk : ℕ) (a : Disc) : Disc :=
  let size := M.mul_rn (cabs M L sSz a.c) (M.sub_rn float64One (toFloat M (2 / 10 ^ 15)))
  let apart := ltF (M.mul_rn a.r (M.add_rn float64One (toFloat M (1 / 10 ^ 9)))) size
  let rad := if apart then
    M.mul_rn (M.div_rn a.r (M.mul_rn size (M.sub_rn size a.r)))
      (M.add_rn float64One (toFloat M (1 / 10 ^ 13)))
    else .posInf
  Disc.mk' M L sMk (libCValue M (fun z => L.cdiv sDiv 1 z) a.c) rad

def Disc.sqrt (M : ArithModel) (L : ArithLibsV5) (sSz sRt sRa sMk : ℕ) (a : Disc) : Disc :=
  let size := cabs M L sSz a.c
  let right := ltF (M.mul_rn a.r (M.add_rn float64One (toFloat M (1 / 10 ^ 9)))) a.c.1
  let root := libCValue M (L.csqrt sRt) a.c
  let ra := cabs M L sRa root
  let ratio := clampMax (M.div_rn a.r size) float64One
  let spread := M.add_rn
    (M.mul_rn (M.mul_rn ra (M.sub_rn float64One (M.sqrt_rn (M.sub_rn float64One ratio))))
      (M.add_rn float64One (toFloat M (1 / 10 ^ 9))))
    (M.mul_rn (toFloat M (1 / 10 ^ 14)) ra)
  Disc.mk' M L sMk root (if right then spread else .posInf)

def Disc.upper (M : ArithModel) (L : ArithLibsV5) (site : ℕ) (a : Disc) : Float64Val :=
  M.mul_rn (M.add_rn (cabs M L site a.c) a.r) (M.add_rn float64One (toFloat M (1 / 10 ^ 14)))

def Disc.ellipse (M : ArithModel) (L : ArithLibsV5) (sM sP : ℕ) (a : Disc) : Float64Val :=
  let m1 := cabs M L sM (M.sub_rn a.c.1 float64One, a.c.2)
  let p1 := cabs M L sP (M.add_rn a.c.1 float64One, a.c.2)
  let hs := M.mul_rn (M.add_rn (L.divCardScalar (M.add_rn m1 p1) float64Two) a.r)
    (M.add_rn float64One (toFloat M (1 / 10 ^ 14)))
  M.add_rn hs (M.sqrt_rn (clampMin (M.sub_rn (M.mul_rn hs hs) float64One) float64Zero))

def exactEllipseParam (z : ℂ) : ℝ :=
  let s := (‖z - 1‖ + ‖z + 1‖) / 2
  s + Real.sqrt (s ^ 2 - 1)

def ellipsesRat : Fin 6 → ℝ := ![8 / 5, 11 / 5, 16 / 5, 5, 8, 14]
def ellipsesHeld (M : ArithModel) (e : Fin 6) : Float64Val := toFloat M (ellipsesRat e)

def ellipseBoundary (M : ArithModel) (L : ArithLibsV5) (sCos sSin : ℕ) (rho : Float64Val) (n : ℕ)
    (k : Fin n) : Disc :=
  let th := M.div_rn (M.mul_rn (M.add_rn (toFloat M (k.val : ℝ)) (toFloat M (1 / 2)))
    (toFloat M piDouble)) (toFloat M (n : ℝ))
  let a := M.div_rn (M.add_rn rho (M.div_rn float64One rho)) float64Two
  let b := M.div_rn (M.sub_rn rho (M.div_rn float64One rho)) float64Two
  let rad := M.mul_rn (M.div_rn (M.div_rn (M.mul_rn a (toFloat M piDouble)) (toFloat M (n : ℝ)))
    float64Two) (M.add_rn float64One (toFloat M (1 / 10 ^ 12)))
  ⟨(M.mul_rn a (libValue M (L.cos sCos) th), M.mul_rn b (libValue M (L.sin sSin) th)), rad⟩

def ellipseFillCell (M : ArithModel) (L : ArithLibsV5) (sHyp : ℕ) (rho : Float64Val)
    (nx ny : ℕ) (ix : Fin nx) (iy : Fin ny) : Disc × Bool :=
  let a := M.div_rn (M.add_rn rho (M.div_rn float64One rho)) float64Two
  let b := M.div_rn (M.sub_rn rho (M.div_rn float64One rho)) float64Two
  let hx := M.div_rn a (toFloat M (nx : ℝ))
  let hy := M.div_rn (M.div_rn b (toFloat M (ny : ℝ))) float64Two
  let gx := M.sub_rn (M.div_rn (M.mul_rn (M.mul_rn (M.add_rn (toFloat M (ix.val : ℝ))
    (toFloat M (1 / 2))) float64Two) a) (toFloat M (nx : ℝ))) a
  let gy := M.div_rn (M.mul_rn (M.add_rn (toFloat M (iy.val : ℝ)) (toFloat M (1 / 2))) b)
    (toFloat M (ny : ℝ))
  let rad := M.mul_rn (libValue2 M (L.hypot sHyp) hx hy) (M.add_rn float64One (toFloat M (1 / 10 ^ 12)))
  let dx := M.div_rn (pyMax (M.sub_rn gx.abs hx) float64Zero) a
  let dy := M.div_rn (pyMax (M.sub_rn gy hy) float64Zero) b
  let keep := decide (leF (M.add_rn (M.mul_rn dx dx) (M.mul_rn dy dy)) float64One)
  (⟨(gx, gy), rad⟩, keep)

def segmentDisc (M : ArithModel) (n : ℕ) (k : Fin n) : Disc :=
  let cx := M.sub_rn (M.div_rn (M.mul_rn (M.add_rn (toFloat M (k.val : ℝ)) (toFloat M (1 / 2)))
    float64Two) (toFloat M (n : ℝ))) float64One
  ⟨(cx, float64Zero), M.div_rn (M.add_rn float64One (toFloat M (1 / 10 ^ 12))) (toFloat M (n : ℝ))⟩

structure HoldMesh (nT nX : ℕ) where
  (L0 rc beta : Float64Val)
  (tKnots : Fin (nT + 1) → Float64Val)
  (xKnots : Fin (nX + 1) → Float64Val)
  (tScales : Fin (nT + 1) → Float64Val)
  (xScales : Fin (nX + 1) → Float64Val)
def HoldMesh.sKnots (M : ArithModel) {nT nX : ℕ} (hm : HoldMesh nT nX) (i : Fin (nT + 1)) : Float64Val :=
  M.sub_rn float64One (hm.tKnots i)
def HoldMesh.halfT (M : ArithModel) {nT nX : ℕ} (hm : HoldMesh nT nX) (i : Fin nT) : Float64Val :=
  if leF (toFloat M (1 / 2)) (hm.tKnots i.castSucc) then
    M.div_rn (M.sub_rn (hm.sKnots M i.castSucc) (hm.sKnots M i.succ)) float64Two
  else M.div_rn (M.sub_rn (hm.tKnots i.succ) (hm.tKnots i.castSucc)) float64Two
def HoldMesh.halfX (M : ArithModel) {nT nX : ℕ} (hm : HoldMesh nT nX) (j : Fin nX) : Float64Val :=
  M.div_rn (M.sub_rn (hm.xKnots j.succ) (hm.xKnots j.castSucc)) float64Two
def HoldMesh.rKnots (M : ArithModel) {nT nX : ℕ} (hm : HoldMesh nT nX) (i : Fin (nT + 1)) : Float64Val :=
  M.div_rn (M.mul_rn hm.L0 (hm.tKnots i)) (if ltF float64Zero (hm.sKnots M i) then hm.sKnots M i else toFloat M (1 / 10 ^ 300))

structure Box where
  (r1 r2 z1 z2 : Float64Val)
structure Piece where
  (i j kind loKind hiKind : ℕ)
  (a b loC hiC u1 u2 : Float64Val)

def discCurve (M : ArithModel) (L : ArithLibsV5) (site : ℕ) (outer : Disc) (k : ℕ) (c : Float64Val) : Disc :=
  let const (v : Float64Val) := Disc.addReal M L site (Disc.mulReal M L (site + 1) outer float64Zero) v
  if k = 0 then const c
  else if k = 1 then Disc.mulReal M L (site + 2) outer c
  else Disc.sqrt M L (site + 3) (site + 4) (site + 5) (site + 6)
    (Disc.sub M L (site + 7) (const (M.mul_rn c c)) (Disc.mul M L (site + 8) (site + 9) (site + 10) (site + 11) outer outer))

def paramMapDisc (M : ArithModel) (L : ArithLibsV5) (site : ℕ) (p : Piece) (s1 s2 : Disc) :
    Disc × Disc × Disc :=
  let outer := Disc.addReal M L site
    (Disc.mulReal M L (site + 1) s1 (L.divCardScalar (M.sub_rn p.b p.a) float64Two))
    (L.divCardScalar (M.add_rn p.b p.a) float64Two)
  let inner := Disc.addReal M L (site + 2)
    (Disc.mulReal M L (site + 3) s2 (L.divCardScalar (M.sub_rn p.u2 p.u1) float64Two))
    (L.divCardScalar (M.add_rn p.u2 p.u1) float64Two)
  let lo := discCurve M L (site + 10) outer p.loKind p.loC
  let hi := discCurve M L (site + 30) outer p.hiKind p.hiC
  let w := Disc.add M L (site + 50) lo (Disc.mul M L (site + 51) (site + 52) (site + 53) (site + 54)
    (Disc.sub M L (site + 55) hi lo) inner)
  let rh := if p.kind = 0 then w else outer
  let z := if p.kind = 0 then outer else w
  let r := Disc.sqrt M L (site + 60) (site + 61) (site + 62) (site + 63)
    (Disc.add M L (site + 64) (Disc.mul M L (site + 65) (site + 66) (site + 67) (site + 68) rh rh)
      (Disc.mul M L (site + 69) (site + 70) (site + 71) (site + 72) z z))
  (rh, z, r)

def boundsAtDiscs (M : ArithModel) (L : ArithLibsV5) (site : ℕ) {nT nX : ℕ}
    (hm : HoldMesh nT nX) (box : Box) (p : Piece) (i : Fin nT) (j : Fin nX)
    (s1 s2 : Disc) : Fin 12 → Float64Val :=
  let (rh, z, r) := paramMapDisc M L site p s1 s2
  let invRL := Disc.inv M L (site + 100) (site + 101) (site + 102) (Disc.addReal M L (site + 103) r hm.L0)
  let s := Disc.mulReal M L (site + 104) invRL hm.L0
  let t := Disc.mul M L (site + 105) (site + 106) (site + 107) (site + 108) r invRL
  let ri := Disc.inv M L (site + 109) (site + 110) (site + 111) r
  let x := Disc.mul M L (site + 112) (site + 113) (site + 114) (site + 115) z ri
  let Q := Disc.mul M L (site + 116) (site + 117) (site + 118) (site + 119) rh ri
  let invRc2 := M.div_rn float64One (libValue M (fun y => L.powIntHost 0 y 2) hm.rc)
  let w := Disc.addReal M L (site + 120)
    (Disc.mulReal M L (site + 121) (Disc.mul M L (site + 122) (site + 123) (site + 124) (site + 125) r r) invRc2)
    float64One
  let wi := Disc.inv M L (site + 126) (site + 127) (site + 128) w
  let ht := hm.halfT M i; let hx := hm.halfX M j
  let xi := if leF (hm.tKnots i.succ) (toFloat M (1 / 2)) then
      Disc.subReal M L (site + 129)
        (Disc.mulReal M L (site + 130) (Disc.subReal M L (site + 131) t (hm.tKnots i.castSucc))
          (M.div_rn float64One ht)) float64One
    else
      Disc.addReal M L (site + 132)
        (Disc.mulReal M L (site + 133) (Disc.subReal M L (site + 134) s (hm.sKnots M i.succ))
          (M.div_rn float64One.neg ht)) float64One
  let eta := Disc.subReal M L (site + 135)
    (Disc.mulReal M L (site + 136) (Disc.subReal M L (site + 137) x (hm.xKnots j.castSucc))
      (M.div_rn float64One hx)) float64One
  let uRho := Disc.subReal M L (site + 138)
    (Disc.mulReal M L (site + 139) (Disc.subReal M L (site + 140) rh box.r1)
      (M.div_rn float64Two (M.sub_rn box.r2 box.r1))) float64One
  let uZ := Disc.subReal M L (site + 141)
    (Disc.mulReal M L (site + 142) (Disc.subReal M L (site + 143) z box.z1)
      (M.div_rn float64Two (M.sub_rn box.z2 box.z1))) float64One
  let wcAbs := cabs M L (site + 144) w.c
  let halfAng := libValue M (L.asin (site + 145))
    (clampMax (M.mul_rn (M.div_rn w.r wcAbs) (M.add_rn float64One (toFloat M (1 / 10 ^ 14)))) float64One)
  let angW := M.mul_rn (M.mul_rn (toFloat M (1 / 2))
    (M.add_rn (toFloat M (L.cangle (site + 146) w.c.val)).abs halfAng))
    (M.add_rn float64One (toFloat M (1 / 10 ^ 12)))
  let argBound := if ltF w.r w.c.1 then angW else .posInf
  ![xi.ellipse M L (site + 150) (site + 151), eta.ellipse M L (site + 152) (site + 153),
    uRho.ellipse M L (site + 154) (site + 155), uZ.ellipse M L (site + 156) (site + 157),
    t.upper M L (site + 158), s.upper M L (site + 159), x.upper M L (site + 160),
    Q.upper M L (site + 161), ri.upper M L (site + 162),
    (Disc.addReal M L (site + 163) (Disc.mulReal M L (site + 164) wi float64One.neg) float64One).upper M L (site + 165),
    wi.upper M L (site + 166), argBound]

def paramMapReal (M : ArithModel) (L : ArithLibsV5) (p : Piece) (s1 s2 : Float64Val) :
    Float64Val × Float64Val × Float64Val :=
  let outer := M.add_rn (M.mul_rn s1 (L.divCardScalar (M.sub_rn p.b p.a) float64Two))
    (L.divCardScalar (M.add_rn p.b p.a) float64Two)
  let inner := M.add_rn (M.mul_rn s2 (L.divCardScalar (M.sub_rn p.u2 p.u1) float64Two))
    (L.divCardScalar (M.add_rn p.u2 p.u1) float64Two)
  let curve (k : ℕ) (c : Float64Val) :=
    if k = 0 then M.add_rn (M.mul_rn outer float64Zero) c
    else if k = 1 then M.mul_rn outer c
    else M.sqrt_rn (M.sub_rn (M.add_rn (M.mul_rn outer float64Zero) (M.mul_rn c c)) (M.mul_rn outer outer))
  let lo := curve p.loKind p.loC; let hi := curve p.hiKind p.hiC
  let w := M.add_rn lo (M.mul_rn (M.sub_rn hi lo) inner)
  let rh := if p.kind = 0 then w else outer
  let z := if p.kind = 0 then outer else w
  (rh, z, M.sqrt_rn (M.add_rn (M.mul_rn rh rh) (M.mul_rn z z)))

def quadLocalCoords (M : ArithModel) (L : ArithLibsV5) {nT nX : ℕ}
    (hm : HoldMesh nT nX) (i : Fin nT) (j : Fin nX) (rh z r : Float64Val) :
    Float64Val × Float64Val × Float64Val × Float64Val × Float64Val × Float64Val :=
  let t := M.div_rn r (M.add_rn r hm.L0)
  let s := L.divScalarCard hm.L0 (M.add_rn r hm.L0)
  let x := M.div_rn z r
  let Q := M.div_rn rh r
  let xi := if leF (hm.tKnots i.succ) (toFloat M (1 / 2)) then
      M.sub_rn (L.divCardScalar (M.sub_rn t (hm.tKnots i.castSucc)) (hm.halfT M i)) float64One
    else M.sub_rn float64One (L.divCardScalar (M.sub_rn s (hm.sKnots M i.succ)) (hm.halfT M i))
  let eta := M.sub_rn (L.divCardScalar (M.sub_rn x (hm.xKnots j.castSucc)) (hm.halfX M j)) float64One
  (t, s, x, Q, xi, eta)

def GaussRuleTest (N : ℕ) (nodes weights : Fin (N + 2) → Float64Val)
    (exactNodes exactWeights : Fin (N + 2) → ℝ) : Prop :=
  N ≤ 24 ∧ ∀ a, (nodes a).IsFin ∧ (weights a).IsFin ∧
    |exactNodes a - (nodes a).val| < 2 / 10 ^ 15 ∧ |exactWeights a - (weights a).val| < 2 / 10 ^ 15

def sampleAllowanceS (a : ℕ) (maxRing maxCol : ℝ) : ℝ :=
  ((a : ℝ) * ((a : ℝ) + 1) / 2) * (maxRing + maxCol + 12) * u

def legendreValues (M : ArithModel) (L : ArithLibsV5) (x : Float64Val) : ℕ → Float64Val
  | 0 => float64One
  | 1 => x
  | k + 2 =>
    let m := k + 2
    L.divCardScalar (M.sub_rn
      (M.mul_rn (M.mul_rn (toFloat M ((2 * m - 1 : ℕ) : ℝ)) x) (legendreValues M L x (k + 1)))
      (M.mul_rn (toFloat M ((m - 1 : ℕ) : ℝ)) (legendreValues M L x k))) (toFloat M (m : ℝ))

def hermiteScaled (M : ArithModel) (L : ArithLibsV5) (sitePow : ℕ) (nb p nl : ℕ)
    (table : Fin nb → Fin nb → Float64Val) (half sL sR : Float64Val) (r c : Fin nb) : Float64Val :=
  let n := p + nl - 1
  let scale :=
    if c.val < nl then libValue M (fun y => L.powIntHost sitePow y (c.val : ℤ)) (M.div_rn half sL)
    else if n - nl ≤ c.val ∧ c.val < n then
      libValue M (fun y => L.powIntHost sitePow y ((c.val - (n - nl) : ℕ) : ℤ)) (M.div_rn half sR)
    else if c.val < n then float64One else float64Zero
  M.mul_rn (table r c) scale

def derivPow (L : ArithLibsV5) (siteMat : ℕ) {nb : ℕ} (hnb : 0 < nb)
    (D : Fin nb → Fin nb → Float64Val) (h : Float64Val) (e : ℕ) (r c : Fin nb) : Float64Val :=
  let Dh a b := L.divCardScalar (D a b) h
  if e = 0 then if r = c then float64One else float64Zero
  else if e = 1 then Dh r c
  else L.matmulRealEntry siteMat hnb (fun k => Dh r k) (fun k => Dh k c)

def jetBound (M : ArithModel) (L : ArithLibsV5) (siteAbs siteSq siteSum : ℕ) {K : ℕ} (hK : 0 < K)
    (V : Fin K → CF) (E : Fin K → Float64Val) : Float64Val :=
  let term (l : Fin K) :=
    let inner := raisedModuliR (M.add_rn (raisedModuliC M L siteAbs (V l) (toFloat M (1 / 10 ^ 100)))
      (M.mul_rn (toFloat M (10 ^ 9)) (E l))) (toFloat M (1 / 10 ^ 100))
    libValue M (fun y => L.powIntCard siteSq y 2) inner
  M.mul_rn (M.sqrt_rn (L.reduceSumCard siteSum hK term)) (M.add_rn float64One (toFloat M (1 / 10 ^ 12)))

def CellTableValid (M : ArithModel) (hermiteMin gMax coefMax coefMin : ℝ) : Prop :=
  1 / 10 ^ 20 < hermiteMin ∧ gMax < 10 ^ 20 ∧ coefMax < 10 ^ 20 ∧ 1 / 10 ^ 30 < coefMin ∧
  (toFloat M hermiteMin).IsFin ∧ (toFloat M gMax).IsFin

def cAdd (M : ArithModel) (a b : CF) : CF := (M.add_rn a.1 b.1, M.add_rn a.2 b.2)
def cSub (M : ArithModel) (a b : CF) : CF := (M.sub_rn a.1 b.1, M.sub_rn a.2 b.2)
def cNeg (a : CF) : CF := (a.1.neg, a.2.neg)
def cMulR (M : ArithModel) (a : CF) (r : Float64Val) : CF := (M.mul_rn a.1 r, M.mul_rn a.2 r)
def cMulI (a : CF) : CF := (a.2.neg, a.1)

def holdFormMaj (M : ArithModel) (L : ArithLibsV5) (sitePow : ℕ) (isB mean : Bool)
    (gamma : ℤ) (beta kTheta w : Float64Val) (J : ℕ → ℕ → Fin 2 → Float64Val)
    (t s x Q ri chi ch1 : Float64Val) : (Fin 3 → Float64Val) × Option (Fin 3 → Fin 3 → Float64Val) :=
  let mul := M.mul_rn; let add := M.add_rn; let two := float64Two
  let Q2 := mul Q Q; let st := mul t s
  let eps0 := if mean then float64One else two
  let lam := add (add (mul eps0 s) (mul (toFloat M (gamma : ℝ)) t)) (mul (mul w beta) chi)
  let pref := mul (if mean then t else mul t t) (libValue M (fun y => L.powIntCard sitePow y gamma) s)
  let c0 := if mean then pref else mul (mul pref Q2) Q2
  let c1 := if mean then float64Zero else mul (mul (mul (toFloat M 4) x) Q2) pref
  let c2 := if mean then float64Zero else mul pref (add (mul (mul (toFloat M 8) x) x) (mul (toFloat M 4) Q2))
  let Pd (a b : ℕ) (f : Fin 2) :=
    if mean ∨ b = 0 then mul c0 (J a b f)
    else if b = 1 then add (mul c0 (J a 1 f)) (mul c1 (J a 0 f))
    else add (add (mul c0 (J 0 2 f)) (mul (mul two c1) (J 0 1 f))) (mul c2 (J 0 0 f))
  let l0 b f := Pd 0 b f
  let l1 b f := add (mul st (Pd 1 b f)) (mul lam (Pd 0 b f))
  let l2 f := add (add (mul (mul st st) (Pd 2 0 f))
    (mul (mul st (add (add s t) (mul two lam))) (Pd 1 0 f)))
    (mul (add (add (mul lam lam) (mul (add eps0 (toFloat M (gamma : ℝ))) st))
      (mul (mul (mul (mul two w) beta) chi) ch1)) (Pd 0 0 f))
  let A0 := l0 0 0; let A1 := l1 0 0; let A1x := l1 1 0; let ioK := M.div_rn float64One kTheta
  let uR := if mean then add (mul Q2 (l0 1 0)) (mul (mul two x) A0) else A0
  let uT := if mean then add A1 (mul two A0) else l0 0 1
  let uP := if mean then l0 0 1 else mul ioK (add (add (add A1 (mul two A0)) (mul Q2 (l0 1 1))) (mul (mul two x) uT))
  let U : Fin 3 → Float64Val := ![uR, mul Q uT, mul Q uP]
  if !isB then (U, none) else
    let uRR := if mean then add (mul Q2 A1x) (mul (mul two x) A1) else A1
    let uRx := if mean then add (add (mul Q2 (l0 2 0)) (mul (mul (toFloat M 4) x) (l0 1 0))) (mul two A0) else l0 1 0
    let uTR := if mean then add (l2 0) (mul two A1) else l1 0 1
    let uTx := if mean then add A1x (mul two (l0 1 0)) else l0 1 1
    let uPR := if mean then l1 0 1 else mul ioK (add (add (add (l2 0) (mul two A1)) (mul Q2 (l1 1 1))) (mul (mul two x) uTR))
    let uPx := if mean then l0 1 1 else mul ioK (add (add (add (add A1x (mul two uRx)) (mul Q2 (l0 2 1))) (mul (mul (toFloat M 4) x) uTx)) (mul two uT))
    let p0 := if mean then mul Q uP else add (mul (mul (mul (mul kTheta Q) pref) Q2) (J 0 0 0)) (mul Q uP)
    let p1 := if mean then mul x uP else add (mul kTheta uT) (mul x uP)
    let p2 := if mean then add uR (mul x uT) else add (add (mul kTheta uP) uR) (mul x uT)
    let D : Fin 3 → Fin 3 → Float64Val :=
      ![![mul uRR ri, mul (mul Q ri) (add uRx uT), mul p0 ri],
        ![mul (mul Q ri) uTR, mul (add (add (mul x uT) (mul Q2 uTx)) uR) ri, mul p1 ri],
        ![mul (mul Q ri) uPR, mul (add (mul x uP) (mul Q2 uPx)) ri, mul p2 ri]]
    (U, some D)

def boundaryValue (M : ArithModel) (k : ℕ) (c v : Float64Val) : Float64Val :=
  if k = 0 then c
  else if k = 1 then M.mul_rn c v
  else if ltF v c then M.sqrt_rn (M.sub_rn (M.mul_rn c c) (M.mul_rn v v)) else .negInf

def pieceWeight (M : ArithModel) (p : Piece) : (Float64Val × Float64Val × Float64Val) × Prop :=
  let mid := M.div_rn (M.add_rn p.a p.b) float64Two
  let hw := M.div_rn (M.sub_rn p.b p.a) float64Two
  let loA := boundaryValue M p.loKind p.loC p.a
  let loB := boundaryValue M p.loKind p.loC p.b
  let (hiA, hiB) :=
    if p.hiKind < 2 then (boundaryValue M p.hiKind p.hiC p.a, boundaryValue M p.hiKind p.hiC p.b)
    else let apex := boundaryValue M 2 p.hiC mid
      (M.add_rn apex (M.mul_rn (M.div_rn mid apex) hw),
       M.sub_rn apex (M.mul_rn (M.div_rn mid apex) hw))
  let ok := ltF loA.abs (toFloat M (10 ^ 9)) ∧ ltF loB.abs (toFloat M (10 ^ 9)) ∧
            ltF hiA.abs (toFloat M (10 ^ 9)) ∧ ltF hiB.abs (toFloat M (10 ^ 9))
  let gapA := M.add_rn (pyMax (M.sub_rn hiA loA) float64Zero) (toFloat M (1 / 10 ^ 11))
  let gapB := M.add_rn (pyMax (M.sub_rn hiB loB) float64Zero) (toFloat M (1 / 10 ^ 11))
  let rTop := M.add_rn (M.mul_rn (pyMax (pyMax hiA hiB) (pyMax loA loB))
    (M.add_rn float64One (toFloat M (1 / 10 ^ 12)))) (toFloat M (1 / 10 ^ 11))
  ((M.div_rn (M.add_rn gapA gapB) float64Two, M.div_rn (M.sub_rn gapB gapA) float64Two, rTop), ok)

def heldJac (M : ArithModel) (L : ArithLibsV5) (p : Piece)
    (lin : Float64Val × Float64Val × Float64Val) (s1 w1 w2 : Float64Val) : Float64Val :=
  let vRaw := M.add_rn (M.mul_rn s1 (L.divCardScalar (M.sub_rn p.b p.a) float64Two))
    (L.divCardScalar (M.add_rn p.b p.a) float64Two)
  let radFac := if p.kind = 1 then pyMax vRaw float64Zero else lin.2.2
  let area := L.divCardScalar (M.mul_rn (M.sub_rn p.b p.a) (M.sub_rn p.u2 p.u1)) (toFloat M 4)
  M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn (M.add_rn lin.1 (M.mul_rn lin.2.1 s1)) radFac) area)
    (M.mul_rn w1 w2)) (M.add_rn float64One (toFloat M (1 / 10 ^ 10)))

def lebesgueHeld (M : ArithModel) (L : ArithLibsV5) (siteLog : ℕ) (N : ℕ) : Float64Val :=
  M.add_rn (toFloat M 4) (M.mul_rn (M.div_rn (toFloat M 4) (M.mul_rn (toFloat M piDouble)
    (toFloat M piDouble))) (libValue M (L.log siteLog) (toFloat M ((N + 1 : ℕ) : ℝ))))

def quadRem (M : ArithModel) (L : ArithLibsV5) (sitePow : ℕ) (N : ℕ)
    (maj : Fin 2 → Fin 6 → Float64Val) (lebesgue : Float64Val) : Float64Val × Float64Val :=
  let cheb (ax : Fin 2) :=
    (List.finRange 6).foldl (fun acc e =>
      let rho := ellipsesHeld M e
      let term := M.mul_rn (M.div_rn (M.mul_rn float64Two (maj ax e)) (M.sub_rn rho float64One))
        (libValue M (fun y => L.powCard sitePow y (-(N : ℝ))) rho)
      fminNaN acc term) .posInf
  let mMin := (List.finRange 2).foldl (fun a ax =>
    (List.finRange 6).foldl (fun b e => fminNaN b (maj ax e)) a) .posInf
  let epsS := M.mul_rn (toFloat M (1 / 10 ^ 9)) mMin
  let rem := M.add_rn (M.add_rn (M.mul_rn (M.add_rn (cheb 0) (M.mul_rn lebesgue (cheb 1))) float64Two)
    epsS) (if ltF float64Zero epsS then toFloat M (1 / 10 ^ 100) else float64Zero)
  (rem, epsS)

def cellE2Outer (M : ArithModel) (L : ArithLibsV5) (siteSq siteSum : ℕ) {nP : ℕ} (hnP : 0 < nP)
    (gaussSq rem jacSum : Fin nP → Float64Val) : Float64Val :=
  let term (k : Fin nP) :=
    let s := M.add_rn (M.sqrt_rn (gaussSq k)) (M.mul_rn (rem k) (M.sqrt_rn (jacSum k)))
    libValue M (fun y => L.powIntCard siteSq y 2) s
  M.mul_rn (L.reduceSumCard siteSum hnP term) (M.add_rn float64One (toFloat M (5 / 10 ^ 4)))

def cellE2Inner (M : ArithModel) (L : ArithLibsV5) (siteAbs siteSq siteSum : ℕ) {nE : ℕ} (hnE : 0 < nE)
    (C : Fin nE → CF) (r2 : Float64Val) : Float64Val :=
  let term (k : Fin nE) :=
    let rm := raisedModuliC M L siteAbs (C k) (toFloat M (1 / 10 ^ 60))
    M.mul_rn (M.mul_rn (libValue M (fun y => L.powIntCard siteSq y 2) rm) r2)
      (M.add_rn float64One (toFloat M (1 / 10 ^ 12)))
  L.reduceSumCard siteSum hnE term

def splineColErr64 (M : ArithModel) (L : ArithLibsV5) (sitePow : ℕ)
    (p : ℕ) (h r2 : Float64Val) (a b : ℕ) (Mval : Float64Val) (nonzeroMode : Bool) : Float64Val :=
  let q (k : ℕ) := M.add_rn (M.mul_rn float64Two (toFloat M (k : ℝ))) float64One
  let ortho := M.div_rn h (M.sqrt_rn (M.mul_rn (q a) (q b)))
  let gamma := M.mul_rn (toFloat M ((2 * p + 30 : ℕ) : ℝ)) (toFloat M ((2 : ℝ) ^ (-53 : ℤ)))
  let gmo := M.mul_rn (M.mul_rn gamma Mval) ortho
  let mult := if nonzeroMode then float64Two else float64One
  M.mul_rn (libValue M (fun y => L.powIntHost sitePow y 2) gmo)
    (M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn (toFloat M 4) (toFloat M piDouble)) r2) mult)
      (toFloat M (1001 / 1000)))

structure SumLimits where
  nPieces : ℕ
  nModes : ℕ
  nCells : ℕ
  cardBytes : ℕ
  hMem : 3200 * nPieces < cardBytes
  hCard : cardBytes ≤ 14 * 10 ^ 15
  hModes : nModes ≤ 180
  hCells : nCells ≤ 8000

private lemma rn_exact (M : ArithModel) {x : ℝ} (hx : IsFloat64 x) : M.rn x = x := by
  have h := M.rn_nearest x x hx.1; simp only [sub_self, abs_zero] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)
private lemma toFloat_exact (M : ArithModel) {x : ℝ} (hx : IsFloat64 x) : toFloat M x = .finite x hx := by
  unfold toFloat roundRNVal; rw [dif_pos (by rw [rn_exact M hx]; exact hx.2)]
  congr 1; exact rn_exact M hx
private lemma omegaMax_ge_pow1000 : (2 : ℝ) ^ (1000 : ℤ) ≤ omegaMax := by
  unfold omegaMax
  have h1 : (2 : ℝ) ^ (1000 : ℤ) ≤ (2 : ℝ) ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h2 : (2 : ℝ) ^ (971 : ℤ) ≤ (2 : ℝ) ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h3 : (2 : ℝ) ^ (1023 : ℤ) + (2 : ℝ) ^ (1023 : ℤ) = (2 : ℝ) ^ (1024 : ℤ) := by
    rw [← two_mul, show (2 : ℝ) * (2 : ℝ) ^ (1023 : ℤ) = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (1023 : ℤ) by simp,
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  have h4 : (2 : ℝ) ^ (1023 : ℤ) ≤ (2 : ℝ) ^ (1024 : ℤ) - (2 : ℝ) ^ (971 : ℤ) := by
    rw [le_sub_iff_add_le, ← h3]; exact add_le_add le_rfl h2
  exact h1.trans h4
private lemma isFloat64_zpow_loc (e : ℤ) (hlo : -1074 ≤ e) (hhi : e ≤ 1000) : IsFloat64 ((2 : ℝ) ^ e) :=
  ⟨⟨1, e, by norm_num, hlo, by simp⟩, by
    rw [abs_of_pos (zpow_pos (by norm_num) e)]
    exact (zpow_le_zpow_right₀ (by norm_num) hhi).trans omegaMax_ge_pow1000⟩
private lemma isFloat64_one : IsFloat64 (1 : ℝ) := by simpa using isFloat64_zpow_loc 0 (by norm_num) (by norm_num)
private lemma isFloat64_two : IsFloat64 (2 : ℝ) := by simpa using isFloat64_zpow_loc 1 (by norm_num) (by norm_num)
private lemma isFloat64_half : IsFloat64 (1 / 2 : ℝ) := by
  simpa [one_div] using isFloat64_zpow_loc (-1) (by norm_num) (by norm_num)

example : (⟨(float64One, float64Zero), .finite (1 / 2) isFloat64_half⟩ : Disc).InDisc
    ⟨1, 1 / 2⟩ := by
  refine ⟨⟨trivial, trivial⟩, trivial, ?_⟩
  change ‖(⟨1, 1 / 2⟩ : ℂ) - ⟨1, 0⟩‖ ≤ 1 / 2
  rw [show (⟨1, 1 / 2⟩ : ℂ) - ⟨1, 0⟩ = ⟨0, 1 / 2⟩ by apply Complex.ext <;> norm_num]
  norm_num [Complex.norm_eq_sqrt_sq_add_sq]

example : GaussRuleTest 0 ![float64One.neg, float64One] ![float64One, float64One]
    ![-1, 1] ![1, 1] := by
  refine ⟨by norm_num, fun a => ?_⟩
  fin_cases a <;> simp [float64One, Float64Val.neg, Float64Val.val, Float64Val.IsFin]

example (M : ArithModel) : CellTableValid M 1 2 3 1 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [toFloat_exact M isFloat64_one]; trivial
  · rw [toFloat_exact M isFloat64_two]; trivial

example : SumLimits := ⟨100, 180, 8000, 10 ^ 6, by norm_num, by norm_num, by norm_num, by norm_num⟩

example (M : ArithModel) :
    (pieceWeight M ⟨0, 0, 0, 0, 0, float64Zero, float64One, float64One, float64Two,
      float64Zero, float64One⟩).2 := by
  have hlt : ∀ {x : ℝ} (hx : IsFloat64 x), x = 1 ∨ x = 2 → ltF (.finite x hx) (toFloat M (10 ^ 9)) :=
    fun {x} hx hor => by
      have hB := isFloat64_zpow_loc 1000 (by norm_num) (by norm_num)
      have h109 : (10 : ℝ) ^ 9 ≤ (2 : ℝ) ^ (1000 : ℤ) :=
        (by norm_num : (10 : ℝ) ^ 9 ≤ (2 : ℝ) ^ (30 : ℤ)).trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
      have hge : (3 : ℝ) ≤ M.rn (10 ^ 9) := by
        have h3 : IsFloat64Unbounded (3 : ℝ) := ⟨3, 0, by norm_num, by norm_num, by norm_num⟩
        have h := M.rn_nearest (10 ^ 9) 3 h3
        by_contra hc; push Not at hc
        rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at h; linarith
      have hle : M.rn (10 ^ 9) ≤ (2 : ℝ) ^ (1000 : ℤ) := by
        have h := M.rn_nearest (10 ^ 9) ((2 : ℝ) ^ (1000 : ℤ)) hB.1
        by_contra hc; push Not at hc
        rw [abs_of_pos (sub_pos.mpr (lt_of_le_of_lt h109 hc)), abs_of_nonneg (sub_nonneg.mpr h109)] at h; linarith
      have hmax : |M.rn (10 ^ 9)| ≤ omegaMax := by
        rw [abs_of_nonneg (by linarith)]; exact hle.trans omegaMax_ge_pow1000
      unfold toFloat roundRNVal; rw [dif_pos hmax]
      refine ⟨?_, ?_⟩ <;> (rcases hor with rfl | rfl <;> simp [leF] <;> linarith)
  simp only [pieceWeight, boundaryValue, ↓reduceIte, float64One, float64Two, Float64Val.abs,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
  have h2abs : |(2 : ℝ)| = 2 := abs_of_nonneg (by norm_num)
  exact ⟨hlt _ (Or.inl rfl), hlt _ (Or.inl rfl), by simpa [h2abs] using hlt _ (Or.inr rfl),
    by simpa [h2abs] using hlt _ (Or.inr rfl)⟩

end
end Rnd4c
end NSOrbit
