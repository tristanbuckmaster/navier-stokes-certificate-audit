import NSOrbit.Statements.Rnd3aDefsB

open scoped BigOperators Classical
open NSOrbit.Rnd3a
namespace NSOrbit
namespace Rnd3b
noncomputable section

def libValue2 (M : ArithModel) (f : ℝ → ℝ → ℝ) : Float64Val → Float64Val → Float64Val
  | .finite x _, .finite y _ => toFloat M (f x y)
  | _, _ => .nan

def cabs (M : ArithModel) (L : ArithLibsV5) (site : ℕ) (z : CF) : Float64Val :=
  match z.1, z.2 with
  | .finite x _, .finite y _ => toFloat M (L.hypot site x y)
  | .nan, _ | _, .nan => .nan
  | _, _ => .posInf

def chebGrowthC (k : ℕ) (y : ℝ) : ℝ := Real.cosh ((k : ℝ) * Real.sqrt (2 * y))

def chebyshevValues (M : ArithModel) (x : Float64Val) : ℕ → Float64Val
  | 0 => float64One
  | 1 => x
  | k + 2 =>
    M.sub_rn (M.mul_rn (M.mul_rn float64Two x) (chebyshevValues M x (k + 1)))
      (chebyshevValues M x k)

def legendreValues (M : ArithModel) (L : ArithLibsV5) (x : Float64Val) : ℕ → Float64Val
  | 0 => float64One
  | 1 => x
  | k + 2 =>
    let m := k + 2
    let t1 := M.mul_rn (M.mul_rn (toFloat M ((2 * m - 1 : ℕ) : ℝ)) x) (legendreValues M L x (k + 1))
    let t2 := M.mul_rn (toFloat M ((m - 1 : ℕ) : ℝ)) (legendreValues M L x k)
    L.divCardScalar (M.sub_rn t1 t2) (toFloat M (m : ℝ))

structure StateMesh (nT nX : ℕ) where
  L0 : Float64Val
  rc : Float64Val
  beta : Float64Val
  m : ℕ
  tKnots : Fin (nT + 1) → Float64Val
  xKnots : Fin (nX + 1) → Float64Val

def StateMesh.sKnots (M : ArithModel) {nT nX : ℕ} (sm : StateMesh nT nX) (i : Fin (nT + 1)) : Float64Val :=
  M.sub_rn float64One (sm.tKnots i)

def StateMesh.halfT (M : ArithModel) {nT nX : ℕ} (sm : StateMesh nT nX) (i : Fin nT) : Float64Val :=
  if fle (toFloat M (1 / 2)) (sm.tKnots i.castSucc) then
    M.div_rn (M.sub_rn (sm.sKnots M i.castSucc) (sm.sKnots M i.succ)) float64Two
  else
    M.div_rn (M.sub_rn (sm.tKnots i.succ) (sm.tKnots i.castSucc)) float64Two

def StateMesh.halfX (M : ArithModel) {nT nX : ℕ} (sm : StateMesh nT nX) (j : Fin nX) : Float64Val :=
  M.div_rn (M.sub_rn (sm.xKnots j.succ) (sm.xKnots j.castSucc)) float64Two

def StateMesh.rKnots (M : ArithModel) {nT nX : ℕ} (sm : StateMesh nT nX) (i : Fin (nT + 1)) : Float64Val :=
  M.div_rn (M.mul_rn sm.L0 (sm.tKnots i)) (sm.sKnots M i)

def StateMesh.Valid (M : ArithModel) {nT nX : ℕ} (sm : StateMesh nT nX) : Prop :=
  0 < nT ∧ 0 < nX ∧ sm.L0.IsFin ∧ sm.rc.IsFin ∧ sm.beta.IsFin ∧
  (∀ i, (sm.tKnots i).IsFin) ∧ (∀ j, (sm.xKnots j).IsFin) ∧
  floatEq (sm.tKnots ⟨0, Nat.succ_pos nT⟩) float64Zero ∧
  floatEq (sm.tKnots ⟨nT, Nat.lt_succ_self nT⟩) float64One ∧
  floatEq (sm.xKnots ⟨0, Nat.succ_pos nX⟩) float64Zero ∧
  floatEq (sm.xKnots ⟨nX, Nat.lt_succ_self nX⟩) float64One ∧
  (∀ i, flt float64Zero (sm.halfT M i)) ∧ (∀ j, flt float64Zero (sm.halfX M j))

def inflate (M : ArithModel) : Float64Val := toFloat M (1 / 10 ^ 13)
def oneSubInflate (M : ArithModel) : Float64Val := M.sub_rn float64One (inflate M)
def oneAddInflate (M : ArithModel) : Float64Val := M.add_rn float64One (inflate M)

abbrev Curve : Type := ℕ × Float64Val

structure Piece where
  (i j kind : ℕ)
  (a b : Float64Val)
  (lo hi : Curve)
  (u1 u2 : Float64Val)

def boundaryValue (M : ArithModel) (kind : ℕ) (c v : Float64Val) : Float64Val :=
  if kind = 0 then c
  else if kind = 1 then M.mul_rn c v
  else if flt v c then M.sqrt_rn (M.sub_rn (M.mul_rn c c) (M.mul_rn v v))
  else .negInf

def boundaryValueShifted (M : ArithModel) (kind : ℕ) (c v : Float64Val) (sign : ℝ) : Float64Val :=
  if kind < 2 then boundaryValue M kind c v
  else
    let shift := M.mul_rn (M.mul_rn (M.mul_rn (toFloat M sign) (toFloat M (1 / 10 ^ 15))) c) c
    let radicand := M.add_rn (M.sub_rn (M.mul_rn c c) (M.mul_rn v v)) shift
    if flt float64Zero radicand then M.sqrt_rn radicand else .negInf

def boundaryCrossing (M : ArithModel) (f g : Curve) : Option Float64Val :=
  let (k1, c1, k2, c2) := if f.1 ≤ g.1 then (f.1, f.2, g.1, g.2) else (g.1, g.2, f.1, f.2)
  if k1 = 0 ∧ k2 = 1 then if flt float64Zero c2 then some (M.div_rn c1 c2) else none
  else if k1 = 0 ∧ k2 = 2 then
    if flt c1 c2 then some (M.sqrt_rn (M.sub_rn (M.mul_rn c2 c2) (M.mul_rn c1 c1))) else none
  else if k1 = 1 ∧ k2 = 2 then
    some (M.div_rn c2 (M.sqrt_rn (M.add_rn float64One (M.mul_rn c1 c1))))
  else none

def pickMaxCurve (M : ArithModel) (v : Float64Val) : List Curve → Option Curve
  | [] => none
  | f :: fs => some (fs.foldl (fun best c =>
      if flt (boundaryValue M best.1 best.2 v) (boundaryValue M c.1 c.2 v) then c else best) f)

def pickMinCurve (M : ArithModel) (v : Float64Val) : List Curve → Option Curve
  | [] => none
  | f :: fs => some (fs.foldl (fun best c =>
      if flt (boundaryValue M c.1 c.2 v) (boundaryValue M best.1 best.2 v) then c else best) f)

def coverGap (M : ArithModel) (lo hi : Curve) (v : Float64Val) : Float64Val :=
  let below := boundaryValueShifted M lo.1 lo.2 v (-1)
  let above := boundaryValueShifted M hi.1 hi.2 v 1
  if below = .negInf then .negInf else M.sub_rn below above

inductive IsSliverLeft (M : ArithModel) (lo hi : Curve) (tol : Float64Val) :
    Float64Val → Float64Val → Float64Val → List (Float64Val × Float64Val) → Float64Val → Prop
  | stop {w a b} (h : ¬ (fle (coverGap M lo hi a) tol ∧ flt a b)) :
      IsSliverLeft M lo hi tol w a b [] a
  | step {w a b rest aOut} (h : fle (coverGap M lo hi a) tol ∧ flt a b)
      (hrest : IsSliverLeft M lo hi tol (M.mul_rn w (toFloat M 8)) (pyMin (M.add_rn a w) b) b
        rest aOut) :
      IsSliverLeft M lo hi tol w a b ((a, pyMin (M.add_rn a w) b) :: rest) aOut

inductive IsSliverRight (M : ArithModel) (lo hi : Curve) (tol : Float64Val) :
    Float64Val → Float64Val → Float64Val → List (Float64Val × Float64Val) → Float64Val → Prop
  | stop {w a b} (h : ¬ (fle (coverGap M lo hi b) tol ∧ flt a b)) :
      IsSliverRight M lo hi tol w a b [] b
  | step {w a b rest bOut} (h : fle (coverGap M lo hi b) tol ∧ flt a b)
      (hrest : IsSliverRight M lo hi tol (M.mul_rn w (toFloat M 8)) a (pyMax (M.sub_rn b w) a)
        rest bOut) :
      IsSliverRight M lo hi tol w a b ((pyMax (M.sub_rn b w) a, b) :: rest) bOut

def IsCoverIntervalSlivers (M : ArithModel) (i j kind : ℕ) (a b : Float64Val)
    (lower upper : List Curve) (sliver tol : Float64Val) (out : List Piece) : Prop :=
  ∃ lo hi : Curve,
    let mid := M.div_rn (M.add_rn a b) float64Two
    pickMaxCurve M mid lower = some lo ∧ pickMinCurve M mid upper = some hi ∧
    ((flt tol (coverGap M lo hi a) ∧ flt tol (coverGap M lo hi b) ∧ out = []) ∨
     (¬ (flt tol (coverGap M lo hi a) ∧ flt tol (coverGap M lo hi b)) ∧
      (((fle (coverGap M lo hi mid) float64Zero ∨
         fle (M.sub_rn b a) (M.mul_rn (toFloat M 4) sliver)) ∧
        out = [⟨i, j, kind, a, b, lo, hi, float64Zero, float64One⟩]) ∨
       (¬ (fle (coverGap M lo hi mid) float64Zero ∨
           fle (M.sub_rn b a) (M.mul_rn (toFloat M 4) sliver)) ∧
        ∃ leftSegs rightSegs a' b',
          IsSliverLeft M lo hi tol sliver a b leftSegs a' ∧
          IsSliverRight M lo hi tol sliver a' b rightSegs b' ∧
          (fle b' a' ∨ (flt tol (coverGap M lo hi a') ∧ flt tol (coverGap M lo hi b'))) ∧
          out = (leftSegs ++ rightSegs).map fun s =>
            ⟨i, j, kind, s.1, s.2, lo, hi, float64Zero, float64One⟩))))

def adjPairs : List Float64Val → List (Float64Val × Float64Val)
  | a :: b :: rest => (a, b) :: adjPairs (b :: rest)
  | _ => []

def markIntervals : List Float64Val → List (Float64Val × Float64Val)
  | [m] => [(m, m)]
  | ms => adjPairs ms

def IsSortedUnique (raw sorted : List Float64Val) : Prop :=
  sorted.Pairwise flt ∧ ∀ v, v ∈ sorted ↔ v ∈ raw

structure CoversSites where
  (asinLo asinHi atan2 acosR asinZ cosLim sinLim hypotLo hypotHi hypotXLo hypotXHi : ℕ)

def IsOriginPieces (M : ArithModel) (L : ArithLibsV5) (cs : CoversSites)
    (i j : ℕ) (xA xB outer r2 z2 : Float64Val) (out : List Piece) : Prop :=
  let lo := M.sub_rn (libValue M (L.asin cs.asinLo) xA) (inflate M)
  let hi := M.add_rn (libValue M (L.asin cs.asinHi) xB) (inflate M)
  let rawMarks := [lo, hi, libValue2 M (L.atan2 cs.atan2) z2 r2] ++
    (if flt r2 outer then [libValue M (L.acos cs.acosR) (M.div_rn r2 outer)] else []) ++
    (if flt z2 outer then [libValue M (L.asin cs.asinZ) (M.div_rn z2 outer)] else [])
  ∃ marks : List Float64Val,
    IsSortedUnique (rawMarks.filter fun e => decide (fle lo e ∧ fle e hi)) marks ∧
    out = (adjPairs marks).map fun (e0, e1) =>
      let mid := M.div_rn (M.add_rn e0 e1) float64Two
      let c0 : Float64Val × Curve := (outer, (0, outer))
      let c3 : Float64Val × Curve := (M.div_rn r2 (libValue M (L.cos cs.cosLim) mid), (3, r2))
      let c4 : Float64Val × Curve :=
        (if flt float64Zero mid then M.div_rn z2 (libValue M (L.sin cs.sinLim) mid) else .posInf,
          (4, z2))
      let best1 := if flt c3.1 c0.1 then c3 else c0
      let best := if flt c4.1 best1.1 then c4 else best1
      ⟨i, j, 2, e0, e1, (0, float64Zero),
        (best.2.1, M.mul_rn best.2.2 (oneAddInflate M)), float64Zero, float64One⟩

def InCoverRange (M : ArithModel) (v : Float64Val) : Prop :=
  floatEq v float64Zero ∨ (fle (toFloat M (1 / 10 ^ 12)) v.abs ∧ fle v.abs (toFloat M (10 ^ 12)))

def searchSortedLeft {n : ℕ} (a : Fin n → Float64Val) (v : Float64Val) : ℕ :=
  (List.finRange n).findIdx fun k => decide (¬ flt (a k) v)

def IsCellPieces (M : ArithModel) (L : ArithLibsV5) (cs : CoversSites) {nT nX : ℕ}
    (sm : StateMesh nT nX) (box : CellBox) (i : Fin nT) (j : Fin nX) (out : List Piece) : Prop :=
  let inner := M.mul_rn (sm.rKnots M i.castSucc) (oneSubInflate M)
  let outer := M.mul_rn (sm.rKnots M i.succ) (oneAddInflate M)
  let xA := sm.xKnots j.castSucc; let xB := sm.xKnots j.succ
  let sinA := M.sqrt_rn (M.mul_rn (M.sub_rn float64One xA) (M.add_rn float64One xA))
  let sinB := M.sqrt_rn (M.mul_rn (M.sub_rn float64One xB) (M.add_rn float64One xB))
  let sumBox := M.add_rn box.r2 box.z2
  fle outer (M.mul_rn (toFloat M 200) sumBox) ∧
  if i.val = 0 ∧ floatEq box.r1 float64Zero ∧ floatEq box.z1 float64Zero then
    IsOriginPieces M L cs i.val j.val xA xB outer box.r2 box.z2 out
  else
    let kind := if flt (M.add_rn xA xB) (toFloat M (L.powHost pySite 2 (1 / 2))) then 0 else 1
    let lowerBase : List Curve :=
      if kind = 0 then [(0, box.r1), (1, M.mul_rn (M.div_rn sinB xB) (oneSubInflate M))]
      else [(0, box.z1), (1, M.mul_rn (M.div_rn xA sinA) (oneSubInflate M))]
    let lower := lowerBase ++ (if flt float64Zero inner then [(2, inner)] else [])
    let upper : List Curve :=
      if kind = 0 then [(0, box.r2), (2, outer)] ++
        (if flt float64Zero xA then [(1, M.mul_rn (M.div_rn sinA xA) (oneAddInflate M))] else [])
      else [(0, box.z2), (2, outer)] ++
        (if flt float64Zero sinB then [(1, M.mul_rn (M.div_rn xB sinB) (oneAddInflate M))] else [])
    let vStart := if kind = 0 then pyMax box.z1 (M.mul_rn (M.mul_rn inner xA) (oneSubInflate M))
      else pyMax box.r1 (M.mul_rn (M.mul_rn inner sinB) (oneSubInflate M))
    let vEnd := if kind = 0 then pyMin box.z2 (M.mul_rn (M.mul_rn outer xB) (oneAddInflate M))
      else pyMin box.r2 (M.mul_rn (M.mul_rn outer sinA) (oneAddInflate M))
    (if kind = 0 then fle xB (toFloat M (87 / 100)) else fle (toFloat M (1 / 2)) xA) ∧
    ((flt vEnd vStart ∧ out = []) ∨
     (¬ flt vEnd vStart ∧
      let curves := lower ++ upper
      let rawMarks := [vStart, vEnd] ++
        (if flt vStart inner ∧ flt inner vEnd then [inner] else []) ++
        curves.flatMap fun f => curves.filterMap fun g =>
          if f.1 < g.1 then
            match boundaryCrossing M f g with
            | some meet => if flt vStart meet ∧ flt meet vEnd then some meet else none
            | none => none
          else none
      let sliver := M.mul_rn (toFloat M (1 / 10 ^ 10)) sumBox
      let tol := M.mul_rn (toFloat M (1 / 10 ^ 13)) sumBox
      ∃ marks : List Float64Val, IsSortedUnique rawMarks marks ∧
        ∃ chunks : List (List Piece), ∃ hch : chunks.length = (markIntervals marks).length,
          (∀ idx (hidx : idx < (markIntervals marks).length),
            let iv := (markIntervals marks)[idx]'hidx
            IsCoverIntervalSlivers M i.val j.val kind iv.1 iv.2 lower upper sliver tol
              (chunks[idx]'(hch.symm ▸ hidx))) ∧
          out = chunks.flatten))

def IsPieces (M : ArithModel) (L : ArithLibsV5) (cs : CoversSites) {nT nX : ℕ}
    (sm : StateMesh nT nX) (box : CellBox) (out : List Piece) : Prop :=
  (∀ v ∈ [box.r1, box.r2, box.z1, box.z2], InCoverRange M v) ∧
  (∀ k : Fin nT, InCoverRange M (sm.rKnots M k.castSucc)) ∧
  (∀ j : Fin (nX + 1), InCoverRange M (sm.xKnots j) ∧
    InCoverRange M (M.sub_rn float64One (sm.xKnots j))) ∧
  let rLo := M.mul_rn (libValue2 M (L.hypot cs.hypotLo) box.r1 box.z1) (oneSubInflate M)
  let rHi := M.mul_rn (libValue2 M (L.hypot cs.hypotHi) box.r2 box.z2) (oneAddInflate M)
  let xLo := M.mul_rn (M.div_rn box.z1 (libValue2 M (L.hypot cs.hypotXLo) box.r2 box.z1))
    (oneSubInflate M)
  let xHi := M.mul_rn (M.div_rn box.z2 (libValue2 M (L.hypot cs.hypotXHi) box.r1 box.z2))
    (oneAddInflate M)
  ∃ hnT : 1 ≤ nT, flt rHi (sm.rKnots M ⟨nT - 1, by omega⟩) ∧
    let iLo := Nat.sub (searchSortedLeft (sm.rKnots M) rLo) 1
    let iHi := searchSortedLeft (sm.rKnots M) rHi
    let jLo := Nat.sub (searchSortedLeft sm.xKnots xLo) 1
    let jHi := min (searchSortedLeft sm.xKnots xHi) nX
    ∃ cellLists : Fin nT → Fin nX → List Piece,
      (∀ i j, iLo ≤ i.val → i.val < iHi → jLo ≤ j.val → j.val < jHi →
        IsCellPieces M L cs sm box i j (cellLists i j)) ∧
      out = ((List.finRange nT).filter fun i => decide (iLo ≤ i.val ∧ i.val < iHi)).flatMap
        fun i => ((List.finRange nX).filter fun j => decide (jLo ≤ j.val ∧ j.val < jHi)).flatMap
          fun j => cellLists i j

def exactCurveVal (c : Curve) (v : ℝ) : ℝ :=
  if c.1 = 0 then c.2.val
  else if c.1 = 1 then c.2.val * v
  else if c.1 = 2 then Real.sqrt (c.2.val ^ 2 - v ^ 2)
  else if c.1 = 3 then c.2.val / Real.cos v
  else c.2.val / Real.sin v

def polarHiVal (c : Curve) (v : ℝ) : ℝ :=
  if c.1 = 0 then c.2.val * (1 + 10 * u) else exactCurveVal c v

def InExactCell (kind : ℕ) (r1 r2 z1 z2 rIn rOut xA xB v y : ℝ) : Prop :=
  let sinA := Real.sqrt (1 - xA ^ 2); let sinB := Real.sqrt (1 - xB ^ 2)
  0 ≤ v ∧ 0 ≤ y ∧
  r1 ≤ (if kind = 0 then y else v) ∧ (if kind = 0 then y else v) ≤ r2 ∧
  z1 ≤ (if kind = 0 then v else y) ∧ (if kind = 0 then v else y) ≤ z2 ∧
  rIn ^ 2 ≤ v ^ 2 + y ^ 2 ∧ v ^ 2 + y ^ 2 ≤ rOut ^ 2 ∧
  (if kind = 0 then xA * y ≤ sinA * v ∧ sinB * v ≤ xB * y
   else xA * v ≤ sinA * y ∧ sinB * y ≤ xB * v)

def NeededInterval (kind : ℕ) (box : CellBox) (rIn rOut xA xB a b : ℝ) : Prop :=
  ∃ v0 y0 : ℝ, a ≤ v0 ∧ v0 ≤ b ∧
    InExactCell kind box.r1.val box.r2.val box.z1.val box.z2.val rIn rOut xA xB v0 y0

def pieceExactMap (p : Piece) (s1 s2 : ℝ) : ℝ × ℝ :=
  let v := (p.a.val + p.b.val) / 2 + s1 * ((p.b.val - p.a.val) / 2)
  let y := (p.u1.val + p.u2.val) / 2 + s2 * ((p.u2.val - p.u1.val) / 2)
  if p.kind = 2 then
    let R := polarHiVal p.hi v * y; (R * Real.cos v, R * Real.sin v)
  else
    let lo := exactCurveVal p.lo v; let hi := exactCurveVal p.hi v
    let w := lo + (hi - lo) * y
    if p.kind = 0 then (w, v) else (v, w)

def chebyshevZeroExact (m k : ℕ) : ℝ := Real.cos (Real.pi * ((k : ℝ) + 1 / 2) / (m : ℝ))

def chebyshevZeros (M : ArithModel) (L : ArithLibsV5) (site m k : ℕ) : Float64Val :=
  let arg := M.div_rn (M.mul_rn (toFloat M piDouble)
    (M.add_rn (toFloat M (k : ℝ)) (toFloat M (1 / 2)))) (toFloat M (m : ℝ))
  libValue M (L.cos site) arg

structure ParamMapSites where
  (cosSite sinSite : ℕ)

def paramMap (M : ArithModel) (L : ArithLibsV5) (ps : ParamMapSites)
    (p : Piece) (s1 s2 : Float64Val) :
    Float64Val × Float64Val × Float64Val × Float64Val × Float64Val × Bool :=
  let outer := M.add_rn (M.mul_rn s1 (L.divCardScalar (M.sub_rn p.b p.a) float64Two))
    (L.divCardScalar (M.add_rn p.b p.a) float64Two)
  let inner := M.add_rn (M.mul_rn s2 (L.divCardScalar (M.sub_rn p.u2 p.u1) float64Two))
    (L.divCardScalar (M.add_rn p.u2 p.u1) float64Two)
  let polar := decide (p.kind = 2)
  let cos := libValue M (L.cosCard ps.cosSite) outer
  let sin := libValue M (L.sinCard ps.sinSite) outer
  let const (a : Float64Val) := M.add_rn (M.mul_rn outer float64Zero) a
  let curve (c : Curve) :=
    if c.1 = 0 then const c.2
    else if c.1 = 1 then M.mul_rn outer c.2
    else if c.1 = 2 then M.sqrt_rn (M.sub_rn (const (M.mul_rn c.2 c.2)) (M.mul_rn outer outer))
    else if c.1 = 3 then M.mul_rn (L.divScalarCard float64One cos) c.2
    else M.mul_rn (L.divScalarCard float64One sin) c.2
  let lo := curve p.lo; let hi := curve p.hi
  let w := M.add_rn lo (M.mul_rn (M.sub_rn hi lo) inner)
  let rho := if polar then M.mul_rn w cos else if p.kind = 0 then w else outer
  let z := if polar then M.mul_rn w sin else if p.kind = 0 then outer else w
  let r := if polar then w else M.sqrt_rn (M.add_rn (M.mul_rn rho rho) (M.mul_rn z z))
  (rho, z, r, cos, sin, polar)

def nodeXQ (M : ArithModel) (rho z r cosT sinT : Float64Val) (polar : Bool) : Float64Val × Float64Val :=
  if polar then (sinT, cosT) else (M.div_rn z r, M.div_rn rho r)

def localCoordinates (M : ArithModel) (L : ArithLibsV5) {nT nX : ℕ}
    (sm : StateMesh nT nX) (i : Fin nT) (j : Fin nX) (r x : Float64Val) : Float64Val × Float64Val :=
  let xi :=
    if fle (sm.tKnots i.succ) (toFloat M (1 / 2)) then
      let t := M.div_rn r (M.add_rn r sm.L0)
      M.sub_rn (L.divCardScalar (M.sub_rn t (sm.tKnots i.castSucc)) (sm.halfT M i)) float64One
    else
      let s := L.divScalarCard sm.L0 (M.add_rn r sm.L0)
      M.sub_rn float64One (L.divCardScalar (M.sub_rn s (sm.sKnots M i.succ)) (sm.halfT M i))
  let eta := M.sub_rn (L.divCardScalar (M.sub_rn x (sm.xKnots j.castSucc)) (sm.halfX M j)) float64One
  (xi, eta)

structure CellModelRec (h nT nX : ℕ) where
  idx : Fin h → ℕ
  powers : Fin h → Fin 24 → Fin 4 → Float64Val
  coef : Fin h → Fin 24 → Fin nT → Fin nX → CF
  err : Fin h → Fin 24 → Float64Val
  err1 : Fin h → Fin 24 → Float64Val
  deg : Fin h → Fin 24 → Fin 2 → Float64Val

def CellModelRec.counted {h nT nX : ℕ} (rec : CellModelRec h nT nX) (M : ArithModel)
    (r : Fin h) (c : Fin 24) (a : Fin nT) (b : Fin nX) : Prop :=
  fle (toFloat M (a.val : ℝ)) (rec.deg r c 0) ∧ fle (toFloat M (b.val : ℝ)) (rec.deg r c 1)

def clampErr (M : ArithModel) (floorPow : ℕ) (v : Float64Val) : Float64Val :=
  if flt float64Zero v then clampMin v (toFloat M (1 / 10 ^ floorPow)) else v

def CellModelRec.Valid {h nT nX : ℕ} (rec : CellModelRec h nT nX) (M : ArithModel) (i : ℕ) : Prop :=
  0 < nT ∧ 0 < nX ∧ (∀ r c a b, (rec.coef r c a b).IsFin) ∧
  (∀ r c, (rec.err r c).IsFin ∧ fle float64Zero (rec.err r c) ∧ (rec.err1 r c).IsFin) ∧
  (∀ r c k, (rec.powers r c k).IsFin ∧ fle (rec.powers r c k).abs (toFloat M 2000) ∧
    floatEq (M.mul_rn (rec.powers r c k) float64Two)
      (toFloat M (rintEven (M.mul_rn (rec.powers r c k) float64Two).val))) ∧
  (∀ r c (k : Fin 3), floatEq (rec.powers r c k.castSucc)
    (toFloat M (rintEven (rec.powers r c k.castSucc).val))) ∧
  (∀ r c, fle float64Zero (rec.powers r c 2) ∧ fle float64Zero (rec.powers r c 3)) ∧
  (i = 0 → ∀ r c, fle float64Zero (rec.powers r c 0)) ∧
  (∀ r c, fle (M.add_rn (M.add_rn (M.add_rn (rec.powers r c 0).abs (rec.powers r c 1).abs)
    (rec.powers r c 2)) (M.mul_rn float64Two (rec.powers r c 3))) (toFloat M 147)) ∧
  (∀ r c a b, ¬ rec.counted M r c a b →
    floatEq (rec.coef r c a b).1 float64Zero ∧ floatEq (rec.coef r c a b).2 float64Zero) ∧
  (∀ r c,
    let ec := clampErr M 200 (rec.err r c); let e1c := clampErr M 220 (rec.err1 r c)
    fle (M.mul_rn (M.mul_rn e1c (M.add_rn (rec.deg r c 0) float64One))
      (M.add_rn (rec.deg r c 1) float64One))
      (M.mul_rn ec (M.add_rn float64One (toFloat M (1 / 10 ^ 12)))))

structure PrepareSites where
  (absSite sqTSite sqXSite : ℕ)
  sumSite : Fin 24 → ℕ

structure PreparedCellModel (h nT nX : ℕ) where
  (rt rx : Float64Val)
  (upper upperDe : Fin h → Fin 24 → Fin nT → Fin nX → Float64Val)
  al : Fin h → Fin 24 → Float64Val

def IsPreparedCellModel (M : ArithModel) (L : ArithLibsV5) (ps : PrepareSites)
    {nTm nXm h nT nX : ℕ} (sm : StateMesh nTm nXm) (i : Fin nTm) (j : Fin nXm)
    (rec : CellModelRec h nT nX) (prep : PreparedCellModel h nT nX) : Prop :=
  ∃ hnt : 0 < nT, ∃ hnx : 0 < nX,
    let far := if fle (sm.tKnots i.succ) (toFloat M (1 / 2)) then
        pyMax (sm.tKnots i.castSucc) (sm.tKnots i.succ)
      else pyMax (sm.sKnots M i.castSucc) (sm.sKnots M i.succ)
    prep.rt = M.div_rn far (sm.halfT M i) ∧
    prep.rx = M.div_rn (sm.xKnots j.succ) (sm.halfX M j) ∧
    (∀ r c a b,
      let z := rec.coef r c a b; let nz := truthy z.1 ∨ truthy z.2
      prep.upper r c a b =
        M.mul_rn (if nz then clampMin (cabs M L ps.absSite z) (toFloat M (1 / 10 ^ 200))
          else float64Zero) (M.add_rn float64One (toFloat M (1 / 10 ^ 15)))) ∧
    (∀ r c a b, prep.upperDe r c a b = M.add_rn (prep.upper r c a b)
      (if rec.counted M r c a b then clampErr M 220 (rec.err1 r c) else float64Zero)) ∧
    (∀ r c,
      let term (p : Fin (nT * nX)) : Float64Val :=
        let a : Fin nT := ⟨p.val / nX, Nat.div_lt_of_lt_mul (mul_comm nT nX ▸ p.isLt)⟩
        let b : Fin nX := ⟨p.val % nX, Nat.mod_lt _ hnx⟩
        let k2 := libValue M (fun y => L.powIntCard ps.sqTSite y 2) (toFloat M (a.val : ℝ))
        let l2 := libValue M (fun y => L.powIntCard ps.sqXSite y 2) (toFloat M (b.val : ℝ))
        let growth := M.add_rn
          (M.add_rn (toFloat M (1 / 10 ^ 12))
            (M.mul_rn (M.mul_rn (toFloat M (1 / 10 ^ 14)) (M.add_rn prep.rt float64Two)) k2))
          (M.mul_rn (M.mul_rn (toFloat M (1 / 10 ^ 14)) (M.add_rn prep.rx float64Two)) l2)
        M.mul_rn (prep.upper r c a b) growth
      let allowance := M.add_rn (clampErr M 200 (rec.err r c))
        (L.reduceSumCard (ps.sumSite c) (Nat.mul_pos hnt hnx) term)
      prep.al r c = M.mul_rn (clampMin allowance (toFloat M (1 / 10 ^ 100)))
        (M.add_rn float64One (toFloat M (1 / 10 ^ 12))))

structure AmplitudesSites where
  (matRe matIm expoSite spreadSite : Fin 24 → ℕ)
  (sqL0t sqRcs logD logT logS logQ expCard modX : ℕ)

structure AmplitudesOut (h : ℕ) where
  (X0 X : Fin h → Fin 24 → CF)
  (t s : Float64Val)
  logs : Fin 4 → Float64Val
  (expo spread prefactor modX scaled bound : Fin h → Fin 24 → Float64Val)

def amplitudesBound (M : ArithModel) (scaled modX : Float64Val) (tiny : Bool) : Float64Val :=
  let t1 := M.mul_rn scaled (M.add_rn float64One (toFloat M (1 / 10 ^ 11)))
  let t2 := M.mul_rn (toFloat M (1 / 10 ^ 11)) modX
  let t3 := if tiny then M.mul_rn float64Two (M.add_rn modX scaled) else float64Zero
  M.add_rn (M.add_rn t1 t2) t3

def IsAmplitudes (M : ArithModel) (L : ArithLibsV5) (as : AmplitudesSites)
    {nTm nXm h nT nX : ℕ} (sm : StateMesh nTm nXm) (i : Fin nTm) (j : Fin nXm)
    (rec : CellModelRec h nT nX) (prep : PreparedCellModel h nT nX)
    (r x Q : Float64Val) (out : AmplitudesOut h) : Prop :=
  ∃ hnt : 0 < nT, ∃ hnx : 0 < nX,
    let (xi, eta) := localCoordinates M L sm i j r x
    flt xi.abs (M.add_rn float64One (toFloat M (1 / 10 ^ 7))) ∧
    flt eta.abs (M.add_rn float64One (toFloat M (1 / 10 ^ 7))) ∧
    let basis (p : Fin (nT * nX)) : Float64Val :=
      M.mul_rn (chebyshevValues M xi (p.val / nX)) (chebyshevValues M eta (p.val % nX))
    let coefAt (rv : Fin h) (c : Fin 24) (p : Fin (nT * nX)) : CF :=
      rec.coef rv c ⟨p.val / nX, Nat.div_lt_of_lt_mul (mul_comm nT nX ▸ p.isLt)⟩
        ⟨p.val % nX, Nat.mod_lt _ hnx⟩
    (∀ rv c, out.X0 rv c =
      (L.matmulRealEntry (as.matRe c) (Nat.mul_pos hnt hnx) basis (fun p => (coefAt rv c p).1),
       L.matmulRealEntry (as.matIm c) (Nat.mul_pos hnt hnx) basis (fun p => (coefAt rv c p).2))) ∧
    out.t = M.div_rn r (M.add_rn r sm.L0) ∧
    out.s = L.divScalarCard sm.L0 (M.add_rn r sm.L0) ∧
    (let dVal := M.add_rn
       (libValue M (fun y => L.powIntCard as.sqL0t y 2) (M.mul_rn sm.L0 out.t))
       (libValue M (fun y => L.powIntCard as.sqRcs y 2) (M.mul_rn sm.rc out.s))
     out.logs 0 = libValue M (L.log as.logT) out.t ∧
     out.logs 1 = libValue M (L.log as.logS) out.s ∧
     out.logs 2 = (libValue M (L.log as.logD) dVal).neg ∧
     out.logs 3 = M.mul_rn float64Two
       (libValue M (L.log as.logQ) (clampMin Q (toFloat M (1 / 10 ^ 300))))) ∧
    (∀ rv c,
      let tiny := flt (out.expo rv c) (toFloat M (-230))
      out.expo rv c = L.matmulRealEntry (as.expoSite c) (by decide) out.logs (rec.powers rv c) ∧
      out.spread rv c = L.matmulRealEntry (as.spreadSite c) (by decide)
        (fun k => (out.logs k).abs) (fun k => (rec.powers rv c k).abs) ∧
      (¬ tiny → fle (out.spread rv c) (toFloat M 2000)) ∧
      fle (out.expo rv c) (toFloat M 230) ∧
      out.prefactor rv c =
        libValue M (L.expCard as.expCard) (clampMin (out.expo rv c) (toFloat M (-230))) ∧
      out.X rv c = (M.mul_rn (out.X0 rv c).1 (out.prefactor rv c),
                    M.mul_rn (out.X0 rv c).2 (out.prefactor rv c)) ∧
      out.modX rv c = clampMin (cabs M L as.modX (out.X rv c)) (toFloat M (1 / 10 ^ 140)) ∧
      out.scaled rv c = clampMin (M.mul_rn (out.prefactor rv c) (prep.al rv c))
        (toFloat M (1 / 10 ^ 140)) ∧
      out.bound rv c = amplitudesBound M (out.scaled rv c) (out.modX rv c) (decide tiny))

private lemma add_rn_fin (M : ArithModel) {a b : ℝ} (ha : IsFloat64 a) (hb : IsFloat64 b) :
    M.add_rn (.finite a ha) (.finite b hb) = toFloat M (a + b) := by rw [M.add_rn_eq]; rfl
private lemma sub_rn_fin (M : ArithModel) {a b : ℝ} (ha : IsFloat64 a) (hb : IsFloat64 b) :
    M.sub_rn (.finite a ha) (.finite b hb) = toFloat M (a - b) := by
  rw [M.sub_rn_eq]; change toFloat M (a + -b) = toFloat M (a - b); rw [← sub_eq_add_neg]
private lemma mul_rn_fin (M : ArithModel) {a b : ℝ} (ha : IsFloat64 a) (hb : IsFloat64 b) :
    M.mul_rn (.finite a ha) (.finite b hb) = toFloat M (a * b) := by rw [M.mul_rn_eq]; rfl
private lemma isFloat64_two : IsFloat64 (2 : ℝ) := by
  simpa using RoundingBallsAux.isFloat64_zpow 1 (by norm_num) (by norm_num)
private lemma isFloat64_neg_one : IsFloat64 (-1 : ℝ) :=
  ⟨⟨-1, 0, by norm_num, by norm_num, by norm_num⟩, by simpa using RoundingBallsAux.isFloat64_one.2⟩
private lemma isFloat64_ten : IsFloat64 (10 : ℝ) :=
  ⟨⟨10, 0, by norm_num, by norm_num, by norm_num⟩, (by norm_num : |(10 : ℝ)| ≤ |(2 : ℝ) ^ (4 : ℤ)|).trans
    (RoundingBallsAux.isFloat64_zpow 4 (by norm_num) (by norm_num)).2⟩
private lemma mul_rn_zero_fin (M : ArithModel) {y : Float64Val} (hy : y.IsFin) :
    M.mul_rn float64Zero y = float64Zero := by
  cases y with
  | finite v hv =>
    change M.mul_rn (.finite 0 RoundingBallsAux.isFloat64_zero) (.finite v hv) = float64Zero
    rw [mul_rn_fin M RoundingBallsAux.isFloat64_zero hv]
    simp [toFloat_of_mem M RoundingBallsAux.isFloat64_zero, float64Zero]
  | _ => cases hy
private lemma add_rn_zero_zero (M : ArithModel) : M.add_rn float64Zero float64Zero = float64Zero := by
  change M.add_rn (.finite 0 RoundingBallsAux.isFloat64_zero) (.finite 0 RoundingBallsAux.isFloat64_zero) = float64Zero
  rw [add_rn_fin M RoundingBallsAux.isFloat64_zero RoundingBallsAux.isFloat64_zero]
  simp [toFloat_of_mem M RoundingBallsAux.isFloat64_zero, float64Zero]
private lemma add_rn_zero_one (M : ArithModel) : M.add_rn float64Zero float64One = float64One := by
  change M.add_rn (.finite 0 RoundingBallsAux.isFloat64_zero) (.finite 1 RoundingBallsAux.isFloat64_one) = float64One
  rw [add_rn_fin M RoundingBallsAux.isFloat64_zero RoundingBallsAux.isFloat64_one]
  simp [toFloat_of_mem M RoundingBallsAux.isFloat64_one, float64One]
private lemma toFloat_Ico01 (M : ArithModel) {x : ℝ} (h0 : 0 ≤ x) (hhi : x ≤ 1 / 2) :
    ∃ c hc, toFloat M x = .finite c hc ∧ 0 ≤ c ∧ c < 1 := by
  have hlt : M.rn x < 1 := by
    by_contra h; push Not at h; have h1 := M.rn_nearest x (1 / 2) isFloat64_half.1
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at h1; linarith
  have hnn : 0 ≤ M.rn x := by
    by_contra h; push Not at h; have h1 := M.rn_nearest x 0 RoundingBallsAux.isFloat64_zero.1
    rw [abs_of_neg (by linarith), abs_of_nonpos (by linarith)] at h1; linarith
  have hmax : |M.rn x| ≤ omegaMax := by
    rw [abs_of_nonneg hnn]
    exact hlt.le.trans (by simpa [abs_of_nonneg zero_le_one] using RoundingBallsAux.isFloat64_one.2)
  exact ⟨M.rn x, ⟨M.rn_mem x, hmax⟩, by unfold toFloat roundRNVal; exact dif_pos hmax, hnn, hlt⟩
private lemma le_two_pow_1000 {x : ℝ} (hx : x ≤ 2048) : x ≤ (2 : ℝ) ^ (1000 : ℤ) :=
  hx.trans ((by norm_num : (2048 : ℝ) = (2 : ℝ) ^ (11 : ℤ)) ▸
    zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (11 : ℤ) ≤ 1000))
private lemma flt_zero_toFloat_ge2 (M : ArithModel) {x : ℝ} (hlo : 2 ≤ x) (hhi : x ≤ 2048) :
    flt float64Zero (toFloat M x) := by
  have hhi' := le_two_pow_1000 hhi
  have hB := RoundingBallsAux.isFloat64_zpow 1000 (by norm_num) (by norm_num)
  have hge : 2 ≤ M.rn x := le_rn_of_mem M isFloat64_two.1 hlo
  have hle : M.rn x ≤ (2 : ℝ) ^ (1000 : ℤ) := by
    by_contra h; push Not at h; have h1 := M.rn_nearest x ((2 : ℝ) ^ (1000 : ℤ)) hB.1
    rw [abs_of_pos (sub_pos.mpr (lt_of_le_of_lt hhi' h)), abs_of_nonneg (sub_nonneg.mpr hhi')] at h1; linarith
  have hmax : |M.rn x| ≤ omegaMax := by
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ M.rn x)]
    exact hle.trans (by simpa [abs_of_nonneg (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) 1000)] using hB.2)
  unfold toFloat roundRNVal; rw [dif_pos hmax]; show (0 : ℝ) < M.rn x; linarith

example (M : ArithModel) : (⟨.finite 10 isFloat64_ten, .finite 10 isFloat64_ten, float64One, 3,
    ![float64Zero, float64One], ![float64Zero, float64One]⟩ : StateMesh 1 1).Valid M := by
  have hhalf : M.div_rn (M.sub_rn float64One float64Zero) float64Two = .finite (1 / 2) isFloat64_half := by
    change M.div_rn (M.sub_rn (.finite 1 RoundingBallsAux.isFloat64_one) (.finite 0 RoundingBallsAux.isFloat64_zero))
      (.finite 2 isFloat64_two) = .finite (1 / 2) isFloat64_half
    rw [sub_rn_fin M RoundingBallsAux.isFloat64_one RoundingBallsAux.isFloat64_zero, show (1 : ℝ) - 0 = 1 by ring,
      toFloat_of_mem M RoundingBallsAux.isFloat64_one, M.div_rn_fin _ _ _ _ (by norm_num)]
    exact toFloat_of_mem M isFloat64_half
  have hlt : ¬ fle (toFloat M (1 / 2)) float64Zero := by
    rw [toFloat_of_mem M isFloat64_half]; simp [fle, flt, float64Zero]
  refine ⟨by norm_num, by norm_num, trivial, trivial, trivial,
    fun i => by fin_cases i <;> trivial, fun j => by fin_cases j <;> trivial,
    by simp [floatEq, float64Zero], by simp [floatEq, float64One], by simp [floatEq, float64Zero], by simp [floatEq, float64One],
    fun i => by fin_cases i; change flt float64Zero (if fle (toFloat M (1 / 2)) float64Zero then _ else
      M.div_rn (M.sub_rn float64One float64Zero) float64Two); rw [if_neg hlt, hhalf]; show (0 : ℝ) < 1 / 2; norm_num,
    fun j => by fin_cases j; change flt float64Zero (M.div_rn (M.sub_rn float64One float64Zero) float64Two); rw [hhalf]; show (0 : ℝ) < 1 / 2; norm_num⟩

example : NeededInterval 0 ⟨float64One, float64Two, float64Zero, float64One⟩ 1 2 0 (1 / 2) 0 1 :=
  ⟨0, 1, le_rfl, zero_le_one, by simp [InExactCell, float64One, float64Two, float64Zero, Float64Val.val]⟩

example (M : ArithModel) :
    IsSliverLeft M (0, float64One) (0, float64Two) float64Zero float64One float64Zero float64One [(float64Zero, float64One)] float64One ∧
    IsSliverRight M (0, float64One) (0, float64Two) float64Zero float64One float64One float64One [] float64One ∧
    IsCoverIntervalSlivers M 0 0 0 float64Zero float64One [(0, float64One)] [(0, float64Two)] float64Zero float64Zero
      [⟨0, 0, 0, float64Zero, float64One, (0, float64One), (0, float64Two), float64Zero, float64One⟩] := by
  have h12 : M.sub_rn float64One float64Two = .finite (-1) isFloat64_neg_one := by
    change M.sub_rn (.finite 1 RoundingBallsAux.isFloat64_one) (.finite 2 isFloat64_two) = .finite (-1) isFloat64_neg_one
    rw [sub_rn_fin M RoundingBallsAux.isFloat64_one isFloat64_two, show (1 : ℝ) - 2 = -1 by ring]; exact toFloat_of_mem M isFloat64_neg_one
  have hgap : ∀ v, coverGap M (0, float64One) (0, float64Two) v = .finite (-1) isFloat64_neg_one :=
    fun v => by
      simp only [coverGap, boundaryValueShifted, boundaryValue, show (0 : ℕ) < 2 by norm_num, ↓reduceIte]
      rw [if_neg (by simp [float64One]), h12]
  have hmin : pyMin (M.add_rn float64Zero float64One) float64One = float64One := by
    rw [add_rn_zero_one M]; simp [pyMin, flt, float64One]
  refine ⟨?_, IsSliverRight.stop (by simp [flt, float64One]),
    ⟨(0, float64One), (0, float64Two), rfl, rfl, Or.inr ⟨fun h => by rw [hgap] at h; simp [flt, float64Zero] at h; linarith,
      Or.inl ⟨Or.inl (by rw [hgap]; simp [fle, flt, float64Zero]), rfl⟩⟩⟩⟩
  have hs := IsSliverLeft.step (M := M) (lo := (0, float64One)) (hi := (0, float64Two))
    (tol := float64Zero) (w := float64One) (a := float64Zero) (b := float64One)
    ⟨Or.inl (by rw [hgap]; simp [flt, float64Zero]), by simp [flt, float64Zero, float64One]⟩
    (by rw [hmin]; exact IsSliverLeft.stop (by simp [flt, float64One]))
  rwa [hmin] at hs

example (M : ArithModel) (L : ArithLibsV5) (ps : PrepareSites) {nTm nXm : ℕ}
    (sm : StateMesh nTm nXm) (i : Fin nTm) (j : Fin nXm) :
    let r0 : CellModelRec 1 1 1 := ⟨fun _ => 0, fun _ _ _ => float64Zero, fun _ _ _ _ => (float64One, float64Zero),
      fun _ _ => float64Zero, fun _ _ => float64Zero, fun _ _ _ => float64Zero⟩
    r0.Valid M 0 ∧ ∃ prep, IsPreparedCellModel M L ps sm i j r0 prep := by
  have h00 := mul_rn_zero_fin M (y := float64Two) trivial
  have h0m := mul_rn_zero_fin M (y := float64One) trivial
  have h0a := add_rn_zero_zero M
  have h0r : M.mul_rn float64Zero (M.add_rn float64One (toFloat M (1 / 10 ^ 12))) = float64Zero := by
    have ⟨c, hc, hce, hcnn, hclt⟩ := toFloat_Ico01 M (by positivity : (0 : ℝ) ≤ 1 / 10 ^ 12) (by norm_num)
    apply mul_rn_zero_fin M; rw [hce]
    change (M.add_rn (.finite 1 RoundingBallsAux.isFloat64_one) (.finite c hc)).IsFin
    rw [add_rn_fin M RoundingBallsAux.isFloat64_one hc]
    have hle : M.rn (1 + c) ≤ 2 := by
      by_contra h'; push Not at h'; have := M.rn_nearest (1 + c) 2 isFloat64_two.1
      rw [abs_of_pos (by linarith), abs_of_nonneg (by linarith)] at this; linarith
    have hge : 0 ≤ M.rn (1 + c) := by
      by_contra h'; push Not at h'; have := M.rn_nearest (1 + c) 0 RoundingBallsAux.isFloat64_zero.1
      rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at this; linarith
    have hbd : |M.rn (1 + c)| ≤ omegaMax := by
      rw [abs_of_nonneg hge]
      exact hle.trans (by simpa [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] using isFloat64_two.2)
    unfold toFloat roundRNVal; rw [dif_pos hbd]; trivial
  have hreq0 : floatEq float64Zero (toFloat M (rintEven float64Zero.val : ℝ)) := by
    have hz : rintEven (0 : ℝ) = 0 := by simp [rintEven]
    change floatEq float64Zero (toFloat M (rintEven (0 : ℝ) : ℝ))
    rw [hz]; simp [floatEq, toFloat_of_mem M RoundingBallsAux.isFloat64_zero, float64Zero]
  have h20 : M.mul_rn float64Two float64Zero = float64Zero := by
    change M.mul_rn (.finite 2 isFloat64_two) (.finite 0 RoundingBallsAux.isFloat64_zero) = float64Zero
    rw [mul_rn_fin M isFloat64_two RoundingBallsAux.isFloat64_zero]
    simp [toFloat_of_mem M RoundingBallsAux.isFloat64_zero, float64Zero]
  have habs0 : float64Zero.abs = float64Zero := by simp [Float64Val.abs, float64Zero]
  have hce0 : clampErr M 200 float64Zero = float64Zero := by simp [clampErr, flt, float64Zero]
  have hce1 : clampErr M 220 float64Zero = float64Zero := by simp [clampErr, flt, float64Zero]
  refine ⟨⟨by norm_num, by norm_num, fun _ _ _ _ => ⟨trivial, trivial⟩,
    fun _ _ => ⟨trivial, Or.inr ⟨rfl, by simp [float64Zero]⟩, trivial⟩,
    fun _ _ _ => ⟨trivial, by dsimp only; rw [habs0]; exact Or.inl (flt_zero_toFloat_ge2 M (by norm_num : (2 : ℝ) ≤ 2000) (by norm_num)),
      by dsimp only; rw [h00]; exact hreq0⟩,
    fun _ _ _ => hreq0,
    fun _ _ => ⟨Or.inr ⟨rfl, by simp [float64Zero]⟩, Or.inr ⟨rfl, by simp [float64Zero]⟩⟩,
    fun _ _ _ => Or.inr ⟨rfl, by simp [float64Zero]⟩,
    fun _ _ => by dsimp only; rw [habs0, h0a, h0a, h20, h0a]; exact Or.inl (flt_zero_toFloat_ge2 M (by norm_num : (2 : ℝ) ≤ 147) (by norm_num)),
    fun _ _ a b hnc => by fin_cases a; fin_cases b; exact False.elim (hnc ⟨by simp [toFloat_of_mem M RoundingBallsAux.isFloat64_zero, fle, float64Zero],
      by simp [toFloat_of_mem M RoundingBallsAux.isFloat64_zero, fle, float64Zero]⟩),
    fun _ _ => by dsimp only; rw [hce0, hce1, add_rn_zero_one M, h0m, h0m, h0r]; exact Or.inr ⟨rfl, by simp [float64Zero]⟩⟩, ?_⟩
  let r0 : CellModelRec 1 1 1 := ⟨fun _ => 0, fun _ _ _ => float64Zero, fun _ _ _ _ => (float64One, float64Zero),
    fun _ _ => float64Zero, fun _ _ => float64Zero, fun _ _ _ => float64Zero⟩
  let far := if fle (sm.tKnots i.succ) (toFloat M (1 / 2)) then pyMax (sm.tKnots i.castSucc) (sm.tKnots i.succ)
    else pyMax (sm.sKnots M i.castSucc) (sm.sKnots M i.succ)
  let rt := M.div_rn far (sm.halfT M i)
  let rx := M.div_rn (sm.xKnots j.succ) (sm.halfX M j)
  let up : Fin 1 → Fin 24 → Fin 1 → Fin 1 → Float64Val := fun rv c a b =>
    M.mul_rn (if truthy (r0.coef rv c a b).1 ∨ truthy (r0.coef rv c a b).2 then
      clampMin (cabs M L ps.absSite (r0.coef rv c a b)) (toFloat M (1 / 10 ^ 200)) else float64Zero)
      (M.add_rn float64One (toFloat M (1 / 10 ^ 15)))
  let upDe : Fin 1 → Fin 24 → Fin 1 → Fin 1 → Float64Val := fun rv c a b =>
    M.add_rn (up rv c a b) (if r0.counted M rv c a b then clampErr M 220 (r0.err1 rv c) else float64Zero)
  let al : Fin 1 → Fin 24 → Float64Val := fun rv c =>
    let term (p : Fin (1 * 1)) : Float64Val :=
      let a : Fin 1 := ⟨p.val / 1, Nat.div_lt_of_lt_mul p.isLt⟩
      let b : Fin 1 := ⟨p.val % 1, Nat.mod_lt _ (by norm_num)⟩
      let k2 := libValue M (fun y => L.powIntCard ps.sqTSite y 2) (toFloat M (a.val : ℝ))
      let l2 := libValue M (fun y => L.powIntCard ps.sqXSite y 2) (toFloat M (b.val : ℝ))
      M.mul_rn (up rv c a b) (M.add_rn (M.add_rn (toFloat M (1 / 10 ^ 12))
        (M.mul_rn (M.mul_rn (toFloat M (1 / 10 ^ 14)) (M.add_rn rt float64Two)) k2))
        (M.mul_rn (M.mul_rn (toFloat M (1 / 10 ^ 14)) (M.add_rn rx float64Two)) l2))
    M.mul_rn (clampMin (M.add_rn (clampErr M 200 (r0.err rv c))
      (L.reduceSumCard (ps.sumSite c) (by norm_num) term)) (toFloat M (1 / 10 ^ 100)))
      (M.add_rn float64One (toFloat M (1 / 10 ^ 12)))
  exact ⟨⟨rt, rx, up, upDe, al⟩, by norm_num, by norm_num, rfl, rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl⟩

end
end Rnd3b
end NSOrbit
