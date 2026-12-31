import NSOrbit.Statements.Rnd3bDefsA

open scoped BigOperators Classical
open NSOrbit.Rnd3a NSOrbit.Rnd3b

namespace NSOrbit

namespace Rnd3bA

noncomputable def legendreExact (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => x
  | k + 2 =>
      (((2 * (k + 2) - 1 : ℕ) : ℝ) * x * legendreExact x (k + 1)
        - ((k + 1 : ℕ) : ℝ) * legendreExact x k) / ((k + 2 : ℕ) : ℝ)

def NoUF1000 (x : ℝ) : Prop := x = 0 ∨ (2 : ℝ) ^ (-1000 : ℤ) ≤ |x|

def DotAllFin (M : ArithModel) : DotTree → Prop
  | .prod a b => a.IsFin ∧ b.IsFin ∧ (M.mul_rn a b).IsFin
  | .add t₁ t₂ => DotAllFin M t₁ ∧ DotAllFin M t₂ ∧ (M.add_rn (t₁.evalRN M) (t₂.evalRN M)).IsFin
  | .fma a b t => a.IsFin ∧ b.IsFin ∧ DotAllFin M t ∧ (M.fma_rn a b (t.evalRN M)).IsFin

def InBoxCell {nT nX : ℕ} (sm : StateMesh nT nX) (box : CellBox) (i : Fin nT) (j : Fin nX)
    (rho z : ℝ) : Prop :=
  let rIn := sm.L0.val * (sm.tKnots i.castSucc).val / (1 - (sm.tKnots i.castSucc).val)
  let r2 := rho ^ 2 + z ^ 2
  let r := Real.sqrt r2
  0 ≤ rho ∧ 0 ≤ z ∧
  box.r1.val ≤ rho ∧ rho ≤ box.r2.val ∧
  box.z1.val ≤ z ∧ z ≤ box.z2.val ∧
  rIn ^ 2 ≤ r2 ∧
  (i.val + 1 < nT →
    r2 ≤ (sm.L0.val * (sm.tKnots i.succ).val / (1 - (sm.tKnots i.succ).val)) ^ 2) ∧
  (sm.xKnots j.castSucc).val * r ≤ z ∧ z ≤ (sm.xKnots j.succ).val * r

noncomputable def exactRKnot {nT nX : ℕ} (sm : StateMesh nT nX) (k : Fin nT) : ℝ :=
  sm.L0.val * (sm.tKnots k.castSucc).val / (1 - (sm.tKnots k.castSucc).val)

noncomputable def cellKind (M : ArithModel) (L : ArithLibsV5) {nT nX : ℕ}
    (sm : StateMesh nT nX) (j : Fin nX) : ℕ :=
  if flt (M.add_rn (sm.xKnots j.castSucc) (sm.xKnots j.succ))
      (toFloat M (L.powHost pySite 2 (1 / 2))) then 0 else 1

def CellPiecesDecomp (M : ArithModel) (L : ArithLibsV5) {nT nX : ℕ}
    (sm : StateMesh nT nX) (box : CellBox) (i : Fin nT) (j : Fin nX)
    (marks : List Float64Val) (chunks : List (List Piece)) : Prop :=
  let inner := M.mul_rn (sm.rKnots M i.castSucc) (oneSubInflate M)
  let outer := M.mul_rn (sm.rKnots M i.succ) (oneAddInflate M)
  let xA := sm.xKnots j.castSucc; let xB := sm.xKnots j.succ
  let sinA := M.sqrt_rn (M.mul_rn (M.sub_rn float64One xA) (M.add_rn float64One xA))
  let sinB := M.sqrt_rn (M.mul_rn (M.sub_rn float64One xB) (M.add_rn float64One xB))
  let sumBox := M.add_rn box.r2 box.z2
  let kind := cellKind M L sm j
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
  ¬ flt vEnd vStart ∧
  IsSortedUnique rawMarks marks ∧
  ∃ hch : chunks.length = (markIntervals marks).length,
    ∀ idx (hidx : idx < (markIntervals marks).length),
      let iv := (markIntervals marks)[idx]'hidx
      IsCoverIntervalSlivers M i.val j.val kind iv.1 iv.2 lower upper sliver tol
        (chunks[idx]'(hch.symm ▸ hidx))

noncomputable def cellLowerCurves (M : ArithModel) (L : ArithLibsV5) {nT nX : ℕ}
    (sm : StateMesh nT nX) (box : CellBox) (i : Fin nT) (j : Fin nX) : List Curve :=
  let inner := M.mul_rn (sm.rKnots M i.castSucc) (oneSubInflate M)
  let xA := sm.xKnots j.castSucc; let xB := sm.xKnots j.succ
  let sinA := M.sqrt_rn (M.mul_rn (M.sub_rn float64One xA) (M.add_rn float64One xA))
  let sinB := M.sqrt_rn (M.mul_rn (M.sub_rn float64One xB) (M.add_rn float64One xB))
  let lowerBase : List Curve :=
    if cellKind M L sm j = 0 then [(0, box.r1), (1, M.mul_rn (M.div_rn sinB xB) (oneSubInflate M))]
    else [(0, box.z1), (1, M.mul_rn (M.div_rn xA sinA) (oneSubInflate M))]
  lowerBase ++ (if flt float64Zero inner then [(2, inner)] else [])

noncomputable def cellUpperCurves (M : ArithModel) (L : ArithLibsV5) {nT nX : ℕ}
    (sm : StateMesh nT nX) (box : CellBox) (i : Fin nT) (j : Fin nX) : List Curve :=
  let outer := M.mul_rn (sm.rKnots M i.succ) (oneAddInflate M)
  let xA := sm.xKnots j.castSucc; let xB := sm.xKnots j.succ
  let sinA := M.sqrt_rn (M.mul_rn (M.sub_rn float64One xA) (M.add_rn float64One xA))
  let sinB := M.sqrt_rn (M.mul_rn (M.sub_rn float64One xB) (M.add_rn float64One xB))
  if cellKind M L sm j = 0 then [(0, box.r2), (2, outer)] ++
    (if flt float64Zero xA then [(1, M.mul_rn (M.div_rn sinA xA) (oneAddInflate M))] else [])
  else [(0, box.z2), (2, outer)] ++
    (if flt float64Zero sinB then [(1, M.mul_rn (M.div_rn xB sinB) (oneAddInflate M))] else [])

def IsDyadicU (p : Piece) : Prop :=
  ∃ depth idx : ℕ, depth ≤ 13 ∧ idx < 2 ^ depth ∧
    p.u1.IsFin ∧ p.u2.IsFin ∧
    p.u1.val = (idx : ℝ) / (2 : ℝ) ^ depth ∧
    p.u2.val = ((idx + 1 : ℕ) : ℝ) / (2 : ℝ) ^ depth

def NodeNoUF (M : ArithModel) (L : ArithLibsV5) (ps : ParamMapSites)
    {nT nX : ℕ} (sm : StateMesh nT nX) (i : Fin nT) (j : Fin nX)
    (sqL0t sqRcs : ℕ) (p : Piece) (s1 s2 : Float64Val) : Prop :=
  let ok (z : Float64Val) : Prop := z.IsFin ∧ NoUF1000 z.val
  let dv := M.sub_rn p.b p.a; let sv := M.add_rn p.b p.a
  let hv := L.divCardScalar dv float64Two; let mv := L.divCardScalar sv float64Two
  let outer := M.add_rn (M.mul_rn s1 hv) mv
  let du := M.sub_rn p.u2 p.u1; let su := M.add_rn p.u2 p.u1
  let hu := L.divCardScalar du float64Two; let mu := L.divCardScalar su float64Two
  let inner := M.add_rn (M.mul_rn s2 hu) mu
  let polar := decide (p.kind = 2)
  let cosT := libValue M (L.cosCard ps.cosSite) outer
  let sinT := libValue M (L.sinCard ps.sinSite) outer
  let const (a : Float64Val) := M.add_rn (M.mul_rn outer float64Zero) a
  let curveOk (c : Curve) : Prop :=
    if c.1 = 0 then ok (const c.2)
    else if c.1 = 1 then ok (M.mul_rn outer c.2)
    else if c.1 = 2 then
      let c2 := M.mul_rn c.2 c.2; let o2 := M.mul_rn outer outer
      let rad := M.sub_rn (const c2) o2
      ok c2 ∧ ok o2 ∧ ok rad ∧ ok (M.sqrt_rn rad)
    else if c.1 = 3 then ok (L.divScalarCard float64One cosT) ∧ ok (M.mul_rn (L.divScalarCard float64One cosT) c.2)
    else ok (L.divScalarCard float64One sinT) ∧ ok (M.mul_rn (L.divScalarCard float64One sinT) c.2)
  let curve (c : Curve) :=
    if c.1 = 0 then const c.2
    else if c.1 = 1 then M.mul_rn outer c.2
    else if c.1 = 2 then M.sqrt_rn (M.sub_rn (const (M.mul_rn c.2 c.2)) (M.mul_rn outer outer))
    else if c.1 = 3 then M.mul_rn (L.divScalarCard float64One cosT) c.2
    else M.mul_rn (L.divScalarCard float64One sinT) c.2
  let lo := curve p.lo; let hi := curve p.hi
  let w := M.add_rn lo (M.mul_rn (M.sub_rn hi lo) inner)
  let (rho, z, r, _, _, _) := paramMap M L ps p s1 s2
  let (x, Q) := nodeXQ M rho z r cosT sinT polar
  let rL0 := M.add_rn r sm.L0
  let t := M.div_rn r rL0; let s := L.divScalarCard sm.L0 rL0
  let d1 := libValue M (fun y => L.powIntCard sqL0t y 2) (M.mul_rn sm.L0 t)
  let d2 := libValue M (fun y => L.powIntCard sqRcs y 2) (M.mul_rn sm.rc s)
  let (xi, eta) := localCoordinates M L sm i j r x
  ok dv ∧ ok sv ∧ ok hv ∧ ok mv ∧ ok (M.mul_rn s1 hv) ∧ ok outer ∧
  ok du ∧ ok su ∧ ok hu ∧ ok mu ∧ ok (M.mul_rn s2 hu) ∧ ok inner ∧
  ok cosT ∧ ok sinT ∧ curveOk p.lo ∧ curveOk p.hi ∧
  ok (M.sub_rn hi lo) ∧ ok (M.mul_rn (M.sub_rn hi lo) inner) ∧ ok w ∧
  ok (M.mul_rn rho rho) ∧ ok (M.mul_rn z z) ∧
  ok (M.add_rn (M.mul_rn rho rho) (M.mul_rn z z)) ∧
  ok rho ∧ ok z ∧ ok r ∧ ok x ∧ ok Q ∧
  ok rL0 ∧ ok t ∧ ok s ∧ ok (M.mul_rn sm.L0 t) ∧ ok (M.mul_rn sm.rc s) ∧
  ok d1 ∧ ok d2 ∧ ok (M.add_rn d1 d2) ∧ ok xi ∧ ok eta

noncomputable def ampDVal (M : ArithModel) (L : ArithLibsV5) (as : AmplitudesSites)
    {nTm nXm h : ℕ} (sm : StateMesh nTm nXm) (out : AmplitudesOut h) : Float64Val :=
  M.add_rn
    (libValue M (fun y => L.powIntCard as.sqL0t y 2) (M.mul_rn sm.L0 out.t))
    (libValue M (fun y => L.powIntCard as.sqRcs y 2) (M.mul_rn sm.rc out.s))

noncomputable def exactLocalCoords {nT nX : ℕ} (sm : StateMesh nT nX) (i : Fin nT) (j : Fin nX)
    (r x : ℝ) : ℝ × ℝ :=
  let t0 := (sm.tKnots i.castSucc).val; let t1 := (sm.tKnots i.succ).val
  let x0 := (sm.xKnots j.castSucc).val; let x1 := (sm.xKnots j.succ).val
  let t := r / (r + sm.L0.val)
  ((t - t0) / ((t1 - t0) / 2) - 1, (x - x0) / ((x1 - x0) / 2) - 1)

noncomputable def meshRt (M : ArithModel) {nT nX : ℕ} (sm : StateMesh nT nX) (i : Fin nT) :
    Float64Val :=
  let far := if fle (sm.tKnots i.succ) (toFloat M (1 / 2)) then
      pyMax (sm.tKnots i.castSucc) (sm.tKnots i.succ)
    else pyMax (sm.sKnots M i.castSucc) (sm.sKnots M i.succ)
  M.div_rn far (sm.halfT M i)

noncomputable def meshRx (M : ArithModel) {nT nX : ℕ} (sm : StateMesh nT nX) (j : Fin nX) :
    Float64Val :=
  M.div_rn (sm.xKnots j.succ) (sm.halfX M j)

def NearMeshCell (M : ArithModel) {nT nX : ℕ} (sm : StateMesh nT nX) (i : Fin nT) (j : Fin nX)
    (r x : ℝ) : Prop :=
  let ht := (sm.halfT M i).val; let hx := (sm.halfX M j).val
  let t := r / (r + sm.L0.val); let s := sm.L0.val / (r + sm.L0.val)
  (if fle (sm.tKnots i.succ) (toFloat M (1 / 2)) then
    t ≤ (sm.tKnots i.succ).val * (1 + 1 / 10 ^ 3) ∧ |t - (sm.tKnots i.castSucc).val| ≤ 2.01 * ht
  else
    s ≤ (sm.sKnots M i.castSucc).val * (1 + 1 / 10 ^ 3) ∧
      |s - (sm.sKnots M i.succ).val| ≤ 2.01 * ht) ∧
  x ≤ (sm.xKnots j.succ).val * (1 + 1 / 10 ^ 3) ∧ |x - (sm.xKnots j.castSucc).val| ≤ 2.01 * hx

end Rnd3bA

open Rnd3bA

def RND_250 : Prop :=
  (∀ (k : ℕ) (y : ℝ), 0 ≤ y →
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (c : Fin (k + 1) → E) (A : ℝ),
      0 ≤ A →
      let p : ℝ → E := fun x => ∑ j : Fin (k + 1), ((x : ℂ) ^ j.val) • c j
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖p x‖ ≤ A) →
      (∀ x : ℝ, |x| ≤ 1 + y → ‖p x‖ ≤ chebGrowthC k y * A) ∧
      (∀ x x' : ℝ, |x| ≤ 1 + y → |x'| ≤ 1 + y →
        ‖p x - p x'‖ ≤ (k : ℝ) ^ 2 * chebGrowthC k y * A * |x - x'|)) ∧
  chebGrowthC 100 (4.9 / 10 ^ 7) ≤ 1.0050 ∧
  chebGrowthC 100 (1.94 / 10 ^ 5) ≤ 1.2004 ∧
  chebGrowthC 100 (2 / 10 ^ 5) ≤ 1.21

def RND_251 : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5) (x' : Float64Val) (k : ℕ) (y : ℝ),
    k ≤ 100 → x'.IsFin → 0 ≤ y → y ≤ 2 / 10 ^ 5 → |x'.val| ≤ 1 + y →
    (∀ a b, L.divCardScalar a b = M.mul_rn a (M.div_rn OutsideFactsV2.oneFloat64 b)) →
    let C := chebGrowthC 100 y
    let Tk := chebyshevValues M x' k
    let Pk := legendreValues M L x' k
    Tk.IsFin ∧ Pk.IsFin ∧
    |Tk.val - (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval x'.val| ≤ 1.52 * C ^ 2 * u * (k : ℝ) ^ 2 ∧
    |Pk.val - legendreExact x'.val k| ≤ 4.01 * C ^ 2 * u * (k : ℝ) ^ 2

def RND_252 : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5) (cs : CoversSites) {nT nX : ℕ}
    (sm : StateMesh nT nX) (box : CellBox) (out : List Piece),
    OutsideFactsV5 M L →
    sm.Valid M → 10 ≤ sm.L0.val →
    0 ≤ box.r1.val → box.r1.val < box.r2.val →
    0 ≤ box.z1.val → box.z1.val < box.z2.val →
    box.r2.val - box.r1.val = box.z2.val - box.z1.val →
    IsPieces M L cs sm box out →
    (∀ (i : Fin nT) (j : Fin nX) (rho z : ℝ),
      ¬ (i.val = 0 ∧ box.r1.val = 0 ∧ box.z1.val = 0) →
      InBoxCell sm box i j rho z →
      ∃ p ∈ out, p.i = i.val ∧ p.j = j.val ∧ (p.kind = 0 ∨ p.kind = 1) ∧
        ∃ s1 ∈ Set.Icc (-1 : ℝ) 1, ∃ s2 ∈ Set.Icc (-1 : ℝ) 1, pieceExactMap p s1 s2 = (rho, z)) ∧
    (∀ (i : Fin nT) (j : Fin nX) (rho z : ℝ),
      i.val = 0 → box.r1.val = 0 → box.z1.val = 0 →
      InBoxCell sm box i j rho z →
      ∃ p ∈ out, p.i = 0 ∧ p.j = j.val ∧ p.kind = 2 ∧
        ∃ s1 ∈ Set.Icc (-1 : ℝ) 1, ∃ s2 ∈ Set.Icc (-1 : ℝ) 1, pieceExactMap p s1 s2 = (rho, z)) ∧
    (let rLo := M.mul_rn (libValue2 M (L.hypot cs.hypotLo) box.r1 box.z1) (oneSubInflate M)
     let rHi := M.mul_rn (libValue2 M (L.hypot cs.hypotHi) box.r2 box.z2) (oneAddInflate M)
     let xLo := M.mul_rn (M.div_rn box.z1 (libValue2 M (L.hypot cs.hypotXLo) box.r2 box.z1))
       (oneSubInflate M)
     let xHi := M.mul_rn (M.div_rn box.z2 (libValue2 M (L.hypot cs.hypotXHi) box.r1 box.z2))
       (oneAddInflate M)
     let iLo := Nat.sub (searchSortedLeft (sm.rKnots M) rLo) 1
     let iHi := searchSortedLeft (sm.rKnots M) rHi
     let jLo := Nat.sub (searchSortedLeft sm.xKnots xLo) 1
     let jHi := min (searchSortedLeft sm.xKnots xHi) nX
     ∀ (i : Fin nT) (j : Fin nX) (rho z : ℝ),
       InBoxCell sm box i j rho z →
       iLo ≤ i.val ∧ i.val < iHi ∧ jLo ≤ j.val ∧ j.val < jHi)

def RND_253 : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5) {nT nX : ℕ}
    (sm : StateMesh nT nX) (box : CellBox) (i : Fin nT) (j : Fin nX)
    (marks : List Float64Val) (chunks : List (List Piece)),
    OutsideFactsV5 M L →
    sm.Valid M → 10 ≤ sm.L0.val → (hi1 : i.val + 1 < nT) →
    ¬ (i.val = 0 ∧ box.r1.val = 0 ∧ box.z1.val = 0) →
    0 ≤ box.r1.val → box.r1.val < box.r2.val →
    0 ≤ box.z1.val → box.z1.val < box.z2.val →
    (∀ v ∈ [box.r1, box.r2, box.z1, box.z2], InCoverRange M v) →
    InCoverRange M (sm.rKnots M i.castSucc) → InCoverRange M (sm.rKnots M i.succ) →
    InCoverRange M (sm.xKnots j.castSucc) → InCoverRange M (M.sub_rn float64One (sm.xKnots j.castSucc)) →
    InCoverRange M (sm.xKnots j.succ) → InCoverRange M (M.sub_rn float64One (sm.xKnots j.succ)) →
    fle (M.mul_rn (sm.rKnots M i.succ) (oneAddInflate M))
      (M.mul_rn (toFloat M 200) (M.add_rn box.r2 box.z2)) →
    (if cellKind M L sm j = 0 then fle (sm.xKnots j.succ) (toFloat M (87 / 100))
     else fle (toFloat M (1 / 2)) (sm.xKnots j.castSucc)) →
    CellPiecesDecomp M L sm box i j marks chunks →
    let kind := cellKind M L sm j
    let p1 := if kind = 0 then box.r1.val else box.z1.val
    let p2 := if kind = 0 then box.r2.val else box.z2.val
    let rIn := exactRKnot sm i
    let rOut := exactRKnot sm ⟨i.val + 1, hi1⟩
    let xA := (sm.xKnots j.castSucc).val; let xB := (sm.xKnots j.succ).val
    let lower := cellLowerCurves M L sm box i j
    let upper := cellUpperCurves M L sm box i j
    (∀ idx (hidx : idx < (markIntervals marks).length) (hidxC : idx < chunks.length),
      let iv := (markIntervals marks)[idx]'hidx
      let mid := M.div_rn (M.add_rn iv.1 iv.2) float64Two
      ∀ lo hi : Curve, pickMaxCurve M mid lower = some lo → pickMinCurve M mid upper = some hi →
        let needed := NeededInterval kind box rIn rOut xA xB iv.1.val iv.2.val
        (∀ v ∈ Set.Icc iv.1.val iv.2.val,
          (lo.1 = 2 → v ^ 2 / lo.2.val ^ 2 ≤ 0.7571) ∧
          (hi.1 = 2 → v ^ 2 / hi.2.val ^ 2 ≤ 0.7571)) ∧
        (needed →
          (∀ v ∈ Set.Icc iv.1.val iv.2.val,
            exactCurveVal lo v - exactCurveVal hi v ≤ 0 ∨
            ∃ vStar ∈ Set.Icc iv.1.val iv.2.val,
              exactCurveVal lo vStar = exactCurveVal hi vStar ∧
              exactCurveVal lo v - exactCurveVal hi v ≤ 12.5 * u * exactCurveVal lo vStar) ∧
          (∀ v ∈ Set.Icc iv.1.val iv.2.val,
            p1 * (1 - 53 * u) ≤ exactCurveVal lo v ∧ exactCurveVal hi v ≤ p2 * (1 + 53 * u)) ∧
          (∀ p ∈ chunks[idx]'hidxC, ∀ s1 ∈ Set.Icc (-1 : ℝ) 1, ∀ s2 ∈ Set.Icc (-1 : ℝ) 1,
            let (rho, z) := pieceExactMap p s1 s2
            let (v, y) := if p.kind = 0 then (z, rho) else (rho, z)
            (if p.kind = 0 then box.z1.val ≤ v ∧ v ≤ box.z2.val
             else box.r1.val ≤ v ∧ v ≤ box.r2.val) ∧
            p1 - 66 * u * p2 ≤ y ∧ y ≤ p2 + 66 * u * p2))) ∧
    (∀ rho z : ℝ, InBoxCell sm box i j rho z →
      ∃ (idx : ℕ) (hidx : idx < (markIntervals marks).length) (hidxC : idx < chunks.length),
        let iv := (markIntervals marks)[idx]'hidx
        NeededInterval kind box rIn rOut xA xB iv.1.val iv.2.val ∧
        ∃ p ∈ chunks[idx]'hidxC, ∃ s1 ∈ Set.Icc (-1 : ℝ) 1, ∃ s2 ∈ Set.Icc (-1 : ℝ) 1,
          pieceExactMap p s1 s2 = (rho, z))

def RND_254 : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5) (ps : ParamMapSites)
    {nT nX : ℕ} (sm : StateMesh nT nX) (box : CellBox) (i : Fin nT) (j : Fin nX)
    (marks : List Float64Val) (chunks : List (List Piece))
    (idx : ℕ) (hidx : idx < (markIntervals marks).length) (hidxC : idx < chunks.length)
    (p0 p : Piece) (siteCosZ sqL0t sqRcs m1 k1 m2 k2 : ℕ),
    OutsideFactsV5 M L →
    (∀ y : ℝ, OutsideFactsV2.RelErrBound 4 (y ^ (2 : ℤ)) (L.powIntCard sqL0t y 2)) →
    (∀ y : ℝ, OutsideFactsV2.RelErrBound 4 (y ^ (2 : ℤ)) (L.powIntCard sqRcs y 2)) →
    sm.Valid M → 10 ≤ sm.L0.val → (hi1 : i.val + 1 < nT) →
    ¬ (i.val = 0 ∧ box.r1.val = 0 ∧ box.z1.val = 0) →
    0 ≤ box.r1.val → box.r1.val < box.r2.val →
    0 ≤ box.z1.val → box.z1.val < box.z2.val →
    (∀ v ∈ [box.r1, box.r2, box.z1, box.z2], InCoverRange M v) →
    InCoverRange M (sm.rKnots M i.castSucc) → InCoverRange M (sm.rKnots M i.succ) →
    InCoverRange M (sm.xKnots j.castSucc) → InCoverRange M (M.sub_rn float64One (sm.xKnots j.castSucc)) →
    InCoverRange M (sm.xKnots j.succ) → InCoverRange M (M.sub_rn float64One (sm.xKnots j.succ)) →
    fle (M.mul_rn (sm.rKnots M i.succ) (oneAddInflate M))
      (M.mul_rn (toFloat M 200) (M.add_rn box.r2 box.z2)) →
    (if cellKind M L sm j = 0 then fle (sm.xKnots j.succ) (toFloat M (87 / 100))
     else fle (toFloat M (1 / 2)) (sm.xKnots j.castSucc)) →
    CellPiecesDecomp M L sm box i j marks chunks →
    NeededInterval (cellKind M L sm j) box (exactRKnot sm i) (exactRKnot sm ⟨i.val + 1, hi1⟩)
      (sm.xKnots j.castSucc).val (sm.xKnots j.succ).val
      ((markIntervals marks)[idx]'hidx).1.val ((markIntervals marks)[idx]'hidx).2.val →
    p0 ∈ chunks[idx]'hidxC →
    p.i = p0.i → p.j = p0.j → p.kind = p0.kind → p.a = p0.a → p.b = p0.b →
    p.lo = p0.lo → p.hi = p0.hi →
    IsDyadicU p →
    1 ≤ m1 → m1 ≤ 146 → k1 < m1 → 1 ≤ m2 → m2 ≤ 147 → k2 < m2 →
    let s1' := chebyshevZeros M L siteCosZ m1 k1
    let s2' := chebyshevZeros M L siteCosZ m2 k2
    let (rho', z', r', cosT', sinT', polar) := paramMap M L ps p s1' s2'
    let (x', Q') := nodeXQ M rho' z' r' cosT' sinT' polar
    let t' := M.div_rn r' (M.add_rn r' sm.L0)
    let s' := L.divScalarCard sm.L0 (M.add_rn r' sm.L0)
    let d' := M.add_rn (libValue M (fun y => L.powIntCard sqL0t y 2) (M.mul_rn sm.L0 t'))
      (libValue M (fun y => L.powIntCard sqRcs y 2) (M.mul_rn sm.rc s'))
    let (xi', eta') := localCoordinates M L sm i j r' x'
    NodeNoUF M L ps sm i j sqL0t sqRcs p s1' s2' →
    ∃ sig1 ∈ Set.Icc (-1 : ℝ) 1, ∃ sig2 ∈ Set.Icc (-1 : ℝ) 1,
      let (rho, z) := pieceExactMap p sig1 sig2
      let R := Real.sqrt (rho ^ 2 + z ^ 2)
      let x := z / R; let Q := rho / R
      let t := R / (R + sm.L0.val); let s := sm.L0.val / (R + sm.L0.val)
      let d := (sm.L0.val * t) ^ 2 + (sm.rc.val * s) ^ 2
      let (xi, eta) := exactLocalCoords sm i j R x
      |sig1 - chebyshevZeroExact m1 k1| ≤ 16.6 * u ∧
      |sig2 - chebyshevZeroExact m2 k2| ≤ 10.6 * u ∧
      |rho'.val - rho| ≤ 21 * u * |rho| ∧
      |z'.val - z| ≤ 21 * u * |z| ∧
      |r'.val - R| ≤ 23.2 * u * R ∧
      |x'.val - x| ≤ 45.5 * u * |x| ∧
      |Q'.val - Q| ≤ 45.5 * u * |Q| ∧
      |t'.val - t| ≤ 25.5 * u * t ∧
      |s'.val - s| ≤ 26.5 * u * s ∧
      |d'.val - d| ≤ 60 * u * d ∧
      (NearMeshCell M sm i j R x →
        |xi'.val - xi| ≤ 31 * u * (meshRt M sm i).val ∧
        |eta'.val - eta| ≤ 50 * u * (meshRx M sm j).val)

def RND_255 : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5) (ps : ParamMapSites)
    {nT nX : ℕ} (sm : StateMesh nT nX) (i : Fin nT) (j : Fin nX)
    (p : Piece) (siteCosZ sqL0t sqRcs m1 k1 m2 k2 : ℕ),
    OutsideFactsV5 M L →
    (∀ y : ℝ, OutsideFactsV2.RelErrBound 4 (Real.cos y) (L.cosCard ps.cosSite y)) →
    (∀ y : ℝ, OutsideFactsV2.RelErrBound 4 (Real.sin y) (L.sinCard ps.sinSite y)) →
    (∀ y : ℝ, OutsideFactsV2.RelErrBound 4 (y ^ (2 : ℤ)) (L.powIntCard sqL0t y 2)) →
    (∀ y : ℝ, OutsideFactsV2.RelErrBound 4 (y ^ (2 : ℤ)) (L.powIntCard sqRcs y 2)) →
    sm.Valid M → 0 < sm.L0.val → 0 < sm.rc.val →
    p.kind = 2 → p.lo = (0, float64Zero) →
    (p.hi.1 = 0 ∨ p.hi.1 = 3 ∨ p.hi.1 = 4) → p.hi.2.IsFin → 0 < p.hi.2.val →
    p.a.IsFin → p.b.IsFin → IsDyadicU p →
    -(1.01 / 10 ^ 13) ≤ p.a.val → p.a.val ≤ p.b.val →
    p.b.val ≤ Real.pi / 2 + 1.01 / 10 ^ 13 →
    (p.a.val < 0 → 10 * |p.a.val| ≤ p.b.val) →
    (p.hi.1 = 3 → p.b.val ≤ Real.pi / 4 + 4 * u) →
    (p.hi.1 = 4 → Real.pi / 4 - 4 * u ≤ p.a.val) →
    1 ≤ m1 → m1 ≤ 146 → k1 < m1 → 1 ≤ m2 → m2 ≤ 147 → k2 < m2 →
    let s1' := chebyshevZeros M L siteCosZ m1 k1
    let s2' := chebyshevZeros M L siteCosZ m2 k2
    let (rho', z', r', cosT', sinT', polar) := paramMap M L ps p s1' s2'
    let (x', Q') := nodeXQ M rho' z' r' cosT' sinT' polar
    let t' := M.div_rn r' (M.add_rn r' sm.L0)
    let s' := L.divScalarCard sm.L0 (M.add_rn r' sm.L0)
    let d' := M.add_rn (libValue M (fun y => L.powIntCard sqL0t y 2) (M.mul_rn sm.L0 t'))
      (libValue M (fun y => L.powIntCard sqRcs y 2) (M.mul_rn sm.rc s'))
    let (xi', eta') := localCoordinates M L sm i j r' x'
    let W := p.b.val - p.a.val
    let vOf (s1 : ℝ) : ℝ := (p.a.val + p.b.val) / 2 + s1 * (W / 2)
    let vG := vOf s1'.val
    let v' := (M.add_rn (M.mul_rn s1' (L.divCardScalar (M.sub_rn p.b p.a) float64Two))
      (L.divCardScalar (M.add_rn p.b p.a) float64Two)).val
    let typeI := p.a.val < 0 ∨ 2 * p.a.val ≤ p.b.val ∨ (1 : ℝ) / 10 ≤ W
    let vStar := if typeI then v' else vG
    NodeNoUF M L ps sm i j sqL0t sqRcs p s1' s2' →
    (typeI →
      ∃ sig1 ∈ Set.Icc (-1 : ℝ) 1, v' = vOf sig1 ∧ |sig1 - chebyshevZeroExact m1 k1| ≤ 49.6 * u) ∧
    (¬ typeI →
      |s1'.val - chebyshevZeroExact m1 k1| ≤ 7.5 * u ∧
      |v' - vG| ≤ 2.05 * u ∧ |v' - vG| ≤ 3.5 * u * vG) ∧
    ∃ sig2 ∈ Set.Icc (-1 : ℝ) 1,
      let y := (p.u1.val + p.u2.val) / 2 + sig2 * ((p.u2.val - p.u1.val) / 2)
      let R := polarHiVal p.hi vStar * y
      let x := Real.sin vStar
      let t := R / (R + sm.L0.val); let s := sm.L0.val / (R + sm.L0.val)
      let d := (sm.L0.val * t) ^ 2 + (sm.rc.val * s) ^ 2
      let (xi, eta) := exactLocalCoords sm i j R x
      |sig2 - chebyshevZeroExact m2 k2| ≤ 10.6 * u ∧
      |r'.val - R| ≤ 20.7 * u * R ∧
      |t'.val - t| ≤ 22.8 * u * t ∧
      |s'.val - s| ≤ 23.8 * u * s ∧
      |d'.val - d| ≤ 54.6 * u * d ∧
      |x'.val - x| ≤ 7.6 * u * |x| ∧
      (0 < Real.cos v' → |Q'.val - Real.cos v'| ≤ 4 * u * Real.cos v') ∧
      |rho'.val - R * Real.cos v'| ≤ 26 * u * |R * Real.cos v'| ∧
      |z'.val - R * Real.sin v'| ≤ 26 * u * |R * Real.sin v'| ∧
      (NearMeshCell M sm i j R x →
        |xi'.val - xi| ≤ 28.4 * u * (meshRt M sm i).val ∧
        |eta'.val - eta| ≤ 12.2 * u * (meshRx M sm j).val)

def RND_256 : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5) (ps : PrepareSites) (as : AmplitudesSites)
    {nTm nXm h nT nX : ℕ} (sm : StateMesh nTm nXm) (i : Fin nTm) (j : Fin nXm)
    (rec : CellModelRec h nT nX) (prep : PreparedCellModel h nT nX)
    (r x Q : Float64Val) (out : AmplitudesOut h) (rv : Fin h) (c : Fin 24)
    (CExact : Fin nT → Fin nX → ℂ) (xi eta : ℝ),
    OutsideFactsV5 M L → sm.Valid M → rec.Valid M i.val →
    IsPreparedCellModel M L ps sm i j rec prep →
    IsAmplitudes M L as sm i j rec prep r x Q out →
    nT ≤ 100 → nX ≤ 100 → nT * nX ≤ 2500 →
    (∀ t : DotTree, (out.X0 rv c).1 = t.evalRN M → DotAllFin M t) →
    (∀ t : DotTree, (out.X0 rv c).2 = t.evalRN M → DotAllFin M t) →
    (out.X0 rv c).IsFin → (prep.al rv c).IsFin →
    prep.rt.IsFin → prep.rx.IsFin →
    0 ≤ prep.rt.val → prep.rt.val ≤ 2 * 10 ^ 6 →
    0 ≤ prep.rx.val → prep.rx.val ≤ 7 * 10 ^ 7 →
    (∑ a : Fin nT, ∑ b : Fin nX, ‖(rec.coef rv c a b).val - CExact a b‖) ≤ (rec.err rv c).val →
    |(localCoordinates M L sm i j r x).1.val - xi| ≤ 31 * u * prep.rt.val →
    |(localCoordinates M L sm i j r x).2.val - eta| ≤ 50 * u * prep.rx.val →
    let PExact : ℂ := ∑ a : Fin nT, ∑ b : Fin nX,
      CExact a b * (((Polynomial.Chebyshev.T ℝ (a.val : ℤ)).eval xi *
        (Polynomial.Chebyshev.T ℝ (b.val : ℤ)).eval eta : ℝ) : ℂ)
    ‖(out.X0 rv c).val - PExact‖ ≤ 1.0101 * (prep.al rv c).val

def RND_257 : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5) (as : AmplitudesSites)
    {nTm nXm h nT nX : ℕ} (sm : StateMesh nTm nXm) (i : Fin nTm) (j : Fin nXm)
    (rec : CellModelRec h nT nX) (prep : PreparedCellModel h nT nX)
    (r x Q' : Float64Val) (out : AmplitudesOut h) (rv : Fin h) (c : Fin 24)
    (t s d Q : ℝ),
    OutsideFactsV5 M L → sm.Valid M → rec.Valid M i.val →
    IsAmplitudes M L as sm i j rec prep r x Q' out →
    let dVal := ampDVal M L as sm out
    let pt := (rec.powers rv c 0).val; let ps := (rec.powers rv c 1).val
    let pd := (rec.powers rv c 2).val; let p := 2 * (rec.powers rv c 3).val
    let G := t ^ pt * s ^ ps * d ^ (-pd) * Q ^ p
    let l := |Real.log (Q'.val / Q)|
    let g' := (out.prefactor rv c).val
    out.t.IsFin → out.s.IsFin → dVal.IsFin → Q'.IsFin →
    0 < t → 0 < s → 0 < d → 1 / 10 ^ 300 ≤ Q → 1 / 10 ^ 300 ≤ Q'.val →
    |out.t.val - t| ≤ 25.5 * u * t →
    |out.s.val - s| ≤ 26.5 * u * s →
    |dVal.val - d| ≤ 60 * u * d →
    p * l ≤ 1.632 / 10 ^ 11 + 46 * u * p →
    |Real.log t| ≤ 160 → |Real.log s| ≤ 160 → |Real.log d| ≤ 160 → |Real.log (Q ^ 2)| ≤ 160 →
    (¬ flt (out.expo rv c) (toFloat M (-230)) →
      |g' - G| ≤ 1.92 / 10 ^ 11 * G ∧ (p * l ≤ 46 * u * p → |g' - G| ≤ 2.8 / 10 ^ 12 * G)) ∧
    (flt (out.expo rv c) (toFloat M (-230)) → G ≤ 1.0001 * g')

def RND_258 : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5) (ps : PrepareSites) (as : AmplitudesSites)
    {nTm nXm h nT nX : ℕ} (sm : StateMesh nTm nXm) (i : Fin nTm) (j : Fin nXm)
    (rec : CellModelRec h nT nX) (prep : PreparedCellModel h nT nX)
    (r x Q' : Float64Val) (out : AmplitudesOut h) (rv : Fin h) (c : Fin 24)
    (PExact : ℂ) (G l : ℝ),
    OutsideFactsV5 M L → sm.Valid M → rec.Valid M i.val →
    IsPreparedCellModel M L ps sm i j rec prep →
    IsAmplitudes M L as sm i j rec prep r x Q' out →
    let p := 2 * (rec.powers rv c 3).val
    let g' := (out.prefactor rv c).val
    let scaled' := (out.scaled rv c).val
    let modX' := (out.modX rv c).val
    let bound' := (out.bound rv c).val
    (out.X0 rv c).IsFin → (prep.al rv c).IsFin → 0 ≤ (prep.al rv c).val →
    (out.prefactor rv c).IsFin → 0 ≤ g' →
    (out.X rv c).IsFin → (out.modX rv c).IsFin → (out.scaled rv c).IsFin → (out.bound rv c).IsFin →
    ‖(out.X0 rv c).val - PExact‖ ≤ 1.0101 * (prep.al rv c).val →
    0 ≤ G → 0 ≤ l →
    p * l ≤ 1.632 / 10 ^ 11 + 46 * u * p →
    (¬ flt (out.expo rv c) (toFloat M (-230)) →
      |g' - G| ≤ 1.92 / 10 ^ 11 * G ∧ (p * l ≤ 46 * u * p → |g' - G| ≤ 2.8 / 10 ^ 12 * G)) →
    (flt (out.expo rv c) (toFloat M (-230)) → G ≤ 1.0001 * g') →
    (p * l ≤ 46 * u * p →
      ‖(out.X rv c).val - (G : ℂ) * PExact‖ ≤ 1.0105 * bound' ∧
      (¬ flt (out.expo rv c) (toFloat M (-230)) →
        ‖(out.X rv c).val - (G : ℂ) * PExact‖ ≤ 1.0105 * scaled' + 2.9 / 10 ^ 12 * modX')) ∧
    ‖(out.X rv c).val - (G : ℂ) * PExact‖ ≤ 2 * bound'

end NSOrbit
