import NSOrbit.Statements.Rnd4cDefsA
import NSOrbit.Statements.Rnd3bDefsA

open scoped BigOperators Classical

namespace NSOrbit
namespace Rnd4cA
noncomputable section

open NSOrbit.Rnd4a (leF ltF pyMax pyMin NormalOrZero)
open NSOrbit.Rnd4c
open NSOrbit.OutsideFactsV3 (csqrtExact IsSumTreeResult IsMatmulRealResult IsMatmulComplexResult)

def legendreReal : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | k + 2, x =>
    let m : ℝ := ((k + 2 : ℕ) : ℝ)
    ((2 * m - 1) * x * legendreReal (k + 1) x - (m - 1) * legendreReal k x) / m

def ellParamReal (z : ℝ) : ℝ := if |z| ≤ 1 then 1 else |z| + Real.sqrt (z ^ 2 - 1)

def exactCurveR (k : ℕ) (c v : ℝ) : ℝ :=
  if k = 0 then c else if k = 1 then c * v else Real.sqrt (c ^ 2 - v ^ 2)

def exactCurveC (k : ℕ) (c : ℝ) (outer : ℂ) : ℂ :=
  if k = 0 then (c : ℂ) else if k = 1 then outer * (c : ℂ) else csqrtExact ((c ^ 2 : ℂ) - outer * outer)

def exactParamMapC (p : Piece) (z1 z2 : ℂ) : ℂ × ℂ × ℂ :=
  let outer := z1 * (((p.b.val - p.a.val) / 2 : ℝ) : ℂ) + (((p.b.val + p.a.val) / 2 : ℝ) : ℂ)
  let inner := z2 * (((p.u2.val - p.u1.val) / 2 : ℝ) : ℂ) + (((p.u2.val + p.u1.val) / 2 : ℝ) : ℂ)
  let lo := exactCurveC p.loKind p.loC.val outer
  let hi := exactCurveC p.hiKind p.hiC.val outer
  let w := lo + (hi - lo) * inner
  let rh := if p.kind = 0 then w else outer
  let z := if p.kind = 0 then outer else w
  (rh, z, csqrtExact (rh * rh + z * z))

def exactParamMapR (p : Piece) (s1 s2 : ℝ) : ℝ × ℝ × ℝ :=
  let outer := (p.a.val + p.b.val) / 2 + s1 * ((p.b.val - p.a.val) / 2)
  let inner := (p.u1.val + p.u2.val) / 2 + s2 * ((p.u2.val - p.u1.val) / 2)
  let lo := exactCurveR p.loKind p.loC.val outer
  let hi := exactCurveR p.hiKind p.hiC.val outer
  let w := lo + (hi - lo) * inner
  let rh := if p.kind = 0 then w else outer
  let z := if p.kind = 0 then outer else w
  (rh, z, Real.sqrt (rh ^ 2 + z ^ 2))

def upperTangentR (M : ArithModel) (p : Piece) (v : ℝ) : ℝ :=
  if p.hiKind < 2 then exactCurveR p.hiKind p.hiC.val v
  else
    let mid := (M.div_rn (M.add_rn p.a p.b) float64Two).val
    let apex := Real.sqrt (p.hiC.val ^ 2 - mid ^ 2)
    apex - (mid / apex) * (v - mid)

def cellSet3b {nT nX : ℕ} (sm : NSOrbit.Rnd3b.StateMesh nT nX)
    (box : NSOrbit.Rnd3a.CellBox) (i : Fin nT) (j : Fin nX) : Set (ℝ × ℝ) :=
  let rIn := sm.L0.val * (sm.tKnots i.castSucc).val / (1 - (sm.tKnots i.castSucc).val)
  let rOut := sm.L0.val * (sm.tKnots i.succ).val / (1 - (sm.tKnots i.succ).val)
  {q : ℝ × ℝ |
    box.r1.val ≤ q.1 ∧ q.1 ≤ box.r2.val ∧ box.z1.val ≤ q.2 ∧ q.2 ≤ box.z2.val ∧
    ((sm.tKnots i.castSucc).val < 1 ∧ rIn ^ 2 ≤ q.1 ^ 2 + q.2 ^ 2) ∧
    ((sm.tKnots i.succ).val < 1 → q.1 ^ 2 + q.2 ^ 2 ≤ rOut ^ 2) ∧
    (sm.xKnots j.castSucc).val * Real.sqrt (q.1 ^ 2 + q.2 ^ 2) ≤ q.2 ∧
    q.2 ≤ (sm.xKnots j.succ).val * Real.sqrt (q.1 ^ 2 + q.2 ^ 2)}

def pieceSet3b (p : NSOrbit.Rnd3b.Piece) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ |
    let v := if p.kind = 0 then q.2 else q.1
    let y := if p.kind = 0 then q.1 else q.2
    p.a.val ≤ v ∧ v ≤ p.b.val ∧
    (p.lo.1 = 2 → v ≤ p.lo.2.val → NSOrbit.Rnd3b.exactCurveVal p.lo v ≤ y) ∧
    (p.lo.1 ≠ 2 → NSOrbit.Rnd3b.exactCurveVal p.lo v ≤ y) ∧
    (p.hi.1 = 2 → v ≤ p.hi.2.val ∧ y ≤ NSOrbit.Rnd3b.exactCurveVal p.hi v) ∧
    (p.hi.1 ≠ 2 → y ≤ NSOrbit.Rnd3b.exactCurveVal p.hi v)}

def exactHoldFormU (mean : Bool) (gamma : ℤ) (beta kTheta w : ℝ)
    (J : ℕ → ℕ → Fin 2 → ℝ) (t s x Q chi : ℝ) : Fin 3 → ℝ :=
  let Q2 := Q * Q; let st := t * s
  let eps0 := if mean then (1 : ℝ) else 2
  let lam := eps0 * s + (gamma : ℝ) * t + w * beta * chi
  let pref := (if mean then t else t * t) * s ^ gamma
  let c0 := if mean then pref else pref * Q2 * Q2
  let c1 := if mean then 0 else 4 * x * Q2 * pref
  let c2 := if mean then 0 else pref * (8 * x * x + 4 * Q2)
  let Pd (a b : ℕ) (f : Fin 2) :=
    if mean ∨ b = 0 then c0 * J a b f
    else if b = 1 then c0 * J a 1 f + c1 * J a 0 f
    else c0 * J 0 2 f + 2 * c1 * J 0 1 f + c2 * J 0 0 f
  let l0 b f := Pd 0 b f
  let l1 b f := st * Pd 1 b f + lam * Pd 0 b f
  let A0 := l0 0 0; let A1 := l1 0 0; let ioK := 1 / kTheta
  let uR := if mean then Q2 * l0 1 0 + 2 * x * A0 else A0
  let uT := if mean then A1 + 2 * A0 else l0 0 1
  let uP := if mean then l0 0 1 else ioK * (A1 + 2 * A0 + Q2 * l0 1 1 + 2 * x * uT)
  ![uR, Q * uT, Q * uP]

def exactHoldFormD (mean : Bool) (gamma : ℤ) (beta kTheta w : ℝ)
    (J : ℕ → ℕ → Fin 2 → ℝ) (t s x Q ri chi ch1 : ℝ) : Fin 3 → Fin 3 → ℝ :=
  let Q2 := Q * Q; let st := t * s
  let eps0 := if mean then (1 : ℝ) else 2
  let lam := eps0 * s + (gamma : ℝ) * t + w * beta * chi
  let pref := (if mean then t else t * t) * s ^ gamma
  let c0 := if mean then pref else pref * Q2 * Q2
  let c1 := if mean then 0 else 4 * x * Q2 * pref
  let c2 := if mean then 0 else pref * (8 * x * x + 4 * Q2)
  let Pd (a b : ℕ) (f : Fin 2) :=
    if mean ∨ b = 0 then c0 * J a b f
    else if b = 1 then c0 * J a 1 f + c1 * J a 0 f
    else c0 * J 0 2 f + 2 * c1 * J 0 1 f + c2 * J 0 0 f
  let l0 b f := Pd 0 b f
  let l1 b f := st * Pd 1 b f + lam * Pd 0 b f
  let l2 f := st * st * Pd 2 0 f + st * (s + t + 2 * lam) * Pd 1 0 f +
    (lam * lam + (eps0 + (gamma : ℝ)) * st + 2 * w * beta * chi * ch1) * Pd 0 0 f
  let A0 := l0 0 0; let A1 := l1 0 0; let A1x := l1 1 0; let ioK := 1 / kTheta
  let uR := if mean then Q2 * l0 1 0 + 2 * x * A0 else A0
  let uT := if mean then A1 + 2 * A0 else l0 0 1
  let uP := if mean then l0 0 1 else ioK * (A1 + 2 * A0 + Q2 * l0 1 1 + 2 * x * uT)
  let uRR := if mean then Q2 * A1x + 2 * x * A1 else A1
  let uRx := if mean then Q2 * l0 2 0 + 4 * x * l0 1 0 + 2 * A0 else l0 1 0
  let uTR := if mean then l2 0 + 2 * A1 else l1 0 1
  let uTx := if mean then A1x + 2 * l0 1 0 else l0 1 1
  let uPR := if mean then l1 0 1 else ioK * (l2 0 + 2 * A1 + Q2 * l1 1 1 + 2 * x * uTR)
  let uPx := if mean then l0 1 1 else ioK * (A1x + 2 * uRx + Q2 * l0 2 1 + 4 * x * uTx + 2 * uT)
  let p0 := if mean then Q * uP else kTheta * Q * pref * Q2 * J 0 0 0 + Q * uP
  let p1 := if mean then x * uP else kTheta * uT + x * uP
  let p2 := if mean then uR + x * uT else kTheta * uP + uR + x * uT
  ![![uRR * ri, Q * ri * (uRx + uT), p0 * ri],
    ![Q * ri * uTR, (x * uT + Q2 * uTx + uR) * ri, p1 * ri],
    ![Q * ri * uPR, (x * uP + Q2 * uPx) * ri, p2 * ri]]

def toCylC (M : ArithModel) (x Q : Float64Val) (A : Fin 3 → CF) : Fin 3 → CF :=
  ![cAdd M (cMulR M (A 0) Q) (cMulR M (A 1) x), A 2,
    cSub M (cMulR M (A 0) x) (cMulR M (A 1) Q)]

def toCylExact (x Q : ℝ) (A : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![(Q : ℂ) * A 0 + (x : ℂ) * A 1, A 2, (x : ℂ) * A 0 - (Q : ℂ) * A 1]

def holdFormC (M : ArithModel) (L : ArithLibsV5) (sitePow siteMul : ℕ) (isB mean : Bool)
    (gamma : ℤ) (beta kTheta w : Float64Val) (J : ℕ → ℕ → Fin 2 → CF)
    (t s x Q ri chi ch1 : Float64Val) : (Fin 3 → CF) × Option (Fin 3 → Fin 3 → CF) :=
  let mul := M.mul_rn; let add := M.add_rn; let sub := M.sub_rn; let two := float64Two
  let cm (a b : CF) := libCValue2 M (L.cmul siteMul) a b
  let Q2 := mul Q Q; let st := mul t s
  let eps0 := if mean then float64One else two
  let lam : CF := (sub (mul eps0 s) (mul (toFloat M (gamma : ℝ)) t), mul (mul w beta) chi)
  let pref := mul (if mean then t else mul t t) (libValue M (fun y => L.powIntCard sitePow y gamma) s)
  let c0 := if mean then pref else mul (mul pref Q2) Q2
  let c1 := if mean then float64Zero else (mul (mul (mul (toFloat M 4) x) Q2) pref).neg
  let c2 := if mean then float64Zero else mul pref (sub (mul (mul (toFloat M 8) x) x) (mul (toFloat M 4) Q2))
  let Pd (a b : ℕ) (f : Fin 2) : CF :=
    if mean ∨ b = 0 then cMulR M (J a b f) c0
    else if b = 1 then cAdd M (cMulR M (J a 1 f) c0) (cMulR M (J a 0 f) c1)
    else cAdd M (cAdd M (cMulR M (J 0 2 f) c0) (cMulR M (J 0 1 f) (mul two c1)))
      (cMulR M (J 0 0 f) c2)
  let l0 b f := Pd 0 b f
  let l1 b f := cAdd M (cMulR M (Pd 1 b f) st) (cm lam (Pd 0 b f))
  let l2 f := cAdd M (cAdd M (cMulR M (Pd 2 0 f) (mul st st))
    (cm (cMulR M (cAdd M (sub s t, float64Zero) (cMulR M lam two)) st) (Pd 1 0 f)))
    (cm (cAdd M (cAdd M (cm lam lam) ((mul (add eps0 (toFloat M (gamma : ℝ))) st).neg, float64Zero))
      (float64Zero, mul (mul (mul (mul two w) beta) chi) ch1)) (Pd 0 0 f))
  let A0 := l0 0 0; let A1 := l1 0 0; let A1x := l1 1 0; let ioK : CF := (float64Zero, M.div_rn float64One kTheta)
  let uR := if mean then cAdd M (cNeg (cMulR M (l0 1 0) Q2)) (cMulR M A0 (mul two x)) else A0
  let uT := if mean then cNeg (cAdd M A1 (cMulR M A0 two)) else l0 0 1
  let uP := if mean then l0 0 1
    else cm ioK (cAdd M (cAdd M (cAdd M A1 (cMulR M A0 two)) (cNeg (cMulR M (l0 1 1) Q2)))
      (cMulR M uT (mul two x)))
  let U : Fin 3 → CF := ![uR, cMulR M uT Q, cMulR M uP Q]
  if !isB then (U, none) else
    let uRR := if mean then cAdd M (cNeg (cMulR M A1x Q2)) (cMulR M A1 (mul two x)) else A1
    let uRx := if mean then cAdd M (cAdd M (cNeg (cMulR M (l0 2 0) Q2))
      (cMulR M (l0 1 0) (mul (toFloat M 4) x))) (cMulR M A0 two) else l0 1 0
    let uTR := if mean then cNeg (cAdd M (l2 0) (cMulR M A1 two)) else l1 0 1
    let uTx := if mean then cAdd M A1x (cMulR M (l0 1 0) two) else l0 1 1
    let uPR := if mean then l1 0 1
      else cm ioK (cAdd M (cAdd M (cAdd M (l2 0) (cMulR M A1 two)) (cNeg (cMulR M (l1 1 1) Q2)))
        (cMulR M uTR (mul two x)))
    let uPx := if mean then l0 1 1
      else cm ioK (cAdd M (cAdd M (cAdd M (cAdd M A1x (cMulR M uRx two)) (cNeg (cMulR M (l0 2 1) Q2)))
        (cMulR M uTx (mul (toFloat M 4) x))) (cMulR M uT two))
    let ik : CF := (float64Zero, mul kTheta float64One)
    let p0 := if mean then cNeg (cMulR M uP Q)
      else cAdd M (cm (cMulR M (cMulR M (cMulR M ik Q) pref) Q2) (J 0 0 0)) (cNeg (cMulR M uP Q))
    let p1 := if mean then cNeg (cMulR M uP x) else cAdd M (cm ik uT) (cNeg (cMulR M uP x))
    let p2 := if mean then cAdd M uR (cMulR M uT x) else cAdd M (cAdd M (cm ik uP) uR) (cMulR M uT x)
    let D : Fin 3 → Fin 3 → CF :=
      ![![cMulR M uRR ri, cMulR M (cAdd M uRx uT) (mul Q ri).neg, cMulR M p0 ri],
        ![cMulR M uTR (mul Q ri), cMulR M (cAdd M (cAdd M (cMulR M uT x) (cNeg (cMulR M uTx Q2))) uR) ri,
          cMulR M p1 ri],
        ![cMulR M uPR (mul Q ri), cMulR M (cAdd M (cMulR M uP x) (cNeg (cMulR M uPx Q2))) ri,
          cMulR M p2 ri]]
    (U, some D)

def holdFormExact (isB mean : Bool) (gamma : ℤ) (beta kTheta w : ℝ)
    (J : ℕ → ℕ → Fin 2 → ℂ) (t s x Q ri chi ch1 : ℝ) : (Fin 3 → ℂ) × Option (Fin 3 → Fin 3 → ℂ) :=
  let Q2 := Q * Q; let st := t * s
  let eps0 := if mean then (1 : ℝ) else 2
  let lam : ℂ := ((eps0 * s - (gamma : ℝ) * t : ℝ) : ℂ) + Complex.I * ((w * beta * chi : ℝ) : ℂ)
  let pref := (if mean then t else t * t) * s ^ gamma
  let c0 := if mean then pref else pref * Q2 * Q2
  let c1 := if mean then 0 else -(4 * x * Q2 * pref)
  let c2 := if mean then 0 else pref * (8 * x * x - 4 * Q2)
  let Pd (a b : ℕ) (f : Fin 2) : ℂ :=
    if mean ∨ b = 0 then (c0 : ℂ) * J a b f
    else if b = 1 then (c0 : ℂ) * J a 1 f + (c1 : ℂ) * J a 0 f
    else (c0 : ℂ) * J 0 2 f + (2 * c1 : ℂ) * J 0 1 f + (c2 : ℂ) * J 0 0 f
  let l0 b f := Pd 0 b f
  let l1 b f := (st : ℂ) * Pd 1 b f + lam * Pd 0 b f
  let l2 f := (st * st : ℂ) * Pd 2 0 f +
    ((st : ℂ) * (((s - t : ℝ) : ℂ) + 2 * lam)) * Pd 1 0 f +
    (lam * lam - (((eps0 + (gamma : ℝ)) * st : ℝ) : ℂ) +
      2 * Complex.I * ((w * beta * chi * ch1 : ℝ) : ℂ)) * Pd 0 0 f
  let A0 := l0 0 0; let A1 := l1 0 0; let A1x := l1 1 0; let ioK : ℂ := Complex.I / (kTheta : ℂ)
  let uR := if mean then -((Q2 : ℂ) * l0 1 0) + ((2 * x : ℝ) : ℂ) * A0 else A0
  let uT := if mean then -(A1 + 2 * A0) else l0 0 1
  let uP := if mean then l0 0 1
    else ioK * (A1 + 2 * A0 - (Q2 : ℂ) * l0 1 1 + ((2 * x : ℝ) : ℂ) * uT)
  let U : Fin 3 → ℂ := ![uR, (Q : ℂ) * uT, (Q : ℂ) * uP]
  if !isB then (U, none) else
    let uRR := if mean then -((Q2 : ℂ) * A1x) + ((2 * x : ℝ) : ℂ) * A1 else A1
    let uRx := if mean then -((Q2 : ℂ) * l0 2 0) + ((4 * x : ℝ) : ℂ) * l0 1 0 + 2 * A0 else l0 1 0
    let uTR := if mean then -(l2 0 + 2 * A1) else l1 0 1
    let uTx := if mean then A1x + 2 * l0 1 0 else l0 1 1
    let uPR := if mean then l1 0 1
      else ioK * (l2 0 + 2 * A1 - (Q2 : ℂ) * l1 1 1 + ((2 * x : ℝ) : ℂ) * uTR)
    let uPx := if mean then l0 1 1
      else ioK * (A1x + 2 * uRx - (Q2 : ℂ) * l0 2 1 + ((4 * x : ℝ) : ℂ) * uTx + 2 * uT)
    let ik : ℂ := Complex.I * (kTheta : ℂ)
    let p0 := if mean then -((Q : ℂ) * uP)
      else (ik * (Q : ℂ) * (pref : ℂ) * (Q2 : ℂ)) * J 0 0 0 - (Q : ℂ) * uP
    let p1 := if mean then -((x : ℂ) * uP) else ik * uT - (x : ℂ) * uP
    let p2 := if mean then uR + (x : ℂ) * uT else ik * uP + uR + (x : ℂ) * uT
    let D : Fin 3 → Fin 3 → ℂ :=
      ![![uRR * (ri : ℂ), -((Q * ri : ℝ) : ℂ) * (uRx + uT), p0 * (ri : ℂ)],
        ![((Q * ri : ℝ) : ℂ) * uTR, ((x : ℂ) * uT - (Q2 : ℂ) * uTx + uR) * (ri : ℂ), p1 * (ri : ℂ)],
        ![((Q * ri : ℝ) : ℂ) * uPR, ((x : ℂ) * uP - (Q2 : ℂ) * uPx) * (ri : ℂ), p2 * (ri : ℂ)]]
    (U, some D)

def gridPairs (M : ArithModel) (L : ArithLibsV5) (sCos sSin sHyp : ℕ)
    (axis : Fin 2) (e : Fin 6) (probe : Bool) : List (Disc × Disc) :=
  let ell : List Disc :=
    if probe then
      (List.finRange 10).flatMap fun ix =>
        (List.finRange 5).filterMap fun iy =>
          let p := ellipseFillCell M L sHyp (ellipsesHeld M e) 10 5 ix iy
          if p.2 then some p.1 else none
    else
      (List.finRange 28).map fun k => ellipseBoundary M L sCos sSin (ellipsesHeld M e) 28 k
  let seg : List Disc :=
    if probe then (List.finRange 4).map fun k => segmentDisc M 4 k
    else (List.finRange 8).map fun k => segmentDisc M 8 k
  ell.flatMap fun d1 => seg.map fun d2 => if axis.val = 0 then (d1, d2) else (d2, d1)

def boundsGridRow (M : ArithModel) (L : ArithLibsV5) (sCos sSin sHyp site : ℕ)
    {nT nX : ℕ} (hm : HoldMesh nT nX) (box : Box) (p : Piece)
    (i : Fin nT) (j : Fin nX) (axis : Fin 2) (e : Fin 6) : Fin 12 → Float64Val :=
  let probeAllFin := (gridPairs M L sCos sSin sHyp axis e true).all fun q =>
    (List.finRange 12).all fun m => decide (boundsAtDiscs M L site hm box p i j q.1 q.2 m).IsFin
  let amax (m : Fin 12) := (gridPairs M L sCos sSin sHyp axis e false).foldl
    (fun acc q => fmaxNaN acc (boundsAtDiscs M L site hm box p i j q.1 q.2 m)) .negInf
  let rowAllFin := (List.finRange 12).all fun m => decide (amax m).IsFin
  if probeAllFin && rowAllFin then amax else fun _ => .posInf

def exactDerivPow {nb : ℕ} (DEx : Fin nb → Fin nb → ℝ) (h : ℝ) (e : ℕ) (r c : Fin nb) : ℝ :=
  if e = 0 then (if r = c then 1 else 0) else if e = 1 then DEx r c / h
  else ∑ m : Fin nb, (DEx r m / h) * (DEx m c / h)

def DiscMonCentre (d : Disc) : Prop :=
  d.c.IsFin ∧ d.r.IsFin ∧ 0 ≤ d.r.val ∧ (d.c.val = 0 ∨ (2 : ℝ) ^ (-300 : ℤ) ≤ ‖d.c.val‖)

def DiscMonInvSqrt (d : Disc) : Prop :=
  DiscMonCentre d ∧ ‖d.c.val‖ ≤ (2 : ℝ) ^ (200 : ℤ)

def RealFactorMon (o : Float64Val) : Prop :=
  o.IsFin ∧ (o.val = 0 ∨ (2 : ℝ) ^ (-300 : ℤ) ≤ |o.val|)

def IsMatmulRealNoUF (M : ArithModel) {N : ℕ} (a b : Fin N → Float64Val) (r : Float64Val) : Prop :=
  ∃ t : DotTree, (OutsideFactsV2.leafPairs t).Perm (List.ofFn fun i => (a i, b i)) ∧ r = t.evalRN M ∧
    NSOrbit.Rnd4a.DotNoUF M t

def HoldFormUNoUF (M : ArithModel) (L : ArithLibsV5) (sitePow : ℕ) (mean : Bool)
    (gamma : ℤ) (beta kTheta w : Float64Val) (J : ℕ → ℕ → Fin 2 → Float64Val)
    (t s x Q chi : Float64Val) : Prop :=
  let mul := M.mul_rn; let add := M.add_rn; let two := float64Two
  let okM (a b : Float64Val) := NormalOrZero (a.val * b.val) ∧ (mul a b).IsFin
  let okA (a b : Float64Val) := (add a b).IsFin
  let Q2 := mul Q Q; let st := mul t s
  let eps0 := if mean then float64One else two
  let sPow := libValue M (fun y => L.powIntCard sitePow y gamma) s
  let tFac := if mean then t else mul t t
  let pref := mul tFac sPow
  let c0 := if mean then pref else mul (mul pref Q2) Q2
  let c1 := if mean then float64Zero else mul (mul (mul (toFloat M 4) x) Q2) pref
  let lam := add (add (mul eps0 s) (mul (toFloat M (gamma : ℝ)) t)) (mul (mul w beta) chi)
  let Pd (a b : ℕ) (f : Fin 2) :=
    if mean ∨ b = 0 then mul c0 (J a b f)
    else add (mul c0 (J a 1 f)) (mul c1 (J a 0 f))
  let l0 b f := Pd 0 b f
  let l1 b f := add (mul st (Pd 1 b f)) (mul lam (Pd 0 b f))
  let A0 := l0 0 0; let A1 := l1 0 0; let ioK := M.div_rn float64One kTheta
  let uR := if mean then add (mul Q2 (l0 1 0)) (mul (mul two x) A0) else A0
  let uT := if mean then add A1 (mul two A0) else l0 0 1
  let uP := if mean then l0 0 1
    else mul ioK (add (add (add A1 (mul two A0)) (mul Q2 (l0 1 1))) (mul (mul two x) uT))
  okM Q Q ∧ okM t s ∧ okM eps0 s ∧ okM (toFloat M (gamma : ℝ)) t ∧ okM w beta ∧
  okM (mul w beta) chi ∧ okA (mul eps0 s) (mul (toFloat M (gamma : ℝ)) t) ∧ lam.IsFin ∧
  (mean = false → okM t t) ∧
  NormalOrZero (s.val ^ gamma) ∧ s.val ^ gamma ≤ omegaMax ∧
  NormalOrZero (L.powIntCard sitePow s.val gamma) ∧ sPow.IsFin ∧
  okM tFac sPow ∧
  (mean = false → okM pref Q2 ∧ okM (mul pref Q2) Q2 ∧ okM (toFloat M 4) x ∧
    okM (mul (toFloat M 4) x) Q2 ∧ okM (mul (mul (toFloat M 4) x) Q2) pref ∧
    okM c0 (J 0 1 1) ∧ okM c1 (J 0 0 1) ∧ okA (mul c0 (J 0 1 1)) (mul c1 (J 0 0 1))) ∧
  okM c0 (J 0 0 0) ∧ okM c0 (J 1 0 0) ∧ okM c0 (J 0 0 1) ∧
  (mean = true → okM c0 (J 0 1 0)) ∧
  okM st (Pd 1 0 0) ∧ okM lam (Pd 0 0 0) ∧ A1.IsFin ∧
  okM two A0 ∧ okM two x ∧
  (mean = true → okM Q2 (l0 1 0) ∧ okM (mul two x) A0 ∧ uR.IsFin ∧ uT.IsFin) ∧
  (mean = false → NormalOrZero (1 / kTheta.val) ∧ ioK.IsFin ∧ okA A1 (mul two A0) ∧
    okM Q2 (l0 1 1) ∧ okA (add A1 (mul two A0)) (mul Q2 (l0 1 1)) ∧ okM (mul two x) uT ∧
    okA (add (add A1 (mul two A0)) (mul Q2 (l0 1 1))) (mul (mul two x) uT) ∧
    okM ioK (add (add (add A1 (mul two A0)) (mul Q2 (l0 1 1))) (mul (mul two x) uT))) ∧
  okM Q uT ∧ okM Q uP

def HoldFormDNoUF (M : ArithModel) (L : ArithLibsV5) (sitePow : ℕ) (mean : Bool)
    (gamma : ℤ) (beta kTheta w : Float64Val) (J : ℕ → ℕ → Fin 2 → Float64Val)
    (t s x Q ri chi ch1 : Float64Val) : Prop :=
  let mul := M.mul_rn; let add := M.add_rn; let two := float64Two
  let okM (a b : Float64Val) := NormalOrZero (a.val * b.val) ∧ (mul a b).IsFin
  let okA (a b : Float64Val) := (add a b).IsFin
  let Q2 := mul Q Q; let st := mul t s
  let eps0 := if mean then float64One else two
  let sPow := libValue M (fun y => L.powIntCard sitePow y gamma) s
  let pref := mul (if mean then t else mul t t) sPow
  let c0 := if mean then pref else mul (mul pref Q2) Q2
  let c1 := if mean then float64Zero else mul (mul (mul (toFloat M 4) x) Q2) pref
  let c2 := if mean then float64Zero else mul pref (add (mul (mul (toFloat M 8) x) x) (mul (toFloat M 4) Q2))
  let lam := add (add (mul eps0 s) (mul (toFloat M (gamma : ℝ)) t)) (mul (mul w beta) chi)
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
  let uP := if mean then l0 0 1
    else mul ioK (add (add (add A1 (mul two A0)) (mul Q2 (l0 1 1))) (mul (mul two x) uT))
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
  let okPd (a b : ℕ) (f : Fin 2) :=
    if mean ∨ b = 0 then okM c0 (J a b f)
    else if b = 1 then okM c0 (J a 1 f) ∧ okM c1 (J a 0 f) ∧ okA (mul c0 (J a 1 f)) (mul c1 (J a 0 f))
    else okM c0 (J 0 2 f) ∧ okM two c1 ∧ okM (mul two c1) (J 0 1 f) ∧
      okA (mul c0 (J 0 2 f)) (mul (mul two c1) (J 0 1 f)) ∧
      okM c2 (J 0 0 f) ∧ okA (add (mul c0 (J 0 2 f)) (mul (mul two c1) (J 0 1 f))) (mul c2 (J 0 0 f))
  let okL1 (b : ℕ) (f : Fin 2) :=
    okPd 1 b f ∧ okPd 0 b f ∧ okM st (Pd 1 b f) ∧ okM lam (Pd 0 b f) ∧ okA (mul st (Pd 1 b f)) (mul lam (Pd 0 b f))
  (mean = false → okM (toFloat M 8) x ∧ okM (mul (toFloat M 8) x) x ∧ okM (toFloat M 4) Q2 ∧
    okA (mul (mul (toFloat M 8) x) x) (mul (toFloat M 4) Q2) ∧
    okM pref (add (mul (mul (toFloat M 8) x) x) (mul (toFloat M 4) Q2))) ∧
  okL1 1 0 ∧ okL1 0 1 ∧ okL1 1 1 ∧ okPd 2 0 0 ∧ okPd 0 2 0 ∧ okPd 0 2 1 ∧
  okM st st ∧ okM (mul st st) (Pd 2 0 0) ∧ okA s t ∧ okM two lam ∧ okA (add s t) (mul two lam) ∧
  okM st (add (add s t) (mul two lam)) ∧ okM (mul st (add (add s t) (mul two lam))) (Pd 1 0 0) ∧
  okA (mul (mul st st) (Pd 2 0 0)) (mul (mul st (add (add s t) (mul two lam))) (Pd 1 0 0)) ∧
  okM lam lam ∧ okA eps0 (toFloat M (gamma : ℝ)) ∧ okM (add eps0 (toFloat M (gamma : ℝ))) st ∧
  okA (mul lam lam) (mul (add eps0 (toFloat M (gamma : ℝ))) st) ∧
  okM two w ∧ okM (mul two w) beta ∧ okM (mul (mul two w) beta) chi ∧
  okM (mul (mul (mul two w) beta) chi) ch1 ∧
  okA (add (mul lam lam) (mul (add eps0 (toFloat M (gamma : ℝ))) st)) (mul (mul (mul (mul two w) beta) chi) ch1) ∧
  okM (add (add (mul lam lam) (mul (add eps0 (toFloat M (gamma : ℝ))) st)) (mul (mul (mul (mul two w) beta) chi) ch1)) (Pd 0 0 0) ∧
  (l2 0).IsFin ∧
  (mean = true → okM Q2 A1x ∧ okM (mul two x) A1 ∧ uRR.IsFin ∧ okM Q2 (l0 2 0) ∧
    okM (toFloat M 4) x ∧ okM (mul (toFloat M 4) x) (l0 1 0) ∧
    okA (mul Q2 (l0 2 0)) (mul (mul (toFloat M 4) x) (l0 1 0)) ∧ uRx.IsFin ∧
    okM two A1 ∧ uTR.IsFin ∧ okM two (l0 1 0) ∧ uTx.IsFin ∧ okM Q uP ∧ okM x uP ∧ okM x uT ∧ uP.IsFin) ∧
  (mean = false → okM two A1 ∧ okA (l2 0) (mul two A1) ∧ okM Q2 (l1 1 1) ∧
    okA (add (l2 0) (mul two A1)) (mul Q2 (l1 1 1)) ∧ okM (mul two x) uTR ∧
    okA (add (add (l2 0) (mul two A1)) (mul Q2 (l1 1 1))) (mul (mul two x) uTR) ∧ uPR.IsFin ∧
    okM two uRx ∧ okA A1x (mul two uRx) ∧ okM Q2 (l0 2 1) ∧
    okA (add A1x (mul two uRx)) (mul Q2 (l0 2 1)) ∧ okM (toFloat M 4) x ∧ okM (mul (toFloat M 4) x) uTx ∧
    okA (add (add A1x (mul two uRx)) (mul Q2 (l0 2 1))) (mul (mul (toFloat M 4) x) uTx) ∧
    okM two uT ∧ okA (add (add (add A1x (mul two uRx)) (mul Q2 (l0 2 1))) (mul (mul (toFloat M 4) x) uTx)) (mul two uT) ∧
    uPx.IsFin ∧ okM kTheta Q ∧ okM (mul kTheta Q) pref ∧ okM (mul (mul kTheta Q) pref) Q2 ∧
    okM (mul (mul (mul kTheta Q) pref) Q2) (J 0 0 0) ∧ okM Q uP ∧ p0.IsFin ∧
    okM kTheta uT ∧ okM x uP ∧ p1.IsFin ∧ okM kTheta uP ∧ okA (mul kTheta uP) uR ∧ okM x uT ∧ p2.IsFin) ∧
  okM uRR ri ∧ okM Q ri ∧ okA uRx uT ∧ okM (mul Q ri) (add uRx uT) ∧ okM p0 ri ∧
  okM (mul Q ri) uTR ∧ okM x uT ∧ okM Q2 uTx ∧ okA (mul x uT) (mul Q2 uTx) ∧
  okA (add (mul x uT) (mul Q2 uTx)) uR ∧ okM (add (add (mul x uT) (mul Q2 uTx)) uR) ri ∧ okM p1 ri ∧
  okM (mul Q ri) uPR ∧ okM x uP ∧ okM Q2 uPx ∧ okA (mul x uP) (mul Q2 uPx) ∧
  okM (add (mul x uP) (mul Q2 uPx)) ri ∧ okM p2 ri ∧
  (∀ r c, (D r c).IsFin ∧ NormalOrZero (D r c).val ∧ okM (D r c) (D r c))

def HoldFormCNoUF (M : ArithModel) (L : ArithLibsV5) (sitePow siteMul : ℕ) (isB mean : Bool)
    (gamma : ℤ) (beta kTheta w : Float64Val) (J : ℕ → ℕ → Fin 2 → CF)
    (t s x Q ri chi ch1 : Float64Val) : Prop :=
  let okR (a b : Float64Val) := NormalOrZero (a.val * b.val) ∧ (M.mul_rn a b).IsFin
  let okA (a b : CF) := (cAdd M a b).IsFin
  let okS (a b : CF) := (cSub M a b).IsFin
  let okCR (a : CF) (r : Float64Val) :=
    NormalOrZero (a.1.val * r.val) ∧ NormalOrZero (a.2.val * r.val) ∧ (cMulR M a r).IsFin
  let okCC (a b : CF) := a.IsFin ∧ b.IsFin ∧ NormalOrZero ‖a.val * b.val‖ ∧
    ‖a.val * b.val‖ ≤ omegaMax ∧ (libCValue2 M (L.cmul siteMul) a b).IsFin
  let cm (a b : CF) := libCValue2 M (L.cmul siteMul) a b
  let mul := M.mul_rn; let add := M.add_rn; let sub := M.sub_rn; let two := float64Two
  let Q2 := mul Q Q; let st := mul t s
  let eps0 := if mean then float64One else two
  let lam : CF := (sub (mul eps0 s) (mul (toFloat M (gamma : ℝ)) t), mul (mul w beta) chi)
  let pref := mul (if mean then t else mul t t) (libValue M (fun y => L.powIntCard sitePow y gamma) s)
  let c0 := if mean then pref else mul (mul pref Q2) Q2
  let c1 := if mean then float64Zero else (mul (mul (mul (toFloat M 4) x) Q2) pref).neg
  let c2 := if mean then float64Zero else mul pref (sub (mul (mul (toFloat M 8) x) x) (mul (toFloat M 4) Q2))
  let Pd (a b : ℕ) (f : Fin 2) : CF :=
    if mean ∨ b = 0 then cMulR M (J a b f) c0
    else if b = 1 then cAdd M (cMulR M (J a 1 f) c0) (cMulR M (J a 0 f) c1)
    else cAdd M (cAdd M (cMulR M (J 0 2 f) c0) (cMulR M (J 0 1 f) (mul two c1))) (cMulR M (J 0 0 f) c2)
  let l0 b f := Pd 0 b f
  let l1 b f := cAdd M (cMulR M (Pd 1 b f) st) (cm lam (Pd 0 b f))
  let l2 f := cAdd M (cAdd M (cMulR M (Pd 2 0 f) (mul st st))
    (cm (cMulR M (cAdd M (sub s t, float64Zero) (cMulR M lam two)) st) (Pd 1 0 f)))
    (cm (cAdd M (cAdd M (cm lam lam) ((mul (add eps0 (toFloat M (gamma : ℝ))) st).neg, float64Zero))
      (float64Zero, mul (mul (mul (mul two w) beta) chi) ch1)) (Pd 0 0 f))
  let A0 := l0 0 0; let A1 := l1 0 0; let A1x := l1 1 0
  let ioK : CF := (float64Zero, M.div_rn float64One kTheta)
  let uR := if mean then cAdd M (cNeg (cMulR M (l0 1 0) Q2)) (cMulR M A0 (mul two x)) else A0
  let uT := if mean then cNeg (cAdd M A1 (cMulR M A0 two)) else l0 0 1
  let uP := if mean then l0 0 1
    else cm ioK (cAdd M (cAdd M (cAdd M A1 (cMulR M A0 two)) (cNeg (cMulR M (l0 1 1) Q2)))
      (cMulR M uT (mul two x)))
  let U : Fin 3 → CF := ![uR, cMulR M uT Q, cMulR M uP Q]
  let okCyl (A : Fin 3 → CF) := okCR (A 0) Q ∧ okCR (A 1) x ∧
    okA (cMulR M (A 0) Q) (cMulR M (A 1) x) ∧ okCR (A 0) x ∧ okCR (A 1) Q ∧
    okS (cMulR M (A 0) x) (cMulR M (A 1) Q)
  let okPd (a b : ℕ) (f : Fin 2) :=
    if mean ∨ b = 0 then okCR (J a b f) c0
    else if b = 1 then okCR (J a 1 f) c0 ∧ okCR (J a 0 f) c1 ∧ okA (cMulR M (J a 1 f) c0) (cMulR M (J a 0 f) c1)
    else okCR (J 0 2 f) c0 ∧ okR two c1 ∧ okCR (J 0 1 f) (mul two c1) ∧
      okA (cMulR M (J 0 2 f) c0) (cMulR M (J 0 1 f) (mul two c1)) ∧ okCR (J 0 0 f) c2 ∧
      okA (cAdd M (cMulR M (J 0 2 f) c0) (cMulR M (J 0 1 f) (mul two c1))) (cMulR M (J 0 0 f) c2)
  let okL1 (b : ℕ) (f : Fin 2) :=
    okPd 1 b f ∧ okPd 0 b f ∧ okCR (Pd 1 b f) st ∧ okCC lam (Pd 0 b f) ∧
    okA (cMulR M (Pd 1 b f) st) (cm lam (Pd 0 b f))
  okR Q Q ∧ okR t s ∧ okR eps0 s ∧ okR (toFloat M (gamma : ℝ)) t ∧ okR w beta ∧
  okR (mul w beta) chi ∧ lam.IsFin ∧
  NormalOrZero (s.val ^ gamma) ∧ s.val ^ gamma ≤ omegaMax ∧
  NormalOrZero (L.powIntCard sitePow s.val gamma) ∧
  (libValue M (fun y => L.powIntCard sitePow y gamma) s).IsFin ∧
  (mean = false → okR t t ∧ okR pref Q2 ∧ okR (mul pref Q2) Q2 ∧
    okR (toFloat M 4) x ∧ okR (mul (toFloat M 4) x) Q2 ∧ okR (mul (mul (toFloat M 4) x) Q2) pref ∧
    okR (toFloat M 8) x ∧ okR (mul (toFloat M 8) x) x ∧ okR (toFloat M 4) Q2 ∧
    (sub (mul (mul (toFloat M 8) x) x) (mul (toFloat M 4) Q2)).IsFin ∧
    okR pref (sub (mul (mul (toFloat M 8) x) x) (mul (toFloat M 4) Q2)) ∧
    NormalOrZero (1 / kTheta.val) ∧ ioK.IsFin) ∧
  okR (if mean then t else mul t t) (libValue M (fun y => L.powIntCard sitePow y gamma) s) ∧
  okL1 0 0 ∧ okPd 1 0 0 ∧ okPd 0 1 0 ∧ okPd 0 0 1 ∧ okPd 0 1 1 ∧
  okCR A0 two ∧ okR two x ∧
  (mean = true → okCR (l0 1 0) Q2 ∧ okCR A0 (mul two x) ∧ uR.IsFin ∧ okA A1 (cMulR M A0 two) ∧ uT.IsFin) ∧
  (mean = false → okA A1 (cMulR M A0 two) ∧ okCR (l0 1 1) Q2 ∧
    okA (cAdd M A1 (cMulR M A0 two)) (cNeg (cMulR M (l0 1 1) Q2)) ∧ okCR uT (mul two x) ∧
    okA (cAdd M (cAdd M A1 (cMulR M A0 two)) (cNeg (cMulR M (l0 1 1) Q2))) (cMulR M uT (mul two x)) ∧
    okCC ioK (cAdd M (cAdd M (cAdd M A1 (cMulR M A0 two)) (cNeg (cMulR M (l0 1 1) Q2))) (cMulR M uT (mul two x)))) ∧
  okCR uT Q ∧ okCR uP Q ∧ okCyl U ∧
  (isB = true →
    let uRR := if mean then cAdd M (cNeg (cMulR M A1x Q2)) (cMulR M A1 (mul two x)) else A1
    let uRx := if mean then cAdd M (cAdd M (cNeg (cMulR M (l0 2 0) Q2))
      (cMulR M (l0 1 0) (mul (toFloat M 4) x))) (cMulR M A0 two) else l0 1 0
    let uTR := if mean then cNeg (cAdd M (l2 0) (cMulR M A1 two)) else l1 0 1
    let uTx := if mean then cAdd M A1x (cMulR M (l0 1 0) two) else l0 1 1
    let uPR := if mean then l1 0 1
      else cm ioK (cAdd M (cAdd M (cAdd M (l2 0) (cMulR M A1 two)) (cNeg (cMulR M (l1 1 1) Q2)))
        (cMulR M uTR (mul two x)))
    let uPx := if mean then l0 1 1
      else cm ioK (cAdd M (cAdd M (cAdd M (cAdd M A1x (cMulR M uRx two)) (cNeg (cMulR M (l0 2 1) Q2)))
        (cMulR M uTx (mul (toFloat M 4) x))) (cMulR M uT two))
    let ik : CF := (float64Zero, mul kTheta float64One)
    let p0 := if mean then cNeg (cMulR M uP Q)
      else cAdd M (cm (cMulR M (cMulR M (cMulR M ik Q) pref) Q2) (J 0 0 0)) (cNeg (cMulR M uP Q))
    let p1 := if mean then cNeg (cMulR M uP x) else cAdd M (cm ik uT) (cNeg (cMulR M uP x))
    let p2 := if mean then cAdd M uR (cMulR M uT x) else cAdd M (cAdd M (cm ik uP) uR) (cMulR M uT x)
    let D : Fin 3 → Fin 3 → CF :=
      ![![cMulR M uRR ri, cMulR M (cAdd M uRx uT) (mul Q ri).neg, cMulR M p0 ri],
        ![cMulR M uTR (mul Q ri), cMulR M (cAdd M (cAdd M (cMulR M uT x) (cNeg (cMulR M uTx Q2))) uR) ri,
          cMulR M p1 ri],
        ![cMulR M uPR (mul Q ri), cMulR M (cAdd M (cMulR M uP x) (cNeg (cMulR M uPx Q2))) ri,
          cMulR M p2 ri]]
    let D1 r := toCylC M x Q (D r)
    okL1 1 0 ∧ okL1 0 1 ∧ okL1 1 1 ∧ okPd 2 0 0 ∧ okPd 0 2 0 ∧ okPd 0 2 1 ∧
    okR st st ∧ okCR (Pd 2 0 0) (mul st st) ∧ (sub s t).IsFin ∧ okCR lam two ∧
    okA (sub s t, float64Zero) (cMulR M lam two) ∧
    okCR (cAdd M (sub s t, float64Zero) (cMulR M lam two)) st ∧
    okCC (cMulR M (cAdd M (sub s t, float64Zero) (cMulR M lam two)) st) (Pd 1 0 0) ∧
    okCC lam lam ∧ (add eps0 (toFloat M (gamma : ℝ))).IsFin ∧
    okR (add eps0 (toFloat M (gamma : ℝ))) st ∧
    okA (cm lam lam) ((mul (add eps0 (toFloat M (gamma : ℝ))) st).neg, float64Zero) ∧
    okR two w ∧ okR (mul two w) beta ∧ okR (mul (mul two w) beta) chi ∧
    okR (mul (mul (mul two w) beta) chi) ch1 ∧
    okA (cAdd M (cm lam lam) ((mul (add eps0 (toFloat M (gamma : ℝ))) st).neg, float64Zero))
      (float64Zero, mul (mul (mul (mul two w) beta) chi) ch1) ∧
    okCC (cAdd M (cAdd M (cm lam lam) ((mul (add eps0 (toFloat M (gamma : ℝ))) st).neg, float64Zero))
      (float64Zero, mul (mul (mul (mul two w) beta) chi) ch1)) (Pd 0 0 0) ∧
    (l2 0).IsFin ∧ uRR.IsFin ∧ uRx.IsFin ∧ uTR.IsFin ∧ uTx.IsFin ∧ uPR.IsFin ∧ uPx.IsFin ∧
    p0.IsFin ∧ p1.IsFin ∧ p2.IsFin ∧ (∀ r c, (D r c).IsFin) ∧
    (mean = false → okCR (cMulR M (cMulR M ik Q) pref) Q2 ∧
      okCC (cMulR M (cMulR M (cMulR M ik Q) pref) Q2) (J 0 0 0) ∧ okCC ik uT ∧ okCC ik uP ∧
      okCC ioK (cAdd M (cAdd M (cAdd M (l2 0) (cMulR M A1 two)) (cNeg (cMulR M (l1 1 1) Q2)))
        (cMulR M uTR (mul two x))) ∧
      okCC ioK (cAdd M (cAdd M (cAdd M (cAdd M A1x (cMulR M uRx two)) (cNeg (cMulR M (l0 2 1) Q2)))
        (cMulR M uTx (mul (toFloat M 4) x))) (cMulR M uT two))) ∧
    (∀ r, okCyl (D r)) ∧ (∀ c, okCyl (fun r => D1 r c)))

def ParamMapNoUF (M : ArithModel) (L : ArithLibsV5) (p : Piece) (s1 s2 : Float64Val) : Prop :=
  let okM (a b : Float64Val) := NormalOrZero (a.val * b.val) ∧ (M.mul_rn a b).IsFin
  let okD2 (a : Float64Val) := a.IsFin ∧ NormalOrZero (1 / float64Two.val) ∧
    (M.div_rn float64One float64Two).IsFin ∧
    NormalOrZero (a.val * (M.div_rn float64One float64Two).val) ∧ (L.divCardScalar a float64Two).IsFin
  let hw1 := L.divCardScalar (M.sub_rn p.b p.a) float64Two
  let m1 := L.divCardScalar (M.add_rn p.b p.a) float64Two
  let outer := M.add_rn (M.mul_rn s1 hw1) m1
  let hw2 := L.divCardScalar (M.sub_rn p.u2 p.u1) float64Two
  let m2 := L.divCardScalar (M.add_rn p.u2 p.u1) float64Two
  let inner := M.add_rn (M.mul_rn s2 hw2) m2
  let okCurve (k : ℕ) (c : Float64Val) :=
    if k = 0 then True
    else if k = 1 then okM outer c
    else okM c c ∧ okM outer outer ∧
      let rad := M.sub_rn (M.add_rn (M.mul_rn outer float64Zero) (M.mul_rn c c)) (M.mul_rn outer outer)
      rad.IsFin ∧ 0 ≤ rad.val ∧ NormalOrZero rad.val ∧ (M.sqrt_rn rad).IsFin
  let curve (k : ℕ) (c : Float64Val) :=
    if k = 0 then M.add_rn (M.mul_rn outer float64Zero) c
    else if k = 1 then M.mul_rn outer c
    else M.sqrt_rn (M.sub_rn (M.add_rn (M.mul_rn outer float64Zero) (M.mul_rn c c)) (M.mul_rn outer outer))
  let lo := curve p.loKind p.loC; let hi := curve p.hiKind p.hiC
  let w := M.add_rn lo (M.mul_rn (M.sub_rn hi lo) inner)
  let rh := if p.kind = 0 then w else outer
  let z := if p.kind = 0 then outer else w
  okD2 (M.sub_rn p.b p.a) ∧ okD2 (M.add_rn p.b p.a) ∧ okM s1 hw1 ∧ outer.IsFin ∧
  okD2 (M.sub_rn p.u2 p.u1) ∧ okD2 (M.add_rn p.u2 p.u1) ∧ okM s2 hw2 ∧ inner.IsFin ∧
  okCurve p.loKind p.loC ∧ okCurve p.hiKind p.hiC ∧
  (M.sub_rn hi lo).IsFin ∧ okM (M.sub_rn hi lo) inner ∧ w.IsFin ∧
  okM rh rh ∧ okM z z ∧ (M.add_rn (M.mul_rn rh rh) (M.mul_rn z z)).IsFin ∧
  NormalOrZero ((M.add_rn (M.mul_rn rh rh) (M.mul_rn z z)).val)

def QuadLocalNoUF (M : ArithModel) (L : ArithLibsV5) {nT nX : ℕ}
    (hm : HoldMesh nT nX) (i : Fin nT) (j : Fin nX) (rh z r : Float64Val) : Prop :=
  let okD (a b : Float64Val) := b.IsFin ∧ b.val ≠ 0 ∧ NormalOrZero (a.val / b.val) ∧ (M.div_rn a b).IsFin
  let okDC (a b : Float64Val) := a.IsFin ∧ okD float64One b ∧
    NormalOrZero (a.val * (M.div_rn float64One b).val) ∧ (L.divCardScalar a b).IsFin
  let denom := M.add_rn r hm.L0
  let t := M.div_rn r denom
  let s := L.divScalarCard hm.L0 denom
  let x := M.div_rn z r
  let hT := hm.halfT M i; let hX := hm.halfX M j
  denom.IsFin ∧ 0 < denom.val ∧ okD r denom ∧ okDC hm.L0 denom ∧
  okD z r ∧ okD rh r ∧
  hT.IsFin ∧ 0 < hT.val ∧ hX.IsFin ∧ 0 < hX.val ∧
  (if leF (toFloat M (1 / 2)) (hm.tKnots i.castSucc) then
    (hm.sKnots M i.castSucc).IsFin ∧ (hm.sKnots M i.succ).IsFin ∧
    okD (M.sub_rn (hm.sKnots M i.castSucc) (hm.sKnots M i.succ)) float64Two
   else okD (M.sub_rn (hm.tKnots i.succ) (hm.tKnots i.castSucc)) float64Two) ∧
  okD (M.sub_rn (hm.xKnots j.succ) (hm.xKnots j.castSucc)) float64Two ∧
  (if leF (hm.tKnots i.succ) (toFloat M (1 / 2)) then
    okDC (M.sub_rn t (hm.tKnots i.castSucc)) hT
   else (hm.sKnots M i.succ).IsFin ∧ okDC (M.sub_rn s (hm.sKnots M i.succ)) hT) ∧
  okDC (M.sub_rn x (hm.xKnots j.castSucc)) hX

def PieceJacNoUF (M : ArithModel) (L : ArithLibsV5) (p : Piece)
    (lin : Float64Val × Float64Val × Float64Val) (s1 w1 w2 : Float64Val) : Prop :=
  let okM (a b : Float64Val) := NormalOrZero (a.val * b.val) ∧ (M.mul_rn a b).IsFin
  let okD (a b : Float64Val) := b.IsFin ∧ b.val ≠ 0 ∧ NormalOrZero (a.val / b.val) ∧ (M.div_rn a b).IsFin
  let okDC (a b : Float64Val) := a.IsFin ∧ okD float64One b ∧
    NormalOrZero (a.val * (M.div_rn float64One b).val) ∧ (L.divCardScalar a b).IsFin
  let mid := M.div_rn (M.add_rn p.a p.b) float64Two
  let hw := M.div_rn (M.sub_rn p.b p.a) float64Two
  let okB (k : ℕ) (c v : Float64Val) :=
    if k = 0 then True
    else if k = 1 then okM c v
    else okM c c ∧ okM v v ∧
      let rad := M.sub_rn (M.mul_rn c c) (M.mul_rn v v)
      rad.IsFin ∧ 0 ≤ rad.val ∧ NormalOrZero rad.val ∧ (M.sqrt_rn rad).IsFin
  let loA := boundaryValue M p.loKind p.loC p.a
  let loB := boundaryValue M p.loKind p.loC p.b
  let hiA := if p.hiKind < 2 then boundaryValue M p.hiKind p.hiC p.a
    else let ap := boundaryValue M 2 p.hiC mid; M.add_rn ap (M.mul_rn (M.div_rn mid ap) hw)
  let hiB := if p.hiKind < 2 then boundaryValue M p.hiKind p.hiC p.b
    else let ap := boundaryValue M 2 p.hiC mid; M.sub_rn ap (M.mul_rn (M.div_rn mid ap) hw)
  let gapA := M.add_rn (pyMax (M.sub_rn hiA loA) float64Zero) (toFloat M (1 / 10 ^ 11))
  let gapB := M.add_rn (pyMax (M.sub_rn hiB loB) float64Zero) (toFloat M (1 / 10 ^ 11))
  let hwJ := L.divCardScalar (M.sub_rn p.b p.a) float64Two
  let vRaw := M.add_rn (M.mul_rn s1 hwJ) (L.divCardScalar (M.add_rn p.b p.a) float64Two)
  let radFac := if p.kind = 1 then pyMax vRaw float64Zero else lin.2.2
  let dB := M.sub_rn p.b p.a; let dU := M.sub_rn p.u2 p.u1; let prodBU := M.mul_rn dB dU
  let area := L.divCardScalar prodBU (toFloat M 4)
  let lTerm := M.add_rn lin.1 (M.mul_rn lin.2.1 s1)
  let p1 := M.mul_rn lTerm radFac; let p2 := M.mul_rn p1 area; let p3 := M.mul_rn w1 w2
  let p4 := M.mul_rn p2 p3
  okD (M.add_rn p.a p.b) float64Two ∧ okD (M.sub_rn p.b p.a) float64Two ∧
  okB p.loKind p.loC p.a ∧ okB p.loKind p.loC p.b ∧
  (if p.hiKind < 2 then okB p.hiKind p.hiC p.a ∧ okB p.hiKind p.hiC p.b
   else let ap := boundaryValue M 2 p.hiC mid
     okB 2 p.hiC mid ∧ 0 < ap.val ∧ okD mid ap ∧ okM (M.div_rn mid ap) hw) ∧
  okM (pyMax (pyMax hiA hiB) (pyMax loA loB)) (M.add_rn float64One (toFloat M (1 / 10 ^ 12))) ∧
  okD (M.add_rn gapA gapB) float64Two ∧ okD (M.sub_rn gapB gapA) float64Two ∧
  okDC (M.sub_rn p.b p.a) float64Two ∧ okDC (M.add_rn p.b p.a) float64Two ∧ okM s1 hwJ ∧
  okM dB dU ∧ okDC prodBU (toFloat M 4) ∧
  okM lin.2.1 s1 ∧ okM lTerm radFac ∧ okM p1 area ∧ okM w1 w2 ∧ okM p2 p3 ∧
  okM p4 (M.add_rn float64One (toFloat M (1 / 10 ^ 10)))

def BoundsAtDiscsValid (M : ArithModel) (L : ArithLibsV5) (site : ℕ) {nT nX : ℕ}
    (hm : HoldMesh nT nX) (box : Box) (p : Piece) (i : Fin nT) (j : Fin nX)
    (s1 s2 : Disc) : Prop :=
  let okD (d : Disc) := DiscMonCentre d ∧ ‖d.c.val‖ ≤ omegaMax
  let okMul (a b : Disc) := ‖a.c.val‖ ≤ omegaMax ∧ ‖b.c.val‖ ≤ omegaMax ∧ ‖a.c.val * b.c.val‖ ≤ omegaMax
  let okEll (d : Disc) := okD d ∧
    ‖(⟨(M.sub_rn d.c.1 float64One).val, d.c.2.val⟩ : ℂ)‖ ≤ omegaMax ∧
    ‖(⟨(M.add_rn d.c.1 float64One).val, d.c.2.val⟩ : ℂ)‖ ≤ omegaMax ∧
    NormalOrZero d.c.1.val ∧ NormalOrZero d.c.2.val ∧ NormalOrZero d.r.val ∧
    NormalOrZero (d.c.1.val - 1) ∧ NormalOrZero (d.c.1.val + 1) ∧
    NormalOrZero (Real.sqrt (d.c.1.val ^ 2 + d.c.2.val ^ 2)) ∧
    NormalOrZero (Real.sqrt ((d.c.1.val - 1) ^ 2 + d.c.2.val ^ 2)) ∧
    NormalOrZero (Real.sqrt ((d.c.1.val + 1) ^ 2 + d.c.2.val ^ 2))
  let okUp (d : Disc) := okD d ∧
    NormalOrZero d.c.1.val ∧ NormalOrZero d.c.2.val ∧ NormalOrZero d.r.val ∧
    NormalOrZero (Real.sqrt (d.c.1.val ^ 2 + d.c.2.val ^ 2))
  let hw1 := L.divCardScalar (M.sub_rn p.b p.a) float64Two
  let m1 := L.divCardScalar (M.add_rn p.b p.a) float64Two
  let s1Hw := Disc.mulReal M L (site + 1) s1 hw1
  let outer := Disc.addReal M L site s1Hw m1
  let hw2 := L.divCardScalar (M.sub_rn p.u2 p.u1) float64Two
  let m2 := L.divCardScalar (M.add_rn p.u2 p.u1) float64Two
  let s2Hw := Disc.mulReal M L (site + 3) s2 hw2
  let inner := Disc.addReal M L (site + 2) s2Hw m2
  let outZ (st : ℕ) := Disc.mulReal M L (st + 1) outer float64Zero
  let constC (st : ℕ) (v : Float64Val) := Disc.addReal M L st (outZ st) v
  let outSq (st : ℕ) := Disc.mul M L (st + 8) (st + 9) (st + 10) (st + 11) outer outer
  let radC (st : ℕ) (c : Float64Val) := Disc.sub M L (st + 7) (constC st (M.mul_rn c c)) (outSq st)
  let lo := discCurve M L (site + 10) outer p.loKind p.loC
  let hi := discCurve M L (site + 30) outer p.hiKind p.hiC
  let hiLo := Disc.sub M L (site + 55) hi lo
  let hiLoIn := Disc.mul M L (site + 51) (site + 52) (site + 53) (site + 54) hiLo inner
  let wPM := Disc.add M L (site + 50) lo hiLoIn
  let rh := if p.kind = 0 then wPM else outer
  let z := if p.kind = 0 then outer else wPM
  let rhSq := Disc.mul M L (site + 65) (site + 66) (site + 67) (site + 68) rh rh
  let zSq := Disc.mul M L (site + 69) (site + 70) (site + 71) (site + 72) z z
  let rRad := Disc.add M L (site + 64) rhSq zSq
  let r := Disc.sqrt M L (site + 60) (site + 61) (site + 62) (site + 63) rRad
  let rL0 := Disc.addReal M L (site + 103) r hm.L0
  let invRL := Disc.inv M L (site + 100) (site + 101) (site + 102) rL0
  let s := Disc.mulReal M L (site + 104) invRL hm.L0
  let t := Disc.mul M L (site + 105) (site + 106) (site + 107) (site + 108) r invRL
  let ri := Disc.inv M L (site + 109) (site + 110) (site + 111) r
  let x := Disc.mul M L (site + 112) (site + 113) (site + 114) (site + 115) z ri
  let Q := Disc.mul M L (site + 116) (site + 117) (site + 118) (site + 119) rh ri
  let rcSq := libValue M (fun y => L.powIntHost 0 y 2) hm.rc
  let invRc2 := M.div_rn float64One rcSq
  let rSq := Disc.mul M L (site + 122) (site + 123) (site + 124) (site + 125) r r
  let rSqInv := Disc.mulReal M L (site + 121) rSq invRc2
  let w := Disc.addReal M L (site + 120) rSqInv float64One
  let wi := Disc.inv M L (site + 126) (site + 127) (site + 128) w
  let ht := hm.halfT M i; let hx := hm.halfX M j
  let tDiff := Disc.subReal M L (site + 131) t (hm.tKnots i.castSucc)
  let tSc := Disc.mulReal M L (site + 130) tDiff (M.div_rn float64One ht)
  let sDiff := Disc.subReal M L (site + 134) s (hm.sKnots M i.succ)
  let sSc := Disc.mulReal M L (site + 133) sDiff (M.div_rn float64One.neg ht)
  let xi := if leF (hm.tKnots i.succ) (toFloat M (1 / 2)) then
      Disc.subReal M L (site + 129) tSc float64One
    else Disc.addReal M L (site + 132) sSc float64One
  let xDiff := Disc.subReal M L (site + 137) x (hm.xKnots j.castSucc)
  let xSc := Disc.mulReal M L (site + 136) xDiff (M.div_rn float64One hx)
  let eta := Disc.subReal M L (site + 135) xSc float64One
  let rhDiff := Disc.subReal M L (site + 140) rh box.r1
  let rhSc := Disc.mulReal M L (site + 139) rhDiff (M.div_rn float64Two (M.sub_rn box.r2 box.r1))
  let uRho := Disc.subReal M L (site + 138) rhSc float64One
  let zDiff := Disc.subReal M L (site + 143) z box.z1
  let zSc := Disc.mulReal M L (site + 142) zDiff (M.div_rn float64Two (M.sub_rn box.z2 box.z1))
  let uZ := Disc.subReal M L (site + 141) zSc float64One
  let negWi := Disc.mulReal M L (site + 164) wi float64One.neg
  let oneSubWi := Disc.addReal M L (site + 163) negWi float64One
  (M.sub_rn p.b p.a).IsFin ∧ (M.add_rn p.b p.a).IsFin ∧ hw1.IsFin ∧ m1.IsFin ∧
  (M.sub_rn p.u2 p.u1).IsFin ∧ (M.add_rn p.u2 p.u1).IsFin ∧ hw2.IsFin ∧ m2.IsFin ∧
  (M.sub_rn box.r2 box.r1).IsFin ∧ 0 < (M.sub_rn box.r2 box.r1).val ∧
  (M.sub_rn box.z2 box.z1).IsFin ∧ 0 < (M.sub_rn box.z2 box.z1).val ∧
  okD s1Hw ∧ okD outer ∧ okD s2Hw ∧ okD inner ∧
  (p.loKind = 0 → okD (outZ (site + 10))) ∧
  (p.loKind = 2 → NormalOrZero (p.loC.val * p.loC.val) ∧ (M.mul_rn p.loC p.loC).IsFin ∧
    okD (outZ (site + 10)) ∧ okD (constC (site + 10) (M.mul_rn p.loC p.loC)) ∧
    okMul outer outer ∧ okD (outSq (site + 10)) ∧ DiscMonInvSqrt (radC (site + 10) p.loC)) ∧
  (p.hiKind = 0 → okD (outZ (site + 30))) ∧
  (p.hiKind = 2 → NormalOrZero (p.hiC.val * p.hiC.val) ∧ (M.mul_rn p.hiC p.hiC).IsFin ∧
    okD (outZ (site + 30)) ∧ okD (constC (site + 30) (M.mul_rn p.hiC p.hiC)) ∧
    okMul outer outer ∧ okD (outSq (site + 30)) ∧ DiscMonInvSqrt (radC (site + 30) p.hiC)) ∧
  okD lo ∧ okD hi ∧ okD hiLo ∧ okMul hiLo inner ∧ okD hiLoIn ∧ okD wPM ∧
  okD rh ∧ okD z ∧ okMul rh rh ∧ okD rhSq ∧ okMul z z ∧ okD zSq ∧
  DiscMonInvSqrt rRad ∧ DiscMonInvSqrt r ∧ DiscMonInvSqrt rL0 ∧ okD invRL ∧
  okMul r invRL ∧ okMul z ri ∧ okMul rh ri ∧ okMul r r ∧ okD rSq ∧ okD rSqInv ∧
  DiscMonInvSqrt w ∧
  NormalOrZero (hm.rc.val ^ (2 : ℤ)) ∧ hm.rc.val ^ (2 : ℤ) ≤ omegaMax ∧
  NormalOrZero (L.powIntHost 0 hm.rc.val 2) ∧ rcSq.IsFin ∧ 0 < rcSq.val ∧
  NormalOrZero (1 / rcSq.val) ∧
  NormalOrZero (1 / ht.val) ∧ NormalOrZero (1 / hx.val) ∧
  NormalOrZero (2 / (M.sub_rn box.r2 box.r1).val) ∧ NormalOrZero (2 / (M.sub_rn box.z2 box.z1).val) ∧
  (if leF (hm.tKnots i.succ) (toFloat M (1 / 2)) then okD tDiff ∧ okD tSc
   else (hm.sKnots M i.succ).IsFin ∧ okD sDiff ∧ okD sSc) ∧
  okD xDiff ∧ okD xSc ∧ okD rhDiff ∧ okD rhSc ∧ okD zDiff ∧ okD zSc ∧ okD negWi ∧
  okEll xi ∧ okEll eta ∧ okEll uRho ∧ okEll uZ ∧
  okUp t ∧ okUp s ∧ okUp x ∧ okUp Q ∧ okUp ri ∧ okUp oneSubWi ∧ okUp wi ∧
  (ltF w.r w.c.1 → NormalOrZero (w.r.val / (cabs M L (site + 144) w.c).val) ∧
    (0 < w.r.val → NormalOrZero (w.r.val / ‖w.c.val‖)) ∧
    NormalOrZero (Complex.arg w.c.val) ∧ NormalOrZero (L.cangle (site + 146) w.c.val))

end
end Rnd4cA

open NSOrbit.Rnd4a (leF ltF pyMax pyMin NormalOrZero)
open NSOrbit.Rnd4c
open NSOrbit.Rnd4cA
open NSOrbit.OutsideFactsV3 (csqrtExact IsSumTreeResult IsMatmulRealResult IsMatmulComplexResult)

def RND_361 : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5), OutsideFactsV5 M L →
  ∀ (s1 s2 s3 s4 : ℕ) (d1 d2 : Disc) (z w : ℂ) (o : ℝ) (oh : Float64Val),
    DiscMonCentre d1 → DiscMonCentre d2 → d1.InDisc z → d2.InDisc w →
    ((d1.add M L s1 d2).c.IsFin ∧ (d1.add M L s1 d2).r.IsFin ∧ ‖(d1.add M L s1 d2).c.val‖ ≤ omegaMax →
      (d1.add M L s1 d2).InDisc (z + w)) ∧
    ((d1.sub M L s1 d2).c.IsFin ∧ (d1.sub M L s1 d2).r.IsFin ∧ ‖(d1.sub M L s1 d2).c.val‖ ≤ omegaMax →
      (d1.sub M L s1 d2).InDisc (z - w)) ∧
    (‖d1.c.val‖ ≤ omegaMax ∧ ‖d2.c.val‖ ≤ omegaMax ∧ ‖d1.c.val * d2.c.val‖ ≤ omegaMax ∧
      (d1.mul M L s1 s2 s3 s4 d2).c.IsFin ∧ (d1.mul M L s1 s2 s3 s4 d2).r.IsFin ∧
      ‖(d1.mul M L s1 s2 s3 s4 d2).c.val‖ ≤ omegaMax →
      (d1.mul M L s1 s2 s3 s4 d2).InDisc (z * w)) ∧
    (RealFactorMon oh → |oh.val - o| ≤ 3 * u * |o| →
      (d1.mulReal M L s1 oh).c.IsFin ∧ (d1.mulReal M L s1 oh).r.IsFin ∧
      ‖(d1.mulReal M L s1 oh).c.val‖ ≤ omegaMax →
      (d1.mulReal M L s1 oh).InDisc (z * (o : ℂ))) ∧
    (oh.IsFin →
      ((d1.addReal M L s1 oh).c.IsFin ∧ (d1.addReal M L s1 oh).r.IsFin ∧
        ‖(d1.addReal M L s1 oh).c.val‖ ≤ omegaMax →
        (d1.addReal M L s1 oh).InDisc (z + (oh.val : ℂ))) ∧
      ((d1.subReal M L s1 oh).c.IsFin ∧ (d1.subReal M L s1 oh).r.IsFin ∧
        ‖(d1.subReal M L s1 oh).c.val‖ ≤ omegaMax →
        (d1.subReal M L s1 oh).InDisc (z - (oh.val : ℂ)))) ∧
    (DiscMonInvSqrt d1 → let di := d1.inv M L s1 s2 s3
      di.c.IsFin ∧ (di.r = .posInf ∨ di.r.IsFin) →
      di.InDiscOrInf z⁻¹ ∧ (di.r ≠ .posInf → ∀ q : ℂ, d1.InDisc q → q ≠ 0)) ∧
    (DiscMonInvSqrt d1 → let ds := d1.sqrt M L s1 s2 s3 s4
      ds.c.IsFin ∧ (ds.r = .posInf ∨ ds.r.IsFin) →
      ds.InDiscOrInf (csqrtExact z) ∧ (ds.r ≠ .posInf → ∀ q : ℂ, d1.InDisc q → 0 < q.re))

def RND_362 : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5), OutsideFactsV5 M L →
  ∀ (sU sM sP : ℕ) (d : Disc) (z : ℂ),
    d.InDisc z → 0 ≤ d.r.val →
    ‖d.c.val‖ ≤ omegaMax →
    ‖(⟨(M.sub_rn d.c.1 float64One).val, d.c.2.val⟩ : ℂ)‖ ≤ omegaMax →
    ‖(⟨(M.add_rn d.c.1 float64One).val, d.c.2.val⟩ : ℂ)‖ ≤ omegaMax →
    NormalOrZero d.c.1.val → NormalOrZero d.c.2.val → NormalOrZero d.r.val →
    NormalOrZero (d.c.1.val - 1) → NormalOrZero (d.c.1.val + 1) →
    NormalOrZero (Real.sqrt (d.c.1.val ^ 2 + d.c.2.val ^ 2)) →
    NormalOrZero (Real.sqrt ((d.c.1.val - 1) ^ 2 + d.c.2.val ^ 2)) →
    NormalOrZero (Real.sqrt ((d.c.1.val + 1) ^ 2 + d.c.2.val ^ 2)) →
    (d.upper M L sU).IsFin → (d.ellipse M L sM sP).IsFin →
    ‖z‖ ≤ (d.upper M L sU).val ∧ exactEllipseParam z ≤ (d.ellipse M L sM sP).val

def RND_363 : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5), OutsideFactsV5 M L →
  ∀ (sCos sSin sHyp : ℕ) (e : Fin 6),
    let rho := ellipsesRat e
    let a := (rho + 1 / rho) / 2
    let b := (rho - 1 / rho) / 2
    (∀ v : ℝ, 0 ≤ v → v ≤ Real.pi →
      ∃ k : Fin 28,
        (ellipseBoundary M L sCos sSin (ellipsesHeld M e) 28 k).InDisc
          ⟨a * Real.cos v, b * Real.sin v⟩) ∧
    (∀ z : ℂ, 0 ≤ z.im → (z.re / a) ^ 2 + (z.im / b) ^ 2 ≤ 1 →
      ∃ (ix : Fin 10) (iy : Fin 5),
    let p := ellipseFillCell M L sHyp (ellipsesHeld M e) 10 5 ix iy; p.2 = true ∧ p.1.InDisc z) ∧
  (∀ x : ℝ, -1 ≤ x → x ≤ 1 → ∃ k : Fin 4, (segmentDisc M 4 k).InDisc ⟨x, 0⟩) ∧
  (∀ x : ℝ, -1 ≤ x → x ≤ 1 → ∃ k : Fin 8, (segmentDisc M 8 k).InDisc ⟨x, 0⟩)

def RND_364 : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5), OutsideFactsV5 M L →
  (∀ (site : ℕ) {nT nX : ℕ} (hm : HoldMesh nT nX) (box : Box) (p : Piece)
    (i : Fin nT) (j : Fin nX) (s1 s2 : Disc) (z1 z2 : ℂ),
    p.kind < 2 → p.loKind < 3 → p.hiKind < 3 →
    hm.L0.IsFin → 0 < hm.L0.val → hm.rc.IsFin → 0 < hm.rc.val →
    (hm.tKnots i.castSucc).IsFin → (hm.tKnots i.succ).IsFin → (hm.tKnots i.succ).val < 1 →
    (hm.tKnots i.castSucc).val < (hm.tKnots i.succ).val →
    (hm.xKnots j.castSucc).IsFin → (hm.xKnots j.succ).IsFin →
    (hm.xKnots j.castSucc).val < (hm.xKnots j.succ).val →
    (hm.halfT M i).IsFin → 0 < (hm.halfT M i).val → (hm.halfX M j).IsFin → 0 < (hm.halfX M j).val →
    box.r1.IsFin → box.r2.IsFin → box.r1.val < box.r2.val →
    box.z1.IsFin → box.z2.IsFin → box.z1.val < box.z2.val →
    p.a.IsFin → p.b.IsFin → p.u1.IsFin → p.u2.IsFin → p.loC.IsFin → p.hiC.IsFin →
    DiscMonCentre s1 → DiscMonCentre s2 → s1.InDisc z1 → s2.InDisc z2 →
    RealFactorMon (L.divCardScalar (M.sub_rn p.b p.a) float64Two) →
    RealFactorMon (L.divCardScalar (M.sub_rn p.u2 p.u1) float64Two) →
    RealFactorMon (M.div_rn float64One (libValue M (fun y => L.powIntHost 0 y 2) hm.rc)) →
    RealFactorMon (M.div_rn float64One (hm.halfT M i)) →
    RealFactorMon (M.div_rn float64One (hm.halfX M j)) →
    RealFactorMon (M.div_rn float64Two (M.sub_rn box.r2 box.r1)) →
    RealFactorMon (M.div_rn float64Two (M.sub_rn box.z2 box.z1)) →
    BoundsAtDiscsValid M L site hm box p i j s1 s2 →
    let B := boundsAtDiscs M L site hm box p i j s1 s2; (∀ m : Fin 12, (B m).IsFin) →
    let (rh, z, r) := exactParamMapC p z1 z2
    let t := r / (r + (hm.L0.val : ℂ)); let s := (hm.L0.val : ℂ) / (r + (hm.L0.val : ℂ))
    let x := z / r; let Q := rh / r; let w := 1 + r * r / ((hm.rc.val ^ 2 : ℝ) : ℂ)
    let xi := (t - ((hm.tKnots i.castSucc).val : ℂ)) / (((hm.tKnots i.succ).val - (hm.tKnots i.castSucc).val : ℝ) : ℂ) * 2 - 1
    let eta := (x - ((hm.xKnots j.castSucc).val : ℂ)) / (((hm.xKnots j.succ).val - (hm.xKnots j.castSucc).val : ℝ) : ℂ) * 2 - 1
    let uR := (rh - (box.r1.val : ℂ)) * (2 / ((box.r2.val - box.r1.val : ℝ) : ℂ)) - 1
    let uZ := (z - (box.z1.val : ℂ)) * (2 / ((box.z2.val - box.z1.val : ℝ) : ℂ)) - 1
    exactEllipseParam xi ≤ (B 0).val ∧ exactEllipseParam eta ≤ (B 1).val ∧
    exactEllipseParam uR ≤ (B 2).val ∧ exactEllipseParam uZ ≤ (B 3).val ∧
    ‖t‖ ≤ (B 4).val ∧ ‖s‖ ≤ (B 5).val ∧ ‖x‖ ≤ (B 6).val ∧ ‖Q‖ ≤ (B 7).val ∧
    ‖r⁻¹‖ ≤ (B 8).val ∧ ‖1 - w⁻¹‖ ≤ (B 9).val ∧ ‖w⁻¹‖ ≤ (B 10).val ∧
    |Complex.arg w| / 2 ≤ (B 11).val) ∧
  (∀ (sCos sSin sHyp site : ℕ) {nT nX : ℕ} (hm : HoldMesh nT nX) (box : Box) (p : Piece)
    (i : Fin nT) (j : Fin nX) (axis : Fin 2) (e : Fin 6),
    p.kind < 2 → p.loKind < 3 → p.hiKind < 3 →
    hm.L0.IsFin → 0 < hm.L0.val → hm.rc.IsFin → 0 < hm.rc.val →
    (hm.tKnots i.castSucc).IsFin → (hm.tKnots i.succ).IsFin → (hm.tKnots i.succ).val < 1 →
    (hm.tKnots i.castSucc).val < (hm.tKnots i.succ).val →
    (hm.xKnots j.castSucc).IsFin → (hm.xKnots j.succ).IsFin →
    (hm.xKnots j.castSucc).val < (hm.xKnots j.succ).val →
    (hm.halfT M i).IsFin → 0 < (hm.halfT M i).val → (hm.halfX M j).IsFin → 0 < (hm.halfX M j).val →
    box.r1.IsFin → box.r2.IsFin → box.r1.val < box.r2.val →
    box.z1.IsFin → box.z2.IsFin → box.z1.val < box.z2.val →
    p.a.IsFin → p.b.IsFin → p.u1.IsFin → p.u2.IsFin → p.loC.IsFin → p.hiC.IsFin →
    RealFactorMon (L.divCardScalar (M.sub_rn p.b p.a) float64Two) →
    RealFactorMon (L.divCardScalar (M.sub_rn p.u2 p.u1) float64Two) →
    RealFactorMon (M.div_rn float64One (libValue M (fun y => L.powIntHost 0 y 2) hm.rc)) →
    RealFactorMon (M.div_rn float64One (hm.halfT M i)) →
    RealFactorMon (M.div_rn float64One (hm.halfX M j)) →
    RealFactorMon (M.div_rn float64Two (M.sub_rn box.r2 box.r1)) →
    RealFactorMon (M.div_rn float64Two (M.sub_rn box.z2 box.z1)) →
    (∀ q ∈ gridPairs M L sCos sSin sHyp axis e true, BoundsAtDiscsValid M L site hm box p i j q.1 q.2) →
    (∀ q ∈ gridPairs M L sCos sSin sHyp axis e false, BoundsAtDiscsValid M L site hm box p i j q.1 q.2) →
    let row := boundsGridRow M L sCos sSin sHyp site hm box p i j axis e
    (∀ m : Fin 12, (row m).IsFin) →
    let rho := ellipsesRat e; let a := (rho + 1 / rho) / 2; let b := (rho - 1 / rho) / 2
    (∀ zEll ∈ {z : ℂ | 0 ≤ z.im ∧ (z.re / a) ^ 2 + (z.im / b) ^ 2 ≤ 1}, ∀ xSeg ∈ Set.Icc (-1 : ℝ) 1,
      let z1 := if axis.val = 0 then zEll else ⟨xSeg, 0⟩
      let z2 := if axis.val = 0 then ⟨xSeg, 0⟩ else zEll
      ∃ q ∈ gridPairs M L sCos sSin sHyp axis e true,
        q.1.InDisc z1 ∧ q.2.InDisc z2 ∧ (∀ m : Fin 12, (boundsAtDiscs M L site hm box p i j q.1 q.2 m).IsFin)) ∧
    (∀ v ∈ Set.Icc (0 : ℝ) Real.pi, ∀ xSeg ∈ Set.Icc (-1 : ℝ) 1,
      let z1 := if axis.val = 0 then (⟨a * Real.cos v, b * Real.sin v⟩ : ℂ) else ⟨xSeg, 0⟩
      let z2 := if axis.val = 0 then (⟨xSeg, 0⟩ : ℂ) else ⟨a * Real.cos v, b * Real.sin v⟩
      let (rh, z, r) := exactParamMapC p z1 z2
      let t := r / (r + (hm.L0.val : ℂ)); let s := (hm.L0.val : ℂ) / (r + (hm.L0.val : ℂ))
      let x := z / r; let Q := rh / r; let w := 1 + r * r / ((hm.rc.val ^ 2 : ℝ) : ℂ)
      let xi := (t - ((hm.tKnots i.castSucc).val : ℂ)) / (((hm.tKnots i.succ).val - (hm.tKnots i.castSucc).val : ℝ) : ℂ) * 2 - 1
      let eta := (x - ((hm.xKnots j.castSucc).val : ℂ)) / (((hm.xKnots j.succ).val - (hm.xKnots j.castSucc).val : ℝ) : ℂ) * 2 - 1
      let uR := (rh - (box.r1.val : ℂ)) * (2 / ((box.r2.val - box.r1.val : ℝ) : ℂ)) - 1
      let uZ := (z - (box.z1.val : ℂ)) * (2 / ((box.z2.val - box.z1.val : ℝ) : ℂ)) - 1
      exactEllipseParam xi ≤ (row 0).val ∧ exactEllipseParam eta ≤ (row 1).val ∧
      exactEllipseParam uR ≤ (row 2).val ∧ exactEllipseParam uZ ≤ (row 3).val ∧
      ‖t‖ ≤ (row 4).val ∧ ‖s‖ ≤ (row 5).val ∧ ‖x‖ ≤ (row 6).val ∧ ‖Q‖ ≤ (row 7).val ∧
      ‖r⁻¹‖ ≤ (row 8).val ∧ ‖1 - w⁻¹‖ ≤ (row 9).val ∧ ‖w⁻¹‖ ≤ (row 10).val ∧
      |Complex.arg w| / 2 ≤ (row 11).val)) ∧
  (∀ (sitePow siteExp : ℕ) (isB mean : Bool) (gamma : ℤ)
    (beta kTheta w phase majInitU majInitD : Float64Val)
    (J : ℕ → ℕ → Fin 2 → Float64Val) (JEx : ℕ → ℕ → Fin 2 → ℝ)
    (t s x Q ri chi ch1 : Float64Val)
    (tEx sEx xEx QEx riEx chiEx ch1Ex phaseEx majInitUEx majInitDEx kEx wEx betaEx : ℝ),
    0 ≤ gamma → gamma ≤ 101 →
    0 ≤ betaEx → 0 ≤ kEx → 0 ≤ wEx → 0 ≤ phaseEx → 0 ≤ majInitUEx → 0 ≤ majInitDEx →
    wEx * betaEx / 2 ≤ 1000 → wEx * betaEx * phaseEx ≤ 1571 →
    0 ≤ tEx → 0 ≤ sEx → 0 ≤ xEx → 0 ≤ QEx → 0 ≤ riEx → 0 ≤ chiEx → 0 ≤ ch1Ex →
    (∀ a b f, 0 ≤ JEx a b f ∧ (J a b f).IsFin ∧ JEx a b f ≤ (J a b f).val) →
    t.IsFin ∧ tEx ≤ t.val → s.IsFin ∧ sEx ≤ s.val → x.IsFin ∧ xEx ≤ x.val →
    Q.IsFin ∧ QEx ≤ Q.val → ri.IsFin ∧ riEx ≤ ri.val → chi.IsFin ∧ chiEx ≤ chi.val →
    ch1.IsFin ∧ ch1Ex ≤ ch1.val → beta.IsFin ∧ betaEx ≤ beta.val →
    kTheta.IsFin ∧ kTheta.val = kEx → w.IsFin ∧ wEx ≤ w.val →
    phase.IsFin ∧ phaseEx ≤ phase.val →
    majInitU.IsFin ∧ majInitUEx ≤ majInitU.val →
    majInitD.IsFin ∧ majInitDEx ≤ majInitD.val →
    let res := holdFormMaj M L sitePow isB mean gamma beta kTheta w J t s x Q ri chi ch1
    let rad := clampMin (M.add_rn x Q) float64One
    let radEx := max (xEx + QEx) 1
    let arg := M.mul_rn (M.mul_rn w beta) phase
    let amp := libValue M (L.expCard siteExp) arg
    let uNorm := M.sqrt_rn (M.add_rn (M.add_rn (M.mul_rn (res.1 0) (res.1 0))
      (M.mul_rn (res.1 1) (res.1 1))) (M.mul_rn (res.1 2) (res.1 2)))
    let majTermU := M.mul_rn (M.mul_rn uNorm rad) amp
    let up9 := M.add_rn float64One (toFloat M (1 / 10 ^ 9))
    let majUpU := M.mul_rn (M.add_rn majInitU majTermU) up9
    let majOutU := if majUpU.IsFin then majUpU else .posInf
    let uEx := exactHoldFormU mean gamma betaEx kEx wEx JEx tEx sEx xEx QEx chiEx
    let dEx := exactHoldFormD mean gamma betaEx kEx wEx JEx tEx sEx xEx QEx riEx chiEx ch1Ex
    (mean = false → 0 < kEx ∧ 0 < kTheta.val) →
    HoldFormUNoUF M L sitePow mean gamma beta kTheta w J t s x Q chi →
    (isB = true → HoldFormDNoUF M L sitePow mean gamma beta kTheta w J t s x Q ri chi ch1) →
    (M.add_rn x Q).IsFin →
    (M.mul_rn w beta).IsFin → NormalOrZero (w.val * beta.val) →
    arg.IsFin → NormalOrZero ((M.mul_rn w beta).val * phase.val) →
    Real.exp arg.val ≤ omegaMax →
    (res.1 0).IsFin → (res.1 1).IsFin → (res.1 2).IsFin → amp.IsFin →
    NormalOrZero (res.1 0).val → NormalOrZero (res.1 1).val → NormalOrZero (res.1 2).val →
    NormalOrZero amp.val →
    NormalOrZero ((res.1 0).val * (res.1 0).val) →
    NormalOrZero ((res.1 1).val * (res.1 1).val) →
    NormalOrZero ((res.1 2).val * (res.1 2).val) →
    (M.mul_rn (res.1 0) (res.1 0)).IsFin → (M.mul_rn (res.1 1) (res.1 1)).IsFin →
    (M.mul_rn (res.1 2) (res.1 2)).IsFin →
    (M.add_rn (M.add_rn (M.mul_rn (res.1 0) (res.1 0)) (M.mul_rn (res.1 1) (res.1 1)))
      (M.mul_rn (res.1 2) (res.1 2))).IsFin →
    uNorm.IsFin → NormalOrZero (uNorm.val * rad.val) → (M.mul_rn uNorm rad).IsFin →
    NormalOrZero ((M.mul_rn uNorm rad).val * amp.val) → majTermU.IsFin →
    NormalOrZero ((M.add_rn majInitU majTermU).val * up9.val) →
    (majOutU = .posInf ∨
      majInitUEx + Real.sqrt (uEx 0 ^ 2 + uEx 1 ^ 2 + uEx 2 ^ 2) * radEx * Real.exp (wEx * betaEx * phaseEx) ≤
        majOutU.val) ∧
    (isB = false → res.2 = none) ∧
    (isB = true → ∃ D : Fin 3 → Fin 3 → Float64Val, res.2 = some D ∧
      let dSumSq := (List.finRange 3).foldl (fun acc r =>
        (List.finRange 3).foldl (fun a c => M.add_rn a (M.mul_rn (D r c) (D r c))) acc) float64Zero
      let dNorm := M.sqrt_rn dSumSq
      let radSq := M.mul_rn rad rad
      let majTermD := M.mul_rn (M.mul_rn dNorm radSq) amp
      let majUpD := M.mul_rn (M.add_rn majInitD majTermD) up9
      let majOutD := if majUpD.IsFin then majUpD else .posInf
      dSumSq.IsFin → dNorm.IsFin → NormalOrZero (rad.val * rad.val) → radSq.IsFin →
      NormalOrZero (dNorm.val * radSq.val) → (M.mul_rn dNorm radSq).IsFin →
      NormalOrZero ((M.mul_rn dNorm radSq).val * amp.val) → majTermD.IsFin →
      NormalOrZero ((M.add_rn majInitD majTermD).val * up9.val) →
      majOutD = .posInf ∨
        majInitDEx + Real.sqrt (∑ r : Fin 3, ∑ c : Fin 3, dEx r c ^ 2) * radEx ^ 2 *
          Real.exp (wEx * betaEx * phaseEx) ≤ majOutD.val))

def RND_365 : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5), OutsideFactsV5 M L →
  ∀ (cs : NSOrbit.Rnd3b.CoversSites) {nT nX : ℕ}
    (sm : NSOrbit.Rnd3b.StateMesh nT nX) (box : NSOrbit.Rnd3a.CellBox)
    (out : List NSOrbit.Rnd3b.Piece),
    sm.Valid M → 0 < sm.L0.val →
    StrictMono (fun i => (sm.tKnots i).val) →
    StrictMono (fun j => (sm.xKnots j).val) →
    0 ≤ box.r1.val → box.r1.val ≤ box.r2.val →
    0 ≤ box.z1.val → box.z1.val ≤ box.z2.val →
    NSOrbit.Rnd3b.IsPieces M L cs sm box out →
    (∀ p ∈ out, p.kind < 2) →
    ∀ (i : Fin nT) (j : Fin nX),
      MeasureTheory.volume
        (cellSet3b sm box i j \
          ⋃ p ∈ out.filter (fun p => decide (p.i = i.val ∧ p.j = j.val)), pieceSet3b p) = 0

def RND_366 : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5), OutsideFactsV5 M L →
  (∀ {nT nX : ℕ} (hm : HoldMesh nT nX) (i : Fin nT) (j : Fin nX)
    (p : Piece) (s1 s2 : Float64Val),
    p.kind < 2 → p.loKind < 3 → p.hiKind < 3 →
    s1.IsFin → s2.IsFin → |s1.val| ≤ 1 → |s2.val| ≤ 1 →
    0 ≤ p.a.val → p.a.val ≤ p.b.val → 0 ≤ p.u1.val → p.u1.val ≤ p.u2.val → p.u2.val ≤ 1 →
    p.a.IsFin → p.b.IsFin → p.u1.IsFin → p.u2.IsFin → p.loC.IsFin → p.hiC.IsFin →
    hm.L0.IsFin → 0 < hm.L0.val →
    (hm.tKnots i.castSucc).IsFin → (hm.tKnots i.succ).IsFin →
    0 < (hm.tKnots i.castSucc).val → (hm.tKnots i.castSucc).val < (hm.tKnots i.succ).val →
    (hm.tKnots i.succ).val < 1 →
    (hm.xKnots j.castSucc).IsFin → (hm.xKnots j.succ).IsFin →
    0 ≤ (hm.xKnots j.castSucc).val → (hm.xKnots j.castSucc).val < (hm.xKnots j.succ).val →
    (hm.xKnots j.succ).val ≤ 1 →
    let tI := (hm.tKnots i.castSucc).val
    let tI1 := (hm.tKnots i.succ).val
    let rI := hm.L0.val * tI / (1 - tI)
    let rI1 := hm.L0.val * tI1 / (1 - tI1)
    let Ro := rI1 * (1 + 11 / 10 ^ 10)
    rI1 ≤ 2 * rI →
    p.b.val ≤ (8702 / 10000) * Ro →
    (∀ v ∈ Set.Icc p.a.val p.b.val,
      0 ≤ exactCurveR p.loKind p.loC.val v ∧ exactCurveR p.loKind p.loC.val v ≤ Ro ∧
      0 ≤ exactCurveR p.hiKind p.hiC.val v ∧ exactCurveR p.hiKind p.hiC.val v ≤ Ro ∧
      exactCurveR p.loKind p.loC.val v ≤ exactCurveR p.hiKind p.hiC.val v ∧
      (p.loKind = 2 → 0 ≤ p.loC.val ∧ p.loC.val ≤ Ro ∧ (49 / 100) * p.loC.val ≤ exactCurveR 2 p.loC.val v) ∧
      (p.hiKind = 2 → 0 ≤ p.hiC.val ∧ p.hiC.val ≤ Ro ∧ (49 / 100) * p.hiC.val ≤ exactCurveR 2 p.hiC.val v)) →
    let (rh, z, r) := paramMapReal M L p s1 s2
    let (_, _, _, _, xi, eta) := quadLocalCoords M L hm i j rh z r
    let (_, zStar, rStar) := exactParamMapR p s1.val s2.val
    let tStar := rStar / (rStar + hm.L0.val); let xStar := zStar / rStar
    let hT := (tI1 - tI) / 2; let hX := ((hm.xKnots j.succ).val - (hm.xKnots j.castSucc).val) / 2
    let xiStar := (tStar - tI) / hT - 1; let etaStar := (xStar - (hm.xKnots j.castSucc).val) / hX - 1
    let tau := ⨆ t ∈ Set.Icc tI tI1, t * (1 - t)
    let mu := ⨆ t ∈ Set.Icc tI tI1, min t (1 - t)
    let q := ⨆ x ∈ Set.Icc (hm.xKnots j.castSucc).val (hm.xKnots j.succ).val, Real.sqrt (1 - x ^ 2)
    ParamMapNoUF M L p s1 s2 → QuadLocalNoUF M L hm i j rh z r →
    rh.IsFin → z.IsFin → r.IsFin → xi.IsFin → eta.IsFin →
    |xi.val| < 1 + 1 / 10 ^ 6 → |eta.val| < 1 + 1 / 10 ^ 6 →
    NormalOrZero rh.val → NormalOrZero z.val → NormalOrZero r.val →
    NormalOrZero (xi.val) → NormalOrZero (eta.val) →
    |xi.val - xiStar| ≤ (1 + 1 / 10 ^ 3) * (((286 / 10) * tau + 4 * mu) / hT + 8) * u ∧
    |eta.val - etaStar| ≤ (1 + 1 / 10 ^ 3) * (((266 / 10) * q + 3) / hX + 8) * u) ∧
  (∀ (box : Box) (p : Piece) (s1 s2 : Float64Val),
    p.kind < 2 → p.loKind < 3 → p.hiKind < 3 →
    s1.IsFin → s2.IsFin → |s1.val| ≤ 1 → |s2.val| ≤ 1 →
    0 ≤ p.a.val → p.a.val ≤ p.b.val → 0 ≤ p.u1.val → p.u1.val ≤ p.u2.val → p.u2.val ≤ 1 →
    p.a.IsFin → p.b.IsFin → p.u1.IsFin → p.u2.IsFin → p.loC.IsFin → p.hiC.IsFin →
    box.r1.IsFin → box.r2.IsFin → box.z1.IsFin → box.z2.IsFin →
    0 ≤ box.r1.val → box.r1.val < box.r2.val → 0 ≤ box.z1.val → box.z1.val < box.z2.val →
    let hK := box.r2.val - box.r1.val
    box.z2.val - box.z1.val = hK →
    let DK := Real.sqrt (box.r2.val ^ 2 + box.z2.val ^ 2)
    p.b.val ≤ DK * (1 + 1 / 10 ^ 12) →
    (∀ v ∈ Set.Icc p.a.val p.b.val,
      0 ≤ exactCurveR p.loKind p.loC.val v ∧ exactCurveR p.loKind p.loC.val v ≤ (205 / 100) * DK ∧
      0 ≤ exactCurveR p.hiKind p.hiC.val v ∧ exactCurveR p.hiKind p.hiC.val v ≤ (205 / 100) * DK ∧
      exactCurveR p.loKind p.loC.val v ≤ exactCurveR p.hiKind p.hiC.val v ∧
      (p.loKind = 2 → 0 ≤ p.loC.val ∧ p.loC.val ≤ (205 / 100) * DK ∧ (49 / 100) * p.loC.val ≤ exactCurveR 2 p.loC.val v) ∧
      (p.hiKind = 2 → 0 ≤ p.hiC.val ∧ p.hiC.val ≤ (205 / 100) * DK ∧ (49 / 100) * p.hiC.val ≤ exactCurveR 2 p.hiC.val v)) →
    let (rh, z, _) := paramMapReal M L p s1 s2
    let (rhoStar, zStar, _) := exactParamMapR p s1.val s2.val
    let uR := M.sub_rn (M.mul_rn (M.sub_rn rh box.r1) (M.div_rn float64Two (M.sub_rn box.r2 box.r1))) float64One
    let uZ := M.sub_rn (M.mul_rn (M.sub_rn z box.z1) (M.div_rn float64Two (M.sub_rn box.z2 box.z1))) float64One
    ParamMapNoUF M L p s1 s2 →
    (M.sub_rn box.r2 box.r1).IsFin → (M.sub_rn box.z2 box.z1).IsFin →
    (M.div_rn float64Two (M.sub_rn box.r2 box.r1)).IsFin →
    (M.div_rn float64Two (M.sub_rn box.z2 box.z1)).IsFin →
    NormalOrZero (2 / (M.sub_rn box.r2 box.r1).val) →
    NormalOrZero (2 / (M.sub_rn box.z2 box.z1).val) →
    (M.sub_rn rh box.r1).IsFin → (M.sub_rn z box.z1).IsFin →
    NormalOrZero ((M.sub_rn rh box.r1).val * (M.div_rn float64Two (M.sub_rn box.r2 box.r1)).val) →
    NormalOrZero ((M.sub_rn z box.z1).val * (M.div_rn float64Two (M.sub_rn box.z2 box.z1)).val) →
    |2 * (rhoStar - box.r1.val) / hK - 1| ≤ 1 + 1 / 10 ^ 6 →
    |2 * (zStar - box.z1.val) / hK - 1| ≤ 1 + 1 / 10 ^ 6 →
    rh.IsFin → z.IsFin → uR.IsFin → uZ.IsFin →
    NormalOrZero rh.val → NormalOrZero z.val →
    |rh.val - rhoStar| + |z.val - zStar| ≤ (246 / 10) * u * DK ∧
    |uR.val - (2 * (rhoStar - box.r1.val) / hK - 1)| +
      |uZ.val - (2 * (zStar - box.z1.val) / hK - 1)| ≤ ((492 / 10) * DK / hK + 14) * u)

def RND_367 : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5), OutsideFactsV5 M L →
  (∀ (a : ℕ) (xi eta : Float64Val) (xiStar etaStar tau mu q hT hX maxRing maxCol : ℝ)
    (V : Fin (a + 1) → Fin (a + 1) → CF) (jRe jIm : Float64Val),
    5 ≤ a → a ≤ 48 → 0 < hT → 0 < hX → 0 ≤ tau → 0 ≤ mu → mu ≤ 2 * tau →
    0 ≤ q → q ≤ 1 → 2 * hT ≤ tau * Real.log 2 →
    (43 * tau + 4 * mu) / hT ≤ maxRing →
    (40 * q + 4) / hX ≤ maxCol →
    xi.IsFin → eta.IsFin →
    |xi.val - xiStar| ≤ (1 + 1 / 10 ^ 3) * (((286 / 10) * tau + 4 * mu) / hT + 8) * u →
    |eta.val - etaStar| ≤ (1 + 1 / 10 ^ 3) * (((266 / 10) * q + 3) / hX + 8) * u →
    sampleAllowanceS a maxRing maxCol ≤ 9 / 10 ^ 10 →
    (∀ α β, (V α β).IsFin) →
    let aX := ellParamReal xiStar; let aE := ellParamReal etaStar
    let W := ∑ α : Fin (a + 1), ∑ β : Fin (a + 1), ‖(V α β).val‖ * aX ^ α.val * aE ^ β.val
    let prodBasis (p : Fin ((a + 1) * (a + 1))) : Float64Val :=
      M.mul_rn (legendreValues M L xi (p.val / (a + 1))) (legendreValues M L eta (p.val % (a + 1)))
    let vRe (p : Fin ((a + 1) * (a + 1))) : Float64Val :=
      (V ⟨p.val / (a + 1), Nat.div_lt_of_lt_mul p.isLt⟩ ⟨p.val % (a + 1), Nat.mod_lt _ (Nat.succ_pos a)⟩).1
    let vIm (p : Fin ((a + 1) * (a + 1))) : Float64Val :=
      (V ⟨p.val / (a + 1), Nat.div_lt_of_lt_mul p.isLt⟩ ⟨p.val % (a + 1), Nat.mod_lt _ (Nat.succ_pos a)⟩).2
    (∀ p, (prodBasis p).IsFin ∧
      NormalOrZero ((legendreValues M L xi (p.val / (a + 1))).val * (legendreValues M L eta (p.val % (a + 1))).val)) →
    IsMatmulRealNoUF M prodBasis vRe jRe → IsMatmulRealNoUF M prodBasis vIm jIm → jRe.IsFin → jIm.IsFin →
    ‖(⟨jRe.val, jIm.val⟩ : ℂ) - ∑ α : Fin (a + 1), ∑ β : Fin (a + 1),
      (V α β).val * (legendreReal α.val xiStar : ℂ) * (legendreReal β.val etaStar : ℂ)‖ ≤
      sampleAllowanceS a maxRing maxCol * W) ∧
  (∀ (d : ℕ) (hK DK : ℝ) (uR uZ : Float64Val) (uRStar uZStar : ℝ)
    (C : Fin (d + 1) → Fin (d + 1) → CF) (cRe cIm : Float64Val),
    6 ≤ d → d ≤ 12 → 0 < hK → NormalOrZero hK → (toFloat M hK).IsFin →
    NormalOrZero (toFloat M hK).val → 0 < (toFloat M hK).val → Real.sqrt 2 * hK ≤ DK →
    (d : ℝ) * ((d : ℝ) + 1) * (80 * DK / hK + 6) * u ≤ 9 / 10 ^ 10 →
    uR.IsFin → uZ.IsFin → |uR.val - uRStar| + |uZ.val - uZStar| ≤ ((492 / 10) * DK / hK + 14) * u →
    (∀ α β, (C α β).IsFin) →
    let aR := ellParamReal uRStar; let aZ := ellParamReal uZStar
    let bS := ∑ α : Fin (d + 1), ∑ β : Fin (d + 1),
      ‖(C α β).val‖ * (Real.sqrt (2 * (α.val : ℝ) + 1) * Real.sqrt (2 * (β.val : ℝ) + 1) / hK) *
        aR ^ α.val * aZ ^ β.val
    let normK (k : ℕ) := M.sqrt_rn (toFloat M ((2 * k + 1 : ℕ) : ℝ))
    let sqW := M.sqrt_rn (toFloat M hK)
    let pR (k : ℕ) := L.divCardScalar (M.mul_rn (legendreValues M L uR k) (normK k)) sqW
    let pZ (k : ℕ) := L.divCardScalar (M.mul_rn (legendreValues M L uZ k) (normK k)) sqW
    let prodB (p : Fin ((d + 1) * (d + 1))) : Float64Val :=
      M.mul_rn (pR (p.val / (d + 1))) (pZ (p.val % (d + 1)))
    let cR (p : Fin ((d + 1) * (d + 1))) : Float64Val :=
      (C ⟨p.val / (d + 1), Nat.div_lt_of_lt_mul p.isLt⟩ ⟨p.val % (d + 1), Nat.mod_lt _ (Nat.succ_pos d)⟩).1
    let cI (p : Fin ((d + 1) * (d + 1))) : Float64Val :=
      (C ⟨p.val / (d + 1), Nat.div_lt_of_lt_mul p.isLt⟩ ⟨p.val % (d + 1), Nat.mod_lt _ (Nat.succ_pos d)⟩).2
    (sqW.IsFin ∧ 0 < sqW.val ∧ NormalOrZero (1 / sqW.val) ∧ (M.div_rn float64One sqW).IsFin) →
    (∀ k ≤ d, (pR k).IsFin ∧ (pZ k).IsFin ∧
      NormalOrZero ((legendreValues M L uR k).val * (normK k).val) ∧
      NormalOrZero ((legendreValues M L uZ k).val * (normK k).val) ∧
      NormalOrZero ((M.mul_rn (legendreValues M L uR k) (normK k)).val * (M.div_rn float64One sqW).val) ∧
      NormalOrZero ((M.mul_rn (legendreValues M L uZ k) (normK k)).val * (M.div_rn float64One sqW).val)) →
    (∀ p, (prodB p).IsFin ∧
      NormalOrZero ((pR (p.val / (d + 1))).val * (pZ (p.val % (d + 1))).val)) →
    IsMatmulRealNoUF M prodB cR cRe → IsMatmulRealNoUF M prodB cI cIm → cRe.IsFin → cIm.IsFin →
    ‖(⟨cRe.val, cIm.val⟩ : ℂ) - ∑ α : Fin (d + 1), ∑ β : Fin (d + 1),
      (C α β).val * (Real.sqrt (2 * (α.val : ℝ) + 1) * Real.sqrt (2 * (β.val : ℝ) + 1) / hK) *
        (legendreReal α.val uRStar : ℂ) * (legendreReal β.val uZStar : ℂ)‖ ≤ (9 / 10 ^ 10) * bS) ∧
  (∀ (siteLog siteExp sitePow siteMul K : ℕ) (isB mean : Bool) (gamma : ℕ)
    (beta kTheta wPhase : Float64Val)
    (t s x Q ri chi ch1 : Float64Val)
    (tStar sStar xStar QStar riStar chiStar ch1Star yHeld yStar : ℝ)
    (tM sM xM QM riM chiM ch1M : ℝ)
    (JHeld : Fin K → ℕ → ℕ → Fin 2 → CF)
    (JStar JTrue : Fin K → ℕ → ℕ → Fin 2 → ℂ)
    (W EW : Fin K → ℕ → ℕ → Fin 2 → ℝ)
    (sHeld : Fin K → Fin (if isB then 12 else 3) → CF)
    (sStarF : Fin K → Fin (if isB then 12 else 3) → ℂ)
    (bSU bSD : Fin K → ℝ)
    (Mval rem : ℝ)
    (nodes weights : Fin 20 → Float64Val) (gEx wEx : Fin 20 → ℝ)
    (pU : Fin K → Fin 3 → Polynomial (Polynomial ℂ))
    (pD : Fin K → Fin 9 → Polynomial (Polynomial ℂ)),
    let phaseFac := (1 / 2) * beta.val * wPhase.val
    let halfB := M.mul_rn (toFloat M (1 / 2)) beta
    let facH := M.mul_rn halfB wPhase
    let argH := M.mul_rn facH (toFloat M (L.log1pCard siteLog yHeld))
    let phaseHeld : CF := (toFloat M (L.cexp siteExp (Complex.I * (argH.val : ℂ))).re,
      toFloat M (L.cexp siteExp (Complex.I * (argH.val : ℂ))).im)
    let phaseStar : ℂ := Complex.exp (Complex.I * (phaseFac : ℂ) * (Real.log (1 + yStar) : ℂ))
    let radM := max (xM + QM) 1
    let uMaj (l : Fin K) := exactHoldFormU mean (gamma : ℤ) beta.val |kTheta.val| |wPhase.val| (W l) tM sM xM QM chiM
    let dMaj (l : Fin K) := exactHoldFormD mean (gamma : ℤ) beta.val |kTheta.val| |wPhase.val| (W l) tM sM xM QM riM chiM ch1M
    let uEMaj (l : Fin K) := exactHoldFormU mean (gamma : ℤ) beta.val |kTheta.val| |wPhase.val| (EW l) tM sM xM QM chiM
    let dEMaj (l : Fin K) := exactHoldFormD mean (gamma : ℤ) beta.val |kTheta.val| |wPhase.val| (EW l) tM sM xM QM riM chiM ch1M
    let mTrueU (l : Fin K) := Real.sqrt (∑ c : Fin 3, uMaj l c ^ 2) * radM
    let mTrueD (l : Fin K) := Real.sqrt (∑ r : Fin 3, ∑ c : Fin 3, dMaj l r c ^ 2) * radM ^ 2
    let eTrueU (l : Fin K) := Real.sqrt (∑ c : Fin 3, uEMaj l c ^ 2) * radM
    let eTrueD (l : Fin K) := Real.sqrt (∑ r : Fin 3, ∑ c : Fin 3, dEMaj l r c ^ 2) * radM ^ 2
    let M'U := Real.sqrt (∑ l : Fin K, (bSU l + mTrueU l) ^ 2)
    let E'U := Real.sqrt (∑ l : Fin K, eTrueU l ^ 2)
    let M'D := Real.sqrt (∑ l : Fin K, (bSD l + mTrueD l) ^ 2)
    let E'D := Real.sqrt (∑ l : Fin K, eTrueD l ^ 2)
    gamma ≤ 101 → beta.IsFin → 0 ≤ beta.val → kTheta.IsFin → wPhase.IsFin →
    (mean = false → kTheta.val ≠ 0) → |phaseFac| ≤ 1000 →
    0 ≤ yStar → yStar ≤ 729 → |yHeld - yStar| ≤ 62 * u * yStar → -1 < yHeld →
    halfB.IsFin → facH.IsFin → (toFloat M (L.log1pCard siteLog yHeld)).IsFin → argH.IsFin →
    NormalOrZero ((toFloat M (1 / 2)).val * beta.val) →
    NormalOrZero (halfB.val * wPhase.val) →
    NormalOrZero (facH.val * (toFloat M (L.log1pCard siteLog yHeld)).val) →
    t.IsFin → s.IsFin → x.IsFin → Q.IsFin → ri.IsFin → chi.IsFin → ch1.IsFin →
    0 ≤ tStar → tStar ≤ tM → 0 ≤ sStar → sStar ≤ sM → 0 ≤ xStar → xStar ≤ xM →
    0 ≤ QStar → QStar ≤ QM → 0 ≤ riStar → riStar ≤ riM → 0 ≤ chiStar → chiStar ≤ chiM →
    0 ≤ ch1Star → ch1Star ≤ ch1M →
    |t.val - tStar| ≤ (315 / 10) * u * tM → |s.val - sStar| ≤ (315 / 10) * u * sM →
    |x.val - xStar| ≤ 40 * u * xM → |Q.val - QStar| ≤ 40 * u * QM →
    |ri.val - riStar| ≤ 30 * u * riM → |chi.val - chiStar| ≤ 65 * u * chiM →
    |ch1.val - ch1Star| ≤ 64 * u * ch1M →
    (∀ l a b f, 0 ≤ W l a b f ∧ 0 ≤ EW l a b f ∧ (JHeld l a b f).IsFin ∧
      ‖JStar l a b f‖ ≤ W l a b f ∧
      ‖(JHeld l a b f).val - JStar l a b f‖ ≤ (9 / 10 ^ 10) * W l a b f ∧
      ‖JStar l a b f - JTrue l a b f‖ ≤ EW l a b f) →
    (∀ l, 0 ≤ bSU l ∧ 0 ≤ bSD l ∧ (∀ c, (sHeld l c).IsFin) ∧
      Real.sqrt (∑ c : Fin 3, ‖(sHeld l ⟨c.val, by split_ifs <;> omega⟩).val -
        sStarF l ⟨c.val, by split_ifs <;> omega⟩‖ ^ 2) ≤ (9 / 10 ^ 10) * bSU l ∧
      Real.sqrt (∑ c : Fin 3, ‖sStarF l ⟨c.val, by split_ifs <;> omega⟩‖ ^ 2) ≤ bSU l ∧
      (∀ (hB : isB = true),
        Real.sqrt (∑ c : Fin 9, ‖(sHeld l ⟨3 + c.val, by rw [if_pos hB]; omega⟩).val -
          sStarF l ⟨3 + c.val, by rw [if_pos hB]; omega⟩‖ ^ 2) ≤ (9 / 10 ^ 10) * bSD l ∧
        Real.sqrt (∑ c : Fin 9, ‖sStarF l ⟨3 + c.val, by rw [if_pos hB]; omega⟩‖ ^ 2) ≤ bSD l)) →
    (∀ l, HoldFormCNoUF M L sitePow siteMul isB mean (gamma : ℤ) beta kTheta wPhase (JHeld l) t s x Q ri chi ch1) →
    0 ≤ rem → M'U + 10 ^ 9 * E'U ≤ Mval → (isB = true → M'D + 10 ^ 9 * E'D ≤ Mval) →
    GaussRuleTest 18 nodes weights gEx wEx →
    (∀ l c, (pU l c).natDegree ≤ 18 ∧ ∀ k, ((pU l c).coeff k).natDegree ≤ 18) →
    (∀ s1 ∈ Set.Icc (-1 : ℝ) 1, ∀ s2 ∈ Set.Icc (-1 : ℝ) 1,
      Real.sqrt (∑ l : Fin K, ∑ c : Fin 3, ‖((pU l c).eval (Polynomial.C (s1 : ℂ))).eval (s2 : ℂ)‖ ^ 2) ≤ M'U + rem) →
    (isB = true → (∀ l c, (pD l c).natDegree ≤ 18 ∧ ∀ k, ((pD l c).coeff k).natDegree ≤ 18) ∧
      (∀ s1 ∈ Set.Icc (-1 : ℝ) 1, ∀ s2 ∈ Set.Icc (-1 : ℝ) 1,
        Real.sqrt (∑ l : Fin K, ∑ c : Fin 9, ‖((pD l c).eval (Polynomial.C (s1 : ℂ))).eval (s2 : ℂ)‖ ^ 2) ≤ M'D + rem)) →
    let fHeldU (l : Fin K) := toCylC M x Q (holdFormC M L sitePow siteMul isB mean (gamma : ℤ)
      beta kTheta wPhase (JHeld l) t s x Q ri chi ch1).1
    let fStarU (l : Fin K) := toCylExact xStar QStar (holdFormExact isB mean (gamma : ℤ)
      beta.val kTheta.val wPhase.val (JStar l) tStar sStar xStar QStar riStar chiStar ch1Star).1
    let fTrueU (l : Fin K) := toCylExact xStar QStar (holdFormExact isB mean (gamma : ℤ)
      beta.val kTheta.val wPhase.val (JTrue l) tStar sStar xStar QStar riStar chiStar ch1Star).1
    let hHeldU (l : Fin K) (c : Fin 3) :=
      cSub M (libCValue2 M (L.cmul siteMul) (fHeldU l c) phaseHeld)
        (sHeld l ⟨c.val, by split_ifs <;> omega⟩)
    let hTrueU (l : Fin K) (c : Fin 3) :=
      fTrueU l c * phaseStar - sStarF l ⟨c.val, by split_ifs <;> omega⟩
    (∀ l c, NormalOrZero ‖(fHeldU l c).val * phaseHeld.val‖ ∧ ‖(fHeldU l c).val * phaseHeld.val‖ ≤ omegaMax ∧
      (libCValue2 M (L.cmul siteMul) (fHeldU l c) phaseHeld).IsFin ∧ (hHeldU l c).IsFin) →
    ‖L.cexp siteExp (Complex.I * (argH.val : ℂ)) - phaseStar‖ ≤ 134566 * u ∧
    (∀ α β : Fin 20,
      Real.sqrt (∑ l : Fin K, ∑ c : Fin 3, ‖(hHeldU l c).val - hTrueU l c‖ ^ 2) +
        Real.sqrt (∑ l : Fin K, ∑ c : Fin 3,
          ‖((pU l c).eval (Polynomial.C (gEx α : ℂ))).eval (gEx β : ℂ) -
            ((pU l c).eval (Polynomial.C ((nodes α).val : ℂ))).eval ((nodes β).val : ℂ)‖ ^ 2) ≤
        Mval / 10 ^ 9 + 2 * (18 : ℝ) ^ 2 * (2 / 10 ^ 15) * rem) ∧
    (∀ (hB : isB = true),
      ∃ DH : Fin K → Fin 3 → Fin 3 → CF,
        (∀ l, (holdFormC M L sitePow siteMul isB mean (gamma : ℤ) beta kTheta wPhase (JHeld l)
          t s x Q ri chi ch1).2 = some (DH l)) ∧
      let fHeldD (l : Fin K) : Fin 9 → CF :=
        let D1 r := toCylC M x Q (DH l r)
        let D2 c := toCylC M x Q (fun r => D1 r c)
        fun idx => D2 ⟨idx.val % 3, Nat.mod_lt _ (by omega)⟩ ⟨idx.val / 3, Nat.div_lt_of_lt_mul idx.isLt⟩
      let hHeldD (l : Fin K) (idx : Fin 9) :=
        cSub M (libCValue2 M (L.cmul siteMul) (fHeldD l idx) phaseHeld)
          (sHeld l ⟨3 + idx.val, by rw [if_pos hB]; omega⟩)
      ∀ (DT : Fin K → Fin 3 → Fin 3 → ℂ),
        (∀ l, (holdFormExact isB mean (gamma : ℤ) beta.val kTheta.val wPhase.val (JTrue l)
          tStar sStar xStar QStar riStar chiStar ch1Star).2 = some (DT l)) →
      let fTrueD (l : Fin K) : Fin 9 → ℂ :=
        let D1 r := toCylExact xStar QStar (DT l r)
        let D2 c := toCylExact xStar QStar (fun r => D1 r c)
        fun idx => D2 ⟨idx.val % 3, Nat.mod_lt _ (by omega)⟩ ⟨idx.val / 3, Nat.div_lt_of_lt_mul idx.isLt⟩
      let hTrueD (l : Fin K) (idx : Fin 9) :=
        fTrueD l idx * phaseStar - sStarF l ⟨3 + idx.val, by rw [if_pos hB]; omega⟩
      (∀ l idx, NormalOrZero ‖(fHeldD l idx).val * phaseHeld.val‖ ∧ ‖(fHeldD l idx).val * phaseHeld.val‖ ≤ omegaMax ∧
        (libCValue2 M (L.cmul siteMul) (fHeldD l idx) phaseHeld).IsFin ∧ (hHeldD l idx).IsFin) →
      ∀ α β : Fin 20,
        Real.sqrt (∑ l : Fin K, ∑ idx : Fin 9, ‖(hHeldD l idx).val - hTrueD l idx‖ ^ 2) +
          Real.sqrt (∑ l : Fin K, ∑ idx : Fin 9,
            ‖((pD l idx).eval (Polynomial.C (gEx α : ℂ))).eval (gEx β : ℂ) -
              ((pD l idx).eval (Polynomial.C ((nodes α).val : ℂ))).eval ((nodes β).val : ℂ)‖ ^ 2) ≤
          Mval / 10 ^ 9 + 2 * (18 : ℝ) ^ 2 * (2 / 10 ^ 15) * rem))

def RND_368 : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5), OutsideFactsV5 M L →
  ∀ (sPow sMat sAbs sSq sSum p nb nlT nlX a b K : ℕ) (hnb : 0 < nb) (hK : 0 < K)
    (hermiteMin gMax coefMax coefMin : ℝ)
    (tabT tabX D : Fin nb → Fin nb → Float64Val)
    (tabTEx tabXEx DEx : Fin nb → Fin nb → ℝ)
    (hT hX sTL sTR sXL sXR : Float64Val)
    (g : Fin nb → Fin nb → CF)
    (cMat vMat : Fin nb → Fin nb → CF)
    (aMat eMat : Fin nb → Fin nb → Float64Val)
    (vStar : Fin nb → Fin nb → ℂ)
    (V : Fin K → CF) (E : Fin K → Float64Val) (VStar : Fin K → ℂ),
    4 ≤ p → p + 1 ≤ 48 → nb = p + 2 → a + b ≤ 2 →
    (nlT = 2 ∨ nlT = 3) → (nlX = 2 ∨ nlX = 3) → K ≤ 48 →
    CellTableValid M hermiteMin gMax coefMax coefMin →
    hT.IsFin → 0 < hT.val → hX.IsFin → 0 < hX.val →
    sTL.IsFin → 0 < sTL.val → sTR.IsFin → 0 < sTR.val →
    sXL.IsFin → 0 < sXL.val → sXR.IsFin → 0 < sXR.val →
    (∀ r c, (tabT r c).IsFin ∧ |(tabT r c).val - tabTEx r c| ≤ u * |tabTEx r c| ∧ (tabTEx r c = 0 ∨ hermiteMin ≤ |tabTEx r c|)) →
    (∀ r c, (tabX r c).IsFin ∧ |(tabX r c).val - tabXEx r c| ≤ u * |tabXEx r c| ∧ (tabXEx r c = 0 ∨ hermiteMin ≤ |tabXEx r c|)) →
    (∀ r c, (D r c).IsFin ∧ 0 ≤ (D r c).val ∧ (D r c).val = DEx r c) →
    (∀ r c, (g r c).IsFin ∧ ‖(g r c).val‖ ≤ gMax ∧ (cMat r c).IsFin ∧ (vMat r c).IsFin ∧
      (aMat r c).IsFin ∧ (eMat r c).IsFin ∧ NormalOrZero (eMat r c).val) →
    (∀ r c, let Ht := hermiteScaled M L sPow nb p nlT tabT hT sTL sTR
      let Hx := hermiteScaled M L sPow nb p nlX tabX hX sXL sXR
      let Da := derivPow L sMat hnb D hT a; let Db := derivPow L sMat hnb D hX b
      let gR := fun r' c' => raisedModuliC M L sAbs (g r' c') (toFloat M (1 / 10 ^ 80))
      (NormalOrZero (hT.val / sTL.val) ∧ (M.div_rn hT sTL).IsFin ∧
       NormalOrZero (hT.val / sTR.val) ∧ (M.div_rn hT sTR).IsFin ∧
       NormalOrZero (hX.val / sXL.val) ∧ (M.div_rn hX sXL).IsFin ∧
       NormalOrZero (hX.val / sXR.val) ∧ (M.div_rn hX sXR).IsFin ∧
       (∀ k : ℕ, k ≤ 2 →
         NormalOrZero ((M.div_rn hT sTL).val ^ k) ∧ (M.div_rn hT sTL).val ^ k ≤ omegaMax ∧
         NormalOrZero ((M.div_rn hT sTR).val ^ k) ∧ (M.div_rn hT sTR).val ^ k ≤ omegaMax ∧
         NormalOrZero ((M.div_rn hX sXL).val ^ k) ∧ (M.div_rn hX sXL).val ^ k ≤ omegaMax ∧
         NormalOrZero ((M.div_rn hX sXR).val ^ k) ∧ (M.div_rn hX sXR).val ^ k ≤ omegaMax) ∧
       NormalOrZero (1 / hT.val) ∧ (M.div_rn float64One hT).IsFin ∧
       NormalOrZero (1 / hX.val) ∧ (M.div_rn float64One hX).IsFin) ∧
      (∀ r' c', (Ht r' c').IsFin ∧ (Hx r' c').IsFin ∧ (Da r' c').IsFin ∧ (Db r' c').IsFin ∧
        (gR r' c').IsFin ∧ NormalOrZero (Ht r' c').val ∧ NormalOrZero (Hx r' c').val ∧
        NormalOrZero (Da r' c').val ∧ NormalOrZero (Db r' c').val ∧
        NormalOrZero ((D r' c').val * (M.div_rn float64One hT).val) ∧
        NormalOrZero ((D r' c').val * (M.div_rn float64One hX).val) ∧
        (a = 2 → ∀ k, NormalOrZero ((L.divCardScalar (D r' k) hT).val * (L.divCardScalar (D k c') hT).val)) ∧
        (b = 2 → ∀ k, NormalOrZero ((L.divCardScalar (D r' k) hX).val * (L.divCardScalar (D k c') hX).val))) ∧
      (∃ tmp : Fin nb → Fin nb → CF,
        (∀ r' c', IsMatmulComplexResult M (fun k => (Ht r' k, float64Zero)) (fun k => g k c') (tmp r' c')) ∧
        IsMatmulComplexResult M (fun k => tmp r k) (fun k => (Hx c k, float64Zero)) (cMat r c)) ∧
      (∃ tmpV : Fin nb → Fin nb → CF,
        (∀ r' c', IsMatmulComplexResult M (fun k => (Da r' k, float64Zero)) (fun k => cMat k c') (tmpV r' c')) ∧
        IsMatmulComplexResult M (fun k => tmpV r k) (fun k => (Db c k, float64Zero)) (vMat r c)) ∧
      (∃ tmpA : Fin nb → Fin nb → Float64Val,
        (∀ r' c', IsMatmulRealNoUF M (fun k => (Ht r' k).abs) (fun k => gR k c') (tmpA r' c') ∧
          (tmpA r' c').IsFin ∧ NormalOrZero (tmpA r' c').val) ∧
        IsMatmulRealNoUF M (fun k => tmpA r k) (fun k => (Hx c k).abs) (aMat r c) ∧
        NormalOrZero (aMat r c).val) ∧
      (∃ tmpE : Fin nb → Fin nb → Float64Val,
        (∀ r' c', IsMatmulRealNoUF M (fun k => Da r' k) (fun k => aMat k c') (tmpE r' c') ∧
          (tmpE r' c').IsFin ∧ NormalOrZero (tmpE r' c').val) ∧
        ∃ eRaw, IsMatmulRealNoUF M (fun k => tmpE r k) (fun k => Db c k) eRaw ∧
          eRaw.IsFin ∧ NormalOrZero eRaw.val ∧
          NormalOrZero (eRaw.val * (toFloat M (1 / 10 ^ 13)).val) ∧
          eMat r c = M.mul_rn eRaw (toFloat M (1 / 10 ^ 13))) ∧
      (∀ r' c', vStar r' c' = ∑ k1 : Fin nb, ∑ k2 : Fin nb, ∑ k3 : Fin nb, ∑ k4 : Fin nb,
          ((exactDerivPow DEx hT.val a r' k1 * (tabTEx k1 k2 * (if k2.val < nlT then (hT.val / sTL.val) ^ k2.val
              else if p + nlT - 1 - nlT ≤ k2.val ∧ k2.val < p + nlT - 1
                then (hT.val / sTR.val) ^ (k2.val - (p + nlT - 1 - nlT))
              else if k2.val < p + nlT - 1 then 1 else 0)) *
            (tabXEx k4 k3 * (if k3.val < nlX then (hX.val / sXL.val) ^ k3.val
              else if p + nlX - 1 - nlX ≤ k3.val ∧ k3.val < p + nlX - 1
                then (hX.val / sXR.val) ^ (k3.val - (p + nlX - 1 - nlX))
              else if k3.val < p + nlX - 1 then 1 else 0)) *
            exactDerivPow DEx hX.val b c' k4 : ℝ) : ℂ) * (g k2 k3).val)) →
    (∀ r c, ‖(vMat r c).val - vStar r c‖ ≤ (eMat r c).val) ∧
    ((∀ l, (V l).IsFin ∧ ‖(V l).val‖ ≤ omegaMax ∧ (E l).IsFin ∧ 0 ≤ (E l).val ∧ ‖(V l).val - VStar l‖ ≤ (E l).val ∧
        let inner := raisedModuliR (M.add_rn (raisedModuliC M L sAbs (V l) (toFloat M (1 / 10 ^ 100)))
          (M.mul_rn (toFloat M (10 ^ 9)) (E l))) (toFloat M (1 / 10 ^ 100))
        inner.IsFin ∧ inner.val ^ (2 : ℤ) ≤ omegaMax) →
      (jetBound M L sAbs sSq sSum hK V E).IsFin →
      Real.sqrt (∑ l : Fin K, (‖(V l).val‖ + 10 ^ 9 * (E l).val) ^ 2) ≤ (jetBound M L sAbs sSq sSum hK V E).val ∧
      Real.sqrt (∑ l : Fin K, (‖VStar l‖ + (10 ^ 9 - 1) * (E l).val) ^ 2) ≤ (jetBound M L sAbs sSq sSum hK V E).val)

def RND_369 : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5), OutsideFactsV5 M L →
  ∀ (p : Piece) (nodes weights : Fin 20 → Float64Val) (gEx wEx : Fin 20 → ℝ),
    p.kind < 2 → p.loKind < 3 → p.hiKind < 3 →
    p.a.IsFin → p.b.IsFin → p.u1.IsFin → p.u2.IsFin → p.loC.IsFin → p.hiC.IsFin →
    0 ≤ p.a.val → p.a.val ≤ p.b.val → p.b.val ≤ 5799 →
    0 ≤ p.u1.val → p.u1.val ≤ p.u2.val →
    (∀ v ∈ Set.Icc p.a.val p.b.val,
      0 ≤ exactCurveR p.loKind p.loC.val v ∧ exactCurveR p.loKind p.loC.val v ≤ 5799 ∧
      0 ≤ exactCurveR p.hiKind p.hiC.val v ∧ exactCurveR p.hiKind p.hiC.val v ≤ 5799 ∧
      (p.loKind = 2 → 0 < p.loC.val ∧ p.loC.val ≤ 5799 ∧ (49 / 100) * p.loC.val ≤ exactCurveR 2 p.loC.val v) ∧
      (p.hiKind = 2 → 0 < p.hiC.val ∧ p.hiC.val ≤ 5799 ∧ (49 / 100) * p.hiC.val ≤ exactCurveR 2 p.hiC.val v)) →
    (pieceWeight M p).2 →
    GaussRuleTest 18 nodes weights gEx wEx →
    (∀ α, |gEx α| ≤ 99313 / 100000 ∧ 176 / 10000 ≤ wEx α) →
    let lin := (pieceWeight M p).1
    let gA := max (upperTangentR M p p.a.val - exactCurveR p.loKind p.loC.val p.a.val) 0
    let gB := max (upperTangentR M p p.b.val - exactCurveR p.loKind p.loC.val p.b.val) 0
    let vMax := max (max (upperTangentR M p p.a.val) (upperTangentR M p p.b.val))
      (max (exactCurveR p.loKind p.loC.val p.a.val) (exactCurveR p.loKind p.loC.val p.b.val))
    lin.1.IsFin → lin.2.1.IsFin → lin.2.2.IsFin →
    ∀ α β : Fin 20,
      let jac := heldJac M L p lin (nodes α) (weights α) (weights β)
      let vEx := (p.a.val + p.b.val) / 2 + gEx α * ((p.b.val - p.a.val) / 2)
      let jStar := ((gA + gB) / 2 + ((gB - gA) / 2) * gEx α) *
        (if p.kind = 1 then vEx else vMax) * ((p.b.val - p.a.val) * (p.u2.val - p.u1.val) / 4)
      PieceJacNoUF M L p lin (nodes α) (weights α) (weights β) →
      jac.IsFin → NormalOrZero jac.val →
      jStar * wEx α * wEx β ≤ jac.val

def RND_370 : Prop :=
  ∀ (d N : ℕ) (r1 r2 : ℝ) (P : Fin N → Polynomial ℂ),
    1 ≤ d → 0 ≤ r1 → r1 < r2 → (∀ k, (P k).natDegree ≤ d) →
    (∫ ρ in r1..r2, ρ * (∑ k : Fin N, ‖(P k).eval (ρ : ℂ)‖ ^ 2)) ≤
      (r2 - (r2 - r1) / (4 * ((d : ℝ) + 1) ^ 2)) *
        (∫ ρ in r1..r2, ∑ k : Fin N, ‖(P k).eval (ρ : ℂ)‖ ^ 2)

def RND_371 : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5), OutsideFactsV5 M L →
  ∀ (sl : SumLimits),
  (∀ (sSq sSum nP : ℕ) (hnP : 0 < nP)
    (gaussSq rem jacSum : Fin nP → Float64Val)
    (gTerms jTerms : Fin nP → Fin 400 → Float64Val)
    (gStar jStar : Fin nP → ℝ),
    nP ≤ sl.nPieces →
    (∀ k, (gaussSq k).IsFin ∧ (rem k).IsFin ∧ (jacSum k).IsFin ∧ 0 ≤ (rem k).val ∧ 0 ≤ gStar k ∧ 0 ≤ jStar k ∧
      (∀ t, 0 ≤ (gTerms k t).val ∧ 0 ≤ (jTerms k t).val) ∧ IsSumTreeResult M (gTerms k) (gaussSq k) ∧
      IsSumTreeResult M (jTerms k) (jacSum k) ∧ gStar k = ∑ t : Fin 400, (gTerms k t).val ∧
      jStar k = ∑ t : Fin 400, (jTerms k t).val ∧
      let s := M.add_rn (M.sqrt_rn (gaussSq k)) (M.mul_rn (rem k) (M.sqrt_rn (jacSum k)))
      NormalOrZero (Real.sqrt (gaussSq k).val) ∧ NormalOrZero (Real.sqrt (jacSum k).val) ∧
      NormalOrZero ((rem k).val * (M.sqrt_rn (jacSum k)).val) ∧ s.IsFin ∧
      NormalOrZero (s.val ^ (2 : ℤ)) ∧ s.val ^ (2 : ℤ) ≤ omegaMax ∧
      NormalOrZero (L.powIntCard sSq s.val 2)) →
    (cellE2Outer M L sSq sSum hnP gaussSq rem jacSum).IsFin →
    (1 + 1 / 10 ^ 6) * (∑ k : Fin nP, (Real.sqrt (gStar k) + (rem k).val * Real.sqrt (jStar k)) ^ 2) ≤
      (cellE2Outer M L sSq sSum hnP gaussSq rem jacSum).val) ∧
  (∀ (sAbs sSq sSum d nE : ℕ) (hnE : 0 < nE) (hK r2 DK : ℝ) (r2F : Float64Val)
    (C : Fin nE → CF),
    1 ≤ d → d ≤ 12 → nE ≤ 180 * 48 * 9 * 169 → 0 < hK → 0 < r2 → r2 ≤ DK →
    (d : ℝ) * ((d : ℝ) + 1) * (80 * DK / hK + 6) * u ≤ 9 / 10 ^ 10 →
    r2F.IsFin → r2F.val = r2 → (∀ k, (C k).IsFin ∧ ‖(C k).val‖ ≤ omegaMax) →
    (∀ k, let rm := raisedModuliC M L sAbs (C k) (toFloat M (1 / 10 ^ 60))
      let rmSq := libValue M (fun y => L.powIntCard sSq y 2) rm
      NormalOrZero (rm.val ^ (2 : ℤ)) ∧ rm.val ^ (2 : ℤ) ≤ omegaMax ∧
      NormalOrZero (L.powIntCard sSq rm.val 2) ∧ rmSq.IsFin ∧
      NormalOrZero (rmSq.val * r2F.val) ∧ (M.mul_rn rmSq r2F).IsFin ∧
      NormalOrZero ((M.mul_rn rmSq r2F).val * (M.add_rn float64One (toFloat M (1 / 10 ^ 12))).val)) →
    (cellE2Inner M L sAbs sSq sSum hnE C r2F).IsFin →
    (1 + 1 / 10 ^ 6) * ((r2 - hK / (4 * ((d : ℝ) + 1) ^ 2)) * ∑ k : Fin nE, ‖(C k).val‖ ^ 2) ≤
      (cellE2Inner M L sAbs sSq sSum hnE C r2F).val) ∧
  (∀ (nCells nModes : ℕ) (e2Held : Fin nCells → Fin nModes → Float64Val)
    (e2Star : Fin nCells → Fin nModes → ℝ) (mult : Fin nModes → Float64Val)
    (round2 : Float64Val) (cellModeSum : Float64Val),
    nCells ≤ sl.nCells → nModes ≤ sl.nModes →
    (∀ m, mult m = float64One ∨ mult m = float64Two) →
    (∀ c m, 0 ≤ e2Star c m ∧ (e2Held c m).IsFin ∧ (1 + 1 / 10 ^ 6) * e2Star c m ≤ (e2Held c m).val) →
    round2.IsFin → 0 ≤ round2.val → cellModeSum.IsFin →
    (∀ c, ∀ (sm : Float64Val), IsSumTreeResult M (fun m => M.mul_rn (e2Held c m) (mult m)) sm →
      let up12 := M.add_rn float64One (toFloat M (1 / 10 ^ 12))
      (M.mul_rn sm up12).IsFin →
      (1 + 1 / 10 ^ 6) * (∑ m : Fin nModes, e2Star c m * (mult m).val) ≤ (M.mul_rn sm up12).val) ∧
    (∀ (e2Cell : Fin nCells → Float64Val) (e2CellStar : Fin nCells → ℝ) (tot : Float64Val),
      (∀ c, 0 ≤ e2CellStar c ∧ (e2Cell c).IsFin ∧ (1 + 1 / 10 ^ 6) * e2CellStar c ≤ (e2Cell c).val) →
      IsSumTreeResult M e2Cell tot → tot.IsFin →
      let up12 := M.add_rn float64One (toFloat M (1 / 10 ^ 12))
      let s4c := M.mul_rn (M.mul_rn tot (toFloat M 4)) (toFloat M piDouble)
      s4c.IsFin → (M.mul_rn (M.sqrt_rn s4c) up12).IsFin →
      NormalOrZero (tot.val * (toFloat M 4).val) →
      NormalOrZero ((M.mul_rn tot (toFloat M 4)).val * (toFloat M piDouble).val) →
      Real.sqrt (4 * Real.pi * ∑ c : Fin nCells, e2CellStar c) ≤ (M.mul_rn (M.sqrt_rn s4c) up12).val) ∧
    (IsSumTreeResult M (fun p : Fin (nCells * nModes) =>
      let hm : 0 < nModes := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt p.isLt)
      M.mul_rn (e2Held ⟨p.val / nModes, Nat.div_lt_of_lt_mul (mul_comm nCells nModes ▸ p.isLt)⟩
        ⟨p.val % nModes, Nat.mod_lt _ hm⟩)
        (mult ⟨p.val % nModes, Nat.mod_lt _ hm⟩)) cellModeSum →
      let up12 := M.add_rn float64One (toFloat M (1 / 10 ^ 12))
      let fourPi := M.mul_rn (toFloat M 4) (toFloat M piDouble)
      let s4 := M.mul_rn (M.mul_rn cellModeSum fourPi) up12
      let frob := M.add_rn (M.sqrt_rn s4) (M.sqrt_rn round2)
      s4.IsFin → frob.IsFin → (M.mul_rn frob up12).IsFin →
      NormalOrZero (cellModeSum.val * fourPi.val) →
      NormalOrZero ((M.mul_rn cellModeSum fourPi).val * up12.val) →
      4 * Real.pi * (∑ c : Fin nCells, ∑ m : Fin nModes, e2Star c m * (mult m).val) ≤ s4.val ∧
      Real.sqrt (4 * Real.pi * (∑ c : Fin nCells, ∑ m : Fin nModes, e2Star c m * (mult m).val)) +
        Real.sqrt round2.val ≤ (M.mul_rn frob up12).val))

def RND_372 : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5), OutsideFactsV5 M L →
  ∀ (sLog sPow N : ℕ) (maj : Fin 2 → Fin 6 → Float64Val)
    (majStar : Fin 2 → Fin 6 → ℝ) (epsSStar : ℝ),
    1 ≤ N → N ≤ 18 →
    (∀ ax e, 0 ≤ majStar ax e ∧ (maj ax e).IsFin ∧
      (1 + 9 / 10 ^ 10) * majStar ax e ≤ (maj ax e).val ∧
      ((maj ax e).val = 0 ∨ (2 : ℝ) ^ (-900 : ℤ) ≤ (maj ax e).val)) →
    0 ≤ epsSStar →
    (∀ ax e, epsSStar ≤ (1 / 10 ^ 9) * majStar ax e) →
    let leb := lebesgueHeld M L sLog N
    let (rem, epsS) := quadRem M L sPow N maj leb
    let chebStar (ax : Fin 2) :=
      ⨅ e : Fin 6, 2 * majStar ax e / (ellipsesRat e - 1) * (ellipsesRat e) ^ (-(N : ℝ))
    let lamStar := 242 / 100 + (4 / Real.pi ^ 2) * (1 + Real.log (N : ℝ))
    leb.IsFin → rem.IsFin → epsS.IsFin →
    lamStar ≤ leb.val ∧
    epsSStar ≤ epsS.val ∧
    2 * (chebStar 0 + lamStar * chebStar 1) + epsSStar ≤ rem.val

def RND_373 : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5), OutsideFactsV5 M L →
  (∀ (sPow p nLev a b : ℕ) (h r2 : Float64Val) (nonzeroMode : Bool)
    (leftH rightH : Fin nLev → Fin (p + 1) → Float64Val)
    (leftEx rightEx : Fin nLev → Fin (p + 1) → ℝ)
    (midRe midIm : Fin nLev → Fin (p + 1) → Fin (p + 1) → Float64Val)
    (midEx : Fin nLev → Fin (p + 1) → Fin (p + 1) → ℂ)
    (vReAcc vImAcc mAcc : Fin (nLev + 1) → Float64Val),
    5 ≤ p → p ≤ 11 → nLev ≤ 21 → a ≤ p + 1 → b ≤ p + 1 →
    h.IsFin → 0 < h.val → r2.IsFin → 0 ≤ r2.val →
    (∀ lv k, (leftH lv k).IsFin ∧ |(leftH lv k).val - leftEx lv k| ≤ u * |leftEx lv k| ∧
      (rightH lv k).IsFin ∧ |(rightH lv k).val - rightEx lv k| ≤ u * |rightEx lv k|) →
    (∀ lv i j, (midRe lv i j).IsFin ∧ (midIm lv i j).IsFin ∧
      |(midRe lv i j).val - (midEx lv i j).re| ≤ u * |(midEx lv i j).re| ∧
      |(midIm lv i j).val - (midEx lv i j).im| ≤ u * |(midEx lv i j).im|) →
    vReAcc 0 = float64Zero → vImAcc 0 = float64Zero → mAcc 0 = float64Zero →
    (∀ lv : Fin nLev,
      ∃ (tRe tIm tM : Fin (p + 1) → Float64Val) (sRe sIm sM : Float64Val),
        (∀ j, IsMatmulRealNoUF M (leftH lv) (fun i => midRe lv i j) (tRe j) ∧
          IsMatmulRealNoUF M (leftH lv) (fun i => midIm lv i j) (tIm j) ∧
          IsMatmulRealNoUF M (fun i => (leftH lv i).abs)
            (fun i => M.add_rn (midRe lv i j).abs (midIm lv i j).abs) (tM j) ∧
          (∀ i, (M.add_rn (midRe lv i j).abs (midIm lv i j).abs).IsFin) ∧
          (tRe j).IsFin ∧ (tIm j).IsFin ∧ (tM j).IsFin ∧
          NormalOrZero (tRe j).val ∧ NormalOrZero (tIm j).val ∧ NormalOrZero (tM j).val) ∧
        IsMatmulRealNoUF M tRe (rightH lv) sRe ∧ IsMatmulRealNoUF M tIm (rightH lv) sIm ∧
        IsMatmulRealNoUF M tM (fun j => (rightH lv j).abs) sM ∧
        sRe.IsFin ∧ sIm.IsFin ∧ sM.IsFin ∧
        NormalOrZero sRe.val ∧ NormalOrZero sIm.val ∧ NormalOrZero sM.val ∧
        vReAcc lv.succ = M.add_rn (vReAcc lv.castSucc) sRe ∧
        vImAcc lv.succ = M.add_rn (vImAcc lv.castSucc) sIm ∧
        mAcc lv.succ = M.add_rn (mAcc lv.castSucc) sM ∧
        (vReAcc lv.succ).IsFin ∧ (vImAcc lv.succ).IsFin ∧ (mAcc lv.succ).IsFin) →
    let q (k : ℕ) := M.add_rn (M.mul_rn float64Two (toFloat M (k : ℝ))) float64One
    let ortho := M.div_rn h (M.sqrt_rn (M.mul_rn (q a) (q b)))
    let vReF := M.mul_rn (vReAcc (Fin.last nLev)) ortho
    let vImF := M.mul_rn (vImAcc (Fin.last nLev)) ortho
    let mVal := mAcc (Fin.last nLev)
    let orthoEx := h.val / Real.sqrt ((2 * (a : ℝ) + 1) * (2 * (b : ℝ) + 1))
    let vEx : ℂ := (∑ lv : Fin nLev, ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
      (leftEx lv i : ℂ) * midEx lv i j * (rightEx lv j : ℂ)) * (orthoEx : ℂ)
    let mult : ℝ := if nonzeroMode then 2 else 1
    let e2 := splineColErr64 M L sPow p h r2 a b mVal nonzeroMode
    let gamma := M.mul_rn (toFloat M ((2 * p + 30 : ℕ) : ℝ)) (toFloat M ((2 : ℝ) ^ (-53 : ℤ)))
    let gm := M.mul_rn gamma mVal
    let gmo := M.mul_rn gm ortho
    let tail := M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn (toFloat M 4) (toFloat M piDouble)) r2)
      (if nonzeroMode then float64Two else float64One)) (toFloat M (1001 / 1000))
    vReF.IsFin → vImF.IsFin → mVal.IsFin → e2.IsFin →
    NormalOrZero (h.val / (M.sqrt_rn (M.mul_rn (q a) (q b))).val) →
    NormalOrZero ortho.val → NormalOrZero vReF.val → NormalOrZero vImF.val → NormalOrZero mVal.val →
    NormalOrZero ((vReAcc (Fin.last nLev)).val * ortho.val) →
    NormalOrZero ((vImAcc (Fin.last nLev)).val * ortho.val) →
    NormalOrZero (gamma.val * mVal.val) → gm.IsFin →
    NormalOrZero (gm.val * ortho.val) → gmo.IsFin →
    NormalOrZero (gmo.val ^ (2 : ℤ)) → gmo.val ^ (2 : ℤ) ≤ omegaMax →
    NormalOrZero (L.powIntHost sPow gmo.val 2) →
    (libValue M (fun y => L.powIntHost sPow y 2) gmo).IsFin → tail.IsFin →
    NormalOrZero ((libValue M (fun y => L.powIntHost sPow y 2) gmo).val * tail.val) →
    (1 + 1 / 10 ^ 4) * (4 * Real.pi * r2.val * mult * ‖(⟨vReF.val, vImF.val⟩ : ℂ) - vEx‖ ^ 2) ≤
      e2.val) ∧
  (∀ (nTerms : ℕ) (terms : Fin nTerms → Float64Val)
    (errSq : Fin nTerms → ℝ) (e2K : Float64Val),
    0 < nTerms → nTerms ≤ 180 * 48 * 9 * 169 →
    (∀ t, 0 ≤ errSq t ∧ (terms t).IsFin ∧ (1 + 1 / 10 ^ 4) * errSq t ≤ (terms t).val) →
    IsSumTreeResult M terms e2K → e2K.IsFin → ∑ t : Fin nTerms, errSq t ≤ e2K.val)

end NSOrbit
