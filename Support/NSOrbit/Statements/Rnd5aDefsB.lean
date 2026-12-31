import NSOrbit.Statements.Rnd5aDefsA

open scoped BigOperators Classical
open NSOrbit.Rnd3a

namespace NSOrbit

namespace Rnd5a

noncomputable section

def quarterF : Float64Val :=
  .finite ((2 : ℝ) ^ (-2 : ℤ)) (RoundingBallsAux.isFloat64_zpow (-2) (by norm_num) (by norm_num))
def eighthF : Float64Val :=
  .finite ((2 : ℝ) ^ (-3 : ℤ)) (RoundingBallsAux.isFloat64_zpow (-3) (by norm_num) (by norm_num))
def twoF : Float64Val :=
  .finite ((2 : ℝ) ^ (1 : ℤ)) (RoundingBallsAux.isFloat64_zpow 1 (by norm_num) (by norm_num))
def fourF : Float64Val :=
  .finite ((2 : ℝ) ^ (2 : ℤ)) (RoundingBallsAux.isFloat64_zpow 2 (by norm_num) (by norm_num))
def nineF (M : ArithModel) : Float64Val := toFloat M 9
def tenInvF (M : ArithModel) : Float64Val := toFloat M (1 / 10)
def firstRingFactor (M : ArithModel) : Float64Val := toFloat M (1011 / 1000)

def tailShares (M : ArithModel) : List Float64Val :=
  [float64Zero, eighthF, quarterF, halfF, toFloat M (3 / 4)]

def sqrt7_2 (M : ArithModel) (L : ArithLibsV5) : Float64Val :=
  M.mul_rn (toFloat M (L.powHost pySite (7 / 2) (1 / 2))) (oneAdd1e15 M)

def sqrt2F (M : ArithModel) (L : ArithLibsV5) : Float64Val :=
  toFloat M (L.powHost pySite 2 (1 / 2))

def pow3 (M : ArithModel) (L : ArithLibsV5) (site : ℕ) (x : Float64Val) : Float64Val :=
  match x with
  | .finite v _ => toFloat M (L.powIntHost site v 3)
  | _ => .nan

def sqrtHost (M : ArithModel) (L : ArithLibsV5) (site : ℕ) (x : Float64Val) : Float64Val :=
  match x with
  | .finite v _ => toFloat M (L.powHost site v (1 / 2))
  | _ => .nan

def nanToInfPos : Float64Val → Float64Val
  | .nan | .posInf => .posInf
  | x => x

def nanToInfZero : Float64Val → Float64Val
  | .nan => float64Zero
  | .posInf => .posInf
  | x => x

def tailArea (M : ArithModel) (L : ArithLibsV5) (sUp L0 h : Float64Val) : Float64Val :=
  M.div_rn (M.mul_rn (L.npSquare sUp) h) L0

def tailVelocity (M : ArithModel) (tUp sUp h : Float64Val) : Float64Val :=
  M.mul_rn (M.mul_rn tUp sUp) h

def tailGradient (M : ArithModel) (L : ArithLibsV5) (site3 : ℕ) (first : Bool)
    (gradFirst sUp h invT L0sq : Float64Val) : Float64Val :=
  if first then gradFirst
  else M.div_rn (M.mul_rn (M.mul_rn (pow3 M L site3 sUp) h) invT) L0sq

def tailScaledGrad (M : ArithModel) (L : ArithLibsV5) (first : Bool)
    (gradFirst L0sq sLo sUp h invT : Float64Val) : Float64Val :=
  if first then M.div_rn (M.mul_rn gradFirst L0sq) (L.npSquare sLo)
  else M.mul_rn (M.mul_rn sUp h) invT

def tailZero (M : ArithModel) (lam : Float64Val) : Float64Val := M.mul_rn float64Zero lam

structure TailLevelStep where
  (siteGb3 : ℕ)
  (eta th1 th2 rho ell Wpartial t0 t1c t2 t3 t4 : Float64Val)
  (epsUp epsLo muUp muLo gradEps gradMu : Float64Val)
  (epsOn muOn : Bool)
  (member anyForward anyBackward : Bool)
  (WFwd GFwd OmFwd GOmFwd WBack GBack OmBack GOmBack : Float64Val)
  (omegaN : Float64Val)

structure TailAccum where
  (thetaHat AFlat AAFlat BFlat totalA totalAA totalB : Float64Val)

def tailAccumZero : TailAccum :=
  ⟨float64Zero, float64Zero, float64Zero, float64Zero, float64Zero, float64Zero, float64Zero⟩

def tailLevelUpdate (M : ArithModel) (L : ArithLibsV5) (first : Bool)
    (gradFirst sUp sLo tUp invT L0 L0sq aUp frameVal cMu omegaSup gradomegaSup gradWAll : Float64Val)
    (acc : TailAccum) (st : TailLevelStep) : TailAccum :=
  let onE := if st.epsOn then float64One else float64Zero
  let onM := if st.muOn then float64One else float64Zero
  let gE := M.mul_rn st.gradEps onE
  let gM := M.mul_rn st.gradMu onM
  let eUp := M.mul_rn st.epsUp onE
  let mUp := M.mul_rn st.muUp onM
  let sEps := M.mul_rn sUp eUp
  let sUpSq := L.npSquare sUp
  let anyF := if st.anyForward then float64One else float64Zero
  let anyB := if st.anyBackward then float64One else float64Zero
  let th0 := M.add_rn acc.thetaHat
    (M.div_rn (M.mul_rn (M.mul_rn (M.mul_rn st.th2 onE) tUp) st.WFwd) st.Wpartial)
  let a1 := M.div_rn (M.mul_rn sEps (tailArea M L sUp L0 st.GFwd)) (M.mul_rn twoF st.t1c)
  let a2 := M.div_rn (M.mul_rn sEps (tailArea M L sUp L0 st.OmFwd)) (M.mul_rn twoF st.t3)
  let a3 := M.div_rn (M.mul_rn (M.mul_rn sUpSq mUp) (tailVelocity M tUp sUp st.WFwd)) (M.mul_rn twoF st.t4)
  let b1 := M.div_rn (M.mul_rn (M.mul_rn sEps
    (tailScaledGrad M L first gradFirst L0sq sLo sUp st.GOmFwd invT)) anyF) (M.mul_rn twoF st.t2)
  let b2 := M.div_rn (M.mul_rn (M.mul_rn sUpSq gradWAll) st.GFwd) (M.mul_rn twoF st.eta)
  let af0 := M.sub_rn acc.AFlat a1
  let aaf0 := M.sub_rn (M.sub_rn acc.AAFlat a2) a3
  let bf0 := M.sub_rn (M.sub_rn acc.BFlat b1) b2
  let tA0 := M.add_rn acc.totalA a1
  let tAA0 := M.add_rn (M.add_rn acc.totalAA a2) a3
  let tB0 := M.add_rn (M.add_rn acc.totalB b1) b2
  if !st.member then ⟨th0, af0, aaf0, bf0, tA0, tAA0, tB0⟩
  else
    let th1' := M.add_rn th0 (M.mul_rn st.th1 onE)
    let inner := M.mul_rn sEps
      (M.add_rn (M.add_rn (M.add_rn (M.add_rn aUp
        (M.mul_rn (M.mul_rn halfF (M.add_rn float64One st.t0)) omegaSup))
        (M.mul_rn (M.mul_rn halfF st.t1c) (tailArea M L sUp L0 st.GBack)))
        (M.mul_rn (M.mul_rn (M.mul_rn halfF st.t2)
          (tailGradient M L st.siteGb3 first gradFirst sUp st.GOmBack invT L0sq)) anyB))
        (M.mul_rn (M.mul_rn halfF st.t3) (tailArea M L sUp L0 st.OmBack)))
    let c1 := M.mul_rn (M.mul_rn sLo st.epsLo) st.omegaN
    let c2 := M.div_rn (L.npSquare (M.add_rn (M.mul_rn eUp frameVal)
      (M.div_rn (M.mul_rn sUpSq gE) L0))) (M.mul_rn fourF st.th1)
    let c3 := M.div_rn (M.mul_rn (M.mul_rn (M.mul_rn (L.npSquare sEps) st.Wpartial) sUp)
      (tailVelocity M tUp sUp st.WBack)) (M.mul_rn fourF st.th2)
    let c4 := M.mul_rn (M.mul_rn (M.mul_rn halfF eUp) st.ell) gradomegaSup
    let d1 := M.div_rn (M.mul_rn sEps omegaSup) (M.mul_rn twoF st.t0)
    let d2 := M.mul_rn st.rho onM
    let f1 := M.div_rn (M.mul_rn (M.mul_rn sEps sUp)
      (tailScaledGrad M L first gradFirst L0sq sLo sUp gradomegaSup invT)) (M.mul_rn twoF st.ell)
    let f2 := M.mul_rn (M.mul_rn (M.mul_rn (M.sub_rn float64One cMu) L0sq) st.muLo) st.omegaN
    let f3 := M.div_rn (L.npSquare (M.add_rn (M.mul_rn (M.mul_rn L0 mUp) frameVal)
      (M.mul_rn sUpSq gM))) (M.mul_rn fourF st.rho)
    let f4 := M.mul_rn (M.mul_rn L0sq mUp)
      (M.add_rn aUp (M.mul_rn (M.mul_rn halfF st.t4) (tailVelocity M tUp sUp st.WBack)))
    let f5 := M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn halfF st.eta) L0sq) sUpSq) (L.npSquare mUp)
    let f6 := M.div_rn (M.mul_rn sUpSq (L.npSquare gradWAll)) (M.mul_rn twoF st.eta)
    ⟨th1',
      M.sub_rn (M.sub_rn (M.sub_rn (M.sub_rn (M.add_rn af0 c1) c2) c3) inner) c4,
      M.sub_rn (M.sub_rn aaf0 d1) d2,
      M.sub_rn (M.sub_rn (M.sub_rn (M.sub_rn (M.add_rn (M.sub_rn bf0 f1) f2) f3) f4) f5) f6,
      M.add_rn (M.add_rn (M.add_rn (M.add_rn (M.add_rn tA0 c1) c2) c3) inner) c4,
      M.add_rn (M.add_rn tAA0 d1) d2,
      M.add_rn (M.add_rn (M.add_rn (M.add_rn (M.add_rn (M.add_rn tB0 f1) f2) f3) f4) f5) f6⟩

def tailUseRatio (M : ArithModel) (total signed floor zero : Float64Val) : Float64Val :=
  M.div_rn (M.mul_rn (c14 M) (M.add_rn total zero))
    (M.mul_rn (c11 M) (M.add_rn (M.add_rn signed zero).abs floor))

def tailContribRow (M : ArithModel) (L0sq zero : Float64Val) (acc : TailAccum) :
    Float64Val × Float64Val × Float64Val × Float64Val :=
  (M.add_rn (M.mul_rn acc.thetaHat (margin M)) zero,
   M.add_rn (M.sub_rn acc.AFlat (M.mul_rn (c11 M) (M.add_rn acc.AFlat.abs float64One))) zero,
   M.add_rn (M.sub_rn acc.AAFlat (M.mul_rn (c11 M) (M.add_rn acc.AAFlat.abs float64One))) zero,
   M.add_rn (M.sub_rn acc.BFlat (M.mul_rn (c11 M) (M.add_rn acc.BFlat.abs L0sq))) zero)

def scaledThD2 (M : ArithModel) (L : ArithLibsV5) (thD2 sUp L0sq : Float64Val) : Float64Val :=
  M.div_rn (M.mul_rn thD2 (L.npSquare sUp)) L0sq

def scaledC (M : ArithModel) (c0 : Float64Val) : Float64Val := M.mul_rn c0 (oneAdd1e15 M)

def coeffBounds (M : ArithModel) (L : ArithLibsV5) (c w0 sUp sLo L0sq : Float64Val)
    (U M_ : Float64Val × Float64Val × Float64Val × Float64Val)
    (thLo thUp thD2 vpLo vpUp vpD2 : Float64Val) :
    Float64Val × Float64Val × Float64Val × Float64Val × Float64Val × Float64Val :=
  let marg := M.sub_rn (M.sub_rn float64One (M.mul_rn (M.add_rn U.1 M_.1) (margin M))) thUp
  let aOm := M.sub_rn (M.add_rn (M.add_rn quarterF U.2.1) M_.2.1) vpUp
  let aS := M.add_rn (M.add_rn (M.sub_rn (M.sub_rn vpLo thD2) (M.mul_rn c w0)) U.2.2.1) M_.2.2.1
  let B := M.sub_rn (M.add_rn U.2.2.2 M_.2.2.2) vpD2
  let aV := if flt B float64Zero then M.div_rn (M.mul_rn B (L.npSquare sUp)) L0sq
            else M.div_rn (M.mul_rn B (L.npSquare sLo)) L0sq
  (M.sub_rn thLo c, marg, aOm, aS, B, aV)

def pairTestVal (M : ArithModel) (aOm aS r2 : Float64Val) : Float64Val :=
  M.add_rn aS (M.mul_rn twoF (pyMin (M.sub_rn aOm r2) float64Zero))

def meshCorners (M : ArithModel) (L0 bi bnext xj xnext : Float64Val)
    (topRing : Bool) : Float64Val × Float64Val × Float64Val × Float64Val :=
  let rLo := M.div_rn (M.mul_rn L0 bi) (M.sub_rn float64One bi)
  let rHi := if topRing then .posInf else M.div_rn (M.mul_rn L0 bnext) (M.sub_rn float64One bnext)
  let oneMR := M.sub_rn float64One (M.mul_rn xnext xnext)
  let oneML := M.sub_rn float64One (M.mul_rn xj xj)
  let loFac := M.sub_rn float64One (c12 M)
  let hiFac := oneAdd1e12 M
  (M.mul_rn (M.mul_rn rLo (M.sqrt_rn oneMR)) loFac,
   M.mul_rn (nanToInfPos (M.mul_rn rHi (M.sqrt_rn oneML))) hiFac,
   M.mul_rn (M.mul_rn rLo xj) loFac,
   M.mul_rn (nanToInfZero (M.mul_rn rHi xnext)) hiFac)

def meshMeetsRect (rhoLo rhoHi zLo zHi r1 r2 z1 z2 : Float64Val) : Bool :=
  fle r1 rhoHi && fle rhoLo r2 && fle z1 zHi && fle zLo z2

def meshOutside (rhoHi zHi H : Float64Val) : Bool := fle H rhoHi || fle H zHi

def meshFar (M : ArithModel) (sLo L0 H : Float64Val) : Float64Val :=
  pyMax sLo (M.div_rn L0 (M.add_rn (M.mul_rn (toFloat M (3 / 2)) H) L0))

def meshEllHi (M : ArithModel) (outside : Bool) (ellMax sUp cex : Float64Val) : Float64Val :=
  let v := M.mul_rn (M.mul_rn ellMax sUp) (margin M)
  if outside then pyMax v cex else v

def meshEllLo (M : ArithModel) (outside : Bool) (ellMin far cex : Float64Val) : Float64Val :=
  let v := M.div_rn (M.mul_rn ellMin far) (margin M)
  if outside then pyMin v cex else v

def meshChargeOut (M : ArithModel) (chMax : Float64Val) : Float64Val := M.mul_rn chMax (margin M)

def tailPointwiseShare (M : ArithModel) (L : ArithLibsV5) (first : Bool) (k vL : ℕ)
    (tUp Qup sUp sLo L0 L0sq invT Omega1 gradFirst Pgp Pg0 lam ellHi ellLo far : Float64Val)
    (ch0 ch1 ch2 thC marg aOm aS B share : Float64Val) : Float64Val :=
  let sq7 := sqrt7_2 M L
  let kF := toFloat M (k : ℝ)
  let tqSq := L.npSquare (M.mul_rn tUp Qup)
  let g1Num := if 2 ≤ k then L.npSquare (pyMax (M.sub_rn kF float64One) float64Zero) else float64Zero
  let g2Num := L.npSquare (pyMax (M.sub_rn kF twoF) float64Zero)
  let gainOm := M.div_rn g1Num tqSq
  let gainTh := M.div_rn g2Num tqSq
  let sLoSq := L.npSquare sLo
  let gradP := if first then M.div_rn gradFirst sLo
               else M.div_rn (M.mul_rn (M.mul_rn (L.npSquare sUp) Pgp) invT) L0sq
  let gpSc := tailScaledGrad M L first gradFirst L0sq sLo sUp Pgp invT
  let crossSq := M.mul_rn (L.npSquare sq7)
    (if first then M.div_rn (M.mul_rn (L.npSquare gradFirst) L0sq) sLoSq
     else L.npSquare (M.div_rn (M.mul_rn (M.mul_rn (L.npSquare sUp) Pg0) invT) L0))
  let margPos := pyMax marg float64Zero
  let gOmTerm := M.div_rn (M.mul_rn (M.mul_rn margPos gainOm) sLoSq) L0sq
  let thGain := M.div_rn (M.mul_rn (M.mul_rn (pyMax thC float64Zero) gainTh) sLoSq) L0sq
  let AOm := M.sub_rn (M.add_rn (M.sub_rn aOm lam) gOmTerm) ch0
  let inner := M.mul_rn (M.mul_rn (M.mul_rn halfF sq7) gradP) ellHi
  let outer := M.div_rn (M.mul_rn (M.mul_rn (M.mul_rn halfF sq7) sUp) gpSc) ellLo
  let chV := if flt float64Zero ch2 then M.div_rn (M.mul_rn ch2 L0sq) (L.npSquare far) else float64Zero
  let APt := M.add_rn (M.add_rn (M.sub_rn (M.sub_rn aS inner) ch1) (M.mul_rn twoF (pyMin AOm float64Zero))) thGain
  let BPt := M.sub_rn (M.sub_rn B outer) chV
  let beta0 := M.mul_rn share (pyMax APt float64Zero)
  let totA := M.add_rn (M.add_rn (M.add_rn (M.add_rn (M.add_rn aS.abs inner) ch1)
    (M.mul_rn twoF (M.add_rn (M.add_rn (M.add_rn aOm.abs lam) gOmTerm) ch0))) thGain) beta0
  let totB := M.add_rn (M.add_rn (M.add_rn B.abs outer) chV) (M.mul_rn beta0 gainOm)
  let aSh := M.sub_rn (M.sub_rn (M.sub_rn APt beta0)
    (M.mul_rn (c11 M) (M.add_rn (M.add_rn aS.abs aOm.abs) float64One))) (M.mul_rn (c13 M) totA)
  let bSh := M.sub_rn (M.sub_rn (M.add_rn BPt (M.mul_rn beta0 gainOm))
    (M.mul_rn (c11 M) (M.add_rn B.abs (M.mul_rn (M.mul_rn L0sq (toFloat M (vL : ℝ))) Omega1)))) (M.mul_rn (c13 M) totB)
  if fle float64Zero aSh && fle float64Zero bSh then
    pyMin (M.sub_rn (M.div_rn (M.mul_rn (M.mul_rn fourF aSh) bSh)
      (M.add_rn (M.mul_rn crossSq (margin M)) (c300 M))) float64One) (nineF M)
  else M.sub_rn (pyMin aSh (M.div_rn bSh L0sq)) float64One

def tailOutcome (M : ArithModel) (L : ArithLibsV5) (first : Bool) (k vL : ℕ)
    (tUp Qup sUp sLo L0 L0sq invT Omega1 gradFirst Pgp Pg0 lam ellHi ellLo far : Float64Val)
    (ch0 ch1 ch2 thC marg aOm aS B : Float64Val) : Float64Val :=
  let shares := if k < 2 then [float64Zero] else tailShares M
  let best := shares.foldl (fun acc sh =>
    pyMax acc (tailPointwiseShare M L first k vL tUp Qup sUp sLo L0 L0sq invT Omega1
      gradFirst Pgp Pg0 lam ellHi ellLo far ch0 ch1 ch2 thC marg aOm aS B sh)) .negInf
  pyMin best (if fle float64Zero marg then nineF M else float64One.neg)

def tailSummaryEps (M : ArithModel) (terms : List Float64Val) : Float64Val :=
  M.mul_rn (terms.foldl (fun acc x => M.add_rn acc x) float64Zero) (margin M)

def tailSummaryKappa (M : ArithModel) (L : ArithLibsV5) (sUp Omega1 : Float64Val)
    (sides : List (ℕ × Float64Val)) : Float64Val :=
  let sum := sides.foldl (fun acc p =>
    M.add_rn acc (M.div_rn (M.mul_rn (L.npSquare sUp) p.2)
      (M.mul_rn (M.mul_rn twoF (toFloat M ((p.1 + 1 : ℕ) : ℝ))) Omega1))) float64Zero
  M.mul_rn sum (margin M)

def omega1LowOut (M : ArithModel) (Omega1 : Float64Val) : Float64Val := M.mul_rn Omega1 (margin M)
def omega1HighOut (M : ArithModel) (m : ℕ) (aHi : Float64Val) : Float64Val :=
  M.mul_rn (toFloat M (m : ℝ)) aHi

def depthIdx (depths : List ℕ) (top v : ℕ) : ℕ :=
  (depths.filter fun d => decide (d ≤ top - v)).length - 1

def modeLevel (levels : List ℕ) (v : ℕ) : ℕ := (levels.filter fun L => decide (L < v)).length

def weightRowWith {α : Type} (add : α → α → α) (mul2 : α → α)
    (levels depths : List ℕ)
    (base : Fin 5 → ℕ → ℕ → α)
    (gradeL gradeS : ℕ → Fin 4 → ℕ → α)
    (u w : ℕ) : Fin 5 → α :=
  let a := modeLevel levels u
  let b := modeLevel levels w
  let step (r : Fin 5 → α) (gr : ℕ → Fin 4 → ℕ → α) (lev v : ℕ) : Fin 5 → α :=
    if h : lev < levels.length then
      let d := depthIdx depths (levels.get ⟨lev, h⟩) v
      fun i => match i.val with
        | 1 => add (r 1) (gr d 0 lev)
        | 3 => add (r 3) (add (gr d 2 lev) (mul2 (gr d 1 lev)))
        | 4 => add (r 4) (gr d 3 lev)
        | _ => r i
    else r
  step (step (fun i => base i a b) gradeL a u) gradeS b w

def labelPointwiseTest (M : ArithModel) (L : ArithLibsV5)
    (e eOm aOm aS aV lam g0 gp ell : Float64Val)
    (ch0 ch1 ch2 gD x1 x2 kap : Float64Val) : Bool :=
  let up := margin M
  let up2 := L.npSquare up
  let aOm' := lowered M [aOm, lam.neg, ch0.neg, M.mul_rn eOm x1]
  let a' := lowered M [aS, (M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn halfF.neg kap) gp) ell) up),
    ch1.neg, gD.neg, M.mul_rn twoF (pyMin aOm' float64Zero), M.mul_rn e x2]
  let b' := lowered M [aV, (M.mul_rn (M.div_rn (M.mul_rn (M.mul_rn halfF.neg kap) gp) ell) up), ch2.neg]
  let c' := M.mul_rn (M.mul_rn kap g0) up
  let px := M.mul_rn a' x1
  fle float64Zero e && fle float64Zero eOm &&
    ((fle float64Zero (lowered M [px, b'.neg]) &&
      fle float64Zero (lowered M [px, b', (M.mul_rn (M.mul_rn c' (sqrtHost M L pySite x1)) up2).neg])) ||
     (fle float64Zero a' && fle float64Zero b' &&
      fle (M.mul_rn (L.npSquare c') up2) (M.mul_rn (M.mul_rn fourF a') b')))

def labelXArg (M : ArithModel) (L : ArithLibsV5) (site : ℕ) (k shift : ℕ) (r : Float64Val) : Float64Val :=
  let km := M.sub_rn (toFloat M (k : ℝ)) (toFloat M (shift : ℝ))
  let sq := match km with | .finite v _ => toFloat M (L.powIntHost site v 2) | _ => .nan
  M.div_rn (M.div_rn sq (L.npSquare r)) (margin M)

def labelSLowerPair (M : ArithModel) (L : ArithLibsV5) (siteH : ℕ)
    (sLo r2 z2 L0 : Float64Val) : Float64Val :=
  let hyp := match r2, z2 with
    | .finite x _, .finite y _ => toFloat M (L.hypotHost siteH x y)
    | .nan, _ | _, .nan => .nan | _, _ => .posInf
  pyMax sLo (M.div_rn L0 (M.add_rn (M.mul_rn hyp (margin M)) L0))

def labelPairArgs (M : ArithModel) (L : ArithLibsV5) (c w0 L0sq sUpPair sLoPair : Float64Val)
    (U M_ : Float64Val × Float64Val × Float64Val × Float64Val)
    (thLo thUp thD2 vpLo vpUp vpD2 : Float64Val) :
    Float64Val × Float64Val × Float64Val × Float64Val × Float64Val :=
  let up := margin M
  let b1 := lowered M [U.2.2.2, M_.2.2.2, vpD2.neg]
  let aV := if flt b1 float64Zero
    then M.div_rn (M.mul_rn (M.mul_rn b1 (L.npSquare sUpPair)) up) L0sq
    else M.div_rn (M.div_rn (M.mul_rn b1 (L.npSquare sLoPair)) up) L0sq
  (pyMax (lowered M [thLo, c.neg]) float64Zero,
   lowered M [float64One, (M.mul_rn (M.add_rn U.1 M_.1) up).neg, thUp.neg],
   lowered M [quarterF, U.2.1, M_.2.1, vpUp.neg],
   lowered M [vpLo, thD2.neg, (M.mul_rn (M.mul_rn c w0) up).neg, U.2.2.1, M_.2.2.1],
   aV)

def extCoeffs (M : ArithModel) (L : ArithLibsV5)
    (c w0 cex lam sUp Pgp invT L0sq : Float64Val)
    (U M_ : Float64Val × Float64Val × Float64Val × Float64Val)
    (thUp thD2 vpLo vpUp vpD2 : Float64Val) : Float64Val × Float64Val × Float64Val :=
  let up := margin M; let sq7 := sqrt7_2 M L
  let lamExt := M.mul_rn lam up
  let gradPot := M.div_rn (M.mul_rn (M.mul_rn (L.npSquare sUp) Pgp) invT) L0sq
  let gpExt := M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn halfF sq7) gradPot) cex) up
  let gpExtD := M.mul_rn (M.div_rn (M.mul_rn (M.mul_rn halfF sq7)
    (M.mul_rn sUp (M.mul_rn (M.mul_rn sUp Pgp) invT))) cex) up
  let eOm := lowered M [float64One, (M.mul_rn (M.add_rn U.1 M_.1) up).neg, thUp.neg]
  let aOm := lowered M [quarterF, U.2.1, M_.2.1, vpUp.neg, lamExt.neg]
  let A := lowered M [vpLo, thD2.neg, (M.mul_rn (M.mul_rn c w0) up).neg, U.2.2.1, M_.2.2.1,
    gpExt.neg, M.mul_rn twoF (pyMin aOm float64Zero)]
  let B := lowered M [U.2.2.2, M_.2.2.2, vpD2.neg, gpExtD.neg]
  (eOm, A, B)

def extNonzeroTest (M : ArithModel) (L : ArithLibsV5) (m n : ℕ)
    (sUp Pg0 invT L0 tUp Qup eOm A B : Float64Val) : Bool :=
  let up := margin M; let up2 := L.npSquare up; let sq7 := sqrt7_2 M L
  let cExt := M.mul_rn (M.div_rn (M.mul_rn (M.mul_rn (M.mul_rn sq7 (L.npSquare sUp)) Pg0) invT) L0) up2
  let rad := M.mul_rn (M.mul_rn tUp Qup) up
  let x := labelXArg M L pySite (n * m) 1 rad
  let ax := M.mul_rn A x
  let mid := lowered M [ax, B, (M.mul_rn (M.mul_rn cExt (sqrtHost M L pySite x)) up).neg]
  fle float64Zero eOm &&
    ((fle float64Zero (lowered M [ax, B.neg]) && fle float64Zero mid) ||
     (fle float64Zero A && fle float64Zero B && fle (M.mul_rn (L.npSquare cExt) up) (M.mul_rn (M.mul_rn fourF A) B)))

def extZeroC0 (M : ArithModel) (L : ArithLibsV5) (sUp Pg0 invT L0 tUp : Float64Val) : Float64Val :=
  M.mul_rn (M.mul_rn (M.div_rn (M.mul_rn (M.mul_rn (M.mul_rn (sqrt7_2 M L) (L.npSquare sUp)) Pg0) invT) L0) tUp)
    (L.npSquare (margin M))

def extZeroNeed (M : ArithModel) (L : ArithLibsV5) (b0 c0 : Float64Val) : Float64Val :=
  M.mul_rn (M.add_rn (M.div_rn b0 twoF) (M.div_rn c0 (sqrt2F M L))) (L.npSquare (margin M))

structure TailContribHyp (M : ArithModel) (L : ArithLibsV5) where
  (first : Bool)
  (gradFirst sUp sLo tUp invT L0 L0sq aUp frameVal cMu omegaSup gradomegaSup gradWAll zero : Float64Val)
  (steps : List TailLevelStep)
  (huseA : fle (tailUseRatio M (steps.foldl (tailLevelUpdate M L first gradFirst sUp sLo tUp invT L0 L0sq aUp frameVal cMu omegaSup gradomegaSup gradWAll) tailAccumZero).totalA
    (steps.foldl (tailLevelUpdate M L first gradFirst sUp sLo tUp invT L0 L0sq aUp frameVal cMu omegaSup gradomegaSup gradWAll) tailAccumZero).AFlat float64One zero) float64One)
  (huseAA : fle (tailUseRatio M (steps.foldl (tailLevelUpdate M L first gradFirst sUp sLo tUp invT L0 L0sq aUp frameVal cMu omegaSup gradomegaSup gradWAll) tailAccumZero).totalAA
    (steps.foldl (tailLevelUpdate M L first gradFirst sUp sLo tUp invT L0 L0sq aUp frameVal cMu omegaSup gradomegaSup gradWAll) tailAccumZero).AAFlat float64One zero) float64One)
  (huseB : fle (tailUseRatio M (steps.foldl (tailLevelUpdate M L first gradFirst sUp sLo tUp invT L0 L0sq aUp frameVal cMu omegaSup gradomegaSup gradWAll) tailAccumZero).totalB
    (steps.foldl (tailLevelUpdate M L first gradFirst sUp sLo tUp invT L0 L0sq aUp frameVal cMu omegaSup gradomegaSup gradWAll) tailAccumZero).BFlat L0sq zero) float64One)

example (M : ArithModel) :
    let L := exactHLibOps M
    let f0 := float64Zero
    let f1 := float64One
    Nonempty (TailContribHyp M L) ∧
      depthIdx [0, 1, 2] 2 1 = 1 ∧
      modeLevel [2] 3 = 1 ∧ modeLevel [2] 2 = 0 ∧
      weightRowWith (· + ·) (2 * ·) [2] [0, 1, 2] (fun _ _ _ => (1 : ℝ)) (fun _ _ _ => 2) (fun _ _ _ => 3) 1 3 3 = 7 := by
  intro L f0 f1
  have h1 := RoundingBallsAux.isFloat64_one; have h0f := RoundingBallsAux.isFloat64_zero
  have hsub : ∀ x : ℝ, IsFloat64 x → M.rn x = x := fun x hx =>
    sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using M.rn_nearest x x hx.1))
  have hre : ∀ {x : ℝ} (hx : IsFloat64 x), roundRNVal M.rn M.rn_mem x = .finite x hx :=
    fun {x} hx => by have h := hsub x hx; unfold roundRNVal; rw [dif_pos (h.symm ▸ hx.2)]; congr 1
  have hr0 : roundRNVal M.rn M.rn_mem 0 = .finite 0 h0f := hre h0f
  have hr1 : roundRNVal M.rn M.rn_mem 1 = .finite 1 h1 := hre h1
  have ha00 : M.add_rn f0 f0 = f0 := by rw [M.add_rn_eq]; simpa [ieeeAdd, f0, float64Zero] using hr0
  have ha01 : M.add_rn f0 f1 = f1 := by rw [M.add_rn_eq]; simpa [ieeeAdd, f0, f1, float64Zero, float64One] using hr1
  have hm0 : ∀ a : Float64Val, a.IsFin → M.mul_rn a f0 = f0 := fun a ha => by
    cases a with | finite _ _ => rw [M.mul_rn_eq]; simpa [ieeeMul, f0, float64Zero] using hr0 | _ => exact False.elim ha
  have hm1 : ∀ a : Float64Val, a.IsFin → M.mul_rn a f1 = a := fun a ha => by
    cases a with | finite v hv => rw [M.mul_rn_eq]; simpa [ieeeMul, f1, float64One] using hre hv | _ => exact False.elim ha
  have hpos_toFloat : ∀ x : ℝ, (2 : ℝ) ^ (-100 : ℤ) ≤ x → x ≤ 1 →
      ∃ v hv, toFloat M x = .finite v hv ∧ 0 < v := fun x hx0 hx1 => by
    have hb : IsFloat64 ((2 : ℝ) ^ (-100 : ℤ)) := RoundingBallsAux.isFloat64_zpow (-100) (by norm_num) (by norm_num)
    have hle : (2 : ℝ) ^ (-100 : ℤ) ≤ M.rn x := by
      by_contra hc; push Not at hc; have hh := M.rn_nearest x ((2 : ℝ) ^ (-100 : ℤ)) hb.1
      rw [abs_of_neg (by linarith), abs_of_nonpos (by linarith)] at hh; linarith
    have hge : M.rn x ≤ 1 := by
      by_contra hc; push Not at hc; have hh := M.rn_nearest x 1 h1.1
      rw [abs_of_pos (by linarith), abs_of_nonneg (by linarith)] at hh; linarith
    have hm : |M.rn x| ≤ omegaMax := abs_le.mpr ⟨(neg_le_of_abs_le hb.2).trans hle, hge.trans (le_of_abs_le h1.2)⟩
    exact ⟨M.rn x, ⟨M.rn_mem x, hm⟩, by simp [toFloat, roundRNVal, hm], lt_of_lt_of_le (by positivity) hle⟩
  obtain ⟨v14, hv14, h14e, _⟩ := hpos_toFloat (1 / 10 ^ 14) (by norm_num) (by norm_num)
  obtain ⟨v11, hv11, h11e, hv11p⟩ := hpos_toFloat (1 / 10 ^ 11) (by norm_num) (by norm_num)
  have hdiv0 : M.div_rn f0 (.finite v11 hv11) = f0 := by
    rw [show f0 = .finite 0 h0f from rfl, M.div_rn_fin 0 h0f v11 hv11 (ne_of_gt hv11p)]; simpa [zero_div] using hr0
  have huse : fle (tailUseRatio M f0 f0 f1 f0) f1 := by
    unfold tailUseRatio
    rw [show c14 M = .finite v14 hv14 from h14e, show c11 M = .finite v11 hv11 from h11e,
      ha00, show f0.abs = f0 by simp [f0, Float64Val.abs, float64Zero], ha01,
      hm0 (.finite v14 hv14) trivial, hm1 (.finite v11 hv11) trivial, hdiv0]
    exact Or.inl (by simp [flt, f0, f1, float64Zero, float64One])
  exact ⟨⟨⟨false, f0, f1, f1, halfF, twoF, f1, f1, f1, f0, tenInvF M, f0, f0, f0, f0, [], huse, huse, huse⟩⟩,
    by decide, by decide, by decide, by simp [weightRowWith, modeLevel, depthIdx]; norm_num⟩

end

end Rnd5a

end NSOrbit
