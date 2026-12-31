import NSOrbit.Statements.Rnd5aDefsA
import NSOrbit.Statements.Rnd5aDefsB

open scoped BigOperators Classical
open NSOrbit.Rnd3a NSOrbit.Rnd5a

namespace NSOrbit

namespace Rnd5aC

def NoUF1 (x : ℝ) : Prop := x = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |x|

def InNormRange (x : ℝ) : Prop := NoUF1 x ∧ |x| ≤ omegaMax

def LoweredAllFin (M : ArithModel) (ts : List Float64Val) : Prop :=
  let s := ts.foldl (fun acc t => M.add_rn acc t) float64Zero
  let a := ts.foldl (fun acc t => M.add_rn acc t.abs) float64Zero
  (∀ t ∈ ts, t.IsFin) ∧
  (∀ p ∈ ts.scanl (fun acc t => M.add_rn acc t) float64Zero, p.IsFin) ∧
  (∀ p ∈ ts.scanl (fun acc t => M.add_rn acc t.abs) float64Zero, p.IsFin) ∧
  (M.mul_rn (c11 M) a).IsFin ∧ (M.sub_rn s (M.mul_rn (c11 M) a)).IsFin

def ChkMul (M : ArithModel) (a b : Float64Val) : Prop :=
  InNormRange (a.val * b.val) ∧ (M.mul_rn a b).IsFin

def ChkDiv (M : ArithModel) (a b : Float64Val) : Prop :=
  InNormRange (a.val / b.val) ∧ (M.div_rn a b).IsFin

def ChkLowered (M : ArithModel) (ts : List Float64Val) : Prop :=
  LoweredAllFin M ts ∧
  NoUF1 ((c11 M).val * (ts.foldl (fun acc t => M.add_rn acc t.abs) float64Zero).val)

def Inf29Disj (A B C x : ℝ) : Prop :=
  (B ≤ A * x ∧ C * Real.sqrt x ≤ A * x + B) ∨ (0 ≤ A ∧ 0 ≤ B ∧ C ^ 2 ≤ 4 * A * B)

def LabelPointwiseOpOk (M : ArithModel) (L : ArithLibsV5)
    (e eOm aOm aS aV lam g0 gp ell ch0 ch1 ch2 gD x1 x2 kap : Float64Val) : Prop :=
  let up := margin M
  let up2 := L.npSquare up
  let tsOm := [aOm, lam.neg, ch0.neg, M.mul_rn eOm x1]
  let aOm' := lowered M tsOm
  let tG1a := M.mul_rn halfF.neg kap
  let tG1b := M.mul_rn tG1a gp
  let tG1c := M.mul_rn tG1b ell
  let tG1 := M.mul_rn tG1c up
  let twoMin := M.mul_rn twoF (pyMin aOm' float64Zero)
  let tsA := [aS, tG1, ch1.neg, gD.neg, twoMin, M.mul_rn e x2]
  let a' := lowered M tsA
  let tG2b := M.div_rn tG1b ell
  let tG2 := M.mul_rn tG2b up
  let tsB := [aV, tG2, ch2.neg]
  let b' := lowered M tsB
  let c0' := M.mul_rn kap g0
  let c' := M.mul_rn c0' up
  let px := M.mul_rn a' x1
  let sx := sqrtHost M L Rnd5a.pySite x1
  let cSqrt := M.mul_rn (M.mul_rn c' sx) up2
  ChkMul M up up ∧
  ChkMul M eOm x1 ∧ ChkLowered M tsOm ∧
  ChkMul M halfF.neg kap ∧ ChkMul M tG1a gp ∧ ChkMul M tG1b ell ∧ ChkMul M tG1c up ∧
  ChkMul M twoF (pyMin aOm' float64Zero) ∧ ChkMul M e x2 ∧ ChkLowered M tsA ∧
  ChkDiv M tG1b ell ∧ ChkMul M tG2b up ∧ ChkLowered M tsB ∧
  ChkMul M kap g0 ∧ ChkMul M c0' up ∧
  ChkMul M a' x1 ∧ sx.IsFin ∧ ChkMul M c' sx ∧ ChkMul M (M.mul_rn c' sx) up2 ∧
  ChkLowered M [px, b'.neg] ∧ ChkLowered M [px, b', cSqrt.neg] ∧
  ChkMul M c' c' ∧ ChkMul M (L.npSquare c') up2 ∧ ChkMul M fourF a' ∧ ChkMul M (M.mul_rn fourF a') b'

def LabelXArgOk (M : ArithModel) (L : ArithLibsV5) (site k shift : ℕ) (r : Float64Val) : Prop :=
  let km := M.sub_rn (toFloat M (k : ℝ)) (toFloat M (shift : ℝ))
  let sq := match km with | .finite v _ => toFloat M (L.powIntHost site v 2) | _ => .nan
  let r2 := L.npSquare r
  sq.IsFin ∧ r2.IsFin ∧ (labelXArg M L site k shift r).IsFin ∧
  ChkMul M r r ∧ ChkDiv M sq r2 ∧ ChkDiv M (M.div_rn sq r2) (margin M)

def ExtCoeffsOpOk (M : ArithModel) (L : ArithLibsV5)
    (c w0 cex lam sUp Pgp invT L0sq : Float64Val)
    (U M_ : Float64Val × Float64Val × Float64Val × Float64Val)
    (thUp thD2 vpLo vpUp vpD2 : Float64Val) : Prop :=
  let up := margin M; let sq7 := sqrt7_2 M L
  let lamExt := M.mul_rn lam up
  let sUp2 := L.npSquare sUp
  let gp1 := M.mul_rn sUp2 Pgp
  let gp2 := M.mul_rn gp1 invT
  let gradPot := M.div_rn gp2 L0sq
  let hs := M.mul_rn halfF sq7
  let ge1 := M.mul_rn hs gradPot
  let ge2 := M.mul_rn ge1 cex
  let gpExt := M.mul_rn ge2 up
  let gd1 := M.mul_rn sUp Pgp
  let gd2 := M.mul_rn gd1 invT
  let gd3 := M.mul_rn sUp gd2
  let gd4 := M.mul_rn hs gd3
  let gd5 := M.div_rn gd4 cex
  let gpExtD := M.mul_rn gd5 up
  let aOm := lowered M [quarterF, U.2.1, M_.2.1, vpUp.neg, lamExt.neg]
  let cw := M.mul_rn c w0
  let u0m0 := M.add_rn U.1 M_.1
  sq7.IsFin ∧ 0 ≤ sq7.val ∧ u0m0.IsFin ∧
  ChkMul M lam up ∧ ChkMul M sUp sUp ∧ ChkMul M sUp2 Pgp ∧ ChkMul M gp1 invT ∧ ChkDiv M gp2 L0sq ∧
  ChkMul M halfF sq7 ∧ ChkMul M hs gradPot ∧ ChkMul M ge1 cex ∧ ChkMul M ge2 up ∧
  ChkMul M sUp Pgp ∧ ChkMul M gd1 invT ∧ ChkMul M sUp gd2 ∧
  ChkMul M hs gd3 ∧ ChkDiv M gd4 cex ∧ ChkMul M gd5 up ∧
  ChkMul M u0m0 up ∧ ChkMul M c w0 ∧ ChkMul M cw up ∧
  ChkMul M twoF (pyMin aOm float64Zero) ∧
  ChkLowered M [float64One, (M.mul_rn u0m0 up).neg, thUp.neg] ∧
  ChkLowered M [quarterF, U.2.1, M_.2.1, vpUp.neg, lamExt.neg] ∧
  ChkLowered M [vpLo, thD2.neg, (M.mul_rn cw up).neg, U.2.2.1, M_.2.2.1,
    gpExt.neg, M.mul_rn twoF (pyMin aOm float64Zero)] ∧
  ChkLowered M [U.2.2.2, M_.2.2.2, vpD2.neg, gpExtD.neg]

def ExtNonzeroOpOk (M : ArithModel) (L : ArithLibsV5) (m n : ℕ)
    (sUp Pg0 invT L0 tUp Qup eOm A B : Float64Val) : Prop :=
  let up := margin M; let up2 := L.npSquare up; let sq7 := sqrt7_2 M L
  let sUp2 := L.npSquare sUp
  let c1 := M.mul_rn sq7 sUp2
  let c2 := M.mul_rn c1 Pg0
  let c3 := M.mul_rn c2 invT
  let c4 := M.div_rn c3 L0
  let cExt := M.mul_rn c4 up2
  let tq := M.mul_rn tUp Qup
  let rad := M.mul_rn tq up
  let x := labelXArg M L Rnd5a.pySite (n * m) 1 rad
  let ax := M.mul_rn A x
  let sx := sqrtHost M L Rnd5a.pySite x
  let cSqrt := M.mul_rn (M.mul_rn cExt sx) up
  ChkMul M up up ∧ ChkMul M sUp sUp ∧ ChkMul M sq7 sUp2 ∧ ChkMul M c1 Pg0 ∧
  ChkMul M c2 invT ∧ ChkDiv M c3 L0 ∧ ChkMul M c4 up2 ∧
  ChkMul M tUp Qup ∧ ChkMul M tq up ∧ LabelXArgOk M L Rnd5a.pySite (n * m) 1 rad ∧
  ChkMul M A x ∧ sx.IsFin ∧ ChkMul M cExt sx ∧ ChkMul M (M.mul_rn cExt sx) up ∧
  ChkLowered M [ax, B.neg] ∧ ChkLowered M [ax, B, cSqrt.neg] ∧
  ChkMul M cExt cExt ∧ ChkMul M (L.npSquare cExt) up ∧
  ChkMul M fourF A ∧ ChkMul M (M.mul_rn fourF A) B

end Rnd5aC

open Rnd5aC

def RND_428 : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5)
    (e eOm aOm aS aV lam g0 gp ell ch0 ch1 ch2 gD x1 x2 kap' : Float64Val) (kap : ℝ),
    HLib M L →
    e.IsFin → eOm.IsFin → aOm.IsFin → aS.IsFin → aV.IsFin →
    lam.IsFin → g0.IsFin → gp.IsFin → ell.IsFin →
    ch0.IsFin → ch1.IsFin → ch2.IsFin → gD.IsFin →
    x1.IsFin → x2.IsFin → kap'.IsFin →
    0 ≤ lam.val → 0 ≤ g0.val → 0 ≤ gp.val → 0 < ell.val →
    0 ≤ ch0.val → 0 ≤ ch1.val → 0 ≤ ch2.val → 0 ≤ gD.val →
    0 < x1.val → 0 ≤ x2.val → 0 < kap'.val → 0 ≤ kap → kap ≤ kap'.val →
    LabelPointwiseOpOk M L e eOm aOm aS aV lam g0 gp ell ch0 ch1 ch2 gD x1 x2 kap' →
    labelPointwiseTest M L e eOm aOm aS aV lam g0 gp ell ch0 ch1 ch2 gD x1 x2 kap' = true →
    let aOmHat := aOm.val - lam.val - ch0.val + eOm.val * x1.val
    let aHat := aS.val - (kap / 2) * gp.val * ell.val - ch1.val - gD.val +
      2 * min aOmHat 0 + e.val * x2.val
    let bHat := aV.val - (kap / 2) * gp.val / ell.val - ch2.val
    let cHat := kap * g0.val
    0 ≤ e.val ∧ 0 ≤ eOm.val ∧ Inf29Disj aHat bHat cHat x1.val

def RND_429 : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5) (site : ℕ)
    (α : Type) (decode : α → Float64Val) (addα : α → α → α) (mul2α : α → α)
    (levels depths : List ℕ) (base : Fin 5 → ℕ → ℕ → α)
    (gradeL gradeS : ℕ → Fin 4 → ℕ → α)
    (topLevel l l_b n N_low m : ℕ) (sg : ℤ)
    (lam g0 gp ell gD r2 kap7 : Float64Val) (chLow chHigh : Fin 3 → Float64Val),
    HLib M L →
    (∃ e : α ≃ Float64Val, (∀ x, decode x = e x) ∧
      (∀ x y, e (addα x y) = M.add_rn (e x) (e y)) ∧
      (∀ x, e (mul2α x) = M.mul_rn twoF (e x))) →
    l ≤ topLevel → 1 ≤ n → (sg = 1 ∨ sg = -1) →
    2 ≤ n * m → n * m < 2 ^ 53 →
    lam.IsFin → g0.IsFin → gp.IsFin → ell.IsFin → gD.IsFin → r2.IsFin → kap7.IsFin →
    (∀ q, (chLow q).IsFin ∧ 0 ≤ (chLow q).val ∧ (chHigh q).IsFin ∧ 0 ≤ (chHigh q).val) →
    0 ≤ lam.val → 0 ≤ g0.val → 0 ≤ gp.val → 0 < ell.val → 0 ≤ gD.val →
    0 < r2.val → 0 < kap7.val →
    let k := n * m
    let l' := min (Int.natAbs ((l : ℤ) - sg * (n : ℤ))) (topLevel + 1)
    let rowU := weightRowWith M.add_rn (M.mul_rn twoF) levels depths
      (fun i a b => decode (base i a b)) (fun d i lv => decode (gradeL d i lv))
      (fun d i lv => decode (gradeS d i lv)) l l'
    let rowT := fun i => decode (weightRowWith addα mul2α levels depths base gradeL gradeS l l' i)
    let chRaw (q : Fin 3) := if n ≤ N_low then chLow q else chHigh q
    let ch' (q : Fin 3) := M.mul_rn (chRaw q) (margin M)
    let gD' := M.mul_rn (M.mul_rn gD (margin M)) (if l ≤ l_b then float64One else float64Zero)
    let x1' := labelXArg M L site k 1 r2
    let x2' := labelXArg M L site k 2 r2
    let kapRHS := M.mul_rn (toFloat M (L.powHost Rnd5a.pySite (7 / 2) (1 / 2))) (margin M)
    (∀ i, (rowU i).IsFin) →
    (∀ q, ChkMul M (chRaw q) (margin M)) →
    ChkMul M gD (margin M) → gD'.IsFin →
    kapRHS.IsFin → ChkMul M (toFloat M (L.powHost Rnd5a.pySite (7 / 2) (1 / 2))) (margin M) →
    fle kapRHS kap7 →
    LabelXArgOk M L site k 1 r2 → LabelXArgOk M L site k 2 r2 →
    LabelPointwiseOpOk M L (rowU 0) (rowU 1) (rowU 2) (rowU 3) (rowU 4)
      lam g0 gp ell (ch' 0) (ch' 1) (ch' 2) gD' x1' x2' kap7 →
    labelPointwiseTest M L (rowU 0) (rowU 1) (rowU 2) (rowU 3) (rowU 4)
      lam g0 gp ell (ch' 0) (ch' 1) (ch' 2) gD' x1' x2' kap7 = true →
    rowU = rowT ∧ 0 ≤ (rowT 0).val ∧ 0 ≤ (rowT 1).val ∧
    ∃ Ahat Bhat Chat xhat : ℝ,
      0 ≤ Chat ∧ 0 < xhat ∧ Inf29Disj Ahat Bhat Chat xhat ∧
      ∀ r : ℝ, 0 < r → r ≤ r2.val →
        let kap := Real.sqrt (7 / 2)
        let X1 := ((k : ℝ) - 1) ^ 2 / r ^ 2
        let X2 := ((k : ℝ) - 2) ^ 2 / r ^ 2
        let gDE := if l ≤ l_b then gD.val else 0
        let A := (rowT 3).val - (kap / 2) * gp.val * ell.val - (chRaw 1).val - gDE +
          2 * min ((rowT 2).val - lam.val - (chRaw 0).val + (rowT 1).val * X1) 0 + (rowT 0).val * X2
        let B := (rowT 4).val - (kap / 2) * gp.val / ell.val - (chRaw 2).val
        let C := kap * g0.val
        Ahat ≤ A ∧ Bhat ≤ B ∧ C ≤ Chat ∧ xhat ≤ X1

def RND_430 : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5) (siteH siteGp siteG0 : ℕ) (first topRing : Bool)
    (l l_b n N_low m : ℕ)
    (r1 r2 z1 z2 L0 L0sq bi bnext xj xnext sUp sLo invT : Float64Val)
    (gradFirst Xlam Pgp Pg0 lamK g0K gpK ellK gD kap7 c' w0 : Float64Val)
    (chLow chHigh : Fin 3 → Float64Val)
    (U M_ : Float64Val × Float64Val × Float64Val × Float64Val)
    (thLo thUp thD2' vpLo vpUp vpD2' : Float64Val)
    (Thp Thm Ap Am AAp AAm Bp Bm thetaInf thetaSup vpInf vpSup D d2Vp cForm invTE : ℝ),
    HLib M L → 2 ≤ n * m → n * m < 2 ^ 53 →
    r1.IsFin → r2.IsFin → z1.IsFin → z2.IsFin → L0.IsFin → L0sq.IsFin →
    bi.IsFin → bnext.IsFin → xj.IsFin → xnext.IsFin →
    sUp.IsFin → sLo.IsFin → invT.IsFin →
    gradFirst.IsFin → Xlam.IsFin → Pgp.IsFin → Pg0.IsFin →
    lamK.IsFin → g0K.IsFin → gpK.IsFin → ellK.IsFin → gD.IsFin →
    kap7.IsFin → c'.IsFin → w0.IsFin →
    U.1.IsFin → U.2.1.IsFin → U.2.2.1.IsFin → U.2.2.2.IsFin →
    M_.1.IsFin → M_.2.1.IsFin → M_.2.2.1.IsFin → M_.2.2.2.IsFin →
    thLo.IsFin → thUp.IsFin → thD2'.IsFin → vpLo.IsFin → vpUp.IsFin → vpD2'.IsFin →
    (∀ q, (chLow q).IsFin ∧ 0 ≤ (chLow q).val ∧ (chHigh q).IsFin ∧ 0 ≤ (chHigh q).val) →
    0 ≤ r1.val → r1.val ≤ r2.val → 0 ≤ z1.val → z1.val ≤ z2.val → 0 < L0.val →
    0 ≤ bi.val → bi.val < bnext.val → bnext.val ≤ 1 →
    (topRing = true ↔ bnext.val = 1) → (first = true ↔ bi.val = 0) →
    0 ≤ xj.val → xj.val < xnext.val → xnext.val ≤ 1 →
    0 ≤ gradFirst.val → 0 ≤ Xlam.val →
    0 ≤ Pgp.val → 0 ≤ Pg0.val → 0 ≤ lamK.val → 0 ≤ g0K.val → 0 ≤ gpK.val →
    0 < ellK.val → 0 ≤ gD.val → 0 < kap7.val → 0 ≤ cForm → 0 ≤ w0.val →
    let sUpE := 1 - bi.val
    let sLoE := 1 - bnext.val
    HasCount 1 sUpE sUp.val → HasCount 1 sLoE sLo.val →
    (first = false → 0 ≤ invTE ∧ invTE = 1 / bi.val ∧ HasCount 1 invTE invT.val) →
    HasCount 8 (L0.val ^ 2) L0sq.val →
    0 ≤ Thp → 0 ≤ Thm → Thp ≤ U.1.val → Thm ≤ M_.1.val →
    U.2.1.val ≤ Ap → M_.2.1.val ≤ Am → U.2.2.1.val ≤ AAp → M_.2.2.1.val ≤ AAm →
    U.2.2.2.val ≤ Bp → M_.2.2.2.val ≤ Bm →
    thLo.val ≤ thetaInf → thetaSup ≤ thUp.val → vpLo.val ≤ vpInf → vpSup ≤ vpUp.val →
    D ≤ thD2'.val → d2Vp ≤ vpD2'.val → cForm ≤ c'.val →
    let rhoMax := (meshCorners M L0 bi bnext xj xnext topRing).2.1
    let rPair := pyMin r2 rhoMax
    let sLoPair := labelSLowerPair M L siteH sLo r2 z2 L0
    let lamZ' := tailArea M L sUp L0 Xlam
    let g0Z' := tailGradient M L siteG0 first gradFirst sUp Pg0 invT L0sq
    let gpZ' := tailGradient M L siteGp first gradFirst sUp Pgp invT L0sq
    let lamPair := pyMin lamK (M.mul_rn lamZ' (margin M))
    let g0Pair := pyMin g0K (M.mul_rn g0Z' (margin M))
    let gpPair := pyMin gpK (M.mul_rn gpZ' (margin M))
    let (e', eOm', aOm', aS', aV') :=
      labelPairArgs M L c' w0 L0sq sUp sLoPair U M_ thLo thUp thD2' vpLo vpUp vpD2'
    let chRaw (q : Fin 3) := if n ≤ N_low then chLow q else chHigh q
    let ch' (q : Fin 3) := M.mul_rn (chRaw q) (margin M)
    let gD' := M.mul_rn (M.mul_rn gD (margin M)) (if l ≤ l_b then float64One else float64Zero)
    let k := n * m
    let x1' := labelXArg M L Rnd5a.pySite k 1 rPair
    let x2' := labelXArg M L Rnd5a.pySite k 2 rPair
    let kapRHS := M.mul_rn (toFloat M (L.powHost Rnd5a.pySite (7 / 2) (1 / 2))) (margin M)
    (rhoMax = .posInf ∨ (rhoMax.IsFin ∧
      ∀ R x : ℝ, L0.val * bi.val / (1 - bi.val) ≤ R →
        (topRing = false → R ≤ L0.val * bnext.val / (1 - bnext.val)) →
        xj.val ≤ x → x ≤ xnext.val → R * Real.sqrt (1 - x ^ 2) ≤ rhoMax.val)) →
    0 < rPair.val →
    kapRHS.IsFin → ChkMul M (toFloat M (L.powHost Rnd5a.pySite (7 / 2) (1 / 2))) (margin M) →
    fle kapRHS kap7 →
    let hyp := match r2, z2 with
      | .finite x _, .finite y _ => toFloat M (L.hypotHost siteH x y)
      | .nan, _ | _, .nan => .nan | _, _ => .posInf
    let b1 := lowered M [U.2.2.2, M_.2.2.2, vpD2'.neg]
    let u0m0 := M.add_rn U.1 M_.1
    let cw := M.mul_rn c' w0
    hyp.IsFin → NoUF1 (L.hypotHost siteH r2.val z2.val) → sLoPair.IsFin → u0m0.IsFin →
    ChkMul M hyp (margin M) → (M.add_rn (M.mul_rn hyp (margin M)) L0).IsFin →
    ChkDiv M L0 (M.add_rn (M.mul_rn hyp (margin M)) L0) →
    ChkLowered M [thLo, c'.neg] → ChkMul M u0m0 (margin M) →
    ChkLowered M [float64One, (M.mul_rn u0m0 (margin M)).neg, thUp.neg] →
    ChkLowered M [quarterF, U.2.1, M_.2.1, vpUp.neg] →
    ChkMul M c' w0 ∧ ChkMul M cw (margin M) →
    ChkLowered M [vpLo, thD2'.neg, (M.mul_rn cw (margin M)).neg, U.2.2.1, M_.2.2.1] →
    ChkLowered M [U.2.2.2, M_.2.2.2, vpD2'.neg] →
    (flt b1 float64Zero →
      ChkMul M sUp sUp ∧ ChkMul M b1 (L.npSquare sUp) ∧
      ChkMul M (M.mul_rn b1 (L.npSquare sUp)) (margin M) ∧
      ChkDiv M (M.mul_rn (M.mul_rn b1 (L.npSquare sUp)) (margin M)) L0sq) →
    (¬ flt b1 float64Zero →
      ChkMul M sLoPair sLoPair ∧ ChkMul M b1 (L.npSquare sLoPair) ∧
      ChkDiv M (M.mul_rn b1 (L.npSquare sLoPair)) (margin M) ∧
      ChkDiv M (M.div_rn (M.mul_rn b1 (L.npSquare sLoPair)) (margin M)) L0sq) →
    ChkMul M sUp sUp ∧ ChkMul M (L.npSquare sUp) Xlam ∧ ChkDiv M (M.mul_rn (L.npSquare sUp) Xlam) L0 →
    ChkMul M lamZ' (margin M) → ChkMul M g0Z' (margin M) → ChkMul M gpZ' (margin M) →
    (first = false →
      (pow3 M L siteG0 sUp).IsFin ∧ (pow3 M L siteGp sUp).IsFin ∧
      NoUF1 (L.powIntHost siteG0 sUp.val 3) ∧ NoUF1 (L.powIntHost siteGp sUp.val 3) ∧
      ChkMul M (pow3 M L siteG0 sUp) Pg0 ∧
      ChkMul M (M.mul_rn (pow3 M L siteG0 sUp) Pg0) invT ∧
      ChkDiv M (M.mul_rn (M.mul_rn (pow3 M L siteG0 sUp) Pg0) invT) L0sq ∧
      ChkMul M (pow3 M L siteGp sUp) Pgp ∧
      ChkMul M (M.mul_rn (pow3 M L siteGp sUp) Pgp) invT ∧
      ChkDiv M (M.mul_rn (M.mul_rn (pow3 M L siteGp sUp) Pgp) invT) L0sq) →
    (∀ q, ChkMul M (chRaw q) (margin M)) → ChkMul M gD (margin M) → gD'.IsFin →
    LabelXArgOk M L Rnd5a.pySite k 1 rPair → LabelXArgOk M L Rnd5a.pySite k 2 rPair →
    LabelPointwiseOpOk M L e' eOm' aOm' aS' aV' lamPair g0Pair gpPair ellK
      (ch' 0) (ch' 1) (ch' 2) gD' x1' x2' kap7 →
    labelPointwiseTest M L e' eOm' aOm' aS' aV' lamPair g0Pair gpPair ellK
      (ch' 0) (ch' 1) (ch' 2) gD' x1' x2' kap7 = true →
    let hE := thetaInf - cForm
    let marginE := 1 - (Thp + Thm) - thetaSup
    let aOmE := 1 / 4 + Ap + Am - vpSup
    let aSE := vpInf - D - cForm * w0.val + AAp + AAm
    let BE := Bp + Bm - d2Vp
    let lamZ := sUpE ^ 2 * Xlam.val / L0.val
    let g0Z := if first then gradFirst.val else sUpE ^ 3 * Pg0.val * invTE / L0.val ^ 2
    let gpZ := if first then gradFirst.val else sUpE ^ 3 * Pgp.val * invTE / L0.val ^ 2
    0 ≤ marginE ∧
    ∃ Ahat Bhat Chat xhat : ℝ,
      0 ≤ Chat ∧ 0 < xhat ∧ Inf29Disj Ahat Bhat Chat xhat ∧
      ∀ p : ℝ × ℝ,
        r1.val ≤ p.1 → p.1 ≤ r2.val → z1.val ≤ p.2 → p.2 ≤ z2.val → 0 < p.1 →
        (∃ R x : ℝ, L0.val * bi.val / (1 - bi.val) ≤ R ∧
          (topRing = false → R ≤ L0.val * bnext.val / (1 - bnext.val)) ∧
          xj.val ≤ x ∧ x ≤ xnext.val ∧ p.1 = R * Real.sqrt (1 - x ^ 2) ∧ p.2 = R * x) →
        let kap := Real.sqrt (7 / 2)
        let s := L0.val / (Real.sqrt (p.1 ^ 2 + p.2 ^ 2) + L0.val)
        let X1 := ((k : ℝ) - 1) ^ 2 / p.1 ^ 2
        let X2 := ((k : ℝ) - 2) ^ 2 / p.1 ^ 2
        let gDE := if l ≤ l_b then gD.val else 0
        let A := aSE - (kap / 2) * min gpK.val gpZ * ellK.val - (chRaw 1).val - gDE +
          2 * min (aOmE - min lamK.val lamZ - (chRaw 0).val + max marginE 0 * X1) 0 +
          max hE 0 * X2
        let B := s ^ 2 * BE / L0.val ^ 2 - (kap / 2) * min gpK.val gpZ / ellK.val - (chRaw 2).val
        let C := kap * min g0K.val g0Z
        Ahat ≤ A ∧ Bhat ≤ B ∧ C ≤ Chat ∧ xhat ≤ X1

def RND_431 : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5) (l l' m : ℕ)
    (c' w0 cex lam sUp invT tLo tUp Qup L0 L0sq Xlam Pgp Pg0 : Float64Val)
    (U M_ : Float64Val × Float64Val × Float64Val × Float64Val)
    (thUp thD2' vpLo vpUp vpD2' : Float64Val)
    (Thp Thm Ap Am AAp AAm Bp Bm thetaSup vpInf vpSup D d2Vp cForm : ℝ),
    let n0 := if l' = l then 2 * l else Int.natAbs ((l' : ℤ) - (l : ℤ))
    HLib M L → n0 ≠ 0 → 2 ≤ m → n0 * m < 2 ^ 53 →
    c'.IsFin → w0.IsFin → cex.IsFin → lam.IsFin → sUp.IsFin → invT.IsFin →
    tLo.IsFin → tUp.IsFin → Qup.IsFin → L0.IsFin → L0sq.IsFin →
    Xlam.IsFin → Pgp.IsFin → Pg0.IsFin →
    U.1.IsFin → U.2.1.IsFin → U.2.2.1.IsFin → U.2.2.2.IsFin →
    M_.1.IsFin → M_.2.1.IsFin → M_.2.2.1.IsFin → M_.2.2.2.IsFin →
    thUp.IsFin → thD2'.IsFin → vpLo.IsFin → vpUp.IsFin → vpD2'.IsFin →
    0 < tLo.val → tLo.val < tUp.val → tUp.val ≤ 1 → 0 < Qup.val →
    0 < L0.val → 0 < cex.val → 0 ≤ cForm → 0 ≤ w0.val →
    0 ≤ Xlam.val → 0 ≤ Pgp.val → 0 ≤ Pg0.val →
    let sUpE := 1 - tLo.val
    let lamE := sUpE ^ 2 * Xlam.val / L0.val
    HasCount 1 sUpE sUp.val → HasCount 1 (1 / tLo.val) invT.val →
    HasCount 8 (L0.val ^ 2) L0sq.val → HasCount 5 lamE lam.val →
    0 ≤ Thp → 0 ≤ Thm → Thp ≤ U.1.val → Thm ≤ M_.1.val →
    U.2.1.val ≤ Ap → M_.2.1.val ≤ Am → U.2.2.1.val ≤ AAp → M_.2.2.1.val ≤ AAm →
    U.2.2.2.val ≤ Bp → M_.2.2.2.val ≤ Bm →
    thetaSup ≤ thUp.val → vpLo.val ≤ vpInf → vpSup ≤ vpUp.val →
    D ≤ thD2'.val → d2Vp ≤ vpD2'.val → cForm ≤ c'.val →
    let (eOm', A', B') := extCoeffs M L c' w0 cex lam sUp Pgp invT L0sq U M_ thUp thD2' vpLo vpUp vpD2'
    ExtCoeffsOpOk M L c' w0 cex lam sUp Pgp invT L0sq U M_ thUp thD2' vpLo vpUp vpD2' →
    ExtNonzeroOpOk M L m n0 sUp Pg0 invT L0 tUp Qup eOm' A' B' →
    extNonzeroTest M L m n0 sUp Pg0 invT L0 tUp Qup eOm' A' B' = true →
    let kap := Real.sqrt (7 / 2)
    let gpE := (kap / 2) * sUpE ^ 2 * Pgp.val * cex.val / (tLo.val * L0.val ^ 2)
    let gpdE := (kap / 2) * sUpE ^ 2 * Pgp.val / (tLo.val * cex.val)
    let CE := kap * sUpE ^ 2 * Pg0.val / (tLo.val * L0.val)
    let G1 := ((n0 * m : ℝ) - 1) ^ 2 / (tUp.val * Qup.val) ^ 2
    let marginE := 1 - (Thp + Thm) - thetaSup
    let aOmE := 1 / 4 + Ap + Am - vpSup
    let aSE := vpInf - D - cForm * w0.val + AAp + AAm
    let BE := Bp + Bm - d2Vp
    Inf29Disj (aSE - gpE + 2 * min (aOmE - lamE) 0) (BE - gpdE) CE G1 ∧ 0 ≤ marginE

def RND_432 : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5) (ι : Type) (l1 : ℕ)
    (c' w0 cex L0 L0sq Pgp Pg0 aMin b0 c0 eMin : Float64Val)
    (lam sUp invT tLo tUp : ι → Float64Val)
    (U M_ : ι → Fin (l1 + 1) → Float64Val × Float64Val × Float64Val × Float64Val)
    (thUp thD2' vpLo vpUp vpD2' : ι → Float64Val)
    (Xlam : ι → Float64Val)
    (Thp Thm Ap Am AAp AAm Bp Bm : ι → Fin (l1 + 1) → ℝ)
    (thetaSup vpInf vpSup D d2Vp : ι → ℝ) (cForm : ℝ),
    HLib M L →
    c'.IsFin → w0.IsFin → cex.IsFin → L0.IsFin → L0sq.IsFin →
    Pgp.IsFin → Pg0.IsFin → aMin.IsFin → b0.IsFin → c0.IsFin → eMin.IsFin →
    0 < L0.val → 0 < cex.val → 0 ≤ cForm → 0 ≤ w0.val →
    0 ≤ Pgp.val → 0 ≤ Pg0.val → 0 ≤ b0.val → 0 ≤ c0.val →
    HasCount 8 (L0.val ^ 2) L0sq.val → cForm ≤ c'.val →
    (∀ i, (lam i).IsFin ∧ (sUp i).IsFin ∧ (invT i).IsFin ∧ (tLo i).IsFin ∧ (tUp i).IsFin ∧
      (Xlam i).IsFin ∧ (thUp i).IsFin ∧ (thD2' i).IsFin ∧ (vpLo i).IsFin ∧ (vpUp i).IsFin ∧
      (vpD2' i).IsFin ∧ 0 < (tLo i).val ∧ (tLo i).val < (tUp i).val ∧ (tUp i).val ≤ 1 ∧
      0 ≤ (Xlam i).val ∧
      HasCount 1 (1 - (tLo i).val) (sUp i).val ∧
      HasCount 1 (1 / (tLo i).val) (invT i).val ∧
      HasCount 5 ((1 - (tLo i).val) ^ 2 * (Xlam i).val / L0.val) (lam i).val ∧
      (thUp i).val ≥ thetaSup i ∧ (vpLo i).val ≤ vpInf i ∧ vpSup i ≤ (vpUp i).val ∧
      D i ≤ (thD2' i).val ∧ d2Vp i ≤ (vpD2' i).val) →
    (∀ i l, (U i l).1.IsFin ∧ (U i l).2.1.IsFin ∧ (U i l).2.2.1.IsFin ∧ (U i l).2.2.2.IsFin ∧
      (M_ i l).1.IsFin ∧ (M_ i l).2.1.IsFin ∧ (M_ i l).2.2.1.IsFin ∧ (M_ i l).2.2.2.IsFin ∧
      0 ≤ Thp i l ∧ 0 ≤ Thm i l ∧ Thp i l ≤ (U i l).1.val ∧ Thm i l ≤ (M_ i l).1.val ∧
      (U i l).2.1.val ≤ Ap i l ∧ (M_ i l).2.1.val ≤ Am i l ∧
      (U i l).2.2.1.val ≤ AAp i l ∧ (M_ i l).2.2.1.val ≤ AAm i l ∧
      (U i l).2.2.2.val ≤ Bp i l ∧ (M_ i l).2.2.2.val ≤ Bm i l) →
    let coeffs i l := extCoeffs M L c' w0 cex (lam i) (sUp i) Pgp (invT i) L0sq
      (U i l) (M_ i l) (thUp i) (thD2' i) (vpLo i) (vpUp i) (vpD2' i)
    let c0Term i := extZeroC0 M L (sUp i) Pg0 (invT i) L0 (tUp i)
    let b0Term i l := M.mul_rn (M.mul_rn (pyMax (coeffs i l).2.2.neg float64Zero)
      (L.npSquare (tUp i))) (margin M)
    let need := extZeroNeed M L b0 c0
    (∀ i l, ExtCoeffsOpOk M L c' w0 cex (lam i) (sUp i) Pgp (invT i) L0sq
      (U i l) (M_ i l) (thUp i) (thD2' i) (vpLo i) (vpUp i) (vpD2' i)) →
    (∀ i l, ChkMul M (tUp i) (tUp i) ∧
      ChkMul M (pyMax (coeffs i l).2.2.neg float64Zero) (L.npSquare (tUp i)) ∧
      ChkMul M (M.mul_rn (pyMax (coeffs i l).2.2.neg float64Zero) (L.npSquare (tUp i))) (margin M)) →
    (∀ i, let s1 := M.mul_rn (sqrt7_2 M L) (L.npSquare (sUp i))
      let s2 := M.mul_rn s1 Pg0; let s3 := M.mul_rn s2 (invT i); let s4 := M.div_rn s3 L0
      let s5 := M.mul_rn s4 (tUp i)
      ChkMul M (sUp i) (sUp i) ∧ ChkMul M (sqrt7_2 M L) (L.npSquare (sUp i)) ∧
      ChkMul M s1 Pg0 ∧ ChkMul M s2 (invT i) ∧ ChkDiv M s3 L0 ∧ ChkMul M s4 (tUp i) ∧
      ChkMul M (margin M) (margin M) ∧ ChkMul M s5 (L.npSquare (margin M))) →
    (sqrt2F M L).IsFin → ChkDiv M b0 twoF → ChkDiv M c0 (sqrt2F M L) →
    (M.add_rn (M.div_rn b0 twoF) (M.div_rn c0 (sqrt2F M L))).IsFin →
    ChkMul M (M.add_rn (M.div_rn b0 twoF) (M.div_rn c0 (sqrt2F M L))) (L.npSquare (margin M)) →
    (∀ i l, fle aMin (coeffs i l).2.1 ∧ fle eMin (coeffs i l).1 ∧ fle (b0Term i l) b0) →
    (∀ i, fle (c0Term i) c0) →
    fle float64Zero eMin → fle need aMin →
    ∀ (i : ι) (l : Fin (l1 + 1)),
      let kap := Real.sqrt (7 / 2)
      let sUpE := 1 - (tLo i).val
      let lamE := sUpE ^ 2 * (Xlam i).val / L0.val
      let gpE := (kap / 2) * sUpE ^ 2 * Pgp.val * cex.val / ((tLo i).val * L0.val ^ 2)
      let gpdE := (kap / 2) * sUpE ^ 2 * Pgp.val / ((tLo i).val * cex.val)
      let marginE := 1 - (Thp i l + Thm i l) - thetaSup i
      let aOmE := 1 / 4 + Ap i l + Am i l - vpSup i
      let aSE := vpInf i - D i - cForm * w0.val + AAp i l + AAm i l
      let BE := Bp i l + Bm i l - d2Vp i
      aMin.val ≤ aSE - gpE + 2 * min (aOmE - lamE) 0 ∧
      max (-(BE - gpdE)) 0 * (tUp i).val ^ 2 ≤ b0.val ∧
      kap * sUpE ^ 2 * Pg0.val * (tUp i).val / ((tLo i).val * L0.val) ≤ c0.val ∧
      0 ≤ marginE ∧
      b0.val / 2 + c0.val / Real.sqrt 2 ≤ aMin.val

def RND_433 : Prop :=
  ∀ (M : ArithModel) (n : ℕ) (g : Fin n → Float64Val) (t1 : Float64Val),
    t1.IsFin → 0 ≤ t1.val → t1.val < 1 →
    (∀ j, (g j).IsFin ∧ 0 ≤ (g j).val ∧ ((g j).val = 0 ∨ tiny1000 ≤ (g j).val)) →
    let fac := firstRingFactor M
    let f := fac.val * (1 - (2 : ℝ) ^ (-53 : ℤ))
    1 / (1 - t1.val) ^ 2 ≤ f →
    (∀ j, (M.mul_rn fac (g j)).IsFin) →
    1 / (1 - t1.val) ^ 2 ≤ f ∧
    ∀ j, 0 ≤ (M.mul_rn fac (g j)).val ∧ f * (g j).val ≤ (M.mul_rn fac (g j)).val

def RND_434 : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5),
    (∀ x : Float64Val, x.IsFin →
      M.mul_rn x float64Zero = float64Zero ∧ M.mul_rn float64Zero x = float64Zero ∧
      M.mul_rn x float64One = x ∧ M.mul_rn float64One x = x ∧
      M.add_rn float64Zero x = x) ∧
    (∀ (breaks knots : List Float64Val) (mu : Fin (breaks.length - 1) → ℕ),
      2 ≤ breaks.length → (∀ x ∈ breaks, x.IsFin) → (∀ x ∈ knots, x.IsFin) →
      (∀ (p q : Fin knots.length), p.val ≤ q.val → fle (knots.get p) (knots.get q)) →
      (∀ i : Fin (breaks.length - 1),
        let a := breaks.get ⟨i.val, by omega⟩
        let b := breaks.get ⟨i.val + 1, by omega⟩
        let mid := M.div_rn (M.add_rn a b) twoF
        fle a mid ∧ flt mid b) →
      (∀ i : Fin (breaks.length - 1), ∃ h : mu i + 1 < knots.length,
        let a := breaks.get ⟨i.val, by omega⟩
        let b := breaks.get ⟨i.val + 1, by omega⟩
        fle (knots.get ⟨mu i, by omega⟩) a ∧ fle b (knots.get ⟨mu i + 1, h⟩)) →
      ∀ (i : Fin (breaks.length - 1)) (q : Fin knots.length),
        let a := breaks.get ⟨i.val, by omega⟩
        let b := breaks.get ⟨i.val + 1, by omega⟩
        let mid := M.div_rn (M.add_rn a b) twoF
        (fle (knots.get q) mid ↔ q.val ≤ mu i)) ∧
    (∀ (x : Float64Val) (on : Bool), x.IsFin →
      M.mul_rn x (if on then float64One else float64Zero) = if on then x else float64Zero) ∧
    (∀ (xs : List ℕ), xs.sum ≤ 2 ^ 53 →
      let s := xs.foldl (fun acc x => M.add_rn acc (toFloat M (x : ℝ))) float64Zero
      s.IsFin ∧ s.val = (xs.sum : ℝ) ∧ (flt float64Zero s ↔ ∃ x ∈ xs, x ≠ 0)) ∧
    (∀ (site3 : ℕ) (gradFirst sUp sLo h invT1 invT2 L0sq : Float64Val),
      tailGradient M L site3 true gradFirst sUp h invT1 L0sq =
        tailGradient M L site3 true gradFirst sUp h invT2 L0sq ∧
      tailScaledGrad M L true gradFirst L0sq sLo sUp h invT1 =
        tailScaledGrad M L true gradFirst L0sq sLo sUp h invT2) ∧
    (M.sub_rn float64One float64One = float64Zero) ∧
    (∀ (ch2 L0sq far : Float64Val), ch2.IsFin → L0sq.IsFin → far.IsFin →
      0 ≤ ch2.val → 0 < far.val →
      (¬ flt float64Zero ch2 → ch2.val = 0 ∧ ch2.val * L0sq.val / far.val ^ 2 = 0)) ∧
    (∀ (v : Float64Val), v.IsFin → 0 ≤ v.val → pyMax float64Zero v = v) ∧
    (∀ (gD : Float64Val) (l l_b : ℕ), gD.IsFin → (M.mul_rn gD (margin M)).IsFin →
      M.mul_rn (M.mul_rn gD (margin M)) (if l ≤ l_b then float64One else float64Zero) =
        if l ≤ l_b then M.mul_rn gD (margin M) else float64Zero)

end NSOrbit
