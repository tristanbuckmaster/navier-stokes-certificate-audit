import NSOrbit.Statements.Rnd3aDefsA

open scoped BigOperators Classical ComplexOrder
open NSOrbit.Rnd3a

namespace NSOrbit

namespace Rnd3aB

def SqInDomain (z : ℝ) : Prop :=
  z = 0 ∨ ((2 : ℝ) ^ (-1022 : ℤ) ≤ z ^ 2 ∧ z ^ 2 ≤ omegaMax)

def FreeNumbersFinNN (f : FreeNumbers) : Prop :=
  (∀ v ∈ [f.upsilon, f.upsilonPerp, f.upsilonB, f.gammaO, f.gammaT, f.gammaD,
      f.beta1, f.beta2, f.beta3, f.ell, f.L], v.IsFin ∧ 0 ≤ v.val)

noncomputable def longHExact (n : Option ℤ) (x : CellBounds) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  let k9 : ℝ := 3 / Real.sqrt 8
  x.hi.foldl (fun out y =>
    let hi : Prop := longHigh n y
    let f0 : ℝ := if hi then 1 + 1 / y.beta.val else y.beta.val
    let f : ℝ := if n = none then max f0 y.beta.val else f0
    let uSrc : ℝ := if hi then y.upL.val + y.upH.val else y.upH.val
    let uRow : ℝ := if hi then y.upH.val else y.upL.val
    (out.1 + f * y.eS.val, out.2.1 + f * k9 * y.eG.val,
      out.2.2.1 + 2 * uSrc * y.eW.val ^ 2, out.2.2.2.1 + 2 * uSrc * y.eO.val ^ 2,
      out.2.2.2.2 + 1 / uRow)) (0, 0, 0, 0, 0)

def longHInRange (M : ArithModel) (L : ArithLibsV5) (n : Option ℤ) (x : CellBounds) : Prop :=
  let H := longHarmonicTerms n x
  H.h0.InRange M L ∧ H.h1.InRange M L ∧ H.h2.InRange M L ∧ H.h3.InRange M L ∧ H.h4.InRange M L

noncomputable def offChargeBase (n : Option ℤ) (x : CellBounds) (f : FreeNumbers) : ℝ × ℝ × ℝ :=
  let k9 : ℝ := 3 / Real.sqrt 8
  let He := longHExact n x
  (x.eS.val + 2 * f.upsilon.val * x.eW.val ^ 2 + He.1 + He.2.2.1,
    (k9 * x.eG.val + He.2.1) * f.L.val,
    (k9 * x.eG.val + He.2.1) / f.ell.val + 2 * f.upsilon.val * x.eO.val ^ 2 + He.2.2.2.1)

end Rnd3aB

def RND_214 : Prop :=
  (∀ (f : FreeNumbers) (x : CellBounds),
    f.Tested x →
    (∀ v ∈ [f.upsilon, f.upsilonPerp, f.upsilonB, f.gammaO, f.gammaT, f.gammaD,
        f.beta1, f.beta2, f.beta3, f.ell, f.L, x.eW, x.eO, x.eb, x.eX, x.xD], v.IsFin) →
    0 < f.beta1.val ∧ 0 < f.beta2.val ∧ 0 < f.beta3.val ∧ 0 < f.ell.val ∧ 0 < f.L.val ∧
      (0 < f.upsilon.val ↔ x.eW.val ≠ 0 ∨ x.eO.val ≠ 0) ∧
      (0 < f.upsilonB.val ↔ x.eb.val ≠ 0) ∧
      (0 < f.gammaO.val ↔ x.eX.val ≠ 0) ∧
      (0 < f.gammaD.val ↔ x.xD.val ≠ 0)) ∧
  (∀ (M : ArithModel) (L : ArithLibsV5) (epsA cap share tau : Float64Val) (box : CellBox)
    (nu km : ℕ),
    OutsideFactsV5 M L →
    epsA.IsFin → cap.IsFin → share.IsFin → tau.IsFin → box.r2.IsFin → box.z2.IsFin →
    0 ≤ epsA.val → 0 < cap.val → 0 < share.val → 0 < tau.val → 0 < box.r2.val →
    Rnd3aB.SqInDomain box.r2.val → Rnd3aB.SqInDomain box.z2.val →
    (nu ≠ 0 → 0 < epsA.val →
      Rnd3aB.SqInDomain ((2 * mathPi * FloatExpr.lit (nu : ℝ) * eps1 epsA).num M L)) →
    let uf := upsilonFreq epsA cap share tau box nu km
    uf.InRange M L →
    let v := uf.eval M L
    v.IsFin ∧ (0 < v.val ↔ nu ≠ 0 ∧ 0 < epsA.val) ∧
      (v.val ≠ 0 → (toFloat M (1 / 10 ^ 30)).val < v.val))

def RND_215 : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5) (cs : Bool) (x : CellBounds) (lam0 g00 g10 : Float64Val),
    lam0.IsFin → g00.IsFin → g10.IsFin → 0 ≤ lam0.val → 0 ≤ g00.val → 0 ≤ g10.val →
    x.Tested M → x.NoPerp → x.hi.length ≤ 1 →
    (fieldLambda cs x lam0).InRange M L →
    (fieldG0 x g00).InRange M L →
    (fieldGPrime cs x g10).InRange M L →
    lam0.val + x.eS.val + (x.hi.map fun y => y.eS.val).sum ≤ (fieldLambda cs x lam0).num M L ∧
      g00.val + x.eG.val ≤ (fieldG0 x g00).num M L ∧
      g10.val + 2 * x.eG.val + (x.hi.map fun y => y.eG.val).sum ≤
        (fieldGPrime cs x g10).num M L

def RND_216 : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5) (cs : Bool) (epsA upsFreq : Float64Val)
    (box : CellBox) (x : CellBounds) (f : FreeNumbers) (low : Prop) (n : ℤ) (nu : ℕ)
    (w : ModeWeights),
    OutsideFactsV5 M L →
    x.Tested M → f.Tested x → Rnd3aB.FreeNumbersFinNN f →
    x.pW = float64Zero → x.pO = float64Zero →
    epsA.IsFin → 0 ≤ epsA.val → Admissible M epsA → upsFreq.IsFin → 0 ≤ upsFreq.val →
    Rnd3aB.SqInDomain ((2 * mathPi * FloatExpr.lit (nu : ℝ) * eps1 epsA * UP).num M L) →
    IsFloat64 w.aOmega → IsFloat64 w.aS → IsFloat64 w.aV →
    Rnd3aB.longHInRange M L (some n) x →
    let mc := modeCharges cs epsA box x f low n nu upsFreq w
    mc.tailOmega.InRange M L → mc.tailS.InRange M L → mc.tailV.InRange M L →
    let He := Rnd3aB.longHExact (some n) x
    let k9 : ℝ := 3 / Real.sqrt 8
    let go' : ℝ := if low then f.gammaO.val else 0
    let eps1Exact : ℝ := epsA.val / (2 * Real.pi)
    mc.tailOmega.num M L ≤
        w.aOmega - 2 * f.upsilon.val * x.eW.val ^ 2 - He.2.2.1 - x.eS.val - He.1 ∧
      mc.tailS.num M L ≤ w.aS - go' - (k9 * x.eG.val + He.2.1) * f.L.val ∧
      mc.tailV.num M L ≤
        w.aV - 2 * f.upsilon.val * x.eO.val ^ 2 -
          upsFreq.val * (2 * Real.pi * (nu : ℝ) * eps1Exact) ^ 2 -
          He.2.2.2.1 - (k9 * x.eG.val + He.2.1) / f.ell.val

def RND_217 : Prop :=
  (∀ (M : ArithModel) (L : ArithLibsV5) (n : Option ℤ) (x : CellBounds),
    OutsideFactsV5 M L → x.Tested M → Rnd3aB.longHInRange M L n x →
    let H := longHarmonicTerms n x
    let He := Rnd3aB.longHExact n x
    He.1 ≤ H.h0.num M L ∧ He.2.1 ≤ H.h1.num M L ∧ He.2.2.1 ≤ H.h2.num M L ∧
      He.2.2.2.1 ≤ H.h3.num M L ∧ He.2.2.2.2 ≤ H.h4.num M L) ∧
  (∀ (M : ArithModel) (L : ArithLibsV5) (cs : Bool) (epsA upsFreq beta upsR : Float64Val)
    (box : CellBox) (x : CellBounds) (f : FreeNumbers) (low : Prop) (n : ℤ) (nu : ℕ)
    (w : ModeWeights) (off : List ClassNumbers),
    OutsideFactsV5 M L →
    x.Tested M → x.NoPerp → f.Tested x → Rnd3aB.FreeNumbersFinNN f →
    epsA.IsFin → 0 ≤ epsA.val → upsFreq.IsFin → 0 ≤ upsFreq.val →
    beta.IsFin → 0 < beta.val → upsR.IsFin → 0 < upsR.val →
    (∀ y ∈ off, y.S.IsFin ∧ 0 ≤ y.S.val ∧ y.G.IsFin ∧ 0 ≤ y.G.val ∧
      y.kappa.IsFin ∧ 0 ≤ y.kappa.val) →
    off.length < 1000 →
    Rnd3aB.longHInRange M L (some n) x →
    let mc := modeCharges cs epsA box x f low n nu upsFreq w
    let oa := offAdded cs beta upsR f.ell off mc.xOm mc.xS mc.xV mc.ups
    oa.xOm.InRange M L → oa.xS.InRange M L → oa.xV.InRange M L → oa.ups.InRange M L →
    let He := Rnd3aB.longHExact (some n) x
    let k9 : ℝ := 3 / Real.sqrt 8
    let U : ℝ :=
      (if f.upsilon.val ≠ 0 then 1 / f.upsilon.val else 0) +
        (if upsFreq.val ≠ 0 then 1 / upsFreq.val else 0) +
        (if low ∧ f.upsilonB.val ≠ 0 then 1 / f.upsilonB.val else 0) + He.2.2.2.2
    2 * x.eS.val + 2 * He.1 + (off.map fun y => beta.val * y.S.val).sum ≤ oa.xOm.num M L ∧
      (k9 * x.eG.val + He.2.1) * (f.L.val + f.ell.val) +
          (off.map fun y => beta.val * (1 / 2 : ℝ) * y.kappa.val * y.G.val * f.ell.val).sum ≤
        oa.xS.num M L ∧
      2 * (k9 * x.eG.val + He.2.1) / f.L.val +
          (off.map fun y => beta.val * (1 / 2 : ℝ) * y.kappa.val * y.G.val / f.ell.val).sum ≤
        oa.xV.num M L ∧
      U + (off.length : ℝ) / upsR.val ≤ oa.ups.num M L)

def RND_218 : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5) (x : CellBounds) (f : FreeNumbers) (low : Prop) (n : ℤ),
    OutsideFactsV5 M L → x.Tested M → x.NoPerp → f.Tested x → Rnd3aB.FreeNumbersFinNN f →
    Rnd3aB.longHInRange M L (some n) x →
    let bc := bandCharges x f low n
    bc.1.InRange M L → bc.2.1.InRange M L → bc.2.2.InRange M L →
    let He := Rnd3aB.longHExact (some n) x
    let k9 : ℝ := 3 / Real.sqrt 8
    let go' : ℝ := if low then f.gammaO.val else 0
    x.eS.val + 2 * f.upsilon.val * x.eW.val ^ 2 + He.1 + He.2.2.1 ≤ bc.1.num M L ∧
      (k9 * x.eG.val + He.2.1) * f.L.val + go' ≤ bc.2.1.num M L ∧
      (k9 * x.eG.val + He.2.1) / f.ell.val + 2 * f.upsilon.val * x.eO.val ^ 2 + He.2.2.2.1 ≤
        bc.2.2.num M L

def RND_219 : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5) (cs : Bool) (x : CellBounds) (f : FreeNumbers)
    (beta ups halfWidth : Float64Val) (classes : List ClassNumbers),
    OutsideFactsV5 M L → x.Tested M → x.NoPerp → f.Tested x → Rnd3aB.FreeNumbersFinNN f →
    beta.IsFin → 0 < beta.val → ups.IsFin → 0 ≤ ups.val → halfWidth.IsFin → 0 < halfWidth.val →
    classes.length ≤ 16 →
    (∀ y ∈ classes, y.S.IsFin ∧ 0 ≤ y.S.val ∧ y.G.IsFin ∧ 0 ≤ y.G.val ∧
      y.W.IsFin ∧ 0 ≤ y.W.val ∧ Rnd3aB.SqInDomain y.W.val ∧
      y.O.IsFin ∧ 0 ≤ y.O.val ∧ Rnd3aB.SqInDomain y.O.val ∧
      y.kappa.IsFin ∧ 0 ≤ y.kappa.val) →
    Rnd3aB.longHInRange M L none x →
    let row := chargesRow cs x f beta ups halfWidth classes
    row.1.InRange M L → row.2.1.InRange M L → row.2.2.InRange M L →
    let base := Rnd3aB.offChargeBase none x f
    base.1 + (classes.map fun y => y.S.val / beta.val + 2 * ups.val * y.W.val ^ 2).sum ≤
        row.1.num M L ∧
      base.2.1 +
          (classes.map fun y =>
            (1 / 2 : ℝ) * y.kappa.val * y.G.val * halfWidth.val / beta.val).sum ≤
        row.2.1.num M L ∧
      base.2.2 +
          (classes.map fun y =>
            (1 / 2 : ℝ) * y.kappa.val * y.G.val / halfWidth.val / beta.val +
              2 * ups.val * y.O.val ^ 2).sum ≤
        row.2.2.num M L

def RND_220 : Prop :=
  ∀ (M : ArithModel) (c mu t B Z x : ℝ) (hi lo : Float64Val),
    0 < c → 0 < mu → 0 < t →
    SplitBelow M x hi lo →
    c * mu ^ 2 / (4 * Real.pi) + B + Z / 4 ≤ globalKappaCoefficient c mu B Z ∧
      globalZetaCoefficient t Z = 1 / (4 * piBelow * t) ∧
      1 / (4 * Real.pi * t) < globalZetaCoefficient t Z ∧
      hi.val + lo.val ≤ x

def RND_221 : Prop :=
  (∀ (M : ArithModel) (L : ArithLibsV5) (cs : Bool) (on : List ShiftNumbers),
    OutsideFactsV5 M L → on.length ≤ 32 →
    (∀ d ∈ on, d.sS.IsFin ∧ 0 ≤ d.sS.val ∧ d.sG.IsFin ∧ 0 ≤ d.sG.val ∧
      d.eta.IsFin ∧ 0 < d.eta.val) →
    let y' := ygSums cs on
    y'.1.InRange M L → y'.2.1.InRange M L → y'.2.2.InRange M L →
    let k9 : ℝ := 3 / Real.sqrt 8
    (on.map fun d => d.sS.val).sum ≤ y'.1.num M L ∧
      k9 * (on.map fun d => d.sG.val * d.eta.val).sum ≤ y'.2.1.num M L ∧
      k9 * (on.map fun d => d.sG.val / d.eta.val).sum ≤ y'.2.2.num M L) ∧
  (∀ (total near : Float64Val × Float64Val × Float64Val) (nearOn farOn : List ShiftNumbers),
    SplitBoundsSums total near nearOn farOn →
    (∀ d ∈ nearOn ++ farOn, 0 ≤ d.sG.val ∧ 0 ≤ d.eta.val) →
    let k9 : ℝ := 3 / Real.sqrt 8
    (nearOn.map fun d => d.sS.val).sum ≤ near.1.val ∧
      k9 * (nearOn.map fun d => d.sG.val * d.eta.val).sum ≤ near.2.1.val ∧
      k9 * (nearOn.map fun d => d.sG.val / d.eta.val).sum ≤ near.2.2.val ∧
      (farOn.map fun d => d.sS.val).sum ≤ total.1.val - near.1.val ∧
      k9 * (farOn.map fun d => d.sG.val * d.eta.val).sum ≤ total.2.1.val - near.2.1.val ∧
      k9 * (farOn.map fun d => d.sG.val / d.eta.val).sum ≤ total.2.2.val - near.2.2.val)

def RND_222 : Prop :=
  (∀ (m : ℕ) (x : Fin m → ℝ),
    (∀ j, 0 ≤ x j) →
    let al : Fin m → ℚ := fun j => (⌊x j * (2 : ℝ) ^ 30⌋ : ℚ) / 2 ^ 30 + 1 / 2 ^ 40
    (∑ j, al j) ≤ 1 →
    (∀ j, (1 / 2 ^ 40 : ℚ) ≤ al j ∧ 0 < al j) ∧ (∑ j, al j) ≤ 1) ∧
  (∀ (m : ℕ) (v : Fin m → ℝ),
    (∀ j, 0 ≤ v j) →
    let w : Fin m → ℚ := fun j => ((⌊v j * (2 : ℝ) ^ 30⌋ + 1 : ℤ) : ℚ) / 2 ^ 30
    (∑ j, w j) ≤ 19 / 20 →
    (∀ j, (1 / 2 ^ 30 : ℚ) ≤ w j ∧ 0 < w j) ∧ (∑ j, w j) ≤ 19 / 20) ∧
  (∀ (m : ℕ) (s : Fin m → ℚ),
    (∀ j, 0 ≤ s j) → ((∑ j, s j) = 1 ∨ ∀ j, s j = 0) →
    (∀ j, 0 ≤ s j) ∧ ((∑ j, s j) = 1 ∨ ∀ j, s j = 0))

def RND_223 : Prop :=
  ∀ (M : ArithModel) (c : ℚ),
    0 ≤ c →
    ((c : ℝ) = 0 ∨ ((2 : ℝ) ^ (-1022 : ℤ) ≤ (c : ℝ) ∧ (c : ℝ) ≤ (10 : ℝ) ^ (300 : ℕ))) →
    let c' := M.mul_rn (toFloat M (c : ℝ)) (toFloat M (1 + 4 * u))
    c'.IsFin ∧ (c : ℝ) ≤ c'.val ∧
      ∀ (n : ℕ) (G : Matrix (Fin n) (Fin n) ℂ),
        G.PosSemidef → ((c'.val - (c : ℝ)) • G).PosSemidef

def RND_224 : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5) (x U : ℝ) (hd tl : Float64Val),
    OutsideFactsV5 M L →
    hd.IsFin → tl.IsFin → 0 ≤ U → U ≤ (10 : ℝ) ^ (300 : ℕ) →
    |x - hd.val - tl.val| ≤ U →
    let rd := M.add_rn (M.mul_rn (toFloat M (L.arbFloat U)) (toFloat M (1 + 8 * u)))
      (toFloat M (1 / 10 ^ 320))
    rd.IsFin ∧ |x - hd.val - tl.val| ≤ rd.val

def RND_225 : Prop :=
  ∀ (M : ArithModel) (E : ℤ) (z : Fin 3 → ℤ),
    (-977 : ℤ) ≤ E → E ≤ 1021 →
    (∀ i, |z i| ≤ (2 : ℤ) ^ 45) →
    let unit : ℝ := (2 : ℝ) ^ (E - 45)
    let k : Fin 3 → Float64Val := fun i => toFloat M ((z i : ℝ) * unit)
    let k4 : Float64Val := (M.add_rn (M.add_rn (k 0) (k 1)) (k 2)).neg
    (∀ i, (k i).IsFin ∧ (k i).val = (z i : ℝ) * unit) ∧
      k4.IsFin ∧
      (∀ σ : Equiv.Perm (Fin 3),
        (M.add_rn (M.add_rn (k (σ 0)) (k (σ 1))) (k (σ 2))).neg = k4) ∧
      (k 0).val + (k 1).val + (k 2).val + k4.val = 0

def RND_226 : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5) (x : CellBounds) (f : FreeNumbers) (n : ℤ),
    OutsideFactsV5 M L → x.Tested M → x.NoPerp → f.Tested x → Rnd3aB.FreeNumbersFinNN f →
    (∀ y ∈ x.hi, x.hi.length = 1 ∧ y.N = 0) →
    |n| ≤ (nLow x : ℤ) →
    Rnd3aB.longHInRange M L (some 0) x →
    let D := deactivatedCharges x f (some 0)
    D.1.InRange M L → D.2.1.InRange M L → D.2.2.InRange M L →
    let base := Rnd3aB.offChargeBase (some n) x f
    base.1 ≤ D.1.num M L ∧ base.2.1 ≤ D.2.1.num M L ∧ base.2.2 ≤ D.2.2.num M L

end NSOrbit
