import NSOrbit.Statements.OutsideFactsV5
import NSOrbit.Statements.RoundingBalls

open scoped BigOperators Classical
namespace NSOrbit
namespace Rnd3a

noncomputable def toFloat (M : ArithModel) (r : ℝ) : Float64Val := roundRNVal M.rn M.rn_mem r

def flt : Float64Val → Float64Val → Prop
  | .finite x _, .finite y _ => x < y
  | .finite _ _, .posInf | .negInf, .finite _ _ | .negInf, .posInf => True
  | _, _ => False

def fle (a b : Float64Val) : Prop := flt a b ∨ (a = b ∧ a ≠ .nan)

noncomputable def pyMax (a b : Float64Val) : Float64Val := if flt a b then b else a

noncomputable def pyMin (a b : Float64Val) : Float64Val := if flt b a then b else a

def truthy : Float64Val → Prop | .finite x _ => x ≠ 0 | _ => True

def HasCount (k : ℕ) (y y' : ℝ) : Prop :=
  ∃ rho : ℝ, (1 - u) ^ k ≤ rho ∧ rho ≤ ((1 - u) ^ k)⁻¹ ∧ y' = y * rho

inductive FloatExpr where
  | held (x : Float64Val)
  | lit (q : ℝ)
  | add (a b : FloatExpr)
  | sub (a b : FloatExpr)
  | mul (a b : FloatExpr)
  | div (a b : FloatExpr)
  | neg (a : FloatExpr)
  | absv (a : FloatExpr)
  | maxPy (a b : FloatExpr)
  | minPy (a b : FloatExpr)
  | sq (a : FloatExpr)
  | pow (a : FloatExpr) (y : ℝ)
  | fn (f : ℝ → ℝ) (a : FloatExpr)

  | single (a : FloatExpr)
  | ifNonzero (c a b : FloatExpr)

  | ifAbsGe (x y a b : FloatExpr)
namespace FloatExpr
instance : Add FloatExpr := ⟨add⟩
instance : Sub FloatExpr := ⟨sub⟩
instance : Mul FloatExpr := ⟨mul⟩
instance : Div FloatExpr := ⟨div⟩
instance : Neg FloatExpr := ⟨neg⟩
instance (n : ℕ) : OfNat FloatExpr n := ⟨lit (n : ℝ)⟩
instance : OfScientific FloatExpr := ⟨fun m s e => lit ((OfScientific.ofScientific m s e : ℚ) : ℝ)⟩
end FloatExpr

noncomputable def libValue (M : ArithModel) (f : ℝ → ℝ) : Float64Val → Float64Val
  | .finite x _ => toFloat M (f x) | _ => .nan

def pySite : ℕ := 0

noncomputable def FloatExpr.eval (M : ArithModel) (L : ArithLibsV5) : FloatExpr → Float64Val
  | .held x => x
  | .lit q => toFloat M q
  | .add a b => M.add_rn (a.eval M L) (b.eval M L)
  | .sub a b => M.sub_rn (a.eval M L) (b.eval M L)
  | .mul a b => M.mul_rn (a.eval M L) (b.eval M L)
  | .div a b => M.div_rn (a.eval M L) (b.eval M L)
  | .neg a => (a.eval M L).neg
  | .absv a => (a.eval M L).abs
  | .maxPy a b => pyMax (a.eval M L) (b.eval M L)
  | .minPy a b => pyMin (a.eval M L) (b.eval M L)
  | .sq a => libValue M (fun x => L.powIntHost pySite x 2) (a.eval M L)
  | .pow a y => libValue M (fun x => L.powHost pySite x y) (a.eval M L)
  | .fn f a => libValue M f (a.eval M L)
  | .single a => libValue M M.rn32 (a.eval M L)
  | .ifNonzero c a b => if truthy (c.eval M L) then a.eval M L else b.eval M L
  | .ifAbsGe x y a b => if fle (y.eval M L).abs (x.eval M L).abs then a.eval M L else b.eval M L

def Noted (M : ArithModel) (v : Float64Val) (nonzero : Prop) : Prop :=
  v.IsFin ∧ flt v.abs (toFloat M ((10 : ℝ) ^ 300)) ∧ (v.val = 0 → ¬ nonzero) ∧
    (v.val ≠ 0 → (2 : ℝ) ^ (-1022 : ℤ) ≤ |v.val|)

noncomputable def FloatExpr.InRange (M : ArithModel) (L : ArithLibsV5) : FloatExpr → Prop
  | .held x => x.IsFin
  | .lit q => (toFloat M q).IsFin
  | .add a b => a.InRange M L ∧ b.InRange M L ∧ ((FloatExpr.add a b).eval M L).IsFin
  | .sub a b => a.InRange M L ∧ b.InRange M L ∧ ((FloatExpr.sub a b).eval M L).IsFin
  | .mul a b => a.InRange M L ∧ b.InRange M L ∧
      Noted M ((FloatExpr.mul a b).eval M L) ((a.eval M L).val ≠ 0 ∧ (b.eval M L).val ≠ 0)
  | .div a b => a.InRange M L ∧ b.InRange M L ∧ Noted M ((FloatExpr.div a b).eval M L) ((a.eval M L).val ≠ 0)
  | .neg a | .absv a => a.InRange M L
  | .maxPy a b | .minPy a b => a.InRange M L ∧ b.InRange M L
  | .sq a => a.InRange M L ∧ Noted M ((FloatExpr.sq a).eval M L) ((a.eval M L).val ≠ 0)
  | .pow a y => a.InRange M L ∧ Noted M ((FloatExpr.pow a y).eval M L) ((a.eval M L).val ≠ 0)
  | .fn f a => a.InRange M L ∧ ((FloatExpr.fn f a).eval M L).IsFin
  | .single a => a.InRange M L ∧ ((FloatExpr.single a).eval M L).IsFin ∧
      (((FloatExpr.single a).eval M L).val = 0 ↔ (a.eval M L).val = 0) ∧
      (((FloatExpr.single a).eval M L).val ≠ 0 →
        flt (toFloat M (1 / 10 ^ 30)) ((FloatExpr.single a).eval M L).abs)
  | .ifNonzero c a b => c.InRange M L ∧ (if truthy (c.eval M L) then a.InRange M L else b.InRange M L)
  | .ifAbsGe x y a b => x.InRange M L ∧ y.InRange M L ∧
      (if fle (y.eval M L).abs (x.eval M L).abs then a.InRange M L else b.InRange M L)

noncomputable def FloatExpr.num (M : ArithModel) (L : ArithLibsV5) (a : FloatExpr) : ℝ := (a.eval M L).val
open FloatExpr (held lit sq)

def intLit (k : ℤ) : FloatExpr := lit (k : ℝ)

def sumPlain (xs : List FloatExpr) : FloatExpr := xs.foldl (fun s x => s + x) 0

def sumStep (st : FloatExpr × FloatExpr) (x : FloatExpr) : FloatExpr × FloatExpr :=
  let t := st.1 + x
  (t, st.2 + .ifAbsGe st.1 x (st.1 - t + x) (x - t + st.1))

def sumCompensated (xs : List FloatExpr) : FloatExpr :=
  let st := xs.foldl sumStep (0, 0)
  .ifNonzero st.2 (st.1 + st.2) st.1

def pySum (cs : Bool) (xs : List FloatExpr) : FloatExpr := if cs then sumCompensated xs else sumPlain xs

def ifAny (xs : List FloatExpr) (a b : FloatExpr) : FloatExpr := xs.foldr (fun c r => .ifNonzero c a r) b

def UP : FloatExpr := 1 + 1e-12

def DOWN : FloatExpr := 1 / UP

noncomputable def kappaTraceFree : FloatExpr := .pow 3.5 (1 / 2) * (1 + 1e-15)

noncomputable def kappaGeneral : FloatExpr := 3 / .pow 2 (1 / 2) * (1 + 1e-15)

noncomputable def kappa9 : FloatExpr := 3 / .pow 8 (1 / 2) * UP

def RootConstantTest (K : Float64Val) (q : ℝ) : Prop := K.IsFin ∧ q ≤ K.val ^ 2

noncomputable def piBelow : ℝ := 314159265358979 / 10 ^ 14

noncomputable def piDouble : ℝ := 884279719003555 / 2 ^ 48

noncomputable def mathPi : FloatExpr := lit piDouble

def raiseUp (v : FloatExpr) : FloatExpr := v + 1e-12 * .absv v + 1e-300

def lowerDifference (a b : FloatExpr) : FloatExpr := a - b - 1e-11 * (.absv a + .absv b)

def upward (v : FloatExpr) : FloatExpr := v * UP + .ifNonzero v 1e-300 0

def below (a b : FloatExpr) : FloatExpr := a - b * UP - 1e-13 * (.absv a + .absv b)

def shadeDown (x : ℝ) : FloatExpr := lit x - 1e-15 * .absv (lit x)

def topOf (a b : FloatExpr) : FloatExpr := .maxPy a b

structure CellBox where
  r1 : Float64Val
  r2 : Float64Val
  z1 : Float64Val
  z2 : Float64Val

noncomputable def radialFactors (b : CellBox) : Float64Val × Float64Val :=
  if truthy b.r1 then (b.r1, b.r2) else (float64One, float64One)

structure FieldConstants where
  kappa : Float64Val
  lam : Float64Val
  g0 : Float64Val
  gPrime : Float64Val
section TailBudgets
variable (rNear rFar : Float64Val) (C : FieldConstants) (ell : Float64Val) (aOmega aS aV : FloatExpr)

def gTotal : FloatExpr := held C.g0 + held C.gPrime

def tailAllowance : FloatExpr :=
  held rFar * (.absv aS + .absv aV + .absv aOmega + .absv (held C.lam)) * 1e-13

def tailAv : FloatExpr :=
  raiseUp (.maxPy (held rNear * (0.5 * held C.kappa * gTotal C / held ell - aV))
      (held rFar * (0.5 * held C.kappa * gTotal C / held ell - aV)))
    + tailAllowance rFar C aOmega aS aV

def tailAomega : FloatExpr :=
  raiseUp (.maxPy (held rNear * (held C.lam - aOmega)) (held rFar * (held C.lam - aOmega)))
    + tailAllowance rFar C aOmega aS aV

def tailAs : FloatExpr :=
  raiseUp (.maxPy (-held rNear * (aS - 0.5 * held C.kappa * gTotal C * held ell))
      (-held rFar * (aS - 0.5 * held C.kappa * gTotal C * held ell)))
    + tailAllowance rFar C aOmega aS aV
end TailBudgets

noncomputable def eigenvalueRadial (j : ℕ) (b : CellBox) : ℝ :=
  4 * (j : ℝ) * ((j : ℝ) + 1 + (if b.r1.val = 0 then 1 else 0)) / (b.r2.val - b.r1.val) ^ 2

noncomputable def eigenvalueVertical (j : ℕ) (b : CellBox) : ℝ :=
  4 * (j : ℝ) * ((j : ℝ) + 1) / (b.z2.val - b.z1.val) ^ 2

noncomputable def tailMu (Q : ℕ) (b : CellBox) : ℝ :=
  (if b.r1.val = 0 then 1 else b.r1.val) * min (eigenvalueRadial (Q + 1) b) (eigenvalueVertical (Q + 1) b)

noncomputable def tailLambda (k : ℤ) (Q : ℕ) (b : CellBox) : ℝ :=
  tailMu Q b + ((max (|k| - 2) 0 : ℤ) : ℝ) ^ 2 / b.r2.val

noncomputable def tailLambdaOmega (k : ℤ) (Q : ℕ) (b : CellBox) : ℝ :=
  tailMu Q b + ((max (|k| - 1) 0 : ℤ) : ℝ) ^ 2 / b.r2.val

noncomputable def tailLambdaV (Q : ℕ) (b : CellBox) : ℝ := min (eigenvalueRadial Q b) (eigenvalueVertical Q b)

noncomputable def cellAomega (rLow rUp lam aw : ℝ) : ℝ := max (rLow * (lam - aw)) (rUp * (lam - aw))

noncomputable def cellAs (rLow rUp kc gt ell as : ℝ) : ℝ :=
  max (rLow * (1 / 2 * kc * gt * ell - as)) (rUp * (1 / 2 * kc * gt * ell - as))

noncomputable def cellAv (rLow rUp kc gt ell av : ℝ) : ℝ :=
  max (rLow * (1 / 2 * kc * gt / ell - av)) (rUp * (1 / 2 * kc * gt / ell - av))

noncomputable def cellBandLambdaS (k : ℕ) (r2 e ew aw as av kc lam g0 g1 ell : ℝ) : ℝ :=
  e * ((k : ℝ) - 2) ^ 2 / r2 ^ 2 + as - 1 / 2 * kc * g1 * ell
    - 2 * max 0 (lam - aw - ew * ((k : ℝ) - 1) ^ 2 / r2 ^ 2)
    - kc * g0 * r2 / ((k : ℝ) - 1)
    - max 0 (1 / 2 * kc * g1 / ell - av) * r2 ^ 2 / ((k : ℝ) - 1) ^ 2

structure TailBudgets where
  Aomega : Float64Val
  As : Float64Val
  Av : Float64Val
  betaS : Float64Val
  lambdaS : Float64Val
  gammaS : Float64Val
  betaV : Float64Val
  lambdaV : Float64Val
  gammaV : Float64Val
  avK : Float64Val

structure M2Exact (box : CellBox) (k : ℤ) (Q : ℕ) (e eOmega extraS extraV : Float64Val) (b : TailBudgets) : Prop where
  finite : box.r1.IsFin ∧ box.r2.IsFin ∧ box.z1.IsFin ∧ box.z2.IsFin ∧ e.IsFin ∧ eOmega.IsFin ∧ extraS.IsFin ∧ extraV.IsFin ∧
    b.Aomega.IsFin ∧ b.As.IsFin ∧ b.Av.IsFin ∧ b.betaS.IsFin ∧ b.lambdaS.IsFin ∧ b.gammaS.IsFin ∧ b.betaV.IsFin ∧
    b.lambdaV.IsFin ∧ b.gammaV.IsFin ∧ b.avK.IsFin
  extras : extraS.val = 0 ∧ extraV.val = 0 ∧ b.gammaV.val = 0
  signs : 0 < b.betaS.val ∧ 0 < b.betaV.val ∧ 0 < b.lambdaS.val ∧ 0 < b.lambdaV.val ∧ 0 ≤ b.gammaS.val
  room : b.As.val + 2 * max 0 (b.Aomega.val - eOmega.val * tailLambdaOmega k Q box) + extraS.val + b.betaS.val + b.lambdaS.val
      + b.gammaS.val + b.avK.val / tailLambdaV Q box ≤ e.val * tailLambda k Q box
  velocity : max 0 (b.Av.val + extraV.val + b.betaV.val + b.lambdaV.val + b.gammaV.val) ≤ b.avK.val

section BandWeights
variable (r2 : Float64Val) (k : ℕ) (C : FieldConstants) (ell : Float64Val) (e eOmega aOmega aS aV add0 add1 add2 : FloatExpr)

def bandKappa : FloatExpr := held C.kappa * UP

def bandGain : FloatExpr := e * lit (((k : ℝ) - 2) ^ 2) / sq (held r2) / UP + lowerDifference aS add1

def bandVorticity : FloatExpr :=
  -lowerDifference (lowerDifference aOmega add0 + eOmega * lit (((k : ℝ) - 1) ^ 2) / sq (held r2) / UP) (held C.lam)

def bandVelocity : FloatExpr :=
  -lowerDifference (lowerDifference aV add2) (0.5 * bandKappa C * held C.gPrime / held ell)

def bandCost : FloatExpr :=
  0.5 * bandKappa C * held C.gPrime * held ell + 2 * topOf 0 (bandVorticity r2 k C eOmega aOmega add0)
    + bandKappa C * held C.g0 * held r2 / lit ((k : ℝ) - 1)
    + topOf 0 (bandVelocity C ell aV add2) * sq (held r2) / lit (((k : ℝ) - 1) ^ 2) * UP

def bandLambdaS : FloatExpr :=
  lowerDifference (bandGain r2 k e aS add1) (bandCost r2 k C ell eOmega aOmega aV add0 add2)
end BandWeights

structure LongPart where
  N : ℕ
  beta : Float64Val
  upL : Float64Val
  upH : Float64Val
  eS : Float64Val
  eG : Float64Val
  eW : Float64Val
  eO : Float64Val

structure CellBounds where
  eS : Float64Val
  eG : Float64Val
  eW : Float64Val
  eO : Float64Val
  pS : Float64Val
  pG : Float64Val
  pW : Float64Val
  pO : Float64Val
  eb : Float64Val
  eX : Float64Val
  pX : Float64Val
  xD : Float64Val
  hi : List LongPart

def CellBounds.NoPerp (x : CellBounds) : Prop :=
  x.pS = float64Zero ∧ x.pG = float64Zero ∧ x.pW = float64Zero ∧ x.pO = float64Zero ∧ x.pX = float64Zero

def Admissible (M : ArithModel) (v : Float64Val) : Prop :=
  v = float64Zero ∨ (flt (toFloat M (1 / 10 ^ 100)) v ∧ flt v (toFloat M (10 ^ 100)))

def CellBounds.Tested (M : ArithModel) (x : CellBounds) : Prop :=
  (∀ v ∈ [x.eS, x.eG, x.eW, x.eO, x.pS, x.pG, x.pW, x.pO, x.eb, x.eX, x.pX, x.xD], Admissible M v) ∧
  ∀ y ∈ x.hi, (∀ v ∈ [y.eS, y.eG, y.eW, y.eO, y.beta, y.upL, y.upH], Admissible M v) ∧
    ∀ v ∈ [y.beta, y.upL, y.upH], flt float64Zero v

structure FreeNumbers where
  upsilon : Float64Val
  upsilonPerp : Float64Val
  upsilonB : Float64Val
  gammaO : Float64Val
  gammaT : Float64Val
  gammaD : Float64Val
  beta1 : Float64Val
  beta2 : Float64Val
  beta3 : Float64Val
  ell : Float64Val
  L : Float64Val

structure FreeNumbers.Tested (f : FreeNumbers) (x : CellBounds) : Prop where
  positive : flt float64Zero f.beta1 ∧ flt float64Zero f.beta2 ∧ flt float64Zero f.beta3 ∧ flt float64Zero f.ell ∧ flt float64Zero f.L
  upsilon : flt float64Zero f.upsilon ↔ (truthy x.eW ∨ truthy x.eO)
  upsilonPerp : flt float64Zero f.upsilonPerp ↔ (truthy x.pW ∨ truthy x.pO)
  upsilonB : flt float64Zero f.upsilonB ↔ truthy x.eb
  gammaO : flt float64Zero f.gammaO ↔ truthy x.eX
  gammaT : flt float64Zero f.gammaT ↔ truthy x.pX
  gammaD : flt float64Zero f.gammaD ↔ truthy x.xD

noncomputable def tailPerp (x : CellBounds) (f : FreeNumbers) : FloatExpr × FloatExpr × FloatExpr :=
  (upward (held x.pS / held f.beta1 + 2 * held f.upsilonPerp * sq (held x.pW)),
   upward (kappa9 * held x.pG / held f.beta2),
   upward (kappa9 * held x.pG / held f.beta3 + 2 * held f.upsilonPerp * sq (held x.pO)))

def fieldLambda (cs : Bool) (x : CellBounds) (lam0 : Float64Val) : FloatExpr :=
  upward (upward (held lam0 + (held x.eS + held x.pS)) + pySum cs (x.hi.map fun y => held y.eS))

def fieldG0 (x : CellBounds) (g00 : Float64Val) : FloatExpr := upward (held g00 + (held x.eG + held x.pG))

def fieldGPrime (cs : Bool) (x : CellBounds) (g10 : Float64Val) : FloatExpr :=
  upward (upward (held g10 + 2 * (held x.eG + held x.pG)) + pySum cs (x.hi.map fun y => held y.eG))

structure LongTerms where
  h0 : FloatExpr
  h1 : FloatExpr
  h2 : FloatExpr
  h3 : FloatExpr
  h4 : FloatExpr

def longHigh (n : Option ℤ) (y : LongPart) : Prop := ∀ j : ℤ, n = some j → (y.N : ℤ) < |j|

noncomputable def longF (n : Option ℤ) (y : LongPart) : FloatExpr :=
  let f : FloatExpr := if longHigh n y then upward (1 + 1 / held y.beta) else held y.beta
  if n = none then .maxPy f (held y.beta) else f

noncomputable def longU (n : Option ℤ) (y : LongPart) : FloatExpr :=
  if longHigh n y then upward (held y.upL + held y.upH) else held y.upH

noncomputable def longHarmonicTerms (n : Option ℤ) (x : CellBounds) : LongTerms :=
  x.hi.foldl (fun out y =>
    ⟨upward (out.h0 + longF n y * held y.eS),
     upward (out.h1 + longF n y * kappa9 * held y.eG),
     upward (out.h2 + 2 * longU n y * sq (held y.eW)),
     upward (out.h3 + 2 * longU n y * sq (held y.eO)),
     upward (out.h4 + 1 / (if longHigh n y then held y.upH else held y.upL))⟩) ⟨0, 0, 0, 0, 0⟩

def LongTerms.ifAnyOf (H : LongTerms) (a b : FloatExpr) : FloatExpr := ifAny [H.h0, H.h1, H.h2, H.h3, H.h4] a b

noncomputable def eps1 (epsA : Float64Val) : FloatExpr := upward (held epsA / (2 * mathPi))

def modeNu (run : List ℤ) (n : ℤ) : ℕ := (run.map fun x => (2 * x - n).natAbs).foldr max 0

noncomputable def upsilonFreq (epsA cap share tau : Float64Val) (box : CellBox) (nu km : ℕ) : FloatExpr :=
  let first : FloatExpr := if nu = 0 then 0 else .ifNonzero (eps1 epsA) (.single (held cap * held tau)) 0
  let omega : FloatExpr := 2 * mathPi * lit (nu : ℝ) * eps1 epsA
  let bound : FloatExpr := held share * lit (((max (km - 1) 1 : ℕ) : ℝ) ^ 2)
    / ((sq (held box.r2) + sq (held box.z2)) * sq omega)
  .ifNonzero first (.single (.minPy first bound)) 0

structure ModeWeights where
  e : ℝ
  eOmega : ℝ
  aOmega : ℝ
  aS : ℝ
  aV : ℝ

structure ModeCharges where
  aOmega : FloatExpr
  aS : FloatExpr
  aV : FloatExpr
  tailOmega : FloatExpr
  tailS : FloatExpr
  tailV : FloatExpr
  extraS : FloatExpr
  extraV : FloatExpr
  xOm : FloatExpr
  xS : FloatExpr
  xV : FloatExpr
  ups : FloatExpr

noncomputable def modeCharges (cs : Bool) (epsA : Float64Val) (box : CellBox) (x : CellBounds) (f : FreeNumbers) (low : Prop)
    (n : ℤ) (nu : ℕ) (upsFreq : Float64Val) (w : ModeWeights) : ModeCharges :=
  let gammaO : Float64Val := if low then f.gammaO else float64Zero
  let gammaT : Float64Val := if low then f.gammaT else float64Zero
  let upsB : Float64Val := if low then f.upsilonB else float64Zero
  let r2 : FloatExpr := held (radialFactors box).2
  let L : FloatExpr := held f.L; let ell : FloatExpr := held f.ell; let g : FloatExpr := kappa9 * held x.eG
  let H := longHarmonicTerms (some n) x; let T := tailPerp x f
  let aOmega1 := below (shadeDown w.aOmega) (2 * held f.upsilon * sq (held x.eW))
  let aS1 := below (shadeDown w.aS) (held gammaO)
  let aV1 := below (shadeDown w.aV) (2 * held f.upsilon * sq (held x.eO)
    + held upsFreq * sq (2 * mathPi * lit (nu : ℝ) * eps1 epsA * UP))
  let aOmega2 := H.ifAnyOf (below aOmega1 H.h2) aOmega1
  let aV2 := H.ifAnyOf (below aV1 H.h3) aV1
  let xOm := upward (2 * held x.eS + held f.beta1 * held x.pS)
  let xS := upward (g * (L + ell) + kappa9 * held x.pG * held f.beta3)
  let xV := upward (2 * g / L + kappa9 * held x.pG * held f.beta2)
  let ups := upward (pySum cs
    (([f.upsilon, f.upsilonPerp, upsFreq, upsB].filter fun v => decide (truthy v)).map fun v => 1 / held v))
  { aOmega := aOmega2, aS := aS1, aV := aV2
    tailOmega := below aOmega2 (held x.eS + H.h0)
    tailS := below aS1 ((g + H.h1) * L)
    tailV := below aV2 ((g + H.h1) / ell)
    extraS := upward (r2 * (2 * T.1 + T.2.1) + held gammaT)
    extraV := upward (r2 * T.2.2)
    xOm := H.ifAnyOf (upward (xOm + 2 * H.h0)) xOm
    xS := H.ifAnyOf (upward (xS + H.h1 * (L + ell))) xS
    xV := H.ifAnyOf (upward (xV + 2 * H.h1 / L)) xV
    ups := H.ifAnyOf (upward (ups + H.h4)) ups }

noncomputable def bandCharges (x : CellBounds) (f : FreeNumbers) (low : Prop) (n : ℤ) : FloatExpr × FloatExpr × FloatExpr :=
  let gammaO : Float64Val := if low then f.gammaO else float64Zero
  let H := longHarmonicTerms (some n) x; let T := tailPerp x f
  (upward (held x.eS + 2 * held f.upsilon * sq (held x.eW) + T.1 + H.h0 + H.h2),
   upward ((kappa9 * held x.eG + H.h1) * held f.L + held gammaO + T.2.1),
   upward ((kappa9 * held x.eG + H.h1) / held f.ell + 2 * held f.upsilon * sq (held x.eO) + T.2.2 + H.h3))

noncomputable def deactivatedCharges (x : CellBounds) (f : FreeNumbers) (n : Option ℤ) : FloatExpr × FloatExpr × FloatExpr :=
  let H := longHarmonicTerms n x; let T := tailPerp x f
  ((0 + (held x.eS + 2 * held f.upsilon * sq (held x.eW) + T.1 + H.h0 + H.h2) * UP) * UP,
   (0 + ((kappa9 * held x.eG + H.h1) * held f.L + T.2.1) * UP) * UP,
   (0 + ((kappa9 * held x.eG + H.h1) / held f.ell + 2 * held f.upsilon * sq (held x.eO) + T.2.2 + H.h3) * UP) * UP)

def nLow (x : CellBounds) : ℕ := (x.hi.map LongPart.N).foldr min (10 ^ 6)

structure ClassNumbers where
  S : Float64Val
  G : Float64Val
  W : Float64Val
  O : Float64Val
  kappa : Float64Val

noncomputable def chargesRow (cs : Bool) (x : CellBounds) (f : FreeNumbers) (beta ups halfWidth : Float64Val) (classes : List ClassNumbers) :
    FloatExpr × FloatExpr × FloatExpr :=
  let first := pySum cs (classes.map fun y => held y.S / held beta + 2 * held ups * sq (held y.W))
  let second := pySum cs (classes.map fun y => 0.5 * held y.kappa * held y.G * held halfWidth / held beta)
  let third := pySum cs (classes.map fun y =>
    0.5 * held y.kappa * held y.G / held halfWidth / held beta + 2 * held ups * sq (held y.O))
  let D := deactivatedCharges x f none
  ((first * sq UP + D.1) * UP, (second * sq UP + D.2.1) * UP, (third * sq UP + D.2.2) * UP)

noncomputable def globalB (cells : List (CellBounds × FreeNumbers × CellBox)) : ℝ :=
  (cells.map fun c => c.2.1.upsilonB.val * c.1.eb.val).sum

noncomputable def globalZ (cells : List (CellBounds × FreeNumbers × CellBox)) : ℝ :=
  (cells.map fun c =>
    (if c.1.eX.val = 0 then 0 else c.1.eX.val / c.2.1.gammaO.val)
    + (if c.1.pX.val = 0 then 0 else 2 * (if c.2.2.r1.val = 0 then 1 else c.2.2.r2.val) * c.1.pX.val / c.2.1.gammaT.val)
    + (if c.1.xD.val = 0 then 0 else c.1.xD.val / c.2.1.gammaD.val)).sum

noncomputable def globalKappaCoefficient (c mu B Z : ℝ) : ℝ := c * mu ^ 2 / (4 * piBelow) + B + Z / 4

noncomputable def globalZetaCoefficient (t Z : ℝ) : ℝ := (1 / (4 * piBelow * t) + Z) - Z

def SplitBelow (M : ArithModel) (x : ℝ) (hi lo : Float64Val) : Prop :=
  hi = toFloat M x ∧ hi.IsFin ∧ lo.IsFin ∧
  ((toFloat M (x - hi.val)).val ≤ x - hi.val → lo = toFloat M (x - hi.val)) ∧
  (x - hi.val < (toFloat M (x - hi.val)).val → IsNextAfterUp (toFloat M (x - hi.val)).neg lo.neg) ∧
  hi.val + lo.val ≤ x

structure OffAdded where
  xOm : FloatExpr
  xS : FloatExpr
  xV : FloatExpr
  ups : FloatExpr
def offAdded (cs : Bool) (beta upsR ell : Float64Val) (off : List ClassNumbers) (xOm xS xV ups : FloatExpr) : OffAdded :=
  if off = [] then ⟨xOm, xS, xV, ups⟩ else
  ⟨(xOm + pySum cs (off.map fun y => held beta * held y.S)) * UP,
   (xS + pySum cs (off.map fun y => held beta * 0.5 * held y.kappa * held y.G * held ell)) * UP,
   (xV + pySum cs (off.map fun y => held beta * 0.5 * held y.kappa * held y.G / held ell)) * UP,
   (ups + lit (off.length : ℝ) / held upsR) * UP⟩

structure ShiftNumbers where
  sS : Float64Val
  sG : Float64Val
  eta : Float64Val

noncomputable def ygSums (cs : Bool) (on : List ShiftNumbers) : FloatExpr × FloatExpr × FloatExpr :=
  (pySum cs (on.map fun d => held d.sS) * UP,
   pySum cs (on.map fun d => kappa9 * held d.sG * held d.eta) * UP,
   pySum cs (on.map fun d => kappa9 * held d.sG / held d.eta) * UP)

noncomputable def ygTotal (near far : FloatExpr) : FloatExpr := (near + far) * (1 + lit ((2 : ℝ) ^ (-50 : ℤ)))

def BoundsSums (y : ℝ × ℝ × ℝ) (on : List ShiftNumbers) : Prop :=
  (on.map fun d => d.sS.val).sum ≤ y.1 ∧
  0 ≤ y.2.1 ∧ 9 * (on.map fun d => d.sG.val * d.eta.val).sum ^ 2 ≤ 8 * y.2.1 ^ 2 ∧
  0 ≤ y.2.2 ∧ 9 * (on.map fun d => d.sG.val / d.eta.val).sum ^ 2 ≤ 8 * y.2.2 ^ 2

def SplitBoundsSums (total near : Float64Val × Float64Val × Float64Val) (nearOn farOn : List ShiftNumbers) : Prop :=
  (total.1.IsFin ∧ total.2.1.IsFin ∧ total.2.2.IsFin ∧ near.1.IsFin ∧ near.2.1.IsFin ∧ near.2.2.IsFin) ∧
  (0 ≤ near.1.val ∧ 0 ≤ near.2.1.val ∧ 0 ≤ near.2.2.val) ∧
  BoundsSums (near.1.val, near.2.1.val, near.2.2.val) nearOn ∧
  BoundsSums (total.1.val - near.1.val, total.2.1.val - near.2.1.val, total.2.2.val - near.2.2.val) farOn

private lemma rn_exact (M : ArithModel) {x : ℝ} (hx : IsFloat64 x) : M.rn x = x := by
  have h := M.rn_nearest x x hx.1; simp only [sub_self, abs_zero] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)
private lemma toFloat_exact (M : ArithModel) {x : ℝ} (hx : IsFloat64 x) : toFloat M x = .finite x hx := by
  have h := rn_exact M hx; unfold toFloat roundRNVal; rw [dif_pos (h.symm ▸ hx.2)]; congr 1
private lemma flt_toFloat_gt_one (M : ArithModel) {x : ℝ} (hlo : 2 ≤ x) (hhi : x ≤ ((2 : ℝ) ^ (10 : ℕ)) ^ (100 : ℕ)) :
    flt float64One (toFloat M x) := by
  set B : ℝ := ((2 : ℝ) ^ (10 : ℕ)) ^ (100 : ℕ)
  have h2 : IsFloat64Unbounded (2 : ℝ) := by simpa using (RoundingBallsAux.isFloat64_zpow 1 (by norm_num) (by norm_num)).1
  have hB : IsFloat64 B := by
    have : B = (2 : ℝ) ^ (1000 : ℤ) := by dsimp only [B]; rw [← pow_mul]; norm_num
    rw [this]; exact RoundingBallsAux.isFloat64_zpow 1000 (by norm_num) (by norm_num)
  have hgt : 1 < M.rn x := by
    by_contra h; push Not at h; have h1 := M.rn_nearest x 2 h2
    rw [abs_of_neg (by linarith), abs_of_nonpos (by linarith)] at h1; linarith
  have hle : M.rn x ≤ B := by
    by_contra h; push Not at h; have h1 := M.rn_nearest x B hB.1
    rw [abs_of_pos (sub_pos.mpr (lt_of_le_of_lt hhi h)), abs_of_nonneg (sub_nonneg.mpr hhi)] at h1; linarith
  have hnn : 0 ≤ B := by positivity
  have hmax : |M.rn x| ≤ omegaMax := by
    rw [abs_of_pos (by linarith)]; exact hle.trans (by simpa [abs_of_nonneg hnn] using hB.2)
  change flt float64One (if h : |M.rn x| ≤ omegaMax then .finite (M.rn x) ⟨M.rn_mem x, h⟩ else _)
  rw [dif_pos hmax]; exact hgt
private lemma toFloat_Ico_zero_one (M : ArithModel) {x : ℝ} (h0 : 0 ≤ x) (hhi : x ≤ 1 / 2) :
    ∃ c hc, toFloat M x = .finite c hc ∧ 0 ≤ c ∧ c < 1 := by
  have hh : IsFloat64 ((1 : ℝ) / 2) := by
    simpa [one_div] using RoundingBallsAux.isFloat64_zpow (-1) (by norm_num) (by norm_num)
  have hlt : M.rn x < 1 := by
    by_contra h; push Not at h; have h1 := M.rn_nearest x (1 / 2) hh.1
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at h1; linarith
  have hnn : 0 ≤ M.rn x := by
    by_contra h; push Not at h; have h1 := M.rn_nearest x 0 RoundingBallsAux.isFloat64_zero.1
    rw [abs_of_neg (by linarith), abs_of_nonpos (by linarith)] at h1; linarith
  have hmax : |M.rn x| ≤ omegaMax := by
    rw [abs_of_nonneg hnn]; exact hlt.le.trans (by simpa [abs_of_nonneg zero_le_one] using RoundingBallsAux.isFloat64_one.2)
  exact ⟨M.rn x, ⟨M.rn_mem x, hmax⟩, by unfold toFloat roundRNVal; exact dif_pos hmax, hnn, hlt⟩
private lemma pow10_le_B {m : ℕ} (hm : m ≤ 300) : (10 : ℝ) ^ m ≤ ((2 : ℝ) ^ (10 : ℕ)) ^ (100 : ℕ) :=
  calc (10 : ℝ) ^ m ≤ (10 : ℝ) ^ (300 : ℕ) := pow_le_pow_right₀ (by norm_num) hm
    _ = ((10 : ℝ) ^ (3 : ℕ)) ^ (100 : ℕ) := by rw [← pow_mul]
    _ ≤ ((2 : ℝ) ^ (10 : ℕ)) ^ (100 : ℕ) := pow_le_pow_left₀ (by norm_num) (by norm_num) 100
private lemma two_le_pow10 {m : ℕ} (hm : 1 ≤ m) : (2 : ℝ) ≤ (10 : ℝ) ^ m :=
  calc (2 : ℝ) ≤ (10 : ℝ) ^ (1 : ℕ) := by norm_num
    _ ≤ (10 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm

example : HasCount 1 1 1 := ⟨1, by norm_num [u], by norm_num [u], by ring⟩
example : RootConstantTest float64Two (7 / 2) := ⟨trivial, by norm_num [Float64Val.val, float64Two]⟩
example : M2Exact ⟨float64One, float64Two, float64Zero, float64One⟩ 2 1 float64One float64Zero float64Zero float64Zero
    ⟨float64Zero, float64Zero, float64Zero, float64One, float64One, float64Zero, float64One, float64One, float64Zero, float64Two⟩ := by
  constructor <;>
    simp only [Float64Val.IsFin, Float64Val.val, float64One, float64Two, float64Zero, tailLambda, tailLambdaOmega, tailLambdaV,
      tailMu, eigenvalueRadial, eigenvalueVertical] <;> norm_num
example : FreeNumbers.Tested
    ⟨float64One, float64One, float64One, float64One, float64One, float64One, float64One, float64One, float64One, float64One, float64One⟩
    ⟨float64One, float64One, float64One, float64One, float64One, float64One, float64One, float64One, float64One, float64One, float64One,
      float64One, []⟩ := by constructor <;> simp [flt, truthy, float64One, float64Zero]
example (M : ArithModel) : CellBounds.Tested M
    ⟨float64One, float64Zero, float64Zero, float64Zero, float64Zero, float64Zero, float64Zero, float64Zero,
     float64Zero, float64Zero, float64Zero, float64Zero,
     [⟨0, float64One, float64One, float64One, float64One, float64Zero, float64Zero, float64Zero⟩]⟩ := by
  have ⟨c, hc, hce, _, hclt⟩ := toFloat_Ico_zero_one M (by positivity : (0 : ℝ) ≤ 1 / 10 ^ 100)
    (one_div_le_one_div_of_le (by norm_num) (two_le_pow10 (by norm_num)))
  have hadm1 : Admissible M float64One := Or.inr
    ⟨by rw [hce]; exact hclt, flt_toFloat_gt_one M (two_le_pow10 (by norm_num)) (pow10_le_B (by norm_num))⟩
  have hadm0 : Admissible M float64Zero := Or.inl rfl
  refine ⟨by simp [hadm0, hadm1], fun y hy => ?_⟩
  simp at hy; subst hy
  exact ⟨by simp [hadm0, hadm1], by simp [flt, float64Zero, float64One]⟩
example (M : ArithModel) (L : ArithLibsV5) : (UP).InRange M L := by
  have h1 := RoundingBallsAux.isFloat64_one
  have ⟨c, _, hce, hcnn, hclt⟩ := toFloat_Ico_zero_one M (by positivity : (0 : ℝ) ≤ 1 / 10 ^ 12)
    (one_div_le_one_div_of_le (by norm_num) (two_le_pow10 (by norm_num)))
  have hlit : (1e-12 : FloatExpr) = .lit (1 / 10 ^ 12) := by
    change FloatExpr.lit _ = FloatExpr.lit _; congr 1; norm_num
  have hone : (1 : FloatExpr) = .lit 1 := by change FloatExpr.lit _ = FloatExpr.lit _; congr 1; norm_num
  rw [UP, show (1 : FloatExpr) + 1e-12 = .add (.lit 1) (.lit (1 / 10 ^ 12)) by rw [← hone, ← hlit]; rfl]
  refine ⟨by change (toFloat M 1).IsFin; rw [toFloat_exact M h1]; trivial,
    by change (toFloat M (1 / 10 ^ 12)).IsFin; rw [hce]; trivial, ?_⟩
  have h2v : IsFloat64 (2 : ℝ) := by simpa using RoundingBallsAux.isFloat64_zpow 1 (by norm_num) (by norm_num)
  have hle : M.rn (1 + c) ≤ 2 := by
    have h2 := M.rn_nearest (1 + c) 2 h2v.1
    by_contra h; push Not at h; rw [abs_of_pos (by linarith), abs_of_nonneg (by linarith)] at h2; linarith
  have hge : 0 ≤ M.rn (1 + c) := by
    have h0 := M.rn_nearest (1 + c) 0 RoundingBallsAux.isFloat64_zero.1
    by_contra h; push Not at h; rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at h0; linarith
  have hbd : |M.rn (1 + c)| ≤ omegaMax :=
    (abs_of_nonneg hge).symm ▸ hle.trans (by simpa [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] using h2v.2)
  simp only [FloatExpr.eval, toFloat_exact M h1, hce, M.add_rn_eq, ieeeAdd, roundRNVal, dif_pos hbd, Float64Val.IsFin]
example (M : ArithModel) : SplitBelow M (1 + (2 : ℝ) ^ (-60 : ℤ)) float64One
    (.finite ((2 : ℝ) ^ (-60 : ℤ)) (RoundingBallsAux.isFloat64_zpow (-60) (by norm_num) (by norm_num))) := by
  have h1 := RoundingBallsAux.isFloat64_one
  have h60 := RoundingBallsAux.isFloat64_zpow (-60) (by norm_num) (by norm_num)
  have hhi : toFloat M (1 + (2 : ℝ) ^ (-60 : ℤ)) = float64One := by
    have hnear : M.rn (1 + (2 : ℝ) ^ (-60 : ℤ)) = 1 := by
      by_contra hne
      have hle := M.rn_nearest (1 + (2 : ℝ) ^ (-60 : ℤ)) 1 h1.1
      rcases M.rn_mem (1 + (2 : ℝ) ^ (-60 : ℤ)) with ⟨m, e, hm, he, hval⟩
      have hlt : |M.rn (1 + (2 : ℝ) ^ (-60 : ℤ)) - 1| ≤ (2 : ℝ) ^ (-59 : ℤ) := by
        have htri := (abs_sub_le _ (1 + (2 : ℝ) ^ (-60 : ℤ)) 1).trans (add_le_add hle le_rfl)
        have hpos60 : (0 : ℝ) < (2 : ℝ) ^ (-60 : ℤ) := zpow_pos (by norm_num) (-60)
        rw [show |1 - (1 + (2 : ℝ) ^ (-60 : ℤ))| = (2 : ℝ) ^ (-60 : ℤ) by rw [show 1 - (1 + (2 : ℝ) ^ (-60 : ℤ)) = -(2 : ℝ) ^ (-60 : ℤ) by ring, abs_neg, abs_of_pos hpos60],
          show |1 + (2 : ℝ) ^ (-60 : ℤ) - 1| = (2 : ℝ) ^ (-60 : ℤ) by rw [add_sub_cancel_left, abs_of_pos hpos60]] at htri
        have hsum : (2 : ℝ) ^ (-60 : ℤ) + (2 : ℝ) ^ (-60 : ℤ) = (2 : ℝ) ^ (-59 : ℤ) := by
          rw [← two_mul, show (2 : ℝ) * (2 : ℝ) ^ (-60 : ℤ) = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (-60 : ℤ) by simp,
            ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
        linarith
      have hne' : (m : ℝ) * (2 : ℝ) ^ e - 1 ≠ 0 := by rwa [← hval, sub_ne_zero]
      have hgap : (2 : ℝ) ^ (-53 : ℤ) ≤ |(m : ℝ) * (2 : ℝ) ^ e - 1| := by
        by_cases he53 : e ≤ -53
        · have hm' : |(m : ℝ)| ≤ (2 : ℝ) ^ (53 : ℤ) - 1 := by
            have hcast : ((|m| : ℤ) : ℝ) ≤ (((2 : ℤ) ^ 53 - 1 : ℤ) : ℝ) := by exact_mod_cast hm
            rw [Int.cast_abs] at hcast; exact hcast.trans (by norm_num)
          have hpos : (0 : ℝ) < (2 : ℝ) ^ e := zpow_pos (by norm_num) e
          have hbd : |(m : ℝ) * (2 : ℝ) ^ e| ≤ 1 - (2 : ℝ) ^ (-53 : ℤ) := by
            rw [abs_mul, abs_of_pos hpos]
            calc |(m : ℝ)| * (2 : ℝ) ^ e ≤ ((2 : ℝ) ^ (53 : ℤ) - 1) * (2 : ℝ) ^ (-53 : ℤ) :=
                  mul_le_mul hm' (zpow_le_zpow_right₀ (by norm_num) he53) hpos.le (by norm_num)
              _ = 1 - (2 : ℝ) ^ (-53 : ℤ) := by rw [sub_mul, ← zpow_add₀ (by norm_num)]; norm_num
          have htri := abs_sub_abs_le_abs_sub (1 : ℝ) ((m : ℝ) * (2 : ℝ) ^ e)
          rw [abs_sub_comm, abs_one] at htri; linarith
        · push Not at he53
          have ⟨k, hk⟩ : ∃ k : ℤ, (m : ℝ) * (2 : ℝ) ^ e - 1 = (k : ℝ) * (2 : ℝ) ^ (-52 : ℤ) := by
            refine ⟨m * 2 ^ (e + 52).toNat - 2 ^ 52, ?_⟩
            push_cast; rw [sub_mul, mul_assoc, ← zpow_natCast (2 : ℝ) (e + 52).toNat,
              show ((e + 52).toNat : ℤ) = e + 52 by omega, ← zpow_add₀ (by norm_num), show e + 52 + -52 = e by omega]
            norm_num
          have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs (show k ≠ 0 by intro h; exact hne' (by simp [hk, h]))
          rw [hk, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) (-52))]
          exact (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-53 : ℤ) ≤ -52)).trans
            (by simpa using mul_le_mul_of_nonneg_right hk1 (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-52)))
      linarith [hval ▸ hgap, show (2 : ℝ) ^ (-59 : ℤ) < (2 : ℝ) ^ (-53 : ℤ) from zpow_lt_zpow_right₀ (by norm_num) (by norm_num)]
    unfold toFloat roundRNVal; rw [dif_pos (by rw [hnear]; simpa [abs_of_nonneg zero_le_one] using h1.2)]
    simp only [float64One, hnear]
  have hsub : 1 + (2 : ℝ) ^ (-60 : ℤ) - float64One.val = (2 : ℝ) ^ (-60 : ℤ) := by simp [float64One, Float64Val.val]
  refine ⟨hhi.symm, trivial, trivial, fun _ => by rw [hsub, toFloat_exact M h60],
    fun h => by rw [hsub, toFloat_exact M h60] at h; exact absurd h (lt_irrefl _),
    by simp [float64One, Float64Val.val]⟩
example : SplitBoundsSums (float64Two, float64Two, float64Two) (float64One, float64One, float64One)
    [⟨float64One, .finite (1 / 2) (by simpa [one_div] using RoundingBallsAux.isFloat64_zpow (-1) (by norm_num) (by norm_num)), float64One⟩]
    [⟨float64One, .finite (1 / 2) (by simpa [one_div] using RoundingBallsAux.isFloat64_zpow (-1) (by norm_num) (by norm_num)), float64One⟩] := by
  refine ⟨⟨trivial, trivial, trivial, trivial, trivial, trivial⟩,
    ⟨by norm_num [float64One, Float64Val.val], by norm_num [float64One, Float64Val.val], by norm_num [float64One, Float64Val.val]⟩,
    ?_, ?_⟩ <;> simp [BoundsSums, float64One, float64Two, Float64Val.val] <;> norm_num

end Rnd3a
end NSOrbit
