import NSOrbit.Statements.OutsideFactsV5
import NSOrbit.Statements.RoundingProducts

open scoped BigOperators Classical

namespace NSOrbit

namespace Rnd4a

noncomputable def heldReal (x : ℝ) : Float64Val :=
  if h : IsFloat64 x then .finite x h else .nan

def leF : Float64Val → Float64Val → Prop
  | .nan, _ => False
  | _, .nan => False
  | .negInf, _ => True
  | _, .posInf => True
  | .finite x _, .finite y _ => x ≤ y
  | _, _ => False

def ltF (a b : Float64Val) : Prop := leF a b ∧ ¬ leF b a

noncomputable def pyMax (a b : Float64Val) : Float64Val := if ltF a b then b else a

noncomputable def pyMin (a b : Float64Val) : Float64Val := if ltF b a then b else a

noncomputable def fminNaN (a b : Float64Val) : Float64Val := (fmaxNaN a.neg b.neg).neg

noncomputable def listMax (xs : List Float64Val) : Float64Val := xs.foldl fmaxNaN .negInf

def NormalOrZero (x : ℝ) : Prop := x = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |x|

def DotNoUF (M : ArithModel) : DotTree → Prop
  | .prod a b => NormalOrZero (a.val * b.val)
  | .add t₁ t₂ => DotNoUF M t₁ ∧ DotNoUF M t₂
  | .fma a b t => NormalOrZero (a.val * b.val + (t.evalRN M).val) ∧ DotNoUF M t

inductive FExpr where

  | leaf (x : Float64Val)

  | lit (x : ℝ)
  | add (a b : FExpr)
  | sub (a b : FExpr)
  | mul (a b : FExpr)

  | div (a b : FExpr)

  | divTwo (a b : FExpr)
  | sqrt (a : FExpr)
  | fma (a b c : FExpr)
  | neg (a : FExpr)
  | abs (a : FExpr)

  | max (a b : FExpr)

  | min (a b : FExpr)

  | fn {n : ℕ} (ex hl : (Fin n → ℝ) → ℝ) (args : Fin n → FExpr)

  | red {n : ℕ} (hl : (Fin n → Float64Val) → Float64Val) (args : Fin n → FExpr)

  | dot {n : ℕ} (hl : (Fin n → Float64Val) → (Fin n → Float64Val) → Float64Val) (a b : Fin n → FExpr)

  | norm2 {n : ℕ} (hl : (Fin n → Float64Val) → Float64Val) (args : Fin n → FExpr)

namespace FExpr

instance : Add FExpr := ⟨.add⟩
instance : Sub FExpr := ⟨.sub⟩
instance : Mul FExpr := ⟨.mul⟩
instance : Div FExpr := ⟨.div⟩
instance : Neg FExpr := ⟨.neg⟩

instance (n : ℕ) : OfNat FExpr n := ⟨.lit (n : ℝ)⟩
instance : Coe Float64Val FExpr := ⟨.leaf⟩
instance : Inhabited FExpr := ⟨.lit 0⟩

noncomputable def eval (M : ArithModel) : FExpr → Float64Val
  | .leaf x => x
  | .lit x => roundRNVal M.rn M.rn_mem x
  | .add a b => M.add_rn (a.eval M) (b.eval M)
  | .sub a b => M.sub_rn (a.eval M) (b.eval M)
  | .mul a b => M.mul_rn (a.eval M) (b.eval M)
  | .div a b => M.div_rn (a.eval M) (b.eval M)
  | .divTwo a b => M.mul_rn (a.eval M) (M.div_rn OutsideFactsV2.oneFloat64 (b.eval M))
  | .sqrt a => M.sqrt_rn (a.eval M)
  | .fma a b c => M.fma_rn (a.eval M) (b.eval M) (c.eval M)
  | .neg a => (a.eval M).neg
  | .abs a => (a.eval M).abs
  | .max a b => fmaxNaN (a.eval M) (b.eval M)
  | .min a b => fminNaN (a.eval M) (b.eval M)
  | .fn _ hl args =>
      if ∀ i, ((args i).eval M).IsFin then heldReal (hl fun i => ((args i).eval M).val) else .nan
  | .red hl args => hl fun i => (args i).eval M
  | .dot hl a b => hl (fun i => (a i).eval M) (fun i => (b i).eval M)
  | .norm2 hl args => hl fun i => (args i).eval M

noncomputable def exact : FExpr → ℝ
  | .leaf x => x.val
  | .lit x => x
  | .add a b => a.exact + b.exact
  | .sub a b => a.exact - b.exact
  | .mul a b => a.exact * b.exact
  | .div a b => a.exact / b.exact
  | .divTwo a b => a.exact / b.exact
  | .sqrt a => Real.sqrt a.exact
  | .fma a b c => a.exact * b.exact + c.exact
  | .neg a => -a.exact
  | .abs a => |a.exact|
  | .max a b => Max.max a.exact b.exact
  | .min a b => Min.min a.exact b.exact
  | .fn ex _ args => ex fun i => (args i).exact
  | .red _ args => ∑ i, (args i).exact
  | .dot _ a b => ∑ i, (a i).exact * (b i).exact
  | .norm2 _ args => Real.sqrt (∑ i, (args i).exact ^ 2)

def AllFin (M : ArithModel) : FExpr → Prop
  | .leaf x => x.IsFin
  | .lit x => ((FExpr.lit x).eval M).IsFin
  | .add a b => a.AllFin M ∧ b.AllFin M ∧ ((FExpr.add a b).eval M).IsFin
  | .sub a b => a.AllFin M ∧ b.AllFin M ∧ ((FExpr.sub a b).eval M).IsFin
  | .mul a b => a.AllFin M ∧ b.AllFin M ∧ ((FExpr.mul a b).eval M).IsFin
  | .div a b => a.AllFin M ∧ b.AllFin M ∧ ((FExpr.div a b).eval M).IsFin
  | .divTwo a b => a.AllFin M ∧ b.AllFin M ∧ ((FExpr.divTwo a b).eval M).IsFin ∧
      (M.div_rn OutsideFactsV2.oneFloat64 (b.eval M)).IsFin
  | .sqrt a => a.AllFin M ∧ ((FExpr.sqrt a).eval M).IsFin
  | .fma a b c => a.AllFin M ∧ b.AllFin M ∧ c.AllFin M ∧ ((FExpr.fma a b c).eval M).IsFin
  | .neg a => a.AllFin M
  | .abs a => a.AllFin M
  | .max a b => a.AllFin M ∧ b.AllFin M
  | .min a b => a.AllFin M ∧ b.AllFin M
  | .fn ex hl args => (∀ i, (args i).AllFin M) ∧ ((FExpr.fn ex hl args).eval M).IsFin
  | .red hl args => (∀ i, (args i).AllFin M) ∧ ((FExpr.red hl args).eval M).IsFin
  | .dot hl a b => (∀ i, (a i).AllFin M) ∧ (∀ i, (b i).AllFin M) ∧ ((FExpr.dot hl a b).eval M).IsFin
  | .norm2 hl args => (∀ i, (args i).AllFin M) ∧ ((FExpr.norm2 hl args).eval M).IsFin

def NoUF (M : ArithModel) : FExpr → Prop
  | .leaf _ => True
  | .lit x => NormalOrZero x
  | .add a b => a.NoUF M ∧ b.NoUF M
  | .sub a b => a.NoUF M ∧ b.NoUF M
  | .mul a b => a.NoUF M ∧ b.NoUF M ∧ NormalOrZero ((a.eval M).val * (b.eval M).val)
  | .div a b => a.NoUF M ∧ b.NoUF M ∧ NormalOrZero ((a.eval M).val / (b.eval M).val)
  | .divTwo a b => a.NoUF M ∧ b.NoUF M ∧ NormalOrZero (1 / (b.eval M).val) ∧
      NormalOrZero ((a.eval M).val * (M.div_rn OutsideFactsV2.oneFloat64 (b.eval M)).val)
  | .sqrt a => a.NoUF M ∧ NormalOrZero (Real.sqrt (a.eval M).val)
  | .fma a b c => a.NoUF M ∧ b.NoUF M ∧ c.NoUF M ∧
      NormalOrZero ((a.eval M).val * (b.eval M).val + (c.eval M).val)
  | .neg a => a.NoUF M
  | .abs a => a.NoUF M
  | .max a b => a.NoUF M ∧ b.NoUF M
  | .min a b => a.NoUF M ∧ b.NoUF M
  | .fn _ _ args => ∀ i, (args i).NoUF M
  | .red _ args => ∀ i, (args i).NoUF M
  | @FExpr.dot n hl a b => (∀ i, (a i).NoUF M) ∧ (∀ i, (b i).NoUF M) ∧
      (n = 0 ∨ ∃ t : DotTree,
        (OutsideFactsV2.leafPairs t).Perm (List.ofFn fun i => ((a i).eval M, (b i).eval M)) ∧
        hl (fun i => (a i).eval M) (fun i => (b i).eval M) = t.evalRN M ∧ DotNoUF M t)
  | @FExpr.norm2 n hl args => (∀ i, (args i).NoUF M) ∧
      (n = 0 ∨ ∃ t : DotTree,
        (OutsideFactsV2.leafPairs t).Perm (List.ofFn fun i => ((args i).eval M, (args i).eval M)) ∧
        hl (fun i => (args i).eval M) = M.sqrt_rn (t.evalRN M) ∧ DotNoUF M t)

def Good (M : ArithModel) (e : FExpr) : Prop := e.AllFin M ∧ e.NoUF M

noncomputable def rank : FExpr → ℝ
  | .leaf _ => 0
  | .add a b => 1 + Max.max a.rank b.rank
  | .mul a b => 1 + a.rank + b.rank
  | .div a _ => 1 + a.rank
  | .divTwo a _ => 2 + a.rank
  | .sqrt a => 1 + a.rank / 2
  | .fma a b c => 1 + Max.max (a.rank + b.rank) c.rank
  | @FExpr.red n _ args => ((n - 1 : ℕ) : ℝ) + ⨆ i, (args i).rank
  | @FExpr.dot n _ a b => (n : ℝ) + ⨆ i, ((a i).rank + (b i).rank)
  | _ => 0

def IsPosLeaf (e : FExpr) : Prop := ∃ (x : ℝ) (hx : IsFloat64 x), e = .leaf (.finite x hx) ∧ 0 < x

def InRankClass (M : ArithModel) : FExpr → Prop
  | .leaf x => x.IsFin ∧ 0 ≤ x.val
  | .add a b => a.InRankClass M ∧ b.InRankClass M
  | .mul a b => a.InRankClass M ∧ b.InRankClass M
  | .div a c => a.InRankClass M ∧ c.IsPosLeaf
  | .divTwo a c => a.InRankClass M ∧ c.IsPosLeaf
  | .sqrt a => a.InRankClass M
  | .fma a b c => a.InRankClass M ∧ b.InRankClass M ∧ c.InRankClass M
  | @FExpr.red n hl args => 0 < n ∧ (∀ i, (args i).InRankClass M) ∧
      ∀ xs, OutsideFactsV3.IsSumTreeResult M xs (hl xs)
  | @FExpr.dot n hl a b => 0 < n ∧ (∀ i, (a i).InRankClass M) ∧ (∀ i, (b i).InRankClass M) ∧
      ∀ xs ys, OutsideFactsV3.IsMatmulRealResult M xs ys (hl xs ys)
  | _ => False

noncomputable def cst (x : ℝ) : FExpr := .leaf (heldReal x)

noncomputable def fn1 (ex hl : ℝ → ℝ) (a : FExpr) : FExpr :=
  .fn (n := 1) (fun v => ex (v 0)) (fun v => hl (v 0)) (fun _ => a)

noncomputable def fn2 (ex hl : ℝ → ℝ → ℝ) (a b : FExpr) : FExpr :=
  .fn (n := 2) (fun v => ex (v 0) (v 1)) (fun v => hl (v 0) (v 1)) (fun i => if i = 0 then a else b)

def square (a : FExpr) : FExpr := a * a

noncomputable def foldSum (xs : List FExpr) : FExpr := xs.foldl (· + ·) (0 : FExpr)

end FExpr

open FExpr

variable (M : ArithModel) (Lb : ArithLibsV5)

noncomputable def sumLib (site : ℕ) {n : ℕ} (xs : Fin n → Float64Val) : Float64Val :=
  if h : 0 < n then Lb.reduceSumCard site h xs else float64Zero

noncomputable def sumLibHost (site : ℕ) {n : ℕ} (xs : Fin n → Float64Val) : Float64Val :=
  if h : 0 < n then Lb.reduceSumHost site h xs else float64Zero

noncomputable def dotLib (site : ℕ) {n : ℕ} (a b : Fin n → Float64Val) : Float64Val :=
  if h : 0 < n then Lb.matmulRealEntry site h a b else float64Zero

noncomputable def sumOf (site : ℕ) {ι : Type} [Fintype ι] (f : ι → FExpr) : FExpr :=
  .red (sumLib Lb site) fun i : Fin (Fintype.card ι) => f ((Fintype.equivFin ι).symm i)

noncomputable def sumOfHost (site : ℕ) {ι : Type} [Fintype ι] (f : ι → FExpr) : FExpr :=
  .red (sumLibHost Lb site) fun i : Fin (Fintype.card ι) => f ((Fintype.equivFin ι).symm i)

noncomputable def dotOf (site : ℕ) {ι : Type} [Fintype ι] (f g : ι → FExpr) : FExpr :=
  .dot (dotLib Lb site) (fun i : Fin (Fintype.card ι) => f ((Fintype.equivFin ι).symm i))
    (fun i => g ((Fintype.equivFin ι).symm i))

noncomputable def normOf (site : ℕ) {ι : Type} [Fintype ι] (f : ι → FExpr) : FExpr :=
  .norm2 (fun xs => Lb.vectorNorm site xs) fun i : Fin (Fintype.card ι) => f ((Fintype.equivFin ι).symm i)

structure CNum where
  re : FExpr
  im : FExpr

noncomputable def cabs (site : ℕ) (z : CNum) : FExpr :=
  fn2 (fun x y => Real.sqrt (x ^ 2 + y ^ 2)) (Lb.hypot site) z.re z.im

def HoldsReal (b : RealBall) (x : ℝ) : Prop :=
  b.hi.IsFin ∧ b.lo.IsFin ∧ b.rad.IsFin ∧ 0 ≤ b.rad.val ∧ |x - b.hi.val - b.lo.val| ≤ b.rad.val

def HoldsComplex (b : ComplexBall) (x : ℂ) : Prop :=
  b.hi.IsFin ∧ b.lo.IsFin ∧ b.ihi.IsFin ∧ b.ilo.IsFin ∧ b.rad.IsFin ∧ 0 ≤ b.rad.val ∧
    ‖x - (⟨b.hi.val, b.ihi.val⟩ : ℂ) - (⟨b.lo.val, b.ilo.val⟩ : ℂ)‖ ≤ b.rad.val

def ArbHas (v : ℝ × ℝ) (x : ℝ) : Prop := 0 ≤ v.2 ∧ |x - v.1| ≤ v.2

noncomputable def arbF (y : ℝ) : Float64Val := heldReal (Lb.arbFloat y)

noncomputable def ROUND_UP : FExpr := cst (1 + (2 : ℝ) ^ (-50 : ℤ))

noncomputable def pow2m53 : FExpr := cst ((2 : ℝ) ^ (-53 : ℤ))
noncomputable def pow2m52 : FExpr := cst ((2 : ℝ) ^ (-52 : ℤ))

noncomputable def factorUp (f : ℝ) : FExpr := 1 + .lit f

noncomputable def UP : FExpr := factorUp (1 / 10 ^ 9)

noncomputable def upperEnd (b : RealBall) : FExpr :=
  (FExpr.max b.hi 0 + FExpr.abs b.lo + b.rad) * ROUND_UP

noncomputable def modulusBound (site : ℕ) (b : ComplexBall) : FExpr :=
  cabs Lb site ⟨b.hi, b.ihi⟩ + cabs Lb site ⟨b.lo, b.ilo⟩ + b.rad

noncomputable def restReal (b : RealBall) : FExpr := FExpr.abs b.lo + b.rad
noncomputable def restComplex (site : ℕ) (b : ComplexBall) : FExpr := cabs Lb site ⟨b.lo, b.ilo⟩ + b.rad

def IsArbToBall (v : ℝ × ℝ) (b : RealBall) : Prop :=
  ∃ m2 y : ℝ,
    b.hi = arbF Lb v.1 ∧ b.lo = arbF Lb m2 ∧
    (∀ x, ArbHas v x → |x - b.hi.val - b.lo.val| ≤ y) ∧
    b.rad = (.leaf (arbF Lb y) * ROUND_UP + .lit (1 / 10 ^ 320) : FExpr).eval M

noncomputable def BallAccepted (b : RealBall) : Prop :=
  b.hi.IsFin ∧ leF ((FExpr.abs b.lo).eval M) ((pow2m53 * FExpr.abs b.hi).eval M) ∧ leF float64Zero b.rad

noncomputable def upDouble (v : ℝ × ℝ) : FExpr := .leaf (arbF Lb (Lb.arbUpper v)) * ROUND_UP

noncomputable def upperDecimalNumber (y : ℝ) : FExpr :=
  .leaf (arbF Lb y) * factorUp (1 / 10 ^ 14) + .lit (1 / 10 ^ 300)

noncomputable def upperDecimal (a : ℝ × ℝ) : ℝ :=
  if a = (0, 0) then 0 else Lb.fmt17e ((upperDecimalNumber Lb (Lb.arbUpper a)).eval M).val

def UpperDecimalTest (a : ℝ × ℝ) : Prop := ¬ a.1 + a.2 < 0

noncomputable def upperDecimalBare (a : ℝ × ℝ) : ℝ :=
  Lb.fmt17e ((.leaf (arbF Lb (Lb.arbUpper a)) * factorUp (1 / 10 ^ 14) : FExpr).eval M).val

def IsArbUpper (x z : ℝ) : Prop := ∃ v, ArbHas v x ∧ z = Lb.arbUpper v

def IsUpperDecimal (x D : ℝ) : Prop := ∃ v, ArbHas v x ∧ UpperDecimalTest v ∧ D = upperDecimal M Lb v

def IsMidpointRadius (value extra : ℝ × ℝ) (m D : ℝ) : Prop :=
  ∃ v, (∀ y e, ArbHas value y → ArbHas extra e → ArbHas v (e + |y - m|)) ∧ UpperDecimalTest v ∧
    D = upperDecimal M Lb v

noncomputable def logE (site : ℕ) (a : FExpr) : FExpr := fn1 Real.log (Lb.log site) a
noncomputable def powHostE (site : ℕ) (a b : FExpr) : FExpr := fn2 (fun x y => x ^ y) (Lb.powHost site) a b

noncomputable def refineCountRight (site : ℕ) (ratio l r : Float64Val) : ℕ :=
  ⌈((logE Lb site ((1 - .leaf l) / (1 - .leaf r)) / logE Lb site ratio).eval M).val⌉.toNat

noncomputable def refineCountLeft (site : ℕ) (ratio l r : Float64Val) : ℕ :=
  ⌈((logE Lb site (.leaf r / .leaf l) / logE Lb site ratio).eval M).val⌉.toNat

noncomputable def refineCell (site : ℕ) (ratio l r : Float64Val) : List Float64Val :=
  let m := refineCountRight M Lb site ratio l r
  let q : FExpr := (1 - .leaf r) / (1 - .leaf l)
  let first := (List.range (m - 1)).map fun i =>
    (1 - (1 - .leaf l) * powHostE Lb site q (.lit (((i + 1 : ℕ) : ℝ) / (m : ℝ))) : FExpr).eval M
  let m' := refineCountLeft M Lb site ratio l r
  let growth : FExpr := .leaf r / .leaf l
  let second := (List.range (m' - 1)).map fun i =>
    (.leaf l * powHostE Lb site growth (.lit (((i + 1 : ℕ) : ℝ) / (m' : ℝ))) : FExpr).eval M
  if l.val = 0 then first else first ++ second

def refinedCells (breaks : List Float64Val) : List (Float64Val × Float64Val) :=
  breaks.dropLast.dropLast.zip breaks.tail.dropLast

noncomputable def refineBreaks (site : ℕ) (breaks : List Float64Val) (ratio : Float64Val) : Finset ℝ :=
  (breaks.map Float64Val.val).toFinset ∪
    (((refinedCells breaks).flatMap fun c => refineCell M Lb site ratio c.1 c.2).map Float64Val.val).toFinset

noncomputable def addedBreaks (site : ℕ) (breaks : List Float64Val) (ratio : Float64Val) : ℕ :=
  (refineBreaks M Lb site breaks ratio).card - (breaks.map Float64Val.val).toFinset.card

def IsKDouble (Kex : ℚ) (Kh : Float64Val) : Prop :=
  let h := roundRNVal M.rn M.rn_mem (Kex : ℝ)
  (¬ h.val < (Kex : ℝ) ∧ Kh = h) ∨ (h.val < (Kex : ℝ) ∧ IsNextAfterUp h Kh)

noncomputable def kappaBoundUp (Kex : ℚ) : FExpr := .lit (Kex : ℝ) * UP

def nodeChunks (n step : ℕ) : List (ℕ × ℕ) :=
  (List.range ((n + step - 1) / step)).map fun i => (i * step, min n ((i + 1) * step))

structure QuadChunk where
  m : ℕ
  ns : ℕ
  curl : Fin m → Fin ns → RealBall
  vel : Fin m → Fin ns → RealBall
  w : Fin m → RealBall

  site : ℕ

noncomputable def QuadChunk.topW (c : QuadChunk) (p : Fin c.m × Fin c.ns) : FExpr :=
  upperEnd (c.curl p.1 p.2) * upperEnd (c.w p.1)

noncomputable def QuadChunk.topU (c : QuadChunk) (p : Fin c.m × Fin c.ns) : FExpr := upperEnd (c.vel p.1 p.2)

noncomputable def QuadChunk.entry (c : QuadChunk) : FExpr :=
  .divTwo (dotOf Lb c.site c.topW c.topU) (cst c.ns)

noncomputable def ringQuadratic (parts : List (List (List QuadChunk))) : FExpr :=
  foldSum (parts.map fun slabs => foldSum (slabs.map fun chunks => foldSum (chunks.map (QuadChunk.entry Lb))))

noncomputable def quadraticMatrixEntry (rings : List (List (List (List QuadChunk)))) : FExpr :=
  foldSum (rings.map (ringQuadratic Lb)) * factorUp (1 / 10 ^ 8) + .lit (1 / 10 ^ 280)

def QuadChunk.SizeTest (c : QuadChunk) (step : ℕ) : Prop := 128 ≤ step ∧ c.m ≤ step ∧ step * c.ns < 5 * 10 ^ 7

example (M : ArithModel) (h : (M.add_rn float64One float64One).IsFin) :
    ((.leaf float64One + .leaf float64One : FExpr)).Good M ∧
    ((.leaf float64One + .leaf float64One : FExpr)).InRankClass M :=
  ⟨⟨⟨trivial, trivial, h⟩, ⟨trivial, trivial⟩⟩,
   ⟨⟨trivial, by norm_num [float64One, Float64Val.val]⟩,
    ⟨trivial, by norm_num [float64One, Float64Val.val]⟩⟩⟩

example :
    HoldsReal ⟨float64One, float64Zero, float64Zero⟩ 1 ∧
    HoldsComplex ⟨float64One, float64Zero, float64Zero, float64Zero, float64Zero⟩ 1 ∧
    ArbHas (1, 1 / 2) (5 / 4) ∧
    UpperDecimalTest (1, 1 / 2) ∧
    (QuadChunk.mk 128 100 (fun _ _ => ⟨float64One, float64Zero, float64Zero⟩)
      (fun _ _ => ⟨float64One, float64Zero, float64Zero⟩)
      (fun _ => ⟨float64One, float64Zero, float64Zero⟩) 0).SizeTest 128 := by
  refine ⟨⟨trivial, trivial, trivial, by norm_num [float64Zero, Float64Val.val], ?_⟩,
    ⟨trivial, trivial, trivial, trivial, trivial, by norm_num [float64Zero, Float64Val.val], ?_⟩,
    ⟨by norm_num, by norm_num⟩, by norm_num [UpperDecimalTest], by norm_num [QuadChunk.SizeTest]⟩
  · norm_num [float64One, float64Zero, Float64Val.val]
  · simp [float64One, float64Zero, Float64Val.val, Complex.ext_iff]

end Rnd4a

end NSOrbit
