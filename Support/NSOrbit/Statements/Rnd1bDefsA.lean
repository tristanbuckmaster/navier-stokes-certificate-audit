import NSOrbit.Statements.OutsideFactsV5
import NSOrbit.Statements.JoinSec5B

open scoped BigOperators Classical

namespace NSOrbit

namespace Rnd1b

noncomputable section

def leF (a b : Float64Val) : Prop :=
  match a, b with
  | .finite x _, .finite y _ => x ≤ y
  | .nan, _ => False
  | _, .nan => False
  | .negInf, _ => True
  | _, .posInf => True
  | _, _ => False

def ltF (a b : Float64Val) : Prop :=
  match a, b with
  | .finite x _, .finite y _ => x < y
  | .nan, _ => False
  | _, .nan => False
  | .negInf, .negInf => False
  | .posInf, .posInf => False
  | .negInf, _ => True
  | _, .posInf => True
  | _, _ => False

def heldRat (M : ArithModel) (q : ℚ) : Float64Val :=
  roundRNVal M.rn M.rn_mem (q : ℝ)

def heldOfReal (x : ℝ) : Float64Val :=
  if h : IsFloat64 x then .finite x h
  else if omegaMax < x then .posInf
  else if x < -omegaMax then .negInf
  else .nan

def float64Pow2Neg53 : Float64Val :=
  .finite ((2 : ℝ) ^ (-53 : ℤ)) (RoundingBallsAux.isFloat64_zpow (-53) (by norm_num) (by norm_num))

def float64Pow2Pos52 : Float64Val :=
  .finite ((2 : ℝ) ^ (52 : ℤ)) (RoundingBallsAux.isFloat64_zpow 52 (by norm_num) (by norm_num))

def nextAfterUp (x : Float64Val) : Float64Val :=
  if h : ∃ y, IsNextAfterUp x y then h.choose else .nan

def nanBall : RealBall := ⟨.nan, .nan, .nan⟩

def exactBall (h : Float64Val) : RealBall := ⟨h, float64Zero, float64Zero⟩

abbrev ArbBall := ℝ × ℝ

def ArbMem (x : ℝ) (v : ArbBall) : Prop := |x - v.1| ≤ v.2

structure ArbOps where
  subFloat : ℕ → ArbBall → ℝ → ArbBall
  absBall : ArbBall → ArbBall
  div : ℕ → ArbBall → ArbBall → ArbBall
  cosPi : ℕ → ArbBall → ArbBall
  sinPi : ℕ → ArbBall → ArbBall

structure ArbOpsContain (A : ArbOps) : Prop where
  subFloat_mem : ∀ (prec : ℕ) (v : ArbBall) (h x : ℝ), ArbMem x v → ArbMem (x - h) (A.subFloat prec v h)
  absBall_mem : ∀ (v : ArbBall) (x : ℝ), ArbMem x v → ArbMem |x| (A.absBall v)
  div_mem : ∀ (prec : ℕ) (v w : ArbBall) (x y : ℝ), ¬ ArbMem 0 w → ArbMem x v → ArbMem y w →
    ArbMem (x / y) (A.div prec v w)
  cosPi_mem : ∀ (prec : ℕ) (v : ArbBall) (x : ℝ), ArbMem x v → ArbMem (Real.cos (Real.pi * x)) (A.cosPi prec v)
  sinPi_mem : ∀ (prec : ℕ) (v : ArbBall) (x : ℝ), ArbMem x v → ArbMem (Real.sin (Real.pi * x)) (A.sinPi prec v)

def ArbSubMidRounded (A : ArbOps) : Prop :=
  ∀ (prec : ℕ) (v : ArbBall) (h : ℝ), 2 ≤ prec →
    |(A.subFloat prec v h).1 - (v.1 - h)| ≤ (2 : ℝ) ^ (1 - (prec : ℤ)) * |v.1 - h|

def arbPairRad (M : ArithModel) (L : ArithLibsV5) (A : ArbOps) (prec : ℕ) (v : ArbBall) (hi lo : Float64Val) :
    Float64Val :=
  match hi, lo with
  | .finite h _, .finite l _ =>
      let y := L.arbUpper (A.absBall (A.subFloat prec (A.subFloat prec v h) l))
      let f := heldOfReal (L.arbFloat y)
      M.add_rn (M.mul_rn f float64OneAddPow2Neg50) (heldRat M (1 / 10 ^ 320))
  | _, _ => .nan

def arbToBall (M : ArithModel) (L : ArithLibsV5) (A : ArbOps) (prec : ℕ) (v : ArbBall) : RealBall :=
  let hi := heldOfReal (L.arfGetD v.1)
  let lo := match hi with
    | .finite h _ => heldOfReal (L.arfGetD (A.subFloat prec v h).1)
    | _ => .nan
  ⟨hi, lo, arbPairRad M L A prec v hi lo⟩

def backendTableEntry (M : ArithModel) (L : ArithLibsV5) (A : ArbOps) (prec : ℕ) (v : ArbBall) : RealBall :=
  if v.1 = 0 ∧ v.2 = 0 then exactBall float64Zero else arbToBall M L A prec v

def skeletonMapEntry (M : ArithModel) (L : ArithLibsV5) (A : ArbOps) (prec : ℕ) : ℤ ⊕ ArbBall → RealBall
  | .inl n => exactBall (heldRat M (n : ℚ))
  | .inr v => arbToBall M L A prec v

def rootsOfUnityEntry (M : ArithModel) (L : ArithLibsV5) (A : ArbOps) (N a : ℕ) : ComplexBall :=
  let q := A.div 300 (((2 * a : ℕ) : ℝ), 0) ((N : ℝ), 0)
  let c := arbToBall M L A 300 (A.cosPi 300 q)
  let s := arbToBall M L A 300 (A.sinPi 300 q)
  ⟨c.hi, c.lo, s.hi, s.lo, M.mul_rn (M.add_rn c.rad s.rad) float64OneAddPow2Neg50⟩

def NormalisedTest (M : ArithModel) (hi lo : Float64Val) : Prop :=
  leF lo.abs (M.mul_rn float64Pow2Neg53 hi.abs)

def StoredBallTest (M : ArithModel) (a : RealBall) : Prop :=
  a.hi.IsFin ∧ NormalisedTest M a.hi a.lo ∧ leF float64Zero a.rad

def BackendTableTest (M : ArithModel) (a : RealBall) : Prop :=
  a.hi.IsFin ∧ a.lo.IsFin ∧ a.rad.IsFin ∧ NormalisedTest M a.hi a.lo ∧ leF float64Zero a.rad

def CheckNormalised (M : ArithModel) (h l : Float64Val) : Prop :=
  leF (M.mul_rn l.abs float64Pow2Pos52) h.abs ∨ isZeroF l = true

def bandTableEta (M : ArithModel) (m : ℕ) (hm : 1 ≤ m) (hi rad : Fin m → Float64Val) : Float64Val :=
  let y : Fin m → Float64Val :=
    fun i => M.mul_rn (M.mul_rn float64Pow2Neg104 (hi i).abs) float64OneSubPow2Neg50
  let exc : Fin m → Float64Val := fun i => fmaxZero (M.sub_rn (rad i) (y i))
  let z : Float64Val := (List.finRange m).foldl (fun acc i => fmaxNaN acc (exc i)) (exc ⟨0, hm⟩)
  M.mul_rn z float64OneAddPow2Neg50

def bandTableCEta (M : ArithModel) (m : ℕ) (hm : 1 ≤ m) (hi rad : Fin m → Float64Val) : Float64Val :=
  M.mul_rn (bandTableEta M m hm hi rad) float64OneAddPow2Neg50

def BandTableTest (M : ArithModel) (m : ℕ) (hm : 1 ≤ m) (hi lo rad : Fin m → Float64Val) : Prop :=
  (∀ i, (hi i).IsFin ∧ NormalisedTest M (hi i) (lo i)) ∧
    leF float64Zero (bandTableEta M m hm hi rad) ∧ ltF (bandTableEta M m hm hi rad) (heldRat M (10 ^ 100))

def rationalToBall (M : ArithModel) (x : ℚ) : RealBall :=
  match heldRat M x with
  | .finite h hh =>
      match roundRNVal M.rn M.rn_mem ((x : ℝ) - h) with
      | .finite l hl =>
          let err : ℝ := |(x : ℝ) - h - l|
          let rad := roundRNVal M.rn M.rn_mem err
          ⟨.finite h hh, .finite l hl, if rad.IsFin ∧ rad.val < err then nextAfterUp rad else rad⟩
      | _ => nanBall
  | _ => nanBall

structure ExactNum where
  re : ℚ
  im : ℚ
  literal : Bool

namespace ExactNum

def value (c : ExactNum) : ℂ := ⟨(c.re : ℝ), (c.im : ℝ)⟩

def IsZero (c : ExactNum) : Prop := c.re = 0 ∧ c.im = 0

def add (a c : ExactNum) : ExactNum := ⟨a.re + c.re, a.im + c.im, a.literal && c.literal⟩

def neg (a : ExactNum) : ExactNum := ⟨-a.re, -a.im, a.literal⟩

def conj (a : ExactNum) : ExactNum := ⟨a.re, -a.im, a.literal⟩

def mul (a c : ExactNum) : ExactNum :=
  ⟨a.re * c.re - a.im * c.im, a.re * c.im + a.im * c.re, a.literal && c.literal⟩

def inv (a : ExactNum) : Option ExactNum :=
  if a.re = 0 ∧ a.im = 0 then none
  else
    let n := a.re * a.re + a.im * a.im
    some ⟨a.re / n, -a.im / n, a.literal⟩

def pow (a : ExactNum) : ℕ → ExactNum
  | 0 => ⟨1, 0, true⟩
  | n + 1 => a.mul (pow a n)

end ExactNum

def IsPowerOfTwoRat (q : ℚ) : Prop :=
  (|q.num| = 1 ∧ ∃ k : ℕ, q.den = 2 ^ k) ∨ (q.den = 1 ∧ ∃ k : ℕ, |q.num| = 2 ^ k)

def ballOfPairReal (h l : Float64Val) : RealBall :=
  ⟨h, if h.abs.ltReal ((2 : ℝ) ^ (-969 : ℤ)) then float64Zero else l, float64Pow2Neg1000⟩

def ballOfPairComplex (h l ih il : Float64Val) : ComplexBall :=
  ⟨h, if h.abs.ltReal ((2 : ℝ) ^ (-969 : ℤ)) then float64Zero else l,
   ih, if ih.abs.ltReal ((2 : ℝ) ^ (-969 : ℤ)) then float64Zero else il, float64Pow2Neg1000⟩

def scalePow2Word (M : ArithModel) (E : ℤ) (x : Float64Val) : Float64Val :=
  M.mul_rn x (JoinSec5B.pow2iF E)

def ScalePow2NoReport (M : ArithModel) (strict : Bool) (E : ℤ) (x xl : Float64Val) : Prop :=
  let lost : Float64Val → Prop := fun w =>
    ¬ (leF (M.mul_rn (scalePow2Word M E w) (JoinSec5B.pow2iF (-E))) w ∧
        leF w (M.mul_rn (scalePow2Word M E w) (JoinSec5B.pow2iF (-E)))) ∧
      (strict = true ∨ E < -400 ∨ ltF (heldRat M (1 / 10 ^ 290)) (scalePow2Word M E w).abs)
  (-900 ≤ E ∧ E ≤ 900) ∧ ltF (scalePow2Word M E x).abs (heldRat M (10 ^ 300)) ∧ ¬ lost x ∧ ¬ lost xl

def diagAddEntry (M : ArithModel) (h l v sgn : Float64Val) : Float64Val × Float64Val :=
  let x := M.mul_rn sgn v
  let (s, e) := sumExact M h x
  sumExact M s (OutsideFactsV2.addRD M l e)

def scaledSum (M : ArithModel) (o ol x xl scale : Float64Val) : Float64Val × Float64Val :=
  if isZeroF x then (o, ol)
  else
    let (p, e) := pairProd M scale float64Zero x xl
    pairSum M o ol p e

def ScaledSumScaleTest (scale : Float64Val) : Prop :=
  ltF (JoinSec5B.pow2iF (-300)) scale.abs ∧ ltF scale.abs (JoinSec5B.pow2iF 300)

def zeroImag (a : ComplexBall) : ComplexBall := ⟨a.hi, a.lo, float64Zero, float64Zero, a.rad⟩

def pairAsExact (a : ComplexBall) : ComplexBall := ⟨a.hi, a.lo, a.ihi, a.ilo, float64Zero⟩

def hermitianBall {n : ℕ} (X : Fin n → Fin n → ComplexBall) : Fin n → Fin n → ComplexBall :=
  fun i j => if j < i then X i j else if i = j then zeroImag (X i i) else ballConjComplex (X j i)

def hermitianOfPairs {n : ℕ} (S : Fin n → Fin n → ComplexBall) : Matrix (Fin n) (Fin n) ℂ :=
  let z : ComplexBall → ℂ := fun a => ⟨a.hi.val + a.lo.val, a.ihi.val + a.ilo.val⟩
  fun i j => if j < i then z (S i j) else if i = j then (((z (S i i)).re : ℝ) : ℂ) else starRingEnd ℂ (z (S j i))

def batchDiagonal (M : ArithModel) (hi lo lowered : Float64Val) : RealBall × Float64Val :=
  let rounding := M.mul_rn (M.add_rn hi.abs lowered) float64Pow2Neg102
  let amount := M.mul_rn (M.add_rn lowered rounding) float64OneAddPow2Neg50
  (ballAddRR M ⟨hi, lo, float64Zero⟩ (ballNegReal (exactBall amount)), rounding)

def upperEnd (M : ArithModel) (a : RealBall) : Float64Val :=
  M.mul_rn (M.add_rn (M.add_rn (fmaxZero a.hi) a.lo.abs) a.rad) float64OneAddPow2Neg50

inductive ReaderExpr (ι : Type) where
  | word (i : ι)
  | add (a b : ReaderExpr ι)
  | mulHeld (a : ReaderExpr ι) (c : Float64Val)
  | divHeld (a : ReaderExpr ι) (c : Float64Val)
  | maximum (a b : ReaderExpr ι)

namespace ReaderExpr

def eval (M : ArithModel) {ι : Type} (w : ι → Float64Val) : ReaderExpr ι → Float64Val
  | .word i => w i
  | .add a b => M.add_rn (a.eval M w) (b.eval M w)
  | .mulHeld a c => M.mul_rn (a.eval M w) c
  | .divHeld a c => M.div_rn (a.eval M w) c
  | .maximum a b => fmaxNaN (a.eval M w) (b.eval M w)

def FactorsPos {ι : Type} : ReaderExpr ι → Prop
  | .word _ => True
  | .add a b => a.FactorsPos ∧ b.FactorsPos
  | .mulHeld a c => a.FactorsPos ∧ c.IsFin ∧ 0 < c.val
  | .divHeld a c => a.FactorsPos ∧ c.IsFin ∧ 0 < c.val
  | .maximum a b => a.FactorsPos ∧ b.FactorsPos

def Occurs {ι : Type} (i : ι) : ReaderExpr ι → Prop
  | .word j => i = j
  | .add a b => a.Occurs i ∨ b.Occurs i
  | .mulHeld a _ => a.Occurs i
  | .divHeld a _ => a.Occurs i
  | .maximum a b => a.Occurs i ∨ b.Occurs i

end ReaderExpr

def ReaderTest (G t : Float64Val) : Prop := (t.IsFin ∧ ltF G t) ∨ G.IsFin

def WideSizeCond (h l r dl : ℝ) : Prop :=
  IsFloat64 h ∧ IsFloat64 l ∧ IsFloat64 r ∧ 0 ≤ r ∧
    (|l| ≤ u * |h| ∨
      ∃ g m N : ℤ, 0 ≤ g ∧ 1 ≤ m ∧
        |h| = (N : ℝ) * (2 : ℝ) ^ g * etaMin ∧
        |l| = (m : ℝ) * (2 : ℝ) ^ g * etaMin ∧
        max (2 * m - 2) 1 * (2 : ℤ) ^ 52 + 1 ≤ N ∧
        ((2 : ℝ) ^ g * (2 : ℝ) ^ (-1000 : ℤ) ≤ r ∨ (2 : ℝ) ^ (g + 1) * etaMin ≤ dl))

def WidePart (hc lc : Float64Val) (r dl xc : ℝ) : Prop :=
  match hc, lc with
  | .finite h _, .finite l _ => WideSizeCond h l r dl
  | .finite _ _, _ => False
  | .posInf, .finite _ _ => -r ≤ xc
  | .negInf, .finite _ _ => xc ≤ r
  | _, _ => True

def WideValidReal (a : RealBall) (x : ℝ) : Prop :=
  match a.rad with
  | .finite r _ =>
      0 ≤ r ∧
      match a.hi, a.lo with
      | .finite h _, .finite l _ => WideSizeCond h l r (r - |x - (h + l)|) ∧ |x - (h + l)| ≤ r
      | .finite _ _, _ => False
      | .posInf, .finite _ _ => -r ≤ x
      | .negInf, .finite _ _ => x ≤ r
      | _, _ => True
  | _ => True

def WideValidComplex (a : ComplexBall) (x : ℂ) : Prop :=
  match a.rad with
  | .finite r _ =>
      let dist := Real.sqrt (partErrSq a.hi a.lo x.re + partErrSq a.ihi a.ilo x.im)
      0 ≤ r ∧ dist ≤ r ∧ WidePart a.hi a.lo r (r - dist) x.re ∧ WidePart a.ihi a.ilo r (r - dist) x.im
  | _ => True

theorem wideSizeCond_of_sizeCond {h l r : ℝ} (dl : ℝ) (H : SizeCond h l r) : WideSizeCond h l r dl := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := H
  refine ⟨h1, h2, h3, h4, ?_⟩
  rcases h5 with h5 | ⟨g, m, N, hg, hm, hh, hl, hN, hr⟩
  · exact Or.inl h5
  · exact Or.inr ⟨g, m, N, hg, hm, hh, hl, hN, Or.inl hr⟩

theorem wideValidReal_of_valid {a : RealBall} {x : ℝ} (H : ValidRealBall a x) : WideValidReal a x := by
  obtain ⟨hi, lo, rad⟩ := a
  cases rad <;> cases hi <;> cases lo <;>
    first
      | exact H
      | exact ⟨H.1, wideSizeCond_of_sizeCond _ H.2.1, H.2.2⟩

theorem wideValidComplex_of_valid {a : ComplexBall} {x : ℂ} (H : ValidComplexBall a x) :
    WideValidComplex a x := by
  obtain ⟨hi, lo, ihi, ilo, rad⟩ := a
  cases rad with
  | finite r hr =>
      obtain ⟨h0, hp1, hp2, hsq⟩ := H
      refine ⟨h0, (Real.sqrt_le_left h0).mpr hsq, ?_, ?_⟩
      · cases hi <;> cases lo <;> first | exact hp1 | exact wideSizeCond_of_sizeCond _ hp1
      · cases ihi <;> cases ilo <;> first | exact hp2 | exact wideSizeCond_of_sizeCond _ hp2
  | posInf => exact H
  | negInf => exact H
  | nan => exact H

def exactArbOps : ArbOps where
  subFloat := fun _ v h => (v.1 - h, v.2)
  absBall := fun v => (|v.1|, v.2)
  div := fun _ v w => (0, (|v.1| + v.2) * (1 / (|w.1| - w.2)))
  cosPi := fun _ _ => (0, 1)
  sinPi := fun _ _ => (0, 1)

theorem exactArbOps_contain : ArbOpsContain exactArbOps where
  subFloat_mem := by
    intro _ v h x hx
    have e : x - h - (v.1 - h) = x - v.1 := by ring
    show |x - h - (v.1 - h)| ≤ v.2
    rw [e]; exact hx
  absBall_mem := by
    intro v x hx
    exact le_trans (abs_abs_sub_abs_le_abs_sub x v.1) hx
  div_mem := by
    intro _ v w x y h0 hx hy
    have h0' : w.2 < |w.1| := by
      have h1 := not_le.mp h0
      simpa using h1
    have hx' : |x| ≤ |v.1| + v.2 := by
      have h1 := abs_sub_abs_le_abs_sub x v.1
      have h2 : |x - v.1| ≤ v.2 := hx
      linarith
    have hy' : |w.1| - w.2 ≤ |y| := by
      have h1 := abs_sub_abs_le_abs_sub w.1 y
      have h2 : |y - w.1| ≤ w.2 := hy
      rw [abs_sub_comm] at h2
      linarith
    have hp : 0 < |w.1| - w.2 := by linarith
    show |x / y - 0| ≤ (|v.1| + v.2) * (1 / (|w.1| - w.2))
    rw [sub_zero, abs_div, div_eq_mul_one_div]
    exact mul_le_mul hx' (one_div_le_one_div_of_le hp hy') (by positivity) (le_trans (abs_nonneg x) hx')
  cosPi_mem := by
    intro _ v x _
    show |Real.cos (Real.pi * x) - 0| ≤ 1
    rw [sub_zero]; exact Real.abs_cos_le_one _
  sinPi_mem := by
    intro _ v x _
    show |Real.sin (Real.pi * x) - 0| ≤ 1
    rw [sub_zero]; exact Real.abs_sin_le_one _

theorem exactArbOps_mid : ArbSubMidRounded exactArbOps := by
  intro prec v h _
  show |(v.1 - h) - (v.1 - h)| ≤ _
  rw [sub_self, abs_zero]
  positivity

end

end Rnd1b

end NSOrbit
