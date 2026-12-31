import NSOrbit.Statements.Rnd1bDefsA

open scoped BigOperators Classical

namespace NSOrbit

namespace Rnd1b

noncomputable section

structure LeafWords where
  hi : Float64Val
  ihi : Float64Val
  lo : Option (Float64Val × Float64Val)
  rad : Option Float64Val

inductive KBall where
  | r (a : RealBall)
  | c (a : ComplexBall)

def loadLeaf (cx : Bool) (w : LeafWords) : KBall :=
  if cx then .c (loadCBall w.hi w.ihi w.lo w.rad) else .r (loadRBall w.hi (w.lo.map Prod.fst) w.rad)

def KBall.words : KBall → LeafWords
  | .r a => ⟨a.hi, float64Zero, some (a.lo, float64Zero), some a.rad⟩
  | .c a => ⟨a.hi, a.ihi, some (a.lo, a.ilo), some a.rad⟩

theorem loadLeaf_words : (∀ a, loadLeaf false (KBall.words (.r a)) = .r a) ∧
    (∀ a, loadLeaf true (KBall.words (.c a)) = .c a) := ⟨fun _ => rfl, fun _ => rfl⟩

namespace KBall

def Valid (a : KBall) (x : ℂ) : Prop :=
  match a with
  | .r b => x.im = 0 ∧ ValidRealBall b x.re
  | .c b => ValidComplexBall b x

def rad : KBall → Float64Val
  | .r a => a.rad
  | .c a => a.rad

def toReal : KBall → RealBall
  | .r a => a
  | .c _ => nanBall

def add (M : ArithModel) : KBall → KBall → KBall
  | .r a, .r b => .r (ballAddRR M a b)
  | .c a, .c b => .c (ballAddCC M a b)
  | .c a, .r b => .c (ballAddCR M a b)
  | .r a, .c b => .c (ballAddRC M a b)

def mul (M : ArithModel) : KBall → KBall → KBall
  | .r a, .r b => .r (ballMulRR M a b)
  | .c a, .c b => .c (ballMulCC M a b)
  | .c a, .r b => .c (ballMulCR M a b)
  | .r a, .c b => .c (ballMulRC M a b)

def neg : KBall → KBall
  | .r a => .r (ballNegReal a)
  | .c a => .c (ballNegComplex a)

def conj : KBall → KBall
  | .r a => .r (ballConjReal a)
  | .c a => .c (ballConjComplex a)

def re : KBall → KBall
  | .r a => .r (ballReReal a)
  | .c a => .r (ballReComplex a)

def im : KBall → KBall
  | .r _ => .r nanBall
  | .c a => .r (ballImComplex a)

def inv (M : ArithModel) (a : KBall) : KBall := .r (ballInv M a.toReal)

def timesI : KBall → KBall
  | .r a => .c (ballTimesIReal a)
  | .c a => .c (ballTimesIComplex a)

def scale2 (M : ArithModel) (keepLow : Bool) (f : Float64Val) : KBall → KBall
  | .r a => .r (ballScale2Real M keepLow a f)
  | .c a => .c (ballScale2Complex M keepLow a f)

def toComplex : KBall → KBall
  | .r a => .c (ballToComplexReal a)
  | .c a => .c (ballToComplexComplex a)

def widen (M : ArithModel) (a : KBall) (row1 col1 row2 col2 : RealBall) : KBall :=
  match a with
  | .r b => .r (ballWidenReal M b row1 col1 row2 col2)
  | .c b => .c (ballWidenComplex M b row1 col1 row2 col2)

end KBall

def constBall (M : ArithModel) (c : ExactNum) : KBall :=
  let a := rationalToBall M c.re
  if c.im = 0 then .r a
  else
    let b := rationalToBall M c.im
    .c ⟨a.hi, a.lo, b.hi, b.lo, nextAfterUp (M.add_rn a.rad b.rad)⟩

inductive BallNode (κ : Type) where
  | leaf (key : κ) (cx : Bool)
  | const (c : ExactNum)
  | add (a b : BallNode κ)
  | mul (a b : BallNode κ)
  | neg (a : BallNode κ)
  | conj (a : BallNode κ)
  | re (a : BallNode κ)
  | im (a : BallNode κ)
  | inv (a : BallNode κ)
  | timesI (a : BallNode κ)
  | scale2 (a : BallNode κ) (f : ℚ)
  | toComplex (a : BallNode κ)
  | widen (a r1 c1 r2 c2 : BallNode κ) (X : ℂ)

def KBall.WideValid (a : KBall) (x : ℂ) : Prop :=
  match a with
  | .r b => x.im = 0 ∧ WideValidReal b x.re
  | .c b => WideValidComplex b x

def GuardIndices {len : ℕ} (index : Fin len → ℤ) (n : ℕ) (once : Bool) : Prop :=
  (∀ k, 0 ≤ index k ∧ index k < (n : ℤ)) ∧ (once = true → Function.Injective index)

def indexAt {len : ℕ} (list : Option (Fin len → ℤ)) (i : Fin len) : ℤ :=
  match list with
  | some r => r i
  | none => (i : ℤ)

def accumulateKind (M : ArithModel) (f : ExactNum) : ℕ :=
  let a := rationalToBall M f.re
  if f.im ≠ 0 then 0
  else if f.re = 1 then 2
  else if isZeroF a.lo = true ∧ isZeroF a.rad = true ∧ IsPow2Float64 a.hi then 3
  else 1

def accumulateFactor (M : ArithModel) (f : ExactNum) : ComplexBall :=
  let a := rationalToBall M f.re
  let b := rationalToBall M f.im
  let rad := M.add_rn a.rad b.rad
  ⟨a.hi, a.lo, b.hi, b.lo, if isZeroF rad then float64Zero else nextAfterUp rad⟩

def accumulateEntry (M : ArithModel) (keepLow : Bool) (kind : ℕ) (f old x : ComplexBall) : ComplexBall :=
  if isZeroF (magComplex M x) && isZeroF x.rad then old
  else
    let y : ComplexBall :=
      if kind = 0 then ballMulCC M x f
      else if kind = 1 then ballMulCR M x (ballReComplex f)
      else if kind = 3 then ballScale2Complex M keepLow x f.hi
      else x
    ballAddCC M old y

def accumulate (M : ArithModel) (keepLow : Bool) {mT nT m n : ℕ} (cx adjoint : Bool)
    (T : Fin mT → Fin nT → ComplexBall) (rows : Option (Fin m → ℤ)) (cols : Option (Fin n → ℤ))
    (X : Fin m → Fin n → LeafWords) (f : ExactNum) : Fin mT → Fin nT → ComplexBall :=
  if f.re = 0 ∧ f.im = 0 then T
  else
    let kind := accumulateKind M f
    let v := accumulateFactor M f
    let x : Fin m → Fin n → ComplexBall := fun i j =>
      let w := loadAsComplex cx (X i j).hi (X i j).ihi (X i j).lo (X i j).rad
      if cx && adjoint then ballConjComplex w else w
    fun r c =>
      if h : ∃ p : Fin m × Fin n, indexAt rows p.1 = (r : ℤ) ∧ indexAt cols p.2 = (c : ℤ) then
        accumulateEntry M keepLow kind v (T r c) (x h.choose.1 h.choose.2)
      else T r c

def addIntoEntry (M : ArithModel) (s : ComplexBall) (x : KBall) : ComplexBall :=
  match x with
  | .c a => ballAddCC M s a
  | .r a => ballAddCR M s a

inductive Operand (κ : Type) where
  | exact (c : ExactNum)
  | ball (n : BallNode κ)

namespace BallNode

def cx {κ : Type} : BallNode κ → Bool
  | .leaf _ c => c
  | .const c => decide (c.im ≠ 0)
  | .add a b => a.cx || b.cx
  | .mul a b => a.cx || b.cx
  | .neg a => a.cx
  | .conj a => a.cx
  | .re _ => false
  | .im _ => false
  | .inv a => a.cx
  | .timesI _ => true
  | .scale2 a _ => a.cx
  | .toComplex _ => true
  | .widen a _ _ _ _ _ => a.cx

def mkNeg {κ : Type} : BallNode κ → BallNode κ
  | .neg a => a
  | a => .neg a

def mulReal {κ : Type} (a : BallNode κ) (c : ExactNum) : Option (BallNode κ) :=
  if c.literal = true then
    if c.re = 1 then some a
    else if c.re = -1 then some a.mkNeg
    else if IsPowerOfTwoRat c.re then
      if 1 / 2 ^ 200 < |c.re| ∧ |c.re| < 2 ^ 200 then some (.scale2 a c.re) else none
    else some (.mul a (.const c))
  else some (.mul a (.const c))

def mulExact {κ : Type} (a : BallNode κ) (c : ExactNum) : Option (Operand κ) :=
  if c.re = 0 ∧ c.im = 0 then some (.exact c)
  else if c.re = 0 then (a.mulReal ⟨c.im, 0, c.literal⟩).map fun n => .ball (.timesI n)
  else if c.im = 0 then (a.mulReal c).map .ball
  else some (.ball (.mul a (.const c)))

def addExact {κ : Type} (a : BallNode κ) (c : ExactNum) : BallNode κ :=
  if c.re = 0 ∧ c.im = 0 then a else .add a (.const c)

def mkInv {κ : Type} (a : BallNode κ) : Option (BallNode κ) :=
  if a.cx = true then none else some (.inv a)

def mkPow {κ : Type} (a : BallNode κ) : ℕ → BallNode κ
  | 0 => a
  | n + 1 => .mul a (mkPow a n)

end BallNode

namespace Operand

def add {κ : Type} : Operand κ → Operand κ → Operand κ
  | .exact a, .exact c => .exact (a.add c)
  | .ball a, .exact c => .ball (a.addExact c)
  | .exact c, .ball b => .ball (b.addExact c)
  | .ball a, .ball b => .ball (.add a b)

def neg {κ : Type} : Operand κ → Operand κ
  | .exact a => .exact a.neg
  | .ball a => .ball a.mkNeg

def sub {κ : Type} (x y : Operand κ) : Operand κ := x.add y.neg

def mul {κ : Type} : Operand κ → Operand κ → Option (Operand κ)
  | .exact a, .exact c => some (.exact (a.mul c))
  | .ball a, .exact c => a.mulExact c
  | .exact c, .ball b => b.mulExact c
  | .ball a, .ball b => some (.ball (.mul a b))

def inv {κ : Type} : Operand κ → Option (Operand κ)
  | .exact a => a.inv.map .exact
  | .ball a => a.mkInv.map .ball

end Operand

inductive BallExpr (κ : Type) where
  | leaf (key : κ) (cx : Bool)
  | exact (c : ExactNum)
  | add (a b : BallExpr κ)
  | sub (a b : BallExpr κ)
  | mul (a b : BallExpr κ)
  | div (a b : BallExpr κ)
  | neg (a : BallExpr κ)
  | conj (a : BallExpr κ)
  | re (a : BallExpr κ)
  | im (a : BallExpr κ)
  | inv (a : BallExpr κ)
  | pow (a : BallExpr κ) (n : ℕ)
  | toComplex (a : BallExpr κ)
  | widen (a r1 c1 r2 c2 : BallExpr κ) (X : ℂ)

namespace BallExpr

def value {κ : Type} (val : κ → ℂ) : BallExpr κ → ℂ
  | .leaf k _ => val k
  | .exact c => c.value
  | .add a b => a.value val + b.value val
  | .sub a b => a.value val - b.value val
  | .mul a b => a.value val * b.value val
  | .div a b => a.value val / b.value val
  | .neg a => -(a.value val)
  | .conj a => starRingEnd ℂ (a.value val)
  | .re a => (((a.value val).re : ℝ) : ℂ)
  | .im a => (((a.value val).im : ℝ) : ℂ)
  | .inv a => (a.value val)⁻¹
  | .pow a n => (a.value val) ^ n
  | .toComplex a => a.value val
  | .widen _ _ _ _ _ X => X

def build {κ : Type} : BallExpr κ → Option (Operand κ)
  | .leaf k c => some (.ball (.leaf k c))
  | .exact c => some (.exact c)
  | .add a b => do let x ← a.build; let y ← b.build; return x.add y
  | .sub a b => do let x ← a.build; let y ← b.build; return x.sub y
  | .mul a b => do let x ← a.build; let y ← b.build; x.mul y
  | .div a b => do let x ← a.build; let y ← b.build; let z ← y.inv; x.mul z
  | .neg a => do let x ← a.build; return x.neg
  | .conj a => do
      let x ← a.build
      match x with
      | .exact c => return .exact c.conj
      | .ball n => return .ball (if n.cx then .conj n else n)
  | .re a => do
      let x ← a.build
      match x with
      | .exact _ => none
      | .ball n => return .ball (if n.cx then .re n else n)
  | .im a => do
      let x ← a.build
      match x with
      | .exact _ => none
      | .ball n => return (if n.cx then .ball (.im n) else .exact ⟨0, 0, true⟩)
  | .inv a => do let x ← a.build; x.inv
  | .pow a n => do
      let x ← a.build
      match x, n with
      | .exact c, n => return .exact (c.pow n)
      | .ball _, 0 => none
      | .ball b, k + 1 => return .ball (b.mkPow k)
  | .toComplex a => do
      let x ← a.build
      match x with
      | .exact _ => none
      | .ball n => return .ball (if n.cx then n else .toComplex n)
  | .widen a r1 c1 r2 c2 X => do
      let xa ← a.build; let x1 ← r1.build; let y1 ← c1.build; let x2 ← r2.build; let y2 ← c2.build
      match xa, x1, y1, x2, y2 with
      | .ball na, .ball n1, .ball m1, .ball n2, .ball m2 => return .ball (.widen na n1 m1 n2 m2 X)
      | _, _, _, _, _ => none

end BallExpr

namespace BallNode

def eval (M : ArithModel) (keepLow : Bool) {κ : Type} (firstCx : κ → Bool) (words : κ → LeafWords)
    (swap : BallNode κ → BallNode κ → Bool) : BallNode κ → KBall
  | .leaf k _ => loadLeaf (firstCx k) (words k)
  | .const c => constBall M c
  | .add a b =>
      let x := a.eval M keepLow firstCx words swap
      let y := b.eval M keepLow firstCx words swap
      if swap a b then KBall.add M y x else KBall.add M x y
  | .mul a b =>
      let x := a.eval M keepLow firstCx words swap
      let y := b.eval M keepLow firstCx words swap
      if swap a b then KBall.mul M y x else KBall.mul M x y
  | .neg a => (a.eval M keepLow firstCx words swap).neg
  | .conj a => (a.eval M keepLow firstCx words swap).conj
  | .re a => (a.eval M keepLow firstCx words swap).re
  | .im a => (a.eval M keepLow firstCx words swap).im
  | .inv a => (a.eval M keepLow firstCx words swap).inv M
  | .timesI a => (a.eval M keepLow firstCx words swap).timesI
  | .scale2 a f => (a.eval M keepLow firstCx words swap).scale2 M keepLow (heldRat M f)
  | .toComplex a => (a.eval M keepLow firstCx words swap).toComplex
  | .widen a r1 c1 r2 c2 _ =>
      (a.eval M keepLow firstCx words swap).widen M
        (r1.eval M keepLow firstCx words swap).toReal (c1.eval M keepLow firstCx words swap).toReal
        (r2.eval M keepLow firstCx words swap).toReal (c2.eval M keepLow firstCx words swap).toReal

def LeafTypes {κ : Type} (firstCx : κ → Bool) : BallNode κ → Prop
  | .leaf k c => firstCx k = c
  | .const _ => True
  | .add a b => a.LeafTypes firstCx ∧ b.LeafTypes firstCx
  | .mul a b => a.LeafTypes firstCx ∧ b.LeafTypes firstCx
  | .neg a => a.LeafTypes firstCx
  | .conj a => a.LeafTypes firstCx
  | .re a => a.LeafTypes firstCx
  | .im a => a.LeafTypes firstCx
  | .inv a => a.LeafTypes firstCx
  | .timesI a => a.LeafTypes firstCx
  | .scale2 a _ => a.LeafTypes firstCx
  | .toComplex a => a.LeafTypes firstCx
  | .widen a r1 c1 r2 c2 _ => a.LeafTypes firstCx ∧ r1.LeafTypes firstCx ∧ c1.LeafTypes firstCx ∧
      r2.LeafTypes firstCx ∧ c2.LeafTypes firstCx

end BallNode

def WidenPre (a : KBall) (row1 col1 row2 col2 : RealBall) (X : ℂ) : Prop :=
  (∀ b ∈ [row1, col1, row2, col2], ∀ v hv, b.hi = .finite v hv → 0 ≤ v) ∧
  (∀ r hr, a.rad = .finite r hr → 0 ≤ r) ∧
  match a with
  | .r b => X.im = 0 ∧
      (∀ h hh, b.hi = .finite h hh → ∃ l hl, b.lo = .finite l hl ∧
        (|l| ≤ u * |h| ∨ ∀ r hr, b.rad = .finite r hr → SizeCond h l r)) ∧
      (b.hi.IsFin → b.rad.IsFin → row1.hi.IsFin → col1.hi.IsFin → row2.hi.IsFin → col2.hi.IsFin →
        |X.re - (b.hi.val + b.lo.val)| ≤ row1.hi.val * col1.hi.val + row2.hi.val * col2.hi.val +
          (2 : ℝ) ^ (-105 : ℤ) * |b.hi.val| + b.rad.val)
  | .c b =>
      (∀ p ∈ [(b.hi, b.lo), (b.ihi, b.ilo)], ∀ h hh, p.1 = .finite h hh → ∃ l hl, p.2 = .finite l hl ∧
        (|l| ≤ u * |h| ∨ ∀ r hr, b.rad = .finite r hr → SizeCond h l r)) ∧
      (b.hi.IsFin → b.ihi.IsFin → b.rad.IsFin → row1.hi.IsFin → col1.hi.IsFin → row2.hi.IsFin → col2.hi.IsFin →
        ‖X - (⟨b.hi.val + b.lo.val, b.ihi.val + b.ilo.val⟩ : ℂ)‖ ≤
          row1.hi.val * col1.hi.val + row2.hi.val * col2.hi.val +
            (2 : ℝ) ^ (-105 : ℤ) * complexMagExact b.hi.val b.ihi.val + b.rad.val)

def BallNode.WidenAll (M : ArithModel) (keepLow : Bool) {κ : Type} (firstCx : κ → Bool) (words : κ → LeafWords)
    (swap : BallNode κ → BallNode κ → Bool) : BallNode κ → Prop
  | .leaf _ _ => True
  | .const _ => True
  | .add a b => a.WidenAll M keepLow firstCx words swap ∧ b.WidenAll M keepLow firstCx words swap
  | .mul a b => a.WidenAll M keepLow firstCx words swap ∧ b.WidenAll M keepLow firstCx words swap
  | .neg a => a.WidenAll M keepLow firstCx words swap
  | .conj a => a.WidenAll M keepLow firstCx words swap
  | .re a => a.WidenAll M keepLow firstCx words swap
  | .im a => a.WidenAll M keepLow firstCx words swap
  | .inv a => a.WidenAll M keepLow firstCx words swap
  | .timesI a => a.WidenAll M keepLow firstCx words swap
  | .scale2 a _ => a.WidenAll M keepLow firstCx words swap
  | .toComplex a => a.WidenAll M keepLow firstCx words swap
  | .widen a r1 c1 r2 c2 X =>
      a.WidenAll M keepLow firstCx words swap ∧
      r1.WidenAll M keepLow firstCx words swap ∧ c1.WidenAll M keepLow firstCx words swap ∧
      r2.WidenAll M keepLow firstCx words swap ∧ c2.WidenAll M keepLow firstCx words swap ∧
      WidenPre (a.eval M keepLow firstCx words swap) (r1.eval M keepLow firstCx words swap).toReal
        (c1.eval M keepLow firstCx words swap).toReal (r2.eval M keepLow firstCx words swap).toReal
        (c2.eval M keepLow firstCx words swap).toReal X

def outputTriple (len1 len2 e : ℕ) : ℕ × ℕ × ℕ := (e / len2 / len1, e / len2 % len1, e % len2)

def fusedBlocks (sums : Bool) (n : ℕ) : ℕ := min (if sums then 528 else 2 ^ 20) ((n + 127) / 128)

def threadElements (n blocks b x : ℕ) : List ℕ :=
  (List.range n).filter fun e => e / 128 % blocks = b ∧ e % 128 = x

def threadSum (M : ArithModel) (n blocks : ℕ) (y : ℕ → RealBall) (b x : ℕ) : RealBall :=
  (threadElements n blocks b x).foldl (fun acc e => ballAddRR M acc (y e)) ⟨float64Zero, float64Zero, float64Zero⟩

def warpSum (M : ArithModel) (acc : ℕ → RealBall) : RealBall :=
  ([16, 8, 4, 2, 1].foldl (fun (s : ℕ → RealBall) m lane => ballAddRR M (s lane) (s (Nat.xor lane m))) acc) 0

def partialSumRow (M : ArithModel) (n : ℕ) (y : ℕ → RealBall) (b : Fin (fusedBlocks true n)) (w : Fin 4) : RealBall :=
  warpSum M fun lane => threadSum M n (fusedBlocks true n) y b (32 * w + lane)

def sumEnclosure (M : ArithModel) (n : ℕ) (y : ℕ → RealBall) : Option (ℝ × ℝ) :=
  let row := fun p : Fin (fusedBlocks true n) × Fin 4 => partialSumRow M n y p.1 p.2
  if ∀ p, (row p).hi.IsFin ∧ (row p).lo.IsFin ∧ (row p).rad.IsFin then
    some (∑ p, ((row p).hi.val + (row p).lo.val), ∑ p, (row p).rad.val)
  else none

private lemma sizeCond_one_zero : SizeCond 1 0 0 :=
  ⟨RoundingBallsAux.isFloat64_one, RoundingBallsAux.isFloat64_zero, RoundingBallsAux.isFloat64_zero,
    le_rfl, Or.inl (by rw [abs_zero]; unfold u; positivity)⟩

example : KBall.Valid (.r (exactBall float64One)) (1 : ℂ) ∧
    KBall.WideValid (.r (exactBall float64One)) (1 : ℂ) := by
  have hv : ValidRealBall (exactBall float64One) 1 := ⟨le_rfl, sizeCond_one_zero, by simp⟩
  exact ⟨⟨rfl, hv⟩, ⟨rfl, wideValidReal_of_valid hv⟩⟩

example : KBall.Valid (.c ⟨float64One, float64Zero, float64One, float64Zero, float64Zero⟩) ⟨1, 1⟩ ∧
    KBall.WideValid (.c ⟨float64One, float64Zero, float64One, float64Zero, float64Zero⟩) ⟨1, 1⟩ := by
  have hv : ValidComplexBall ⟨float64One, float64Zero, float64One, float64Zero, float64Zero⟩ ⟨1, 1⟩ := by
    refine ⟨le_rfl, sizeCond_one_zero, sizeCond_one_zero, ?_⟩
    simp [partErrSq, float64One, float64Zero]
  exact ⟨hv, wideValidComplex_of_valid hv⟩

example : GuardIndices (fun i : Fin 2 => (i.val : ℤ) + 1) 3 true := by
  refine ⟨fun k => by dsimp only; exact ⟨by omega, by omega⟩, fun _ a b hab => ?_⟩
  dsimp only at hab; ext; omega

example : (BallNode.mul (.leaf true true) (.leaf false false)).LeafTypes id := ⟨rfl, rfl⟩

example : WidenPre (.r (exactBall float64One))
    (exactBall float64One) (exactBall float64One) (exactBall float64One) (exactBall float64One) 2 := by
  refine ⟨?_, ?_, rfl, ?_, ?_⟩
  · intro b hb v hv hhi
    have : b = exactBall float64One := by simpa using hb
    subst this
    have : v = 1 := Float64Val.finite.inj (hhi.symm.trans rfl)
    linarith
  · intro r hr hrad
    have : r = 0 := Float64Val.finite.inj (hrad.symm.trans rfl)
    linarith
  · intro h hh hhi
    have : h = 1 := Float64Val.finite.inj (hhi.symm.trans rfl)
    subst this
    exact ⟨0, RoundingBallsAux.isFloat64_zero, rfl, Or.inl (by rw [abs_zero]; unfold u; positivity)⟩
  · intro _ _ _ _ _ _
    have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ (-105 : ℤ) := by positivity
    simp only [exactBall, float64One, float64Zero, Float64Val.val]
    norm_num

example : WidenPre (.c ⟨float64One, float64Zero, float64One, float64Zero, float64Zero⟩)
    (exactBall float64One) (exactBall float64One) (exactBall float64One) (exactBall float64One) ⟨1, 2⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b hb v hv hhi
    have : b = exactBall float64One := by simpa using hb
    subst this
    have : v = 1 := Float64Val.finite.inj (hhi.symm.trans rfl)
    linarith
  · intro r hr hrad
    have : r = 0 := Float64Val.finite.inj (hrad.symm.trans rfl)
    linarith
  · intro p hp h hh hhi
    have : p = (float64One, float64Zero) := by simpa using hp
    subst this
    have : h = 1 := Float64Val.finite.inj (hhi.symm.trans rfl)
    subst this
    exact ⟨0, RoundingBallsAux.isFloat64_zero, rfl, Or.inl (by rw [abs_zero]; unfold u; positivity)⟩
  · intro _ _ _ _ _ _ _
    have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ (-105 : ℤ) * complexMagExact 1 1 :=
      mul_nonneg (by positivity) (by unfold complexMagExact; positivity)
    have hnorm : ‖((⟨1, 2⟩ : ℂ) - (⟨1 + 0, 1 + 0⟩ : ℂ))‖ = 1 := by
      have : ((⟨1, 2⟩ : ℂ) - (⟨1 + 0, 1 + 0⟩ : ℂ)) = Complex.I := by
        apply Complex.ext <;> norm_num
      rw [this, Complex.norm_I]
    simp only [exactBall, float64One, float64Zero, Float64Val.val]
    rw [hnorm]; linarith

example (M : ArithModel) (keepLow : Bool) (swap : BallNode ℕ → BallNode ℕ → Bool) :
    (BallNode.widen (.leaf 0 false) (.leaf 0 false) (.leaf 0 false) (.leaf 0 false) (.leaf 0 false) 2).WidenAll
      M keepLow (fun _ => false) (fun _ => KBall.words (.r (exactBall float64One))) swap := by
  refine ⟨trivial, trivial, trivial, trivial, trivial, ?_⟩
  simp only [BallNode.eval, loadLeaf_words.1, KBall.toReal]
  refine ⟨?_, ?_, rfl, ?_, ?_⟩
  · intro b hb v hv hhi
    have : b = exactBall float64One := by simpa using hb
    subst this
    have : v = 1 := Float64Val.finite.inj (hhi.symm.trans rfl)
    linarith
  · intro r hr hrad
    have : r = 0 := Float64Val.finite.inj (hrad.symm.trans rfl)
    linarith
  · intro h hh hhi
    have : h = 1 := Float64Val.finite.inj (hhi.symm.trans rfl)
    subst this
    exact ⟨0, RoundingBallsAux.isFloat64_zero, rfl, Or.inl (by rw [abs_zero]; unfold u; positivity)⟩
  · intro _ _ _ _ _ _
    have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ (-105 : ℤ) := by positivity
    simp only [exactBall, float64One, float64Zero, Float64Val.val]
    norm_num

example : threadElements 600 3 1 5 = [133, 517] := by
  have hp : (threadElements 600 3 1 5).Pairwise (· < ·) :=
    (List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
      simp only [List.getElem_range]; exact hij).filter _
  have hm : ∀ e, e ∈ threadElements 600 3 1 5 ↔ e = 133 ∨ e = 517 := by
    intro e
    simp only [threadElements, List.mem_filter, List.mem_range, decide_eq_true_eq]
    omega
  rcases h : threadElements 600 3 1 5 with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · have h1 := (hm 133).mpr (Or.inl rfl); simp [h] at h1
  · have h1 := (hm 133).mpr (Or.inl rfl); have h2 := (hm 517).mpr (Or.inr rfl)
    simp [h] at h1 h2; omega
  · rw [h] at hp
    have hab : a < b := (List.pairwise_cons.mp hp).1 b (by simp)
    have ha := (hm a).mp (by simp [h]); have hb := (hm b).mp (by simp [h])
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | rfl | omega
  · rw [h] at hp
    have h1 := List.pairwise_cons.mp hp
    have h2 := List.pairwise_cons.mp h1.2
    have hab : a < b := h1.1 b (by simp); have hbc : b < c := h2.1 c (by simp)
    have ha := (hm a).mp (by simp [h]); have hb := (hm b).mp (by simp [h])
    have hc := (hm c).mp (by simp [h])
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> omega

example : outputTriple 5 7 42 = (1, 1, 0) := by decide

example : fusedBlocks true 1000 = 8 := by decide

example (M : ArithModel) (y : ℕ → RealBall) : sumEnclosure M 0 y = some (0, 0) := by
  have hb : fusedBlocks true 0 = 0 := by decide
  have : IsEmpty (Fin (fusedBlocks true 0) × Fin 4) :=
    ⟨fun p => Nat.not_lt_zero _ (lt_of_lt_of_eq p.1.isLt hb)⟩
  simp [sumEnclosure, Finset.univ_eq_empty]

end

end Rnd1b

end NSOrbit
