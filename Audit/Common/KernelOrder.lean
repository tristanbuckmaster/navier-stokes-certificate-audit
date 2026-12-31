import Audit.Common.BallExpr

/-!
# The order in which a generated kernel takes the two operands

`FusedKernel.__init__` (`arith/balls.py:561-562`) sorts the two operands of each addition and multiplication by their
names. `pair_prod` and `product_radius` are not symmetric in rounding, so the ball that the kernel computes need not be
the ball of the formula in the order in which it is written.

Here, for every formula `BallExpr`:
* `BallExpr.Reordered s t`: `t` has the operations of `s` with operands exchanged at any of the additions and
  multiplications, and sums of three bracketed either way. The tree that the kernel computes is such a `t`: it only exchanges operands.
* `BallExpr.Reordered.denotes`, `BallExpr.Reordered.encloses`: `t` has the exact value of `s`, so its balls enclose it.

For formulas that are written as Lean functions of balls, not as trees:
* `BallOf.addSwap`, `BallOf.mulSwap`: the operation with the two operands exchanged, for every pair of kinds;
* `AnyOrder.add`, `AnyOrder.mul`, ...: the set of the balls that a formula can give when each of its additions and
  multiplications may take its operands in either order.

The same for the one formula of `orbit/box.py` `cell_centre` is `orbit.box.cell_centre.Reordered`
(`Common/BoxCentreSamples.lean`).
-/

open NSOrbit NSOrbit.KitFloat Common
open arith.kernels.balls

/-! ### Trees -/

namespace BallExpr

/-- The same operations in another order: the two operands of an addition or multiplication exchanged, or a sum of three
terms bracketed the other way. -/
inductive Reordered {ι : Type} : {k k' : Kind} → BallExpr ι k → BallExpr ι k' → Prop
  | refl {k : Kind} (s : BallExpr ι k) : Reordered s s
  | symm {k k' : Kind} {s : BallExpr ι k} {t : BallExpr ι k'} : Reordered s t → Reordered t s
  | trans {k k' k'' : Kind} {s : BallExpr ι k} {t : BallExpr ι k'} {v : BallExpr ι k''} :
      Reordered s t → Reordered t v → Reordered s v
  | add {k₁ k₁' k₂ k₂' : Kind} {s : BallExpr ι k₁} {s' : BallExpr ι k₁'} {t : BallExpr ι k₂} {t' : BallExpr ι k₂'} :
      Reordered s s' → Reordered t t' → Reordered (.add s t) (.add s' t')
  | mul {k₁ k₁' k₂ k₂' : Kind} {s : BallExpr ι k₁} {s' : BallExpr ι k₁'} {t : BallExpr ι k₂} {t' : BallExpr ι k₂'} :
      Reordered s s' → Reordered t t' → Reordered (.mul s t) (.mul s' t')
  | neg {k k' : Kind} {s : BallExpr ι k} {s' : BallExpr ι k'} : Reordered s s' → Reordered (.neg s) (.neg s')
  | conj {k k' : Kind} {s : BallExpr ι k} {s' : BallExpr ι k'} : Reordered s s' → Reordered (.conj s) (.conj s')
  | re {k k' : Kind} {s : BallExpr ι k} {s' : BallExpr ι k'} : Reordered s s' → Reordered (.re s) (.re s')
  | im {s s' : BallExpr ι .complex} : Reordered s s' → Reordered (.im s) (.im s')
  | inv {s s' : BallExpr ι .real} : Reordered s s' → Reordered (.inv s) (.inv s')
  | timesI {k k' : Kind} {s : BallExpr ι k} {s' : BallExpr ι k'} :
      Reordered s s' → Reordered (.timesI s) (.timesI s')
  | toComplex {k k' : Kind} {s : BallExpr ι k} {s' : BallExpr ι k'} :
      Reordered s s' → Reordered (.toComplex s) (.toComplex s')
  | scale2 {k k' : Kind} (f : Float64Val) {s : BallExpr ι k} {s' : BallExpr ι k'} :
      Reordered s s' → Reordered (.scale2 f s) (.scale2 f s')
  | add_comm {k₁ k₂ : Kind} (s : BallExpr ι k₁) (t : BallExpr ι k₂) : Reordered (.add s t) (.add t s)
  | mul_comm {k₁ k₂ : Kind} (s : BallExpr ι k₁) (t : BallExpr ι k₂) : Reordered (.mul s t) (.mul t s)
  | add_assoc {k₁ k₂ k₃ : Kind} (s : BallExpr ι k₁) (t : BallExpr ι k₂) (v : BallExpr ι k₃) :
      Reordered (.add (.add s t) v) (.add s (.add t v))

/-- A reordered tree has the same exact value. -/
theorem Reordered.denotes {ι : Type} {k k' : Kind} {s : BallExpr ι k} {t : BallExpr ι k'} (h : Reordered s t) :
    ∀ X : ι → ℂ, (s.Proper ∧ s.Denotes X) ↔ (t.Proper ∧ t.Denotes X) := by
  induction h with
  | refl s => exact fun _ => Iff.rfl
  | symm _ ih => exact fun X => (ih X).symm
  | trans _ _ ih1 ih2 => exact fun X => (ih1 X).trans (ih2 X)
  | add _ _ ih1 ih2 =>
    intro X
    constructor
    · rintro ⟨⟨p1, p2⟩, Y, Z, a, b, e⟩
      have a' := (ih1 Y).1 ⟨p1, a⟩
      have b' := (ih2 Z).1 ⟨p2, b⟩
      exact ⟨⟨a'.1, b'.1⟩, Y, Z, a'.2, b'.2, e⟩
    · rintro ⟨⟨p1, p2⟩, Y, Z, a, b, e⟩
      have a' := (ih1 Y).2 ⟨p1, a⟩
      have b' := (ih2 Z).2 ⟨p2, b⟩
      exact ⟨⟨a'.1, b'.1⟩, Y, Z, a'.2, b'.2, e⟩
  | mul _ _ ih1 ih2 =>
    intro X
    constructor
    · rintro ⟨⟨p1, p2⟩, Y, Z, a, b, e⟩
      have a' := (ih1 Y).1 ⟨p1, a⟩
      have b' := (ih2 Z).1 ⟨p2, b⟩
      exact ⟨⟨a'.1, b'.1⟩, Y, Z, a'.2, b'.2, e⟩
    · rintro ⟨⟨p1, p2⟩, Y, Z, a, b, e⟩
      have a' := (ih1 Y).2 ⟨p1, a⟩
      have b' := (ih2 Z).2 ⟨p2, b⟩
      exact ⟨⟨a'.1, b'.1⟩, Y, Z, a'.2, b'.2, e⟩
  | neg _ ih =>
    intro X
    constructor
    · rintro ⟨p, Y, a, e⟩
      have a' := (ih Y).1 ⟨p, a⟩
      exact ⟨a'.1, Y, a'.2, e⟩
    · rintro ⟨p, Y, a, e⟩
      have a' := (ih Y).2 ⟨p, a⟩
      exact ⟨a'.1, Y, a'.2, e⟩
  | conj _ ih =>
    intro X
    constructor
    · rintro ⟨p, Y, a, e⟩
      have a' := (ih Y).1 ⟨p, a⟩
      exact ⟨a'.1, Y, a'.2, e⟩
    · rintro ⟨p, Y, a, e⟩
      have a' := (ih Y).2 ⟨p, a⟩
      exact ⟨a'.1, Y, a'.2, e⟩
  | re _ ih =>
    intro X
    constructor
    · rintro ⟨p, Y, a, e⟩
      have a' := (ih Y).1 ⟨p, a⟩
      exact ⟨a'.1, Y, a'.2, e⟩
    · rintro ⟨p, Y, a, e⟩
      have a' := (ih Y).2 ⟨p, a⟩
      exact ⟨a'.1, Y, a'.2, e⟩
  | im _ ih =>
    intro X
    constructor
    · rintro ⟨p, Y, a, e⟩
      have a' := (ih Y).1 ⟨p, a⟩
      exact ⟨a'.1, Y, a'.2, e⟩
    · rintro ⟨p, Y, a, e⟩
      have a' := (ih Y).2 ⟨p, a⟩
      exact ⟨a'.1, Y, a'.2, e⟩
  | inv _ ih =>
    intro X
    constructor
    · rintro ⟨p, Y, a, e⟩
      have a' := (ih Y).1 ⟨p, a⟩
      exact ⟨a'.1, Y, a'.2, e⟩
    · rintro ⟨p, Y, a, e⟩
      have a' := (ih Y).2 ⟨p, a⟩
      exact ⟨a'.1, Y, a'.2, e⟩
  | timesI _ ih =>
    intro X
    constructor
    · rintro ⟨p, Y, a, e⟩
      have a' := (ih Y).1 ⟨p, a⟩
      exact ⟨a'.1, Y, a'.2, e⟩
    · rintro ⟨p, Y, a, e⟩
      have a' := (ih Y).2 ⟨p, a⟩
      exact ⟨a'.1, Y, a'.2, e⟩
  | toComplex _ ih => exact fun X => ih X
  | scale2 f _ ih =>
    intro X
    constructor
    · rintro ⟨⟨pf, p⟩, Y, a, e⟩
      have a' := (ih Y).1 ⟨p, a⟩
      exact ⟨⟨pf, a'.1⟩, Y, a'.2, e⟩
    · rintro ⟨⟨pf, p⟩, Y, a, e⟩
      have a' := (ih Y).2 ⟨p, a⟩
      exact ⟨⟨pf, a'.1⟩, Y, a'.2, e⟩
  | add_comm s t =>
    intro X
    constructor
    · rintro ⟨⟨p1, p2⟩, Y, Z, a, b, e⟩
      exact ⟨⟨p2, p1⟩, Z, Y, b, a, fun i => (e i).trans (_root_.add_comm _ _)⟩
    · rintro ⟨⟨p1, p2⟩, Y, Z, a, b, e⟩
      exact ⟨⟨p2, p1⟩, Z, Y, b, a, fun i => (e i).trans (_root_.add_comm _ _)⟩
  | mul_comm s t =>
    intro X
    constructor
    · rintro ⟨⟨p1, p2⟩, Y, Z, a, b, e⟩
      exact ⟨⟨p2, p1⟩, Z, Y, b, a, fun i => (e i).trans (_root_.mul_comm _ _)⟩
    · rintro ⟨⟨p1, p2⟩, Y, Z, a, b, e⟩
      exact ⟨⟨p2, p1⟩, Z, Y, b, a, fun i => (e i).trans (_root_.mul_comm _ _)⟩
  | add_assoc s t v =>
    intro X
    constructor
    · rintro ⟨⟨⟨p1, p2⟩, p3⟩, Y, Z, ⟨V, W, a, b, e'⟩, c, e⟩
      exact ⟨⟨p1, p2, p3⟩, V, fun i => W i + Z i, a, ⟨W, Z, b, c, fun _ => rfl⟩,
        fun i => by rw [e i, e' i, _root_.add_assoc]⟩
    · rintro ⟨⟨p1, p2, p3⟩, Y, Z, a, ⟨V, W, b, c, e'⟩, e⟩
      exact ⟨⟨⟨p1, p2⟩, p3⟩, fun i => Y i + V i, W, ⟨Y, V, a, b, fun _ => rfl⟩, c,
        fun i => by rw [e i, e' i, _root_.add_assoc]⟩

/-- The balls of a reordered tree enclose the exact values of the formula. -/
theorem Reordered.encloses (M : ArithModel) (keepLow : Bool) {ι : Type} {k k' : Kind} {s : BallExpr ι k}
    {t : BallExpr ι k'} (h : Reordered s t) {X : ι → ℂ} (proper : s.Proper) (d : s.Denotes X) :
    (t.eval M keepLow).Encloses X :=
  have m := (h.denotes X).1 ⟨proper, d⟩
  t.eval_encloses M keepLow m.1 m.2

end BallExpr

/-! ### The operations with the operands exchanged -/

namespace BallOf

/-- `ball_add` with the two operands in the other order. -/
noncomputable def addSwap (M : ArithModel) : {k₁ k₂ : Kind} → BallOf k₁ → BallOf k₂ → BallOf (Kind.join k₁ k₂)
  | .real, .real, a, b => ball_add_RR M b a
  | .real, .complex, a, b => ball_add_CR M b a
  | .complex, .real, a, b => ball_add_RC M b a
  | .complex, .complex, a, b => ball_add_CC M b a

/-- `ball_mul` with the two operands in the other order. -/
noncomputable def mulSwap (M : ArithModel) : {k₁ k₂ : Kind} → BallOf k₁ → BallOf k₂ → BallOf (Kind.join k₁ k₂)
  | .real, .real, a, b => ball_mul_RR M b a
  | .real, .complex, a, b => ball_mul_CR M b a
  | .complex, .real, a, b => ball_mul_RC M b a
  | .complex, .complex, a, b => ball_mul_CC M b a

end BallOf

/-! ### Every order at once -/

namespace AnyOrder

/-- The sums of a ball of `S` and a ball of `T`, in either order. -/
def add (M : ArithModel) {k₁ k₂ : Kind} (S : Set (BallOf k₁)) (T : Set (BallOf k₂)) :
    Set (BallOf (Kind.join k₁ k₂)) :=
  {r | ∃ a ∈ S, ∃ b ∈ T, r = BallOf.add M a b ∨ r = BallOf.addSwap M a b}

/-- The products, in either order. -/
def mul (M : ArithModel) {k₁ k₂ : Kind} (S : Set (BallOf k₁)) (T : Set (BallOf k₂)) :
    Set (BallOf (Kind.join k₁ k₂)) :=
  {r | ∃ a ∈ S, ∃ b ∈ T, r = BallOf.mul M a b ∨ r = BallOf.mulSwap M a b}

def neg {k : Kind} (S : Set (BallOf k)) : Set (BallOf k) := BallOf.neg '' S

def timesI {k : Kind} (S : Set (BallOf k)) : Set (BallOf .complex) := BallOf.timesI '' S

def scale2 (M : ArithModel) (keepLow : Bool) (f : Float64Val) {k : Kind} (S : Set (BallOf k)) : Set (BallOf k) :=
  BallOf.scale2 M keepLow f '' S

def inv (M : ArithModel) (S : Set (BallOf .real)) : Set (BallOf .real) :=
  (fun a : RealBall => (ball_inv M a : BallOf .real)) '' (S : Set RealBall)

/-! The formula in the written order is one of them. -/

lemma add_mem {M : ArithModel} {k₁ k₂ : Kind} {S : Set (BallOf k₁)} {T : Set (BallOf k₂)} {a : BallOf k₁}
    {b : BallOf k₂} (ha : a ∈ S) (hb : b ∈ T) : BallOf.add M a b ∈ add M S T :=
  ⟨a, ha, b, hb, Or.inl rfl⟩

lemma mul_mem {M : ArithModel} {k₁ k₂ : Kind} {S : Set (BallOf k₁)} {T : Set (BallOf k₂)} {a : BallOf k₁}
    {b : BallOf k₂} (ha : a ∈ S) (hb : b ∈ T) : BallOf.mul M a b ∈ mul M S T :=
  ⟨a, ha, b, hb, Or.inl rfl⟩

lemma neg_mem {k : Kind} {S : Set (BallOf k)} {a : BallOf k} (ha : a ∈ S) : BallOf.neg a ∈ neg S := ⟨a, ha, rfl⟩

lemma timesI_mem {k : Kind} {S : Set (BallOf k)} {a : BallOf k} (ha : a ∈ S) : BallOf.timesI a ∈ timesI S :=
  ⟨a, ha, rfl⟩

lemma scale2_mem {M : ArithModel} {keepLow : Bool} {f : Float64Val} {k : Kind} {S : Set (BallOf k)} {a : BallOf k}
    (ha : a ∈ S) : BallOf.scale2 M keepLow f a ∈ scale2 M keepLow f S := ⟨a, ha, rfl⟩

lemma inv_mem {M : ArithModel} {S : Set (BallOf .real)} {a : RealBall} (ha : (a : BallOf .real) ∈ S) :
    (ball_inv M a : BallOf .real) ∈ inv M S := ⟨a, ha, rfl⟩

end AnyOrder
