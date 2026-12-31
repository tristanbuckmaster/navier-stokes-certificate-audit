import Mathlib.Data.Set.Lattice
import Mathlib.Tactic.Common

/-!
# A call as the set of its possible results

A function of the program is not always a function in the mathematical sense: the order of a sum is not
fixed, and a failed test ends the call. So a call is modelled by the set of all results that it may return.
Several elements: the documents leave the result open. No element: a test stopped the call.

A theorem "every `r ∈ p` has the property `P`" says nothing if `p` is empty. So every definition made with
`Prog` gets a lemma that a result exists; the lemmas `exists_...` below help to prove it.
-/

/-- The set of all results that a call may return. -/
def Prog (α : Type) : Type := Set α

namespace Prog

variable {α β : Type}

/-- `r ∈ p`: the call `p` may return `r`. -/
instance : Membership α (Prog α) := ⟨fun p r => Set.Mem p r⟩

/-- Any value with the property `P`. -/
def any (P : α → Prop) : Prog α := {r | P r}

/-- `pure a` returns `a`; `do let a ← p; f a` runs `p` and then `f` on its result. -/
instance : Monad Prog where
  pure a := any (· = a)
  bind p f := any fun b => ∃ a, a ∈ p ∧ b ∈ f a

/-- A test: the call ends without a result if `P` is false. -/
def require (P : Prop) : Prog Unit := any fun _ => P

/-- One call for every index, independent of each other (the entries of an array). -/
def each {ι : Type} {β : ι → Type} (f : ∀ i, Prog (β i)) : Prog (∀ i, β i) := any fun g => ∀ i, g i ∈ f i

@[simp] theorem mem_any {P : α → Prop} {r : α} : r ∈ any P ↔ P r := Iff.rfl
@[simp] theorem mem_pure {a r : α} : r ∈ (pure a : Prog α) ↔ r = a := Iff.rfl
@[simp] theorem mem_bind {p : Prog α} {f : α → Prog β} {r : β} : r ∈ (p >>= f) ↔ ∃ a, a ∈ p ∧ r ∈ f a := Iff.rfl
@[simp] theorem mem_require {P : Prop} {r : Unit} : r ∈ require P ↔ P := Iff.rfl
@[simp] theorem mem_each {ι : Type} {β : ι → Type} {f : ∀ i, Prog (β i)} {g : ∀ i, β i} :
    g ∈ each f ↔ ∀ i, g i ∈ f i := Iff.rfl

/-! ### A result exists -/

theorem exists_pure (a : α) : ∃ r, r ∈ (pure a : Prog α) := ⟨a, rfl⟩

theorem exists_require {P : Prop} (h : P) : ∃ r, r ∈ require P := ⟨(), h⟩

/-- `p` has a result, and `f` has one for each result of `p`. -/
theorem exists_bind {p : Prog α} {f : α → Prog β} (hp : ∃ a, a ∈ p) (hf : ∀ a ∈ p, ∃ b, b ∈ f a) :
    ∃ b, b ∈ (p >>= f) := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hf a ha
  exact ⟨b, a, ha, hb⟩

theorem exists_each {ι : Type} {β : ι → Type} {f : ∀ i, Prog (β i)} (h : ∀ i, ∃ r, r ∈ f i) :
    ∃ g, g ∈ each f := ⟨fun i => (h i).choose, fun i => (h i).choose_spec⟩

/-! ### Loops -/

/-- Loop rule: a property that holds at the start and is kept by each step holds at the end. -/
theorem foldlM_inv {σ : Type} {f : σ → α → Prog σ} (I : List α → σ → Prop) :
    ∀ (l : List α) (s r : σ), (∀ l₁ x l₂ t t', l = l₁ ++ x :: l₂ → I l₁ t → t' ∈ f t x → I (l₁ ++ [x]) t') →
      I [] s → r ∈ l.foldlM f s → I l r := by
  intro l
  induction l generalizing I with
  | nil => intro s r _ h0 hr; exact (mem_pure.1 hr) ▸ h0
  | cons x l ih =>
    intro s r hstep h0 hr
    obtain ⟨t, ht, hr⟩ := mem_bind.1 (by simpa [List.foldlM_cons] using hr)
    refine ih (fun l₁ => I (x :: l₁)) t r ?_ ?_ hr
    · intro l₁ y l₂ a b hl ha hb
      exact hstep (x :: l₁) y l₂ a b (by rw [hl]; rfl) ha hb
    · exact hstep [] x l s t rfl h0 ht

end Prog
