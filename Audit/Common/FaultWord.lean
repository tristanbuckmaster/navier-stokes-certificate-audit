import Mathlib.Data.BitVec

/-!
# The fault word on the card

A kernel that notices a failure sets a bit in one word on the card. The program reads the word much later. A call that
starts such kernels returns, in Lean, also its *mark*: "a bit was set during this call". `mark_of_pass` is the bridge
from the test to the mark: the word is 0 at the test, and nothing has cleared it since the call; then the call has no mark.

It holds for work on one stream, where all changes of the word stand in one order. The page of the caller must show this,
and must show that no step between the call and the test clears the word.
-/

namespace FaultWord

/-- One change of the word: a kernel (or the program) sets bits, or the program puts the word back to 0. -/
inductive Change
  | set (bits : BitVec 32)
  | clear

/-- The word after one change. -/
def apply (word : BitVec 32) : Change → BitVec 32
  | .set bits => word ||| bits
  | .clear => 0

/-- The word after a list of changes, in their order. -/
def after (word : BitVec 32) (changes : List Change) : BitVec 32 := changes.foldl apply word

/-- The mark of a call: one of its changes set a bit. -/
def Mark (call : List Change) : Prop := ∃ bits, .set bits ∈ call ∧ bits ≠ 0

private theorem zero_of_after {l : List Change} : ∀ {word : BitVec 32}, .clear ∉ l → after word l = 0 →
    word = 0 ∧ ∀ bits, .set bits ∈ l → bits = 0 := by
  induction l with
  | nil => intro word _ h; exact ⟨h, by simp⟩
  | cons c l ih =>
    intro word hc h
    obtain ⟨h1, h2⟩ := ih (fun h' => hc (List.mem_cons_of_mem _ h')) (word := apply word c) h
    cases c with
    | clear => exact absurd List.mem_cons_self hc
    | set b =>
      obtain ⟨h3, h4⟩ : word = 0 ∧ b = 0 := BitVec.or_eq_zero_iff.1 h1
      refine ⟨h3, fun bits hb => ?_⟩
      rcases List.mem_cons.1 hb with h5 | h5
      · cases h5; exact h4
      · exact h2 bits h5

/-- The word passes the test after the changes `before`, those of the call, and `later`. If neither the call nor anything
later cleared the word, no bit was set during the call. -/
theorem mark_of_pass {start : BitVec 32} {before call later : List Change} (call_keeps : .clear ∉ call)
    (later_keeps : .clear ∉ later) (pass : after start (before ++ call ++ later) = 0) : ¬ Mark call := by
  rintro ⟨bits, h1, h2⟩
  rw [List.append_assoc, after, List.foldl_append] at pass
  exact h2 ((zero_of_after (by simp [call_keeps, later_keeps]) pass).2 bits (by simp [h1]))

end FaultWord

#print axioms FaultWord.mark_of_pass
