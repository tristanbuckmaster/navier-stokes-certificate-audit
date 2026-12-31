import Audit.Common.Float

/-!
# The list of fronts is a forest in the right order

`ForestOfFronts.fronts_forest`: what the accept conditions of `check_elimination_order` (`assembly/index_checks.py`)
say about the lists of children and leaves. It gives `some_front`, `earlier`, `once` of `eliminate_fronts.contract`.
-/

open NSOrbit NSOrbit.KitFloat

namespace ForestOfFronts

/-- A part of a front is `Sum.inl i` (leaf number `i`) or `Sum.inr i` (front number `i`). -/
def children (parts : ℕ → List (ℕ ⊕ ℕ)) (f : ℕ) : List ℕ := (parts f).filterMap Sum.getRight?

/-- The leaves among the parts of front `f`. -/
def leaves (parts : ℕ → List (ℕ ⊕ ℕ)) (f : ℕ) : List ℕ := (parts f).filterMap Sum.getLeft?

private lemma mem_children {parts : ℕ → List (ℕ ⊕ ℕ)} {f i : ℕ} : i ∈ children parts f ↔ Sum.inr i ∈ parts f := by
  unfold children
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, e⟩
    cases a with
    | inl a => cases e
    | inr a => cases e; exact ha
  · exact fun h => ⟨_, h, rfl⟩

private lemma mem_leaves {parts : ℕ → List (ℕ ⊕ ℕ)} {f i : ℕ} : i ∈ leaves parts f ↔ Sum.inl i ∈ parts f := by
  unfold leaves
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, e⟩
    cases a with
    | inl a => cases e; exact ha
    | inr a => cases e
  · exact fun h => ⟨_, h, rfl⟩

/-- **`check_elimination_order`, the tree.** `N` fronts, `L` leaves. The hypotheses are its tests: `child` is
`require(i < f)` (line with `tag == "front"`); `leaf_in` says that the index of `leaf_used[i]` exists (a negative index
of the program means the leaf that it reaches); `leaf_once` is `leaf_used == 1`; `front_once` is
`front_used[:-1] == 1`; `root` is `front_used[-1] == 0`, whose read fails for an empty list. -/
theorem fronts_forest (N L : ℕ) (parts : ℕ → List (ℕ ⊕ ℕ))
    (child : ∀ f < N, ∀ i, Sum.inr i ∈ parts f → i < f)
    (leaf_in : ∀ f < N, ∀ i, Sum.inl i ∈ parts f → i < L)
    (leaf_once : ∀ i < L, ((List.range N).flatMap (leaves parts)).count i = 1)
    (front_once : ∀ i, i + 1 < N → ((List.range N).flatMap (children parts)).count i = 1)
    (root : ∃ r, r + 1 = N ∧ ((List.range N).flatMap (children parts)).count r = 0) :
    0 < N ∧ (∀ f < N, ∀ g ∈ children parts f, g < f) ∧
      ((List.range N).flatMap (children parts)).Perm (List.range (N - 1)) ∧
      ((List.range N).flatMap (leaves parts)).Perm (List.range L) := by
  obtain ⟨r, hr, r0⟩ := root
  have earlier : ∀ f < N, ∀ g ∈ children parts f, g < f := fun f hf g hg => child f hf g (mem_children.1 hg)
  refine ⟨by omega, earlier, ?_, ?_⟩
  · rw [List.perm_iff_count]
    intro a
    rw [List.count_range]
    split
    · exact front_once a (by omega)
    · by_cases h : a = r
      · rw [h]; exact r0
      · apply List.count_eq_zero_of_not_mem
        rw [List.mem_flatMap]
        rintro ⟨f, hf, hg⟩
        rw [List.mem_range] at hf
        have := earlier f hf a hg
        omega
  · rw [List.perm_iff_count]
    intro a
    rw [List.count_range]
    split
    · rename_i h
      exact leaf_once a h
    · apply List.count_eq_zero_of_not_mem
      rw [List.mem_flatMap]
      rintro ⟨f, hf, hg⟩
      rw [List.mem_range] at hf
      have := leaf_in f hf a (mem_leaves.1 hg)
      omega

/-- The hypotheses of `fronts_forest` can hold together: two fronts, two leaves. -/
example : ∃ parts : ℕ → List (ℕ ⊕ ℕ), (∀ f < 2, ∀ i, Sum.inr i ∈ parts f → i < f) ∧
    (∀ f < 2, ∀ i, Sum.inl i ∈ parts f → i < 2) ∧
    (∀ i < 2, ((List.range 2).flatMap (leaves parts)).count i = 1) ∧
    (∀ i, i + 1 < 2 → ((List.range 2).flatMap (children parts)).count i = 1) ∧
    (∃ r, r + 1 = 2 ∧ ((List.range 2).flatMap (children parts)).count r = 0) := by
  refine ⟨fun f => if f = 0 then [Sum.inl 0] else [Sum.inr 0, Sum.inl 1], ?_, ?_, ?_, ?_, ⟨1, rfl, rfl⟩⟩
  · intro f hf i hi
    interval_cases f <;> simp at hi
    omega
  · intro f hf i hi
    interval_cases f <;> simp at hi <;> omega
  · intro i hi
    interval_cases i <;> rfl
  · intro i hi
    obtain rfl : i = 0 := by omega
    rfl

end ForestOfFronts

#print axioms ForestOfFronts.fronts_forest
