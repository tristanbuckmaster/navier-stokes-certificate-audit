import Audit.Common.GapPartsLeaf
import Audit.Common.GapGatherLoop
import Audit.Common.GapDenseMeets

/-!
# A packed plain leaf: `PlainLeaf` from the report alone, and its real diagonal

`GapPartsLeaf.lean` asks `PlainLeaf`, with the facts on the words and their exactness as fields, and says nothing of the
diagonal in a complex run. Here, for a leaf with the words of `add_lower` (`gap_gather.Plain`):
* `plainLeaf_of_good`: `PlainLeaf` from "`add_lower` reports nothing" and facts of the call;
* `plain_diag`: the imaginary words that `add_lower` forms on the diagonal of the leaf are 0;
* `packLeaf.real_diag`: then the packed form has a real diagonal, if the rescaling of `pack_form` keeps imaginary words
  0 (`gap_gather.rescale_imzero` for the model `rescale`). With `packLeaf.spec` this is what
  `gap_gather.StoredFacts.diagN` asks of such a form.

Not here: that the models are the program.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace elimination.gap_parts

open elimination.numeric elimination.front_represents
open elimination.kernels.factor (add_lower)
open elimination.factor (ImZero)
open elimination.gap_gather (Plain plainSource)

/-- **`PlainLeaf` from the report alone.** `words` and `exact` follow from `good`, "`add_lower` reports nothing"
(`add_lower.contract`, `leafSource_exact`; the program reads the fault word, `Assumptions.md`, section 8, N27 (e)). `sorted`, `order`:
`numeric.py` 293 and `symbolic.py` 48. `small`: memory. -/
theorem plainLeaf_of_good (M : ArithModel) (cx : Bool) (κ : Kind) (q : Plain κ) (v : Fin q.m → ℕ) (p : ℕ → ℤ)
    (sorted : StrictMono v) (order : ∃ σ : Equiv.Perm (Fin q.m), v = q.lids ∘ σ)
    (good : ∀ a b, b ≤ a → ¬ (add_lower M (-p (place v (q.lids a)) - p (place v (q.lids b)))
      (decide (place v (q.lids a) < place v (q.lids b))) (decide (a = b)) (q.x0 a b) (q.y0 a b)
      (fun _ => float64Zero) (fun _ => float64Zero) float64Zero float64Zero).bad)
    (small : q.m * (cx.toNat + 1) < 2 ^ 53) : PlainLeaf cx (plainSource M κ v p q) v p := by
  refine ⟨sorted, order, leafSource_exact M κ v p q.lids q.x0 q.y0 good, rfl, fun a b ba => ?_, small⟩
  obtain ⟨le, w⟩ := elimination.gap_gather.plain_words M (q.x0 a b) (q.y0 a b) _ _ _ (good a b ba) _ rfl
  refine ⟨fun c => ⟨(w c).1, (w c).2.1, (w c).2.2.1⟩,
    Or.inr ⟨max (-p (place v (q.lids a)) - p (place v (q.lids b))) 0 - 1074, by omega, by omega,
      fun y hy c => ?_⟩⟩
  rw [List.nil_append, List.mem_singleton] at hy
  subst hy
  exact ⟨(w c).2.2.2.2.1, (w c).2.2.2.2.2.1, (w c).2.2.2.1⟩

/-- The imaginary words of the diagonal pairs that `add_lower` forms are 0. -/
theorem plain_diag (M : ArithModel) (κ : Kind) (q : Plain κ) (v : Fin q.m → ℕ) (p : ℕ → ℤ)
    (good : ∀ a b, b ≤ a → ¬ (add_lower M (-p (place v (q.lids a)) - p (place v (q.lids b)))
      (decide (place v (q.lids a) < place v (q.lids b))) (decide (a = b)) (q.x0 a b) (q.y0 a b)
      (fun _ => float64Zero) (fun _ => float64Zero) float64Zero float64Zero).bad)
    (a : Fin q.m) (c : Fin (eliminate_fronts.parts κ)) (c1 : (c : ℕ) = 1) :
    entry (plainSource M κ v p q) v a a c = (float64Zero, float64Zero) := by
  obtain ⟨-, w⟩ := elimination.gap_gather.plain_words M (q.x0 a a) (q.y0 a a) _ _ _ (good a a le_rfl) _ rfl
  exact (w c).2.2.2.2.2.2 (decide_eq_true rfl) c1

/-- **A packed plain leaf has a real diagonal.** `diag`: `plain_diag`. `keeps`: `gap_gather.rescale_imzero`. -/
theorem packLeaf.real_diag (M : ArithModel) (cx : Bool) {κ : Kind} (t : Source κ) (v : Fin t.n → ℕ) (p : ℕ → ℤ)
    (leaf : PlainLeaf cx t v p)
    (diag : ∀ a (c : Fin (eliminate_fronts.parts κ)), (c : ℕ) = 1 → entry t v a a c = (float64Zero, float64Zero))
    (rescale : PairMat κ t.n t.n → Prog ((Fin t.n → ℤ) × PairMat κ t.n t.n))
    (keeps : ∀ H, ∀ r ∈ rescale H, ∀ i, ImZero (H i i) → ImZero (r.2 i i))
    (F : Cells.StoredForm t.n) (out : F ∈ packLeaf M cx t v p rescale) : ∀ a, (F.N a a).2 = 0 := by
  obtain ⟨T, hT, hF⟩ := out
  obtain ⟨⟨d, H'⟩, hr, N, hN, ef⟩ := hF
  obtain rfl : F = _ := ef
  intro a
  have lies : Lies v t.toPart := by
    obtain ⟨σ, hσ⟩ := leaf.order
    have back : ∀ a, v (σ.symm a) = t.ids a := fun a => by
      rw [hσ, Function.comp_apply, Equiv.apply_symm_apply]
    refine ⟨fun a b e => ?_, fun a => ⟨σ.symm a, back a⟩⟩
    exact σ.symm.injective (leaf.sorted.injective (by rw [back, back, e]))
  have inj := (pos_good leaf.sorted lies).1
  have none : forms v [t] = [] := by
    unfold forms
    rw [List.filterMap_cons_none (by rw [leaf.plain]; rfl)]
    rfl
  set g := gathered v [t] p (fun _ => float64Zero) 0 with hg
  have asm : T ∈ eliminate_fronts.assemble M t.n g.adds g.forms g.p := by
    have e : g.forms = [] := none
    rw [e]
    exact hT
  have only : ∀ i, ∀ x ∈ g.adds i i, ∀ c : Fin (eliminate_fronts.parts κ), (c : ℕ) ≠ 0 →
      x c = (float64Zero, float64Zero) := by
    intro i x hx c c0
    change x ∈ adds v [t] i i at hx
    unfold adds at hx
    rw [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
    obtain ⟨y, -, hy⟩ := List.mem_flatMap.1 hx
    obtain ⟨z, -, hz⟩ := List.mem_filterMap.1 hy
    split_ifs at hz with h
    have yz : y = z := inj (by omega)
    subst yz
    have c1 : (c : ℕ) = 1 := by
      have : (c : ℕ) < eliminate_fronts.parts κ := c.isLt
      have : eliminate_fronts.parts κ ≤ 2 := by cases κ <;> decide
      omega
    rw [← Option.some.inj hz]
    exact diag y c c1
  have im : ImZero (eliminate_fronts.word (T a a)) :=
    Common.GapDense.assemble_imzero M t.n g only T asm a
  have h := hN a a
  dsimp only at h
  rw [if_pos le_rfl] at h
  exact (elimination.gap_gather.pack_pair_fin M (H' a a) (N a a) h).2.1 (keeps _ _ hr a im)

/-- The rescaling model of `pack_form` keeps imaginary words 0, so `keeps` holds for it. -/
theorem keeps_rescale (M : ArithModel) {κ : Kind} {m : ℕ}
    (propose : PairMat κ m m → Prog (Fin 8 → Fin m → Fin 1025)) :
    ∀ H, ∀ r ∈ elimination.gap_gather.rescale M propose H, ∀ i, ImZero (H i i) → ImZero (r.2 i i) :=
  fun H r h i im => elimination.gap_gather.rescale_imzero M propose H r h i im

end elimination.gap_parts

#print axioms elimination.gap_parts.plainLeaf_of_good
#print axioms elimination.gap_parts.packLeaf.real_diag
