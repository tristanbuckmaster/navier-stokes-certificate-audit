import Audit.Common.FrontRepresents

/-!
# `represents`: what is gathered, the words, and the contract of the loop

Second part of `Audit/Common/FrontRepresents.lean` (see there for what is modelled from the program).

`Source`: a part with the words that the kernels form for it and the stored losses. `adds`, `forms`, `gathered`: what
`assemble` gathers (`numeric.py:197-249`). `Exact`: the words stand for the entries of the part
(`Audit/Common/FrontRepresentsWords.lean` derives this from the kernel contracts). `contract`:
`eliminate_fronts.contract` with `represents` replaced by the plan of `symbolic_fronts`, `Gathers` and `Exact`.
-/

open NSOrbit NSOrbit.KitFloat Common
open scoped Matrix

namespace elimination.front_represents

open elimination.numeric
open Cells (qf herm)

/-! ## What is gathered: the words -/

/-- A part with what the program holds of it: `words a b mirrored`, the scaled pairs that `add_lower` or `unpack_rows`
forms for the entry `(a, b)`; `stored`, the losses of a stored form (`none`: a plain leaf). -/
structure Source (κ : Kind) extends Part where
  words : Fin n → Fin n → Bool → (Fin (eliminate_fronts.parts κ) → Float64Val × Float64Val)
  stored : Option (Fin n → Float64Val)

/-- **The words are exact**: each added pair stands for the entry of the part in the scale `p` of the front, conjugated
for a mirrored entry; the losses of the part are those that are stored. Suppliers: `leafSource_exact`,
`childSource_exact` (`Audit/Common/FrontRepresentsWords.lean`). -/
structure Exact {κ : Kind} {n : ℕ} (ids : Fin n → ℕ) (p : ℕ → ℤ) (t : Source κ) : Prop where
  words : ∀ a b, b ≤ a →
    (eliminate_fronts.word (t.words a b (decide (t.toPart.pos ids a < t.toPart.pos ids b)))).val
      = (if t.toPart.pos ids a < t.toPart.pos ids b then star (t.Z a b) else t.Z a b)
        * (2 : ℂ) ^ (t.e a - p (t.toPart.pos ids a)) * (2 : ℂ) ^ (t.e b - p (t.toPart.pos ids b))
  losses : ∀ a, t.loss a = t.stored.elim 0 fun s => (s a).val

/-- The pairs that the parts add to the front entry `(i, k)`, in the order of the parts. -/
noncomputable def adds {κ : Kind} {n : ℕ} (ids : Fin n → ℕ) (S : List (Source κ)) (i k : ℕ) :
    List (Fin (eliminate_fronts.parts κ) → Float64Val × Float64Val) :=
  S.flatMap fun t => (List.finRange t.n).flatMap fun a => (List.finRange t.n).filterMap fun b =>
    if b ≤ a ∧ max (t.toPart.pos ids a) (t.toPart.pos ids b) = i
        ∧ min (t.toPart.pos ids a) (t.toPart.pos ids b) = k then
      some (t.words a b (decide (t.toPart.pos ids a < t.toPart.pos ids b)))
    else none

/-- The loss and exponent of a stored form at the place `i`, if it has the unknown there. -/
def lossAt {m : ℕ} (pl : Fin m → ℕ) (s : Fin m → Float64Val) (e : Fin m → ℤ) (i : ℕ) : Option (Float64Val × ℤ) :=
  ((List.finRange m).find? fun a => decide (pl a = i)).map fun a => (s a, e a)

/-- The stored forms of a front with their losses at the places. -/
noncomputable def forms {κ : Kind} {n : ℕ} (ids : Fin n → ℕ) (S : List (Source κ)) :
    List (ℕ → Option (Float64Val × ℤ)) :=
  S.filterMap fun t => t.stored.map fun s => lossAt (t.toPart.pos ids) s t.e

/-- What `assemble` gathers for the front with unknowns `ids` from the parts `S` (`p`, `amax`, `N` are free here). -/
noncomputable def gathered {κ : Kind} {n : ℕ} (ids : Fin n → ℕ) (S : List (Source κ)) (p : ℕ → ℤ)
    (amax : ℕ → Float64Val) (N : ℕ) : eliminate_fronts.Gathered κ :=
  ⟨adds ids S, forms ids S, p, amax, N⟩

private lemma sum_filterMap_ite {α : Type} (l : List α) (P : α → Prop) [DecidablePred P] {β : Type} (g : α → β)
    (f : β → ℂ) :
    ((l.filterMap fun b => if P b then some (g b) else none).map f).sum
      = (l.map fun b => if P b then f (g b) else 0).sum := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.map_cons, List.sum_cons]
    by_cases h : P b
    · rw [List.filterMap_cons_some (by rw [if_pos h]), List.map_cons, List.sum_cons, ih, if_pos h]
    · rw [List.filterMap_cons_none (by rw [if_neg h]), ih, if_neg h, zero_add]

private lemma adds_sum {κ : Kind} {n : ℕ} (ids : Fin n → ℕ) (p : ℕ → ℤ) (S : List (Source κ))
    (exact : ∀ t ∈ S, Exact ids p t) (i k : ℕ) :
    ((adds ids S i k).map fun w => (eliminate_fronts.word w).val).sum
      = (S.map fun t => load ids p t.toPart i k).sum := by
  unfold adds
  rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
  unfold load
  rw [Function.comp_apply, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map, Fin.sum_univ_def]
  refine congrArg List.sum (List.map_congr_left fun a _ => ?_)
  rw [Function.comp_apply, sum_filterMap_ite, Fin.sum_univ_def]
  refine congrArg List.sum (List.map_congr_left fun b _ => ?_)
  split_ifs with h h'
  · rw [(exact t ht).words a b h.1, if_pos h']
  · rw [(exact t ht).words a b h.1, if_neg h']
  · rfl

private lemma lossAt_sum {m : ℕ} (pl : Fin m → ℕ) (inj : Function.Injective pl) (s : Fin m → Float64Val)
    (e : Fin m → ℤ) (i : ℕ) (q : ℤ) :
    (lossAt pl s e i).elim 0 (fun t => t.1.val * (4 : ℝ) ^ (t.2 - q))
      = ∑ a, if pl a = i then (s a).val * (4 : ℝ) ^ (e a - q) else 0 := by
  unfold lossAt
  cases h : (List.finRange m).find? fun a => decide (pl a = i) with
  | none =>
    rw [List.find?_eq_none] at h
    symm
    refine Finset.sum_eq_zero fun a _ => if_neg fun c => ?_
    exact h a (List.mem_finRange a) (decide_eq_true c)
  | some a =>
    have ha : pl a = i := by simpa using List.find?_some h
    rw [Finset.sum_eq_single a]
    · rw [if_pos ha]; rfl
    · exact fun b _ ne => if_neg fun c => ne (inj (c.trans ha.symm))
    · exact fun c => absurd (Finset.mem_univ _) c

private lemma forms_loss {κ : Kind} {n : ℕ} {ids : Fin n → ℕ} (sorted : StrictMono ids) (p : ℕ → ℤ)
    (S : List (Source κ)) (lies : ∀ t ∈ S, Lies ids t.toPart) (exact : ∀ t ∈ S, Exact ids p t) (i : ℕ) :
    exact_loss (forms ids S) p i = (S.map fun t => loadLoss ids p t.toPart i).sum := by
  induction S with
  | nil => simp [exact_loss, forms]
  | cons t S ih =>
    have rest := ih (fun s hs => lies s (List.mem_cons_of_mem _ hs)) (fun s hs => exact s (List.mem_cons_of_mem _ hs))
    have ex := (exact t List.mem_cons_self).losses
    have inj := (pos_good sorted (lies t List.mem_cons_self)).1
    rw [List.map_cons, List.sum_cons, ← rest]
    cases h : t.stored with
    | none =>
      have z : loadLoss ids p t.toPart i = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        have : t.loss a = 0 := by rw [ex a, h]; rfl
        rw [this, zero_mul, ite_self]
      have f : forms ids (t :: S) = forms ids S := by
        unfold forms
        rw [List.filterMap_cons_none (by rw [h]; rfl)]
      rw [z, zero_add, f]
    | some s =>
      have f : forms ids (t :: S) = lossAt (t.toPart.pos ids) s t.e :: forms ids S := by
        unfold forms
        rw [List.filterMap_cons_some (by rw [h]; rfl)]
      have z : loadLoss ids p t.toPart i
          = (lossAt (t.toPart.pos ids) s t.e i).elim 0 (fun v => v.1.val * (4 : ℝ) ^ (v.2 - p i)) := by
        rw [lossAt_sum _ inj]
        refine Finset.sum_congr rfl fun a _ => ?_
        have : t.loss a = (s a).val := by rw [ex a, h]; rfl
        rw [this]
      rw [z, f]
      unfold exact_loss
      cases v : lossAt (t.toPart.pos ids) s t.e i with
      | none =>
        simp only [List.filterMap_cons, v]
        exact (zero_add _).symm
      | some w =>
        simp only [List.filterMap_cons, v, List.map_cons, List.sum_cons]
        rfl

/-- The front matrix of what is gathered is the sum of the parts. -/
theorem gathered_qf {κ : Kind} {n : ℕ} {ids : Fin n → ℕ} (sorted : StrictMono ids) (p : ℕ → ℤ)
    (S : List (Source κ)) (lies : ∀ t ∈ S, Lies ids t.toPart) (exact : ∀ t ∈ S, Exact ids p t)
    (amax : ℕ → Float64Val) (N : ℕ) (x : ℕ → ℂ) :
    qf ((gathered ids S p amax N).matrix n) (x ∘ ids) = (S.map fun t => t.toPart.value x).sum := by
  have h := qf_front sorted p (S.map Source.toPart)
    (fun t ht => by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
      exact lies s hs)
    (fun i k : Fin n => ((adds ids S i k).map fun w => (eliminate_fronts.word w).val).sum)
    (fun i : Fin n => exact_loss (forms ids S) p i)
    (fun i k _ => by rw [List.map_map]; exact adds_sum ids p S exact i k)
    (fun i => by rw [List.map_map]; exact forms_loss sorted p S lies exact i) x
  rw [List.map_map] at h
  exact h

/-! ## The loop: `represents` derived -/

/-- The task gets its front from the parts `S`, for a front of order `n` with `k` pivots, unknowns `ids` and exponents
`p`. For a packed front: the loaded entries `x`, the losses and the exponents of its data are those of the parts
(for the data of a run see `packed_qf` in `FrontRepresentsWords.lean`; nothing gives this constructor from a run). -/
inductive Gathers {κ : Kind} (kids : List eliminate_fronts.Left) (S : List (Source κ)) (p : ℕ → ℤ) :
    eliminate_fronts.Task κ → (n k : ℕ) → (Fin n → ℕ) → Prop
  | none {n : ℕ} {rescale ids gather} (amax : ℕ → Float64Val) (N : ℕ) (h : gather kids = gathered ids S p amax N) :
      Gathers kids S p (.none n rescale ids gather) n 0 ids
  | dense {k m : ℕ} {C rescale} {ids : Fin (k + m) → ℕ} {delta gather} (amax : ℕ → Float64Val) (N : ℕ)
      (h : gather kids = gathered ids S p amax N) :
      Gathers kids S p (.dense k m C rescale ids delta gather) (k + m) k ids
  | packed {k m : ℕ} {ids : Fin (k + m) → ℕ} {delta gather}
      (exps : ∀ i : Fin (k + m), (gather kids).e i = p i)
      (entries : ∀ i j : Fin (k + m), j ≤ i →
        (gather kids).x i j = ((adds ids S i j).map fun w => (eliminate_fronts.word w).val).sum)
      (losses : ∀ i : Fin (k + m), (gather kids).p i = exact_loss (forms ids S) p i) :
      Gathers kids S p (.packed k m ids delta gather) (k + m) k ids

private lemma herm_lower {n : ℕ} (A B : Fin n → Fin n → ℂ) (h : ∀ i j, j ≤ i → A i j = B i j) : herm A = herm B := by
  funext i j
  unfold Cells.herm
  split_ifs with h1 h2
  · exact h i j h1.le
  · rw [h j i h2.le]
  · rw [h i i le_rfl]

/-- **`represents` for one front**: `x* A x` of its front matrix is the sum of its parts. -/
theorem Gathers.energy {κ : Kind} {kids : List eliminate_fronts.Left} {S : List (Source κ)} {p : ℕ → ℤ}
    {t : eliminate_fronts.Task κ} {n k : ℕ} {ids : Fin n → ℕ} (g : Gathers kids S p t n k ids)
    (sorted : StrictMono ids) (lies : ∀ s ∈ S, Lies ids s.toPart) (exact : ∀ s ∈ S, Exact ids p s) (x : ℕ → ℂ) :
    t.energy kids x = (S.map fun s => s.toPart.value x).sum := by
  cases g with
  | none amax N h =>
    unfold eliminate_fronts.Task.energy
    dsimp only
    rw [h]
    exact gathered_qf sorted p S lies exact amax N x
  | dense amax N h =>
    unfold eliminate_fronts.Task.energy
    dsimp only
    rw [h]
    exact gathered_qf sorted p S lies exact amax N x
  | @packed k m ids delta gather exps entries losses =>
    unfold eliminate_fronts.Task.energy
    dsimp only
    have same : (gather kids).matrix
        = (gathered ids S p (fun _ => float64Zero) 0).matrix (k + m) := by
      unfold eliminate_fronts.PackedData.matrix eliminate_fronts.Gathered.matrix eliminate_fronts.frontMatrix
      rw [show (gather kids).e = fun i : Fin (k + m) => p i from funext exps,
        show (gather kids).p = fun i : Fin (k + m) => exact_loss (forms ids S) p i from funext losses,
        herm_lower (gather kids).x
          (fun i j : Fin (k + m) => ((adds ids S i j).map fun w => (eliminate_fronts.word w).val).sum) entries]
      rfl
    rw [same]
    exact gathered_qf sorted p S lies exact _ _ x

/-- **The complement of a turn** is on the unknowns of its front that are not pivots. -/
theorem turn_form (M : ArithModel) (cx : Bool) {κ : Kind} {kids : List eliminate_fronts.Left} {S : List (Source κ)}
    {p : ℕ → ℤ} {t : eliminate_fronts.Task κ} {n k : ℕ} {ids : Fin n → ℕ} (g : Gathers kids S p t n k ids)
    (s : eliminate_fronts.Left) (out : s ∈ eliminate_fronts.turn M cx t kids) :
    ∃ f : Fin s.m → Fin n, Function.Injective f ∧ (∀ a, k ≤ (f a : ℕ)) ∧ s.form.ids = ids ∘ f := by
  have packIds : ∀ {m : ℕ} {rescale : PairMat κ m m → Prog ((Fin m → ℤ) × PairMat κ m m)} {ids : Fin m → ℕ}
      {e : Fin m → ℤ} {sur : Option (Fin m → Float64Val)} {H : PairMat κ m m} {form : Cells.StoredForm m},
      form ∈ eliminate_fronts.pack M cx rescale ids e sur H → form.ids = ids := by
    intro m rescale ids e sur H form h
    obtain ⟨⟨d, H'⟩, r, N, hN, ef⟩ := h
    obtain rfl : form = _ := ef
    rfl
  cases g with
  | none amax N h =>
    obtain ⟨T, -, lam, -, form, hf, e⟩ := out
    obtain rfl : s = _ := e
    exact ⟨id, Function.injective_id, fun _ => Nat.zero_le _, packIds hf⟩
  | @dense k m C rescale ids delta gather amax N h =>
    obtain ⟨T, -, O, -, form, hf, e⟩ := out
    obtain rfl : s = _ := e
    exact ⟨Fin.natAdd k, Fin.natAdd_injective m k, fun a => Nat.le_add_right k a, packIds hf⟩
  | @packed k m ids delta gather exps entries losses =>
    obtain ⟨o, -, e⟩ := out
    obtain rfl : s = _ := e
    exact ⟨Fin.natAdd k, Fin.natAdd_injective m k, fun a => Nat.le_add_right k a, rfl⟩

/-- A complement as a part: `Z = 2^-92 N`, its exponents and losses. -/
noncomputable def childPart (s : eliminate_fronts.Left) : Part :=
  ⟨s.m, s.form.ids, s.form.e, fun i j => (2 : ℂ) ^ (-92 : ℤ) * ⟨(s.form.N i j).1, (s.form.N i j).2⟩,
    fun i => (s.form.loss i).val⟩

theorem childPart_value (s : eliminate_fronts.Left) (x : ℕ → ℂ) : (childPart s).value x = s.value x := rfl

/-- A complement as a source: the part `childPart s`, the words that `unpack_rows` forms for it, its stored losses. -/
noncomputable def childSource (κ : Kind) (s : eliminate_fronts.Left)
    (words : Fin s.m → Fin s.m → Bool → (Fin (eliminate_fronts.parts κ) → Float64Val × Float64Val)) : Source κ :=
  ⟨childPart s, words, some s.form.loss⟩

private lemma forall2_right {α β : Type} {R : α → β → Prop} {a : List α} {b : List β} (h : List.Forall₂ R a b) :
    ∀ y ∈ b, ∃ x ∈ a, R x y := by
  induction h with
  | nil => exact fun y hy => absurd hy List.not_mem_nil
  | cons r _ ih =>
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨_, List.mem_cons_self, r⟩
    · obtain ⟨x, hx, rx⟩ := ih y hy
      exact ⟨x, List.mem_cons_of_mem _ hx, rx⟩

private lemma forall2_sum {α β : Type} {a : List α} {b : List β} {f : α → ℝ} {g : β → ℝ}
    (h : List.Forall₂ (fun x y => g y = f x) a b) : (b.map g).sum = (a.map f).sum := by
  induction h with
  | nil => rfl
  | cons r _ ih => rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, r, ih]

/-- **`eliminate_fronts.contract` with `represents` derived.** Front `f` has order `order f`, `npiv f` pivots, unknowns
`ids f`; its parts are its leaves `leaves f` and the complements `kids f` of its children.

Hypotheses, each with its supplier. `earlier`, `once`, `sorted`, `leaf_lies` and `left` are also tested by
`check_elimination_order` (`assembly/index_checks.py:1616-1675`): for the last system before the call
(`assembly/final_system.py:455, 548`), for the blocks after the run (`assembly/index_checks.py:691`).
* `cx_eq`, `some_front`, `facts`: as in `eliminate_fronts.contract`;
* `earlier`, `once`: conclusions 3 and 4 of `symbolic_fronts` (`Audit/elimination/symbolic.md`);
* `sorted`: conclusion 2 of `symbolic_fronts`;
* `leaf_lies`: the unknowns of a leaf are different (test of line 48 of `symbolic.py`, and conclusion 1: `rank` is one
  to one) and lie in its front (conclusion 3);
* `left`: what an earlier front has left, its unknowns that are not pivots, lies in the front (conclusion 3; the program
  tests that the complement is on these unknowns, `numeric.py:282-284`);
* `child`: the parts `kids f` are the complements of the children with their stored losses (`numeric.py:279`);
* `gathers`: the task of the front is made of these parts (`Gathers`). For a dense front or one without pivots this is
  the model of `assemble`, written by hand. For a packed front it says that the data are what the parts put at their
  places. The data of a run (`elimination.packed_front.run_data`) are the sums of the forms of the run at their places,
  and `packed_qf` (`Audit/Common/FrontRepresentsWords.lean`) gives `represents` for such a front. **That the forms of
  the run are the parts of the front, at the searched places, nothing in Lean supplies.** In a packed front
  a plain leaf enters as the form that is made of it first (`numeric.py:291-297`), so `leaves f` are then these forms;
* `exact`: the words stand for the entries (`Exact`): `leafSource_exact` for a plain leaf, `childSource_exact` for a
  stored form (`Audit/Common/FrontRepresentsWords.lean`), if no range is reported.

Concludes: the conclusions of `eliminate_fronts.contract`, the leaves being `x* F x` of the leaf parts. -/
theorem contract (M : ArithModel) (cx : Bool) {κ : Kind} (cx_eq : cx = true ↔ κ = .complex)
    (nF : ℕ) (children : ℕ → List ℕ) (task : ℕ → eliminate_fronts.Task κ) (some_front : 0 < nF)
    (earlier : ∀ f < nF, ∀ g ∈ children f, g < f)
    (once : ((List.range nF).flatMap children).Perm (List.range (nF - 1)))
    (x : ℕ → ℂ) (done : ℕ → eliminate_fronts.Left)
    (out : done ∈ eliminate_fronts nF children (fun f kids => eliminate_fronts.turn M cx (task f) kids)
      eliminate_fronts.Left.empty)
    (facts : ∀ f < nF, (task f).Facts M cx ((children f).map done))
    (order npiv : ℕ → ℕ) (ids : ∀ f, Fin (order f) → ℕ) (p : ℕ → ℕ → ℤ) (leaves kids : ℕ → List (Source κ))
    (sorted : ∀ f < nF, StrictMono (ids f))
    (leaf_lies : ∀ f < nF, ∀ s ∈ leaves f, Lies (ids f) s.toPart)
    (left : ∀ f < nF, ∀ g ∈ children f, ∀ i : Fin (order g), npiv g ≤ (i : ℕ) → ∃ j, ids f j = ids g i)
    (child : ∀ f < nF, List.Forall₂ (fun g s => ∃ w, s = childSource κ (done g) w) (children f) (kids f))
    (gathers : ∀ f < nF, Gathers ((children f).map done) (leaves f ++ kids f) (p f) (task f) (order f) (npiv f)
      (ids f))
    (exact : ∀ f < nF, ∀ s ∈ leaves f ++ kids f, Exact (ids f) (p f) s) :
    (∀ f < nF, (done f).Good) ∧
    (∑ f ∈ Finset.range nF, (done f).piv x) + (done (nF - 1)).value x
      ≤ (∑ f ∈ Finset.range nF, ((leaves f).map fun s => s.toPart.value x).sum)
        + ∑ f ∈ Finset.range nF, (done f).neg x := by
  have each := eliminate_fronts.each_turn nF children _ _ earlier done out
  refine eliminate_fronts.contract M cx cx_eq nF children task some_front earlier once x
    (fun f => ((leaves f).map fun s => s.toPart.value x).sum) done out facts fun f hf => ?_
  have lies : ∀ s ∈ leaves f ++ kids f, Lies (ids f) s.toPart := by
    intro s hs
    rcases List.mem_append.1 hs with h | h
    · exact leaf_lies f hf s h
    obtain ⟨g, hg, w, rfl⟩ := forall2_right (child f hf) s h
    have gf : g < nF := lt_trans (earlier f hf g hg) hf
    obtain ⟨φ, inj, above, ei⟩ := turn_form M cx (gathers g gf) (done g) (each g gf)
    change Lies (ids f) (childPart (done g))
    refine ⟨?_, fun a => ?_⟩
    · change Function.Injective (done g).form.ids
      rw [ei]
      exact (sorted g gf).injective.comp inj
    · obtain ⟨j, hj⟩ := left f hf g hg (φ a) (above a)
      exact ⟨j, hj.trans (congrFun ei a).symm⟩
  rw [(gathers f hf).energy (sorted f hf) lies (exact f hf) x, List.map_append, List.sum_append]
  congr 1
  refine forall2_sum ((child f hf).imp fun g s h => ?_)
  obtain ⟨w, rfl⟩ := h
  rfl

/-- The hypotheses on a part can be met by a part that is not 0: a plain real leaf on the unknowns `7, 3` (not sorted,
so its entry `(1, 0)` is mirrored) with all entries 1, in the front on `3, 7`. -/
example : ∃ t : Source .real, t.n = 2 ∧ (∀ a b, t.toPart.Z a b = 1) ∧ Lies ![3, 7] t.toPart ∧
    Exact ![3, 7] (fun _ => 0) t := by
  refine ⟨⟨⟨2, ![7, 3], fun _ => 0, fun _ _ => 1, fun _ => 0⟩, fun _ _ _ _ => (float64One, float64Zero), Option.none⟩,
    rfl, fun _ _ => rfl, ⟨?_, ?_⟩, ⟨fun a b _ => ?_, fun _ => rfl⟩⟩
  · change Function.Injective ![7, 3]
    decide
  · change ∀ a : Fin 2, ∃ i : Fin 2, (![3, 7] : Fin 2 → ℕ) i = (![7, 3] : Fin 2 → ℕ) a
    decide
  · have one : (eliminate_fronts.word (κ := .real) fun _ => (float64One, float64Zero)).val = 1 := by
      change (float64One.val : ℂ) + (float64Zero.val : ℂ) = 1
      rw [val_float64Zero, val_float64One]
      simp
    change (eliminate_fronts.word (κ := .real) fun _ => (float64One, float64Zero)).val = _
    rw [one]
    simp

end elimination.front_represents
