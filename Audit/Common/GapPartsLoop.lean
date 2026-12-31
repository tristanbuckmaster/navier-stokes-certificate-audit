import Audit.Common.GapPartsLeaf

/-!
# The loop theorem with packed fronts, without `represents`

`contract` is `eliminate_fronts.contract` with its hypothesis `represents` replaced, for every front, by what the front
is made of (`Front`):

* a front that is not packed: the model of `assemble` as in `front_represents.contract_any_order` (`Gathers`, `Exact`),
  with the leaves or, for a large front without pivots, the forms made of them (`Entered`);
* a packed front: the list of forms of the call of `eliminate_front_packed` (`numeric.py` 285-297, 313): the complements
  of the children that are not empty, and for each leaf either the leaf itself, if it is a stored form, or the form that
  is made of it first (`PackedLeaf`, `packLeaf`), in any order; and data that belong to these forms (`CallData`):
  loaded from them (`Loads`: for data built from the theorems of `factor.lean`) or those of a run of the old model with
  these forms (`packed_supply.Given` and `Holds`).

The leaves on the right side are the **original** leaves `F_i`: a packed plain leaf is at most the leaf
(`packLeaf.spec`), so the conclusion is (E) for the leaves as they were loaded.

`facts` stays as in `eliminate_fronts.contract`: for a packed front it is `PackedTurn`, from `Given.turn` (a run) or
from `turn_packed.spec` (`PackedFacts`). What is not here: that `Gathers`, `packLeaf`, `Loads` or the old model
`PackedInput` are the program.

**What is assumed in the branch `CallData.loaded`.** `Loads` says, entry by entry, that the loaded entries and losses
are the sums of what the forms put at their places: that is `represents` for the loaded data, assumed. Only the branch
`CallData.run` derives it (`packed_qf`), and there the run itself (`packed_supply.Given`) has no supplier from
`factor.lean`. Nothing here shows that the loaded diagonal is real in a complex run.

Two examples at the end: the loop with a packed front given by a run, and a packed front
with data loaded from a form that satisfy `PackedFacts`; neither with data 0.
-/

open NSOrbit NSOrbit.KitFloat Common
open scoped Matrix

namespace elimination.gap_parts

open elimination.numeric elimination.front_represents
open Cells (qf herm)

/-! ## The complement of a turn -/

/-- Order, pivots and unknowns of the front of a task. -/
inductive Shape {κ : Kind} : eliminate_fronts.Task κ → (n k : ℕ) → (Fin n → ℕ) → Prop
  | none (n : ℕ) (rescale ids gather) : Shape (.none n rescale ids gather) n 0 ids
  | dense (k m : ℕ) (C rescale ids δ gather) : Shape (.dense k m C rescale ids δ gather) (k + m) k ids
  | packed (k m : ℕ) (ids δ gather) : Shape (.packed k m ids δ gather) (k + m) k ids

private lemma pack_ids (M : ArithModel) (cx : Bool) {κ : Kind} {m : ℕ}
    {rescale : PairMat κ m m → Prog ((Fin m → ℤ) × PairMat κ m m)} {ids : Fin m → ℕ} {e : Fin m → ℤ}
    {sur : Option (Fin m → Float64Val)} {H : PairMat κ m m} {form : Cells.StoredForm m}
    (out : form ∈ eliminate_fronts.pack M cx rescale ids e sur H) : form.ids = ids := by
  obtain ⟨⟨d, H'⟩, r, N, hN, ef⟩ := out
  obtain rfl : form = _ := ef
  rfl

/-- The complement is on the unknowns of its front that are not pivots. -/
lemma complement (M : ArithModel) (cx : Bool) {κ : Kind} {t : eliminate_fronts.Task κ} {n k : ℕ}
    {ids : Fin n → ℕ} (shape : Shape t n k ids) {kids : List eliminate_fronts.Left} (s : eliminate_fronts.Left)
    (out : s ∈ eliminate_fronts.turn M cx t kids) :
    ∃ f : Fin s.m → Fin n, StrictMono f ∧ (∀ a, k ≤ (f a : ℕ)) ∧ s.form.ids = ids ∘ f := by
  cases shape with
  | none n rescale ids gather =>
    obtain ⟨T, -, lam, -, form, hf, e⟩ := out
    obtain rfl : s = _ := e
    exact ⟨id, strictMono_id, fun _ => Nat.zero_le _, pack_ids M cx hf⟩
  | dense k m C rescale ids δ gather =>
    obtain ⟨T, -, O, -, form, hf, e⟩ := out
    obtain rfl : s = _ := e
    exact ⟨Fin.natAdd k, Fin.strictMono_natAdd k, fun a => Nat.le_add_right k a, pack_ids M cx hf⟩
  | packed k m ids δ gather =>
    obtain ⟨o, -, e⟩ := out
    obtain rfl : s = _ := e
    exact ⟨Fin.natAdd k, Fin.strictMono_natAdd k, fun a => Nat.le_add_right k a, rfl⟩

lemma turn_noImag (M : ArithModel) (cx : Bool) {κ : Kind} (cx_eq : cx = true ↔ κ = .complex)
    {t : eliminate_fronts.Task κ} {n k : ℕ} {ids : Fin n → ℕ} (shape : Shape t n k ids)
    {kids : List eliminate_fronts.Left} (s : eliminate_fronts.Left) (out : s ∈ eliminate_fronts.turn M cx t kids)
    (real : cx = false)
    (data : ∀ k m ids δ gather, t = .packed k m ids δ gather → ∀ i j, ((gather kids).Ns i j).2 = 0) :
    ∀ a b, (s.form.N a b).2 = 0 := by
  cases shape with
  | none n rescale ids gather =>
    obtain ⟨T, -, lam, -, form, hf, e⟩ := out
    obtain rfl : s = _ := e
    exact pack_noImag M cx cx_eq _ _ _ _ _ form hf real
  | dense k m C rescale ids δ gather =>
    obtain ⟨T, -, O, -, form, hf, e⟩ := out
    obtain rfl : s = _ := e
    exact pack_noImag M cx cx_eq _ _ _ _ _ form hf real
  | packed k m ids δ gather =>
    obtain ⟨o, -, e⟩ := out
    obtain rfl : s = _ := e
    exact data _ _ _ _ _ rfl

/-! ## The parts of a packed front -/

/-- The complements of the children that the program hands on: an empty one is `None` and is left out
(`numeric.py` 285). -/
def kept (kids : List eliminate_fronts.Left) : List Form :=
  (kids.filter fun s => decide (s.m ≠ 0)).map fun s => ⟨s.m, s.form⟩

private lemma mem_kept {kids : List eliminate_fronts.Left} {F : Form} (h : F ∈ kept kids) :
    ∃ s ∈ kids, F = ⟨s.m, s.form⟩ := by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 h
  exact ⟨s, (List.mem_filter.1 hs).1, rfl⟩

/-- Leaving out the empty complements does not change the sum. -/
theorem kept_sum (kids : List eliminate_fronts.Left) (x : ℕ → ℂ) :
    ((kept kids).map fun F => F.part.value x).sum = (kids.map fun s => s.value x).sum := by
  induction kids with
  | nil => rfl
  | cons s l ih =>
    unfold kept at ih ⊢
    rw [List.filter_cons]
    by_cases h : s.m = 0
    · have z : s.value x = 0 := by
        have e : IsEmpty (Fin s.m) := by rw [h]; exact Fin.isEmpty
        unfold eliminate_fronts.Left.value Cells.qf dotProduct
        rw [Finset.univ_eq_empty, Finset.sum_empty, Complex.zero_re]
      rw [if_neg (by simpa using h), ih, List.map_cons, List.sum_cons, z, zero_add]
    · rw [if_pos (by simpa using h), List.map_cons, List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons]
      try rfl

/-- **A leaf of a packed front** (`numeric.py` 284-297): `t` is its matrix `F_i`, `F` the form that enters the call. A
stored form enters as it is (`noImag`: a real run makes real forms); a matrix is packed first. -/
inductive PackedLeaf (M : ArithModel) (cx : Bool) (κ : Kind) : Part → Form → Prop
  | stored (F : Form) (noImag : F.NoImag cx) : PackedLeaf M cx κ F.part F
  | plain (t : Source κ) (v : Fin t.n → ℕ) (p : ℕ → ℤ) (leaf : PlainLeaf cx t v p)
      (rescale : PairMat κ t.n t.n → Prog ((Fin t.n → ℤ) × PairMat κ t.n t.n))
      (rescales : eliminate_fronts.Rescales rescale) (F : Cells.StoredForm t.n)
      (out : F ∈ packLeaf M cx t v p rescale) : PackedLeaf M cx κ t.toPart ⟨t.n, F⟩

/-- The form that enters lies in the front and is at most the leaf. -/
theorem PackedLeaf.spec {M : ArithModel} {cx : Bool} {κ : Kind} (cx_eq : cx = true ↔ κ = .complex) {t : Part}
    {F : Form} (h : PackedLeaf M cx κ t F) {n : ℕ} {ids : Fin n → ℕ} (lies : Lies ids t) :
    Lies ids F.part ∧ F.NoImag cx ∧ ∀ x, F.part.value x ≤ t.value x := by
  cases h with
  | stored => exact ⟨lies, by assumption, fun _ => le_rfl⟩
  | plain t v p leaf rescale rescales F out =>
    obtain ⟨fids, -, noImag, val⟩ := packLeaf.spec M cx cx_eq t v p leaf rescale rescales F out
    refine ⟨⟨?_, fun a => ?_⟩, noImag, val⟩
    · change Function.Injective F.ids
      rw [fids]
      exact leaf.sorted.injective
    · obtain ⟨σ, hσ⟩ := leaf.order
      change ∃ i, ids i = F.ids a
      rw [fids, hσ]
      exact lies.mem (σ a)

/-- **The data of a packed front belong to the forms `S` of the call.** -/
inductive CallData (M : ArithModel) (cx : Bool) {k m : ℕ} (ids : Fin (k + m) → ℕ) (S : List Form) (δ : Float64Val)
    (W : eliminate_fronts.PackedData k m) : Prop
  /-- The loaded entries and losses are those of the forms (`Loads`); `noImag`: a real front packs no imaginary
  numbers (lines 1093-1095). -/
  | loaded (loads : Loads ids (S.map Form.part) W) (noImag : cx = false → ∀ i j, (W.Ns i j).2 = 0)
  /-- The data are those of a run of the old model whose forms are `S`. -/
  | run (Lb : ArithLibsV5) (I : NSOrbit.Rnd2aDefs.PackedInput) (site : ℕ)
      (given : elimination.packed_supply.Given M Lb cx k m δ W I site) (forms : List.Forall₂ (Holds I.cx ids) I.forms S)

/-- **`represents` for a packed front**: `x* A x` of its matrix is the sum of the forms of the call. -/
theorem CallData.energy {M : ArithModel} {cx : Bool} {k m : ℕ} {ids : Fin (k + m) → ℕ} {S : List Form}
    {δ : Float64Val} {W : eliminate_fronts.PackedData k m} (h : CallData M cx ids S δ W) (sorted : StrictMono ids)
    (lies : ∀ F ∈ S, Lies ids F.part) (noImag : ∀ F ∈ S, F.NoImag cx) (x : ℕ → ℂ) :
    qf W.matrix (x ∘ ids) = (S.map fun F => F.part.value x).sum := by
  cases h with
  | loaded loads _ =>
    rw [loads.qf sorted (fun t ht => by
      obtain ⟨F, hF, rfl⟩ := List.mem_map.1 ht
      exact lies F hF) x, List.map_map]
    rfl
  | run Lb I site given forms =>
    obtain ⟨cxe, -, data, run⟩ := given
    rw [data]
    exact run_qf M Lb I site k m sorted run.require S forms (fun F h => (lies F h).mem)
      (fun F h => by rw [cxe]; exact noImag F h) x

private lemma CallData.noImag_Ns {M : ArithModel} {cx : Bool} {k m : ℕ} {ids : Fin (k + m) → ℕ} {S : List Form}
    {δ : Float64Val} {W : eliminate_fronts.PackedData k m} (h : CallData M cx ids S δ W) (real : cx = false) :
    ∀ i j, (W.Ns i j).2 = 0 := by
  cases h with
  | loaded _ noImag => exact noImag real
  | run Lb I site given forms =>
    obtain ⟨cxe, -, data, -⟩ := given
    intro i j
    rw [data]
    unfold elimination.packed_front.run_data
    dsimp only
    rw [cxe, real]
    rfl

/-! ## One front -/

/-- What enters a front that is not packed for the leaf `t`: the leaf itself, or, where the order is above
`dense_limit` and there is no pivot (`numeric.py` 289-297 and 318: the leaves are packed, then assembled), the form made
of it. -/
def Entered (M : ArithModel) (cx : Bool) (κ : Kind) (t t' : Part) : Prop :=
  t' = t ∨ ∃ F : Form, t' = F.part ∧ PackedLeaf M cx κ t F

lemma entered_spec {M : ArithModel} {cx : Bool} {κ : Kind} (cx_eq : cx = true ↔ κ = .complex) {n : ℕ}
    {ids : Fin n → ℕ} (x : ℕ → ℂ) {L L' : List Part} (h : List.Forall₂ (Entered M cx κ) L L')
    (lies : ∀ t ∈ L, Lies ids t) :
    (∀ t ∈ L', Lies ids t) ∧ (L'.map fun t => t.value x).sum ≤ (L.map fun t => t.value x).sum := by
  induction h with
  | nil => exact ⟨fun t ht => absurd ht List.not_mem_nil, le_rfl⟩
  | @cons t t' L L' r _ ih =>
    obtain ⟨a, b⟩ := ih fun s hs => lies s (List.mem_cons_of_mem _ hs)
    have one : Lies ids t' ∧ t'.value x ≤ t.value x := by
      rcases r with rfl | ⟨F, rfl, h⟩
      · exact ⟨lies _ List.mem_cons_self, le_rfl⟩
      · obtain ⟨l, -, val⟩ := h.spec cx_eq (lies _ List.mem_cons_self)
        exact ⟨l, val x⟩
    refine ⟨fun s hs => ?_, ?_⟩
    · rcases List.mem_cons.1 hs with rfl | hs
      · exact one.1
      · exact a s hs
    · rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
      exact add_le_add one.2 b

/-- **What a front is made of**: `kids`, the complements of its children; `leaves`, its leaves as matrices `F_i`. -/
inductive Front (M : ArithModel) (cx : Bool) {κ : Kind} (kids : List eliminate_fronts.Left) (leaves : List Part) :
    eliminate_fronts.Task κ → (n k : ℕ) → (Fin n → ℕ) → Prop
  /-- A front that is not packed, as in `front_represents.contract_any_order`: its sources `S` are what enters for the
  leaves (`Entered`) and the complements, in any order, gathered by the model of `assemble`, with exact words. -/
  | unpacked {t : eliminate_fronts.Task κ} {n k : ℕ} {ids : Fin n → ℕ} (p : ℕ → ℤ) (leafS childS S : List (Source κ))
      (entered : List Part) (enter : List.Forall₂ (Entered M cx κ) leaves entered)
      (parts : S.Perm (leafS ++ childS)) (leaf_parts : leafS.map Source.toPart = entered)
      (child_parts : childS.map Source.toPart = (kept kids).map Form.part)
      (not_packed : ∀ k m ids δ gather, t ≠ .packed k m ids δ gather)
      (gathers : Gathers kids S p t n k ids) (exact : ∀ s ∈ S, Exact ids p s) : Front M cx kids leaves t n k ids
  /-- A packed front: `S`, the forms of the call, are the forms of the leaves (`leafF`) and the complements, in any
  order, and the data of the front belong to them. -/
  | packed {k m : ℕ} {ids : Fin (k + m) → ℕ} {δ : Float64Val}
      {gather : List eliminate_fronts.Left → eliminate_fronts.PackedData k m} (leafF S : List Form)
      (leaf_forms : List.Forall₂ (PackedLeaf M cx κ) leaves leafF) (parts : S.Perm (leafF ++ kept kids))
      (data : CallData M cx ids S δ (gather kids)) :
      Front M cx kids leaves (.packed k m ids δ gather) (k + m) k ids

lemma Front.shape {M : ArithModel} {cx : Bool} {κ : Kind} {kids : List eliminate_fronts.Left}
    {leaves : List Part} {t : eliminate_fronts.Task κ} {n k : ℕ} {ids : Fin n → ℕ}
    (h : Front M cx kids leaves t n k ids) : Shape t n k ids := by
  cases h with
  | unpacked p leafS childS S _ _ _ _ _ _ gathers _ =>
    cases gathers with
    | none amax N h => exact Shape.none _ _ _ _
    | dense amax N h => exact Shape.dense _ _ _ _ _ _ _
    | packed _ _ _ => exact Shape.packed _ _ _ _ _
  | packed leafF S _ _ _ => exact Shape.packed _ _ _ _ _

lemma Front.noImag_Ns {M : ArithModel} {cx : Bool} {κ : Kind} {kids : List eliminate_fronts.Left}
    {leaves : List Part} {t : eliminate_fronts.Task κ} {n k : ℕ} {ids : Fin n → ℕ}
    (h : Front M cx kids leaves t n k ids) (real : cx = false) :
    ∀ k m ids δ gather, t = .packed k m ids δ gather → ∀ i j, ((gather kids).Ns i j).2 = 0 := by
  intro k' m' ids' δ' gather' e
  cases h with
  | unpacked p leafS childS S _ _ _ _ _ not_packed _ _ => exact absurd e (not_packed _ _ _ _ _)
  | packed leafF S _ _ data =>
    cases e
    exact data.noImag_Ns real

private lemma leaf_forms_spec {M : ArithModel} {cx : Bool} {κ : Kind} (cx_eq : cx = true ↔ κ = .complex) {n : ℕ}
    {ids : Fin n → ℕ} (x : ℕ → ℂ) {L : List Part} {LF : List Form} (h : List.Forall₂ (PackedLeaf M cx κ) L LF)
    (lies : ∀ t ∈ L, Lies ids t) : (∀ F ∈ LF, Lies ids F.part ∧ F.NoImag cx) ∧
      (LF.map fun F => F.part.value x).sum ≤ (L.map fun t => t.value x).sum := by
  induction h with
  | nil => exact ⟨fun F hF => absurd hF List.not_mem_nil, le_rfl⟩
  | cons r _ ih =>
    obtain ⟨a, b⟩ := ih fun t ht => lies t (List.mem_cons_of_mem _ ht)
    obtain ⟨l, ni, val⟩ := r.spec cx_eq (lies _ List.mem_cons_self)
    refine ⟨fun F hF => ?_, ?_⟩
    · rcases List.mem_cons.1 hF with rfl | hF
      · exact ⟨l, ni⟩
      · exact a F hF
    · rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
      exact add_le_add (val x) b

/-- The front matrix is at most the sum of its leaves and of the complements of its children. -/
theorem Front.energy {M : ArithModel} {cx : Bool} {κ : Kind} (cx_eq : cx = true ↔ κ = .complex)
    {kids : List eliminate_fronts.Left} {leaves : List Part} {t : eliminate_fronts.Task κ} {n k : ℕ}
    {ids : Fin n → ℕ} (h : Front M cx kids leaves t n k ids) (sorted : StrictMono ids)
    (leaf_lies : ∀ s ∈ leaves, Lies ids s) (child : ∀ F ∈ kept kids, Lies ids F.part ∧ F.NoImag cx) (x : ℕ → ℂ) :
    t.energy kids x ≤ (leaves.map fun s => s.value x).sum + (kids.map fun s => s.value x).sum := by
  rw [← kept_sum]
  cases h with
  | unpacked p leafS childS S entered enter parts leaf_parts child_parts _ gathers exact =>
    obtain ⟨enterLies, le⟩ := entered_spec cx_eq x enter leaf_lies
    have lies : ∀ s ∈ S, Lies ids s.toPart := by
      intro s hs
      rcases List.mem_append.1 (parts.mem_iff.1 hs) with h | h
      · exact enterLies _ (by rw [← leaf_parts]; exact List.mem_map_of_mem h)
      have m : s.toPart ∈ (kept kids).map Form.part := by rw [← child_parts]; exact List.mem_map_of_mem h
      obtain ⟨F, hF, e⟩ := List.mem_map.1 m
      rw [← e]
      exact (child F hF).1
    have l : (entered.map fun s => s.value x).sum = (leafS.map fun s => s.toPart.value x).sum := by
      rw [← leaf_parts, List.map_map]
      rfl
    have c : ((kept kids).map fun F => F.part.value x).sum = (childS.map fun s => s.toPart.value x).sum := by
      have h := congrArg (fun L => (L.map fun s => Part.value s x).sum) child_parts
      simp only [List.map_map] at h
      exact h.symm
    rw [gathers.energy sorted lies exact x, (parts.map _).sum_eq, List.map_append, List.sum_append, ← l, c]
    exact add_le_add le le_rfl
  | @packed k m ids δ gather leafF S leaf_forms parts data =>
    obtain ⟨leafOK, le⟩ := leaf_forms_spec cx_eq x leaf_forms leaf_lies
    have all : ∀ F ∈ S, Lies ids F.part ∧ F.NoImag cx := by
      intro F hF
      rcases List.mem_append.1 (parts.mem_iff.1 hF) with h | h
      exacts [leafOK F h, child F h]
    change qf (gather kids).matrix (x ∘ ids) ≤ _
    rw [data.energy sorted (fun F h => (all F h).1) (fun F h => (all F h).2) x, (parts.map _).sum_eq,
      List.map_append, List.sum_append]
    exact add_le_add le le_rfl

/-! ## The loop -/

/-- **`eliminate_fronts`: the inequality (E), with `represents` derived, packed fronts included.** Front `f` has order
`order f`, `npiv f` pivots, unknowns `ids f` and the leaves `leaves f`, matrices `F_i`.

Hypotheses, each with its supplier. `earlier`, `once`, `sorted`, `leaf_lies` and `left` are the plan of
`symbolic_fronts`, also tested by `check_elimination_order`, as for `front_represents.contract`:
* `cx_eq`, `some_front`, `facts`: as in `eliminate_fronts.contract` (for a packed front `facts` is `PackedTurn`);
* `earlier`, `once`: conclusions 3 and 4 of `symbolic_fronts`; `sorted`: conclusion 2;
* `leaf_lies`: the unknowns of a leaf are different and lie in its front (conclusions 1 and 3, `symbolic.py` 48);
* `left`: the unknowns that an earlier front does not eliminate lie in the front that takes its complement;
* `front`: what the front is made of (`Front`).

Concludes: every complement has finite losses `> 0` and every pivot a positive weight, and **(E)** with the leaves
`F_i` themselves. -/
theorem contract (M : ArithModel) (cx : Bool) {κ : Kind} (cx_eq : cx = true ↔ κ = .complex)
    (nF : ℕ) (children : ℕ → List ℕ) (task : ℕ → eliminate_fronts.Task κ) (some_front : 0 < nF)
    (earlier : ∀ f < nF, ∀ g ∈ children f, g < f)
    (once : ((List.range nF).flatMap children).Perm (List.range (nF - 1)))
    (x : ℕ → ℂ) (done : ℕ → eliminate_fronts.Left)
    (out : done ∈ eliminate_fronts nF children (fun f kids => eliminate_fronts.turn M cx (task f) kids)
      eliminate_fronts.Left.empty)
    (facts : ∀ f < nF, (task f).Facts M cx ((children f).map done))
    (order npiv : ℕ → ℕ) (ids : ∀ f, Fin (order f) → ℕ) (leaves : ℕ → List Part)
    (sorted : ∀ f < nF, StrictMono (ids f))
    (leaf_lies : ∀ f < nF, ∀ s ∈ leaves f, Lies (ids f) s)
    (left : ∀ f < nF, ∀ g ∈ children f, ∀ i : Fin (order g), npiv g ≤ (i : ℕ) → ∃ j, ids f j = ids g i)
    (front : ∀ f < nF, Front M cx ((children f).map done) (leaves f) (task f) (order f) (npiv f) (ids f)) :
    (∀ f < nF, (done f).Good) ∧
    (∑ f ∈ Finset.range nF, (done f).piv x) + (done (nF - 1)).value x
      ≤ (∑ f ∈ Finset.range nF, ((leaves f).map fun s => s.value x).sum)
        + ∑ f ∈ Finset.range nF, (done f).neg x := by
  have each := eliminate_fronts.each_turn nF children _ _ earlier done out
  have shape := fun f hf => (front f hf).shape
  have noImag : ∀ g < nF, Form.NoImag cx ⟨(done g).m, (done g).form⟩ := fun g hg real =>
    turn_noImag M cx cx_eq (shape g hg) (done g) (each g hg) real ((front g hg).noImag_Ns real)
  have child : ∀ f < nF, ∀ F ∈ kept ((children f).map done), Lies (ids f) F.part ∧ F.NoImag cx := by
    intro f hf F hF
    obtain ⟨s, hs, rfl⟩ := mem_kept hF
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hs
    have gf : g < nF := lt_trans (earlier f hf g hg) hf
    obtain ⟨φ, inj, above, ei⟩ := complement M cx (shape g gf) (done g) (each g gf)
    refine ⟨⟨?_, fun a => ?_⟩, noImag g gf⟩
    · change Function.Injective (done g).form.ids
      rw [ei]
      exact (sorted g gf).injective.comp inj.injective
    · obtain ⟨j, hj⟩ := left f hf g hg (φ a) (above a)
      exact ⟨j, hj.trans (congrFun ei a).symm⟩
  obtain ⟨good, E⟩ := eliminate_fronts.contract M cx cx_eq nF children task some_front earlier once x
    (fun f => (task f).energy ((children f).map done) x - ((children f).map fun g => (done g).value x).sum)
    done out facts (fun f _ => (sub_add_cancel _ _).symm)
  refine ⟨good, E.trans (add_le_add (Finset.sum_le_sum fun f hf => ?_) le_rfl)⟩
  have hf' := Finset.mem_range.1 hf
  have h := (front f hf').energy cx_eq (sorted f hf') (leaf_lies f hf') (child f hf') x
  rw [List.map_map] at h
  exact sub_le_iff_le_add.2 h

/-! ## The hypotheses can hold -/

/-- **The loop with a packed front given by a run.** The run `packed_run.witness` has one part of order 2 with the
entries `2^92` and `2^92 + 2^62` (on the grid `2^-92`) and the losses 0 and 1; here it is a leaf that is a stored form.
All hypotheses of `contract` hold, the loop returns, and the conclusion reads: pivot and complement are below the
leaf. -/
example : ∃ (M : ArithModel) (task : ℕ → eliminate_fronts.Task .real) (done : ℕ → eliminate_fronts.Left) (F : Form),
    done ∈ eliminate_fronts 1 (fun _ => []) (fun f kids => eliminate_fronts.turn M false (task f) kids)
      eliminate_fronts.Left.empty ∧ (∃ a b, F.2.N a b ≠ (0, 0)) ∧
    ∀ x : ℕ → ℂ, (done 0).piv x + (done 0).value x ≤ F.part.value x + (done 0).neg x := by
  obtain ⟨M, Lb, hO⟩ := NSOrbit.outside_v5_witness
  set I := elimination.packed_run.input false with hI
  set W := elimination.packed_front.run_data M Lb I 0 1 1 with hW
  have g : elimination.packed_supply.Given M Lb false 1 1 I.delta W I 0 :=
    ⟨rfl, rfl, rfl, elimination.packed_run.witness M Lb hO⟩
  set ids : Fin (1 + 1) → ℕ := fun i => (i : ℕ) with hids
  have sorted : StrictMono ids := fun a b h => h
  obtain ⟨s, hs⟩ := g.exists_result ids
  set G : Cells.StoredForm 2 := ⟨fun a => (a : ℕ), fun a b => (elimination.packed_run.Nw a b 0, 0), fun _ => 0,
    fun a => if (a : ℕ) = 0 then float64Zero else float64One⟩ with hG
  set F : Form := ⟨2, G⟩ with hF
  have holds : Holds I.cx ids elimination.packed_run.Sform F :=
    Holds.mk (T := elimination.packed_run.Sform) G (fun a => (place_self sorted a).symm)
      (fun _ _ _ => ⟨rfl, fun h => absurd h Bool.false_ne_true⟩) (fun _ => rfl) (fun _ => rfl)
  have forms : List.Forall₂ (Holds I.cx ids) I.forms [F] := by
    change List.Forall₂ (Holds I.cx ids) [elimination.packed_run.Sform] [F]
    exact List.Forall₂.cons holds List.Forall₂.nil
  have noImag : F.NoImag false := fun _ _ _ => rfl
  set t : eliminate_fronts.Task .real := .packed 1 1 ids I.delta (fun _ => W) with ht
  set done := Function.update (fun _ : ℕ => eliminate_fronts.Left.empty) 0 s with hdone
  have out : done ∈ eliminate_fronts 1 (fun _ => []) (fun _ kids => eliminate_fronts.turn M false t kids)
      eliminate_fronts.Left.empty := by
    unfold eliminate_fronts
    exact ⟨_, ⟨s, hs, rfl⟩, rfl⟩
  have nonzero : ∃ a b, F.2.N a b ≠ (0, 0) := by
    refine ⟨(0 : Fin 2), (0 : Fin 2), fun h => ?_⟩
    have h1 : elimination.packed_run.Nw 0 0 0 = 0 := congrArg Prod.fst h
    unfold elimination.packed_run.Nw at h1
    simp at h1
  refine ⟨M, fun _ => t, done, F, out, nonzero, fun x => ?_⟩
  have front : Front M false (κ := .real) [] [F.part] t (1 + 1) 1 ids :=
    Front.packed [F] [F] (List.Forall₂.cons (PackedLeaf.stored F noImag) List.Forall₂.nil) (List.Perm.refl _)
      (CallData.run Lb I 0 g forms)
  have lies : Lies ids F.part := ⟨fun _ _ h => Fin.ext h, fun a => ⟨a, rfl⟩⟩
  have c := contract M false (κ := .real) (by simp) 1 (fun _ => []) (fun _ => t) Nat.one_pos
    (fun _ _ _ h => absurd h List.not_mem_nil) (by simp) x done out (fun _ _ => g.turn ids) (fun _ => 1 + 1)
    (fun _ => 1) (fun _ => ids) (fun _ => [F.part]) (fun _ _ => sorted)
    (fun _ _ s hs => by obtain rfl := List.mem_singleton.1 hs; exact lies)
    (fun _ _ _ h => absurd h List.not_mem_nil) (fun _ _ => front)
  simpa using c.2

/-- **Data loaded from a form satisfy `PackedFacts`**: a packed front of order 1 on the unknown `5` with one leaf, the
stored form with the entry 1; the loaded entry is 1, and it is all taken off with the shift. So `Loads`, `PackedFacts`
and `Front` can hold together with data that are not zero. -/
example (M : ArithModel) : ∃ (W : eliminate_fronts.PackedData 1 0) (F : Form),
    eliminate_fronts.PackedFacts M false 1 0 float64One W ∧ Loads (fun _ => 5) [F.part] W ∧
    Front M false (κ := .real) [] [F.part] (.packed 1 0 (fun _ => 5) float64One (fun _ => W)) (1 + 0) 1 (fun _ => 5) ∧
    ∀ i j, W.x i j = 1 := by
  have one : M.add_rn float64Zero float64One = float64One :=
    elimination.factor.dense_ex_add M _ _ _ isFin_float64Zero trivial trivial (by rw [val_float64Zero, zero_add])
  set W : eliminate_fronts.PackedData 1 0 := ⟨2, 1, 0, fun _ => float64Zero, fun _ => float64Zero,
    fun _ => float64Zero, 0, fun _ => 1, fun _ => 0, fun i => i.elim0, fun _ _ => 1, 0, fun _ _ => 0, fun _ => 1,
    fun _ => 0⟩ with hW
  set ids : Fin (1 + 0) → ℕ := fun _ => 5 with hids
  set F : Form := ⟨1, ⟨fun _ => 5, fun _ _ => (2 ^ 92, 0), fun _ => 0, fun _ => float64Zero⟩⟩ with hF
  have facts : eliminate_fronts.PackedFacts M false 1 0 float64One W := by
    refine ⟨rfl, by norm_num [hW], by norm_num, fun _ => Or.inl rfl, fun _ _ => le_rfl, fun _ => Complex.one_im,
      fun i j _ _ => ?_, fun _ => Complex.zero_im, fun i j _ _ => ⟨?_, fun _ => by norm_num [hW]⟩,
      fun i => ⟨0, 0, Nat.zero_le _, Nat.zero_le _, ?_, ?_⟩, Nat.one_pos, trivial, le_refl (1 : ℝ),
      fun _ _ => ⟨float64Zero, isFin_float64Zero, by rw [one]; trivial, le_rfl, ?_, ?_⟩, fun i => i.elim0,
      fun i => i.elim0⟩
    · have ij : i = j := Fin.ext (by omega)
      subst ij
      have z : elimination.factor.abs1 (0 : ℂ) = 0 := by simp [elimination.factor.abs1]
      have e : W.x i i - (W.F * Matrix.diagonal (fun c => (W.σ c : ℂ)) * W.Fᴴ) i i
          - (if i = i then (W.v i : ℂ) else 0) - W.w i i = 0 := by
        have a : W.F = 0 := rfl
        rw [a, Matrix.zero_mul, Matrix.zero_mul, if_pos rfl]
        change (1 : ℂ) - 0 - ((1 : ℝ) : ℂ) - 0 = 0
        simp
      rw [e, z]
      have : (0 : ℝ) ≤ u := u_nonneg
      positivity
    · change elimination.factor.abs1 (0 : ℂ) ≤ _
      simp [elimination.factor.abs1, hW]
    · simpa [hW] using elimination.factor.Low.zero
    · intro _
      simp [hW, val_float64Zero]
    · simp [hW, val_float64Zero]
    · rw [one]
      exact le_refl (1 : ℝ)
  have pz : ∀ a : Fin 1, F.part.pos ids a = 0 := fun a => by
    change place (fun _ : Fin 1 => 5) 5 = 0
    unfold place
    decide
  have loads : Loads ids [F.part] W := by
    refine ⟨fun i j _ => ?_, fun i => ?_⟩
    · have i0 : (i : ℕ) = 0 := by have := i.isLt; omega
      have j0 : (j : ℕ) = 0 := by have := j.isLt; omega
      have e0 : exps W.e 0 = 0 := rfl
      have z : (⟨((2 ^ 92 : ℤ) : ℝ), ((0 : ℤ) : ℝ)⟩ : ℂ) = (2 : ℂ) ^ (92 : ℤ) := by
        have q : (2 : ℂ) ^ (92 : ℤ) = (((2 : ℝ) ^ 92 : ℝ) : ℂ) := by norm_num
        rw [q]
        exact Complex.ext (by rw [Complex.ofReal_re]; norm_num) (by rw [Complex.ofReal_im]; norm_num)
      rw [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      unfold load
      change (1 : ℂ) = ∑ a : Fin 1, ∑ b : Fin 1, _
      rw [Fin.sum_univ_one, Fin.sum_univ_one, pz, i0, j0, if_pos ⟨le_rfl, max_self _, min_self _⟩,
        if_neg (lt_irrefl _), e0]
      change (1 : ℂ) = (2 : ℂ) ^ (-92 : ℤ) * ⟨((2 ^ 92 : ℤ) : ℝ), ((0 : ℤ) : ℝ)⟩ * (2 : ℂ) ^ ((0 : ℤ) - 0)
        * (2 : ℂ) ^ ((0 : ℤ) - 0)
      rw [z, sub_self, zpow_zero, mul_one, mul_one, ← zpow_add₀ (two_ne_zero' ℂ)]
      norm_num
    · rw [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      unfold loadLoss
      change (0 : ℝ) = ∑ a : Fin 1, _
      rw [Fin.sum_univ_one]
      have l : F.part.loss (0 : Fin 1) = 0 := val_float64Zero
      rw [l, zero_mul, ite_self]
  have noImag : F.NoImag false := fun _ _ _ => rfl
  have lies : Lies ids F.part := by
    have q : Subsingleton (Fin F.part.n) := by change Subsingleton (Fin 1); infer_instance
    exact ⟨fun a b _ => Subsingleton.elim a b, fun _ => ⟨(0 : Fin 1), rfl⟩⟩
  have front : Front M false (κ := .real) [] [F.part] (.packed 1 0 ids float64One (fun _ => W)) (1 + 0) 1 ids :=
    Front.packed [F] [F] (List.Forall₂.cons (PackedLeaf.stored F noImag) List.Forall₂.nil) (List.Perm.refl _)
      (CallData.loaded loads (fun _ i => i.elim0))
  exact ⟨W, F, facts, loads, front, fun _ _ => rfl⟩

end elimination.gap_parts

#print axioms elimination.gap_parts.PackedLeaf.spec
#print axioms elimination.gap_parts.CallData.energy
#print axioms elimination.gap_parts.Front.energy
#print axioms elimination.gap_parts.contract
