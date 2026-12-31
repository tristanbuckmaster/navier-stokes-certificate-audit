import Audit.Common.GapGatherRescale
import Audit.Common.GapGatherSupplied

/-!
# The loop over the fronts without `represents`, `Supplied` and `Rescales`

For dense fronts and fronts without pivots. `eliminate_fronts.contract` assumes for every front `represents` and
`Task.Facts`, the latter with `Supplied` and `Rescales`. Here (`contract_gathered`) these three are derived, front by
front, from the data as the program has them:

* plain leaves (`Plain`) and leaves kept as stored forms (`SL`), as words;
* the complements of the children, as words that hold the numbers of the stored form (`holds`);
* the row maxima (`RowMax`) and the rescaling of `pack_form` (`rescale`, both models written by hand, see the two
  imported files).

What is derived of a complement for the next front: finite losses `> 0` (`turn.spec`), increasing unknowns, a real
diagonal, no imaginary part in a real run, and that its unknowns lie in the parent's front.

**What stays assumed**, and who supplies it:
* `sorted`, `plain_lies`, `left`, `SL` facts (`StoredFacts`), the counts `NB`, `few`: the symbolic step and the leaves
  (no Lean; the counts are not tested by the program, `LIMITS.md`, row 24);
* `holds`: memory, what is read is what was packed;
* `plain_good`, `reads`: the fault word is read and empty (`Assumptions.md`, section 8, N27 (e));
* `shape`: the task of a front is a dense front or a front without pivots with these sizes; for a dense one the
  contracts of the functions that `eliminate_front_dense` calls (`Calls.Meets`) stay assumed.
Not here: packed fronts (`Task.packed`); `GapMixed.lean` states one loop with all three kinds.

**What the right side is.** It has the values of the parts that are gathered. A front without pivots above
`dense_limit` gets its plain leaves packed first (`numeric.py` 289-297); here they stand in `SL` and the right side has
their values, not those of the leaves (`packLeaf.spec`: a packed leaf is at most the leaf). Empty complements are not
parts: `childForms` leaves them out, as the program does (`numeric.py` 285).
-/

open NSOrbit NSOrbit.KitFloat Common
open scoped BigOperators Matrix

namespace elimination.gap_gather

open elimination.numeric
open elimination.front_represents (Part Source Lies place adds gathered childPart Gathers turn_form form_increasing)
open elimination.kernels.factor (add_lower unpack_rows pack_rows)
open elimination.factor (ImZero)
open arith.kernels.residue_product (word_int)
open Cells (qf)

/-! ## The complement that a front leaves -/

private lemma pack_word_fin (M : ArithModel) {h l : F} {N : ℤ} (out : N ∈ eliminate_fronts.pack_word M h l) :
    h.IsFin ∧ l.IsFin ∧ (h = float64Zero → l = float64Zero → N = 0) := by
  obtain ⟨_, good, e⟩ := out
  obtain rfl : N = _ := e
  have con := (elimination.kernels.factor.pack_rows.contract M (s := 92) (bits := 94) (by norm_num) (by norm_num)
    (by norm_num) le_rfl false true h l).2 rfl good
  exact ⟨con.1, con.2.1, con.2.2.2.2.2.2⟩

/-- One packed pair: finite words; an imaginary part only if the pair has one. -/
lemma pack_pair_fin (M : ArithModel) {κ : Kind} (P : PairOf κ) (N : ℤ × ℤ)
    (out : N ∈ eliminate_fronts.pack_pair M P) : P.IsFin ∧ (ImZero P → N.2 = 0) ∧ (κ = .real → N.2 = 0) := by
  cases κ with
  | real =>
    obtain ⟨h, l⟩ := P
    obtain ⟨re, hr, e⟩ := out
    obtain rfl : N = _ := e
    obtain ⟨a, b, -⟩ := pack_word_fin M hr
    exact ⟨⟨a, b⟩, fun _ => rfl, fun _ => rfl⟩
  | complex =>
    obtain ⟨h, l⟩ := P
    obtain ⟨re, hr, im, hi, e⟩ := out
    obtain rfl : N = _ := e
    obtain ⟨a, b, -⟩ := pack_word_fin M hr
    obtain ⟨c, d, z⟩ := pack_word_fin M hi
    exact ⟨⟨⟨a, c⟩, ⟨b, d⟩⟩, fun iz => z iz.1 iz.2, fun r => by cases r⟩

private lemma pack_entries (M : ArithModel) (cx : Bool) {κ : Kind} {m : ℕ}
    (rescale : PairMat κ m m → Prog ((Fin m → ℤ) × PairMat κ m m)) (ids : Fin m → ℕ) (e : Fin m → ℤ)
    (sur : Option (Fin m → F)) (H : PairMat κ m m) (form : Cells.StoredForm m)
    (out : form ∈ eliminate_fronts.pack M cx rescale ids e sur H) :
    ∃ r ∈ rescale H, ∀ i j, (j ≤ i → form.N i j ∈ eliminate_fronts.pack_pair M (r.2 i j)) ∧
      (¬ j ≤ i → form.N i j = (0, 0)) := by
  obtain ⟨⟨d, H'⟩, hr, N, hN, ef⟩ := out
  obtain rfl : form = _ := ef
  refine ⟨(d, H'), hr, fun i j => ?_⟩
  have h : N i j ∈ (if j ≤ i then eliminate_fronts.pack_pair M (H' i j) else pure (0, 0)) := hN i j
  constructor
  · intro ji
    rwa [if_pos ji] at h
  · intro ji
    rw [if_neg ji] at h
    exact h

/-- What `pack_form` of a complement gives: the diagonal of the pair was finite; a real run has no imaginary part; the
diagonal is real if that of the pair is. -/
private lemma pack_facts (M : ArithModel) (cx : Bool) {κ : Kind} {m : ℕ}
    (propose : PairMat κ m m → Prog (Fin 8 → Fin m → Fin 1025)) (ids : Fin m → ℕ) (e : Fin m → ℤ)
    (sur : Option (Fin m → F)) (H : PairMat κ m m) (form : Cells.StoredForm m)
    (out : form ∈ eliminate_fronts.pack M cx (rescale M propose) ids e sur H) :
    (∀ i, (H i i).IsFin) ∧ (κ = .real → ∀ i j, (form.N i j).2 = 0) ∧
      ((∀ i, ImZero (H i i)) → ∀ i, (form.N i i).2 = 0) := by
  obtain ⟨r, hr, entries⟩ := pack_entries M cx _ ids e sur H form out
  have diag := fun i => pack_pair_fin M (r.2 i i) (form.N i i) ((entries i i).1 le_rfl)
  refine ⟨fun i => ?_, fun real i j => ?_, fun im i => ?_⟩
  · obtain ⟨-, same, moved⟩ := rescales M propose H r hr
    by_cases z : ∀ a, r.1 a = 0
    · rw [← same z]; exact (diag i).1
    · exact ((moved (not_forall.1 z)).2 i i le_rfl (diag i).1).1
  · by_cases ji : j ≤ i
    · exact (pack_pair_fin M (r.2 i j) (form.N i j) ((entries i j).1 ji)).2.2 real
    · rw [(entries i j).2 ji]
  · exact (diag i).2.1 (rescale_imzero M propose H r hr i (im i))

/-- The imaginary words of the diagonal of the assembled front are 0, if its diagonal is finite. -/
private lemma assembled_imzero (M : ArithModel) {κ : Kind} (n : ℕ) (g : eliminate_fronts.Gathered κ)
    (sup : eliminate_fronts.Supplied M n g) (T : ℕ → ℕ → Fin (eliminate_fronts.parts κ) → F × F)
    (out : T ∈ eliminate_fronts.assemble M n g.adds g.forms g.p)
    (fin : ∀ i < n, (eliminate_fronts.word (T i i)).IsFin) : ∀ i, ImZero (eliminate_fronts.word (T i i)) := by
  have lo : ∀ i < n, ∀ c, (T i i c).2.IsFin := by
    intro i hi c
    have h := fin i hi
    cases κ with
    | real =>
      have c0 : c = ⟨0, Nat.one_pos⟩ := by
        have : (c : ℕ) < 1 := c.isLt
        exact Fin.ext (by change (c : ℕ) = 0; omega)
      rw [c0]; exact h.2
    | complex =>
      have hc : (c : ℕ) < 2 := c.isLt
      rcases (show (c : ℕ) = 0 ∨ (c : ℕ) = 1 by omega) with e | e
      · have c0 : c = ⟨0, Nat.two_pos⟩ := Fin.ext e
        rw [c0]; exact h.2.1
      · have c1 : c = ⟨1, Nat.one_lt_two⟩ := Fin.ext e
        rw [c1]; exact h.2.2
  obtain ⟨-, -, -, -, im⟩ := eliminate_fronts.assemble.contract M n g.N g.adds g.forms g.p
    (fun i => (g.amax i).val) (fun i => (sup.sizes i).2.1) sup.NB sup.len sup.words sup.low sup.top sup.few
    sup.sur_nonneg sup.no_underflow T out lo
  intro i
  cases κ with
  | real => trivial
  | complex =>
    have z : T i i ⟨1, Nat.one_lt_two⟩ = (float64Zero, float64Zero) :=
      im i ⟨1, Nat.one_lt_two⟩ one_ne_zero fun x hx => by
        have h := sup.real_diag i x hx ⟨1, Nat.one_lt_two⟩ one_ne_zero
        exact ⟨by rw [h], by rw [h]⟩
    exact ⟨congrArg Prod.fst z, congrArg Prod.snd z⟩

/-! ## The tasks -/

/-- The task of a front is a front without pivots or a dense front with `0 < k` pivots, with the model `rescale` of the
rescaling, and it gathers `G`. The sizes are those of `Task.Facts`. -/
inductive IsTask (M : ArithModel) {κ : Kind} (G : eliminate_fronts.Gathered κ) (kids : List eliminate_fronts.Left) :
    eliminate_fronts.Task κ → (n k : ℕ) → (Fin n → ℕ) → Prop
  | none {n : ℕ} (propose : PairMat κ n n → Prog (Fin 8 → Fin n → Fin 1025)) (ids : Fin n → ℕ)
      (gather : List eliminate_fronts.Left → eliminate_fronts.Gathered κ) (h : gather kids = G)
      (few : n ≤ 2 ^ 22) : IsTask M G kids (.none n (rescale M propose) ids gather) n 0 ids
  | dense {k m : ℕ} (C : eliminate_fronts.Calls κ) (propose : PairMat κ m m → Prog (Fin 8 → Fin m → Fin 1025))
      (ids : Fin (k + m) → ℕ) (delta : F) (gather : List eliminate_fronts.Left → eliminate_fronts.Gathered κ)
      (h : gather kids = G) (kpos : 0 < k) (k16 : k ≤ 65536) (n22 : k + m < 2 ^ 22) (dfin : delta.IsFin)
      (meets : ∃ good, C.Meets good) :
      IsTask M G kids (.dense k m C (rescale M propose) ids delta gather) (k + m) k ids

section

variable {M : ArithModel} {κ : Kind} {G : eliminate_fronts.Gathered κ} {kids : List eliminate_fronts.Left}
  {t : eliminate_fronts.Task κ} {n k : ℕ} {ids : Fin n → ℕ}

lemma IsTask.gathers (h : IsTask M G kids t n k ids) (S : List (Source κ)) (p : ℕ → ℤ) (amax : ℕ → F) (N : ℕ)
    (e : G = gathered ids S p amax N) : Gathers kids S p t n k ids := by
  cases h with
  | none propose ids gather h few => exact .none amax N (h.trans e)
  | dense C propose ids delta gather h => exact .dense amax N (h.trans e)

lemma IsTask.facts (h : IsTask M G kids t n k ids) (cx : Bool) (sup : eliminate_fronts.Supplied M n G) :
    t.Facts M cx kids := by
  cases h with
  | none propose ids gather h few => exact ⟨few, rescales M propose, h ▸ sup⟩
  | dense C propose ids delta gather h kpos k16 n22 dfin meets =>
    exact ⟨kpos, k16, n22, dfin, meets, rescales M propose, h ▸ sup⟩

lemma IsTask.energy (h : IsTask M G kids t n k ids) (x : ℕ → ℂ) : t.energy kids x = qf (G.matrix n) (x ∘ ids) := by
  cases h with
  | none propose ids gather h few =>
    change qf ((gather kids).matrix _) _ = _
    rw [h]
  | dense C propose ids delta gather h =>
    change qf ((gather kids).matrix _) _ = _
    rw [h]

/-- **The complement of a front has a real diagonal**, and in a real run no imaginary part. -/
theorem IsTask.complement (h : IsTask M G kids t n k ids) (cx : Bool) (sup : eliminate_fronts.Supplied M n G)
    (s : eliminate_fronts.Left) (out : s ∈ eliminate_fronts.turn M cx t kids) :
    (∀ a, (s.form.N a a).2 = 0) ∧ (κ = .real → ∀ a b, (s.form.N a b).2 = 0) := by
  cases h with
  | none propose ids gather h few =>
    obtain ⟨T, hT, lam, _, form, hf, e⟩ := out
    obtain rfl : s = _ := e
    rw [h] at hT hf
    obtain ⟨fin, real, diag⟩ := pack_facts M cx propose _ _ _ _ form hf
    have im := assembled_imzero M n G sup T hT (fun i hi => fin ⟨i, hi⟩)
    exact ⟨diag fun i => im i, real⟩
  | @dense k m C propose ids delta gather h kpos k16 n22 dfin meets =>
    obtain ⟨good, meets⟩ := meets
    obtain ⟨T, hT, O, hO, form, hf, e⟩ := out
    obtain rfl : s = _ := e
    rw [h] at hT hO
    have diagfin : ∀ i < k + m, (eliminate_fronts.word (T i i)).IsFin :=
      elimination.factor.eliminate_front_dense.diag_fin M cx C.sub C.absSameP C.absRectP C.absSame C.absRect C.quant
        C.scale C.shift good meets.good0 meets.hsub meets.hreal meets.hq meets.hsameP meets.hrectP meets.habs
        meets.habr meets.hscale meets.hshift C.block C.nChan k m meets.block_pos kpos delta G.amax G.N _ O hO
    have im := assembled_imzero M (k + m) G sup T hT diagfin
    have con := elimination.factor.eliminate_front_dense.contract M cx C.sub C.absSameP C.absRectP C.absSame C.absRect
      C.quant C.scale C.shift good meets.good0 meets.hsub meets.hreal meets.hq meets.hsameP meets.hrectP meets.habs
      meets.habr meets.hscale meets.hshift C.block C.nChan k m meets.block_pos kpos k16 n22 delta dfin G.amax
      (fun i => nonNegOrInf_of_fin (sup.sizes i).1 (sup.sizes i).2.1) G.N (lt_of_le_of_lt sup.NB (by norm_num)) _
      (fun i _ => im i) O hO
    obtain ⟨-, -, -, diagO, -, -⟩ := con
    obtain ⟨-, real, diag⟩ := pack_facts M cx propose _ _ _ _ form hf
    exact ⟨diag fun i => diagO (k + i) (Nat.le_add_right _ _) (by have := i.isLt; omega), real⟩

end

/-! ## The loop -/

/-- The facts about leaves that are kept as stored forms. -/
structure StoredFacts (M : ArithModel) {κ : Kind} {n : ℕ} (ids : Fin n → ℕ) (p : ℕ → ℤ) (Q : List (Stored κ)) :
    Prop where
  lies : ∀ q ∈ Q, Lies ids (childPart q.s)
  mono : ∀ q ∈ Q, Monotone q.s.form.ids
  holds : ∀ q ∈ Q, ∀ a b, b ≤ a → ∀ c : Fin (eliminate_fronts.parts κ),
    word_int 3 (q.w a b c) = if (c : ℕ) = 0 then (q.s.form.N a b).1 else (q.s.form.N a b).2
  realN : κ = .real → ∀ q ∈ Q, ∀ a b, b ≤ a → (q.s.form.N a b).2 = 0
  diagN : ∀ q ∈ Q, ∀ a, (q.s.form.N a a).2 = 0
  reads : ∀ q ∈ Q, ∀ a b, b ≤ a → ¬ (unpack_rows M (q.s.form.e a - p (place ids (q.s.form.ids a)) - 92
    + (q.s.form.e b - p (place ids (q.s.form.ids b)))) true false (q.w a b) (fun _ => float64Zero)
    (fun _ => float64Zero) float64Zero).bad
  losses : ∀ q ∈ Q, ∀ a, NonNegOrInf (q.s.form.loss a)

/-- The complements of the children that are not empty, with their words. An empty complement is `None` in the program
and is left out (`numeric.py` 285: `x is not None`), so it is not counted in the number of parts. -/
def childForms {κ : Kind} (done : ℕ → eliminate_fronts.Left)
    (words : ∀ g : ℕ, Fin (done g).m → Fin (done g).m → Fin (eliminate_fronts.parts κ) → ℕ → BitVec 32)
    (kids : List ℕ) : List (Stored κ) :=
  (kids.filter fun g => decide ((done g).m ≠ 0)).map fun g => ⟨done g, words g⟩

/-- Leaving out the empty complements does not change the sum of the values. -/
lemma childForms_sum {κ : Kind} (done : ℕ → eliminate_fronts.Left)
    (words : ∀ g : ℕ, Fin (done g).m → Fin (done g).m → Fin (eliminate_fronts.parts κ) → ℕ → BitVec 32)
    (kids : List ℕ) (x : ℕ → ℂ) :
    ((childForms done words kids).map fun q => q.s.value x).sum = (kids.map fun g => (done g).value x).sum := by
  induction kids with
  | nil => rfl
  | cons g l ih =>
    unfold childForms at ih ⊢
    rw [List.filter_cons]
    by_cases h : (done g).m = 0
    · have z : (done g).value x = 0 := by
        have e : IsEmpty (Fin (done g).m) := by rw [h]; exact Fin.isEmpty
        unfold eliminate_fronts.Left.value Cells.qf dotProduct
        rw [Finset.univ_eq_empty, Finset.sum_empty, Complex.zero_re]
      rw [if_neg (by simpa using h), ih, List.map_cons, List.sum_cons, z, zero_add]
    · rw [if_pos (by simpa using h), List.map_cons, List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons]

/-- **The loop over the fronts, for dense fronts and fronts without pivots, without `represents`, `Supplied` and
`Rescales`.** Front `f` has order `order f`, `npiv f` pivots, the unknowns `ids f`, the proposal `p f`, row maxima
`amax f`, the plain leaves `P f`, the leaves kept as stored forms `SL f`, and it reads the complement of its child `g`
as the words `words f g`. -/
theorem contract_gathered (M : ArithModel) (cx : Bool) {κ : Kind} (cx_eq : cx = true ↔ κ = .complex)
    (nF : ℕ) (children : ℕ → List ℕ) (task : ℕ → eliminate_fronts.Task κ) (some_front : 0 < nF)
    (earlier : ∀ f < nF, ∀ g ∈ children f, g < f)
    (once : ((List.range nF).flatMap children).Perm (List.range (nF - 1)))
    (x : ℕ → ℂ) (done : ℕ → eliminate_fronts.Left)
    (out : done ∈ eliminate_fronts nF children (fun f kids => eliminate_fronts.turn M cx (task f) kids)
      eliminate_fronts.Left.empty)
    (order npiv : ℕ → ℕ) (ids : ∀ f, Fin (order f) → ℕ) (p : ℕ → ℕ → ℤ) (amax : ℕ → ℕ → F)
    (P : ℕ → List (Plain κ))
    (words : ℕ → ∀ g : ℕ, Fin (done g).m → Fin (done g).m → Fin (eliminate_fronts.parts κ) → ℕ → BitVec 32)
    (SL : ℕ → List (Stored κ))
    (sorted : ∀ f < nF, StrictMono (ids f))
    (plain_lies : ∀ f < nF, ∀ q ∈ P f, Lies (ids f) (plainSource M κ (ids f) (p f) q).toPart)
    (plain_good : ∀ f < nF, ∀ q ∈ P f, ∀ a b, b ≤ a →
      ¬ (add_lower M (-p f (place (ids f) (q.lids a)) - p f (place (ids f) (q.lids b)))
        (decide (place (ids f) (q.lids a) < place (ids f) (q.lids b))) (decide (a = b)) (q.x0 a b) (q.y0 a b)
        (fun _ => float64Zero) (fun _ => float64Zero) float64Zero float64Zero).bad)
    (leaves : ∀ f < nF, StoredFacts M (ids f) (p f) (SL f))
    (holds : ∀ f < nF, ∀ g ∈ children f, ∀ a b, b ≤ a → ∀ c : Fin (eliminate_fronts.parts κ),
      word_int 3 (words f g a b c)
        = if (c : ℕ) = 0 then ((done g).form.N a b).1 else ((done g).form.N a b).2)
    (reads : ∀ f < nF, ∀ g ∈ children f, ∀ a b, b ≤ a →
      ¬ (unpack_rows M ((done g).form.e a - p f (place (ids f) ((done g).form.ids a)) - 92
        + ((done g).form.e b - p f (place (ids f) ((done g).form.ids b)))) true false (words f g a b)
        (fun _ => float64Zero) (fun _ => float64Zero) float64Zero).bad)
    (left : ∀ f < nF, ∀ g ∈ children f, ∀ i : Fin (order g), npiv g ≤ (i : ℕ) → ∃ j, ids f j = ids g i)
    (few : ∀ f < nF, (children f).length + (SL f).length ≤ 2 ^ 20)
    (NB : ∀ f < nF, (P f).length + ((children f).length + (SL f).length) ≤ 2 ^ 21)
    (rows : ∀ f < nF, RowMax M (adds (ids f)
      (sources M κ (ids f) (p f) (P f) (childForms done (words f) (children f) ++ SL f))) (amax f))
    (shape : ∀ f < nF, IsTask M
      (gathered (ids f) (sources M κ (ids f) (p f) (P f) (childForms done (words f) (children f) ++ SL f)) (p f)
        (amax f) ((P f).length + (childForms done (words f) (children f) ++ SL f).length))
      ((children f).map done) (task f) (order f) (npiv f) (ids f)) :
    (∀ f < nF, (done f).Good) ∧
    (∑ f ∈ Finset.range nF, (done f).piv x) + (done (nF - 1)).value x
      ≤ (∑ f ∈ Finset.range nF, (((P f).map fun q => (plainSource M κ (ids f) (p f) q).toPart.value x).sum
            + ((SL f).map fun q => q.s.value x).sum))
        + ∑ f ∈ Finset.range nF, (done f).neg x := by
  have each := eliminate_fronts.each_turn nF children _ _ earlier done out
  have step : ∀ f, f < nF →
      (task f).Facts M cx ((children f).map done) ∧
      (task f).energy ((children f).map done) x
        = (((P f).map fun q => (plainSource M κ (ids f) (p f) q).toPart.value x).sum
            + ((SL f).map fun q => q.s.value x).sum) + ((children f).map fun g => (done g).value x).sum ∧
      (done f).Good ∧ StrictMono (done f).form.ids ∧ (∀ a, ((done f).form.N a a).2 = 0) ∧
      (κ = .real → ∀ a b, ((done f).form.N a b).2 = 0) := by
    intro f
    induction f using Nat.strong_induction_on with
    | _ f ih =>
      intro hf
      have child : ∀ g ∈ children f, g < nF ∧ Lies (ids f) (childPart (done g)) ∧ (done g).Good ∧
          StrictMono (done g).form.ids ∧ (∀ a, ((done g).form.N a a).2 = 0) ∧
          (κ = .real → ∀ a b, ((done g).form.N a b).2 = 0) := by
        intro g hg
        have gf : g < f := earlier f hf g hg
        have gn : g < nF := lt_trans gf hf
        obtain ⟨-, -, good, mono, diag, real⟩ := ih g gf gn
        refine ⟨gn, ?_, good, mono, diag, real⟩
        obtain ⟨φ, inj, above, ei⟩ := turn_form M cx
          ((shape g gn).gathers _ _ (amax g) _ rfl) (done g) (each g gn)
        refine ⟨?_, fun a => ?_⟩
        · exact mono.injective
        · obtain ⟨j, hj⟩ := left f hf g hg (φ a) (above a)
          exact ⟨j, hj.trans (congrFun ei a).symm⟩
      have old : ∀ q ∈ childForms done (words f) (children f) ++ SL f,
          (∃ g ∈ children f, q = ⟨done g, words f g⟩) ∨ q ∈ SL f := by
        intro q hq
        rcases List.mem_append.1 hq with h | h
        · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 h
          exact Or.inl ⟨g, (List.mem_filter.1 hg).1, rfl⟩
        · exact Or.inr h
      have call : CallFacts M (ids f) (p f) (P f) (childForms done (words f) (children f) ++ SL f) := by
        have len : (childForms done (words f) (children f) ++ SL f).length
            ≤ (children f).length + (SL f).length := by
          rw [List.length_append]
          refine Nat.add_le_add_right ?_ _
          unfold childForms
          rw [List.length_map]
          exact List.length_filter_le _ _
        refine ⟨sorted f hf, plain_lies f hf, plain_good f hf, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_,
          fun r q hq => ?_, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_,
          (Nat.add_le_add_left len _).trans (NB f hf), len.trans (few f hf)⟩
        all_goals rcases old q hq with ⟨g, hg, rfl⟩ | h
        · exact (child g hg).2.1
        · exact (leaves f hf).lies q h
        · exact (child g hg).2.2.2.1.monotone
        · exact (leaves f hf).mono q h
        · exact holds f hf g hg
        · exact (leaves f hf).holds q h
        · exact fun a b _ => (child g hg).2.2.2.2.2 r a b
        · exact (leaves f hf).realN r q h
        · exact (child g hg).2.2.2.2.1
        · exact (leaves f hf).diagN q h
        · exact reads f hf g hg
        · exact (leaves f hf).reads q h
        · exact fun a => nonNegOrInf_of_fin ((child g hg).2.2.1.1 a).1 ((child g hg).2.2.1.1 a).2.le
        · exact (leaves f hf).losses q h
      obtain ⟨sup, sum⟩ := supplied M call (amax f) (rows f hf)
      have facts := (shape f hf).facts cx sup
      have good := (eliminate_fronts.turn.spec M cx cx_eq (task f) _ facts (done f) (each f hf)).1
      have mono := form_increasing M cx ((shape f hf).gathers _ _ (amax f) _ rfl) (sorted f hf) (done f) (each f hf)
      obtain ⟨diag, real⟩ := (shape f hf).complement cx sup (done f) (each f hf)
      refine ⟨facts, ?_, good, mono, diag, real⟩
      rw [(shape f hf).energy x, sum x, List.map_append, List.sum_append]
      have c := childForms_sum done (words f) (children f) x
      rw [c]
      ring
  exact eliminate_fronts.contract M cx cx_eq nF children task some_front earlier once x
    (fun f => ((P f).map fun q => (plainSource M κ (ids f) (p f) q).toPart.value x).sum
      + ((SL f).map fun q => q.s.value x).sum) done out (fun f hf => (step f hf).1) (fun f hf => (step f hf).2.1)

#print axioms contract_gathered
#print axioms IsTask.complement

end elimination.gap_gather
