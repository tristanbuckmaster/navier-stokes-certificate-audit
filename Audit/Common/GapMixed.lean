import Audit.Common.GapPartsLoop
import Audit.Common.GapGatherLoop
import Audit.Common.GapDenseJoin

/-!
# One loop over the fronts with all three kinds of front

`contract` is the inequality (E) of `eliminate_fronts` with the leaves on the right side, where every front is either
* **given** (`GivenAt`): described by `gap_parts.Front`, which is the way for a **packed** front (its data are loaded
  from, or are those of a run with, the forms of its leaves and of the complements of its children); or
* **gathered** (`GatheredAt`): a front without pivots or a dense front, which gathers the words of its plain leaves, of
  its stored forms and of the complements of its children (the models of `GapGather*.lean`).

**Derived here**, front by front: `represents`; for gathered fronts also `Supplied` and `Rescales`, and for dense
fronts `Calls.Meets` with every called function given (`calls90`, `GapDenseJoin.lean`: `crt_tile`, `to_integers`,
`abs_sums`, `scale_pow2`, `add_to_diagonal`). From one front to the next: good complements, increasing unknowns, no
imaginary part in a real run, and a real diagonal (for gathered fronts). For a packed turn the real diagonal is
`turn_packed_diag`.

**Assumed**, and who supplies it.
* For a given (packed) front: `facts` (`PackedTurn`; `Given.turn` or `turn_packed.spec`, and behind them `PackedFacts`
  or the old run; `PackedFacts.lean` derives `PackedFacts` from the calls in `factor.lean`, under `FrontRun`, and
  nothing derives the old run), and in a complex run `diag`: its complement has a real
  diagonal. Supplier: `turn_packed_diag`, from conclusion 5 of `PackedFront.schur_complement.contract`, when the data
  of the turn hold the words that this function stores (which nothing in Lean derives).
* For a gathered front: the hypotheses of `gap_gather.contract_gathered` without `Calls.Meets`.
* The plan of `symbolic_fronts`. Lost reports and the number of rows of a pass stay inside these (`Assumptions.md`, section 8, N27 (e)
  and (f)).

**Models written by hand**, which nothing in Lean compares with the program: the gathering, `RowMax`, `rescale`, the
wrappers of the kernels, `packLeaf`, `Loads`, and `eliminate_front_dense` with the calls `calls90`.

Not proved: an example with a dense front, or with two fronts. The example at the end has one packed front.
-/

open NSOrbit NSOrbit.KitFloat Common
open scoped BigOperators Matrix

namespace elimination.gap_mixed

open elimination.numeric
open elimination.front_represents (Part Source Lies place adds gathered childPart)
open elimination.kernels.factor (add_lower unpack_rows)
open elimination.gap_gather (Plain Stored plainSource sources childForms childForms_sum RowMax rescale IsTask
  StoredFacts CallFacts supplied)
open elimination.gap_parts (Form Front Entered PackedLeaf CallData Shape complement turn_noImag entered_spec kept)
open arith.residue_product (choose_moduli)
open arith.kernels.residue_product (word_int)
open Common.GapDense (calls90 cxFlag meets90)
open Common.GapSub (crtSub quantRun OnGrid)

/-- The task of a gathered front as the program has it: no pivots, or dense with all calls given. It gathers `G`. -/
inductive Unpacked (M : ArithModel) {κ : Kind} (r : List (ℕ × ℕ)) (G : eliminate_fronts.Gathered κ)
    (kids : List eliminate_fronts.Left) : eliminate_fronts.Task κ → (n k : ℕ) → (Fin n → ℕ) → Prop
  | none {n : ℕ} (propose : PairMat κ n n → Prog (Fin 8 → Fin n → Fin 1025)) (ids : Fin n → ℕ)
      (gather : List eliminate_fronts.Left → eliminate_fronts.Gathered κ) (h : gather kids = G)
      (few : n ≤ 2 ^ 22) : Unpacked M r G kids (.none n (rescale M propose) ids gather) n 0 ids
  | dense {k m : ℕ} (nChan : ℕ) (propose : PairMat κ m m → Prog (Fin 8 → Fin m → Fin 1025))
      (ids : Fin (k + m) → ℕ) (delta : Float64Val)
      (gather : List eliminate_fronts.Left → eliminate_fronts.Gathered κ) (h : gather kids = G) (kpos : 0 < k)
      (k16 : k ≤ 65536) (n22 : k + m < 2 ^ 22) (dfin : delta.IsFin) :
      Unpacked M r G kids (.dense k m (calls90 M κ r nChan) (rescale M propose) ids delta gather) (k + m) k ids

/-- A turn of the program's task is a turn of a task of `IsTask`. -/
private lemma Unpacked.isTask {M : ArithModel} (cx : Bool) {κ : Kind} {r : List (ℕ × ℕ)}
    (run : r ∈ choose_moduli 180 (cxFlag κ)) {G : eliminate_fronts.Gathered κ} {kids : List eliminate_fronts.Left}
    {t : eliminate_fronts.Task κ} {n k : ℕ} {ids : Fin n → ℕ} (h : Unpacked M r G kids t n k ids)
    (sup : eliminate_fronts.Supplied M n G) (s : eliminate_fronts.Left)
    (out : s ∈ eliminate_fronts.turn M cx t kids) :
    Shape t n k ids ∧ ∃ t', IsTask M G kids t' n k ids ∧ s ∈ eliminate_fronts.turn M cx t' kids := by
  cases h with
  | none propose ids gather h few =>
    exact ⟨Shape.none _ _ _ _, _, IsTask.none propose ids gather h few, out⟩
  | @dense k m nChan propose ids delta gather h kpos k16 n22 dfin =>
    exact ⟨Shape.dense _ _ _ _ _ _ _, _, IsTask.dense (calls90 M κ r nChan) propose ids delta gather h kpos k16 n22
      dfin ⟨OnGrid, meets90 M κ run nChan⟩, out⟩

/-! ### The real diagonal of the complement of a packed turn

The complement that a packed turn hands on holds the whole numbers `W.Ns` that `schur_complement` stores. At a diagonal
place its conclusion 5 gives that they have no imaginary part. -/

/-- The number `z` is an imaginary word that `schur_complement` stores at a diagonal place, under the hypotheses of
`PackedFront.schur_complement.contract` (`Audit/elimination/factor.lean`); their suppliers stand there. `imag`, that is,
the loaded entry has no imaginary part, is the real diagonal of the parts. -/
def DiagImag (M : ArithModel) (z : ℤ) : Prop :=
  ∃ (F : ℕ → ℕ → ℂ) (σ : ℕ → ℂ) (i K : ℕ) (pending : Float64Val) (loaded : elimination.factor.DPair 2)
    (sub : elimination.factor.DPair 2 → Prog (elimination.factor.DPair 2)) (x : Fin 2 → ℝ) (Np : ℕ)
    (W : elimination.factor.DPair 2) (N : Fin 2 → ℤ),
    (∀ c, ‖σ c‖ ≤ 1 ∧ (σ c).im = 0) ∧ (∑ c ∈ Finset.range K, ‖F i c‖ ^ 2 ≤ 1) ∧
    (∀ V W, W ∈ sub V → ∀ c, elimination.factor.Sub1
      (elimination.factor.part c (elimination.factor.update_Z F F σ 0 K (i, i))) (V c) (W c)) ∧
    (∑ c, |x c - elimination.factor.val2 (loaded c)| ≤ (2 : ℕ) * u ^ 2 * (25 * Np)) ∧
    (∑ c, (|(loaded c).1.val| + |(loaded c).2.val|) ≤ 8 * (2 : ℕ) * (1 + 2 ^ (-50 : ℤ))) ∧
    (∀ c : Fin 2, c.val ≠ 0 → loaded c = (float64Zero, float64Zero) ∧ x c = 0) ∧
    (W, N) ∈ elimination.factor.PackedFront.schur_complement M pending true loaded sub ∧ z = N 1

lemma DiagImag.eq_zero {M : ArithModel} {z : ℤ} (h : DiagImag M z) : z = 0 := by
  obtain ⟨F, σ, i, K, pending, loaded, sub, x, Np, W, N, signs, row, subtracts, load, words, imag, out, e⟩ := h
  have c := elimination.factor.PackedFront.schur_complement.contract M (d := 2) (by norm_num) le_rfl F σ i i K signs
    row row pending true loaded sub subtracts x Np load words (fun _ => ⟨rfl, imag⟩) W N out
  rw [e]
  exact ((c.2.2.2.2 rfl).1 1 (by decide)).2

/-- **The hypothesis `diag` of `GivenAt`** for a packed turn: it follows if each imaginary diagonal word of the data of
the turn is one that `schur_complement` stores. That the data of the turn are those words is how the task is built (as
`data_eq` of `packed_supply.Given`); no theorem ties the two. -/
theorem turn_packed_diag (M : ArithModel) (cx : Bool) (k m : ℕ) (ids : Fin (k + m) → ℕ) (δ : Float64Val)
    (W : eliminate_fronts.PackedData k m) (stored : cx = true → ∀ a, DiagImag M (W.Ns a a).2)
    (s : eliminate_fronts.Left) (out : s ∈ eliminate_fronts.turn_packed M cx k m ids δ W) :
    cx = true → ∀ a, (s.form.N a a).2 = 0 := by
  obtain ⟨o, -, e⟩ := out
  obtain rfl : s = _ := e
  exact fun h a => (stored h a).eq_zero

/-- A front given by what it is made of (`Front`; this is the way for packed fronts), with its `facts` and the real
diagonal of its complement `s`. -/
structure GivenAt (M : ArithModel) (cx : Bool) {κ : Kind} (kids : List eliminate_fronts.Left) (leaves : List Part)
    (t : eliminate_fronts.Task κ) (n k : ℕ) (ids : Fin n → ℕ) (s : eliminate_fronts.Left) : Prop where
  front : Front M cx kids leaves t n k ids
  facts : t.Facts M cx kids
  diag : cx = true → ∀ a, (s.form.N a a).2 = 0

/-- A gathered front: the hypotheses of `gap_gather.contract_gathered` for one front, without `Calls.Meets`. `P` the
plain leaves, `SL` the leaves kept as stored forms, `p` the proposal, `amax` the row maxima, `words g` the words of the
complement of the child `g`. `entered`: what is gathered for the leaves is, in some order, the leaves themselves or the
forms packed from them (large fronts without pivots, `numeric.py` 289-297). -/
structure GatheredAt (M : ArithModel) (cx : Bool) {κ : Kind} (r : List (ℕ × ℕ)) (kids : List ℕ)
    (done : ℕ → eliminate_fronts.Left) (leaves : List Part) (t : eliminate_fronts.Task κ) (n k : ℕ) (ids : Fin n → ℕ)
    (P : List (Plain κ)) (SL : List (Stored κ)) (p : ℕ → ℤ) (amax : ℕ → Float64Val)
    (words : ∀ g : ℕ, Fin (done g).m → Fin (done g).m → Fin (eliminate_fronts.parts κ) → ℕ → BitVec 32) : Prop where
  entered : ∃ E, List.Forall₂ (Entered M cx κ) leaves E ∧
    E.Perm (P.map (fun q => (plainSource M κ ids p q).toPart) ++ SL.map fun q => childPart q.s)
  plain_lies : ∀ q ∈ P, Lies ids (plainSource M κ ids p q).toPart
  plain_good : ∀ q ∈ P, ∀ a b, b ≤ a → ¬ (add_lower M (-p (place ids (q.lids a)) - p (place ids (q.lids b)))
    (decide (place ids (q.lids a) < place ids (q.lids b))) (decide (a = b)) (q.x0 a b) (q.y0 a b)
    (fun _ => float64Zero) (fun _ => float64Zero) float64Zero float64Zero).bad
  stored : StoredFacts M ids p SL
  holds : ∀ g ∈ kids, ∀ a b, b ≤ a → ∀ c : Fin (eliminate_fronts.parts κ),
    word_int 3 (words g a b c) = if (c : ℕ) = 0 then ((done g).form.N a b).1 else ((done g).form.N a b).2
  reads : ∀ g ∈ kids, ∀ a b, b ≤ a → ¬ (unpack_rows M ((done g).form.e a - p (place ids ((done g).form.ids a)) - 92
    + ((done g).form.e b - p (place ids ((done g).form.ids b)))) true false (words g a b)
    (fun _ => float64Zero) (fun _ => float64Zero) float64Zero).bad
  few : kids.length + SL.length ≤ 2 ^ 20
  NB : P.length + (kids.length + SL.length) ≤ 2 ^ 21
  rows : RowMax M (adds ids (sources M κ ids p P (childForms done words kids ++ SL))) amax
  shape : Unpacked M r
    (gathered ids (sources M κ ids p P (childForms done words kids ++ SL)) p amax
      (P.length + (childForms done words kids ++ SL).length)) (kids.map done) t n k ids

/-- **(E) for the loop with all three kinds of front.** Front `f` has order `order f`, `npiv f` pivots, unknowns
`ids f` and the leaves `leaves f`, matrices `F_i`. `run`: the list of moduli of `moduli_plan(180, cx)`. `made`: every
front is a packed or a gathered one. -/
theorem contract (M : ArithModel) (cx : Bool) {κ : Kind} (cx_eq : cx = true ↔ κ = .complex)
    (r : List (ℕ × ℕ)) (run : r ∈ choose_moduli 180 (cxFlag κ))
    (nF : ℕ) (children : ℕ → List ℕ) (task : ℕ → eliminate_fronts.Task κ) (some_front : 0 < nF)
    (earlier : ∀ f < nF, ∀ g ∈ children f, g < f)
    (once : ((List.range nF).flatMap children).Perm (List.range (nF - 1)))
    (x : ℕ → ℂ) (done : ℕ → eliminate_fronts.Left)
    (out : done ∈ eliminate_fronts nF children (fun f kids => eliminate_fronts.turn M cx (task f) kids)
      eliminate_fronts.Left.empty)
    (order npiv : ℕ → ℕ) (ids : ∀ f, Fin (order f) → ℕ) (leaves : ℕ → List Part)
    (sorted : ∀ f < nF, StrictMono (ids f))
    (leaf_lies : ∀ f < nF, ∀ s ∈ leaves f, Lies (ids f) s)
    (left : ∀ f < nF, ∀ g ∈ children f, ∀ i : Fin (order g), npiv g ≤ (i : ℕ) → ∃ j, ids f j = ids g i)
    (made : ∀ f < nF,
      GivenAt M cx ((children f).map done) (leaves f) (task f) (order f) (npiv f) (ids f) (done f) ∨
      ∃ P SL p amax words, GatheredAt M cx r (children f) done (leaves f) (task f) (order f) (npiv f) (ids f)
        P SL p amax words) :
    (∀ f < nF, (done f).Good) ∧
    (∑ f ∈ Finset.range nF, (done f).piv x) + (done (nF - 1)).value x
      ≤ (∑ f ∈ Finset.range nF, ((leaves f).map fun s => s.value x).sum)
        + ∑ f ∈ Finset.range nF, (done f).neg x := by
  have each := eliminate_fronts.each_turn nF children _ _ earlier done out
  have real_cx : cx = false → κ = .real := fun h => by
    cases κ with
    | real => rfl
    | complex => exact absurd (cx_eq.2 rfl) (by rw [h]; decide)
  have step : ∀ f, f < nF →
      (done f).Good ∧
      (∀ y : ℕ → ℂ, (done f).piv y + (done f).value y
        ≤ ((leaves f).map fun s => s.value y).sum + ((children f).map fun g => (done g).value y).sum
          + (done f).neg y) ∧
      (∃ φ : Fin (done f).m → Fin (order f), StrictMono φ ∧ (∀ a, npiv f ≤ (φ a : ℕ)) ∧
        (done f).form.ids = ids f ∘ φ) ∧
      (cx = true → ∀ a, ((done f).form.N a a).2 = 0) ∧
      (cx = false → ∀ a b, ((done f).form.N a b).2 = 0) := by
    intro f
    induction f using Nat.strong_induction_on with
    | _ f ih =>
      intro hf
      have child : ∀ g ∈ children f, Lies (ids f) (childPart (done g)) ∧ (done g).Good ∧
          StrictMono (done g).form.ids ∧ (cx = true → ∀ a, ((done g).form.N a a).2 = 0) ∧
          (cx = false → ∀ a b, ((done g).form.N a b).2 = 0) := by
        intro g hg
        have gf : g < f := earlier f hf g hg
        have gn : g < nF := lt_trans gf hf
        obtain ⟨good, -, ⟨φ, mono, above, ei⟩, diag, real⟩ := ih g gf gn
        have m : StrictMono (done g).form.ids := by rw [ei]; exact (sorted g gn).comp mono
        refine ⟨?_, good, m, diag, real⟩
        refine ⟨m.injective, fun a => ?_⟩
        obtain ⟨j, hj⟩ := left f hf g hg (φ a) (above a)
        exact ⟨j, hj.trans (congrFun ei a).symm⟩
      rcases made f hf with h | ⟨P, SL, p, amax, words, h⟩
      · -- a given front
        obtain ⟨front, facts, diag⟩ := h
        have shape : Shape (task f) (order f) (npiv f) (ids f) := front.shape
        have kids : ∀ F ∈ kept ((children f).map done), Lies (ids f) F.part ∧ F.NoImag cx := by
          intro F hF
          obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hF
          obtain ⟨g, hg, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hs).1
          obtain ⟨⟨inj, mem⟩, -, -, -, real⟩ := child g hg
          exact ⟨⟨inj, mem⟩, real⟩
        have turn := eliminate_fronts.turn.spec M cx cx_eq (task f) _ facts (done f) (each f hf)
        refine ⟨turn.1, fun y => (turn.2 y).trans (add_le_add ?_ le_rfl), complement M cx shape _ (each f hf), diag,
          fun rl => turn_noImag M cx cx_eq shape _ (each f hf) rl (front.noImag_Ns rl)⟩
        have e := front.energy cx_eq (sorted f hf) (leaf_lies f hf) kids y
        rwa [List.map_map] at e
      · -- a gathered front
        have old : ∀ q ∈ childForms done words (children f) ++ SL,
            (∃ g ∈ children f, q = ⟨done g, words g⟩) ∨ q ∈ SL := by
          intro q hq
          rcases List.mem_append.1 hq with hq | hq
          · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hq
            exact Or.inl ⟨g, (List.mem_filter.1 hg).1, rfl⟩
          · exact Or.inr hq
        have call : CallFacts M (ids f) p P (childForms done words (children f) ++ SL) := by
          have len : (childForms done words (children f) ++ SL).length ≤ (children f).length + SL.length := by
            rw [List.length_append]
            refine Nat.add_le_add_right ?_ _
            unfold childForms
            rw [List.length_map]
            exact List.length_filter_le _ _
          refine ⟨sorted f hf, h.plain_lies, h.plain_good, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_,
            fun rl q hq => ?_, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_,
            (Nat.add_le_add_left len _).trans h.NB, len.trans h.few⟩
          all_goals rcases old q hq with ⟨g, hg, rfl⟩ | hs
          · exact (child g hg).1
          · exact h.stored.lies q hs
          · exact (child g hg).2.2.1.monotone
          · exact h.stored.mono q hs
          · exact h.holds g hg
          · exact h.stored.holds q hs
          · refine fun a b _ => (child g hg).2.2.2.2 ?_ a b
            cases cx with
            | false => rfl
            | true => exact absurd ((cx_eq.1 rfl).symm.trans rl) (fun e => Kind.noConfusion e)
          · exact h.stored.realN rl q hs
          · intro a
            cases hcx : cx with
            | true => exact (child g hg).2.2.2.1 hcx a
            | false => exact (child g hg).2.2.2.2 hcx a a
          · exact h.stored.diagN q hs
          · exact h.reads g hg
          · exact h.stored.reads q hs
          · exact fun a => nonNegOrInf_of_fin ((child g hg).2.1.1 a).1 ((child g hg).2.1.1 a).2.le
          · exact h.stored.losses q hs
        obtain ⟨sup, sum⟩ := supplied M call amax h.rows
        obtain ⟨shape, t', task', out'⟩ := h.shape.isTask cx run sup (done f) (each f hf)
        have turn := eliminate_fronts.turn.spec M cx cx_eq t' _ (task'.facts cx sup) (done f) out'
        obtain ⟨diag, real⟩ := task'.complement cx sup (done f) out'
        refine ⟨turn.1, fun y => (turn.2 y).trans (add_le_add ?_ le_rfl), complement M cx shape _ (each f hf),
          fun _ => diag, fun rl => real (real_cx rl)⟩
        rw [task'.energy y, sum y, List.map_append, List.sum_append, childForms_sum]
        obtain ⟨E, entered, perm⟩ := h.entered
        have le := (entered_spec cx_eq y entered (leaf_lies f hf)).2
        rw [(perm.map _).sum_eq, List.map_append, List.sum_append, List.map_map, List.map_map] at le
        have stored : (SL.map ((fun t : Part => t.value y) ∘ fun q => childPart q.s)).sum
            = (SL.map fun q => q.s.value y).sum := rfl
        rw [stored] at le
        have plain : (P.map ((fun t : Part => t.value y) ∘ fun q => (plainSource M κ (ids f) p q).toPart)).sum
            = (P.map fun q => (plainSource M κ (ids f) p q).toPart.value y).sum := rfl
        rw [plain] at le
        linarith
  refine ⟨fun f h => (step f h).1, ?_⟩
  refine eliminate_fronts.telescope nF children (fun f => ((leaves f).map fun s => s.value x).sum)
    (fun s => s.value x) (fun s => s.neg x) (fun s => s.piv x) some_front once done fun f h => ?_
  exact (step f h).2.1 x

/-! ## The hypotheses can hold -/

/-- **One packed front given by a run** (`packed_run.witness`, a form with the entries `2^92` and `2^92 + 2^62`): all
hypotheses of `contract` hold, with data that are not zero. No gathered front and no second front. -/
example : ∃ (M : ArithModel) (task : ℕ → eliminate_fronts.Task .real) (done : ℕ → eliminate_fronts.Left) (F : Form),
    done ∈ eliminate_fronts 1 (fun _ => []) (fun f kids => eliminate_fronts.turn M false (task f) kids)
      eliminate_fronts.Left.empty ∧ (∃ a b, F.2.N a b ≠ (0, 0)) ∧
    ∀ x : ℕ → ℂ, (done 0).piv x + (done 0).value x ≤ F.part.value x + (done 0).neg x := by
  obtain ⟨M, Lb, hO⟩ := NSOrbit.outside_v5_witness
  obtain ⟨r, rrun⟩ := Common.GapSub.plan_exists false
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
  have holds : elimination.gap_parts.Holds I.cx ids elimination.packed_run.Sform F :=
    elimination.gap_parts.Holds.mk (T := elimination.packed_run.Sform) G
      (fun a => (elimination.front_represents.place_self sorted a).symm)
      (fun _ _ _ => ⟨rfl, fun h => absurd h Bool.false_ne_true⟩) (fun _ => rfl) (fun _ => rfl)
  have forms : List.Forall₂ (elimination.gap_parts.Holds I.cx ids) I.forms [F] := by
    change List.Forall₂ (elimination.gap_parts.Holds I.cx ids) [elimination.packed_run.Sform] [F]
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
  have c := contract M false (κ := .real) (by simp) r rrun 1 (fun _ => []) (fun _ => t) Nat.one_pos
    (fun _ _ _ h => absurd h List.not_mem_nil) (by simp) x done out (fun _ => 1 + 1) (fun _ => 1) (fun _ => ids)
    (fun _ => [F.part]) (fun _ _ => sorted)
    (fun _ _ s hs => by obtain rfl := List.mem_singleton.1 hs; exact lies)
    (fun _ _ _ h => absurd h List.not_mem_nil)
    (fun _ _ => Or.inl ⟨front, g.turn ids, fun h => Bool.noConfusion h⟩)
  simpa using c.2

end elimination.gap_mixed

#print axioms elimination.gap_mixed.contract
