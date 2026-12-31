import Audit.Common.PackedRun

/-!
# The packed fronts of `eliminate_fronts.contract`, given by runs

`eliminate_fronts.contract` (`Audit/elimination/numeric.lean`) assumes of each packed front the inequality of its turn
(`eliminate_fronts.PackedTurn`). This file proves it from `elimination.packed_front.facts`
(`Audit/Common/PackedFront.lean`) for the data of a run of the old model `PackedInput`.

* `Given`: what is assumed of one packed front. `Given.turn` supplies `PackedTurn`.
* `Given.of_tests`: the same from `elimination.packed_run.RunTests` (`Audit/Common/PackedRun.lean`), where `pendfin`,
  `no_underflow` and `stored` of `Run` are proved. In place of `stored` it has a bound on `sur` (`sur_le`), which `Audit/Common/PackedStored.lean` supplies
  (`elimination.packed_stored.Given.of_diag`).
* `contract`: `eliminate_fronts.contract` with each packed front given by a run.
* `count_eq`: the number of negative functionals of a packed turn is the `n_neg` of the run.

What the model `PackedInput` takes for granted stands in the header of `PackedFront.lean`. One point of it is a
condition on the program that no statement here contains: `I.k <= I.w`, or a pass over `R` has at most 65,536 rows. For
the trees of the blocks a later test gives it (`checks/clauses.py` 906-913); for the last system it is taken for granted
([glue], `Assumptions.md`, section 8, N27 (f)). Without it the model need not be the program.

No lemma of `Audit/Common/AbsSumsUpper.lean` is used. Of the fields of `Run` only `stored` needs an upper bound of the
sums `r` that no test gives. The bounds of that file speak of the kernel and of the sweep model of the new files, not of
the sums of the old model.
-/

open NSOrbit NSOrbit.KitFloat Common Cells
open NSOrbit.Rnd2aDefs (PackedInput rowRange blocksOf middleOf ceilDiv)
open elimination.numeric elimination.packed_front
open elimination.packed_run (RunTests)

namespace elimination.packed_supply

/-! ## One front -/

/-- **One packed front is given by a run**: `W` holds the data that `eliminate_fronts.turn_packed` gets, `I` the
arguments of `eliminate_front_packed` with the choices of the run, `site` names the call of `reduce_sum`.
No statement here ties `I.forms` to the leaves and to the complements of the children, or `I.ids` to the names of the
task; the hypothesis `represents` of the contract speaks of the matrix of `W` (see `packed_front.matrix_eq`). -/
structure Given (M : ArithModel) (Lb : ArithLibsV5) (cx : Bool) (k m : ℕ) (δ : Float64Val)
    (W : eliminate_fronts.PackedData k m) (I : PackedInput) (site : ℕ) : Prop where
  /-- The kind of the run is that of the parts (`elimination/factor.py` 654). -/
  cx_eq : I.cx = cx
  /-- The shift of the call (`elimination/numeric.py` 307, 348). -/
  delta_eq : I.delta = δ
  /-- The data of the turn are those of this run. Nobody supplies this in Lean: the task is built this way. -/
  data_eq : W = run_data M Lb I site k m
  /-- The hypotheses on the run. The docstrings of the fields of `Run` name their suppliers, and say where there is
  none. -/
  run : Run M Lb I site k m

/-- **The turn of a packed front that is given by a run satisfies the inequality** (`packed_front.facts`). -/
theorem Given.turn {M : ArithModel} {Lb : ArithLibsV5} {cx : Bool} {k m : ℕ} {δ : Float64Val}
    {W : eliminate_fronts.PackedData k m} {I : PackedInput} {site : ℕ} (g : Given M Lb cx k m δ W I site)
    (ids : Fin (k + m) → ℕ) : eliminate_fronts.PackedTurn M cx k m ids δ W := by
  obtain ⟨rfl, rfl, rfl, run⟩ := g
  exact (facts M Lb I site k m run ids).2

/-- Such a turn has a result: the tests of `conclude` pass. -/
theorem Given.exists_result {M : ArithModel} {Lb : ArithLibsV5} {cx : Bool} {k m : ℕ} {δ : Float64Val}
    {W : eliminate_fronts.PackedData k m} {I : PackedInput} {site : ℕ} (g : Given M Lb cx k m δ W I site)
    (ids : Fin (k + m) → ℕ) : ∃ s, s ∈ eliminate_fronts.turn_packed M cx k m ids δ W := by
  obtain ⟨rfl, rfl, rfl, run⟩ := g
  exact (facts M Lb I site k m run ids).1

/-- `Given` from what the program tests and the bound `sur_le` (`packed_run.RunTests.toRun`). That bound is supplied
in `Audit/Common/PackedStored.lean` (`elimination.packed_stored.Given.of_diag`). -/
theorem Given.of_tests {M : ArithModel} {Lb : ArithLibsV5} {cx : Bool} {k m : ℕ} {δ : Float64Val}
    {W : eliminate_fronts.PackedData k m} {I : PackedInput} {site : ℕ} (cx_eq : I.cx = cx) (delta_eq : I.delta = δ)
    (data_eq : W = run_data M Lb I site k m) (tests : RunTests M Lb I site k m) : Given M Lb cx k m δ W I site :=
  ⟨cx_eq, delta_eq, data_eq, tests.toRun⟩

/-! ## The number of negative functionals -/

/-- No diagonal block has more negative pivots than columns. In the program `n_neg` of a block of `w` columns is 0,
`w`, or the number of negative entries on a `w x w` diagonal (`elimination/factor.py` 94-96, 242-252). The old model
leaves `negOf` free, and no Lean theorem supplies this. -/
def Within (I : PackedInput) : Prop :=
  ∀ J < I.nChunks, ∀ b ∈ blocksOf I.block (I.hi J - I.lo J) (I.lo J) (I.hi J), I.negOf b.1 ≤ b.2 - b.1

private lemma middle_bounds (block c0 c1 : ℕ) (bpos : 0 < block) (big : ¬ c1 - c0 ≤ block) :
    c0 ≤ middleOf block c0 c1 ∧ middleOf block c0 c1 ≤ c1 := by
  unfold NSOrbit.Rnd2aDefs.middleOf NSOrbit.Rnd2aDefs.ceilDiv
  set n := (c1 - c0 + block - 1) / block with hn
  have two : 2 ≤ n := by
    rw [hn, Nat.le_div_iff_mul_le bpos]; omega
  have le : n * block ≤ c1 - c0 + block - 1 := Nat.div_mul_le_self _ _
  have half : (n + 1) / 2 ≤ n - 1 := by omega
  have a : (n + 1) / 2 * block ≤ (n - 1) * block := Nat.mul_le_mul_right _ half
  rw [Nat.sub_one_mul] at a
  omega

/-- The blocks of columns lie in `[c0, c1]`, one after the other. -/
private lemma blocks_in_order (block : ℕ) (bpos : 0 < block) : ∀ fuel c0 c1 : ℕ, c0 ≤ c1 →
    (∀ b ∈ blocksOf block fuel c0 c1, c0 ≤ b.1 ∧ b.1 ≤ b.2 ∧ b.2 ≤ c1) ∧
      (blocksOf block fuel c0 c1).Pairwise (fun a b => a.2 ≤ b.1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro c0 c1 h
    simp [NSOrbit.Rnd2aDefs.blocksOf, h]
  | succ fuel ih =>
    intro c0 c1 h
    simp only [NSOrbit.Rnd2aDefs.blocksOf]
    split_ifs with small
    · simp [h]
    obtain ⟨m0, m1⟩ := middle_bounds block c0 c1 bpos small
    obtain ⟨in1, p1⟩ := ih c0 _ m0
    obtain ⟨in2, p2⟩ := ih _ c1 m1
    refine ⟨fun b hb => ?_, List.pairwise_append.2 ⟨p1, p2, fun a ha b hb => ?_⟩⟩
    · rcases List.mem_append.1 hb with hb | hb
      · have := in1 b hb
        omega
      · have := in2 b hb
        omega
    · have := in1 a ha
      have := in2 b hb
      omega

private lemma mem_rowRange {a b x : ℕ} : x ∈ rowRange a b ↔ a ≤ x ∧ x < b := by
  unfold NSOrbit.Rnd2aDefs.rowRange
  rw [List.mem_map]
  constructor
  · rintro ⟨t, ht, rfl⟩
    have := List.mem_range.1 ht
    omega
  · intro h
    exact ⟨x - a, List.mem_range.2 (by omega), by omega⟩

private lemma nodup_rowRange (a b : ℕ) : (rowRange a b).Nodup :=
  List.nodup_range.map (add_right_injective a)

private lemma chunk_in {I : PackedInput} (wpos : 0 < I.w) {J : ℕ} (hJ : J < I.nChunks) : I.lo J ≤ I.hi J := by
  unfold NSOrbit.Rnd2aDefs.PackedInput.nChunks NSOrbit.Rnd2aDefs.ceilDiv at hJ
  have a : (J + 1) * I.w ≤ I.k + I.w - 1 := (Nat.le_div_iff_mul_le wpos).1 hJ
  rw [Nat.add_one_mul] at a
  unfold NSOrbit.Rnd2aDefs.PackedInput.lo NSOrbit.Rnd2aDefs.PackedInput.hi
  omega

/-- The negative columns of chunk `J` lie in the chunk. -/
private lemma neg_in_chunk {I : PackedInput} (bpos : 0 < I.block) (wpos : 0 < I.w) (within : Within I) {J : ℕ}
    (hJ : J < I.nChunks) (x : ℕ)
    (hx : x ∈ (blocksOf I.block (I.hi J - I.lo J) (I.lo J) (I.hi J)).flatMap
      fun b => rowRange (b.2 - I.negOf b.1) b.2) : I.lo J ≤ x ∧ x < I.hi J := by
  obtain ⟨b, hb, xb⟩ := List.mem_flatMap.1 hx
  have inb := (blocks_in_order I.block bpos _ _ _ (chunk_in wpos hJ)).1 b hb
  have few := within J hJ b hb
  have := mem_rowRange.1 xb
  omega

/-- The list `neg` has no column twice. -/
private lemma neg_nodup {I : PackedInput} (bpos : 0 < I.block) (wpos : 0 < I.w) (within : Within I) :
    I.neg.Nodup := by
  unfold NSOrbit.Rnd2aDefs.PackedInput.neg
  refine List.nodup_flatMap.2 ⟨fun J hJ => ?_, ?_⟩
  · have hJ' := List.mem_range.1 hJ
    refine List.nodup_flatMap.2 ⟨fun b _ => nodup_rowRange _ _, ?_⟩
    refine (blocks_in_order I.block bpos _ _ _ (chunk_in wpos hJ')).2.imp_of_mem fun {a b} _ hb ab => ?_
    intro x xa xb
    have inb := (blocks_in_order I.block bpos _ _ _ (chunk_in wpos hJ')).1 b hb
    have few := within J hJ' b hb
    have := mem_rowRange.1 xa
    have := mem_rowRange.1 xb
    omega
  · refine List.pairwise_lt_range.imp_of_mem fun {J J'} hJ hJ' lt => ?_
    intro x xa xb
    have a := neg_in_chunk bpos wpos within (List.mem_range.1 hJ) x xa
    have b := neg_in_chunk bpos wpos within (List.mem_range.1 hJ') x xb
    have le : (J + 1) * I.w ≤ J' * I.w := Nat.mul_le_mul_right _ lt
    rw [Nat.add_one_mul] at le
    unfold NSOrbit.Rnd2aDefs.PackedInput.lo NSOrbit.Rnd2aDefs.PackedInput.hi at a b
    omega

/-- The list `neg` lies below `k`. -/
private lemma neg_lt {I : PackedInput} (bpos : 0 < I.block) (wpos : 0 < I.w) : ∀ c ∈ I.neg, c < I.k := by
  intro c hc
  unfold NSOrbit.Rnd2aDefs.PackedInput.neg at hc
  obtain ⟨J, hJ, hc⟩ := List.mem_flatMap.1 hc
  obtain ⟨b, hb, cb⟩ := List.mem_flatMap.1 hc
  have inb := (blocks_in_order I.block bpos _ _ _ (chunk_in wpos (List.mem_range.1 hJ))).1 b hb
  have c2 := (mem_rowRange.1 cb).2
  have top : I.hi J ≤ I.k := min_le_left _ _
  omega

/-- **The number of negative functionals of a packed turn is `n_neg`**, the length of the list `neg` (lines 740 and
1173 of `elimination/factor.py`). `within`: see `Within`. -/
theorem count_eq {M : ArithModel} {Lb : ArithLibsV5} {cx : Bool} {k m : ℕ} {δ : Float64Val}
    {W : eliminate_fronts.PackedData k m} {I : PackedInput} {site : ℕ} (g : Given M Lb cx k m δ W I site)
    (within : Within I) (ids : Fin (k + m) → ℕ) (s : eliminate_fronts.Left)
    (out : s ∈ eliminate_fronts.turn_packed M cx k m ids δ W) : s.cnt = I.nNeg := by
  obtain ⟨rfl, rfl, rfl, run⟩ := g
  obtain ⟨bpos, wpos, -⟩ := run.require
  obtain ⟨o, ho, e⟩ := out
  obtain ⟨-, -, -, -, rfl⟩ := ho
  obtain rfl : s = _ := e
  change (Finset.univ.filter fun c : Fin k => I.sign c < 0).card = I.neg.length
  have sign : ∀ c : ℕ, I.sign c < 0 ↔ c ∈ I.neg := fun c => by
    unfold NSOrbit.Rnd2aDefs.PackedInput.sign
    split_ifs with h
    · exact ⟨fun _ => h, fun _ => by norm_num⟩
    · exact ⟨fun n => absurd n (by norm_num), fun n => absurd n h⟩
  have img : (Finset.univ.filter fun c : Fin k => I.sign c < 0).image Fin.val = I.neg.toFinset := by
    ext x
    rw [List.mem_toFinset, Finset.mem_image]
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact (sign _).1 (Finset.mem_filter.1 hc).2
    · intro hx
      have xk : x < k := by
        have := neg_lt bpos wpos x hx
        have := run.pivots
        omega
      exact ⟨⟨x, xk⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, (sign x).2 hx⟩, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, img,
    List.toFinset_card_of_nodup (neg_nodup bpos wpos within)]

/-! ## The loop -/

/-- **The facts about one front**, with the complements `kids` of its children: as `eliminate_fronts.Task.Facts`, but a
packed front is given by a run (`Given`, for some arguments `I` and name `site`) instead of the inequality of its
turn. -/
def TaskFacts (M : ArithModel) (Lb : ArithLibsV5) (cx : Bool) {κ : Kind} :
    eliminate_fronts.Task κ → List eliminate_fronts.Left → Prop
  | .none n rescale ids gather, kids => eliminate_fronts.Task.Facts M cx (.none n rescale ids gather) kids
  | .dense k m C rescale ids δ gather, kids =>
    eliminate_fronts.Task.Facts M cx (.dense k m C rescale ids δ gather) kids
  | .packed k m _ δ gather, kids => ∃ I site, Given M Lb cx k m δ (gather kids) I site

private lemma TaskFacts.facts {M : ArithModel} {Lb : ArithLibsV5} {cx : Bool} {κ : Kind}
    {t : eliminate_fronts.Task κ} {kids : List eliminate_fronts.Left} (h : TaskFacts M Lb cx t kids) :
    t.Facts M cx kids := by
  cases t with
  | none n rescale ids gather => exact h
  | dense k m C rescale ids δ gather => exact h
  | packed k m ids δ gather =>
    obtain ⟨I, site, g⟩ := h
    exact g.turn ids

/-- **`eliminate_fronts`: the inequality (E), with every packed front given by a run.** The hypotheses are those of
`eliminate_fronts.contract` (see there), except that `facts` asks `TaskFacts`: for a packed front `Given`, and so
`elimination.packed_front.Run`, in place of the inequality of its turn. `Run` contains fields that nobody supplies.

Concludes:
1. every complement has finite losses `> 0` and every pivot a positive weight (`Good`);
2. **(E)**;
3. for a packed front, and a run that gives it and satisfies `Within`: its number of negative functionals is the `n_neg`
   of the run. -/
theorem contract (M : ArithModel) (Lb : ArithLibsV5) (cx : Bool) {κ : Kind} (cx_eq : cx = true ↔ κ = .complex)
    (nF : ℕ) (children : ℕ → List ℕ) (task : ℕ → eliminate_fronts.Task κ) (some_front : 0 < nF)
    (earlier : ∀ f < nF, ∀ g ∈ children f, g < f)
    (once : ((List.range nF).flatMap children).Perm (List.range (nF - 1)))
    (x : ℕ → ℂ) (leaf : ℕ → ℝ) (done : ℕ → eliminate_fronts.Left)
    (out : done ∈ eliminate_fronts nF children (fun f kids => eliminate_fronts.turn M cx (task f) kids)
      eliminate_fronts.Left.empty)
    (facts : ∀ f < nF, TaskFacts M Lb cx (task f) ((children f).map done))
    (represents : ∀ f < nF, (task f).energy ((children f).map done) x
      = leaf f + ((children f).map fun g => (done g).value x).sum) :
    (∀ f < nF, (done f).Good) ∧
    (∑ f ∈ Finset.range nF, (done f).piv x) + (done (nF - 1)).value x
      ≤ (∑ f ∈ Finset.range nF, leaf f) + ∑ f ∈ Finset.range nF, (done f).neg x ∧
    ∀ f < nF, ∀ (k m : ℕ) (ids : Fin (k + m) → ℕ) (δ : Float64Val)
      (gather : List eliminate_fronts.Left → eliminate_fronts.PackedData k m), task f = .packed k m ids δ gather →
      ∀ (I : PackedInput) (site : ℕ), Given M Lb cx k m δ (gather ((children f).map done)) I site → Within I →
      (done f).cnt = I.nNeg := by
  have base := eliminate_fronts.contract M cx cx_eq nF children task some_front earlier once x leaf done out
    (fun f h => (facts f h).facts) represents
  refine ⟨base.1, base.2, fun f h k m ids δ gather ht I site g within => ?_⟩
  have each := eliminate_fronts.each_turn nF children _ _ earlier done out f h
  rw [ht] at each
  exact count_eq g within ids _ each

/-- The hypotheses of `contract` can all be met with a packed front, and the loop can return: one front, with one pivot
and one further row (the run `packed_run.witness`; the header of `PackedRun.lean` says what that run does not show).
It has no children, so `represents` holds with `leaf 0` the value of its front matrix. -/
example : ∃ (M : ArithModel) (task : ℕ → eliminate_fronts.Task .real) (done : ℕ → eliminate_fronts.Left),
    done ∈ eliminate_fronts 1 (fun _ => []) (fun f kids => eliminate_fronts.turn M false (task f) kids)
      eliminate_fronts.Left.empty ∧
    ∀ x : ℕ → ℂ, (done 0).piv x + (done 0).value x ≤ (task 0).energy [] x + (done 0).neg x := by
  obtain ⟨M, Lb, hO⟩ := NSOrbit.outside_v5_witness
  set I := elimination.packed_run.input false with hI
  set W := run_data M Lb I 0 1 1 with hW
  have g : Given M Lb false 1 1 I.delta W I 0 := ⟨rfl, rfl, rfl, elimination.packed_run.witness M Lb hO⟩
  have within : Within I := fun _ _ _ _ => Nat.zero_le _
  obtain ⟨s, hs⟩ := g.exists_result (fun i => (i : ℕ))
  set t : eliminate_fronts.Task .real := .packed 1 1 (fun i => (i : ℕ)) I.delta (fun _ => W) with ht
  set done := Function.update (fun _ : ℕ => eliminate_fronts.Left.empty) 0 s with hdone
  have out : done ∈ eliminate_fronts 1 (fun _ => []) (fun _ kids => eliminate_fronts.turn M false t kids)
      eliminate_fronts.Left.empty := by
    unfold eliminate_fronts
    exact ⟨_, ⟨s, hs, rfl⟩, rfl⟩
  refine ⟨M, fun _ => t, done, out, fun x => ?_⟩
  have c := contract M Lb false (κ := .real) (by simp) 1 (fun _ => []) (fun _ => t) Nat.one_pos
    (fun _ _ _ h => absurd h List.not_mem_nil) (by simp) x (fun _ => t.energy [] x) done out
    (fun _ _ => ⟨I, 0, g⟩) (fun _ _ => by simp)
  -- the third conclusion applies too: one negative functional for each entry of `neg`
  have _count : (done 0).cnt = I.nNeg := c.2.2 0 Nat.one_pos 1 1 _ _ _ rfl I 0 g within
  simpa using c.2.1

end elimination.packed_supply

/-! ## Axioms -/

#print axioms elimination.packed_supply.Given.turn
#print axioms elimination.packed_supply.Given.of_tests
#print axioms elimination.packed_supply.count_eq
#print axioms elimination.packed_supply.contract
