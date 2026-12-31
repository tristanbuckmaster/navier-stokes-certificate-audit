import Audit.Common.FrontRepresentsWords
import Audit.Common.PackedSupply

/-!
# `represents` for a packed front: the data as sums of the forms of the call

The call `eliminate_front_packed` (`elimination/numeric.py` 313-315) gets a list of stored forms: the complements of the
children, the leaves that are stored forms, and the packed plain leaves (lines 285-297). This file says when the data
`eliminate_fronts.PackedData` of a front are those of such a list `S`, and proves that `x* A x` of `PackedData.matrix`
is then the sum of the values of the forms.

* `Form`, `Form.part`: a stored form with its order, and as a part of a front.
* `Loads ids S W`: the loaded entries `W.x` (lower triangle) and the losses `W.p` are the sums of what the parts of `S`
  put at their places, in the scale `W.e`. This is the form for data that are built from the theorems of `factor.lean`
  (`loaded` builds them). `Loads.qf` gives the sum. `Loads.real_diag` and `Loads.loss_nonneg` give two fields of
  `eliminate_fronts.PackedFacts`.
* `Holds cx ids T F`: the form `T` of a run of the old model (`PackedInput.forms`) is the form `F`: places searched
  in the unknowns of the front (`factor.py` 546, 564; `stored_forms.py` 537), the same whole numbers on the lower
  triangle, exponents and losses. `holds_toRun`: there is such a `T` for every `F`, so this only says which forms are
  handed to the run. `run_qf`: for `packed_front.run_data` and a run whose forms are `S`, one by one.

Not here: which forms `S` holds (`GapPartsLoop.lean`), the packed plain leaves (`GapPartsLeaf.lean`). Nothing compares
the model `PackedInput`, or what `Loads` says of `x` and `p`, with the program.
-/

open NSOrbit NSOrbit.KitFloat Common
open scoped Matrix

namespace elimination.gap_parts

open elimination.numeric elimination.front_represents
open Cells (qf herm)

/-! ## Stored forms as parts -/

/-- A stored form with its order. -/
abbrev Form := Σ m : ℕ, Cells.StoredForm m

/-- The form as a part of a front: `Z = 2^-92 N`, its exponents and losses. -/
noncomputable def Form.part (F : Form) : Part :=
  ⟨F.1, F.2.ids, F.2.e, fun i j => (2 : ℂ) ^ (-92 : ℤ) * ⟨(F.2.N i j).1, (F.2.N i j).2⟩, fun i => (F.2.loss i).val⟩

lemma Form.part_value (F : Form) (x : ℕ → ℂ) : F.part.value x = qf F.2.value (x ∘ F.2.ids) := rfl

/-- A form of a real run has no imaginary numbers. -/
def Form.NoImag (cx : Bool) (F : Form) : Prop := cx = false → ∀ a b, (F.2.N a b).2 = 0

/-! ## The data as sums -/

/-- The exponents of a front as a function of the place. -/
def exps {n : ℕ} (e : Fin n → ℤ) (i : ℕ) : ℤ := if h : i < n then e ⟨i, h⟩ else 0

/-- **The loaded entries and the losses of `W` are what the parts `S` put at their places**, in the scale `W.e`. -/
structure Loads {k m : ℕ} (ids : Fin (k + m) → ℕ) (S : List Part) (W : eliminate_fronts.PackedData k m) : Prop where
  /-- Lines 586-600, 925, 1037: the entry of the front before the losses, lower triangle. -/
  entries : ∀ i j : Fin (k + m), j ≤ i → W.x i j = (S.map fun t => load ids (exps W.e) t i j).sum
  /-- Lines 560-566, without the rounding: the exact loss of the parts. -/
  losses : ∀ i : Fin (k + m), W.p i = (S.map fun t => loadLoss ids (exps W.e) t i).sum

/-- The data `W` with the entries and losses of the parts `S`. -/
noncomputable def loaded {k m : ℕ} (ids : Fin (k + m) → ℕ) (S : List Part) (W : eliminate_fronts.PackedData k m) :
    eliminate_fronts.PackedData k m :=
  { W with
    x := fun i j => (S.map fun t => load ids (exps W.e) t i j).sum
    p := fun i => (S.map fun t => loadLoss ids (exps W.e) t i).sum }

theorem loads_loaded {k m : ℕ} (ids : Fin (k + m) → ℕ) (S : List Part) (W : eliminate_fronts.PackedData k m) :
    Loads ids S (loaded ids S W) := ⟨fun _ _ _ => rfl, fun _ => rfl⟩

/-- **`represents` for data that are loaded from the parts**: `x* A x` of the front matrix is the sum of the parts.
`sorted`: the unknowns of the front. `lies`: those of a part are different and lie in the front. -/
theorem Loads.qf {k m : ℕ} {ids : Fin (k + m) → ℕ} {S : List Part} {W : eliminate_fronts.PackedData k m}
    (h : Loads ids S W) (sorted : StrictMono ids) (lies : ∀ t ∈ S, Lies ids t) (x : ℕ → ℂ) :
    Cells.qf W.matrix (x ∘ ids) = (S.map fun t => t.value x).sum := by
  have e : (fun i : Fin (k + m) => exps W.e i) = W.e := by
    funext i
    unfold exps
    rw [dif_pos i.isLt]
  have q := qf_front sorted (exps W.e) S lies W.x W.p h.entries h.losses x
  rw [e] at q
  exact q

/-- The field `real_diag` of `PackedFacts`: the diagonal of the loaded entries is real if that of each part is. -/
theorem Loads.real_diag {k m : ℕ} {ids : Fin (k + m) → ℕ} {S : List Part} {W : eliminate_fronts.PackedData k m}
    (h : Loads ids S W) (sorted : StrictMono ids) (lies : ∀ t ∈ S, Lies ids t)
    (real : ∀ t ∈ S, ∀ a, (t.Z a a).im = 0) (i : Fin (k + m)) : (W.x i i).im = 0 := by
  rw [h.entries i i le_rfl]
  have each : ∀ t ∈ S, (load ids (exps W.e) t i i).im = 0 := by
    intro t ht
    have inj := (pos_good sorted (lies t ht)).1
    unfold load
    rw [Complex.im_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Complex.im_sum]
    refine Finset.sum_eq_zero fun b _ => ?_
    split_ifs with c lt
    · exfalso; omega
    · obtain rfl : a = b := inj (by omega)
      simp only [two_zpow_real, Complex.im_mul_ofReal]
      rw [real t ht, zero_mul, zero_mul]
    · exact Complex.zero_im
  have all : ∀ L : List Part, (∀ t ∈ L, (load ids (exps W.e) t i i).im = 0) →
      ((L.map fun t => load ids (exps W.e) t i i).sum).im = 0 := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons t L ih =>
      intro z
      rw [List.map_cons, List.sum_cons, Complex.add_im, z t List.mem_cons_self,
        ih fun s hs => z s (List.mem_cons_of_mem _ hs), add_zero]
  exact all S each

/-- The losses of loaded data are `>= 0` if those of the parts are (used by `shifted` of `PackedFacts`). -/
theorem Loads.loss_nonneg {k m : ℕ} {ids : Fin (k + m) → ℕ} {S : List Part} {W : eliminate_fronts.PackedData k m}
    (h : Loads ids S W) (nonneg : ∀ t ∈ S, ∀ a, 0 ≤ t.loss a) (i : Fin (k + m)) : 0 ≤ W.p i := by
  rw [h.losses i]
  refine List.sum_nonneg fun v hv => ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hv
  unfold loadLoss
  refine Finset.sum_nonneg fun a _ => ?_
  split_ifs
  · exact mul_nonneg (nonneg t ht a) (zpow_nonneg (by norm_num) _)
  · exact le_rfl

/-! ## The forms of a run of the old model -/

/-- The form `T` of a run is the stored form `F`, placed in the front with unknowns `ids`: `places` are the searched
places, the whole numbers agree on the lower triangle (the imaginary ones in a complex run), and so do the exponents and
the losses. `diag` and `rowmax` of `T` are not read by the statements that use this. -/
inductive Holds (cx : Bool) {n : ℕ} (ids : Fin n → ℕ) : NSOrbit.Rnd2aDefs.StoredForm → Form → Prop
  | mk {T : NSOrbit.Rnd2aDefs.StoredForm} (F : Cells.StoredForm T.m)
      (places : ∀ a : Fin T.m, T.place a = place ids (F.ids a))
      (words : ∀ a b : Fin T.m, b ≤ a → T.N a b 0 = (F.N a b).1 ∧ (cx = true → T.N a b 1 = (F.N a b).2))
      (expo : ∀ a : Fin T.m, T.expo a = F.e a) (loss : ∀ a : Fin T.m, T.sur a = F.loss a) :
      Holds cx ids T ⟨T.m, F⟩

/-- The argument of the run that stands for the form `F`. -/
noncomputable def toRun {n : ℕ} (ids : Fin n → ℕ) (F : Form) (diag rowmax : ℕ → Float64Val) :
    NSOrbit.Rnd2aDefs.StoredForm :=
  ⟨F.1,
    fun r => if h : r < F.1 then place ids (F.2.ids ⟨r, h⟩) else 0,
    fun r s c => if h : r < F.1 ∧ s < F.1 then
      (if c = 0 then (F.2.N ⟨r, h.1⟩ ⟨s, h.2⟩).1 else (F.2.N ⟨r, h.1⟩ ⟨s, h.2⟩).2) else 0,
    fun r => if h : r < F.1 then F.2.e ⟨r, h⟩ else 0,
    fun r => if h : r < F.1 then F.2.loss ⟨r, h⟩ else float64Zero,
    diag, rowmax⟩

theorem holds_toRun (cx : Bool) {n : ℕ} (ids : Fin n → ℕ) (F : Form) (diag rowmax : ℕ → Float64Val) :
    Holds cx ids (toRun ids F diag rowmax) F := by
  obtain ⟨m, G⟩ := F
  refine Holds.mk (T := toRun ids ⟨m, G⟩ diag rowmax) G (fun a => dif_pos a.isLt) (fun a b _ => ?_)
    (fun a => dif_pos a.isLt) (fun a => dif_pos a.isLt)
  have h : (a : ℕ) < m ∧ (b : ℕ) < m := ⟨a.isLt, b.isLt⟩
  refine ⟨?_, fun _ => ?_⟩
  · unfold toRun
    dsimp only
    rw [dif_pos h, if_pos rfl]
    rfl
  · unfold toRun
    dsimp only
    rw [dif_pos h, if_neg one_ne_zero]
    rfl

/-- The unknowns of a form of a run, read from its places. -/
def unknowns {n : ℕ} (ids : Fin n → ℕ) (T : NSOrbit.Rnd2aDefs.StoredForm) (a : Fin T.m) : ℕ :=
  if h : T.place a < n then ids ⟨T.place a, h⟩ else 0

/-- The value of a part depends only on the lower triangle of `Z` (and the real part of its diagonal). -/
private lemma value_lower {n : ℕ} (ids : Fin n → ℕ) (e : Fin n → ℤ) (Z Z' : Fin n → Fin n → ℂ) (loss : Fin n → ℝ)
    (h : ∀ a b, b ≤ a → Z a b = Z' a b) (x : ℕ → ℂ) :
    (⟨n, ids, e, Z, loss⟩ : Part).value x = (⟨n, ids, e, Z', loss⟩ : Part).value x := by
  have z : herm Z = herm Z' := by
    funext i j
    unfold Cells.herm
    split_ifs with h1 h2
    · exact h i j h1.le
    · rw [h j i h2.le]
    · rw [h i i le_rfl]
  unfold Part.value Part.matrix eliminate_fronts.frontMatrix
  dsimp only
  rw [z]

private lemma holds_run {cx : Bool} {n : ℕ} {ids : Fin n → ℕ} (sorted : StrictMono ids)
    {T : NSOrbit.Rnd2aDefs.StoredForm} {F : Form} (h : Holds cx ids T F) (mem : ∀ a, ∃ i, ids i = F.2.ids a)
    (real : F.NoImag cx) (increasing : ∀ r < T.m, ∀ s < r, T.place s < T.place r) :
    StrictMono (unknowns ids T) ∧ (∀ a, ∃ i, ids i = unknowns ids T a) ∧
      (∀ a : Fin T.m, T.place a = place ids (unknowns ids T a)) ∧
      ∀ x, (runPart cx T (unknowns ids T)).value x = F.part.value x := by
  cases h with
  | mk F places words expo loss =>
    have u : unknowns ids T = F.ids := by
      funext a
      obtain ⟨lt, e⟩ := place_spec sorted (mem a)
      have lt' : T.place a < n := by rw [places a]; exact lt
      unfold unknowns
      rw [dif_pos lt']
      exact (congrArg ids (Fin.ext (places a))).trans e
    refine ⟨?_, fun a => ?_, fun a => ?_, fun x => ?_⟩
    · rw [u]
      intro b a ab
      have p := increasing a a.isLt b ab
      rw [places a, places b] at p
      obtain ⟨i, hi⟩ := mem a
      obtain ⟨j, hj⟩ := mem b
      change F.ids b < F.ids a
      have hi' : ids i = F.ids a := hi
      have hj' : ids j = F.ids b := hj
      rw [← hi', ← hj', place_self sorted, place_self sorted] at p
      rw [← hi', ← hj']
      exact sorted (Fin.lt_def.2 p)
    · rw [u]; exact mem a
    · rw [u]; exact places a
    · rw [u]
      have ee : (fun a : Fin T.m => T.expo a) = F.e := funext expo
      have el : (fun a : Fin T.m => (T.sur a).val) = fun a => (F.loss a).val := funext fun a => by rw [loss a]
      unfold runPart
      rw [ee, el]
      refine value_lower (n := T.m) F.ids F.e _ _ _ (fun a b ba => ?_) x
      have w := words a b ba
      change (⟨(T.N a b 0 : ℝ) / 2 ^ 92, if cx then (T.N a b 1 : ℝ) / 2 ^ 92 else 0⟩ : ℂ)
        = (2 : ℂ) ^ (-92 : ℤ) * ⟨((F.N a b).1 : ℝ), ((F.N a b).2 : ℝ)⟩
      rw [two_zpow_real]
      have q : (2 : ℝ) ^ (-92 : ℤ) = ((2 : ℝ) ^ 92)⁻¹ := by norm_num
      apply Complex.ext
      · rw [Complex.re_ofReal_mul, q]
        change (T.N a b 0 : ℝ) / 2 ^ 92 = _
        rw [w.1, div_eq_inv_mul]
      · rw [Complex.im_ofReal_mul, q]
        change (if cx then (T.N a b 1 : ℝ) / 2 ^ 92 else 0) = _
        cases c : cx with
        | true => rw [if_pos rfl, w.2 c, div_eq_inv_mul]
        | false =>
          have z : (F.N a b).2 = 0 := real c a b
          change (0 : ℝ) = ((2 : ℝ) ^ 92)⁻¹ * ((F.N a b).2 : ℝ)
          rw [z, Int.cast_zero, mul_zero]

private lemma forall2_match {α β : Type*} {R : α → β → Prop} {a : List α} {b : List β} (h : List.Forall₂ R a b)
    (f : α → ℝ) (g : β → ℝ) (same : ∀ x ∈ a, ∀ y ∈ b, R x y → f x = g y) :
    (a.map f).sum = (b.map g).sum ∧ ∀ x ∈ a, ∃ y ∈ b, R x y := by
  induction h with
  | nil => exact ⟨rfl, fun x hx => absurd hx List.not_mem_nil⟩
  | cons r _ ih =>
    obtain ⟨s, m⟩ := ih fun x hx y hy => same x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
    refine ⟨?_, fun x hx => ?_⟩
    · rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, s,
        same _ List.mem_cons_self _ List.mem_cons_self r]
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨_, List.mem_cons_self, r⟩
      · obtain ⟨y, hy, ry⟩ := m x hx
        exact ⟨y, List.mem_cons_of_mem _ hy, ry⟩

/-- **`represents` for a packed front given by a run whose forms are `S`**: `x* A x` of the matrix of `run_data` is the
sum of the forms of `S`. `sorted`: the unknowns of the front. `require`: the field of `packed_front.Run` (it gives that
the places of a form increase). `forms`: the forms of the call, one by one. `mem`: their unknowns lie in the front
(`stored_forms.py` 538-539). `real`: in a real run they have no imaginary numbers. -/
theorem run_qf (M : ArithModel) (Lb : ArithLibsV5) (I : NSOrbit.Rnd2aDefs.PackedInput) (site k m : ℕ)
    {ids : Fin (k + m) → ℕ} (sorted : StrictMono ids) (require : I.Require) (S : List Form)
    (forms : List.Forall₂ (Holds I.cx ids) I.forms S) (mem : ∀ F ∈ S, ∀ a, ∃ i, ids i = F.2.ids a)
    (real : ∀ F ∈ S, F.NoImag I.cx) (x : ℕ → ℂ) :
    qf (elimination.packed_front.run_data M Lb I site k m).matrix (x ∘ ids) = (S.map fun F => F.part.value x).sum := by
  have parts : NSOrbit.Rnd2aDefs.PartsOK I.cx I.n (I.forms.map NSOrbit.Rnd2aDefs.FrontPart.form) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, parts⟩ := require
    exact parts
  have inc : ∀ T ∈ I.forms, ∀ r < T.m, ∀ s < r, T.place s < T.place r := fun T hT =>
    (parts (NSOrbit.Rnd2aDefs.FrontPart.form T) (List.mem_map_of_mem hT)).2.1
  obtain ⟨sum, partner⟩ := forall2_match forms (fun T => (runPart I.cx T (unknowns ids T)).value x)
    (fun F => F.part.value x)
    (fun T hT F hF h => (holds_run sorted h (mem F hF) (real F hF) (inc T hT)).2.2.2 x)
  have all : ∀ T ∈ I.forms, StrictMono (unknowns ids T) ∧ (∀ a, ∃ i, ids i = unknowns ids T a) ∧
      ∀ a : Fin T.m, T.place a = place ids (unknowns ids T a) := by
    intro T hT
    obtain ⟨F, hF, h⟩ := partner T hT
    obtain ⟨a, b, c, -⟩ := holds_run sorted h (mem F hF) (real F hF) (inc T hT)
    exact ⟨a, b, c⟩
  rw [packed_qf M Lb I site k m sorted (fun T => unknowns ids T) (fun T hT => (all T hT).1)
    (fun T hT => (all T hT).2.1) (fun T hT => (all T hT).2.2) x]
  exact sum

end elimination.gap_parts

#print axioms elimination.gap_parts.Loads.qf
#print axioms elimination.gap_parts.Loads.real_diag
#print axioms elimination.gap_parts.run_qf
#print axioms elimination.gap_parts.holds_toRun
