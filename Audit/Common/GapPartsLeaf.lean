import Audit.Common.GapPartsForms
import Batteries.Tactic.OpenPrivate

/-!
# A packed plain leaf is at most the leaf

`elimination/numeric.py` 290-297: before a packed front is eliminated, every leaf that is a matrix is made a stored form
of its own: its unknowns are sorted, `assemble` forms the front of this one leaf (in exponents `p` of its own), and
`pack_form` packs the pair. `packLeaf` is this step as a model, from the two models of `numeric.lean`
(`eliminate_fronts.assemble`, `eliminate_fronts.pack`). `packLeaf.spec`: every result is a form on the sorted unknowns
with finite losses `> 0`, without imaginary numbers in a real run, and its value is at most `x* F x` of the leaf.
The argument: `assemble` of one plain leaf has no error (conclusion 2 of its contract), and `pack_form` only lowers
(`_pack_form.contract`, through the private lemma `pack_spec` of `numeric.lean`, opened here).

`PlainLeaf` holds the hypotheses, with their suppliers. An example at the end has a leaf with entry 1 and a result.

Not here: that `packLeaf` is the program. It is written by hand from `numeric.py` 290-297.
-/

open NSOrbit NSOrbit.KitFloat Common
open scoped Matrix

open private pack_spec qf_units entry_sum_spec from Audit.elimination.numeric

namespace elimination.gap_parts

open elimination.numeric elimination.front_represents
open elimination.factor (qf_diag qf_sub')
open elimination.kernels.factor (pack_rows)
open arith.kernels.residue_product (pow2i pow2i_val nearest_int128 rintZ)
open Cells (qf herm)

/-- The step of lines 291-297 for one plain leaf `t` (its words are those that `add_lower` forms): `v` its sorted
unknowns, `p` the exponents that `assemble` proposes, `rescale` the further units of `pack_form`. -/
noncomputable def packLeaf (M : ArithModel) (cx : Bool) {κ : Kind} (t : Source κ) (v : Fin t.n → ℕ) (p : ℕ → ℤ)
    (rescale : PairMat κ t.n t.n → Prog ((Fin t.n → ℤ) × PairMat κ t.n t.n)) : Prog (Cells.StoredForm t.n) := do
  let T ← eliminate_fronts.assemble M t.n (adds v [t]) [] p
  eliminate_fronts.pack M cx rescale v (fun i => p i) Option.none (fun i j => eliminate_fronts.word (T i j))

/-- The pair that is added for the entry `(a, b)` of the leaf. -/
noncomputable def entry {κ : Kind} (t : Source κ) (v : Fin t.n → ℕ) (a b : Fin t.n) :
    Fin (eliminate_fronts.parts κ) → Float64Val × Float64Val :=
  t.words a b (decide (t.toPart.pos v a < t.toPart.pos v b))

/-- What is asked of a plain leaf. -/
structure PlainLeaf (cx : Bool) {κ : Kind} (t : Source κ) (v : Fin t.n → ℕ) (p : ℕ → ℤ) : Prop where
  /-- `v` increases: the unknowns are different (`symbolic.py` 48) and `numeric.py` 293 sorts them. -/
  sorted : StrictMono v
  /-- `v` are the unknowns of the leaf in the order `o` of line 293. -/
  order : ∃ σ : Equiv.Perm (Fin t.n), v = t.ids ∘ σ
  /-- The words stand for the entries: `leafSource_exact` (no report of `add_lower`; the word is read by
  `stored_forms.py` 523). -/
  exact : Exact v p t
  /-- A matrix, not a stored form: it has no losses. -/
  plain : t.stored = Option.none
  /-- No report: the words are finite, at most `2^695` and with small low words (`add_lower.contract`). -/
  words : ∀ a b, b ≤ a →
    (∀ c, (entry t v a b c).1.IsFin ∧ (entry t v a b c).2.IsFin ∧ |(entry t v a b c).1.val| ≤ 2 ^ (695 : ℤ)) ∧
    LowWords [] (entry t v a b)
  /-- Memory: the leaf is one array. -/
  small : t.n * (cx.toNat + 1) < 2 ^ 53

/-! ## Two facts about the words -/

private lemma word_val_congr {κ : Kind} (a b : Fin (eliminate_fronts.parts κ) → Float64Val × Float64Val)
    (h : ∀ c, (a c).1.val + (a c).2.val = (b c).1.val + (b c).2.val) :
    (eliminate_fronts.word a).val = (eliminate_fronts.word b).val := by
  cases κ with
  | real =>
    have h0 := h ⟨0, Nat.one_pos⟩
    change (((a ⟨0, Nat.one_pos⟩).1.val : ℝ) : ℂ) + (((a ⟨0, Nat.one_pos⟩).2.val : ℝ) : ℂ)
      = (((b ⟨0, Nat.one_pos⟩).1.val : ℝ) : ℂ) + (((b ⟨0, Nat.one_pos⟩).2.val : ℝ) : ℂ)
    exact_mod_cast h0
  | complex =>
    have h0 := h ⟨0, Nat.two_pos⟩
    have h1 := h ⟨1, Nat.one_lt_two⟩
    apply Complex.ext
    · exact h0
    · exact h1

private lemma word_val_zero {κ : Kind} :
    (eliminate_fronts.word (κ := κ) fun _ => (float64Zero, float64Zero)).val = 0 := by
  cases κ with
  | real =>
    change ((float64Zero.val : ℝ) : ℂ) + ((float64Zero.val : ℝ) : ℂ) = 0
    rw [val_float64Zero, Complex.ofReal_zero, add_zero]
  | complex =>
    apply Complex.ext
    · change float64Zero.val + float64Zero.val = (0 : ℝ)
      rw [val_float64Zero, add_zero]
    · change float64Zero.val + float64Zero.val = (0 : ℝ)
      rw [val_float64Zero, add_zero]

private lemma word_fin {κ : Kind} (a : Fin (eliminate_fronts.parts κ) → Float64Val × Float64Val)
    (h : (eliminate_fronts.word a).IsFin) (c : Fin (eliminate_fronts.parts κ)) : (a c).2.IsFin := by
  cases κ with
  | real =>
    have c0 : c = ⟨0, Nat.one_pos⟩ := Fin.ext (by
      have q : (c : ℕ) < 1 := c.isLt
      change (c : ℕ) = 0
      omega)
    rw [c0]
    exact h.2
  | complex =>
    have q : (c : ℕ) < 2 := c.isLt
    rcases (show (c : ℕ) = 0 ∨ (c : ℕ) = 1 by omega) with e | e
    · have c0 : c = ⟨0, Nat.two_pos⟩ := Fin.ext e
      rw [c0]
      exact h.2.1
    · have c1 : c = ⟨1, Nat.one_lt_two⟩ := Fin.ext e
      rw [c1]
      exact h.2.2

/-! ## One leaf meets an entry at most once -/

private lemma length_pick {α β : Type} (l : List α) (P : α → Prop) [DecidablePred P] (g : α → β) :
    (l.filterMap fun b => if P b then some (g b) else Option.none).length
      = (l.map fun b => if P b then 1 else 0).sum := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.map_cons, List.sum_cons]
    by_cases h : P b
    · rw [List.filterMap_cons_some (by rw [if_pos h]), List.length_cons, ih, if_pos h, Nat.add_comm]
    · rw [List.filterMap_cons_none (by rw [if_neg h]), ih, if_neg h, Nat.zero_add]

private lemma length_adds {κ : Kind} {n : ℕ} (ids : Fin n → ℕ) (t : Source κ)
    (inj : Function.Injective (t.toPart.pos ids)) (i k : ℕ) : (adds ids [t] i k).length ≤ 1 := by
  have count : (adds ids [t] i k).length = (Finset.univ.filter fun q : Fin t.n × Fin t.n => q.2 ≤ q.1
      ∧ max (t.toPart.pos ids q.1) (t.toPart.pos ids q.2) = i
      ∧ min (t.toPart.pos ids q.1) (t.toPart.pos ids q.2) = k).card := by
    unfold adds
    rw [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_flatMap, Finset.card_filter,
      Fintype.sum_prod_type, Fin.sum_univ_def]
    refine congrArg List.sum (List.map_congr_left fun a _ => ?_)
    rw [length_pick, Fin.sum_univ_def]
  rw [count, Finset.card_le_one]
  intro q hq r hr
  obtain ⟨q1, q2, q3⟩ := (Finset.mem_filter.1 hq).2
  obtain ⟨r1, r2, r3⟩ := (Finset.mem_filter.1 hr).2
  have two : (t.toPart.pos ids q.1 = t.toPart.pos ids r.1 ∧ t.toPart.pos ids q.2 = t.toPart.pos ids r.2) ∨
      (t.toPart.pos ids q.1 = t.toPart.pos ids r.2 ∧ t.toPart.pos ids q.2 = t.toPart.pos ids r.1) := by omega
  rcases two with ⟨a, b⟩ | ⟨a, b⟩
  · exact Prod.ext (inj a) (inj b)
  · have a' := inj a
    have b' := inj b
    have e : q.1 = q.2 := le_antisymm (by rw [a', b']; exact r1) q1
    exact Prod.ext (e.trans b') (e.symm.trans a')

private lemma mem_adds {κ : Kind} {n : ℕ} (ids : Fin n → ℕ) (t : Source κ) (i k : ℕ)
    (w : Fin (eliminate_fronts.parts κ) → Float64Val × Float64Val) (h : w ∈ adds ids [t] i k) :
    ∃ a b : Fin t.n, b ≤ a ∧ w = t.words a b (decide (t.toPart.pos ids a < t.toPart.pos ids b)) := by
  unfold adds at h
  rw [List.flatMap_cons, List.flatMap_nil, List.append_nil] at h
  obtain ⟨a, -, ha⟩ := List.mem_flatMap.1 h
  obtain ⟨b, -, hb⟩ := List.mem_filterMap.1 ha
  split_ifs at hb with c
  exact ⟨a, b, c.1, (Option.some.inj hb).symm⟩

/-- `pack_form` writes no imaginary numbers in a real run. -/
lemma pack_noImag (M : ArithModel) (cx : Bool) {κ : Kind} (cx_eq : cx = true ↔ κ = .complex) {m : ℕ}
    (rescale : PairMat κ m m → Prog ((Fin m → ℤ) × PairMat κ m m)) (ids : Fin m → ℕ) (e : Fin m → ℤ)
    (sur : Option (Fin m → Float64Val)) (H : PairMat κ m m) (form : Cells.StoredForm m)
    (out : form ∈ eliminate_fronts.pack M cx rescale ids e sur H) (real : cx = false) :
    ∀ i j, (form.N i j).2 = 0 := by
  cases κ with
  | complex => exact absurd (cx_eq.2 rfl) (by rw [real]; decide)
  | real =>
    obtain ⟨⟨d, H'⟩, -, N, hN, ef⟩ := out
    obtain rfl : form = _ := ef
    intro i j
    have h := hN i j
    dsimp only at h
    change (N i j).2 = 0
    split_ifs at h with c
    · generalize H' i j = w at h
      obtain ⟨hi, lo⟩ := w
      obtain ⟨a, -, q⟩ := h
      have q' : N i j = (a, 0) := q
      rw [q']
    · rw [Prog.mem_pure.1 h]

private lemma herm_lower {n : ℕ} (A B : Fin n → Fin n → ℂ) (h : ∀ i j, j ≤ i → A i j = B i j) : herm A = herm B := by
  funext i j
  unfold Cells.herm
  split_ifs with h1 h2
  · exact h i j h1.le
  · rw [h j i h2.le]
  · rw [h i i le_rfl]

/-- **The packed plain leaf.** `cx_eq`: the kind of the run. `rescales`: what is used of `_candidate_units` and
`scale_pow2` (`eliminate_fronts.Rescales`). Every result is a form on the sorted unknowns, its losses are finite and
`> 0`, it has no imaginary numbers in a real run, and **its value is at most that of the leaf**. -/
theorem packLeaf.spec (M : ArithModel) (cx : Bool) {κ : Kind} (cx_eq : cx = true ↔ κ = .complex) (t : Source κ)
    (v : Fin t.n → ℕ) (p : ℕ → ℤ) (leaf : PlainLeaf cx t v p)
    (rescale : PairMat κ t.n t.n → Prog ((Fin t.n → ℤ) × PairMat κ t.n t.n))
    (rescales : eliminate_fronts.Rescales rescale) (F : Cells.StoredForm t.n)
    (out : F ∈ packLeaf M cx t v p rescale) :
    F.ids = v ∧ (∀ i, (F.loss i).IsFin ∧ 0 < (F.loss i).val) ∧ Form.NoImag cx ⟨t.n, F⟩ ∧
      ∀ x : ℕ → ℂ, (Form.part ⟨t.n, F⟩).value x ≤ t.toPart.value x := by
  obtain ⟨T, hT, hF⟩ := out
  set H : PairMat κ t.n t.n := fun i j => eliminate_fronts.word (T i j) with hH
  obtain ⟨fids, Hfin, loss, value⟩ := pack_spec M cx cx_eq rescale rescales v _ Option.none H leaf.small
    (fun l hl => by simp at hl) F hF
  refine ⟨fids, loss, pack_noImag M cx cx_eq rescale v _ Option.none H F hF, fun x => ?_⟩
  have lies : Lies v t.toPart := by
    obtain ⟨σ, hσ⟩ := leaf.order
    have back : ∀ a, v (σ.symm a) = t.ids a := fun a => by
      rw [hσ, Function.comp_apply, Equiv.apply_symm_apply]
    refine ⟨fun a b e => ?_, fun a => ⟨σ.symm a, back a⟩⟩
    exact σ.symm.injective (leaf.sorted.injective (by rw [back, back, e]))
  have inj := (pos_good leaf.sorted lies).1
  have len : ∀ i j, (adds v [t] i j).length ≤ 1 := fun i j => length_adds v t inj i j
  have words : ∀ i j, ∀ w ∈ adds v [t] i j, (∀ c, (w c).1.IsFin ∧ (w c).2.IsFin ∧ |(w c).1.val| ≤ 2 ^ (695 : ℤ))
      ∧ LowWords [] w := by
    intro i j w hw
    obtain ⟨a, b, ba, rfl⟩ := mem_adds v t i j w hw
    exact leaf.words a b ba
  have alone : ∀ i j, ∀ pre w post, adds v [t] i j = pre ++ w :: post → pre = [] ∧ w ∈ adds v [t] i j := by
    intro i j pre w post e
    have l := len i j
    rw [e, List.length_append, List.length_cons] at l
    exact ⟨List.eq_nil_of_length_eq_zero (by omega), by rw [e]; simp⟩
  have Teq : T = fun i j => if j ≤ i then entry_sum M (adds v [t] i j) else fun _ => (float64Zero, float64Zero) := by
    unfold eliminate_fronts.assemble at hT
    dsimp only at hT
    rw [if_pos rfl] at hT
    exact Prog.mem_pure.1 hT
  have diagfin : ∀ i < t.n, ∀ c, (T i i c).2.IsFin := fun i hi c =>
    word_fin (T i i) (Hfin ⟨i, hi⟩ ⟨i, hi⟩ le_rfl) c
  have con := eliminate_fronts.assemble.contract M (κ := eliminate_fronts.parts κ) t.n 1 (adds v [t]) [] p
    (fun _ => 2 ^ (696 : ℤ)) (fun _ => by positivity) (by norm_num) len
    (fun i j w hw => (words i j w hw).1)
    (fun i j pre w post e => by
      obtain ⟨z, m⟩ := alone i j pre w post e
      rw [z]
      exact (words i j w m).2)
    (fun i j _ pre w post e => by
      obtain ⟨z, m⟩ := alone i j pre w post e
      have b : ∀ c, |(entry_sum M ([] : List _) c).1.val| + |(w c).1.val| ≤ 2 ^ (695 : ℤ) := fun c => by
        have z0 : (entry_sum M ([] : List (Fin (eliminate_fronts.parts κ) → Float64Val × Float64Val)) c).1
            = float64Zero := rfl
        rw [z0, val_float64Zero, abs_zero, zero_add]
        exact ((words i j w m).1 c).2.2
      rw [z]
      refine (Finset.sum_le_sum fun c _ => b c).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have two : (eliminate_fronts.parts κ : ℝ) ≤ 2 := by
        cases κ <;> norm_num [eliminate_fronts.parts]
      refine (mul_le_mul_of_nonneg_right two (by positivity)).trans ?_
      have d : (2 : ℝ) * 2 ^ (695 : ℤ) = 2 ^ (696 : ℤ) := by
        rw [show (696 : ℤ) = 695 + 1 from rfl, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm]
      rw [d]
      exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity)))
    (by simp) (fun _ S h => absurd h List.not_mem_nil) (fun _ S h => absurd h List.not_mem_nil) T hT diagfin
  obtain ⟨-, exact1, -⟩ := con
  -- the pair that is packed stands for the leaf, without error
  have lower : ∀ i j : Fin t.n, j ≤ i →
      H.exact i j = ((adds v [t] i j).map fun w => (eliminate_fronts.word w).val).sum := by
    intro i j ji
    change (eliminate_fronts.word (T i j)).val = _
    have Tij : T i j = entry_sum M (adds v [t] i j) := by
      rw [Teq]
      exact if_pos (Fin.le_def.1 ji)
    have l := len i j
    rcases e : adds v [t] (i : ℕ) (j : ℕ) with _ | ⟨w, _ | ⟨w', rest⟩⟩
    · have z : entry_sum M ([] : List (Fin (eliminate_fronts.parts κ) → Float64Val × Float64Val))
          = fun _ => (float64Zero, float64Zero) := rfl
      rw [e, z] at Tij
      rw [Tij, List.map_nil, List.sum_nil]
      exact word_val_zero
    · rw [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      exact word_val_congr _ _ (exact1 rfl i j (Fin.le_def.1 ji) w e)
    · rw [e] at l
      simp at l
  have Z : H.herm = herm fun i j : Fin t.n => ((adds v [t] i j).map fun w => (eliminate_fronts.word w).val).sum :=
    herm_lower _ _ lower
  have G := gathered_qf (κ := κ) leaf.sorted p [t] (fun s hs => by obtain rfl := List.mem_singleton.1 hs; exact lies)
    (fun s hs => by obtain rfl := List.mem_singleton.1 hs; exact leaf.exact) (fun _ => float64Zero) 0 x
  rw [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at G
  have nof : forms v [t] = [] := by
    unfold forms
    rw [List.filterMap_cons_none (by rw [leaf.plain]; rfl)]
    rfl
  have GM : (gathered v [t] p (fun _ => float64Zero) 0).matrix t.n
      = units (fun i : Fin t.n => p i) * H.herm * units (fun i : Fin t.n => p i) := by
    change units (fun i : Fin t.n => p i)
        * (herm (fun i j : Fin t.n => ((adds v [t] i j).map fun w => (eliminate_fronts.word w).val).sum)
          - Matrix.diagonal fun i : Fin t.n => (exact_loss (forms v [t]) p i : ℂ))
        * units (fun i : Fin t.n => p i) = _
    have d : (Matrix.diagonal fun i : Fin t.n => (exact_loss (forms v [t]) p i : ℂ)) = 0 := by
      rw [← Matrix.diagonal_zero]
      congr 1
      funext i
      rw [nof]
      simp [exact_loss]
    rw [d, sub_zero, Z]
  rw [← G, GM]
  have val := value (x ∘ v)
  change qf F.value (x ∘ F.ids) ≤ _
  rw [fids]
  refine val.trans ?_
  dsimp only
  rw [qf_units, qf_units, qf_sub', qf_diag]
  refine sub_le_self _ (Finset.sum_nonneg fun i _ => mul_nonneg ?_ (sq_nonneg _))
  rw [zero_add]
  positivity

/-! ## The hypotheses can hold, and the step has a result -/

/-- `pack_rows` with 92 bits does not report on a finite pair of moderate size. -/
private lemma pack_ok (M : ArithModel) {h l : Float64Val} (hf : h.IsFin) (lf : l.IsFin) (hb : |h.val| ≤ 2)
    (lb : |l.val| ≤ 1) : ¬ (pack_rows M 92 94 false true h l).bad := by
  have s := pow2i_val (e := 92) (by norm_num) (by norm_num)
  have b := pow2i_val (e := 94) (by norm_num) (by norm_num)
  have sa : |(pow2i 92).val| = (2 : ℝ) ^ (92 : ℤ) := by rw [s.2, abs_of_pos (by positivity)]
  have near : ∀ w : Float64Val, w.IsFin → |w.val| ≤ 2 → (nearest_int128 M w (pow2i 92)).2.2.IsFin ∧
      |(nearest_int128 M w (pow2i 92)).2.2.val| ≤ |w.val| * 2 ^ (92 : ℤ) + 1 / 2 := by
    intro w wf wb
    obtain ⟨c1, c2, -⟩ := arith.kernels.residue_product.nearest_int128.contract M (x := w) (t := 92)
      (by norm_num) (by norm_num) s.1 sa rfl
    have p : |w.val * (pow2i 92).val| = |w.val| * 2 ^ (92 : ℤ) := by rw [abs_mul, sa]
    have small : |w.val * (pow2i 92).val| ≤ 2 ^ 124 := by
      rw [p]
      refine (mul_le_mul_of_nonneg_right wb (by positivity)).trans ?_
      norm_num
    obtain ⟨yf, yb⟩ := c2 wf small
    obtain ⟨-, yv, -, -, close, half, -⟩ := c1 yf yb
    refine ⟨yf, ?_⟩
    rw [yv, ← p]
    have d := abs_sub_abs_le_abs_sub (rintZ (w.val * (pow2i 92).val) : ℝ) (w.val * (pow2i 92).val)
    rw [abs_sub_comm (rintZ (w.val * (pow2i 92).val) : ℝ)] at d
    linarith [close.trans half]
  have le : ∀ (y L : Float64Val), y.IsFin → L.IsFin → |y.val| ≤ L.val → Float64Val.le y.abs L := by
    intro y L yf Lf h
    cases y with
    | finite a ha =>
      cases L with
      | finite c hc => exact h
      | posInf => exact Lf.elim
      | negInf => exact Lf.elim
      | nan => exact Lf.elim
    | posInf => exact yf.elim
    | negInf => exact yf.elim
    | nan => exact yf.elim
  have half : IsFloat64 (1 / 2 : ℝ) := by
    have e : (1 / 2 : ℝ) = 2 ^ (-1 : ℤ) := by norm_num
    rw [e]; exact isFloat64_zpow (by norm_num) (by norm_num)
  have l2 := elimination.factor.lit_exact M half
  have q93 : IsFloat64 ((2 : ℝ) ^ (93 : ℤ)) := isFloat64_zpow (by norm_num) (by norm_num)
  have prod : (pow2i 94).val * (lit M (1 / 2)).val = 2 ^ (93 : ℤ) := by rw [b.2, l2.2]; norm_num
  have bf : (M.mul_rn (pow2i 94) (lit M (1 / 2))).IsFin :=
    (mul_rn_isFin_iff M).2 ⟨b.1, l2.1, by
      rw [prod, rn_of_isFloat64 M q93, abs_of_pos (by positivity)]
      exact two_zpow_le_omegaMax (by norm_num)⟩
  have bv : (M.mul_rn (pow2i 94) (lit M (1 / 2))).val = 2 ^ (93 : ℤ) := by
    rw [mul_rn_val M bf, prod, rn_of_isFloat64 M q93]
  obtain ⟨yf, yv⟩ := near h hf hb
  obtain ⟨zf, zv⟩ := near l lf (lb.trans (by norm_num))
  have test : Float64Val.le (nearest_int128 M h (pow2i 92)).2.2.abs (pow2i 94) ∧
      Float64Val.le (nearest_int128 M l (pow2i 92)).2.2.abs (M.mul_rn (pow2i 94) (lit M (1 / 2))) := by
    constructor
    · refine le _ _ yf b.1 (yv.trans ?_)
      rw [b.2]
      have q := mul_le_mul_of_nonneg_right hb (show (0 : ℝ) ≤ 2 ^ (92 : ℤ) by positivity)
      refine (add_le_add q le_rfl).trans ?_
      norm_num
    · refine le _ _ zf bf (zv.trans ?_)
      rw [bv]
      have q := mul_le_mul_of_nonneg_right lb (show (0 : ℝ) ≤ 2 ^ (92 : ℤ) by positivity)
      refine (add_le_add q le_rfl).trans ?_
      norm_num
  rintro ⟨-, c | ⟨c, -⟩⟩
  · exact c test
  · exact Bool.false_ne_true c

/-- A plain real leaf on the unknown `7` with the entry 1 satisfies `PlainLeaf`, the step has a result, and no further
units satisfy `Rescales`. So the hypotheses of `packLeaf.spec` can hold together with data that are not zero. -/
example (M : ArithModel) : ∃ (t : Source .real) (v : Fin t.n → ℕ) (p : ℕ → ℤ) (F : Cells.StoredForm t.n),
    PlainLeaf false t v p ∧ F ∈ packLeaf M false t v p (fun H => pure (fun _ => 0, H)) ∧ t.n = 1 ∧
      (∀ a b, t.toPart.Z a b = 1) := by
  set t : Source .real :=
    ⟨⟨1, ![7], fun _ => 0, fun _ _ => 1, fun _ => 0⟩, fun _ _ _ _ => (float64One, float64Zero), Option.none⟩ with ht
  have onef : float64One.IsFin := by unfold float64One; trivial
  have one : (eliminate_fronts.word (κ := .real) fun _ => (float64One, float64Zero)).val = 1 := by
    change (float64One.val : ℂ) + (float64Zero.val : ℂ) = 1
    rw [val_float64Zero, val_float64One]
    simp
  have leaf : PlainLeaf false t ![7] (fun _ => 0) := by
    have q : Subsingleton (Fin t.n) := by change Subsingleton (Fin 1); infer_instance
    refine ⟨fun a b h => absurd (Subsingleton.elim a b) h.ne, ⟨Equiv.refl _, rfl⟩, ⟨fun a b _ => ?_, fun _ => rfl⟩,
      rfl, fun a b _ => ⟨fun c => ⟨onef, isFin_float64Zero, ?_⟩, Or.inl fun c => ?_⟩, ?_⟩
    · rw [Subsingleton.elim a b, if_neg (lt_irrefl _)]
      change (eliminate_fronts.word (κ := .real) fun _ => (float64One, float64Zero)).val = _
      rw [one]
      change (1 : ℂ) = 1 * (2 : ℂ) ^ ((0 : ℤ) - 0) * (2 : ℂ) ^ ((0 : ℤ) - 0)
      simp
    · change |float64One.val| ≤ _
      rw [val_float64One, abs_one]
      exact one_le_zpow₀ (by norm_num) (by norm_num)
    · change |float64Zero.val| ≤ u * |float64One.val| + 2 ^ (-1074 : ℤ)
      rw [val_float64Zero, abs_zero]
      have : (0 : ℝ) ≤ u := u_nonneg
      positivity
    · change 1 * (false.toNat + 1) < 2 ^ 53
      norm_num
  set T : ℕ → ℕ → Fin 1 → Float64Val × Float64Val :=
    fun i j => if j ≤ i then entry_sum M (adds ![7] [t] i j) else fun _ => (float64Zero, float64Zero) with hT
  have asm : T ∈ eliminate_fronts.assemble M 1 (adds (κ := .real) (n := 1) ![7] [t]) [] (fun _ => 0) := by
    unfold eliminate_fronts.assemble
    dsimp only
    rw [if_pos rfl]
    exact Prog.mem_pure.2 rfl
  have list : adds (κ := .real) (n := 1) ![7] [t] 0 0 = [fun _ => (float64One, float64Zero)] := by
    have q : Subsingleton (Fin t.n) := by change Subsingleton (Fin 1); infer_instance
    have pz : ∀ a : Fin t.n, t.toPart.pos ![7] a = 0 := fun a => by
      have a0 : a = (⟨0, Nat.one_pos⟩ : Fin 1) := Subsingleton.elim (α := Fin t.n) _ _
      rw [a0]
      change place ![7] 7 = 0
      unfold place
      decide
    have m : (fun _ => (float64One, float64Zero)) ∈ adds (κ := .real) (n := 1) ![7] [t] 0 0 := by
      unfold adds
      rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      refine List.mem_flatMap.2 ⟨(⟨0, Nat.one_pos⟩ : Fin 1), List.mem_finRange _,
        List.mem_filterMap.2 ⟨(⟨0, Nat.one_pos⟩ : Fin 1), List.mem_finRange _, ?_⟩⟩
      rw [if_pos ⟨le_rfl, by rw [pz, max_self], by rw [pz, min_self]⟩]
    have l := length_adds (κ := .real) (n := 1) ![7] t (fun a b _ => Subsingleton.elim a b) 0 0
    rcases e : adds (κ := .real) (n := 1) ![7] [t] 0 0 with _ | ⟨x, _ | ⟨y, r⟩⟩
    · rw [e] at m
      exact absurd m List.not_mem_nil
    · rw [e] at m
      rw [List.mem_singleton.1 m]
    · rw [e] at l
      simp at l
  have packs : ∃ N, N ∈ eliminate_fronts.pack_pair M (κ := .real) (eliminate_fronts.word (κ := .real) (T 0 0)) := by
    have words : ∀ x ∈ adds (κ := .real) (n := 1) ![7] [t] 0 0, ∀ c : Fin 1, (x c).1.IsFin ∧ (x c).2.IsFin ∧
        |(x c).1.val| ≤ 2 ^ (695 : ℤ) := fun x hx c => by
      rw [list] at hx
      obtain rfl := List.mem_singleton.1 hx
      refine ⟨onef, isFin_float64Zero, ?_⟩
      change |float64One.val| ≤ _
      rw [val_float64One, abs_one]
      exact one_le_zpow₀ (by norm_num) (by norm_num)
    have split : ∀ pre x post, adds (κ := .real) (n := 1) ![7] [t] 0 0 = pre ++ x :: post →
        pre = [] ∧ x = fun _ => (float64One, float64Zero) := by
      intro pre x post e
      rw [list] at e
      rcases pre with - | ⟨y, pre⟩
      · exact ⟨rfl, (List.cons.inj e).1.symm⟩
      · have l := congrArg List.length e
        simp at l
    have spec := entry_sum_spec M (κ := 1) (adds (κ := .real) (n := 1) ![7] [t] 0 0) 1 zero_le_one
      (by rw [list]; exact (show 1 ≤ 2 ^ 21 by norm_num)) words
      (fun pre x post e => by
        obtain ⟨rfl, rfl⟩ := split pre x post e
        refine Or.inl fun _ => ?_
        change |float64Zero.val| ≤ u * |float64One.val| + 2 ^ (-1074 : ℤ)
        rw [val_float64Zero, abs_zero]
        have : (0 : ℝ) ≤ u := u_nonneg
        positivity)
      (fun pre x post e => by
        obtain ⟨rfl, rfl⟩ := split pre x post e
        rw [Fin.sum_univ_one]
        change |float64Zero.val| + |float64One.val| ≤ _
        rw [val_float64Zero, val_float64One, abs_zero, abs_one]
        norm_num)
    obtain ⟨fin, err⟩ := spec
    obtain ⟨hf, lf, low, -⟩ := fin 0
    have T0 : T 0 0 = entry_sum M (adds (κ := .real) (n := 1) ![7] [t] 0 0) := if_pos le_rfl
    rw [Fin.sum_univ_one] at err
    have list1 : (adds (κ := .real) (n := 1) ![7] [t] 0 0 : List (Fin 1 → Float64Val × Float64Val))
        = [fun _ => (float64One, float64Zero)] := list
    rw [list1] at hf lf low err T0
    change |(entry_sum M ([fun _ => (float64One, float64Zero)] : List (Fin 1 → Float64Val × Float64Val)) 0).1.val
          + (entry_sum M ([fun _ => (float64One, float64Zero)] : List (Fin 1 → Float64Val × Float64Val)) 0).2.val
          - (float64One.val + float64Zero.val + 0)| ≤ ((1 : ℕ) : ℝ) * (4 * u ^ 2 * 1) at err
    rw [val_float64One, val_float64Zero, add_zero, add_zero, Nat.cast_one, one_mul, mul_one] at err
    replace hf : (T 0 0 0).1.IsFin := by rw [T0]; exact hf
    replace lf : (T 0 0 0).2.IsFin := by rw [T0]; exact lf
    replace low : |(T 0 0 0).2.val| ≤ u * |(T 0 0 0).1.val| := by rw [T0]; exact low
    replace err : |(T 0 0 0).1.val + (T 0 0 0).2.val - 1| ≤ 4 * u ^ 2 := by rw [T0]; exact err
    have e1 := abs_le.1 err
    have e2 := abs_le.1 low
    have uu : u ≤ 1 / 4 := by unfold u; norm_num
    have u0 : (0 : ℝ) ≤ u := u_nonneg
    have q : 4 * u ^ 2 ≤ 1 / 4 := by unfold u; norm_num
    have hh : |(T 0 0 0).1.val| ≤ 2 := by
      have a : |(T 0 0 0).2.val| ≤ 1 / 4 * |(T 0 0 0).1.val| :=
        low.trans (mul_le_mul_of_nonneg_right uu (abs_nonneg _))
      have b : |(T 0 0 0).1.val| - |(T 0 0 0).2.val| ≤ |(T 0 0 0).1.val + (T 0 0 0).2.val| := by
        have h := abs_sub ((T 0 0 0).1.val + (T 0 0 0).2.val) (T 0 0 0).2.val
        rw [add_sub_cancel_right] at h
        linarith
      have c : |(T 0 0 0).1.val + (T 0 0 0).2.val| ≤ 5 / 4 := by
        rw [abs_le]
        constructor <;> linarith [e1.1, e1.2]
      linarith
    have ll : |(T 0 0 0).2.val| ≤ 1 := by
      refine low.trans ((mul_le_mul uu hh (abs_nonneg _) (by norm_num)).trans (by norm_num))
    have good := pack_ok M hf lf hh ll
    change ∃ N, N ∈ eliminate_fronts.pack_pair M (κ := .real) ⟨(T 0 0 0).1, (T 0 0 0).2⟩
    unfold eliminate_fronts.pack_pair eliminate_fronts.pack_word
    exact Prog.exists_bind (Prog.exists_bind (Prog.exists_require good) fun _ _ => Prog.exists_pure _)
      fun _ _ => Prog.exists_pure _
  have res : ∃ F, F ∈ packLeaf M false t ![7] (fun _ => 0) (fun H => pure (fun _ => 0, H)) := by
    unfold packLeaf
    refine Prog.exists_bind ⟨T, asm⟩ fun T' hT' => ?_
    have eT : T' = T := by
      unfold eliminate_fronts.assemble at hT'
      dsimp only at hT'
      rw [if_pos rfl] at hT'
      exact Prog.mem_pure.1 hT'
    subst eT
    unfold eliminate_fronts.pack
    refine Prog.exists_bind (Prog.exists_pure _) fun r hr => ?_
    obtain rfl := Prog.mem_pure.1 hr
    refine Prog.exists_bind (Prog.exists_each fun i => Prog.exists_each fun j => ?_) fun _ _ => Prog.exists_pure _
    have i0 : i = (⟨0, Nat.one_pos⟩ : Fin 1) := Fin.ext (by have q : (i : ℕ) < 1 := i.isLt; change (i : ℕ) = 0; omega)
    have j0 : j = (⟨0, Nat.one_pos⟩ : Fin 1) := Fin.ext (by have q : (j : ℕ) < 1 := j.isLt; change (j : ℕ) = 0; omega)
    subst i0 j0
    dsimp only
    rw [if_pos le_rfl]
    exact packs
  obtain ⟨F, hF⟩ := res
  exact ⟨t, ![7], fun _ => 0, F, leaf, hF, rfl, fun _ _ => rfl⟩

end elimination.gap_parts

#print axioms elimination.gap_parts.packLeaf.spec
