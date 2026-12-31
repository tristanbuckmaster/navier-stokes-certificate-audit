import Audit.elimination.numeric

/-!
# The hypothesis `represents` of `eliminate_fronts.contract`

`represents` says: the front matrix of what is gathered for a front is the sum of its leaves and of the complements of
its children, at the places of their unknowns. Here it is derived.

**What the program does** (`elimination/numeric.py`, `elimination/stored_forms.py`, `elimination/kernels/factor.cu`):
* lines 194-195: the places are `np.searchsorted(ids, sub)`: `ids` the unknowns of the front, `sub` those of a part;
* `assemble`, plain leaf (`add_leaf_block`, kernel `add_lower`): the entry `(a, b)`, `b ≤ a`, of the leaf goes to the
  front entry `(max, min)` of the two places, conjugated if the place of `a` is the smaller one (`factor.cu:345-364`);
* `assemble`, stored form (`Addend`, kernel `unpack_rows`): rows and columns go to the same places; the losses are
  added at these places (`pending_surplus`, line 249).

`place`, `load`, `loadLoss`, `adds` and `forms` below are these steps. **They are written by hand from the source; no
Lean statement compares them with the program.** That `searchsorted` on a sorted array gives the number of entries below
the value is the documented meaning of NumPy.

**The result.** `qf_front`: for sorted `ids` and parts whose unknowns are different and lie in the front, the front
matrix of the loaded entries is the sum of the parts.

`Audit/Common/FrontRepresentsGather.lean` goes on: `gathered_qf` (the same for `eliminate_fronts.Gathered`) and
`contract` (`eliminate_fronts.contract` with `represents` derived). `Audit/Common/FrontRepresentsWords.lean`: the words
that are added, from the contracts of `add_lower` and `unpack_rows`.

The rounded operations of `assemble` are not here: `eliminate_fronts.turn.spec` uses `assemble.contract` for them. This
file is about the exact matrix that the words stand for.
-/

open NSOrbit NSOrbit.KitFloat Common
open scoped Matrix

namespace elimination.front_represents

open elimination.numeric
open elimination.factor (qf_conj qf_add')
open elimination.kernels.factor (add_lower lower_factor lower_sign lower_ok unpack_rows OnGrid)
open arith.kernels.residue_product (word_int)
open Cells (qf herm)

/-! ## Finding places: `np.searchsorted` -/

/-- `np.searchsorted(ids, x)` on a sorted array: the number of entries below `x`. -/
noncomputable def place {n : ℕ} (ids : Fin n → ℕ) (x : ℕ) : ℕ := (Finset.univ.filter fun i => ids i < x).card

/-- The documented meaning of `searchsorted` (side "left"): the entries before the place are those below `x`. -/
theorem lt_place_iff {n : ℕ} {ids : Fin n → ℕ} (sorted : Monotone ids) (x : ℕ) (j : Fin n) :
    (j : ℕ) < place ids x ↔ ids j < x := by
  unfold place
  constructor
  · intro h
    by_contra hc
    have sub : (Finset.univ.filter fun i => ids i < x) ⊆ Finset.Iio j := fun i hi => by
      rw [Finset.mem_Iio]
      by_contra c
      exact hc (lt_of_le_of_lt (sorted (not_lt.1 c)) (Finset.mem_filter.1 hi).2)
    have := Finset.card_le_card sub
    rw [Fin.card_Iio] at this
    omega
  · intro h
    have sub : Finset.Iic j ⊆ Finset.univ.filter fun i => ids i < x := fun i hi =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, lt_of_le_of_lt (sorted (Finset.mem_Iic.1 hi)) h⟩
    have := Finset.card_le_card sub
    rw [Fin.card_Iic] at this
    omega

/-- **Sorted lists without repeats give the right places**: an unknown of the front is found where it is. -/
theorem place_self {n : ℕ} {ids : Fin n → ℕ} (sorted : StrictMono ids) (i : Fin n) : place ids (ids i) = i := by
  unfold place
  have e : (Finset.univ.filter fun j => ids j < ids i) = Finset.Iio i := by
    ext j
    simp [sorted.lt_iff_lt]
  rw [e, Fin.card_Iio]

theorem place_spec {n : ℕ} {ids : Fin n → ℕ} (sorted : StrictMono ids) {x : ℕ} (mem : ∃ i, ids i = x) :
    ∃ h : place ids x < n, ids ⟨place ids x, h⟩ = x := by
  obtain ⟨i, rfl⟩ := mem
  have e := place_self sorted i
  refine ⟨e ▸ i.isLt, ?_⟩
  congr 1
  exact Fin.ext e

/-- "Sorted" is needed: in an unsorted list the place of `3` holds `5`. -/
example : place ![5, 3] 3 = 0 ∧ (![5, 3] : Fin 2 → ℕ) 0 ≠ 3 := by
  constructor
  · unfold place; decide
  · decide

/-- "The unknown lies in the front" is needed: a missing unknown below some unknown of the front gets the place of
the next larger one, without a message. For a plain leaf no line of `assemble` tests it; `check_elimination_order`
(`assembly/index_checks.py:1616-1675`) tests it from the lists. -/
example : place ![1, 3] 2 = 1 ∧ (![1, 3] : Fin 2 → ℕ) 1 ≠ 2 := by
  constructor
  · unfold place; decide
  · decide

/-! ## Parts as forms on lists of unknowns -/

/-- A part of a front: `D (herm Z - diag loss) D`, `D = diag (2^e)`, on the unknowns `ids`. A plain leaf has `e = 0`,
`Z = H + L`, `loss = 0`; a stored form has `Z = 2^-92 N` and its exponents and losses. -/
structure Part where
  n : ℕ
  ids : Fin n → ℕ
  e : Fin n → ℤ
  Z : Fin n → Fin n → ℂ
  loss : Fin n → ℝ

noncomputable def Part.matrix (t : Part) : Matrix (Fin t.n) (Fin t.n) ℂ :=
  eliminate_fronts.frontMatrix t.e t.Z t.loss

/-- `x* F x` of the part, at its unknowns. -/
noncomputable def Part.value (t : Part) (x : ℕ → ℂ) : ℝ := qf t.matrix (x ∘ t.ids)

/-- The places of the unknowns of a part in the front (`positions`, lines 194-195). -/
noncomputable def Part.pos (t : Part) {n : ℕ} (ids : Fin n → ℕ) (a : Fin t.n) : ℕ := place ids (t.ids a)

/-- The unknowns of the part are different and lie in the front. -/
structure Lies {n : ℕ} (ids : Fin n → ℕ) (t : Part) : Prop where
  inj : Function.Injective t.ids
  mem : ∀ a, ∃ i, ids i = t.ids a

/-- What the part puts at the front entry `(i, k)` in the scale `p`: the entries `(a, b)`, `b ≤ a`, go to
`(max, min)` of their places, conjugated if the place of `a` is the smaller one. -/
noncomputable def load {n : ℕ} (ids : Fin n → ℕ) (p : ℕ → ℤ) (t : Part) (i k : ℕ) : ℂ :=
  ∑ a : Fin t.n, ∑ b : Fin t.n,
    if b ≤ a ∧ max (t.pos ids a) (t.pos ids b) = i ∧ min (t.pos ids a) (t.pos ids b) = k then
      (if t.pos ids a < t.pos ids b then star (t.Z a b) else t.Z a b)
        * (2 : ℂ) ^ (t.e a - p (t.pos ids a)) * (2 : ℂ) ^ (t.e b - p (t.pos ids b))
    else 0

/-- What the part adds to the loss at place `i` (`pending_surplus`, `p_sum.index_add_`). -/
noncomputable def loadLoss {n : ℕ} (ids : Fin n → ℕ) (p : ℕ → ℤ) (t : Part) (i : ℕ) : ℝ :=
  ∑ a : Fin t.n, if t.pos ids a = i then t.loss a * (4 : ℝ) ^ (t.e a - p i) else 0

lemma pos_good {n : ℕ} {ids : Fin n → ℕ} (sorted : StrictMono ids) {t : Part} (lies : Lies ids t) :
    Function.Injective (t.pos ids) ∧ ∀ a, ∃ h : t.pos ids a < n, ids ⟨t.pos ids a, h⟩ = t.ids a := by
  have spec : ∀ a, ∃ h : t.pos ids a < n, ids ⟨t.pos ids a, h⟩ = t.ids a := fun a => place_spec sorted (lies.mem a)
  refine ⟨fun a b e => lies.inj ?_, spec⟩
  obtain ⟨ha, va⟩ := spec a
  obtain ⟨hb, vb⟩ := spec b
  rw [← va, ← vb]
  congr 1
  exact Fin.ext e

private lemma sum_eq_of_swap {m : ℕ} (f g : Fin m → Fin m → ℂ) (h : ∀ a b, f a b + f b a = g a b + g b a) :
    ∑ a, ∑ b, f a b = ∑ a, ∑ b, g a b := by
  have twice : ∀ F : Fin m → Fin m → ℂ, ∑ a, ∑ b, (F a b + F b a) = 2 * ∑ a, ∑ b, F a b := by
    intro F
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun a b => F b a), two_mul]
  have e : ∑ a, ∑ b, (f a b + f b a) = ∑ a, ∑ b, (g a b + g b a) :=
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => h a b
  rw [twice f, twice g] at e
  exact mul_left_cancel₀ two_ne_zero e

lemma two_zpow_real (m : ℤ) : (2 : ℂ) ^ m = (((2 : ℝ) ^ m : ℝ) : ℂ) := by
  rw [Complex.ofReal_zpow]; norm_num

/-- The lower triangle that the kernel fills, read as a Hermitian matrix, is the part at its places. -/
private lemma herm_load {n : ℕ} (ids : Fin n → ℕ) (p : ℕ → ℤ) (t : Part) (hinj : Function.Injective (t.pos ids))
    (i k : ℕ) (ki : k ≤ i) :
    (if k < i then load ids p t i k else (((load ids p t i k).re : ℝ) : ℂ))
      = ∑ a : Fin t.n, ∑ b : Fin t.n, if t.pos ids a = i ∧ t.pos ids b = k then
          herm t.Z a b * (2 : ℂ) ^ (t.e a - p (t.pos ids a)) * (2 : ℂ) ^ (t.e b - p (t.pos ids b)) else 0 := by
  split_ifs with lt
  · unfold load
    refine sum_eq_of_swap _ _ fun a b => ?_
    have key : ∀ a b : Fin t.n, b < a →
        ((if b ≤ a ∧ max (t.pos ids a) (t.pos ids b) = i ∧ min (t.pos ids a) (t.pos ids b) = k then
            (if t.pos ids a < t.pos ids b then star (t.Z a b) else t.Z a b)
              * (2 : ℂ) ^ (t.e a - p (t.pos ids a)) * (2 : ℂ) ^ (t.e b - p (t.pos ids b)) else 0)
          = (if t.pos ids a = i ∧ t.pos ids b = k then
              herm t.Z a b * (2 : ℂ) ^ (t.e a - p (t.pos ids a)) * (2 : ℂ) ^ (t.e b - p (t.pos ids b)) else 0)
            + (if t.pos ids b = i ∧ t.pos ids a = k then
              herm t.Z b a * (2 : ℂ) ^ (t.e b - p (t.pos ids b)) * (2 : ℂ) ^ (t.e a - p (t.pos ids a)) else 0)) := by
      intro a b ba
      have ne : t.pos ids a ≠ t.pos ids b := fun c => ba.ne' (hinj c)
      have h1 : herm t.Z a b = t.Z a b := by simp [Cells.herm, ba]
      have h2 : herm t.Z b a = star (t.Z a b) := by simp [Cells.herm, ba, ba.not_gt]
      rcases lt_or_gt_of_ne ne with c | c
      · have no : ¬ (t.pos ids a = i ∧ t.pos ids b = k) := by omega
        have yes : (b ≤ a ∧ max (t.pos ids a) (t.pos ids b) = i ∧ min (t.pos ids a) (t.pos ids b) = k)
            ↔ (t.pos ids b = i ∧ t.pos ids a = k) := by
          rw [max_eq_right c.le, min_eq_left c.le]
          exact ⟨fun h => h.2, fun h => ⟨ba.le, h⟩⟩
        rw [if_neg no, zero_add, h2]
        by_cases d : t.pos ids b = i ∧ t.pos ids a = k
        · rw [if_pos (yes.2 d), if_pos d, if_pos c]; ring
        · rw [if_neg (mt yes.1 d), if_neg d]
      · have no : ¬ (t.pos ids b = i ∧ t.pos ids a = k) := by omega
        have yes : (b ≤ a ∧ max (t.pos ids a) (t.pos ids b) = i ∧ min (t.pos ids a) (t.pos ids b) = k)
            ↔ (t.pos ids a = i ∧ t.pos ids b = k) := by
          rw [max_eq_left c.le, min_eq_right c.le]
          exact ⟨fun h => h.2, fun h => ⟨ba.le, h⟩⟩
        rw [if_neg no, add_zero, h1]
        by_cases d : t.pos ids a = i ∧ t.pos ids b = k
        · rw [if_pos (yes.2 d), if_pos d, if_neg c.not_gt]
        · rw [if_neg (mt yes.1 d), if_neg d]
    rcases lt_trichotomy b a with h | h | h
    · have z : ¬ (a ≤ b ∧ max (t.pos ids b) (t.pos ids a) = i ∧ min (t.pos ids b) (t.pos ids a) = k) :=
        fun c => h.not_ge c.1
      rw [key a b h, if_neg z, add_zero]
    · subst h
      have z : ¬ (b ≤ b ∧ max (t.pos ids b) (t.pos ids b) = i ∧ min (t.pos ids b) (t.pos ids b) = k) := by
        rw [max_self, min_self]; omega
      have z' : ¬ (t.pos ids b = i ∧ t.pos ids b = k) := by omega
      rw [if_neg z, if_neg z']
    · have z : ¬ (b ≤ a ∧ max (t.pos ids a) (t.pos ids b) = i ∧ min (t.pos ids a) (t.pos ids b) = k) :=
        fun c => h.not_ge c.1
      rw [key b a h, if_neg z, zero_add, add_comm]
  · have ik : i = k := by omega
    subst ik
    unfold load
    rw [Complex.re_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.re_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases d : t.pos ids a = i ∧ t.pos ids b = i
    · obtain rfl : a = b := hinj (d.1.trans d.2.symm)
      have yes : a ≤ a ∧ max (t.pos ids a) (t.pos ids a) = i ∧ min (t.pos ids a) (t.pos ids a) = i := by
        rw [max_self, min_self]; exact ⟨le_rfl, d.1, d.1⟩
      have h : herm t.Z a a = (((t.Z a a).re : ℝ) : ℂ) := by simp [Cells.herm]
      rw [if_pos yes, if_pos d, if_neg (lt_irrefl _), h]
      simp only [two_zpow_real, Complex.re_mul_ofReal, Complex.ofReal_mul]
    · have no : ¬ (b ≤ a ∧ max (t.pos ids a) (t.pos ids b) = i ∧ min (t.pos ids a) (t.pos ids b) = i) :=
        fun c => d (by omega)
      rw [if_neg no, if_neg d, Complex.zero_re, Complex.ofReal_zero]

/-! ## The sum of the parts at their places -/

/-- The matrix that picks the places of a part: `(emb f) y` is `y` at the places `f`. -/
def emb {m n : ℕ} (f : Fin m → ℕ) : Matrix (Fin m) (Fin n) ℂ := fun a i => if (i : ℕ) = f a then 1 else 0

private lemma emb_sandwich {m n : ℕ} (f : Fin m → ℕ) (V : Matrix (Fin m) (Fin m) ℂ) (i k : Fin n) :
    ((emb (n := n) f)ᴴ * V * emb f) i k = ∑ a, ∑ b, if f a = i ∧ f b = k then V a b else 0 := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, emb, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases h1 : (i : ℕ) = f a
  · by_cases h2 : (k : ℕ) = f b
    · rw [if_pos h1, if_pos h2, if_pos ⟨h1.symm, h2.symm⟩, star_one, one_mul, mul_one]
    · rw [if_neg h2, mul_zero, if_neg fun c => h2 c.2.symm]
  · rw [if_neg h1, star_zero, zero_mul, zero_mul, if_neg fun c => h1 c.1.symm]

private lemma emb_mulVec {m n : ℕ} (f : Fin m → ℕ) (y : Fin n → ℂ) (a : Fin m) (h : f a < n) :
    ((emb (n := n) f) *ᵥ y) a = y ⟨f a, h⟩ := by
  unfold Matrix.mulVec dotProduct emb
  rw [Finset.sum_eq_single (⟨f a, h⟩ : Fin n)]
  · simp
  · intro j _ ne
    have : ¬ (j : ℕ) = f a := fun c => ne (Fin.ext c)
    simp only [if_neg this, zero_mul]
  · exact fun c => absurd (Finset.mem_univ _) c

private lemma frontMatrix_apply {n : ℕ} (p : Fin n → ℤ) (Z : Fin n → Fin n → ℂ) (loss : Fin n → ℝ) (i k : Fin n) :
    eliminate_fronts.frontMatrix p Z loss i k
      = (2 : ℂ) ^ p i * (herm Z i k - if i = k then (loss i : ℂ) else 0) * (2 : ℂ) ^ p k := by
  unfold eliminate_fronts.frontMatrix units
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.sub_apply, Matrix.diagonal_apply]

private lemma frontMatrix_herm {n : ℕ} (p : Fin n → ℤ) (Z : Fin n → Fin n → ℂ) (loss : Fin n → ℝ) :
    (eliminate_fronts.frontMatrix p Z loss).IsHermitian := by
  have H : (herm Z - Matrix.diagonal fun i => (loss i : ℂ)).IsHermitian := by
    refine (Cells.herm_isHermitian _).sub (Matrix.isHermitian_diagonal_of_self_adjoint _ ?_)
    funext i; simp
  have D : (units p)ᴴ = units p := by
    unfold units
    rw [Matrix.diagonal_conjTranspose]
    congr 1; funext i
    simp [Pi.star_apply]
  have h := Matrix.isHermitian_conjTranspose_mul_mul (units p) H
  rwa [D] at h

private lemma listSum_herm {α : Type} {n : ℕ} (L : List α) (B : α → Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ t ∈ L, (B t).IsHermitian) : (L.map B).sum.IsHermitian := by
  induction L with
  | nil => exact Matrix.isHermitian_zero
  | cons t L ih =>
    rw [List.map_cons, List.sum_cons]
    exact (h t List.mem_cons_self).add (ih fun s hs => h s (List.mem_cons_of_mem _ hs))

private lemma listSum_apply {α : Type} {n : ℕ} (L : List α) (B : α → Matrix (Fin n) (Fin n) ℂ) (i k : Fin n) :
    (L.map B).sum i k = (L.map fun t => B t i k).sum := by
  induction L with
  | nil => rfl
  | cons t L ih => rw [List.map_cons, List.sum_cons, Matrix.add_apply, ih, List.map_cons, List.sum_cons]

private lemma listSum_qf {α : Type} {n : ℕ} (L : List α) (B : α → Matrix (Fin n) (Fin n) ℂ) (y : Fin n → ℂ) :
    qf (L.map B).sum y = (L.map fun t => qf (B t) y).sum := by
  induction L with
  | nil => exact Cells.qf_zero y
  | cons t L ih => rw [List.map_cons, List.sum_cons, qf_add', ih, List.map_cons, List.sum_cons]

private lemma listSum_front {α : Type} (L : List α) (G : α → ℂ) (l : α → ℝ) (c d : ℂ) (q : Prop) [Decidable q] :
    (L.map fun t => c * (G t - if q then (l t : ℂ) else 0) * d).sum
      = c * ((L.map G).sum - if q then (((L.map l).sum : ℝ) : ℂ) else 0) * d := by
  induction L with
  | nil => simp
  | cons t L ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    split_ifs <;> push_cast <;> ring

private lemma listSum_re {α : Type} (L : List α) (G : α → ℂ) :
    (((L.map G).sum.re : ℝ) : ℂ) = (L.map fun t => (((G t).re : ℝ) : ℂ)).sum := by
  induction L with
  | nil => simp
  | cons t L ih => simp only [List.map_cons, List.sum_cons, Complex.add_re, Complex.ofReal_add, ih]

/-- One part, one entry: the scale `p` of the front cancels. -/
private lemma part_entry {n : ℕ} (ids : Fin n → ℕ) (p : ℕ → ℤ) (t : Part) (i k : Fin n) :
    (2 : ℂ) ^ p i *
        ((∑ a : Fin t.n, ∑ b : Fin t.n, if t.pos ids a = i ∧ t.pos ids b = k then
            herm t.Z a b * (2 : ℂ) ^ (t.e a - p (t.pos ids a)) * (2 : ℂ) ^ (t.e b - p (t.pos ids b)) else 0)
          - if i = k then ((loadLoss ids p t i : ℝ) : ℂ) else 0) * (2 : ℂ) ^ p k
      = ((emb (n := n) (t.pos ids))ᴴ * t.matrix * emb (t.pos ids)) i k := by
  have loss : (if i = k then ((loadLoss ids p t i : ℝ) : ℂ) else 0)
      = ∑ a : Fin t.n, ∑ b : Fin t.n, if t.pos ids a = i ∧ t.pos ids b = k then
          (if a = b then (t.loss a : ℂ) * (4 : ℂ) ^ (t.e a - p i) else 0) else 0 := by
    split_ifs with h
    · subst h
      unfold loadLoss
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a]
      · by_cases c : t.pos ids a = i
        · rw [if_pos c, if_pos ⟨c, c⟩, if_pos rfl]; push_cast; rfl
        · rw [if_neg c, if_neg fun d => c d.1, Complex.ofReal_zero]
      · intro b _ ne
        split_ifs with c d
        · exact absurd d.symm ne
        all_goals rfl
      · exact fun c => absurd (Finset.mem_univ _) c
    · symm
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      split_ifs with c d
      · subst d
        exact absurd (Fin.ext (c.1.symm.trans c.2)) h
      all_goals rfl
  rw [loss, emb_sandwich, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases c : t.pos ids a = i ∧ t.pos ids b = k
  · simp only [if_pos c]
    unfold Part.matrix
    rw [frontMatrix_apply, c.1, c.2]
    have s : ∀ x y : ℤ, (2 : ℂ) ^ y * (2 : ℂ) ^ (x - y) = (2 : ℂ) ^ x := fun x y => by
      rw [← zpow_add₀ two_ne_zero, add_sub_cancel]
    rw [← s (t.e a) (p i), ← s (t.e b) (p k)]
    by_cases d : a = b
    · subst d
      have ik : (i : ℕ) = k := c.1.symm.trans c.2
      rw [if_pos rfl, if_pos rfl, ← ik,
        show (4 : ℂ) ^ (t.e a - p i) = (2 : ℂ) ^ (t.e a - p i) * (2 : ℂ) ^ (t.e a - p i) by
          rw [← mul_zpow]; norm_num]
      ring
    · rw [if_neg d, if_neg d]; ring
  · rw [if_neg c, if_neg c, if_neg c, sub_zero, mul_zero, zero_mul]

/-- **The front matrix is the sum of the parts at the places of their unknowns.** `sorted`: the unknowns of the front
(`symbolic_fronts`, conclusion 2). `lies`: those of a part are different and lie in the front (conclusions 2 and 3, and
the test of line 48 of `symbolic.py`). `hZ`, `hl`: the lower triangle and the losses of the front are what the parts put
there. -/
theorem qf_front {n : ℕ} {ids : Fin n → ℕ} (sorted : StrictMono ids) (p : ℕ → ℤ) (S : List Part)
    (lies : ∀ t ∈ S, Lies ids t) (Z : Fin n → Fin n → ℂ) (loss : Fin n → ℝ)
    (hZ : ∀ i k : Fin n, k ≤ i → Z i k = (S.map fun t => load ids p t i k).sum)
    (hl : ∀ i : Fin n, loss i = (S.map fun t => loadLoss ids p t i).sum) (x : ℕ → ℂ) :
    qf (eliminate_fronts.frontMatrix (fun i : Fin n => p i) Z loss) (x ∘ ids) = (S.map fun t => t.value x).sum := by
  set B : Part → Matrix (Fin n) (Fin n) ℂ := fun t => (emb (n := n) (t.pos ids))ᴴ * t.matrix * emb (t.pos ids) with hB
  have low : ∀ i k : Fin n, k ≤ i →
      eliminate_fronts.frontMatrix (fun i : Fin n => p i) Z loss i k = (S.map B).sum i k := by
    intro i k ki
    have H : herm Z i k = (S.map fun t => ∑ a : Fin t.n, ∑ b : Fin t.n,
        if t.pos ids a = (i : ℕ) ∧ t.pos ids b = (k : ℕ) then
          herm t.Z a b * (2 : ℂ) ^ (t.e a - p (t.pos ids a)) * (2 : ℂ) ^ (t.e b - p (t.pos ids b)) else 0).sum := by
      have one := fun t ht => herm_load ids p t (pos_good sorted (lies t ht)).1 i k (Fin.le_def.1 ki)
      rcases lt_or_eq_of_le ki with lt | eq
      · have h : herm Z i k = Z i k := by simp [Cells.herm, lt]
        rw [h, hZ i k ki]
        refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
        rw [← one t ht, if_pos (Fin.lt_def.1 lt)]
      · subst eq
        have h : herm Z k k = (((Z k k).re : ℝ) : ℂ) := by simp [Cells.herm]
        rw [h, hZ k k le_rfl, listSum_re]
        refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
        rw [← one t ht, if_neg (lt_irrefl _)]
    rw [frontMatrix_apply, listSum_apply, H, hl i, ← listSum_front]
    refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    exact part_entry ids p t i k
  have same : eliminate_fronts.frontMatrix (fun i : Fin n => p i) Z loss = (S.map B).sum := by
    have Ah := frontMatrix_herm (fun i : Fin n => p i) Z loss
    have Bh : (S.map B).sum.IsHermitian := listSum_herm S B fun t _ =>
      Matrix.isHermitian_conjTranspose_mul_mul _ (frontMatrix_herm _ _ _)
    ext i k
    rcases le_total k i with h | h
    · exact low i k h
    · rw [← Ah.apply i k, ← Bh.apply i k, low k i h]
  rw [same, listSum_qf]
  refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
  have places := (pos_good sorted (lies t ht)).2
  rw [hB]
  dsimp only
  rw [qf_conj]
  unfold Part.value
  congr 1
  funext a
  obtain ⟨h, e⟩ := places a
  rw [emb_mulVec _ _ a h, Function.comp_apply, e, Function.comp_apply]

end elimination.front_represents
