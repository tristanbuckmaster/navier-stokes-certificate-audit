import Audit.Common.SweepLinkAbs

/-!
# `abs_sums` on pairs with low words: a model of the wrapper, and `AbsSame`, `AbsRect` for it

`arith/front.py:34-46` with both arrays `h` and `l` and without weights, written here by hand: `abs_sums` makes
`partials`, starts `fk_abs_sums` and raises unless the code is 0. These are the calls of `eliminate_front_dense`
(`factor.py:1210, 1245, 1246`). The calls without low words are in `SweepLinkAbs.lean` (`absSame_spec`, `absRect_spec`).

Proved: `absSameP_spec`, `absRectP_spec`: `AbsSame pairSize PairOf.IsFin` and `AbsRect pairSize PairOf.IsFin`
(`FactorAux.lean`) for the model, from `fk_abs_sums.contract`. `absSameP_example`: a result exists for data that are
not 0.

Assumed inside the model: N2 (`ErrorStays`); the two sizes are below `2^30` (C ints; memory); the memory layout
(`FitsP`: the two arrays have the same layout, as line 41 tests, and `partials` is new).
Not proved: that the model is the program.
-/

open NSOrbit NSOrbit.KitFloat Common
open elimination.factor
open arith.kernels.front_kernels
open arith.kernels.balls (Memory)
open Common.SweepLink (word isCx size_word fin_word)
open scoped BigOperators ComplexConjugate

namespace Common.GapDense

/-- Where the arrays of one call lie, and what is in the memory before it. -/
structure LayoutP where
  hi : ℤ
  lo : ℤ
  ld : ℤ
  rs : ℤ
  cs : ℤ
  work : ℤ
  before : Memory

/-- The arguments of `fk_abs_sums` as `abs_sums` gives them with low words and without weights (`front.py:44-46`). -/
def sumsCallP (k : Kind) (lower : Bool) (nrow ncol : ℕ) (l : LayoutP) : SumsCall :=
  { cx := isCx k, hi := l.hi, lo := some l.lo, ld := l.ld, nrow := nrow, ncol := ncol, row_w := none, col_w := none,
    lower := lower, dshift := 0 }

/-- The memory holds the two words of the block `X` and the two vectors (`one`: they are the same vector);
`partials` is new (`front.py:42-43`). -/
structure FitsP {k : Kind} (same lower : Bool) (nrow ncol : ℕ) (X : ℕ → ℕ → PairOf k) (oldR oldC : ℕ → Float64Val)
    (l : LayoutP) : Prop where
  his : ∀ i < nrow, ∀ j < ncol, ∀ c < width (isCx k),
    l.before (l.hi + (sumsCallP k lower nrow ncol l).place i j c) = word (X i j).hi c
  los : ∀ i < nrow, ∀ j < ncol, ∀ c < width (isCx k),
    l.before (l.lo + (sumsCallP k lower nrow ncol l).place i j c) = word (X i j).lo c
  rows : ∀ i < nrow, l.before (l.rs + i) = oldR i
  cols : ∀ j < ncol, l.before (l.cs + j) = oldC j
  one : same = true → l.cs = l.rs
  two : same = false → ∀ x, InRange l.rs nrow x → ¬ InRange l.cs ncol x
  apart : ∀ a, InRange l.work ((ncol + 255) / 256 * nrow + (nrow + 63) / 64 * ncol) a →
    a ∉ (sumsCallP k lower nrow ncol l).Reads ∧ ¬ InRange l.rs nrow a ∧ ¬ InRange l.cs ncol a

/-- `abs_sums`: the start of `fk_abs_sums`, `ensure_ok`, and the two vectors afterwards. -/
noncomputable def wrapperP (M : ArithModel) {k : Kind} (same lower : Bool) (nrow ncol : ℕ) (X : ℕ → ℕ → PairOf k)
    (oldR oldC : ℕ → Float64Val) : Prog ((ℕ → Float64Val) × (ℕ → Float64Val)) := do
  Prog.require (nrow < 2 ^ 30 ∧ ncol < 2 ^ 30)
  let l ← Prog.any fun l : LayoutP => FitsP same lower nrow ncol X oldR oldC l
  let o ← fk_abs_sums M (sumsCallP k lower nrow ncol l) l.rs l.cs l.work l.before
  Prog.require (ErrorStays o.2.2 o.2.1 ∧ o.2.1 = 0)
  pure (fun i : ℕ => o.1 (l.rs + (i : ℤ)), fun j : ℕ => o.1 (l.cs + (j : ℤ)))

/-- The call on a square block (`factor.py:1210, 1246`: `diag = 0`, one vector), in the numbering of `[a, b)`. -/
noncomputable def absSameP (M : ArithModel) {k : Kind} (a b : ℕ) (X : ℕ → ℕ → PairOf k) (old : ℕ → Float64Val) :
    Prog (ℕ → Float64Val) := do
  let o ← wrapperP M true true (b - a) (b - a) (fun i j => X (a + i) (a + j)) (fun i => old (a + i))
    (fun i => old (a + i))
  pure fun i => if i ∈ Finset.Ico a b then o.1 (i - a) else old i

/-- The call on a rectangle (`factor.py:1245`: rows `[i0, i1)`, columns `[a, b)`, two vectors). -/
noncomputable def absRectP (M : ArithModel) {k : Kind} (i0 i1 a b : ℕ) (X : ℕ → ℕ → PairOf k)
    (oldR oldC : ℕ → Float64Val) : Prog ((ℕ → Float64Val) × (ℕ → Float64Val)) := do
  let o ← wrapperP M false false (i1 - i0) (b - a) (fun i j => X (i0 + i) (a + j)) (fun i => oldR (i0 + i))
    (fun j => oldC (a + j))
  pure (fun i => if i ∈ Finset.Ico i0 i1 then o.1 (i - i0) else oldR i,
    fun j => if j ∈ Finset.Ico a b then o.2 (j - a) else oldC j)

lemma wrapperP_run {M : ArithModel} {k : Kind} {same lower : Bool} {nrow ncol : ℕ} {X : ℕ → ℕ → PairOf k}
    {oldR oldC : ℕ → Float64Val} {r : (ℕ → Float64Val) × (ℕ → Float64Val)}
    (out : r ∈ wrapperP M same lower nrow ncol X oldR oldC) :
    ∃ l : LayoutP, FitsP same lower nrow ncol X oldR oldC l ∧ nrow < 2 ^ 30 ∧ ncol < 2 ^ 30 ∧
      ∃ (after : Memory) (code : ℤ) (refused : Fin 3 → Bool),
        (after, code, refused) ∈ fk_abs_sums M (sumsCallP k lower nrow ncol l) l.rs l.cs l.work l.before ∧
        ErrorStays refused code ∧ code = 0 ∧
        r = (fun i : ℕ => after (l.rs + (i : ℤ)), fun j : ℕ => after (l.cs + (j : ℤ))) := by
  unfold wrapperP at out
  obtain ⟨_, ⟨n1, n2⟩, l, hl, ⟨after, code, refused⟩, ho, _, ⟨st, c0⟩, e⟩ := out
  exact ⟨l, hl, n1, n2, after, code, refused, ho, st, c0, e⟩

/-- `b_ij` of the kernel is the number that `AbsSame` asks for. -/
lemma fitsP_b {k : Kind} {same lower : Bool} {nrow ncol : ℕ} {X : ℕ → ℕ → PairOf k} {oldR oldC : ℕ → Float64Val}
    {l : LayoutP} (h : FitsP same lower nrow ncol X oldR oldC l) {i j : ℕ} (hi : i < nrow) (hj : j < ncol) :
    (sumsCallP k lower nrow ncol l).b l.before i j = pairSize (X i j) := by
  unfold SumsCall.b pairSize
  rw [size_word, size_word, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c hc => ?_
  change |(l.before (l.hi + (sumsCallP k lower nrow ncol l).place i j c)).val| +
    |(l.before (l.lo + (sumsCallP k lower nrow ncol l).place i j c)).val| = _
  rw [h.his i hi j hj c (Finset.mem_range.1 hc), h.los i hi j hj c (Finset.mem_range.1 hc)]

lemma fitsP_fin {k : Kind} {same lower : Bool} {nrow ncol : ℕ} {X : ℕ → ℕ → PairOf k} {oldR oldC : ℕ → Float64Val}
    {l : LayoutP} (h : FitsP same lower nrow ncol X oldR oldC l) {i j : ℕ} (hi : i < nrow) (hj : j < ncol)
    (w : (sumsCallP k lower nrow ncol l).WordsFin l.before i j) : PairOf.IsFin (X i j) := by
  refine ⟨fin_word _ fun c hc => ?_, fin_word _ fun c hc => ?_⟩
  · have f := (w c hc).1
    change (l.before (l.hi + (sumsCallP k lower nrow ncol l).place i j c)).IsFin at f
    rwa [h.his i hi j hj c hc] at f
  · have f := (w c hc).2 l.lo rfl
    change (l.before (l.lo + (sumsCallP k lower nrow ncol l).place i j c)).IsFin at f
    rwa [h.los i hi j hj c hc] at f

/-- The theorem of the kernel for one run of the wrapper with code 0, without weights. -/
lemma wrapperP_contract (M : ArithModel) {k : Kind} {same lower : Bool} {nrow ncol : ℕ} {X : ℕ → ℕ → PairOf k}
    {oldR oldC : ℕ → Float64Val} {l : LayoutP} (hl : FitsP same lower nrow ncol X oldR oldC l)
    (n1 : nrow < 2 ^ 30) (n2 : ncol < 2 ^ 30) (nnR : ∀ i < nrow, NonNegOrInf (oldR i))
    (nnC : ∀ j < ncol, NonNegOrInf (oldC j)) {after : Memory} {code : ℤ} {refused : Fin 3 → Bool}
    (hk : (after, code, refused) ∈ fk_abs_sums M (sumsCallP k lower nrow ncol l) l.rs l.cs l.work l.before)
    (st : ErrorStays refused code) (c0 : code = 0) :
    (∀ i < nrow, NonNegOrInf (after (l.rs + (i : ℤ))) ∧ ((after (l.rs + (i : ℤ))).IsFin → (oldR i).IsFin ∧
      (∀ j < ncol, (sumsCallP k lower nrow ncol l).Counts i j →
        (sumsCallP k lower nrow ncol l).WordsFin l.before i j) ∧
      (oldR i).val + ∑ j ∈ (Finset.range ncol).filter (fun j => (sumsCallP k lower nrow ncol l).Counts i j),
        (sumsCallP k lower nrow ncol l).b l.before i j ≤ (after (l.rs + (i : ℤ))).val)) ∧
    (∀ j < ncol, NonNegOrInf (after (l.cs + (j : ℤ))) ∧ ((after (l.cs + (j : ℤ))).IsFin → (oldC j).IsFin ∧
      (∀ i < nrow, (sumsCallP k lower nrow ncol l).Counts i j → ¬ (sumsCallP k lower nrow ncol l).Diag i j →
        (sumsCallP k lower nrow ncol l).WordsFin l.before i j) ∧
      (oldC j).val + ∑ i ∈ (Finset.range nrow).filter (fun i => (sumsCallP k lower nrow ncol l).Counts i j ∧
          ¬ (sumsCallP k lower nrow ncol l).Diag i j),
        (sumsCallP k lower nrow ncol l).b l.before i j ≤ (after (l.cs + (j : ℤ))).val)) ∧
    (lower = true → nrow = ncol → l.rs = l.cs → ∀ i < nrow, (after (l.rs + (i : ℤ))).IsFin →
      (∀ j < ncol, i < j → (sumsCallP k lower nrow ncol l).WordsFin l.before j i) ∧
      (oldR i).val + ∑ j ∈ (Finset.range ncol).filter (fun j => j ≤ i), (sumsCallP k lower nrow ncol l).b l.before i j
        + ∑ j ∈ (Finset.range ncol).filter (fun j => i < j), (sumsCallP k lower nrow ncol l).b l.before j i ≤
          (after (l.rs + (i : ℤ))).val) := by
  have con := fk_abs_sums.contract M (sumsCallP k lower nrow ncol l) l.rs l.cs l.work l.before after code refused n1 n2
    (by change (0 : ℤ) + (nrow : ℤ) + 64 ≤ 2 ^ 31; omega) (fun _ _ => nonNegOrInf_one) (fun _ _ => nonNegOrInf_one)
    (fun i hi => by
      rw [hl.rows i hi]; exact nnR i hi)
    (fun j hj => by
      rw [hl.cols j hj]; exact nnC j hj) hl.apart hk
  have rw1 : ∀ i, (weight l.before (sumsCallP k lower nrow ncol l).row_w i).val = 1 := fun _ => val_float64One
  have cw1 : ∀ i, (weight l.before (sumsCallP k lower nrow ncol l).col_w i).val = 1 := fun _ => val_float64One
  obtain ⟨R, C, L⟩ := con.2.2.2 st c0
  refine ⟨fun i hi => ?_, fun j hj => ?_, fun low sq rc i hi f => ?_⟩
  · have r := R i hi
    simp only [cw1, mul_one] at r
    refine ⟨r.1, fun f => ?_⟩
    obtain ⟨a, b, c⟩ := r.2 f
    rw [hl.rows i hi] at a c
    exact ⟨a, fun j hj h => (b j hj h).1, c⟩
  · have r := C j hj
    simp only [rw1, mul_one] at r
    refine ⟨r.1, fun f => ?_⟩
    obtain ⟨a, b, c⟩ := r.2 f
    rw [hl.cols j hj] at a c
    exact ⟨a, fun i hi h d => (b i hi h d).1, c⟩
  · have r := L low rfl sq rc rfl i hi f
    simp only [cw1, mul_one] at r
    refine ⟨fun j hj h => (r.1 j hj h).1, ?_⟩
    have c := r.2
    rw [hl.rows i hi] at c
    exact c

/-- **`AbsSame pairSize PairOf.IsFin`** (the hypothesis `hsameP`) for the wrapper. -/
theorem absSameP_spec (M : ArithModel) (k : Kind) : AbsSame pairSize PairOf.IsFin (absSameP M (k := k)) := by
  intro a b X old nn new hnew
  unfold absSameP at hnew
  obtain ⟨o, ho, e⟩ := hnew
  obtain rfl := Prog.mem_pure.1 e
  obtain ⟨l, hl, n1, n2, after, code, refused, hk, st, c0, rfl⟩ := wrapperP_run ho
  obtain ⟨R, -, L⟩ := wrapperP_contract M hl n1 n2 (fun i _ => nn _) (fun i _ => nn _) hk st c0
  refine ⟨fun i => ?_, fun i hi => if_neg hi, fun i hi f => ?_⟩
  · by_cases h : i ∈ Finset.Ico a b
    · simp only [if_pos h]
      rw [Finset.mem_Ico] at h
      exact (R (i - a) (show i - a < b - a by omega)).1
    · simp only [if_neg h]; exact nn i
  · simp only [if_pos hi] at f ⊢
    rw [Finset.mem_Ico] at hi
    obtain ⟨i', rfl⟩ : ∃ i', i = a + i' := ⟨i - a, by omega⟩
    have hi' : i' < b - a := by omega
    rw [Nat.add_sub_cancel_left] at f ⊢
    obtain ⟨fold, words, -⟩ := (R i' hi').2 f
    obtain ⟨upper, all⟩ := L rfl rfl (hl.one rfl).symm i' hi' f
    refine ⟨fold, fun j hj => ?_, ?_⟩
    · rw [Finset.mem_Ico] at hj
      obtain ⟨j', rfl⟩ : ∃ j', j = a + j' := ⟨j - a, by omega⟩
      have hj' : j' < b - a := by omega
      by_cases hle : j' ≤ i'
      · rw [max_eq_left (by omega : a + j' ≤ a + i'), min_eq_right (by omega : a + j' ≤ a + i')]
        exact fitsP_fin hl hi' hj' (words j' hj' (fun _ => by change (j' : ℤ) ≤ (i' : ℤ) + 0; omega))
      · rw [max_eq_right (by omega : a + i' ≤ a + j'), min_eq_left (by omega : a + i' ≤ a + j')]
        exact fitsP_fin hl hj' hi' (upper j' hj' (by omega))
    · have sum : ∑ j ∈ Finset.Ico a b, pairSize (X (max (a + i') j) (min (a + i') j)) =
          (∑ j ∈ (Finset.range (b - a)).filter (fun j => j ≤ i'),
              (sumsCallP k true (b - a) (b - a) l).b l.before i' j) +
            ∑ j ∈ (Finset.range (b - a)).filter (fun j => i' < j),
              (sumsCallP k true (b - a) (b - a) l).b l.before j i' := by
        rw [Finset.sum_Ico_eq_sum_range,
          ← Finset.sum_filter_add_sum_filter_not (Finset.range (b - a)) (fun j => j ≤ i')]
        congr 1
        · refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_filter, Finset.mem_range] at hj
          rw [fitsP_b hl hi' hj.1, max_eq_left (by omega : a + j ≤ a + i'), min_eq_right (by omega : a + j ≤ a + i')]
        · rw [Finset.filter_congr (fun j _ => not_le : ∀ j ∈ Finset.range (b - a), ¬ j ≤ i' ↔ i' < j)]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_filter, Finset.mem_range] at hj
          rw [fitsP_b hl hj.1 hi', max_eq_right (by omega : a + i' ≤ a + j), min_eq_left (by omega : a + i' ≤ a + j)]
      rw [sum, ← add_assoc]
      exact all

/-- **`AbsRect pairSize PairOf.IsFin`** (the hypothesis `hrectP`) for the wrapper. -/
theorem absRectP_spec (M : ArithModel) (k : Kind) : AbsRect pairSize PairOf.IsFin (absRectP M (k := k)) := by
  intro i0 i1 a b X oldR oldC nnR nnC out hout
  unfold absRectP at hout
  obtain ⟨o, ho, e⟩ := hout
  obtain rfl := Prog.mem_pure.1 e
  obtain ⟨l, hl, n1, n2, after, code, refused, hk, st, c0, rfl⟩ := wrapperP_run ho
  obtain ⟨R, C, -⟩ := wrapperP_contract M hl n1 n2 (fun i _ => nnR _) (fun j _ => nnC _) hk st c0
  have counts : ∀ i j, (sumsCallP k false (i1 - i0) (b - a) l).Counts i j := fun _ _ h => Bool.noConfusion h
  have diag : ∀ i j, ¬ (sumsCallP k false (i1 - i0) (b - a) l).Diag i j := fun _ _ h => Bool.noConfusion h.1
  refine ⟨fun i => ?_, fun j => ?_, fun i hi => if_neg hi, fun j hj => if_neg hj, fun i hi f => ?_, fun j hj f => ?_⟩
  · by_cases h : i ∈ Finset.Ico i0 i1
    · simp only [if_pos h]
      rw [Finset.mem_Ico] at h
      exact (R (i - i0) (show i - i0 < i1 - i0 by omega)).1
    · simp only [if_neg h]; exact nnR i
  · by_cases h : j ∈ Finset.Ico a b
    · simp only [if_pos h]
      rw [Finset.mem_Ico] at h
      exact (C (j - a) (show j - a < b - a by omega)).1
    · simp only [if_neg h]; exact nnC j
  · simp only [if_pos hi] at f ⊢
    rw [Finset.mem_Ico] at hi
    obtain ⟨i', rfl⟩ : ∃ i', i = i0 + i' := ⟨i - i0, by omega⟩
    have hi' : i' < i1 - i0 := by omega
    rw [Nat.add_sub_cancel_left] at f ⊢
    obtain ⟨fold, words, low⟩ := (R i' hi').2 f
    refine ⟨fold, fun j hj => ?_, ?_⟩
    · rw [Finset.mem_Ico] at hj
      obtain ⟨j', rfl⟩ : ∃ j', j = a + j' := ⟨j - a, by omega⟩
      have hj' : j' < b - a := by omega
      exact fitsP_fin hl hi' hj' (words j' hj' (counts _ _))
    · have sum : ∑ j ∈ Finset.Ico a b, pairSize (X (i0 + i') j) =
          ∑ j ∈ (Finset.range (b - a)).filter (fun j => (sumsCallP k false (i1 - i0) (b - a) l).Counts i' j),
            (sumsCallP k false (i1 - i0) (b - a) l).b l.before i' j := by
        rw [Finset.sum_Ico_eq_sum_range, Finset.filter_true_of_mem (fun j _ => counts i' j)]
        exact Finset.sum_congr rfl fun j hj => (fitsP_b hl hi' (Finset.mem_range.1 hj)).symm
      rw [sum]
      exact low
  · simp only [if_pos hj] at f ⊢
    rw [Finset.mem_Ico] at hj
    obtain ⟨j', rfl⟩ : ∃ j', j = a + j' := ⟨j - a, by omega⟩
    have hj' : j' < b - a := by omega
    rw [Nat.add_sub_cancel_left] at f ⊢
    obtain ⟨fold, words, low⟩ := (C j' hj').2 f
    refine ⟨fold, fun i hi => ?_, ?_⟩
    · rw [Finset.mem_Ico] at hi
      obtain ⟨i', rfl⟩ : ∃ i', i = i0 + i' := ⟨i - i0, by omega⟩
      have hi' : i' < i1 - i0 := by omega
      exact fitsP_fin hl hi' hj' (words i' hi' (counts _ _) (diag _ _))
    · have sum : ∑ i ∈ Finset.Ico i0 i1, pairSize (X i (a + j')) =
          ∑ i ∈ (Finset.range (i1 - i0)).filter (fun i => (sumsCallP k false (i1 - i0) (b - a) l).Counts i j' ∧
              ¬ (sumsCallP k false (i1 - i0) (b - a) l).Diag i j'),
            (sumsCallP k false (i1 - i0) (b - a) l).b l.before i j' := by
        rw [Finset.sum_Ico_eq_sum_range, Finset.filter_true_of_mem (fun i _ => ⟨counts i j', diag i j'⟩)]
        exact Finset.sum_congr rfl fun i hi => (fitsP_b hl (Finset.mem_range.1 hi) hj').symm
      rw [sum]
      exact low

/-- The hypotheses hold together and the call returns, for data that are not 0: one real entry with high word 1. -/
theorem absSameP_example (M : ArithModel) :
    ∃ r, r ∈ absSameP M (k := .real) 0 1 (fun _ _ => ⟨float64One, float64Zero⟩) (fun _ => float64Zero) := by
  set before : Memory := fun a => if a = 0 then float64One else float64Zero with hb
  set l : LayoutP := ⟨0, 1, 1, 2, 2, 3, before⟩ with hl
  have place : ∀ i j c : ℕ, i < 1 → j < 1 → c < 1 → (sumsCallP .real true 1 1 l).place i j c = 0 := by
    intro i j c hi hj hc
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    obtain rfl : c = 0 := by omega
    simp [sumsCallP, SumsCall.place, hl]
  have fits : FitsP (k := .real) true true 1 1 (fun _ _ => ⟨float64One, float64Zero⟩) (fun _ => float64Zero)
      (fun _ => float64Zero) l := by
    refine ⟨fun i hi j hj c hc => ?_, fun i hi j hj c hc => ?_, fun i hi => ?_, fun j hj => ?_, fun _ => rfl,
      fun h => absurd h (by simp), fun a ha => ?_⟩
    · rw [place i j c hi hj hc]
      rfl
    · rw [place i j c hi hj hc]
      rfl
    · obtain rfl : i = 0 := by omega
      rfl
    · obtain rfl : j = 0 := by omega
      rfl
    · unfold InRange at ha
      change (3 : ℤ) ≤ a ∧ a < 3 + 2 at ha
      refine ⟨fun r => ?_, fun r => ?_, fun r => ?_⟩
      · rcases r with ⟨i, j, c, hi, hj, -, hc, h⟩ | ⟨p, i, h, -⟩ | ⟨p, j, h, -⟩
        · rcases h with h | ⟨lo, hlo, h⟩
          · rw [place i j c hi hj hc] at h
            change a = 0 + 0 at h
            omega
          · obtain rfl : (1 : ℤ) = lo := Option.some.inj hlo
            rw [place i j c hi hj hc] at h
            omega
        · cases h
        · cases h
      · change (2 : ℤ) ≤ a ∧ a < 2 + 1 at r
        omega
      · change (2 : ℤ) ≤ a ∧ a < 2 + 1 at r
        omega
  set C := sumsCallP .real true 1 1 l with hC
  obtain ⟨a1, h1⟩ := abs_sums_kernel.exists_result M C l.work (l.work + (1 * 1 : ℕ)) (1, 1) l.before
  obtain ⟨a2, h2⟩ := sum_parts_ru_kernel.exists_result M l.work 1 1 l.rs 1 a1
  obtain ⟨a3, h3⟩ := sum_parts_ru_kernel.exists_result M (l.work + (1 * 1 : ℕ)) 1 1 l.cs 1 a2
  have hk : (a3, (0 : ℤ), fun _ => false) ∈ fk_abs_sums M C l.rs l.cs l.work l.before := by
    rw [fk_abs_sums_def]
    refine ⟨fun _ => false, ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩, a1, ?_, a2, ?_, a3, ?_, 0,
      ⟨Or.inl rfl, fun h => by simp at h⟩, rfl⟩
    · exfalso
      simp only [hC, sumsCallP, BadGrid] at h
      omega
    · exfalso
      simp only [hC, sumsCallP] at h
      omega
    · exfalso
      simp only [hC, sumsCallP] at h
      omega
    · simpa [hC, sumsCallP] using h1
    · simpa [hC, sumsCallP] using h2
    · simpa [hC, sumsCallP] using h3
  refine ⟨_, (fun i => a3 (l.rs + i), fun j => a3 (l.cs + j)), ?_, rfl⟩
  refine ⟨(), ⟨by norm_num, by norm_num⟩, l, fits, (a3, 0, fun _ => false), hk, (), ⟨fun h => ?_, rfl⟩, rfl⟩
  obtain ⟨_, h⟩ := h
  simp at h

end Common.GapDense

#print axioms Common.GapDense.absSameP_spec
#print axioms Common.GapDense.absRectP_spec
#print axioms Common.GapDense.absSameP_example
