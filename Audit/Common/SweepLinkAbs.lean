import Audit.Common.AbsSumsUpper

/-!
# A model of the wrapper `abs_sums` over the kernel

`arith/front.py:34-46` without weights, written here: it makes `partials`, starts `fk_abs_sums` and raises unless the code
is 0. `absSame_kernel`, `absRect_kernel`, `absSame_spec`, `absRect_spec` prove `KernelSame`, `KernelRect` (both in
`AbsSumsUpper.lean`), `AbsSame`, `AbsRect` (both in `FactorAux.lean`) for it from `fk_abs_sums.contract`. Assumed inside
the model: N2 (`ErrorStays`); the two sizes are below `2^30` (C ints; memory). `wrapper_exists`: a result exists.
`absSame` and `absRect` are the two calls of `_Sweep` (`factor.py:266, 293`). See also `Audit/Common/SweepLink.lean`.
-/

open NSOrbit NSOrbit.KitFloat Common
open elimination.factor
open NSOrbit.Rnd2aDefs (cutRange middleOf ceilDiv)
open NSOrbit.LapRnd121Sums (Chain chain_le)
open arith.kernels.front_kernels
open arith.kernels.balls (Memory)
open arith.front (places mem_places Subtracted)
open Common.AbsSumsUpper
open scoped BigOperators ComplexConjugate

namespace Common.SweepLink

/-! ## The wrapper `abs_sums`, `arith/front.py:34-46` -/

/-- Word `c` of a stored number: the number itself, or real and imaginary part. -/
def word : {k : Kind} → NumOf k → ℕ → Float64Val
  | .real, x, _ => x
  | .complex, z, c => if c = 0 then z.1 else z.2

/-- `_is_complex`. -/
def isCx : Kind → Bool
  | .real => false
  | .complex => true

lemma size_word : {k : Kind} → (x : NumOf k) → NumOf.size x = ∑ c ∈ Finset.range (width (isCx k)), |(word x c).val|
  | .real, x => by simp [NumOf.size, word, isCx, width]
  | .complex, z => by simp [NumOf.size, word, isCx, width, Finset.sum_range_succ]

lemma fin_word : {k : Kind} → (x : NumOf k) → (∀ c < width (isCx k), (word x c).IsFin) → NumOf.IsFin x
  | .real, _, h => h 0 (by simp [width, isCx])
  | .complex, _, h => ⟨h 0 (by simp [width, isCx]), h 1 (by simp [width, isCx])⟩

/-- Where the arrays of one call lie, and what is in the memory before it. -/
structure Layout where
  hi : ℤ
  ld : ℤ
  rs : ℤ
  cs : ℤ
  work : ℤ
  before : Memory

/-- The arguments of `fk_abs_sums` as `abs_sums` gives them without low words and weights (`front.py:44-46`). -/
def sumsCall (k : Kind) (lower : Bool) (nrow ncol : ℕ) (l : Layout) : SumsCall :=
  { cx := isCx k, hi := l.hi, lo := none, ld := l.ld, nrow := nrow, ncol := ncol, row_w := none, col_w := none,
    lower := lower, dshift := 0 }

/-- The memory holds the block `X` and the two vectors (`one`: they are the same vector); `partials` is new
(`front.py:42-43`). -/
structure Fits {k : Kind} (same lower : Bool) (nrow ncol : ℕ) (X : ℕ → ℕ → NumOf k) (oldR oldC : ℕ → Float64Val)
    (l : Layout) : Prop where
  words : ∀ i < nrow, ∀ j < ncol, ∀ c < width (isCx k),
    l.before (l.hi + (sumsCall k lower nrow ncol l).place i j c) = word (X i j) c
  rows : ∀ i < nrow, l.before (l.rs + i) = oldR i
  cols : ∀ j < ncol, l.before (l.cs + j) = oldC j
  one : same = true → l.cs = l.rs
  two : same = false → ∀ x, InRange l.rs nrow x → ¬ InRange l.cs ncol x
  apart : ∀ a, InRange l.work ((ncol + 255) / 256 * nrow + (nrow + 63) / 64 * ncol) a →
    a ∉ (sumsCall k lower nrow ncol l).Reads ∧ ¬ InRange l.rs nrow a ∧ ¬ InRange l.cs ncol a

/-- `abs_sums`: the start of `fk_abs_sums`, `ensure_ok`, and the two vectors afterwards. -/
noncomputable def wrapper (M : ArithModel) {k : Kind} (same lower : Bool) (nrow ncol : ℕ) (X : ℕ → ℕ → NumOf k)
    (oldR oldC : ℕ → Float64Val) : Prog ((ℕ → Float64Val) × (ℕ → Float64Val)) := do
  Prog.require (nrow < 2 ^ 30 ∧ ncol < 2 ^ 30)
  let l ← Prog.any fun l : Layout => Fits same lower nrow ncol X oldR oldC l
  let o ← fk_abs_sums M (sumsCall k lower nrow ncol l) l.rs l.cs l.work l.before
  Prog.require (ErrorStays o.2.2 o.2.1 ∧ o.2.1 = 0)
  pure (fun i : ℕ => o.1 (l.rs + (i : ℤ)), fun j : ℕ => o.1 (l.cs + (j : ℤ)))

/-- The call of the diagonal block (`factor.py:266`), in the numbering of the block `[a, b)`. -/
noncomputable def absSame (M : ArithModel) {k : Kind} (a b : ℕ) (X : ℕ → ℕ → NumOf k) (old : ℕ → Float64Val) :
    Prog (ℕ → Float64Val) := do
  let o ← wrapper M true true (b - a) (b - a) (fun i j => X (a + i) (a + j)) (fun i => old (a + i))
    (fun i => old (a + i))
  pure fun i => if i ∈ Finset.Ico a b then o.1 (i - a) else old i

/-- The call of a strip of a panel (`factor.py:293`). -/
noncomputable def absRect (M : ArithModel) {k : Kind} (i0 i1 a b : ℕ) (X : ℕ → ℕ → NumOf k)
    (oldR oldC : ℕ → Float64Val) : Prog ((ℕ → Float64Val) × (ℕ → Float64Val)) := do
  let o ← wrapper M false false (i1 - i0) (b - a) (fun i j => X (i0 + i) (a + j)) (fun i => oldR (i0 + i))
    (fun j => oldC (a + j))
  pure (fun i => if i ∈ Finset.Ico i0 i1 then o.1 (i - i0) else oldR i,
    fun j => if j ∈ Finset.Ico a b then o.2 (j - a) else oldC j)

lemma wrapper_run {M : ArithModel} {k : Kind} {same lower : Bool} {nrow ncol : ℕ} {X : ℕ → ℕ → NumOf k}
    {oldR oldC : ℕ → Float64Val} {r : (ℕ → Float64Val) × (ℕ → Float64Val)}
    (out : r ∈ wrapper M same lower nrow ncol X oldR oldC) :
    ∃ l : Layout, Fits same lower nrow ncol X oldR oldC l ∧ nrow < 2 ^ 30 ∧ ncol < 2 ^ 30 ∧
      ∃ (after : Memory) (code : ℤ) (refused : Fin 3 → Bool),
        (after, code, refused) ∈ fk_abs_sums M (sumsCall k lower nrow ncol l) l.rs l.cs l.work l.before ∧
        ErrorStays refused code ∧ code = 0 ∧
        r = (fun i : ℕ => after (l.rs + (i : ℤ)), fun j : ℕ => after (l.cs + (j : ℤ))) := by
  unfold wrapper at out
  obtain ⟨_, ⟨n1, n2⟩, l, hl, ⟨after, code, refused⟩, ho, _, ⟨st, c0⟩, e⟩ := out
  exact ⟨l, hl, n1, n2, after, code, refused, ho, st, c0, e⟩

lemma fits_b {k : Kind} {same lower : Bool} {nrow ncol : ℕ} {X : ℕ → ℕ → NumOf k} {oldR oldC : ℕ → Float64Val}
    {l : Layout} (h : Fits same lower nrow ncol X oldR oldC l) {i j : ℕ} (hi : i < nrow) (hj : j < ncol) :
    (sumsCall k lower nrow ncol l).b l.before i j = NumOf.size (X i j) := by
  unfold SumsCall.b
  rw [size_word]
  refine Finset.sum_congr rfl fun c hc => ?_
  change |(l.before (l.hi + (sumsCall k lower nrow ncol l).place i j c)).val| + 0 = _
  rw [h.words i hi j hj c (Finset.mem_range.1 hc), add_zero]

lemma fits_fin {k : Kind} {same lower : Bool} {nrow ncol : ℕ} {X : ℕ → ℕ → NumOf k} {oldR oldC : ℕ → Float64Val}
    {l : Layout} (h : Fits same lower nrow ncol X oldR oldC l) {i j : ℕ} (hi : i < nrow) (hj : j < ncol)
    (w : (sumsCall k lower nrow ncol l).WordsFin l.before i j) : NumOf.IsFin (X i j) := by
  refine fin_word _ fun c hc => ?_
  have f := (w c hc).1
  change (l.before (l.hi + (sumsCall k lower nrow ncol l).place i j c)).IsFin at f
  rwa [h.words i hi j hj c hc] at f

/-- The theorem of the kernel for one run of the wrapper with code 0, without weights. -/
lemma wrapper_contract (M : ArithModel) {k : Kind} {same lower : Bool} {nrow ncol : ℕ} {X : ℕ → ℕ → NumOf k}
    {oldR oldC : ℕ → Float64Val} {l : Layout} (hl : Fits same lower nrow ncol X oldR oldC l)
    (n1 : nrow < 2 ^ 30) (n2 : ncol < 2 ^ 30) (nnR : ∀ i < nrow, NonNegOrInf (oldR i))
    (nnC : ∀ j < ncol, NonNegOrInf (oldC j)) {after : Memory} {code : ℤ} {refused : Fin 3 → Bool}
    (hk : (after, code, refused) ∈ fk_abs_sums M (sumsCall k lower nrow ncol l) l.rs l.cs l.work l.before)
    (st : ErrorStays refused code) (c0 : code = 0) :
    (∀ i < nrow, NonNegOrInf (after (l.rs + (i : ℤ))) ∧ ((after (l.rs + (i : ℤ))).IsFin → (oldR i).IsFin ∧
      (∀ j < ncol, (sumsCall k lower nrow ncol l).Counts i j →
        (sumsCall k lower nrow ncol l).WordsFin l.before i j) ∧
      (oldR i).val + ∑ j ∈ (Finset.range ncol).filter (fun j => (sumsCall k lower nrow ncol l).Counts i j),
        (sumsCall k lower nrow ncol l).b l.before i j ≤ (after (l.rs + (i : ℤ))).val)) ∧
    (∀ j < ncol, NonNegOrInf (after (l.cs + (j : ℤ))) ∧ ((after (l.cs + (j : ℤ))).IsFin → (oldC j).IsFin ∧
      (∀ i < nrow, (sumsCall k lower nrow ncol l).Counts i j → ¬ (sumsCall k lower nrow ncol l).Diag i j →
        (sumsCall k lower nrow ncol l).WordsFin l.before i j) ∧
      (oldC j).val + ∑ i ∈ (Finset.range nrow).filter (fun i => (sumsCall k lower nrow ncol l).Counts i j ∧
          ¬ (sumsCall k lower nrow ncol l).Diag i j),
        (sumsCall k lower nrow ncol l).b l.before i j ≤ (after (l.cs + (j : ℤ))).val)) ∧
    (lower = true → nrow = ncol → l.rs = l.cs → ∀ i < nrow, (after (l.rs + (i : ℤ))).IsFin →
      (∀ j < ncol, i < j → (sumsCall k lower nrow ncol l).WordsFin l.before j i) ∧
      (oldR i).val + ∑ j ∈ (Finset.range ncol).filter (fun j => j ≤ i), (sumsCall k lower nrow ncol l).b l.before i j
        + ∑ j ∈ (Finset.range ncol).filter (fun j => i < j), (sumsCall k lower nrow ncol l).b l.before j i ≤
          (after (l.rs + (i : ℤ))).val) := by
  have con := fk_abs_sums.contract M (sumsCall k lower nrow ncol l) l.rs l.cs l.work l.before after code refused n1 n2
    (by change (0 : ℤ) + (nrow : ℤ) + 64 ≤ 2 ^ 31; omega) (fun _ _ => nonNegOrInf_one) (fun _ _ => nonNegOrInf_one)
    (fun i hi => by
      rw [hl.rows i hi]; exact nnR i hi)
    (fun j hj => by
      rw [hl.cols j hj]; exact nnC j hj) hl.apart hk
  have rw1 : ∀ i, (weight l.before (sumsCall k lower nrow ncol l).row_w i).val = 1 := fun _ => val_float64One
  have cw1 : ∀ i, (weight l.before (sumsCall k lower nrow ncol l).col_w i).val = 1 := fun _ => val_float64One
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

/-- **`KernelSame`** (`AbsSumsUpper.lean`) for the wrapper. -/
theorem absSame_kernel (M : ArithModel) (k : Kind) : KernelSame M (absSame M (k := k)) := by
  intro a b X old _ _ new hnew
  unfold absSame at hnew
  obtain ⟨o, ho, e⟩ := hnew
  obtain rfl := Prog.mem_pure.1 e
  obtain ⟨l, hl, -, -, after, code, refused, hk, st, c0, rfl⟩ := wrapper_run ho
  have new_at : ∀ i < b - a, after (l.rs + i) = if a + i ∈ Finset.Ico a b then after (l.rs + (a + i - a : ℕ))
      else old (a + i) := fun i hi => by
    rw [if_pos (Finset.mem_Ico.2 (by omega)), Nat.add_sub_cancel_left]
  refine ⟨fun i hi => if_neg hi, sumsCall k true (b - a) (b - a) l, l.rs, l.cs, l.work, l.before, after, code, refused,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, (hl.one rfl).symm, hl.apart, fun i hi j hj _ => fits_b hl hi hj,
    fun i hi => ⟨hl.rows i hi, new_at i hi⟩, fun j hj => ⟨hl.cols j hj, ?_⟩, hk, st, c0⟩
  rw [hl.one rfl]
  exact new_at j hj

/-- **`KernelRect`** (`AbsSumsUpper.lean`) for the wrapper. -/
theorem absRect_kernel (M : ArithModel) (k : Kind) : KernelRect M (absRect M (k := k)) := by
  intro i0 i1 a b X oldR oldC _ _ _ _ out hout
  unfold absRect at hout
  obtain ⟨o, ho, e⟩ := hout
  obtain rfl := Prog.mem_pure.1 e
  obtain ⟨l, hl, -, -, after, code, refused, hk, st, c0, rfl⟩ := wrapper_run ho
  refine ⟨fun i hi => if_neg hi, fun j hj => if_neg hj, sumsCall k false (i1 - i0) (b - a) l, l.rs, l.cs, l.work,
    l.before, after, code, refused, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hl.two rfl, hl.apart,
    fun i hi j hj _ => fits_b hl hi hj, fun i hi => ⟨hl.rows i hi, ?_⟩, fun j hj => ⟨hl.cols j hj, ?_⟩, hk, st, c0⟩
  · change after (l.rs + i) = if i0 + i ∈ Finset.Ico i0 i1 then after (l.rs + (i0 + i - i0 : ℕ)) else oldR (i0 + i)
    rw [if_pos (Finset.mem_Ico.2 (by omega)), Nat.add_sub_cancel_left]
  · change after (l.cs + j) = if a + j ∈ Finset.Ico a b then after (l.cs + (a + j - a : ℕ)) else oldC (a + j)
    rw [if_pos (Finset.mem_Ico.2 (by omega)), Nat.add_sub_cancel_left]

/-- **`AbsSame`** (`FactorAux.lean`) for the wrapper. -/
theorem absSame_spec (M : ArithModel) (k : Kind) : AbsSame NumOf.size NumOf.IsFin (absSame M (k := k)) := by
  intro a b X old nn new hnew
  unfold absSame at hnew
  obtain ⟨o, ho, e⟩ := hnew
  obtain rfl := Prog.mem_pure.1 e
  obtain ⟨l, hl, n1, n2, after, code, refused, hk, st, c0, rfl⟩ := wrapper_run ho
  obtain ⟨R, -, L⟩ := wrapper_contract M hl n1 n2 (fun i _ => nn _) (fun i _ => nn _) hk st c0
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
        exact fits_fin hl hi' hj' (words j' hj' (fun _ => by change (j' : ℤ) ≤ (i' : ℤ) + 0; omega))
      · rw [max_eq_right (by omega : a + i' ≤ a + j'), min_eq_left (by omega : a + i' ≤ a + j')]
        exact fits_fin hl hj' hi' (upper j' hj' (by omega))
    · have sum : ∑ j ∈ Finset.Ico a b, NumOf.size (X (max (a + i') j) (min (a + i') j)) =
          (∑ j ∈ (Finset.range (b - a)).filter (fun j => j ≤ i'),
              (sumsCall k true (b - a) (b - a) l).b l.before i' j) +
            ∑ j ∈ (Finset.range (b - a)).filter (fun j => i' < j),
              (sumsCall k true (b - a) (b - a) l).b l.before j i' := by
        rw [Finset.sum_Ico_eq_sum_range,
          ← Finset.sum_filter_add_sum_filter_not (Finset.range (b - a)) (fun j => j ≤ i')]
        congr 1
        · refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_filter, Finset.mem_range] at hj
          rw [fits_b hl hi' hj.1, max_eq_left (by omega : a + j ≤ a + i'), min_eq_right (by omega : a + j ≤ a + i')]
        · rw [Finset.filter_congr (fun j _ => not_le : ∀ j ∈ Finset.range (b - a), ¬ j ≤ i' ↔ i' < j)]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_filter, Finset.mem_range] at hj
          rw [fits_b hl hj.1 hi', max_eq_right (by omega : a + i' ≤ a + j), min_eq_left (by omega : a + i' ≤ a + j)]
      rw [sum, ← add_assoc]
      exact all

/-- **`AbsRect`** (`FactorAux.lean`) for the wrapper. -/
theorem absRect_spec (M : ArithModel) (k : Kind) : AbsRect NumOf.size NumOf.IsFin (absRect M (k := k)) := by
  intro i0 i1 a b X oldR oldC nnR nnC out hout
  unfold absRect at hout
  obtain ⟨o, ho, e⟩ := hout
  obtain rfl := Prog.mem_pure.1 e
  obtain ⟨l, hl, n1, n2, after, code, refused, hk, st, c0, rfl⟩ := wrapper_run ho
  obtain ⟨R, C, -⟩ := wrapper_contract M hl n1 n2 (fun i _ => nnR _) (fun j _ => nnC _) hk st c0
  have counts : ∀ i j, (sumsCall k false (i1 - i0) (b - a) l).Counts i j := fun _ _ h => Bool.noConfusion h
  have diag : ∀ i j, ¬ (sumsCall k false (i1 - i0) (b - a) l).Diag i j := fun _ _ h => Bool.noConfusion h.1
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
      exact fits_fin hl hi' hj' (words j' hj' (counts _ _))
    · have sum : ∑ j ∈ Finset.Ico a b, NumOf.size (X (i0 + i') j) =
          ∑ j ∈ (Finset.range (b - a)).filter (fun j => (sumsCall k false (i1 - i0) (b - a) l).Counts i' j),
            (sumsCall k false (i1 - i0) (b - a) l).b l.before i' j := by
        rw [Finset.sum_Ico_eq_sum_range, Finset.filter_true_of_mem (fun j _ => counts i' j)]
        exact Finset.sum_congr rfl fun j hj => (fits_b hl hi' (Finset.mem_range.1 hj)).symm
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
      exact fits_fin hl hi' hj' (words i' hi' (counts _ _) (diag _ _))
    · have sum : ∑ i ∈ Finset.Ico i0 i1, NumOf.size (X i (a + j')) =
          ∑ i ∈ (Finset.range (i1 - i0)).filter (fun i => (sumsCall k false (i1 - i0) (b - a) l).Counts i j' ∧
              ¬ (sumsCall k false (i1 - i0) (b - a) l).Diag i j'),
            (sumsCall k false (i1 - i0) (b - a) l).b l.before i j' := by
        rw [Finset.sum_Ico_eq_sum_range, Finset.filter_true_of_mem (fun i _ => ⟨counts i j', diag i j'⟩)]
        exact Finset.sum_congr rfl fun i hi => (fits_b hl (Finset.mem_range.1 hi) hj').symm
      rw [sum]
      exact low

/-- A layout of the arrays one after the other. -/
lemma fits_exists {k : Kind} (same lower : Bool) (nrow ncol : ℕ) (X : ℕ → ℕ → NumOf k) (oldR oldC : ℕ → Float64Val)
    (ncol0 : 0 < ncol) (one : same = true → nrow = ncol ∧ oldC = oldR) :
    ∃ l, Fits same lower nrow ncol X oldR oldC l := by
  set w := width (isCx k) with hw
  have w0 : 0 < w := by rw [hw]; unfold width; split <;> decide
  set N := nrow * ncol * w with hN
  set csN : ℕ := if same = true then N else N + nrow with hcs
  set before : Memory := fun a =>
    if a < (N : ℤ) then word (X (a.toNat / w / ncol) (a.toNat / w % ncol)) (a.toNat % w)
    else if a < ((N + nrow : ℕ) : ℤ) then oldR (a - (N : ℤ)).toNat
    else if a < ((N + nrow + ncol : ℕ) : ℤ) then oldC (a - ((N + nrow : ℕ) : ℤ)).toNat
    else float64Zero with hbefore
  refine ⟨⟨0, (ncol : ℤ), (N : ℤ), (csN : ℤ), ((N + nrow + ncol : ℕ) : ℤ), before⟩, ?_⟩
  have inside : ∀ i < nrow, ∀ j < ncol, ∀ c < w, (i * ncol + j) * w + c < N := by
    intro i hi j hj c hc
    have h1 : i * ncol + j + 1 ≤ nrow * ncol := by
      have := Nat.mul_le_mul_right ncol (Nat.succ_le_of_lt hi)
      rw [Nat.succ_mul] at this
      omega
    have h2 := Nat.mul_le_mul_right w h1
    rw [Nat.add_mul, one_mul] at h2
    omega
  have place : ∀ i j c : ℕ, (sumsCall k lower nrow ncol
      ⟨0, (ncol : ℤ), (N : ℤ), (csN : ℤ), ((N + nrow + ncol : ℕ) : ℤ), before⟩).place i j c =
      (((i * ncol + j) * w + c : ℕ) : ℤ) := by
    intro i j c
    unfold SumsCall.place
    push_cast
    rfl
  have csle : csN ≤ N + nrow := by rw [hcs]; split <;> omega
  refine ⟨fun i hi j hj c hc => ?_, fun i hi => ?_, fun j hj => ?_, fun h => ?_, fun h x hx hy => ?_, fun a ha => ?_⟩
  · dsimp only
    rw [zero_add, place]
    have lt := inside i hi j hj c hc
    have d1 : ((i * ncol + j) * w + c) / w = i * ncol + j := by
      rw [add_comm, Nat.add_mul_div_right _ _ w0, Nat.div_eq_of_lt hc, zero_add]
    have d2 : ((i * ncol + j) * w + c) % w = c := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
    have d3 : (i * ncol + j) / ncol = i := by
      rw [Nat.mul_comm, Nat.mul_add_div ncol0, Nat.div_eq_of_lt hj, add_zero]
    have d4 : (i * ncol + j) % ncol = j := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    simp only [hbefore, if_pos (Int.ofNat_lt.2 lt), Int.toNat_natCast, d1, d2, d3, d4]
  · have a1 : ¬ (N : ℤ) + i < (N : ℤ) := by omega
    have a2 : (N : ℤ) + i < ((N + nrow : ℕ) : ℤ) := by omega
    have a3 : ((N : ℤ) + i - N).toNat = i := by omega
    simp only [hbefore, if_neg a1, if_pos a2, a3]
  · dsimp only
    by_cases hs : same = true
    · obtain ⟨sq, oc⟩ := one hs
      have e : csN = N := by rw [hcs, if_pos hs]
      have a1 : ¬ (N : ℤ) + j < (N : ℤ) := by omega
      have a2 : (N : ℤ) + j < ((N + nrow : ℕ) : ℤ) := by omega
      have a3 : ((N : ℤ) + j - N).toNat = j := by omega
      rw [e, oc]
      simp only [hbefore, if_neg a1, if_pos a2, a3]
    · have e : csN = N + nrow := by rw [hcs, if_neg hs]
      have a1 : ¬ ((N + nrow : ℕ) : ℤ) + j < (N : ℤ) := by omega
      have a2 : ¬ ((N + nrow : ℕ) : ℤ) + j < ((N + nrow : ℕ) : ℤ) := by omega
      have a3 : ((N + nrow : ℕ) : ℤ) + j < ((N + nrow + ncol : ℕ) : ℤ) := by omega
      have a4 : (((N + nrow : ℕ) : ℤ) + j - ((N + nrow : ℕ) : ℤ)).toNat = j := by omega
      rw [e]
      simp only [hbefore, if_neg a1, if_neg a2, if_pos a3, a4]
  · dsimp only
    rw [hcs, if_pos h]
  · have e : csN = N + nrow := by rw [hcs, if_neg (by rw [h]; simp)]
    unfold InRange at hx hy
    dsimp only at hx hy
    omega
  · unfold InRange at ha
    dsimp only at ha
    refine ⟨fun r => ?_, fun r => ?_, fun r => ?_⟩
    · rcases r with ⟨i, j, c, hi, hj, -, hc, h⟩ | ⟨p, i, h, -⟩ | ⟨p, j, h, -⟩
      · rcases h with h | ⟨lo, h, -⟩
        · change a = 0 + _ at h
          rw [zero_add, place] at h
          have := inside i hi j hj c hc
          omega
        · cases h
      · cases h
      · cases h
    · unfold InRange at r; dsimp only at r; omega
    · unfold InRange at r; dsimp only at r; omega

/-- **A result exists**: the wrapper returns for a block that the kernel accepts. -/
theorem wrapper_exists (M : ArithModel) {k : Kind} (same lower : Bool) (nrow ncol : ℕ) (X : ℕ → ℕ → NumOf k)
    (oldR oldC : ℕ → Float64Val) (n0 : 0 < nrow) (n1 : nrow ≤ 4194240) (m0 : 0 < ncol) (m1 : ncol < 2 ^ 30)
    (one : same = true → nrow = ncol ∧ oldC = oldR) : ∃ r, r ∈ wrapper M same lower nrow ncol X oldR oldC := by
  obtain ⟨l, hl⟩ := fits_exists same lower nrow ncol X oldR oldC m0 one
  set gx := (ncol + 255) / 256 with hgx
  set gy := (nrow + 63) / 64 with hgy
  obtain ⟨a1, h1⟩ := abs_sums_kernel.exists_result M (sumsCall k lower nrow ncol l) l.work
    (l.work + (gx * nrow : ℕ)) (gx, gy) l.before
  obtain ⟨a2, h2⟩ := sum_parts_ru_kernel.exists_result M l.work gx nrow l.rs ((nrow + 127) / 128) a1
  obtain ⟨a3, h3⟩ := sum_parts_ru_kernel.exists_result M (l.work + (gx * nrow : ℕ)) gy ncol l.cs ((ncol + 127) / 128) a2
  have hk : (a3, (0 : ℤ), fun _ => false) ∈
      fk_abs_sums M (sumsCall k lower nrow ncol l) l.rs l.cs l.work l.before := by
    rw [fk_abs_sums_def]
    refine ⟨fun _ => false, ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩, a1, ?_, a2, ?_, a3, ?_, 0,
      ⟨Or.inl rfl, fun h => by simp at h⟩, rfl⟩
    · exfalso
      change BadGrid gx gy at h
      unfold BadGrid at h
      omega
    · exfalso
      change (nrow + 127) / 128 = 0 at h
      omega
    · exfalso
      change (ncol + 127) / 128 = 0 at h
      omega
    · simpa [sumsCall, ← hgx, ← hgy] using h1
    · simpa [sumsCall, ← hgx] using h2
    · simpa [sumsCall, ← hgx, ← hgy] using h3
  refine ⟨(fun i => a3 (l.rs + i), fun j => a3 (l.cs + j)), (), ⟨by omega, m1⟩, l, hl, (a3, 0, fun _ => false), hk, (),
    ⟨fun h => ?_, rfl⟩, rfl⟩
  obtain ⟨_, h⟩ := h
  simp at h

end Common.SweepLink
