import Audit.arith.kernels.front_kernels
import Audit.arith.residue_product
import NSOrbit.Statements.Rnd2aA

/-!
# `fk_abs_sums` and the array model of the old proofs

`arith/front.lean` states `eliminate_front.contract` over the arrays of the old proofs (`NSOrbit.Rnd2aDefs`,
`NSOrbit.Rnd2bDefs`). Here the kernel `fk_abs_sums` of `front_kernels.lean` is tied to that model.

* `abs_sums_value`, `abs_sums_value_same`: after the call with code 0 the sums are exactly `absSumsRow`,
  `absSumsCol`, `absSumsSame` of the words in memory. So every fact about the model holds for the kernel.
* `abs_sums_rows`, `abs_sums_hermitian`: the inequalities of `RND-111`, and that a finite sum has finite words, from
  the conclusion of `fk_abs_sums.contract` alone.
-/

open NSOrbit NSOrbit.KitFloat Common
open arith.kernels.exact_arith arith.kernels.front_kernels
open arith.kernels.balls (Memory)
open Assume.cuda (by_warp)

namespace Common.FrontModel

/-! ## The arrays of the model, read from memory -/

def hiW (C : SumsCall) (m : Memory) : Rnd2aDefs.Words := fun i j c => m (C.hi + C.place i j c)

def loW (C : SumsCall) (m : Memory) : Option Rnd2aDefs.Words := C.lo.map fun lo i j c => m (lo + C.place i j c)

def wW (m : Memory) (w : Option ℤ) : Option (ℕ → Float64Val) := w.map fun p i => m (p + i)

def lowerW (C : SumsCall) : Option ℤ := if C.lower then some C.dshift else none

lemma weightOr1_wW (m : Memory) (w : Option ℤ) (i : ℕ) : Rnd2aDefs.weightOr1 (wW m w) i = weight m w i := by
  cases w <;> rfl

lemma entrySum_eq (C : SumsCall) (m : Memory) (i j : ℕ) :
    Rnd2aA.entryWordSum C.cx (hiW C m) (loW C m) i j = C.b m i j := by
  unfold Rnd2aA.entryWordSum hiW loW SumsCall.b width
  cases C.cx <;> cases C.lo <;> simp [Finset.sum_range_succ] <;> ring

/-! ## `abs_sums`: the facts of `RND-111` from the contract -/

/-- A full matrix (`lower = false`): both sums are at least the old number plus the whole weighted sum of the moduli
of the words, and a finite sum has finite words. -/
theorem abs_sums_rows (M : ArithModel) (C : SumsCall) (row_sums col_sums work : ℤ) (before after : Memory)
    (code : ℤ) (refused : Fin 3 → Bool) (rows : C.nrow < 2 ^ 30) (cols : C.ncol < 2 ^ 30)
    (shift : C.dshift + C.nrow + 64 ≤ 2 ^ 31)
    (row_w_nonneg : ∀ i < C.nrow, NonNegOrInf (weight before C.row_w i))
    (col_w_nonneg : ∀ j < C.ncol, NonNegOrInf (weight before C.col_w j))
    (R_nonneg : ∀ i < C.nrow, NonNegOrInf (before (row_sums + i)))
    (C_nonneg : ∀ j < C.ncol, NonNegOrInf (before (col_sums + j)))
    (work_apart : ∀ a, InRange work ((C.ncol + 255) / 256 * C.nrow + (C.nrow + 63) / 64 * C.ncol) a →
      a ∉ C.Reads ∧ ¬ InRange row_sums C.nrow a ∧ ¬ InRange col_sums C.ncol a)
    (out : (after, code, refused) ∈ fk_abs_sums M C row_sums col_sums work before)
    (stays : ErrorStays refused code) (zero : code = 0) (plain : C.lower = false) :
    (∀ i < C.nrow, NonNegOrInf (after (row_sums + i)) ∧ ((after (row_sums + i)).IsFin →
      (before (row_sums + i)).IsFin ∧ (∀ j < C.ncol, C.WordsFin before i j) ∧
      (before (row_sums + i)).val +
        ∑ j ∈ Finset.range C.ncol, Rnd2aA.entryWordSum C.cx (hiW C before) (loW C before) i j
          * (Rnd2aDefs.weightOr1 (wW before C.col_w) j).val ≤ (after (row_sums + i)).val)) ∧
    (∀ j < C.ncol, NonNegOrInf (after (col_sums + j)) ∧ ((after (col_sums + j)).IsFin →
      (before (col_sums + j)).IsFin ∧ (∀ i < C.nrow, C.WordsFin before i j) ∧
      (before (col_sums + j)).val +
        ∑ i ∈ Finset.range C.nrow, Rnd2aA.entryWordSum C.cx (hiW C before) (loW C before) i j
          * (Rnd2aDefs.weightOr1 (wW before C.row_w) i).val ≤ (after (col_sums + j)).val)) := by
  obtain ⟨-, -, -, h⟩ := fk_abs_sums.contract M C row_sums col_sums work before after code refused rows cols shift
    row_w_nonneg col_w_nonneg R_nonneg C_nonneg work_apart out
  obtain ⟨hr, hc, -⟩ := h stays zero
  have counts : ∀ i j, C.Counts i j := fun i j h => by rw [plain] at h; exact absurd h (by simp)
  have diag : ∀ i j, ¬ C.Diag i j := fun i j h => by
    have := h.1; rw [plain] at this; exact absurd this (by simp)
  refine ⟨fun i hi => ?_, fun j hj => ?_⟩
  · obtain ⟨nn, f⟩ := hr i hi
    refine ⟨nn, fun fin => ?_⟩
    obtain ⟨old, words, le⟩ := f fin
    refine ⟨old, fun j hj => (words j hj (counts i j)).1, ?_⟩
    rw [Finset.filter_true_of_mem fun j _ => counts i j] at le
    simpa only [entrySum_eq, weightOr1_wW] using le
  · obtain ⟨nn, f⟩ := hc j hj
    refine ⟨nn, fun fin => ?_⟩
    obtain ⟨old, words, le⟩ := f fin
    refine ⟨old, fun i hi => (words i hi (counts i j) (diag i j)).1, ?_⟩
    rw [Finset.filter_true_of_mem (s := Finset.range C.nrow) fun i _ => ⟨counts i j, diag i j⟩] at le
    simpa only [entrySum_eq, weightOr1_wW] using le

/-- The Hermitian case (`lower`, `d = 0`, square, one vector, one list of weights): the whole row of the matrix. -/
theorem abs_sums_hermitian (M : ArithModel) (C : SumsCall) (row_sums col_sums work : ℤ) (before after : Memory)
    (code : ℤ) (refused : Fin 3 → Bool) (rows : C.nrow < 2 ^ 30) (cols : C.ncol < 2 ^ 30)
    (shift : C.dshift + C.nrow + 64 ≤ 2 ^ 31)
    (row_w_nonneg : ∀ i < C.nrow, NonNegOrInf (weight before C.row_w i))
    (col_w_nonneg : ∀ j < C.ncol, NonNegOrInf (weight before C.col_w j))
    (R_nonneg : ∀ i < C.nrow, NonNegOrInf (before (row_sums + i)))
    (C_nonneg : ∀ j < C.ncol, NonNegOrInf (before (col_sums + j)))
    (work_apart : ∀ a, InRange work ((C.ncol + 255) / 256 * C.nrow + (C.nrow + 63) / 64 * C.ncol) a →
      a ∉ C.Reads ∧ ¬ InRange row_sums C.nrow a ∧ ¬ InRange col_sums C.ncol a)
    (out : (after, code, refused) ∈ fk_abs_sums M C row_sums col_sums work before)
    (stays : ErrorStays refused code) (zero : code = 0) (low : C.lower = true) (d0 : C.dshift = 0)
    (square : C.nrow = C.ncol) (one : row_sums = col_sums) (same : C.row_w = C.col_w) (i : ℕ) (hi : i < C.nrow)
    (fin : (after (row_sums + i)).IsFin) :
    (before (row_sums + i)).val +
      ∑ j ∈ (Finset.range C.ncol).filter (fun j => j ≤ i),
        Rnd2aA.entryWordSum C.cx (hiW C before) (loW C before) i j
          * (Rnd2aDefs.weightOr1 (wW before C.col_w) j).val +
      ∑ j ∈ (Finset.range C.ncol).filter (fun j => i < j),
        Rnd2aA.entryWordSum C.cx (hiW C before) (loW C before) j i
          * (Rnd2aDefs.weightOr1 (wW before C.col_w) j).val ≤ (after (row_sums + i)).val := by
  obtain ⟨-, -, -, h⟩ := fk_abs_sums.contract M C row_sums col_sums work before after code refused rows cols shift
    row_w_nonneg col_w_nonneg R_nonneg C_nonneg work_apart out
  obtain ⟨-, -, hh⟩ := h stays zero
  have := (hh low d0 square one same i hi fin).2
  simpa only [entrySum_eq, weightOr1_wW] using this

/-! ## `abs_sums`: the numbers of the kernel are those of the model -/

private lemma warp_step (M : ArithModel) (x : Fin 32 → Float64Val) (y : ℕ → Float64Val) (d : Fin 32)
    (h : ∀ k : Fin 32, x k = y k.val) (k : Fin 32) :
    M.add_ru (x k) (Assume.cuda.shfl_xor x d k) = Rnd2aDefs.warpStep M d.val y k.val := by
  have e : (k ^^^ d : Fin 32).val = k.val ^^^ d.val := by
    show Nat.xor k.val d.val % 32 = _
    exact Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 5) k.isLt d.isLt)
  unfold Assume.cuda.shfl_xor Rnd2aDefs.warpStep
  rw [h, h, e]

lemma warp_eq (M : ArithModel) (x : Fin 32 → Float64Val) (y : ℕ → Float64Val) (h : ∀ k : Fin 32, x k = y k.val)
    (k : Fin 32) : warp_sum_ru M x k = Rnd2aDefs.warpSumRU M y k.val := by
  rw [warp_sum_ru_def]
  simp only [List.foldl]
  unfold Rnd2aDefs.warpSumRU
  exact warp_step M _ _ 1 (fun k => warp_step M _ _ 2 (fun k => warp_step M _ _ 4 (fun k =>
    warp_step M _ _ 8 (fun k => warp_step M _ _ 16 h k) k) k) k) k

lemma entry_eq (M : ArithModel) (C : SumsCall) (m : Memory) (i j : ℕ) :
    abs_a M C m i j = Rnd2aDefs.absEntry M C.cx (hiW C m) (loW C m) (lowerW C) C.ncol i j := by
  have st : Rnd2aDefs.absStored (lowerW C) C.ncol i j ↔ j < C.ncol ∧ C.Counts i j := by
    unfold Rnd2aDefs.absStored lowerW SumsCall.Counts
    cases C.lower <;> simp
  unfold abs_a Rnd2aDefs.absEntry
  by_cases h : j < C.ncol ∧ C.Counts i j
  · rw [if_pos h, if_pos (st.2 h)]
    unfold abs_words loW hiW
    cases C.lo <;> rfl
  · rw [if_neg h, if_neg (fun g => h (st.1 g))]

lemma skip_iff (C : SumsCall) (bx by_ : ℕ) : abs_skip C bx by_ ↔ Rnd2aDefs.absSkip (lowerW C) bx by_ := by
  unfold abs_skip Rnd2aDefs.absSkip lowerW Rnd2aDefs.u32
  cases C.lower
  · simp
  · simp only [true_and, if_true]
    norm_num
    omega

lemma row_eq (M : ArithModel) (C : SumsCall) (m : Memory) (bx i : ℕ) :
    abs_row M C m bx (i / 64) i
      = Rnd2aDefs.absPartRow M C.cx (hiW C m) (loW C m) C.ncol (wW m C.col_w) (lowerW C) bx i := by
  unfold abs_row Rnd2aDefs.absPartRow
  by_cases h : abs_skip C bx (i / 64)
  · rw [if_pos h, if_pos ((skip_iff C _ _).1 h)]
  · rw [if_neg h, if_neg (mt (skip_iff C _ _).2 h),
      show List.range 8 = (List.finRange 8).map Fin.val by decide, List.foldl_map]
    congr 1
    funext s w
    congr 1
    unfold abs_warps by_warp
    have z : (32 * w.val) % 32 = 0 := by omega
    have q : 32 * w.val / 32 * 32 = 32 * w.val := by omega
    rw [warp_eq M _ (fun lane => M.mul_ru
      (Rnd2aDefs.absEntry M C.cx (hiW C m) (loW C m) (lowerW C) C.ncol i (bx * 256 + 32 * w.val + lane))
      (if bx * 256 + 32 * w.val + lane < C.ncol then
        Rnd2aDefs.weightOr1 (wW m C.col_w) (bx * 256 + 32 * w.val + lane) else float64Zero)) (fun k => ?_)]
    · exact congrArg _ z
    · simp only [Fin.val_mk, q, add_assoc]
      rw [entry_eq]
      unfold abs_wj
      rw [weightOr1_wW]

lemma col_eq (M : ArithModel) (C : SumsCall) (m : Memory) (by_ j : ℕ) (hj : j < C.ncol) :
    abs_col M C m (j / 256) by_ j
      = Rnd2aDefs.absPartCol M C.cx (hiW C m) (loW C m) C.nrow C.ncol (wW m C.row_w) (lowerW C) by_ j := by
  unfold abs_col Rnd2aDefs.absPartCol
  by_cases h : abs_skip C (j / 256) by_
  · rw [if_pos h, if_pos ((skip_iff C _ _).1 h)]
  · rw [if_neg h, if_neg (mt (skip_iff C _ _).2 h)]
    unfold tile_rows
    rw [List.range'_eq_map_range, List.foldl_map]
    congr 1
    funext col t
    dsimp only
    rw [entry_eq, weightOr1_wW]
    cases hl : C.lower <;> simp [lowerW, hl, SumsCall.Diag]

private lemma place_unique {n a b i k : ℕ} (hi : i < n) (hk : k < n) (e : a * n + i = b * n + k) : a = b ∧ i = k := by
  have pos : 0 < n := by omega
  have q : ∀ x y : ℕ, y < n → (x * n + y) / n = x := fun x y hy => by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ pos, Nat.div_eq_of_lt hy, Nat.zero_add]
  have ab : a = b := by rw [← q a i hi, ← q b k hk, e]
  exact ⟨ab, by rw [ab] at e; omega⟩

/-- The first start: place `A nrow + i` of the row part and place `B ncol + j` of the column part hold the numbers of
the model. -/
private lemma blocks_value (M : ArithModel) (C : SumsCall) (part_r part_c : ℤ) (gx gy : ℕ) (before after : Memory)
    (hx : gx = (C.ncol + 255) / 256) (hy : gy = (C.nrow + 63) / 64) (rows : C.nrow < 2 ^ 30)
    (cols : C.ncol < 2 ^ 30) (shift : C.dshift + C.nrow + 64 ≤ 2 ^ 31)
    (row_w_nonneg : ∀ i < C.nrow, NonNegOrInf (weight before C.row_w i))
    (col_w_nonneg : ∀ j < C.ncol, NonNegOrInf (weight before C.col_w j))
    (apart : ∀ a, InRange part_r (gx * C.nrow) a → ¬ InRange part_c (gy * C.ncol) a)
    (apart_in : ∀ a ∈ C.Reads, ¬ InRange part_r (gx * C.nrow) a ∧ ¬ InRange part_c (gy * C.ncol) a)
    (out : after ∈ abs_sums_kernel M C part_r part_c (gx, gy) before) :
    (∀ A < gx, ∀ i < C.nrow, after (part_r + (A * C.nrow + i : ℕ)) = abs_row M C before A (i / 64) i) ∧
    (∀ B < gy, ∀ j < C.ncol, after (part_c + (B * C.ncol + j : ℕ)) = abs_col M C before (j / 256) B j) ∧
    (∀ a, ¬ InRange part_r (gx * C.nrow) a → ¬ InRange part_c (gy * C.ncol) a → after a = before a) := by
  have con := abs_sums_kernel.contract M C part_r part_c (gx, gy) before after rows cols shift (by rw [hx, hy])
    row_w_nonneg col_w_nonneg apart apart_in out
  obtain ⟨-, -, same, reads⟩ := con
  rw [abs_sums_kernel_def] at out
  have writes : ∀ (m : Memory) (bx by_ : ℕ) (w : ℤ × Float64Val), w ∈ abs_sums_block M C part_r part_c bx by_ m →
      (∃ i, i / 64 = by_ ∧ i < C.nrow ∧ w.1 = part_r + (bx * C.nrow + i : ℕ) ∧ w.2 = abs_row M C m bx by_ i) ∨
      (∃ j, j / 256 = bx ∧ j < C.ncol ∧ w.1 = part_c + (by_ * C.ncol + j : ℕ) ∧ w.2 = abs_col M C m bx by_ j) := by
    intro m bx by_ w hw
    unfold abs_sums_block at hw
    rcases List.mem_append.1 hw with h | h
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
      unfold tile_rows at hi
      rw [List.mem_range'_1] at hi
      exact Or.inl ⟨i, by omega, by omega, rfl, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
      rw [List.mem_range'_1] at hj
      exact Or.inr ⟨j, by omega, by omega, rfl, rfl⟩
  have inr : ∀ bx < gx, ∀ i < C.nrow, InRange part_r (gx * C.nrow) (part_r + (bx * C.nrow + i : ℕ)) := by
    intro bx hbx i hi
    have : bx * C.nrow + i < gx * C.nrow := by
      calc bx * C.nrow + i < (bx + 1) * C.nrow := by rw [add_one_mul]; omega
        _ ≤ gx * C.nrow := Nat.mul_le_mul_right _ hbx
    unfold InRange; omega
  have inc : ∀ by_ < gy, ∀ j < C.ncol, InRange part_c (gy * C.ncol) (part_c + (by_ * C.ncol + j : ℕ)) := by
    intro by_ hby j hj
    have : by_ * C.ncol + j < gy * C.ncol := by
      calc by_ * C.ncol + j < (by_ + 1) * C.ncol := by rw [add_one_mul]; omega
        _ ≤ gy * C.ncol := Nat.mul_le_mul_right _ hby
    unfold InRange; omega
  have det := KernelRun.run_det out (fun _ => C.Reads)
    (fun t m h => reads m h t.1.val t.2.val)
    (fun t s _ m w hw hr => by
      rcases writes _ _ _ _ hw with ⟨i, -, hi, e, -⟩ | ⟨j, -, hj, e, -⟩
      · exact (apart_in _ hr).1 (by rw [e]; exact inr _ s.1.isLt i hi)
      · exact (apart_in _ hr).2 (by rw [e]; exact inc _ s.2.isLt j hj))
    (fun t s a v v' h h' => by
      rcases writes _ _ _ _ h with ⟨i, ei, hi, e, ev⟩ | ⟨j, ej, hj, e, ev⟩ <;>
        rcases writes _ _ _ _ h' with ⟨i', ei', hi', e', ev'⟩ | ⟨j', ej', hj', e', ev'⟩ <;>
        dsimp only at e e' ev ev'
      · obtain ⟨q1, q2⟩ := place_unique (n := C.nrow) (a := t.1.val) (b := s.1.val) hi hi' (by omega)
        rw [ev, ev', q1, q2, ← ei, ← ei', q2]
      · have c := inr _ t.1.isLt i hi
        rw [← e, e'] at c
        exact absurd (inc _ s.2.isLt j' hj') (apart _ c)
      · have c := inr _ s.1.isLt i' hi'
        rw [← e', e] at c
        exact absurd (inc _ t.2.isLt j hj) (apart _ c)
      · obtain ⟨q1, q2⟩ := place_unique (n := C.ncol) (a := t.2.val) (b := s.2.val) hj hj' (by omega)
        rw [ev, ev', q1, q2, ← ej, ← ej', q2])
  refine ⟨fun A hA i hi => ?_, fun B hB j hj => ?_, same⟩
  · have hy' : i / 64 < gy := by omega
    refine det.1 (⟨A, hA⟩, ⟨i / 64, hy'⟩) (part_r + (A * C.nrow + i : ℕ), abs_row M C before A (i / 64) i) ?_
    unfold abs_sums_block
    refine List.mem_append_left _ (List.mem_map.2 ⟨i, ?_, rfl⟩)
    unfold tile_rows
    rw [List.mem_range'_1]
    dsimp only; omega
  · have hx' : j / 256 < gx := by omega
    refine det.1 (⟨j / 256, hx'⟩, ⟨B, hB⟩) (part_c + (B * C.ncol + j : ℕ), abs_col M C before (j / 256) B j) ?_
    unfold abs_sums_block
    refine List.mem_append_right _ (List.mem_map.2 ⟨j, ?_, rfl⟩)
    rw [List.mem_range'_1]
    dsimp only; omega

/-- `sum_parts_ru_kernel`: the new number is the fold of the model. -/
private lemma parts_value (M : ArithModel) (part : ℤ) (n_part length : ℕ) (sums : ℤ) (blocks : ℕ)
    (before after : Memory) (enough : length ≤ 128 * blocks)
    (apart : ∀ a, InRange part (n_part * length) a → ¬ InRange sums length a)
    (out : after ∈ sum_parts_ru_kernel M part n_part length sums blocks before) (q : ℕ) (hq : q < length) :
    after (sums + q) = (List.range n_part).foldl (fun s a => M.add_ru s (before (part + (a * length + q : ℕ))))
      (before (sums + q)) := by
  rw [sum_parts_ru_kernel_def] at out
  have inp : ∀ q a, q < length → a < n_part → InRange part (n_part * length) (part + (a * length + q : ℕ)) := by
    intro q a hq ha
    have : a * length + q < n_part * length := by
      calc a * length + q < (a + 1) * length := by rw [add_one_mul]; omega
        _ ≤ n_part * length := Nat.mul_le_mul_right _ ha
    unfold InRange; omega
  have writes : ∀ (m : Memory) (q : ℕ) (w : ℤ × Float64Val), w ∈ sum_parts_thread M part n_part length sums m q →
      q < length ∧ w.1 = sums + q ∧
      w.2 = (List.range n_part).foldl (fun s a => M.add_ru s (m (part + (a * length + q : ℕ)))) (m (sums + q)) := by
    intro m q w hw
    unfold sum_parts_thread at hw
    split_ifs at hw with h
    · rw [List.mem_singleton] at hw; subst hw; exact ⟨h, rfl, rfl⟩
    · exact absurd hw List.not_mem_nil
  have det := KernelRun.run_det out
    (fun t => {x | t.1.val * 128 + t.2.val < length ∧ (x = sums + (t.1.val * 128 + t.2.val : ℕ) ∨
      ∃ a < n_part, x = part + (a * length + (t.1.val * 128 + t.2.val) : ℕ))})
    (fun t m h => by
      unfold sum_parts_thread
      split_ifs with hl
      · have e1 := h _ ⟨hl, Or.inl rfl⟩
        have e2 : (List.range n_part).foldl
              (fun s a => M.add_ru s (m (part + (a * length + (t.1.val * 128 + t.2.val) : ℕ))))
              (m (sums + (t.1.val * 128 + t.2.val : ℕ)))
            = (List.range n_part).foldl
              (fun s a => M.add_ru s (before (part + (a * length + (t.1.val * 128 + t.2.val) : ℕ))))
              (before (sums + (t.1.val * 128 + t.2.val : ℕ))) := by
          rw [e1]
          refine List.foldl_ext _ _ _ fun s a ha => ?_
          rw [h _ ⟨hl, Or.inr ⟨a, List.mem_range.1 ha, rfl⟩⟩]
        rw [e2]
      · rfl)
    (fun t s hs m w hw hr => by
      obtain ⟨hl, e, -⟩ := writes _ _ _ hw
      obtain ⟨hl', h⟩ := hr
      have ne : s.1.val * 128 + s.2.val ≠ t.1.val * 128 + t.2.val := by
        intro e
        have := s.2.isLt
        have := t.2.isLt
        exact hs (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
      rcases h with h | ⟨a, ha, h⟩
      · rw [e] at h; omega
      · rw [e] at h
        have : InRange sums length (sums + (s.1.val * 128 + s.2.val : ℕ)) := by unfold InRange; omega
        exact apart _ (by rw [h]; exact inp _ a hl' ha) this)
    (fun t s a v v' h h' => by
      obtain ⟨-, e, ev⟩ := writes _ _ _ h
      obtain ⟨-, e', ev'⟩ := writes _ _ _ h'
      dsimp only at e e' ev ev'
      have : t.1.val * 128 + t.2.val = s.1.val * 128 + s.2.val := by omega
      rw [ev, ev', this])
  have ht : q / 128 < blocks := by omega
  have hm : q % 128 < 128 := Nat.mod_lt _ (by norm_num)
  have eq : q / 128 * 128 + q % 128 = q := by omega
  refine det.1 (⟨q / 128, ht⟩, ⟨q % 128, hm⟩) (sums + q, _) ?_
  unfold sum_parts_thread
  dsimp only
  rw [eq, if_pos hq]
  exact List.mem_singleton.2 rfl

/-- The three starts together. The column sums are added to what the row stage left in `col_sums`. -/
private lemma stages (M : ArithModel) (C : SumsCall) (row_sums col_sums work : ℤ) (before after : Memory)
    (code : ℤ) (refused : Fin 3 → Bool) (rows : C.nrow < 2 ^ 30) (cols : C.ncol < 2 ^ 30)
    (shift : C.dshift + C.nrow + 64 ≤ 2 ^ 31)
    (row_w_nonneg : ∀ i < C.nrow, NonNegOrInf (weight before C.row_w i))
    (col_w_nonneg : ∀ j < C.ncol, NonNegOrInf (weight before C.col_w j))
    (work_apart : ∀ a, InRange work ((C.ncol + 255) / 256 * C.nrow + (C.nrow + 63) / 64 * C.ncol) a →
      a ∉ C.Reads ∧ ¬ InRange row_sums C.nrow a ∧ ¬ InRange col_sums C.ncol a)
    (out : (after, code, refused) ∈ fk_abs_sums M C row_sums col_sums work before)
    (stays : ErrorStays refused code) (zero : code = 0) :
    ∃ mid : Memory,
      (∀ i < C.nrow, mid (row_sums + i) = Rnd2aDefs.absSumsRow M C.cx (hiW C before) (loW C before) C.ncol
        (wW before C.col_w) (lowerW C) (before (row_sums + i)) i) ∧
      (∀ a, ¬ InRange row_sums C.nrow a →
        ¬ InRange work ((C.ncol + 255) / 256 * C.nrow + (C.nrow + 63) / 64 * C.ncol) a → mid a = before a) ∧
      (∀ j < C.ncol, after (col_sums + j) = Rnd2aDefs.absSumsCol M C.cx (hiW C before) (loW C before) C.nrow C.ncol
        (wW before C.row_w) (lowerW C) (mid (col_sums + j)) j) ∧
      (∀ a, ¬ InRange col_sums C.ncol a → after a = mid a) := by
  have acc : ∀ k, refused k = false := fun k => by
    by_contra h
    exact stays ⟨k, by simpa using h⟩ zero
  set gx := (C.ncol + 255) / 256 with hgx
  set gy := (C.nrow + 63) / 64 with hgy
  rw [fk_abs_sums_def] at out
  obtain ⟨refused', -, m1, h1, m2, h2, m3, h3, code', -, eq⟩ := out
  simp only [Prog.mem_pure, Prod.mk.injEq] at eq
  obtain ⟨e1, -, e3⟩ := eq
  subst e1
  rw [e3] at acc
  simp only [← hgx, ← hgy] at h1 h2 h3
  rw [if_neg (by rw [acc 0]; simp)] at h1
  rw [if_neg (by rw [acc 1]; simp)] at h2
  rw [if_neg (by rw [acc 2]; simp)] at h3
  have pr : ∀ a, InRange work (gx * C.nrow) a → InRange work (gx * C.nrow + gy * C.ncol) a := fun a h => by
    unfold InRange at h ⊢; omega
  have pc : ∀ a, InRange (work + (gx * C.nrow : ℕ)) (gy * C.ncol) a →
      InRange work (gx * C.nrow + gy * C.ncol) a := fun a h => by
    unfold InRange at h ⊢; omega
  have apart : ∀ a, InRange work (gx * C.nrow) a → ¬ InRange (work + (gx * C.nrow : ℕ)) (gy * C.ncol) a :=
    fun a h h' => by unfold InRange at h h'; omega
  have apart_in : ∀ a ∈ C.Reads,
      ¬ InRange work (gx * C.nrow) a ∧ ¬ InRange (work + (gx * C.nrow : ℕ)) (gy * C.ncol) a :=
    fun a ha => ⟨fun h => (work_apart a (pr a h)).1 ha, fun h => (work_apart a (pc a h)).1 ha⟩
  obtain ⟨br, bc, bs⟩ := blocks_value M C work (work + (gx * C.nrow : ℕ)) gx gy before m1 hgx hgy rows cols shift
    row_w_nonneg col_w_nonneg apart apart_in h1
  have rapart : ∀ a, InRange work (gx * C.nrow) a → ¬ InRange row_sums C.nrow a :=
    fun a h => (work_apart a (pr a h)).2.1
  have capart : ∀ a, InRange (work + (gx * C.nrow : ℕ)) (gy * C.ncol) a → ¬ InRange col_sums C.ncol a :=
    fun a h => (work_apart a (pc a h)).2.2
  have rin : ∀ i < C.nrow, InRange row_sums C.nrow (row_sums + i) := fun i hi => by unfold InRange; omega
  have cin : ∀ j < C.ncol, InRange col_sums C.ncol (col_sums + j) := fun j hj => by unfold InRange; omega
  have other : ∀ a, ¬ InRange row_sums C.nrow a → m2 a = m1 a := fun a h =>
    sum_parts_ru_kernel.unchanged M _ _ _ _ _ _ _ h2 a h
  refine ⟨m2, fun i hi => ?_, fun a h w => ?_, fun j hj => ?_, fun a h => ?_⟩
  · rw [parts_value M _ _ _ _ _ _ _ (by omega) rapart h2 i hi]
    have old : m1 (row_sums + i) = before (row_sums + i) :=
      bs _ (fun h => rapart _ h (rin i hi)) (fun h => (work_apart _ (pc _ h)).2.1 (rin i hi))
    rw [old]
    unfold Rnd2aDefs.absSumsRow Rnd2aDefs.ceilDiv
    rw [show (C.ncol + 256 - 1) / 256 = gx by omega]
    refine List.foldl_ext _ _ _ fun s a ha => ?_
    rw [br a (List.mem_range.1 ha) i hi, row_eq]
  · rw [other a h, bs a (fun c => w (pr a c)) (fun c => w (pc a c))]
  · rw [parts_value M _ _ _ _ _ _ _ (by omega) capart h3 j hj]
    unfold Rnd2aDefs.absSumsCol Rnd2aDefs.ceilDiv
    rw [show (C.nrow + 64 - 1) / 64 = gy by omega]
    refine List.foldl_ext _ _ _ fun s b hb => ?_
    have inc : InRange (work + (gx * C.nrow : ℕ)) (gy * C.ncol)
        (work + (gx * C.nrow : ℕ) + (b * C.ncol + j : ℕ)) := by
      have hb' := List.mem_range.1 hb
      have : b * C.ncol + j < gy * C.ncol := by
        calc b * C.ncol + j < (b + 1) * C.ncol := by rw [add_one_mul]; omega
          _ ≤ gy * C.ncol := Nat.mul_le_mul_right _ hb'
      unfold InRange; omega
    rw [other _ (work_apart _ (pc _ inc)).2.1, bc b (List.mem_range.1 hb) j hj, col_eq M C before b j hj]
  · exact sum_parts_ru_kernel.unchanged M _ _ _ _ _ _ _ h3 a h

/-- **Two vectors apart.** After `fk_abs_sums` with code 0 (and N2) the sums are those of the model. -/
theorem abs_sums_value (M : ArithModel) (C : SumsCall) (row_sums col_sums work : ℤ) (before after : Memory)
    (code : ℤ) (refused : Fin 3 → Bool) (rows : C.nrow < 2 ^ 30) (cols : C.ncol < 2 ^ 30)
    (shift : C.dshift + C.nrow + 64 ≤ 2 ^ 31)
    (row_w_nonneg : ∀ i < C.nrow, NonNegOrInf (weight before C.row_w i))
    (col_w_nonneg : ∀ j < C.ncol, NonNegOrInf (weight before C.col_w j))
    (work_apart : ∀ a, InRange work ((C.ncol + 255) / 256 * C.nrow + (C.nrow + 63) / 64 * C.ncol) a →
      a ∉ C.Reads ∧ ¬ InRange row_sums C.nrow a ∧ ¬ InRange col_sums C.ncol a)
    (out : (after, code, refused) ∈ fk_abs_sums M C row_sums col_sums work before)
    (stays : ErrorStays refused code) (zero : code = 0)
    (two : ∀ a, InRange row_sums C.nrow a → ¬ InRange col_sums C.ncol a) :
    (∀ i < C.nrow, after (row_sums + i) = Rnd2aDefs.absSumsRow M C.cx (hiW C before) (loW C before) C.ncol
      (wW before C.col_w) (lowerW C) (before (row_sums + i)) i) ∧
    (∀ j < C.ncol, after (col_sums + j) = Rnd2aDefs.absSumsCol M C.cx (hiW C before) (loW C before) C.nrow C.ncol
      (wW before C.row_w) (lowerW C) (before (col_sums + j)) j) := by
  obtain ⟨mid, hr, hm, hc, ho⟩ := stages M C row_sums col_sums work before after code refused rows cols shift
    row_w_nonneg col_w_nonneg work_apart out stays zero
  refine ⟨fun i hi => ?_, fun j hj => ?_⟩
  · rw [ho _ (two _ (by unfold InRange; omega)), hr i hi]
  · have cin : InRange col_sums C.ncol (col_sums + j) := by unfold InRange; omega
    rw [hc j hj, hm _ (fun h => two _ h cin) (fun h => (work_apart _ h).2.2 cin)]

/-- **One vector for both** (the calls with `diag`, and the calls on a diagonal block): `absSumsSame`. -/
theorem abs_sums_value_same (M : ArithModel) (C : SumsCall) (sums work : ℤ) (before after : Memory)
    (code : ℤ) (refused : Fin 3 → Bool) (rows : C.nrow < 2 ^ 30) (cols : C.ncol < 2 ^ 30)
    (shift : C.dshift + C.nrow + 64 ≤ 2 ^ 31)
    (row_w_nonneg : ∀ i < C.nrow, NonNegOrInf (weight before C.row_w i))
    (col_w_nonneg : ∀ j < C.ncol, NonNegOrInf (weight before C.col_w j))
    (work_apart : ∀ a, InRange work ((C.ncol + 255) / 256 * C.nrow + (C.nrow + 63) / 64 * C.ncol) a →
      a ∉ C.Reads ∧ ¬ InRange sums C.nrow a ∧ ¬ InRange sums C.ncol a)
    (out : (after, code, refused) ∈ fk_abs_sums M C sums sums work before)
    (stays : ErrorStays refused code) (zero : code = 0) (square : C.nrow = C.ncol) (same : C.row_w = C.col_w)
    (i : ℕ) (hi : i < C.nrow) :
    after (sums + i) = Rnd2aDefs.absSumsSame M C.cx (hiW C before) (loW C before) C.nrow (wW before C.col_w)
      (lowerW C) (fun i => before (sums + i)) i := by
  obtain ⟨mid, hr, -, hc, -⟩ := stages M C sums sums work before after code refused rows cols shift
    row_w_nonneg col_w_nonneg work_apart out stays zero
  rw [hc i (by omega), hr i hi, same]
  unfold Rnd2aDefs.absSumsSame
  rw [square]

end Common.FrontModel

#print axioms Common.FrontModel.abs_sums_rows
#print axioms Common.FrontModel.abs_sums_hermitian
#print axioms Common.FrontModel.abs_sums_value
#print axioms Common.FrontModel.abs_sums_value_same
