import Audit.elimination.factor

/-!
# Upper bounds of the sums of moduli, from the card to the sums `r` of the packed elimination

The theorems for `abs_sums` (`arith/kernels/front_kernels.lean`) say that the held sums are not smaller than the exact
sums. `elimination/factor.lean` also asks that they are not much larger (`Up` in `Callees`, `sums` in `PackedFacts`).
Here this is proved, in the form `Up a S v`: if `v` is finite, then `v ≤ (1 + 2u)^a S`. There is no added tiny term:
the calls of `elimination/factor.py` (lines 266 and 293) give no weights, so every product is with 1 and is exact, and
sums of numbers `≥ 0` lose nothing near 0. With weights a product can be rounded up near 0, and a tiny term would be
needed; this is not treated here.

The count `a` is the depth of the sums in the program, not their number of terms.

1. `abs_sums_kernel.upper`: 16 for a row sum of one tile, 67 for a column sum (`front_kernels.cuh:439-485`).
2. `fk_abs_sums.upper`: the sums over the tiles add `⌈n_c/256⌉` and `⌈n_r/64⌉` (lines 488-518).
3. `kernelSame_up`, `kernelRect_up`: one call of `abs_sums` in the sweep adds at most 75 (diagonal block), 18 (rows of
   a strip) or 323 (columns of a strip).
4. `tile_sums_up`, `rest_rows_up`, `rest_sums_up`, `col_sums_up`: one call of `TileElimination.eliminate`, in the form
   that the `Up` parts of `Callees` use (`sums`, `columns`).
5. `chain_up`, `col_passes_up`, `summed_up`: several passes, the addition to nearest and the sum over the cards.
6. `R_row_up`, `up_le_two_pow_40`, `R_row_le`: `Up` and `r_i ≤ 2^40` on the rows of `R`.

`factor.lean` sees one call of `eliminate` through the abstract field `RowChunk.elim`. The files `SweepLink*.lean` fill
it with the model `_Sweep.recurse` and build `Callees` with the theorems of part 4. -/

open NSOrbit NSOrbit.KitFloat Common
open elimination.factor
open NSOrbit.Rnd2aDefs (cutRange middleOf ceilDiv)
open arith.kernels.front_kernels
open arith.kernels.exact_arith (warp_sum_ru warp_sum_ru_def)
open arith.kernels.balls (Memory Writes run)
open Assume.cuda (by_warp)

namespace Common.AbsSumsUpper

/-! ## Rules for `Up` -/

lemma one_le_g : (1 : ℝ) ≤ 1 + 2 * u := by
  have := u_nonneg
  linarith

lemma g_nonneg : (0 : ℝ) ≤ 1 + 2 * u := le_trans zero_le_one one_le_g

/-- A larger count and a larger exact sum. -/
lemma up_of_le {a b : ℕ} {S T : ℝ} {v : Float64Val} (h : Up a S v) (ab : a ≤ b) (S0 : 0 ≤ S) (ST : S ≤ T) :
    Up b T v := fun f =>
  (h f).trans (mul_le_mul (pow_le_pow_right₀ one_le_g ab) ST S0 (pow_nonneg g_nonneg _))

lemma up_zero (a : ℕ) {S : ℝ} (S0 : 0 ≤ S) : Up a S float64Zero := fun _ => by
  rw [val_float64Zero]
  exact mul_nonneg (pow_nonneg g_nonneg _) S0

/-- A modulus is exact. -/
lemma up_abs (x : Float64Val) : Up 0 |x.val| x.abs := fun _ => by rw [val_abs, pow_zero, one_mul]

private lemma step_le {a b : ℕ} {S T x y v : ℝ} (S0 : 0 ≤ S) (T0 : 0 ≤ T) (hv : v ≤ (1 + 2 * u) * (x + y))
    (hx : x ≤ (1 + 2 * u) ^ a * S) (hy : y ≤ (1 + 2 * u) ^ b * T) : v ≤ (1 + 2 * u) ^ (max a b + 1) * (S + T) := by
  have h1 := hx.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_g (le_max_left a b)) S0)
  have h2 := hy.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_g (le_max_right a b)) T0)
  refine hv.trans ?_
  rw [pow_succ', mul_assoc]
  exact mul_le_mul_of_nonneg_left (by rw [mul_add]; linarith) g_nonneg

/-- One addition upwards: the count is the larger one plus 1. -/
lemma up_add_ru (M : ArithModel) {a b : ℕ} {S T : ℝ} {x y : Float64Val} (xn : NonNegOrInf x) (yn : NonNegOrInf y)
    (S0 : 0 ≤ S) (T0 : 0 ≤ T) (hx : Up a S x) (hy : Up b T y) : Up (max a b + 1) (S + T) (M.add_ru x y) := by
  intro f
  obtain ⟨xf, yf⟩ := add_ru_isFin_args M f
  exact step_le S0 T0 (add_ru_val_le M (xn.2 xf) (yn.2 yf) f) (hx xf) (hy yf)

/-- `fma_ru` with the factor 1 is one addition upwards. -/
lemma up_fma_one (M : ArithModel) {a b : ℕ} {S T : ℝ} {x c : Float64Val} (xn : NonNegOrInf x) (cn : NonNegOrInf c)
    (S0 : 0 ≤ S) (T0 : 0 ≤ T) (hx : Up a S x) (hc : Up b T c) :
    Up (max a b + 1) (S + T) (M.fma_ru x float64One c) := by
  intro f
  obtain ⟨xf, -, cf⟩ := fma_ru_isFin_args M f
  have x0 := xn.2 xf
  have c0 := cn.2 cf
  have e : (M.fma_ru x float64One c).val = M.ru (x.val + c.val) := by
    have h0 : -omegaMax ≤ x.val * float64One.val + c.val := by
      rw [val_float64One, mul_one]
      linarith [omegaMax_nonneg]
    rw [fma_ru_val M h0 f, val_float64One, mul_one]
  have le := ru_add_le M (isFloat64Unbounded_val xf) (isFloat64Unbounded_val cf) (add_nonneg x0 c0)
  exact step_le S0 T0 (e ▸ le) (hx xf) (hc cf)

/-- A sum of parts, each with the count `d`, added upwards to an old number with the count `a0`. -/
lemma up_fold (M : ArithModel) {α : Type} (f : α → Float64Val) (T : α → ℝ) (d : ℕ) :
    ∀ (l : List α) (init : Float64Val) (a0 : ℕ) (S0 : ℝ), NonNegOrInf init → 0 ≤ S0 → Up a0 S0 init →
      (∀ x ∈ l, NonNegOrInf (f x)) → (∀ x ∈ l, 0 ≤ T x) → (∀ x ∈ l, Up d (T x) (f x)) →
      Up (max a0 d + l.length) (S0 + (l.map T).sum) (l.foldl (fun s x => M.add_ru s (f x)) init) := by
  intro l
  induction l with
  | nil =>
    intro init a0 S0 _ h0 h _ _ _
    simpa using up_of_le h (le_max_left a0 d) h0 le_rfl
  | cons y l ih =>
    intro init a0 S0 nn h0 h fnn T0 fup
    have step := up_add_ru M nn (fnn y List.mem_cons_self) h0 (T0 y List.mem_cons_self) h (fup y List.mem_cons_self)
    have r := ih (M.add_ru init (f y)) _ _ (nonNegOrInf_add_ru M nn (fnn y List.mem_cons_self))
      (add_nonneg h0 (T0 y List.mem_cons_self)) step (fun x hx => fnn x (List.mem_cons_of_mem _ hx))
      (fun x hx => T0 x (List.mem_cons_of_mem _ hx)) (fun x hx => fup x (List.mem_cons_of_mem _ hx))
    have e : max (max a0 d + 1) d + l.length = max a0 d + (y :: l).length := by
      rw [List.length_cons]; omega
    rw [e, add_assoc] at r
    simpa only [List.foldl_cons, List.map_cons, List.sum_cons] using r

/-- The same for a column added with `fma_ru` and the factor 1; the places with `skip` are left out. -/
lemma up_col (M : ArithModel) (skip : ℕ → Prop) [DecidablePred skip] (a : ℕ → Float64Val) (T : ℕ → ℝ) (d : ℕ) :
    ∀ (l : List ℕ) (init : Float64Val) (a0 : ℕ) (S0 : ℝ), NonNegOrInf init → 0 ≤ S0 → Up a0 S0 init →
      (∀ i ∈ l, NonNegOrInf (a i)) → (∀ i ∈ l, 0 ≤ T i) → (∀ i ∈ l, Up d (T i) (a i)) →
      Up (max a0 d + l.length) (S0 + (l.map fun i => if skip i then 0 else T i).sum)
        (l.foldl (fun c i => if skip i then c else M.fma_ru (a i) float64One c) init) := by
  intro l
  induction l with
  | nil =>
    intro init a0 S0 _ h0 h _ _ _
    simpa using up_of_le h (le_max_left a0 d) h0 le_rfl
  | cons y l ih =>
    intro init a0 S0 nn h0 h ann T0 aup
    have ann' := fun x (hx : x ∈ l) => ann x (List.mem_cons_of_mem y hx)
    have T0' := fun x (hx : x ∈ l) => T0 x (List.mem_cons_of_mem y hx)
    have aup' := fun x (hx : x ∈ l) => aup x (List.mem_cons_of_mem y hx)
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, List.length_cons]
    by_cases hp : skip y
    · rw [if_pos hp, if_pos hp, zero_add]
      have r := ih init a0 S0 nn h0 h ann' T0' aup'
      refine up_of_le r (by omega) (add_nonneg h0 (List.sum_nonneg fun x hx => ?_)) le_rfl
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      split_ifs
      · exact le_rfl
      · exact T0' i hi
    · rw [if_neg hp, if_neg hp]
      have one : NonNegOrInf float64One := nonNegOrInf_one
      have step := up_fma_one M (ann y List.mem_cons_self) nn (T0 y List.mem_cons_self) h0
        (aup y List.mem_cons_self) h
      have r := ih _ _ _ (nonNegOrInf_fma_ru M (ann y List.mem_cons_self) one nn)
        (add_nonneg (T0 y List.mem_cons_self) h0) step ann' T0' aup'
      have e : max (max d a0 + 1) d + l.length = max a0 d + (l.length + 1) := by omega
      rw [e, add_comm (T y) S0, add_assoc] at r
      exact r

/-! ## `warp_sum_ru`: five additions on each path -/

private lemma warp_round (M : ArithModel) {s : Fin 32 → Float64Val} (T : Fin 32 → ℝ) (T0 : ∀ i, 0 ≤ T i) {d D n : ℕ}
    (stride : Fin 32)
    (split : ∀ k i : Fin 32, (i.val % d = k.val % d ↔ i.val % D = k.val % D ∨ i.val % D = (k ^^^ stride).val % D) ∧
      ¬ (i.val % D = k.val % D ∧ i.val % D = (k ^^^ stride).val % D))
    (h : ∀ k, NonNegOrInf (s k) ∧ Up n (∑ i : Fin 32 with i.val % D = k.val % D, T i) (s k)) :
    ∀ k, NonNegOrInf (M.add_ru (s k) (Assume.cuda.shfl_xor s stride k)) ∧
      Up (n + 1) (∑ i : Fin 32 with i.val % d = k.val % d, T i)
        (M.add_ru (s k) (Assume.cuda.shfl_xor s stride k)) := by
  intro k
  obtain ⟨n1, f1⟩ := h k
  obtain ⟨n2, f2⟩ := h (k ^^^ stride)
  refine ⟨nonNegOrInf_add_ru M n1 n2, ?_⟩
  have sets : (Finset.univ.filter fun i : Fin 32 => i.val % d = k.val % d) =
      (Finset.univ.filter fun i : Fin 32 => i.val % D = k.val % D) ∪
        Finset.univ.filter fun i : Fin 32 => i.val % D = (k ^^^ stride).val % D := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; exact (split k i).1
  have disj : Disjoint (Finset.univ.filter fun i : Fin 32 => i.val % D = k.val % D)
      (Finset.univ.filter fun i : Fin 32 => i.val % D = (k ^^^ stride).val % D) := by
    rw [Finset.disjoint_filter]; exact fun i _ h1 h2 => (split k i).2 ⟨h1, h2⟩
  rw [sets, Finset.sum_union disj]
  have r := up_add_ru M n1 n2 (Finset.sum_nonneg fun i _ => T0 i) (Finset.sum_nonneg fun i _ => T0 i) f1 f2
  rw [max_self] at r
  exact r

/-- The sum over the 32 threads of a warp has five more additions than its terms. -/
theorem warp_up (M : ArithModel) {x : Fin 32 → Float64Val} (xn : ∀ k, NonNegOrInf (x k)) (T : Fin 32 → ℝ)
    (T0 : ∀ i, 0 ≤ T i) (d : ℕ) (hx : ∀ i, Up d (T i) (x i)) (k : Fin 32) :
    NonNegOrInf (warp_sum_ru M x k) ∧ Up (d + 5) (∑ i, T i) (warp_sum_ru M x k) := by
  have start : ∀ k : Fin 32, NonNegOrInf (x k) ∧ Up d (∑ i : Fin 32 with i.val % 32 = k.val % 32, T i) (x k) :=
    fun k => by
      have same : ∀ i : Fin 32, i.val % 32 = k.val % 32 ↔ i = k := fun i => by rw [Fin.ext_iff]; omega
      refine ⟨xn k, ?_⟩
      simp only [same, Finset.sum_filter, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      exact hx k
  have r16 := warp_round M T T0 (d := 16) (D := 32) 16 (by decide +kernel) start
  have r8 := warp_round M T T0 (d := 8) (D := 16) 8 (by decide +kernel) r16
  have r4 := warp_round M T T0 (d := 4) (D := 8) 4 (by decide +kernel) r8
  have r2 := warp_round M T T0 (d := 2) (D := 4) 2 (by decide +kernel) r4
  have r1 := warp_round M T T0 (d := 1) (D := 2) 1 (by decide +kernel) r2
  rw [warp_sum_ru_def]
  simpa [Nat.mod_one] using r1 k

/-! ## `abs_sums_kernel`, lines 439-485, without weights -/

lemma b_nonneg (C : SumsCall) (m : Memory) (i j : ℕ) : 0 ≤ C.b m i j := by
  unfold SumsCall.b
  refine Finset.sum_nonneg fun c _ => add_nonneg (abs_nonneg _) ?_
  cases C.lo <;> simp

/-- Lines 456-466: at most three additions. -/
lemma abs_words_up (M : ArithModel) (C : SumsCall) (m : Memory) (i j : ℕ) :
    NonNegOrInf (abs_words M C m i j) ∧ Up 3 (C.b m i j) (abs_words M C m i j) := by
  unfold abs_words SumsCall.b width
  rcases hlo : C.lo with _ | lo <;> cases hcx : C.cx
  · simp only [Option.elim_none, Bool.false_eq_true, if_false, Finset.sum_range_one, add_zero]
    exact ⟨nonNegOrInf_abs _, up_of_le (up_abs _) (by norm_num) (abs_nonneg _) le_rfl⟩
  · simp only [Option.elim_none, if_true, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]
    have s1 := up_add_ru M (nonNegOrInf_abs (m (C.hi + C.place i j 0))) (nonNegOrInf_abs (m (C.hi + C.place i j 1)))
      (abs_nonneg _) (abs_nonneg _) (up_abs _) (up_abs _)
    exact ⟨nonNegOrInf_add_ru M (nonNegOrInf_abs _) (nonNegOrInf_abs _),
      up_of_le s1 (by norm_num) (add_nonneg (abs_nonneg _) (abs_nonneg _)) le_rfl⟩
  · simp only [Option.elim_some, Bool.false_eq_true, if_false, Finset.sum_range_one]
    have s1 := up_add_ru M (nonNegOrInf_abs (m (C.hi + C.place i j 0))) (nonNegOrInf_abs (m (lo + C.place i j 0)))
      (abs_nonneg _) (abs_nonneg _) (up_abs _) (up_abs _)
    exact ⟨nonNegOrInf_add_ru M (nonNegOrInf_abs _) (nonNegOrInf_abs _),
      up_of_le s1 (by norm_num) (add_nonneg (abs_nonneg _) (abs_nonneg _)) le_rfl⟩
  · simp only [Option.elim_some, if_true, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have n1 := nonNegOrInf_add_ru M (nonNegOrInf_abs (m (C.hi + C.place i j 0)))
      (nonNegOrInf_abs (m (C.hi + C.place i j 1)))
    have n2 := nonNegOrInf_add_ru M n1 (nonNegOrInf_abs (m (lo + C.place i j 0)))
    have s1 := up_add_ru M (nonNegOrInf_abs (m (C.hi + C.place i j 0))) (nonNegOrInf_abs (m (C.hi + C.place i j 1)))
      (abs_nonneg _) (abs_nonneg _) (up_abs _) (up_abs _)
    have s2 := up_add_ru M n1 (nonNegOrInf_abs (m (lo + C.place i j 0)))
      (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _) s1 (up_abs _)
    have s3 := up_add_ru M n2 (nonNegOrInf_abs (m (lo + C.place i j 1)))
      (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)) (abs_nonneg _) s2 (up_abs _)
    refine ⟨nonNegOrInf_add_ru M n2 (nonNegOrInf_abs _), up_of_le s3 (by norm_num)
      (add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)) (abs_nonneg _))
      (le_of_eq (by ring))⟩

lemma abs_a_up (M : ArithModel) (C : SumsCall) (m : Memory) (i j : ℕ) :
    NonNegOrInf (abs_a M C m i j) ∧
      Up 3 (if j < C.ncol ∧ C.Counts i j then C.b m i j else 0) (abs_a M C m i j) := by
  unfold abs_a
  split_ifs
  · exact abs_words_up M C m i j
  · exact ⟨nonNegOrInf_zero, up_zero 3 le_rfl⟩

/-- The row sum of one tile, lines 470-481: 16 = 3 (the words) + 5 (the warp) + 8 (the warps). -/
lemma abs_row_up (M : ArithModel) (C : SumsCall) (m : Memory) (bx by_ i : ℕ) (cw : C.col_w = none) :
    NonNegOrInf (abs_row M C m bx by_ i) ∧
      Up 16 (∑ t ∈ Finset.range 256, if bx * 256 + t < C.ncol ∧ C.Counts i (bx * 256 + t)
        then C.b m i (bx * 256 + t) else 0) (abs_row M C m bx by_ i) := by
  set X : ℕ → ℝ := fun j => if j < C.ncol ∧ C.Counts i j then C.b m i j else 0 with hX
  have X0 : ∀ j, 0 ≤ X j := fun j => by
    simp only [hX]
    split_ifs
    · exact b_nonneg _ _ _ _
    · exact le_rfl
  change NonNegOrInf (abs_row M C m bx by_ i) ∧
    Up 16 (∑ t ∈ Finset.range 256, X (bx * 256 + t)) (abs_row M C m bx by_ i)
  unfold abs_row
  split_ifs with skip
  · exact ⟨nonNegOrInf_zero, up_zero _ (Finset.sum_nonneg fun t _ => X0 _)⟩
  · set x : Fin 256 → Float64Val := fun τ =>
      M.mul_ru (abs_a M C m i (bx * 256 + τ.val)) (abs_wj C m (bx * 256 + τ.val)) with hx
    have wj : ∀ j, abs_wj C m j = if j < C.ncol then float64One else float64Zero := fun j => by
      unfold abs_wj weight
      rw [cw]
      rfl
    have wnn : ∀ j, NonNegOrInf (abs_wj C m j) := fun j => by
      rw [wj]
      split_ifs
      · exact nonNegOrInf_one
      · exact nonNegOrInf_zero
    have xfacts : ∀ τ : Fin 256, NonNegOrInf (x τ) ∧ Up 3 (X (bx * 256 + τ.val)) (x τ) := by
      intro τ
      refine ⟨nonNegOrInf_mul_ru M (abs_a_up M C m i _).1 (wnn _), ?_⟩
      intro f
      change (M.mul_ru (abs_a M C m i (bx * 256 + τ.val)) (abs_wj C m (bx * 256 + τ.val))).IsFin at f
      change (M.mul_ru (abs_a M C m i (bx * 256 + τ.val)) (abs_wj C m (bx * 256 + τ.val))).val ≤ _
      obtain ⟨fa, fw⟩ := mul_ru_isFin_args M f
      have ha := (abs_a_up M C m i (bx * 256 + τ.val)).2 fa
      have a0 := (abs_a_up M C m i (bx * 256 + τ.val)).1.2 fa
      have w0 := (wnn (bx * 256 + τ.val)).2 fw
      have unit : (abs_wj C m (bx * 256 + τ.val)).val ≤ 1 ∧ IsFloat64Unbounded
          ((abs_a M C m i (bx * 256 + τ.val)).val * (abs_wj C m (bx * 256 + τ.val)).val) := by
        rw [wj]
        split_ifs
        · rw [val_float64One, mul_one]
          exact ⟨le_rfl, isFloat64Unbounded_val fa⟩
        · rw [val_float64Zero, mul_zero]
          exact ⟨zero_le_one, isFloat64Unbounded_zero⟩
      have h0 : -omegaMax ≤ (abs_a M C m i (bx * 256 + τ.val)).val * (abs_wj C m (bx * 256 + τ.val)).val := by
        have := mul_nonneg a0 w0
        linarith [omegaMax_nonneg]
      rw [mul_ru_val M h0 f, ru_of_unbounded M unit.2]
      exact (mul_le_of_le_one_right a0 unit.1).trans ha
    have warp : ∀ w : Fin 8, NonNegOrInf (abs_warps M C m bx i ⟨32 * w.val, by omega⟩) ∧
        Up 8 (∑ k : Fin 32, X (bx * 256 + (32 * w.val + k.val)))
          (abs_warps M C m bx i ⟨32 * w.val, by omega⟩) := by
      intro w
      have e : abs_warps M C m bx i ⟨32 * w.val, by omega⟩ =
          warp_sum_ru M (fun k => x ⟨32 * w.val + k.val, by omega⟩) ⟨0, by omega⟩ := by
        unfold abs_warps by_warp
        rw [← hx]
        have f : (fun k : Fin 32 => x ⟨32 * w.val / 32 * 32 + k.val, by omega⟩) =
            fun k : Fin 32 => x ⟨32 * w.val + k.val, by omega⟩ := by
          funext k; congr 1; apply Fin.ext; simp only; omega
        have z : (⟨32 * w.val % 32, by omega⟩ : Fin 32) = ⟨0, by omega⟩ := by apply Fin.ext; simp only; omega
        simp only [f, z]
      rw [e]
      exact warp_up M (x := fun k => x ⟨32 * w.val + k.val, by omega⟩) (fun k => (xfacts _).1)
        (fun k => X (bx * 256 + (32 * w.val + k.val))) (fun k => X0 _) 3 (fun k => (xfacts _).2) ⟨0, by omega⟩
    have nn := (Upward.add_fold M (List.finRange 8)
      (fun w => abs_warps M C m bx i ⟨32 * w.val, by omega⟩) float64Zero nonNegOrInf_zero (fun w _ => (warp w).1)).1
    refine ⟨nn, ?_⟩
    have fold := up_fold M (fun w : Fin 8 => abs_warps M C m bx i ⟨32 * w.val, by omega⟩)
      (fun w => ∑ k : Fin 32, X (bx * 256 + (32 * w.val + k.val))) 8 (List.finRange 8) float64Zero 0 0
      nonNegOrInf_zero le_rfl (up_zero 0 le_rfl) (fun w _ => (warp w).1)
      (fun w _ => Finset.sum_nonneg fun _ _ => X0 _) (fun w _ => (warp w).2)
    rw [List.length_finRange, zero_add, ← Fin.sum_univ_def] at fold
    have e : ∑ w : Fin 8, ∑ k : Fin 32, X (bx * 256 + (32 * w.val + k.val)) =
        ∑ t ∈ Finset.range 256, X (bx * 256 + t) := by
      have split := Upward.sum_blocks (fun t => X (bx * 256 + t)) 32 8
      norm_num only at split
      rw [split, ← Fin.sum_univ_eq_sum_range (fun w => ∑ k ∈ Finset.range 32, X (bx * 256 + (32 * w + k)))]
      exact Finset.sum_congr rfl fun w _ => Fin.sum_univ_eq_sum_range (fun k => X (bx * 256 + (32 * w.val + k))) 32
    rw [e] at fold
    exact fold

/-- The column sum of one tile, lines 449 and 467-468: 67 = 3 (the words) + 64 (the rows). -/
lemma abs_col_up (M : ArithModel) (C : SumsCall) (m : Memory) (bx by_ j : ℕ) (rw_ : C.row_w = none)
    (hj : j < C.ncol) :
    NonNegOrInf (abs_col M C m bx by_ j) ∧
      Up 67 ((tile_rows C by_).map fun i => if C.Diag i j then 0 else (if C.Counts i j then C.b m i j else 0)).sum
        (abs_col M C m bx by_ j) := by
  have T0 : ∀ i, 0 ≤ (if C.Counts i j then C.b m i j else 0) := fun i => by
    split_ifs
    · exact b_nonneg _ _ _ _
    · exact le_rfl
  unfold abs_col
  split_ifs with skip
  · refine ⟨nonNegOrInf_zero, up_zero _ (List.sum_nonneg fun x hx => ?_)⟩
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    split_ifs
    · exact le_rfl
    · exact b_nonneg _ _ _ _
    · exact le_rfl
  · have w : (fun col i => if C.Diag i j then col
          else M.fma_ru (abs_a M C m i j) (weight m C.row_w i) col) =
        fun col i => if C.Diag i j then col else M.fma_ru (abs_a M C m i j) float64One col := by
      funext col i
      rw [rw_]
      rfl
    rw [w]
    have nn := (Upward.fma_fold M (fun i => C.Diag i j) (fun i => abs_a M C m i j) (fun _ => float64One)
      (tile_rows C by_) float64Zero (fun i _ => (abs_a_up M C m i j).1) (fun _ _ => nonNegOrInf_one)
      nonNegOrInf_zero).1
    refine ⟨nn, ?_⟩
    have fold := up_col M (fun i => C.Diag i j) (fun i => abs_a M C m i j)
      (fun i => if C.Counts i j then C.b m i j else 0) 3 (tile_rows C by_) float64Zero 0 0 nonNegOrInf_zero le_rfl
      (up_zero 0 le_rfl) (fun i _ => (abs_a_up M C m i j).1) (fun i _ => T0 i)
      (fun i _ => by
        have h := (abs_a_up M C m i j).2
        simpa only [hj, true_and] using h)
    rw [zero_add] at fold
    have len : (tile_rows C by_).length ≤ 64 := by
      unfold tile_rows
      rw [List.length_range']
      omega
    refine up_of_le fold (by omega) (List.sum_nonneg fun x hx => ?_) le_rfl
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    split_ifs
    · exact le_rfl
    · exact b_nonneg _ _ _ _
    · exact le_rfl

/-- What the kernel writes, with upper bounds: a row sum of a tile has the count 16, a column sum the count 67. The
assumptions on the addresses are those of `abs_sums_kernel.contract`. -/
theorem abs_sums_kernel.upper (M : ArithModel) (C : SumsCall) (part_r part_c : ℤ) (grid : ℕ × ℕ)
    (before after : Memory) (rows : C.nrow < 2 ^ 30) (cols : C.ncol < 2 ^ 30)
    (shift : C.dshift + C.nrow + 64 ≤ 2 ^ 31)
    (blocks : grid = ((C.ncol + 255) / 256, (C.nrow + 63) / 64))
    (row_w : C.row_w = none) (col_w : C.col_w = none)
    (apart : ∀ a, InRange part_r (grid.1 * C.nrow) a → ¬ InRange part_c (grid.2 * C.ncol) a)
    (apart_in : ∀ a ∈ C.Reads, ¬ InRange part_r (grid.1 * C.nrow) a ∧ ¬ InRange part_c (grid.2 * C.ncol) a)
    (out : after ∈ abs_sums_kernel M C part_r part_c grid before) :
    (∀ A < grid.1, ∀ i < C.nrow,
      Up 16 (∑ j ∈ (Finset.range C.ncol).filter (fun j => 256 * A ≤ j ∧ j < 256 * (A + 1) ∧ C.Counts i j),
        C.b before i j) (after (part_r + (A * C.nrow + i : ℕ)))) ∧
    (∀ B < grid.2, ∀ j < C.ncol,
      Up 67 (∑ i ∈ (Finset.range C.nrow).filter
          (fun i => 64 * B ≤ i ∧ i < 64 * (B + 1) ∧ C.Counts i j ∧ ¬ C.Diag i j), C.b before i j)
        (after (part_c + (B * C.ncol + j : ℕ)))) := by
  have one : ∀ p : Option ℤ, p = none → ∀ i, NonNegOrInf (weight before p i) := by
    intro p h i
    rw [h]
    exact nonNegOrInf_one
  have reads := (abs_sums_kernel.contract M C part_r part_c grid before after rows cols shift blocks
    (fun i _ => one _ row_w i) (fun j _ => one _ col_w j) apart apart_in out).2.2.2
  have tile : ∀ by_ i, i ∈ tile_rows C by_ ↔ i < C.nrow ∧ i / 64 = by_ := fun by_ i => by
    unfold tile_rows; rw [List.mem_range'_1]; omega
  have colm : ∀ bx j, j ∈ List.range' (bx * 256) (min 256 (C.ncol - bx * 256)) ↔ j < C.ncol ∧ j / 256 = bx :=
    fun bx j => by rw [List.mem_range'_1]; omega
  have inr : ∀ (p : ℤ) (g n A i : ℕ), A < g → i < n → InRange p (g * n) (p + (A * n + i : ℕ)) := by
    intro p g n A i hA hi
    have : A * n + i < g * n := by
      calc A * n + i < A * n + n := by omega
        _ = (A + 1) * n := by ring
        _ ≤ g * n := Nat.mul_le_mul_right _ hA
    unfold InRange; omega
  have uniq : ∀ (n A i A' i' : ℕ), i < n → i' < n → A * n + i = A' * n + i' → A = A' ∧ i = i' := by
    intro n A i A' i' h h' e
    have n0 : 0 < n := by omega
    have hA : A = A' := by
      have := congrArg (· / n) e
      simpa [Nat.add_comm (_ * n), Nat.add_mul_div_right _ _ n0, Nat.div_eq_of_lt h, Nat.div_eq_of_lt h'] using this
    subst hA; exact ⟨rfl, by omega⟩
  have writes : ∀ (t : Fin grid.1 × Fin grid.2) (m : Memory) (w : ℤ × Float64Val),
      w ∈ abs_sums_block M C part_r part_c t.1.val t.2.val m →
      (∃ i, i < C.nrow ∧ i / 64 = t.2.val ∧ w.1 = part_r + (t.1.val * C.nrow + i : ℕ) ∧
          w.2 = abs_row M C m t.1.val t.2.val i) ∨
      (∃ j, j < C.ncol ∧ j / 256 = t.1.val ∧ w.1 = part_c + (t.2.val * C.ncol + j : ℕ) ∧
          w.2 = abs_col M C m t.1.val t.2.val j) := by
    intro t m w hw
    unfold abs_sums_block at hw
    rcases List.mem_append.1 hw with h | h
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
      exact Or.inl ⟨i, ((tile _ _).1 hi).1, ((tile _ _).1 hi).2, rfl, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
      exact Or.inr ⟨j, ((colm _ _).1 hj).1, ((colm _ _).1 hj).2, rfl, rfl⟩
  have where_ : ∀ (t : Fin grid.1 × Fin grid.2) (m : Memory) (w : ℤ × Float64Val),
      w ∈ abs_sums_block M C part_r part_c t.1.val t.2.val m →
      InRange part_r (grid.1 * C.nrow) w.1 ∨ InRange part_c (grid.2 * C.ncol) w.1 := by
    intro t m w hw
    rcases writes t m w hw with ⟨i, hi, -, e, -⟩ | ⟨j, hj, -, e, -⟩
    · rw [e]; exact Or.inl (inr _ _ _ _ _ t.1.isLt hi)
    · rw [e]; exact Or.inr (inr _ _ _ _ _ t.2.isLt hj)
  rw [abs_sums_kernel_def] at out
  have det := KernelRun.run_det out (fun _ => C.Reads) (fun t m h => reads m h _ _)
    (fun t s _ m w hw hr => by
      rcases where_ s m w hw with h | h
      · exact (apart_in _ hr).1 h
      · exact (apart_in _ hr).2 h)
    (fun t s a v v' h h' => by
      rcases writes t before _ h with ⟨i, hi, hb, e, ev⟩ | ⟨j, hj, hb, e, ev⟩ <;>
        rcases writes s before _ h' with ⟨i', hi', hb', e', ev'⟩ | ⟨j', hj', hb', e', ev'⟩ <;>
        simp only at e ev e' ev'
      · obtain ⟨x, y⟩ := uniq C.nrow t.1.val i s.1.val i' hi hi' (by omega)
        subst y
        rw [ev, ev', x, show t.2.val = s.2.val by omega]
      · exact absurd (show InRange part_c (grid.2 * C.ncol) a by rw [e']; exact inr _ _ _ _ _ s.2.isLt hj')
          (apart a (by rw [e]; exact inr _ _ _ _ _ t.1.isLt hi))
      · exact absurd (show InRange part_c (grid.2 * C.ncol) a by rw [e]; exact inr _ _ _ _ _ t.2.isLt hj)
          (apart a (by rw [e']; exact inr _ _ _ _ _ s.1.isLt hi'))
      · obtain ⟨x, y⟩ := uniq C.ncol t.2.val j s.2.val j' hj hj' (by omega)
        subst y
        rw [ev, ev', x, show t.1.val = s.1.val by omega])
  refine ⟨fun A hA i hi => ?_, fun B hB j hj => ?_⟩
  · have hB : i / 64 < grid.2 := by rw [blocks]; dsimp only; omega
    have mem : (part_r + (A * C.nrow + i : ℕ), abs_row M C before A (i / 64) i) ∈
        abs_sums_block M C part_r part_c A (i / 64) before :=
      List.mem_append_left _ (List.mem_map.2 ⟨i, (tile _ _).2 ⟨hi, rfl⟩, rfl⟩)
    have e := det.1 (⟨A, hA⟩, ⟨i / 64, hB⟩) _ mem
    dsimp only at e
    rw [e]
    have h := (abs_row_up M C before A (i / 64) i col_w).2
    have conv : (∑ t ∈ Finset.range 256, if A * 256 + t < C.ncol ∧ C.Counts i (A * 256 + t)
          then C.b before i (A * 256 + t) else 0) =
        ∑ j ∈ (Finset.range C.ncol).filter (fun j => 256 * A ≤ j ∧ j < 256 * (A + 1) ∧ C.Counts i j),
          C.b before i j := by
      rw [← Finset.sum_filter]
      refine Finset.sum_nbij' (fun t => A * 256 + t) (fun j => j - A * 256) ?_ ?_ ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢
        exact ⟨ht.2.1, by omega, by omega, ht.2.2⟩
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
        have e : A * 256 + (j - A * 256) = j := by omega
        refine ⟨by omega, ?_⟩
        rw [e]
        exact ⟨hj.1, hj.2.2.2⟩
      · intro t _
        omega
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj
        omega
      · intro t _
        rfl
    rw [conv] at h
    exact h
  · have hA : j / 256 < grid.1 := by rw [blocks]; dsimp only; omega
    have mem : (part_c + (B * C.ncol + j : ℕ), abs_col M C before (j / 256) B j) ∈
        abs_sums_block M C part_r part_c (j / 256) B before :=
      List.mem_append_right _ (List.mem_map.2 ⟨j, (colm _ _).2 ⟨hj, rfl⟩, rfl⟩)
    have e := det.1 (⟨j / 256, hA⟩, ⟨B, hB⟩) _ mem
    dsimp only at e
    rw [e]
    have h := (abs_col_up M C before (j / 256) B j row_w hj).2
    have conv : ((tile_rows C B).map fun i =>
          if C.Diag i j then 0 else (if C.Counts i j then C.b before i j else 0)).sum =
        ∑ i ∈ (Finset.range C.nrow).filter
          (fun i => 64 * B ≤ i ∧ i < 64 * (B + 1) ∧ C.Counts i j ∧ ¬ C.Diag i j), C.b before i j := by
      unfold tile_rows
      rw [← List.sum_toFinset _ List.nodup_range']
      have set : (List.range' (B * 64) (min 64 (C.nrow - B * 64))).toFinset =
          (Finset.range C.nrow).filter (fun i => 64 * B ≤ i ∧ i < 64 * (B + 1)) := by
        ext i
        rw [List.mem_toFinset, List.mem_range'_1, Finset.mem_filter, Finset.mem_range]
        omega
      rw [set, Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> first | rfl | (exfalso; tauto)
    rw [conv] at h
    exact h

/-! ## `sum_parts_ru_kernel`, lines 488-497 -/

/-- The number that the kernel writes. -/
lemma sum_parts_value (M : ArithModel) (part : ℤ) (n_part length : ℕ) (sums : ℤ) (blocks : ℕ)
    (before after : Memory) (enough : length ≤ 128 * blocks)
    (apart : ∀ a, InRange part (n_part * length) a → ¬ InRange sums length a)
    (out : after ∈ sum_parts_ru_kernel M part n_part length sums blocks before) (q : ℕ) (hq : q < length) :
    after (sums + q) = (List.range n_part).foldl
      (fun s a => M.add_ru s (before (part + (a * length + q : ℕ)))) (before (sums + q)) := by
  rw [sum_parts_ru_kernel_def] at out
  have inp : ∀ q a, q < length → a < n_part → InRange part (n_part * length) (part + (a * length + q : ℕ)) := by
    intro q a hq ha
    have : a * length + q < n_part * length := by
      calc a * length + q < a * length + length := by omega
        _ = (a + 1) * length := by ring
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
      · rw [h _ ⟨hl, Or.inl rfl⟩]
        congr 2
        refine List.foldl_ext _ _ _ fun s a ha => ?_
        rw [h _ ⟨hl, Or.inr ⟨a, List.mem_range.1 ha, rfl⟩⟩]
      · rfl)
    (fun t s hs m w hw hr => by
      obtain ⟨hq', e, -⟩ := writes _ _ _ hw
      obtain ⟨hl, h | ⟨a, ha, h⟩⟩ := hr
      · apply hs
        have : s.1.val * 128 + s.2.val = t.1.val * 128 + t.2.val := by omega
        have := s.2.isLt
        have := t.2.isLt
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      · refine apart w.1 (h ▸ inp _ _ hl ha) ?_
        rw [e]; unfold InRange; omega)
    (fun t s a v v' h h' => by
      obtain ⟨-, e, ev⟩ := writes _ _ _ h
      obtain ⟨-, e', ev'⟩ := writes _ _ _ h'
      simp only at e ev e' ev'
      rw [ev, ev', show t.1.val * 128 + t.2.val = s.1.val * 128 + s.2.val by omega])
  have hb : q / 128 < blocks := by omega
  have mem : (sums + q,
      (List.range n_part).foldl (fun s a => M.add_ru s (before (part + (a * length + q : ℕ)))) (before (sums + q))) ∈
      sum_parts_thread M part n_part length sums before (q / 128 * 128 + q % 128) := by
    rw [show q / 128 * 128 + q % 128 = q by omega, sum_parts_thread, if_pos hq]
    exact List.mem_singleton_self _
  have e := det.1 (⟨q / 128, hb⟩, ⟨q % 128, by omega⟩) _ mem
  exact e

/-! ## `fk_abs_sums`, lines 499-518 -/

/-- The exact row sum over the entries that count. -/
noncomputable def rowPart (C : SumsCall) (m : Memory) (i : ℕ) : ℝ :=
  ∑ j ∈ (Finset.range C.ncol).filter (fun j => C.Counts i j), C.b m i j

/-- The exact column sum over the entries that count, without the diagonal. -/
noncomputable def colPart (C : SumsCall) (m : Memory) (j : ℕ) : ℝ :=
  ∑ i ∈ (Finset.range C.nrow).filter (fun i => C.Counts i j ∧ ¬ C.Diag i j), C.b m i j

lemma rowPart_nonneg (C : SumsCall) (m : Memory) (i : ℕ) : 0 ≤ rowPart C m i :=
  Finset.sum_nonneg fun _ _ => b_nonneg _ _ _ _

lemma colPart_nonneg (C : SumsCall) (m : Memory) (j : ℕ) : 0 ≤ colPart C m j :=
  Finset.sum_nonneg fun _ _ => b_nonneg _ _ _ _

/-- One call without weights whose code is 0. A row sum that is not also a column sum gets the count
`max a 16 + ⌈ncol/256⌉`, a column sum `max a 67 + ⌈nrow/64⌉`; with one vector for both (lines 515, 516 in turn) both
happen. `a` is the count of the old number and `S` its exact sum. The assumptions are those of
`fk_abs_sums.contract`. -/
theorem fk_abs_sums.upper (M : ArithModel) (C : SumsCall) (row_sums col_sums work : ℤ) (before after : Memory)
    (code : ℤ) (refused : Fin 3 → Bool) (rows : C.nrow < 2 ^ 30) (cols : C.ncol < 2 ^ 30)
    (shift : C.dshift + C.nrow + 64 ≤ 2 ^ 31) (row_w : C.row_w = none) (col_w : C.col_w = none)
    (R_nonneg : ∀ i < C.nrow, NonNegOrInf (before (row_sums + i)))
    (C_nonneg : ∀ j < C.ncol, NonNegOrInf (before (col_sums + j)))
    (work_apart : ∀ a, InRange work ((C.ncol + 255) / 256 * C.nrow + (C.nrow + 63) / 64 * C.ncol) a →
      a ∉ C.Reads ∧ ¬ InRange row_sums C.nrow a ∧ ¬ InRange col_sums C.ncol a)
    (out : (after, code, refused) ∈ fk_abs_sums M C row_sums col_sums work before)
    (stays : ErrorStays refused code) (zero : code = 0) :
    (∀ i < C.nrow, ¬ InRange col_sums C.ncol (row_sums + i) → ∀ (a : ℕ) (S : ℝ), 0 ≤ S →
      Up a S (before (row_sums + i)) →
      Up (max a 16 + (C.ncol + 255) / 256) (S + rowPart C before i) (after (row_sums + i))) ∧
    (∀ j < C.ncol, ¬ InRange row_sums C.nrow (col_sums + j) → ∀ (a : ℕ) (S : ℝ), 0 ≤ S →
      Up a S (before (col_sums + j)) →
      Up (max a 67 + (C.nrow + 63) / 64) (S + colPart C before j) (after (col_sums + j))) ∧
    (row_sums = col_sums → ∀ i < C.nrow, i < C.ncol → ∀ (a : ℕ) (S : ℝ), 0 ≤ S →
      Up a S (before (row_sums + i)) →
      Up (max (max a 16 + (C.ncol + 255) / 256) 67 + (C.nrow + 63) / 64)
        (S + rowPart C before i + colPart C before i) (after (row_sums + i))) := by
  set gx := (C.ncol + 255) / 256 with hgx
  set gy := (C.nrow + 63) / 64 with hgy
  rw [fk_abs_sums_def] at out
  obtain ⟨refused', -, m1, h1, m2, h2, m3, h3, code', ⟨-, -⟩, eq⟩ := out
  simp only [Prog.mem_pure, Prod.mk.injEq] at eq
  obtain ⟨e1, e2, e3⟩ := eq
  rw [e2] at zero
  rw [e3, e2] at stays
  rw [e1]
  simp only [← hgx, ← hgy] at h1 h2 h3
  have all : ∀ k, refused' k ≠ true := fun k h => stays ⟨k, h⟩ zero
  rw [if_neg (all 0)] at h1
  rw [if_neg (all 1)] at h2
  rw [if_neg (all 2)] at h3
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
  have one : ∀ p : Option ℤ, p = none → ∀ i, NonNegOrInf (weight before p i) := by
    intro p h i
    rw [h]
    exact nonNegOrInf_one
  have low := abs_sums_kernel.contract M C work (work + (gx * C.nrow : ℕ)) (gx, gy) before m1 rows cols shift
    (by rw [hgx, hgy]) (fun i _ => one _ row_w i) (fun j _ => one _ col_w j) apart apart_in h1
  have high := abs_sums_kernel.upper M C work (work + (gx * C.nrow : ℕ)) (gx, gy) before m1 rows cols shift
    (by rw [hgx, hgy]) row_w col_w apart apart_in h1
  obtain ⟨sr, sc, su, -⟩ := low
  obtain ⟨ur, uc⟩ := high
  dsimp only at sr sc su ur uc
  have inR : ∀ i < C.nrow, InRange row_sums C.nrow (row_sums + i) := fun i hi => by unfold InRange; omega
  have inC : ∀ j < C.ncol, InRange col_sums C.ncol (col_sums + j) := fun j hj => by unfold InRange; omega
  have inw : ∀ (g n A i : ℕ) (p : ℤ), A < g → i < n → InRange p (g * n) (p + (A * n + i : ℕ)) := by
    intro g n A i p hA hi
    have : A * n + i < g * n := by
      calc A * n + i < A * n + n := by omega
        _ = (A + 1) * n := by ring
        _ ≤ g * n := Nat.mul_le_mul_right _ hA
    unfold InRange; omega
  have old1 : ∀ a, InRange row_sums C.nrow a ∨ InRange col_sums C.ncol a → m1 a = before a := by
    intro a h
    refine su a (fun c => ?_) (fun c => ?_)
    · rcases h with h | h
      · exact (work_apart a (pr a c)).2.1 h
      · exact (work_apart a (pr a c)).2.2 h
    · rcases h with h | h
      · exact (work_apart a (pc a c)).2.1 h
      · exact (work_apart a (pc a c)).2.2 h
  have apartR : ∀ a, InRange work (gx * C.nrow) a → ¬ InRange row_sums C.nrow a :=
    fun a h h' => (work_apart a (pr a h)).2.1 h'
  have apartC : ∀ a, InRange (work + (gx * C.nrow : ℕ)) (gy * C.ncol) a → ¬ InRange col_sums C.ncol a :=
    fun a h h' => (work_apart a (pc a h)).2.2 h'
  have rowk := sum_parts_ru_kernel.contract M work gx C.nrow row_sums ((C.nrow + 127) / 128) m1 m2 (by omega) apartR
    (fun q hq => ⟨by rw [old1 _ (Or.inl (inR q hq))]; exact R_nonneg q hq, fun a ha => (sr a ha q hq).1⟩) h2
  have partc : ∀ B < gy, ∀ j < C.ncol,
      m2 (work + (gx * C.nrow : ℕ) + (B * C.ncol + j : ℕ)) =
        m1 (work + (gx * C.nrow : ℕ) + (B * C.ncol + j : ℕ)) := by
    intro B hB j hj
    refine rowk.2 _ fun c => ?_
    exact (work_apart _ (pc _ (inw _ _ _ _ _ hB hj))).2.1 c
  -- the row sums
  have stageR : ∀ i < C.nrow, ∀ (a : ℕ) (S : ℝ), 0 ≤ S → Up a S (before (row_sums + i)) →
      Up (max a 16 + gx) (S + rowPart C before i) (m2 (row_sums + i)) := by
    intro i hi a S S0 old
    rw [sum_parts_value M work gx C.nrow row_sums ((C.nrow + 127) / 128) m1 m2 (by omega) apartR h2 i hi,
      old1 _ (Or.inl (inR i hi))]
    have f := up_fold M (fun A => m1 (work + (A * C.nrow + i : ℕ)))
      (fun A => ∑ j ∈ (Finset.range C.ncol).filter (fun j => 256 * A ≤ j ∧ j < 256 * (A + 1) ∧ C.Counts i j),
        C.b before i j) 16 (List.range gx) (before (row_sums + i)) a S (R_nonneg i hi) S0 old
      (fun A hA => (sr A (List.mem_range.1 hA) i hi).1)
      (fun A _ => Finset.sum_nonneg fun _ _ => b_nonneg _ _ _ _)
      (fun A hA => ur A (List.mem_range.1 hA) i hi)
    rw [List.length_range, Upward.sum_map_range] at f
    have e : ∑ A ∈ Finset.range gx, ∑ j ∈ (Finset.range C.ncol).filter
          (fun j => 256 * A ≤ j ∧ j < 256 * (A + 1) ∧ C.Counts i j), C.b before i j = rowPart C before i := by
      have maps : ∀ j ∈ (Finset.range C.ncol).filter (fun j => C.Counts i j), j / 256 ∈ Finset.range gx := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
        omega
      unfold rowPart
      rw [← Finset.sum_fiberwise_of_maps_to maps]
      refine Finset.sum_congr rfl fun A _ => Finset.sum_congr ?_ fun _ _ => rfl
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨a, b, c, d⟩; exact ⟨⟨a, d⟩, by omega⟩
      · rintro ⟨⟨a, b⟩, c⟩; exact ⟨a, by omega, by omega, b⟩
    rw [e] at f
    exact f
  -- the number in front of the column sums
  have mid : ∀ j < C.ncol, NonNegOrInf (m2 (col_sums + j)) := by
    intro j hj
    by_cases h : InRange row_sums C.nrow (col_sums + j)
    · obtain ⟨q, hq, e⟩ : ∃ q < C.nrow, col_sums + (j : ℤ) = row_sums + q := by
        unfold InRange at h
        exact ⟨(col_sums + j - row_sums).toNat, by omega, by omega⟩
      rw [e]
      exact (rowk.1 q hq).1
    · rw [rowk.2 _ h, old1 _ (Or.inr (inC j hj))]
      exact C_nonneg j hj
  have stageC : ∀ j < C.ncol, ∀ (a : ℕ) (S : ℝ), 0 ≤ S → Up a S (m2 (col_sums + j)) →
      Up (max a 67 + gy) (S + colPart C before j) (m3 (col_sums + j)) := by
    intro j hj a S S0 old
    rw [sum_parts_value M (work + (gx * C.nrow : ℕ)) gy C.ncol col_sums ((C.ncol + 127) / 128) m2 m3 (by omega)
      apartC h3 j hj]
    have f := up_fold M (fun B => m2 (work + (gx * C.nrow : ℕ) + (B * C.ncol + j : ℕ)))
      (fun B => ∑ i ∈ (Finset.range C.nrow).filter
        (fun i => 64 * B ≤ i ∧ i < 64 * (B + 1) ∧ C.Counts i j ∧ ¬ C.Diag i j), C.b before i j)
      67 (List.range gy) (m2 (col_sums + j)) a S (mid j hj) S0 old
      (fun B hB => by rw [partc B (List.mem_range.1 hB) j hj]; exact (sc B (List.mem_range.1 hB) j hj).1)
      (fun B _ => Finset.sum_nonneg fun _ _ => b_nonneg _ _ _ _)
      (fun B hB => by rw [partc B (List.mem_range.1 hB) j hj]; exact uc B (List.mem_range.1 hB) j hj)
    rw [List.length_range, Upward.sum_map_range] at f
    have e : ∑ B ∈ Finset.range gy, ∑ i ∈ (Finset.range C.nrow).filter
          (fun i => 64 * B ≤ i ∧ i < 64 * (B + 1) ∧ C.Counts i j ∧ ¬ C.Diag i j), C.b before i j =
        colPart C before j := by
      have maps : ∀ i ∈ (Finset.range C.nrow).filter (fun i => C.Counts i j ∧ ¬ C.Diag i j),
          i / 64 ∈ Finset.range gy := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
        omega
      unfold colPart
      rw [← Finset.sum_fiberwise_of_maps_to maps]
      refine Finset.sum_congr rfl fun B _ => Finset.sum_congr ?_ fun _ _ => rfl
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨a, b, c, d⟩; exact ⟨⟨a, d⟩, by omega⟩
      · rintro ⟨⟨a, b⟩, c⟩; exact ⟨a, by omega, by omega, b⟩
    rw [e] at f
    exact f
  refine ⟨fun i hi apart_i a S S0 old => ?_, fun j hj apart_j a S S0 old => ?_,
    fun same i hi hi' a S S0 old => ?_⟩
  · rw [sum_parts_ru_kernel.unchanged M _ _ _ _ _ _ _ h3 _ apart_i]
    exact stageR i hi a S S0 old
  · have e : m2 (col_sums + j) = before (col_sums + j) := by
      rw [rowk.2 _ apart_j, old1 _ (Or.inr (inC j hj))]
    exact stageC j hj a S S0 (e.symm ▸ old)
  · have r := stageR i hi a S S0 old
    rw [same] at r ⊢
    exact stageC i hi' _ _ (add_nonneg S0 (rowPart_nonneg _ _ _)) r

/-! ## One call of `abs_sums` in the sweep -/

/-- One run of `fk_abs_sums` as `abs_sums` makes it (`arith/front.py:34-46`) without weights: an `nrow × ncol` block
whose entries that count have the sizes `sizes` (in the sweep the call gives no low words, so this is the size of the
high word), the old sums `oldR`, `oldC`, the new sums `newR`, `newC`. `work` is apart from what is read and from the sums
(`front.py:42-43` makes it new). The code is 0: otherwise `ensure_ok` (`front.py:44`) raises. `ErrorStays` is N2 of the
assumptions page. `vectors` says how the two vectors lie to each other. -/
def Call (M : ArithModel) (nrow ncol : ℕ) (lower : Bool) (sizes : ℕ → ℕ → ℝ)
    (oldR oldC newR newC : ℕ → Float64Val) (vectors : ℤ → ℤ → Prop) : Prop :=
  ∃ (C : SumsCall) (row_sums col_sums work : ℤ) (before after : Memory) (code : ℤ) (refused : Fin 3 → Bool),
    (C.nrow = nrow ∧ C.ncol = ncol ∧ C.lower = lower ∧ C.dshift = 0 ∧ C.row_w = none ∧ C.col_w = none) ∧
    vectors row_sums col_sums ∧
    (∀ a, InRange work ((C.ncol + 255) / 256 * C.nrow + (C.nrow + 63) / 64 * C.ncol) a →
      a ∉ C.Reads ∧ ¬ InRange row_sums C.nrow a ∧ ¬ InRange col_sums C.ncol a) ∧
    (∀ i < nrow, ∀ j < ncol, C.Counts i j → C.b before i j = sizes i j) ∧
    (∀ i < nrow, before (row_sums + i) = oldR i ∧ after (row_sums + i) = newR i) ∧
    (∀ j < ncol, before (col_sums + j) = oldC j ∧ after (col_sums + j) = newC j) ∧
    (after, code, refused) ∈ fk_abs_sums M C row_sums col_sums work before ∧ ErrorStays refused code ∧ code = 0

/-- The call of the diagonal block (`factor.py:266`: `diag = 0`, one vector). Supplier: the wrapper
`arith/front.py:34-46`; in Lean `absSame_kernel` (`SweepLinkAbs.lean`), for a model of it. -/
def KernelSame (M : ArithModel) {k : Kind}
    (call : ℕ → ℕ → (ℕ → ℕ → NumOf k) → (ℕ → Float64Val) → Prog (ℕ → Float64Val)) : Prop :=
  ∀ a b X old, b - a ≤ 512 → (∀ i, NonNegOrInf (old i)) → ∀ new ∈ call a b X old,
    (∀ i, i ∉ Finset.Ico a b → new i = old i) ∧
    Call M (b - a) (b - a) true (fun i j => NumOf.size (X (a + i) (a + j))) (fun i => old (a + i))
      (fun i => old (a + i)) (fun i => new (a + i)) (fun i => new (a + i)) (fun r c => r = c)

/-- The call of a strip of a panel (`factor.py:293`): two parts of vectors that do not overlap. Supplier: the wrapper
`arith/front.py:34-46`; in Lean `absRect_kernel` (`SweepLinkAbs.lean`), for a model of it. -/
def KernelRect (M : ArithModel) {k : Kind}
    (call : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → NumOf k) → (ℕ → Float64Val) → (ℕ → Float64Val) →
      Prog ((ℕ → Float64Val) × (ℕ → Float64Val))) : Prop :=
  ∀ i0 i1 a b X oldR oldC, i1 - i0 ≤ 16384 → b - a ≤ 512 → (∀ i, NonNegOrInf (oldR i)) →
    (∀ j, NonNegOrInf (oldC j)) → ∀ out ∈ call i0 i1 a b X oldR oldC,
    (∀ i, i ∉ Finset.Ico i0 i1 → out.1 i = oldR i) ∧ (∀ j, j ∉ Finset.Ico a b → out.2 j = oldC j) ∧
    Call M (i1 - i0) (b - a) false (fun i j => NumOf.size (X (i0 + i) (a + j))) (fun i => oldR (i0 + i))
      (fun j => oldC (a + j)) (fun i => out.1 (i0 + i)) (fun j => out.2 (a + j))
      (fun r c => ∀ x, InRange r (i1 - i0) x → ¬ InRange c (b - a) x)

/-- The upper side of `AbsSame` (`FactorAux.lean`): the count grows by at most `D`. -/
def AbsSameUp {α : Type} (size : α → ℝ) (D : ℕ)
    (call : ℕ → ℕ → (ℕ → ℕ → α) → (ℕ → Float64Val) → Prog (ℕ → Float64Val)) : Prop :=
  ∀ a b X old, b - a ≤ 512 → (∀ i, NonNegOrInf (old i)) → ∀ new ∈ call a b X old,
    (∀ i, NonNegOrInf (new i)) ∧ (∀ i, i ∉ Finset.Ico a b → new i = old i) ∧
    ∀ i ∈ Finset.Ico a b, ∀ (n : ℕ) (S : ℝ), 0 ≤ S → Up n S (old i) →
      Up (n + D) (S + ∑ j ∈ Finset.Ico a b, size (X (max i j) (min i j))) (new i)

/-- The upper side of `AbsRect`: the counts of the rows grow by at most `Dr`, of the columns by at most `Dc`. -/
def AbsRectUp {α : Type} (size : α → ℝ) (Dr Dc : ℕ)
    (call : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → α) → (ℕ → Float64Val) → (ℕ → Float64Val) →
      Prog ((ℕ → Float64Val) × (ℕ → Float64Val))) : Prop :=
  ∀ i0 i1 a b X oldR oldC, i1 - i0 ≤ 16384 → b - a ≤ 512 → (∀ i, NonNegOrInf (oldR i)) →
    (∀ j, NonNegOrInf (oldC j)) → ∀ out ∈ call i0 i1 a b X oldR oldC,
    (∀ i, NonNegOrInf (out.1 i)) ∧ (∀ j, NonNegOrInf (out.2 j)) ∧
    (∀ i, i ∉ Finset.Ico i0 i1 → out.1 i = oldR i) ∧ (∀ j, j ∉ Finset.Ico a b → out.2 j = oldC j) ∧
    (∀ i ∈ Finset.Ico i0 i1, ∀ (n : ℕ) (S : ℝ), 0 ≤ S → Up n S (oldR i) →
      Up (n + Dr) (S + ∑ j ∈ Finset.Ico a b, size (X i j)) (out.1 i)) ∧
    (∀ j ∈ Finset.Ico a b, ∀ (n : ℕ) (S : ℝ), 0 ≤ S → Up n S (oldC j) →
      Up (n + Dc) (S + ∑ i ∈ Finset.Ico i0 i1, size (X i j)) (out.2 j))

theorem kernelSame_up (M : ArithModel) {k : Kind}
    {call : ℕ → ℕ → (ℕ → ℕ → NumOf k) → (ℕ → Float64Val) → Prog (ℕ → Float64Val)} (h : KernelSame M call) :
    AbsSameUp NumOf.size 75 call := by
  intro a b X old short nn new hnew
  obtain ⟨keep, C, rs, cs, work, before, after, code, refused, ⟨er, ec, el, ed, rw_, cw_⟩, same, wa, sizes,
    R, Cc, out, st, zero⟩ := h a b X old short nn new hnew
  subst same
  have rows : C.nrow < 2 ^ 30 := by omega
  have cols : C.ncol < 2 ^ 30 := by omega
  have shift : C.dshift + C.nrow + 64 ≤ 2 ^ 31 := by omega
  have Rnn : ∀ i < C.nrow, NonNegOrInf (before (rs + i)) := fun i hi => by
    rw [(R i (by omega)).1]; exact nn _
  have Cnn : ∀ j < C.ncol, NonNegOrInf (before (rs + j)) := fun j hj => by
    rw [(Cc j (by omega)).1]; exact nn _
  have one : ∀ p : Option ℤ, p = none → ∀ i, NonNegOrInf (weight before p i) := by
    intro p h i
    rw [h]
    exact nonNegOrInf_one
  have con := fk_abs_sums.contract M C rs rs work before after code refused rows cols shift
    (fun i _ => one _ rw_ i) (fun j _ => one _ cw_ j) Rnn Cnn wa out
  have up := (fk_abs_sums.upper M C rs rs work before after code refused rows cols shift rw_ cw_ Rnn Cnn wa out st
    zero).2.2 rfl
  refine ⟨fun i => ?_, keep, fun i hi n S S0 old_up => ?_⟩
  · by_cases hi : i ∈ Finset.Ico a b
    · rw [Finset.mem_Ico] at hi
      have h : NonNegOrInf (after (rs + (i - a : ℕ))) := ((con.2.2.2 st zero).2.1 (i - a) (by omega)).1
      have e : after (rs + (i - a : ℕ)) = new (a + (i - a)) := (Cc (i - a) (by omega)).2
      rw [e, show a + (i - a) = i by omega] at h
      exact h
    · rw [keep i hi]; exact nn i
  · rw [Finset.mem_Ico] at hi
    obtain ⟨i', rfl⟩ : ∃ i', i = a + i' := ⟨i - a, by omega⟩
    have hi' : i' < b - a := by omega
    have r := up i' (by omega) (by omega) n S S0 (by rw [(R i' hi').1]; exact old_up)
    rw [(R i' hi').2] at r
    have e : rowPart C before i' + colPart C before i' =
        ∑ j ∈ Finset.Ico a b, NumOf.size (X (max (a + i') j) (min (a + i') j)) := by
      rw [Finset.sum_Ico_eq_sum_range]
      unfold rowPart colPart
      rw [er, ec, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have c1 : C.Counts i' j ↔ j ≤ i' := by
        unfold SumsCall.Counts
        rw [el, ed]
        simp
      have c2 : C.Counts j i' ∧ ¬ C.Diag j i' ↔ i' < j := by
        unfold SumsCall.Counts SumsCall.Diag
        rw [el, ed]
        simp
        omega
      by_cases hle : j ≤ i'
      · rw [if_pos (c1.2 hle), if_neg (fun h => absurd (c2.1 h) (by omega)), add_zero,
          sizes i' hi' j hj (c1.2 hle), max_eq_left (by omega : a + j ≤ a + i'),
          min_eq_right (by omega : a + j ≤ a + i')]
      · have lt : i' < j := by omega
        rw [if_neg (fun h => hle (c1.1 h)), if_pos (c2.2 lt), zero_add, sizes j hj i' hi' (c2.2 lt).1,
          max_eq_right (by omega : a + i' ≤ a + j), min_eq_left (by omega : a + i' ≤ a + j)]
    rw [add_assoc, e] at r
    refine up_of_le r (by omega) (add_nonneg S0 (Finset.sum_nonneg fun _ _ => NumOf.size_nonneg _)) le_rfl

theorem kernelRect_up (M : ArithModel) {k : Kind}
    {call : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → NumOf k) → (ℕ → Float64Val) → (ℕ → Float64Val) →
      Prog ((ℕ → Float64Val) × (ℕ → Float64Val))} (h : KernelRect M call) :
    AbsRectUp NumOf.size 18 323 call := by
  intro i0 i1 a b X oldR oldC few short nnR nnC out hout
  obtain ⟨keepR, keepC, C, rs, cs, work, before, after, code, refused, ⟨er, ec, el, ed, rw_, cw_⟩, apartv, wa,
    sizes, R, Cc, run_, st, zero⟩ := h i0 i1 a b X oldR oldC few short nnR nnC out hout
  have rows : C.nrow < 2 ^ 30 := by omega
  have cols : C.ncol < 2 ^ 30 := by omega
  have shift : C.dshift + C.nrow + 64 ≤ 2 ^ 31 := by omega
  have Rnn : ∀ i < C.nrow, NonNegOrInf (before (rs + i)) := fun i hi => by
    rw [(R i (by omega)).1]; exact nnR _
  have Cnn : ∀ j < C.ncol, NonNegOrInf (before (cs + j)) := fun j hj => by
    rw [(Cc j (by omega)).1]; exact nnC _
  have one : ∀ p : Option ℤ, p = none → ∀ i, NonNegOrInf (weight before p i) := by
    intro p h i
    rw [h]
    exact nonNegOrInf_one
  have con := fk_abs_sums.contract M C rs cs work before after code refused rows cols shift
    (fun i _ => one _ rw_ i) (fun j _ => one _ cw_ j) Rnn Cnn wa run_
  have up := fk_abs_sums.upper M C rs cs work before after code refused rows cols shift rw_ cw_ Rnn Cnn wa run_ st
    zero
  have inR : ∀ i < i1 - i0, InRange rs (i1 - i0) (rs + i) := fun i hi => by unfold InRange; omega
  have inC : ∀ j < b - a, InRange cs (b - a) (cs + j) := fun j hj => by unfold InRange; omega
  have counts : ∀ i j, C.Counts i j := fun i j h => by rw [el] at h; exact absurd h (by simp)
  have diag : ∀ i j, ¬ C.Diag i j := fun i j h => by
    have := h.1
    rw [el] at this
    exact absurd this (by simp)
  refine ⟨fun i => ?_, fun j => ?_, keepR, keepC, fun i hi n S S0 old_up => ?_, fun j hj n S S0 old_up => ?_⟩
  · by_cases hi : i ∈ Finset.Ico i0 i1
    · rw [Finset.mem_Ico] at hi
      have h : NonNegOrInf (after (rs + (i - i0 : ℕ))) := ((con.2.2.2 st zero).1 (i - i0) (by omega)).1
      have e : after (rs + (i - i0 : ℕ)) = out.1 (i0 + (i - i0)) := (R (i - i0) (by omega)).2
      rw [e, show i0 + (i - i0) = i by omega] at h
      exact h
    · rw [keepR i hi]; exact nnR i
  · by_cases hj : j ∈ Finset.Ico a b
    · rw [Finset.mem_Ico] at hj
      have h : NonNegOrInf (after (cs + (j - a : ℕ))) := ((con.2.2.2 st zero).2.1 (j - a) (by omega)).1
      have e : after (cs + (j - a : ℕ)) = out.2 (a + (j - a)) := (Cc (j - a) (by omega)).2
      rw [e, show a + (j - a) = j by omega] at h
      exact h
    · rw [keepC j hj]; exact nnC j
  · rw [Finset.mem_Ico] at hi
    obtain ⟨i', rfl⟩ : ∃ i', i = i0 + i' := ⟨i - i0, by omega⟩
    have hi' : i' < i1 - i0 := by omega
    have apart_i : ¬ InRange cs C.ncol (rs + i') := by
      rw [ec]; exact apartv _ (inR i' hi')
    have r := up.1 i' (by omega) apart_i n S S0 (by rw [(R i' hi').1]; exact old_up)
    rw [(R i' hi').2] at r
    have e : rowPart C before i' = ∑ j ∈ Finset.Ico a b, NumOf.size (X (i0 + i') j) := by
      rw [Finset.sum_Ico_eq_sum_range]
      unfold rowPart
      rw [ec, Finset.filter_true_of_mem (fun j _ => counts i' j)]
      refine Finset.sum_congr rfl fun j hj => ?_
      exact sizes i' hi' j (Finset.mem_range.1 hj) (counts _ _)
    rw [e] at r
    refine up_of_le r (by omega) (add_nonneg S0 (Finset.sum_nonneg fun _ _ => NumOf.size_nonneg _)) le_rfl
  · rw [Finset.mem_Ico] at hj
    obtain ⟨j', rfl⟩ : ∃ j', j = a + j' := ⟨j - a, by omega⟩
    have hj' : j' < b - a := by omega
    have apart_j : ¬ InRange rs C.nrow (cs + j') := by
      rw [er]; exact fun h => apartv _ h (inC j' hj')
    have r := up.2.1 j' (by omega) apart_j n S S0 (by rw [(Cc j' hj').1]; exact old_up)
    rw [(Cc j' hj').2] at r
    have e : colPart C before j' = ∑ i ∈ Finset.Ico i0 i1, NumOf.size (X i (a + j')) := by
      rw [Finset.sum_Ico_eq_sum_range]
      unfold colPart
      rw [er, Finset.filter_true_of_mem (fun i _ => ⟨counts i j', diag i j'⟩)]
      refine Finset.sum_congr rfl fun i hi => ?_
      exact sizes i (Finset.mem_range.1 hi) j' hj' (counts _ _)
    rw [e] at r
    refine up_of_le r (by omega) (add_nonneg S0 (Finset.sum_nonneg fun _ _ => NumOf.size_nonneg _)) le_rfl

/-! ## The exact sums of the sweep -/

/-- The exact sum of the sizes of the high words at the places of `Q` that `sel` picks. -/
noncomputable def gain {k : Kind} (Q : Finset (ℕ × ℕ)) (sel : ℕ × ℕ → Prop) [DecidablePred sel]
    (W : ℕ × ℕ → PairOf k) : ℝ := ∑ p ∈ Q.filter sel, NumOf.size (W p).hi

lemma gain_nonneg {k : Kind} (Q : Finset (ℕ × ℕ)) (sel : ℕ × ℕ → Prop) [DecidablePred sel]
    (W : ℕ × ℕ → PairOf k) : 0 ≤ gain Q sel W := Finset.sum_nonneg fun _ _ => NumOf.size_nonneg _

lemma gain_congr {k : Kind} (Q : Finset (ℕ × ℕ)) (sel : ℕ × ℕ → Prop) [DecidablePred sel]
    {W W' : ℕ × ℕ → PairOf k} (h : ∀ p ∈ Q, W p = W' p) : gain Q sel W = gain Q sel W' :=
  Finset.sum_congr rfl fun p hp => by rw [h p (Finset.mem_filter.1 hp).1]

lemma gain_union {k : Kind} (Q R : Finset (ℕ × ℕ)) (d : Disjoint Q R) (sel : ℕ × ℕ → Prop) [DecidablePred sel]
    (W : ℕ × ℕ → PairOf k) : gain (Q ∪ R) sel W = gain Q sel W + gain R sel W := by
  unfold gain
  rw [Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter d)]

lemma mem_rect {a b i0 i1 : ℕ} {p : ℕ × ℕ} :
    p ∈ arith.front.places a b i0 i1 false ↔ (i0 ≤ p.1 ∧ p.1 < i1) ∧ a ≤ p.2 ∧ p.2 < b := by
  rw [arith.front.mem_places]
  simp only [Bool.false_eq_true, if_false]
  omega

lemma gain_rect {k : Kind} (a b i0 i1 : ℕ) (sel : ℕ × ℕ → Prop) [DecidablePred sel] (W : ℕ × ℕ → PairOf k) :
    gain (arith.front.places a b i0 i1 false) sel W =
      ∑ i ∈ Finset.Ico i0 i1, ∑ j ∈ Finset.Ico a b, if sel (i, j) then NumOf.size (W (i, j)).hi else 0 := by
  have e : arith.front.places a b i0 i1 false = Finset.Ico i0 i1 ×ˢ Finset.Ico a b := by
    ext p
    rw [mem_rect, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico]
  unfold gain
  rw [e, Finset.sum_filter, Finset.sum_product]

lemma gain_rows {k : Kind} (a b i0 i1 x : ℕ) (W : ℕ × ℕ → PairOf k) :
    gain (arith.front.places a b i0 i1 false) (fun p => p.1 = x) W =
      if x ∈ Finset.Ico i0 i1 then ∑ j ∈ Finset.Ico a b, NumOf.size (W (x, j)).hi else 0 := by
  rw [gain_rect]
  have e : ∀ i, (∑ j ∈ Finset.Ico a b, if i = x then NumOf.size (W (i, j)).hi else 0) =
      if i = x then ∑ j ∈ Finset.Ico a b, NumOf.size (W (i, j)).hi else 0 := fun i => by
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_ite_eq']

lemma gain_cols {k : Kind} (a b i0 i1 y : ℕ) (W : ℕ × ℕ → PairOf k) :
    gain (arith.front.places a b i0 i1 false) (fun p => p.2 = y) W =
      if y ∈ Finset.Ico a b then ∑ i ∈ Finset.Ico i0 i1, NumOf.size (W (i, y)).hi else 0 := by
  rw [gain_rect, Finset.sum_comm]
  have e : ∀ j, (∑ i ∈ Finset.Ico i0 i1, if j = y then NumOf.size (W (i, j)).hi else 0) =
      if j = y then ∑ i ∈ Finset.Ico i0 i1, NumOf.size (W (i, j)).hi else 0 := fun j => by
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_ite_eq']

lemma gain_both {k : Kind} (a b i0 i1 x : ℕ) (below : b ≤ i0) (W : ℕ × ℕ → PairOf k) :
    gain (arith.front.places a b i0 i1 false) (fun p => p.1 = x ∨ p.2 = x) W =
      gain (arith.front.places a b i0 i1 false) (fun p => p.1 = x) W +
        gain (arith.front.places a b i0 i1 false) (fun p => p.2 = x) W := by
  unfold gain
  rw [Finset.filter_or, Finset.sum_union]
  rw [Finset.disjoint_filter]
  intro p hp h1 h2
  rw [mem_rect] at hp
  omega

/-- The diagonal block: the places of row and column `x` are the places `(max x j, min x j)`. -/
lemma gain_tri {k : Kind} (a b x : ℕ) (W : ℕ × ℕ → PairOf k) :
    gain (arith.front.places a b a b true) (fun p => p.1 = x ∨ p.2 = x) W =
      if x ∈ Finset.Ico a b then ∑ j ∈ Finset.Ico a b, NumOf.size (W (max x j, min x j)).hi else 0 := by
  unfold gain
  split_ifs with hx
  · rw [Finset.mem_Ico] at hx
    symm
    refine Finset.sum_nbij' (fun j => (max x j, min x j)) (fun p => if p.1 = x then p.2 else p.1) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Ico] at hj
      rw [Finset.mem_filter, arith.front.mem_places]
      simp only [if_true]
      omega
    · intro p hp
      rw [Finset.mem_filter, arith.front.mem_places] at hp
      simp only [if_true] at hp
      rw [Finset.mem_Ico]
      split_ifs <;> omega
    · intro j _
      dsimp only
      split_ifs <;> omega
    · intro p hp
      rw [Finset.mem_filter, arith.front.mem_places] at hp
      simp only [if_true] at hp
      refine Prod.ext ?_ ?_ <;> dsimp only <;> split_ifs <;> omega
    · intro j _
      rfl
  · rw [Finset.sum_eq_zero]
    intro p hp
    rw [Finset.mem_filter, arith.front.mem_places] at hp
    simp only [if_true] at hp
    rw [Finset.mem_Ico] at hx
    omega

/-! ## The strips of a panel -/

/-- What a run of strips does to the sums. `L`: the number of strips; `R x`: the number of them that hold row `x`;
`G sel`: the exact amount. -/
structure PanelUp {k : Kind} (first : Bool) (a b L : ℕ) (R : ℕ → ℕ) (G : (sel : ℕ × ℕ → Prop) → [DecidablePred sel] → ℝ)
    (s t : DenseState k) : Prop where
  start : SumsStart t
  d : first = true → t.rB = s.rB ∧ t.rC = s.rC ∧ ∀ (x n : ℕ) (S : ℝ), 0 ≤ S → Up n S (s.rD x) →
    Up (n + L * 323) (S + G (fun p => p.1 = x ∨ p.2 = x)) (t.rD x)
  r : first = false → t.rD = s.rD ∧ (∀ y, y ∉ Finset.Ico a b → t.rC y = s.rC y) ∧
    (∀ (x n : ℕ) (S : ℝ), 0 ≤ S → Up n S (s.rB x) → Up (n + R x * 18) (S + G (fun p => p.1 = x)) (t.rB x)) ∧
    (∀ (y n : ℕ) (S : ℝ), 0 ≤ S → Up n S (s.rC y) → Up (n + L * 323) (S + G (fun p => p.2 = y)) (t.rC y))

variable {k : Kind} (sub : ℂ → PairOf k → Prog (PairOf k))
  (absSame : ℕ → ℕ → (ℕ → ℕ → NumOf k) → (ℕ → Float64Val) → Prog (ℕ → Float64Val))
  (absRect : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → NumOf k) → (ℕ → Float64Val) → (ℕ → Float64Val) →
    Prog ((ℕ → Float64Val) × (ℕ → Float64Val)))
  (quant : ℕ → ℕ → ℕ → ℕ → Prog ((ℕ → ℕ → ℂ) × (ℕ → Float64Val)))

private lemma strip_up (hrect : AbsRectUp NumOf.size 18 323 absRect) (first : Bool) (G : ℕ → ℕ → ℂ) (neg : ℕ → Bool)
    (a b i0 i1 : ℕ) (short : b - a ≤ 512) (few : i1 - i0 ≤ 16384) (below : first = true → b ≤ i0)
    (s t : DenseState k) (start : SumsStart s) (out : t ∈ dense_strip sub absRect quant first G neg a b i0 i1 s) :
    (∀ p, p ∉ arith.front.places a b i0 i1 false → t.work p = s.work p) ∧
    PanelUp first a b 1 (fun x => if x ∈ Finset.Ico i0 i1 then 1 else 0)
      (fun sel _ => gain (arith.front.places a b i0 i1 false) sel t.work) s t := by
  unfold dense_strip at out
  obtain ⟨q, -, W, hW, r, hr, e⟩ := out
  obtain rfl := Prog.mem_pure.1 e
  have same : ∀ p, p ∉ arith.front.places a b i0 i1 false → W p = s.work p := by
    intro p hp
    have m := hW p
    dsimp only at m
    rw [if_neg hp] at m
    exact Prog.mem_pure.1 m
  refine ⟨same, ?_⟩
  obtain ⟨sD, sB, sC⟩ := start
  have nnR : ∀ i, NonNegOrInf ((if first then s.rD else s.rB) i) := by
    cases first
    · exact sB
    · exact sD
  have nnC : ∀ i, NonNegOrInf ((if first then s.rD else s.rC) i) := by
    cases first
    · exact sC
    · exact sD
  obtain ⟨n1, n2, k1, k2, u1, u2⟩ := hrect i0 i1 a b _ _ _ few short nnR nnC r hr
  cases first
  · refine ⟨⟨sD, n1, n2⟩, fun h => absurd h (by simp), fun _ => ⟨rfl, k2, ?_, ?_⟩⟩
    · intro x n S S0 old
      change Up (n + (if x ∈ Finset.Ico i0 i1 then 1 else 0) * 18)
        (S + gain (arith.front.places a b i0 i1 false) (fun p => p.1 = x) W) (r.1 x)
      rw [gain_rows]
      by_cases hx : x ∈ Finset.Ico i0 i1
      · rw [if_pos hx, if_pos hx, one_mul]
        exact u1 x hx n S S0 old
      · rw [if_neg hx, if_neg hx, k1 x hx, zero_mul, add_zero, add_zero]
        exact old
    · intro y n S S0 old
      change Up (n + 1 * 323) (S + gain (arith.front.places a b i0 i1 false) (fun p => p.2 = y) W) (r.2 y)
      rw [gain_cols, one_mul]
      split_ifs with hy
      · exact u2 y hy n S S0 old
      · rw [k2 y hy, add_zero]
        exact up_of_le old (by omega) S0 le_rfl
  · have bi := below rfl
    refine ⟨⟨fun i => ?_, sB, sC⟩, fun _ => ⟨rfl, rfl, ?_⟩, fun h => absurd h (by simp)⟩
    · change NonNegOrInf (if i ∈ Finset.Ico i0 i1 then r.1 i else r.2 i)
      split_ifs
      · exact n1 i
      · exact n2 i
    · intro x n S S0 old
      change Up (n + 1 * 323) (S + gain (arith.front.places a b i0 i1 false) (fun p => p.1 = x ∨ p.2 = x) W)
        (if x ∈ Finset.Ico i0 i1 then r.1 x else r.2 x)
      rw [gain_both a b i0 i1 x bi, gain_rows, gain_cols, one_mul]
      by_cases hx : x ∈ Finset.Ico i0 i1
      · have hy : x ∉ Finset.Ico a b := by
          rw [Finset.mem_Ico] at hx ⊢
          omega
        rw [if_pos hx, if_pos hx, if_neg hy, add_zero]
        exact up_of_le (u1 x hx n S S0 old) (by omega)
          (add_nonneg S0 (Finset.sum_nonneg fun _ _ => NumOf.size_nonneg _)) le_rfl
      · rw [if_neg hx, if_neg hx, zero_add]
        by_cases hy : x ∈ Finset.Ico a b
        · rw [if_pos hy]
          exact u2 x hy n S S0 old
        · have e : r.2 x = s.rD x := k2 x hy
          rw [if_neg hy, add_zero, e]
          exact up_of_le old (by omega) S0 le_rfl

private lemma strips_up (hrect : AbsRectUp NumOf.size 18 323 absRect) (first : Bool) (G : ℕ → ℕ → ℂ)
    (neg : ℕ → Bool) (a b : ℕ) (short : b - a ≤ 512) :
    ∀ (l : List (ℕ × ℕ)), l.Pairwise (fun q r => q.2 ≤ r.1) → (∀ q ∈ l, q.2 - q.1 ≤ 16384) →
      (first = true → ∀ q ∈ l, b ≤ q.1) → ∀ (s t : DenseState k), SumsStart s →
      t ∈ l.foldlM (fun s q => dense_strip sub absRect quant first G neg a b q.1 q.2 s) s →
      (∀ p, (∀ q ∈ l, p ∉ arith.front.places a b q.1 q.2 false) → t.work p = s.work p) ∧
      PanelUp first a b l.length (fun x => l.countP fun q => decide (x ∈ Finset.Ico q.1 q.2))
        (fun sel _ => (l.map fun q => gain (arith.front.places a b q.1 q.2 false) sel t.work).sum) s t := by
  intro l
  induction l with
  | nil =>
    intro _ _ _ s t start out
    obtain rfl : t = s := Prog.mem_pure.1 out
    refine ⟨fun _ _ => rfl, start, fun _ => ⟨rfl, rfl, fun x n S _ old => ?_⟩,
      fun _ => ⟨rfl, fun _ _ => rfl, fun x n S _ old => ?_, fun y n S _ old => ?_⟩⟩
    all_goals simpa using old
  | cons q l ih =>
    intro pw few below s t start out
    rw [List.foldlM_cons] at out
    obtain ⟨s1, h1, h2⟩ := Prog.mem_bind.1 out
    obtain ⟨pq, pl⟩ := List.pairwise_cons.1 pw
    obtain ⟨keep1, P1⟩ := strip_up sub absRect quant hrect first G neg a b q.1 q.2 short
      (few q List.mem_cons_self) (fun h => below h q List.mem_cons_self) s s1 start h1
    obtain ⟨keep2, P2⟩ := ih pl (fun r hr => few r (List.mem_cons_of_mem _ hr))
      (fun h r hr => below h r (List.mem_cons_of_mem _ hr)) s1 t P1.start h2
    have old_q : ∀ p ∈ arith.front.places a b q.1 q.2 false, s1.work p = t.work p := by
      intro p hp
      refine (keep2 p fun r hr h => ?_).symm
      rw [mem_rect] at hp h
      have := pq r hr
      omega
    have eq : ∀ (sel : ℕ × ℕ → Prop) [DecidablePred sel],
        gain (arith.front.places a b q.1 q.2 false) sel s1.work =
          gain (arith.front.places a b q.1 q.2 false) sel t.work := fun sel _ => gain_congr _ _ old_q
    have split : ∀ (S : ℝ) (sel : ℕ × ℕ → Prop) [DecidablePred sel],
        S + gain (arith.front.places a b q.1 q.2 false) sel s1.work +
          (l.map fun q => gain (arith.front.places a b q.1 q.2 false) sel t.work).sum =
        S + ((q :: l).map fun q => gain (arith.front.places a b q.1 q.2 false) sel t.work).sum := by
      intro S sel _
      rw [eq sel, List.map_cons, List.sum_cons, add_assoc]
    have len : ∀ n c : ℕ, n + 1 * c + l.length * c = n + (q :: l).length * c := by
      intro n c
      rw [List.length_cons]
      ring
    have cnt : ∀ n x : ℕ, n + (if x ∈ Finset.Ico q.1 q.2 then 1 else 0) * 18 +
          l.countP (fun q => decide (x ∈ Finset.Ico q.1 q.2)) * 18 =
        n + (q :: l).countP (fun q => decide (x ∈ Finset.Ico q.1 q.2)) * 18 := by
      intro n x
      rw [List.countP_cons]
      simp only [decide_eq_true_eq]
      ring
    refine ⟨fun p hp => ?_, P2.start, fun h => ?_, fun h => ?_⟩
    · rw [keep2 p fun r hr => hp r (List.mem_cons_of_mem _ hr), keep1 p (hp q List.mem_cons_self)]
    · obtain ⟨eB1, eC1, u1⟩ := P1.d h
      obtain ⟨eB2, eC2, u2⟩ := P2.d h
      refine ⟨eB2.trans eB1, eC2.trans eC1, fun x n S S0 old => ?_⟩
      have r := u2 x _ _ (add_nonneg S0 (gain_nonneg _ _ _)) (u1 x n S S0 old)
      rw [split S, len] at r
      exact r
    · obtain ⟨eD1, kC1, uB1, uC1⟩ := P1.r h
      obtain ⟨eD2, kC2, uB2, uC2⟩ := P2.r h
      refine ⟨eD2.trans eD1, fun y hy => (kC2 y hy).trans (kC1 y hy), fun x n S S0 old => ?_,
        fun y n S S0 old => ?_⟩
      · have r := uB2 x _ _ (add_nonneg S0 (gain_nonneg _ _ _)) (uB1 x n S S0 old)
        rw [split S, cnt] at r
        exact r
      · have r := uC2 y _ _ (add_nonneg S0 (gain_nonneg _ _ _)) (uC1 y n S S0 old)
        rw [split S, len] at r
        exact r

/-- A row lies in at most one of the strips. -/
private lemma count_le_one (x : ℕ) : ∀ (l : List (ℕ × ℕ)), l.Pairwise (fun q r => q.2 ≤ r.1) →
    l.countP (fun q => decide (x ∈ Finset.Ico q.1 q.2)) ≤ 1 := by
  intro l
  induction l with
  | nil => simp
  | cons q l ih =>
    intro pw
    obtain ⟨pq, pl⟩ := List.pairwise_cons.1 pw
    rw [List.countP_cons]
    simp only [decide_eq_true_eq]
    split_ifs with hx
    · have z : l.countP (fun q => decide (x ∈ Finset.Ico q.1 q.2)) = 0 := by
        rw [List.countP_eq_zero]
        intro r hr h
        rw [decide_eq_true_eq, Finset.mem_Ico] at h
        rw [Finset.mem_Ico] at hx
        have := pq r hr
        omega
      omega
    · have := ih pl
      omega

private lemma chain_sum_real (f : ℕ → ℝ) : ∀ {l : List (ℕ × ℕ)} {lo hi}, NSOrbit.LapRnd121Sums.Chain l lo hi →
    (l.map fun q => ∑ c ∈ Finset.Ico q.1 q.2, f c).sum = ∑ c ∈ Finset.Ico lo hi, f c
  | [], lo, hi, h => by
    have : lo = hi := h
    simp [this]
  | b :: l, lo, hi, ⟨e, le, rest⟩ => by
    rw [List.map_cons, List.sum_cons, chain_sum_real f rest, ← e,
      Finset.sum_Ico_consecutive _ (e ▸ le) (NSOrbit.LapRnd121Sums.chain_le rest)]

/-- `_Sweep.panel` for the rows `[i0, m)`, with `P = ⌈(m - i0)/16384⌉` strips. A row is in one strip: its count grows by
at most 18. A column is in all of them: its count grows by at most `323 P`. -/
private lemma panel_up (hrect : AbsRectUp NumOf.size 18 323 absRect) (first : Bool) (G : ℕ → ℕ → ℂ)
    (neg : ℕ → Bool) (i0 m a b : ℕ) (short : b - a ≤ 512) (im : i0 ≤ m) (below : first = true → b ≤ i0)
    (s t : DenseState k) (start : SumsStart s)
    (out : t ∈ _Sweep.panel sub absRect quant first G neg i0 m a b s) :
    (∀ p, p ∉ arith.front.places a b i0 m false → t.work p = s.work p) ∧
    ∃ R : ℕ → ℕ, (∀ x, R x ≤ 1) ∧ PanelUp first a b (ceilDiv (m - i0) 16384) R
      (fun sel _ => gain (arith.front.places a b i0 m false) sel t.work) s t := by
  unfold _Sweep.panel at out
  have rc : ROW_CHUNK = 16384 := rfl
  rw [rc] at out
  have mem : ∀ q ∈ cutRange i0 m 16384, i0 ≤ q.1 ∧ q.2 ≤ m ∧ q.2 - q.1 ≤ 16384 := by
    intro q hq
    unfold cutRange at hq
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hq
    dsimp only
    omega
  have pw : (cutRange i0 m 16384).Pairwise fun q r => q.2 ≤ r.1 := by
    unfold cutRange
    rw [List.pairwise_map]
    refine List.pairwise_lt_range.imp fun {c c'} h => ?_
    dsimp only
    have : (c + 1) * 16384 ≤ c' * 16384 := Nat.mul_le_mul_right _ h
    omega
  have len : (cutRange i0 m 16384).length = ceilDiv (m - i0) 16384 := by
    unfold cutRange
    rw [List.length_map, List.length_range]
  obtain ⟨keep, P⟩ := strips_up sub absRect quant hrect first G neg a b short _ pw (fun q hq => (mem q hq).2.2)
    (fun h q hq => (below h).trans (mem q hq).1) s t start out
  have total : ∀ (sel : ℕ × ℕ → Prop) [DecidablePred sel],
      ((cutRange i0 m 16384).map fun q => gain (arith.front.places a b q.1 q.2 false) sel t.work).sum =
        gain (arith.front.places a b i0 m false) sel t.work := by
    intro sel _
    simp only [gain_rect]
    exact chain_sum_real (fun i => ∑ j ∈ Finset.Ico a b, if sel (i, j) then NumOf.size (t.work (i, j)).hi else 0)
      (NSOrbit.LapRnd121Sums.cutRange_chain i0 m 16384 (by norm_num) im)
  refine ⟨fun p hp => keep p fun q hq h => hp ?_, _, fun x => count_le_one x _ pw, P.start, fun h => ?_,
    fun h => ?_⟩
  · rw [mem_rect] at h ⊢
    have := mem q hq
    omega
  · have r := P.d h
    simp only [total, len] at r
    exact r
  · have r := P.r h
    simp only [total, len] at r
    exact r

/-! ## The diagonal block and the leaves -/

private lemma diagonal_up (hsame : AbsSameUp NumOf.size 75 absSame) (a b : ℕ) (short : b - a ≤ 512)
    (s t : DenseState k) (start : SumsStart s) (out : t ∈ _Sweep.diagonal sub absSame quant a b s) :
    SumsStart t ∧ t.rB = s.rB ∧ t.rC = s.rC ∧ (∀ p, p ∉ arith.front.places a b a b true → t.work p = s.work p) ∧
    ∀ (x n : ℕ) (S : ℝ), 0 ≤ S → Up n S (s.rD x) →
      Up (n + 75) (S + gain (arith.front.places a b a b true) (fun p => p.1 = x ∨ p.2 = x) t.work) (t.rD x) := by
  unfold _Sweep.diagonal at out
  obtain ⟨n_neg, -, q, -, W, hW, rD, hr, e⟩ := out
  obtain rfl := Prog.mem_pure.1 e
  obtain ⟨sD, sB, sC⟩ := start
  obtain ⟨nn, keep, up⟩ := hsame a b _ _ short sD rD hr
  refine ⟨⟨nn, sB, sC⟩, rfl, rfl, fun p hp => ?_, fun x n S S0 old => ?_⟩
  · have m := hW p
    dsimp only at m
    rw [if_neg hp] at m
    exact Prog.mem_pure.1 m
  · change Up (n + 75) (S + gain (arith.front.places a b a b true) (fun p => p.1 = x ∨ p.2 = x) W) (rD x)
    rw [gain_tri]
    split_ifs with hx
    · exact up x hx n S S0 old
    · rw [keep x hx, add_zero]
      exact up_of_le old (by omega) S0 le_rfl

/-- A leaf of the first pass: the count of `rD` grows by at most `75 + 323 P`, `P` the number of strips below the
block. -/
theorem dense_leaf_up (hsame : AbsSameUp NumOf.size 75 absSame) (hrect : AbsRectUp NumOf.size 18 323 absRect)
    (m a b : ℕ) (short : b - a ≤ 512) (bm : b ≤ m) (s t : DenseState k) (start : SumsStart s)
    (out : t ∈ dense_leaf sub absSame absRect quant m a b s) :
    SumsStart t ∧ (∀ p, p ∉ arith.front.places a b 0 m true → t.work p = s.work p) ∧
    ∀ (x n : ℕ) (S : ℝ), 0 ≤ S → Up n S (s.rD x) →
      Up (n + (75 + ceilDiv (m - b) 16384 * 323))
        (S + gain (arith.front.places a b 0 m true) (fun p => p.1 = x ∨ p.2 = x) t.work) (t.rD x) := by
  unfold dense_leaf at out
  obtain ⟨d, hd, v, hv, e⟩ := out
  obtain rfl := Prog.mem_pure.1 e
  obtain ⟨dstart, -, -, dkeep, dup⟩ := diagonal_up sub absSame quant hsame a b short s d start hd
  have panel : (∀ p, p ∉ arith.front.places a b b m false → v.work p = d.work p) ∧
      ∃ R : ℕ → ℕ, (∀ x, R x ≤ 1) ∧ PanelUp true a b (ceilDiv (m - b) 16384) R
        (fun sel _ => gain (arith.front.places a b b m false) sel v.work) d v := by
    by_cases h : b < m
    · rw [if_pos h] at hv
      exact panel_up sub absRect quant hrect true d.F d.neg b m a b short bm (fun _ => le_rfl) d v dstart hv
    · rw [if_neg h] at hv
      obtain rfl : v = d := Prog.mem_pure.1 hv
      have mb : m - b = 0 := by omega
      have z : ceilDiv (m - b) 16384 = 0 := by rw [mb]; rfl
      have empty : arith.front.places a b b m false = ∅ := by
        ext p
        rw [mem_rect]
        simp only [Finset.notMem_empty, iff_false]
        omega
      refine ⟨fun _ _ => rfl, fun _ => 0, fun _ => Nat.zero_le 1, dstart, fun _ => ⟨rfl, rfl, fun x n S _ old => ?_⟩,
        fun h => absurd h (by simp)⟩
      rw [z, empty]
      simpa [gain] using old
  obtain ⟨vkeep, _, -, P⟩ := panel
  have union : arith.front.places a b 0 m true =
      arith.front.places a b a b true ∪ arith.front.places a b b m false := by
    ext p
    rw [Finset.mem_union, arith.front.mem_places, arith.front.mem_places, mem_rect]
    simp only [if_true]
    omega
  have disj : Disjoint (arith.front.places a b a b true) (arith.front.places a b b m false) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    rw [arith.front.mem_places] at hp
    rw [mem_rect] at hq
    omega
  have first_part : ∀ (sel : ℕ × ℕ → Prop) [DecidablePred sel],
      gain (arith.front.places a b a b true) sel v.work = gain (arith.front.places a b a b true) sel d.work :=
    fun sel _ => gain_congr _ _ fun p hp => vkeep p (Finset.disjoint_left.1 disj hp)
  refine ⟨P.start, fun p hp => ?_, fun x n S S0 old => ?_⟩
  · rw [union, Finset.mem_union, not_or] at hp
    exact (vkeep p hp.2).trans (dkeep p hp.1)
  · obtain ⟨-, -, u⟩ := P.d rfl
    have r := u x _ _ (add_nonneg S0 (gain_nonneg _ _ _)) (dup x n S S0 old)
    change Up (n + (75 + ceilDiv (m - b) 16384 * 323))
      (S + gain (arith.front.places a b 0 m true) (fun p => p.1 = x ∨ p.2 = x) v.work) (v.rD x)
    rw [union, gain_union _ _ disj, first_part, ← add_assoc, ← add_assoc]
    exact r

/-- A leaf of the second pass, `P = ⌈m/16384⌉`: the count of `rB` grows by at most 18 in each row, that of `rC` by at
most `323 P` (only in the columns of the block). -/
theorem dense_leaf_rest_up (hrect : AbsRectUp NumOf.size 18 323 absRect) (G0 : ℕ → ℕ → ℂ) (neg0 : ℕ → Bool)
    (m a b : ℕ) (short : b - a ≤ 512) (s t : DenseState k) (start : SumsStart s)
    (out : t ∈ dense_leaf_rest sub absRect quant G0 neg0 m a b s) :
    (∀ p, p ∉ arith.front.places a b 0 m false → t.work p = s.work p) ∧
    ∃ R : ℕ → ℕ, (∀ x, R x ≤ 1) ∧ PanelUp false a b (ceilDiv m 16384) R
      (fun sel _ => gain (arith.front.places a b 0 m false) sel t.work) s t := by
  unfold dense_leaf_rest at out
  obtain ⟨v, hv, e⟩ := out
  obtain rfl := Prog.mem_pure.1 e
  have h := panel_up sub absRect quant hrect false G0 neg0 0 m a b short (Nat.zero_le _) (fun h => absurd h (by simp))
    { s with neg := neg0, F := fun i c => if c ∈ Finset.Ico a b then 0 else s.F i c } v start hv
  rw [Nat.sub_zero] at h
  obtain ⟨keep, R, R1, P⟩ := h
  exact ⟨keep, R, R1, P.start, fun h' => absurd h' (by simp), P.r⟩

/-! ## `recurse` -/

/-- What a run of columns `[j0, j1)` does to one of the sums. -/
structure Grown (sums : DenseState k → ℕ → Float64Val) (sel : ℕ → ℕ × ℕ → Prop) [∀ x, DecidablePred (sel x)]
    (first : Bool) (m : ℕ) (D : ℕ → ℕ) (j0 j1 : ℕ) (s t : DenseState k) : Prop where
  start : SumsStart t
  keep : ∀ p, p.2 ∉ Finset.Ico j0 j1 → t.work p = s.work p
  up : ∀ (x n : ℕ) (S : ℝ), 0 ≤ S → Up n S (sums s x) →
    Up (n + D x) (S + gain (arith.front.places j0 j1 0 m first) (sel x) t.work) (sums t x)

/-- `Grown` through `_Sweep.recurse`. `δ x j0 j1`: the count that the run adds to the sum `x`. -/
private lemma recurse_up (leaf : ℕ → ℕ → DenseState k → Prog (DenseState k))
    (upd : ℕ → ℕ → ℕ → DenseState k → Prog (DenseState k)) (sums : DenseState k → ℕ → Float64Val)
    (sel : ℕ → ℕ × ℕ → Prop) [∀ x, DecidablePred (sel x)] (first : Bool) (m : ℕ) (δ : ℕ → ℕ → ℕ → ℕ)
    (block K : ℕ) (block_pos : 0 < block)
    (hl : ∀ a b, a < b → b - a ≤ block → b ≤ K → ∀ s t, SumsStart s → t ∈ leaf a b s →
      Grown sums sel first m (fun x => δ x a b) a b s t)
    (hu : ∀ a b c s t, t ∈ upd a b c s → t.rD = s.rD ∧ t.rB = s.rB ∧ t.rC = s.rC ∧
      ∀ p, p.2 ∉ Finset.Ico b c → t.work p = s.work p)
    (same : ∀ s t : DenseState k, t.rD = s.rD → t.rB = s.rB → t.rC = s.rC → sums t = sums s)
    (add : ∀ x j0 j1, block < j1 - j0 →
      δ x j0 (middleOf block j0 j1) + δ x (middleOf block j0 j1) j1 ≤ δ x j0 j1)
    (j0 j1 : ℕ) (lt : j0 < j1) (le : j1 ≤ K) (s : DenseState k) (r : DenseState k × ℕ) (start : SumsStart s)
    (out : r ∈ _Sweep.recurse leaf upd block j0 j1 s) :
    Grown sums sel first m (fun x => δ x j0 j1) j0 j1 s r.1 := by
  induction hd : j1 - j0 using Nat.strong_induction_on generalizing j0 j1 s r with
  | _ d ih =>
    unfold _Sweep.recurse at out
    by_cases small : j1 - j0 ≤ block
    · rw [dif_pos small] at out
      obtain ⟨t, ht, e⟩ := out
      obtain rfl : r = (t, 1) := e
      exact hl j0 j1 lt small le s t start ht
    · rw [dif_neg small, dif_pos block_pos] at out
      have mid := NSOrbit.LapRnd121Sums.mid_spec (block := block) (c0 := j0) (c1 := j1) block_pos (by omega)
      have sum := fun x => add x j0 j1 (by omega)
      obtain ⟨x1, hx, t, ht, y, hy, e⟩ := out
      obtain rfl : r = (y.1, max x1.2 (1 + y.2)) := e
      generalize middleOf block j0 j1 = c at mid sum hx ht hy
      have h1 := ih _ (by omega) j0 c mid.1 (by omega) s x1 start hx rfl
      obtain ⟨uD, uB, uC, ukeep⟩ := hu _ _ _ _ _ ht
      have tstart : SumsStart t := by
        unfold SumsStart
        rw [uD, uB, uC]
        exact h1.start
      have h3 := ih _ (by omega) c j1 mid.2 le t y tstart hy rfl
      have later : ∀ p, p.2 < c → y.1.work p = x1.1.work p := by
        intro p hp
        have out_ : p.2 ∉ Finset.Ico c j1 := by
          rw [Finset.mem_Ico]; omega
        rw [h3.keep p out_, ukeep p out_]
      have union : arith.front.places j0 j1 0 m first =
          arith.front.places j0 c 0 m first ∪ arith.front.places c j1 0 m first := by
        have := mid.1
        have := mid.2
        ext p
        rw [Finset.mem_union, arith.front.mem_places, arith.front.mem_places, arith.front.mem_places]
        cases first <;> simp only [Bool.false_eq_true, if_false, if_true] <;> omega
      have disj : Disjoint (arith.front.places j0 c 0 m first) (arith.front.places c j1 0 m first) := by
        rw [Finset.disjoint_left]
        intro p hp hq
        rw [arith.front.mem_places] at hp hq
        omega
      have left : ∀ z, gain (arith.front.places j0 c 0 m first) (sel z) y.1.work =
          gain (arith.front.places j0 c 0 m first) (sel z) x1.1.work := fun z =>
        gain_congr _ _ fun p hp => later p (by
          rw [arith.front.mem_places] at hp
          omega)
      refine ⟨h3.start, fun p hp => ?_, fun z n S S0 old => ?_⟩
      · have := mid.1
        have := mid.2
        rw [Finset.mem_Ico] at hp
        have o1 : p.2 ∉ Finset.Ico j0 c := by rw [Finset.mem_Ico]; omega
        have o2 : p.2 ∉ Finset.Ico c j1 := by rw [Finset.mem_Ico]; omega
        change y.1.work p = s.work p
        rw [h3.keep p o2, ukeep p o2, h1.keep p o1]
      · have a1 := h1.up z n S S0 old
        rw [← same x1.1 t uD uB uC] at a1
        have a2 := h3.up z _ _ (add_nonneg S0 (gain_nonneg _ _ _)) a1
        change Up (n + δ z j0 j1) (S + gain (arith.front.places j0 j1 0 m first) (sel z) y.1.work) (sums y.1 z)
        rw [union, gain_union _ _ disj, left, ← add_assoc]
        refine up_of_le a2 ?_ (add_nonneg (add_nonneg S0 (gain_nonneg _ _ _)) (gain_nonneg _ _ _)) le_rfl
        have := sum z
        omega

/-- The number of leaves of a run of `d` columns. -/
def leaves (block d : ℕ) : ℕ := (d + block - 1) / block

private lemma leaves_split (block j0 j1 : ℕ) (block_pos : 0 < block) (long : block < j1 - j0) :
    leaves block (middleOf block j0 j1 - j0) + leaves block (j1 - middleOf block j0 j1) = leaves block (j1 - j0) := by
  have mid := NSOrbit.LapRnd121Sums.mid_spec (block := block) (c0 := j0) (c1 := j1) block_pos long
  obtain ⟨h, e⟩ : ∃ h, middleOf block j0 j1 = j0 + h * block := ⟨_, rfl⟩
  rw [e] at mid ⊢
  unfold leaves
  have l : (j0 + h * block - j0 + block - 1) / block = h := by
    have : j0 + h * block - j0 + block - 1 = block - 1 + h * block := by omega
    rw [this, Nat.add_mul_div_right _ _ block_pos, Nat.div_eq_of_lt (by omega), zero_add]
  have r : j1 - j0 + block - 1 = (j1 - (j0 + h * block) + block - 1) + h * block := by omega
  rw [l, r, Nat.add_mul_div_right _ _ block_pos, add_comm]

private lemma update_keeps (F G : ℕ → ℕ → ℂ) (s : ℕ → ℂ) (cx first : Bool) (j0 jm j1 m : ℕ)
    (V W : ℕ × ℕ → PairOf k) (hW : W ∈ _Sweep.update sub F G s cx first j0 jm j1 m V) :
    ∀ p, p.2 ∉ Finset.Ico jm j1 → W p = V p := by
  intro p hp
  have spec := update_tiles_spec cx first jm j1 m
  have no : ∀ T ∈ update_tiles cx first jm j1 m, p ∉ T := by
    intro T hT hpT
    have h := (spec.1 p).1 ⟨T, hT, hpT⟩
    rw [arith.front.mem_places] at h
    exact hp (Finset.mem_Ico.2 ⟨h.1.2.1, h.1.2.2⟩)
  unfold _Sweep.update at hW
  have go : ∀ (l : List (Finset (ℕ × ℕ))) (V W : ℕ × ℕ → PairOf k), (∀ T ∈ l, p ∉ T) →
      W ∈ l.foldlM (fun V T => subtract_tile sub (update_Z F G s j0 jm) T V) V → W p = V p := by
    intro l
    induction l with
    | nil =>
      intro V W _ h
      rw [Prog.mem_pure.1 h]
    | cons T l ih =>
      intro V W hn h
      rw [List.foldlM_cons] at h
      obtain ⟨X, hX, h⟩ := h
      rw [ih X W (fun T' h' => hn T' (List.mem_cons_of_mem _ h')) h]
      have m := hX p
      dsimp only at m
      rw [if_neg (hn T List.mem_cons_self)] at m
      exact Prog.mem_pure.1 m
  exact go _ V W no hW

private lemma upd_keeps (cx first : Bool) (G0 : ℕ → ℕ → ℂ) (neg0 : ℕ → Bool) (m a b c : ℕ) (s t : DenseState k)
    (out : t ∈ dense_upd sub cx first G0 neg0 m a b c s) :
    t.rD = s.rD ∧ t.rB = s.rB ∧ t.rC = s.rC ∧ ∀ p, p.2 ∉ Finset.Ico b c → t.work p = s.work p := by
  unfold dense_upd at out
  simp only [Prog.mem_bind, Prog.mem_pure, Prog.mem_require] at out
  obtain ⟨_, -, W, hW, e⟩ := out
  subst e
  exact ⟨rfl, rfl, rfl, update_keeps sub _ _ _ cx first a b c m s.work W hW⟩

/-! ## One call of `TileElimination.eliminate`: the upper bounds that `Callees` uses -/

/-- `Callees.sums` in the tile, its `Up`: the first pass on a tile of `K ≤ 8192` columns in blocks of 512. The sum of
row and column `x` gets at most `2^24` more additions, and the exact amount is that of the last high words of row and
column `x` (the row, and `inT` for the column below the diagonal). -/
theorem tile_sums_up (hsame : AbsSameUp NumOf.size 75 absSame) (hrect : AbsRectUp NumOf.size 18 323 absRect)
    (cx : Bool) (G0 : ℕ → ℕ → ℂ) (neg0 : ℕ → Bool) (K : ℕ) (K0 : 0 < K) (tile : K ≤ 8192)
    (s : DenseState k) (start : SumsStart s) (r : DenseState k × ℕ)
    (out : r ∈ _Sweep.recurse (dense_leaf sub absSame absRect quant K) (dense_upd sub cx true G0 neg0 K) 512 0 K s)
    (x n : ℕ) (S : ℝ) (S0 : 0 ≤ S) (old : Up n S (s.rD x)) :
    Up (n + 2 ^ 24) (S + gain (arith.front.places 0 K 0 K true) (fun p => p.1 = x ∨ p.2 = x) r.1.work) (r.1.rD x) := by
  have g := recurse_up (dense_leaf sub absSame absRect quant K) (dense_upd sub cx true G0 neg0 K) (fun s => s.rD)
    (fun x p => p.1 = x ∨ p.2 = x) true K (fun _ a b => leaves 512 (b - a) * 398) 512 K (by norm_num)
    (fun a b ab short bK s t st ht => by
      obtain ⟨tstart, keep, up⟩ := dense_leaf_up sub absSame absRect quant hsame hrect K a b short bK s t st ht
      refine ⟨tstart, fun p hp => keep p fun h => hp ?_, fun x n S S0 old => ?_⟩
      · rw [arith.front.mem_places] at h
        exact Finset.mem_Ico.2 ⟨h.1.2.1, h.1.2.2⟩
      · refine up_of_le (up x n S S0 old) ?_ (add_nonneg S0 (gain_nonneg _ _ _)) le_rfl
        have c : ceilDiv (K - b) 16384 ≤ 1 := by
          unfold ceilDiv
          omega
        have l : leaves 512 (b - a) = 1 := by
          unfold leaves
          omega
        change n + (75 + ceilDiv (K - b) 16384 * 323) ≤ n + leaves 512 (b - a) * 398
        rw [l]
        omega)
    (fun a b c s t ht => upd_keeps sub cx true G0 neg0 K a b c s t ht)
    (fun s t h _ _ => h)
    (fun _ j0 j1 long => by
      rw [← add_mul, leaves_split 512 j0 j1 (by norm_num) long])
    0 K K0 le_rfl s r start out
  refine up_of_le (g.up x n S S0 old) ?_ (add_nonneg S0 (gain_nonneg _ _ _)) le_rfl
  have l : leaves 512 (K - 0) ≤ 16 := by
    unfold leaves
    omega
  have := Nat.mul_le_mul_right 398 l
  change n + leaves 512 (K - 0) * 398 ≤ n + 2 ^ 24
  omega

/-- The second pass on `m` rows: the row sums and the column sums together. -/
private lemma rest_grown (hrect : AbsRectUp NumOf.size 18 323 absRect) (cx : Bool) (G0 : ℕ → ℕ → ℂ)
    (neg0 : ℕ → Bool) (m K : ℕ) (K0 : 0 < K) (s : DenseState k) (start : SumsStart s) (r : DenseState k × ℕ)
    (out : r ∈ _Sweep.recurse (dense_leaf_rest sub absRect quant G0 neg0 m) (dense_upd sub cx false G0 neg0 m)
      512 0 K s) :
    Grown (fun s => s.rB) (fun x p => p.1 = x) false m (fun _ => leaves 512 K * 18) 0 K s r.1 ∧
    Grown (fun s => s.rC) (fun y p => p.2 = y) false m
      (fun y => if y ∈ Finset.Ico 0 K then ceilDiv m 16384 * 323 else 0) 0 K s r.1 := by
  have keeps : ∀ (a b : ℕ) (s t : DenseState k), (∀ p, p ∉ arith.front.places a b 0 m false → t.work p = s.work p) →
      ∀ p, p.2 ∉ Finset.Ico a b → t.work p = s.work p := by
    intro a b s t keep p hp
    refine keep p fun h => hp ?_
    rw [mem_rect] at h
    exact Finset.mem_Ico.2 h.2
  constructor
  · have g := recurse_up (dense_leaf_rest sub absRect quant G0 neg0 m) (dense_upd sub cx false G0 neg0 m)
      (fun s => s.rB) (fun x p => p.1 = x) false m
      (fun _ a b => leaves 512 (b - a) * 18) 512 K (by norm_num)
      (fun a b ab short bK s t st ht => by
        obtain ⟨keep, R, R1, P⟩ := dense_leaf_rest_up sub absRect quant hrect G0 neg0 m a b short s t st ht
        refine ⟨P.start, keeps a b s t keep, fun x n S S0 old => ?_⟩
        have l : leaves 512 (b - a) = 1 := by
          unfold leaves
          omega
        change Up (n + leaves 512 (b - a) * 18) _ _
        rw [l, one_mul]
        refine up_of_le ((P.r rfl).2.2.1 x n S S0 old) ?_ (add_nonneg S0 (gain_nonneg _ _ _)) le_rfl
        have := R1 x
        omega)
      (fun a b c s t ht => upd_keeps sub cx false G0 neg0 m a b c s t ht)
      (fun s t _ h _ => h)
      (fun _ j0 j1 long => by
        rw [← add_mul, leaves_split 512 j0 j1 (by norm_num) long])
      0 K K0 le_rfl s r start out
    exact g
  · have g := recurse_up (dense_leaf_rest sub absRect quant G0 neg0 m) (dense_upd sub cx false G0 neg0 m)
      (fun s => s.rC) (fun y p => p.2 = y) false m
      (fun y a b => if y ∈ Finset.Ico a b then ceilDiv m 16384 * 323 else 0) 512 K (by norm_num)
      (fun a b ab short bK s t st ht => by
        obtain ⟨keep, _, -, P⟩ := dense_leaf_rest_up sub absRect quant hrect G0 neg0 m a b short s t st ht
        refine ⟨P.start, keeps a b s t keep, fun y n S S0 old => ?_⟩
        split_ifs with hy
        · exact (P.r rfl).2.2.2 y n S S0 old
        · have e : t.rC y = s.rC y := (P.r rfl).2.1 y hy
          have z : gain (arith.front.places a b 0 m false) (fun p => p.2 = y) t.work = 0 := by
            rw [gain_cols, if_neg hy]
          rw [e, z, add_zero, add_zero]
          exact old)
      (fun a b c s t ht => upd_keeps sub cx false G0 neg0 m a b c s t ht)
      (fun s t _ _ h => h)
      (fun y j0 j1 long => by
        have mid := NSOrbit.LapRnd121Sums.mid_spec (block := 512) (c0 := j0) (c1 := j1) (by norm_num) long
        have := mid.1
        have := mid.2
        simp only [Finset.mem_Ico]
        split_ifs <;> omega)
      0 K K0 le_rfl s r start out
    exact g

/-- The rows of a second pass: a row sum gets at most `2^24` more additions (`16 · 18`), however many rows the pass
has. `rows_of_x` uses the same vector `rl` for chunk after chunk (`factor.py:928-949`), so the old number is any. -/
theorem rest_rows_up (hrect : AbsRectUp NumOf.size 18 323 absRect) (cx : Bool) (G0 : ℕ → ℕ → ℂ) (neg0 : ℕ → Bool)
    (m K : ℕ) (K0 : 0 < K) (tile : K ≤ 8192) (s : DenseState k) (start : SumsStart s) (r : DenseState k × ℕ)
    (out : r ∈ _Sweep.recurse (dense_leaf_rest sub absRect quant G0 neg0 m) (dense_upd sub cx false G0 neg0 m)
      512 0 K s)
    (i n : ℕ) (S : ℝ) (S0 : 0 ≤ S) (old : Up n S (s.rB i)) :
    Up (n + 2 ^ 24) (S + gain (arith.front.places 0 K 0 m false) (fun p => p.1 = i) r.1.work) (r.1.rB i) := by
  have g := (rest_grown sub absRect quant hrect cx G0 neg0 m K K0 s start r out).1
  refine up_of_le (g.up i n S S0 old) ?_ (add_nonneg S0 (gain_nonneg _ _ _)) le_rfl
  have l : leaves 512 K ≤ 16 := by
    unfold leaves
    omega
  have h := Nat.mul_le_mul_right 18 l
  change n + leaves 512 K * 18 ≤ n + 2 ^ 24
  omega

/-- `rest_rows_up` for a sum that starts at 0. -/
theorem rest_sums_up (hrect : AbsRectUp NumOf.size 18 323 absRect) (cx : Bool) (G0 : ℕ → ℕ → ℂ) (neg0 : ℕ → Bool)
    (m K : ℕ) (K0 : 0 < K) (tile : K ≤ 8192) (s : DenseState k) (start : SumsStart s) (r : DenseState k × ℕ)
    (out : r ∈ _Sweep.recurse (dense_leaf_rest sub absRect quant G0 neg0 m) (dense_upd sub cx false G0 neg0 m)
      512 0 K s)
    (i : ℕ) (zero : s.rB i = float64Zero) :
    Up (2 ^ 24) (gain (arith.front.places 0 K 0 m false) (fun p => p.1 = i) r.1.work) (r.1.rB i) := by
  have u := rest_rows_up sub absRect quant hrect cx G0 neg0 m K K0 tile s start r out i 0 0 le_rfl
    (by rw [zero]; exact up_zero 0 le_rfl)
  rwa [zero_add, zero_add] at u

/-- The columns of a second pass: a column sum gets at most `323 ⌈m/16384⌉` more additions. Only the one leaf that holds
the column adds to it. -/
theorem col_sums_up (hrect : AbsRectUp NumOf.size 18 323 absRect) (cx : Bool) (G0 : ℕ → ℕ → ℂ) (neg0 : ℕ → Bool)
    (m K : ℕ) (K0 : 0 < K) (s : DenseState k) (start : SumsStart s) (r : DenseState k × ℕ)
    (out : r ∈ _Sweep.recurse (dense_leaf_rest sub absRect quant G0 neg0 m) (dense_upd sub cx false G0 neg0 m)
      512 0 K s)
    (y n : ℕ) (S : ℝ) (S0 : 0 ≤ S) (old : Up n S (s.rC y)) :
    Up (n + ceilDiv m 16384 * 323) (S + gain (arith.front.places 0 K 0 m false) (fun p => p.2 = y) r.1.work)
      (r.1.rC y) := by
  have g := (rest_grown sub absRect quant hrect cx G0 neg0 m K K0 s start r out).2
  refine up_of_le (g.up y n S S0 old) ?_ (add_nonneg S0 (gain_nonneg _ _ _)) le_rfl
  split_ifs <;> omega

/-! ## Several passes, the addition to nearest, the sum over the cards -/

/-- Steps that each keep `Up`, one after the other. -/
theorem chain_up (v : ℕ → Float64Val) (D : ℕ → ℕ) (T : ℕ → ℝ) (N : ℕ) (T0 : ∀ t < N, 0 ≤ T t)
    (step : ∀ t < N, ∀ (n : ℕ) (S : ℝ), 0 ≤ S → Up n S (v t) → Up (n + D t) (S + T t) (v (t + 1)))
    (n : ℕ) (S : ℝ) (S0 : 0 ≤ S) (start : Up n S (v 0)) :
    Up (n + ∑ t ∈ Finset.range N, D t) (S + ∑ t ∈ Finset.range N, T t) (v N) := by
  induction N with
  | zero => simpa using start
  | succ N ih =>
    have h := ih (fun t ht => T0 t (by omega)) (fun t ht => step t (by omega))
    have S1 : 0 ≤ S + ∑ t ∈ Finset.range N, T t :=
      add_nonneg S0 (Finset.sum_nonneg fun t ht => T0 t (by rw [Finset.mem_range] at ht; omega))
    have r := step N (by omega) _ _ S1 h
    rwa [Finset.sum_range_succ, Finset.sum_range_succ, ← add_assoc n, ← add_assoc S]

/-- `Callees.columns`, its `Up`: the column sums that the passes further down add into one `r_j` of a chunk. `rows t`:
the rows of call `t`; they are different rows, so their sum is at most the order of the front, and there are at most
`2^22` calls. Each call is one of `col_sums_up`. Together at most `2^31` additions. -/
theorem col_passes_up (v : ℕ → Float64Val) (rows : ℕ → ℕ) (T : ℕ → ℝ) (N : ℕ) (calls : N ≤ 2 ^ 22)
    (total : ∑ t ∈ Finset.range N, rows t ≤ 2 ^ 30) (T0 : ∀ t < N, 0 ≤ T t)
    (step : ∀ t < N, ∀ (n : ℕ) (S : ℝ), 0 ≤ S → Up n S (v t) →
      Up (n + ceilDiv (rows t) 16384 * 323) (S + T t) (v (t + 1)))
    (n : ℕ) (S : ℝ) (S0 : 0 ≤ S) (start : Up n S (v 0)) :
    Up (n + 2 ^ 31) (S + ∑ t ∈ Finset.range N, T t) (v N) := by
  have h := chain_up v (fun t => ceilDiv (rows t) 16384 * 323) T N T0 step n S S0 start
  refine up_of_le h ?_ (add_nonneg S0 (Finset.sum_nonneg fun t ht => T0 t (Finset.mem_range.1 ht))) le_rfl
  have each : ∀ t, ceilDiv (rows t) 16384 * 16384 ≤ rows t + 16383 := by
    intro t
    unfold ceilDiv
    have := Nat.div_mul_le_self (rows t + 16384 - 1) 16384
    omega
  have sum : (∑ t ∈ Finset.range N, ceilDiv (rows t) 16384) * 16384 ≤ 2 ^ 30 + N * 16383 := by
    rw [Finset.sum_mul]
    refine (Finset.sum_le_sum fun t _ => each t).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
    exact Nat.add_le_add_right total _
  have e : (∑ t ∈ Finset.range N, ceilDiv (rows t) 16384 * 323) =
      (∑ t ∈ Finset.range N, ceilDiv (rows t) 16384) * 323 := by rw [Finset.sum_mul]
  rw [e]
  omega

/-- A sum of numbers rounded to nearest in some order, as `index_add_` (`factor.py:841, 951`) and `reduce_sum`
(line 1136) make it. The list holds for each term its count and exact sum. -/
inductive Summed (M : ArithModel) : List (Float64Val × ℕ × ℝ) → Float64Val → Prop
  | one (v : Float64Val) (a : ℕ) (S : ℝ) : Summed M [(v, a, S)] v
  | add {l1 l2 x y} : Summed M l1 x → Summed M l2 y → Summed M (l1 ++ l2) (M.add_rn x y)

/-- The count of such a sum: the counts of the terms plus the number of additions. -/
theorem summed_up (M : ArithModel) {l : List (Float64Val × ℕ × ℝ)} {v : Float64Val} (h : Summed M l v)
    (terms : ∀ e ∈ l, NonNegOrInf e.1 ∧ 0 ≤ e.2.2 ∧ Up e.2.1 e.2.2 e.1) :
    NonNegOrInf v ∧ 0 ≤ (l.map fun e => e.2.2).sum ∧
      Up ((l.map fun e => e.2.1).sum + l.length - 1) (l.map fun e => e.2.2).sum v ∧ 1 ≤ l.length := by
  induction h with
  | one v a S =>
    obtain ⟨nn, S0, up⟩ := terms (v, a, S) (by simp)
    refine ⟨nn, by simpa using S0, ?_, by simp⟩
    simpa using up
  | @add l1 l2 x y _ _ ih1 ih2 =>
    obtain ⟨n1, S1, u1, len1⟩ := ih1 fun e he => terms e (List.mem_append_left _ he)
    obtain ⟨n2, S2, u2, len2⟩ := ih2 fun e he => terms e (List.mem_append_right _ he)
    rw [List.map_append, List.map_append, List.sum_append, List.sum_append, List.length_append]
    refine ⟨nonNegOrInf_add_rn M n1 n2, add_nonneg S1 S2, ?_, by omega⟩
    exact (Up.add_rn M n1 n2 S1 S2 u1 u2).mono (by omega) (add_nonneg S1 S2)

/-! ## `r_i ≤ 2^40` -/

/-- A sum with at most `2^52` additions of an exact sum `≤ 19 k`, `k < 2^30`, is at most `2^40`. -/
theorem up_le_two_pow_40 {a k : ℕ} {S : ℝ} {v : Float64Val} (h : Up a S v) (few : a ≤ 2 ^ 52) (S0 : 0 ≤ S)
    (entries : S ≤ 19 * (k : ℝ)) (small : k < 2 ^ 30) : v.val ≤ 2 ^ (40 : ℤ) := by
  by_cases f : v.IsFin
  · have three := h.three few S0 f
    have k30 : (k : ℝ) ≤ 2 ^ 30 := by exact_mod_cast small.le
    have e : (2 : ℝ) ^ (40 : ℤ) = 2 ^ 30 * 1024 := by norm_num
    rw [e]
    linarith
  · have z : v.val = 0 := by
      revert f
      cases v <;> simp [Float64Val.IsFin, Float64Val.val]
    rw [z]
    positivity

/-- A row of `R` in the program, its sum after line 1136. `v t`: its entry of `rl` after `t` chunks of pivots
(`factor.py:928-949`; each step is `rest_rows_up`; with chunks of `8192 >> cx ≥ 4096` columns there are at most `2^18`).
Line 951 adds it to `r_i = 0`. Line 1136 adds the numbers of at most `2^20` cards; those of the other cards are 0.
This is the `Up` of `PackedFacts.sums` on the rows of `R`, when `∑ T` is the exact sum named there. -/
theorem R_row_up (M : ArithModel) (v : ℕ → Float64Val) (T : ℕ → ℝ) (N : ℕ) (chunks : N ≤ 2 ^ 18)
    (T0 : ∀ t < N, 0 ≤ T t) (zero : v 0 = float64Zero) (nn : NonNegOrInf (v N))
    (step : ∀ t < N, ∀ (n : ℕ) (S : ℝ), 0 ≤ S → Up n S (v t) → Up (n + 2 ^ 24) (S + T t) (v (t + 1)))
    (others : List (Float64Val × ℕ × ℝ)) (cards : others.length ≤ 2 ^ 20)
    (idle : ∀ e ∈ others, e = (float64Zero, 0, 0)) {r : Float64Val}
    (sum : Summed M ((M.add_rn float64Zero (v N), 2 ^ 24 * N + 1, ∑ t ∈ Finset.range N, T t) :: others) r) :
    ∃ a ≤ 2 ^ 52, Up a (∑ t ∈ Finset.range N, T t) r := by
  have T1 : 0 ≤ ∑ t ∈ Finset.range N, T t :=
    Finset.sum_nonneg fun t ht => T0 t (Finset.mem_range.1 ht)
  have own := chain_up v (fun _ => 2 ^ 24) T N T0 step 0 0 le_rfl (by rw [zero]; exact up_zero 0 le_rfl)
  rw [zero_add, zero_add, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm] at own
  have own' := Up.add_rn M (nonNegOrInf_zero) nn le_rfl T1 (up_zero 0 le_rfl) own
  rw [zero_add, zero_add] at own'
  obtain ⟨-, -, up, -⟩ := summed_up M sum fun e he => by
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨nonNegOrInf_add_rn M nonNegOrInf_zero nn, T1, own'⟩
    · rw [idle e he]
      exact ⟨nonNegOrInf_zero, le_rfl, up_zero 0 le_rfl⟩
  have e1 : (others.map fun e => e.2.2).sum = 0 := by
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    rw [idle e he]
  have e2 : (others.map fun e => e.2.1).sum = 0 := by
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    rw [idle e he]
  rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, e1, e2, add_zero, add_zero,
    List.length_cons] at up
  refine ⟨_, ?_, up⟩
  have h := Nat.mul_le_mul_left (2 ^ 24) chunks
  dsimp only
  omega

/-- `r_i ≤ 2^40` on the rows of `R`. `entries`: the exact sum of `|W_ij|₁` over the `k` pivot columns is at most `19 k`
(`PackedFacts.small_loss`; `factor.md`, `conclude`, step 4; not proved here). -/
theorem R_row_le (M : ArithModel) (v : ℕ → Float64Val) (T : ℕ → ℝ) (N k : ℕ) (chunks : N ≤ 2 ^ 18)
    (T0 : ∀ t < N, 0 ≤ T t) (zero : v 0 = float64Zero) (nn : NonNegOrInf (v N))
    (step : ∀ t < N, ∀ (n : ℕ) (S : ℝ), 0 ≤ S → Up n S (v t) → Up (n + 2 ^ 24) (S + T t) (v (t + 1)))
    (others : List (Float64Val × ℕ × ℝ)) (cards : others.length ≤ 2 ^ 20)
    (idle : ∀ e ∈ others, e = (float64Zero, 0, 0)) {r : Float64Val}
    (sum : Summed M ((M.add_rn float64Zero (v N), 2 ^ 24 * N + 1, ∑ t ∈ Finset.range N, T t) :: others) r)
    (entries : ∑ t ∈ Finset.range N, T t ≤ 19 * (k : ℝ)) (small : k < 2 ^ 30) : r.val ≤ 2 ^ (40 : ℤ) := by
  obtain ⟨a, few, up⟩ := R_row_up M v T N chunks T0 zero nn step others cards idle sum
  exact up_le_two_pow_40 up few (Finset.sum_nonneg fun t ht => T0 t (Finset.mem_range.1 ht)) entries small

/-! ## The assumptions can hold -/

/-- A run of the kind `Call` exists: a `1 × 1` block 0 with the old sums 0. -/
example (M : ArithModel) : ∃ newR newC : ℕ → Float64Val,
    Call M 1 1 false (fun _ _ => 0) (fun _ => float64Zero) (fun _ => float64Zero) newR newC
      (fun r c => ∀ x, InRange r 1 x → ¬ InRange c 1 x) := by
  set C : SumsCall := ⟨false, 0, none, 1, 1, 1, none, none, false, 0⟩ with hC
  set before : Memory := fun _ => float64Zero with hb
  have reads : ∀ a ∈ C.Reads, a = 0 := by
    rintro a (⟨i, j, c, hi, hj, -, hc, h | ⟨lo, hlo, -⟩⟩ | ⟨p, i, hp, -, -⟩ | ⟨p, j, hp, -, -⟩)
    · change i < 1 at hi
      change j < 1 at hj
      change c < 1 at hc
      obtain rfl : i = 0 := by omega
      obtain rfl : j = 0 := by omega
      obtain rfl : c = 0 := by omega
      simpa [hC, SumsCall.place] using h
    · exact absurd hlo (by simp [hC])
    · exact absurd hp (by simp [hC])
    · exact absurd hp (by simp [hC])
  obtain ⟨m1, h1⟩ := abs_sums_kernel.exists_result M C 30 31 (1, 1) before
  obtain ⟨m2, h2⟩ := sum_parts_ru_kernel.exists_result M 30 1 1 10 1 m1
  obtain ⟨m3, h3⟩ := sum_parts_ru_kernel.exists_result M 31 1 1 20 1 m2
  have out : (m3, (0 : ℤ), fun _ : Fin 3 => false) ∈ fk_abs_sums M C 10 20 30 before := by
    rw [fk_abs_sums_def]
    refine ⟨fun _ => false, ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩, m1, ?_, m2, ?_, m3, ?_, 0,
      ⟨Or.inl rfl, fun h => by simp at h⟩, rfl⟩
    · exact absurd h (by simp [hC, BadGrid])
    · exact absurd h (by simp [hC])
    · exact absurd h (by simp [hC])
    · simpa [hC] using h1
    · simpa [hC] using h2
    · simpa [hC] using h3
  refine ⟨fun i => m3 (10 + i), fun j => m3 (20 + j), C, 10, 20, 30, before, m3, 0, fun _ => false,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun x hx hy => ?_, fun a ha => ?_, fun i _ j _ _ => ?_,
    fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩, out, fun h => ?_, rfl⟩
  · unfold InRange at hx hy
    omega
  · have ha' : 30 ≤ a ∧ a < 32 := by
      simpa [hC, InRange] using ha
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have := reads a h
      omega
    · simp only [hC, InRange] at h; omega
    · simp only [hC, InRange] at h; omega
  · unfold SumsCall.b
    simp [hC, hb, val_float64Zero]
  · obtain ⟨_, h⟩ := h
    exact absurd h (by simp)

end Common.AbsSumsUpper
