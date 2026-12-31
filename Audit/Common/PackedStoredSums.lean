import Audit.Common.PackedSupply
import NSOrbit.Proofs.LapRnd123Main

/-!
# The sums `r` of the old model on a row of `R`: an upper bound

First part of `Audit/Common/PackedStored.lean`. If every word of the residuals of a row `x` of `R` is at most 40, then
`r x`, summed over the cards, is at most `20480 k` (`rAll_le`). No rounding errors are counted: every addition is of
numbers in `[0, N]` with `N` a whole number, and rounding does not pass a whole number.

The square blocks, the pivot rows and the column sums never touch a row of `R` (`rPivot_rest`, `panel_col`). So `r x`
is the row sums of the residuals of one pass, on the card that owns `x` (`rCard_le`).
-/

open NSOrbit NSOrbit.KitFloat Common Cells
open NSOrbit.Rnd2aDefs
open elimination.packed_front
open elimination.packed_run (RunCore RunTests)
open scoped BigOperators Classical

namespace elimination.packed_stored

/-! ## 1. Numbers in `[0, N]`, `N` a whole number -/

/-- `x` is a finite number in `[0, N]`. -/
def Le (x : Float64Val) (N : ℕ) : Prop := x.IsFin ∧ 0 ≤ x.val ∧ x.val ≤ (N : ℝ)

section Numbers

variable (M : ArithModel)

lemma Le.mono {x : Float64Val} {N K : ℕ} (h : Le x N) (le : N ≤ K) : Le x K :=
  ⟨h.1, h.2.1, h.2.2.trans (by exact_mod_cast le)⟩

lemma le_zero (N : ℕ) : Le float64Zero N := ⟨trivial, le_rfl, Nat.cast_nonneg N⟩

lemma le_one : Le float64One 1 := ⟨trivial, zero_le_one, by norm_num [float64One, Float64Val.val]⟩

lemma isF_nat {N : ℕ} (h : N ≤ 2 ^ 40) : IsFloat64 (N : ℝ) := by
  have b : |(N : ℤ)| ≤ 2 ^ 53 - 1 := by
    rw [abs_of_nonneg (by positivity)]
    norm_num at h ⊢
    omega
  have := NSOrbit.KitFloat.isFloat64_dyadic (m := (N : ℤ)) (e := 0) b (by norm_num) (by norm_num)
  simpa using this

lemma le_ru {z : ℝ} {N : ℕ} (z0 : 0 ≤ z) (zN : z ≤ N) (small : N ≤ 2 ^ 40) :
    Le (roundRUVal M.ru M.ru_mem z) N := by
  have f := isF_nat small
  have a : M.ru z ≤ N := ru_le_of_le M f.1 zN
  have b : 0 ≤ M.ru z := ru_nonneg M z0
  have c : |M.ru z| ≤ omegaMax := by
    rw [abs_of_nonneg b]
    exact a.trans ((le_abs_self _).trans f.2)
  unfold roundRUVal
  rw [dif_pos c]
  exact ⟨trivial, b, a⟩

lemma le_rn {z : ℝ} {N : ℕ} (z0 : 0 ≤ z) (zN : z ≤ N) (small : N ≤ 2 ^ 40) :
    Le (roundRNVal M.rn M.rn_mem z) N := by
  have f := isF_nat small
  have a : M.rn z ≤ N := rn_le_of_le M f.1 zN
  have b : 0 ≤ M.rn z := le_rn_of_le M isFloat64Unbounded_zero z0
  have c : |M.rn z| ≤ omegaMax := by
    rw [abs_of_nonneg b]
    exact a.trans ((le_abs_self _).trans f.2)
  unfold roundRNVal
  rw [dif_pos c]
  exact ⟨trivial, b, a⟩

lemma Le.finite {x : Float64Val} {N : ℕ} (h : Le x N) :
    ∃ v hv, x = .finite v hv ∧ 0 ≤ v ∧ v ≤ (N : ℝ) := by
  cases x with
  | finite v hv => exact ⟨v, hv, rfl, h.2.1, h.2.2⟩
  | posInf => exact h.1.elim
  | negInf => exact h.1.elim
  | nan => exact h.1.elim

lemma add_ru_le {a b : Float64Val} {N K : ℕ} (ha : Le a N) (hb : Le b K) (small : N + K ≤ 2 ^ 40) :
    Le (M.add_ru a b) (N + K) := by
  obtain ⟨x, hx, rfl, x0, xN⟩ := ha.finite
  obtain ⟨y, hy, rfl, y0, yK⟩ := hb.finite
  rw [M.add_ru_eq]
  exact le_ru M (add_nonneg x0 y0) (by push_cast; linarith) small

lemma add_rn_le {a b : Float64Val} {N K : ℕ} (ha : Le a N) (hb : Le b K) (small : N + K ≤ 2 ^ 40) :
    Le (M.add_rn a b) (N + K) := by
  obtain ⟨x, hx, rfl, x0, xN⟩ := ha.finite
  obtain ⟨y, hy, rfl, y0, yK⟩ := hb.finite
  rw [M.add_rn_eq]
  exact le_rn M (add_nonneg x0 y0) (by push_cast; linarith) small

lemma mul_ru_le {a b : Float64Val} {N K : ℕ} (ha : Le a N) (hb : Le b K) (small : N * K ≤ 2 ^ 40) :
    Le (M.mul_ru a b) (N * K) := by
  obtain ⟨x, hx, rfl, x0, xN⟩ := ha.finite
  obtain ⟨y, hy, rfl, y0, yK⟩ := hb.finite
  rw [M.mul_ru_eq]
  refine le_ru M (mul_nonneg x0 y0) ?_ small
  push_cast
  exact mul_le_mul xN yK y0 (Nat.cast_nonneg N)

lemma mul_rn_le {a b : Float64Val} {N K : ℕ} (ha : Le a N) (hb : Le b K) (small : N * K ≤ 2 ^ 40) :
    Le (M.mul_rn a b) (N * K) := by
  obtain ⟨x, hx, rfl, x0, xN⟩ := ha.finite
  obtain ⟨y, hy, rfl, y0, yK⟩ := hb.finite
  rw [M.mul_rn_eq]
  refine le_rn M (mul_nonneg x0 y0) ?_ small
  push_cast
  exact mul_le_mul xN yK y0 (Nat.cast_nonneg N)

lemma le_abs_word {x : Float64Val} {B : ℕ} (h : x.IsFin ∧ |x.val| ≤ (B : ℝ)) : Le x.abs B := by
  cases x with
  | finite v hv => exact ⟨trivial, abs_nonneg _, h.2⟩
  | posInf => exact h.1.elim
  | negInf => exact h.1.elim
  | nan => exact h.1.elim

/-! ## 2. The sums of `abs_sums_kernel` as the old model forms them -/

lemma foldl_ru {α : Type*} (f : α → Float64Val) (c : α → ℕ) (l : List α) (h : ∀ a ∈ l, Le (f a) (c a))
    (s : Float64Val) (N : ℕ) (hs : Le s N) (small : N + (l.map c).sum ≤ 2 ^ 40) :
    Le (l.foldl (fun s a => M.add_ru s (f a)) s) (N + (l.map c).sum) := by
  induction l generalizing s N with
  | nil => simpa using hs
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons] at small ⊢
    have step := add_ru_le M hs (h a List.mem_cons_self) (by omega)
    rw [← Nat.add_assoc]
    exact ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) _ _ step (by omega)

lemma warpStep_le (stride : ℕ) (s : ℕ → Float64Val) (N : ℕ) (h : ∀ k, Le (s k) N) (small : 2 * N ≤ 2 ^ 40) :
    ∀ k, Le (warpStep M stride s k) (2 * N) := by
  intro k
  rw [Nat.two_mul]
  exact add_ru_le M (h _) (h _) (by omega)

lemma warpSum_le (s : ℕ → Float64Val) (N : ℕ) (h : ∀ k, Le (s k) N) (small : 32 * N ≤ 2 ^ 40) :
    ∀ k, Le (warpSumRU M s k) (32 * N) := by
  intro k
  have a := warpStep_le M 16 s N h (by omega)
  have b := warpStep_le M 8 _ _ a (by omega)
  have c := warpStep_le M 4 _ _ b (by omega)
  have d := warpStep_le M 2 _ _ c (by omega)
  have e := warpStep_le M 1 _ _ d (by omega) k
  exact e.mono (by omega)

/-- `a` of the kernel, without low words, for words of modulus at most 40. -/
lemma absEntry_le (cx : Bool) (hi : Words) (ncol i j : ℕ)
    (w : j < ncol → ∀ c < nParts cx, (hi i j c).IsFin ∧ |(hi i j c).val| ≤ 40) :
    Le (absEntry M cx hi none none ncol i j) 80 := by
  unfold absEntry
  by_cases st : absStored none ncol i j
  · rw [if_pos st]
    have b : ∀ c < nParts cx, Le (hi i j c).abs 40 := fun c hc => le_abs_word (by simpa using w st.1 c hc)
    change Le (if cx = true then M.add_ru (hi i j 0).abs (hi i j 1).abs else (hi i j 0).abs) 80
    split_ifs with hc
    · have np : nParts cx = 2 := by simp [nParts, hc]
      exact add_ru_le M (b 0 (by omega)) (b 1 (by omega)) (by norm_num)
    · have np : nParts cx = 1 := by simp [nParts, hc]
      exact (b 0 (by omega)).mono (by norm_num)
  · rw [if_neg st]
    exact le_zero _

lemma absPartRow_le (cx : Bool) (hi : Words) (ncol bx i : ℕ)
    (w : ∀ j < ncol, ∀ c < nParts cx, (hi i j c).IsFin ∧ |(hi i j c).val| ≤ 40) :
    Le (absPartRow M cx hi none ncol none none bx i) 20480 := by
  unfold absPartRow
  rw [if_neg (show ¬ absSkip none bx (i / 64) from fun h => h)]
  have each : ∀ t ∈ List.range 8, Le (warpSumRU M (fun lane =>
      let j := bx * 256 + 32 * t + lane
      M.mul_ru (absEntry M cx hi none none ncol i j) (if j < ncol then weightOr1 none j else float64Zero)) 0)
        2560 := by
    intro t _
    refine warpSum_le M _ 80 (fun lane => ?_) (by norm_num) 0
    dsimp only
    refine mul_ru_le M (N := 80) (K := 1) (absEntry_le M cx hi ncol i _ (fun lt => w _ lt)) ?_ (by norm_num)
    split_ifs
    · exact le_one
    · exact le_zero 1
  have s : ((List.range 8).map fun _ => 2560).sum = 20480 := by decide
  have := foldl_ru M _ (fun _ => 2560) (List.range 8) each float64Zero 0 (le_zero 0) (by rw [s]; norm_num)
  exact this.mono (by rw [s])

lemma absSumsRow_le (cx : Bool) (hi : Words) (ncol t : ℕ) (old : Float64Val) (N : ℕ)
    (w : ∀ j < ncol, ∀ c < nParts cx, (hi t j c).IsFin ∧ |(hi t j c).val| ≤ 40) (ho : Le old N)
    (small : N + 20480 * ncol ≤ 2 ^ 40) :
    Le (absSumsRow M cx hi none ncol none none old t) (N + 20480 * ncol) := by
  unfold absSumsRow
  have s : ((List.range (ceilDiv ncol 256)).map fun _ => 20480).sum = 20480 * ceilDiv ncol 256 := by
    simp [Nat.mul_comm]
  have few : ceilDiv ncol 256 ≤ ncol := by
    unfold ceilDiv
    omega
  have := foldl_ru M (fun bx => absPartRow M cx hi none ncol none none bx t) (fun _ => 20480)
    (List.range (ceilDiv ncol 256)) (fun bx _ => absPartRow_le M cx hi ncol bx t w) old N ho (by rw [s]; omega)
  exact this.mono (by rw [s]; omega)

/-! ## 3. Rows and columns: what is added into `r x` -/

lemma placeOf_none {rows : List ℕ} {x : ℕ} (h : x ∉ rows) : placeOf rows x = none := by
  unfold placeOf
  refine List.find?_eq_none.2 fun t ht c => h ?_
  have lt := List.mem_range.1 ht
  have e : rows.getD t 0 = x := by simpa using c
  rw [List.getD_eq_getElem _ _ lt] at e
  exact e ▸ List.getElem_mem _

lemma rowSums_other (cx : Bool) (W : Words) (rows : List ℕ) (c0 c1 : ℕ) (lower : Option ℤ)
    (r : ℕ → Float64Val) (x : ℕ) (h : x ∉ rows) : addRowSums M cx W rows c0 c1 lower r x = r x := by
  unfold addRowSums
  rw [placeOf_none h]

lemma colSums_other (cx : Bool) (W : Words) (rows : List ℕ) (c0 c1 : ℕ) (lower : Option ℤ)
    (s : ℕ → Float64Val) (x : ℕ) (h : ¬ (c0 ≤ x ∧ x < c1)) : addColSums M cx W rows c0 c1 lower s x = s x := by
  unfold addColSums
  rw [if_neg h]

lemma rowSums_le (cx : Bool) (W : Words) (rows : List ℕ) (c0 c1 : ℕ) (r : ℕ → Float64Val) (x N : ℕ)
    (w : ∀ y, c0 ≤ y → y < c1 → ∀ c < nParts cx, (W x y c).IsFin ∧ |(W x y c).val| ≤ 40) (hr : Le (r x) N)
    (small : N + 20480 * (c1 - c0) ≤ 2 ^ 40) :
    Le (addRowSums M cx W rows c0 c1 none r x) (N + 20480 * (c1 - c0)) := by
  unfold addRowSums
  cases hp : placeOf rows x with
  | none => exact hr.mono (Nat.le_add_right _ _)
  | some t =>
    have at_ : rows.getD t 0 = x := by
      unfold placeOf at hp
      simpa using List.find?_some hp
    refine absSumsRow_le M cx _ (c1 - c0) t (r x) N (fun j hj c hc => ?_) hr small
    show (W (rows.getD t 0) (c0 + j) c).IsFin ∧ |(W (rows.getD t 0) (c0 + j) c).val| ≤ 40
    rw [at_]
    exact w _ (by omega) (by omega) c hc

/-- Loops over lists of rows: a list without `x` leaves `r x`, a list with `x` adds at most `c`. -/
lemma fold_count (op : List ℕ → (ℕ → Float64Val) → (ℕ → Float64Val)) (x c : ℕ) (parts : List (List ℕ))
    (into : ∀ p ∈ parts, x ∈ p → ∀ (r : ℕ → Float64Val) (N : ℕ), Le (r x) N → N + c ≤ 2 ^ 40 →
      Le (op p r x) (N + c))
    (other : ∀ p ∈ parts, x ∉ p → ∀ r : ℕ → Float64Val, op p r x = r x)
    (r : ℕ → Float64Val) (N : ℕ) (hr : Le (r x) N) (small : N + c * parts.flatten.count x ≤ 2 ^ 40) :
    Le (parts.foldl (fun r p => op p r) r x) (N + c * parts.flatten.count x) := by
  induction parts generalizing r N with
  | nil => simpa using hr
  | cons p l ih =>
    have ih' := ih (fun q hq => into q (List.mem_cons_of_mem _ hq)) (fun q hq => other q (List.mem_cons_of_mem _ hq))
    rw [List.flatten_cons, List.count_append, Nat.mul_add] at small ⊢
    rw [List.foldl_cons]
    by_cases mem : x ∈ p
    · have one : c ≤ c * p.count x := Nat.le_mul_of_pos_right _ (List.count_pos_iff.2 mem)
      have step := into p List.mem_cons_self mem r N hr (by omega)
      exact (ih' (op p r) (N + c) step (by omega)).mono (by omega)
    · have zero : p.count x = 0 := List.count_eq_zero.2 mem
      rw [zero, Nat.mul_zero, Nat.zero_add] at small ⊢
      exact ih' (op p r) N (by rw [other p List.mem_cons_self mem]; exact hr) small

lemma fold_fix {α : Type*} (op : (ℕ → Float64Val) → α → (ℕ → Float64Val)) (l : List α) (x : ℕ)
    (h : ∀ a ∈ l, ∀ r : ℕ → Float64Val, op r a x = r x) (r : ℕ → Float64Val) : l.foldl op r x = r x := by
  induction l generalizing r with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldl_cons, ih (fun b hb => h b (List.mem_cons_of_mem _ hb)), h a List.mem_cons_self]

lemma mem_chunk {l p : List ℕ} {n y : ℕ} (n0 : 0 < n) (hp : p ∈ l.toChunks n) (hy : y ∈ p) : y ∈ l := by
  have : y ∈ (l.toChunks n).flatten := List.mem_flatten.2 ⟨p, hp, hy⟩
  rwa [NSOrbit.LapRnd118F.toChunks_flatten l n n0] at this

/-- The column sums of a panel do not change a row behind the columns. -/
lemma panel_col (cx : Bool) (W : Words) (step : ℕ) (rows : List ℕ) (c0 c1 : ℕ)
    (rs : (ℕ → Float64Val) × (ℕ → Float64Val)) (x : ℕ) (behind : c1 ≤ x) :
    (addPanel M cx W step rows c0 c1 rs).2 x = rs.2 x := by
  unfold addPanel
  generalize rows.toChunks step = l
  induction l generalizing rs with
  | nil => rfl
  | cons p l ih =>
    rw [List.foldl_cons, ih]
    exact colSums_other M cx W p c0 c1 none rs.2 x (by omega)

lemma panel_row (cx : Bool) (W : Words) (step : ℕ) (rows : List ℕ) (c0 c1 : ℕ)
    (rs : (ℕ → Float64Val) × (ℕ → Float64Val)) :
    (addPanel M cx W step rows c0 c1 rs).1
      = (rows.toChunks step).foldl (fun r p => addRowSums M cx W p c0 c1 none r) rs.1 := by
  unfold addPanel
  generalize rows.toChunks step = l
  induction l generalizing rs with
  | nil => rfl
  | cons p l ih => rw [List.foldl_cons, List.foldl_cons, ih]

lemma panel_le (cx : Bool) (W : Words) (step : ℕ) (step0 : 0 < step) (rows : List ℕ) (nd : rows.Nodup)
    (c0 c1 : ℕ) (rs : (ℕ → Float64Val) × (ℕ → Float64Val)) (x N : ℕ)
    (w : ∀ y, c0 ≤ y → y < c1 → ∀ c < nParts cx, (W x y c).IsFin ∧ |(W x y c).val| ≤ 40) (hr : Le (rs.1 x) N)
    (small : N + 20480 * (c1 - c0) ≤ 2 ^ 40) :
    Le ((addPanel M cx W step rows c0 c1 rs).1 x) (N + 20480 * (c1 - c0)) := by
  rw [panel_row]
  have once : 20480 * (c1 - c0) * (rows.toChunks step).flatten.count x ≤ 20480 * (c1 - c0) := by
    rw [NSOrbit.LapRnd118F.toChunks_flatten rows step step0]
    exact le_trans (Nat.mul_le_mul_left _ (List.nodup_iff_count_le_one.1 nd x)) (Nat.mul_one _).le
  have := fold_count (fun p r => addRowSums M cx W p c0 c1 none r) x (20480 * (c1 - c0)) (rows.toChunks step)
    (fun p _ _ r K hr' small' => rowSums_le M cx W p c0 c1 r x K w hr' small')
    (fun p _ out r => rowSums_other M cx W p c0 c1 none r x out) rs.1 N hr (by omega)
  exact this.mono (by omega)

/-- The blocks of one chunk, over rows below the pivots. -/
lemma blocks_le (cx : Bool) (W : Words) (step : ℕ) (step0 : 0 < step) (rows : List ℕ) (nd : rows.Nodup)
    (x : ℕ) (l : List (ℕ × ℕ))
    (w : ∀ b ∈ l, ∀ y, b.1 ≤ y → y < b.2 → ∀ c < nParts cx, (W x y c).IsFin ∧ |(W x y c).val| ≤ 40)
    (rs : (ℕ → Float64Val) × (ℕ → Float64Val)) (N : ℕ) (hr : Le (rs.1 x) N)
    (small : N + 20480 * (l.map fun b => b.2 - b.1).sum ≤ 2 ^ 40) :
    Le ((l.foldl (fun rs b => addPanel M cx W step rows b.1 b.2 rs) rs).1 x)
      (N + 20480 * (l.map fun b => b.2 - b.1).sum) := by
  induction l generalizing rs N with
  | nil => simpa using hr
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add] at small ⊢
    have step1 := panel_le M cx W step step0 rows nd b.1 b.2 rs x N (w b List.mem_cons_self) hr (by omega)
    rw [List.foldl_cons, ← Nat.add_assoc]
    exact ih (fun b' hb => w b' (List.mem_cons_of_mem _ hb)) _ _ step1 (by omega)

lemma blocks_col (cx : Bool) (W : Words) (step : ℕ) (rows : List ℕ) (x : ℕ) (l : List (ℕ × ℕ))
    (behind : ∀ b ∈ l, b.2 ≤ x) (rs : (ℕ → Float64Val) × (ℕ → Float64Val)) :
    (l.foldl (fun rs b => addPanel M cx W step rows b.1 b.2 rs) rs).2 x = rs.2 x := by
  induction l generalizing rs with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, ih (fun b' hb => behind b' (List.mem_cons_of_mem _ hb)),
      panel_col M cx W step rows b.1 b.2 rs x (behind b List.mem_cons_self)]

lemma chain_widths : ∀ (l : List (ℕ × ℕ)) (a b : ℕ), NSOrbit.LapRnd121Sums.Chain l a b →
    (l.map fun p => p.2 - p.1).sum = b - a
  | [], a, b, h => by
    have : a = b := h
    simp [this]
  | p :: l, a, b, h => by
    obtain ⟨h1, h2, h3⟩ := h
    have := NSOrbit.LapRnd121Sums.chain_le h3
    rw [List.map_cons, List.sum_cons, chain_widths l _ _ h3]
    omega

end Numbers

/-! ## 4. The passes of a run -/

section Passes

variable (M : ArithModel) (Lb : ArithLibsV5) (I : PackedInput)

/-- The widths of the first `t` chunks. -/
lemma widths_le (t : ℕ) : ((List.range t).map fun J => I.hi J - I.lo J).sum ≤ min I.k (t * I.w) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    unfold PackedInput.hi PackedInput.lo at ih ⊢
    rw [Nat.add_one_mul]
    omega

variable {M Lb I}

lemma chunk_bounds (S : NSOrbit.LapRnd123Total.Sizes I) {J : ℕ} (hJ : J < I.nChunks) :
    NSOrbit.LapRnd121Sums.Chain (blocksOf I.block (I.hi J - I.lo J) (I.lo J) (I.hi J)) (I.lo J) (I.hi J) ∧
      I.hi J ≤ I.k := by
  have h := NSOrbit.LapRnd123Total.lo_hi I S hJ
  exact ⟨NSOrbit.LapRnd121Sums.blocksOf_chain I.block S.block (I.hi J - I.lo J) (I.lo J) (I.hi J) h.1.le, h.2.1⟩

/-- One chunk of a pass over rows below the pivots: the column sums leave a row of `R`. -/
lemma addPass_col (S : NSOrbit.LapRnd123Total.Sizes I) (rows : List ℕ) {J : ℕ} (hJ : J < I.nChunks)
    (rs : (ℕ → Float64Val) × (ℕ → Float64Val)) (x : ℕ) (hx : I.k ≤ x) :
    (I.addPass M Lb rows J rs).2 x = rs.2 x := by
  obtain ⟨ch, top⟩ := chunk_bounds S hJ
  unfold PackedInput.addPass sumsRows
  exact blocks_col M _ _ _ rows x _ (fun b hb => by
    have := NSOrbit.LapRnd121Sums.chain_mem ch b hb
    omega) rs

lemma chunks_col (S : NSOrbit.LapRnd123Total.Sizes I) (rows : List ℕ) (Js : List ℕ) (h : ∀ J ∈ Js, J < I.nChunks)
    (rs : (ℕ → Float64Val) × (ℕ → Float64Val)) (x : ℕ) (hx : I.k ≤ x) :
    (Js.foldl (fun rs J => I.addPass M Lb rows J rs) rs).2 x = rs.2 x := by
  induction Js generalizing rs with
  | nil => rfl
  | cons J Js ih =>
    rw [List.foldl_cons, ih (fun J' hJ => h J' (List.mem_cons_of_mem _ hJ)),
      addPass_col S rows (h J List.mem_cons_self) rs x hx]

lemma chunks_row (S : NSOrbit.LapRnd123Total.Sizes I) (rows : List ℕ) (nd : rows.Nodup) (x : ℕ)
    (w : ∀ J < I.nChunks, ∀ y, I.lo J ≤ y → y < I.hi J → ∀ c < nParts I.cx,
      (I.residual M Lb J x y c).IsFin ∧ |(I.residual M Lb J x y c).val| ≤ 40)
    (Js : List ℕ) (h : ∀ J ∈ Js, J < I.nChunks) (rs : (ℕ → Float64Val) × (ℕ → Float64Val)) (N : ℕ)
    (hr : Le (rs.1 x) N) (small : N + 20480 * (Js.map fun J => I.hi J - I.lo J).sum ≤ 2 ^ 40) :
    Le ((Js.foldl (fun rs J => I.addPass M Lb rows J rs) rs).1 x)
      (N + 20480 * (Js.map fun J => I.hi J - I.lo J).sum) := by
  induction Js generalizing rs N with
  | nil => simpa using hr
  | cons J Js ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add] at small ⊢
    have hJ := h J List.mem_cons_self
    obtain ⟨ch, -⟩ := chunk_bounds S hJ
    have wid := chain_widths _ _ _ ch
    have step : Le ((I.addPass M Lb rows J rs).1 x) (N + 20480 * (I.hi J - I.lo J)) := by
      unfold PackedInput.addPass sumsRows
      have bound := blocks_le M I.cx (I.residual M Lb J) 16384 (by norm_num) rows nd x
        (blocksOf I.block (I.hi J - I.lo J) (I.lo J) (I.hi J)) (fun b hb y y1 y2 c hc => by
          have := NSOrbit.LapRnd121Sums.chain_mem ch b hb
          exact w J hJ y (by omega) (by omega) c hc) rs N hr (by rw [wid]; omega)
      rwa [wid] at bound
    rw [List.foldl_cons, ← Nat.add_assoc]
    exact ih (fun J' hJ' => h J' (List.mem_cons_of_mem _ hJ')) _ _ step (by omega)

/-- **`pivot_tiles` adds nothing into a row of `R`.** -/
lemma rPivot_rest (S : NSOrbit.LapRnd123Total.Sizes I) (rp : 0 < I.rowsPivot) (g x : ℕ) (hx : I.k ≤ x) :
    I.rPivot M Lb g x = float64Zero := by
  unfold PackedInput.rPivot
  refine (fold_fix _ _ x (fun J hJ r => ?_) zeroVec).trans rfl
  have hJ' := List.mem_range.1 hJ
  obtain ⟨ch, top⟩ := chunk_bounds S hJ'
  dsimp only
  rw [fold_fix _ _ x (fun pass hp r => ?_)]
  · split_ifs with g0
    · unfold sumsFirst
      refine fold_fix _ _ x (fun b hb r => ?_) r
      have inb := NSOrbit.LapRnd121Sums.chain_mem ch b hb
      have square : addSquare M I.cx (I.residual M Lb J) b.1 b.2 r x = r x := by
        unfold addSquare
        rw [colSums_other M _ _ _ _ _ _ _ x (by omega), rowSums_other]
        rw [NSOrbit.LapRnd118F.mem_rowRange]
        omega
      refine Eq.trans ?_ square
      unfold addPanelSame
      refine fold_fix _ _ x (fun part hp r => ?_) _
      rw [colSums_other M _ _ _ _ _ _ _ x (by omega), rowSums_other]
      intro mem
      have := NSOrbit.LapRnd118F.mem_rowRange.1 (mem_chunk (by norm_num) hp mem)
      omega
    · rfl
  · have out : x ∉ pass.filter fun i => I.hi J ≤ i := by
      intro mem
      have inp := (List.mem_filter.1 mem).1
      have := mem_chunk rp hp inp
      have := (NSOrbit.LapRnd118F.mem_rowRange.1 (List.mem_filter.1 this).1).2
      omega
    split_ifs
    · rfl
    · unfold PackedInput.addAtRows
      rw [if_neg out, addPass_col S _ hJ' _ x hx]

/-- **The sum `r` of one card on a row of `R`.** Only the card that owns the row adds into it. -/
lemma rCard_le (S : NSOrbit.LapRnd123Total.Sizes I) (rp : 0 < I.rowsPivot) (rx : 0 < I.rowsX) (g x : ℕ)
    (hx : I.k ≤ x)
    (w : ∀ J < I.nChunks, ∀ y, I.lo J ≤ y → y < I.hi J → ∀ c < nParts I.cx,
      (I.residual M Lb J x y c).IsFin ∧ |(I.residual M Lb J x y c).val| ≤ 40) :
    Le (I.rCard M Lb g x) (if I.owner x = g then 20480 * I.k else 0) := by
  have kn : I.k ≤ 2 ^ 21 := le_trans S.kn S.n
  have total : ((List.range I.nChunks).map fun J => I.hi J - I.lo J).sum ≤ I.k :=
    le_trans (widths_le I _) (min_le_left _ _)
  set parts := I.restPasses g with hparts
  have flat : parts.flatten = (rowRange I.k I.n).filter fun i => I.owner i = g := by
    rw [hparts]
    exact NSOrbit.LapRnd118F.toChunks_flatten _ _ rx
  have nd : ((rowRange I.k I.n).filter fun i => I.owner i = g).Nodup :=
    (List.nodup_range.map (add_right_injective I.k)).filter _
  have once : 20480 * I.k * parts.flatten.count x ≤ if I.owner x = g then 20480 * I.k else 0 := by
    rw [flat]
    split_ifs with own
    · exact le_trans (Nat.mul_le_mul_left _ (List.nodup_iff_count_le_one.1 nd x)) (Nat.mul_one _).le
    · rw [List.count_eq_zero.2 fun mem => own (by simpa using (List.mem_filter.1 mem).2), Nat.mul_zero]
  have cap : (if I.owner x = g then 20480 * I.k else 0) ≤ 2 ^ 36 := by
    split_ifs
    · norm_num at kn ⊢
      omega
    · exact Nat.zero_le _
  have start : Le (I.rPivot M Lb g x) 0 := by
    rw [rPivot_rest S rp g x hx]
    exact le_zero 0
  have inchunks : ∀ J ∈ List.range I.nChunks, J < I.nChunks := fun J hJ => List.mem_range.1 hJ
  have sub : ∀ p ∈ parts, p.Nodup := fun p hp => by
    refine List.Nodup.sublist (List.sublist_flatten_of_mem hp) ?_
    rw [flat]; exact nd
  have := fold_count (fun rows r => PackedInput.addAtRows M rows
      ((List.range I.nChunks).foldl (fun rs J => I.addPass M Lb rows J rs) (zeroVec, r)).2
      ((List.range I.nChunks).foldl (fun rs J => I.addPass M Lb rows J rs) (zeroVec, r)).1)
    x (20480 * I.k) parts
    (fun p hp mem r N hr small => by
      unfold PackedInput.addAtRows
      rw [if_pos mem, chunks_col S p _ inchunks (zeroVec, r) x hx]
      have row := chunks_row S p (sub p hp) x w _ inchunks (zeroVec, r) 0 (le_zero 0)
        (by norm_num at kn ⊢; omega)
      exact add_rn_le M hr (row.mono (by omega)) small)
    (fun p _ out r => by
      unfold PackedInput.addAtRows
      rw [if_neg out, chunks_col S p _ inchunks (zeroVec, r) x hx])
    (I.rPivot M Lb g) 0 start (by norm_num at cap ⊢; omega)
  exact this.mono (by omega)

end Passes

/-! ## 5. The sum over the cards -/

lemma tree_le (M : ArithModel) : ∀ T : NSOrbit.OutsideFactsV2.SumTree, (∀ v ∈ T.leafVals, v.IsFin ∧ 0 ≤ v.val) →
    (T.leafVals.map fun v => ⌈v.val⌉₊).sum ≤ 2 ^ 40 →
    Le (T.evalRN M) (T.leafVals.map fun v => ⌈v.val⌉₊).sum
  | .leaf a, h, _ => by
    have := h a (by simp [NSOrbit.OutsideFactsV2.SumTree.leafVals])
    simp only [NSOrbit.OutsideFactsV2.SumTree.leafVals, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero]
    exact ⟨this.1, this.2, Nat.le_ceil _⟩
  | .add t1 t2, h, small => by
    simp only [NSOrbit.OutsideFactsV2.SumTree.leafVals, List.map_append, List.sum_append] at small ⊢
    have a := tree_le M t1 (fun v hv => h v (by
      simp only [NSOrbit.OutsideFactsV2.SumTree.leafVals, List.mem_append]; exact Or.inl hv)) (by omega)
    have b := tree_le M t2 (fun v hv => h v (by
      simp only [NSOrbit.OutsideFactsV2.SumTree.leafVals, List.mem_append]; exact Or.inr hv)) (by omega)
    exact add_rn_le M a b small

/-- **The sum `r` over the cards on a row of `R`** (line 1136). The number of cards does not enter. -/
lemma rAll_le {M : ArithModel} {Lb : ArithLibsV5} {I : PackedInput} (hO : OutsideFactsV5 M Lb)
    (S : NSOrbit.LapRnd123Total.Sizes I) (rp : 0 < I.rowsPivot) (rx : 0 < I.rowsX) (site x : ℕ) (hx : I.k ≤ x)
    (w : ∀ J < I.nChunks, ∀ y, I.lo J ≤ y → y < I.hi J → ∀ c < nParts I.cx,
      (I.residual M Lb J x y c).IsFin ∧ |(I.residual M Lb J x y c).val| ≤ 40) :
    Le (I.rAll M Lb site x) (20480 * I.k) := by
  have kn : I.k ≤ 2 ^ 21 := le_trans S.kn S.n
  have card := fun g => rCard_le (M := M) (Lb := Lb) S rp rx g x hx w
  unfold PackedInput.rAll
  split_ifs with one
  · exact (card 0).mono (by split_ifs <;> omega)
  · unfold NSOrbit.Rnd2aDefs.cardSum
    rw [dif_pos S.cards]
    obtain ⟨T, perm, eq⟩ := hO.out6_torch_numpy.2.2.2.1 site I.cards S.cards
      (fun g : Fin I.cards => I.rCard M Lb g x)
    rw [eq]
    have leaves : ∀ v ∈ T.leafVals, v.IsFin ∧ 0 ≤ v.val := by
      intro v hv
      obtain ⟨g, rfl⟩ := List.mem_ofFn.1 (perm.mem_iff.1 hv)
      exact ⟨(card g).1, (card g).2.1⟩
    have own : I.owner x < I.cards := Nat.mod_lt _ S.cards
    have few : (T.leafVals.map fun v => ⌈v.val⌉₊).sum ≤ 20480 * I.k := by
      rw [(perm.map _).sum_eq, List.map_ofFn, List.sum_ofFn]
      refine le_trans (Finset.sum_le_sum (g := fun g : Fin I.cards =>
        if (⟨I.owner x, own⟩ : Fin I.cards) = g then 20480 * I.k else 0) fun g _ => ?_) ?_
      · refine le_trans (Nat.ceil_le.2 (card g).2.2) (le_of_eq ?_)
        exact if_congr ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩ rfl rfl
      · rw [Finset.sum_ite_eq]
        simp
    exact (tree_le M T leaves (le_trans few (by norm_num at kn ⊢; omega))).mono few

end elimination.packed_stored
