import Audit.Common.Assumptions
import NSOrbit.Proofs.Rnd04Main
import NSOrbit.Proofs.Rnd05Main
import Mathlib.Tactic.IrreducibleDef

/-!
# `arith/kernels/exact_arith.cuh`: sums and products with their exact rounding error, sums over many threads

Page: `exact_arith.md`. `M` is the rounded arithmetic of the card. The rounded operations of lines 18-24 are
`M.add_rn`, `M.sub_rn`, `M.mul_rn`, `M.fma_rn`, `M.add_ru`, `M.mul_ru`, `M.fma_ru` (standing assumptions).
`pow2i` and `plus_infinity` do not round; they stand only on the page.

For each other function: a definition that follows its steps, and one theorem `name.contract` that says all that the
page concludes.
Functions with two outputs return a pair here. In the program the two are written into variables of the caller,
which must be different.

A function that all threads of a group call together takes the numbers of all threads and returns the results of
all threads. The exchange between threads, the warps of a block and the shared memory are standing assumptions
(`Assume.cuda`).
-/

open NSOrbit NSOrbit.KitFloat
open Assume.cuda (by_warp write_shared read_shared exists_write_shared exists_read_shared)

namespace arith.kernels.exact_arith

/-- `sum_exact`, lines 33-41. Returns the rounded sum `s` and its error `e`. -/
noncomputable irreducible_def sum_exact (M : ArithModel) (a b : Float64Val) : Float64Val × Float64Val :=
  let sum := M.add_rn a b
  let bv := M.sub_rn sum a
  let av := M.sub_rn sum bv
  let err := M.add_rn (M.sub_rn a av) (M.sub_rn b bv)
  (sum, err)

/-- The steps are those of the supporting definition. Only for proofs that still use a supporting theorem. -/
theorem sum_exact_eq_old (M : ArithModel) (a b : Float64Val) : sum_exact M a b = sumExact M a b := by
  rw [sum_exact_def]; rfl

/-- The part of the contract that the supporting theorem gives. -/
private lemma sum_exact_finite (M : ArithModel) {a b s e : Float64Val} (out : sum_exact M a b = (s, e)) :
    (s.IsFin → a.IsFin ∧ b.IsFin ∧ s.val = M.rn (a.val + b.val)) ∧
    (e.IsFin → s.IsFin ∧ s.val + e.val = a.val + b.val ∧ |e.val| ≤ u * |s.val|) ∧
    (s.IsFin → |b.val| < omegaMax → e.IsFin) := by
  rw [sum_exact_eq_old] at out
  have hs : s = M.add_rn a b := (congrArg Prod.fst out).symm
  obtain ⟨h1, h2, h3⟩ := (rnd_04 M a b).1
  rw [out] at h1 h2 h3
  have fin : s.IsFin → a.IsFin ∧ b.IsFin ∧ s.val = M.rn (a.val + b.val) := by
    intro h; rw [hs] at h ⊢
    exact ⟨(add_rn_isFin_args M h).1, (add_rn_isFin_args M h).2, add_rn_val M h⟩
  refine ⟨fin, fun he => ?_, fun h hb => ?_⟩
  · have h : s.IsFin := by by_contra h; exact h1 (Or.inl h) he
    obtain ⟨sv, hsv, rfl⟩ := exists_finite_of_isFin h
    obtain ⟨ev, hev, rfl⟩ := exists_finite_of_isFin he
    obtain ⟨av, ha, bv, hb, rfl, rfl, -, e1, e2⟩ := h2 _ _ _ _ rfl
    exact ⟨trivial, e1, e2⟩
  · obtain ⟨fa, fb, -⟩ := fin h
    obtain ⟨sv, hsv, rfl⟩ := exists_finite_of_isFin h
    obtain ⟨av, ha, rfl⟩ := exists_finite_of_isFin fa
    obtain ⟨bv, hb', rfl⟩ := exists_finite_of_isFin fb
    exact h3 _ _ _ _ _ _ rfl rfl rfl hb

private lemma round_ne_nan (M : ArithModel) (x : ℝ) : roundRNVal M.rn M.rn_mem x ≠ .nan := by
  unfold roundRNVal; split_ifs <;> simp

private lemma sum_exact_not_finite (M : ArithModel) {a b s e : Float64Val} (out : sum_exact M a b = (s, e)) :
    s = M.add_rn a b ∧ (¬ (a.IsFin ∧ b.IsFin ∧ s.IsFin) → e = .nan) := by
  rw [sum_exact_def] at out
  simp only [Prod.mk.injEq] at out
  obtain ⟨rfl, rfl⟩ := out
  refine ⟨rfl, fun h => ?_⟩
  simp only [M.add_rn_eq, M.sub_rn_eq] at h ⊢
  rcases a with ⟨x, hx⟩ | _ | _ | _ <;> rcases b with ⟨y, hy⟩ | _ | _ | _
  · simp only [ieeeAdd] at h ⊢
    rcases hs : roundRNVal M.rn M.rn_mem (x + y) with ⟨v, hv⟩ | _ | _ | _
    · rw [hs] at h; exact absurd ⟨trivial, trivial, trivial⟩ h
    · simp [Float64Val.neg]
    · simp [Float64Val.neg]
    · exact absurd hs (round_ne_nan M _)
  all_goals simp [ieeeAdd, Float64Val.neg]

/-- `s` is always the result of the rounded addition; if it is finite, so are `a` and `b`, and it is their sum rounded to
nearest. 1. If `e` is finite, so is `s`, and `s + e` is the sum without error. 2. If `a`, `b` or `s` is not finite, then `e`
is "not a number". 3. If `s` is finite, so is `e`, except possibly if `|b|` is the largest finite number. -/
theorem sum_exact.contract (M : ArithModel) {a b s e : Float64Val} (out : sum_exact M a b = (s, e)) :
    s = M.add_rn a b ∧
    (s.IsFin → a.IsFin ∧ b.IsFin ∧ s.val = M.rn (a.val + b.val)) ∧
    (e.IsFin → s.IsFin ∧ s.val + e.val = a.val + b.val ∧ |e.val| ≤ u * |s.val|) ∧
    (¬ (a.IsFin ∧ b.IsFin ∧ s.IsFin) → e = .nan) ∧
    (s.IsFin → |b.val| < omegaMax → e.IsFin) := by
  obtain ⟨h1, h2, h3⟩ := sum_exact_finite M out
  obtain ⟨h4, h5⟩ := sum_exact_not_finite M out
  exact ⟨h4, h1, h2, h5, h3⟩

/-- `sum_exact_ordered`, lines 44-50. Returns the rounded sum `s` and its error `e`. -/
noncomputable irreducible_def sum_exact_ordered (M : ArithModel) (a b : Float64Val) : Float64Val × Float64Val :=
  let sum := M.add_rn a b
  let err := M.sub_rn b (M.sub_rn sum a)
  (sum, err)

/-- The steps are those of the supporting definition. Only for proofs that still use a supporting theorem. -/
theorem sum_exact_ordered_eq_old (M : ArithModel) (a b : Float64Val) :
    sum_exact_ordered M a b = sumExactOrdered M a b := by
  rw [sum_exact_ordered_def]; rfl

/-- `s` is always the result of the rounded addition. If `e` is finite, so are `a`, `b` and `s`. Both hold without an
assumption on the order. Now let `|b| ≤ |a|` or `a = 0` if both are finite, and let `s` be finite. Then all numbers are
finite, `s` is the sum rounded to nearest, and `s + e` is the sum without error. -/
theorem sum_exact_ordered.contract (M : ArithModel) {a b s e : Float64Val} (out : sum_exact_ordered M a b = (s, e)) :
    s = M.add_rn a b ∧
    (e.IsFin → a.IsFin ∧ b.IsFin ∧ s.IsFin) ∧
    ((a.IsFin → b.IsFin → |b.val| ≤ |a.val| ∨ a.val = 0) → s.IsFin →
      a.IsFin ∧ b.IsFin ∧ e.IsFin ∧ s.val = M.rn (a.val + b.val) ∧
      s.val + e.val = a.val + b.val ∧ |e.val| ≤ u * |s.val|) := by
  have hs : s = M.add_rn a b := by rw [sum_exact_ordered_def] at out; exact (congrArg Prod.fst out).symm
  refine ⟨hs, fun he => ?_, fun ordered h => ?_⟩
  · rw [sum_exact_ordered_def] at out
    simp only [Prod.mk.injEq] at out
    obtain ⟨rfl, rfl⟩ := out
    have fs := (sub_rn_isFin_args M (sub_rn_isFin_args M he).2).1
    exact ⟨(add_rn_isFin_args M fs).1, (add_rn_isFin_args M fs).2, fs⟩
  rw [sum_exact_ordered_eq_old] at out
  obtain ⟨-, h2, h3⟩ := (rnd_04 M a b).2 (by rintro av ha bv hb rfl rfl; exact ordered trivial trivial)
  rw [out] at h2 h3
  have h' := h
  rw [hs] at h'
  obtain ⟨fa, fb⟩ := add_rn_isFin_args M h'
  obtain ⟨sv, hsv, rfl⟩ := exists_finite_of_isFin h
  obtain ⟨av, ha, rfl⟩ := exists_finite_of_isFin fa
  obtain ⟨bv, hb, rfl⟩ := exists_finite_of_isFin fb
  have fe : e.IsFin := h3 _ _ _ _ _ _ rfl rfl rfl
  obtain ⟨ev, hev, rfl⟩ := exists_finite_of_isFin fe
  obtain ⟨av', ha', bv', hb', ea, eb, e0, e1, e2⟩ := h2 _ _ _ _ rfl
  cases ea; cases eb
  exact ⟨trivial, trivial, trivial, e0, e1, e2⟩

/-! ### `prod_exact` -/

/-- `prod_exact`, lines 53-59. Returns the rounded product `p` and its error `e`. -/
noncomputable irreducible_def prod_exact (M : ArithModel) (a b : Float64Val) : Float64Val × Float64Val :=
  let prod := M.mul_rn a b
  let err := M.fma_rn a b prod.neg
  (prod, err)

/-- A number of modulus at most `etaMin / 2` is rounded to 0; at `etaMin / 2` because 0 is even. -/
private lemma rn_tiny (M : ArithModel) {x : ℝ} (hx : |x| ≤ etaMin / 2) : M.rn x = 0 := by
  by_contra hne
  have hη := etaMin_pos
  have near := M.rn_nearest x 0 isFloat64Unbounded_zero
  rw [zero_sub, abs_neg] at near
  have tri : |M.rn x| - |x| ≤ |M.rn x - x| := abs_sub_abs_le_abs_sub _ _
  -- a number of the grid is `n * etaMin` with a whole number `n`
  have grid : ∀ (m e : ℤ) (c : ℝ), -1074 ≤ e → c ≤ |(m : ℝ)| → c * etaMin ≤ |(m : ℝ) * (2 : ℝ) ^ e| := by
    intro m e c he hc
    have hp : etaMin ≤ (2 : ℝ) ^ e := zpow_le_zpow_right₀ (by norm_num) he
    rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) e)]
    exact mul_le_mul hc hp hη.le (abs_nonneg _)
  have one : etaMin ≤ |M.rn x| := by
    obtain ⟨m, e, -, he, h⟩ := M.rn_mem x
    rw [h] at hne ⊢
    have hm : m ≠ 0 := by rintro rfl; simp at hne
    simpa using grid m e 1 he (by exact_mod_cast Int.one_le_abs hm)
  have even := M.rn_tie_even x 0 isFloat64Unbounded_zero (by rw [zero_sub, abs_neg]; linarith) (Ne.symm hne)
  rcases even with h | ⟨m, e, ⟨k, rfl⟩, -, he, -, h⟩
  · exact hne h
  · have hk : k ≠ 0 := by rintro rfl; simp at h; exact hne h
    have h2 : (2 : ℝ) ≤ |((k + k : ℤ) : ℝ)| := by
      have := Int.one_le_abs hk
      have h' : (2 : ℤ) ≤ |k + k| := by rw [← two_mul, abs_mul]; norm_num; omega
      exact_mod_cast h'
    have := grid (k + k) e 2 he h2
    rw [← h] at this
    linarith

/-- The rounded error of a rounding is at most `u` times the rounded number. -/
private lemma rn_rest_le (M : ArithModel) (x : ℝ) : |M.rn (x - M.rn x)| ≤ u * |M.rn x| := by
  have facts := Facts.facts M
  have zero : |x - M.rn x| ≤ etaMin / 2 → |M.rn (x - M.rn x)| ≤ u * |M.rn x| := fun h => by
    rw [rn_tiny M h, abs_zero]; exact mul_nonneg u_nonneg (abs_nonneg _)
  by_cases hx : |x| < (2 : ℝ) ^ (-1022 : ℤ)
  · refine zero ?_
    rw [abs_sub_comm]
    refine ((facts.2.2.2.1 x).2).trans (max_le ?_ le_rfl)
    rw [etaMin_half_eq_u_mul]
    exact mul_le_mul_of_nonneg_left hx.le u_nonneg
  push Not at hx
  have pos : 0 < |x| := lt_of_lt_of_le (by positivity) hx
  obtain ⟨L, lo, hi⟩ : ∃ L : ℤ, (2 : ℝ) ^ L ≤ |x| ∧ |x| < (2 : ℝ) ^ (L + 1) :=
    ⟨Int.log 2 |x|, by exact_mod_cast Int.zpow_log_le_self (b := 2) (by norm_num) pos,
      by exact_mod_cast Int.lt_zpow_succ_log_self (b := 2) (by norm_num) |x|⟩
  have hL : -1022 ≤ L := by
    by_contra h
    have : (2 : ℝ) ^ (L + 1) ≤ (2 : ℝ) ^ (-1022 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith
  have err : |x - M.rn x| ≤ u * (2 : ℝ) ^ L := by
    rw [abs_sub_comm]; exact facts.2.2.1 L x hL hi.le
  have big : (2 : ℝ) ^ L ≤ |M.rn x| := by
    rw [← rn_abs]; exact le_rn_of_le M (isFloat64Unbounded_zpow (by omega)) lo
  rcases eq_or_lt_of_le hL with rfl | hL'
  · exact zero (by rwa [etaMin_half_eq_u_mul])
  · have hu : u * (2 : ℝ) ^ L = (2 : ℝ) ^ (L - 53) := by
      rw [u_eq, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
    rw [hu] at err
    refine (abs_rn_le_of_abs_le M (isFloat64Unbounded_zpow (by omega)) err).trans ?_
    rw [← hu]
    exact mul_le_mul_of_nonneg_left big u_nonneg

/-- `p` is the rounded product, and `e` is finite exactly if `p` is. If they are finite, so are `a` and `b`, the error
of `p + e` is at most `etaMin / 2`, and it is 0 if `a b` is 0 or not very small. If `a b` is below the normal range,
then `e = 0`. -/
theorem prod_exact.contract (M : ArithModel) {a b p e : Float64Val} (out : prod_exact M a b = (p, e)) :
    p = M.mul_rn a b ∧ (e.IsFin ↔ p.IsFin) ∧
    (p.IsFin → a.IsFin ∧ b.IsFin ∧ p.val = M.rn (a.val * b.val) ∧
      |a.val * b.val - p.val - e.val| ≤ etaMin / 2 ∧
      (a.val * b.val = 0 ∨ (2 : ℝ) ^ (-969 : ℤ) ≤ |a.val * b.val| → p.val + e.val = a.val * b.val) ∧
      (|a.val * b.val| < (2 : ℝ) ^ (-1022 : ℤ) → e.val = 0) ∧
      |e.val| ≤ u * |p.val|) := by
  rw [prod_exact_def] at out
  simp only [Prod.mk.injEq] at out
  obtain ⟨hp, he⟩ := out
  refine ⟨hp.symm, ?_⟩
  rw [hp] at he
  have main : p.IsFin → e.IsFin ∧ a.IsFin ∧ b.IsFin ∧ p.val = M.rn (a.val * b.val) ∧
      e.val = M.rn (a.val * b.val - M.rn (a.val * b.val)) := by
    intro h
    have hab : a.IsFin ∧ b.IsFin := mul_rn_isFin_args M (hp ▸ h)
    have pv : p.val = M.rn (a.val * b.val) := by rw [← hp]; exact mul_rn_val M (hp ▸ h)
    have fe : e.IsFin := by
      rw [← he, fma_rn_finite M hab.1 hab.2 (isFin_neg_iff.2 h), val_neg, ← sub_eq_add_neg, roundRNVal_isFin_iff, pv]
      have h1 := rn_rest_le M (a.val * b.val)
      have h2 := abs_val_le_omegaMax h
      rw [pv] at h2
      nlinarith [abs_nonneg (M.rn (a.val * b.val)), u_lt_one]
    refine ⟨fe, hab.1, hab.2, pv, ?_⟩
    rw [← he, fma_rn_val M (he ▸ fe), val_neg, ← sub_eq_add_neg, pv]
  refine ⟨⟨fun h => isFin_neg_iff.1 (fma_rn_isFin_args M (he ▸ h)).2.2, fun h => (main h).1⟩, fun h => ?_⟩
  obtain ⟨-, fa, fb, pv, ev⟩ := main h
  obtain ⟨-, exact_, near, tiny⟩ := rnd_05 M a.val b.val (isFloat64_val fa) (isFloat64_val fb) (pv ▸ isFloat64_val h)
  refine ⟨fa, fb, pv, ?_, fun hab => ?_, fun hab => ?_, ?_⟩
  · rw [pv, ev, abs_sub_comm]; exact near
  · rw [pv, ev, exact_ hab]; ring
  · rw [ev]; exact tiny hab
  · rw [pv, ev]; exact rn_rest_le M _

/-! ### `warp_sum_ru`: a sum over the 32 threads of a warp -/

/-- `warp_sum_ru`, lines 63-68, called by all 32 threads of a warp together. `s k` is the number that thread `k`
brings; the value at `k` is what thread `k` gets back. In each round every thread adds the number of the thread at
distance `stride`. -/
noncomputable irreducible_def warp_sum_ru (M : ArithModel) (s : Fin 32 → Float64Val) : Fin 32 → Float64Val :=
  [16, 8, 4, 2, 1].foldl (fun s stride k => M.add_ru (s k) (Assume.cuda.shfl_xor s stride k)) s

/-- Before the round with distance `d` each thread has a bound for the sum over the threads whose number leaves the
same rest modulo `2 d`; after it, modulo `d`. -/
private def Partial (x : Fin 32 → Float64Val) (d : ℕ) (s : Fin 32 → Float64Val) : Prop :=
  ∀ k, NonNegOrInf (s k) ∧ ((s k).IsFin → (∀ i : Fin 32, i.val % d = k.val % d → (x i).IsFin) ∧
    ∑ i : Fin 32 with i.val % d = k.val % d, (x i).val ≤ (s k).val)

/-- One round. `split`: the threads that count after the round are those of the two partners before it, and no thread
is counted twice. -/
private lemma Partial.round (M : ArithModel) {x s : Fin 32 → Float64Val} {d D : ℕ} (stride : Fin 32)
    (split : ∀ k i : Fin 32, (i.val % d = k.val % d ↔ i.val % D = k.val % D ∨ i.val % D = (k ^^^ stride).val % D) ∧
      ¬ (i.val % D = k.val % D ∧ i.val % D = (k ^^^ stride).val % D))
    (h : Partial x D s) : Partial x d fun k => M.add_ru (s k) (Assume.cuda.shfl_xor s stride k) := by
  intro k
  obtain ⟨n1, f1⟩ := h k
  obtain ⟨n2, f2⟩ := h (k ^^^ stride)
  refine ⟨nonNegOrInf_add_ru M n1 n2, fun hf => ?_⟩
  obtain ⟨a1, a2⟩ := add_ru_isFin_args M hf
  obtain ⟨g1, b1⟩ := f1 a1
  obtain ⟨g2, b2⟩ := f2 a2
  refine ⟨fun i hi => (((split k i).1).1 hi).elim (g1 i) (g2 i), ?_⟩
  have sets : (Finset.univ.filter fun i : Fin 32 => i.val % d = k.val % d) =
      (Finset.univ.filter fun i : Fin 32 => i.val % D = k.val % D) ∪
        Finset.univ.filter fun i : Fin 32 => i.val % D = (k ^^^ stride).val % D := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; exact (split k i).1
  have disj : Disjoint (Finset.univ.filter fun i : Fin 32 => i.val % D = k.val % D)
      (Finset.univ.filter fun i : Fin 32 => i.val % D = (k ^^^ stride).val % D) := by
    rw [Finset.disjoint_filter]; exact fun i _ h1 h2 => (split k i).2 ⟨h1, h2⟩
  rw [sets, Finset.sum_union disj]
  exact (add_le_add b1 b2).trans (le_add_ru_val M hf)

/-- No thread brings a negative number or `-∞`. Then this holds for the result of **every** thread, and if it is
finite, then all 32 numbers are finite and it is at least their exact sum. -/
theorem warp_sum_ru.contract (M : ArithModel) {x s : Fin 32 → Float64Val} (x_nonneg : ∀ k, NonNegOrInf (x k))
    (out : warp_sum_ru M x = s) (k : Fin 32) :
    NonNegOrInf (s k) ∧ ((s k).IsFin → (∀ i, (x i).IsFin) ∧ ∑ i, (x i).val ≤ (s k).val) := by
  have start : Partial x 32 x := fun k => by
    have same : ∀ i : Fin 32, i.val % 32 = k.val % 32 ↔ i = k := fun i => by rw [Fin.ext_iff]; omega
    refine ⟨x_nonneg k, fun hf => ⟨fun i hi => (same i).1 hi ▸ hf, ?_⟩⟩
    simp only [same, Finset.sum_filter, Finset.sum_ite_eq', Finset.mem_univ, if_true, le_refl]
  have r16 := start.round M (d := 16) 16 (by decide +kernel)
  have r8 := r16.round M (d := 8) 8 (by decide +kernel)
  have r4 := r8.round M (d := 4) 4 (by decide +kernel)
  have r2 := r4.round M (d := 2) 2 (by decide +kernel)
  have r1 := r2.round M (d := 1) 1 (by decide +kernel)
  rw [← out, warp_sum_ru_def]
  simpa [Nat.mod_one] using r1 k

/-- A consequence: the sum is 0 only if all 32 numbers are 0. -/
theorem warp_sum_ru.eq_zero (M : ArithModel) {x s : Fin 32 → Float64Val} (x_nonneg : ∀ k, NonNegOrInf (x k))
    (out : warp_sum_ru M x = s) {k : Fin 32} (fin : (s k).IsFin) (zero : (s k).val = 0) (i : Fin 32) :
    (x i).IsFin ∧ (x i).val = 0 := by
  obtain ⟨all, bound⟩ := (warp_sum_ru.contract M x_nonneg out k).2 fin
  have nonneg : ∀ i ∈ Finset.univ, 0 ≤ (x i).val := fun i _ => (x_nonneg i).2 (all i)
  exact ⟨all i, (Finset.sum_eq_zero_iff_of_nonneg nonneg).1
    (le_antisymm (zero ▸ bound) (Finset.sum_nonneg nonneg)) i (Finset.mem_univ _)⟩

/-! ### `block_sum_ru`: a sum over all threads of a block -/

/-- `block_sum_ru`, lines 72-84, called by all `B` threads of a block together. `s τ` is the number of thread `τ`, and
`per_warp` is the shared array with its content before the call. Returns the results of all threads and the array
after the call. The two barriers (lines 78 and 81) enclose the writes. -/
noncomputable irreducible_def block_sum_ru (M : ArithModel) {B P : ℕ} (full : 32 ∣ B) (s : Fin B → Float64Val)
    (per_warp : Fin P → Float64Val) : Prog ((Fin B → Float64Val) × (Fin P → Float64Val)) := do
  let s := by_warp full (warp_sum_ru M) s
  let warp := fun τ : Fin B => τ.val / 32
  let k := fun τ : Fin B => τ.val % 32
  let n_warps := (B + 31) / 32
  let per_warp ← write_shared per_warp fun τ => if k τ = 0 then some (warp τ, s τ) else none
  let s ← Prog.each fun τ => if k τ < n_warps then read_shared per_warp (k τ) else pure float64Zero
  pure (by_warp full (warp_sum_ru M) s, per_warp)

/-- The call has a result, whatever the numbers are. -/
theorem block_sum_ru.exists_result (M : ArithModel) {B P : ℕ} (full : 32 ∣ B) (x : Fin B → Float64Val)
    (per_warp : Fin P → Float64Val) : ∃ r, r ∈ block_sum_ru M full x per_warp := by
  rw [block_sum_ru_def]
  refine Prog.exists_bind (exists_write_shared _ _) fun _ _ =>
    Prog.exists_bind (Prog.exists_each fun τ => ?_) fun _ _ => Prog.exists_pure _
  have : Nonempty Float64Val := ⟨.nan⟩
  split_ifs
  · exact exists_read_shared _ _
  · exact Prog.exists_pure _

/-- The steps of a call: `y` are the sums over the warps, `z` the numbers of the second round. -/
private lemma block_steps (M : ArithModel) {B P : ℕ} (full : 32 ∣ B) (places : B / 32 ≤ P)
    {x s : Fin B → Float64Val} {per_warp after : Fin P → Float64Val}
    (out : (s, after) ∈ block_sum_ru M full x per_warp) :
    ∃ z : Fin B → Float64Val, s = by_warp full (warp_sum_ru M) z ∧
      (∀ (j : Fin P) (h : j.val < B / 32), after j = by_warp full (warp_sum_ru M) x ⟨32 * j.val, by omega⟩) ∧
      (∀ j : Fin P, B / 32 ≤ j.val → after j = per_warp j) ∧
      (∀ (τ : Fin B) (h : τ.val % 32 < B / 32), z τ = after ⟨τ.val % 32, by omega⟩) ∧
      ∀ τ : Fin B, B / 32 ≤ τ.val % 32 → z τ = float64Zero := by
  have hW : (B + 31) / 32 = B / 32 := by omega
  rw [block_sum_ru_def] at out
  simp only [Prog.mem_bind, Prog.mem_each, Prog.mem_pure, Prod.mk.injEq, hW] at out
  obtain ⟨new, hw, z, hz, rfl, rfl⟩ := out
  have hw := hw (by
    intro τ j v h
    beta_reduce at h
    split_ifs at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    have := τ.isLt; omega)
  beta_reduce at hw
  refine ⟨z, rfl, fun j hj => ?_, fun j hj => ?_, fun τ hτ => ?_, fun τ hτ => ?_⟩
  · rcases hw j with ⟨τ, h⟩ | ⟨h, -⟩
    · split_ifs at h with h0
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]
      congr 1; apply Fin.ext; simp only; omega
    · refine absurd ?_ (h ⟨32 * j.val, by omega⟩ (by_warp full (warp_sum_ru M) x ⟨32 * j.val, by omega⟩))
      rw [if_pos (show 32 * j.val % 32 = 0 by omega)]
      simp only [Option.some.injEq, Prod.mk.injEq, and_true]; omega
  · rcases hw j with ⟨τ, h⟩ | ⟨-, h⟩
    · split_ifs at h with h0
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      have := τ.isLt; omega
    · exact h
  · have := hz τ
    rw [if_pos hτ] at this
    exact this _
  · have := hz τ
    rw [if_neg (by omega)] at this
    exact this

/-- The threads of warp `w` are the 32 threads `32 w + k`. -/
private lemma sum_warp {B : ℕ} (full : 32 ∣ B) (g : Fin B → ℝ) (w : ℕ) (hw : w < B / 32) :
    ∑ i : Fin B with i.val / 32 = w, g i = ∑ k : Fin 32, g ⟨w * 32 + k.val, by have := k.isLt; omega⟩ := by
  symm
  refine Finset.sum_bij (fun k _ => ⟨w * 32 + k.val, by have := k.isLt; omega⟩) ?_ ?_ ?_ fun _ _ => rfl
  · intro k _
    have := k.isLt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · intro k _ l _ h
    simp only [Fin.mk.injEq] at h
    apply Fin.ext; omega
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨⟨i.val % 32, by omega⟩, Finset.mem_univ _, by apply Fin.ext; simp only; omega⟩

/-- The contract of `warp_sum_ru`, for the threads of a block. -/
private lemma warps (M : ArithModel) {B : ℕ} (full : 32 ∣ B) {x : Fin B → Float64Val}
    (hx : ∀ τ, NonNegOrInf (x τ)) (τ : Fin B) :
    NonNegOrInf (by_warp full (warp_sum_ru M) x τ) ∧ ((by_warp full (warp_sum_ru M) x τ).IsFin →
      (∀ i : Fin B, i.val / 32 = τ.val / 32 → (x i).IsFin) ∧
      ∑ i : Fin B with i.val / 32 = τ.val / 32, (x i).val ≤ (by_warp full (warp_sum_ru M) x τ).val) := by
  have := τ.isLt
  obtain ⟨h1, h2⟩ := warp_sum_ru.contract M
    (x := fun k => x ⟨τ.val / 32 * 32 + k.val, by have := k.isLt; omega⟩) (fun k => hx _) rfl ⟨τ.val % 32, by omega⟩
  refine ⟨h1, fun hf => ?_⟩
  obtain ⟨g, b⟩ := h2 hf
  refine ⟨fun i hi => ?_, ?_⟩
  · have := g ⟨i.val % 32, by omega⟩
    convert this using 2
    apply Fin.ext; simp only; omega
  · rw [sum_warp full (fun i => (x i).val) (τ.val / 32) (by omega)]
    exact b

/-- `full`: the number `B` of threads is a multiple of 32. No thread brings a negative number or `-∞`. Then this holds
for the result of **every** thread, and if it is finite, then all `B` numbers are finite and it is at least their exact
sum. Of the shared array the first `B / 32` places are overwritten, each with a bound of the same kind for one warp;
the others keep their words. -/
theorem block_sum_ru.contract (M : ArithModel) {B P : ℕ} (full : 32 ∣ B) (size : B ≤ 1024) (places : B / 32 ≤ P)
    {x s : Fin B → Float64Val} {per_warp after : Fin P → Float64Val} (x_nonneg : ∀ τ, NonNegOrInf (x τ))
    (out : (s, after) ∈ block_sum_ru M full x per_warp) :
    (∀ τ, NonNegOrInf (s τ) ∧ ((s τ).IsFin → (∀ i, (x i).IsFin) ∧ ∑ i, (x i).val ≤ (s τ).val)) ∧
    (∀ w : Fin P, w.val < B / 32 → NonNegOrInf (after w) ∧ ((after w).IsFin →
      (∀ i : Fin B, i.val / 32 = w.val → (x i).IsFin) ∧
      ∑ i : Fin B with i.val / 32 = w.val, (x i).val ≤ (after w).val)) ∧
    (∀ w : Fin P, B / 32 ≤ w.val → after w = per_warp w) := by
  obtain ⟨z, rfl, new, old, z1, z0⟩ := block_steps M full places out
  have first : ∀ w : Fin P, w.val < B / 32 → NonNegOrInf (after w) ∧ ((after w).IsFin →
      (∀ i : Fin B, i.val / 32 = w.val → (x i).IsFin) ∧
      ∑ i : Fin B with i.val / 32 = w.val, (x i).val ≤ (after w).val) := by
    intro w hw
    have h := warps M full x_nonneg ⟨32 * w.val, by omega⟩
    rw [← new w hw] at h
    simpa only [show 32 * w.val / 32 = w.val by omega] using h
  refine ⟨fun τ => ?_, first, old⟩
  have hτ := τ.isLt
  have z_nonneg : ∀ i, NonNegOrInf (z i) := fun i => by
    by_cases h : i.val % 32 < B / 32
    · rw [z1 i h]; exact (first _ h).1
    · rw [z0 i (by omega)]; exact nonNegOrInf_zero
  obtain ⟨h1, h2⟩ := warps M full z_nonneg τ
  refine ⟨h1, fun hf => ?_⟩
  obtain ⟨g, b⟩ := h2 hf
  -- thread `k` of the warp of `τ` holds the sum over warp `k`
  have part : ∀ k : Fin 32, (∀ i : Fin B, i.val / 32 = k.val → (x i).IsFin) ∧
      ∑ i : Fin B with i.val / 32 = k.val, (x i).val ≤
        (z ⟨τ.val / 32 * 32 + k.val, by have := k.isLt; omega⟩).val := by
    intro k
    have hk := k.isLt
    have hm : (τ.val / 32 * 32 + k.val) % 32 = k.val := by omega
    have fz := g ⟨τ.val / 32 * 32 + k.val, by omega⟩ (by simp only; omega)
    by_cases h : k.val < B / 32
    · have e : z ⟨τ.val / 32 * 32 + k.val, by omega⟩ = after ⟨k.val, by omega⟩ := by
        rw [z1 _ (by simp only; omega)]; congr 1; apply Fin.ext; exact hm
      rw [e] at fz ⊢
      exact (first ⟨k.val, by omega⟩ h).2 fz
    · have none : ∀ i : Fin B, i.val / 32 ≠ k.val := fun i => by have := i.isLt; omega
      rw [z0 _ (by simp only; omega)]
      refine ⟨fun i hi => absurd hi (none i), ?_⟩
      rw [Finset.filter_false_of_mem fun i _ => none i, Finset.sum_empty]
      exact le_rfl
  have place : ∀ i : Fin B, i.val / 32 < 32 := fun i => by have := i.isLt; omega
  refine ⟨fun i => (part ⟨i.val / 32, place i⟩).1 i rfl, le_trans ?_ b⟩
  rw [sum_warp full (fun i => (z i).val) (τ.val / 32) (by omega),
    ← Finset.sum_fiberwise Finset.univ (fun i : Fin B => (⟨i.val / 32, place i⟩ : Fin 32)) fun i => (x i).val]
  refine Finset.sum_le_sum fun k _ => ?_
  simpa only [Fin.ext_iff] using (part k).2

/-! ### Examples: the assumptions can hold together, and the definitions add what they should -/

/-- The whole number `n` as a stored number. -/
private noncomputable def whole (n : ℕ) : Float64Val :=
  if h : n ≤ 2 ^ 53 - 1 then .finite n (isFloat64_natCast h) else .nan

private lemma whole_add (M : ArithModel) {m n : ℕ} (h : m + n ≤ 2 ^ 53 - 1) :
    M.add_ru (whole m) (whole n) = whole (m + n) := by
  have hm : m ≤ 2 ^ 53 - 1 := by omega
  have hn : n ≤ 2 ^ 53 - 1 := by omega
  rw [add_ru_finite M (by rw [whole, dif_pos hm]; trivial) (by rw [whole, dif_pos hn]; trivial)]
  simp only [whole, dif_pos hm, dif_pos hn, dif_pos h, Float64Val.val]
  have := roundRUVal_eq_self M (isFloat64_natCast h)
  push_cast at this ⊢
  exact this

/-- The same rounds with whole numbers. -/
private def rounds (n : Fin 32 → ℕ) : Fin 32 → ℕ :=
  [16, 8, 4, 2, 1].foldl (fun n (stride : Fin 32) k => n k + n (k ^^^ stride)) n

/-- Whole numbers up to 256 are added without error. -/
private lemma warp_whole (M : ArithModel) {n : Fin 32 → ℕ} (hn : ∀ k, n k ≤ 256) :
    warp_sum_ru M (fun k => whole (n k)) = fun k => whole (rounds n k) := by
  have loop : ∀ (l : List (Fin 32)) (n : Fin 32 → ℕ) (c : ℕ), c * 2 ^ l.length ≤ 2 ^ 53 - 1 → (∀ k, n k ≤ c) →
      l.foldl (fun s stride k => M.add_ru (s k) (Assume.cuda.shfl_xor s stride k)) (fun k => whole (n k)) =
        fun k => whole (l.foldl (fun n (stride : Fin 32) k => n k + n (k ^^^ stride)) n k) := by
    intro l
    induction l with
    | nil => intro n c _ _; rfl
    | cons stride l ih =>
      intro n c hc h
      rw [List.length_cons, pow_succ'] at hc
      have hc' : 2 * c * 2 ^ l.length ≤ 2 ^ 53 - 1 := by linarith [mul_assoc c 2 (2 ^ l.length)]
      have small : 2 * c ≤ 2 ^ 53 - 1 := le_trans (Nat.le_mul_of_pos_right _ (by positivity)) hc'
      have sum : ∀ k, n k + n (k ^^^ stride) ≤ 2 * c := fun k => by
        have := h k; have := h (k ^^^ stride); omega
      have step : (fun k => M.add_ru (whole (n k)) (Assume.cuda.shfl_xor (fun k => whole (n k)) stride k)) =
          fun k => whole (n k + n (k ^^^ stride)) := by
        funext k; exact whole_add M ((sum k).trans small)
      rw [List.foldl_cons, List.foldl_cons, step]
      exact ih _ (2 * c) hc' sum
  rw [warp_sum_ru_def]
  exact loop _ n 256 (by norm_num) hn

private lemma whole_nonneg {n : ℕ} (h : n ≤ 2 ^ 53 - 1) : NonNegOrInf (whole n) := by
  rw [whole, dif_pos h]; exact nonNegOrInf_of_fin trivial (Nat.cast_nonneg n)

/-- `warp_sum_ru`: every thread brings 1. The assumption holds, and every thread gets 32. -/
example (M : ArithModel) : (∀ _ : Fin 32, NonNegOrInf (whole 1)) ∧ warp_sum_ru M (fun _ => whole 1) = fun _ => whole 32 := by
  refine ⟨fun _ => whole_nonneg (by norm_num), ?_⟩
  rw [warp_whole M (n := fun _ => 1) (fun _ => by norm_num)]
  have : ∀ k, rounds (fun _ => 1) k = 32 := by decide +kernel
  simp only [this]

/-- `block_sum_ru`: 256 threads with the number 1, 32 shared places, as in the only launch of the program. All
assumptions of the contract hold, there is a result, and in every result each thread has 256. -/
example (M : ArithModel) (per_warp : Fin 32 → Float64Val) :
    ∃ full : 32 ∣ 256, 256 ≤ 1024 ∧ 256 / 32 ≤ 32 ∧ (∀ _ : Fin 256, NonNegOrInf (whole 1)) ∧
      (∃ r, r ∈ block_sum_ru M full (fun _ => whole 1) per_warp) ∧
      ∀ s after, (s, after) ∈ block_sum_ru M full (fun _ => whole 1) per_warp → ∀ τ, s τ = whole 256 := by
  have full : 32 ∣ 256 := by norm_num
  refine ⟨full, by norm_num, by norm_num, fun _ => whole_nonneg (by norm_num), block_sum_ru.exists_result M full _ _, ?_⟩
  intro s after out τ
  obtain ⟨z, rfl, new, -, z1, z0⟩ := block_steps M full (by norm_num) out
  have one : ∀ k, rounds (fun _ => 1) k = 32 := by decide +kernel
  have two : ∀ k, rounds (fun k => if k.val < 8 then 32 else 0) k = 256 := by decide +kernel
  have hz : ∀ i : Fin 256, z i = whole (if i.val % 32 < 8 then 32 else 0) := by
    intro i
    by_cases h : i.val % 32 < 8
    · rw [z1 i (by omega), new _ (by simp only; omega), if_pos h, by_warp,
        warp_whole M (n := fun _ => 1) (fun _ => by norm_num)]
      simp only [one]
    · rw [z0 i (by omega), if_neg h, whole, dif_pos (by norm_num)]
      simp [float64Zero]
  have hw : (fun k : Fin 32 => z ⟨τ.val / 32 * 32 + k.val, by have := k.isLt; have := τ.isLt; omega⟩) =
      fun k => whole (if k.val < 8 then 32 else 0) := by
    funext k
    have := k.isLt
    rw [hz]; simp only [show (τ.val / 32 * 32 + k.val) % 32 = k.val by omega]
  rw [by_warp, hw, warp_whole M (n := fun k => if k.val < 8 then 32 else 0) (fun k => by split_ifs <;> norm_num)]
  simp only [two]

end arith.kernels.exact_arith

#print axioms arith.kernels.exact_arith.sum_exact.contract
#print axioms arith.kernels.exact_arith.sum_exact_ordered.contract
#print axioms arith.kernels.exact_arith.prod_exact.contract
#print axioms arith.kernels.exact_arith.warp_sum_ru.contract
#print axioms arith.kernels.exact_arith.warp_sum_ru.eq_zero
#print axioms arith.kernels.exact_arith.block_sum_ru.contract
#print axioms arith.kernels.exact_arith.block_sum_ru.exists_result
