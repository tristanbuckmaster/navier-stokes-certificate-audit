import Audit.Common.Assumptions
import Audit.Common.Float
import Mathlib.Tactic.IrreducibleDef

/-!
# `arith/range_monitor_numpy.py`: the range monitor for NumPy

Page: `range_monitor_numpy.md`. `M` is the rounded arithmetic of the processor.

The file has two parts.

* `RangeEvent`: what a "range event" is. These objects are meant for **both** monitors, so `range_monitor_torch.lean`
  can import this file: the limit `tiny`, the tests `Tiny` and `Ne0`, the key `Event` and the table `Events`, the
  number `Format`s, `smallestNonzero`, and the lemmas on products and sums of products without tiny numbers.
* `arith.range_monitor_numpy`: the functions of the program.

A watched call returns here its result **and the events that it counted** (`Watched`). The table that `report` reads
is the sum of these tables (and of NumPy's own reports). So "0 events" at the end means: every call counted nothing.

What is a parameter and not proved here: what NumPy and Python return for `**`, `@`, `einsum`, `hypot`, `abs` of a
complex number, and for `long double`. A function of the program that receives such a value takes it as an input,
or as any result (`Prog`). What is assumed about it is a visible hypothesis of the theorem.

Not in Lean: the rewriting of the text (`_Rewrite`, `_Loader`, `_Finder`), `install` apart from the function that it
gives to NumPy, `active`, `rewritten`, `_site`, `_children_usage`, `_live_children` (their values are inputs of `report`),
and the wrapper for `prod` (other shapes and another test; no watched file uses it).
-/

open NSOrbit NSOrbit.KitFloat Common
open NSOrbit.OutsideFactsV2 (leafPairs)
open NSOrbit.OutsideFactsV3 (IsMatmulRealResult IsMatmulComplexResult leftDotTree leftDotTree_leafPairs)

/-! ## Range events: what both monitors share -/

namespace RangeEvent

/-- The limit of both monitors as a real number, `2^-1000`. -/
noncomputable def tiny : ℝ := (2 : ℝ) ^ (-1000 : ℤ)

theorem tiny_pos : 0 < tiny := zpow_pos two_pos _

theorem isFloat64_tiny : IsFloat64 tiny := isFloat64_zpow (by norm_num) (by norm_num)

theorem tiny_lt_one : tiny < 1 := zpow_lt_one_of_neg₀ one_lt_two (by norm_num)

theorem normal_lt_tiny : (2 : ℝ) ^ (-1022 : ℤ) < tiny := zpow_lt_zpow_right₀ one_lt_two (by norm_num)

/-- The stored number `TINY` (`range_monitor_numpy.py:30`, `range_monitor_torch.py:38`). -/
noncomputable def TINY : Float64Val := .finite tiny isFloat64_tiny

/-- The comparison `|x| < TINY` on a stored number is true. It is false for `±∞` and "not a number". -/
def Tiny (x : Float64Val) : Prop := x.IsFin ∧ |x.val| < tiny

/-- The comparison `x != 0` is true: also for `±∞` and "not a number". -/
def Ne0 (x : Float64Val) : Prop := ¬ (x.IsFin ∧ x.val = 0)

theorem not_ne0 {x : Float64Val} : ¬ Ne0 x ↔ x.IsFin ∧ x.val = 0 := by
  unfold Ne0; exact not_not

/-- The place of an event, found by `_site`: file and line of the watched module. It only helps the reader. -/
structure Site where
  file : String
  line : ℕ

/-- One counted event: the key in the table of a monitor. `card` is for the marks of the PyTorch monitor. -/
structure Event where
  kind : String
  site : Site
  card : Option ℕ := none

/-- A table of counted events: every event once. The number that a report gives is `Multiset.card`. -/
abbrev Events := Multiset Event

/-- `count` events of one kind at one place. -/
def counted (kind : String) (site : Site) (count : ℕ) : Events := Multiset.replicate count ⟨kind, site, none⟩

theorem counted_eq_zero {kind : String} {site : Site} {count : ℕ} : counted kind site count = 0 ↔ count = 0 := by
  unfold counted
  rw [← Multiset.card_eq_zero, Multiset.card_replicate]

/-- What a watched call leaves behind: its result, the events that it counted, and what it added to the two counters of
numbers looked at (`_COUNTS`), which no test uses. -/
structure Watched (α : Type) where
  result : α
  events : Events
  looked : ℕ := 0
  sums : ℕ := 0

/-- How a test of a monitor reads the numbers of one type. -/
structure Format where
  Num : Type
  /-- floating or complex numbers: they are looked at, and counted in `_COUNTS[0]` -/
  floating : Bool
  /-- the comparison `abs(x) < TINY` is true -/
  small : Num → Prop
  /-- the comparison `x != 0` is true -/
  ne0 : Num → Prop
  /-- `np.isfinite(x)` -/
  finite : Num → Prop

namespace Format

/-- 64-bit real numbers: NumPy `float64` and Python `float`. -/
abbrev float64 : Format := ⟨Float64Val, true, Tiny, Ne0, Float64Val.IsFin⟩

/-- 64-bit complex numbers. `abs` is the modulus as the library forms it; nothing is assumed about it here. -/
abbrev complex128 (abs : ComplexF → Float64Val) : Format :=
  ⟨ComplexF, true, fun z => Tiny (abs z), fun z => Ne0 z.1 ∨ Ne0 z.2, ComplexF.IsFin⟩

/-- Finite `long double` numbers, as real numbers. -/
abbrev extended : Format := ⟨ℝ, true, fun x => |x| < tiny, fun x => x ≠ 0, fun _ => True⟩

/-- 32-bit numbers: the limit is converted to 32 bits, which gives 0, so the comparison is never true. -/
abbrev float32 : Format := ⟨ℝ, true, fun _ => False, fun x => x ≠ 0, fun _ => True⟩

/-- Exact numbers as operands (`α = ℤ` or `ℚ`). As a result they are not looked at. -/
abbrev exact (α : Type) [Zero α] : Format := ⟨α, false, fun _ => False, fun x => x ≠ 0, fun _ => True⟩

/-- Results that are not looked at: Arb numbers, lists, objects of class `MidRad`. -/
abbrev unlooked (α : Type) : Format := ⟨α, false, fun _ => False, fun _ => True, fun _ => True⟩

end Format

/-! ### The smallest entry that is not 0 -/

open Classical in
/-- The smallest modulus of the entries that are not 0, rounded to a double; `+∞` if there is none.
`moduli i` is `|x_i|` if this is finite, and 0 for an entry that is 0, infinite or not a number. An entry that is not a
number is passed over by the test `x > 0`, and an infinite one gives the same result as no entry. This is
`_smallest_nonzero` of the NumPy monitor, and `smallest_nonzero` of the PyTorch monitor if the entries are the parts. -/
noncomputable irreducible_def smallestNonzero (M : ArithModel) {ι : Type} [Fintype ι] (moduli : ι → ℝ) : Float64Val :=
  let kept := (Finset.univ.image moduli).filter (0 < ·)
  if h : kept.Nonempty then roundRNVal M.rn M.rn_mem (kept.min' h) else .posInf

theorem smallestNonzero_cases (M : ArithModel) {ι : Type} [Fintype ι] (moduli : ι → ℝ) (nonneg : ∀ i, 0 ≤ moduli i) :
    ((∀ i, moduli i = 0) ∧ smallestNonzero M moduli = .posInf) ∨
    ∃ i, moduli i ≠ 0 ∧ (∀ j, moduli j ≠ 0 → moduli i ≤ moduli j) ∧
      smallestNonzero M moduli = roundRNVal M.rn M.rn_mem (moduli i) := by
  classical
  rw [smallestNonzero_def]
  dsimp only
  have mem : ∀ x : ℝ, x ∈ (Finset.univ.image moduli).filter (0 < ·) ↔ (∃ i, moduli i = x) ∧ 0 < x := by
    intro x; simp [Finset.mem_filter, Finset.mem_image]
  split_ifs with h
  · right
    obtain ⟨⟨i, hi⟩, pos⟩ := (mem _).1 (Finset.min'_mem _ h)
    refine ⟨i, by rw [hi]; exact pos.ne', fun j hj => ?_, by rw [hi]⟩
    rw [hi]
    exact Finset.min'_le _ _ ((mem _).2 ⟨⟨j, rfl⟩, lt_of_le_of_ne (nonneg j) (Ne.symm hj)⟩)
  · refine Or.inl ⟨fun i => ?_, rfl⟩
    by_contra hi
    exact h ⟨moduli i, (mem _).2 ⟨⟨i, rfl⟩, lt_of_le_of_ne (nonneg i) (Ne.symm hi)⟩⟩

/-! ### Products and sums of products without tiny numbers -/

/-- `T (1 - u)` is the double just below `T`. -/
theorem isFloat64Unbounded_below_tiny : IsFloat64Unbounded (tiny * (1 - u)) := by
  refine ⟨2 ^ 53 - 1, -1053, by norm_num, by norm_num, ?_⟩
  unfold tiny u
  rw [show ((2 : ℝ) ^ (-1000 : ℤ)) = 2 ^ (53 : ℤ) * 2 ^ (-1053 : ℤ) by
      rw [← zpow_add₀ (two_ne_zero)]; norm_num,
    show ((2 : ℝ) ^ (-53 : ℤ)) = (2 ^ (53 : ℤ))⁻¹ by rw [zpow_neg]]
  push_cast
  have : (2 : ℝ) ^ (53 : ℤ) = 2 ^ (53 : ℕ) := zpow_natCast 2 53
  rw [this]
  field_simp
  norm_num

theorem normal_le_below_tiny : (2 : ℝ) ^ (-1022 : ℤ) ≤ tiny * (1 - u) ^ 2 := by
  have h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ tiny * (1 / 2) := by
    unfold tiny
    rw [show (1 / 2 : ℝ) = 2 ^ (-1 : ℤ) by norm_num, ← zpow_add₀ (two_ne_zero)]
    exact zpow_le_zpow_right₀ one_le_two (by norm_num)
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ tiny_pos.le)
  have := u_le
  nlinarith [u_nonneg]

theorem normal_le_below_tiny_one : (2 : ℝ) ^ (-1022 : ℤ) ≤ tiny * (1 - u) :=
  normal_le_below_tiny.trans (mul_le_mul_of_nonneg_left
    (pow_le_of_le_one one_sub_u_nonneg one_sub_u_le_one two_ne_zero) tiny_pos.le)

/-- A product or quotient that is rounded to a number of modulus at least `T` was at least `T (1 - u)`. -/
theorem below_tiny_le_of_tiny_le_rn (M : ArithModel) {x : ℝ} (h : tiny ≤ |M.rn x|) : tiny * (1 - u) ≤ |x| := by
  by_contra lt
  push Not at lt
  have h1 := abs_rn_le_of_abs_le M isFloat64Unbounded_below_tiny lt.le
  have h2 : tiny * (1 - u) < tiny := by
    have := tiny_pos
    have := u_pos
    nlinarith
  linarith

theorem evalExact_eq_sum (t : DotTree) : t.evalExact = ((leafPairs t).map fun p => p.1.val * p.2.val).sum := by
  induction t with
  | prod a b => simp [DotTree.evalExact, leafPairs]
  | add t₁ t₂ h₁ h₂ => simp [DotTree.evalExact, leafPairs, h₁, h₂]
  | fma a b t h => simp [DotTree.evalExact, leafPairs, h]

theorem evalAbs_eq_sum (t : DotTree) : t.evalAbs = ((leafPairs t).map fun p => |p.1.val * p.2.val|).sum := by
  induction t with
  | prod a b => simp [DotTree.evalAbs, leafPairs]
  | add t₁ t₂ h₁ h₂ => simp [DotTree.evalAbs, leafPairs, h₁, h₂]
  | fma a b t h => simp [DotTree.evalAbs, leafPairs, h]

theorem abs_evalExact_le (t : DotTree) : |t.evalExact| ≤ t.evalAbs := by
  induction t with
  | prod a b => exact le_rfl
  | add t₁ t₂ h₁ h₂ => exact (abs_add_le _ _).trans (add_le_add h₁ h₂)
  | fma a b t h => exact (abs_add_le _ _).trans (add_le_add le_rfl h)

/-- A sum whose products are all 0, of finite numbers, is 0: nothing can overflow. -/
theorem evalRN_of_zero_products (M : ArithModel) (t : DotTree)
    (h : ∀ p ∈ leafPairs t, p.1.IsFin ∧ p.2.IsFin ∧ p.1.val * p.2.val = 0) :
    (t.evalRN M).IsFin ∧ (t.evalRN M).val = 0 := by
  have z : roundRNVal M.rn M.rn_mem 0 = float64Zero := roundRNVal_eq_self M isFloat64_zero
  suffices t.evalRN M = float64Zero by rw [this]; exact ⟨isFin_float64Zero, val_float64Zero⟩
  induction t with
  | prod a b =>
    obtain ⟨ha, hb, h0⟩ := h (a, b) (by simp [leafPairs])
    change M.mul_rn a b = _
    rw [mul_rn_finite M ha hb, h0, z]
  | add t₁ t₂ ih₁ ih₂ =>
    change M.add_rn _ _ = _
    rw [ih₁ fun p hp => h p (List.mem_append_left _ hp), ih₂ fun p hp => h p (List.mem_append_right _ hp),
      add_rn_zero_zero]
  | fma a b t ih =>
    obtain ⟨ha, hb, h0⟩ := h (a, b) (by simp [leafPairs])
    change M.fma_rn _ _ _ = _
    rw [ih fun p hp => h p (List.mem_cons_of_mem _ hp), fma_rn_finite M ha hb isFin_float64Zero, h0,
      val_float64Zero, add_zero, z]

/-- The sum of products in any order, fused or not: if every product is 0 or at least `2^-1022` in modulus, the error is
at most `((1+u)^N - 1)` times the sum of the moduli, `N` the number of products that are not 0. There is no absolute
loss. This is the lemma in the section `_sum_of_products` of the page. A sum that starts with an extra 0 has the same
value. It is also what the matrix products of the PyTorch monitor need. -/
theorem sum_of_products_bound (M : ArithModel) (t : DotTree)
    (normal : ∀ p ∈ leafPairs t, p.1.val * p.2.val = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |p.1.val * p.2.val|)
    (fin : (t.evalRN M).IsFin) :
    |(t.evalRN M).val - t.evalExact| ≤
      ((1 + u) ^ (leafPairs t).countP (fun p => decide (p.1.val * p.2.val ≠ 0)) - 1) * t.evalAbs := by
  have up : ∀ n m : ℕ, n ≤ m → (1 + u) ^ n ≤ (1 + u) ^ m := fun n m h => pow_le_pow_right₀ one_le_one_add_u h
  have nonneg : ∀ t : DotTree, 0 ≤ t.evalAbs := fun t => (abs_nonneg _).trans (abs_evalExact_le t)
  let nz : DotTree → ℕ := fun t => (leafPairs t).countP fun p => decide (p.1.val * p.2.val ≠ 0)
  suffices key : ∀ t : DotTree,
      (∀ p ∈ leafPairs t, p.1.val * p.2.val = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |p.1.val * p.2.val|) →
      (t.evalRN M).IsFin →
      |(t.evalRN M).val - t.evalExact| ≤ ((1 + u) ^ nz t - 1) * t.evalAbs ∧
      (nz t = 0 → (t.evalRN M).val = 0 ∧ t.evalAbs = 0) ∧
      (nz t ≠ 0 → (2 : ℝ) ^ (-1022 : ℤ) ≤ t.evalAbs) from (key t normal fin).1
  intro t
  induction t with
  | prod a b =>
    intro normal fin
    have val : ((DotTree.prod a b).evalRN M).val = M.rn (a.val * b.val) := mul_rn_val M fin
    by_cases h0 : a.val * b.val = 0
    · have n0 : nz (.prod a b) = 0 := by
        simp only [nz, leafPairs, List.countP_cons, List.countP_nil]
        rw [if_neg (by rw [decide_eq_true_eq]; exact fun k => k h0)]
      rw [n0, val, h0, rn_zero]
      simp [DotTree.evalExact, DotTree.evalAbs, h0]
    · have n1 : nz (.prod a b) = 1 := by
        simp only [nz, leafPairs, List.countP_cons, List.countP_nil]
        rw [if_pos (by rw [decide_eq_true_eq]; exact h0)]
      have big : (2 : ℝ) ^ (-1022 : ℤ) ≤ |a.val * b.val| := (normal (a, b) (by simp [leafPairs])).resolve_left h0
      rw [n1, val, pow_one, add_sub_cancel_left]
      exact ⟨rn_rel_err_of_ge M big, fun h => absurd h one_ne_zero, fun _ => big⟩
  | add t₁ t₂ ih₁ ih₂ =>
    intro normal fin
    have fin' : (M.add_rn (t₁.evalRN M) (t₂.evalRN M)).IsFin := fin
    obtain ⟨f₁, f₂⟩ := add_rn_isFin_args M fin'
    have val : ((DotTree.add t₁ t₂).evalRN M).val = M.rn ((t₁.evalRN M).val + (t₂.evalRN M).val) :=
      add_rn_val M fin'
    obtain ⟨e₁, z₁, b₁⟩ := ih₁ (fun p hp => normal p (List.mem_append_left _ hp)) f₁
    obtain ⟨e₂, z₂, b₂⟩ := ih₂ (fun p hp => normal p (List.mem_append_right _ hp)) f₂
    have n : nz (.add t₁ t₂) = nz t₁ + nz t₂ := by simp only [nz, leafPairs, List.countP_append]
    have hB : (DotTree.add t₁ t₂).evalAbs = t₁.evalAbs + t₂.evalAbs := rfl
    have hE : (DotTree.add t₁ t₂).evalExact = t₁.evalExact + t₂.evalExact := rfl
    rw [n, hB, hE, val]
    by_cases h₁ : nz t₁ = 0
    · obtain ⟨v0, B0⟩ := z₁ h₁
      have E0 : t₁.evalExact = 0 := abs_nonpos_iff.1 ((abs_evalExact_le t₁).trans_eq B0)
      rw [v0, B0, E0, h₁]
      simp only [zero_add, rn_of_isFloat64 M (isFloat64_val f₂)]
      exact ⟨e₂, z₂, b₂⟩
    by_cases h₂ : nz t₂ = 0
    · obtain ⟨v0, B0⟩ := z₂ h₂
      have E0 : t₂.evalExact = 0 := abs_nonpos_iff.1 ((abs_evalExact_le t₂).trans_eq B0)
      rw [v0, B0, E0, h₂]
      simp only [add_zero, rn_of_isFloat64 M (isFloat64_val f₁)]
      exact ⟨e₁, z₁, b₁⟩
    have big₁ := b₁ h₁
    have big₂ := b₂ h₂
    have two : (0 : ℝ) < (2 : ℝ) ^ (-1022 : ℤ) := zpow_pos two_pos _
    refine ⟨?_, fun h => absurd h (by omega), fun _ => by linarith⟩
    obtain ⟨m, hm⟩ : ∃ m, nz t₁ + nz t₂ = m + 1 := ⟨nz t₁ + nz t₂ - 1, by omega⟩
    have c₁ := e₁.trans (mul_le_mul_of_nonneg_right (sub_le_sub_right (up _ m (by omega)) 1) (nonneg t₁))
    have c₂ := e₂.trans (mul_le_mul_of_nonneg_right (sub_le_sub_right (up _ m (by omega)) 1) (nonneg t₂))
    have before : |((t₁.evalRN M).val + (t₂.evalRN M).val) - (t₁.evalExact + t₂.evalExact)| ≤
        ((1 + u) ^ m - 1) * (t₁.evalAbs + t₂.evalAbs) := by
      rw [add_sub_add_comm, mul_add]
      exact (abs_add_le _ _).trans (add_le_add c₁ c₂)
    have size : |(t₁.evalRN M).val + (t₂.evalRN M).val| ≤ (1 + u) ^ m * (t₁.evalAbs + t₂.evalAbs) := by
      have h1 := abs_sub_abs_le_abs_sub ((t₁.evalRN M).val + (t₂.evalRN M).val) (t₁.evalExact + t₂.evalExact)
      have h2 : |t₁.evalExact + t₂.evalExact| ≤ t₁.evalAbs + t₂.evalAbs :=
        (abs_add_le _ _).trans (add_le_add (abs_evalExact_le t₁) (abs_evalExact_le t₂))
      linarith
    have round := rn_add_err M (isFloat64Unbounded_val f₁) (isFloat64Unbounded_val f₂)
    have tri := abs_sub_le (M.rn ((t₁.evalRN M).val + (t₂.evalRN M).val))
      ((t₁.evalRN M).val + (t₂.evalRN M).val) (t₁.evalExact + t₂.evalExact)
    have scaled := mul_le_mul_of_nonneg_left size u_nonneg
    rw [hm, pow_succ]
    linarith
  | fma a b t ih =>
    intro normal fin
    have fin' : (M.fma_rn a b (t.evalRN M)).IsFin := fin
    obtain ⟨fa, fb, ft⟩ := fma_rn_isFin_args M fin'
    have val : ((DotTree.fma a b t).evalRN M).val = M.rn (a.val * b.val + (t.evalRN M).val) := fma_rn_val M fin'
    obtain ⟨e, z, big⟩ := ih (fun p hp => normal p (List.mem_cons_of_mem _ hp)) ft
    have hB : (DotTree.fma a b t).evalAbs = |a.val * b.val| + t.evalAbs := rfl
    have hE : (DotTree.fma a b t).evalExact = a.val * b.val + t.evalExact := rfl
    rw [hB, hE, val]
    by_cases h0 : a.val * b.val = 0
    · have n : nz (.fma a b t) = nz t := by
        simp only [nz, leafPairs, List.countP_cons]
        rw [if_neg (by rw [decide_eq_true_eq]; exact fun k => k h0)]
        rfl
      rw [n, h0, abs_zero]
      simp only [zero_add, rn_of_isFloat64 M (isFloat64_val ft)]
      exact ⟨e, z, big⟩
    have n : nz (.fma a b t) = nz t + 1 := by
      simp only [nz, leafPairs, List.countP_cons]
      rw [if_pos (by rw [decide_eq_true_eq]; exact h0)]
    have pbig : (2 : ℝ) ^ (-1022 : ℤ) ≤ |a.val * b.val| := (normal (a, b) (by simp [leafPairs])).resolve_left h0
    have Bbig : (2 : ℝ) ^ (-1022 : ℤ) ≤ |a.val * b.val| + t.evalAbs := le_add_of_le_of_nonneg pbig (nonneg t)
    rw [n]
    refine ⟨?_, fun h => absurd h (Nat.succ_ne_zero _), fun _ => Bbig⟩
    by_cases h₁ : nz t = 0
    · obtain ⟨v0, B0⟩ := z h₁
      have E0 : t.evalExact = 0 := abs_nonpos_iff.1 ((abs_evalExact_le t).trans_eq B0)
      rw [v0, B0, E0, h₁]
      simp only [add_zero, zero_add, pow_one, add_sub_cancel_left]
      exact rn_rel_err_of_ge M pbig
    have c : |(a.val * b.val + (t.evalRN M).val) - (a.val * b.val + t.evalExact)| ≤
        ((1 + u) ^ nz t - 1) * (|a.val * b.val| + t.evalAbs) := by
      rw [add_sub_add_left_eq_sub]
      refine e.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) ?_)
      exact sub_nonneg.2 (one_le_pow₀ one_le_one_add_u)
    have size : |a.val * b.val + (t.evalRN M).val| ≤ (1 + u) ^ nz t * (|a.val * b.val| + t.evalAbs) := by
      have h1 := abs_sub_abs_le_abs_sub (a.val * b.val + (t.evalRN M).val) (a.val * b.val + t.evalExact)
      have h2 : |a.val * b.val + t.evalExact| ≤ |a.val * b.val| + t.evalAbs :=
        (abs_add_le _ _).trans (add_le_add le_rfl (abs_evalExact_le t))
      linarith
    have round : |M.rn (a.val * b.val + (t.evalRN M).val) - (a.val * b.val + (t.evalRN M).val)| ≤
        u * ((1 + u) ^ nz t * (|a.val * b.val| + t.evalAbs)) := by
      refine (((Facts.facts M).2.2.2.1 _).2).trans (max_le (mul_le_mul_of_nonneg_left size u_nonneg) ?_)
      rw [etaMin_half_eq_u_mul]
      exact mul_le_mul_of_nonneg_left
        (Bbig.trans (le_mul_of_one_le_left ((zpow_pos two_pos _).le.trans Bbig) (one_le_pow₀ one_le_one_add_u)))
        u_nonneg
    have tri := abs_sub_le (M.rn (a.val * b.val + (t.evalRN M).val))
      (a.val * b.val + (t.evalRN M).val) (a.val * b.val + t.evalExact)
    rw [pow_succ]
    linarith

end RangeEvent

/-! ## The functions of the program -/

namespace arith.range_monitor_numpy

open RangeEvent
open RangeEvent.Format (float64 extended)

/-! ### `_event` -/

/-- `_event`, lines 74-76: the entry of (kind, file, line) grows by `count`. -/
def _event (table : Events) (site : Site) (kind : String) (count : ℕ) : Events := table + counted kind site count

/-- No entry becomes smaller, and the total grows by `count`. -/
theorem _event.contract (table : Events) (site : Site) (kind : String) (count : ℕ) :
    table ≤ _event table site kind count ∧
    Multiset.card (_event table site kind count) = Multiset.card table + count := by
  refine ⟨Multiset.le_add_right _ _, ?_⟩
  simp [_event, counted]

theorem _event_eq_zero {table : Events} {site : Site} {kind : String} {count : ℕ} :
    _event table site kind count = 0 ↔ table = 0 ∧ count = 0 := by
  unfold _event
  rw [add_eq_zero, counted_eq_zero]

/-! ### `_examine` -/

/-- The signs `*`, `/`, `**` that `_examine` distinguishes. -/
inductive Op | mul | div | pow

def Op.sign : Op → String
  | .mul => "*"
  | .div => "/"
  | .pow => "**"

/-- Lines 84-90 and 96: what the test asks of `b`. -/
def other (H : Format) : Op → H.Num → Prop
  | .mul, b => H.ne0 b
  | .div, b => H.finite b
  | .pow, _ => True

/-- An entry that the test counts: the result is small, the first operand is not 0, and the second one fits. -/
def Lost (F G H : Format) (op : Op) (x : F.Num) (a : G.Num) (b : H.Num) : Prop :=
  F.small x ∧ G.ne0 a ∧ other H op b

open Classical in
/-- `_examine`, lines 79-98. `result` is what `a op b` gave; `a i` and `b i` are the entries that belong to entry `i`
(after broadcasting). `array` is true for a NumPy array and false for a single number (then `ι` has one element); it
changes only the name of the event. The result is handed back unchanged. -/
noncomputable irreducible_def _examine (F G H : Format) (op : Op) (array : Bool) (site : Site) {ι : Type} [Fintype ι]
    (result : ι → F.Num) (a : ι → G.Num) (b : ι → H.Num) : Watched (ι → F.Num) :=
  -- lines 82 and 95: the counter of numbers looked at
  let looked := if F.floating then Fintype.card ι else 0
  -- lines 83-91 and 96: the entries that are lost
  let n := (Finset.univ.filter fun i => Lost F G H op (result i) (a i) (b i)).card
  -- lines 92-93 and 97
  { result := result
    events := _event 0 site ((if array then "array " else "scalar ") ++ op.sign) n
    looked := looked }

/-- The reasons for which a small result is not counted: the first operand is 0; or the second one is 0 (product), or is
not finite (quotient). -/
def Excused (G H : Format) (op : Op) (a : G.Num) (b : H.Num) : Prop := ¬ G.ne0 a ∨ ¬ other H op b

/-- "`x` is what the operation gave for `a` and `b`", as far as the page needs it: if one of the reasons holds and `x`
is small, then `x` is 0. (By IEEE 754 the other possible values are "not a number", `±∞` and 1, which are not small.) -/
def Gave (F G H : Format) (op : Op) (x : F.Num) (a : G.Num) (b : H.Num) : Prop :=
  Excused G H op a b → F.small x → ¬ F.ne0 x

open Classical in
/-- Outputs: the result itself, the counter, and the events. No event is counted exactly if no entry is lost, and the
number of events is the number of lost entries. With no event, every entry that is small has a reason: `a = 0`; for `*`
also `b = 0`; for `/` also `b` not finite; and if the result is what the operation gives, it is 0. So an entry with no
reason is at least `TINY` in modulus, or not a number (`±∞` counts as large). This is all the page says, for every
format: for a complex number the modulus is meant, and nothing is said about one part; for 32-bit numbers `small` is
never true, so nothing is said. -/
theorem _examine.contract (F G H : Format) (op : Op) (array : Bool) (site : Site) {ι : Type} [Fintype ι]
    (result : ι → F.Num) (a : ι → G.Num) (b : ι → H.Num) :
    let c := _examine F G H op array site result a b
    c.result = result ∧
    c.looked = (if F.floating then Fintype.card ι else 0) ∧ c.sums = 0 ∧
    (c.events = 0 ↔ ∀ i, ¬ Lost F G H op (result i) (a i) (b i)) ∧
    Multiset.card c.events = (Finset.univ.filter fun i => Lost F G H op (result i) (a i) (b i)).card ∧
    (c.events = 0 → ∀ i, F.small (result i) →
      (¬ G.ne0 (a i) ∨ (op = .mul ∧ ¬ H.ne0 (b i)) ∨ (op = .div ∧ ¬ H.finite (b i))) ∧
      (Gave F G H op (result i) (a i) (b i) → ¬ F.ne0 (result i))) := by
  intro c
  have hc : c = _examine F G H op array site result a b := rfl
  rw [_examine_def] at hc
  have events : c.events = 0 ↔ ∀ i, ¬ Lost F G H op (result i) (a i) (b i) := by
    rw [hc]
    simp [_event_eq_zero, Finset.filter_eq_empty_iff]
  have number : Multiset.card c.events =
      (Finset.univ.filter fun i => Lost F G H op (result i) (a i) (b i)).card := by
    rw [hc]
    simp [_event, counted]
  refine ⟨by rw [hc], by rw [hc], by rw [hc], events, number, fun h i small => ?_⟩
  have none := events.1 h i
  have excused : Excused G H op (a i) (b i) := by
    by_contra hn
    rw [Excused, not_or, not_not, not_not] at hn
    exact none ⟨small, hn.1, hn.2⟩
  refine ⟨?_, fun gave => gave excused small⟩
  rcases excused with h1 | h1
  · exact Or.inl h1
  · cases op with
    | mul => exact Or.inr (Or.inl ⟨rfl, h1⟩)
    | div => exact Or.inr (Or.inr ⟨rfl, h1⟩)
    | pow => exact absurd trivial h1

/-- The rounded product is "what the operation gave" (IEEE 754). -/
theorem gave_mul (M : ArithModel) (a b : Float64Val) : Gave float64 float64 float64 .mul (M.mul_rn a b) a b := by
  intro excused small
  have fin : (M.mul_rn a b).IsFin := small.1
  refine not_ne0.2 ⟨fin, ?_⟩
  have zero : a.val * b.val = 0 := by
    rcases excused with h | h
    · rw [(not_ne0.1 h).2, zero_mul]
    · rw [(not_ne0.1 h).2, mul_zero]
  rw [mul_rn_val M fin, zero, rn_zero]

/-- The rounded quotient is "what the operation gave" (IEEE 754). -/
theorem gave_div (M : ArithModel) (a b : Float64Val) : Gave float64 float64 float64 .div (M.div_rn a b) a b := by
  intro excused small
  have fin : (M.div_rn a b).IsFin := small.1
  have fa := div_rn_isFin_left M fin
  refine not_ne0.2 ⟨fin, ?_⟩
  cases b with
  | finite y hy =>
    have a0 : a.val = 0 := by
      rcases excused with h | h
      · exact (not_ne0.1 h).2
      · exact absurd (show (Float64Val.finite y hy).IsFin from trivial) h
    have fb : (Float64Val.finite y hy).IsFin := trivial
    rw [div_rn_val M fa fb fin, a0, zero_div, rn_zero]
  | posInf =>
    obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin fa
    rw [M.div_rn_fin_posInf]; rfl
  | negInf =>
    obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin fa
    rw [M.div_rn_fin_negInf]; rfl
  | nan => rw [M.div_rn_nan_right] at fin; exact fin.elim

/-! ### `mul`, `div` -/

/-- `mul`, lines 101-102, on 64-bit real numbers: one rounded product for each entry, then `_examine`. For other formats
the program does the same with the product of that format; `_examine.contract` speaks of every result. -/
noncomputable irreducible_def mul (M : ArithModel) (array : Bool) (site : Site) {ι : Type} [Fintype ι]
    (a b : ι → Float64Val) : Watched (ι → Float64Val) :=
  _examine float64 float64 float64 .mul array site (fun i => M.mul_rn (a i) (b i)) a b

/-- Rounding to nearest of `long double`, as far as `mul` needs it, for finite results. Specification: the format of
the run has 64 binary digits (`Assumptions.md`, section 5; tested at `arith/float_checks.py:110-117`). -/
structure LongDouble where
  rn : ℝ → ℝ
  mono : Monotone rn
  neg : ∀ x, rn (-x) = -rn x
  below_tiny : rn (tiny * (1 - (2 : ℝ) ^ (-64 : ℤ))) = tiny * (1 - (2 : ℝ) ^ (-64 : ℤ))
  error : ∀ x : ℝ, (2 : ℝ) ^ (-1022 : ℤ) ≤ |x| → |rn x - x| ≤ (2 : ℝ) ^ (-64 : ℤ) * |x|

/-- The structure is not contradictory (exact arithmetic has all its properties). -/
example : LongDouble :=
  ⟨id, monotone_id, fun _ => rfl, rfl, fun x _ => by
    rw [id, sub_self, abs_zero]; exact mul_nonneg (by positivity) (abs_nonneg x)⟩

/-- The result is `a b` as NumPy and Python form it. With no event, for each finite entry `x'` with exact value
`x = a b`: the factors are finite; `x = 0` and `x' = 0`, or `|x| ≥ T (1 - u)`; `|x' - x| ≤ u |x|`; and `x' = 0 = x` or
`|x'| ≥ T`. The last conjunct of the theorem says the same for `long double`, with `2^-64` in place of `u` in both
bounds.
Nothing is claimed for an infinite result. For complex numbers see `_examine.contract`. -/
theorem mul.contract (M : ArithModel) (array : Bool) (site : Site) {ι : Type} [Fintype ι] (a b : ι → Float64Val) :
    let c := mul M array site a b
    (∀ i, c.result i = M.mul_rn (a i) (b i)) ∧ c.looked = Fintype.card ι ∧ c.sums = 0 ∧
    (c.events = 0 → ∀ i, (c.result i).IsFin →
      let x := (a i).val * (b i).val
      (a i).IsFin ∧ (b i).IsFin ∧
      ((x = 0 ∧ (c.result i).val = 0) ∨ tiny * (1 - u) ≤ |x|) ∧
      |(c.result i).val - x| ≤ u * |x| ∧
      ((x = 0 ∧ (c.result i).val = 0) ∨ tiny ≤ |(c.result i).val|)) ∧
    (∀ (L : LongDouble) (x y : ι → ℝ),
      (_examine extended extended extended .mul array site (fun i => L.rn (x i * y i)) x y).events = 0 →
      ∀ i, ((x i * y i = 0 ∧ L.rn (x i * y i) = 0) ∨ tiny * (1 - (2 : ℝ) ^ (-64 : ℤ)) ≤ |x i * y i|) ∧
        |L.rn (x i * y i) - x i * y i| ≤ (2 : ℝ) ^ (-64 : ℤ) * |x i * y i|) := by
  intro c
  have hc : c = _examine float64 float64 float64 .mul array site (fun i => M.mul_rn (a i) (b i)) a b := by
    change mul M array site a b = _
    rw [mul_def]
  obtain ⟨res, looked, sums, none, -, -⟩ :=
    _examine.contract float64 float64 float64 .mul array site (fun i => M.mul_rn (a i) (b i)) a b
  rw [hc]
  refine ⟨fun i => by rw [res], by rw [looked]; rfl, sums, fun ev i fin => ?_, fun L x y ev i => ?_⟩
  · rw [res] at fin ⊢
    dsimp only
    obtain ⟨fa, fb⟩ := mul_rn_isFin_args M fin
    have lost := none.1 ev i
    have val := mul_rn_val M fin
    by_cases h0 : (a i).val * (b i).val = 0
    · have v0 : (M.mul_rn (a i) (b i)).val = 0 := by rw [val, h0, rn_zero]
      exact ⟨fa, fb, Or.inl ⟨h0, v0⟩, by rw [v0, h0]; simp, Or.inl ⟨h0, v0⟩⟩
    have big : tiny ≤ |(M.mul_rn (a i) (b i)).val| := by
      by_contra small
      exact lost ⟨⟨fin, not_le.1 small⟩, fun h => h0 (by rw [h.2, zero_mul]), fun h => h0 (by rw [h.2, mul_zero])⟩
    have low := below_tiny_le_of_tiny_le_rn M
      (show tiny ≤ |M.rn ((a i).val * (b i).val)| by rwa [val] at big)
    exact ⟨fa, fb, Or.inr low, by rw [val]; exact rn_rel_err_of_ge M (normal_le_below_tiny_one.trans low),
      Or.inr big⟩
  · obtain ⟨-, -, -, none', -, -⟩ :=
      _examine.contract extended extended extended .mul array site (fun i => L.rn (x i * y i)) x y
    have lost := none'.1 ev i
    by_cases h0 : x i * y i = 0
    · have r0 : L.rn 0 = 0 := by
        have := L.neg 0
        rw [neg_zero] at this
        linarith
      rw [h0, r0]; simp
    have big : tiny ≤ |L.rn (x i * y i)| := by
      by_contra small
      exact lost ⟨not_le.1 small, left_ne_zero_of_mul h0, right_ne_zero_of_mul h0⟩
    have low : tiny * (1 - (2 : ℝ) ^ (-64 : ℤ)) ≤ |x i * y i| := by
      by_contra lt
      push Not at lt
      obtain ⟨l, h⟩ := abs_le.1 lt.le
      have h1 := L.mono h
      have h2 := L.mono l
      rw [L.neg, L.below_tiny] at h2
      rw [L.below_tiny] at h1
      have h3 := abs_le.2 ⟨h2, h1⟩
      have : tiny * (1 - (2 : ℝ) ^ (-64 : ℤ)) < tiny :=
        mul_lt_of_lt_one_right tiny_pos (sub_lt_self 1 (zpow_pos two_pos _))
      linarith
    have finer : (2 : ℝ) ^ (-64 : ℤ) ≤ u := zpow_le_zpow_right₀ one_le_two (by norm_num)
    exact ⟨Or.inr low, L.error _ (normal_le_below_tiny_one.trans
      ((mul_le_mul_of_nonneg_left (sub_le_sub_left finer 1) tiny_pos.le).trans low))⟩

/-- A result without event exists: the product of ones. -/
example (M : ArithModel) (site : Site) : (mul M true site (fun _ : Fin 2 => float64One) (fun _ => float64One)).events = 0 := by
  obtain ⟨-, -, -, none, -, -⟩ := _examine.contract float64 float64 float64 .mul true site
    (fun _ : Fin 2 => M.mul_rn float64One float64One) (fun _ => float64One) (fun _ => float64One)
  rw [mul_def]
  refine none.2 fun i lost => ?_
  have one : M.mul_rn float64One float64One = float64One := by
    rw [mul_rn_finite M isFin_float64One isFin_float64One, val_float64One, mul_one]
    exact roundRNVal_eq_self M isFloat64_one
  have small : Tiny (M.mul_rn float64One float64One) := lost.1
  rw [one] at small
  have h := small.2
  rw [val_float64One, abs_one] at h
  linarith [tiny_lt_one]

/-- `div`, lines 105-106, on 64-bit real numbers: one rounded quotient for each entry, then `_examine`. A division of
two Python floats by 0 raises an exception; then there is no result at all. -/
noncomputable irreducible_def div (M : ArithModel) (array : Bool) (site : Site) {ι : Type} [Fintype ι]
    (a b : ι → Float64Val) : Watched (ι → Float64Val) :=
  _examine float64 float64 float64 .div array site (fun i => M.div_rn (a i) (b i)) a b

/-- The result is `a / b`. With no event, for each finite entry `x'`: `a = 0` and `x' = 0`; or `b` is infinite and
`x' = 0`; or `b` is finite and `|a / b| ≥ T (1 - u)`. If `b` is finite, then it is not 0 and `|x' - a/b| ≤ u |a/b|`.
A division by 0 does not give a finite result. -/
theorem div.contract (M : ArithModel) (array : Bool) (site : Site) {ι : Type} [Fintype ι] (a b : ι → Float64Val) :
    let c := div M array site a b
    (∀ i, c.result i = M.div_rn (a i) (b i)) ∧ c.looked = Fintype.card ι ∧ c.sums = 0 ∧
    (c.events = 0 → ∀ i, (c.result i).IsFin →
      let x := (a i).val / (b i).val
      (a i).IsFin ∧
      (((a i).val = 0 ∧ (c.result i).val = 0) ∨
        ((b i = .posInf ∨ b i = .negInf) ∧ (c.result i).val = 0) ∨
        ((b i).IsFin ∧ tiny * (1 - u) ≤ |x| ∧ tiny ≤ |(c.result i).val|)) ∧
      ((b i).IsFin → (b i).val ≠ 0 ∧ |(c.result i).val - x| ≤ u * |x|)) := by
  intro c
  have hc : c = _examine float64 float64 float64 .div array site (fun i => M.div_rn (a i) (b i)) a b := by
    change div M array site a b = _
    rw [div_def]
  obtain ⟨res, looked, sums, none, -, -⟩ :=
    _examine.contract float64 float64 float64 .div array site (fun i => M.div_rn (a i) (b i)) a b
  rw [hc]
  refine ⟨fun i => by rw [res], by rw [looked]; rfl, sums, fun ev i fin => ?_⟩
  rw [res] at fin ⊢
  change (M.div_rn (a i) (b i)).IsFin at fin
  dsimp only
  have lost := none.1 ev i
  have fa := div_rn_isFin_left M fin
  have finite_b : (b i).IsFin → (b i).val ≠ 0 ∧
      (((a i).val = 0 ∧ (M.div_rn (a i) (b i)).val = 0) ∨
        (tiny * (1 - u) ≤ |(a i).val / (b i).val| ∧ tiny ≤ |(M.div_rn (a i) (b i)).val|)) ∧
      |(M.div_rn (a i) (b i)).val - (a i).val / (b i).val| ≤ u * |(a i).val / (b i).val| := by
    intro fb
    have b0 := div_rn_ne_zero M fa fb fin
    have val := div_rn_val M fa fb fin
    by_cases h0 : (a i).val = 0
    · have v0 : (M.div_rn (a i) (b i)).val = 0 := by rw [val, h0, zero_div, rn_zero]
      exact ⟨b0, Or.inl ⟨h0, v0⟩, by rw [v0, h0]; simp⟩
    have big : tiny ≤ |(M.div_rn (a i) (b i)).val| := by
      by_contra small
      exact lost ⟨⟨fin, not_le.1 small⟩, fun h => h0 h.2, fb⟩
    have low := below_tiny_le_of_tiny_le_rn M
      (show tiny ≤ |M.rn ((a i).val / (b i).val)| by rwa [val] at big)
    exact ⟨b0, Or.inr ⟨low, big⟩, by rw [val]; exact rn_rel_err_of_ge M (normal_le_below_tiny_one.trans low)⟩
  refine ⟨fa, ?_, fun fb => ⟨(finite_b fb).1, (finite_b fb).2.2⟩⟩
  by_cases fb : (b i).IsFin
  · rcases (finite_b fb).2.1 with h | ⟨low, big⟩
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨fb, low, big⟩)
  obtain ⟨x, hx, ex⟩ := exists_finite_of_isFin fa
  cases hb : b i with
  | finite y hy => exact absurd (by rw [hb]; trivial) fb
  | posInf => exact Or.inr (Or.inl ⟨Or.inl rfl, by rw [ex, M.div_rn_fin_posInf]; rfl⟩)
  | negInf => exact Or.inr (Or.inl ⟨Or.inr rfl, by rw [ex, M.div_rn_fin_negInf]; rfl⟩)
  | nan => rw [hb, M.div_rn_nan_right] at fin; exact fin.elim

/-! ### `power` -/

/-- `a ** b` of Python or NumPy: the library forms some result. What is assumed of it stands in `power.contract`. -/
def power_call {ι : Type} (_ _ : ι → Float64Val) : Prog (ι → Float64Val) := Prog.any fun _ => True

theorem power_call.exists_result {ι : Type} (a b : ι → Float64Val) : ∃ x, x ∈ power_call a b := ⟨a, trivial⟩

/-- `power`, lines 109-110: the library's power, then `_examine`. -/
noncomputable irreducible_def power (array : Bool) (site : Site) {ι : Type} [Fintype ι] (a b : ι → Float64Val) :
    Prog (Watched (ι → Float64Val)) := do
  let x ← power_call a b
  pure (_examine float64 float64 float64 .pow array site x a b)

/-- IEEE 754 for `pow`, one entry: "0 to a power is 0, 1, infinite or not a number". -/
def ZeroBase (a x : Float64Val) : Prop := a.IsFin → a.val = 0 → x.IsFin → x.val = 0 ∨ x.val = 1

/-- The second assumption of the page on powers, for one entry with finite operands and finite result `x`
(OPEN, no document: `Assumptions.md`, section 8, L7). `a.val ^ b.val` is the real power of Mathlib. It is the exact
value in every case in which `pow` of IEEE 754 gives a finite `x`: then `a ≥ 0` or `b` is whole, and `a = 0` comes with
`b ≥ 0`. `squared` says that the call is `x ** 2` of an array: NumPy takes the square if the exponent is the number 2,
and nothing is assumed about that for an array of exponents or for single numbers. -/
structure PowerFacts (M : ArithModel) (squared : Bool) (a b x : Float64Val) : Prop where
  normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ |a.val ^ b.val| → |x.val - a.val ^ b.val| ≤ 8 * u * |a.val ^ b.val|
  below : |a.val ^ b.val| < (2 : ℝ) ^ (-1022 : ℤ) → |x.val| < tiny
  square : squared = true → b.val = 2 → x = M.mul_rn a a

/-- So a library power that satisfies `ZeroBase` is "what the operation gave". -/
theorem gave_pow (a b x : Float64Val) (zero_base : ZeroBase a x) : Gave float64 float64 float64 .pow x a b := by
  intro excused small
  obtain ⟨fa, a0⟩ := not_ne0.1 (excused.resolve_right fun h => h trivial)
  rcases zero_base fa a0 small.1 with v | v
  · exact not_ne0.2 ⟨small.1, v⟩
  · have h := small.2
    rw [v, abs_one] at h
    exact absurd h (not_lt.2 tiny_lt_one.le)

/-- With "0 to a power" and no event: each finite entry `x'` is 0 with `a = 0`, or `|x'| ≥ T`. With the assumption on
powers, for finite `a`, `b`, `x'`: the exact value `x` is 0 or `|x| > T/2`, and `|x' - x| ≤ u |x|` for the square of
an array (`squared`), `8 u |x|` otherwise. -/
theorem power.contract (M : ArithModel) (array squared : Bool) (site : Site) {ι : Type} [Fintype ι]
    (a b : ι → Float64Val)
    {c : Watched (ι → Float64Val)} (call : c ∈ power array site a b)
    (zero_base : ∀ i, ZeroBase (a i) (c.result i)) :
    c.looked = Fintype.card ι ∧ c.sums = 0 ∧
    (c.events = 0 → ∀ i, (c.result i).IsFin →
      ((c.result i).val = 0 ∧ (a i).IsFin ∧ (a i).val = 0) ∨ tiny ≤ |(c.result i).val|) ∧
    ((∀ i, (a i).IsFin → (b i).IsFin → (c.result i).IsFin → PowerFacts M squared (a i) (b i) (c.result i)) →
      c.events = 0 → ∀ i, (a i).IsFin → (b i).IsFin → (c.result i).IsFin →
        let x := (a i).val ^ (b i).val
        (x = 0 ∨ tiny / 2 < |x|) ∧
        |(c.result i).val - x| ≤ (if squared = true ∧ (b i).val = 2 then u else 8 * u) * |x|) := by
  obtain ⟨x, rfl⟩ : ∃ x : ι → Float64Val, c = _examine float64 float64 float64 .pow array site x a b := by
    rw [power_def] at call
    obtain ⟨x, -, h⟩ := Prog.mem_bind.1 call
    exact ⟨x, Prog.mem_pure.1 h⟩
  obtain ⟨res, looked, sums, none, -, -⟩ := _examine.contract float64 float64 float64 .pow array site x a b
  have base : ∀ i, ZeroBase (a i) (x i) := fun i => by
    have h := zero_base i
    rwa [res] at h
  refine ⟨by rw [looked]; rfl, sums, fun ev i fin => ?_, fun facts ev i fa fb fin => ?_⟩
  · rw [res] at fin ⊢
    have lost := none.1 ev i
    by_cases big : tiny ≤ |(x i).val|
    · exact Or.inr big
    have small : Tiny (x i) := ⟨fin, not_le.1 big⟩
    by_cases h0 : Ne0 (a i)
    · exact absurd ⟨small, h0, trivial⟩ lost
    obtain ⟨fa, a0⟩ := not_ne0.1 h0
    rcases base i fa a0 fin with v | v
    · exact Or.inl ⟨v, fa, a0⟩
    · exact absurd (by rw [v, abs_one]; exact tiny_lt_one.le) big
  · have F : PowerFacts M squared (a i) (b i) (x i) := by
      have h := facts i fa fb fin
      rwa [res] at h
    rw [res] at fin ⊢
    have lost := none.1 ev i
    dsimp only
    have bound : (2 : ℝ) ^ (-1022 : ℤ) ≤ |(a i).val ^ (b i).val| →
        |(x i).val - (a i).val ^ (b i).val| ≤
          (if squared = true ∧ (b i).val = 2 then u else 8 * u) * |(a i).val ^ (b i).val| := by
      intro big
      split_ifs with h
      · have sq := F.square h.1 h.2
        have val : (x i).val = M.rn ((a i).val * (a i).val) := by
          rw [sq] at fin ⊢; exact mul_rn_val M fin
        have e : (a i).val ^ (b i).val = (a i).val * (a i).val := by rw [h.2, Real.rpow_two, pow_two]
        rw [e] at big ⊢
        rw [val]; exact rn_rel_err_of_ge M big
      · exact F.normal big
    by_cases a0 : (a i).val = 0
    · have v := base i fa a0 fin
      by_cases b0 : (b i).val = 0
      · have X1 : (a i).val ^ (b i).val = 1 := by rw [b0, Real.rpow_zero]
        have big : (2 : ℝ) ^ (-1022 : ℤ) ≤ |(a i).val ^ (b i).val| := by
          rw [X1, abs_one]; exact (normal_lt_tiny.trans tiny_lt_one).le
        exact ⟨Or.inr (by rw [X1, abs_one]; linarith [tiny_lt_one]), bound big⟩
      have X0 : (a i).val ^ (b i).val = 0 := by rw [a0, Real.zero_rpow b0]
      have small : |(x i).val| < tiny := F.below (by rw [X0, abs_zero]; exact zpow_pos two_pos _)
      have v0 : (x i).val = 0 := by
        rcases v with v | v
        · exact v
        rw [v, abs_one] at small
        exact absurd small (not_lt.2 tiny_lt_one.le)
      exact ⟨Or.inl X0, by rw [v0, X0]; simp⟩
    have big : tiny ≤ |(x i).val| := by
      by_contra small
      exact lost ⟨⟨fin, not_le.1 small⟩, fun h => a0 h.2, trivial⟩
    have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ |(a i).val ^ (b i).val| := by
      by_contra h
      exact absurd (F.below (not_le.1 h)) (not_lt.2 big)
    refine ⟨Or.inr ?_, bound normal⟩
    have err := F.normal normal
    have tri := abs_sub_abs_le_abs_sub (x i).val ((a i).val ^ (b i).val)
    have u8 : 8 * u < 1 := by have := u_le; norm_num at this ⊢; linarith
    by_contra h
    push Not at h
    have h1 := mul_le_mul_of_nonneg_left h (show 0 ≤ 8 * u by have := u_nonneg; linarith)
    have h2 := mul_lt_mul_of_pos_right u8 (half_pos tiny_pos)
    linarith

/-- A call of `power` has a result, and one that satisfies both assumptions of `power.contract`. -/
theorem power.exists_result (M : ArithModel) (array squared : Bool) (site : Site) {ι : Type} [Fintype ι]
    (a b : ι → Float64Val) :
    ∃ c, c ∈ power array site a b ∧ (∀ i, ZeroBase (a i) (c.result i)) ∧
      ∀ i, (a i).IsFin → (b i).IsFin → (c.result i).IsFin → PowerFacts M squared (a i) (b i) (c.result i) := by
  classical
  let pw : ι → Float64Val := fun i =>
    if ((a i).val < 0 ∧ ¬ ∃ n : ℤ, (b i).val = n) ∨ ((a i).val = 0 ∧ (b i).val < 0) then .nan
    else if squared = true ∧ (b i).val = 2 then M.mul_rn (a i) (a i)
    else roundRNVal M.rn M.rn_mem ((a i).val ^ (b i).val)
  have res := (_examine.contract float64 float64 float64 .pow array site pw a b).1
  refine ⟨_examine float64 float64 float64 .pow array site pw a b, ?_, fun i => ?_, fun i fa fb fin => ?_⟩
  · rw [power_def]
    exact Prog.mem_bind.2 ⟨pw, show pw ∈ Prog.any _ from trivial, rfl⟩
  · rw [res]
    intro fa a0 fin
    simp only [pw] at fin ⊢
    split_ifs at fin ⊢ with h1 h2
    · exact fin.elim
    · left
      rw [mul_rn_val M fin, a0, zero_mul, rn_zero]
    · rw [roundRNVal_val M fin, a0]
      by_cases b0 : (b i).val = 0
      · right; rw [b0, Real.rpow_zero, rn_one]
      · left; rw [Real.zero_rpow b0, rn_zero]
  · rw [res] at fin ⊢
    have small : ∀ z : ℝ, |z| < (2 : ℝ) ^ (-1022 : ℤ) → |M.rn z| < tiny := fun z hz =>
      (abs_rn_le_of_abs_le M (isFloat64_zpow (by norm_num) (by norm_num)).1 hz.le).trans_lt normal_lt_tiny
    have eight : ∀ z : ℝ, (2 : ℝ) ^ (-1022 : ℤ) ≤ |z| → |M.rn z - z| ≤ 8 * u * |z| := fun z hz =>
      (rn_rel_err_of_ge M hz).trans (mul_le_mul_of_nonneg_right (by have := u_nonneg; linarith) (abs_nonneg z))
    simp only [pw] at fin ⊢
    split_ifs at fin ⊢ with h1 h2
    · exact fin.elim
    · have e : (a i).val ^ (b i).val = (a i).val * (a i).val := by rw [h2.2, Real.rpow_two, pow_two]
      have val := mul_rn_val M fin
      refine ⟨?_, ?_, fun _ _ => rfl⟩
      · intro big; rw [e] at big ⊢; rw [val]; exact eight _ big
      · intro lt; rw [e] at lt; rw [val]; exact small _ lt
    · have val := roundRNVal_val M fin
      refine ⟨?_, ?_, fun sq two => absurd ⟨sq, two⟩ h2⟩
      · intro big; rw [val]; exact eight _ big
      · intro lt; rw [val]; exact small _ lt

/-- The assumptions of `power.contract` can be met together with "no event": `1 ** 1 = 1`. -/
example (M : ArithModel) (site : Site) :
    ∃ c, c ∈ power true site (fun _ : Fin 1 => float64One) (fun _ => float64One) ∧
      (∀ i, ZeroBase float64One (c.result i)) ∧ (∀ i, PowerFacts M false float64One float64One (c.result i)) ∧
      c.events = 0 := by
  obtain ⟨res, -, -, none, -, -⟩ := _examine.contract float64 float64 float64 .pow true site
    (fun _ : Fin 1 => float64One) (fun _ => float64One) (fun _ => float64One)
  refine ⟨_examine float64 float64 float64 .pow true site (fun _ : Fin 1 => float64One) (fun _ => float64One)
    (fun _ => float64One), ?_, fun i => ?_, fun i => ?_, none.2 fun i lost => ?_⟩
  · rw [power_def]
    exact Prog.mem_bind.2 ⟨fun _ => float64One, show _ ∈ Prog.any _ from trivial, rfl⟩
  · rw [res]
    intro _ a0
    rw [val_float64One] at a0
    exact absurd a0 one_ne_zero
  · have e : float64One.val ^ float64One.val = 1 := by rw [val_float64One, Real.one_rpow]
    have two : (2 : ℝ) ^ (-1022 : ℤ) < 1 := normal_lt_tiny.trans tiny_lt_one
    rw [res]
    refine ⟨fun _ => ?_, fun small => ?_, fun h => Bool.noConfusion h⟩
    · rw [e, val_float64One, sub_self, abs_zero, abs_one, mul_one]
      linarith [u_nonneg]
    · rw [e, abs_one] at small
      exact absurd small (not_lt.2 two.le)
  · have small : Tiny float64One := lost.1
    have h := small.2
    rw [val_float64One, abs_one] at h
    linarith [tiny_lt_one]

/-! ### `_in_place` -/

open Classical in
/-- Writing the numbers `v i` into the places `place i` of the memory. -/
noncomputable def write {κ ι α : Type} (mem : κ → α) (place : ι → κ) (v : ι → α) : κ → α :=
  fun k => if h : ∃ i, place i = k then v h.choose else mem k

theorem write_place {κ ι α : Type} (mem : κ → α) {place : ι → κ} (distinct : Function.Injective place) (v : ι → α)
    (i : ι) : write mem place v (place i) = v i := by
  have h : ∃ j, place j = place i := ⟨i, rfl⟩
  unfold write
  rw [dif_pos h, distinct h.choose_spec]

theorem write_other {κ ι α : Type} (mem : κ → α) (place : ι → κ) (v : ι → α) (k : κ) (hk : ∀ i, place i ≠ k) :
    write mem place v k = mem k := by
  unfold write
  rw [dif_neg (fun ⟨i, h⟩ => hk i h)]

/-- `_in_place`, lines 113-117: the function `run` that it returns, for the operator `op` with the sign `sym`.
The memory is `mem`; the entries of `a` are at the places `place i`; `b mem i` is how entry `i` of `b` reads the memory
`mem` (it may see places of `a`). NumPy forms `op(a, b)` from the numbers before the call and writes it into `a`.
Returns what `_examine` returns, and the new memory. For a single number nothing is written in the program; this is
the case where `b` does not read `mem`. -/
noncomputable irreducible_def _in_place (F H : Format) (sym : Op) {κ ι : Type} [Fintype ι]
    (op : ι → F.Num → H.Num → F.Num) (array : Bool) (site : Site) (place : ι → κ) (b : (κ → F.Num) → ι → H.Num)
    (mem : κ → F.Num) : Watched (ι → F.Num) × (κ → F.Num) :=
  let before := fun i => mem (place i)                                                  -- line 115: a copy
  let after := write mem place fun i => op i (before i) (b mem i)                       -- `op(a, b)` writes into `a`
  (_examine F F H sym array site (fun i => after (place i)) before (b after), after)    -- line 116: `b` as it is now

/-- If `b` shares no memory with `a` (changing places of `a` does not change what `b` reads): `a` holds the results of
the plain operation on the numbers before the call, nothing else changes, and `_examine` sees exactly what it sees for
the plain operator. So the contracts of `mul`, `div`, `power` hold for the values before the call. -/
theorem _in_place.contract (F H : Format) (sym : Op) {κ ι : Type} [Fintype ι]
    (op : ι → F.Num → H.Num → F.Num) (array : Bool) (site : Site) (place : ι → κ) (b : (κ → F.Num) → ι → H.Num)
    (mem : κ → F.Num) (distinct : Function.Injective place)
    (separate : ∀ m m' : κ → F.Num, (∀ k, (∀ i, place i ≠ k) → m k = m' k) → b m = b m') :
    let out := _in_place F H sym op array site place b mem
    let x := fun i => op i (mem (place i)) (b mem i)
    (∀ i, out.2 (place i) = x i) ∧ (∀ k, (∀ i, place i ≠ k) → out.2 k = mem k) ∧
    out.1 = _examine F F H sym array site x (fun i => mem (place i)) (b mem) := by
  intro out x
  have e : out = (_examine F F H sym array site (fun i => write mem place x (place i)) (fun i => mem (place i))
      (b (write mem place x)), write mem place x) := by
    change _in_place F H sym op array site place b mem = _
    rw [_in_place_def]
  have same : b (write mem place x) = b mem := separate _ _ fun k hk => write_other _ _ _ _ hk
  have res : (fun i => write mem place x (place i)) = x := funext (write_place _ distinct _)
  rw [e]
  refine ⟨fun i => ?_, fun k hk => ?_, ?_⟩
  · change write mem place x (place i) = x i
    exact write_place _ distinct _ _
  · change write mem place x k = mem k
    exact write_other _ _ _ _ hk
  change _examine F F H sym array site _ _ _ = _
  rw [same, res]

/-- With separate memory `*=` hands back exactly what `mul` hands back for the values before the call. -/
theorem _in_place.mul_eq (M : ArithModel) (array : Bool) (site : Site) {κ ι : Type} [Fintype ι] (place : ι → κ)
    (b : (κ → Float64Val) → ι → Float64Val) (mem : κ → Float64Val) (distinct : Function.Injective place)
    (separate : ∀ m m' : κ → Float64Val, (∀ k, (∀ i, place i ≠ k) → m k = m' k) → b m = b m') :
    (_in_place float64 float64 .mul (fun _ => M.mul_rn) array site place b mem).1 =
      mul M array site (fun i => mem (place i)) (b mem) := by
  rw [mul_def]
  exact (_in_place.contract float64 float64 .mul _ array site place b mem distinct separate).2.2

/-- The same for `/=` and `div`. -/
theorem _in_place.div_eq (M : ArithModel) (array : Bool) (site : Site) {κ ι : Type} [Fintype ι] (place : ι → κ)
    (b : (κ → Float64Val) → ι → Float64Val) (mem : κ → Float64Val) (distinct : Function.Injective place)
    (separate : ∀ m m' : κ → Float64Val, (∀ k, (∀ i, place i ≠ k) → m k = m' k) → b m = b m') :
    (_in_place float64 float64 .div (fun _ => M.div_rn) array site place b mem).1 =
      div M array site (fun i => mem (place i)) (b mem) := by
  rw [div_def]
  exact (_in_place.contract float64 float64 .div _ array site place b mem distinct separate).2.2

/-- The same for `**=`: whatever the library's power `pw` in place returns, what is handed back is a possible result of
`power` on the values before the call, so `power.contract` holds for it. -/
theorem _in_place.power_mem (array : Bool) (site : Site) {κ ι : Type} [Fintype ι] (place : ι → κ)
    (b : (κ → Float64Val) → ι → Float64Val) (mem : κ → Float64Val) (distinct : Function.Injective place)
    (separate : ∀ m m' : κ → Float64Val, (∀ k, (∀ i, place i ≠ k) → m k = m' k) → b m = b m')
    (pw : ι → Float64Val → Float64Val → Float64Val) :
    (_in_place float64 float64 .pow pw array site place b mem).1 ∈
      power array site (fun i => mem (place i)) (b mem) := by
  rw [(_in_place.contract float64 float64 .pow pw array site place b mem distinct separate).2.2, power_def]
  exact Prog.mem_bind.2 ⟨_, show _ ∈ Prog.any _ from trivial, rfl⟩

/-- The remark of the page on a mistake that no watched file reaches. With shared memory the conclusions can fail: `x = (0, 2^-505, 2^-505)` and
`x[1:] *= x[:2]`. The last entry becomes `2^-1010`, below `T`, although both factors were not 0, and no event is
counted. No watched module has such an operation. -/
theorem _in_place.fault (M : ArithModel) (site : Site) :
    ∃ s : Float64Val, s.IsFin ∧ s.val ≠ 0 ∧
      let out := _in_place float64 float64 .mul (fun _ => M.mul_rn) true site (fun i : Fin 2 => i.succ)
        (fun m i => m i.castSucc) ![float64Zero, s, s]
      out.1.events = 0 ∧ Tiny (out.2 2) ∧ Ne0 (out.2 2) := by
  have h505 : IsFloat64 ((2 : ℝ) ^ (-505 : ℤ)) := isFloat64_zpow (by norm_num) (by norm_num)
  have h1010 : IsFloat64 ((2 : ℝ) ^ (-1010 : ℤ)) := isFloat64_zpow (by norm_num) (by norm_num)
  obtain ⟨s, hs⟩ : ∃ s : Float64Val, s = .finite _ h505 := ⟨_, rfl⟩
  have sfin : s.IsFin := by rw [hs]; trivial
  have sval : s.val = (2 : ℝ) ^ (-505 : ℤ) := by rw [hs]; rfl
  refine ⟨s, sfin, by rw [sval]; exact (zpow_pos two_pos _).ne', ?_⟩
  intro out
  have sz : M.mul_rn s float64Zero = float64Zero := by
    rw [mul_rn_finite M sfin isFin_float64Zero, val_float64Zero, mul_zero]
    exact roundRNVal_eq_self M isFloat64_zero
  have ss : M.mul_rn s s = .finite _ h1010 := by
    have e : s.val * s.val = (2 : ℝ) ^ (-1010 : ℤ) := by
      rw [sval, ← zpow_add₀ two_ne_zero]; norm_num
    rw [mul_rn_finite M sfin sfin, e]
    exact roundRNVal_eq_self M h1010
  let mem : Fin 3 → Float64Val := ![float64Zero, s, s]
  let after := write mem (fun i : Fin 2 => i.succ) fun i => M.mul_rn (mem i.succ) (mem i.castSucc)
  have e : out = (_examine float64 float64 float64 .mul true site (fun i : Fin 2 => after i.succ)
      (fun i => mem i.succ) (fun i => after i.castSucc), after) := by
    change _in_place float64 float64 .mul (fun _ => M.mul_rn) true site (fun i : Fin 2 => i.succ)
      (fun m i => m i.castSucc) mem = _
    rw [_in_place_def]
  have distinct : Function.Injective (fun i : Fin 2 => i.succ) := Fin.succ_injective 2
  have a0 : after 0 = float64Zero := write_other _ _ _ _ fun i => Fin.succ_ne_zero i
  have a1 : after 1 = float64Zero := by
    have h : after 1 = M.mul_rn (mem 1) (mem 0) := write_place mem distinct _ (0 : Fin 2)
    rw [h]; exact sz
  have a2 : after 2 = .finite _ h1010 := by
    have h : after 2 = M.mul_rn (mem 2) (mem 1) := write_place mem distinct _ (1 : Fin 2)
    rw [h]; exact ss
  obtain ⟨-, -, -, none, -, -⟩ := _examine.contract float64 float64 float64 .mul true site
    (fun i : Fin 2 => after i.succ) (fun i => mem i.succ) (fun i => after i.castSucc)
  rw [e]
  refine ⟨none.2 fun i lost => ?_, ?_, ?_⟩
  · have zero : after i.castSucc = float64Zero := by
      fin_cases i
      · exact a0
      · exact a1
    have h : Ne0 (after i.castSucc) := lost.2.2
    rw [zero] at h
    exact h ⟨isFin_float64Zero, val_float64Zero⟩
  · change Tiny (after 2)
    rw [a2]
    refine ⟨trivial, ?_⟩
    change |(2 : ℝ) ^ (-1010 : ℤ)| < tiny
    rw [abs_of_pos (zpow_pos two_pos _)]
    exact zpow_lt_zpow_right₀ one_lt_two (by norm_num)
  · change Ne0 (after 2)
    rw [a2]
    exact fun h => (zpow_pos (two_pos (α := ℝ)) (-1010)).ne' h.2

/-! ### `_smallest_nonzero` -/

/-- `_smallest_nonzero`, lines 123-126. `abs` is `np.abs` of one entry, 0 for an entry that is 0, infinite or not a
number (for a double `x`: `|x.val|`). Line 126 converts the smallest one to a double. -/
noncomputable irreducible_def _smallest_nonzero (M : ArithModel) {α ι : Type} [Fintype ι] (abs : α → ℝ) (x : ι → α) :
    Float64Val :=
  smallestNonzero M fun i => abs (x i)

/-- If all entries are 0 or there is none, the result is `+∞`. Otherwise it is the smallest modulus of the entries that
are not 0, rounded to a double. If these moduli are doubles (entries in 64 bits) it is this modulus itself: it is never
0 or "not a number", and no entry that is not 0 is smaller. -/
theorem _smallest_nonzero.contract (M : ArithModel) {α ι : Type} [Fintype ι] (abs : α → ℝ) (x : ι → α)
    (nonneg : ∀ i, 0 ≤ abs (x i)) :
    let s := _smallest_nonzero M abs x
    ((∀ i, abs (x i) = 0) → s = .posInf) ∧
    ((∃ i, abs (x i) ≠ 0) → ∃ i, abs (x i) ≠ 0 ∧ (∀ j, abs (x j) ≠ 0 → abs (x i) ≤ abs (x j)) ∧
      s = roundRNVal M.rn M.rn_mem (abs (x i))) ∧
    ((∀ i, IsFloat64 (abs (x i))) →
      (s = .posInf ∨ (s.IsFin ∧ 0 < s.val)) ∧ ∀ i, abs (x i) ≠ 0 → s.IsFin ∧ s.val ≤ abs (x i)) := by
  intro s
  have hs : s = smallestNonzero M fun i => abs (x i) := by
    change _smallest_nonzero M abs x = _
    rw [_smallest_nonzero_def]
  rcases smallestNonzero_cases M (fun i => abs (x i)) nonneg with ⟨z, e⟩ | ⟨i, ne, le, e⟩
  · rw [← hs] at e
    refine ⟨fun _ => e, fun ⟨i, hi⟩ => absurd (z i) hi, fun _ => ⟨Or.inl e, fun i hi => absurd (z i) hi⟩⟩
  · rw [← hs] at e
    refine ⟨fun h => absurd (h i) ne, fun _ => ⟨i, ne, le, e⟩, fun double => ?_⟩
    rw [roundRNVal_eq_self M (double i)] at e
    have pos : 0 < abs (x i) := lt_of_le_of_ne (nonneg i) (Ne.symm ne)
    rw [e]
    exact ⟨Or.inr ⟨trivial, pos⟩, fun j hj => ⟨trivial, le j hj⟩⟩

/-! ### `_sum_of_products` -/

/-- One operand of `@` or `einsum`, as `_sum_of_products` reads it. -/
structure Operand where
  Index : Type
  [fintype : Fintype Index]
  /-- a NumPy array of floating or complex numbers; others are passed over at line 130 -/
  floating : Bool
  /-- `np.isfinite` of an entry -/
  finite : Index → Prop
  /-- `np.abs` of an entry; 0 for an entry that is 0, infinite or not a number -/
  abs : Index → ℝ
  abs_nonneg : ∀ i, 0 ≤ abs i

attribute [instance] Operand.fintype

/-- An array of 64-bit real numbers. -/
noncomputable def Operand.real {ι : Type} [Fintype ι] (x : ι → Float64Val) : Operand where
  Index := ι
  floating := true
  finite i := (x i).IsFin
  abs i := |(x i).val|
  abs_nonneg _ := _root_.abs_nonneg _

open Classical in
/-- An array of complex numbers; `modulus` is NumPy's modulus of one finite entry. -/
noncomputable def Operand.complex {ι : Type} [Fintype ι] (modulus : ComplexF → ℝ) (nonneg : ∀ z, 0 ≤ modulus z)
    (x : ι → ComplexF) :
    Operand where
  Index := ι
  floating := true
  finite i := (x i).IsFin
  abs i := if (x i).IsFin then modulus (x i) else 0
  abs_nonneg i := by
    split_ifs
    exacts [nonneg (x i), le_rfl]

/-- How a complex sum of products reads the operand `o`: entry `i` is the complex number `A i`, its imaginary part is 0
and the modulus that line 136 sees is `|re|`. This holds for a real array, whose entries NumPy turns into `x + 0i`, and
for a complex array whose imaginary parts are 0. -/
def Operand.ReadsAs (o : Operand) (A : o.Index → ComplexF) : Prop :=
  ∀ i, o.finite i → (A i).IsFin ∧ (A i).2.val = 0 ∧ o.abs i = |(A i).1.val|

theorem Operand.readsAs_real {ι : Type} [Fintype ι] (x : ι → Float64Val) :
    (Operand.real x).ReadsAs fun i => (x i, float64Zero) :=
  fun _ h => ⟨⟨h, isFin_float64Zero⟩, val_float64Zero, rfl⟩

/-- `modulus_real`: the modulus of `x + 0i` is `|x|` (`Assumptions.md`, section 8, L7). -/
theorem Operand.readsAs_complex {ι : Type} [Fintype ι] (modulus : ComplexF → ℝ) (nonneg : ∀ z, 0 ≤ modulus z)
    (A : ι → ComplexF) (modulus_real : ∀ z : ComplexF, z.IsFin → z.2.val = 0 → modulus z = |z.1.val|)
    (imag : ∀ i, (A i).2.val = 0) : (Operand.complex modulus nonneg A).ReadsAs A :=
  fun i h => ⟨h, imag i, (if_pos h).trans (modulus_real _ h (imag i))⟩

open Classical in
/-- Python's `min(x, y)`: `y` if `y < x`, else `x`. -/
noncomputable def pymin (x y : Float64Val) : Float64Val := if Float64Val.lt y x then y else x

open Classical in
/-- `_sum_of_products`, lines 129-139. `size` is `np.size(result)`. The result is handed back unchanged. -/
noncomputable irreducible_def _sum_of_products (M : ArithModel) (site : Site) (kind : String) (operands : List Operand)
    (size : ℕ) {β : Type} (result : β) : Watched β :=
  -- line 130
  let floats := operands.filter (·.floating)
  -- lines 133-135: one event for each operand with an entry that is not finite
  let nonFinite := floats.countP fun o => decide (¬ ∀ i, o.finite i)
  -- lines 132 and 136: the product of the smallest moduli (at most 1), one factor after the other, rounded
  let p := floats.foldl (fun p o => M.mul_rn p (pymin (smallestNonzero M o.abs) float64One)) float64One
  -- lines 137-139
  { result := result
    events := _event (_event 0 site (kind ++ " non-finite") nonFinite) site kind
      (if Float64Val.lt p TINY then 1 else 0)
    sums := size }

/-- The factor `min(1, s_i)` of one operand whose moduli are doubles: at most 1, and at most the modulus of every entry
that is not 0. -/
theorem factor_le (M : ArithModel) {ι : Type} [Fintype ι] (abs : ι → ℝ) (nonneg : ∀ i, 0 ≤ abs i)
    (double : ∀ i, IsFloat64 (abs i)) :
    (pymin (smallestNonzero M abs) float64One).IsFin ∧ 0 ≤ (pymin (smallestNonzero M abs) float64One).val ∧
    (pymin (smallestNonzero M abs) float64One).val ≤ 1 ∧
    ∀ i, abs i ≠ 0 → (pymin (smallestNonzero M abs) float64One).val ≤ abs i := by
  classical
  have one : float64One.IsFin ∧ 0 ≤ float64One.val ∧ float64One.val ≤ 1 :=
    ⟨isFin_float64One, by rw [val_float64One]; norm_num, val_float64One.le⟩
  rcases smallestNonzero_cases M abs nonneg with ⟨z, e⟩ | ⟨i, ne, le, e⟩
  · have hm : pymin (smallestNonzero M abs) float64One = float64One := by
      rw [e]; unfold pymin; exact if_pos trivial
    rw [hm]
    exact ⟨one.1, one.2.1, one.2.2, fun i hi => absurd (z i) hi⟩
  rw [roundRNVal_eq_self M (double i)] at e
  have pos : 0 < abs i := lt_of_le_of_ne (nonneg i) (Ne.symm ne)
  by_cases h : 1 < abs i
  · have hm : pymin (smallestNonzero M abs) float64One = float64One := by
      rw [e]; unfold pymin; exact if_pos h
    rw [hm]
    exact ⟨one.1, one.2.1, one.2.2, fun j hj => by rw [val_float64One]; exact h.le.trans (le j hj)⟩
  · have hm : pymin (smallestNonzero M abs) float64One = .finite (abs i) (double i) := by
      rw [e]; unfold pymin; exact if_neg h
    rw [hm]
    exact ⟨trivial, pos.le, not_lt.1 h, fun j hj => le j hj⟩

/-- The product of factors from `[0, 1]`, one after the other, rounded. If it is still at least `T`, then every step was a
normal product, and the exact product is at least `p (1 - u)^k`. -/
theorem product_of_factors (M : ArithModel) (ms : List Float64Val)
    (unit : ∀ m ∈ ms, m.IsFin ∧ 0 ≤ m.val ∧ m.val ≤ 1) :
    (ms.foldl (fun p m => M.mul_rn p m) float64One).IsFin ∧
    0 ≤ (ms.foldl (fun p m => M.mul_rn p m) float64One).val ∧
    (ms.foldl (fun p m => M.mul_rn p m) float64One).val ≤ 1 ∧
    (tiny ≤ (ms.foldl (fun p m => M.mul_rn p m) float64One).val →
      (ms.foldl (fun p m => M.mul_rn p m) float64One).val * (1 - u) ^ ms.length ≤ (ms.map Float64Val.val).prod) := by
  induction ms using List.reverseRecOn with
  | nil =>
    exact ⟨isFin_float64One, by simp [val_float64One], val_float64One.le, fun _ => by simp [val_float64One]⟩
  | append_singleton l m ih =>
    obtain ⟨fin, nonneg, le1, bound⟩ := ih fun x hx => unit x (List.mem_append_left _ hx)
    obtain ⟨mfin, m0, m1⟩ := unit m (List.mem_append_right _ (List.mem_singleton_self m))
    have step : (l ++ [m]).foldl (fun p m => M.mul_rn p m) float64One =
        M.mul_rn (l.foldl (fun p m => M.mul_rn p m) float64One) m := by
      rw [List.foldl_append]; rfl
    rw [step]
    generalize l.foldl (fun p m => M.mul_rn p m) float64One = q at fin nonneg le1 bound ⊢
    have x0 : 0 ≤ q.val * m.val := mul_nonneg nonneg m0
    have r0 : 0 ≤ M.rn (q.val * m.val) := rn_nonneg M x0
    have rq : M.rn (q.val * m.val) ≤ q.val :=
      (rn_mono M (mul_le_of_le_one_right nonneg m1)).trans_eq (rn_of_isFloat64 M (isFloat64_val fin))
    have pfin : (M.mul_rn q m).IsFin := by
      rw [mul_rn_finite M fin mfin, roundRNVal_isFin_iff, abs_of_nonneg r0]
      exact rq.trans (le1.trans one_le_omegaMax)
    have pval : (M.mul_rn q m).val = M.rn (q.val * m.val) := mul_rn_val M pfin
    refine ⟨pfin, by rw [pval]; exact r0, by rw [pval]; exact rq.trans le1, fun big => ?_⟩
    rw [pval] at big ⊢
    have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ q.val * m.val := by
      by_contra small
      have h1 : M.rn (q.val * m.val) ≤ (2 : ℝ) ^ (-1022 : ℤ) :=
        (rn_mono M (not_le.1 small).le).trans_eq
          (rn_of_isFloat64 M (isFloat64_zpow (by norm_num) (by norm_num)))
      linarith [normal_lt_tiny]
    have err := rn_rel_err_of_ge M (x := q.val * m.val) (by rwa [abs_of_nonneg x0])
    rw [abs_of_nonneg x0] at err
    have low : M.rn (q.val * m.val) * (1 - u) ≤ q.val * m.val := by
      have h2 := mul_le_mul_of_nonneg_right
        (show M.rn (q.val * m.val) ≤ (1 + u) * (q.val * m.val) by linarith [(abs_le.1 err).2]) one_sub_u_nonneg
      nlinarith [mul_nonneg x0 (mul_nonneg u_nonneg u_nonneg)]
    have before := bound (big.trans rq)
    rw [List.length_append, List.length_singleton, pow_succ', List.map_append, List.prod_append]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    calc M.rn (q.val * m.val) * ((1 - u) * (1 - u) ^ l.length)
        = M.rn (q.val * m.val) * (1 - u) * (1 - u) ^ l.length := by ring
      _ ≤ q.val * m.val * (1 - u) ^ l.length := mul_le_mul_of_nonneg_right low (one_sub_u_pow_nonneg _)
      _ = q.val * (1 - u) ^ l.length * m.val := by ring
      _ ≤ (l.map Float64Val.val).prod * m.val := mul_le_mul_of_nonneg_right before m0

/-- The first and the second conclusion: with no event all entries are finite, and, for moduli that are doubles, the
product of the factors `min(1, s_i)` is at least `T (1 - u)^k`. -/
theorem _sum_of_products.factors (M : ArithModel) (site : Site) (kind : String) (operands : List Operand) (size : ℕ)
    {β : Type} (result : β) (no_event : (_sum_of_products M site kind operands size result).events = 0) :
    (∀ o ∈ operands.filter (·.floating), ∀ i, o.finite i) ∧
    ((∀ o ∈ operands.filter (·.floating), ∀ i, IsFloat64 (o.abs i)) →
      tiny * (1 - u) ^ (operands.filter (·.floating)).length ≤
        ((operands.filter (·.floating)).map fun o => (pymin (smallestNonzero M o.abs) float64One).val).prod) := by
  classical
  rw [_sum_of_products_def] at no_event
  dsimp only at no_event
  rw [_event_eq_zero, _event_eq_zero] at no_event
  obtain ⟨⟨-, nonFinite⟩, small⟩ := no_event
  generalize operands.filter (·.floating) = floats at nonFinite small ⊢
  refine ⟨fun o ho => ?_, fun double => ?_⟩
  · have h := List.countP_eq_zero.1 nonFinite o ho
    rwa [decide_eq_true_eq, not_not] at h
  have e : floats.foldl (fun p o => M.mul_rn p (pymin (smallestNonzero M o.abs) float64One)) float64One =
      (floats.map fun o => pymin (smallestNonzero M o.abs) float64One).foldl (fun p m => M.mul_rn p m) float64One := by
    rw [List.foldl_map]
  rw [e] at small
  obtain ⟨fin, -, -, bound⟩ := product_of_factors M
    (floats.map fun o => pymin (smallestNonzero M o.abs) float64One) (fun m hm => by
      obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hm
      have h := factor_le M o.abs o.abs_nonneg (double o ho)
      exact ⟨h.1, h.2.1, h.2.2.1⟩)
  rw [List.length_map, List.map_map] at bound
  generalize (floats.map fun o => pymin (smallestNonzero M o.abs) float64One).foldl
    (fun p m => M.mul_rn p m) float64One = p at fin bound small
  have big : tiny ≤ p.val := by
    obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin fin
    refine not_lt.1 fun lt => ?_
    have h : Float64Val.lt (.finite v hv) TINY := lt
    rw [if_pos h] at small
    exact one_ne_zero small
  exact (mul_le_mul_of_nonneg_right big (one_sub_u_pow_nonneg _)).trans (bound big)

/-- Two operands: the product of any entry of one and any entry of the other, both not 0. -/
theorem _sum_of_products.pair (M : ArithModel) (site : Site) (kind : String) (operands : List Operand) (size : ℕ)
    {β : Type} (result : β) (o₁ o₂ : Operand) (two : operands.filter (·.floating) = [o₁, o₂])
    (no_event : (_sum_of_products M site kind operands size result).events = 0)
    (d₁ : ∀ i, IsFloat64 (o₁.abs i)) (d₂ : ∀ i, IsFloat64 (o₂.abs i))
    (i : o₁.Index) (j : o₂.Index) (hi : o₁.abs i ≠ 0) (hj : o₂.abs j ≠ 0) :
    tiny * (1 - u) ^ 2 ≤ o₁.abs i * o₂.abs j := by
  have h := (_sum_of_products.factors M site kind operands size result no_event).2 (by
    rw [two]
    intro o ho
    rcases List.mem_pair.1 ho with rfl | rfl
    exacts [d₁, d₂])
  rw [two] at h
  simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one] at h
  have f₁ := factor_le M o₁.abs o₁.abs_nonneg d₁
  have f₂ := factor_le M o₂.abs o₂.abs_nonneg d₂
  exact h.trans (mul_le_mul (f₁.2.2.2 i hi) (f₂.2.2.2 j hj) f₂.2.1 (o₁.abs_nonneg i))

/-- Outputs: the result unchanged, the counter, the events. With no event:
1. every entry of every floating operand is finite;
2. if the moduli are doubles (64-bit operands): take one entry from each operand, none of them 0; then the product of
   all of them, and of any part of them, is at least `T (1 - u)^k`, `k` the number of floating operands;
3. for two real operands: an entry of the result that is a finite sum of `N` rounded products of entries (any order,
   fused or not: standing assumption on libraries) has an error of at most `((1+u)^N - 1) Σ |a b|`, with no absolute
   loss;
4. for a complex sum of products of two operands whose imaginary parts are 0 (each a complex array or a real one,
   `Operand.ReadsAs`), if a complex product is formed from four real ones: the same for the real part, and the imaginary
   part of the entry is 0.
Not claimed: that the result is finite, or 0 or at least `T`; nothing for three or more operands beyond 1 and 2. -/
theorem _sum_of_products.contract (M : ArithModel) (site : Site) (kind : String) (operands : List Operand) (size : ℕ)
    {β : Type} (result : β) :
    let c := _sum_of_products M site kind operands size result
    let floats := operands.filter (·.floating)
    c.result = result ∧ c.sums = size ∧ c.looked = 0 ∧
    (c.events = 0 →
      (∀ o ∈ floats, ∀ i, o.finite i) ∧
      ((∀ o ∈ floats, ∀ i, IsFloat64 (o.abs i)) →
        ∀ pick : (k : Fin floats.length) → (floats.get k).Index, (∀ k, (floats.get k).abs (pick k) ≠ 0) →
          ∀ S : Finset (Fin floats.length),
            tiny * (1 - u) ^ floats.length ≤ ∏ k ∈ S, (floats.get k).abs (pick k)) ∧
      (∀ (ι κ : Type) [Fintype ι] [Fintype κ] (A : ι → Float64Val) (B : κ → Float64Val),
        floats = [Operand.real A, Operand.real B] →
        ∀ (N : ℕ) (ia : Fin N → ι) (ib : Fin N → κ) (r : Float64Val),
          IsMatmulRealResult M (A ∘ ia) (B ∘ ib) r → r.IsFin →
          |r.val - ∑ s, (A (ia s)).val * (B (ib s)).val| ≤
            ((1 + u) ^ N - 1) * ∑ s, |(A (ia s)).val * (B (ib s)).val|) ∧
      (∀ o₁ o₂ : Operand, floats = [o₁, o₂] →
        ∀ (A : o₁.Index → ComplexF) (B : o₂.Index → ComplexF), o₁.ReadsAs A → o₂.ReadsAs B →
        ∀ (N : ℕ) (ia : Fin N → o₁.Index) (ib : Fin N → o₂.Index) (r : ComplexF),
          IsMatmulComplexResult M (A ∘ ia) (B ∘ ib) r →
          (r.1.IsFin → |r.1.val - ∑ s, (A (ia s)).1.val * (B (ib s)).1.val| ≤
              ((1 + u) ^ N - 1) * ∑ s, |(A (ia s)).1.val * (B (ib s)).1.val|) ∧
          r.2.IsFin ∧ r.2.val = 0)) := by
  intro c floats
  have parts : c.result = result ∧ c.sums = size ∧ c.looked = 0 := by
    have hc : c = _sum_of_products M site kind operands size result := rfl
    rw [_sum_of_products_def] at hc
    rw [hc]
    exact ⟨rfl, rfl, rfl⟩
  refine ⟨parts.1, parts.2.1, parts.2.2, fun ev => ?_⟩
  obtain ⟨fin, low⟩ := _sum_of_products.factors M site kind operands size result ev
  refine ⟨fin, fun double pick ne S => ?_, ?_, ?_⟩
  · have unit := fun k : Fin floats.length =>
      factor_le M (floats.get k).abs (floats.get k).abs_nonneg (double _ (List.get_mem floats k))
    have all : tiny * (1 - u) ^ floats.length ≤
        ∏ k : Fin floats.length, (pymin (smallestNonzero M (floats.get k).abs) float64One).val := by
      refine (low double).trans_eq ?_
      exact (Fin.prod_univ_fun_getElem floats fun o => (pymin (smallestNonzero M o.abs) float64One).val).symm
    refine all.trans (le_trans ?_ (Finset.prod_le_prod (fun k _ => (unit k).2.1) fun k _ => (unit k).2.2.2 _ (ne k)))
    rw [← Finset.prod_sdiff (Finset.subset_univ S)]
    exact mul_le_of_le_one_left (Finset.prod_nonneg fun k _ => (unit k).2.1)
      (Finset.prod_le_one (fun k _ => (unit k).2.1) fun k _ => (unit k).2.2.1)
  · intro ι κ _ _ A B two N ia ib r hr rfin
    have fA : ∀ i, (A i).IsFin := fin (Operand.real A) (by change _ ∈ floats; rw [two]; simp)
    have fB : ∀ i, (B i).IsFin := fin (Operand.real B) (by change _ ∈ floats; rw [two]; simp)
    obtain ⟨t, perm, rfl⟩ := hr
    have normal : ∀ p ∈ leafPairs t, p.1.val * p.2.val = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |p.1.val * p.2.val| := by
      intro p hp
      obtain ⟨s, rfl⟩ := List.mem_ofFn.1 (perm.mem_iff.1 hp)
      by_cases h0 : (A (ia s)).val * (B (ib s)).val = 0
      · exact Or.inl h0
      right
      have h := _sum_of_products.pair M site kind operands size result _ _ two ev
        (fun i => isFloat64_abs (isFloat64_val (fA i))) (fun i => isFloat64_abs (isFloat64_val (fB i)))
        (ia s) (ib s) (abs_ne_zero.2 (left_ne_zero_of_mul h0)) (abs_ne_zero.2 (right_ne_zero_of_mul h0))
      change tiny * (1 - u) ^ 2 ≤ |(A (ia s)).val| * |(B (ib s)).val| at h
      change _ ≤ |(A (ia s)).val * (B (ib s)).val|
      rw [abs_mul]
      exact normal_le_below_tiny.trans h
    have bound := sum_of_products_bound M t normal rfin
    have eE : t.evalExact = ∑ s, (A (ia s)).val * (B (ib s)).val := by
      rw [evalExact_eq_sum, (perm.map _).sum_eq, List.map_ofFn, List.sum_ofFn]; rfl
    have eB : t.evalAbs = ∑ s, |(A (ia s)).val * (B (ib s)).val| := by
      rw [evalAbs_eq_sum, (perm.map _).sum_eq, List.map_ofFn, List.sum_ofFn]; rfl
    have count : (leafPairs t).countP (fun p => decide (p.1.val * p.2.val ≠ 0)) ≤ N :=
      List.countP_le_length.trans_eq (by rw [perm.length_eq, List.length_ofFn])
    rw [eE, eB] at bound
    exact bound.trans (mul_le_mul_of_nonneg_right (sub_le_sub_right (pow_le_pow_right₀ one_le_one_add_u count) 1)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  · intro o₁ o₂ two A B readsA readsB N ia ib r hr
    have finA : ∀ i, o₁.finite i := fin o₁ (by change _ ∈ floats; rw [two]; simp)
    have finB : ∀ i, o₂.finite i := fin o₂ (by change _ ∈ floats; rw [two]; simp)
    have fA : ∀ i, (A i).IsFin := fun i => (readsA i (finA i)).1
    have fB : ∀ i, (B i).IsFin := fun i => (readsB i (finB i)).1
    have za : ∀ i, (A i).2.val = 0 := fun i => (readsA i (finA i)).2.1
    have zb : ∀ i, (B i).2.val = 0 := fun i => (readsB i (finB i)).2.1
    have mA : ∀ i, o₁.abs i = |(A i).1.val| := fun i => (readsA i (finA i)).2.2
    have mB : ∀ i, o₂.abs i = |(B i).1.val| := fun i => (readsB i (finB i)).2.2
    have dA : ∀ i, IsFloat64 (o₁.abs i) := fun i => by
      rw [mA]; exact isFloat64_abs (isFloat64_val (fA i).1)
    have dB : ∀ i, IsFloat64 (o₂.abs i) := fun i => by
      rw [mB]; exact isFloat64_abs (isFloat64_val (fB i).1)
    obtain ⟨⟨tRe, pRe, eRe⟩, ⟨tIm, pIm, eIm⟩⟩ := hr
    refine ⟨fun rfin => ?_, ?_⟩
    · rw [eRe] at rfin ⊢
      have second : ∀ s, (A (ia s)).2.neg.val * (B (ib s)).2.val = 0 := fun s => by rw [zb, mul_zero]
      have normal : ∀ p ∈ leafPairs tRe,
          p.1.val * p.2.val = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |p.1.val * p.2.val| := by
        intro p hp
        rcases List.mem_append.1 (pRe.mem_iff.1 hp) with h | h
        · obtain ⟨s, rfl⟩ := List.mem_ofFn.1 h
          by_cases h0 : (A (ia s)).1.val * (B (ib s)).1.val = 0
          · exact Or.inl h0
          right
          have h := _sum_of_products.pair M site kind operands size result _ _ two ev dA dB (ia s) (ib s)
            (show o₁.abs (ia s) ≠ 0 by rw [mA]; exact abs_ne_zero.2 (left_ne_zero_of_mul h0))
            (show o₂.abs (ib s) ≠ 0 by rw [mB]; exact abs_ne_zero.2 (right_ne_zero_of_mul h0))
          rw [mA, mB] at h
          change _ ≤ |(A (ia s)).1.val * (B (ib s)).1.val|
          rw [abs_mul]
          exact normal_le_below_tiny.trans h
        · obtain ⟨s, rfl⟩ := List.mem_ofFn.1 h
          exact Or.inl (second s)
      have bound := sum_of_products_bound M tRe normal rfin
      have eE : tRe.evalExact = ∑ s, (A (ia s)).1.val * (B (ib s)).1.val := by
        rw [evalExact_eq_sum, (pRe.map _).sum_eq, List.map_append, List.sum_append, List.map_ofFn, List.map_ofFn,
          List.sum_ofFn, List.sum_ofFn]
        simp [second]
      have eB : tRe.evalAbs = ∑ s, |(A (ia s)).1.val * (B (ib s)).1.val| := by
        rw [evalAbs_eq_sum, (pRe.map _).sum_eq, List.map_append, List.sum_append, List.map_ofFn, List.map_ofFn,
          List.sum_ofFn, List.sum_ofFn]
        simp [zb]
      have count : (leafPairs tRe).countP (fun p => decide (p.1.val * p.2.val ≠ 0)) ≤ N := by
        rw [pRe.countP_eq, List.countP_append]
        have zero : (List.ofFn fun s => (((A ∘ ia) s).2.neg, ((B ∘ ib) s).2)).countP
            (fun p => decide (p.1.val * p.2.val ≠ 0)) = 0 := by
          refine List.countP_eq_zero.2 fun p hp => ?_
          obtain ⟨s, rfl⟩ := List.mem_ofFn.1 hp
          rw [decide_eq_true_eq, not_not]
          exact second s
        rw [zero, add_zero]
        exact List.countP_le_length.trans_eq (List.length_ofFn ..)
      rw [eE, eB] at bound
      exact bound.trans (mul_le_mul_of_nonneg_right (sub_le_sub_right (pow_le_pow_right₀ one_le_one_add_u count) 1)
        (Finset.sum_nonneg fun _ _ => abs_nonneg _))
    · rw [eIm]
      refine evalRN_of_zero_products M tIm fun p hp => ?_
      rcases List.mem_append.1 (pIm.mem_iff.1 hp) with h | h
      · obtain ⟨s, rfl⟩ := List.mem_ofFn.1 h
        exact ⟨(fA _).1, (fB _).2, show (A (ia s)).1.val * (B (ib s)).2.val = 0 by rw [zb, mul_zero]⟩
      · obtain ⟨s, rfl⟩ := List.mem_ofFn.1 h
        exact ⟨(fA _).2, (fB _).1, show (A (ia s)).2.val * (B (ib s)).1.val = 0 by rw [za, zero_mul]⟩

/-- Operands whose entries are finite and of modulus 1 count no event, so the conclusions above are not empty. -/
theorem _sum_of_products.no_event_of_ones (M : ArithModel) (site : Site) (kind : String) (operands : List Operand)
    (size : ℕ) {β : Type} (result : β)
    (ones : ∀ o ∈ operands, Nonempty o.Index ∧ (∀ i, o.finite i) ∧ ∀ i, o.abs i = 1) :
    (_sum_of_products M site kind operands size result).events = 0 := by
  classical
  have one : M.mul_rn float64One float64One = float64One := by
    rw [mul_rn_finite M isFin_float64One isFin_float64One, val_float64One, mul_one]
    exact roundRNVal_eq_self M isFloat64_one
  have factor : ∀ o ∈ operands, pymin (smallestNonzero M o.abs) float64One = float64One := by
    intro o ho
    obtain ⟨⟨i0⟩, -, h1⟩ := ones o ho
    have s : smallestNonzero M o.abs = float64One := by
      rcases smallestNonzero_cases M o.abs o.abs_nonneg with ⟨z, -⟩ | ⟨i, -, -, e⟩
      · have h := z i0
        rw [h1] at h
        exact absurd h one_ne_zero
      · rw [e, h1]
        exact roundRNVal_eq_self M isFloat64_one
    rw [s]; unfold pymin; exact if_neg (lt_irrefl (1 : ℝ))
  have product : ∀ l : List Operand, (∀ o ∈ l, o ∈ operands) →
      l.foldl (fun p o => M.mul_rn p (pymin (smallestNonzero M o.abs) float64One)) float64One = float64One := by
    intro l
    induction l with
    | nil => exact fun _ => rfl
    | cons o l ih =>
      intro sub
      rw [List.foldl_cons, factor o (sub o List.mem_cons_self), one]
      exact ih fun x hx => sub x (List.mem_cons_of_mem _ hx)
  have small : ¬ Float64Val.lt float64One TINY := fun h => by
    have h' : (1 : ℝ) < tiny := h
    linarith [tiny_lt_one]
  rw [_sum_of_products_def]
  dsimp only
  rw [_event_eq_zero, _event_eq_zero]
  refine ⟨⟨rfl, List.countP_eq_zero.2 fun o ho => ?_⟩, ?_⟩
  · rw [decide_eq_true_eq, not_not]
    exact (ones o (List.mem_filter.1 ho).1).2.1
  · rw [product _ fun o ho => (List.mem_filter.1 ho).1]
    exact if_neg small

/-- What the fourth conclusion assumes can be met all at once: a real operand read as `1 + 0i` beside a complex one
with the modulus `|re|`, no event, and a result of the four-product form. -/
example (M : ArithModel) (site : Site) :
    let A : Fin 1 → ComplexF := fun _ => (float64One, float64Zero)
    let modulus : ComplexF → ℝ := fun z => |z.1.val|
    let real := Operand.real fun _ : Fin 1 => float64One
    let complex := Operand.complex modulus (fun _ => abs_nonneg _) A
    real.ReadsAs A ∧ complex.ReadsAs A ∧
    (_sum_of_products M site "einsum" [real, complex] 1 float64One).events = 0 ∧
    ∃ r, IsMatmulComplexResult M A A r := by
  intro A modulus real complex
  have pairs : ∀ a b c d : Float64Val, leafPairs (.add (.prod a b) (.prod c d)) = [(a, b)] ++ [(c, d)] := fun _ _ _ _ => by
    simp [leafPairs]
  have unit : |float64One.val| = 1 := by rw [val_float64One, abs_one]
  have fin : ∀ i, (A i).IsFin := fun _ => ⟨isFin_float64One, isFin_float64Zero⟩
  refine ⟨Operand.readsAs_real _, Operand.readsAs_complex _ _ _ (fun _ _ _ => rfl) fun _ => val_float64Zero,
    _sum_of_products.no_event_of_ones M site _ _ _ _ fun o ho => ?_,
    ((DotTree.add (.prod float64One float64One) (.prod float64Zero.neg float64Zero)).evalRN M,
      (DotTree.add (.prod float64One float64Zero) (.prod float64Zero float64One)).evalRN M),
    ⟨_, ?_, rfl⟩, ⟨_, ?_, rfl⟩⟩
  · rcases List.mem_pair.1 ho with rfl | rfl
    · exact ⟨⟨(0 : Fin 1)⟩, fun _ => isFin_float64One, fun _ => unit⟩
    · exact ⟨⟨(0 : Fin 1)⟩, fin, fun i => (if_pos (fin i)).trans unit⟩
  · rw [pairs]; simp [A]
  · rw [pairs]; simp [A]

/-! ### `matmul` -/

/-- `a @ b` of NumPy for real arrays: each entry is a sum of rounded products in some order, fused or not
(`Assumptions.md`, section 5, matrix products; no document). A sum without terms is 0. -/
def matmul_call (M : ArithModel) {m N n : ℕ} (a : Fin m → Fin N → Float64Val) (b : Fin N → Fin n → Float64Val) :
    Prog (Fin m → Fin n → Float64Val) :=
  Prog.any fun X => ∀ i k, IsMatmulRealResult M (a i) (fun s => b s k) (X i k) ∨ (N = 0 ∧ X i k = float64Zero)

theorem matmul_call.exists_result (M : ArithModel) {m N n : ℕ} (a : Fin m → Fin N → Float64Val)
    (b : Fin N → Fin n → Float64Val) : ∃ X, X ∈ matmul_call M a b := by
  rcases Nat.eq_zero_or_pos N with h | h
  · exact ⟨fun _ _ => float64Zero, fun _ _ => Or.inr ⟨h, rfl⟩⟩
  · exact ⟨fun i k => (leftDotTree h (a i) fun s => b s k).evalRN M,
      fun i k => Or.inl ⟨_, by rw [leftDotTree_leafPairs], rfl⟩⟩

/-- `matmul`, lines 142-143. -/
noncomputable irreducible_def matmul (M : ArithModel) (site : Site) {m N n : ℕ} (a : Fin m → Fin N → Float64Val)
    (b : Fin N → Fin n → Float64Val) : Prog (Watched (Fin m → Fin n → Float64Val)) := do
  let X ← matmul_call M a b
  pure (_sum_of_products M site "matmul"
    [Operand.real fun p : Fin m × Fin N => a p.1 p.2, Operand.real fun p : Fin N × Fin n => b p.1 p.2] (m * n) X)

/-- The result is the matrix product, unchanged. With no event: all entries of `a` and `b` are finite; each product of
an entry of `a` and one of `b` is 0 because a factor is 0, or at least `T (1 - u)^2`; and a finite entry of the result
has an error of at most `((1+u)^N - 1) Σ |a b|`, `N` the inner length. Nothing is said about overflow. -/
theorem matmul.contract (M : ArithModel) (site : Site) {m N n : ℕ} (a : Fin m → Fin N → Float64Val)
    (b : Fin N → Fin n → Float64Val) {c : Watched (Fin m → Fin n → Float64Val)} (call : c ∈ matmul M site a b) :
    c.result ∈ matmul_call M a b ∧ c.sums = m * n ∧
    (c.events = 0 →
      (∀ i s, (a i s).IsFin) ∧ (∀ s k, (b s k).IsFin) ∧
      (∀ i s s' k, (a i s).val * (b s' k).val = 0 ∨ tiny * (1 - u) ^ 2 ≤ |(a i s).val * (b s' k).val|) ∧
      ∀ i k, (c.result i k).IsFin →
        |(c.result i k).val - ∑ s, (a i s).val * (b s k).val| ≤
          ((1 + u) ^ N - 1) * ∑ s, |(a i s).val * (b s k).val|) := by
  rw [matmul_def] at call
  obtain ⟨X, hX, call⟩ := Prog.mem_bind.1 call
  obtain rfl := Prog.mem_pure.1 call
  obtain ⟨A, hA⟩ : ∃ A : Fin m × Fin N → Float64Val, A = fun p => a p.1 p.2 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Fin N × Fin n → Float64Val, B = fun p => b p.1 p.2 := ⟨_, rfl⟩
  rw [← hA, ← hB]
  have floats : [Operand.real A, Operand.real B].filter (·.floating) = [Operand.real A, Operand.real B] := rfl
  obtain ⟨res, sums, -, rest⟩ :=
    _sum_of_products.contract M site "matmul" [Operand.real A, Operand.real B] (m * n) X
  refine ⟨by rw [res]; exact hX, sums, fun ev => ?_⟩
  obtain ⟨fin, -, real, -⟩ := rest ev
  have fA : ∀ p, (A p).IsFin := fin (Operand.real A) (by rw [floats]; simp)
  have fB : ∀ p, (B p).IsFin := fin (Operand.real B) (by rw [floats]; simp)
  refine ⟨fun i s => by have h := fA (i, s); rwa [hA] at h, fun s k => by have h := fB (s, k); rwa [hB] at h,
    fun i s s' k => ?_, fun i k finite => ?_⟩
  · by_cases h0 : (a i s).val * (b s' k).val = 0
    · exact Or.inl h0
    right
    have h := _sum_of_products.pair M site "matmul" _ (m * n) X _ _ floats ev
      (fun p => isFloat64_abs (isFloat64_val (fA p))) (fun p => isFloat64_abs (isFloat64_val (fB p)))
      (i, s) (s', k)
      (show |(A (i, s)).val| ≠ 0 by rw [hA]; exact abs_ne_zero.2 (left_ne_zero_of_mul h0))
      (show |(B (s', k)).val| ≠ 0 by rw [hB]; exact abs_ne_zero.2 (right_ne_zero_of_mul h0))
    change tiny * (1 - u) ^ 2 ≤ |(A (i, s)).val| * |(B (s', k)).val| at h
    rw [hA, hB] at h
    rw [abs_mul]
    exact h
  · rw [res] at finite ⊢
    rcases hX i k with h | ⟨h0, h⟩
    · have key := real _ _ A B floats N (fun s => (i, s)) (fun s => (s, k)) (X i k)
        (by rw [hA, hB]; exact h) finite
      rw [hA, hB] at key
      exact key
    · subst h0
      rw [h]
      simp [val_float64Zero]

theorem matmul.exists_result (M : ArithModel) (site : Site) {m N n : ℕ} (a : Fin m → Fin N → Float64Val)
    (b : Fin N → Fin n → Float64Val) : ∃ c, c ∈ matmul M site a b := by
  rw [matmul_def]
  exact Prog.exists_bind (matmul_call.exists_result M a b) fun _ _ => Prog.exists_pure _

/-! ### `unseen` -/

/-- `unseen`, lines 146-148. `looked_up` is what `getattr(obj, name)` gives, with the events of this lookup (there are
some if `obj` is the object of class `_Numpy`). -/
def unseen (site : Site) {α : Type} (looked_up : Watched α) (name : String) : Watched α :=
  { looked_up with events := _event looked_up.events site ("product not seen: " ++ name) 1 }

/-- At least one event, always; the attribute that was asked for. So a run with 0 events has not used one. -/
theorem unseen.contract (site : Site) {α : Type} (looked_up : Watched α) (name : String) :
    let c := unseen site looked_up name
    c.result = looked_up.result ∧ looked_up.events ≤ c.events ∧
    Multiset.card c.events = Multiset.card looked_up.events + 1 ∧ c.events ≠ 0 := by
  refine ⟨rfl, (_event.contract _ _ _ _).1, (_event.contract _ _ _ _).2, fun h => ?_⟩
  exact one_ne_zero (_event_eq_zero.1 h).2

/-! ### `_Numpy.__getattr__` -/

/-- What `_Numpy.__getattr__` hands back for a name: NumPy's function itself, or one of the wrappers. -/
inductive Handed | itself | outer | elementary | power_of_e_or_2 | einsum

/-- The names of lines 37-41. -/
def EXACT_NAMES : List String :=
  ["abs", "all", "amax", "amin", "any", "arange", "argsort", "array", "asarray", "atleast_2d", "bincount", "bool_",
   "broadcast_to", "clongdouble", "complexfloating", "concatenate", "conj", "count_nonzero", "cumsum", "diff", "empty",
   "errstate", "float64", "floating", "frexp", "full", "inf", "int64", "isfinite", "isin", "isinf", "log2",
   "longdouble", "max", "maximum", "min", "minimum", "moveaxis", "nan", "nan_to_num", "ndarray", "ndim", "newaxis",
   "nonzero", "number", "ones", "pi", "r_", "real", "repeat", "searchsorted", "sign", "sqrt", "stack", "sum",
   "swapaxes", "triu", "unique", "unravel_index", "where", "zeros"]

/-- `_Numpy.__getattr__`, lines 154-186: which function is handed back, and what is counted when the name is asked for.
(A name that NumPy does not have stops the program at line 155.) -/
def _Numpy.__getattr__ (site : Site) (name : String) : Watched Handed :=
  if name ∈ EXACT_NAMES then ⟨.itself, 0, 0, 0⟩                                                  -- lines 156-157
  else if name = "outer" then ⟨.outer, 0, 0, 0⟩                                                  -- lines 158-159
  else if name ∈ ["prod", "log1p", "hypot", "ldexp"] then ⟨.elementary, 0, 0, 0⟩                 -- lines 160-174
  else if name ∈ ["exp2", "exp"] then ⟨.power_of_e_or_2, 0, 0, 0⟩                                -- lines 175-182
  else if name = "einsum" then ⟨.einsum, 0, 0, 0⟩                                                -- lines 183-184
  else ⟨.itself, _event 0 site ("numpy function outside the lists: " ++ name) 1, 0, 0⟩           -- lines 185-186

/-- The wrapper for `outer`, line 159: the entry `(i, j)` of NumPy's result is `RN(a_i b_j)`; `_examine` sees `a` as a
column and `b` as a row. `a` and `b` are already flattened. -/
noncomputable irreducible_def _Numpy.__getattr__.outer (M : ArithModel) (site : Site) {m n : ℕ}
    (a : Fin m → Float64Val) (b : Fin n → Float64Val) : Watched (Fin m × Fin n → Float64Val) :=
  _examine float64 float64 float64 .mul true site (fun p => M.mul_rn (a p.1) (b p.2)) (fun p => a p.1)
    (fun p => b p.2)

open Classical in
/-- The wrapper `elementary`, lines 161-173, for a function that works entry by entry (`hypot`, `log1p`, `ldexp`).
`r` is what NumPy's function returned; `first`, `second` are its arguments. **Not for `name = "prod"`**: its test and
its shapes differ, and it is not modelled (the nine files do not use it, the page does not cover it). -/
noncomputable irreducible_def _Numpy.__getattr__.elementary (site : Site) (name : String) {ι : Type} [Fintype ι]
    (first second r : ι → Float64Val) : Watched (ι → Float64Val) :=
  let exact_nonzero := fun i => if name = "hypot" then Ne0 (first i) ∨ Ne0 (second i) else Ne0 (first i)
  let lost := Finset.univ.filter fun i => Tiny (r i) ∧ exact_nonzero i
  { result := r, events := _event 0 site ("np." ++ name) lost.card }

open Classical in
/-- The wrapper `power_of_e_or_2`, lines 176-181 (`exp`, `exp2`; the nine files use neither). -/
noncomputable irreducible_def _Numpy.__getattr__.power_of_e_or_2 (site : Site) (name : String) {ι : Type} [Fintype ι]
    (r : ι → Float64Val) : Watched (ι → Float64Val) :=
  { result := r, events := _event 0 site ("np." ++ name) (Finset.univ.filter fun i => Tiny (r i)).card }

/-- The wrapper for `einsum`, line 184. `result` is what NumPy's `einsum` returned. -/
noncomputable irreducible_def _Numpy.__getattr__.einsum (M : ArithModel) (site : Site) (operands : List Operand)
    (size : ℕ) {β : Type} (result : β) : Watched β :=
  _sum_of_products M site "einsum" operands size result

/-- NumPy's `hypot` for one entry with finite arguments and a finite result
(OPEN, no document: `Assumptions.md`, section 8, L7). -/
structure HypotFacts (a b r : Float64Val) : Prop where
  zero_left : a.val = 0 → r.val = |b.val|
  zero_right : b.val = 0 → r.val = |a.val|
  normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ Real.sqrt (a.val ^ 2 + b.val ^ 2) →
    |r.val - Real.sqrt (a.val ^ 2 + b.val ^ 2)| ≤ 8 * u * Real.sqrt (a.val ^ 2 + b.val ^ 2)
  below : Real.sqrt (a.val ^ 2 + b.val ^ 2) < (2 : ℝ) ^ (-1022 : ℤ) → |r.val| < tiny

/-- The facts on `hypot` can be met: the correctly rounded value has them. -/
theorem HypotFacts.of_rounded (M : ArithModel) (a b : Float64Val) (ha : a.IsFin) (hb : b.IsFin)
    (h : (roundRNVal M.rn M.rn_mem (Real.sqrt (a.val ^ 2 + b.val ^ 2))).IsFin) :
    HypotFacts a b (roundRNVal M.rn M.rn_mem (Real.sqrt (a.val ^ 2 + b.val ^ 2))) := by
  have val := roundRNVal_val M h
  have X0 : 0 ≤ Real.sqrt (a.val ^ 2 + b.val ^ 2) := Real.sqrt_nonneg _
  refine ⟨fun a0 => ?_, fun b0 => ?_, fun big => ?_, fun small => ?_⟩
  · have e : Real.sqrt (a.val ^ 2 + b.val ^ 2) = |b.val| := by
      rw [a0, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs]
    rw [val, e, rn_of_isFloat64 M (isFloat64_abs (isFloat64_val hb))]
  · have e : Real.sqrt (a.val ^ 2 + b.val ^ 2) = |a.val| := by
      rw [b0, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
    rw [val, e, rn_of_isFloat64 M (isFloat64_abs (isFloat64_val ha))]
  · rw [val]
    have err := rn_rel_err_of_ge M (x := Real.sqrt (a.val ^ 2 + b.val ^ 2)) (by rwa [abs_of_nonneg X0])
    rw [abs_of_nonneg X0] at err
    exact err.trans (mul_le_mul_of_nonneg_right (by have := u_nonneg; linarith) X0)
  · rw [val]
    exact (abs_rn_le_of_abs_le M (isFloat64_zpow (by norm_num) (by norm_num)).1
      (by rw [abs_of_nonneg X0]; exact small.le)).trans_lt normal_lt_tiny

open Classical in
/-- For the names that the nine files use:
* a name of lines 37-41: NumPy's function itself, no event;
* `outer`, `hypot`, `einsum`: a wrapper, no event at the lookup;
* a name in no list adds an event as soon as it is asked for; so with 0 events only the names of the lists were used;
* `outer`: the call is that of `mul` on the entries `a_i`, `b_j`, so `mul.contract` holds for each entry;
* `hypot`: the result is unchanged; an event is counted exactly for the entries that are small with an argument that
  is not 0; with no event a small entry has both arguments 0. With the assumption on `hypot`,
  for finite entries: `x' = 0` and both arguments 0, or `|x'| ≥ T`; and for finite arguments the exact value `x` is 0 or
  above `T/2`, with `|x' - x| ≤ 8 u x`;
* `einsum`: the call is `_sum_of_products`, so its contract holds.
Not covered (the nine files do not use them): `prod`, `log1p`, `ldexp`, `exp`, `exp2`. -/
theorem _Numpy.__getattr__.contract (M : ArithModel) (site : Site) (name : String) :
    let handed := _Numpy.__getattr__ site name
    (name ∈ EXACT_NAMES → handed.result = .itself ∧ handed.events = 0) ∧
    (name = "outer" → handed.result = .outer ∧ handed.events = 0) ∧
    (name = "hypot" → handed.result = .elementary ∧ handed.events = 0) ∧
    (name = "einsum" → handed.result = .einsum ∧ handed.events = 0) ∧
    (handed.events = 0 →
      name ∈ EXACT_NAMES ∨ name ∈ ["outer", "prod", "log1p", "hypot", "ldexp", "exp2", "exp", "einsum"]) ∧
    (name ∉ EXACT_NAMES → name ∉ ["outer", "prod", "log1p", "hypot", "ldexp", "exp2", "exp", "einsum"] →
      handed.result = .itself ∧ Multiset.card handed.events = 1) ∧
    (∀ (m n : ℕ) (a : Fin m → Float64Val) (b : Fin n → Float64Val),
      _Numpy.__getattr__.outer M site a b = mul M true site (fun p : Fin m × Fin n => a p.1) (fun p => b p.2)) ∧
    (∀ (ι : Type) [Fintype ι] (a b r : ι → Float64Val),
      let c := _Numpy.__getattr__.elementary site "hypot" a b r
      c.result = r ∧
      (c.events = 0 ↔ ∀ i, ¬ (Tiny (r i) ∧ (Ne0 (a i) ∨ Ne0 (b i)))) ∧
      Multiset.card c.events = (Finset.univ.filter fun i => Tiny (r i) ∧ (Ne0 (a i) ∨ Ne0 (b i))).card ∧
      (c.events = 0 → ∀ i, Tiny (r i) → ¬ Ne0 (a i) ∧ ¬ Ne0 (b i)) ∧
      ((∀ i, (a i).IsFin → (b i).IsFin → (r i).IsFin → HypotFacts (a i) (b i) (r i)) → c.events = 0 →
        ∀ i, (a i).IsFin → (b i).IsFin → (r i).IsFin →
          let x := Real.sqrt ((a i).val ^ 2 + (b i).val ^ 2)
          (((r i).val = 0 ∧ (a i).val = 0 ∧ (b i).val = 0) ∨ tiny ≤ |(r i).val|) ∧
          (x = 0 ∨ tiny / 2 < x) ∧ |(r i).val - x| ≤ 8 * u * x)) ∧
    (∀ (operands : List Operand) (size : ℕ) (β : Type) (result : β),
      _Numpy.__getattr__.einsum M site operands size result =
        _sum_of_products M site "einsum" operands size result) := by
  intro handed
  have def_ : handed = _Numpy.__getattr__ site name := rfl
  unfold arith.range_monitor_numpy._Numpy.__getattr__ at def_
  refine ⟨fun hn => ?_, fun hn => ?_, fun hn => ?_, fun hn => ?_, fun hz => ?_, fun h1 h2 => ?_, fun m n a b => ?_,
    ?_, fun operands size β result => by rw [_Numpy.__getattr__.einsum_def]⟩
  · rw [if_pos hn] at def_
    rw [def_]; exact ⟨rfl, rfl⟩
  · subst hn
    rw [if_neg (by simp [EXACT_NAMES]), if_pos rfl] at def_
    rw [def_]; exact ⟨rfl, rfl⟩
  · subst hn
    rw [if_neg (by simp [EXACT_NAMES]), if_neg (by simp), if_pos (by simp)] at def_
    rw [def_]; exact ⟨rfl, rfl⟩
  · subst hn
    rw [if_neg (by simp [EXACT_NAMES]), if_neg (by simp), if_neg (by simp), if_neg (by simp), if_pos rfl] at def_
    rw [def_]; exact ⟨rfl, rfl⟩
  · split_ifs at def_ with h1 h2 h3 h4 h5
    · exact Or.inl h1
    · exact Or.inr (by simp [h2])
    · refine Or.inr ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h3 ⊢
      tauto
    · refine Or.inr ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h4 ⊢
      tauto
    · exact Or.inr (by simp [h5])
    · rw [def_] at hz
      exact absurd (_event_eq_zero.1 hz).2 one_ne_zero
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h2
    obtain ⟨o, p, l, h, ld, e2, e, es⟩ := h2
    rw [if_neg h1, if_neg o, if_neg (by simp [p, l, h, ld]), if_neg (by simp [e2, e]), if_neg es] at def_
    rw [def_]
    exact ⟨rfl, by simp [_event, counted]⟩
  · rw [_Numpy.__getattr__.outer_def, mul_def]
  · intro ι _ a b r c
    classical
    obtain ⟨lost, hlost⟩ : ∃ lost : Finset ι,
        lost = Finset.univ.filter fun i => Tiny (r i) ∧ (Ne0 (a i) ∨ Ne0 (b i)) := ⟨_, rfl⟩
    have hc : c = { result := r, events := _event 0 site ("np." ++ "hypot") lost.card } := by
      change _Numpy.__getattr__.elementary site "hypot" a b r = _
      rw [_Numpy.__getattr__.elementary_def, hlost]
      simp only [if_true]
    have nolost : c.events = 0 → ∀ i, ¬ (Tiny (r i) ∧ (Ne0 (a i) ∨ Ne0 (b i))) := by
      intro h i hi
      rw [hc] at h
      have empty := Finset.card_eq_zero.1 (_event_eq_zero.1 h).2
      have mem : i ∈ lost := by rw [hlost]; exact Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩
      rw [empty] at mem
      exact Finset.notMem_empty i mem
    have none : c.events = 0 ↔ ∀ i, ¬ (Tiny (r i) ∧ (Ne0 (a i) ∨ Ne0 (b i))) := by
      refine ⟨nolost, fun h => ?_⟩
      rw [hc]
      refine _event_eq_zero.2 ⟨rfl, Finset.card_eq_zero.2 ?_⟩
      rw [hlost]
      exact Finset.filter_eq_empty_iff.2 fun i _ => h i
    have number : Multiset.card c.events =
        (Finset.univ.filter fun i => Tiny (r i) ∧ (Ne0 (a i) ∨ Ne0 (b i))).card := by
      rw [hc, hlost]
      simp [_event, counted]
    refine ⟨by rw [hc], none, number,
      fun h i ht => ⟨fun x => nolost h i ⟨ht, Or.inl x⟩, fun x => nolost h i ⟨ht, Or.inr x⟩⟩,
      fun facts h i fa fb fr => ?_⟩
    have F := facts i fa fb fr
    dsimp only
    by_cases z : (a i).val = 0 ∧ (b i).val = 0
    · have r0 : (r i).val = 0 := by rw [F.zero_left z.1, z.2, abs_zero]
      have x0 : Real.sqrt ((a i).val ^ 2 + (b i).val ^ 2) = 0 := by rw [z.1, z.2]; simp
      exact ⟨Or.inl ⟨r0, z.1, z.2⟩, Or.inl x0, by rw [r0, x0]; simp⟩
    have ne : Ne0 (a i) ∨ Ne0 (b i) := by
      rcases not_and_or.1 z with k | k
      · exact Or.inl fun q => k q.2
      · exact Or.inr fun q => k q.2
    have big : tiny ≤ |(r i).val| := by
      by_contra small
      exact nolost h i ⟨⟨fr, not_le.1 small⟩, ne⟩
    have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ Real.sqrt ((a i).val ^ 2 + (b i).val ^ 2) := by
      by_contra s
      exact absurd (F.below (not_le.1 s)) (not_lt.2 big)
    have err := F.normal normal
    refine ⟨Or.inr big, Or.inr ?_, err⟩
    have X0 := Real.sqrt_nonneg ((a i).val ^ 2 + (b i).val ^ 2)
    have tri := abs_sub_abs_le_abs_sub (r i).val (Real.sqrt ((a i).val ^ 2 + (b i).val ^ 2))
    rw [abs_of_nonneg X0] at tri
    have u8 : 8 * u < 1 := by have := u_le; norm_num at this ⊢; linarith
    by_contra k
    push Not at k
    have h1 := mul_le_mul_of_nonneg_left k (show 0 ≤ 8 * u by have := u_nonneg; linarith)
    have h2 := mul_lt_mul_of_pos_right u8 (half_pos tiny_pos)
    linarith

/-! ### `install`, `report` -/

/-- The function that `install` gives to NumPy for its reports, lines 287-288. That NumPy calls it for each report is a
specification (`Assumptions.md`, section 4). -/
def install.on_report (table : Events) (site : Site) (kind : String) : Events := _event table site ("numpy " ++ kind) 1

/-- Each report of NumPy raises the total. -/
theorem install.on_report_counts (table : Events) (site : Site) (kind : String) :
    table ≤ install.on_report table site kind ∧ install.on_report table site kind ≠ 0 :=
  ⟨(_event.contract _ _ _ _).1, fun h => one_ne_zero (_event_eq_zero.1 h).2⟩

/-- With 0 events NumPy has reported nothing. Specification (visible): NumPy calls the function of `install` for each
report, and what it counted stays in the table. `bad` is any event that NumPy reports, for example an overflow. -/
theorem install.on_report_none (table before : Events) (site : Site) (kind : String) (bad : Prop)
    (reports : bad → install.on_report before site kind ≤ table) (zero : table = 0) : ¬ bad := fun h => by
  have le := reports h
  rw [zero] at le
  exact (install.on_report_counts before site kind).2 (le_zero_iff.1 le)

/-- The record that `report` returns (line 309). -/
structure Report where
  events : ℕ
  places : Events
  results : ℕ
  sums : ℕ

open Classical in
/-- `report`, lines 302-309. `table` is `_EVENTS`, `results` and `sums` are `_COUNTS`. `threads` is
`threading.active_count()`, `isActive` is `active()`, `usage` and `live` are `_children_usage()` and
`_live_children()` now, the other two what `install` stored. Returns the record and the table after the call. -/
noncomputable irreducible_def report (site : Site) (table : Events) (results sums : ℕ) (threads : ℕ) (isActive : Prop)
    (usage usage_at_install : Fin 6 → ℝ) (live live_at_install : ℕ) : Report × Events :=
  let after :=
    if threads ≠ 1 ∨ ¬ isActive then                                             -- lines 304-305
      _event table site "another thread is alive, or the report is made in another process" 1
    else if usage ≠ usage_at_install ∨ live_at_install < live then               -- lines 306-307
      _event table site "a child process ran while the monitor was installed" 1
    else table
  (⟨Multiset.card after, after, results, sums⟩, after)

/-- What "0 events" says. `calls` are the tables of any watched calls since `install`: they went into the table and
nothing removes an entry. With 0 events none of them counted anything, so the conclusions "with no event" of each call
hold, whatever their number; this is the process that ran `install`, one thread is alive, the counters of ended
children are unchanged and not more children are alive. If a child that ended and was waited for would change the
counters (assumption of `_children_usage`), there was none. -/
theorem report.contract (site : Site) (table : Events) (results sums threads : ℕ) (isActive : Prop)
    (usage usage_at_install : Fin 6 → ℝ) (live live_at_install : ℕ) (calls : List Events) (inside : calls.sum ≤ table) :
    let out := report site table results sums threads isActive usage usage_at_install live live_at_install
    table ≤ out.2 ∧ Multiset.card out.2 ≤ Multiset.card table + 1 ∧
    out.1.events = Multiset.card out.2 ∧ out.1.places = out.2 ∧ out.1.results = results ∧ out.1.sums = sums ∧
    (out.1.events = 0 →
      table = 0 ∧ (∀ e ∈ calls, e = 0) ∧ threads = 1 ∧ isActive ∧ usage = usage_at_install ∧ live ≤ live_at_install ∧
      ∀ childEnded : Prop, (childEnded → usage ≠ usage_at_install) → ¬ childEnded) := by
  intro out
  have shape : table ≤ out.2 ∧ Multiset.card out.2 ≤ Multiset.card table + 1 ∧
      out.1 = ⟨Multiset.card out.2, out.2, results, sums⟩ ∧
      (out.2 = 0 → threads = 1 ∧ isActive ∧ usage = usage_at_install ∧ live ≤ live_at_install) := by
    have h : out = report site table results sums threads isActive usage usage_at_install live live_at_install := rfl
    rw [report_def] at h
    dsimp only at h
    have one : ∀ k, _event table site k 1 ≠ 0 := fun k e => one_ne_zero (_event_eq_zero.1 e).2
    split_ifs at h with h1 h2
    · rw [h]
      exact ⟨(_event.contract _ _ _ _).1, (_event.contract _ _ _ _).2.le, rfl, fun e => absurd e (one _)⟩
    · rw [h]
      exact ⟨(_event.contract _ _ _ _).1, (_event.contract _ _ _ _).2.le, rfl, fun e => absurd e (one _)⟩
    · rw [h]
      rw [not_or, not_not, not_not] at h1
      rw [not_or, not_not, not_lt] at h2
      exact ⟨le_rfl, Nat.le_succ _, rfl, fun _ => ⟨h1.1, h1.2, h2.1, h2.2⟩⟩
  obtain ⟨grows, atMost, record, conds⟩ := shape
  refine ⟨grows, atMost, by rw [record], by rw [record], by rw [record], by rw [record], fun h => ?_⟩
  rw [record] at h
  have zero : out.2 = 0 := Multiset.card_eq_zero.1 h
  have t0 : table = 0 := by
    rw [zero] at grows
    exact le_zero_iff.1 grows
  obtain ⟨c1, c2, c3, c4⟩ := conds zero
  refine ⟨t0, fun e he => ?_, c1, c2, c3, c4, fun _ changes ended => changes ended c3⟩
  have le : e ≤ table := (List.le_sum_of_mem he).trans inside
  rw [t0] at le
  exact le_zero_iff.1 le

/-- A report with 0 events exists. -/
example (site : Site) :
    (report site 0 0 0 1 True (fun _ => 0) (fun _ => 0) 0 0).1.events = 0 := by
  rw [report_def]
  simp

end arith.range_monitor_numpy

#print axioms RangeEvent.smallestNonzero_cases
#print axioms RangeEvent.sum_of_products_bound
#print axioms arith.range_monitor_numpy._event.contract
#print axioms arith.range_monitor_numpy._examine.contract
#print axioms arith.range_monitor_numpy.mul.contract
#print axioms arith.range_monitor_numpy.div.contract
#print axioms arith.range_monitor_numpy.gave_pow
#print axioms arith.range_monitor_numpy.install.on_report_none
#print axioms arith.range_monitor_numpy.power.contract
#print axioms arith.range_monitor_numpy.power.exists_result
#print axioms arith.range_monitor_numpy._in_place.contract
#print axioms arith.range_monitor_numpy._in_place.mul_eq
#print axioms arith.range_monitor_numpy._in_place.div_eq
#print axioms arith.range_monitor_numpy._in_place.power_mem
#print axioms arith.range_monitor_numpy.Operand.readsAs_real
#print axioms arith.range_monitor_numpy.Operand.readsAs_complex
#print axioms arith.range_monitor_numpy._in_place.fault
#print axioms arith.range_monitor_numpy._smallest_nonzero.contract
#print axioms arith.range_monitor_numpy._sum_of_products.contract
#print axioms arith.range_monitor_numpy._sum_of_products.no_event_of_ones
#print axioms arith.range_monitor_numpy.matmul.contract
#print axioms arith.range_monitor_numpy.matmul.exists_result
#print axioms arith.range_monitor_numpy.unseen.contract
#print axioms arith.range_monitor_numpy._Numpy.__getattr__.contract
#print axioms arith.range_monitor_numpy.HypotFacts.of_rounded
#print axioms arith.range_monitor_numpy.report.contract
