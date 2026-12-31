import Audit.weights.TailPointwiseBase

/-!
# Intervals for an expression tree on a small data set

`In M e l h`: the expression `e` is watched and finite and its value lies in `[l, h]`. Used by the two examples
`TailExamples.lean` and `TailExampleConstants.lean`.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd3a NSOrbit.Rnd5a Common
open scoped Classical

namespace weights.tail.tail_tests

open PW

namespace Ex

/-- The expression is watched, finite, and its value lies in `[l, h]`. -/
def In (M : ArithModel) (e : FE) (l h : ℝ) : Prop :=
  e.Kept M ∧ (e.ev M).IsFin ∧ l ≤ (e.ev M).val ∧ (e.ev M).val ≤ h

lemma of_round (M : ArithModel) {x l h : ℝ} (fl : IsFloat64 l) (fh : IsFloat64 h) (h1 : l ≤ x) (h2 : x ≤ h) :
    (roundRNVal M.rn M.rn_mem x).IsFin ∧ l ≤ (roundRNVal M.rn M.rn_mem x).val ∧
      (roundRNVal M.rn M.rn_mem x).val ≤ h := by
  have a := rn_monotone M h1
  have b := rn_monotone M h2
  rw [rn_of_unbounded M fl.1] at a
  rw [rn_of_unbounded M fh.1] at b
  have lo := (abs_le.1 fl.2).1
  have hi := (abs_le.1 fh.2).2
  have f : (roundRNVal M.rn M.rn_mem x).IsFin :=
    (roundRNVal_isFin_iff M).2 (abs_le.2 ⟨le_trans lo a, le_trans b hi⟩)
  rw [roundRNVal_val M f]
  exact ⟨f, a, b⟩

lemma big (x : ℝ) {r : Float64Val} (h : (2 : ℝ) ^ (-1000 : ℤ) ≤ r.val) : Monitor.small x r = false :=
  (Monitor.small_eq_false _ _).2 fun _ c =>
    absurd c (not_lt.2 (le_trans h (le_abs_self _)))

lemma zero_small {x : ℝ} {r : Float64Val} (h : x = 0) : Monitor.small x r = false :=
  (Monitor.small_eq_false _ _).2 fun _ _ => h

variable {M : ArithModel}

lemma leaf {x : Float64Val} {v : ℝ} (f : x.IsFin) (e : x.val = v) : In M (.f x) v v :=
  ⟨trivial, f, e.ge, e.le⟩

lemma add {a b : FE} {l1 h1 l2 h2 : ℝ} (ha : In M a l1 h1) (hb : In M b l2 h2) (l h : ℝ) (fl : IsFloat64 l)
    (fh : IsFloat64 h) (c1 : l ≤ l1 + l2) (c2 : h1 + h2 ≤ h) : In M (.add a b) l h := by
  have e : (FE.add a b).ev M = roundRNVal M.rn M.rn_mem ((a.ev M).val + (b.ev M).val) :=
    add_rn_finite M ha.2.1 hb.2.1
  have r := of_round M fl fh (x := (a.ev M).val + (b.ev M).val) (by linarith [ha.2.2.1, hb.2.2.1])
    (by linarith [ha.2.2.2, hb.2.2.2])
  rw [← e] at r
  exact ⟨⟨ha.1, hb.1⟩, r⟩

lemma sub {a b : FE} {l1 h1 l2 h2 : ℝ} (ha : In M a l1 h1) (hb : In M b l2 h2) (l h : ℝ) (fl : IsFloat64 l)
    (fh : IsFloat64 h) (c1 : l ≤ l1 - h2) (c2 : h1 - l2 ≤ h) : In M (.sub a b) l h := by
  have e : (FE.sub a b).ev M = roundRNVal M.rn M.rn_mem ((a.ev M).val - (b.ev M).val) :=
    sub_rn_finite M ha.2.1 hb.2.1
  have r := of_round M fl fh (x := (a.ev M).val - (b.ev M).val) (by linarith [ha.2.2.1, hb.2.2.2])
    (by linarith [ha.2.2.2, hb.2.2.1])
  rw [← e] at r
  exact ⟨⟨ha.1, hb.1⟩, r⟩

lemma mul {a b : FE} {l1 h1 l2 h2 : ℝ} (ha : In M a l1 h1) (hb : In M b l2 h2) (l h : ℝ) (fl : IsFloat64 l)
    (fh : IsFloat64 h) (n1 : 0 ≤ l1) (n2 : 0 ≤ l2) (c1 : l ≤ l1 * l2) (c2 : h1 * h2 ≤ h)
    (q : (2 : ℝ) ^ (-100 : ℤ) ≤ l ∨ h = 0) : In M (.mul a b) l h := by
  have x0 : 0 ≤ (a.ev M).val := le_trans n1 ha.2.2.1
  have y0 : 0 ≤ (b.ev M).val := le_trans n2 hb.2.2.1
  have lo : l ≤ (a.ev M).val * (b.ev M).val := le_trans c1 (mul_le_mul ha.2.2.1 hb.2.2.1 n2 x0)
  have hi : (a.ev M).val * (b.ev M).val ≤ h :=
    le_trans (mul_le_mul ha.2.2.2 hb.2.2.2 y0 (le_trans x0 ha.2.2.2)) c2
  have e : (FE.mul a b).ev M = roundRNVal M.rn M.rn_mem ((a.ev M).val * (b.ev M).val) :=
    mul_rn_finite M ha.2.1 hb.2.1
  have r := of_round M fl fh lo hi
  rw [← e] at r
  refine ⟨⟨ha.1, hb.1, ?_⟩, r⟩
  rcases q with q | q
  · exact big _ (le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1000 : ℤ) ≤ -100)) (le_trans q r.2.1))
  · exact zero_small (le_antisymm (q ▸ hi) (mul_nonneg x0 y0))

lemma div {a b : FE} {l1 h1 l2 h2 : ℝ} (ha : In M a l1 h1) (hb : In M b l2 h2) (l h : ℝ) (fl : IsFloat64 l)
    (fh : IsFloat64 h) (n1 : 0 ≤ l1) (n2 : 0 < l2) (c1 : l ≤ l1 / h2) (c2 : h1 / l2 ≤ h)
    (q : (2 : ℝ) ^ (-100 : ℤ) ≤ l ∨ h = 0) : In M (.div a b) l h := by
  have x0 : 0 ≤ (a.ev M).val := le_trans n1 ha.2.2.1
  have y0 : 0 < (b.ev M).val := lt_of_lt_of_le n2 hb.2.2.1
  have lo : l ≤ (a.ev M).val / (b.ev M).val := le_trans c1 (div_le_div₀ x0 ha.2.2.1 y0 hb.2.2.2)
  have hi : (a.ev M).val / (b.ev M).val ≤ h :=
    le_trans (div_le_div₀ (le_trans x0 ha.2.2.2) ha.2.2.2 n2 hb.2.2.1) c2
  have e : (FE.div a b).ev M = roundRNVal M.rn M.rn_mem ((a.ev M).val / (b.ev M).val) :=
    div_rn_finite M ha.2.1 hb.2.1 y0.ne'
  have r := of_round M fl fh lo hi
  rw [← e] at r
  refine ⟨⟨ha.1, hb.1, ?_⟩, r⟩
  rcases q with q | q
  · exact big _ (le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1000 : ℤ) ≤ -100)) (le_trans q r.2.1))
  · exact zero_small (le_antisymm (q ▸ hi) (div_nonneg x0 y0.le))

lemma abs {a : FE} {l h : ℝ} (ha : In M a l h) (n : 0 ≤ l) : In M (.abs a) l h := by
  have v : ((FE.abs a).ev M).val = (a.ev M).val := by
    change (a.ev M).abs.val = _
    rw [val_abs, abs_of_nonneg (le_trans n ha.2.2.1)]
  refine ⟨ha.1, ?_, v ▸ ha.2.2.1, v ▸ ha.2.2.2⟩
  change (a.ev M).abs.IsFin
  exact isFin_abs_iff.2 ha.2.1

lemma min0 {a : FE} {l h : ℝ} (ha : In M a l h) (n : 0 ≤ l) : In M (.min0 a) 0 0 := by
  have m := minZero_fin ha.2.1
  have v : ((FE.min0 a).ev M).val = 0 := by
    change (minZero (a.ev M)).val = _
    rw [m.2, min_eq_right (le_trans n ha.2.2.1)]
  exact ⟨ha.1, m.1, v.ge, v.le⟩

/-! ### The numbers that are doubles -/

lemma f0 : IsFloat64 0 := isFloat64_zero
lemma f1 : IsFloat64 1 := isFloat64_one
lemma fz (e : ℤ) (h1 : -1074 ≤ e := by norm_num) (h2 : e ≤ 1023 := by norm_num) : IsFloat64 ((2 : ℝ) ^ e) :=
  isFloat64_zpow h1 h2
lemma fn (n : ℕ) (h : n ≤ 2 ^ 53 - 1 := by norm_num) : IsFloat64 (n : ℝ) := isFloat64_natCast h
lemma f2 : IsFloat64 2 := by simpa using fn 2
lemma f32 : IsFloat64 (3 / 2) := threehalf_float
lemma f94 : IsFloat64 (9 / 4) := by
  have h := isFloat64_dyadic (m := 9) (e := -2) (by norm_num) (by norm_num) (by norm_num)
  have e : ((9 : ℤ) : ℝ) * (2 : ℝ) ^ (-2 : ℤ) = 9 / 4 := by norm_num
  rwa [e] at h
lemma f12 : IsFloat64 (1 / 2) := half_float
lemma f14 : IsFloat64 (1 / 4) := by
  have e : (2 : ℝ) ^ (-2 : ℤ) = 1 / 4 := by norm_num
  exact e ▸ fz (-2)
lemma f4 : IsFloat64 4 := four_float

end Ex

end weights.tail.tail_tests
