import Audit.Common.Float
import NSOrbit.Statements.OutsideFactsV3

/-!
# Sums of 64-bit numbers in an unknown order

`IsSumTreeResult M x r`: `r` comes from the numbers `x i`, each used once, by rounded additions in some order
and with some brackets. A sum of numbers `≥ 0` then loses at most a factor `1 - u` for each addition.
Sums are never too small to be rounded well: a sum of two stored numbers below `2^-1021` is exact.
So a sum of numbers `≥ 0` with a result below `2^-1022` is exact (`sum_small`).
-/

open NSOrbit NSOrbit.KitFloat
open NSOrbit.OutsideFactsV2 (SumTree)
open NSOrbit.OutsideFactsV3 (IsSumTreeResult)

namespace Common

lemma one_sub_mul_le_add_rn (M : ArithModel) {a b : Float64Val} (h : (M.add_rn a b).IsFin)
    (h0 : 0 ≤ a.val + b.val) : (1 - u) * (a.val + b.val) ≤ (M.add_rn a b).val := by
  have hab := add_rn_isFin_args M h
  rw [add_rn_val M h]
  exact rn_add_ge M (isFloat64Unbounded_val hab.1) (isFloat64Unbounded_val hab.2) h0

private lemma tree_lower (M : ArithModel) (T : SumTree) (hl : ∀ v ∈ T.leafVals, NonNegOrInf v) :
    NonNegOrInf (T.evalRN M) ∧ 1 ≤ T.leafVals.length ∧ ((T.evalRN M).IsFin → (∀ v ∈ T.leafVals, v.IsFin) ∧
      0 ≤ (T.leafVals.map Float64Val.val).sum ∧
      (1 - u) ^ (T.leafVals.length - 1) * (T.leafVals.map Float64Val.val).sum ≤ (T.evalRN M).val) := by
  induction T with
  | leaf v =>
    have h := hl v (by simp [SumTree.leafVals])
    exact ⟨h, by simp [SumTree.leafVals],
      fun hf => by simpa [SumTree.leafVals, SumTree.evalRN] using ⟨hf, h.2 hf⟩⟩
  | add t1 t2 ih1 ih2 =>
    obtain ⟨a1, b1, c1⟩ := ih1 fun v hv => hl v (by simp [SumTree.leafVals, hv])
    obtain ⟨a2, b2, c2⟩ := ih2 fun v hv => hl v (by simp [SumTree.leafVals, hv])
    refine ⟨nonNegOrInf_add_rn M a1 a2, by simp [SumTree.leafVals]; omega, fun hf => ?_⟩
    have hab := add_rn_isFin_args M hf
    obtain ⟨d1, e1, f1⟩ := c1 hab.1
    obtain ⟨d2, e2, f2⟩ := c2 hab.2
    have hstep := one_sub_mul_le_add_rn M hf (add_nonneg (a1.2 hab.1) (a2.2 hab.2))
    simp only [SumTree.leafVals, List.mem_append, List.map_append, List.sum_append, List.length_append]
    refine ⟨fun v hv => hv.elim (d1 v) (d2 v), add_nonneg e1 e2, le_trans ?_ hstep⟩
    have hs : t1.leafVals.length + t2.leafVals.length - 1 = (t1.leafVals.length + t2.leafVals.length - 2) + 1 := by omega
    rw [hs, pow_succ']
    have g1 := le_trans (mul_le_mul_of_nonneg_right (one_sub_u_pow_anti (show t1.leafVals.length - 1 ≤
      t1.leafVals.length + t2.leafVals.length - 2 by omega)) e1) f1
    have g2 := le_trans (mul_le_mul_of_nonneg_right (one_sub_u_pow_anti (show t2.leafVals.length - 1 ≤
      t1.leafVals.length + t2.leafVals.length - 2 by omega)) e2) f2
    calc _ = (1 - u) * ((1 - u) ^ (t1.leafVals.length + t2.leafVals.length - 2) * (t1.leafVals.map Float64Val.val).sum
          + (1 - u) ^ (t1.leafVals.length + t2.leafVals.length - 2) * (t2.leafVals.map Float64Val.val).sum) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add g1 g2) one_sub_u_nonneg

/-- A sum of `n` terms that are never negative is never negative and never `-∞`. If it is finite, then so are
all terms, and it is at least `(1 - u) ^ (n - 1)` times the exact sum. -/
theorem sum_lower (M : ArithModel) {n : ℕ} {x : Fin n → Float64Val} {r : Float64Val}
    (h : IsSumTreeResult M x r) (hx : ∀ i, NonNegOrInf (x i)) :
    NonNegOrInf r ∧ (r.IsFin → (∀ i, (x i).IsFin) ∧ (1 - u) ^ (n - 1) * ∑ i, (x i).val ≤ r.val) := by
  obtain ⟨T, hp, rfl⟩ := h
  have ht := tree_lower M T fun v hv => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (hp.mem_iff.1 hv); exact hx i
  have hlen : T.leafVals.length = n := by rw [hp.length_eq, List.length_ofFn]
  have hsum : (T.leafVals.map Float64Val.val).sum = ∑ i, (x i).val := by
    rw [(hp.map _).sum_eq, List.map_ofFn, List.sum_ofFn]; rfl
  refine ⟨ht.1, fun hf => ⟨fun i => (ht.2.2 hf).1 _ (hp.mem_iff.2 (List.mem_ofFn.2 ⟨i, rfl⟩)), ?_⟩⟩
  have := (ht.2.2 hf).2.2
  rwa [hlen, hsum] at this

/-- A rounded sum of two numbers `≥ 0` whose result is below `2^-1022` is exact. -/
lemma add_rn_small (M : ArithModel) {a b : Float64Val} (h : (M.add_rn a b).IsFin) (ha : 0 ≤ a.val) (hb : 0 ≤ b.val)
    (small : (M.add_rn a b).val < 2 ^ (-1022 : ℤ)) : (M.add_rn a b).val = a.val + b.val := by
  have hab := add_rn_isFin_args M h
  rw [add_rn_val M h] at small ⊢
  have lt : a.val + b.val < 2 ^ (-1022 : ℤ) := by
    by_contra hge
    exact absurd small (not_lt.2 (le_rn_of_le M (isFloat64Unbounded_zpow (by norm_num)) (not_lt.1 hge)))
  exact rn_of_unbounded M (isFloat64Unbounded_add_of_small (isFloat64Unbounded_val hab.1) (isFloat64Unbounded_val hab.2)
    (by rwa [abs_of_nonneg (add_nonneg ha hb)]))

private lemma tree_small (M : ArithModel) (T : SumTree) (hl : ∀ v ∈ T.leafVals, NonNegOrInf v)
    (hf : (T.evalRN M).IsFin) (small : (T.evalRN M).val < 2 ^ (-1022 : ℤ)) :
    (T.leafVals.map Float64Val.val).sum = (T.evalRN M).val := by
  induction T with
  | leaf v => simp [SumTree.leafVals, SumTree.evalRN]
  | add t1 t2 ih1 ih2 =>
    have l1 : ∀ v ∈ t1.leafVals, NonNegOrInf v := fun v hv => hl v (by simp [SumTree.leafVals, hv])
    have l2 : ∀ v ∈ t2.leafVals, NonNegOrInf v := fun v hv => hl v (by simp [SumTree.leafVals, hv])
    have hab := add_rn_isFin_args M hf
    have h1 := (tree_lower M t1 l1).1.2 hab.1
    have h2 := (tree_lower M t2 l2).1.2 hab.2
    have e : (SumTree.evalRN M (t1.add t2)).val = (t1.evalRN M).val + (t2.evalRN M).val := add_rn_small M hf h1 h2 small
    rw [e] at small ⊢
    simp only [SumTree.leafVals, List.map_append, List.sum_append]
    rw [ih1 l1 hab.1 (by linarith), ih2 l2 hab.2 (by linarith)]

/-- A sum of terms `≥ 0` whose result is below `2^-1022` is exact. -/
theorem sum_small (M : ArithModel) {n : ℕ} {x : Fin n → Float64Val} {r : Float64Val} (h : IsSumTreeResult M x r)
    (hx : ∀ i, NonNegOrInf (x i)) (hf : r.IsFin) (small : r.val < 2 ^ (-1022 : ℤ)) : ∑ i, (x i).val = r.val := by
  obtain ⟨T, hp, rfl⟩ := h
  rw [← tree_small M T (fun v hv => by obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (hp.mem_iff.1 hv); exact hx i) hf small,
    (hp.map _).sum_eq, List.map_ofFn, List.sum_ofFn]
  rfl

/-- At least one term: there is a result, for example the sum from left to right. -/
theorem exists_sum (M : ArithModel) {n : ℕ} (hn : 0 < n) (x : Fin n → Float64Val) : ∃ r, IsSumTreeResult M x r :=
  ⟨_, OutsideFactsV3.leftSumTree hn x, by rw [OutsideFactsV3.leftSumTree_leafVals], rfl⟩

end Common
