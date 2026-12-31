import Audit.holds.EnclosuresErrorsDefs

/-!
# `holds/enclosures.py`: small facts on rounded operations

Used by the other helper files of `HoldErrors`.
-/

open NSOrbit NSOrbit.KitFloat Common Assume

namespace holds.enclosures

/-! ## Small facts on rounded operations -/

namespace err

variable (M : ArithModel)

lemma rn_up {x A : ℝ} (h0 : 0 ≤ x) (h : x ≤ A) : M.rn x ≤ (1 + u) * A + etaMin / 2 := by
  refine (rn_le M h0).trans (add_le_add (mul_le_mul_of_nonneg_left h ?_) le_rfl)
  have := u_nonneg; linarith

/-- A rounded number that is not tiny comes from a number in the normal range. -/
lemma normal_of_big {x : ℝ} (h : (2 : ℝ) ^ (-1010 : ℤ) ≤ M.rn x) : (2 : ℝ) ^ (-1022 : ℤ) ≤ x := by
  refine le_of_not_gt fun hc => ?_
  have h1 : M.rn x ≤ (2 : ℝ) ^ (-1022 : ℤ) := by
    refine (rn_mono M hc.le).trans (le_of_eq ?_)
    exact rn_of_unbounded M (isFloat64Unbounded_zpow (by norm_num))
  have h2 : (2 : ℝ) ^ (-1022 : ℤ) < (2 : ℝ) ^ (-1010 : ℤ) := zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
  exact absurd (h.trans h1) (not_le.2 h2)

lemma tiny_le {x : ℝ} (h : 1 / 10 ^ 250 ≤ x) : (2 : ℝ) ^ (-1022 : ℤ) ≤ x := by
  refine le_trans ?_ h
  rw [zpow_neg, inv_eq_one_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  have : (10 : ℝ) ^ 250 ≤ 2 ^ 1022 := by
    have h1 : (10 : ℝ) ^ 250 ≤ (2 ^ 10) ^ 84 := by
      refine le_trans (show (10 : ℝ) ^ 250 ≤ (10 ^ 3) ^ 84 by
        rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)) ?_
      exact pow_le_pow_left₀ (by positivity) (by norm_num) _
    refine h1.trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  exact_mod_cast this

lemma half_le_pow (n : ℕ) (hn : (n : ℝ) ≤ 10 ^ 12) : (1 : ℝ) / 2 ≤ (1 - u) ^ n := by
  refine le_trans ?_ (bernoulli_one_sub_u n)
  have h1 := mul_le_mul_of_nonneg_right hn u_nonneg
  have h2 : (10 : ℝ) ^ 12 * u ≤ 1 / 2 := by unfold u; norm_num
  linarith

lemma big_lt_omega {x : ℝ} (h0 : 0 ≤ x) (h : x ≤ 10 ^ 200) : |x| ≤ omegaMax := by
  rw [abs_of_nonneg h0]
  refine h.trans (le_trans ?_ (two_zpow_le_omegaMax (e := 1020) (by norm_num)))
  have h1 : (10 : ℝ) ^ 200 ≤ (2 ^ 10) ^ 67 := by
    refine le_trans (show (10 : ℝ) ^ 200 ≤ (10 ^ 3) ^ 67 by
      rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)) ?_
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  refine h1.trans ?_
  rw [← pow_mul]
  exact_mod_cast pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (show 10 * 67 ≤ 1020 by norm_num)

lemma lit_spec {x : ℝ} (h0 : 0 ≤ x) (h : x ≤ 10 ^ 200) : (lit M x).IsFin ∧ (lit M x).val = M.rn x :=
  lit_val M (big_lt_omega h0 h)

/-- A rounded value of a number of moderate size is finite. -/
lemma fin_of_le {x : ℝ} (h0 : 0 ≤ x) (h : x ≤ 10 ^ 200) : |M.rn x| ≤ omegaMax :=
  abs_rn_le_omegaMax M (big_lt_omega h0 (h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))))

/-- The product of two numbers that are at least `A` and `B`. -/
lemma mul_ge {a b : Float64Val} (h : (M.mul_rn a b).IsFin) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : A ≤ a.val) (hb : B ≤ b.val) (hn : (2 : ℝ) ^ (-1022 : ℤ) ≤ A * B) :
    (1 - u) * (A * B) ≤ (M.mul_rn a b).val := by
  rw [mul_rn_val M h]
  exact (rn_ge_of_normal M hn).trans (rn_mono M (mul_le_mul ha hb hB (hA.trans ha)))

/-- `1 + x` for a small decimal `x`. -/
lemma onePlus_spec {x : ℝ} (h0 : 1 / 10 ^ 30 ≤ x) (h1 : x ≤ 1) :
    (onePlus M x).IsFin ∧ (1 - u) * (1 + (1 - u) * x) ≤ (onePlus M x).val ∧ (onePlus M x).val ≤ 2 := by
  have hx0 : 0 ≤ x := le_trans (by positivity) h0
  have hl := lit_spec M hx0 (h1.trans (one_le_pow₀ (by norm_num)))
  have hn : (2 : ℝ) ^ (-1022 : ℤ) ≤ x := tiny_le (le_trans (by
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))) h0)
  have lge : (1 - u) * x ≤ M.rn x := rn_ge_of_normal M hn
  have lle : M.rn x ≤ 1 := by rw [← rn_one M]; exact rn_mono M h1
  have l0 : 0 ≤ M.rn x := rn_nonneg M hx0
  have s2 : float64One.val + (lit M x).val = 1 + M.rn x := by rw [val_float64One, hl.2]
  have h2f : IsFloat64Unbounded 2 := by
    have := isFloat64Unbounded_zpow (e := 1) (by norm_num)
    simpa using this
  have sle : M.rn (1 + M.rn x) ≤ 2 := by
    rw [← rn_of_unbounded M h2f]
    exact rn_mono M (by linarith)
  have hf : (onePlus M x).IsFin := by
    refine (add_rn_isFin_iff M).2 ⟨isFin_float64One, hl.1, ?_⟩
    rw [s2, abs_of_nonneg (rn_nonneg M (by linarith))]
    exact sle.trans (le_trans (by norm_num) (two_zpow_le_omegaMax (e := 1) (by norm_num)))
  have hv : (onePlus M x).val = M.rn (1 + M.rn x) := by
    rw [onePlus, add_rn_val M hf, s2]
  refine ⟨hf, ?_, hv ▸ sle⟩
  rw [hv]
  have hu := one_sub_u_nonneg
  refine (mul_le_mul_of_nonneg_left (show 1 + (1 - u) * x ≤ 1 + M.rn x by linarith) hu).trans ?_
  exact rn_ge_of_normal M (tiny_le (le_trans (by norm_num) (le_add_of_nonneg_right l0)))

/-- A sum of zeros is zero, in any order. -/
lemma sum_zero {n : ℕ} {x : Fin n → Float64Val} {r : Float64Val} (h : r ∈ torch.sum M x)
    (hx : ∀ i, (x i).IsFin ∧ (x i).val = 0) : r.IsFin ∧ r.val = 0 := by
  rcases h with ⟨T, hp, rfl⟩ | ⟨rfl, rfl⟩
  swap
  · exact ⟨isFin_float64Zero, val_float64Zero⟩
  have hl : ∀ v ∈ T.leafVals, v.IsFin ∧ v.val = 0 := fun v hv => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (hp.mem_iff.1 hv); exact hx i
  clear hp
  induction T with
  | leaf v => exact hl v (by simp [OutsideFactsV2.SumTree.leafVals])
  | add t1 t2 ih1 ih2 =>
    have h1 := ih1 fun v hv => hl v (by simp [OutsideFactsV2.SumTree.leafVals, hv])
    have h2 := ih2 fun v hv => hl v (by simp [OutsideFactsV2.SumTree.leafVals, hv])
    have hf : (M.add_rn (t1.evalRN M) (t2.evalRN M)).IsFin :=
      (add_rn_isFin_iff M).2 ⟨h1.1, h2.1, by
        rw [h1.2, h2.2, add_zero, rn_zero, abs_zero]; exact omegaMax_nonneg⟩
    refine ⟨hf, ?_⟩
    rw [OutsideFactsV2.SumTree.evalRN, add_rn_val M hf, h1.2, h2.2, add_zero, rn_zero]

lemma mul_zero_spec {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) (h : a.val * b.val = 0) :
    (M.mul_rn a b).IsFin ∧ (M.mul_rn a b).val = 0 := by
  have hf : (M.mul_rn a b).IsFin :=
    (mul_rn_isFin_iff M).2 ⟨ha, hb, by rw [h, rn_zero, abs_zero]; exact omegaMax_nonneg⟩
  exact ⟨hf, by rw [mul_rn_val M hf, h, rn_zero]⟩

lemma eq_zero_of_val {x : Float64Val} (hf : x.IsFin) (h : x.val = 0) : x = float64Zero := by
  obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin hf
  have : v = 0 := h
  subst this
  rfl

lemma two_mul_unbounded {a : ℝ} (h : IsFloat64Unbounded a) : IsFloat64Unbounded (2 * a) := by
  obtain ⟨m, e, hm, he, rfl⟩ := h
  refine ⟨m, e + 1, hm, by omega, ?_⟩
  rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring

/-- A name for a large power. `linarith` multiplies out `x ^ 4500` in every equation that it sees, also one inside
a conjunction. It does not look into this structure. -/
structure Named (P x : ℝ) : Prop where
  eq : P = x

end err

end holds.enclosures
