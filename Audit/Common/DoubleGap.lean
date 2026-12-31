import Audit.Common.Float

/-!
# Two different doubles are apart

`DoubleGap.double_gap`: if `0 <= a < b` are doubles, then `b - a >= u b`.
-/

open NSOrbit NSOrbit.KitFloat

namespace DoubleGap

/-! ## Two different doubles are apart -/

private lemma normal_form (e0 : ℕ) : ∀ (m e : ℤ), |m| ≤ 2 ^ 53 - 1 → -1074 ≤ e → (e + 1074).toNat = e0 →
    ∃ m' e' : ℤ, |m'| ≤ 2 ^ 53 - 1 ∧ -1074 ≤ e' ∧ (2 ^ 52 ≤ |m'| ∨ e' = -1074) ∧
      (m : ℝ) * (2 : ℝ) ^ e = (m' : ℝ) * (2 : ℝ) ^ e' := by
  induction e0 with
  | zero =>
    intro m e hm he h
    exact ⟨m, e, hm, he, Or.inr (by omega), rfl⟩
  | succ n ih =>
    intro m e hm he h
    by_cases big : 2 ^ 52 ≤ |m|
    · exact ⟨m, e, hm, he, Or.inl big, rfl⟩
    have two : |2 * m| ≤ 2 ^ 53 - 1 := by
      rw [abs_mul, abs_of_pos (two_pos : (0 : ℤ) < 2)]
      omega
    obtain ⟨m', e', h1, h2, h3, h4⟩ := ih (2 * m) (e - 1) two (by omega) (by omega)
    refine ⟨m', e', h1, h2, h3, ?_⟩
    rw [← h4]
    have : (2 : ℝ) ^ e = 2 ^ (e - 1) * 2 := by
      conv_lhs => rw [show e = (e - 1) + 1 by ring]
      rw [zpow_add₀ two_ne_zero, zpow_one]
    rw [this]
    push_cast
    ring

/-- Two doubles `0 <= a < b` differ by at least `u b`. -/
theorem double_gap {a b : ℝ} (ha : IsFloat64Unbounded a) (hb : IsFloat64Unbounded b) (a0 : 0 ≤ a) (ab : a < b) :
    u * b ≤ b - a := by
  obtain ⟨ma, ea, hma, hea, ra⟩ := ha
  obtain ⟨mb0, eb0, hmb0, heb0, rb0⟩ := hb
  obtain ⟨mb, eb, hmb, heb, norm, rb1⟩ := normal_form _ mb0 eb0 hmb0 heb0 rfl
  have rb : b = (mb : ℝ) * (2 : ℝ) ^ eb := rb0.trans rb1
  have b0 : 0 < b := lt_of_le_of_lt a0 ab
  have pb : (0 : ℝ) < 2 ^ eb := zpow_pos two_pos _
  have mbpos : 0 < mb := by
    have : (0 : ℝ) < mb := by
      rw [rb] at b0
      exact pos_of_mul_pos_left b0 pb.le
    exact_mod_cast this
  have mb53 : mb ≤ 2 ^ 53 - 1 := le_trans (le_abs_self _) hmb
  have uval : u = 1 / 2 ^ 53 := by unfold u; norm_num
  have ub : u * b = (mb : ℝ) / 2 ^ 53 * 2 ^ eb := by
    rw [uval, rb]; ring
  have small : u * b ≤ 2 ^ eb := by
    rw [ub]
    have : (mb : ℝ) / 2 ^ 53 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have h : mb ≤ 2 ^ 53 := by omega
      exact_mod_cast h
    exact (mul_le_mul_of_nonneg_right this pb.le).trans (le_of_eq (one_mul _))
  rcases le_or_gt eb ea with h | h
  · -- `a` is a multiple of `2 ^ eb`
    obtain ⟨n, hn⟩ : ∃ n : ℕ, ea = eb + n := ⟨(ea - eb).toNat, by omega⟩
    have ea2 : a = ((ma * 2 ^ n : ℤ) : ℝ) * 2 ^ eb := by
      rw [ra, hn, zpow_add₀ two_ne_zero, zpow_natCast]
      push_cast
      ring
    have lt : ma * 2 ^ n < mb := by
      have : ((ma * 2 ^ n : ℤ) : ℝ) * 2 ^ eb < (mb : ℝ) * 2 ^ eb := by rw [← ea2, ← rb]; exact ab
      exact_mod_cast lt_of_mul_lt_mul_right this pb.le
    have one : (1 : ℝ) ≤ (mb : ℝ) - ((ma * 2 ^ n : ℤ) : ℝ) := by
      have : (1 : ℤ) ≤ mb - ma * 2 ^ n := by omega
      exact_mod_cast this
    have e : b - a = ((mb : ℝ) - ((ma * 2 ^ n : ℤ) : ℝ)) * 2 ^ eb := by
      rw [ea2, rb]; ring
    rw [e]
    exact small.trans (le_of_eq_of_le (one_mul _).symm (mul_le_mul_of_nonneg_right one pb.le))
  · have big : 2 ^ 52 ≤ mb := by
      rcases norm with h1 | h1
      · rwa [abs_of_pos mbpos] at h1
      · omega
    have half : (2 : ℝ) ^ ea ≤ 2 ^ eb / 2 := by
      have : (2 : ℝ) ^ ea ≤ 2 ^ (eb - 1) := zpow_le_zpow_right₀ one_le_two (by omega)
      refine this.trans (le_of_eq ?_)
      rw [zpow_sub_one₀ two_ne_zero]; ring
    have ma53 : (ma : ℝ) ≤ 2 ^ 53 - 1 := by
      have : ma ≤ 2 ^ 53 - 1 := le_trans (le_abs_self _) hma
      exact_mod_cast this
    have ale : a ≤ (2 ^ 53 - 1) * (2 ^ eb / 2) := by
      rw [ra]
      exact mul_le_mul ma53 half (zpow_pos two_pos _).le (by norm_num)
    rcases eq_or_lt_of_le big with h1 | h1
    · have m52 : (mb : ℝ) = 2 ^ 52 := by
        rw [← h1]; norm_num
      have e1 : u * b = 2 ^ eb / 2 := by
        rw [ub, m52]; ring
      have e2 : b = 2 ^ 52 * 2 ^ eb := by rw [rb, m52]
      have e3 : ((2 : ℝ) ^ 53 - 1) * (2 ^ eb / 2) = 2 ^ 52 * 2 ^ eb - 2 ^ eb / 2 := by ring
      linarith
    · have m52 : (2 : ℝ) ^ 52 + 1 ≤ (mb : ℝ) := by
        have : (2 : ℤ) ^ 52 + 1 ≤ mb := by omega
        exact_mod_cast this
      have e2 : (2 ^ 52 + 1) * 2 ^ eb ≤ b := by
        rw [rb]; exact mul_le_mul_of_nonneg_right m52 pb.le
      have e3 : ((2 : ℝ) ^ 53 - 1) * (2 ^ eb / 2) = (2 ^ 52 + 1) * 2 ^ eb - 3 / 2 * 2 ^ eb := by ring
      linarith

end DoubleGap

#print axioms DoubleGap.double_gap
