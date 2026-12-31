import NSOrbit.Statements.ArithModel
import NSOrbit.Proofs.Rnd01Main

open NSOrbit

namespace NSOrbit

private lemma factor_two : ∀ (n : ℕ) (m : ℤ), m.natAbs = n → m ≠ 0 →
    ∃ (s : ℤ) (k : ℕ), Odd s ∧ |s| ≤ |m| ∧ m = s * (2 : ℤ) ^ k := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro m hna hm
    by_cases he : Even m
    · rcases he with ⟨t, rfl⟩
      have ht : t ≠ 0 := by omega
      have hlt : t.natAbs < n := by
        rw [← hna]
        have : (t + t).natAbs = 2 * t.natAbs := by
          rw [← two_mul, Int.natAbs_mul]
          norm_num
        omega
      obtain ⟨s, k, hsodd, hsle, hseq⟩ := ih t.natAbs hlt t rfl ht
      refine ⟨s, k + 1, hsodd, ?_, ?_⟩
      · have : |t| ≤ |t + t| := by
          rw [← two_mul, abs_mul]
          have := abs_nonneg t
          norm_num
          linarith
        linarith
      · rw [hseq]; ring
    · refine ⟨m, 0, Int.not_even_iff_odd.mp he, le_rfl, ?_⟩
      simp

theorem rnd_03 : RND_03 := by
  intro M h j hh h1
  have hfix := (rnd_01 M).1.2.2.1
  by_cases h0 : h = 0
  · subst h0
    simp only [zero_mul]
    have h0_mem : IsFloat64Unbounded 0 := ⟨0, 0, by norm_num, by norm_num, by norm_num⟩
    exact ⟨h0_mem, hfix 0 h0_mem⟩
  · rcases hh with ⟨m, e, hm, he, heq⟩
    have hm_ne : m ≠ 0 := by
      intro hm0
      apply h0
      rw [heq, hm0]
      simp
    obtain ⟨s, k, hsodd, hsle, hmeq⟩ := factor_two m.natAbs m rfl hm_ne
    have hs_bound : |s| ≤ (2 : ℤ) ^ 53 - 1 := le_trans hsle hm
    set E : ℤ := e + (k : ℤ) + j
    have hprod : h * (2 : ℝ) ^ j = (s : ℝ) * (2 : ℝ) ^ E := by
      rw [heq, hmeq]
      push_cast
      rw [mul_assoc, mul_assoc]
      congr 1
      have h2ne : (2 : ℝ) ≠ 0 := by norm_num
      rw [← zpow_natCast (2 : ℝ) k, ← zpow_add₀ h2ne, ← zpow_add₀ h2ne]
      congr 1
      omega
    have hE : (-1074 : ℤ) ≤ E := by
      rcases h1 with ⟨q, hq⟩ | hbig
      · by_contra hlt
        push Not at hlt
        have h2ne : (2 : ℝ) ≠ 0 := by norm_num
        set d : ℕ := (-1074 - E).toNat
        have hd_pos : 1 ≤ d := by omega
        have hd_eq : (-1074 : ℤ) - E = (d : ℤ) := by omega
        have hreal : (s : ℝ) = (q : ℝ) * (2 : ℝ) ^ d := by
          have hmul : (s : ℝ) * (2 : ℝ) ^ E * (2 : ℝ) ^ (-E) =
              (q : ℝ) * etaMin * (2 : ℝ) ^ (-E) := by
            rw [← hprod, hq]
          rw [mul_assoc, ← zpow_add₀ h2ne, add_neg_cancel, zpow_zero, mul_one] at hmul
          rw [hmul, etaMin, mul_assoc, ← zpow_add₀ h2ne, ← sub_eq_add_neg, hd_eq, zpow_natCast]
        have hint : s = q * (2 : ℤ) ^ d := by exact_mod_cast hreal
        have heven : Even s := by
          rcases Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0) with ⟨d', hd'⟩
          refine ⟨q * (2 : ℤ) ^ d', ?_⟩
          rw [hint, hd', pow_succ]
          ring
        exact (Int.not_even_iff_odd.mpr hsodd) heven
      · rw [hprod] at hbig
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ E := by positivity
        have h2ne : (2 : ℝ) ≠ 0 := by norm_num
        have habs : |(s : ℝ) * (2 : ℝ) ^ E| = |(s : ℝ)| * (2 : ℝ) ^ E := by
          rw [abs_mul, abs_of_pos h2pos]
        rw [habs] at hbig
        have hs_real_lt : |(s : ℝ)| < (2 : ℝ) ^ (53 : ℤ) := by
          have : |s| < (2 : ℤ) ^ 53 := by omega
          exact_mod_cast this
        have hlt_pow : (2 : ℝ) ^ (-1022 : ℤ) < (2 : ℝ) ^ ((53 : ℤ) + E) := by
          calc (2 : ℝ) ^ (-1022 : ℤ) ≤ |(s : ℝ)| * (2 : ℝ) ^ E := hbig
            _ < (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ E := by nlinarith
            _ = (2 : ℝ) ^ ((53 : ℤ) + E) := by rw [← zpow_add₀ h2ne]
        have hexp : (-1022 : ℤ) < (53 : ℤ) + E :=
          (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlt_pow
        omega
    have hmem : IsFloat64Unbounded (h * (2 : ℝ) ^ j) :=
      ⟨s, E, hs_bound, hE, hprod⟩
    exact ⟨hmem, hfix _ hmem⟩

end NSOrbit
