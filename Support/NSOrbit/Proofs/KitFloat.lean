import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic
import NSOrbit.Statements.ArithModel
import NSOrbit.Statements.RoundingBalls

open scoped BigOperators Classical

namespace NSOrbit.KitFloat.Facts

private lemma two_pos : (0 : ℝ) < 2 := by norm_num
private lemma two_ne_zero : (2 : ℝ) ≠ 0 := by norm_num
private lemma one_le_two : (1 : ℝ) ≤ 2 := by norm_num

private lemma zpow_two_pos (e : ℤ) : (0 : ℝ) < (2 : ℝ) ^ e :=
  zpow_pos two_pos e

private lemma zpow_two_ne_zero (e : ℤ) : (2 : ℝ) ^ e ≠ 0 :=
  ne_of_gt (zpow_two_pos e)

private lemma zpow_two_add (a b : ℤ) :
    (2 : ℝ) ^ (a + b) = (2 : ℝ) ^ a * (2 : ℝ) ^ b :=
  zpow_add₀ two_ne_zero a b

private lemma isFloat64Unbounded_zero : IsFloat64Unbounded 0 :=
  ⟨0, -1074, by norm_num, le_rfl, by norm_num⟩

private lemma isFloat64Unbounded_neg {x : ℝ} (hx : IsFloat64Unbounded x) :
    IsFloat64Unbounded (-x) := by
  rcases hx with ⟨M, e, hM, he, rfl⟩
  refine ⟨-M, e, ?_, he, ?_⟩
  · simpa [abs_neg] using hM
  · push_cast; ring

private lemma isEvenFloat64Unbounded_neg {x : ℝ} (hx : IsEvenFloat64Unbounded x) :
    IsEvenFloat64Unbounded (-x) := by
  rcases hx with rfl | ⟨M, e, hev, hM, he, hnorm, rfl⟩
  · left; simp
  · right
    refine ⟨-M, e, hev.neg, ?_, he, ?_, ?_⟩
    · simpa [abs_neg] using hM
    · simpa [abs_neg] using hnorm
    · push_cast; ring

private lemma isFloat64Unbounded_of_mul_zpow (k m : ℤ) (hk : (-1074 : ℤ) ≤ k)
    (hb : |(m : ℝ) * (2 : ℝ) ^ k| ≤ (2 : ℝ) ^ (k + 53)) :
    IsFloat64Unbounded ((m : ℝ) * (2 : ℝ) ^ k) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_two_pos k
  have hmr : |(m : ℝ)| ≤ ((2 : ℤ) ^ 53 : ℝ) := by
    rw [abs_mul, abs_of_pos hpos, zpow_two_add] at hb
    have h1 : (2 : ℝ) ^ (53 : ℤ) = ((2 : ℤ) ^ 53 : ℝ) := by norm_num
    rw [h1] at hb
    nlinarith
  have hm : |m| ≤ (2 : ℤ) ^ 53 := by
    exact_mod_cast hmr
  by_cases hlt : |m| ≤ (2 : ℤ) ^ 53 - 1
  · exact ⟨m, k, hlt, hk, rfl⟩
  · have heq : |m| = (2 : ℤ) ^ 53 := by omega
    rcases abs_eq (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ 53) |>.mp heq with rfl | rfl
    · refine ⟨(2 : ℤ) ^ 52, k + 1, by norm_num, by omega, ?_⟩
      rw [zpow_two_add]
      norm_num
      ring
    · refine ⟨-(2 : ℤ) ^ 52, k + 1, by norm_num, by omega, ?_⟩
      rw [zpow_two_add]
      norm_num
      ring

private lemma isFloat64Unbounded_zpow (k : ℤ) (hk : (-1074 : ℤ) ≤ k) :
    IsFloat64Unbounded ((2 : ℝ) ^ k) := by
  refine ⟨1, k, by norm_num, hk, ?_⟩
  simp

private lemma isFloat64Unbounded_etaMin : IsFloat64Unbounded etaMin := by
  unfold etaMin
  exact isFloat64Unbounded_zpow (-1074) le_rfl

private def IsCanon (M e : ℤ) : Prop :=
  M ≠ 0 ∧ |M| ≤ (2 : ℤ) ^ 53 - 1 ∧ (-1074 : ℤ) ≤ e ∧ ((2 : ℤ) ^ 52 ≤ |M| ∨ e = -1074)

private lemma exists_canon_aux :
    ∀ (n : ℕ) (M e : ℤ),
      M ≠ 0 → |M| ≤ (2 : ℤ) ^ 53 - 1 → (-1074 : ℤ) ≤ e → (e + 1074).toNat = n →
      ∃ M' e' : ℤ, IsCanon M' e' ∧ (M : ℝ) * (2 : ℝ) ^ e = (M' : ℝ) * (2 : ℝ) ^ e' := by
  intro n
  induction n with
  | zero =>
    intro M e hM0 hM he hn
    have heq : e = -1074 := by omega
    exact ⟨M, e, ⟨hM0, hM, he, Or.inr heq⟩, rfl⟩
  | succ n ih =>
    intro M e hM0 hM he hn
    by_cases hnorm : (2 : ℤ) ^ 52 ≤ |M|
    · exact ⟨M, e, ⟨hM0, hM, he, Or.inl hnorm⟩, rfl⟩
    · have hM2 : |2 * M| ≤ (2 : ℤ) ^ 53 - 1 := by
        have : |M| < (2 : ℤ) ^ 52 := lt_of_not_ge hnorm
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]
        omega
      have he2 : (-1074 : ℤ) ≤ e - 1 := by omega
      have hn2 : (e - 1 + 1074).toNat = n := by omega
      rcases ih (2 * M) (e - 1) (by omega) hM2 he2 hn2 with ⟨M', e', hc, heq⟩
      refine ⟨M', e', hc, ?_⟩
      rw [← heq]
      have hpow : (2 : ℝ) ^ e = 2 * (2 : ℝ) ^ (e - 1) := by
        calc (2 : ℝ) ^ e = (2 : ℝ) ^ ((1 : ℤ) + (e - 1)) := by ring_nf
          _ = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (e - 1) := zpow_two_add 1 (e - 1)
          _ = 2 * (2 : ℝ) ^ (e - 1) := by rw [zpow_one]
      rw [hpow]
      push_cast
      ring

private lemma exists_canon {x : ℝ} (hx : IsFloat64Unbounded x) (hx0 : x ≠ 0) :
    ∃ M e : ℤ, IsCanon M e ∧ x = (M : ℝ) * (2 : ℝ) ^ e := by
  rcases hx with ⟨M, e, hM, he, rfl⟩
  have hM0 : M ≠ 0 := by
    intro h0; apply hx0; simp [h0]
  exact exists_canon_aux (e + 1074).toNat M e hM0 hM he rfl

private lemma canon_abs_lt {M e : ℤ} (hc : IsCanon M e) :
    |(M : ℝ) * (2 : ℝ) ^ e| < (2 : ℝ) ^ (e + 53) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ e := zpow_two_pos e
  rw [abs_mul, abs_of_pos hpos, zpow_two_add]
  have hM : |(M : ℝ)| < (2 : ℝ) ^ (53 : ℤ) := by
    have : |M| < (2 : ℤ) ^ 53 := by have := hc.2.1; omega
    have h1 : (|(M : ℝ)|) < ((2 : ℤ) ^ 53 : ℝ) := by exact_mod_cast this
    simpa [show ((2 : ℤ) ^ 53 : ℝ) = (2 : ℝ) ^ (53 : ℤ) by norm_num] using h1
  nlinarith

private lemma canon_exp_le {M₁ e₁ M₂ e₂ : ℤ} (hc₁ : IsCanon M₁ e₁) (hc₂ : IsCanon M₂ e₂)
    (hle : |(M₁ : ℝ) * (2 : ℝ) ^ e₁| ≤ |(M₂ : ℝ) * (2 : ℝ) ^ e₂|) :
    e₁ ≤ e₂ := by
  by_contra hgt
  push Not at hgt
  have hnorm₁ : (2 : ℤ) ^ 52 ≤ |M₁| := by
    rcases hc₁.2.2.2 with h | h
    · exact h
    · have := hc₂.2.2.1; omega
  have hlow : (2 : ℝ) ^ (e₁ + 52) ≤ |(M₁ : ℝ) * (2 : ℝ) ^ e₁| := by
    rw [abs_mul, abs_of_pos (zpow_two_pos e₁), zpow_two_add]
    have h1 : ((2 : ℤ) ^ 52 : ℝ) ≤ |(M₁ : ℝ)| := by exact_mod_cast hnorm₁
    have h2 : (2 : ℝ) ^ (52 : ℤ) = ((2 : ℤ) ^ 52 : ℝ) := by norm_num
    rw [h2]
    nlinarith [zpow_two_pos e₁]
  have hhigh : |(M₂ : ℝ) * (2 : ℝ) ^ e₂| < (2 : ℝ) ^ (e₂ + 53) := canon_abs_lt hc₂
  have hpow : (2 : ℝ) ^ (e₂ + 53) ≤ (2 : ℝ) ^ (e₁ + 52) :=
    zpow_le_zpow_right₀ one_le_two (by omega)
  linarith

private lemma canon_unique {M₁ e₁ M₂ e₂ : ℤ} (hc₁ : IsCanon M₁ e₁) (hc₂ : IsCanon M₂ e₂)
    (heq : (M₁ : ℝ) * (2 : ℝ) ^ e₁ = (M₂ : ℝ) * (2 : ℝ) ^ e₂) :
    M₁ = M₂ ∧ e₁ = e₂ := by
  have he12 : e₁ ≤ e₂ := canon_exp_le hc₁ hc₂ (by rw [heq])
  have he21 : e₂ ≤ e₁ := canon_exp_le hc₂ hc₁ (by rw [heq])
  have he : e₁ = e₂ := le_antisymm he12 he21
  subst he
  refine ⟨?_, rfl⟩
  have hMr : (M₁ : ℝ) = (M₂ : ℝ) := mul_right_cancel₀ (zpow_two_ne_zero e₁) heq
  exact_mod_cast hMr

private lemma not_even_of_canon_odd {M e : ℤ} (hc : IsCanon M e) (hodd : ¬Even M) :
    ¬IsEvenFloat64Unbounded ((M : ℝ) * (2 : ℝ) ^ e) := by
  intro hev
  rcases hev with h0 | ⟨M', e', hM'ev, hM', he', hnorm', heq⟩
  · have : (M : ℝ) = 0 := by
      exact (mul_eq_zero.mp h0).resolve_right (zpow_two_ne_zero e)
    exact hc.1 (by exact_mod_cast this)
  · have hM'0 : M' ≠ 0 := by
      intro h0
      apply hc.1
      rw [h0] at heq
      simp at heq
      exact_mod_cast (heq.resolve_right (zpow_two_ne_zero e))
    have hc' : IsCanon M' e' := ⟨hM'0, hM', he', hnorm'⟩
    have ⟨hMeq, _⟩ := canon_unique hc hc' heq
    rw [hMeq] at hodd
    exact hodd hM'ev

private lemma not_both_even_adj_pos {f₁ f₂ : ℝ}
    (hf₁ : IsFloat64Unbounded f₁) (hf₂ : IsFloat64Unbounded f₂)
    (hpos : 0 < f₁) (hlt : f₁ < f₂)
    (hno : ∀ g : ℝ, IsFloat64Unbounded g → ¬(f₁ < g ∧ g < f₂)) :
    ¬(IsEvenFloat64Unbounded f₁ ∧ IsEvenFloat64Unbounded f₂) := by
  rintro ⟨hev₁, hev₂⟩
  rcases exists_canon hf₁ (ne_of_gt hpos) with ⟨M₁, e₁, hc₁, rfl⟩
  rcases exists_canon hf₂ (ne_of_gt (lt_trans hpos hlt)) with ⟨M₂, e₂, hc₂, rfl⟩
  have hM₁pos : 0 < M₁ := by
    have : (0 : ℝ) < (M₁ : ℝ) := pos_of_mul_pos_left hpos (le_of_lt (zpow_two_pos e₁))
    exact_mod_cast this
  have hM₂pos : 0 < M₂ := by
    have : (0 : ℝ) < (M₂ : ℝ) :=
      pos_of_mul_pos_left (lt_trans hpos hlt) (le_of_lt (zpow_two_pos e₂))
    exact_mod_cast this
  have he12 : e₁ ≤ e₂ :=
    canon_exp_le hc₁ hc₂ (by rw [abs_of_pos hpos, abs_of_pos (lt_trans hpos hlt)]; exact le_of_lt hlt)
  by_cases heq : e₁ = e₂
  · subst heq
    have hMlt : M₁ < M₂ := by
      have : (M₁ : ℝ) < (M₂ : ℝ) := lt_of_mul_lt_mul_right hlt (le_of_lt (zpow_two_pos e₁))
      exact_mod_cast this
    by_cases hgap : M₁ + 1 < M₂
    · have hmem : IsFloat64Unbounded (((M₁ + 1 : ℤ) : ℝ) * (2 : ℝ) ^ e₁) :=
        ⟨M₁ + 1, e₁, by have := hc₂.2.1; rw [abs_of_pos (by omega : 0 < M₁ + 1)]; rw [abs_of_pos hM₂pos] at this; omega, hc₁.2.2.1, rfl⟩
      apply hno _ hmem
      constructor
      · exact mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : M₁ < M₁ + 1)) (zpow_two_pos e₁)
      · exact mul_lt_mul_of_pos_right (by exact_mod_cast hgap) (zpow_two_pos e₁)
    · have hsucc : M₂ = M₁ + 1 := by omega
      have hodd : ¬Even M₁ ∨ ¬Even M₂ := by
        by_contra h
        push Not at h
        rcases h.1 with ⟨a, ha⟩
        rcases h.2 with ⟨b, hb⟩
        omega
      rcases hodd with ho₁ | ho₂
      · exact not_even_of_canon_odd hc₁ ho₁ hev₁
      · exact not_even_of_canon_odd hc₂ ho₂ hev₂
  · have hlt_e : e₁ < e₂ := lt_of_le_of_ne he12 heq
    have hnorm₂ : (2 : ℤ) ^ 52 ≤ M₂ := by
      have h1 := hc₂.2.2.2
      have h2 := hc₁.2.2.1
      rw [abs_of_pos hM₂pos] at h1
      rcases h1 with h | h
      · exact h
      · omega
    by_cases hmax : M₁ < (2 : ℤ) ^ 53 - 1
    · have hmem : IsFloat64Unbounded (((M₁ + 1 : ℤ) : ℝ) * (2 : ℝ) ^ e₁) :=
        ⟨M₁ + 1, e₁, by rw [abs_of_pos (by omega : 0 < M₁ + 1)]; omega, hc₁.2.2.1, rfl⟩
      apply hno _ hmem
      constructor
      · exact mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : M₁ < M₁ + 1)) (zpow_two_pos e₁)
      · calc (((M₁ + 1 : ℤ) : ℝ) * (2 : ℝ) ^ e₁)
            < ((2 : ℝ) ^ (53 : ℤ)) * (2 : ℝ) ^ e₁ := by
              apply mul_lt_mul_of_pos_right _ (zpow_two_pos e₁)
              have : M₁ + 1 < (2 : ℤ) ^ 53 := by omega
              have h1 : ((M₁ + 1 : ℤ) : ℝ) < ((2 : ℤ) ^ 53 : ℝ) := by exact_mod_cast this
              simpa [show ((2 : ℤ) ^ 53 : ℝ) = (2 : ℝ) ^ (53 : ℤ) by norm_num] using h1
          _ = (2 : ℝ) ^ (e₁ + 53) := by rw [← zpow_two_add]; ring_nf
          _ ≤ (2 : ℝ) ^ (e₂ + 52) := zpow_le_zpow_right₀ one_le_two (by omega)
          _ = ((2 : ℝ) ^ (52 : ℤ)) * (2 : ℝ) ^ e₂ := by rw [← zpow_two_add]; ring_nf
          _ ≤ (M₂ : ℝ) * (2 : ℝ) ^ e₂ := by
              apply mul_le_mul_of_nonneg_right _ (le_of_lt (zpow_two_pos e₂))
              have h1 : ((2 : ℤ) ^ 52 : ℝ) ≤ (M₂ : ℝ) := by exact_mod_cast hnorm₂
              simpa [show ((2 : ℤ) ^ 52 : ℝ) = (2 : ℝ) ^ (52 : ℤ) by norm_num] using h1
    · have hM₁eq : M₁ = (2 : ℤ) ^ 53 - 1 := by
        have := hc₁.2.1; rw [abs_of_pos hM₁pos] at this; omega
      have hodd : ¬Even M₁ := by
        intro ⟨k, hk⟩
        omega
      exact not_even_of_canon_odd hc₁ hodd hev₁

private lemma not_both_even_adj {f₁ f₂ : ℝ}
    (hf₁ : IsFloat64Unbounded f₁) (hf₂ : IsFloat64Unbounded f₂)
    (hlt : f₁ < f₂)
    (hno : ∀ g : ℝ, IsFloat64Unbounded g → ¬(f₁ < g ∧ g < f₂)) :
    ¬(IsEvenFloat64Unbounded f₁ ∧ IsEvenFloat64Unbounded f₂) := by
  by_cases h1pos : 0 < f₁
  · exact not_both_even_adj_pos hf₁ hf₂ h1pos hlt hno
  · by_cases h1eq : f₁ = 0
    · subst h1eq
      intro ⟨_, hev₂⟩
      rcases exists_canon hf₂ (ne_of_gt hlt) with ⟨M₂, e₂, hc₂, rfl⟩
      have hM₂pos : 0 < M₂ := by
        have : (0 : ℝ) < (M₂ : ℝ) := pos_of_mul_pos_left hlt (le_of_lt (zpow_two_pos e₂))
        exact_mod_cast this
      by_cases hgt : etaMin < (M₂ : ℝ) * (2 : ℝ) ^ e₂
      · exact hno etaMin isFloat64Unbounded_etaMin ⟨zpow_two_pos (-1074), hgt⟩
      · have hle : (M₂ : ℝ) * (2 : ℝ) ^ e₂ ≤ etaMin := le_of_not_gt hgt
        have hce : IsCanon 1 (-1074) := ⟨by norm_num, by norm_num, le_rfl, Or.inr rfl⟩
        have heta_eq : etaMin = ((1 : ℤ) : ℝ) * (2 : ℝ) ^ (-1074 : ℤ) := by
          unfold etaMin; simp
        have heq_f : (M₂ : ℝ) * (2 : ℝ) ^ e₂ = etaMin := by
          apply le_antisymm hle
          rw [heta_eq]
          have he2 : e₂ = -1074 := by
            have := canon_exp_le hc₂ hce (by
              rw [abs_of_pos hlt, Int.cast_one, one_mul, abs_of_pos (zpow_two_pos (-1074))]
              exact hle)
            have := hc₂.2.2.1; omega
          rw [he2]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 1 ≤ M₂))
            (le_of_lt (zpow_two_pos (-1074)))
        rw [heq_f, heta_eq] at hev₂
        exact not_even_of_canon_odd hce (by decide) hev₂
    · have h1neg : f₁ < 0 := lt_of_le_of_ne (le_of_not_gt h1pos) h1eq
      by_cases h2pos : 0 < f₂
      · exact False.elim (hno 0 isFloat64Unbounded_zero ⟨h1neg, h2pos⟩)
      · by_cases h2eq : f₂ = 0
        · subst h2eq
          intro ⟨hev₁, _⟩
          have hno' : ∀ g : ℝ, IsFloat64Unbounded g → ¬(0 < g ∧ g < -f₁) := by
            intro g hg ⟨hg1, hg2⟩
            exact hno (-g) (isFloat64Unbounded_neg hg) ⟨by linarith, by linarith⟩

          rcases exists_canon (isFloat64Unbounded_neg hf₁) (by linarith) with ⟨M₁, e₁, hc₁, hfeq⟩
          have hM₁pos : 0 < M₁ := by
            have : (0 : ℝ) < (M₁ : ℝ) :=
              pos_of_mul_pos_left (by rw [← hfeq]; linarith) (le_of_lt (zpow_two_pos e₁))
            exact_mod_cast this
          have hgt_neg : -f₁ = (M₁ : ℝ) * (2 : ℝ) ^ e₁ := hfeq
          by_cases hgt : etaMin < -f₁
          · exact hno' etaMin isFloat64Unbounded_etaMin ⟨zpow_two_pos (-1074), hgt⟩
          · have hle : (M₁ : ℝ) * (2 : ℝ) ^ e₁ ≤ etaMin := by linarith
            have hce : IsCanon 1 (-1074) := ⟨by norm_num, by norm_num, le_rfl, Or.inr rfl⟩
            have heta_eq : etaMin = ((1 : ℤ) : ℝ) * (2 : ℝ) ^ (-1074 : ℤ) := by
              unfold etaMin; simp
            have heq_f : -f₁ = etaMin := by
              rw [hgt_neg]
              apply le_antisymm hle
              rw [heta_eq]
              have he1 : e₁ = -1074 := by
                have := canon_exp_le hc₁ hce (by
                  rw [← hgt_neg, abs_of_pos (by linarith : 0 < -f₁), Int.cast_one, one_mul,
                    abs_of_pos (zpow_two_pos (-1074))]
                  unfold etaMin at hle
                  linarith)
                have := hc₁.2.2.1; omega
              rw [he1]
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 1 ≤ M₁))
                (le_of_lt (zpow_two_pos (-1074)))
            have hev_neg : IsEvenFloat64Unbounded (-f₁) := isEvenFloat64Unbounded_neg hev₁
            rw [heq_f, heta_eq] at hev_neg
            exact not_even_of_canon_odd hce (by decide) hev_neg
        · have h2neg : f₂ < 0 := lt_of_le_of_ne (le_of_not_gt h2pos) h2eq
          intro ⟨hev₁, hev₂⟩
          have hno' : ∀ g : ℝ, IsFloat64Unbounded g → ¬(-f₂ < g ∧ g < -f₁) := by
            intro g hg ⟨hg1, hg2⟩
            exact hno (-g) (isFloat64Unbounded_neg hg) ⟨by linarith, by linarith⟩
          exact not_both_even_adj_pos (isFloat64Unbounded_neg hf₂) (isFloat64Unbounded_neg hf₁)
            (by linarith) (by linarith) hno'
            ⟨isEvenFloat64Unbounded_neg hev₂, isEvenFloat64Unbounded_neg hev₁⟩

private lemma rn_id (M : ArithModel) {f : ℝ} (hf : IsFloat64Unbounded f) : M.rn f = f := by
  have h := M.rn_nearest f f hf
  rw [sub_self, abs_zero] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

private lemma rn_mono (M : ArithModel) : Monotone M.rn := by
  intro x y hxy
  by_contra hgt
  push Not at hgt
  have hne : x ≠ y := by
    intro h; subst h; exact lt_irrefl _ hgt
  have hlt : x < y := lt_of_le_of_ne hxy hne
  have hx : |M.rn x - x| ≤ |M.rn y - x| := M.rn_nearest x (M.rn y) (M.rn_mem y)
  have hy : |M.rn y - y| ≤ |M.rn x - y| := M.rn_nearest y (M.rn x) (M.rn_mem x)
  have hxs : (M.rn x - x) ^ 2 ≤ (M.rn y - x) ^ 2 := by
    have := sq_le_sq.mpr hx
    simpa [sq_abs] using this
  have hys : (M.rn y - y) ^ 2 ≤ (M.rn x - y) ^ 2 := by
    have := sq_le_sq.mpr hy
    simpa [sq_abs] using this
  have h1 : (M.rn x - M.rn y) * (M.rn x + M.rn y - 2 * x) ≤ 0 := by linarith
  have h2 : (M.rn x - M.rn y) * (2 * y - (M.rn x + M.rn y)) ≤ 0 := by linarith
  have hpos : 0 < M.rn x - M.rn y := sub_pos.mpr hgt
  have hx_ge : M.rn x + M.rn y ≤ 2 * x := by nlinarith
  have hy_le : 2 * y ≤ M.rn x + M.rn y := by nlinarith
  linarith

private lemma rn_neg (M : ArithModel) (x : ℝ) : M.rn (-x) = -M.rn x := by
  let a := M.rn (-x)
  let b := -M.rn x
  have ha : IsFloat64Unbounded a := M.rn_mem (-x)
  have hb : IsFloat64Unbounded b := isFloat64Unbounded_neg (M.rn_mem x)
  have hle1 : |a - (-x)| ≤ |b - (-x)| := M.rn_nearest (-x) b hb
  have hle2 : |M.rn x - x| ≤ |(-a) - x| := M.rn_nearest x (-a) (isFloat64Unbounded_neg ha)
  have heq_ab : |b - (-x)| = |M.rn x - x| := by
    change |-M.rn x - (-x)| = |M.rn x - x|
    rw [show -M.rn x - (-x) = -(M.rn x - x) by ring, abs_neg]
  have heq_ba : |(-a) - x| = |a - (-x)| := by
    rw [show -a - x = -(a - (-x)) by ring, abs_neg]
  have heq : |b - (-x)| = |a - (-x)| := by linarith
  by_contra hne
  have hev_a : IsEvenFloat64Unbounded a :=
    M.rn_tie_even (-x) b hb heq (Ne.symm hne)
  have hev_mb : IsEvenFloat64Unbounded (M.rn x) := by
    apply M.rn_tie_even x (-a) (isFloat64Unbounded_neg ha)
    · rw [heq_ba, ← heq, heq_ab]
    · intro h; apply hne; change a = -M.rn x; linarith
  have hev_b : IsEvenFloat64Unbounded b := isEvenFloat64Unbounded_neg hev_mb
  have hmid : a + b = 2 * (-x) := by
    have hsq : (b - (-x)) ^ 2 = (a - (-x)) ^ 2 := by
      have := congrArg (· ^ 2) heq
      simpa [sq_abs] using this
    have hfac : (b - a) * (a + b - 2 * (-x)) = 0 := by linarith
    have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    linarith [(mul_eq_zero.mp hfac).resolve_left hba]
  have hno_between : ∀ u v : ℝ, u < v → u + v = 2 * (-x) → |u - (-x)| = |a - (-x)| →
      ∀ g : ℝ, IsFloat64Unbounded g → ¬(u < g ∧ g < v) := by
    intro u v huv hsum hu g hg ⟨hg1, hg2⟩
    have hdist : |g - (-x)| < |u - (-x)| := by
      rw [abs_lt]
      have hux : -x - u = (v - u) / 2 := by linarith
      have hvx : v - (-x) = (v - u) / 2 := by linarith
      have hpos : 0 < v - u := sub_pos.mpr huv
      rw [show u - (-x) = -(v - u) / 2 by linarith, abs_of_neg (by linarith)]
      constructor <;> linarith
    have hnr : |a - (-x)| ≤ |g - (-x)| := M.rn_nearest (-x) g hg
    linarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact not_both_even_adj ha hb hlt (hno_between a b hlt hmid (by rfl)) ⟨hev_a, hev_b⟩
  · exact not_both_even_adj hb ha hgt (hno_between b a hgt (by linarith) heq) ⟨hev_b, hev_a⟩

private lemma grid_approx (k : ℤ) (x : ℝ) (hk : (-1074 : ℤ) ≤ k) (hx : |x| ≤ (2 : ℝ) ^ (k + 53)) :
    ∃ f : ℝ, IsFloat64Unbounded f ∧ |f - x| ≤ (2 : ℝ) ^ (k - 1) := by
  let s : ℝ := (2 : ℝ) ^ k
  have hs : 0 < s := zpow_two_pos k
  let m : ℤ := ⌊x / s + 1 / 2⌋
  have hm_le : (m : ℝ) ≤ x / s + 1 / 2 := Int.floor_le _
  have hm_gt : x / s + 1 / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one _
  have hdiff : |(m : ℝ) - x / s| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hq : |x / s| ≤ ((2 : ℤ) ^ 53 : ℝ) := by
    rw [abs_div, abs_of_pos hs]
    rw [div_le_iff₀ hs]
    have h1 : (2 : ℝ) ^ (k + 53) = ((2 : ℤ) ^ 53 : ℝ) * s := by
      rw [zpow_two_add]; norm_num; ring
    linarith
  have hm_abs : |m| ≤ (2 : ℤ) ^ 53 := by
    have hq_r : |x / s| ≤ (2 : ℝ) ^ 53 := by
      simpa using hq
    rcases abs_le.mp hq_r with ⟨hq1, hq2⟩
    have hup : (m : ℝ) ≤ (2 : ℝ) ^ 53 + 1 / 2 := by linarith
    have hlo : -((2 : ℝ) ^ 53) < (m : ℝ) + 1 := by linarith
    have hup_int : m ≤ (2 : ℤ) ^ 53 := by
      have : m < (2 : ℤ) ^ 53 + 1 := by
        have : (m : ℝ) < (((2 : ℤ) ^ 53 + 1 : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      omega
    have hlo_int : -((2 : ℤ) ^ 53) ≤ m := by
      have : -((2 : ℤ) ^ 53) - 1 < m := by
        have : (((-((2 : ℤ) ^ 53) - 1 : ℤ) : ℝ) < (m : ℝ)) := by push_cast; linarith
        exact_mod_cast this
      omega
    exact abs_le.mpr ⟨hlo_int, hup_int⟩
  refine ⟨(m : ℝ) * s, isFloat64Unbounded_of_mul_zpow k m hk ?_, ?_⟩
  · rw [abs_mul, abs_of_pos hs, zpow_two_add]
    have h1 : |(m : ℝ)| ≤ ((2 : ℤ) ^ 53 : ℝ) := by exact_mod_cast hm_abs
    have h2 : (2 : ℝ) ^ (53 : ℤ) = ((2 : ℤ) ^ 53 : ℝ) := by norm_num
    rw [h2]
    nlinarith
  · calc |(m : ℝ) * s - x|
        = |(m : ℝ) - x / s| * s := by
          rw [show (m : ℝ) * s - x = ((m : ℝ) - x / s) * s by field_simp, abs_mul, abs_of_pos hs]
      _ ≤ (1 / 2) * s := mul_le_mul_of_nonneg_right hdiff (le_of_lt hs)
      _ = (2 : ℝ) ^ (k - 1) := by
          calc (1 / 2 : ℝ) * (2 : ℝ) ^ k
              = (2 : ℝ) ^ (-1 : ℤ) * (2 : ℝ) ^ k := by norm_num
            _ = (2 : ℝ) ^ ((-1 : ℤ) + k) := (zpow_two_add (-1) k).symm
            _ = (2 : ℝ) ^ (k - 1) := by ring_nf

private lemma exists_zpow_bracket {x : ℝ} (hx : 0 < x) :
    ∃ j : ℤ, (2 : ℝ) ^ j ≤ x ∧ x < (2 : ℝ) ^ (j + 1) := by
  let j : ℤ := ⌊Real.log x / Real.log 2⌋
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlo : (j : ℝ) ≤ Real.log x / Real.log 2 := Int.floor_le _
  have hhi : Real.log x / Real.log 2 < (j : ℝ) + 1 := Int.lt_floor_add_one _
  refine ⟨j, ?_, ?_⟩
  · have h1 : (j : ℝ) * Real.log 2 ≤ Real.log x := (le_div_iff₀ hlog2).mp hlo
    have h2 := Real.exp_le_exp.mpr h1
    rw [Real.exp_log hx] at h2
    calc (2 : ℝ) ^ j = (2 : ℝ) ^ (j : ℝ) := (Real.rpow_intCast 2 j).symm
      _ = Real.exp ((j : ℝ) * Real.log 2) := by rw [Real.rpow_def_of_pos two_pos]; ring_nf
      _ ≤ x := h2
  · have h1 : Real.log x < ((j : ℝ) + 1) * Real.log 2 := (div_lt_iff₀ hlog2).mp hhi
    have h2 := Real.exp_lt_exp.mpr h1
    rw [Real.exp_log hx] at h2
    calc x < Real.exp (((j : ℝ) + 1) * Real.log 2) := h2
      _ = (2 : ℝ) ^ ((j + 1 : ℤ) : ℝ) := by
          rw [Real.rpow_def_of_pos two_pos]; push_cast; ring_nf
      _ = (2 : ℝ) ^ (j + 1) := Real.rpow_intCast 2 (j + 1)

private lemma isMultiple_of_le {x : ℝ} {k e : ℤ} (hke : k ≤ e)
    (hx : ∃ m : ℤ, x = (m : ℝ) * (2 : ℝ) ^ e) :
    ∃ m : ℤ, x = (m : ℝ) * (2 : ℝ) ^ k := by
  rcases hx with ⟨m, rfl⟩
  refine ⟨m * (2 : ℤ) ^ (e - k).toNat, ?_⟩
  have hnonneg : (0 : ℤ) ≤ e - k := by omega
  have hpow : (2 : ℝ) ^ (e - k) * (2 : ℝ) ^ k = (2 : ℝ) ^ e := by
    rw [← zpow_two_add]; ring_nf
  have hcast : (((2 : ℤ) ^ (e - k).toNat : ℤ) : ℝ) = (2 : ℝ) ^ (e - k) := by
    push_cast
    rw [← zpow_natCast, Int.toNat_of_nonneg hnonneg]
  push_cast
  rw [← zpow_natCast, Int.toNat_of_nonneg hnonneg, mul_assoc, hpow]

private lemma rn_part_c (M : ArithModel) (j : ℤ) (x : ℝ) (hj : (-1022 : ℤ) ≤ j)
    (hx : |x| ≤ (2 : ℝ) ^ (j + 1)) :
    |M.rn x - x| ≤ u * (2 : ℝ) ^ j := by
  have hbound : |x| ≤ (2 : ℝ) ^ ((j - 52) + 53) := by
    simpa [show (j - 52) + 53 = j + 1 by omega] using hx
  rcases grid_approx (j - 52) x (by omega) hbound with ⟨f, hf, hdist⟩
  calc |M.rn x - x| ≤ |f - x| := M.rn_nearest x f hf
    _ ≤ (2 : ℝ) ^ (j - 52 - 1) := hdist
    _ = u * (2 : ℝ) ^ j := by
        unfold u
        rw [← zpow_two_add]
        ring_nf

private lemma rn_part_d (M : ArithModel) (x : ℝ) :
    (((2 : ℝ) ^ (-1022 : ℤ) ≤ |x| ∨ x = 0) → |M.rn x - x| ≤ u * |x|) ∧
    |M.rn x - x| ≤ max (u * |x|) (etaMin / 2) := by
  have hrel : (2 : ℝ) ^ (-1022 : ℤ) ≤ |x| → |M.rn x - x| ≤ u * |x| := by
    intro hx
    have hpos : 0 < |x| := lt_of_lt_of_le (zpow_two_pos (-1022)) hx
    rcases exists_zpow_bracket hpos with ⟨j, hlo, hhi⟩
    have hj : (-1022 : ℤ) ≤ j := by
      have hpow : (2 : ℝ) ^ (-1022 : ℤ) < (2 : ℝ) ^ (j + 1) := lt_of_le_of_lt hx hhi
      have : (-1022 : ℤ) < j + 1 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hpow
      omega
    calc |M.rn x - x| ≤ u * (2 : ℝ) ^ j := rn_part_c M j x hj (le_of_lt hhi)
      _ ≤ u * |x| := mul_le_mul_of_nonneg_left hlo (by unfold u; exact le_of_lt (zpow_two_pos (-53)))
  constructor
  · intro h
    rcases h with hx | rfl
    · exact hrel hx
    · rw [rn_id M isFloat64Unbounded_zero]; simp
  · by_cases hx : (2 : ℝ) ^ (-1022 : ℤ) ≤ |x|
    · exact le_trans (hrel hx) (le_max_left _ _)
    · have hlt : |x| < (2 : ℝ) ^ (-1022 : ℤ) := lt_of_not_ge hx
      have hbound : |x| ≤ (2 : ℝ) ^ ((-1074 : ℤ) + 53) := by
        exact le_trans (le_of_lt hlt)
          (zpow_le_zpow_right₀ one_le_two (by omega : (-1022 : ℤ) ≤ -1074 + 53))
      rcases grid_approx (-1074) x le_rfl hbound with ⟨f, hf, hdist⟩
      have heta : (2 : ℝ) ^ ((-1074 : ℤ) - 1) = etaMin / 2 := by
        unfold etaMin
        calc (2 : ℝ) ^ ((-1074 : ℤ) - 1)
            = (2 : ℝ) ^ ((-1074 : ℤ) + (-1 : ℤ)) := by ring_nf
          _ = (2 : ℝ) ^ (-1074 : ℤ) * (2 : ℝ) ^ (-1 : ℤ) := zpow_two_add (-1074) (-1)
          _ = (2 : ℝ) ^ (-1074 : ℤ) / 2 := by rw [zpow_neg_one]; ring
      exact le_trans (M.rn_nearest x f hf) (by rw [← heta]; exact le_trans hdist (le_max_right _ _))

private lemma sup26_fact4 (M : ArithModel) {x : ℝ} {k t : ℤ}
    (hk : (-1074 : ℤ) ≤ k)
    (hmult : ∃ m : ℤ, x = (m : ℝ) * (2 : ℝ) ^ k)
    (hnot : ¬IsFloat64Unbounded x)
    (hlo : (2 : ℝ) ^ (t + 52) ≤ |x|)
    (hhi : |x| < (2 : ℝ) ^ (t + 53)) :
    k + 1 ≤ t ∧
    (∃ m : ℤ, M.rn x = (m : ℝ) * (2 : ℝ) ^ t) ∧
    |M.rn x - x| ≤ (2 : ℝ) ^ (t - 1) := by
  have hkt : k + 1 ≤ t := by
    by_contra h
    push Not at h
    rcases hmult with ⟨m, rfl⟩
    apply hnot
    exact isFloat64Unbounded_of_mul_zpow k m hk
      (le_trans (le_of_lt hhi) (zpow_le_zpow_right₀ one_le_two (by omega)))
  have ht : (-1074 : ℤ) ≤ t := by omega
  have hmult_rn_pos : ∀ {y : ℝ}, (2 : ℝ) ^ (t + 52) ≤ y → y < (2 : ℝ) ^ (t + 53) →
      ∃ m : ℤ, M.rn y = (m : ℝ) * (2 : ℝ) ^ t := by
    intro y hy1 hy2
    have hlow_mem : IsFloat64Unbounded ((2 : ℝ) ^ (t + 52)) :=
      isFloat64Unbounded_zpow (t + 52) (by omega)
    have hhigh_mem : IsFloat64Unbounded ((2 : ℝ) ^ (t + 53)) :=
      isFloat64Unbounded_zpow (t + 53) (by omega)
    have hrn_lo : (2 : ℝ) ^ (t + 52) ≤ M.rn y := by
      have := rn_mono M hy1
      rwa [rn_id M hlow_mem] at this
    have hrn_hi : M.rn y ≤ (2 : ℝ) ^ (t + 53) := by
      have := rn_mono M (le_of_lt hy2)
      rwa [rn_id M hhigh_mem] at this
    have hrn_pos : 0 < M.rn y := lt_of_lt_of_le (zpow_two_pos (t + 52)) hrn_lo
    by_cases heq : M.rn y = (2 : ℝ) ^ (t + 53)
    · refine ⟨(2 : ℤ) ^ 53, ?_⟩
      rw [heq, zpow_two_add]; norm_num; ring
    · have hrn_lt : M.rn y < (2 : ℝ) ^ (t + 53) := lt_of_le_of_ne hrn_hi heq
      rcases exists_canon (M.rn_mem y) (ne_of_gt hrn_pos) with ⟨Mr, er, hcr, hr_eq⟩
      have hlo_c : IsCanon ((2 : ℤ) ^ 52) t := ⟨by norm_num, by norm_num, ht, Or.inl le_rfl⟩
      have hlo_val : (((2 : ℤ) ^ 52 : ℤ) : ℝ) * (2 : ℝ) ^ t = (2 : ℝ) ^ (t + 52) := by
        rw [zpow_two_add]; norm_num; ring
      have he_ge : t ≤ er :=
        canon_exp_le hlo_c hcr (by
          rw [hlo_val, ← hr_eq, abs_of_pos (zpow_two_pos (t + 52)), abs_of_pos hrn_pos]
          exact hrn_lo)
      exact isMultiple_of_le he_ge ⟨Mr, hr_eq⟩
  have hmult_rn : ∃ m : ℤ, M.rn x = (m : ℝ) * (2 : ℝ) ^ t := by
    by_cases hxpos : 0 ≤ x
    · rw [abs_of_nonneg hxpos] at hlo hhi
      exact hmult_rn_pos hlo hhi
    · have hxneg : x < 0 := lt_of_not_ge hxpos
      rw [abs_of_neg hxneg] at hlo hhi
      rcases hmult_rn_pos hlo hhi with ⟨m, hm⟩
      refine ⟨-m, ?_⟩
      have hneg : M.rn (-x) = -M.rn x := rn_neg M x
      rw [hm] at hneg
      push_cast; linarith
  have hdist : |M.rn x - x| ≤ (2 : ℝ) ^ (t - 1) := by
    rcases grid_approx t x ht (le_of_lt hhi) with ⟨f, hf, hd⟩
    exact le_trans (M.rn_nearest x f hf) hd
  exact ⟨hkt, hmult_rn, hdist⟩

private lemma rn_part_e (M : ArithModel) (a b : ℝ)
    (ha : IsFloat64Unbounded a) (hb : IsFloat64Unbounded b) :
    let d := a + b - M.rn (a + b)
    IsFloat64Unbounded d ∧
    |d| ≤ min |a| |b| ∧
    |d| ≤ u * |a + b| ∧
    |d| ≤ u * |M.rn (a + b)| ∧
    (|a + b| ≤ (2 : ℝ) ^ (-1021 : ℤ) → d = 0) := by
  intro d
  have hd_min : |d| ≤ min |a| |b| := by
    refine le_min ?_ ?_
    · have h := M.rn_nearest (a + b) b hb
      simpa [d, abs_sub_comm] using h
    · have h := M.rn_nearest (a + b) a ha
      simpa [d, abs_sub_comm] using h
  have hd_small : |a + b| ≤ (2 : ℝ) ^ (-1021 : ℤ) → d = 0 := by
    intro hle
    rcases ha with ⟨Ma, ea, _, hea, rfl⟩
    rcases hb with ⟨Mb, eb, _, heb, rfl⟩
    have hma := isMultiple_of_le hea ⟨Ma, rfl⟩
    have hmb := isMultiple_of_le heb ⟨Mb, rfl⟩
    rcases hma with ⟨ma, hma⟩
    rcases hmb with ⟨mb, hmb⟩
    have hsum : (Ma : ℝ) * (2 : ℝ) ^ ea + (Mb : ℝ) * (2 : ℝ) ^ eb =
        ((ma + mb : ℤ) : ℝ) * (2 : ℝ) ^ (-1074 : ℤ) := by
      rw [hma, hmb]; push_cast; ring
    have hmem : IsFloat64Unbounded ((Ma : ℝ) * (2 : ℝ) ^ ea + (Mb : ℝ) * (2 : ℝ) ^ eb) := by
      rw [hsum]
      exact isFloat64Unbounded_of_mul_zpow (-1074) (ma + mb) le_rfl (by
        rw [← hsum]
        simpa [show (-1074 : ℤ) + 53 = -1021 by norm_num] using hle)
    simp [d, rn_id M hmem]
  by_cases hsum_mem : IsFloat64Unbounded (a + b)
  · have hd0 : d = 0 := by simp [d, rn_id M hsum_mem]
    refine ⟨by rw [hd0]; exact isFloat64Unbounded_zero, hd_min, ?_, ?_, hd_small⟩
    · rw [hd0, abs_zero]
      exact mul_nonneg (by unfold u; exact le_of_lt (zpow_two_pos (-53))) (abs_nonneg _)
    · rw [hd0, abs_zero]
      exact mul_nonneg (by unfold u; exact le_of_lt (zpow_two_pos (-53))) (abs_nonneg _)
  · have ha0 : a ≠ 0 := by
      intro h; apply hsum_mem; simpa [h] using hb
    have hb0 : b ≠ 0 := by
      intro h; apply hsum_mem; simpa [h] using ha
    have hab0 : a + b ≠ 0 := by
      intro h; apply hsum_mem; rw [h]; exact isFloat64Unbounded_zero
    rcases exists_canon ha ha0 with ⟨Ma, ea, hca, ha_eq⟩
    rcases exists_canon hb hb0 with ⟨Mb, eb, hcb, hb_eq⟩
    let k : ℤ := min ea eb
    have hk : (-1074 : ℤ) ≤ k := le_min hca.2.2.1 hcb.2.2.1
    have hmult_ab : ∃ m : ℤ, a + b = (m : ℝ) * (2 : ℝ) ^ k := by
      rcases isMultiple_of_le (min_le_left ea eb) ⟨Ma, ha_eq⟩ with ⟨ma, hma⟩
      rcases isMultiple_of_le (min_le_right ea eb) ⟨Mb, hb_eq⟩ with ⟨mb, hmb⟩
      exact ⟨ma + mb, by rw [hma, hmb]; push_cast; ring⟩
    rcases exists_zpow_bracket (abs_pos.mpr hab0) with ⟨s, hs_lo, hs_hi⟩
    let t : ℤ := s - 52
    have ht_lo : (2 : ℝ) ^ (t + 52) ≤ |a + b| := by
      simpa [t] using hs_lo
    have ht_hi : |a + b| < (2 : ℝ) ^ (t + 53) := by
      simpa [t, show s - 52 + 53 = s + 1 by omega] using hs_hi
    rcases sup26_fact4 M hk hmult_ab hsum_mem ht_lo ht_hi with ⟨hkt, hmult_rn, hd_bound⟩
    have hd_mem : IsFloat64Unbounded d := by
      rcases hmult_ab with ⟨mab, hmab⟩
      rcases isMultiple_of_le (by omega : k ≤ t) hmult_rn with ⟨mrn, hmrn⟩
      have hd_eq : d = ((mab - mrn : ℤ) : ℝ) * (2 : ℝ) ^ k := by
        simp only [d]; rw [hmrn, hmab]; push_cast; ring
      have hd_lt : |d| < (2 : ℝ) ^ (k + 53) := by
        by_cases he : ea ≤ eb
        · have hk_eq : k = ea := min_eq_left he
          rw [hk_eq]
          calc |d| ≤ |a| := le_trans hd_min (min_le_left _ _)
            _ < (2 : ℝ) ^ (ea + 53) := by rw [ha_eq]; exact canon_abs_lt hca
        · have hk_eq : k = eb := min_eq_right (le_of_not_ge he)
          rw [hk_eq]
          calc |d| ≤ |b| := le_trans hd_min (min_le_right _ _)
            _ < (2 : ℝ) ^ (eb + 53) := by rw [hb_eq]; exact canon_abs_lt hcb
      rw [hd_eq]
      exact isFloat64Unbounded_of_mul_zpow k (mab - mrn) hk (by rw [← hd_eq]; exact le_of_lt hd_lt)
    have hpow_eq : (2 : ℝ) ^ (t - 1) = u * (2 : ℝ) ^ (t + 52) := by
      unfold u
      rw [← zpow_two_add]
      ring_nf
    have hd_u_ab : |d| ≤ u * |a + b| := by
      calc |d| ≤ (2 : ℝ) ^ (t - 1) := by simpa [d, abs_sub_comm] using hd_bound
        _ = u * (2 : ℝ) ^ (t + 52) := hpow_eq
        _ ≤ u * |a + b| := mul_le_mul_of_nonneg_left ht_lo (by unfold u; exact le_of_lt (zpow_two_pos (-53)))
    have hrn_ge : (2 : ℝ) ^ (t + 52) ≤ |M.rn (a + b)| := by
      have hmem_t : IsFloat64Unbounded ((2 : ℝ) ^ (t + 52)) :=
        isFloat64Unbounded_zpow (t + 52) (by omega)
      by_cases hpos : 0 ≤ a + b
      · rw [abs_of_nonneg hpos] at ht_lo
        have hrn_lo : (2 : ℝ) ^ (t + 52) ≤ M.rn (a + b) := by
          have := rn_mono M ht_lo
          rwa [rn_id M hmem_t] at this
        rw [abs_of_nonneg (le_trans (le_of_lt (zpow_two_pos (t + 52))) hrn_lo)]
        exact hrn_lo
      · have hneg : a + b < 0 := lt_of_not_ge hpos
        rw [abs_of_neg hneg] at ht_lo
        have hrn_lo : (2 : ℝ) ^ (t + 52) ≤ -M.rn (a + b) := by
          have := rn_mono M ht_lo
          rw [rn_id M hmem_t, rn_neg M (a + b)] at this
          exact this
        calc (2 : ℝ) ^ (t + 52) ≤ -M.rn (a + b) := hrn_lo
          _ ≤ |M.rn (a + b)| := neg_le_abs _
    have hd_u_rn : |d| ≤ u * |M.rn (a + b)| := by
      calc |d| ≤ (2 : ℝ) ^ (t - 1) := by simpa [d, abs_sub_comm] using hd_bound
        _ = u * (2 : ℝ) ^ (t + 52) := hpow_eq
        _ ≤ u * |M.rn (a + b)| := mul_le_mul_of_nonneg_left hrn_ge (by unfold u; exact le_of_lt (zpow_two_pos (-53)))
    exact ⟨hd_mem, hd_min, hd_u_ab, hd_u_rn, hd_small⟩

theorem facts : RND_01 := by
  intro M
  exact ⟨⟨rn_mono M, rn_neg M, fun f hf => rn_id M hf, M.rn_nearest⟩,
    fun k m hk hb => isFloat64Unbounded_of_mul_zpow k m hk hb,
    fun j x hj hx => rn_part_c M j x hj hx,
    fun x => rn_part_d M x,
    fun a b ha hb => rn_part_e M a b ha hb⟩

end NSOrbit.KitFloat.Facts

namespace NSOrbit.KitFloat

lemma u_eq : u = (2 : ℝ) ^ (-53 : ℤ) := rfl
lemma u_pos : 0 < u := by unfold u; positivity
lemma u_nonneg : 0 ≤ u := u_pos.le
lemma u_lt_one : u < 1 := by unfold u; norm_num
lemma u_le : u ≤ 1 / 10 ^ 15 := by unfold u; norm_num
lemma u_lt : u < 1 / 10 ^ 15 := by unfold u; norm_num
lemma u_lt_two : u < 2 / 10 ^ 16 := by unfold u; norm_num
lemma one_sub_u_pos : 0 < 1 - u := by linarith [u_lt_one]
lemma one_sub_u_nonneg : 0 ≤ 1 - u := one_sub_u_pos.le
lemma one_sub_u_le_one : 1 - u ≤ 1 := by linarith [u_pos]
lemma one_add_u_pos : 0 < 1 + u := by linarith [u_pos]
lemma one_le_one_add_u : 1 ≤ 1 + u := by linarith [u_pos]

lemma etaMin_eq : etaMin = (2 : ℝ) ^ (-1074 : ℤ) := rfl
lemma etaMin_pos : 0 < etaMin := by unfold etaMin; positivity
lemma etaMin_nonneg : 0 ≤ etaMin := etaMin_pos.le
lemma etaMin_half_eq : etaMin / 2 = (2 : ℝ) ^ (-1075 : ℤ) := by
  rw [etaMin_eq, show (-1075 : ℤ) = -1074 - 1 by norm_num,
    zpow_sub_one₀ (by norm_num : (2 : ℝ) ≠ 0), div_eq_mul_inv]
lemma etaMin_half_eq_u_mul : etaMin / 2 = u * (2 : ℝ) ^ (-1022 : ℤ) := by
  rw [etaMin_half_eq, u_eq, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num

lemma omegaMax_pos : 0 < omegaMax :=
  sub_pos.mpr (zpow_lt_zpow_right₀ (by norm_num) (by norm_num))
lemma omegaMax_nonneg : 0 ≤ omegaMax := omegaMax_pos.le
lemma omegaMax_lt_two_zpow : omegaMax < (2 : ℝ) ^ (1024 : ℤ) := by
  unfold omegaMax
  exact sub_lt_self _ (by positivity)
lemma two_zpow_le_omegaMax {e : ℤ} (he : e ≤ 1023) : (2 : ℝ) ^ e ≤ omegaMax := by
  have h := (RoundingBallsAux.isFloat64_zpow 1023 (by norm_num) (by norm_num)).2
  rw [abs_of_nonneg (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) 1023)] at h
  exact le_trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he) h
lemma le_omegaMax_of_le_two_zpow {x : ℝ} (hx : x ≤ (2 : ℝ) ^ (1023 : ℤ)) : x ≤ omegaMax :=
  le_trans hx (two_zpow_le_omegaMax le_rfl)
lemma one_le_omegaMax : 1 ≤ omegaMax := by
  simpa using two_zpow_le_omegaMax (e := 0) (by norm_num)
lemma two_le_omegaMax : 2 ≤ omegaMax := by
  simpa using two_zpow_le_omegaMax (e := 1) (by norm_num)
lemma ten_pow_100_le_omegaMax : (10 : ℝ) ^ 100 ≤ omegaMax := by
  refine le_trans ?_ (two_zpow_le_omegaMax (e := 340) (by norm_num))
  have h : ((10 : ℝ) ^ 3) ^ 34 ≤ ((2 : ℝ) ^ 10) ^ 34 := pow_le_pow_left₀ (by norm_num) (by norm_num) 34
  rw [← pow_mul, ← pow_mul] at h
  exact (pow_le_pow_right₀ (by norm_num) (by norm_num : 100 ≤ 3 * 34)).trans
    (h.trans (le_of_eq (by rw [← zpow_natCast]; rfl)))

lemma isFloat64Unbounded_zero : IsFloat64Unbounded 0 :=
  ⟨0, -1074, by norm_num, le_rfl, by norm_num⟩
lemma isFloat64Unbounded_one : IsFloat64Unbounded 1 :=
  ⟨1, 0, by norm_num, by norm_num, by norm_num⟩
lemma isFloat64Unbounded_neg {x : ℝ} (hx : IsFloat64Unbounded x) : IsFloat64Unbounded (-x) := by
  rcases hx with ⟨M, e, hM, he, rfl⟩
  exact ⟨-M, e, by simpa [abs_neg] using hM, he, by push_cast; ring⟩
lemma isFloat64Unbounded_neg_iff {x : ℝ} : IsFloat64Unbounded (-x) ↔ IsFloat64Unbounded x :=
  ⟨fun h => by simpa using isFloat64Unbounded_neg h, isFloat64Unbounded_neg⟩
lemma isFloat64Unbounded_abs {x : ℝ} (hx : IsFloat64Unbounded x) : IsFloat64Unbounded |x| := by
  rcases abs_choice x with h | h <;> rw [h]
  exacts [hx, isFloat64Unbounded_neg hx]
lemma isFloat64Unbounded_zpow {e : ℤ} (he : -1074 ≤ e) : IsFloat64Unbounded ((2 : ℝ) ^ e) :=
  ⟨1, e, by norm_num, he, by simp⟩
lemma isFloat64Unbounded_dyadic {m e : ℤ} (hm : |m| ≤ 2 ^ 53 - 1) (he : -1074 ≤ e) :
    IsFloat64Unbounded ((m : ℝ) * (2 : ℝ) ^ e) := ⟨m, e, hm, he, rfl⟩
lemma isFloat64Unbounded_of_mul_zpow {k m : ℤ} (hk : -1074 ≤ k)
    (hb : |(m : ℝ) * (2 : ℝ) ^ k| ≤ (2 : ℝ) ^ (k + 53)) :
    IsFloat64Unbounded ((m : ℝ) * (2 : ℝ) ^ k) := Facts.isFloat64Unbounded_of_mul_zpow k m hk hb
lemma isFloat64Unbounded_int {n : ℤ} (hn : |n| ≤ 2 ^ 53 - 1) : IsFloat64Unbounded (n : ℝ) :=
  ⟨n, 0, hn, by norm_num, by simp⟩
lemma exists_int_mul_etaMin {x : ℝ} (hx : IsFloat64Unbounded x) : ∃ n : ℤ, x = (n : ℝ) * etaMin := by
  rcases hx with ⟨m, e, _, he, rfl⟩
  refine ⟨m * (2 : ℤ) ^ (e + 1074).toNat, ?_⟩
  unfold etaMin
  have hnat : ((e + 1074).toNat : ℤ) = e + 1074 := Int.toNat_of_nonneg (by omega)
  push_cast
  rw [mul_assoc, ← zpow_natCast, hnat, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 2; omega
lemma isFloat64Unbounded_add_of_small {a b : ℝ} (ha : IsFloat64Unbounded a)
    (hb : IsFloat64Unbounded b) (hsm : |a + b| < (2 : ℝ) ^ (-1022 : ℤ)) :
    IsFloat64Unbounded (a + b) := by
  obtain ⟨na, rfl⟩ := exists_int_mul_etaMin ha
  obtain ⟨nb, rfl⟩ := exists_int_mul_etaMin hb
  have hpos : (0 : ℝ) < etaMin := etaMin_pos
  have heq : (2 : ℝ) ^ (-1022 : ℤ) = (2 : ℝ) ^ (52 : ℤ) * etaMin := by
    unfold etaMin; rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  have hlt : |((na + nb : ℤ) : ℝ)| < (2 : ℝ) ^ (52 : ℤ) := by
    have : |((na + nb : ℤ) : ℝ) * etaMin| < (2 : ℝ) ^ (52 : ℤ) * etaMin := by
      have he : (na : ℝ) * etaMin + (nb : ℝ) * etaMin = ((na + nb : ℤ) : ℝ) * etaMin := by
        push_cast; ring
      rwa [← he, ← heq]
    rw [abs_mul, abs_of_pos hpos] at this
    nlinarith
  have hltZ : |na + nb| < (2 : ℤ) ^ 52 := by exact_mod_cast hlt
  refine ⟨na + nb, -1074, by omega, le_rfl, ?_⟩
  unfold etaMin; push_cast; ring
lemma exists_int_of_two_pow_52_le {x : ℝ} (hx : IsFloat64Unbounded x)
    (hge : (2 : ℝ) ^ (52 : ℤ) ≤ |x|) : ∃ n : ℤ, x = (n : ℝ) := by
  rcases hx with ⟨M, e, hM, _, rfl⟩
  by_cases he : 0 ≤ e
  · refine ⟨M * (2 : ℤ) ^ e.toNat, ?_⟩
    have : (2 : ℝ) ^ e = (2 : ℝ) ^ e.toNat := by
      rw [← zpow_natCast, Int.toNat_of_nonneg he]
    rw [this]; push_cast; rfl
  · exfalso
    have hM_lt : |(M : ℝ)| < (2 : ℝ) ^ (53 : ℤ) := by
      have : (|M| : ℝ) < ((2 : ℤ) ^ 53 : ℝ) := by exact_mod_cast (by omega : |M| < (2 : ℤ) ^ 53)
      simpa [Int.cast_abs] using this
    have he_le : (2 : ℝ) ^ e ≤ (2 : ℝ) ^ (-1 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : e ≤ -1)
    have hpos : 0 < (2 : ℝ) ^ e := by positivity
    rw [abs_mul, abs_of_pos hpos] at hge
    have : |(M : ℝ)| * (2 : ℝ) ^ e < (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ (-1 : ℤ) :=
      mul_lt_mul hM_lt he_le hpos (by positivity)
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)] at this
    norm_num at this hge
    linarith
lemma isFloat64Unbounded_omegaMax : IsFloat64Unbounded omegaMax :=
  RoundingBallsAux.isFloat64_omegaMax.1

lemma isFloat64_zero : IsFloat64 0 := RoundingBallsAux.isFloat64_zero
lemma isFloat64_one : IsFloat64 1 := RoundingBallsAux.isFloat64_one
lemma isFloat64_two : IsFloat64 2 := RoundingBallsAux.isFloat64_two
lemma isFloat64_omegaMax : IsFloat64 omegaMax := RoundingBallsAux.isFloat64_omegaMax
lemma isFloat64_neg_omegaMax : IsFloat64 (-omegaMax) := RoundingBallsAux.isFloat64_neg_omegaMax
lemma isFloat64_zpow {e : ℤ} (hlo : -1074 ≤ e) (hhi : e ≤ 1023) : IsFloat64 ((2 : ℝ) ^ e) :=
  RoundingBallsAux.isFloat64_zpow e hlo hhi
lemma isFloat64_neg {x : ℝ} (hx : IsFloat64 x) : IsFloat64 (-x) :=
  ⟨isFloat64Unbounded_neg hx.1, by simpa [abs_neg] using hx.2⟩
lemma isFloat64_neg_iff {x : ℝ} : IsFloat64 (-x) ↔ IsFloat64 x :=
  ⟨fun h => by simpa using isFloat64_neg h, isFloat64_neg⟩
lemma isFloat64_abs {x : ℝ} (hx : IsFloat64 x) : IsFloat64 |x| :=
  ⟨isFloat64Unbounded_abs hx.1, by rw [abs_abs]; exact hx.2⟩
lemma isFloat64_dyadic {m e : ℤ} (hm : |m| ≤ 2 ^ 53 - 1) (hlo : -1074 ≤ e) (hhi : e ≤ 971) :
    IsFloat64 ((m : ℝ) * (2 : ℝ) ^ e) := by
  refine ⟨⟨m, e, hm, hlo, rfl⟩, ?_⟩
  have h1 : |(m : ℝ)| ≤ (2 : ℝ) ^ (53 : ℤ) - 1 := by
    have : ((|m| : ℤ) : ℝ) ≤ ((2 ^ 53 - 1 : ℤ) : ℝ) := by exact_mod_cast hm
    rw [Int.cast_abs] at this
    refine this.trans (le_of_eq (by norm_num))
  rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) e)]
  have h2 : omegaMax = ((2 : ℝ) ^ (53 : ℤ) - 1) * (2 : ℝ) ^ (971 : ℤ) := by
    unfold omegaMax
    rw [sub_mul, one_mul, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  rw [h2]
  exact mul_le_mul h1 (zpow_le_zpow_right₀ (by norm_num) hhi) (by positivity)
    (le_trans (abs_nonneg _) h1)
lemma isFloat64_int {n : ℤ} (hn : |n| ≤ 2 ^ 53 - 1) : IsFloat64 (n : ℝ) := by
  simpa using isFloat64_dyadic (e := 0) hn (by norm_num) (by norm_num)
lemma isFloat64_natCast {n : ℕ} (hn : n ≤ 2 ^ 53 - 1) : IsFloat64 (n : ℝ) := by
  have : |(n : ℤ)| ≤ 2 ^ 53 - 1 := by rw [Nat.abs_cast]; omega
  simpa using isFloat64_int this
lemma isFloat64_three : IsFloat64 3 := by
  simpa using isFloat64_natCast (n := 3) (by norm_num)
lemma isFloat64_eight : IsFloat64 8 := by
  simpa using isFloat64_natCast (n := 8) (by norm_num)
lemma isFloat64_half : IsFloat64 (1 / 2) := by
  have h := isFloat64_zpow (e := -1) (by norm_num) (by norm_num)
  simpa [zpow_neg_one, one_div] using h
lemma isFloat64_sumFactor : IsFloat64 (1 + (2 : ℝ) ^ (-30 : ℤ)) := by
  have h := isFloat64_dyadic (m := 2 ^ 30 + 1) (e := -30) (by norm_num) (by norm_num) (by norm_num)
  convert h using 1
  push_cast; norm_num

section
variable (M : ArithModel)

lemma rn_of_unbounded {x : ℝ} (hx : IsFloat64Unbounded x) : M.rn x = x := (Facts.facts M).1.2.2.1 x hx
lemma rn_of_isFloat64 {x : ℝ} (hx : IsFloat64 x) : M.rn x = x := rn_of_unbounded M hx.1
lemma rn_rn (x : ℝ) : M.rn (M.rn x) = M.rn x := rn_of_unbounded M (M.rn_mem x)
lemma rn_zero : M.rn 0 = 0 := rn_of_unbounded M isFloat64Unbounded_zero
lemma rn_one : M.rn 1 = 1 := rn_of_unbounded M isFloat64Unbounded_one
lemma rn_neg (x : ℝ) : M.rn (-x) = -M.rn x := (Facts.facts M).1.2.1 x
lemma rn_monotone : Monotone M.rn := (Facts.facts M).1.1
lemma rn_mono {x y : ℝ} (h : x ≤ y) : M.rn x ≤ M.rn y := rn_monotone M h
lemma rn_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ M.rn x := by
  simpa [rn_zero] using rn_mono M hx
lemma rn_nonpos {x : ℝ} (hx : x ≤ 0) : M.rn x ≤ 0 := by
  simpa [rn_zero] using rn_mono M hx
lemma le_rn_of_le {f x : ℝ} (hf : IsFloat64Unbounded f) (h : f ≤ x) : f ≤ M.rn x := by
  simpa [rn_of_unbounded M hf] using rn_mono M h
lemma rn_le_of_le {f x : ℝ} (hf : IsFloat64Unbounded f) (h : x ≤ f) : M.rn x ≤ f := by
  simpa [rn_of_unbounded M hf] using rn_mono M h
lemma abs_rn_le_of_abs_le {f x : ℝ} (hf : IsFloat64Unbounded f) (h : |x| ≤ f) : |M.rn x| ≤ f := by
  rw [abs_le] at h ⊢
  exact ⟨le_rn_of_le M (isFloat64Unbounded_neg hf) h.1, rn_le_of_le M hf h.2⟩
lemma abs_rn_le_omegaMax {x : ℝ} (hx : |x| ≤ omegaMax) : |M.rn x| ≤ omegaMax :=
  abs_rn_le_of_abs_le M isFloat64Unbounded_omegaMax hx
lemma rn_abs (x : ℝ) : M.rn |x| = |M.rn x| := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (rn_nonneg M h)]
  · rw [abs_of_nonpos h, abs_of_nonpos (rn_nonpos M h), rn_neg]

lemma abs_rn_sub_le (x : ℝ) : |M.rn x - x| ≤ u * |x| + etaMin / 2 :=
  (((Facts.facts M).2.2.2.1 x).2).trans (max_le (by linarith [etaMin_pos])
    (by linarith [mul_nonneg u_nonneg (abs_nonneg x)]))

lemma rn_rel_err {x : ℝ} (hx : x = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |x|) : |M.rn x - x| ≤ u * |x| :=
  ((Facts.facts M).2.2.2.1 x).1 hx.symm
lemma rn_rel_err_of_ge {x : ℝ} (hx : (2 : ℝ) ^ (-1022 : ℤ) ≤ |x|) : |M.rn x - x| ≤ u * |x| :=
  rn_rel_err M (Or.inr hx)
lemma rn_rel_err_pos {x : ℝ} (hx : (2 : ℝ) ^ (-1022 : ℤ) ≤ x) : |M.rn x - x| ≤ u * x := by
  have h0 : 0 ≤ x := le_trans (by positivity) hx
  simpa [abs_of_nonneg h0] using rn_rel_err_of_ge M (x := x) (by rwa [abs_of_nonneg h0])
lemma abs_rn_sub_le_of_nonneg {x : ℝ} (hx : 0 ≤ x) : |M.rn x - x| ≤ u * x + etaMin / 2 := by
  simpa [abs_of_nonneg hx] using abs_rn_sub_le M x
lemma rn_ge {x : ℝ} (hx : 0 ≤ x) : (1 - u) * x - etaMin / 2 ≤ M.rn x := by
  have h := abs_le.mp (abs_rn_sub_le_of_nonneg M hx)
  linarith [h.1]
lemma rn_le {x : ℝ} (hx : 0 ≤ x) : M.rn x ≤ (1 + u) * x + etaMin / 2 := by
  have h := abs_le.mp (abs_rn_sub_le_of_nonneg M hx)
  linarith [h.2]
lemma rn_ge_of_normal {x : ℝ} (hx : (2 : ℝ) ^ (-1022 : ℤ) ≤ x) : (1 - u) * x ≤ M.rn x := by
  have h := abs_le.mp (rn_rel_err_pos M hx)
  linarith [h.1]
lemma rn_le_of_normal {x : ℝ} (hx : (2 : ℝ) ^ (-1022 : ℤ) ≤ x) : M.rn x ≤ (1 + u) * x := by
  have h := abs_le.mp (rn_rel_err_pos M hx)
  linarith [h.2]

lemma rn_add_err {a b : ℝ} (ha : IsFloat64Unbounded a) (hb : IsFloat64Unbounded b) :
    |M.rn (a + b) - (a + b)| ≤ u * |a + b| := by
  have h := ((Facts.facts M).2.2.2.2 a b ha hb).2.2.1
  rwa [abs_sub_comm] at h
lemma rn_add_ge {a b : ℝ} (ha : IsFloat64Unbounded a) (hb : IsFloat64Unbounded b)
    (h0 : 0 ≤ a + b) : (1 - u) * (a + b) ≤ M.rn (a + b) := by
  have h := abs_le.mp (rn_add_err M ha hb)
  rw [abs_of_nonneg h0] at h
  linarith [h.1]
lemma rn_add_le {a b : ℝ} (ha : IsFloat64Unbounded a) (hb : IsFloat64Unbounded b)
    (h0 : 0 ≤ a + b) : M.rn (a + b) ≤ (1 + u) * (a + b) := by
  have h := abs_le.mp (rn_add_err M ha hb)
  rw [abs_of_nonneg h0] at h
  linarith [h.2]
lemma rn_pi_div_two_lt : M.rn (Real.pi / 2) < Real.pi / 2 := by
  set lo : ℝ := (7074237752028440 : ℤ) * (2 : ℝ) ^ (-52 : ℤ)
  set hi : ℝ := (7074237752028441 : ℤ) * (2 : ℝ) ^ (-52 : ℤ)
  have hpi_lo := Real.pi_gt_d20
  have hpi_hi := Real.pi_lt_d20
  have hlo_f : IsFloat64Unbounded lo := ⟨7074237752028440, -52, by norm_num, by norm_num, rfl⟩
  have hnear := M.rn_nearest (Real.pi / 2) lo hlo_f
  have hlo_lt : lo < Real.pi / 2 := by norm_num [lo]; linarith
  have hlt_hi : Real.pi / 2 < hi := by norm_num [hi]; linarith
  have hdist : Real.pi / 2 - lo < hi - Real.pi / 2 := by norm_num [lo, hi]; linarith
  have hlo_abs : |lo - Real.pi / 2| = Real.pi / 2 - lo := by
    rw [abs_of_neg (by linarith)]; ring
  rw [hlo_abs] at hnear
  by_contra hge; push Not at hge
  obtain ⟨m, e, hm, _, heq⟩ := M.rn_mem (Real.pi / 2)
  have hM_lt : M.rn (Real.pi / 2) < hi := by linarith [(abs_le.mp hnear).2]
  have hm_pos : 0 < m := by
    by_contra h; push Not at h
    have : (m : ℝ) * (2 : ℝ) ^ e ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) (zpow_nonneg (by norm_num) _)
    linarith
  have he_lt : e < -52 := by
    by_contra h; push Not at h
    set d := (e - (-52)).toNat
    have hp : (2 : ℝ) ^ e = (2 : ℝ) ^ d * (2 : ℝ) ^ (-52 : ℤ) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega
    have hpos_p : 0 < (2 : ℝ) ^ (-52 : ℤ) := zpow_pos (by norm_num) _
    have h1 : (7074237752028440 : ℝ) < (m : ℝ) * (2 : ℝ) ^ d := by
      have : lo < M.rn (Real.pi / 2) := by linarith
      rw [heq, hp] at this; dsimp only [lo] at this; rw [← mul_assoc] at this
      exact lt_of_mul_lt_mul_right this hpos_p.le
    have h2 : (m : ℝ) * (2 : ℝ) ^ d < (7074237752028441 : ℝ) := by
      rw [heq, hp] at hM_lt; dsimp only [hi] at hM_lt; rw [← mul_assoc] at hM_lt
      exact lt_of_mul_lt_mul_right hM_lt hpos_p.le
    have h1' : (7074237752028440 : ℤ) < m * (2 : ℤ) ^ d := by exact_mod_cast h1
    have h2' : m * (2 : ℤ) ^ d < (7074237752028441 : ℤ) := by exact_mod_cast h2
    omega
  have he_le : e ≤ -53 := by omega
  have hlo_le : lo ≤ M.rn (Real.pi / 2) := by linarith
  rw [heq] at hlo_le
  have h1 := hlo_le.trans (mul_le_mul_of_nonneg_left
    (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he_le) (by exact_mod_cast hm_pos.le))
  have hp : (2 : ℝ) ^ (-52 : ℤ) = 2 * (2 : ℝ) ^ (-53 : ℤ) := by
    calc (2 : ℝ) ^ (-52 : ℤ) = (2 : ℝ) ^ ((1 : ℤ) + (-53 : ℤ)) := by norm_num
      _ = 2 * (2 : ℝ) ^ (-53 : ℤ) := by rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  dsimp only [lo] at h1; rw [hp, ← mul_assoc] at h1
  have h2 := le_of_mul_le_mul_right h1 (zpow_pos (by norm_num : (0 : ℝ) < 2) (-53 : ℤ))
  have h3 : (14148475504056880 : ℤ) ≤ m := by
    have : (14148475504056880 : ℝ) ≤ (m : ℝ) := by norm_num at h2; linarith
    exact_mod_cast this
  rw [abs_of_nonneg hm_pos.le] at hm; omega

lemma le_ru (x : ℝ) : x ≤ M.ru x := M.ru_ge x
lemma ru_of_unbounded {x : ℝ} (hx : IsFloat64Unbounded x) : M.ru x = x :=
  le_antisymm (M.ru_least x x hx le_rfl) (M.ru_ge x)
lemma ru_zero : M.ru 0 = 0 := ru_of_unbounded M isFloat64Unbounded_zero
lemma ru_le_of_le {f x : ℝ} (hf : IsFloat64Unbounded f) (h : x ≤ f) : M.ru x ≤ f := M.ru_least x f hf h
lemma ru_monotone : Monotone M.ru := fun _ y h => M.ru_least _ _ (M.ru_mem y) (h.trans (M.ru_ge y))
lemma ru_mono {x y : ℝ} (h : x ≤ y) : M.ru x ≤ M.ru y := ru_monotone M h
lemma ru_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ M.ru x := hx.trans (M.ru_ge x)

lemma ru_le_of_ge (M : ArithModel) {x : ℝ} (hx : (2 : ℝ) ^ (-1022 : ℤ) ≤ x) :
    M.ru x ≤ (1 + 2 * u) * x := by
  have hx_pos : 0 < x := lt_of_lt_of_le (zpow_pos (by norm_num : (0 : ℝ) < 2) _) hx
  set k : ℤ := ⌊Real.logb 2 x⌋
  have hk_lo : (k : ℝ) ≤ Real.logb 2 x := Int.floor_le _
  have hk_hi : Real.logb 2 x < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have h2_lo : (2 : ℝ) ^ k ≤ x := by
    calc (2 : ℝ) ^ k = (2 : ℝ) ^ (k : ℝ) := (Real.rpow_intCast 2 k).symm
      _ ≤ (2 : ℝ) ^ (Real.logb 2 x) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_lo
      _ = x := Real.rpow_logb (by norm_num) (by norm_num) hx_pos
  have h2_hi : x < (2 : ℝ) ^ (k + 1) := by
    calc x = (2 : ℝ) ^ (Real.logb 2 x) := (Real.rpow_logb (by norm_num) (by norm_num) hx_pos).symm
      _ < (2 : ℝ) ^ ((k : ℝ) + 1) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hk_hi
      _ = (2 : ℝ) ^ (k + 1) := by rw [← Real.rpow_intCast 2 (k + 1)]; push_cast; rfl
  have hk_ge : (-1022 : ℤ) ≤ k := by
    have hlt : (2 : ℝ) ^ (-1022 : ℤ) < (2 : ℝ) ^ (k + 1) := lt_of_le_of_lt hx h2_hi
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlt
    omega
  set e : ℤ := k - 52
  have he_ge : (-1074 : ℤ) ≤ e := by omega
  have hpe_pos : (0 : ℝ) < (2 : ℝ) ^ e := zpow_pos (by norm_num) e
  set t : ℝ := x / (2 : ℝ) ^ e
  set m : ℤ := ⌈t⌉
  have hm_ge : t ≤ (m : ℝ) := Int.le_ceil t
  have hm_lt : (m : ℝ) < t + 1 := Int.ceil_lt_add_one t
  have hstep : (2 : ℝ) ^ e = 2 * u * (2 : ℝ) ^ k := by
    unfold u
    have h1 : (2 : ℝ) * (2 : ℝ) ^ (-53 : ℤ) * (2 : ℝ) ^ k = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (-53 : ℤ) * (2 : ℝ) ^ k := by norm_num
    rw [h1, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1; omega
  have ht_hi : t < (2 : ℝ) ^ (53 : ℤ) := by
    rw [div_lt_iff₀ hpe_pos, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    have heq : (53 : ℤ) + e = k + 1 := by omega
    rwa [heq]
  have hm_pos : 0 ≤ m := by
    have ht_nn : 0 ≤ t := div_nonneg (le_of_lt hx_pos) (le_of_lt hpe_pos)
    exact_mod_cast le_trans ht_nn hm_ge
  have hm_le : m ≤ (2 : ℤ) ^ 53 := by
    have : (m : ℝ) < ((2 : ℤ) ^ 53 : ℝ) + 1 := by
      have : (2 : ℝ) ^ (53 : ℤ) = ((2 : ℤ) ^ 53 : ℝ) := by norm_num
      linarith
    have : m < (2 : ℤ) ^ 53 + 1 := by exact_mod_cast this
    omega
  have hx_le_f : x ≤ (m : ℝ) * (2 : ℝ) ^ e := by
    have := mul_le_mul_of_nonneg_right hm_ge (le_of_lt hpe_pos)
    rwa [show t * (2 : ℝ) ^ e = x by simp only [t]; field_simp [ne_of_gt hpe_pos]] at this
  have hf_le : (m : ℝ) * (2 : ℝ) ^ e ≤ (1 + 2 * u) * x := by
    have h1 : (m : ℝ) * (2 : ℝ) ^ e ≤ (t + 1) * (2 : ℝ) ^ e :=
      mul_le_mul_of_nonneg_right (le_of_lt hm_lt) (le_of_lt hpe_pos)
    have h2 : (t + 1) * (2 : ℝ) ^ e = x + (2 : ℝ) ^ e := by
      simp only [t]; field_simp [ne_of_gt hpe_pos]
    have hu_nn : 0 ≤ 2 * u := by unfold u; positivity
    have h3 : (2 : ℝ) ^ e ≤ 2 * u * x := by rw [hstep]; exact mul_le_mul_of_nonneg_left h2_lo hu_nn
    linarith
  by_cases htop : m ≤ (2 : ℤ) ^ 53 - 1
  · have hmem : IsFloat64Unbounded ((m : ℝ) * (2 : ℝ) ^ e) :=
      ⟨m, e, by rwa [abs_of_nonneg hm_pos], he_ge, rfl⟩
    exact le_trans (M.ru_least x _ hmem hx_le_f) hf_le
  · have hmeq : m = (2 : ℤ) ^ 53 := by omega
    have hmem : IsFloat64Unbounded ((2 : ℝ) ^ (k + 1)) :=
      ⟨(2 : ℤ) ^ 52, k - 51, by norm_num, by omega, by
        have h52 : (((2 : ℤ) ^ 52 : ℤ) : ℝ) = (2 : ℝ) ^ (52 : ℤ) := by norm_num
        rw [h52, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega⟩
    have hf_eq : (m : ℝ) * (2 : ℝ) ^ e = (2 : ℝ) ^ (k + 1) := by
      rw [hmeq]
      have h53 : (((2 : ℤ) ^ 53 : ℤ) : ℝ) = (2 : ℝ) ^ (53 : ℤ) := by norm_num
      rw [h53, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega
    exact le_trans (M.ru_least x _ hmem (hf_eq ▸ hx_le_f)) (hf_eq ▸ hf_le)

lemma ru_add_le {a b : ℝ} (ha : IsFloat64Unbounded a) (hb : IsFloat64Unbounded b) (h0 : 0 ≤ a + b) :
    M.ru (a + b) ≤ (1 + 2 * u) * (a + b) := by
  by_cases h : (2 : ℝ) ^ (-1022 : ℤ) ≤ a + b
  · exact ru_le_of_ge M h
  · push Not at h
    have hmem := isFloat64Unbounded_add_of_small ha hb (by rwa [abs_of_nonneg h0])
    rw [ru_of_unbounded M hmem]
    nlinarith [u_nonneg]

lemma roundRNVal_eq_finite_of_le {x : ℝ} (h : |M.rn x| ≤ omegaMax) :
    roundRNVal M.rn M.rn_mem x = .finite (M.rn x) ⟨M.rn_mem x, h⟩ := by
  unfold roundRNVal
  simp [h]
lemma roundRNVal_eq_finite_of_rn_eq {x v : ℝ} (hv : IsFloat64 v) (h : M.rn x = v) :
    roundRNVal M.rn M.rn_mem x = .finite v hv := by
  subst h
  exact roundRNVal_eq_finite_of_le M hv.2
lemma roundRNVal_eq_self {x : ℝ} (hx : IsFloat64 x) : roundRNVal M.rn M.rn_mem x = .finite x hx :=
  roundRNVal_eq_finite_of_rn_eq M hx (rn_of_isFloat64 M hx)
lemma roundRNVal_isFin_iff {x : ℝ} : (roundRNVal M.rn M.rn_mem x).IsFin ↔ |M.rn x| ≤ omegaMax := by
  unfold roundRNVal
  split_ifs with h1 h2 <;> simp [Float64Val.IsFin, h1]
lemma roundRNVal_val {x : ℝ} (h : (roundRNVal M.rn M.rn_mem x).IsFin) :
    (roundRNVal M.rn M.rn_mem x).val = M.rn x := by
  unfold roundRNVal at h ⊢
  split_ifs at h ⊢ <;> first | rfl | exact False.elim h
lemma roundRNVal_finite_inv {x v : ℝ} {hv : IsFloat64 v}
    (h : roundRNVal M.rn M.rn_mem x = .finite v hv) : v = M.rn x := by
  unfold roundRNVal at h
  split_ifs at h
  cases h; rfl
lemma roundRNVal_neg (x : ℝ) :
    roundRNVal M.rn M.rn_mem (-x) = (roundRNVal M.rn M.rn_mem x).neg := by
  unfold roundRNVal
  have habs : |M.rn (-x)| = |M.rn x| := by rw [rn_neg, abs_neg]
  by_cases hbd : |M.rn x| ≤ omegaMax
  · rw [dif_pos (by rwa [habs]), dif_pos hbd]
    simp only [Float64Val.neg, rn_neg]
  · rw [dif_neg (by rwa [habs]), dif_neg hbd]
    by_cases hpos : 0 < x
    · rw [if_neg (by linarith), if_pos hpos]; rfl
    · have hne : x ≠ 0 := by
        intro h0; subst h0; rw [rn_zero M, abs_zero] at hbd
        exact hbd omegaMax_nonneg
      have hneg : x < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hne
      rw [if_pos (by linarith), if_neg hpos]; rfl

lemma le_roundRUVal_val {x : ℝ} (h : (roundRUVal M.ru M.ru_mem x).IsFin) :
    x ≤ (roundRUVal M.ru M.ru_mem x).val := by
  unfold roundRUVal at h ⊢
  split_ifs at h ⊢ with h1 h2
  · exact M.ru_ge x
  · exact h.elim
  · have hx : x ≤ omegaMax := le_of_not_gt h2
    have hr := M.ru_least x _ isFloat64Unbounded_omegaMax hx
    have : M.ru x < -omegaMax := by
      by_contra hc
      exact h1 (abs_le.mpr ⟨le_of_not_gt hc, hr⟩)
    exact (M.ru_ge x).trans this.le
lemma roundRUVal_val {x : ℝ} (h0 : -omegaMax ≤ x) (h : (roundRUVal M.ru M.ru_mem x).IsFin) :
    (roundRUVal M.ru M.ru_mem x).val = M.ru x := by
  unfold roundRUVal at h ⊢
  split_ifs at h ⊢ with h1 h2
  · rfl
  · exact h.elim
  · exact absurd (abs_le.mpr ⟨h0.trans (M.ru_ge x),
      M.ru_least x _ isFloat64Unbounded_omegaMax (le_of_not_gt h2)⟩) h1
lemma roundRUVal_eq_self {x : ℝ} (hx : IsFloat64 x) : roundRUVal M.ru M.ru_mem x = .finite x hx := by
  have h : M.ru x = x := ru_of_unbounded M hx.1
  unfold roundRUVal
  simp only [h, dif_pos hx.2]

end

lemma exists_finite_of_isFin {x : Float64Val} (hx : x.IsFin) : ∃ v hv, x = .finite v hv := by
  cases x with
  | finite v hv => exact ⟨v, hv, rfl⟩
  | posInf => exact hx.elim
  | negInf => exact hx.elim
  | nan => exact hx.elim
lemma isFin_finite (x : ℝ) (hx : IsFloat64 x) : (Float64Val.finite x hx).IsFin := trivial
lemma val_finite (x : ℝ) (hx : IsFloat64 x) : (Float64Val.finite x hx).val = x := rfl
lemma isFloat64_val {x : Float64Val} (hx : x.IsFin) : IsFloat64 x.val := by
  obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin hx; exact hv
lemma isFloat64Unbounded_val {x : Float64Val} (hx : x.IsFin) : IsFloat64Unbounded x.val :=
  (isFloat64_val hx).1
lemma abs_val_le_omegaMax {x : Float64Val} (hx : x.IsFin) : |x.val| ≤ omegaMax :=
  (isFloat64_val hx).2
lemma eq_of_isFin_val {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) (h : a.val = b.val) : a = b := by
  obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin ha
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin hb
  change x = y at h
  subst h; rfl
lemma isFin_neg_iff {a : Float64Val} : a.neg.IsFin ↔ a.IsFin := by
  cases a <;> simp [Float64Val.neg, Float64Val.IsFin]
lemma val_neg (a : Float64Val) : a.neg.val = -a.val := by
  cases a <;> simp [Float64Val.neg, Float64Val.val]
lemma isFin_abs_iff {a : Float64Val} : a.abs.IsFin ↔ a.IsFin := by
  cases a <;> simp [Float64Val.abs, Float64Val.IsFin]
lemma val_abs (a : Float64Val) : a.abs.val = |a.val| := by
  cases a <;> simp [Float64Val.abs, Float64Val.val]
lemma isFin_float64Zero : float64Zero.IsFin := trivial
lemma isFin_float64One : float64One.IsFin := trivial
lemma isFin_float64Two : float64Two.IsFin := trivial
lemma val_float64Zero : float64Zero.val = 0 := rfl
lemma val_float64One : float64One.val = 1 := rfl
lemma val_float64Two : float64Two.val = 2 := rfl

lemma ieeeAdd_isFin_args {f : ℝ → Float64Val} {a b : Float64Val} (h : (ieeeAdd f a b).IsFin) :
    a.IsFin ∧ b.IsFin := by
  cases a <;> cases b <;> simp [ieeeAdd, Float64Val.IsFin] at h ⊢
lemma ieeeMul_isFin_args {f : ℝ → Float64Val} {a b : Float64Val} (h : (ieeeMul f a b).IsFin) :
    a.IsFin ∧ b.IsFin := by
  cases a <;> cases b <;> simp only [ieeeMul] at h
  · exact ⟨trivial, trivial⟩
  all_goals
    first
    | exact h.elim
    | (split_ifs at h <;> exact h.elim)
lemma ieeeFma_isFin_args {f : ℝ → Float64Val} {a b c : Float64Val} (h : (ieeeFma f a b c).IsFin) :
    a.IsFin ∧ b.IsFin ∧ c.IsFin := by
  cases a <;> cases b <;> cases c
  · exact ⟨trivial, trivial, trivial⟩
  all_goals
    simp only [ieeeFma] at h
    first
    | exact h.elim
    | (have h1 := ieeeAdd_isFin_args (show (ieeeAdd f (ieeeMul f _ _) _).IsFin from h)
       have h2 := ieeeMul_isFin_args h1.1
       exact ⟨h2.1, h2.2, h1.2⟩)

section
variable (M : ArithModel) {a b c : Float64Val}

lemma add_rn_isFin_args (h : (M.add_rn a b).IsFin) : a.IsFin ∧ b.IsFin := by
  rw [M.add_rn_eq] at h; exact ieeeAdd_isFin_args h
lemma sub_rn_isFin_args (h : (M.sub_rn a b).IsFin) : a.IsFin ∧ b.IsFin := by
  rw [M.sub_rn_eq] at h
  exact ⟨(ieeeAdd_isFin_args h).1, isFin_neg_iff.1 (ieeeAdd_isFin_args h).2⟩
lemma mul_rn_isFin_args (h : (M.mul_rn a b).IsFin) : a.IsFin ∧ b.IsFin := by
  rw [M.mul_rn_eq] at h; exact ieeeMul_isFin_args h
lemma fma_rn_isFin_args (h : (M.fma_rn a b c).IsFin) : a.IsFin ∧ b.IsFin ∧ c.IsFin := by
  rw [M.fma_rn_eq] at h; exact ieeeFma_isFin_args h
lemma add_ru_isFin_args (h : (M.add_ru a b).IsFin) : a.IsFin ∧ b.IsFin := by
  rw [M.add_ru_eq] at h; exact ieeeAdd_isFin_args h
lemma mul_ru_isFin_args (h : (M.mul_ru a b).IsFin) : a.IsFin ∧ b.IsFin := by
  rw [M.mul_ru_eq] at h; exact ieeeMul_isFin_args h
lemma fma_ru_isFin_args (h : (M.fma_ru a b c).IsFin) : a.IsFin ∧ b.IsFin ∧ c.IsFin := by
  rw [M.fma_ru_eq] at h; exact ieeeFma_isFin_args h

lemma add_rn_finite (ha : a.IsFin) (hb : b.IsFin) :
    M.add_rn a b = roundRNVal M.rn M.rn_mem (a.val + b.val) := by
  obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin ha
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin hb
  rw [M.add_rn_eq]; rfl
lemma sub_rn_eq_add_rn_neg : M.sub_rn a b = M.add_rn a b.neg := by rw [M.sub_rn_eq, M.add_rn_eq]
lemma sub_rn_finite (ha : a.IsFin) (hb : b.IsFin) :
    M.sub_rn a b = roundRNVal M.rn M.rn_mem (a.val - b.val) := by
  rw [sub_rn_eq_add_rn_neg, add_rn_finite M ha (isFin_neg_iff.2 hb), val_neg, ← sub_eq_add_neg]
lemma mul_rn_finite (ha : a.IsFin) (hb : b.IsFin) :
    M.mul_rn a b = roundRNVal M.rn M.rn_mem (a.val * b.val) := by
  obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin ha
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin hb
  rw [M.mul_rn_eq]; rfl
lemma fma_rn_finite (ha : a.IsFin) (hb : b.IsFin) (hc : c.IsFin) :
    M.fma_rn a b c = roundRNVal M.rn M.rn_mem (a.val * b.val + c.val) := by
  obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin ha
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin hb
  obtain ⟨z, hz, rfl⟩ := exists_finite_of_isFin hc
  rw [M.fma_rn_eq]; rfl
lemma add_ru_finite (ha : a.IsFin) (hb : b.IsFin) :
    M.add_ru a b = roundRUVal M.ru M.ru_mem (a.val + b.val) := by
  obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin ha
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin hb
  rw [M.add_ru_eq]; rfl
lemma mul_ru_finite (ha : a.IsFin) (hb : b.IsFin) :
    M.mul_ru a b = roundRUVal M.ru M.ru_mem (a.val * b.val) := by
  obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin ha
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin hb
  rw [M.mul_ru_eq]; rfl
lemma fma_ru_finite (ha : a.IsFin) (hb : b.IsFin) (hc : c.IsFin) :
    M.fma_ru a b c = roundRUVal M.ru M.ru_mem (a.val * b.val + c.val) := by
  obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin ha
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin hb
  obtain ⟨z, hz, rfl⟩ := exists_finite_of_isFin hc
  rw [M.fma_ru_eq]; rfl

lemma add_rn_val (h : (M.add_rn a b).IsFin) : (M.add_rn a b).val = M.rn (a.val + b.val) := by
  have hab := add_rn_isFin_args M h
  rw [add_rn_finite M hab.1 hab.2] at h ⊢; exact roundRNVal_val M h
lemma sub_rn_val (h : (M.sub_rn a b).IsFin) : (M.sub_rn a b).val = M.rn (a.val - b.val) := by
  have hab := sub_rn_isFin_args M h
  rw [sub_rn_finite M hab.1 hab.2] at h ⊢; exact roundRNVal_val M h
lemma mul_rn_val (h : (M.mul_rn a b).IsFin) : (M.mul_rn a b).val = M.rn (a.val * b.val) := by
  have hab := mul_rn_isFin_args M h
  rw [mul_rn_finite M hab.1 hab.2] at h ⊢; exact roundRNVal_val M h
lemma fma_rn_val (h : (M.fma_rn a b c).IsFin) : (M.fma_rn a b c).val = M.rn (a.val * b.val + c.val) := by
  have hab := fma_rn_isFin_args M h
  rw [fma_rn_finite M hab.1 hab.2.1 hab.2.2] at h ⊢; exact roundRNVal_val M h

lemma add_rn_isFin_iff : (M.add_rn a b).IsFin ↔ a.IsFin ∧ b.IsFin ∧ |M.rn (a.val + b.val)| ≤ omegaMax := by
  constructor
  · intro h
    have hab := add_rn_isFin_args M h
    rw [add_rn_finite M hab.1 hab.2, roundRNVal_isFin_iff] at h
    exact ⟨hab.1, hab.2, h⟩
  · rintro ⟨ha, hb, h⟩
    rwa [add_rn_finite M ha hb, roundRNVal_isFin_iff]
lemma sub_rn_isFin_iff : (M.sub_rn a b).IsFin ↔ a.IsFin ∧ b.IsFin ∧ |M.rn (a.val - b.val)| ≤ omegaMax := by
  constructor
  · intro h
    have hab := sub_rn_isFin_args M h
    rw [sub_rn_finite M hab.1 hab.2, roundRNVal_isFin_iff] at h
    exact ⟨hab.1, hab.2, h⟩
  · rintro ⟨ha, hb, h⟩
    rwa [sub_rn_finite M ha hb, roundRNVal_isFin_iff]
lemma mul_rn_isFin_iff : (M.mul_rn a b).IsFin ↔ a.IsFin ∧ b.IsFin ∧ |M.rn (a.val * b.val)| ≤ omegaMax := by
  constructor
  · intro h
    have hab := mul_rn_isFin_args M h
    rw [mul_rn_finite M hab.1 hab.2, roundRNVal_isFin_iff] at h
    exact ⟨hab.1, hab.2, h⟩
  · rintro ⟨ha, hb, h⟩
    rwa [mul_rn_finite M ha hb, roundRNVal_isFin_iff]

lemma add_rn_rel_err (h : (M.add_rn a b).IsFin) :
    |(M.add_rn a b).val - (a.val + b.val)| ≤ u * |a.val + b.val| := by
  have hab := add_rn_isFin_args M h
  rw [add_rn_val M h]
  exact rn_add_err M (isFloat64Unbounded_val hab.1) (isFloat64Unbounded_val hab.2)
lemma sub_rn_rel_err (h : (M.sub_rn a b).IsFin) :
    |(M.sub_rn a b).val - (a.val - b.val)| ≤ u * |a.val - b.val| := by
  rw [sub_rn_eq_add_rn_neg] at h ⊢
  simpa [val_neg, ← sub_eq_add_neg] using add_rn_rel_err M h
lemma mul_rn_abs_err (h : (M.mul_rn a b).IsFin) :
    |(M.mul_rn a b).val - a.val * b.val| ≤ u * |a.val * b.val| + etaMin / 2 := by
  rw [mul_rn_val M h]; exact abs_rn_sub_le M _

lemma add_rn_of_exact (ha : a.IsFin) (hb : b.IsFin) (h : IsFloat64 (a.val + b.val)) :
    M.add_rn a b = .finite (a.val + b.val) h := by
  rw [add_rn_finite M ha hb]; exact roundRNVal_eq_self M h
lemma mul_rn_of_exact (ha : a.IsFin) (hb : b.IsFin) (h : IsFloat64 (a.val * b.val)) :
    M.mul_rn a b = .finite (a.val * b.val) h := by
  rw [mul_rn_finite M ha hb]; exact roundRNVal_eq_self M h
lemma add_rn_zero_zero : M.add_rn float64Zero float64Zero = float64Zero := by
  rw [add_rn_finite M isFin_float64Zero isFin_float64Zero]
  simp only [val_float64Zero, add_zero]
  exact roundRNVal_eq_self M isFloat64_zero
lemma mul_rn_zero_left (hb : b.IsFin) : M.mul_rn float64Zero b = float64Zero := by
  rw [mul_rn_finite M isFin_float64Zero hb]
  simp only [val_float64Zero, zero_mul]
  exact roundRNVal_eq_self M isFloat64_zero
lemma mul_rn_zero_right (ha : a.IsFin) : M.mul_rn a float64Zero = float64Zero := by
  rw [mul_rn_finite M ha isFin_float64Zero]
  simp only [val_float64Zero, mul_zero]
  exact roundRNVal_eq_self M isFloat64_zero
lemma add_rn_nan_left : M.add_rn .nan b = .nan := by
  rw [M.add_rn_eq]; cases b <;> rfl
lemma add_rn_nan_right : M.add_rn a .nan = .nan := by
  rw [M.add_rn_eq]; cases a <;> rfl

lemma div_rn_finite (ha : a.IsFin) (hb : b.IsFin) (hb0 : b.val ≠ 0) :
    M.div_rn a b = roundRNVal M.rn M.rn_mem (a.val / b.val) := by
  obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin ha
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin hb
  exact M.div_rn_fin x hx y hy hb0

lemma div_rn_ne_zero (ha : a.IsFin) (hb : b.IsFin) (h : (M.div_rn a b).IsFin) : b.val ≠ 0 := by
  obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin ha
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin hb
  intro h0
  change y = 0 at h0
  subst h0
  by_cases hx0 : x = 0
  · subst hx0
    rw [M.div_rn_fin_zero_zero] at h; exact h
  · rcases M.div_rn_fin_zero_ne x hx hy hx0 with e | e <;> rw [e] at h <;> exact h
lemma div_rn_val (ha : a.IsFin) (hb : b.IsFin) (h : (M.div_rn a b).IsFin) :
    (M.div_rn a b).val = M.rn (a.val / b.val) := by
  have hb0 := div_rn_ne_zero M ha hb h
  rw [div_rn_finite M ha hb hb0] at h ⊢
  exact roundRNVal_val M h

lemma div_rn_isFin_left (h : (M.div_rn a b).IsFin) : a.IsFin := by
  cases a with
  | finite x hx => trivial
  | nan => rw [M.div_rn_nan_left] at h; exact h
  | posInf =>
    cases b with
    | nan => rw [M.div_rn_nan_right] at h; exact h
    | posInf => rw [M.div_rn_posInf_posInf] at h; exact h
    | negInf => rw [M.div_rn_posInf_negInf] at h; exact h
    | finite y hy =>
      by_cases hy0 : y = 0
      · subst hy0
        rcases M.div_rn_posInf_zero hy with e | e <;> rw [e] at h <;> exact h.elim
      · rw [M.div_rn_posInf_fin_ne y hy hy0] at h; split_ifs at h <;> exact h.elim
  | negInf =>
    cases b with
    | nan => rw [M.div_rn_nan_right] at h; exact h
    | posInf => rw [M.div_rn_negInf_posInf] at h; exact h
    | negInf => rw [M.div_rn_negInf_negInf] at h; exact h
    | finite y hy =>
      by_cases hy0 : y = 0
      · subst hy0
        rcases M.div_rn_negInf_zero hy with e | e <;> rw [e] at h <;> exact h.elim
      · rw [M.div_rn_negInf_fin_ne y hy hy0] at h; split_ifs at h <;> exact h.elim

lemma sqrt_rn_finite (ha : a.IsFin) (h0 : 0 ≤ a.val) :
    M.sqrt_rn a = roundRNVal M.rn M.rn_mem (Real.sqrt a.val) := by
  obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin ha
  rw [M.sqrt_rn_eq]
  exact if_pos h0
lemma sqrt_rn_isFin_args (h : (M.sqrt_rn a).IsFin) : a.IsFin ∧ 0 ≤ a.val := by
  rw [M.sqrt_rn_eq] at h
  cases a with
  | finite x hx =>
    refine ⟨trivial, ?_⟩
    change 0 ≤ x
    by_contra hc
    simp only [hc, ↓reduceIte] at h
    exact h
  | posInf => exact h.elim
  | negInf => exact h.elim
  | nan => exact h.elim
lemma sqrt_rn_val (h : (M.sqrt_rn a).IsFin) : (M.sqrt_rn a).val = M.rn (Real.sqrt a.val) := by
  have ha := sqrt_rn_isFin_args M h
  rw [sqrt_rn_finite M ha.1 ha.2] at h ⊢
  exact roundRNVal_val M h

lemma le_add_ru_val (h : (M.add_ru a b).IsFin) : a.val + b.val ≤ (M.add_ru a b).val := by
  have hab := add_ru_isFin_args M h
  rw [add_ru_finite M hab.1 hab.2] at h ⊢; exact le_roundRUVal_val M h
lemma le_mul_ru_val (h : (M.mul_ru a b).IsFin) : a.val * b.val ≤ (M.mul_ru a b).val := by
  have hab := mul_ru_isFin_args M h
  rw [mul_ru_finite M hab.1 hab.2] at h ⊢; exact le_roundRUVal_val M h
lemma le_fma_ru_val (h : (M.fma_ru a b c).IsFin) : a.val * b.val + c.val ≤ (M.fma_ru a b c).val := by
  have hab := fma_ru_isFin_args M h
  rw [fma_ru_finite M hab.1 hab.2.1 hab.2.2] at h ⊢; exact le_roundRUVal_val M h

lemma add_rd_val_le (h : (M.add_ru a.neg b.neg).neg.IsFin) :
    (M.add_ru a.neg b.neg).neg.val ≤ a.val + b.val := by
  have := le_add_ru_val M (isFin_neg_iff.1 h)
  simp only [val_neg] at this ⊢
  linarith
lemma add_ru_val (h0 : -omegaMax ≤ a.val + b.val) (h : (M.add_ru a b).IsFin) :
    (M.add_ru a b).val = M.ru (a.val + b.val) := by
  have hab := add_ru_isFin_args M h
  rw [add_ru_finite M hab.1 hab.2] at h ⊢; exact roundRUVal_val M h0 h
lemma mul_ru_val (h0 : -omegaMax ≤ a.val * b.val) (h : (M.mul_ru a b).IsFin) :
    (M.mul_ru a b).val = M.ru (a.val * b.val) := by
  have hab := mul_ru_isFin_args M h
  rw [mul_ru_finite M hab.1 hab.2] at h ⊢; exact roundRUVal_val M h0 h
lemma fma_ru_val (h0 : -omegaMax ≤ a.val * b.val + c.val) (h : (M.fma_ru a b c).IsFin) :
    (M.fma_ru a b c).val = M.ru (a.val * b.val + c.val) := by
  have hab := fma_ru_isFin_args M h
  rw [fma_ru_finite M hab.1 hab.2.1 hab.2.2] at h ⊢; exact roundRUVal_val M h0 h
lemma add_ru_val_le (ha : 0 ≤ a.val) (hb : 0 ≤ b.val) (h : (M.add_ru a b).IsFin) :
    (M.add_ru a b).val ≤ (1 + 2 * u) * (a.val + b.val) := by
  have hab := add_ru_isFin_args M h
  have h0 : 0 ≤ a.val + b.val := add_nonneg ha hb
  rw [add_ru_val M (by linarith [omegaMax_nonneg]) h]
  exact ru_add_le M (isFloat64Unbounded_val hab.1) (isFloat64Unbounded_val hab.2) h0

lemma sumExact_fst : (sumExact M a b).1 = M.add_rn a b := rfl
lemma prodExact_fst : (prodExact M a b).1 = M.mul_rn a b := rfl
lemma prodExact_snd : (prodExact M a b).2 = M.fma_rn a b (M.mul_rn a b).neg := rfl
lemma sumExact_isFin_of_snd (h : (sumExact M a b).2.IsFin) :
    a.IsFin ∧ b.IsFin ∧ (sumExact M a b).1.IsFin := by
  have h1 := add_rn_isFin_args M (show (M.add_rn _ _).IsFin from h)
  have h2 := sub_rn_isFin_args M h1.1
  have h3 := sub_rn_isFin_args M h2.2
  have h4 := sub_rn_isFin_args M h3.2
  have h5 := add_rn_isFin_args M h4.1
  exact ⟨h5.1, h5.2, h4.1⟩
lemma prodExact_isFin_of_snd (h : (prodExact M a b).2.IsFin) :
    a.IsFin ∧ b.IsFin ∧ (prodExact M a b).1.IsFin := by
  have h1 := fma_rn_isFin_args M (show (M.fma_rn _ _ _).IsFin from h)
  exact ⟨h1.1, h1.2.1, isFin_neg_iff.1 h1.2.2⟩

end

lemma one_sub_u_pow_pos (k : ℕ) : 0 < (1 - u) ^ k := pow_pos one_sub_u_pos k
lemma one_sub_u_pow_nonneg (k : ℕ) : 0 ≤ (1 - u) ^ k := (one_sub_u_pow_pos k).le
lemma one_sub_u_pow_le_one (k : ℕ) : (1 - u) ^ k ≤ 1 := pow_le_one₀ one_sub_u_nonneg one_sub_u_le_one
lemma one_sub_u_pow_anti {m n : ℕ} (h : m ≤ n) : (1 - u) ^ n ≤ (1 - u) ^ m :=
  pow_le_pow_of_le_one one_sub_u_nonneg one_sub_u_le_one h
lemma one_le_one_add_u_pow (k : ℕ) : 1 ≤ (1 + u) ^ k := one_le_pow₀ one_le_one_add_u
lemma bernoulli_one_sub_u (k : ℕ) : 1 - (k : ℝ) * u ≤ (1 - u) ^ k := by
  have h := one_add_mul_le_pow (a := -u) (by linarith [u_lt_one]) k
  simpa [sub_eq_add_neg, mul_neg] using h
lemma one_add_u_pow_le (k : ℕ) (hk : (k : ℝ) * u ≤ 1 / 2) : (1 + u) ^ k ≤ 1 + 2 * (k : ℝ) * u := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hm : (m : ℝ) * u ≤ 1 / 2 := by
      have : (m : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.le_succ m
      nlinarith [u_pos]
    have h1 : (1 + u) ^ (m + 1) ≤ (1 + 2 * (m : ℝ) * u) * (1 + u) := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right (ih hm) (by linarith [u_pos])
    push_cast at hk ⊢
    nlinarith [u_pos, hm]
lemma one_add_u_pow_le_two {k : ℕ} (hk : k ≤ 2 ^ 52) : (1 + u) ^ k ≤ 2 := by
  have h : (k : ℝ) * u ≤ 1 / 2 := by
    have h1 : (k : ℝ) ≤ (2 : ℝ) ^ 52 := by exact_mod_cast hk
    have h2 : (2 : ℝ) ^ 52 * u = 1 / 2 := by unfold u; norm_num
    exact h2 ▸ mul_le_mul_of_nonneg_right h1 u_nonneg
  linarith [one_add_u_pow_le k h]
lemma one_add_u_pow_sub_one_le (n : ℕ) (hn : (n : ℝ) * u < 1) :
    (1 + u) ^ n - 1 ≤ (n : ℝ) * u / (1 - (n : ℝ) * u) := by
  have key : ∀ k : ℕ, (k : ℝ) * u < 1 → (1 + u) ^ k * (1 - (k : ℝ) * u) ≤ 1 := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      intro hm
      push_cast at hm ⊢
      have hm' : (m : ℝ) * u < 1 := by nlinarith [u_pos]
      have h1 := ih hm'
      have h2 : (1 + u) * (1 - ((m : ℝ) + 1) * u) ≤ 1 - (m : ℝ) * u := by
        nlinarith [u_pos, mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sq_nonneg u), sq_nonneg u]
      calc (1 + u) ^ (m + 1) * (1 - ((m : ℝ) + 1) * u)
          = (1 + u) ^ m * ((1 + u) * (1 - ((m : ℝ) + 1) * u)) := by rw [pow_succ]; ring
        _ ≤ (1 + u) ^ m * (1 - (m : ℝ) * u) :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg one_add_u_pos.le _)
        _ ≤ 1 := h1
  have hd : 0 < 1 - (n : ℝ) * u := by linarith
  rw [le_div_iff₀ hd]
  nlinarith [key n hn]

def NonNegOrInf (x : Float64Val) : Prop := x ≠ .negInf ∧ (x.IsFin → 0 ≤ x.val)

lemma nonNegOrInf_of_fin {x : Float64Val} (hx : x.IsFin) (h : 0 ≤ x.val) : NonNegOrInf x :=
  ⟨by intro e; subst e; exact hx, fun _ => h⟩
lemma nonNegOrInf_zero : NonNegOrInf float64Zero := nonNegOrInf_of_fin trivial le_rfl
lemma nonNegOrInf_one : NonNegOrInf float64One := nonNegOrInf_of_fin trivial zero_le_one
lemma nonNegOrInf_abs (x : Float64Val) : NonNegOrInf x.abs := by
  cases x <;> simp [NonNegOrInf, Float64Val.abs, Float64Val.IsFin, Float64Val.val]

private lemma nni_rn (M : ArithModel) {x : ℝ} (hx : 0 ≤ x) : NonNegOrInf (roundRNVal M.rn M.rn_mem x) := by
  unfold roundRNVal
  split_ifs with h1 h2
  · exact ⟨by simp, fun _ => rn_nonneg M hx⟩
  · exact ⟨by simp, fun h => h.elim⟩
  · have h0 : x = 0 := le_antisymm (le_of_not_gt h2) hx
    subst h0; rw [rn_zero, abs_zero] at h1
    exact absurd omegaMax_nonneg h1
private lemma nni_ru (M : ArithModel) {x : ℝ} (hx : 0 ≤ x) : NonNegOrInf (roundRUVal M.ru M.ru_mem x) := by
  unfold roundRUVal
  split_ifs with h1 h2
  · exact ⟨by simp, fun _ => ru_nonneg M hx⟩
  · exact ⟨by simp, fun h => h.elim⟩
  · exact absurd (by rw [abs_of_nonneg (ru_nonneg M hx)]
                     exact M.ru_least _ _ isFloat64Unbounded_omegaMax (le_of_not_gt h2)) h1
private lemma nni_add (f : ℝ → Float64Val) (hf : ∀ x, 0 ≤ x → NonNegOrInf (f x)) {a b : Float64Val}
    (ha : NonNegOrInf a) (hb : NonNegOrInf b) : NonNegOrInf (ieeeAdd f a b) := by
  cases a with
  | finite x hx =>
    cases b with
    | finite y hy => exact hf _ (add_nonneg (ha.2 trivial) (hb.2 trivial))
    | posInf => simp [NonNegOrInf, ieeeAdd, Float64Val.IsFin]
    | negInf => exact absurd rfl hb.1
    | nan => simp [NonNegOrInf, ieeeAdd, Float64Val.IsFin]
  | posInf =>
    cases b with
    | finite _ _ => simp [NonNegOrInf, ieeeAdd, Float64Val.IsFin]
    | posInf => simp [NonNegOrInf, ieeeAdd, Float64Val.IsFin]
    | negInf => exact absurd rfl hb.1
    | nan => simp [NonNegOrInf, ieeeAdd, Float64Val.IsFin]
  | negInf => exact absurd rfl ha.1
  | nan => cases b <;> simp [NonNegOrInf, ieeeAdd, Float64Val.IsFin]
lemma nonNegOrInf_add_rn (M : ArithModel) {a b : Float64Val} (ha : NonNegOrInf a) (hb : NonNegOrInf b) :
    NonNegOrInf (M.add_rn a b) := by
  rw [M.add_rn_eq]; exact nni_add _ (fun _ h => nni_rn M h) ha hb
lemma nonNegOrInf_add_ru (M : ArithModel) {a b : Float64Val} (ha : NonNegOrInf a) (hb : NonNegOrInf b) :
    NonNegOrInf (M.add_ru a b) := by
  rw [M.add_ru_eq]; exact nni_add _ (fun _ h => nni_ru M h) ha hb

lemma foldl_add_rn_isFin_args (M : ArithModel) {α : Type*} (l : List α) (f : α → Float64Val)
    (init : Float64Val) (h : (l.foldl (fun s x => M.add_rn s (f x)) init).IsFin) :
    init.IsFin ∧ ∀ x ∈ l, (f x).IsFin := by
  induction l generalizing init with
  | nil => exact ⟨h, by simp⟩
  | cons y l ih =>
    obtain ⟨h1, h2⟩ := ih (M.add_rn init (f y)) h
    have h3 := add_rn_isFin_args M h1
    exact ⟨h3.1, by simpa using ⟨h3.2, h2⟩⟩
lemma foldl_add_ru_isFin_args (M : ArithModel) {α : Type*} (l : List α) (f : α → Float64Val)
    (init : Float64Val) (h : (l.foldl (fun s x => M.add_ru s (f x)) init).IsFin) :
    init.IsFin ∧ ∀ x ∈ l, (f x).IsFin := by
  induction l generalizing init with
  | nil => exact ⟨h, by simp⟩
  | cons y l ih =>
    obtain ⟨h1, h2⟩ := ih (M.add_ru init (f y)) h
    have h3 := add_ru_isFin_args M h1
    exact ⟨h3.1, by simpa using ⟨h3.2, h2⟩⟩

lemma foldl_add_rn_bounds (M : ArithModel) {α : Type*} (l : List α) (f : α → Float64Val)
    (init : Float64Val) (h : (l.foldl (fun s x => M.add_rn s (f x)) init).IsFin)
    (h0 : 0 ≤ init.val) (hf : ∀ x ∈ l, 0 ≤ (f x).val) :
    (1 - u) ^ l.length * (init.val + (l.map fun x => (f x).val).sum)
        ≤ (l.foldl (fun s x => M.add_rn s (f x)) init).val ∧
      (l.foldl (fun s x => M.add_rn s (f x)) init).val
        ≤ (1 + u) ^ l.length * (init.val + (l.map fun x => (f x).val).sum) := by
  induction l generalizing init with
  | nil => simp
  | cons y l ih =>
    have h1 := (foldl_add_rn_isFin_args M l f (M.add_rn init (f y)) h).1
    have hab := add_rn_isFin_args M h1
    have hy : 0 ≤ (f y).val := hf y (by simp)
    have hl : ∀ x ∈ l, 0 ≤ (f x).val := fun x hx => hf x (by simp [hx])
    have hsum : 0 ≤ (l.map fun x => (f x).val).sum :=
      List.sum_nonneg (fun r hr => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr; exact hl x hx)
    have hv := add_rn_val M h1
    have hlo := rn_add_ge M (isFloat64Unbounded_val hab.1) (isFloat64Unbounded_val hab.2)
      (add_nonneg h0 hy)
    have hhi := rn_add_le M (isFloat64Unbounded_val hab.1) (isFloat64Unbounded_val hab.2)
      (add_nonneg h0 hy)
    rw [← hv] at hlo hhi
    have hnn : 0 ≤ (M.add_rn init (f y)).val := by
      rw [hv]; exact rn_nonneg M (add_nonneg h0 hy)
    obtain ⟨iho, ihi⟩ := ih (M.add_rn init (f y)) h hnn hl
    simp only [List.foldl_cons, List.length_cons, List.map_cons, List.sum_cons, pow_succ, mul_assoc]
    constructor
    · refine le_trans (mul_le_mul_of_nonneg_left ?_ (one_sub_u_pow_nonneg _)) iho
      nlinarith [u_nonneg, mul_nonneg u_nonneg hsum]
    · refine le_trans ihi (mul_le_mul_of_nonneg_left ?_ (pow_nonneg one_add_u_pos.le _))
      nlinarith [u_nonneg, mul_nonneg u_nonneg hsum]

lemma foldl_add_ru_bounds (M : ArithModel) {α : Type*} (l : List α) (f : α → Float64Val)
    (init : Float64Val) (h : (l.foldl (fun s x => M.add_ru s (f x)) init).IsFin)
    (h0 : 0 ≤ init.val) (hf : ∀ x ∈ l, 0 ≤ (f x).val) :
    init.val + (l.map fun x => (f x).val).sum ≤ (l.foldl (fun s x => M.add_ru s (f x)) init).val ∧
      (l.foldl (fun s x => M.add_ru s (f x)) init).val
        ≤ (1 + 2 * u) ^ l.length * (init.val + (l.map fun x => (f x).val).sum) := by
  induction l generalizing init with
  | nil => simp
  | cons y l ih =>
    have h1 := (foldl_add_ru_isFin_args M l f (M.add_ru init (f y)) h).1
    have hy : 0 ≤ (f y).val := hf y (by simp)
    have hl : ∀ x ∈ l, 0 ≤ (f x).val := fun x hx => hf x (by simp [hx])
    have hsum : 0 ≤ (l.map fun x => (f x).val).sum :=
      List.sum_nonneg (fun r hr => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr; exact hl x hx)
    have hlo := le_add_ru_val M h1
    have hhi := add_ru_val_le M h0 hy h1
    have hnn : 0 ≤ (M.add_ru init (f y)).val := le_trans (add_nonneg h0 hy) hlo
    obtain ⟨iho, ihi⟩ := ih (M.add_ru init (f y)) h hnn hl
    have h2u : 0 ≤ 2 * u := by linarith [u_nonneg]
    simp only [List.foldl_cons, List.length_cons, List.map_cons, List.sum_cons, pow_succ, mul_assoc]
    constructor
    · linarith
    · refine le_trans ihi (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by linarith) _))
      nlinarith [mul_nonneg h2u hsum]

end NSOrbit.KitFloat
