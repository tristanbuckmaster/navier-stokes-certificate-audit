import NSOrbit.Statements.ArithModel

namespace NSOrbit.Rnd01Main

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

end NSOrbit.Rnd01Main

namespace NSOrbit

theorem rnd_01 : RND_01 := by
  intro M
  refine ⟨⟨Rnd01Main.rn_mono M, Rnd01Main.rn_neg M,
      fun f hf => Rnd01Main.rn_id M hf, M.rn_nearest⟩,
    fun k m hk hb => Rnd01Main.isFloat64Unbounded_of_mul_zpow k m hk hb,
    fun j x hj hx => Rnd01Main.rn_part_c M j x hj hx,
    fun x => Rnd01Main.rn_part_d M x,
    fun a b ha hb => Rnd01Main.rn_part_e M a b ha hb⟩

end NSOrbit
