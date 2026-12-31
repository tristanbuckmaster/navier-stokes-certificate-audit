import NSOrbit.Statements.ArithModel

namespace NSOrbit.Rnd07Main

private lemma sizeCond_part_a {h l r : ℝ} (hS : SizeCond h l r) :
    |l| ≤ (2 - u) * u * |h| := by
  rcases hS with ⟨_, _, _, _, hcase | ⟨g, m, M, hg, hm, hheq, hleq, hM, _⟩⟩
  · have hu : 0 ≤ u := by unfold u; positivity
    have hu1 : u ≤ 1 := by unfold u; norm_num
    nlinarith [mul_nonneg hu (abs_nonneg h)]
  · have hpos : (0 : ℝ) < (2 : ℝ) ^ g * etaMin := by unfold etaMin; positivity
    rw [hheq, hleq]
    have key : (m : ℝ) ≤ (2 - u) * u * (M : ℝ) := by
      unfold u
      have hcast : ((m : ℤ) * (2 : ℤ) ^ 106 : ℤ) ≤ ((2 : ℤ) ^ 54 - 1) * M := by
        by_cases hm1 : m = 1
        · subst hm1
          have hM1 : (2 : ℤ) ^ 52 + 1 ≤ M := by
            have := le_trans (by norm_num : (2 : ℤ) ^ 52 + 1 ≤ max (2 * 1 - 2) 1 * (2 : ℤ) ^ 52 + 1) hM
            exact this
          nlinarith
        · by_cases hm2 : m = 2
          · subst hm2
            have hM2 : (2 : ℤ) ^ 53 + 1 ≤ M := by
              have := le_trans (by norm_num : (2 : ℤ) ^ 53 + 1 ≤ max (2 * 2 - 2) 1 * (2 : ℤ) ^ 52 + 1) hM
              exact this
            nlinarith
          · have hm3 : 3 ≤ m := by omega
            have hmax : (2 * m - 2 : ℤ) ≤ max (2 * m - 2) 1 := le_max_left _ _
            have hM3 : (2 * m - 2) * (2 : ℤ) ^ 52 + 1 ≤ M := by nlinarith
            nlinarith
      have hcastR : (m : ℝ) * (2 : ℝ) ^ (106 : ℕ) ≤ ((2 : ℝ) ^ (54 : ℕ) - 1) * (M : ℝ) := by
        exact_mod_cast hcast
      have h2 : (2 - (2 : ℝ) ^ (-53 : ℤ)) * (2 : ℝ) ^ (-53 : ℤ) =
          ((2 : ℝ) ^ (54 : ℕ) - 1) / (2 : ℝ) ^ (106 : ℕ) := by norm_num
      rw [h2]
      have hden : (0 : ℝ) < (2 : ℝ) ^ (106 : ℕ) := by positivity
      rw [div_mul_eq_mul_div, le_div_iff₀ hden]
      linarith
    calc (m : ℝ) * (2 : ℝ) ^ g * etaMin
        = (m : ℝ) * ((2 : ℝ) ^ g * etaMin) := by ring
      _ ≤ ((2 - u) * u * (M : ℝ)) * ((2 : ℝ) ^ g * etaMin) :=
          mul_le_mul_of_nonneg_right key hpos.le
      _ = (2 - u) * u * ((M : ℝ) * (2 : ℝ) ^ g * etaMin) := by ring

private lemma sizeCond_part_b {h l r : ℝ} (hS : SizeCond h l r) :
    |l| - u * |h| ≤ (2 : ℝ) ^ (-74 : ℤ) * r := by
  rcases hS with ⟨_, _, _, hr, hcase | ⟨g, m, M, _, hm, hheq, hleq, hM, hrbound⟩⟩
  · have : 0 ≤ (2 : ℝ) ^ (-74 : ℤ) * r := by positivity
    linarith
  · rw [hheq, hleq]
    have hMge : (m - 1 : ℤ) * (2 : ℤ) ^ 53 ≤ M := by
      have h1 : (2 * m - 2 : ℤ) ≤ max (2 * m - 2) 1 := le_max_left _ _
      nlinarith
    have hMgeR : ((m : ℝ) - 1) * (2 : ℝ) ^ (53 : ℕ) ≤ (M : ℝ) := by exact_mod_cast hMge
    have hsub : (m : ℝ) - u * (M : ℝ) ≤ 1 := by
      unfold u
      have huM : ((m : ℝ) - 1) ≤ (2 : ℝ) ^ (-53 : ℤ) * (M : ℝ) := by
        have hpos53 : (0 : ℝ) < (2 : ℝ) ^ (53 : ℕ) := by positivity
        have heq : (2 : ℝ) ^ (-53 : ℤ) = ((2 : ℝ) ^ (53 : ℕ))⁻¹ := by norm_num
        rw [heq, inv_mul_eq_div, le_div_iff₀ hpos53]
        exact hMgeR
      linarith
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ g * etaMin := by unfold etaMin; positivity
    have heta : etaMin = (2 : ℝ) ^ (-74 : ℤ) * (2 : ℝ) ^ (-1000 : ℤ) := by
      unfold etaMin
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num
    calc (m : ℝ) * (2 : ℝ) ^ g * etaMin - u * ((M : ℝ) * (2 : ℝ) ^ g * etaMin)
        = ((m : ℝ) - u * (M : ℝ)) * ((2 : ℝ) ^ g * etaMin) := by ring
      _ ≤ 1 * ((2 : ℝ) ^ g * etaMin) := mul_le_mul_of_nonneg_right hsub hpos
      _ = (2 : ℝ) ^ (-74 : ℤ) * ((2 : ℝ) ^ g * (2 : ℝ) ^ (-1000 : ℤ)) := by rw [heta]; ring
      _ ≤ (2 : ℝ) ^ (-74 : ℤ) * r := mul_le_mul_of_nonneg_left hrbound (by positivity)

private lemma sizeCond_part_c {h l r : ℝ} (hS : SizeCond h l r) (hh : h = 0) : l = 0 := by
  rcases hS with ⟨_, _, _, _, hcase | ⟨g, m, M, _, hm, hheq, _, hM, _⟩⟩
  · subst hh
    simp only [abs_zero, mul_zero, abs_nonpos_iff] at hcase
    exact hcase
  · have hMpos : (0 : ℤ) < M := by
      have : (1 : ℤ) ≤ max (2 * m - 2) 1 := le_max_right _ _
      nlinarith
    have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
    have hpos : (0 : ℝ) < (M : ℝ) * (2 : ℝ) ^ g * etaMin := by unfold etaMin; positivity
    rw [hh, abs_zero] at hheq
    linarith

private lemma sizeExcess_mul_abs_le {h l r : ℝ} (hS : SizeCond h l r) :
    sizeExcess h l * |h| ≤ (2 : ℝ) ^ (-21 : ℤ) * r := by
  have hr : 0 ≤ r := hS.2.2.2.1
  by_cases hh : h = 0
  · subst hh
    simp only [abs_zero, mul_zero]
    positivity
  · unfold sizeExcess sizeAlpha
    rw [if_neg hh]
    have hu : (0 : ℝ) < u := by unfold u; positivity
    have habs : 0 < |h| := abs_pos.mpr hh
    have h1 : max (|l| / (u * |h|) - 1) 0 * |h| = max (|l| - u * |h|) 0 / u := by
      rcases le_or_gt (|l| / (u * |h|) - 1) 0 with hle | hgt
      · rw [max_eq_right hle, zero_mul]
        have hle' : |l| - u * |h| ≤ 0 := by
          have : |l| / (u * |h|) ≤ 1 := by linarith
          have := (div_le_one (mul_pos hu habs)).mp this
          linarith
        rw [max_eq_right hle', zero_div]
      · rw [max_eq_left hgt.le]
        have hge' : 0 ≤ |l| - u * |h| := by
          have : 1 ≤ |l| / (u * |h|) := by linarith
          have := (one_le_div (mul_pos hu habs)).mp this
          linarith
        rw [max_eq_left hge']
        field_simp
    rw [h1]
    have hb := sizeCond_part_b hS
    have hmax : max (|l| - u * |h|) 0 ≤ (2 : ℝ) ^ (-74 : ℤ) * r :=
      max_le hb (by positivity)
    calc max (|l| - u * |h|) 0 / u
        ≤ ((2 : ℝ) ^ (-74 : ℤ) * r) / u := div_le_div_of_nonneg_right hmax hu.le
      _ = (2 : ℝ) ^ (-21 : ℤ) * r := by unfold u; norm_num; ring

end NSOrbit.Rnd07Main

namespace NSOrbit

theorem rnd_07 : RND_07 := by
  constructor
  · intro h l r hS
    refine ⟨Rnd07Main.sizeCond_part_a hS, Rnd07Main.sizeCond_part_b hS,
      Rnd07Main.sizeCond_part_c hS, ?_, ?_⟩
    · intro r' hr' hle
      rcases hS with ⟨hh, hl, _, hr, hcase | ⟨g, m, M, hg, hm, hheq, hleq, hM, hrbound⟩⟩
      · exact ⟨hh, hl, hr', le_trans hr hle, Or.inl hcase⟩
      · exact ⟨hh, hl, hr', le_trans hr hle, Or.inr ⟨g, m, M, hg, hm, hheq, hleq, hM, le_trans hrbound hle⟩⟩
    · rcases hS with ⟨hh, hl, hr_f, hr, hdisj⟩
      have hneg_f : ∀ {x : ℝ}, IsFloat64 x → IsFloat64 (-x) := by
        intro x ⟨⟨M, e, hM, he, hx⟩, hle⟩
        refine ⟨⟨-M, e, by simpa using hM, he, by simp [hx]⟩, by simpa using hle⟩
      refine ⟨hneg_f hh, hneg_f hl, hr_f, hr, ?_⟩
      simpa [abs_neg] using hdisj
  · intro h₁ l₁ h₂ l₂ ra hS₁ hS₂
    refine ⟨?_, ?_, ?_⟩
    · unfold complexExcess
      have h1 := Rnd07Main.sizeExcess_mul_abs_le hS₁
      have h2 := Rnd07Main.sizeExcess_mul_abs_le hS₂
      have heq : (2 : ℝ) ^ (-21 : ℤ) * ra + (2 : ℝ) ^ (-21 : ℤ) * ra = (2 : ℝ) ^ (-20 : ℤ) * ra := by
        norm_num; ring
      linarith
    · calc ‖(⟨h₁ + l₁, h₂ + l₂⟩ : ℂ)‖
          ≤ |h₁ + l₁| + |h₂ + l₂| := Complex.norm_le_abs_re_add_abs_im _
        _ ≤ (|h₁| + |l₁|) + (|h₂| + |l₂|) := add_le_add (abs_add_le h₁ l₁) (abs_add_le h₂ l₂)
    · unfold complexMagExact
      have ha₁ := Rnd07Main.sizeCond_part_a hS₁
      have ha₂ := Rnd07Main.sizeCond_part_a hS₂
      linarith

end NSOrbit
