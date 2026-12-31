import NSOrbit.Statements.RoundingBalls
import NSOrbit.Proofs.Rnd01Main

open NSOrbit

namespace NSOrbit

theorem rnd_18 : RND_18 := by
  intro M
  have h01 := rnd_01 M
  obtain ⟨⟨hmono, _, hfix, _⟩, _, _, hrel, hadd⟩ := h01
  have hu_pos : (0 : ℝ) < u := by
    unfold u
    positivity
  have hu_le : u ≤ 1 / 4 := by
    unfold u
    norm_num
  have hsecond : ∀ (r f y : ℝ) (hr : IsFloat64 r) (hf : IsFloat64 f) (hy : IsFloat64 y),
      0 ≤ r → 1 ≤ f →
      M.mul_rn (.finite r hr) (.finite f hf) = .finite y hy →
      r ≤ y := by
    intro r f y hr hf hy hr0 hf1 hmul
    rw [M.mul_rn_eq] at hmul
    simp only [ieeeMul, roundRNVal] at hmul
    split_ifs at hmul with h hpos
    · have hy_eq : M.rn (r * f) = y := by
        injection hmul
      rw [← hy_eq]
      calc r = M.rn r := (hfix r hr.1).symm
        _ ≤ M.rn (r * f) := hmono (by nlinarith)
  refine ⟨?_, hsecond⟩
  intro r₁ r₂ f y hr₁ hr₂ hf hy hr₁0 hr₂0 hf14 hmul
  rw [M.add_rn_eq, M.mul_rn_eq] at hmul
  have hf_pos : 0 < f := by linarith
  have hf_ne : f ≠ 0 := ne_of_gt hf_pos
  simp only [ieeeAdd, roundRNVal] at hmul
  split_ifs at hmul with hv hpos
  · simp only [ieeeMul, roundRNVal] at hmul
    split_ifs at hmul with hyb hypos
    · have hy_eq : M.rn (M.rn (r₁ + r₂) * f) = y := by
        injection hmul
      set s : ℝ := r₁ + r₂
      set v : ℝ := M.rn s
      have hs0 : 0 ≤ s := add_nonneg hr₁0 hr₂0
      by_cases hsmall : s ≤ (2 : ℝ) ^ (-1021 : ℤ)
      · have hzero := (hadd r₁ r₂ hr₁.1 hr₂.1).2.2.2.2 (by rwa [abs_of_nonneg hs0])
        have hv_eq : v = s := by linarith
        rw [← hy_eq, hv_eq]
        calc s = M.rn s := (hfix s (by rw [← hv_eq]; exact M.rn_mem s)).symm
          _ ≤ M.rn (s * f) := hmono (by nlinarith)
      · push Not at hsmall
        have hpow_half : (2 : ℝ) ^ (-1022 : ℤ) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-1021 : ℤ) := by
          rw [show (-1022 : ℤ) = -1 + (-1021) by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          norm_num
        have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-1021 : ℤ) := by positivity
        have hs_ge : (2 : ℝ) ^ (-1022 : ℤ) ≤ |s| := by
          rw [abs_of_nonneg hs0, hpow_half]
          linarith
        have hds := (hrel s).1 (Or.inl hs_ge)
        rw [abs_of_nonneg hs0] at hds
        have hv_lo : (1 - u) * s ≤ v := by
          have := (abs_le.mp hds).1
          linarith
        have hv_ge : (2 : ℝ) ^ (-1022 : ℤ) ≤ v := by
          rw [hpow_half]
          nlinarith
        have hvf_ge : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v * f| := by
          have hvf0 : 0 ≤ v * f := by nlinarith
          rw [abs_of_nonneg hvf0]
          nlinarith
        have hdy := (hrel (v * f)).1 (Or.inl hvf_ge)
        have hvf0 : 0 ≤ v * f := by nlinarith
        rw [abs_of_nonneg hvf0] at hdy
        have hy_lo : (1 - u) * (v * f) ≤ y := by
          rw [← hy_eq]
          have := (abs_le.mp hdy).1
          linarith
        have hfactor : 1 ≤ (1 - u) ^ 2 * (1 + 4 * u) := by
          have : (1 - u) ^ 2 * (1 + 4 * u) - 1 = u * (2 - 7 * u + 4 * u ^ 2) := by ring
          nlinarith [sq_nonneg u]
        have h1u : 0 ≤ 1 - u := by linarith
        calc s = 1 * s := (one_mul s).symm
          _ ≤ ((1 - u) ^ 2 * (1 + 4 * u)) * s := by nlinarith
          _ = (1 - u) * (((1 - u) * s) * (1 + 4 * u)) := by ring
          _ ≤ (1 - u) * (v * f) := by
            apply mul_le_mul_of_nonneg_left _ h1u
            exact mul_le_mul hv_lo hf14 (by linarith) (by nlinarith)
          _ ≤ y := hy_lo
  · simp [ieeeMul, hf_ne, hf_pos] at hmul
  · simp [ieeeMul, hf_ne, hf_pos] at hmul

end NSOrbit
