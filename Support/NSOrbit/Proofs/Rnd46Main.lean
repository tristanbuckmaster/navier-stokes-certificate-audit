import NSOrbit.Statements.Rnd1bA
import NSOrbit.Proofs.Rnd01Main

open NSOrbit

namespace NSOrbit.Rnd46Main

private lemma rn_add_nonneg_ge (M : ArithModel) {a b : ℝ}
    (ha : IsFloat64 a) (hb : IsFloat64 b) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) :
    (1 - u) * (a + b) ≤ M.rn (a + b) := by
  have h1 := rnd_01 M
  have h5 := (h1.2.2.2.2 a b ha.1 hb.1).2.2.1
  rw [abs_of_nonneg (by linarith : 0 ≤ a + b)] at h5
  have := (abs_le.mp h5).2
  linarith

private lemma rn_add_nonneg_exact_of_lt (M : ArithModel) {a b : ℝ}
    (ha : IsFloat64 a) (hb : IsFloat64 b) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hlt : a + b < (2 : ℝ) ^ (-1021 : ℤ)) :
    M.rn (a + b) = a + b := by
  have h1 := rnd_01 M
  have hd := (h1.2.2.2.2 a b ha.1 hb.1).2.2.2.2 (by rw [abs_of_nonneg (by linarith)]; linarith)
  linarith

end NSOrbit.Rnd46Main

namespace NSOrbit

theorem rnd_46 : RND_46 := by
  intro M a x hvalid hfin
  unfold Rnd1b.upperEnd at hfin ⊢
  set s0 := M.add_rn (fmaxZero a.hi) a.lo.abs
  set s1 := M.add_rn s0 a.rad
  rw [M.mul_rn_eq] at hfin ⊢

  have ⟨s1v, hs1, hs1_eq⟩ : ∃ v hv, s1 = .finite v hv := by
    unfold float64OneAddPow2Neg50 at hfin
    cases hs1' : s1 with
    | finite v hv => exact ⟨v, hv, rfl⟩
    | posInf => simp [hs1', ieeeMul] at hfin; split_ifs at hfin <;> simp [Float64Val.IsFin] at hfin
    | negInf => simp [hs1', ieeeMul] at hfin; split_ifs at hfin <;> simp [Float64Val.IsFin] at hfin
    | nan => simp [hs1', ieeeMul, Float64Val.IsFin] at hfin

  have ⟨s0v, hs0, r, hr, hs0_eq, hr_eq, hs1v_eq⟩ :
      ∃ s0v hs0 r hr, s0 = .finite s0v hs0 ∧ a.rad = .finite r hr ∧ s1v = M.rn (s0v + r) := by
    have hadd : (M.add_rn s0 a.rad).IsFin := by
      change s1.IsFin; rw [hs1_eq]; trivial
    rw [M.add_rn_eq] at hadd
    have hs1_def : M.add_rn s0 a.rad = .finite s1v hs1 := hs1_eq
    rw [M.add_rn_eq] at hs1_def
    cases hs0' : s0 <;> cases hr' : a.rad <;> simp [hs0', hr', ieeeAdd, Float64Val.IsFin] at hadd hs1_def
    rename_i s0v hs0 r hr
    refine ⟨s0v, hs0, r, hr, rfl, rfl, ?_⟩
    unfold roundRNVal at hs1_def
    split_ifs at hs1_def with hof
    · injection hs1_def with h
      exact h.symm

  have ⟨h0v, hh0, l0v, hl0, hh0_eq, hl0_eq, hs0v_eq⟩ :
      ∃ h0v hh0 l0v hl0, fmaxZero a.hi = .finite h0v hh0 ∧ a.lo.abs = .finite l0v hl0 ∧
        s0v = M.rn (h0v + l0v) := by
    have hs0_def : M.add_rn (fmaxZero a.hi) a.lo.abs = .finite s0v hs0 := hs0_eq
    rw [M.add_rn_eq] at hs0_def
    cases hh0' : fmaxZero a.hi <;> cases hl0' : a.lo.abs <;>
      simp [hh0', hl0', ieeeAdd, Float64Val.IsFin] at hs0_def
    rename_i h0v hh0 l0v hl0
    refine ⟨h0v, hh0, l0v, hl0, rfl, rfl, ?_⟩
    unfold roundRNVal at hs0_def
    split_ifs at hs0_def with hof
    · injection hs0_def with h
      exact h.symm

  have ⟨l, hl, hl_eq, hl0v_eq⟩ : ∃ l hl, a.lo = .finite l hl ∧ l0v = |l| := by
    cases hlo' : a.lo <;> simp [hlo', Float64Val.abs] at hl0_eq
    rename_i l hl
    exact ⟨l, hl, rfl, hl0_eq.symm⟩

  have hr0 : 0 ≤ r := by
    unfold ValidRealBall at hvalid; rw [hr_eq] at hvalid; exact hvalid.1
  have hl0v0 : 0 ≤ l0v := by rw [hl0v_eq]; exact abs_nonneg l
  have ⟨hh0v0, hx_le_G⟩ : 0 ≤ h0v ∧ x ≤ h0v + l0v + r := by
    unfold ValidRealBall at hvalid
    rw [hr_eq, hl_eq] at hvalid
    cases hhi' : a.hi <;> simp [hhi', fmaxZero, fmaxNaN, float64Zero] at hh0_eq hvalid
    ·
      rename_i h hh
      have hh0_val : h0v = max h 0 := by
        split_ifs at hh0_eq with hle
        · rw [show h0v = 0 by injection hh0_eq with h; exact h.symm]; symm; exact max_eq_right hle
        · rw [show h0v = h by injection hh0_eq with h; exact h.symm]; symm; exact max_eq_left (le_of_not_ge hle)
      refine ⟨by rw [hh0_val]; exact le_max_right h 0, ?_⟩
      have hdist : |x - (h + l)| ≤ r := hvalid.2.2
      have h1 : x ≤ h + l + r := by linarith [(abs_le.mp hdist).2]
      have h2 : h ≤ max h 0 := le_max_left h 0
      have h3 : l ≤ |l| := le_abs_self l
      linarith
    ·
      have hh0_val : h0v = 0 := hh0_eq.symm
      refine ⟨by linarith, ?_⟩
      have h1 : x ≤ r := hvalid.2
      linarith

  have hv_eq : (ieeeMul (roundRNVal M.rn M.rn_mem) s1 float64OneAddPow2Neg50).val =
      M.rn (s1v * (1 + (2 : ℝ) ^ (-50 : ℤ))) := by
    rw [hs1_eq] at hfin ⊢
    unfold float64OneAddPow2Neg50 at hfin ⊢
    simp [ieeeMul, roundRNVal, Float64Val.val] at hfin ⊢
    split_ifs at hfin ⊢ with hof
    · simp [Float64Val.val]
    · simp [Float64Val.IsFin] at hfin
    · simp [Float64Val.IsFin] at hfin
  rw [hv_eq]
  set G := h0v + l0v + r
  have hG0 : 0 ≤ G := by linarith
  have h1 := rnd_01 M
  by_cases hGlt : G < (2 : ℝ) ^ (-1021 : ℤ)
  ·
    have hs0_exact : s0v = h0v + l0v := by
      rw [hs0v_eq]
      exact Rnd46Main.rn_add_nonneg_exact_of_lt M hh0 hl0 hh0v0 hl0v0 (by linarith)
    have hs1_exact : s1v = G := by
      rw [hs1v_eq, hs0_exact]
      exact Rnd46Main.rn_add_nonneg_exact_of_lt M
        (by rw [← hs0_exact]; exact hs0) hr (by linarith) hr0 hGlt
    rw [hs1_exact]
    have hG_exact : IsFloat64Unbounded G := by
      rw [← hs1_exact]; exact hs1.1
    have hmul_ge : G ≤ G * (1 + (2 : ℝ) ^ (-50 : ℤ)) := by
      have : (0 : ℝ) ≤ (2 : ℝ) ^ (-50 : ℤ) := by positivity
      nlinarith
    have hmono : M.rn G ≤ M.rn (G * (1 + (2 : ℝ) ^ (-50 : ℤ))) := h1.1.1 hmul_ge
    rw [h1.1.2.2.1 G hG_exact] at hmono
    linarith
  ·
    push Not at hGlt
    have hu_pos : 0 ≤ u := by unfold u; positivity
    have h1mu : 0 ≤ 1 - u := by unfold u; norm_num
    have hs0_ge : (1 - u) * (h0v + l0v) ≤ s0v := by
      rw [hs0v_eq]
      exact Rnd46Main.rn_add_nonneg_ge M hh0 hl0 hh0v0 hl0v0
    have hs0v0 : 0 ≤ s0v := by nlinarith
    have hs1_ge : (1 - u) * (s0v + r) ≤ s1v := by
      rw [hs1v_eq]
      exact Rnd46Main.rn_add_nonneg_ge M hs0 hr hs0v0 hr0
    have hs1_ge_G : (1 - u) ^ 2 * G ≤ s1v := calc
      (1 - u) ^ 2 * G = (1 - u) * ((1 - u) * (h0v + l0v) + (1 - u) * r) := by ring
      _ ≤ (1 - u) * (s0v + r) := by
          apply mul_le_mul_of_nonneg_left _ h1mu
          linarith [mul_le_of_le_one_left hr0 (by linarith : 1 - u ≤ 1)]
      _ ≤ s1v := hs1_ge
    have hmul_ge_pow : (2 : ℝ) ^ (-1022 : ℤ) ≤ s1v * (1 + (2 : ℝ) ^ (-50 : ℤ)) := by
      have hfactor : (1 : ℝ) / 2 ≤ (1 - u) ^ 2 * (1 + (2 : ℝ) ^ (-50 : ℤ)) := by
        unfold u; norm_num
      have hpow : (2 : ℝ) ^ (-1022 : ℤ) = (1 : ℝ) / 2 * (2 : ℝ) ^ (-1021 : ℤ) := by
        rw [show (-1022 : ℤ) = -1 + (-1021) by ring, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        norm_num
      have hGpow : 0 ≤ (2 : ℝ) ^ (-1021 : ℤ) := by positivity
      calc (2 : ℝ) ^ (-1022 : ℤ)
          = (1 : ℝ) / 2 * (2 : ℝ) ^ (-1021 : ℤ) := hpow
        _ ≤ (1 : ℝ) / 2 * G := by nlinarith
        _ ≤ (1 - u) ^ 2 * (1 + (2 : ℝ) ^ (-50 : ℤ)) * G := by nlinarith
        _ = (1 - u) ^ 2 * G * (1 + (2 : ℝ) ^ (-50 : ℤ)) := by ring
        _ ≤ s1v * (1 + (2 : ℝ) ^ (-50 : ℤ)) := by
            apply mul_le_mul_of_nonneg_right hs1_ge_G (by positivity)
    have hprod_nn : 0 ≤ s1v * (1 + (2 : ℝ) ^ (-50 : ℤ)) :=
      le_trans (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-1022 : ℤ)) hmul_ge_pow
    have hv_ge : (1 - u) * (s1v * (1 + (2 : ℝ) ^ (-50 : ℤ))) ≤
        M.rn (s1v * (1 + (2 : ℝ) ^ (-50 : ℤ))) := by
      have hab : |M.rn (s1v * (1 + (2 : ℝ) ^ (-50 : ℤ))) - (s1v * (1 + (2 : ℝ) ^ (-50 : ℤ)))| ≤
          u * |s1v * (1 + (2 : ℝ) ^ (-50 : ℤ))| :=
        (h1.2.2.2.1 (s1v * (1 + (2 : ℝ) ^ (-50 : ℤ)))).1
          (Or.inl (by rwa [abs_of_nonneg hprod_nn]))
      rw [abs_of_nonneg hprod_nn] at hab
      linarith [(abs_le.mp hab).1]
    have hfactor : (1 : ℝ) ≤ (1 - u) ^ 3 * (1 + (2 : ℝ) ^ (-50 : ℤ)) := by
      unfold u; norm_num
    calc x ≤ G := hx_le_G
      _ ≤ (1 - u) ^ 3 * (1 + (2 : ℝ) ^ (-50 : ℤ)) * G := by nlinarith
      _ = (1 - u) * ((1 - u) ^ 2 * G * (1 + (2 : ℝ) ^ (-50 : ℤ))) := by ring
      _ ≤ (1 - u) * (s1v * (1 + (2 : ℝ) ^ (-50 : ℤ))) := by
          apply mul_le_mul_of_nonneg_left _ h1mu
          apply mul_le_mul_of_nonneg_right hs1_ge_G (by positivity)
      _ ≤ M.rn (s1v * (1 + (2 : ℝ) ^ (-50 : ℤ))) := hv_ge

end NSOrbit
