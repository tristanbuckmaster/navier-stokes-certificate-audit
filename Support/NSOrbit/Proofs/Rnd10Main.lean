import NSOrbit.Statements.RoundingBalls
import NSOrbit.Proofs.Rnd01Main
import NSOrbit.Proofs.Rnd05Main

namespace NSOrbit.Rnd10Main

private lemma abs_ge_etaMin_of_ne_zero {f : ℝ} (hf : IsFloat64Unbounded f) (hne : f ≠ 0) :
    etaMin ≤ |f| := by
  rcases hf with ⟨M, e, _, he, rfl⟩
  have hMne : M ≠ 0 := by
    intro h0; subst h0; simp at hne
  have hM1 : (1 : ℝ) ≤ |(M : ℝ)| := by
    exact_mod_cast Int.one_le_abs hMne
  rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) e)]
  unfold etaMin
  calc (2 : ℝ) ^ (-1074 : ℤ)
      = 1 * (2 : ℝ) ^ (-1074 : ℤ) := by ring
    _ ≤ |(M : ℝ)| * (2 : ℝ) ^ e :=
        mul_le_mul hM1 (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he)
          (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) (abs_nonneg _)

private lemma abs_ge_two_etaMin_of_even_ne_zero {f : ℝ} (hf : IsEvenFloat64Unbounded f)
    (hne : f ≠ 0) : 2 * etaMin ≤ |f| := by
  rcases hf with rfl | ⟨M, e, hEven, _, he, _, rfl⟩
  · exact (hne rfl).elim
  · rcases hEven with ⟨k, rfl⟩
    have hk : k ≠ 0 := by
      intro h0; subst h0; simp at hne
    have hM2 : (2 : ℝ) ≤ |((k + k : ℤ) : ℝ)| := by
      have : (2 : ℤ) ≤ |k + k| := by
        have h1 := Int.one_le_abs hk
        rw [show k + k = 2 * k by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)]
        omega
      exact_mod_cast this
    rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) e)]
    unfold etaMin
    calc 2 * (2 : ℝ) ^ (-1074 : ℤ)
        ≤ |((k + k : ℤ) : ℝ)| * (2 : ℝ) ^ e :=
          mul_le_mul hM2 (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he)
            (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) (abs_nonneg _)

private lemma isFloat64Unbounded_zero : IsFloat64Unbounded 0 :=
  ⟨0, -1074, by norm_num, le_rfl, by norm_num⟩

private lemma rn_eq_zero_of_abs_le_half_etaMin (M : ArithModel) {x : ℝ}
    (hx : |x| ≤ etaMin / 2) : M.rn x = 0 := by
  by_contra hne
  have h0_mem : IsFloat64Unbounded 0 := isFloat64Unbounded_zero
  have hf_mem : IsFloat64Unbounded (M.rn x) := M.rn_mem x
  have hnear : |M.rn x - x| ≤ |0 - x| := M.rn_nearest x 0 h0_mem
  have hge_eta : etaMin ≤ |M.rn x| := abs_ge_etaMin_of_ne_zero hf_mem hne
  have htri : |M.rn x| - |x| ≤ |M.rn x - x| := abs_sub_abs_le_abs_sub _ _
  have h0x : |0 - x| = |x| := by simp
  have heq : |0 - x| = |M.rn x - x| := by linarith
  have heven : IsEvenFloat64Unbounded (M.rn x) := M.rn_tie_even x 0 h0_mem heq (Ne.symm hne)
  have hge2 : 2 * etaMin ≤ |M.rn x| := abs_ge_two_etaMin_of_even_ne_zero heven hne
  have heta_pos : 0 < etaMin := by unfold etaMin; positivity
  linarith

private lemma roundRNVal_eq_finite {rn : ℝ → ℝ} {hrn : ∀ x, IsFloat64Unbounded (rn x)}
    {x y : ℝ} {hy : IsFloat64 y} (h : roundRNVal rn hrn x = .finite y hy) :
    y = rn x := by
  unfold roundRNVal at h
  split_ifs at h with h1 h2
  · cases h; rfl

private lemma ieeeMul_eq_finite {f : ℝ → Float64Val} {a b : Float64Val}
    {y : ℝ} {hy : IsFloat64 y} (h : ieeeMul f a b = .finite y hy) :
    ∃ (av : ℝ) (ha : IsFloat64 av) (bv : ℝ) (hb : IsFloat64 bv),
      a = .finite av ha ∧ b = .finite bv hb ∧ f (av * bv) = .finite y hy := by
  cases a with
  | finite av ha =>
    cases b with
    | finite bv hb => exact ⟨av, ha, bv, hb, rfl, rfl, h⟩
    | posInf => simp [ieeeMul] at h; split_ifs at h
    | negInf => simp [ieeeMul] at h; split_ifs at h
    | nan => simp [ieeeMul] at h
  | posInf =>
    cases b with
    | finite bv hb => simp [ieeeMul] at h; split_ifs at h
    | posInf => simp [ieeeMul] at h
    | negInf => simp [ieeeMul] at h
    | nan => simp [ieeeMul] at h
  | negInf =>
    cases b with
    | finite bv hb => simp [ieeeMul] at h; split_ifs at h
    | posInf => simp [ieeeMul] at h
    | negInf => simp [ieeeMul] at h
    | nan => simp [ieeeMul] at h
  | nan => simp [ieeeMul] at h

private lemma ieeeFma_eq_finite {f : ℝ → Float64Val} {a b c : Float64Val}
    {y : ℝ} {hy : IsFloat64 y} (h : ieeeFma f a b c = .finite y hy) :
    ∃ (av : ℝ) (ha : IsFloat64 av) (bv : ℝ) (hb : IsFloat64 bv)
      (cv : ℝ) (hc : IsFloat64 cv),
      a = .finite av ha ∧ b = .finite bv hb ∧ c = .finite cv hc ∧
      f (av * bv + cv) = .finite y hy := by
  cases a with
  | finite av ha =>
    cases b with
    | finite bv hb =>
      cases c with
      | finite cv hc => exact ⟨av, ha, bv, hb, cv, hc, rfl, rfl, rfl, h⟩
      | posInf => simp [ieeeFma] at h
      | negInf => simp [ieeeFma] at h
      | nan => simp [ieeeFma] at h
    | posInf =>
      simp only [ieeeFma, ieeeMul, ieeeAdd] at h
      split_ifs at h <;> cases c <;> simp at h
    | negInf =>
      simp only [ieeeFma, ieeeMul, ieeeAdd] at h
      split_ifs at h <;> cases c <;> simp at h
    | nan => simp [ieeeFma] at h
  | posInf =>
    cases b with
    | finite bv hb =>
      simp only [ieeeFma, ieeeMul, ieeeAdd] at h
      split_ifs at h <;> cases c <;> simp at h
    | posInf => cases c <;> simp [ieeeFma, ieeeMul, ieeeAdd] at h
    | negInf => cases c <;> simp [ieeeFma, ieeeMul, ieeeAdd] at h
    | nan => simp [ieeeFma] at h
  | negInf =>
    cases b with
    | finite bv hb =>
      simp only [ieeeFma, ieeeMul, ieeeAdd] at h
      split_ifs at h <;> cases c <;> simp at h
    | posInf => cases c <;> simp [ieeeFma, ieeeMul, ieeeAdd] at h
    | negInf => cases c <;> simp [ieeeFma, ieeeMul, ieeeAdd] at h
    | nan => simp [ieeeFma] at h
  | nan => simp [ieeeFma] at h

end NSOrbit.Rnd10Main

namespace NSOrbit

theorem rnd_10 : RND_10 := by
  intro M ah al bh bl al0 be0 p hp e he hpair hal0 hbe0 hal_bd hbl_bd
  simp only [pairProd, Prod.mk.injEq] at hpair
  rcases hpair with ⟨htop, he_eq⟩
  rw [M.mul_rn_eq] at htop
  obtain ⟨ahv, hah, bhv, hbh, rfl, rfl, htop_f⟩ := Rnd10Main.ieeeMul_eq_finite htop
  have hp_eq : p = M.rn (ahv * bhv) := Rnd10Main.roundRNVal_eq_finite htop_f
  rw [M.fma_rn_eq] at he_eq
  obtain ⟨ahv', _, blv, hbl, f2, hf2, h_ah_eq, rfl, hcross_eq, he_f⟩ :=
    Rnd10Main.ieeeFma_eq_finite he_eq
  cases h_ah_eq
  have he_val : e = M.rn (ahv * blv + f2) := Rnd10Main.roundRNVal_eq_finite he_f
  rw [M.fma_rn_eq] at hcross_eq
  obtain ⟨alv, hal, bhv', _, f1, hf1, rfl, h_bh_eq, herr_eq, hcross_f⟩ :=
    Rnd10Main.ieeeFma_eq_finite hcross_eq
  cases h_bh_eq
  have hf2_val : f2 = M.rn (alv * bhv + f1) := Rnd10Main.roundRNVal_eq_finite hcross_f
  rw [M.fma_rn_eq] at herr_eq
  obtain ⟨ahv'', _, bhv'', _, np, _, h_ah_eq2, h_bh_eq2, hneg_eq, herr_f⟩ :=
    Rnd10Main.ieeeFma_eq_finite herr_eq
  cases h_ah_eq2; cases h_bh_eq2
  have hnp_eq : np = -p := by
    rw [M.mul_rn_eq, htop] at hneg_eq
    simp [Float64Val.neg] at hneg_eq
    exact hneg_eq.symm
  subst hnp_eq
  have hf1_val : f1 = M.rn (ahv * bhv - p) := by
    simpa [sub_eq_add_neg] using Rnd10Main.roundRNVal_eq_finite herr_f
  refine ⟨ahv, hah, alv, hal, bhv, hbh, blv, hbl, rfl, rfl, rfl, rfl, ?_⟩
  dsimp only
  set Q : ℝ := |ahv * bhv|
  have hQ_nn : 0 ≤ Q := abs_nonneg _
  have hu_pos : 0 < u := by unfold u; positivity
  have hu_nn : 0 ≤ u := hu_pos.le
  have hu_le : u ≤ (2 : ℝ) ^ (-53 : ℤ) := le_rfl
  have heta_pos : 0 < etaMin := by unfold etaMin; positivity
  have heta_nn : 0 ≤ etaMin := heta_pos.le
  have hal0_nn : 0 ≤ al0 := hal0.1
  have hal0_le : al0 ≤ 2 := hal0.2
  have hbe0_nn : 0 ≤ be0 := hbe0.1
  have hbe0_le : be0 ≤ 2 := hbe0.2
  have hal_le : |alv| ≤ al0 * u * |ahv| := hal_bd ahv hah alv hal rfl rfl
  have hbl_le : |blv| ≤ be0 * u * |bhv| := hbl_bd bhv hbh blv hbl rfl rfl
  have habh_le : |alv * bhv| ≤ al0 * u * Q := by
    rw [abs_mul]
    calc |alv| * |bhv|
        ≤ (al0 * u * |ahv|) * |bhv| := mul_le_mul_of_nonneg_right hal_le (abs_nonneg _)
      _ = al0 * u * (|ahv| * |bhv|) := by ring
      _ = al0 * u * Q := by rw [← abs_mul]
  have habv_le : |ahv * blv| ≤ be0 * u * Q := by
    rw [abs_mul]
    calc |ahv| * |blv|
        ≤ |ahv| * (be0 * u * |bhv|) := mul_le_mul_of_nonneg_left hbl_le (abs_nonneg _)
      _ = be0 * u * (|ahv| * |bhv|) := by ring
      _ = be0 * u * Q := by rw [← abs_mul]
  have halbl_le : |alv * blv| ≤ al0 * be0 * u ^ 2 * Q := by
    rw [abs_mul]
    calc |alv| * |blv|
        ≤ (al0 * u * |ahv|) * (be0 * u * |bhv|) :=
          mul_le_mul hal_le hbl_le (abs_nonneg _) (by positivity)
      _ = al0 * be0 * u ^ 2 * (|ahv| * |bhv|) := by ring
      _ = al0 * be0 * u ^ 2 * Q := by rw [← abs_mul]

  have h01 := rnd_01 M
  have h05 := rnd_05 M ahv bhv hah hbh (hp_eq ▸ hp)
  dsimp only at h05
  set ρ : ℝ := ahv * bhv - p
  set d1 : ℝ := f1 - ρ
  set d2 : ℝ := f2 - (alv * bhv + f1)
  set d3 : ℝ := e - (ahv * blv + f2)
  have hρ_bd : |ρ| ≤ u * Q + etaMin / 2 := by
    simpa [ρ, hp_eq, Q] using h05.1
  have hd1_bd : |d1| ≤ etaMin / 2 := by
    simpa [d1, ρ, hf1_val, hp_eq] using h05.2.2.1
  have hf1_bd : |f1| ≤ u * Q + etaMin := by
    have htri : |f1| ≤ |d1| + |ρ| := by
      have : f1 = d1 + ρ := by ring
      rw [this]; exact abs_add_le _ _
    linarith
  have hs2_bd : |alv * bhv + f1| ≤ (1 + al0) * u * Q + etaMin := by
    have htri := abs_add_le (alv * bhv) f1
    linarith
  have hd2_bd : |d2| ≤ (1 + al0) * u ^ 2 * Q + u * etaMin + etaMin / 2 := by
    have hd := (h01.2.2.2.1 (alv * bhv + f1)).2
    have hmax : max (u * |alv * bhv + f1|) (etaMin / 2) ≤ u * |alv * bhv + f1| + etaMin / 2 :=
      max_le (by linarith) (by linarith [mul_nonneg hu_nn (abs_nonneg (alv * bhv + f1))])
    have hd2_le : |d2| ≤ u * |alv * bhv + f1| + etaMin / 2 := by
      exact le_trans (by simpa [d2, hf2_val] using hd) hmax
    have hmul := mul_le_mul_of_nonneg_left hs2_bd hu_nn
    linarith
  have hf2_bd : |f2| ≤ (1 + u) * ((1 + al0) * u * Q + etaMin) + etaMin / 2 := by
    have htri : |f2| ≤ |alv * bhv + f1| + |d2| := by
      have : f2 = (alv * bhv + f1) + d2 := by ring
      rw [this]; exact abs_add_le _ _
    linarith
  have hs3_bd : |ahv * blv + f2| ≤
      (be0 + (1 + u) * (1 + al0)) * u * Q + (1 + u) * etaMin + etaMin / 2 := by
    have htri := abs_add_le (ahv * blv) f2
    linarith
  have hd3_bd : |d3| ≤
      (be0 + (1 + u) * (1 + al0)) * u ^ 2 * Q + u * ((1 + u) * etaMin + etaMin / 2) + etaMin / 2 := by
    have hd := (h01.2.2.2.1 (ahv * blv + f2)).2
    have hmax : max (u * |ahv * blv + f2|) (etaMin / 2) ≤ u * |ahv * blv + f2| + etaMin / 2 :=
      max_le (by linarith) (by linarith [mul_nonneg hu_nn (abs_nonneg (ahv * blv + f2))])
    have hd3_le : |d3| ≤ u * |ahv * blv + f2| + etaMin / 2 := by
      exact le_trans (by simpa [d3, he_val] using hd) hmax
    have hmul := mul_le_mul_of_nonneg_left hs3_bd hu_nn
    linarith

  have hpart_a : |p + e - (ahv + alv) * (bhv + blv)| ≤
      (2 + 2 * al0 + be0 + al0 * be0 + u * (1 + al0)) * u ^ 2 * Q + 2 * etaMin := by
    have hid : p + e - (ahv + alv) * (bhv + blv) = d1 + d2 + d3 - alv * blv := by
      simp only [d1, d2, d3, ρ]; ring
    rw [hid]
    have htri : |d1 + d2 + d3 - alv * blv| ≤ |d1| + |d2| + |d3| + |alv * blv| := by
      calc |d1 + d2 + d3 - alv * blv|
          ≤ |d1 + d2 + d3| + |alv * blv| := abs_sub _ _
        _ ≤ (|d1 + d2| + |d3|) + |alv * blv| := by linarith [abs_add_le (d1 + d2) d3]
        _ ≤ (|d1| + |d2| + |d3|) + |alv * blv| := by linarith [abs_add_le d1 d2]
    have heta_coef : 3 / 2 + 5 / 2 * u + u ^ 2 ≤ (2 : ℝ) := by
      unfold u; norm_num
    have heta_step : (3 / 2 + 5 / 2 * u + u ^ 2) * etaMin ≤ 2 * etaMin :=
      mul_le_mul_of_nonneg_right heta_coef heta_nn
    linarith

  have hpart_b : |e| ≤ (1 + u) ^ 2 * u * (1 + al0 + be0) * Q + 3 * etaMin := by
    have htri : |e| ≤ |ahv * blv + f2| + |d3| := by
      have : e = (ahv * blv + f2) + d3 := by ring
      rw [this]; exact abs_add_le _ _
    have hcoef_Q : be0 + (1 + u) * (1 + al0) ≤ (1 + u) * (1 + al0 + be0) := by
      nlinarith
    have hstep_Q : (1 + u) * ((be0 + (1 + u) * (1 + al0)) * u * Q) ≤
        (1 + u) ^ 2 * u * (1 + al0 + be0) * Q := by
      have h1 : (be0 + (1 + u) * (1 + al0)) * (u * Q) ≤
          ((1 + u) * (1 + al0 + be0)) * (u * Q) :=
        mul_le_mul_of_nonneg_right hcoef_Q (mul_nonneg hu_nn hQ_nn)
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 + u)
      linarith
    have heta_coef : (1 + u) * (3 / 2 + u) + 1 / 2 ≤ (3 : ℝ) := by
      unfold u; norm_num
    have heta_step : ((1 + u) * (3 / 2 + u) + 1 / 2) * etaMin ≤ 3 * etaMin :=
      mul_le_mul_of_nonneg_right heta_coef heta_nn
    linarith

  have hpart_d : Q = 0 → p = 0 ∧ e = 0 := by
    intro hQ0
    have hab0 : ahv * bhv = 0 := abs_eq_zero.mp hQ0
    have h0_mem : IsFloat64Unbounded 0 := Rnd10Main.isFloat64Unbounded_zero
    have hp0 : p = 0 := by rw [hp_eq, hab0, h01.1.2.2.1 0 h0_mem]
    have hf1_0 : f1 = 0 := by
      rw [hf1_val]; simp only [ρ, hab0, hp0, sub_self]; exact h01.1.2.2.1 0 h0_mem
    have he0 : e = 0 := by
      rcases mul_eq_zero.mp hab0 with hah0 | hbh0
      · have hal0' : alv = 0 := by
          have : |alv| ≤ 0 := by simpa [hah0] using hal_le
          exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
        have hf2_0 : f2 = 0 := by
          rw [hf2_val, hal0', zero_mul, hf1_0, add_zero, h01.1.2.2.1 0 h0_mem]
        rw [he_val, hah0, zero_mul, hf2_0, add_zero, h01.1.2.2.1 0 h0_mem]
      · have hbl0' : blv = 0 := by
          have : |blv| ≤ 0 := by simpa [hbh0] using hbl_le
          exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
        have hf2_0 : f2 = 0 := by
          rw [hf2_val, hbh0, mul_zero, hf1_0, add_zero, h01.1.2.2.1 0 h0_mem]
        rw [he_val, hbl0', mul_zero, hf2_0, add_zero, h01.1.2.2.1 0 h0_mem]
    exact ⟨hp0, he0⟩

  have hpart_c : |e| ≤ |p| ∨ (p = 0 ∧ e = 0) := by
    by_cases hQ0 : Q = 0
    · exact Or.inr (hpart_d hQ0)
    · by_cases hQsmall : Q ≤ (2 : ℝ) ^ (-1023 : ℤ)
      · left
        have hlt1022 : |ahv * bhv| < (2 : ℝ) ^ (-1022 : ℤ) := by
          calc Q ≤ (2 : ℝ) ^ (-1023 : ℤ) := hQsmall
            _ < (2 : ℝ) ^ (-1022 : ℤ) :=
                zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by norm_num)
        have hf1_0 : f1 = 0 := by
          simpa [hf1_val, ρ, hp_eq] using h05.2.2.2 hlt1022
        have hpow_eq : 2 * u * (2 : ℝ) ^ (-1023 : ℤ) = etaMin / 2 := by
          unfold u etaMin
          rw [show (2 : ℝ) * (2 : ℝ) ^ (-53 : ℤ) * (2 : ℝ) ^ (-1023 : ℤ) =
                (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (-53 : ℤ) * (2 : ℝ) ^ (-1023 : ℤ) by rw [zpow_one],
              ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
              show (2 : ℝ) ^ (-1074 : ℤ) / 2 = (2 : ℝ) ^ (-1074 : ℤ) * (2 : ℝ) ^ (-1 : ℤ) by
                rw [zpow_neg_one]; ring,
              ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          norm_num
        have habh_half : |alv * bhv + f1| ≤ etaMin / 2 := by
          rw [hf1_0, add_zero]
          calc |alv * bhv| ≤ al0 * u * Q := habh_le
            _ ≤ 2 * u * (2 : ℝ) ^ (-1023 : ℤ) := by
                have h1 : al0 * u ≤ 2 * u := mul_le_mul_of_nonneg_right hal0_le hu_nn
                exact mul_le_mul h1 hQsmall hQ_nn (by positivity)
            _ = etaMin / 2 := hpow_eq
        have hf2_0 : f2 = 0 := by
          rw [hf2_val]; exact Rnd10Main.rn_eq_zero_of_abs_le_half_etaMin M habh_half
        have habv_half : |ahv * blv + f2| ≤ etaMin / 2 := by
          rw [hf2_0, add_zero]
          calc |ahv * blv| ≤ be0 * u * Q := habv_le
            _ ≤ 2 * u * (2 : ℝ) ^ (-1023 : ℤ) := by
                have h1 : be0 * u ≤ 2 * u := mul_le_mul_of_nonneg_right hbe0_le hu_nn
                exact mul_le_mul h1 hQsmall hQ_nn (by positivity)
            _ = etaMin / 2 := hpow_eq
        have he_0 : e = 0 := by
          rw [he_val]; exact Rnd10Main.rn_eq_zero_of_abs_le_half_etaMin M habv_half
        rw [he_0, abs_zero]
        exact abs_nonneg _
      · left
        have hQbig : (2 : ℝ) ^ (-1023 : ℤ) < Q := lt_of_not_ge hQsmall
        have heta_lt : etaMin < (2 : ℝ) ^ (-51 : ℤ) * Q := by
          have hpow : etaMin = (2 : ℝ) ^ (-51 : ℤ) * (2 : ℝ) ^ (-1023 : ℤ) := by
            unfold etaMin
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
            norm_num
          rw [hpow]
          exact mul_lt_mul_of_pos_left hQbig (by positivity)
        have he_Q : |e| ≤ Q / 4 := by
          have hsum5 : 1 + al0 + be0 ≤ 5 := by linarith only [hal0_le, hbe0_le]
          have hsq : (1 + u) ^ 2 * 5 ≤ (6 : ℝ) := by unfold u; norm_num
          have h1 : (1 + u) ^ 2 * u * (1 + al0 + be0) ≤ 6 * u := by
            calc (1 + u) ^ 2 * u * (1 + al0 + be0)
                ≤ (1 + u) ^ 2 * u * 5 :=
                  mul_le_mul_of_nonneg_left hsum5 (by positivity)
              _ = ((1 + u) ^ 2 * 5) * u := by ring
              _ ≤ 6 * u := mul_le_mul_of_nonneg_right hsq hu_nn
          have h2 : (1 + u) ^ 2 * u * (1 + al0 + be0) * Q ≤ 6 * u * Q :=
            mul_le_mul_of_nonneg_right h1 hQ_nn
          have h3 : 6 * u + 3 * (2 : ℝ) ^ (-51 : ℤ) ≤ (1 / 4 : ℝ) := by
            unfold u; norm_num
          calc |e|
              ≤ (1 + u) ^ 2 * u * (1 + al0 + be0) * Q + 3 * etaMin := hpart_b
            _ ≤ 6 * u * Q + 3 * ((2 : ℝ) ^ (-51 : ℤ) * Q) :=
                add_le_add h2 (by linarith only [heta_lt])
            _ = (6 * u + 3 * (2 : ℝ) ^ (-51 : ℤ)) * Q := by ring
            _ ≤ (1 / 4 : ℝ) * Q := mul_le_mul_of_nonneg_right h3 hQ_nn
            _ = Q / 4 := by ring
        have hp_Q : Q / 2 ≤ |p| := by
          have htri : Q - |p| ≤ |ρ| := abs_sub_abs_le_abs_sub (ahv * bhv) p
          have hcoef : u + (2 : ℝ) ^ (-51 : ℤ) / 2 ≤ (1 / 2 : ℝ) := by
            unfold u; norm_num
          have hsmall : u * Q + etaMin / 2 ≤ Q / 2 := by
            calc u * Q + etaMin / 2
                ≤ u * Q + ((2 : ℝ) ^ (-51 : ℤ) * Q) / 2 :=
                  add_le_add le_rfl (div_le_div_of_nonneg_right heta_lt.le (by norm_num))
              _ = (u + (2 : ℝ) ^ (-51 : ℤ) / 2) * Q := by ring
              _ ≤ (1 / 2 : ℝ) * Q := mul_le_mul_of_nonneg_right hcoef hQ_nn
              _ = Q / 2 := by ring
          linarith only [htri, hρ_bd, hsmall]
        linarith only [he_Q, hp_Q, hQ_nn]
  exact ⟨hpart_a, hpart_b, hpart_c, hpart_d⟩

end NSOrbit
