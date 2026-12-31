import NSOrbit.Statements.Rnd4cA

open scoped Classical
open NSOrbit.Rnd4a (leF ltF pyMax)
open NSOrbit.Rnd4c

namespace NSOrbit

private lemma u_pos_363 : (0 : ℝ) < u := by unfold u; norm_num

private lemma u_lt_363 : u < (1 : ℝ) / 10 ^ 15 := by unfold u; norm_num

private lemma u_lt_tight_363 : u < (2 : ℝ) / 10 ^ 16 := by unfold u; norm_num

private lemma etaMin_half_eq_363 : etaMin / 2 = (2 : ℝ) ^ (-1075 : ℤ) := by
  unfold etaMin
  rw [div_eq_mul_inv, show (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-1 : ℤ) by norm_num,
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  norm_num

private lemma etaMin_half_le_u_div_100_363 : etaMin / 2 ≤ u / 100 := by
  rw [etaMin_half_eq_363]
  calc (2 : ℝ) ^ (-1075 : ℤ) ≤ (2 : ℝ) ^ (-60 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)
    _ ≤ u / 100 := by
        unfold u
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 100)]
        have h : (2 : ℝ) ^ (-60 : ℤ) * (2 : ℝ) ^ (7 : ℤ) = (2 : ℝ) ^ (-53 : ℤ) := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
        nlinarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (-60 : ℤ),
          show (100 : ℝ) ≤ (2 : ℝ) ^ (7 : ℤ) by norm_num]

private lemma etaMin_half_le_one_363 : etaMin / 2 ≤ 1 := by
  linarith [etaMin_half_le_u_div_100_363, u_lt_363]

private lemma etaMin_half_le_u_363 : etaMin / 2 ≤ u := by
  linarith [etaMin_half_le_u_div_100_363, u_pos_363]

private lemma pow_neg999_le_u_div_20_363 : (2 : ℝ) ^ (-999 : ℤ) ≤ u / 20 := by
  calc (2 : ℝ) ^ (-999 : ℤ) ≤ (2 : ℝ) ^ (-58 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)
    _ ≤ u / 20 := by
        unfold u
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 20)]
        have h : (2 : ℝ) ^ (-58 : ℤ) * (2 : ℝ) ^ (5 : ℤ) = (2 : ℝ) ^ (-53 : ℤ) := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
        nlinarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (-58 : ℤ),
          show (20 : ℝ) ≤ (2 : ℝ) ^ (5 : ℤ) by norm_num]

private lemma pow_neg999_le_u_363 : (2 : ℝ) ^ (-999 : ℤ) ≤ u := by
  linarith [pow_neg999_le_u_div_20_363, u_pos_363]

private lemma pow_neg1022_le_one_363 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 := by
  simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-1022 : ℤ) ≤ 0)

private lemma etaMin_half_le_u_sq_363 : etaMin / 2 ≤ u * u := by
  rw [etaMin_half_eq_363]
  have hu2 : u * u = (2 : ℝ) ^ (-106 : ℤ) := by
    unfold u; rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  rw [hu2]
  exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)

private lemma omegaMax_gt_363 : (10 : ℝ) ^ 20 < omegaMax := by
  unfold omegaMax
  have h1 : (2 : ℝ) ^ (1024 : ℤ) - (2 : ℝ) ^ (971 : ℤ) = (2 : ℝ) ^ (971 : ℤ) * ((2 : ℝ) ^ (53 : ℤ) - 1) := by
    rw [mul_sub, mul_one, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  rw [h1]
  have h2 : (10 : ℝ) ^ 20 < (2 : ℝ) ^ (971 : ℤ) := by
    calc (10 : ℝ) ^ 20 < (2 : ℝ) ^ (70 : ℤ) := by norm_num
      _ ≤ (2 : ℝ) ^ (971 : ℤ) := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)
  have h53 : (1 : ℝ) ≤ (2 : ℝ) ^ (53 : ℤ) - 1 := by norm_num
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (971 : ℤ) := zpow_pos (by norm_num) _
  calc (10 : ℝ) ^ 20 < (2 : ℝ) ^ (971 : ℤ) := h2
    _ = (2 : ℝ) ^ (971 : ℤ) * 1 := (mul_one _).symm
    _ ≤ (2 : ℝ) ^ (971 : ℤ) * ((2 : ℝ) ^ (53 : ℤ) - 1) := mul_le_mul_of_nonneg_left h53 hpos.le

private lemma isFloat64_of_zpow_363 (m e : ℤ) (hm : |m| ≤ (2 : ℤ) ^ 53 - 1) (he : (-1074 : ℤ) ≤ e)
    (hb : |(m : ℝ) * (2 : ℝ) ^ e| ≤ (10 : ℝ) ^ 20) : IsFloat64 ((m : ℝ) * (2 : ℝ) ^ e) :=
  ⟨⟨m, e, hm, he, rfl⟩, le_trans hb omegaMax_gt_363.le⟩

private lemma isFloat64_nat_363 (n : ℕ) (hn : n ≤ 30) : IsFloat64 (n : ℝ) := by
  have hmn : |(n : ℤ)| ≤ (2 : ℤ) ^ 53 - 1 := by
    rw [abs_of_nonneg (Int.natCast_nonneg n)]; omega
  have := isFloat64_of_zpow_363 (n : ℤ) 0 hmn (by norm_num) (by
    simp only [Int.cast_natCast, zpow_zero, mul_one, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    have : (n : ℝ) ≤ 30 := by exact_mod_cast hn
    linarith)
  simpa using this

private lemma isFloat64_half_add_363 (k : ℕ) (hk : k ≤ 30) : IsFloat64 ((k : ℝ) + 1 / 2) := by
  have hmk : |2 * (k : ℤ) + 1| ≤ (2 : ℤ) ^ 53 - 1 := by
    rw [abs_of_nonneg (by omega)]; omega
  have := isFloat64_of_zpow_363 (2 * (k : ℤ) + 1) (-1) hmk (by norm_num) (by
    have hnn : (0 : ℝ) ≤ ((2 * (k : ℤ) + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-1 : ℤ) := by
      positivity
    rw [abs_of_nonneg hnn]
    have : (k : ℝ) ≤ 30 := by exact_mod_cast hk
    push_cast; norm_num; linarith)
  convert this using 1
  push_cast; norm_num; ring

private lemma isFloat64_piDouble_363 : IsFloat64 piDouble := by
  have := isFloat64_of_zpow_363 884279719003555 (-48) (by norm_num) (by norm_num) (by norm_num)
  convert this using 1
  unfold piDouble; norm_num

private lemma isFloat64_dyadic_363 (m : ℤ) (e : ℤ) (hm : |m| ≤ 32)
    (he : (-4 : ℤ) ≤ e) (he_hi : e ≤ 0) :
    IsFloat64 ((m : ℝ) * (2 : ℝ) ^ e) := by
  refine isFloat64_of_zpow_363 m e (by omega) (by omega) ?_
  rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) e)]
  have hm' : |(m : ℝ)| ≤ 32 := by exact_mod_cast hm
  have he' : (2 : ℝ) ^ e ≤ 1 := by
    simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he_hi
  nlinarith [zpow_pos (by norm_num : (0 : ℝ) < 2) e]

private lemma piDouble_err_363 : |piDouble - Real.pi| ≤ 2 * u := by
  have hlo : (3.14159265358979323846 : ℝ) < Real.pi := Real.pi_gt_d20
  have hhi : Real.pi < (3.14159265358979323847 : ℝ) := Real.pi_lt_d20
  unfold piDouble u
  rw [abs_le]
  constructor <;> norm_num at * <;> linarith

private lemma rn_exact_363 (M : ArithModel) {x : ℝ} (hx : IsFloat64 x) : M.rn x = x := by
  have h := M.rn_nearest x x hx.1
  simp only [sub_self, abs_zero] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

private lemma rn_rel_err_pos_363 (rn : ℝ → ℝ)
    (hrn_near : ∀ x f : ℝ, IsFloat64Unbounded f → |rn x - x| ≤ |f - x|)
    {a : ℝ} (ha : (2 : ℝ) ^ (-1022 : ℤ) ≤ a) :
    |rn a - a| ≤ u * a := by
  have hu_pos : (0 : ℝ) < u := u_pos_363
  have ha_pos : 0 < a := lt_of_lt_of_le (zpow_pos (by norm_num : (0 : ℝ) < 2) _) ha
  set k' : ℤ := ⌊Real.logb 2 a⌋
  have hk_lo : (k' : ℝ) ≤ Real.logb 2 a := Int.floor_le _
  have hk_hi : Real.logb 2 a < (k' : ℝ) + 1 := Int.lt_floor_add_one _
  have h2_lo : (2 : ℝ) ^ k' ≤ a := by
    calc (2 : ℝ) ^ k' = (2 : ℝ) ^ (k' : ℝ) := (Real.rpow_intCast 2 k').symm
      _ ≤ (2 : ℝ) ^ (Real.logb 2 a) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hk_lo
      _ = a := Real.rpow_logb (by norm_num) (by norm_num) ha_pos
  have h2_hi : a < (2 : ℝ) ^ (k' + 1) := by
    calc a = (2 : ℝ) ^ (Real.logb 2 a) := (Real.rpow_logb (by norm_num) (by norm_num) ha_pos).symm
      _ < (2 : ℝ) ^ ((k' : ℝ) + 1) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hk_hi
      _ = (2 : ℝ) ^ (k' + 1) := by rw [← Real.rpow_intCast 2 (k' + 1)]; push_cast; rfl
  have hk_ge : (-1022 : ℤ) ≤ k' := by
    have hlt : (2 : ℝ) ^ (-1022 : ℤ) < (2 : ℝ) ^ (k' + 1) := lt_of_le_of_lt ha h2_hi
    have : (-1022 : ℤ) < k' + 1 :=
      (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlt
    omega
  set e' : ℤ := k' - 52
  have he_ge : (-1074 : ℤ) ≤ e' := by omega
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ e' := zpow_pos (by norm_num) e'
  set m : ℤ := round (a / (2 : ℝ) ^ e')
  have hm_nn : 0 ≤ m := by
    have hdiv_nn : 0 ≤ a / (2 : ℝ) ^ e' := div_nonneg ha_pos.le hpow_pos.le
    have hr := (abs_le.mp (abs_sub_round (a / (2 : ℝ) ^ e'))).2
    have hgt : ((-1 : ℤ) : ℝ) < (m : ℝ) := by dsimp only [m]; push_cast; linarith
    have : (-1 : ℤ) < m := by exact_mod_cast hgt
    omega
  have hm_lt : (m : ℝ) ≤ (2 : ℝ) ^ (53 : ℕ) := by
    have hdiv_lt : a / (2 : ℝ) ^ e' < (2 : ℝ) ^ (53 : ℕ) := by
      rw [div_lt_iff₀ hpow_pos]
      calc a < (2 : ℝ) ^ (k' + 1) := h2_hi
        _ = (2 : ℝ) ^ (53 : ℕ) * (2 : ℝ) ^ e' := by
            rw [← zpow_natCast (2 : ℝ) 53, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
            congr 1; omega
    have h1 := round_le_add_half (a / (2 : ℝ) ^ e')
    have hlt' : (m : ℝ) < ((2 ^ 53 + 1 : ℤ) : ℝ) := by dsimp only [m]; push_cast; linarith
    have : m < 2 ^ 53 + 1 := by exact_mod_cast hlt'
    exact_mod_cast (by omega : m ≤ 2 ^ 53)
  have hnear : |rn a - a| ≤ |(m : ℝ) * (2 : ℝ) ^ e' - a| := by
    by_cases hm_eq : m = 2 ^ 53
    · refine hrn_near a ((m : ℝ) * (2 : ℝ) ^ e') ?_
      refine ⟨2 ^ 52, e' + 1, by norm_num, by omega, ?_⟩
      rw [hm_eq, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
      push_cast; ring
    · have hm_le : |m| ≤ 2 ^ 53 - 1 := by
        rw [abs_of_nonneg hm_nn]
        have : (m : ℝ) < (2 : ℝ) ^ (53 : ℕ) :=
          lt_of_le_of_ne hm_lt (by intro h; exact hm_eq (by exact_mod_cast h))
        have : m < 2 ^ 53 := by exact_mod_cast this
        omega
      exact hrn_near a ((m : ℝ) * (2 : ℝ) ^ e') ⟨m, e', hm_le, he_ge, rfl⟩
  have hround_err : |(m : ℝ) * (2 : ℝ) ^ e' - a| ≤ (2 : ℝ) ^ e' / 2 := by
    have hsub : (m : ℝ) * (2 : ℝ) ^ e' - a = ((m : ℝ) - a / (2 : ℝ) ^ e') * (2 : ℝ) ^ e' := by
      field_simp
    rw [hsub, abs_mul, abs_of_pos hpow_pos, abs_sub_comm]
    have h1 := abs_sub_round (a / (2 : ℝ) ^ e')
    have h2 : |a / (2 : ℝ) ^ e' - (m : ℝ)| ≤ 1 / 2 := h1
    nlinarith
  have hhalf_le : (2 : ℝ) ^ e' / 2 ≤ u * a := by
    have hpow : (2 : ℝ) ^ e' / 2 = u * (2 : ℝ) ^ k' := by
      unfold u
      rw [div_eq_mul_inv, show (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-1 : ℤ) by norm_num,
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; omega
    rw [hpow]
    exact mul_le_mul_of_nonneg_left h2_lo hu_pos.le
  linarith

private lemma rn_abs_err_pos_363 (rn : ℝ → ℝ)
    (hrn_near : ∀ x f : ℝ, IsFloat64Unbounded f → |rn x - x| ≤ |f - x|)
    {a : ℝ} (ha : 0 ≤ a) :
    |rn a - a| ≤ u * a + etaMin / 2 := by
  by_cases h : (2 : ℝ) ^ (-1022 : ℤ) ≤ a
  · have := rn_rel_err_pos_363 rn hrn_near h
    have : (0 : ℝ) ≤ etaMin := by unfold etaMin; positivity
    linarith
  · push Not at h
    have hpos_eta : (0 : ℝ) < etaMin := by unfold etaMin; positivity
    set m : ℤ := round (a / etaMin)
    have hm_nn : 0 ≤ m := by
      have hdiv_nn : 0 ≤ a / etaMin := div_nonneg ha hpos_eta.le
      have hr := (abs_le.mp (abs_sub_round (a / etaMin))).2
      have hgt : ((-1 : ℤ) : ℝ) < (m : ℝ) := by dsimp only [m]; push_cast; linarith
      have : (-1 : ℤ) < m := by exact_mod_cast hgt
      omega
    have hm_le : |m| ≤ 2 ^ 53 - 1 := by
      rw [abs_of_nonneg hm_nn]
      have hdiv_le : a / etaMin < (2 : ℝ) ^ (52 : ℕ) := by
        rw [div_lt_iff₀ hpos_eta]
        calc a < (2 : ℝ) ^ (-1022 : ℤ) := h
          _ = (2 : ℝ) ^ (52 : ℕ) * etaMin := by
              unfold etaMin
              rw [← zpow_natCast (2 : ℝ) 52, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
              norm_num
      have h1 := round_le_add_half (a / etaMin)
      have hlt' : (m : ℝ) < ((2 ^ 52 + 1 : ℤ) : ℝ) := by dsimp only [m]; push_cast; linarith
      have : m < 2 ^ 52 + 1 := by exact_mod_cast hlt'
      omega
    have hnear := hrn_near a ((m : ℝ) * etaMin) ⟨m, -1074, hm_le, le_rfl, rfl⟩
    have herr : |(m : ℝ) * etaMin - a| ≤ etaMin / 2 := by
      have hsub : (m : ℝ) * etaMin - a = ((m : ℝ) - a / etaMin) * etaMin := by field_simp
      rw [hsub, abs_mul, abs_of_pos hpos_eta, abs_sub_comm]
      nlinarith [abs_sub_round (a / etaMin)]
    nlinarith [u_pos_363]

private lemma rn_abs_err_363 (M : ArithModel) (x : ℝ) :
    |M.rn x - x| ≤ u * |x| + etaMin / 2 := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]; exact rn_abs_err_pos_363 M.rn M.rn_nearest hx
  · push Not at hx
    have hnear_neg : ∀ y f : ℝ, IsFloat64Unbounded f → |-M.rn (-y) - y| ≤ |f - y| := by
      intro y f hf
      have hf' : IsFloat64Unbounded (-f) := by
        rcases hf with ⟨m, e, hm, he, heq⟩
        exact ⟨-m, e, by simpa [abs_neg] using hm, he, by push_cast; linarith⟩
      have h' := M.rn_nearest (-y) (-f) hf'
      have h1 : |-M.rn (-y) - y| = |M.rn (-y) - -y| := by
        rw [show -M.rn (-y) - y = -(M.rn (-y) - -y) by ring, abs_neg]
      have h2 : |-f - -y| = |f - y| := by
        rw [show -f - -y = -(f - y) by ring, abs_neg]
      linarith
    have h := rn_abs_err_pos_363 (fun y => -M.rn (-y)) hnear_neg (by linarith : 0 ≤ -x)
    rw [neg_neg, show -M.rn x - -x = -(M.rn x - x) by ring, abs_neg] at h
    rwa [abs_of_neg hx]

private lemma rn_rel_err_363 (M : ArithModel) {x : ℝ} (hx : (2 : ℝ) ^ (-1022 : ℤ) ≤ |x|) :
    |M.rn x - x| ≤ u * |x| := by
  by_cases h : 0 ≤ x
  · rw [abs_of_nonneg h] at hx ⊢; exact rn_rel_err_pos_363 M.rn M.rn_nearest hx
  · push Not at h
    rw [abs_of_neg h] at hx ⊢
    have hnear_neg : ∀ y f : ℝ, IsFloat64Unbounded f → |-M.rn (-y) - y| ≤ |f - y| := by
      intro y f hf
      have hf' : IsFloat64Unbounded (-f) := by
        rcases hf with ⟨m, e, hm, he, heq⟩
        exact ⟨-m, e, by simpa [abs_neg] using hm, he, by push_cast; linarith⟩
      have h' := M.rn_nearest (-y) (-f) hf'
      have h1 : |-M.rn (-y) - y| = |M.rn (-y) - -y| := by
        rw [show -M.rn (-y) - y = -(M.rn (-y) - -y) by ring, abs_neg]
      have h2 : |-f - -y| = |f - y| := by
        rw [show -f - -y = -(f - y) by ring, abs_neg]
      linarith
    have h' := rn_rel_err_pos_363 (fun y => -M.rn (-y)) hnear_neg hx
    rw [neg_neg, show -M.rn x - -x = -(M.rn x - x) by ring, abs_neg] at h'
    exact h'

private lemma toFloat_exact_363 (M : ArithModel) {x : ℝ} (hx : IsFloat64 x) :
    toFloat M x = .finite x hx := by
  unfold toFloat roundRNVal
  have heq := rn_exact_363 M hx
  rw [dif_pos (by rw [heq]; exact hx.2)]
  congr 1

private lemma toFloat_fin_abs_err_363 (M : ArithModel) {x : ℝ} (hb : |x| ≤ (10 : ℝ) ^ 10) :
    ∃ (y : ℝ) (hy : IsFloat64 y), toFloat M x = .finite y hy ∧ |y - x| ≤ u * |x| + etaMin / 2 := by
  have herr := rn_abs_err_363 M x
  have hle : |M.rn x| ≤ omegaMax := by
    have h1 : |M.rn x| ≤ |x| + (u * |x| + etaMin / 2) := by
      have := abs_sub_abs_le_abs_sub (M.rn x) x; linarith
    have h2 : |x| + (u * |x| + etaMin / 2) ≤ (10 : ℝ) ^ 20 := by
      have hη := etaMin_half_le_one_363
      nlinarith [u_pos_363, u_lt_363]
    exact le_trans (le_trans h1 h2) omegaMax_gt_363.le
  refine ⟨M.rn x, ⟨M.rn_mem x, hle⟩, ?_, herr⟩
  unfold toFloat roundRNVal
  rw [dif_pos hle]

private lemma toFloat_fin_rel_err_363 (M : ArithModel) {x : ℝ}
    (hlo : (2 : ℝ) ^ (-1022 : ℤ) ≤ |x|) (hhi : |x| ≤ (10 : ℝ) ^ 10) :
    ∃ (y : ℝ) (hy : IsFloat64 y), toFloat M x = .finite y hy ∧ |y - x| ≤ u * |x| := by
  have herr := rn_rel_err_363 M hlo
  have hle : |M.rn x| ≤ omegaMax := by
    have h1 : |M.rn x| ≤ |x| + u * |x| := by
      have := abs_sub_abs_le_abs_sub (M.rn x) x; linarith
    have h2 : |x| + u * |x| ≤ (10 : ℝ) ^ 20 := by nlinarith [u_pos_363, u_lt_363]
    exact le_trans (le_trans h1 h2) omegaMax_gt_363.le
  refine ⟨M.rn x, ⟨M.rn_mem x, hle⟩, ?_, herr⟩
  unfold toFloat roundRNVal
  rw [dif_pos hle]

private lemma toFloat_fin_abs_le_u_363 (M : ArithModel) {x : ℝ} (hb : |x| ≤ 100) :
    ∃ (y : ℝ) (hy : IsFloat64 y), toFloat M x = .finite y hy ∧ |y - x| ≤ u * |x| + u * u := by
  obtain ⟨y, hy, heq, herr⟩ := toFloat_fin_abs_err_363 M (by linarith : |x| ≤ (10 : ℝ) ^ 10)
  refine ⟨y, hy, heq, ?_⟩
  have hη := etaMin_half_le_u_sq_363
  linarith

private lemma add_rn_fin_363 (M : ArithModel) {x y : ℝ} {hx : IsFloat64 x} {hy : IsFloat64 y}
    (hb : |x + y| ≤ (10 : ℝ) ^ 10) :
    ∃ (z : ℝ) (hz : IsFloat64 z), M.add_rn (.finite x hx) (.finite y hy) = .finite z hz ∧
      |z - (x + y)| ≤ u * |x + y| + etaMin / 2 := by
  rw [M.add_rn_eq]; dsimp only [ieeeAdd]
  exact toFloat_fin_abs_err_363 M hb

private lemma add_rn_exact_363 (M : ArithModel) {x y : ℝ} {hx : IsFloat64 x} {hy : IsFloat64 y}
    (hxy : IsFloat64 (x + y)) :
    M.add_rn (.finite x hx) (.finite y hy) = .finite (x + y) hxy := by
  rw [M.add_rn_eq]; dsimp only [ieeeAdd]
  exact toFloat_exact_363 M hxy

private lemma sub_rn_fin_363 (M : ArithModel) {x y : ℝ} {hx : IsFloat64 x} {hy : IsFloat64 y}
    (hb : |x - y| ≤ (10 : ℝ) ^ 10) :
    ∃ (z : ℝ) (hz : IsFloat64 z), M.sub_rn (.finite x hx) (.finite y hy) = .finite z hz ∧
      |z - (x - y)| ≤ u * |x - y| + etaMin / 2 := by
  rw [M.sub_rn_eq]; dsimp only [Float64Val.neg, ieeeAdd]
  have : x + -y = x - y := by ring
  rw [this]
  exact toFloat_fin_abs_err_363 M hb

private lemma sub_rn_exact_363 (M : ArithModel) {x y : ℝ} {hx : IsFloat64 x} {hy : IsFloat64 y}
    (hxy : IsFloat64 (x - y)) :
    M.sub_rn (.finite x hx) (.finite y hy) = .finite (x - y) hxy := by
  rw [M.sub_rn_eq]; dsimp only [Float64Val.neg, ieeeAdd]
  have : x + -y = x - y := by ring
  rw [this]
  exact toFloat_exact_363 M hxy

private lemma mul_rn_fin_363 (M : ArithModel) {x y : ℝ} {hx : IsFloat64 x} {hy : IsFloat64 y}
    (hb : |x * y| ≤ (10 : ℝ) ^ 10) :
    ∃ (z : ℝ) (hz : IsFloat64 z), M.mul_rn (.finite x hx) (.finite y hy) = .finite z hz ∧
      |z - x * y| ≤ u * |x * y| + etaMin / 2 := by
  rw [M.mul_rn_eq]; dsimp only [ieeeMul]
  exact toFloat_fin_abs_err_363 M hb

private lemma mul_rn_exact_363 (M : ArithModel) {x y : ℝ} {hx : IsFloat64 x} {hy : IsFloat64 y}
    (hxy : IsFloat64 (x * y)) :
    M.mul_rn (.finite x hx) (.finite y hy) = .finite (x * y) hxy := by
  rw [M.mul_rn_eq]; dsimp only [ieeeMul]
  exact toFloat_exact_363 M hxy

private lemma div_rn_fin_363 (M : ArithModel) {x y : ℝ} {hx : IsFloat64 x} {hy : IsFloat64 y}
    (hy0 : y ≠ 0) (hb : |x / y| ≤ (10 : ℝ) ^ 10) :
    ∃ (z : ℝ) (hz : IsFloat64 z), M.div_rn (.finite x hx) (.finite y hy) = .finite z hz ∧
      |z - x / y| ≤ u * |x / y| + etaMin / 2 := by
  rw [M.div_rn_fin x hx y hy hy0]
  exact toFloat_fin_abs_err_363 M hb

private lemma div_rn_exact_363 (M : ArithModel) {x y : ℝ} {hx : IsFloat64 x} {hy : IsFloat64 y}
    (hy0 : y ≠ 0) (hxy : IsFloat64 (x / y)) :
    M.div_rn (.finite x hx) (.finite y hy) = .finite (x / y) hxy := by
  rw [M.div_rn_fin x hx y hy hy0]
  exact toFloat_exact_363 M hxy

private lemma relErrBound_abs_err_363 {k ex ap : ℝ} (hk : 0 ≤ k)
    (h : OutsideFactsV2.RelErrBound k ex ap) (hhi : |ex| ≤ omegaMax) :
    |ap - ex| ≤ k * u * |ex| + (2 : ℝ) ^ (-999 : ℤ) := by
  by_cases h0 : ex = 0
  · subst h0; rw [h.1 rfl]; norm_num
  · by_cases hn : (2 : ℝ) ^ (-1022 : ℤ) ≤ |ex|
    · have := h.2.1 hn hhi
      have : (0 : ℝ) ≤ (2 : ℝ) ^ (-999 : ℤ) := zpow_nonneg (by norm_num) _
      linarith
    · push Not at hn
      have hap := h.2.2 (abs_pos.mpr h0) hn
      have h1 : |ap - ex| ≤ |ap| + |ex| := abs_sub ap ex
      have h2 : (2 : ℝ) ^ (-1000 : ℤ) + (2 : ℝ) ^ (-1022 : ℤ) ≤ (2 : ℝ) ^ (-999 : ℤ) := by
        have ha' : (2 : ℝ) ^ (-1022 : ℤ) ≤ (2 : ℝ) ^ (-1000 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)
        have hb' : (2 : ℝ) ^ (-1000 : ℤ) + (2 : ℝ) ^ (-1000 : ℤ) = (2 : ℝ) ^ (-999 : ℤ) := by
          calc (2 : ℝ) ^ (-1000 : ℤ) + (2 : ℝ) ^ (-1000 : ℤ)
              = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (-1000 : ℤ) := by rw [zpow_one]; ring
            _ = (2 : ℝ) ^ (-999 : ℤ) := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
        linarith
      have h3 : 0 ≤ k * u * |ex| := mul_nonneg (mul_nonneg hk u_pos_363.le) (abs_nonneg ex)
      linarith

private lemma one_add_1e12_bounds_363 (M : ArithModel) :
    ∃ (f : ℝ) (hf : IsFloat64 f),
      M.add_rn float64One (toFloat M (1 / 10 ^ 12)) = .finite f hf ∧
      1 + 1 / (10 : ℝ) ^ 12 - 2 * u ≤ f ∧ f ≤ 1 + 2 / (10 : ℝ) ^ 12 := by
  obtain ⟨e, he, heq_e, herr_e⟩ := toFloat_fin_abs_err_363 M (x := 1 / (10 : ℝ) ^ 12) (by norm_num)
  rw [heq_e]
  have he_lo : 1 / (10 : ℝ) ^ 12 - u / (10 : ℝ) ^ 12 - etaMin / 2 ≤ e := by
    have := (abs_le.mp herr_e).1; rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10 ^ 12)] at this; linarith
  have he_hi : e ≤ 1 / (10 : ℝ) ^ 12 + u / (10 : ℝ) ^ 12 + etaMin / 2 := by
    have := (abs_le.mp herr_e).2; rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10 ^ 12)] at this; linarith
  have hη := etaMin_half_le_u_div_100_363
  have hsum_pos : 0 < 1 + e := by nlinarith [u_pos_363, u_lt_363]
  have hsum_le : 1 + e ≤ 1 + 3 / (2 * (10 : ℝ) ^ 12) := by nlinarith [u_pos_363, u_lt_363]
  obtain ⟨f, hf, heq_f, herr_f⟩ := add_rn_fin_363 M (hx := RoundingBallsAux.isFloat64_one) (hy := he)
    (by rw [abs_of_pos hsum_pos]; linarith)
  refine ⟨f, hf, heq_f, ?_, ?_⟩
  · have := (abs_le.mp herr_f).1; rw [abs_of_pos hsum_pos] at this
    nlinarith [u_pos_363, u_lt_363]
  · have := (abs_le.mp herr_f).2; rw [abs_of_pos hsum_pos] at this
    nlinarith [u_pos_363, u_lt_363]

private lemma ellipse_rat_bounds_363 (e : Fin 6) :
    (8 : ℝ) / 5 ≤ ellipsesRat e ∧ ellipsesRat e ≤ 14 := by
  fin_cases e <;> norm_num [ellipsesRat]

private lemma ellipse_ab_held_363 (M : ArithModel) (e : Fin 6) :
    let rho := ellipsesRat e
    let a := (rho + 1 / rho) / 2
    let b := (rho - 1 / rho) / 2
    let rh := ellipsesHeld M e
    let ah := M.div_rn (M.add_rn rh (M.div_rn float64One rh)) float64Two
    let bh := M.div_rn (M.sub_rn rh (M.div_rn float64One rh)) float64Two
    (1 : ℝ) ≤ a ∧ a ≤ 8 ∧ (2 : ℝ) / 5 ≤ b ∧ b ≤ a ∧ a ≤ 3 * b ∧
    ∃ (av bv : ℝ) (hav : IsFloat64 av) (hbv : IsFloat64 bv),
      ah = .finite av hav ∧ bh = .finite bv hbv ∧
      |av - a| ≤ 6 * u * a ∧ |bv - b| ≤ 6 * u * a ∧
      (1 - 6 * u) * a ≤ av ∧ av ≤ (1 + 6 * u) * a ∧
      (1 - 18 * u) * b ≤ bv ∧ bv ≤ (1 + 18 * u) * b := by
  have ⟨hr_lo, hr_hi⟩ := ellipse_rat_bounds_363 e
  set rho := ellipsesRat e
  set a := (rho + 1 / rho) / 2
  set b := (rho - 1 / rho) / 2
  have hr_pos : 0 < rho := by linarith
  have hinv_lo : (1 : ℝ) / 14 ≤ 1 / rho := one_div_le_one_div_of_le hr_pos hr_hi
  have hinv_hi : 1 / rho ≤ 5 / 8 := by
    rw [div_le_div_iff₀ hr_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have ha_lo : 1 ≤ a := by
    dsimp [a]
    have h1 : 2 * rho ≤ rho * rho + 1 := by nlinarith [sq_nonneg (rho - 1)]
    have h2 : 2 ≤ rho + 1 / rho := by
      rw [show (2 : ℝ) = (2 * rho) / rho by field_simp,
          show rho + 1 / rho = (rho * rho + 1) / rho by field_simp]
      exact div_le_div_of_nonneg_right h1 hr_pos.le
    linarith
  have ha_hi : a ≤ 8 := by dsimp [a]; linarith
  have hb_lo : 2 / 5 ≤ b := by dsimp [b]; linarith
  have hb_le_a : b ≤ a := by dsimp [a, b]; linarith
  have ha_le_3b : a ≤ 3 * b := by
    dsimp [a, b]
    have hmul : 1 / rho ≤ (1 / 2 : ℝ) * rho := by
      rw [div_le_iff₀ hr_pos]; nlinarith
    linarith
  have hη := etaMin_half_le_u_div_100_363
  have hu_pos := u_pos_363
  have hu_lt := u_lt_363

  obtain ⟨r, hr, heq_r, herr_r⟩ := toFloat_fin_rel_err_363 M (x := rho)
    (by rw [abs_of_pos hr_pos]; calc (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 := pow_neg1022_le_one_363
          _ ≤ rho := by linarith)
    (by rw [abs_of_pos hr_pos]; linarith)
  rw [abs_of_pos hr_pos] at herr_r
  have hr_gt1 : 1 ≤ r := by
    have := (abs_le.mp herr_r).1
    have h1 : u * rho ≤ 1 / 10 := by nlinarith
    linarith
  have hr_lt15 : r ≤ 15 := by
    have := (abs_le.mp herr_r).2
    have h1 : u * rho ≤ 1 / 10 := by nlinarith
    linarith

  have hr_pos' : 0 < r := by linarith
  have h1r_pos : 0 < 1 / r := div_pos one_pos hr_pos'
  obtain ⟨ir, hir, heq_ir, herr_ir⟩ := div_rn_fin_363 M (hx := RoundingBallsAux.isFloat64_one)
    (hy := hr) (ne_of_gt hr_pos')
    (by rw [abs_of_pos h1r_pos]; linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hr_gt1])
  have hir_err : |ir - 1 / rho| ≤ (22 / 10 : ℝ) * u * (1 / rho) := by
    have hdiff : |1 / r - 1 / rho| = |r - rho| / (r * rho) := by
      rw [show 1 / r - 1 / rho = -(r - rho) / (r * rho) by field_simp; ring,
          abs_div, abs_neg, abs_of_pos (mul_pos hr_pos' hr_pos)]
    have hd_le : |1 / r - 1 / rho| ≤ (11 / 10 : ℝ) * u * (1 / rho) := by
      rw [hdiff]
      have hdiv : |r - rho| / (r * rho) ≤ (u * rho) / (r * rho) :=
        div_le_div_of_nonneg_right herr_r (mul_pos hr_pos' hr_pos).le
      have hsimp : (u * rho) / (r * rho) = u / r := by field_simp
      rw [hsimp] at hdiv
      have hr_ge : (10 / 11 : ℝ) * rho ≤ r := by
        have := (abs_le.mp herr_r).1
        have : u * rho ≤ (1 / 11 : ℝ) * rho := mul_le_mul_of_nonneg_right (by linarith) hr_pos.le
        linarith
      have hdiv2 : u / r ≤ u / ((10 / 11 : ℝ) * rho) :=
        div_le_div_of_nonneg_left hu_pos.le (by positivity) hr_ge
      calc |r - rho| / (r * rho) ≤ u / r := hdiv
        _ ≤ u / ((10 / 11 : ℝ) * rho) := hdiv2
        _ = (11 / 10 : ℝ) * u * (1 / rho) := by field_simp
    have hη' : etaMin / 2 ≤ (1 / 100 : ℝ) * u * (1 / rho) := by
      have h1 : etaMin / 2 ≤ (2 : ℝ) ^ (-64 : ℤ) := by
        rw [etaMin_half_eq_363]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have h2 : (2 : ℝ) ^ (-64 : ℤ) ≤ (1 / 100 : ℝ) * u * (1 / 14) := by
        unfold u; norm_num
      have h3 : (1 / 100 : ℝ) * u * (1 / 14) ≤ (1 / 100 : ℝ) * u * (1 / rho) :=
        mul_le_mul_of_nonneg_left hinv_lo (by positivity)
      linarith
    have h1r_le : 1 / r ≤ (1 + 2 * u) * (1 / rho) := by
      have h1 := (abs_le.mp hd_le).2
      have h2 : (11 / 10 : ℝ) * u * (1 / rho) ≤ 2 * u * (1 / rho) :=
        mul_le_mul_of_nonneg_right (by linarith) (div_pos one_pos hr_pos).le
      linarith
    rw [abs_of_pos h1r_pos] at herr_ir
    have htri := abs_sub_le ir (1 / r) (1 / rho)
    have hmul : u * (1 / r) ≤ (1 + 2 * u) * u * (1 / rho) := by
      have := mul_le_mul_of_nonneg_left h1r_le hu_pos.le
      linarith
    have h2u : 2 * u * u ≤ (9 / 100 : ℝ) * u := by
      have : 2 * u ≤ 9 / 100 := by linarith
      exact mul_le_mul_of_nonneg_right this hu_pos.le
    have h2u' : 2 * u * u * (1 / rho) ≤ (9 / 100 : ℝ) * u * (1 / rho) :=
      mul_le_mul_of_nonneg_right h2u (div_pos one_pos hr_pos).le
    linarith
  have hir_err2 : |ir - 1 / rho| ≤ 3 * u * (1 / rho) := by
    have : 0 ≤ u * (1 / rho) := by positivity
    linarith
  have ha2 : rho + 1 / rho = 2 * a := by dsimp [a]; ring
  have hua : 0 ≤ u * a := mul_nonneg hu_pos.le (by linarith)
  have hsum_err : |r + ir - 2 * a| ≤ 6 * u * a := by
    have : r + ir - 2 * a = (r - rho) + (ir - 1 / rho) := by dsimp [a]; ring
    rw [this]
    have h1 := abs_add_le (r - rho) (ir - 1 / rho)
    have h2 : u * rho ≤ 3 * u * rho := by have h0 := mul_nonneg hu_pos.le hr_pos.le; linarith
    have h3 : 3 * u * rho + 3 * u * (1 / rho) = 6 * u * a := by dsimp [a]; ring
    linarith
  have hdif_err : |r - ir - 2 * b| ≤ 6 * u * a := by
    have : r - ir - 2 * b = (r - rho) - (ir - 1 / rho) := by dsimp [b]; ring
    rw [this]
    have h1 := abs_sub (r - rho) (ir - 1 / rho)
    have h2 : u * rho ≤ 3 * u * rho := by have h0 := mul_nonneg hu_pos.le hr_pos.le; linarith
    have h3 : 3 * u * rho + 3 * u * (1 / rho) = 6 * u * a := by dsimp [a]; ring
    linarith
  have h6ua : 6 * u * a ≤ 1 / 10 := by
    calc 6 * u * a ≤ (1 / 80 : ℝ) * a := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ ≤ (1 / 80 : ℝ) * 8 := mul_le_mul_of_nonneg_left ha_hi (by norm_num)
      _ = 1 / 10 := by norm_num
  have hsum_pos : 0 < r + ir := by linarith [(abs_le.mp hsum_err).1]
  have hdif_pos : 0 < r - ir := by linarith [(abs_le.mp hdif_err).1]
  have hsum_hi : r + ir ≤ 2 * a + 1 / 10 := by linarith [(abs_le.mp hsum_err).2]
  have hdif_hi : r - ir ≤ 2 * a + 1 / 10 := by linarith [(abs_le.mp hdif_err).2]
  obtain ⟨sp, hsp, heq_sp, herr_sp⟩ := add_rn_fin_363 M (hx := hr) (hy := hir)
    (by rw [abs_of_pos hsum_pos]; linarith)
  obtain ⟨sm, hsm, heq_sm, herr_sm⟩ := sub_rn_fin_363 M (hx := hr) (hy := hir)
    (by rw [abs_of_pos hdif_pos]; linarith)
  have hηa : etaMin / 2 ≤ (1 / 10 : ℝ) * u * a := by
    have : (1 / 100 : ℝ) * u ≤ (1 / 10 : ℝ) * u * a := by
      have h1 : (1 / 100 : ℝ) * u * 1 ≤ (1 / 100 : ℝ) * u * a :=
        mul_le_mul_of_nonneg_left ha_lo (by positivity)
      linarith
    linarith
  have hsp_err : |sp - 2 * a| ≤ 9 * u * a := by
    rw [abs_of_pos hsum_pos] at herr_sp
    have htri := abs_sub_le sp (r + ir) (2 * a)
    have hrhs : u * (r + ir) ≤ (21 / 10 : ℝ) * u * a := by
      have : r + ir ≤ (21 / 10 : ℝ) * a := by linarith
      calc u * (r + ir) ≤ u * ((21 / 10 : ℝ) * a) := mul_le_mul_of_nonneg_left this hu_pos.le
        _ = (21 / 10 : ℝ) * u * a := by ring
    linarith
  have hsm_err : |sm - 2 * b| ≤ 9 * u * a := by
    rw [abs_of_pos hdif_pos] at herr_sm
    have htri := abs_sub_le sm (r - ir) (2 * b)
    have hrhs : u * (r - ir) ≤ (21 / 10 : ℝ) * u * a := by
      have : r - ir ≤ (21 / 10 : ℝ) * a := by linarith
      calc u * (r - ir) ≤ u * ((21 / 10 : ℝ) * a) := mul_le_mul_of_nonneg_left this hu_pos.le
        _ = (21 / 10 : ℝ) * u * a := by ring
    linarith
  have h9ua : 9 * u * a ≤ 1 / 10 := by
    calc 9 * u * a ≤ (1 / 80 : ℝ) * a := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ ≤ (1 / 80 : ℝ) * 8 := mul_le_mul_of_nonneg_left ha_hi (by norm_num)
      _ = 1 / 10 := by norm_num
  have hsp_pos : 0 < sp := by linarith [(abs_le.mp hsp_err).1]
  have hsm_pos : 0 < sm := by linarith [(abs_le.mp hsm_err).1]
  have hsp_hi : sp ≤ 2 * a + 1 / 10 := by linarith [(abs_le.mp hsp_err).2]
  have hsm_hi : sm ≤ 2 * a + 1 / 10 := by linarith [(abs_le.mp hsm_err).2]
  obtain ⟨av, hav, heq_av, herr_av⟩ := div_rn_fin_363 M (hx := hsp)
    (hy := RoundingBallsAux.isFloat64_two) (by norm_num)
    (by rw [abs_of_pos (by linarith : 0 < sp / 2)]; linarith)
  obtain ⟨bv, hbv, heq_bv, herr_bv⟩ := div_rn_fin_363 M (hx := hsm)
    (hy := RoundingBallsAux.isFloat64_two) (by norm_num)
    (by rw [abs_of_pos (by linarith : 0 < sm / 2)]; linarith)
  have hav_err : |av - a| ≤ 6 * u * a := by
    have htri := abs_sub_le av (sp / 2) a
    rw [abs_of_pos (by linarith : 0 < sp / 2)] at herr_av
    have hdiv : |sp / 2 - a| = |sp - 2 * a| / 2 := by
      rw [show sp / 2 - a = (sp - 2 * a) / 2 by ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hsp2 : u * (sp / 2) ≤ (11 / 10 : ℝ) * u * a := by
      have : sp / 2 ≤ (11 / 10 : ℝ) * a := by linarith
      calc u * (sp / 2) ≤ u * ((11 / 10 : ℝ) * a) := mul_le_mul_of_nonneg_left this hu_pos.le
        _ = (11 / 10 : ℝ) * u * a := by ring
    linarith
  have hbv_err : |bv - b| ≤ 6 * u * a := by
    have htri := abs_sub_le bv (sm / 2) b
    rw [abs_of_pos (by linarith : 0 < sm / 2)] at herr_bv
    have hdiv : |sm / 2 - b| = |sm - 2 * b| / 2 := by
      rw [show sm / 2 - b = (sm - 2 * b) / 2 by ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hsm2 : u * (sm / 2) ≤ (11 / 10 : ℝ) * u * a := by
      have : sm / 2 ≤ (11 / 10 : ℝ) * a := by linarith
      calc u * (sm / 2) ≤ u * ((11 / 10 : ℝ) * a) := mul_le_mul_of_nonneg_left this hu_pos.le
        _ = (11 / 10 : ℝ) * u * a := by ring
    linarith
  refine ⟨ha_lo, ha_hi, hb_lo, hb_le_a, ha_le_3b, av, bv, hav, hbv, ?_, ?_, hav_err, hbv_err, ?_, ?_, ?_, ?_⟩
  · dsimp only [ellipsesHeld, float64One, float64Two]; rw [heq_r, heq_ir, heq_sp, heq_av]
  · dsimp only [ellipsesHeld, float64One, float64Two]; rw [heq_r, heq_ir, heq_sm, heq_bv]
  · change (1 - 6 * u) * a ≤ av; linarith [(abs_le.mp hav_err).1]
  · change av ≤ (1 + 6 * u) * a; linarith [(abs_le.mp hav_err).2]
  · change (1 - 18 * u) * b ≤ bv
    have : 6 * u * a ≤ 18 * u * b := by
      calc 6 * u * a ≤ 6 * u * (3 * b) := mul_le_mul_of_nonneg_left ha_le_3b (by positivity)
        _ = 18 * u * b := by ring
    linarith [(abs_le.mp hbv_err).1]
  · change bv ≤ (1 + 18 * u) * b
    have : 6 * u * a ≤ 18 * u * b := by
      calc 6 * u * a ≤ 6 * u * (3 * b) := mul_le_mul_of_nonneg_left ha_le_3b (by positivity)
        _ = 18 * u * b := by ring
    linarith [(abs_le.mp hbv_err).2]

private lemma ellipse_arc_dist_363 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hba : b ≤ a) (v w : ℝ) :
    ‖(⟨a * Real.cos v, b * Real.sin v⟩ : ℂ) - ⟨a * Real.cos w, b * Real.sin w⟩‖ ≤ a * |v - w| := by
  have hnorm : ‖(⟨a * Real.cos v, b * Real.sin v⟩ : ℂ) - ⟨a * Real.cos w, b * Real.sin w⟩‖ =
      Real.sqrt ((a * (Real.cos v - Real.cos w)) ^ 2 + (b * (Real.sin v - Real.sin w)) ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    congr 1; simp [sub_eq_add_neg]; ring
  rw [hnorm]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hcos : Real.cos v - Real.cos w = -2 * Real.sin ((v + w) / 2) * Real.sin ((v - w) / 2) := by
    have := Real.cos_sub_cos v w; linarith
  have hsin : Real.sin v - Real.sin w = 2 * Real.cos ((v + w) / 2) * Real.sin ((v - w) / 2) := by
    have := Real.sin_sub_sin v w; linarith
  rw [hcos, hsin]
  have hsq_b : b ^ 2 ≤ a ^ 2 := by nlinarith
  have hsc : Real.sin ((v + w) / 2) ^ 2 + Real.cos ((v + w) / 2) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq _
  have hsin_le : |Real.sin ((v - w) / 2)| ≤ |(v - w) / 2| := Real.abs_sin_le_abs
  have hsin_sq : Real.sin ((v - w) / 2) ^ 2 ≤ ((v - w) / 2) ^ 2 := by
    have := mul_le_mul hsin_le hsin_le (abs_nonneg _) (abs_nonneg _)
    rw [abs_mul_abs_self, abs_mul_abs_self] at this
    simpa [sq] using this
  have hstep :
      (a * (-2 * Real.sin ((v + w) / 2) * Real.sin ((v - w) / 2))) ^ 2 +
      (b * (2 * Real.cos ((v + w) / 2) * Real.sin ((v - w) / 2))) ^ 2 =
      4 * Real.sin ((v - w) / 2) ^ 2 *
        (a ^ 2 * Real.sin ((v + w) / 2) ^ 2 + b ^ 2 * Real.cos ((v + w) / 2) ^ 2) := by ring
  rw [hstep]
  have hcomb : a ^ 2 * Real.sin ((v + w) / 2) ^ 2 + b ^ 2 * Real.cos ((v + w) / 2) ^ 2 ≤ a ^ 2 := by
    nlinarith [sq_nonneg (Real.cos ((v + w) / 2))]
  calc 4 * Real.sin ((v - w) / 2) ^ 2 *
          (a ^ 2 * Real.sin ((v + w) / 2) ^ 2 + b ^ 2 * Real.cos ((v + w) / 2) ^ 2)
      ≤ 4 * Real.sin ((v - w) / 2) ^ 2 * a ^ 2 :=
        mul_le_mul_of_nonneg_left hcomb (by positivity)
    _ ≤ 4 * ((v - w) / 2) ^ 2 * a ^ 2 := by nlinarith
    _ = (a * |v - w|) ^ 2 := by rw [mul_pow, sq_abs]; ring

private lemma complex_norm_le_abs_sum_363 (x y : ℝ) : ‖(⟨x, y⟩ : ℂ)‖ ≤ |x| + |y| := by
  rw [Complex.norm_def, Complex.normSq_apply]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  nlinarith [sq_abs x, sq_abs y, abs_nonneg x, abs_nonneg y]

private lemma choose_arc_k_363 {v : ℝ} (hv0 : 0 ≤ v) (hvpi : v ≤ Real.pi) :
    ∃ k : Fin 28, |v - ((k.val : ℝ) + 1 / 2) * Real.pi / 28| ≤ Real.pi / 56 := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  set t := 28 * v / Real.pi
  have ht0 : 0 ≤ t := by positivity
  have ht28 : t ≤ 28 := by
    dsimp [t]; rw [div_le_iff₀ hpi_pos]; linarith
  by_cases htop : t = 28
  · refine ⟨⟨27, by norm_num⟩, ?_⟩
    have hv_eq : v = Real.pi := by
      have : 28 * v = 28 * Real.pi := by dsimp [t] at htop; rwa [div_eq_iff hpi_pos.ne'] at htop
      linarith
    rw [hv_eq]
    change |Real.pi - ((27 : ℝ) + 1 / 2) * Real.pi / 28| ≤ Real.pi / 56
    rw [show Real.pi - ((27 : ℝ) + 1 / 2) * Real.pi / 28 = Real.pi / 56 by ring,
        abs_of_pos (div_pos hpi_pos (by norm_num : (0 : ℝ) < 56))]
  · have ht_lt : t < 28 := lt_of_le_of_ne ht28 htop
    have hk_lt : Nat.floor t < 28 := (Nat.floor_lt ht0).mpr ht_lt
    refine ⟨⟨Nat.floor t, hk_lt⟩, ?_⟩
    have hfl_lo : (Nat.floor t : ℝ) ≤ t := Nat.floor_le ht0
    have hfl_hi : t < (Nat.floor t : ℝ) + 1 := Nat.lt_floor_add_one t
    have hdiff : v - ((Nat.floor t : ℝ) + 1 / 2) * Real.pi / 28 =
        (t - ((Nat.floor t : ℝ) + 1 / 2)) * (Real.pi / 28) := by
      dsimp [t]; field_simp
    rw [hdiff, abs_mul, abs_of_pos (div_pos hpi_pos (by norm_num : (0 : ℝ) < 28))]
    have h1 : |t - ((Nat.floor t : ℝ) + 1 / 2)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h2 := mul_le_mul_of_nonneg_right h1 (div_pos hpi_pos (by norm_num : (0 : ℝ) < 28)).le
    linarith

private lemma isFloat64_half_363 : IsFloat64 (1 / 2 : ℝ) := by
  have := isFloat64_dyadic_363 1 (-1) (by norm_num) (by norm_num) (by norm_num)
  convert this using 1; norm_num

private lemma isFloat64_5_363 : IsFloat64 (5 : ℝ) := by
  have := isFloat64_nat_363 5 (by norm_num); norm_num at this; exact this

private lemma isFloat64_10_363 : IsFloat64 (10 : ℝ) := by
  have := isFloat64_nat_363 10 (by norm_num); norm_num at this; exact this

private lemma isFloat64_28_363 : IsFloat64 (28 : ℝ) := by
  have := isFloat64_nat_363 28 (by norm_num); norm_num at this; exact this

private lemma isFloat64_2m1_363 (m : ℕ) (hm : m ≤ 14) : IsFloat64 (2 * (m : ℝ) + 1) := by
  have := isFloat64_nat_363 (2 * m + 1) (by omega); push_cast at this; exact this

private lemma add_half_eq_363 (M : ArithModel) (m : ℕ) (hm : m ≤ 30) :
    M.add_rn (toFloat M (m : ℝ)) (toFloat M (1 / 2)) =
      .finite ((m : ℝ) + 1 / 2) (isFloat64_half_add_363 m hm) := by
  rw [toFloat_exact_363 M (isFloat64_nat_363 m hm), toFloat_exact_363 M isFloat64_half_363]
  exact add_rn_exact_363 M (isFloat64_half_add_363 m hm)

private lemma mul_two_half_eq_363 (M : ArithModel) (m : ℕ) (hm : m ≤ 14) :
    M.mul_rn (.finite ((m : ℝ) + 1 / 2) (isFloat64_half_add_363 m (by omega))) float64Two =
      .finite (2 * (m : ℝ) + 1) (isFloat64_2m1_363 m hm) := by
  have heq : ((m : ℝ) + 1 / 2) * 2 = 2 * (m : ℝ) + 1 := by ring
  have h := mul_rn_exact_363 M (hx := isFloat64_half_add_363 m (by omega))
    (hy := RoundingBallsAux.isFloat64_two) (by rw [heq]; exact isFloat64_2m1_363 m hm)
  dsimp only [float64Two]
  refine h.trans ?_
  congr 1

private lemma rn_nonneg_363 (M : ArithModel) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ M.rn x := by
  by_contra hneg; push Not at hneg
  have h0 := M.rn_nearest x 0 RoundingBallsAux.isFloat64_zero.1
  rw [zero_sub, abs_neg, abs_of_nonneg hx, abs_of_neg (by linarith)] at h0
  linarith

private lemma div_rn_fin_nn_363 (M : ArithModel) {x y : ℝ} {hx : IsFloat64 x} {hy : IsFloat64 y}
    (hx0 : 0 ≤ x) (hy0 : 0 < y) (hb : x / y ≤ (10 : ℝ) ^ 10) :
    ∃ (z : ℝ) (hz : IsFloat64 z), M.div_rn (.finite x hx) (.finite y hy) = .finite z hz ∧
      0 ≤ z ∧ |z - x / y| ≤ u * (x / y) + etaMin / 2 := by
  have hq : 0 ≤ x / y := div_nonneg hx0 hy0.le
  obtain ⟨z, hz, heq, herr⟩ := div_rn_fin_363 M (hx := hx) (hy := hy) hy0.ne'
    (by rw [abs_of_nonneg hq]; exact hb)
  rw [abs_of_nonneg hq] at herr
  have hznn : 0 ≤ z := by
    have h := heq
    rw [M.div_rn_fin x hx y hy hy0.ne'] at h
    unfold roundRNVal at h
    split_ifs at h
    injection h with h'; rw [← h']; exact rn_nonneg_363 M hq
  exact ⟨z, hz, heq, hznn, herr⟩

private lemma mul_rn_fin_nn_363 (M : ArithModel) {x y : ℝ} {hx : IsFloat64 x} {hy : IsFloat64 y}
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hb : x * y ≤ (10 : ℝ) ^ 10) :
    ∃ (z : ℝ) (hz : IsFloat64 z), M.mul_rn (.finite x hx) (.finite y hy) = .finite z hz ∧
      0 ≤ z ∧ |z - x * y| ≤ u * (x * y) + etaMin / 2 := by
  have hp : 0 ≤ x * y := mul_nonneg hx0 hy0
  obtain ⟨z, hz, heq, herr⟩ := mul_rn_fin_363 M (hx := hx) (hy := hy)
    (by rw [abs_of_nonneg hp]; exact hb)
  rw [abs_of_nonneg hp] at herr
  have hznn : 0 ≤ z := by
    have h := heq
    rw [M.mul_rn_eq] at h; dsimp only [ieeeMul, roundRNVal] at h
    split_ifs at h
    injection h with h'; rw [← h']; exact rn_nonneg_363 M hp
  exact ⟨z, hz, heq, hznn, herr⟩

private lemma one_le_u_mul_pos_363 (c : ℝ) (hc : 1 / 20 ≤ c) :
    etaMin / 2 ≤ u * c := by
  have hη := etaMin_half_le_u_div_100_363
  have h1 : u / 100 ≤ u * (1 / 20) := by linarith [u_pos_363]
  have h2 : u * (1 / 20) ≤ u * c := mul_le_mul_of_nonneg_left hc u_pos_363.le
  linarith

private lemma part_a_center_363 (M : ArithModel) (L : ArithLibsV5) (hO : OutsideFactsV5 M L)
    (sCos sSin : ℕ) (k : Fin 28)
    {a b av bv : ℝ} {hav : IsFloat64 av} {hbv : IsFloat64 bv}
    (ha_lo : 1 ≤ a) (ha_hi : a ≤ 8) (hb_le_a : b ≤ a) (hb_lo : 2 / 5 ≤ b)
    (hav_err : |av - a| ≤ 6 * u * a) (hbv_err : |bv - b| ≤ 6 * u * a) :
    let vk : ℝ := ((k.val : ℝ) + 1 / 2) * Real.pi / 28
    let th := M.div_rn (M.mul_rn (M.add_rn (toFloat M (k.val : ℝ)) (toFloat M (1 / 2)))
      (toFloat M piDouble)) (toFloat M (28 : ℝ))
    ∃ (cx cy : ℝ) (hcx : IsFloat64 cx) (hcy : IsFloat64 cy),
      M.mul_rn (.finite av hav) (libValue M (L.cos sCos) th) = .finite cx hcx ∧
      M.mul_rn (.finite bv hbv) (libValue M (L.sin sSin) th) = .finite cy hcy ∧
      |cx - a * Real.cos vk| ≤ 28 * u * a ∧ |cy - b * Real.sin vk| ≤ 28 * u * a := by
  intro vk th
  have hu_pos := u_pos_363; have hu_lt := u_lt_363
  have hη := etaMin_half_le_u_div_100_363
  have hua : 0 ≤ u * a := mul_nonneg hu_pos.le (by linarith)
  have hpiD_lo : 3 < piDouble := by unfold piDouble; norm_num
  have hpiD_hi : piDouble < 3.15 := by unfold piDouble; norm_num
  have hkh_lo : (1 / 2 : ℝ) ≤ (k.val : ℝ) + 1 / 2 := by linarith [Nat.cast_nonneg (α := ℝ) k.val]
  have hkh_hi : (k.val : ℝ) + 1 / 2 ≤ 27.5 := by
    have : (k.val : ℝ) ≤ 27 := by exact_mod_cast Nat.lt_succ_iff.mp k.isLt
    linarith
  have hkhpi_lo : (1 : ℝ) ≤ ((k.val : ℝ) + 1 / 2) * piDouble := by
    calc (1 : ℝ) ≤ (1 / 2) * 3 := by norm_num
      _ ≤ _ := mul_le_mul hkh_lo hpiD_lo.le (by norm_num) (by linarith)
  have hkhpi_hi : ((k.val : ℝ) + 1 / 2) * piDouble ≤ 90 := by
    calc ((k.val : ℝ) + 1 / 2) * piDouble ≤ 27.5 * 3.15 := mul_le_mul hkh_hi hpiD_hi.le (by linarith) (by norm_num)
      _ ≤ 90 := by norm_num
  obtain ⟨m1, hm1, heq_m1, hm1_nn, herr_m1⟩ := mul_rn_fin_nn_363 M
    (hx := isFloat64_half_add_363 k.val (by omega)) (hy := isFloat64_piDouble_363)
    (by linarith) (by linarith) (by linarith)
  have hm1_hi : m1 ≤ 91 := by
    have := mul_le_mul_of_nonneg_left hkhpi_hi hu_pos.le
    linarith [(abs_le.mp herr_m1).2]
  obtain ⟨tv, htv, heq_tv, htv_nn, herr_tv⟩ := div_rn_fin_nn_363 M
    (hx := hm1) (hy := isFloat64_28_363) hm1_nn (by norm_num) (by linarith)
  have hth_eq : th = .finite tv htv := by
    dsimp only [th]
    rw [add_half_eq_363 M k.val (by omega), toFloat_exact_363 M isFloat64_piDouble_363,
        toFloat_exact_363 M isFloat64_28_363, heq_m1, heq_tv]
  have htv_err : |tv - vk| ≤ 12 * u := by
    have htri1 := abs_sub_le m1 (((k.val : ℝ) + 1 / 2) * piDouble) (((k.val : ℝ) + 1 / 2) * Real.pi)
    have hpi_d : |((k.val : ℝ) + 1 / 2) * piDouble - ((k.val : ℝ) + 1 / 2) * Real.pi| ≤ 55 * u := by
      rw [← mul_sub, abs_mul, abs_of_pos (by linarith : 0 < (k.val : ℝ) + 1 / 2)]
      calc ((k.val : ℝ) + 1 / 2) * |piDouble - Real.pi|
          ≤ 27.5 * (2 * u) := mul_le_mul hkh_hi piDouble_err_363 (abs_nonneg _) (by norm_num)
        _ = 55 * u := by ring
    have hm1_pi : |m1 - ((k.val : ℝ) + 1 / 2) * Real.pi| ≤ 146 * u := by
      have := mul_le_mul_of_nonneg_left hkhpi_hi hu_pos.le
      linarith
    have h2 : |m1 / 28 - vk| ≤ 6 * u := by
      rw [show m1 / 28 - vk = (m1 - ((k.val : ℝ) + 1 / 2) * Real.pi) / 28 by dsimp [vk]; ring,
          abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 28)]
      linarith
    have h3 : u * (m1 / 28) ≤ 4 * u := by
      have := mul_le_mul_of_nonneg_left (by linarith : m1 / 28 ≤ 4) hu_pos.le
      linarith
    linarith [abs_sub_le tv (m1 / 28) vk]

  have trig_step : ∀ (f g : ℝ → ℝ),
      (∀ x, OutsideFactsV2.RelErrBound 4 (g x) (f x)) →
      (∀ x, |g x| ≤ 1) →
      (∀ x y, |g x - g y| ≤ |x - y|) →
      ∃ (z : ℝ) (hz : IsFloat64 z), toFloat M (f tv) = .finite z hz ∧
        |z - g vk| ≤ 19 * u ∧ |z| ≤ 11 / 10 := by
    intro f g hrel hbd hlip
    have hf_err := relErrBound_abs_err_363 (by norm_num) (hrel tv)
      (le_trans (hbd tv) (by linarith [omegaMax_gt_363]))
    have hf_le : |f tv - g tv| ≤ 5 * u := by
      have := mul_le_mul_of_nonneg_left (hbd tv) (by linarith : 0 ≤ 4 * u)
      linarith [pow_neg999_le_u_363]
    have hf_abs : |f tv| ≤ 11 / 10 := by
      linarith [abs_sub_abs_le_abs_sub (f tv) (g tv), hbd tv]
    obtain ⟨z, hz, heq_z, herr_z⟩ := toFloat_fin_abs_err_363 M (x := f tv) (by linarith)
    have hmul : u * |f tv| ≤ (11 / 10 : ℝ) * u := by
      have := mul_le_mul_of_nonneg_left hf_abs hu_pos.le; linarith
    have hz_err : |z - g vk| ≤ 19 * u := by
      linarith [abs_sub_le z (f tv) (g tv), abs_sub_le z (g tv) (g vk), hlip tv vk]
    have hz_abs : |z| ≤ 11 / 10 := by
      linarith [abs_sub_abs_le_abs_sub z (g vk), hbd vk]
    exact ⟨z, hz, heq_z, hz_err, hz_abs⟩
  obtain ⟨ch, hch, heq_ch, hch_err, hch_abs⟩ :=
    trig_step (L.cos sCos) Real.cos (hO.out10_lib_funcs.2.2.1 sCos) Real.abs_cos_le_one Real.abs_cos_sub_cos_le
  obtain ⟨sh, hsh, heq_sh, hsh_err, hsh_abs⟩ :=
    trig_step (L.sin sSin) Real.sin (hO.out10_lib_funcs.2.1 sSin) Real.abs_sin_le_one Real.abs_sin_sub_sin_le

  have hav_pos : 0 < av := by
    have := mul_le_mul_of_nonneg_right (by linarith : 6 * u ≤ 1 / 2) (by linarith : 0 ≤ a)
    linarith [(abs_le.mp hav_err).1]
  have hav_hi : av ≤ (11 / 10 : ℝ) * a := by
    have := mul_le_mul_of_nonneg_right (by linarith : 6 * u ≤ 1 / 10) (by linarith : 0 ≤ a)
    linarith [(abs_le.mp hav_err).2]
  have hbv_pos : 0 < bv := by
    have := mul_le_mul (by linarith : 6 * u ≤ 1 / 40) ha_hi (by linarith) (by norm_num)
    linarith [(abs_le.mp hbv_err).1]
  have hbv_hi : bv ≤ (11 / 10 : ℝ) * a := by
    have := mul_le_mul_of_nonneg_right (by linarith : 6 * u ≤ 1 / 10) (by linarith : 0 ≤ a)
    linarith [(abs_le.mp hbv_err).2]
  have mul_step : ∀ (p pv q qv : ℝ) (hpv : IsFloat64 pv) (hqv : IsFloat64 qv),
      0 ≤ p → p ≤ a → 0 < pv → pv ≤ (11 / 10 : ℝ) * a → |pv - p| ≤ 6 * u * a →
      |qv - q| ≤ 19 * u → |qv| ≤ 11 / 10 →
      ∃ (z : ℝ) (hz : IsFloat64 z), M.mul_rn (.finite pv hpv) (.finite qv hqv) = .finite z hz ∧
        |z - p * q| ≤ 28 * u * a := by
    intro p pv q qv hpv hqv hp0 hpa hpv0 hpva hpve hqe hqa
    have hprod_le : |pv * qv| ≤ (11 / 10 : ℝ) * a * (11 / 10) := by
      rw [abs_mul, abs_of_pos hpv0]
      exact mul_le_mul hpva hqa (abs_nonneg _) (by linarith)
    obtain ⟨z, hz, heq_z, herr_z⟩ := mul_rn_fin_363 M (hx := hpv) (hy := hqv) (by linarith)
    have h1 : |pv - p| * |qv| ≤ 6 * u * a * (11 / 10) :=
      mul_le_mul hpve hqa (abs_nonneg _) (by positivity)
    have h2 : p * |qv - q| ≤ a * (19 * u) := by
      calc p * |qv - q| ≤ a * |qv - q| := mul_le_mul_of_nonneg_right hpa (abs_nonneg _)
        _ ≤ a * (19 * u) := mul_le_mul_of_nonneg_left hqe (by linarith)
    have h3 : |pv * qv - p * q| ≤ |pv - p| * |qv| + p * |qv - q| := by
      rw [show pv * qv - p * q = (pv - p) * qv + p * (qv - q) by ring]
      calc |(pv - p) * qv + p * (qv - q)| ≤ |(pv - p) * qv| + |p * (qv - q)| := abs_add_le _ _
        _ = |pv - p| * |qv| + p * |qv - q| := by rw [abs_mul, abs_mul, abs_of_nonneg hp0]
    have h4 : u * |pv * qv| ≤ u * ((11 / 10 : ℝ) * a * (11 / 10)) :=
      mul_le_mul_of_nonneg_left hprod_le hu_pos.le
    have h5 : etaMin / 2 ≤ (1 / 100 : ℝ) * u * a := by
      have := mul_le_mul_of_nonneg_left ha_lo (by positivity : 0 ≤ (1 / 100 : ℝ) * u); linarith
    exact ⟨z, hz, heq_z, by linarith [abs_sub_le z (pv * qv) (p * q)]⟩
  obtain ⟨cx, hcx, heq_cx, hcx_err⟩ := mul_step a av (Real.cos vk) ch hav hch (by linarith) le_rfl hav_pos hav_hi hav_err hch_err hch_abs
  obtain ⟨cy, hcy, heq_cy, hcy_err⟩ := mul_step b bv (Real.sin vk) sh hbv hsh (by linarith) hb_le_a hbv_pos hbv_hi hbv_err hsh_err hsh_abs
  refine ⟨cx, cy, hcx, hcy, ?_, ?_, hcx_err, hcy_err⟩
  · rw [hth_eq]; dsimp only [libValue]; rw [heq_ch, heq_cx]
  · rw [hth_eq]; dsimp only [libValue]; rw [heq_sh, heq_cy]

private lemma part_a_rad_363 (M : ArithModel) {a av : ℝ} {hav : IsFloat64 av}
    (ha_lo : 1 ≤ a) (ha_hi : a ≤ 8)
    (hav_lo : (1 - 6 * u) * a ≤ av) (hav_hi : av ≤ (1 + 6 * u) * a) :
    ∃ (rad : ℝ) (hrad : IsFloat64 rad),
      M.mul_rn (M.div_rn (M.div_rn (M.mul_rn (.finite av hav) (toFloat M piDouble))
        (toFloat M (28 : ℝ))) float64Two) (M.add_rn float64One (toFloat M (1 / 10 ^ 12))) =
        .finite rad hrad ∧
      a * Real.pi / 56 + 56 * u * a ≤ rad := by
  have hu_pos := u_pos_363; have hu_lt := u_lt_363
  have hua : 0 ≤ u * a := mul_nonneg hu_pos.le (by linarith)
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hpiD_lo : Real.pi - 2 * u ≤ piDouble := by linarith [(abs_le.mp piDouble_err_363).1]
  have hpiD_pos : 0 < piDouble := by unfold piDouble; norm_num
  have hpiD_hi : piDouble < 3.15 := by unfold piDouble; norm_num
  have hapi_lo : (3 : ℝ) ≤ a * Real.pi := by
    calc (3 : ℝ) = 1 * 3 := by norm_num
      _ ≤ a * Real.pi := mul_le_mul ha_lo (by linarith) (by norm_num) (by linarith)
  have hapi_hi : a * Real.pi ≤ 26 := by
    calc a * Real.pi ≤ 8 * 3.15 := mul_le_mul ha_hi hpi_hi.le (by linarith) (by norm_num)
      _ ≤ 26 := by norm_num
  have hη56 : etaMin / 2 ≤ u * (a * Real.pi / 56) := one_le_u_mul_pos_363 _ (by linarith)
  have hav_pos : 0 < av := by
    have := mul_le_mul_of_nonneg_right (by linarith : (1 / 2 : ℝ) ≤ 1 - 6 * u) (by linarith : 0 ≤ a)
    linarith
  have hav_hi9 : av ≤ 9 := by
    have := mul_le_mul_of_nonneg_right (by linarith : 1 + 6 * u ≤ 9 / 8) (by linarith : 0 ≤ a)
    linarith
  have havpi_hi : av * piDouble ≤ 29 := by
    calc av * piDouble ≤ 9 * 3.15 := mul_le_mul hav_hi9 hpiD_hi.le hpiD_pos.le (by norm_num)
      _ ≤ 29 := by norm_num
  obtain ⟨r1, hr1, heq_r1, hr1_nn, herr_r1⟩ := mul_rn_fin_nn_363 M
    (hx := hav) (hy := isFloat64_piDouble_363) hav_pos.le hpiD_pos.le (by linarith)
  have hr1_lo : (1 - 9 * u) * (a * Real.pi) ≤ r1 := by
    have hp : (1 - u) * Real.pi ≤ piDouble := by
      have := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ Real.pi) hu_pos.le; linarith
    have h1 : (1 - 6 * u) * a * ((1 - u) * Real.pi) ≤ av * piDouble :=
      mul_le_mul hav_lo hp (by have := mul_le_mul_of_nonneg_right (by linarith : 0 ≤ 1 - u) Real.pi_pos.le; linarith) hav_pos.le
    have h4 : 1 - 8 * u ≤ (1 - u) * (1 - 6 * u) * (1 - u) := by
      have h4a : 1 - 7 * u ≤ (1 - u) * (1 - 6 * u) := by
        have : 0 ≤ 6 * u * u := mul_nonneg (by linarith) hu_pos.le; linarith
      have h4b : 1 - 8 * u ≤ (1 - 7 * u) * (1 - u) := by
        have : 0 ≤ 7 * u * u := mul_nonneg (by linarith) hu_pos.le; linarith
      linarith [mul_le_mul_of_nonneg_right h4a (by linarith : 0 ≤ 1 - u)]
    have h5 : (1 - 8 * u) * (a * Real.pi) ≤ (1 - u) * (av * piDouble) := by
      calc (1 - 8 * u) * (a * Real.pi)
          ≤ (1 - u) * (1 - 6 * u) * (1 - u) * (a * Real.pi) := mul_le_mul_of_nonneg_right h4 (by linarith)
        _ = (1 - u) * ((1 - 6 * u) * a * ((1 - u) * Real.pi)) := by ring
        _ ≤ (1 - u) * (av * piDouble) := mul_le_mul_of_nonneg_left h1 (by linarith)
    have hη1 : etaMin / 2 ≤ u * (a * Real.pi) := by
      have := mul_le_mul_of_nonneg_left (by linarith : a * Real.pi / 56 ≤ a * Real.pi) hu_pos.le; linarith
    linarith [(abs_le.mp herr_r1).1]
  have hr1_hi : r1 ≤ 30 := by
    have := mul_le_mul_of_nonneg_left havpi_hi hu_pos.le
    linarith [(abs_le.mp herr_r1).2, etaMin_half_le_u_363]
  obtain ⟨r2, hr2, heq_r2, hr2_nn, herr_r2⟩ := div_rn_fin_nn_363 M
    (hx := hr1) (hy := isFloat64_28_363) hr1_nn (by norm_num) (by linarith)
  have hr2_lo : (1 - 11 * u) * (a * Real.pi / 28) ≤ r2 := by
    have h3 : 1 - 10 * u ≤ (1 - u) * (1 - 9 * u) := by
      have : 0 ≤ 9 * u * u := mul_nonneg (by linarith) hu_pos.le; linarith
    have h4 : (1 - 10 * u) * (a * Real.pi / 28) ≤ (1 - u) * (r1 / 28) := by
      calc (1 - 10 * u) * (a * Real.pi / 28)
          ≤ (1 - u) * (1 - 9 * u) * (a * Real.pi / 28) := mul_le_mul_of_nonneg_right h3 (by linarith)
        _ = (1 - u) * ((1 - 9 * u) * (a * Real.pi) / 28) := by ring
        _ ≤ (1 - u) * (r1 / 28) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hr1_lo (by norm_num)) (by linarith)
    have hη2 : etaMin / 2 ≤ u * (a * Real.pi / 28) := by
      have := mul_le_mul_of_nonneg_left (by linarith : a * Real.pi / 56 ≤ a * Real.pi / 28) hu_pos.le; linarith
    linarith [(abs_le.mp herr_r2).1]
  have hr2_hi : r2 ≤ 3 / 2 := by
    have := mul_le_mul_of_nonneg_left (by linarith : r1 / 28 ≤ 30 / 28) hu_pos.le
    linarith [(abs_le.mp herr_r2).2, etaMin_half_le_u_363]
  obtain ⟨r3, hr3, heq_r3, hr3_nn, herr_r3⟩ := div_rn_fin_nn_363 M
    (hx := hr2) (hy := RoundingBallsAux.isFloat64_two) hr2_nn (by norm_num) (by linarith)
  have hr3_lo : (1 - 13 * u) * (a * Real.pi / 56) ≤ r3 := by
    have h3 : 1 - 12 * u ≤ (1 - u) * (1 - 11 * u) := by
      have : 0 ≤ 11 * u * u := mul_nonneg (by linarith) hu_pos.le; linarith
    have h4 : (1 - 12 * u) * (a * Real.pi / 56) ≤ (1 - u) * (r2 / 2) := by
      calc (1 - 12 * u) * (a * Real.pi / 56)
          ≤ (1 - u) * (1 - 11 * u) * (a * Real.pi / 56) := mul_le_mul_of_nonneg_right h3 (by linarith)
        _ = (1 - u) * ((1 - 11 * u) * (a * Real.pi / 28) / 2) := by ring
        _ ≤ (1 - u) * (r2 / 2) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hr2_lo (by norm_num)) (by linarith)
    linarith [(abs_le.mp herr_r3).1]
  have hr3_hi : r3 ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (by linarith : r2 / 2 ≤ 1) hu_pos.le
    linarith [(abs_le.mp herr_r3).2, etaMin_half_le_u_363]
  obtain ⟨fac, hfac, heq_fac, hfac_lo, hfac_hi⟩ := one_add_1e12_bounds_363 M
  have hfac_pos : 0 < fac := by linarith
  have hrfac_hi : r3 * fac ≤ 2 := by
    calc r3 * fac ≤ 1 * (1 + 2 / (10 : ℝ) ^ 12) := mul_le_mul hr3_hi hfac_hi hfac_pos.le (by norm_num)
      _ ≤ 2 := by norm_num
  obtain ⟨rad, hrad, heq_rad, _, herr_rad⟩ := mul_rn_fin_nn_363 M
    (hx := hr3) (hy := hfac) hr3_nn hfac_pos.le (by linarith)
  have hrad_lo : a * Real.pi / 56 + 56 * u * a ≤ rad := by
    have h3a : 1 - 14 * u ≤ (1 - u) * (1 - 13 * u) := by
      have : 0 ≤ 13 * u * u := mul_nonneg (by linarith) hu_pos.le; linarith
    have h3b : 1 + 9 / (10 : ℝ) ^ 13 ≤ (1 - 14 * u) * (1 + 1 / (10 : ℝ) ^ 12 - 2 * u) := by
      have hterm : 14 * u * (1 + 1 / (10 : ℝ) ^ 12 - 2 * u) ≤ 28 * u := by
        have := mul_le_mul_of_nonneg_left (by linarith : 1 + 1 / (10 : ℝ) ^ 12 - 2 * u ≤ 2) (by linarith : 0 ≤ 14 * u)
        linarith
      linarith
    have h3 : 1 + 9 / (10 : ℝ) ^ 13 ≤ (1 - u) * (1 - 13 * u) * (1 + 1 / (10 : ℝ) ^ 12 - 2 * u) := by
      linarith [mul_le_mul_of_nonneg_right h3a (by linarith : 0 ≤ 1 + 1 / (10 : ℝ) ^ 12 - 2 * u)]
    have h4 : (1 + 9 / (10 : ℝ) ^ 13) * (a * Real.pi / 56) ≤ (1 - u) * (r3 * fac) := by
      calc (1 + 9 / (10 : ℝ) ^ 13) * (a * Real.pi / 56)
          ≤ (1 - u) * (1 - 13 * u) * (1 + 1 / (10 : ℝ) ^ 12 - 2 * u) * (a * Real.pi / 56) :=
            mul_le_mul_of_nonneg_right h3 (by linarith)
        _ = (1 - u) * (((1 - 13 * u) * (a * Real.pi / 56)) * (1 + 1 / (10 : ℝ) ^ 12 - 2 * u)) := by ring
        _ ≤ (1 - u) * (r3 * fac) := mul_le_mul_of_nonneg_left
            (mul_le_mul hr3_lo hfac_lo (by linarith) hr3_nn) (by linarith)
    have h5 : 57 * u * a ≤ 9 / (10 : ℝ) ^ 13 * (a * Real.pi / 56) := by
      have : 57 * u ≤ 9 / (10 : ℝ) ^ 13 * (Real.pi / 56) := by linarith [u_lt_tight_363]
      calc 57 * u * a ≤ (9 / (10 : ℝ) ^ 13 * (Real.pi / 56)) * a := mul_le_mul_of_nonneg_right this (by linarith)
        _ = 9 / (10 : ℝ) ^ 13 * (a * Real.pi / 56) := by ring
    have h6 : u * (a * Real.pi / 56) ≤ u * a :=
      mul_le_mul_of_nonneg_left (by linarith : a * Real.pi / 56 ≤ a) hu_pos.le
    linarith [(abs_le.mp herr_rad).1]
  refine ⟨rad, hrad, ?_, hrad_lo⟩
  rw [toFloat_exact_363 M isFloat64_piDouble_363, toFloat_exact_363 M isFloat64_28_363]
  dsimp only [float64Two]
  rw [heq_r1, heq_r2, heq_r3, heq_fac, heq_rad]

private lemma part_a_363 (M : ArithModel) (L : ArithLibsV5) (hO : OutsideFactsV5 M L)
    (sCos sSin : ℕ) (e : Fin 6) (v : ℝ) (hv0 : 0 ≤ v) (hvpi : v ≤ Real.pi) :
    let rho := ellipsesRat e
    let a := (rho + 1 / rho) / 2
    let b := (rho - 1 / rho) / 2
    ∃ k : Fin 28,
      (ellipseBoundary M L sCos sSin (ellipsesHeld M e) 28 k).InDisc
        ⟨a * Real.cos v, b * Real.sin v⟩ := by
  obtain ⟨ha_lo, ha_hi, hb_lo, hb_le_a, _, av, bv, hav, hbv, heq_a, heq_b, hav_err, hbv_err,
    hav_lo, hav_hi, _, _⟩ := ellipse_ab_held_363 M e
  set rho := ellipsesRat e; set a := (rho + 1 / rho) / 2; set b := (rho - 1 / rho) / 2
  obtain ⟨k, hk_dist⟩ := choose_arc_k_363 hv0 hvpi
  obtain ⟨cx, cy, hcx, hcy, heq_cx, heq_cy, hcx_err, hcy_err⟩ :=
    part_a_center_363 M L hO sCos sSin k ha_lo ha_hi hb_le_a hb_lo hav_err hbv_err
  obtain ⟨rad, hrad, heq_rad, hrad_lo⟩ := part_a_rad_363 M ha_lo ha_hi hav_lo hav_hi
  refine ⟨k, ?_⟩
  unfold ellipseBoundary
  dsimp only [Disc.InDisc, CF.IsFin, CF.val, Float64Val.IsFin, Float64Val.val]
  simp only [Nat.cast_ofNat]
  rw [heq_a, heq_b, heq_cx, heq_cy, heq_rad]
  refine ⟨⟨trivial, trivial⟩, trivial, ?_⟩
  set vk : ℝ := ((k.val : ℝ) + 1 / 2) * Real.pi / 28
  have h1 : ‖(⟨a * Real.cos v, b * Real.sin v⟩ : ℂ) - ⟨a * Real.cos vk, b * Real.sin vk⟩‖ ≤
      a * Real.pi / 56 := by
    calc _ ≤ a * |v - vk| := ellipse_arc_dist_363 (by linarith) (by linarith) hb_le_a v vk
      _ ≤ a * (Real.pi / 56) := mul_le_mul_of_nonneg_left hk_dist (by linarith)
      _ = a * Real.pi / 56 := by ring
  have h2 : ‖(⟨a * Real.cos vk, b * Real.sin vk⟩ : ℂ) - ⟨cx, cy⟩‖ ≤ 56 * u * a := by
    change ‖(⟨a * Real.cos vk - cx, b * Real.sin vk - cy⟩ : ℂ)‖ ≤ _
    calc _ ≤ |a * Real.cos vk - cx| + |b * Real.sin vk - cy| := complex_norm_le_abs_sum_363 _ _
      _ = |cx - a * Real.cos vk| + |cy - b * Real.sin vk| := by
        rw [abs_sub_comm (a * Real.cos vk) cx, abs_sub_comm (b * Real.sin vk) cy]
      _ ≤ 28 * u * a + 28 * u * a := add_le_add hcx_err hcy_err
      _ = 56 * u * a := by ring
  linarith [norm_sub_le_norm_sub_add_norm_sub (⟨a * Real.cos v, b * Real.sin v⟩ : ℂ)
    ⟨a * Real.cos vk, b * Real.sin vk⟩ ⟨cx, cy⟩]

private lemma choose_grid_kj_363 {tx ty : ℝ} (htx0 : 0 ≤ tx) (hty0 : 0 ≤ ty)
    (hsq : tx ^ 2 + ty ^ 2 ≤ 1) :
    ∃ k j : Fin 5,
      (k.val : ℝ) / 5 ≤ tx ∧ tx ≤ ((k.val : ℝ) + 1) / 5 ∧
      (j.val : ℝ) / 5 ≤ ty ∧ ty ≤ ((j.val : ℝ) + 1) / 5 ∧
      k.val * k.val + j.val * j.val ≤ 24 := by
  have htx1 : tx ≤ 1 := by nlinarith
  have hty1 : ty ≤ 1 := by nlinarith
  have pick : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ∃ k : Fin 5, (k.val : ℝ) / 5 ≤ t ∧ t ≤ ((k.val : ℝ) + 1) / 5 ∧
        (0 < t → (k.val : ℝ) / 5 < t) := by
    intro t ht0 ht1
    by_cases h1 : t ≤ 1 / 5
    · exact ⟨⟨0, by norm_num⟩, by norm_num; linarith, by norm_num; linarith, fun h => by norm_num; linarith⟩
    · by_cases h2 : t ≤ 2 / 5
      · exact ⟨⟨1, by norm_num⟩, by norm_num; linarith, by norm_num; linarith, fun _ => by norm_num; linarith⟩
      · by_cases h3 : t ≤ 3 / 5
        · exact ⟨⟨2, by norm_num⟩, by norm_num; linarith, by norm_num; linarith, fun _ => by norm_num; linarith⟩
        · by_cases h4 : t ≤ 4 / 5
          · exact ⟨⟨3, by norm_num⟩, by norm_num; linarith, by norm_num; linarith, fun _ => by norm_num; linarith⟩
          · exact ⟨⟨4, by norm_num⟩, by norm_num; linarith, by norm_num; linarith, fun _ => by norm_num; linarith⟩
  obtain ⟨k, hk_lo, hk_hi, hk_lt⟩ := pick tx htx0 htx1
  obtain ⟨j, hj_lo, hj_hi, hj_lt⟩ := pick ty hty0 hty1
  refine ⟨k, j, hk_lo, hk_hi, hj_lo, hj_hi, ?_⟩
  have hlt25 : ((k.val * k.val + j.val * j.val : ℕ) : ℝ) < 25 := by
    by_cases htx_z : tx = 0
    · have hk0 : k.val = 0 := by
        have : (k.val : ℝ) ≤ 0 := by linarith
        exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
      have hj4 : j.val ≤ 4 := Nat.lt_succ_iff.mp j.isLt
      rw [hk0]; push_cast
      have : j.val * j.val ≤ 16 := Nat.mul_le_mul hj4 hj4
      exact_mod_cast (by omega : 0 * 0 + j.val * j.val < 25)
    · by_cases hty_z : ty = 0
      · have hj0 : j.val = 0 := by
          have : (j.val : ℝ) ≤ 0 := by linarith
          exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
        have hk4 : k.val ≤ 4 := Nat.lt_succ_iff.mp k.isLt
        rw [hj0]; push_cast
        have : k.val * k.val ≤ 16 := Nat.mul_le_mul hk4 hk4
        exact_mod_cast (by omega : k.val * k.val + 0 * 0 < 25)
      · have hkx : (k.val : ℝ) / 5 < tx := hk_lt (lt_of_le_of_ne htx0 (Ne.symm htx_z))
        have hjy : (j.val : ℝ) / 5 < ty := hj_lt (lt_of_le_of_ne hty0 (Ne.symm hty_z))
        have h1 : ((k.val : ℝ) / 5) ^ 2 < tx ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k.val]
        have h2 : ((j.val : ℝ) / 5) ^ 2 < ty ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) j.val]
        push_cast; nlinarith
  have : k.val * k.val + j.val * j.val < 25 := by exact_mod_cast hlt25
  omega

private lemma hypot_mul_fac_lo_363 (M : ArithModel) (L : ArithLibsV5) (hO : OutsideFactsV5 M L)
    (sHyp : ℕ) {a d_ex hx hy : ℝ} {hhx : IsFloat64 hx} {hhy : IsFloat64 hy}
    (ha_lo : 1 ≤ a) (_ha_hi : a ≤ 8) (hd_ex_lo : a / 10 ≤ d_ex)
    (hd_err : d_ex - 2 * u * a ≤ Real.sqrt (hx ^ 2 + hy ^ 2))
    (hd_h_lo : a / 20 ≤ Real.sqrt (hx ^ 2 + hy ^ 2))
    (hd_h_hi : Real.sqrt (hx ^ 2 + hy ^ 2) ≤ 3) :
    ∃ (rad : ℝ) (hrad : IsFloat64 rad),
      M.mul_rn (libValue2 M (L.hypot sHyp) (.finite hx hhx) (.finite hy hhy))
        (M.add_rn float64One (toFloat M (1 / 10 ^ 12))) = .finite rad hrad ∧
      d_ex + 33 * u * a ≤ rad := by
  have hu_pos := u_pos_363; have hu_lt := u_lt_363
  have hua : 0 ≤ u * a := mul_nonneg hu_pos.le (by linarith only [ha_lo])
  set d_h := Real.sqrt (hx ^ 2 + hy ^ 2)
  have hhyp_err := relErrBound_abs_err_363 (by norm_num)
    (hO.out10_lib_funcs.2.2.2.2.2.2.2.2.2.2.2.1 sHyp hx hy)
    (by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; linarith only [hd_h_hi, omegaMax_gt_363])
  rw [abs_of_nonneg (Real.sqrt_nonneg _)] at hhyp_err
  have hhyp_lo : (1 - 5 * u) * d_h ≤ L.hypot sHyp hx hy := by
    have hpow : (2 : ℝ) ^ (-999 : ℤ) ≤ u * d_h := by
      have := mul_le_mul_of_nonneg_left (by linarith only [ha_lo, hd_h_lo] : (1 / 20 : ℝ) ≤ d_h) hu_pos.le
      linarith only [this, pow_neg999_le_u_div_20_363]
    linarith only [(abs_le.mp hhyp_err).1, hpow]
  have hhyp_hi : L.hypot sHyp hx hy ≤ 4 := by
    have := mul_le_mul_of_nonneg_left hd_h_hi (by linarith only [hu_pos] : 0 ≤ 4 * u)
    linarith only [(abs_le.mp hhyp_err).2, this, pow_neg999_le_u_363, hd_h_hi, hu_lt]
  have hhyp_pos : 0 < L.hypot sHyp hx hy := by
    have := mul_le_mul_of_nonneg_right (by linarith only [hu_lt] : (1 / 2 : ℝ) ≤ 1 - 5 * u) (by linarith only [ha_lo, hd_h_lo] : 0 ≤ d_h)
    linarith only [this, hhyp_lo, ha_lo, hd_h_lo]
  obtain ⟨hv, hhv, heq_hv, herr_hv⟩ := toFloat_fin_abs_err_363 M (x := L.hypot sHyp hx hy)
    (by rw [abs_of_pos hhyp_pos]; linarith only [hhyp_hi])
  rw [abs_of_pos hhyp_pos] at herr_hv
  have hhv_lo : (1 - 7 * u) * d_h ≤ hv := by
    have hη_dh : etaMin / 2 ≤ u * d_h := one_le_u_mul_pos_363 d_h (by linarith only [ha_lo, hd_h_lo])
    have h1 : 1 - 6 * u ≤ (1 - u) * (1 - 5 * u) := by
      have : 0 ≤ 5 * u * u := mul_nonneg (by linarith only [hu_pos]) hu_pos.le; linarith only [this]
    have h2 : (1 - 6 * u) * d_h ≤ (1 - u) * L.hypot sHyp hx hy := by
      calc (1 - 6 * u) * d_h ≤ (1 - u) * (1 - 5 * u) * d_h := mul_le_mul_of_nonneg_right h1 (by linarith only [ha_lo, hd_h_lo])
        _ = (1 - u) * ((1 - 5 * u) * d_h) := by ring
        _ ≤ (1 - u) * L.hypot sHyp hx hy := mul_le_mul_of_nonneg_left hhyp_lo (by linarith only [hu_lt])
    linarith only [(abs_le.mp herr_hv).1, h2, hη_dh]
  have hhv_pos : 0 < hv := by
    have := mul_le_mul_of_nonneg_right (by linarith only [hu_lt] : (1 / 2 : ℝ) ≤ 1 - 7 * u) (by linarith only [ha_lo, hd_h_lo] : 0 ≤ d_h)
    linarith only [this, hhv_lo, ha_lo, hd_h_lo]
  have hhv_hi : hv ≤ 5 := by
    have := mul_le_mul_of_nonneg_left hhyp_hi hu_pos.le
    linarith only [(abs_le.mp herr_hv).2, this, hhyp_hi, etaMin_half_le_u_363, hu_lt]
  obtain ⟨fac, hfac, heq_fac, hfac_lo, hfac_hi⟩ := one_add_1e12_bounds_363 M
  have hfac_pos : 0 < fac := by
    have h12 : (2 : ℝ) * (1 / 10 ^ 15) ≤ 1 / 10 ^ 12 := by norm_num
    linarith only [hfac_lo, h12, hu_lt]
  have hprod_hi : hv * fac ≤ 6 := by
    calc hv * fac ≤ 5 * (1 + 2 / (10 : ℝ) ^ 12) := mul_le_mul hhv_hi hfac_hi hfac_pos.le (by norm_num)
      _ ≤ 6 := by norm_num
  obtain ⟨rad, hrad, heq_rad, _, herr_rad⟩ := mul_rn_fin_nn_363 M
    (hx := hhv) (hy := hfac) hhv_pos.le hfac_pos.le (by linarith only [hprod_hi])
  have h3a : 1 - 8 * u ≤ (1 - u) * (1 - 7 * u) := by
    have : 0 ≤ 7 * u * u := mul_nonneg (by linarith only [hu_pos]) hu_pos.le; linarith only [this]
  have hfac_le2 : 1 + 1 / (10 : ℝ) ^ 12 - 2 * u ≤ 2 := by
    have h12 : (1 : ℝ) / 10 ^ 12 ≤ 1 := by norm_num
    linarith only [h12, hu_pos]
  have hfac_nn : 0 ≤ 1 + 1 / (10 : ℝ) ^ 12 - 2 * u := by
    have h12 : (2 : ℝ) * (1 / 10 ^ 15) ≤ 1 / 10 ^ 12 := by norm_num
    linarith only [h12, hu_lt]
  have h3b : 1 + 9 / (10 : ℝ) ^ 13 ≤ (1 - 8 * u) * (1 + 1 / (10 : ℝ) ^ 12 - 2 * u) := by
    have hterm := mul_le_mul_of_nonneg_left hfac_le2 (by linarith only [hu_pos] : 0 ≤ 8 * u)
    have hgap : (9 : ℝ) / 10 ^ 13 + 18 * (2 / 10 ^ 16) ≤ 1 / 10 ^ 12 := by norm_num
    linarith only [hterm, hgap, u_lt_tight_363]
  have h3 : 1 + 9 / (10 : ℝ) ^ 13 ≤ (1 - u) * (1 - 7 * u) * (1 + 1 / (10 : ℝ) ^ 12 - 2 * u) := by
    linarith only [h3b, mul_le_mul_of_nonneg_right h3a hfac_nn]
  have h4 : (1 + 9 / (10 : ℝ) ^ 13) * d_h ≤ (1 - u) * (hv * fac) := by
    calc (1 + 9 / (10 : ℝ) ^ 13) * d_h
        ≤ (1 - u) * (1 - 7 * u) * (1 + 1 / (10 : ℝ) ^ 12 - 2 * u) * d_h :=
          mul_le_mul_of_nonneg_right h3 (by linarith only [ha_lo, hd_h_lo])
      _ = (1 - u) * (((1 - 7 * u) * d_h) * (1 + 1 / (10 : ℝ) ^ 12 - 2 * u)) := by ring
      _ ≤ (1 - u) * (hv * fac) := mul_le_mul_of_nonneg_left
          (mul_le_mul hhv_lo hfac_lo hfac_nn hhv_pos.le) (by linarith only [hu_lt])
  have h5 : (1 + 9 / (10 : ℝ) ^ 13) * (d_ex - 2 * u * a) ≤ (1 + 9 / (10 : ℝ) ^ 13) * d_h :=
    mul_le_mul_of_nonneg_left hd_err (by norm_num)
  have h6 : 38 * u * a ≤ 9 / (10 : ℝ) ^ 13 * d_ex := by
    have h6a : 38 * u ≤ 9 / (10 : ℝ) ^ 14 := by
      have : (38 : ℝ) * (1 / 10 ^ 15) ≤ 9 / 10 ^ 14 := by norm_num
      linarith only [this, hu_lt]
    have h6b := mul_le_mul_of_nonneg_right h6a (by linarith only [ha_lo] : 0 ≤ a)
    have h6c := mul_le_mul_of_nonneg_left hd_ex_lo (by norm_num : (0 : ℝ) ≤ 9 / 10 ^ 13)
    linarith only [h6b, h6c]
  have h7 : (9 / (10 : ℝ) ^ 13) * (2 * u * a) ≤ u * a := by
    have := mul_le_mul_of_nonneg_right (by norm_num : (9 : ℝ) / 10 ^ 13 * 2 ≤ 1) hua
    linarith only [this]
  have h8 : etaMin / 2 ≤ u * a := by
    have := mul_le_mul_of_nonneg_left ha_lo hu_pos.le
    linarith only [this, etaMin_half_le_u_363]
  refine ⟨rad, hrad, ?_, by linarith only [(abs_le.mp herr_rad).1, h4, h5, h6, h7, h8]⟩
  dsimp only [libValue2]; rw [heq_hv, heq_fac, heq_rad]

private lemma part_b_rad_363 (M : ArithModel) (L : ArithLibsV5) (hO : OutsideFactsV5 M L)
    (sHyp : ℕ) {a b av bv : ℝ} {hav : IsFloat64 av} {hbv : IsFloat64 bv}
    (ha_lo : 1 ≤ a) (ha_hi : a ≤ 8) (hb_lo : 2 / 5 ≤ b) (hb_le_a : b ≤ a)
    (hav_err : |av - a| ≤ 6 * u * a) (hbv_err : |bv - b| ≤ 6 * u * a) :
    ∃ (hx hy rad : ℝ) (hhx : IsFloat64 hx) (hhy : IsFloat64 hy) (hrad : IsFloat64 rad),
      M.div_rn (.finite av hav) (toFloat M (10 : ℝ)) = .finite hx hhx ∧
      M.div_rn (M.div_rn (.finite bv hbv) (toFloat M (5 : ℝ))) float64Two = .finite hy hhy ∧
      M.mul_rn (libValue2 M (L.hypot sHyp) (.finite hx hhx) (.finite hy hhy))
        (M.add_rn float64One (toFloat M (1 / 10 ^ 12))) = .finite rad hrad ∧
      |hx - a / 10| ≤ 0.8 * u * a ∧ |hy - b / 10| ≤ 1 * u * a ∧
      Real.sqrt ((a / 10) ^ 2 + (b / 10) ^ 2) + 33 * u * a ≤ rad := by
  have hu_pos := u_pos_363; have hu_lt := u_lt_363
  have hua : 0 ≤ u * a := mul_nonneg hu_pos.le (by linarith)
  have hηa : etaMin / 2 ≤ (1 / 100 : ℝ) * u * a := by
    have := mul_le_mul_of_nonneg_left ha_lo (by positivity : 0 ≤ (1 / 100 : ℝ) * u)
    linarith [etaMin_half_le_u_div_100_363]
  have hav_pos : 0 < av := by
    have := mul_le_mul (by linarith : 6 * u ≤ 1 / 40) ha_hi (by linarith) (by norm_num)
    linarith [(abs_le.mp hav_err).1]
  have hav_hi : av ≤ (11 / 10 : ℝ) * a := by
    have := mul_le_mul_of_nonneg_right (by linarith : 6 * u ≤ 1 / 10) (by linarith : 0 ≤ a)
    linarith [(abs_le.mp hav_err).2]
  have hbv_pos : 0 < bv := by
    have := mul_le_mul (by linarith : 6 * u ≤ 1 / 40) ha_hi (by linarith) (by norm_num)
    linarith [(abs_le.mp hbv_err).1]
  have hbv_hi : bv ≤ (11 / 10 : ℝ) * a := by
    have := mul_le_mul_of_nonneg_right (by linarith : 6 * u ≤ 1 / 10) (by linarith : 0 ≤ a)
    linarith [(abs_le.mp hbv_err).2]
  obtain ⟨hx, hhx, heq_hx, hx_nn, herr_hx⟩ := div_rn_fin_nn_363 M
    (hx := hav) (hy := isFloat64_10_363) hav_pos.le (by norm_num) (by linarith)
  have hhx_err : |hx - a / 10| ≤ 0.8 * u * a := by
    have h1 : |av / 10 - a / 10| = |av - a| / 10 := by
      rw [show av / 10 - a / 10 = (av - a) / 10 by ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
    have h2 : u * (av / 10) ≤ (11 / 100 : ℝ) * u * a := by
      have := mul_le_mul_of_nonneg_left (by linarith : av / 10 ≤ (11 / 100 : ℝ) * a) hu_pos.le; linarith
    linarith [abs_sub_le hx (av / 10) (a / 10)]
  obtain ⟨b5, hb5, heq_b5, hb5_nn, herr_b5⟩ := div_rn_fin_nn_363 M
    (hx := hbv) (hy := isFloat64_5_363) hbv_pos.le (by norm_num) (by linarith)
  have hb5_err : |b5 - b / 5| ≤ 1.5 * u * a := by
    have h1 : |bv / 5 - b / 5| = |bv - b| / 5 := by
      rw [show bv / 5 - b / 5 = (bv - b) / 5 by ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
    have h2 : u * (bv / 5) ≤ (11 / 50 : ℝ) * u * a := by
      have := mul_le_mul_of_nonneg_left (by linarith : bv / 5 ≤ (11 / 50 : ℝ) * a) hu_pos.le; linarith
    linarith [abs_sub_le b5 (bv / 5) (b / 5)]
  have hb5_hi : b5 ≤ (22 / 100 : ℝ) * a + 1 / 10 := by
    have := mul_le_mul (by linarith : 1.5 * u ≤ 1 / 80) ha_hi (by linarith) (by norm_num)
    have : bv / 5 ≤ (22 / 100 : ℝ) * a := by linarith
    have : u * (bv / 5) ≤ (1 / 100 : ℝ) := by
      have := mul_le_mul_of_nonneg_left (by linarith : bv / 5 ≤ 2) hu_pos.le; linarith
    linarith [(abs_le.mp herr_b5).2, etaMin_half_le_u_363]
  obtain ⟨hy, hhy, heq_hy, _, herr_hy⟩ := div_rn_fin_nn_363 M
    (hx := hb5) (hy := RoundingBallsAux.isFloat64_two) hb5_nn (by norm_num) (by linarith)
  have hhy_err : |hy - b / 10| ≤ 1 * u * a := by
    have h1 : |b5 / 2 - b / 10| = |b5 - b / 5| / 2 := by
      rw [show b5 / 2 - b / 10 = (b5 - b / 5) / 2 by ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hb5_le2 : b5 ≤ (24 / 100 : ℝ) * a := by
      have := mul_le_mul_of_nonneg_right (by linarith : 1.5 * u ≤ 1 / 25) (by linarith : 0 ≤ a)
      linarith [(abs_le.mp hb5_err).2]
    have h2 : u * (b5 / 2) ≤ (12 / 100 : ℝ) * u * a := by
      have := mul_le_mul_of_nonneg_left (by linarith : b5 / 2 ≤ (12 / 100 : ℝ) * a) hu_pos.le; linarith
    linarith [abs_sub_le hy (b5 / 2) (b / 10)]
  set d_ex := Real.sqrt ((a / 10) ^ 2 + (b / 10) ^ 2)
  set d_h := Real.sqrt (hx ^ 2 + hy ^ 2)
  have hd_ex_lo : a / 10 ≤ d_ex := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (b / 10)])
  have hd_ex_hi : d_ex ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by
    have h1 : (a / 10) ^ 2 ≤ (8 / 10) ^ 2 := by nlinarith
    have h2 : (b / 10) ^ 2 ≤ (8 / 10) ^ 2 := by nlinarith
    linarith⟩
  have hd_err : d_ex - 2 * u * a ≤ d_h := by
    have h1 : ‖(⟨a / 10, b / 10⟩ : ℂ) - ⟨hx, hy⟩‖ ≤ 1.8 * u * a := by
      change ‖(⟨a / 10 - hx, b / 10 - hy⟩ : ℂ)‖ ≤ _
      calc _ ≤ |a / 10 - hx| + |b / 10 - hy| := complex_norm_le_abs_sum_363 _ _
        _ = |hx - a / 10| + |hy - b / 10| := by
          rw [abs_sub_comm (a / 10) hx, abs_sub_comm (b / 10) hy]
        _ ≤ 1.8 * u * a := by linarith
    have h2 := norm_sub_norm_le (⟨a / 10, b / 10⟩ : ℂ) ⟨hx, hy⟩
    have hn1 : ‖(⟨a / 10, b / 10⟩ : ℂ)‖ = d_ex := by rw [Complex.norm_def, Complex.normSq_apply]; congr 1; ring
    have hn2 : ‖(⟨hx, hy⟩ : ℂ)‖ = d_h := by rw [Complex.norm_def, Complex.normSq_apply]; congr 1; ring
    linarith
  have hd_h_lo : a / 20 ≤ d_h := by
    have := mul_le_mul_of_nonneg_right (by linarith : 2 * u ≤ 1 / 20) (by linarith : 0 ≤ a)
    linarith
  have hd_h_hi : d_h ≤ 3 := by
    have h1 : ‖(⟨hx, hy⟩ : ℂ)‖ - ‖(⟨a / 10, b / 10⟩ : ℂ)‖ ≤ ‖(⟨hx, hy⟩ : ℂ) - ⟨a / 10, b / 10⟩‖ :=
      norm_sub_norm_le _ _
    have h2 : ‖(⟨hx, hy⟩ : ℂ) - ⟨a / 10, b / 10⟩‖ ≤ 1.8 * u * a := by
      change ‖(⟨hx - a / 10, hy - b / 10⟩ : ℂ)‖ ≤ _
      linarith [complex_norm_le_abs_sum_363 (hx - a / 10) (hy - b / 10)]
    have hn1 : ‖(⟨a / 10, b / 10⟩ : ℂ)‖ = d_ex := by rw [Complex.norm_def, Complex.normSq_apply]; congr 1; ring
    have hn2 : ‖(⟨hx, hy⟩ : ℂ)‖ = d_h := by rw [Complex.norm_def, Complex.normSq_apply]; congr 1; ring
    have := mul_le_mul (by linarith : 1.8 * u ≤ 1 / 8) ha_hi (by linarith) (by norm_num)
    linarith
  obtain ⟨rad, hrad, heq_rad, hrad_lo⟩ :=
    hypot_mul_fac_lo_363 M L hO sHyp (hhx := hhx) (hhy := hhy) ha_lo ha_hi hd_ex_lo hd_err hd_h_lo hd_h_hi
  refine ⟨hx, hy, rad, hhx, hhy, hrad, ?_, ?_, heq_rad, hhx_err, hhy_err, hrad_lo⟩
  · rw [toFloat_exact_363 M isFloat64_10_363]; exact heq_hx
  · rw [toFloat_exact_363 M isFloat64_5_363, heq_b5]; exact heq_hy

private lemma part_b_centre_363 (M : ArithModel) (ix : Fin 10) (iy : Fin 5)
    {a b av bv : ℝ} {hav : IsFloat64 av} {hbv : IsFloat64 bv}
    (ha_lo : 1 ≤ a) (ha_hi : a ≤ 8) (hb_lo : 2 / 5 ≤ b) (hb_le_a : b ≤ a)
    (hav_err : |av - a| ≤ 6 * u * a) (hbv_err : |bv - b| ≤ 6 * u * a) :
    let gx_ex : ℝ := (((ix.val : ℝ) + 1 / 2) * 2 / 10 - 1) * a
    let gy_ex : ℝ := ((iy.val : ℝ) + 1 / 2) / 5 * b
    ∃ (gx gy : ℝ) (hgx : IsFloat64 gx) (hgy : IsFloat64 gy),
      M.sub_rn (M.div_rn (M.mul_rn (M.mul_rn (M.add_rn (toFloat M (ix.val : ℝ)) (toFloat M (1 / 2)))
        float64Two) (.finite av hav)) (toFloat M (10 : ℝ))) (.finite av hav) = .finite gx hgx ∧
      M.div_rn (M.mul_rn (M.add_rn (toFloat M (iy.val : ℝ)) (toFloat M (1 / 2))) (.finite bv hbv))
        (toFloat M (5 : ℝ)) = .finite gy hgy ∧
      |gx - gx_ex| ≤ 25 * u * a ∧ |gy - gy_ex| ≤ 8 * u * a := by
  intro gx_ex gy_ex
  have hu_pos := u_pos_363; have hu_lt := u_lt_363
  have hua : 0 ≤ u * a := mul_nonneg hu_pos.le (by linarith)
  have hηa : etaMin / 2 ≤ (1 / 100 : ℝ) * u * a := by
    have := mul_le_mul_of_nonneg_left ha_lo (by positivity : 0 ≤ (1 / 100 : ℝ) * u)
    linarith [etaMin_half_le_u_div_100_363]
  have hav_pos : 0 < av := by
    have := mul_le_mul (by linarith : 6 * u ≤ 1 / 40) ha_hi (by linarith) (by norm_num)
    linarith [(abs_le.mp hav_err).1]
  have hav_hi : av ≤ (11 / 10 : ℝ) * a := by
    have := mul_le_mul_of_nonneg_right (by linarith : 6 * u ≤ 1 / 10) (by linarith : 0 ≤ a)
    linarith [(abs_le.mp hav_err).2]
  have hbv_pos : 0 < bv := by
    have := mul_le_mul (by linarith : 6 * u ≤ 1 / 40) ha_hi (by linarith) (by norm_num)
    linarith [(abs_le.mp hbv_err).1]
  have hbv_hi : bv ≤ (11 / 10 : ℝ) * a := by
    have := mul_le_mul_of_nonneg_right (by linarith : 6 * u ≤ 1 / 10) (by linarith : 0 ≤ a)
    linarith [(abs_le.mp hbv_err).2]
  have hix_le : ix.val ≤ 9 := Nat.lt_succ_iff.mp ix.isLt
  have hiy_le : iy.val ≤ 4 := Nat.lt_succ_iff.mp iy.isLt

  have h2ix_lo : (1 : ℝ) ≤ 2 * (ix.val : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) ix.val]
  have h2ix_hi : 2 * (ix.val : ℝ) + 1 ≤ 19 := by
    have : (ix.val : ℝ) ≤ 9 := by exact_mod_cast hix_le
    linarith
  have ht3p_hi : (2 * (ix.val : ℝ) + 1) * av ≤ 21 * a := by
    calc (2 * (ix.val : ℝ) + 1) * av ≤ 19 * ((11 / 10 : ℝ) * a) := mul_le_mul h2ix_hi hav_hi hav_pos.le (by norm_num)
      _ ≤ 21 * a := by linarith
  obtain ⟨t3, ht3, heq_t3, t3_nn, herr_t3⟩ := mul_rn_fin_nn_363 M
    (hx := isFloat64_2m1_363 ix.val (by omega)) (hy := hav) (by linarith) hav_pos.le (by linarith)
  have ht3_err : |t3 - (2 * (ix.val : ℝ) + 1) * a| ≤ 140 * u * a := by
    have hmul : |(2 * (ix.val : ℝ) + 1) * av - (2 * (ix.val : ℝ) + 1) * a| ≤ 114 * u * a := by
      rw [← mul_sub, abs_mul, abs_of_pos (by linarith : 0 < 2 * (ix.val : ℝ) + 1)]
      calc (2 * (ix.val : ℝ) + 1) * |av - a| ≤ 19 * (6 * u * a) := mul_le_mul h2ix_hi hav_err (abs_nonneg _) (by norm_num)
        _ = 114 * u * a := by ring
    have hu21 : u * ((2 * (ix.val : ℝ) + 1) * av) ≤ 21 * u * a := by
      have := mul_le_mul_of_nonneg_left ht3p_hi hu_pos.le; linarith
    linarith [abs_sub_le t3 ((2 * (ix.val : ℝ) + 1) * av) ((2 * (ix.val : ℝ) + 1) * a)]
  have ht3_hi : t3 ≤ 22 * a := by
    have := mul_le_mul_of_nonneg_right (by linarith : 140 * u ≤ 1) (by linarith : 0 ≤ a)
    have h2 : (2 * (ix.val : ℝ) + 1) * a ≤ 19 * a := mul_le_mul_of_nonneg_right h2ix_hi (by linarith)
    linarith [(abs_le.mp ht3_err).2]
  obtain ⟨t4, ht4, heq_t4, _, herr_t4⟩ := div_rn_fin_nn_363 M
    (hx := ht3) (hy := isFloat64_10_363) t3_nn (by norm_num) (by linarith)
  have ht4_err : |t4 - (2 * (ix.val : ℝ) + 1) / 10 * a| ≤ 17 * u * a := by
    have hdiv : |t3 / 10 - (2 * (ix.val : ℝ) + 1) / 10 * a| = |t3 - (2 * (ix.val : ℝ) + 1) * a| / 10 := by
      rw [show t3 / 10 - (2 * (ix.val : ℝ) + 1) / 10 * a = (t3 - (2 * (ix.val : ℝ) + 1) * a) / 10 by ring,
          abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
    have hu22 : u * (t3 / 10) ≤ 2.2 * u * a := by
      have := mul_le_mul_of_nonneg_left (by linarith : t3 / 10 ≤ 2.2 * a) hu_pos.le; linarith
    linarith [abs_sub_le t4 (t3 / 10) ((2 * (ix.val : ℝ) + 1) / 10 * a)]
  have hgx_eq : gx_ex = (2 * (ix.val : ℝ) + 1) / 10 * a - a := by dsimp [gx_ex]; ring
  have hta_err : |(t4 - av) - gx_ex| ≤ 23 * u * a := by
    rw [hgx_eq, show t4 - av - ((2 * (ix.val : ℝ) + 1) / 10 * a - a) =
      (t4 - (2 * (ix.val : ℝ) + 1) / 10 * a) - (av - a) by ring]
    linarith [abs_sub (t4 - (2 * (ix.val : ℝ) + 1) / 10 * a) (av - a)]
  have hgx_ex_abs : |gx_ex| ≤ 0.9 * a := by
    rw [hgx_eq, abs_le]
    have h1 := mul_le_mul_of_nonneg_right (by linarith : (2 * (ix.val : ℝ) + 1) / 10 - 1 ≤ 0.9) (by linarith : 0 ≤ a)
    have h2 := mul_le_mul_of_nonneg_right (by linarith : -0.9 ≤ (2 * (ix.val : ℝ) + 1) / 10 - 1) (by linarith : 0 ≤ a)
    constructor <;> linarith
  have hta_abs : |t4 - av| ≤ a := by
    have := mul_le_mul_of_nonneg_right (by linarith : 23 * u ≤ 0.1) (by linarith : 0 ≤ a)
    linarith [abs_sub_abs_le_abs_sub (t4 - av) gx_ex]
  obtain ⟨gx, hgx, heq_gx, herr_gx⟩ := sub_rn_fin_363 M (hx := ht4) (hy := hav) (by linarith)
  have hgx_err : |gx - gx_ex| ≤ 25 * u * a := by
    have := mul_le_mul_of_nonneg_left hta_abs hu_pos.le
    linarith [abs_sub_le gx (t4 - av) gx_ex]

  have hiyh_lo : (1 / 2 : ℝ) ≤ (iy.val : ℝ) + 1 / 2 := by linarith [Nat.cast_nonneg (α := ℝ) iy.val]
  have hiyh_hi : (iy.val : ℝ) + 1 / 2 ≤ 4.5 := by
    have : (iy.val : ℝ) ≤ 4 := by exact_mod_cast hiy_le
    linarith
  have hs2p_hi : ((iy.val : ℝ) + 1 / 2) * bv ≤ 5 * a := by
    calc ((iy.val : ℝ) + 1 / 2) * bv ≤ 4.5 * ((11 / 10 : ℝ) * a) := mul_le_mul hiyh_hi hbv_hi hbv_pos.le (by norm_num)
      _ ≤ 5 * a := by linarith
  obtain ⟨s2, hs2, heq_s2, s2_nn, herr_s2⟩ := mul_rn_fin_nn_363 M
    (hx := isFloat64_half_add_363 iy.val (by omega)) (hy := hbv) (by linarith) hbv_pos.le (by linarith)
  have hs2_err : |s2 - ((iy.val : ℝ) + 1 / 2) * b| ≤ 33 * u * a := by
    have hmul : |((iy.val : ℝ) + 1 / 2) * bv - ((iy.val : ℝ) + 1 / 2) * b| ≤ 27 * u * a := by
      rw [← mul_sub, abs_mul, abs_of_pos (by linarith : 0 < (iy.val : ℝ) + 1 / 2)]
      calc ((iy.val : ℝ) + 1 / 2) * |bv - b| ≤ 4.5 * (6 * u * a) := mul_le_mul hiyh_hi hbv_err (abs_nonneg _) (by norm_num)
        _ = 27 * u * a := by ring
    have hu5 : u * (((iy.val : ℝ) + 1 / 2) * bv) ≤ 5 * u * a := by
      have := mul_le_mul_of_nonneg_left hs2p_hi hu_pos.le; linarith
    linarith [abs_sub_le s2 (((iy.val : ℝ) + 1 / 2) * bv) (((iy.val : ℝ) + 1 / 2) * b)]
  have hs2_hi : s2 ≤ 6 * a := by
    have := mul_le_mul_of_nonneg_right (by linarith : 33 * u ≤ 1) (by linarith : 0 ≤ a)
    have h2 : ((iy.val : ℝ) + 1 / 2) * b ≤ 4.5 * a :=
      mul_le_mul hiyh_hi hb_le_a (by linarith) (by norm_num)
    linarith [(abs_le.mp hs2_err).2]
  obtain ⟨gy, hgy, heq_gy, _, herr_gy⟩ := div_rn_fin_nn_363 M
    (hx := hs2) (hy := isFloat64_5_363) s2_nn (by norm_num) (by linarith)
  have hgy_err : |gy - gy_ex| ≤ 8 * u * a := by
    have hdiv : |s2 / 5 - gy_ex| = |s2 - ((iy.val : ℝ) + 1 / 2) * b| / 5 := by
      dsimp [gy_ex]; rw [show s2 / 5 - ((iy.val : ℝ) + 1 / 2) / 5 * b =
        (s2 - ((iy.val : ℝ) + 1 / 2) * b) / 5 by ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
    have hu12 : u * (s2 / 5) ≤ 1.2 * u * a := by
      have := mul_le_mul_of_nonneg_left (by linarith : s2 / 5 ≤ 1.2 * a) hu_pos.le; linarith
    linarith [abs_sub_le gy (s2 / 5) gy_ex]
  refine ⟨gx, gy, hgx, hgy, ?_, ?_, hgx_err, hgy_err⟩
  · rw [add_half_eq_363 M ix.val (by omega), mul_two_half_eq_363 M ix.val (by omega),
        toFloat_exact_363 M isFloat64_10_363, heq_t3, heq_t4, heq_gx]
  · rw [add_half_eq_363 M iy.val (by omega), toFloat_exact_363 M isFloat64_5_363, heq_s2, heq_gy]

private lemma part_b_keep_363 (M : ArithModel) (k j : Fin 5)
    {a b av bv gx gy hx hy gx_ex gy_ex : ℝ}
    {hav : IsFloat64 av} {hbv : IsFloat64 bv} {hgx : IsFloat64 gx} {hgy : IsFloat64 gy}
    {hhx : IsFloat64 hx} {hhy : IsFloat64 hy}
    (ha_lo : 1 ≤ a) (ha_hi : a ≤ 8) (hb_pos : 0 < b) (hb_le_a : b ≤ a) (ha_le_3b : a ≤ 3 * b)
    (hav_lo : (1 - 6 * u) * a ≤ av) (hbv_lo : (1 - 18 * u) * b ≤ bv)
    (hgx_err : |gx - gx_ex| ≤ 25 * u * a) (hgy_err : |gy - gy_ex| ≤ 8 * u * a)
    (hhx_err : |hx - a / 10| ≤ 0.8 * u * a) (hhy_err : |hy - b / 10| ≤ 1 * u * a)
    (hgx_abs_sub : |gx_ex| - a / 10 = (k.val : ℝ) / 5 * a)
    (hgy_sub : gy_ex - b / 10 = (j.val : ℝ) / 5 * b)
    (hkj24 : k.val * k.val + j.val * j.val ≤ 24) :
    let dx := M.div_rn (pyMax (M.sub_rn (Float64Val.finite gx hgx).abs (.finite hx hhx)) float64Zero) (.finite av hav)
    let dy := M.div_rn (pyMax (M.sub_rn (.finite gy hgy) (.finite hy hhy)) float64Zero) (.finite bv hbv)
    decide (leF (M.add_rn (M.mul_rn dx dx) (M.mul_rn dy dy)) float64One) = true := by
  intro dx dy
  have hu_pos := u_pos_363; have hu_lt := u_lt_363
  have hua : 0 ≤ u * a := mul_nonneg hu_pos.le (by linarith)
  have hηa : etaMin / 2 ≤ (1 / 100 : ℝ) * u * a := by
    have := mul_le_mul_of_nonneg_left ha_lo (by positivity : 0 ≤ (1 / 100 : ℝ) * u)
    linarith [etaMin_half_le_u_div_100_363]
  have hk4 : (k.val : ℝ) ≤ 4 := by exact_mod_cast Nat.lt_succ_iff.mp k.isLt
  have hj4 : (j.val : ℝ) ≤ 4 := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
  have step_d : ∀ (g gex h hex p pv c : ℝ) (hg : IsFloat64 g) (hh : IsFloat64 h) (hpv : IsFloat64 pv),
      0 < p → p ≤ a → a ≤ 3 * p → (1 - 18 * u) * p ≤ pv →
      0 ≤ c → c ≤ 4 / 5 →
      gex - hex = c * p → |g - gex| ≤ 25 * u * a → |h - hex| ≤ 1 * u * a →
      ∃ (dv : ℝ) (hdv : IsFloat64 dv),
        M.div_rn (pyMax (M.sub_rn (.finite g hg) (.finite h hh)) float64Zero) (.finite pv hpv) = .finite dv hdv ∧
        0 ≤ dv ∧ dv ≤ c + 105 * u := by
    intro g gex h hex p pv c hg hh hpv hp0 hpa ha3p hpv_lo hc0 hc45 hsub hge hhe
    have hdiff : |(g - h) - c * p| ≤ 26 * u * a := by
      rw [← hsub, show (g - h) - (gex - hex) = (g - gex) - (h - hex) by ring]
      linarith [abs_sub (g - gex) (h - hex)]
    have hgh_abs : |g - h| ≤ a := by
      have hcp_abs : |c * p| ≤ (4 / 5 : ℝ) * a := by
        rw [abs_of_nonneg (mul_nonneg hc0 hp0.le)]
        exact mul_le_mul hc45 hpa hp0.le (by norm_num)
      have := mul_le_mul_of_nonneg_right (by linarith : 26 * u ≤ 1 / 5) (by linarith : 0 ≤ a)
      linarith [abs_sub_abs_le_abs_sub (g - h) (c * p)]
    obtain ⟨d0, hd0, heq_d0, herr_d0⟩ := sub_rn_fin_363 M (hx := hg) (hy := hh) (by linarith)
    have hd0_hi : d0 ≤ c * p + 28 * u * a := by
      have := mul_le_mul_of_nonneg_left hgh_abs hu_pos.le
      linarith [(abs_le.mp hdiff).2, (abs_le.mp herr_d0).2]
    have hdm : ∃ (dm : ℝ) (hdm : IsFloat64 dm),
        pyMax (.finite d0 hd0) float64Zero = .finite dm hdm ∧ 0 ≤ dm ∧ dm ≤ c * p + 28 * u * a := by
      unfold pyMax
      by_cases hlt : ltF (.finite d0 hd0) float64Zero
      · rw [if_pos hlt]; exact ⟨0, RoundingBallsAux.isFloat64_zero, rfl, le_rfl, by positivity⟩
      · rw [if_neg hlt]
        have hnn : 0 ≤ d0 := by
          by_contra hneg; push Not at hneg
          exact hlt ⟨by dsimp [ltF, leF, float64Zero]; linarith, by dsimp [ltF, leF, float64Zero]; linarith⟩
        exact ⟨d0, hd0, rfl, hnn, hd0_hi⟩
    obtain ⟨dm, hdm, heq_dm, hdm_nn, hdm_hi⟩ := hdm
    have hpv_pos : 0 < pv := by
      have := mul_le_mul_of_nonneg_right (by linarith : (1 / 2 : ℝ) ≤ 1 - 18 * u) hp0.le; linarith
    have hdm_hi_p : dm ≤ (c + 84 * u) * p := by
      have := mul_le_mul_of_nonneg_left ha3p (by linarith : 0 ≤ 28 * u); linarith
    have hq_hi : dm / pv ≤ c + 100 * u := by
      rw [div_le_iff₀ hpv_pos]
      have h1 : (c + 100 * u) * ((1 - 18 * u) * p) ≤ (c + 100 * u) * pv :=
        mul_le_mul_of_nonneg_left hpv_lo (by linarith)
      have h2 : c + 84 * u ≤ (c + 100 * u) * (1 - 18 * u) := by
        have h2a : c * (18 * u) ≤ (4 / 5 : ℝ) * (18 * u) := mul_le_mul_of_nonneg_right hc45 (by linarith)
        have h2b : 100 * u * (18 * u) ≤ 0.1 * u := by
          have := mul_le_mul_of_nonneg_left (by linarith : 18 * u ≤ 1 / 1000) (by linarith : 0 ≤ 100 * u); linarith
        linarith
      linarith [mul_le_mul_of_nonneg_right h2 hp0.le]
    obtain ⟨dv, hdv, heq_dv, hdv_nn, herr_dv⟩ := div_rn_fin_nn_363 M
      (hx := hdm) (hy := hpv) hdm_nn hpv_pos (by linarith)
    have hdv_hi : dv ≤ c + 105 * u := by
      have huq : u * (dm / pv) ≤ u := by
        have := mul_le_mul_of_nonneg_left (by linarith : dm / pv ≤ 1) hu_pos.le; linarith
      linarith [(abs_le.mp herr_dv).2, etaMin_half_le_u_363]
    exact ⟨dv, hdv, by rw [heq_d0, heq_dm, heq_dv], hdv_nn, hdv_hi⟩
  have hgx_abs_err : abs (|gx| - |gx_ex|) ≤ 25 * u * a :=
    le_trans (abs_abs_sub_abs_le_abs_sub gx gx_ex) hgx_err
  have hgx_abs_fl : IsFloat64 |gx| := by
    by_cases h : 0 ≤ gx
    · simpa [abs_of_nonneg h] using hgx
    · rcases hgx.1 with ⟨m, e, hm, he, heq⟩
      exact ⟨⟨-m, e, by simpa [abs_neg] using hm, he, by
        rw [abs_of_neg (lt_of_not_ge h)]; push_cast; linarith⟩, by simpa [abs_abs] using hgx.2⟩
  obtain ⟨dxv, hdxv, heq_dxv, hdxv_nn, hdxv_hi⟩ :=
    step_d |gx| |gx_ex| hx (a / 10) a av ((k.val : ℝ) / 5)
      hgx_abs_fl hhx hav (by linarith only [ha_lo]) le_rfl (by linarith only [ha_lo])
      (by have := mul_le_mul_of_nonneg_right (by linarith only [hu_pos] : 1 - 18 * u ≤ 1 - 6 * u) (by linarith only [ha_lo] : 0 ≤ a); linarith only [hav_lo, this])
      (by positivity) (by linarith only [hk4]) hgx_abs_sub hgx_abs_err (by linarith only [hhx_err, hua])
  obtain ⟨dyv, hdyv, heq_dyv, hdyv_nn, hdyv_hi⟩ :=
    step_d gy gy_ex hy (b / 10) b bv ((j.val : ℝ) / 5)
      hgy hhy hbv hb_pos hb_le_a ha_le_3b hbv_lo
      (by positivity) (by linarith only [hj4]) hgy_sub (by linarith only [hgy_err, hua]) hhy_err
  have hdxv_le1 : dxv ≤ 1 := by linarith
  have hdyv_le1 : dyv ≤ 1 := by linarith
  obtain ⟨dx2, hdx2, heq_dx2, dx2_nn, herr_dx2⟩ := mul_rn_fin_nn_363 M
    (hx := hdxv) (hy := hdxv) hdxv_nn hdxv_nn (by nlinarith)
  obtain ⟨dy2, hdy2, heq_dy2, dy2_nn, herr_dy2⟩ := mul_rn_fin_nn_363 M
    (hx := hdyv) (hy := hdyv) hdyv_nn hdyv_nn (by nlinarith)
  have hsq_hi : ∀ (d c : ℝ), 0 ≤ d → d ≤ c + 105 * u → 0 ≤ c → c ≤ 4 / 5 →
      d * d ≤ c ^ 2 + 170 * u := by
    intro d c hd0 hd hc0 hc45
    have h1 : d * d ≤ (c + 105 * u) * (c + 105 * u) := mul_le_mul hd hd hd0 (by linarith)
    have h2 : 210 * c * u ≤ 168 * u := by
      have := mul_le_mul_of_nonneg_right hc45 (by linarith : 0 ≤ 210 * u); linarith
    have h3 : (105 * u) * (105 * u) ≤ u := by
      have := mul_le_mul_of_nonneg_left (by linarith : 11025 * u ≤ 1) hu_pos.le; linarith
    linarith
  have hdx2_hi : dx2 ≤ ((k.val : ℝ) / 5) ^ 2 + 180 * u := by
    have h1 := hsq_hi dxv ((k.val : ℝ) / 5) hdxv_nn hdxv_hi (by positivity) (by linarith only [hj4, hk4])
    have h2 : u * (dxv * dxv) ≤ u := by
      have := mul_le_mul_of_nonneg_left (mul_le_one₀ hdxv_le1 hdxv_nn hdxv_le1) hu_pos.le
      linarith only [this]
    linarith only [h1, h2, (abs_le.mp herr_dx2).2, etaMin_half_le_u_363, hu_pos]
  have hdy2_hi : dy2 ≤ ((j.val : ℝ) / 5) ^ 2 + 180 * u := by
    have h1 := hsq_hi dyv ((j.val : ℝ) / 5) hdyv_nn hdyv_hi (by positivity) (by linarith only [hj4])
    have h2 : u * (dyv * dyv) ≤ u := by
      have := mul_le_mul_of_nonneg_left (mul_le_one₀ hdyv_le1 hdyv_nn hdyv_le1) hu_pos.le
      linarith only [this]
    linarith only [h1, h2, (abs_le.mp herr_dy2).2, etaMin_half_le_u_363, hu_pos]
  have hsum24 : ((k.val : ℝ) / 5) ^ 2 + ((j.val : ℝ) / 5) ^ 2 ≤ 24 / 25 := by
    have : ((k.val * k.val + j.val * j.val : ℕ) : ℝ) ≤ 24 := by exact_mod_cast hkj24
    push_cast at this; linarith only [this]
  have hsum_hi : dx2 + dy2 ≤ 24 / 25 + 360 * u := by linarith only [hdx2_hi, hdy2_hi, hsum24]
  obtain ⟨ss, hss, heq_ss, herr_ss⟩ := add_rn_fin_363 M (hx := hdx2) (hy := hdy2)
    (by rw [abs_of_nonneg (add_nonneg dx2_nn dy2_nn)]; linarith only [hsum_hi, hu_lt])
  have hss_le1 : ss ≤ 1 := by
    rw [abs_of_nonneg (add_nonneg dx2_nn dy2_nn)] at herr_ss
    have h2 := mul_le_mul_of_nonneg_left (by linarith only [hsum_hi, hu_lt] : dx2 + dy2 ≤ 1) hu_pos.le
    linarith only [hsum_hi, h2, (abs_le.mp herr_ss).2, etaMin_half_le_u_363, hu_lt]
  have hdx_eq : dx = .finite dxv hdxv := by exact heq_dxv
  have hdy_eq : dy = .finite dyv hdyv := by exact heq_dyv
  simp only [decide_eq_true_eq]
  rw [hdx_eq, hdy_eq, heq_dx2, heq_dy2, heq_ss]
  dsimp only [leF, float64One]; exact hss_le1

private lemma part_b_363 (M : ArithModel) (L : ArithLibsV5) (hO : OutsideFactsV5 M L)
    (sHyp : ℕ) (e : Fin 6) (z : ℂ) (hz_im : 0 ≤ z.im)
    (hE : (z.re / ((ellipsesRat e + 1 / ellipsesRat e) / 2)) ^ 2 +
          (z.im / ((ellipsesRat e - 1 / ellipsesRat e) / 2)) ^ 2 ≤ 1) :
    ∃ (ix : Fin 10) (iy : Fin 5),
      let p := ellipseFillCell M L sHyp (ellipsesHeld M e) 10 5 ix iy; p.2 = true ∧ p.1.InDisc z := by
  obtain ⟨ha_lo, ha_hi, hb_lo, hb_le_a, ha_le_3b, av, bv, hav, hbv, heq_a, heq_b, hav_err, hbv_err,
    hav_lo, _, hbv_lo, _⟩ := ellipse_ab_held_363 M e
  set rho := ellipsesRat e; set a := (rho + 1 / rho) / 2; set b := (rho - 1 / rho) / 2
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have hsq : (|z.re| / a) ^ 2 + (z.im / b) ^ 2 ≤ 1 := by rwa [div_pow, sq_abs, ← div_pow]
  obtain ⟨k, j, hk_lo, hk_hi, hj_lo, hj_hi, hkj24⟩ :=
    choose_grid_kj_363 (by positivity) (by positivity) hsq
  let ix : Fin 10 := if 0 ≤ z.re then ⟨5 + k.val, by omega⟩ else ⟨4 - k.val, by omega⟩
  let iy : Fin 5 := j
  set gx_ex : ℝ := (((ix.val : ℝ) + 1 / 2) * 2 / 10 - 1) * a
  set gy_ex : ℝ := ((iy.val : ℝ) + 1 / 2) / 5 * b
  have hgx_dist : |z.re - gx_ex| ≤ a / 10 := by
    by_cases hre : 0 ≤ z.re
    · have hix : (ix.val : ℝ) = 5 + (k.val : ℝ) := by dsimp [ix]; rw [if_pos hre]; push_cast; rfl
      have hgx : gx_ex = (2 * (k.val : ℝ) + 1) / 10 * a := by dsimp [gx_ex]; rw [hix]; ring
      rw [abs_of_nonneg hre] at hk_lo hk_hi
      rw [hgx, abs_le]; constructor <;>
        [have := (le_div_iff₀ ha_pos).mp hk_lo; have := (div_le_iff₀ ha_pos).mp hk_hi] <;> linarith
    · push Not at hre
      have hix : (ix.val : ℝ) = 4 - (k.val : ℝ) := by
        dsimp [ix]; rw [if_neg (not_le.mpr hre)]
        change ((4 - k.val : ℕ) : ℝ) = 4 - (k.val : ℝ)
        rw [Nat.cast_sub (Nat.lt_succ_iff.mp k.isLt)]; norm_num
      have hgx : gx_ex = -((2 * (k.val : ℝ) + 1) / 10 * a) := by dsimp [gx_ex]; rw [hix]; ring
      rw [abs_of_neg hre] at hk_lo hk_hi
      rw [hgx, abs_le]; constructor <;>
        [have := (div_le_iff₀ ha_pos).mp hk_hi; have := (le_div_iff₀ ha_pos).mp hk_lo] <;> linarith
  have hgy_dist : |z.im - gy_ex| ≤ b / 10 := by
    have h1 : gy_ex = (2 * (j.val : ℝ) + 1) / 10 * b := by dsimp [gy_ex, iy]; ring
    rw [h1, abs_le]; constructor <;>
      [have := (le_div_iff₀ hb_pos).mp hj_lo; have := (div_le_iff₀ hb_pos).mp hj_hi] <;> linarith
  have hgx_abs_sub : |gx_ex| - a / 10 = (k.val : ℝ) / 5 * a := by
    by_cases hre : 0 ≤ z.re
    · have hix : (ix.val : ℝ) = 5 + (k.val : ℝ) := by dsimp [ix]; rw [if_pos hre]; push_cast; rfl
      have hgx : gx_ex = (2 * (k.val : ℝ) + 1) / 10 * a := by dsimp [gx_ex]; rw [hix]; ring
      rw [hgx, abs_of_pos (by positivity)]; ring
    · push Not at hre
      have hix : (ix.val : ℝ) = 4 - (k.val : ℝ) := by
        dsimp [ix]; rw [if_neg (not_le.mpr hre)]
        change ((4 - k.val : ℕ) : ℝ) = 4 - (k.val : ℝ)
        rw [Nat.cast_sub (Nat.lt_succ_iff.mp k.isLt)]; norm_num
      have hgx : gx_ex = -((2 * (k.val : ℝ) + 1) / 10 * a) := by dsimp [gx_ex]; rw [hix]; ring
      rw [hgx, abs_neg, abs_of_pos (by positivity)]; ring
  have hgy_sub : gy_ex - b / 10 = (j.val : ℝ) / 5 * b := by dsimp [gy_ex, iy]; ring
  obtain ⟨hx, hy, rad, hhx, hhy, hrad, heq_hx, heq_hy, heq_rad, hhx_err, hhy_err, hrad_lo⟩ :=
    part_b_rad_363 M L hO sHyp (hav := hav) (hbv := hbv) ha_lo ha_hi hb_lo hb_le_a hav_err hbv_err
  obtain ⟨gx, gy, hgx, hgy, heq_gx, heq_gy, hgx_err, hgy_err⟩ :=
    part_b_centre_363 M ix iy (hav := hav) (hbv := hbv) ha_lo ha_hi hb_lo hb_le_a hav_err hbv_err
  have hkeep := part_b_keep_363 M k j (hav := hav) (hbv := hbv) (hgx := hgx) (hgy := hgy)
    (hhx := hhx) (hhy := hhy) ha_lo ha_hi hb_pos hb_le_a ha_le_3b hav_lo hbv_lo
    hgx_err hgy_err hhx_err hhy_err hgx_abs_sub hgy_sub hkj24
  refine ⟨ix, iy, ?_⟩
  unfold ellipseFillCell
  dsimp only [Disc.InDisc, CF.IsFin, CF.val, Float64Val.IsFin, Float64Val.val]
  simp only [Nat.cast_ofNat, decide_eq_true_eq]
  rw [heq_a, heq_b, heq_hx, heq_hy, heq_gx, heq_gy, heq_rad]
  refine ⟨by simpa only [decide_eq_true_eq] using hkeep, ⟨trivial, trivial⟩, trivial, ?_⟩
  have h1 : ‖z - ⟨gx_ex, gy_ex⟩‖ ≤ Real.sqrt ((a / 10) ^ 2 + (b / 10) ^ 2) := by
    have : z - ⟨gx_ex, gy_ex⟩ = ⟨z.re - gx_ex, z.im - gy_ex⟩ := rfl
    rw [this, Complex.norm_def, Complex.normSq_apply]
    refine Real.sqrt_le_sqrt ?_
    have hx2 : (z.re - gx_ex) ^ 2 ≤ (a / 10) ^ 2 := by
      have := mul_le_mul hgx_dist hgx_dist (abs_nonneg _) (by positivity)
      rw [abs_mul_abs_self] at this; simpa [sq] using this
    have hy2 : (z.im - gy_ex) ^ 2 ≤ (b / 10) ^ 2 := by
      have := mul_le_mul hgy_dist hgy_dist (abs_nonneg _) (by positivity)
      rw [abs_mul_abs_self] at this; simpa [sq] using this
    linarith
  have h2 : ‖(⟨gx_ex, gy_ex⟩ : ℂ) - ⟨gx, gy⟩‖ ≤ 33 * u * a := by
    change ‖(⟨gx_ex - gx, gy_ex - gy⟩ : ℂ)‖ ≤ _
    calc _ ≤ |gx_ex - gx| + |gy_ex - gy| := complex_norm_le_abs_sum_363 _ _
      _ = |gx - gx_ex| + |gy - gy_ex| := by
        rw [abs_sub_comm gx_ex gx, abs_sub_comm gy_ex gy]
      _ ≤ 25 * u * a + 8 * u * a := add_le_add hgx_err hgy_err
      _ = 33 * u * a := by ring
  linarith [norm_sub_le_norm_sub_add_norm_sub z ⟨gx_ex, gy_ex⟩ ⟨gx, gy⟩]

private lemma part_c_363 (M : ArithModel) (n : ℕ) (hn : n = 4 ∨ n = 8)
    (x : ℝ) (hx1 : -1 ≤ x) (hx2 : x ≤ 1) :
    ∃ k : Fin n, (segmentDisc M n k).InDisc ⟨x, 0⟩ := by
  have hpos_n : (0 : ℝ) < (n : ℝ) := by rcases hn with rfl | rfl <;> norm_num
  have hle_n : n ≤ 8 := by rcases hn with rfl | rfl <;> omega
  set t := (x + 1) * (n : ℝ) / 2
  have ht0 : 0 ≤ t := div_nonneg (mul_nonneg (by linarith) hpos_n.le) (by norm_num)
  have htn : t ≤ (n : ℝ) := by
    have : (x + 1) * (n : ℝ) ≤ 2 * (n : ℝ) := mul_le_mul_of_nonneg_right (by linarith) hpos_n.le
    dsimp [t]; linarith
  have hk_ex : ∃ k : Fin n, |x - (((k.val : ℝ) + 1 / 2) * 2 / (n : ℝ) - 1)| ≤ 1 / (n : ℝ) := by
    by_cases htop : t = (n : ℝ)
    · refine ⟨⟨n - 1, by rcases hn with rfl | rfl <;> omega⟩, ?_⟩
      have hx_eq : x = 1 := by
        have h1 : (x + 1) * (n : ℝ) = 2 * (n : ℝ) := by dsimp [t] at htop; linarith
        linarith [mul_right_cancel₀ hpos_n.ne' h1]
      have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by rcases hn with rfl | rfl <;> omega)]; norm_num
      change |x - ((((n - 1 : ℕ) : ℝ) + 1 / 2) * 2 / (n : ℝ) - 1)| ≤ 1 / (n : ℝ)
      rw [hx_eq, hn1, show 1 - (((n : ℝ) - 1 + 1 / 2) * 2 / (n : ℝ) - 1) = 1 / (n : ℝ) by field_simp; ring,
          abs_of_pos (div_pos one_pos hpos_n)]
    · have ht_lt : t < (n : ℝ) := lt_of_le_of_ne htn htop
      refine ⟨⟨Nat.floor t, (Nat.floor_lt ht0).mpr ht_lt⟩, ?_⟩
      have hlo : (Nat.floor t : ℝ) ≤ t := Nat.floor_le ht0
      have hhi : t < (Nat.floor t : ℝ) + 1 := Nat.lt_floor_add_one t
      have heq : x - (((Nat.floor t : ℝ) + 1 / 2) * 2 / (n : ℝ) - 1) =
          (t - ((Nat.floor t : ℝ) + 1 / 2)) * (2 / (n : ℝ)) := by
        dsimp [t]; field_simp; ring
      rw [heq, abs_mul, abs_of_pos (div_pos (by norm_num : (0 : ℝ) < 2) hpos_n)]
      have h1 : |t - ((Nat.floor t : ℝ) + 1 / 2)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      calc |t - ((Nat.floor t : ℝ) + 1 / 2)| * (2 / (n : ℝ))
          ≤ (1 / 2) * (2 / (n : ℝ)) := mul_le_mul_of_nonneg_right h1 (div_pos (by norm_num : (0 : ℝ) < 2) hpos_n).le
        _ = 1 / (n : ℝ) := by ring
  obtain ⟨k, hk_dist⟩ := hk_ex
  refine ⟨k, ?_⟩
  have hdiv_fl : IsFloat64 ((2 * (k.val : ℝ) + 1) / (n : ℝ)) := by
    rcases hn with rfl | rfl
    · have hk4 : k.val ≤ 3 := Nat.lt_succ_iff.mp k.isLt
      have hmk : |2 * (k.val : ℤ) + 1| ≤ 32 := by rw [abs_of_nonneg (by omega)]; omega
      have := isFloat64_dyadic_363 (2 * (k.val : ℤ) + 1) (-2) hmk (by norm_num) (by norm_num)
      convert this using 1; push_cast; norm_num; ring
    · have hk8 : k.val ≤ 7 := Nat.lt_succ_iff.mp k.isLt
      have hmk : |2 * (k.val : ℤ) + 1| ≤ 32 := by rw [abs_of_nonneg (by omega)]; omega
      have := isFloat64_dyadic_363 (2 * (k.val : ℤ) + 1) (-3) hmk (by norm_num) (by norm_num)
      convert this using 1; push_cast; norm_num; ring
  have hcx_fl : IsFloat64 ((2 * (k.val : ℝ) + 1) / (n : ℝ) - 1) := by
    rcases hn with rfl | rfl
    · have hk4 : k.val ≤ 3 := Nat.lt_succ_iff.mp k.isLt
      have hmk : |2 * (k.val : ℤ) - 3| ≤ 32 := abs_le.mpr ⟨by omega, by omega⟩
      have := isFloat64_dyadic_363 (2 * (k.val : ℤ) - 3) (-2) hmk (by norm_num) (by norm_num)
      convert this using 1; push_cast; norm_num; ring
    · have hk8 : k.val ≤ 7 := Nat.lt_succ_iff.mp k.isLt
      have hmk : |2 * (k.val : ℤ) - 7| ≤ 32 := abs_le.mpr ⟨by omega, by omega⟩
      have := isFloat64_dyadic_363 (2 * (k.val : ℤ) - 7) (-3) hmk (by norm_num) (by norm_num)
      convert this using 1; push_cast; norm_num; ring
  have hcx_div := div_rn_exact_363 M (hx := isFloat64_2m1_363 k.val (by omega))
    (hy := isFloat64_nat_363 n (by omega)) hpos_n.ne' hdiv_fl
  have hcx_sub := sub_rn_exact_363 M (hx := hdiv_fl) (hy := RoundingBallsAux.isFloat64_one) hcx_fl
  obtain ⟨fac, hfac, heq_fac, hfac_lo, hfac_hi⟩ := one_add_1e12_bounds_363 M
  have hfac_pos : 0 < fac := by linarith [u_lt_363]
  obtain ⟨rad, hrad, heq_rad, _, herr_rad⟩ := div_rn_fin_nn_363 M
    (hx := hfac) (hy := isFloat64_nat_363 n (by omega)) hfac_pos.le hpos_n
    (by rcases hn with rfl | rfl <;> norm_num at * <;> linarith)
  have hrad_lo : 1 / (n : ℝ) ≤ rad := by
    have hη := etaMin_half_le_u_div_100_363
    have h1 : 1 + 1 / (2 * (10 : ℝ) ^ 12) ≤ (1 - u) * (1 + 1 / (10 : ℝ) ^ 12 - 2 * u) := by
      have := mul_le_mul_of_nonneg_left (by linarith [u_lt_363] : 1 + 1 / (10 : ℝ) ^ 12 - 2 * u ≤ 2) (by linarith [u_pos_363] : 0 ≤ u)
      linarith [u_lt_363]
    have h2 : etaMin / 2 ≤ (1 / (2 * (10 : ℝ) ^ 12)) / (n : ℝ) := by
      have : u / 100 ≤ (1 / (2 * (10 : ℝ) ^ 12)) / (n : ℝ) := by
        rcases hn with rfl | rfl <;> linarith [u_lt_363]
      linarith
    have h3 : (1 + 1 / (2 * (10 : ℝ) ^ 12)) / (n : ℝ) ≤ (1 - u) * (fac / (n : ℝ)) := by
      calc (1 + 1 / (2 * (10 : ℝ) ^ 12)) / (n : ℝ)
          ≤ (1 - u) * (1 + 1 / (10 : ℝ) ^ 12 - 2 * u) / (n : ℝ) := div_le_div_of_nonneg_right h1 hpos_n.le
        _ = (1 - u) * ((1 + 1 / (10 : ℝ) ^ 12 - 2 * u) / (n : ℝ)) := by ring
        _ ≤ (1 - u) * (fac / (n : ℝ)) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hfac_lo hpos_n.le) (by linarith [u_lt_363])
    have h3' : (1 + 1 / (2 * (10 : ℝ) ^ 12)) / (n : ℝ) = 1 / (n : ℝ) + (1 / (2 * (10 : ℝ) ^ 12)) / (n : ℝ) := by ring
    linarith only [(abs_le.mp herr_rad).1, h2, h3, h3']
  unfold segmentDisc
  dsimp only [Disc.InDisc, CF.IsFin, CF.val, Float64Val.IsFin, Float64Val.val, float64One, float64Zero]
  rw [toFloat_exact_363 M (isFloat64_nat_363 n (by omega)),
      add_half_eq_363 M k.val (by omega), mul_two_half_eq_363 M k.val (by omega),
      hcx_div, hcx_sub]
  rw [show M.add_rn (.finite 1 RoundingBallsAux.isFloat64_one) (toFloat M (1 / 10 ^ 12)) = .finite fac hfac from heq_fac,
      heq_rad]
  refine ⟨⟨trivial, trivial⟩, trivial, ?_⟩
  have hnorm : ‖(⟨x, 0⟩ : ℂ) - ⟨(2 * (k.val : ℝ) + 1) / (n : ℝ) - 1, 0⟩‖ =
      |x - ((2 * (k.val : ℝ) + 1) / (n : ℝ) - 1)| := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [Real.sqrt_mul_self_eq_abs]
  rw [hnorm, show (2 * (k.val : ℝ) + 1) / (n : ℝ) - 1 = (((k.val : ℝ) + 1 / 2) * 2 / (n : ℝ) - 1) by ring]
  linarith

theorem rnd_363 : RND_363 := by
  intro M L hO sCos sSin sHyp e
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv0 hvpi; exact part_a_363 M L hO sCos sSin e v hv0 hvpi
  · intro z hzim hE; exact part_b_363 M L hO sHyp e z hzim hE
  · intro x hx1 hx2; exact part_c_363 M 4 (Or.inl rfl) x hx1 hx2
  · intro x hx1 hx2; exact part_c_363 M 8 (Or.inr rfl) x hx1 hx2

end NSOrbit
