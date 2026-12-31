import NSOrbit.Statements.Rnd3aA

open NSOrbit.Rnd3a

namespace NSOrbit.Rnd201Main

private lemma u_eq_zpow : u = (2 : ℝ) ^ (-53 : ℤ) := rfl

private lemma u_pos : 0 < u := by rw [u_eq_zpow]; positivity

private lemma omegaMax_pos : 0 < omegaMax :=
  sub_pos.mpr (zpow_lt_zpow_right₀ (by norm_num) (by norm_num))

private lemma two_le_omegaMax : (2 : ℝ) ≤ omegaMax := by
  unfold omegaMax
  have h1 : (2 : ℝ) ≤ (2 : ℝ) ^ (971 : ℤ) := by
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℤ) := by norm_num
      _ ≤ (2 : ℝ) ^ (971 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h2 : (2 : ℝ) ^ (971 : ℤ) ≤ (2 : ℝ) ^ (1023 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h4 : (2 : ℝ) ^ (1024 : ℤ) = 2 * (2 : ℝ) ^ (1023 : ℤ) := by
    calc (2 : ℝ) ^ (1024 : ℤ) = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (1023 : ℤ) := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
      _ = 2 * (2 : ℝ) ^ (1023 : ℤ) := by norm_num
  change (2 : ℝ) ≤ (2 : ℝ) ^ (1024 : ℤ) - (2 : ℝ) ^ (971 : ℤ)
  rw [h4]
  have h5 : (2 : ℝ) ^ (971 : ℤ) + (2 : ℝ) ^ (971 : ℤ) ≤ 2 * (2 : ℝ) ^ (1023 : ℤ) := by
    rw [← two_mul]; exact mul_le_mul_of_nonneg_left h2 (by norm_num)
  exact le_sub_iff_add_le.mpr (le_trans (add_le_add_left h1 _) h5)

private lemma one_le_omegaMax : (1 : ℝ) ≤ omegaMax := le_trans (by norm_num) two_le_omegaMax

private lemma isFloat64_one_add_two_mul_u {i : ℤ} (hi0 : 0 ≤ i) (hi1 : i < (2 : ℤ) ^ 51) :
    IsFloat64 (1 + (2 * (i : ℝ)) * u) := by
  refine ⟨⟨(2 : ℤ) ^ 52 + i, -52, by rw [abs_of_nonneg (by omega)]; omega, by norm_num, ?_⟩, ?_⟩
  · have h2 : (2 : ℝ) ^ (-52 : ℤ) = 2 * u := by
      rw [u_eq_zpow]
      calc (2 : ℝ) ^ (-52 : ℤ) = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (-53 : ℤ) := by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
        _ = 2 * (2 : ℝ) ^ (-53 : ℤ) := by norm_num
    have h52 : (((2 : ℤ) ^ 52 : ℤ) : ℝ) * (2 : ℝ) ^ (-52 : ℤ) = 1 := by
      rw [show (((2 : ℤ) ^ 52 : ℤ) : ℝ) = (2 : ℝ) ^ (52 : ℤ) by norm_num,
          ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    rw [Int.cast_add, add_mul, h52, h2]; ring
  · have hpos : 0 ≤ 1 + (2 * (i : ℝ)) * u := by
      have : (0 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi0
      nlinarith [u_pos]
    rw [abs_of_nonneg hpos]
    have hle2 : 1 + (2 * (i : ℝ)) * u ≤ 2 := by
      have h1 : (i : ℝ) ≤ (2 : ℝ) ^ (51 : ℤ) := by exact_mod_cast (le_of_lt hi1)
      have h2 : (2 : ℝ) * (2 : ℝ) ^ (51 : ℤ) * u = 1 / 2 := by
        rw [u_eq_zpow]
        calc (2 : ℝ) * (2 : ℝ) ^ (51 : ℤ) * (2 : ℝ) ^ (-53 : ℤ)
            = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (51 : ℤ) * (2 : ℝ) ^ (-53 : ℤ) := by norm_num
          _ = (2 : ℝ) ^ (-1 : ℤ) := by
              rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
                  ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
          _ = 1 / 2 := by norm_num
      nlinarith [u_pos]
    linarith [two_le_omegaMax]

private lemma isFloat64_one_sub_mul_u {i : ℤ} (hi1 : 1 ≤ i) (hi2 : i ≤ (2 : ℤ) ^ 52) :
    IsFloat64 (1 - (i : ℝ) * u) := by
  refine ⟨⟨(2 : ℤ) ^ 53 - i, -53, by rw [abs_of_nonneg (by omega)]; omega, by norm_num, ?_⟩, ?_⟩
  · rw [← u_eq_zpow]
    have h53 : (((2 : ℤ) ^ 53 : ℤ) : ℝ) * u = 1 := by
      rw [u_eq_zpow, show (((2 : ℤ) ^ 53 : ℤ) : ℝ) = (2 : ℝ) ^ (53 : ℤ) by norm_num,
          ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    rw [Int.cast_sub, sub_mul, h53]
  · have hnn : 0 ≤ 1 - (i : ℝ) * u := by
      have : (i : ℝ) ≤ (2 : ℝ) ^ (52 : ℤ) := by exact_mod_cast hi2
      have h52 : (2 : ℝ) ^ (52 : ℤ) * u = 1 / 2 := by
        rw [u_eq_zpow, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
      nlinarith [u_pos]
    rw [abs_of_nonneg hnn]
    have h1le : 1 - (i : ℝ) * u ≤ 1 := by
      have : (0 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (by omega : 0 ≤ i)
      nlinarith [u_pos]
    linarith [one_le_omegaMax]

private lemma isFloat64_zpow_small (e : ℤ) (he0 : -1074 ≤ e) (he1 : e ≤ 0) :
    IsFloat64 ((2 : ℝ) ^ e) := by
  refine ⟨⟨1, e, by norm_num, he0, by norm_num⟩, ?_⟩
  rw [abs_of_pos (by positivity)]
  have h1 : (2 : ℝ) ^ e ≤ 1 := by
    calc (2 : ℝ) ^ e ≤ (2 : ℝ) ^ (0 : ℤ) := zpow_le_zpow_right₀ (by norm_num) he1
      _ = 1 := by norm_num
  linarith [one_le_omegaMax]

private lemma rn_eq_self_of_isFloat64Unbounded {M : ArithModel} {x : ℝ}
    (hx : IsFloat64Unbounded x) : M.rn x = x := by
  have h := M.rn_nearest x x hx
  simp only [sub_self, abs_zero] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

private lemma float_step_of_ge_pow {f : ℝ} (hf : IsFloat64Unbounded f) (e : ℤ)
    (_he : -1074 ≤ e) (hge : (2 : ℝ) ^ e ≤ f) :
    ∃ k : ℤ, f = (k : ℝ) * (2 : ℝ) ^ (e - 52) := by
  rcases hf with ⟨m, d, hm, hd, rfl⟩
  by_cases hde : e - 52 ≤ d
  · have hnat : ∃ t : ℕ, d = e - 52 + (t : ℤ) := ⟨(d - (e - 52)).toNat, by omega⟩
    rcases hnat with ⟨t, rfl⟩
    refine ⟨m * (2 : ℤ) ^ t, ?_⟩
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
    push_cast; ring
  · exfalso
    have hlt : d ≤ e - 53 := by omega
    have hpow : (2 : ℝ) ^ d ≤ (2 : ℝ) ^ (e - 53) := zpow_le_zpow_right₀ (by norm_num) hlt
    have hm_le : (m : ℝ) ≤ (2 : ℝ) ^ (53 : ℤ) - 1 := by
      have : m ≤ (2 : ℤ) ^ 53 - 1 := (abs_le.mp hm).2
      exact_mod_cast this
    have hprod : (m : ℝ) * (2 : ℝ) ^ d < (2 : ℝ) ^ e := by
      have hp1 : (m : ℝ) * (2 : ℝ) ^ d ≤ ((2 : ℝ) ^ (53 : ℤ) - 1) * (2 : ℝ) ^ (e - 53) := by
        calc (m : ℝ) * (2 : ℝ) ^ d
            ≤ ((2 : ℝ) ^ (53 : ℤ) - 1) * (2 : ℝ) ^ d :=
              mul_le_mul_of_nonneg_right hm_le (by positivity)
          _ ≤ ((2 : ℝ) ^ (53 : ℤ) - 1) * (2 : ℝ) ^ (e - 53) :=
              mul_le_mul_of_nonneg_left hpow (by norm_num)
      have hp2 : (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ (e - 53) = (2 : ℝ) ^ e := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring_nf
      linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (e - 53)]
    linarith

private lemma rn_pin_one_add_two_mul_u {M : ArithModel} {x : ℝ} {i : ℤ}
    (hi1 : 1 ≤ i) (hi2 : i < (2 : ℤ) ^ 51 - 1)
    (hdist : |x - (1 + (2 * (i : ℝ)) * u)| < u) :
    M.rn x = 1 + (2 * (i : ℝ)) * u := by
  set y : ℝ := 1 + (2 * (i : ℝ)) * u
  have hyF : IsFloat64 y := isFloat64_one_add_two_mul_u (by omega) (by omega)
  have hnear : |M.rn x - x| ≤ |y - x| := M.rn_nearest x y hyF.1
  have htri : |M.rn x - y| < 2 * u := by
    have h1 : |y - x| < u := by rwa [abs_sub_comm] at hdist
    have h2 : |M.rn x - y| ≤ |M.rn x - x| + |x - y| := abs_sub_le _ _ _
    linarith
  have hge1 : (2 : ℝ) ^ (0 : ℤ) ≤ M.rn x := by
    rw [zpow_zero]
    have hy1 : 1 + 2 * u ≤ y := by
      have : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
      nlinarith [u_pos]
    have := (abs_lt.mp htri).1
    linarith
  rcases float_step_of_ge_pow (M.rn_mem x) 0 (by norm_num) hge1 with ⟨k, hk⟩
  have h2u : (2 : ℝ) ^ ((0 : ℤ) - 52) = 2 * u := by
    rw [u_eq_zpow]
    calc (2 : ℝ) ^ ((0 : ℤ) - 52) = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (-53 : ℤ) := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
      _ = 2 * (2 : ℝ) ^ (-53 : ℤ) := by norm_num
  rw [h2u] at hk
  have hk_eq : k = (2 : ℤ) ^ 52 + i := by
    have h1 : (1 : ℝ) = ((2 : ℤ) ^ 52 : ℝ) * (2 * u) := by
      rw [u_eq_zpow]
      calc (1 : ℝ) = (2 : ℝ) ^ (52 : ℤ) * (2 : ℝ) ^ (-52 : ℤ) := by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
        _ = ((2 : ℤ) ^ 52 : ℝ) * (2 * (2 : ℝ) ^ (-53 : ℤ)) := by
            have : (2 : ℝ) ^ (-52 : ℤ) = 2 * (2 : ℝ) ^ (-53 : ℤ) := by
              calc (2 : ℝ) ^ (-52 : ℤ) = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (-53 : ℤ) := by
                    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
                _ = 2 * (2 : ℝ) ^ (-53 : ℤ) := by norm_num
            rw [this]; norm_num
    have hdiff : |((k - ((2 : ℤ) ^ 52 + i) : ℤ) : ℝ)| * (2 * u) < 2 * u := by
      have : M.rn x - y = ((k - ((2 : ℤ) ^ 52 + i) : ℤ) : ℝ) * (2 * u) := by
        rw [hk, show y = 1 + (2 * (i : ℝ)) * u from rfl, h1]; push_cast; ring
      rw [this, abs_mul] at htri
      rwa [abs_of_pos (by linarith [u_pos] : 0 < 2 * u)] at htri
    have hlt1 : |k - ((2 : ℤ) ^ 52 + i)| < 1 := by
      have : |((k - ((2 : ℤ) ^ 52 + i) : ℤ) : ℝ)| < 1 := by nlinarith [u_pos]
      exact_mod_cast this
    rw [abs_lt] at hlt1; omega
  rw [hk, hk_eq]
  have h1 : (((2 : ℤ) ^ 52 : ℤ) : ℝ) * (2 * u) = 1 := by
    rw [u_eq_zpow]
    calc (((2 : ℤ) ^ 52 : ℤ) : ℝ) * (2 * (2 : ℝ) ^ (-53 : ℤ))
        = (2 : ℝ) ^ (52 : ℤ) * (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (-53 : ℤ) := by norm_num
      _ = 1 := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
              ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  rw [Int.cast_add, add_mul, h1]; ring

private lemma rn_pin_one_sub_mul_u {M : ArithModel} {x : ℝ} {i : ℤ}
    (hi1 : 1 ≤ i) (hi2 : i < (2 : ℤ) ^ 52 - 1)
    (hdist : |x - (1 - (i : ℝ) * u)| < u / 2) :
    M.rn x = 1 - (i : ℝ) * u := by
  set y : ℝ := 1 - (i : ℝ) * u
  have hyF : IsFloat64 y := isFloat64_one_sub_mul_u (by omega) (by omega)
  have hnear : |M.rn x - x| ≤ |y - x| := M.rn_nearest x y hyF.1
  have htri : |M.rn x - y| < u := by
    have h1 : |y - x| < u / 2 := by rwa [abs_sub_comm] at hdist
    have h2 : |M.rn x - y| ≤ |M.rn x - x| + |x - y| := abs_sub_le _ _ _
    linarith
  have hgehalf : (2 : ℝ) ^ (-1 : ℤ) ≤ M.rn x := by
    have hyh : (1 : ℝ) / 2 + u ≤ y := by
      have hi_le : (i : ℝ) ≤ (2 : ℝ) ^ (52 : ℤ) - 1 := by exact_mod_cast (by omega : i ≤ (2 : ℤ) ^ 52 - 1)
      have h52 : (2 : ℝ) ^ (52 : ℤ) * u = 1 / 2 := by
        rw [u_eq_zpow, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
      nlinarith [u_pos]
    have := (abs_lt.mp htri).1
    have hhalf : (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 := by norm_num
    rw [hhalf]
    linarith
  rcases float_step_of_ge_pow (M.rn_mem x) (-1) (by norm_num) hgehalf with ⟨k, hk⟩
  have hstep : (2 : ℝ) ^ ((-1 : ℤ) - 52) = u := by rw [u_eq_zpow]; norm_num
  rw [hstep] at hk
  have h1 : ((2 : ℤ) ^ 53 : ℝ) * u = 1 := by
    rw [u_eq_zpow, show ((2 : ℤ) ^ 53 : ℝ) = (2 : ℝ) ^ (53 : ℤ) by norm_num,
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  have hk_eq : k = (2 : ℤ) ^ 53 - i := by
    have hdiff : |((k - ((2 : ℤ) ^ 53 - i) : ℤ) : ℝ)| * u < u := by
      have : M.rn x - y = ((k - ((2 : ℤ) ^ 53 - i) : ℤ) : ℝ) * u := by
        rw [hk, show y = 1 - (i : ℝ) * u from rfl, ← h1]; push_cast; ring
      rw [this, abs_mul, abs_of_pos u_pos] at htri
      exact htri
    have hlt1 : |k - ((2 : ℤ) ^ 53 - i)| < 1 := by
      have : |((k - ((2 : ℤ) ^ 53 - i) : ℤ) : ℝ)| < 1 := by nlinarith [u_pos]
      exact_mod_cast this
    rw [abs_lt] at hlt1; omega
  rw [hk, hk_eq, Int.cast_sub, sub_mul]
  rw [show (((2 : ℤ) ^ 53 : ℤ) : ℝ) * u = 1 by rw [Int.cast_pow, Int.cast_ofNat]; exact h1]

private lemma rn_rel_err_of_pow_sandwich {M : ArithModel} {d : ℝ} {e : ℤ}
    (he0 : -1022 ≤ e) (hlo : (2 : ℝ) ^ e ≤ d) (hhi : d ≤ (2 : ℝ) ^ (e + 1)) :
    |M.rn d - d| ≤ u * d := by
  set step : ℝ := (2 : ℝ) ^ (e - 52)
  have hstep_pos : 0 < step := by positivity
  set q : ℤ := ⌊d / step⌋
  have hq_lo : (q : ℝ) * step ≤ d := (le_div_iff₀ hstep_pos).mp (Int.floor_le _)
  have hq_hi : d ≤ ((q + 1 : ℤ) : ℝ) * step := by
    have := (div_lt_iff₀ hstep_pos).mp (Int.lt_floor_add_one (d / step))
    push_cast; linarith
  have hq_nn : 0 ≤ q := by
    have : (0 : ℝ) ≤ d / step := div_nonneg (le_trans (by positivity) hlo) (le_of_lt hstep_pos)
    exact Int.floor_nonneg.mpr this
  have hq_bd : q ≤ (2 : ℤ) ^ 53 := by
    have hdiv : d / step ≤ (2 : ℝ) ^ (53 : ℤ) := by
      rw [div_le_iff₀ hstep_pos]
      calc d ≤ (2 : ℝ) ^ (e + 1) := hhi
        _ = (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ (e - 52) := by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring_nf
    exact Int.floor_le_iff.mpr (by push_cast; linarith)
  have hpick : ∃ m : ℤ, IsFloat64Unbounded ((m : ℝ) * step) ∧
      |(m : ℝ) * step - d| ≤ step / 2 := by
    by_cases hhalf : d - (q : ℝ) * step ≤ step / 2
    · by_cases hqmax : q ≤ (2 : ℤ) ^ 53 - 1
      · refine ⟨q, ⟨q, e - 52, by rw [abs_of_nonneg hq_nn]; exact hqmax, by omega, rfl⟩, ?_⟩
        rw [abs_of_nonpos (by linarith)]; linarith
      · have hqeq : q = (2 : ℤ) ^ 53 := by omega
        refine ⟨q, ⟨(2 : ℤ) ^ 52, e - 51, by norm_num, by omega, ?_⟩, ?_⟩
        · have : (2 : ℝ) ^ (e - 51) = 2 * step := by
            calc (2 : ℝ) ^ (e - 51) = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (e - 52) := by
                  rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring_nf
              _ = 2 * step := by norm_num; rfl
          rw [this, hqeq]; push_cast; ring
        · rw [abs_of_nonpos (by linarith)]; linarith
    · push Not at hhalf
      by_cases hqmax : q + 1 ≤ (2 : ℤ) ^ 53 - 1
      · refine ⟨q + 1, ⟨q + 1, e - 52, by rw [abs_of_nonneg (by linarith)]; exact hqmax, by linarith, rfl⟩, ?_⟩
        rw [abs_of_nonneg (by linarith)]; push_cast at hq_hi ⊢; linarith
      · have hq_lt : q < (2 : ℤ) ^ 53 := by
          have : (q : ℝ) * step < ((2 : ℤ) ^ 53 : ℝ) * step := by
            have h1 : d ≤ ((2 : ℤ) ^ 53 : ℝ) * step := by
              calc d ≤ (2 : ℝ) ^ (e + 1) := hhi
                _ = (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ (e - 52) := by
                    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring_nf
                _ = ((2 : ℤ) ^ 53 : ℝ) * step := by norm_num; rfl
            linarith
          have : (q : ℝ) < ((2 : ℤ) ^ 53 : ℝ) := lt_of_mul_lt_mul_right this (le_of_lt hstep_pos)
          exact_mod_cast this
        have hqeq : q + 1 = (2 : ℤ) ^ 53 := by omega
        refine ⟨q + 1, ⟨(2 : ℤ) ^ 52, e - 51, by norm_num, by linarith, ?_⟩, ?_⟩
        · have : (2 : ℝ) ^ (e - 51) = 2 * step := by
            calc (2 : ℝ) ^ (e - 51) = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (e - 52) := by
                  rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring_nf
              _ = 2 * step := by norm_num; rfl
          rw [this, hqeq]; push_cast; ring
        · rw [abs_of_nonneg (by linarith)]; push_cast at hq_hi ⊢; linarith
  rcases hpick with ⟨m, hmF, hmdist⟩
  have hnear := M.rn_nearest d ((m : ℝ) * step) hmF
  have hstep_half : step / 2 = u * (2 : ℝ) ^ e := by
    rw [u_eq_zpow]
    calc (2 : ℝ) ^ (e - 52) / 2 = (2 : ℝ) ^ (e - 52) * (2 : ℝ) ^ (-1 : ℤ) := by
          rw [div_eq_mul_inv]; norm_num
      _ = (2 : ℝ) ^ (-53 : ℤ) * (2 : ℝ) ^ e := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
              ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring_nf
  have hle : step / 2 ≤ u * d := by
    rw [hstep_half]; exact mul_le_mul_of_nonneg_left hlo (le_of_lt u_pos)
  linarith

private lemma rn_dec_rel_err (M : ArithModel) (k : ℕ)
    (hk : k ∈ ({9, 10, 11, 12, 13, 14, 15} : Finset ℕ)) :
    |M.rn (1 / (10 : ℝ) ^ k) - 1 / (10 : ℝ) ^ k| ≤ u * (1 / (10 : ℝ) ^ k) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rn_rel_err_of_pow_sandwich (e := -30) (by norm_num) (by norm_num) (by norm_num)
  · exact rn_rel_err_of_pow_sandwich (e := -34) (by norm_num) (by norm_num) (by norm_num)
  · exact rn_rel_err_of_pow_sandwich (e := -37) (by norm_num) (by norm_num) (by norm_num)
  · exact rn_rel_err_of_pow_sandwich (e := -40) (by norm_num) (by norm_num) (by norm_num)
  · exact rn_rel_err_of_pow_sandwich (e := -44) (by norm_num) (by norm_num) (by norm_num)
  · exact rn_rel_err_of_pow_sandwich (e := -47) (by norm_num) (by norm_num) (by norm_num)
  · exact rn_rel_err_of_pow_sandwich (e := -50) (by norm_num) (by norm_num) (by norm_num)

private lemma eqVal_one_add_dec (M : ArithModel) (L : ArithLibsV5) (k : ℕ) (i : ℤ)
    (hk : k ∈ ({9, 10, 11, 12, 13, 14, 15} : Finset ℕ))
    (hi1 : 1 ≤ i) (hi2 : i < (2 : ℤ) ^ 51 - 1)
    (hgap : |(1 / (10 : ℝ) ^ k) - (2 * (i : ℝ)) * u| + u * (1 / (10 : ℝ) ^ k) < u) :
    ((1 + FloatExpr.lit (1 / (10 : ℝ) ^ k)).eval M L).IsFin ∧
    (1 + FloatExpr.lit (1 / (10 : ℝ) ^ k)).num M L = 1 + (2 * (i : ℝ)) * u := by
  have h1F : IsFloat64 1 := by simpa using isFloat64_zpow_small 0 (by norm_num) (by norm_num)
  have hd_err := rn_dec_rel_err M k hk
  have hd_le_om : |M.rn (1 / (10 : ℝ) ^ k)| ≤ omegaMax := by
    have h1 : 1 / (10 : ℝ) ^ k ≤ 1 := by
      have : (1 : ℝ) ≤ (10 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      exact div_le_one_of_le₀ this (by positivity)
    have h2 : |M.rn (1 / (10 : ℝ) ^ k)| ≤ (1 + u) * (1 / (10 : ℝ) ^ k) := by
      have := abs_sub_abs_le_abs_sub (M.rn (1 / (10 : ℝ) ^ k)) (1 / (10 : ℝ) ^ k)
      rw [abs_of_pos (by positivity : 0 < 1 / (10 : ℝ) ^ k)] at this
      linarith
    have h3 : u ≤ 1 := by rw [u_eq_zpow]; norm_num
    have h4 : (2 : ℝ) ≤ omegaMax := two_le_omegaMax
    have h5 : (1 + u) * (1 / (10 : ℝ) ^ k) ≤ 2 := by
      have : 0 ≤ 1 / (10 : ℝ) ^ k := by positivity
      nlinarith
    linarith
  have hdist : |(1 + M.rn (1 / (10 : ℝ) ^ k)) - (1 + (2 * (i : ℝ)) * u)| < u := by
    have htri : |M.rn (1 / (10 : ℝ) ^ k) - (2 * (i : ℝ)) * u| ≤
        |M.rn (1 / (10 : ℝ) ^ k) - 1 / (10 : ℝ) ^ k| +
        |(1 / (10 : ℝ) ^ k) - (2 * (i : ℝ)) * u| := abs_sub_le _ _ _
    have hrew : (1 + M.rn (1 / (10 : ℝ) ^ k)) - (1 + (2 * (i : ℝ)) * u) =
        M.rn (1 / (10 : ℝ) ^ k) - (2 * (i : ℝ)) * u := by ring
    rw [hrew]; linarith
  have hpin := rn_pin_one_add_two_mul_u (M := M) hi1 hi2 hdist
  have hresF : IsFloat64 (1 + (2 * (i : ℝ)) * u) :=
    isFloat64_one_add_two_mul_u (by omega) (by omega)
  have heval : (1 + FloatExpr.lit (1 / (10 : ℝ) ^ k)).eval M L =
      .finite (1 + (2 * (i : ℝ)) * u) hresF := by
    simp only [FloatExpr.eval, toFloat]
    have hround1 : roundRNVal M.rn M.rn_mem 1 = .finite 1 h1F := by
      unfold roundRNVal
      have hr1 : M.rn 1 = 1 := rn_eq_self_of_isFloat64Unbounded h1F.1
      have hle1 : |M.rn 1| ≤ omegaMax := by rw [hr1]; exact h1F.2
      rw [dif_pos hle1]; congr 1
    have hroundd : roundRNVal M.rn M.rn_mem (1 / (10 : ℝ) ^ k) =
        .finite (M.rn (1 / (10 : ℝ) ^ k)) ⟨M.rn_mem _, hd_le_om⟩ := by
      unfold roundRNVal; rw [dif_pos hd_le_om]
    rw [Nat.cast_one, hround1, hroundd, M.add_rn_eq]
    change roundRNVal M.rn M.rn_mem (1 + M.rn (1 / (10 : ℝ) ^ k)) = _
    unfold roundRNVal
    have hle : |M.rn (1 + M.rn (1 / (10 : ℝ) ^ k))| ≤ omegaMax := by
      rw [hpin]; exact hresF.2
    rw [dif_pos hle]; congr 1
  exact ⟨by rw [heval]; trivial, by rw [FloatExpr.num, heval]; rfl⟩

end NSOrbit.Rnd201Main

namespace NSOrbit

theorem rnd_201 : RND_201 := by
  intro M L
  dsimp only
  have h15 := Rnd201Main.eqVal_one_add_dec M L 15 5 (by decide) (by norm_num) (by norm_num)
    (by rw [Rnd201Main.u_eq_zpow]; norm_num)
  have h14 := Rnd201Main.eqVal_one_add_dec M L 14 45 (by decide) (by norm_num) (by norm_num)
    (by rw [Rnd201Main.u_eq_zpow]; norm_num)
  have h13 := Rnd201Main.eqVal_one_add_dec M L 13 450 (by decide) (by norm_num) (by norm_num)
    (by rw [Rnd201Main.u_eq_zpow]; norm_num)
  have h12 := Rnd201Main.eqVal_one_add_dec M L 12 4504 (by decide) (by norm_num) (by norm_num)
    (by rw [Rnd201Main.u_eq_zpow]; norm_num)
  have h11 := Rnd201Main.eqVal_one_add_dec M L 11 45036 (by decide) (by norm_num) (by norm_num)
    (by rw [Rnd201Main.u_eq_zpow]; norm_num)
  have h10 := Rnd201Main.eqVal_one_add_dec M L 10 450360 (by decide) (by norm_num) (by norm_num)
    (by rw [Rnd201Main.u_eq_zpow]; norm_num)
  have h9 := Rnd201Main.eqVal_one_add_dec M L 9 4503600 (by decide) (by norm_num) (by norm_num)
    (by rw [Rnd201Main.u_eq_zpow]; norm_num)
  have h1F : IsFloat64 1 := by simpa using Rnd201Main.isFloat64_zpow_small 0 (by norm_num) (by norm_num)
  have hround1 : roundRNVal M.rn M.rn_mem 1 = .finite 1 h1F := by
    unfold roundRNVal
    have hr1 : M.rn 1 = 1 := Rnd201Main.rn_eq_self_of_isFloat64Unbounded (M := M) h1F.1
    have hle1 : |M.rn 1| ≤ omegaMax := by rw [hr1]; exact h1F.2
    rw [dif_pos hle1]; congr 1

  have h13m : ((1 - FloatExpr.lit (1 / (10 : ℝ) ^ (13 : ℕ))).eval M L).IsFin ∧
      (1 - FloatExpr.lit (1 / (10 : ℝ) ^ (13 : ℕ))).num M L = 1 - 901 * u := by
    have hd_err := Rnd201Main.rn_dec_rel_err M 13 (by decide)
    have hd_le_om : |M.rn (1 / (10 : ℝ) ^ (13 : ℕ))| ≤ omegaMax := by
      have h1 : |M.rn (1 / (10 : ℝ) ^ (13 : ℕ))| ≤ (1 + u) * (1 / (10 : ℝ) ^ (13 : ℕ)) := by
        have := abs_sub_abs_le_abs_sub (M.rn (1 / (10 : ℝ) ^ (13 : ℕ))) (1 / (10 : ℝ) ^ (13 : ℕ))
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / (10 : ℝ) ^ (13 : ℕ))] at this
        linarith
      have h2 : (1 + u) * (1 / (10 : ℝ) ^ (13 : ℕ)) ≤ 2 := by
        rw [Rnd201Main.u_eq_zpow]; norm_num
      linarith [Rnd201Main.two_le_omegaMax]
    have hdist : |(1 - M.rn (1 / (10 : ℝ) ^ (13 : ℕ))) - (1 - (901 : ℤ) * u)| < u / 2 := by
      have hrew : (1 - M.rn (1 / (10 : ℝ) ^ (13 : ℕ))) - (1 - (901 : ℤ) * u) =
          (901 : ℝ) * u - M.rn (1 / (10 : ℝ) ^ (13 : ℕ)) := by push_cast; ring
      rw [hrew]
      have htri : |(901 : ℝ) * u - M.rn (1 / (10 : ℝ) ^ (13 : ℕ))| ≤
          |(901 : ℝ) * u - 1 / (10 : ℝ) ^ (13 : ℕ)| +
          |1 / (10 : ℝ) ^ (13 : ℕ) - M.rn (1 / (10 : ℝ) ^ (13 : ℕ))| := abs_sub_le _ _ _
      rw [abs_sub_comm (1 / (10 : ℝ) ^ (13 : ℕ))] at htri
      have hnum : |(901 : ℝ) * u - 1 / (10 : ℝ) ^ (13 : ℕ)| +
          u * (1 / (10 : ℝ) ^ (13 : ℕ)) < u / 2 := by
        rw [Rnd201Main.u_eq_zpow]; norm_num
      linarith
    have hpin := Rnd201Main.rn_pin_one_sub_mul_u (M := M) (i := 901) (by norm_num) (by norm_num) hdist
    have hresF : IsFloat64 (1 - 901 * u) := by
      simpa using Rnd201Main.isFloat64_one_sub_mul_u (i := 901) (by norm_num) (by norm_num)
    have heval : (1 - FloatExpr.lit (1 / (10 : ℝ) ^ (13 : ℕ))).eval M L =
        .finite (1 - 901 * u) hresF := by
      change M.sub_rn (roundRNVal M.rn M.rn_mem ((1 : ℕ) : ℝ))
        (roundRNVal M.rn M.rn_mem (1 / (10 : ℝ) ^ (13 : ℕ))) = _
      have hroundd : roundRNVal M.rn M.rn_mem (1 / (10 : ℝ) ^ (13 : ℕ)) =
          .finite (M.rn (1 / (10 : ℝ) ^ (13 : ℕ))) ⟨M.rn_mem _, hd_le_om⟩ := by
        unfold roundRNVal; rw [dif_pos hd_le_om]
      rw [Nat.cast_one, hround1, hroundd, M.sub_rn_eq]
      change roundRNVal M.rn M.rn_mem (1 + -M.rn (1 / (10 : ℝ) ^ (13 : ℕ))) = _
      unfold roundRNVal
      rw [← sub_eq_add_neg]
      have hle : |M.rn (1 - M.rn (1 / (10 : ℝ) ^ (13 : ℕ)))| ≤ omegaMax := by
        rw [hpin]; exact_mod_cast hresF.2
      rw [dif_pos hle]; congr 1
    exact ⟨by rw [heval]; trivial, by rw [FloatExpr.num, heval]; rfl⟩

  have hdown : (Rnd3a.DOWN.eval M L).IsFin ∧ Rnd3a.DOWN.num M L = 1 - 9008 * u := by
    have hupF : IsFloat64 (1 + 9008 * u) := by
      rw [show 1 + 9008 * u = 1 + (2 * ((4504 : ℤ) : ℝ)) * u by norm_num]
      exact Rnd201Main.isFloat64_one_add_two_mul_u (i := 4504) (by norm_num) (by norm_num)
    have hup_eq : Rnd3a.UP.eval M L = .finite (1 + 9008 * u) hupF := by
      have h12' : ((1 + FloatExpr.lit (1 / (10 : ℝ) ^ (12 : ℕ))).eval M L).IsFin ∧
          (1 + FloatExpr.lit (1 / (10 : ℝ) ^ (12 : ℕ))).num M L = 1 + 9008 * u :=
        ⟨h12.1, by rw [h12.2]; norm_num⟩
      have heq_up : Rnd3a.UP = 1 + FloatExpr.lit (1 / (10 : ℝ) ^ (12 : ℕ)) := by
        change (1 : FloatExpr) + FloatExpr.lit ((OfScientific.ofScientific 1 true 12 : ℚ) : ℝ) = _
        congr 2; norm_num [OfScientific.ofScientific]
      rw [heq_up]
      cases hc : (1 + FloatExpr.lit (1 / (10 : ℝ) ^ (12 : ℕ))).eval M L with
      | finite v hv =>
        have hv_eq : v = 1 + 9008 * u := by
          have := h12'.2; rw [FloatExpr.num, hc] at this; exact this
        subst hv_eq; rfl
      | posInf => have := h12'.1; rw [hc] at this; cases this
      | negInf => have := h12'.1; rw [hc] at this; cases this
      | nan => have := h12'.1; rw [hc] at this; cases this
    have hdist : |(1 / (1 + 9008 * u)) - (1 - (9008 : ℤ) * u)| < u / 2 := by
      rw [Rnd201Main.u_eq_zpow]; norm_num
    have hpin := Rnd201Main.rn_pin_one_sub_mul_u (M := M) (i := 9008) (by norm_num) (by norm_num) hdist
    have hresF : IsFloat64 (1 - 9008 * u) := by
      simpa using Rnd201Main.isFloat64_one_sub_mul_u (i := 9008) (by norm_num) (by norm_num)
    have heval : Rnd3a.DOWN.eval M L = .finite (1 - 9008 * u) hresF := by
      rw [Rnd3a.DOWN]
      change M.div_rn (roundRNVal M.rn M.rn_mem ((1 : ℕ) : ℝ)) (Rnd3a.UP.eval M L) = _
      rw [Nat.cast_one, hround1, hup_eq, M.div_rn_fin _ _ _ _ (by rw [Rnd201Main.u_eq_zpow]; norm_num)]
      change roundRNVal M.rn M.rn_mem (1 / (1 + 9008 * u)) = _
      unfold roundRNVal
      have hle : |M.rn (1 / (1 + 9008 * u))| ≤ omegaMax := by
        rw [hpin]; exact_mod_cast hresF.2
      rw [dif_pos hle]; congr 1
    exact ⟨by rw [heval]; trivial, by rw [FloatExpr.num, heval]; rfl⟩

  have hp51 : ((1 + FloatExpr.lit ((2 : ℝ) ^ (-51 : ℤ))).eval M L).IsFin ∧
      (1 + FloatExpr.lit ((2 : ℝ) ^ (-51 : ℤ))).num M L = 1 + 4 * u := by
    have hF := Rnd201Main.isFloat64_zpow_small (-51) (by norm_num) (by norm_num)
    have hresF : IsFloat64 (1 + 4 * u) := by
      rw [show 1 + 4 * u = 1 + (2 * ((2 : ℤ) : ℝ)) * u by norm_num]
      exact Rnd201Main.isFloat64_one_add_two_mul_u (i := 2) (by norm_num) (by norm_num)
    have heq4 : (2 : ℝ) ^ (-51 : ℤ) = 4 * u := by rw [Rnd201Main.u_eq_zpow]; norm_num
    have heval : (1 + FloatExpr.lit ((2 : ℝ) ^ (-51 : ℤ))).eval M L =
        .finite (1 + 4 * u) hresF := by
      simp only [FloatExpr.eval, toFloat]
      have hround : roundRNVal M.rn M.rn_mem ((2 : ℝ) ^ (-51 : ℤ)) =
          .finite ((2 : ℝ) ^ (-51 : ℤ)) hF := by
        unfold roundRNVal
        have hr := Rnd201Main.rn_eq_self_of_isFloat64Unbounded (M := M) hF.1
        rw [dif_pos (by rw [hr]; exact hF.2)]; congr 1
      rw [Nat.cast_one, hround1, hround, M.add_rn_eq]
      change roundRNVal M.rn M.rn_mem (1 + (2 : ℝ) ^ (-51 : ℤ)) = _
      unfold roundRNVal
      rw [heq4]
      have hr := Rnd201Main.rn_eq_self_of_isFloat64Unbounded (M := M) hresF.1
      rw [dif_pos (by rw [hr]; exact hresF.2)]; congr 1
    exact ⟨by rw [heval]; trivial, by rw [FloatExpr.num, heval]; rfl⟩
  have hp50 : ((FloatExpr.lit ((2 : ℝ) ^ (-50 : ℤ))).eval M L).IsFin ∧
      (FloatExpr.lit ((2 : ℝ) ^ (-50 : ℤ))).num M L = 8 * u := by
    have hF := Rnd201Main.isFloat64_zpow_small (-50) (by norm_num) (by norm_num)
    have heval : (FloatExpr.lit ((2 : ℝ) ^ (-50 : ℤ))).eval M L =
        .finite ((2 : ℝ) ^ (-50 : ℤ)) hF := by
      simp only [FloatExpr.eval, toFloat]
      unfold roundRNVal
      have hr := Rnd201Main.rn_eq_self_of_isFloat64Unbounded (M := M) hF.1
      rw [dif_pos (by rw [hr]; exact hF.2)]; congr 1
    exact ⟨by rw [heval]; trivial, by rw [FloatExpr.num, heval]; simp only [Float64Val.val, Rnd201Main.u_eq_zpow]; norm_num⟩
  have hp40 : ((FloatExpr.lit ((2 : ℝ) ^ (-40 : ℤ))).eval M L).IsFin ∧
      (FloatExpr.lit ((2 : ℝ) ^ (-40 : ℤ))).num M L = 8192 * u := by
    have hF := Rnd201Main.isFloat64_zpow_small (-40) (by norm_num) (by norm_num)
    have heval : (FloatExpr.lit ((2 : ℝ) ^ (-40 : ℤ))).eval M L =
        .finite ((2 : ℝ) ^ (-40 : ℤ)) hF := by
      simp only [FloatExpr.eval, toFloat]
      unfold roundRNVal
      have hr := Rnd201Main.rn_eq_self_of_isFloat64Unbounded (M := M) hF.1
      rw [dif_pos (by rw [hr]; exact hF.2)]; congr 1
    exact ⟨by rw [heval]; trivial, by rw [FloatExpr.num, heval]; simp only [Float64Val.val, Rnd201Main.u_eq_zpow]; norm_num⟩
  have hp30 : ((FloatExpr.lit ((2 : ℝ) ^ (-30 : ℤ))).eval M L).IsFin ∧
      (FloatExpr.lit ((2 : ℝ) ^ (-30 : ℤ))).num M L = (2 : ℝ) ^ (23 : ℕ) * u := by
    have hF := Rnd201Main.isFloat64_zpow_small (-30) (by norm_num) (by norm_num)
    have heval : (FloatExpr.lit ((2 : ℝ) ^ (-30 : ℤ))).eval M L =
        .finite ((2 : ℝ) ^ (-30 : ℤ)) hF := by
      simp only [FloatExpr.eval, toFloat]
      unfold roundRNVal
      have hr := Rnd201Main.rn_eq_self_of_isFloat64Unbounded (M := M) hF.1
      rw [dif_pos (by rw [hr]; exact hF.2)]; congr 1
    exact ⟨by rw [heval]; trivial, by rw [FloatExpr.num, heval]; simp only [Float64Val.val, Rnd201Main.u_eq_zpow]; norm_num⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, hdown, ?_, ?_, ?_, hp51, hp50, hp40, hp30, ?_⟩
  · have he : (1 : FloatExpr) + 1e-15 = 1 + FloatExpr.lit (1 / (10 : ℝ) ^ (15 : ℕ)) := by
      change (1 : FloatExpr) + FloatExpr.lit ((OfScientific.ofScientific 1 true 15 : ℚ) : ℝ) = _
      congr 2; norm_num [OfScientific.ofScientific]
    rw [he]; exact ⟨h15.1, by rw [h15.2]; norm_num⟩
  · have he : (1 : FloatExpr) + 1e-14 = 1 + FloatExpr.lit (1 / (10 : ℝ) ^ (14 : ℕ)) := by
      change (1 : FloatExpr) + FloatExpr.lit ((OfScientific.ofScientific 1 true 14 : ℚ) : ℝ) = _
      congr 2; norm_num [OfScientific.ofScientific]
    rw [he]; exact ⟨h14.1, by rw [h14.2]; norm_num⟩
  · have he : (1 : FloatExpr) + 1e-13 = 1 + FloatExpr.lit (1 / (10 : ℝ) ^ (13 : ℕ)) := by
      change (1 : FloatExpr) + FloatExpr.lit ((OfScientific.ofScientific 1 true 13 : ℚ) : ℝ) = _
      congr 2; norm_num [OfScientific.ofScientific]
    rw [he]; exact ⟨h13.1, by rw [h13.2]; norm_num⟩
  · have he : (1 : FloatExpr) - 1e-13 = 1 - FloatExpr.lit (1 / (10 : ℝ) ^ (13 : ℕ)) := by
      change (1 : FloatExpr) - FloatExpr.lit ((OfScientific.ofScientific 1 true 13 : ℚ) : ℝ) = _
      congr 2; norm_num [OfScientific.ofScientific]
    rw [he]; exact h13m
  · have he : Rnd3a.UP = 1 + FloatExpr.lit (1 / (10 : ℝ) ^ (12 : ℕ)) := by
      change (1 : FloatExpr) + FloatExpr.lit ((OfScientific.ofScientific 1 true 12 : ℚ) : ℝ) = _
      congr 2; norm_num [OfScientific.ofScientific]
    rw [he]; exact ⟨h12.1, by rw [h12.2]; norm_num⟩
  · have he : (1 : FloatExpr) + 1e-11 = 1 + FloatExpr.lit (1 / (10 : ℝ) ^ (11 : ℕ)) := by
      change (1 : FloatExpr) + FloatExpr.lit ((OfScientific.ofScientific 1 true 11 : ℚ) : ℝ) = _
      congr 2; norm_num [OfScientific.ofScientific]
    rw [he]; exact ⟨h11.1, by rw [h11.2]; norm_num⟩
  · have he : (1 : FloatExpr) + 1e-10 = 1 + FloatExpr.lit (1 / (10 : ℝ) ^ (10 : ℕ)) := by
      change (1 : FloatExpr) + FloatExpr.lit ((OfScientific.ofScientific 1 true 10 : ℚ) : ℝ) = _
      congr 2; norm_num [OfScientific.ofScientific]
    rw [he]; exact ⟨h10.1, by rw [h10.2]; norm_num⟩
  · have he : (1 : FloatExpr) + 1e-9 = 1 + FloatExpr.lit (1 / (10 : ℝ) ^ (9 : ℕ)) := by
      change (1 : FloatExpr) + FloatExpr.lit ((OfScientific.ofScientific 1 true 9 : ℚ) : ℝ) = _
      congr 2; norm_num [OfScientific.ofScientific]
    rw [he]; exact ⟨h9.1, by rw [h9.2]; norm_num⟩
  · intro k hk
    refine ⟨Rnd201Main.rn_dec_rel_err M k hk, ?_⟩
    rw [Rnd201Main.u_eq_zpow]
    have h253 : (2 : ℝ) ^ (53 : ℕ) * (2 : ℝ) ^ (-53 : ℤ) = 1 := by
      rw [← zpow_natCast (2 : ℝ) 53, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    rw [div_mul_eq_mul_div, h253]

end NSOrbit
