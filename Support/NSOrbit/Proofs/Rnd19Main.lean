import NSOrbit.Statements.RoundingBalls
import NSOrbit.Proofs.Rnd01Main

open scoped Classical

namespace NSOrbit

namespace Rnd19Main

private lemma omegaMax_eq_mul : omegaMax = (((2 : ℤ) ^ 53 - 1 : ℤ) : ℝ) * (2 : ℝ) ^ (971 : ℤ) := by
  unfold omegaMax
  have hpow : (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ (971 : ℤ) = (2 : ℝ) ^ (1024 : ℤ) := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  rw [show (((2 : ℤ) ^ 53 - 1 : ℤ) : ℝ) = (2 : ℝ) ^ (53 : ℤ) - 1 by norm_num]
  rw [sub_mul, one_mul, hpow]

private lemma omegaMax_pos : 0 < omegaMax := by
  unfold omegaMax
  exact sub_pos.mpr
    (zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by norm_num : (971 : ℤ) < 1024))

private lemma omegaMax_lt_pow1024 : omegaMax < (2 : ℝ) ^ (1024 : ℤ) := by
  unfold omegaMax
  exact sub_lt_self _ (zpow_pos (by norm_num : (0 : ℝ) < 2) _)

private lemma isFloat64_omegaMax : IsFloat64 omegaMax :=
  ⟨⟨(2 : ℤ) ^ 53 - 1, 971, by norm_num, by norm_num, omegaMax_eq_mul⟩,
   by rw [abs_of_nonneg omegaMax_pos.le]⟩

private lemma pow_le_omegaMax (e : ℤ) (he : e ≤ 1023) : (2 : ℝ) ^ e ≤ omegaMax := by
  unfold omegaMax
  have h1 : (2 : ℝ) ^ e ≤ (2 : ℝ) ^ (1023 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he
  have h2 : (2 : ℝ) ^ (971 : ℤ) ≤ (2 : ℝ) ^ (1023 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (971 : ℤ) ≤ 1023)
  have h3 : (2 : ℝ) ^ (1023 : ℤ) + (2 : ℝ) ^ (1023 : ℤ) = (2 : ℝ) ^ (1024 : ℤ) := by
    calc (2 : ℝ) ^ (1023 : ℤ) + (2 : ℝ) ^ (1023 : ℤ)
        = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (1023 : ℤ) := by rw [zpow_one]; ring
      _ = (2 : ℝ) ^ (1024 : ℤ) := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  exact le_sub_iff_add_le.mpr (by rw [← h3]; exact add_le_add h1 h2)

private lemma pow_lt_omegaMax (e : ℤ) (he : e ≤ 1023) : (2 : ℝ) ^ e < omegaMax := by
  have h1 : (2 : ℝ) ^ e ≤ (2 : ℝ) ^ (1023 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he
  have h2 : (2 : ℝ) ^ (1023 : ℤ) < omegaMax := by
    unfold omegaMax
    have hlt : (2 : ℝ) ^ (971 : ℤ) < (2 : ℝ) ^ (1023 : ℤ) :=
      zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by norm_num : (971 : ℤ) < 1023)
    have h3 : (2 : ℝ) ^ (1023 : ℤ) + (2 : ℝ) ^ (1023 : ℤ) = (2 : ℝ) ^ (1024 : ℤ) := by
      calc (2 : ℝ) ^ (1023 : ℤ) + (2 : ℝ) ^ (1023 : ℤ)
          = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (1023 : ℤ) := by rw [zpow_one]; ring
        _ = (2 : ℝ) ^ (1024 : ℤ) := by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    exact lt_sub_iff_add_lt.mpr (by rw [← h3]; exact add_lt_add_of_le_of_lt le_rfl hlt)
  linarith

private lemma isFloat64Unbounded_zero : IsFloat64Unbounded 0 :=
  ⟨0, -1074, by norm_num, le_rfl, by norm_num⟩

private lemma isFloat64Unbounded_neg {x : ℝ} (hx : IsFloat64Unbounded x) :
    IsFloat64Unbounded (-x) := by
  rcases hx with ⟨M, e, hM, he, rfl⟩
  exact ⟨-M, e, by simpa [abs_neg] using hM, he, by push_cast; ring⟩

private lemma isFloat64Unbounded_zpow (e : ℤ) (hlo : (-1074 : ℤ) ≤ e) :
    IsFloat64Unbounded ((2 : ℝ) ^ e) :=
  ⟨1, e, by norm_num, hlo, by simp⟩

private lemma isFloat64_zpow (e : ℤ) (hlo : (-1074 : ℤ) ≤ e) (hhi : e ≤ 1023) :
    IsFloat64 ((2 : ℝ) ^ e) :=
  ⟨isFloat64Unbounded_zpow e hlo, by
    rw [abs_of_nonneg (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)]
    exact pow_le_omegaMax e hhi⟩

private lemma rn_zero (M : ArithModel) : M.rn 0 = 0 :=
  (rnd_01 M).1.2.2.1 0 isFloat64Unbounded_zero

private lemma rn_abs (M : ArithModel) (x : ℝ) : M.rn |x| = |M.rn x| := by
  have hmono := (rnd_01 M).1.1
  have hodd := (rnd_01 M).1.2.1
  have hz := rn_zero M
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx, abs_of_nonneg (by simpa [hz] using hmono hx)]
  · push Not at hx
    rw [abs_of_neg hx, hodd x, abs_of_nonpos (by simpa [hz] using hmono hx.le)]

private lemma rn_eq_zero_of_abs_le_half_eta (M : ArithModel) {z : ℝ} (hz : |z| ≤ etaMin / 2) :
    M.rn z = 0 := by
  by_contra hne
  rcases M.rn_mem z with ⟨m, e, hm, he, heq⟩
  have hm_ne : m ≠ 0 := by
    intro h0; apply hne; simp [heq, h0]
  have hm_ge : (1 : ℝ) ≤ |(m : ℝ)| := by
    exact_mod_cast Int.one_le_abs hm_ne
  have heta_le : etaMin ≤ |M.rn z| := by
    rw [heq, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) e)]
    unfold etaMin
    calc (2 : ℝ) ^ (-1074 : ℤ)
        = 1 * (2 : ℝ) ^ (-1074 : ℤ) := by ring
      _ ≤ |(m : ℝ)| * (2 : ℝ) ^ e :=
          mul_le_mul hm_ge (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he)
            (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) (by linarith)
  have hnear : |M.rn z - z| ≤ |0 - z| := M.rn_nearest z 0 isFloat64Unbounded_zero
  rw [zero_sub, abs_neg] at hnear
  have htri : |M.rn z| ≤ |M.rn z - z| + |z| := by
    calc |M.rn z| = |(M.rn z - z) + z| := by ring_nf
      _ ≤ |M.rn z - z| + |z| := abs_add_le _ _
  have hrn_eq : |M.rn z| = etaMin := by linarith
  have htie_eq : |0 - z| = |M.rn z - z| := by
    rw [zero_sub, abs_neg]; linarith
  have heven := M.rn_tie_even z 0 isFloat64Unbounded_zero htie_eq (Ne.symm hne)
  rcases heven with h0 | ⟨m', e', hmeven, hm'le, he'ge, hcanon, hmeq⟩
  · exact hne h0
  · have hnorm_eq : |(m' : ℝ)| * (2 : ℝ) ^ e' = etaMin := by
      have := hrn_eq
      rw [hmeq, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) e')] at this
      exact this
    have he'_eq : e' = -1074 := by
      rcases hcanon with hbig | heq1074
      · exfalso
        have hbigR : (2 : ℝ) ^ (52 : ℤ) ≤ |(m' : ℝ)| := by exact_mod_cast hbig
        have hge : (2 : ℝ) ^ (-1022 : ℤ) ≤ |(m' : ℝ)| * (2 : ℝ) ^ e' := by
          calc (2 : ℝ) ^ (-1022 : ℤ)
              = (2 : ℝ) ^ (52 : ℤ) * (2 : ℝ) ^ (-1074 : ℤ) := by
                  rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
            _ ≤ |(m' : ℝ)| * (2 : ℝ) ^ e' :=
                mul_le_mul hbigR (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he'ge)
                  (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) (abs_nonneg _)
        rw [hnorm_eq] at hge
        unfold etaMin at hge
        have hlt : (2 : ℝ) ^ (-1074 : ℤ) < (2 : ℝ) ^ (-1022 : ℤ) :=
          zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by norm_num : (-1074 : ℤ) < -1022)
        linarith
      · exact heq1074
    subst he'_eq
    unfold etaMin at hnorm_eq
    have hpos : 0 < (2 : ℝ) ^ (-1074 : ℤ) := zpow_pos (by norm_num : (0 : ℝ) < 2) _
    have hm'abs : |(m' : ℝ)| = 1 := mul_right_cancel₀ hpos.ne' (by simpa using hnorm_eq)
    have hm'abs_int : |m'| = 1 := by exact_mod_cast hm'abs
    rcases hmeven with ⟨k, hk⟩
    have : (2 : ℤ) ∣ 1 := by
      rw [← hm'abs_int, hk]
      by_cases hk0 : 0 ≤ k
      · rw [abs_of_nonneg (by omega)]; exact ⟨k, by ring⟩
      · rw [abs_of_neg (by omega)]; exact ⟨-k, by ring⟩
    omega

private lemma exists_pow2_sandwich {x : ℝ} (hx : 0 < x) :
    ∃ e : ℤ, (2 : ℝ) ^ e ≤ x ∧ x < (2 : ℝ) ^ (e + 1) := by
  let e : ℤ := ⌊Real.logb 2 x⌋
  refine ⟨e, ?_, ?_⟩
  · have hle : (e : ℝ) ≤ Real.logb 2 x := Int.floor_le _
    calc (2 : ℝ) ^ e = (2 : ℝ) ^ (e : ℝ) := (Real.rpow_intCast 2 e).symm
      _ ≤ (2 : ℝ) ^ (Real.logb 2 x) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hle
      _ = x := Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hx
  · have hlt : Real.logb 2 x < (e : ℝ) + 1 := Int.lt_floor_add_one _
    calc x = (2 : ℝ) ^ (Real.logb 2 x) :=
          (Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hx).symm
      _ < (2 : ℝ) ^ ((e : ℝ) + 1) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hlt
      _ = (2 : ℝ) ^ (e + 1) := by
          rw [← Real.rpow_intCast 2 (e + 1)]; push_cast; rfl

private lemma multiple_of_step_of_float {y : ℝ} (hy : IsFloat64Unbounded y) {e : ℤ}
    (hlb : (2 : ℝ) ^ (e + 52) ≤ |y|) :
    ∃ m : ℤ, y = (m : ℝ) * (2 : ℝ) ^ e := by
  rcases hy with ⟨M, k, hM, _hk, rfl⟩
  by_cases hke : e ≤ k
  · let d : ℕ := (k - e).toNat
    have hd : (d : ℤ) = k - e := Int.toNat_of_nonneg (sub_nonneg.mpr hke)
    refine ⟨M * (2 : ℤ) ^ d, ?_⟩
    push_cast
    rw [mul_assoc]
    congr 1
    rw [← zpow_natCast (2 : ℝ) d, hd, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1; omega
  · exfalso
    push Not at hke
    have hM_lt : |(M : ℝ)| < (2 : ℝ) ^ (53 : ℤ) := by
      have hM_lt_int : |M| < (2 : ℤ) ^ 53 := by omega
      exact_mod_cast hM_lt_int
    have hlt : |(M : ℝ) * (2 : ℝ) ^ k| < (2 : ℝ) ^ (e + 52) := by
      rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) k)]
      calc |(M : ℝ)| * (2 : ℝ) ^ k
          < (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ k :=
              mul_lt_mul_of_pos_right hM_lt (zpow_pos (by norm_num : (0 : ℝ) < 2) k)
        _ = (2 : ℝ) ^ (53 + k) := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        _ ≤ (2 : ℝ) ^ (e + 52) :=
            zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    linarith

private lemma multiple_of_eta_of_float {y : ℝ} (hy : IsFloat64Unbounded y) :
    ∃ m : ℤ, y = (m : ℝ) * etaMin := by
  rcases hy with ⟨M, k, _hM, hk, rfl⟩
  let d : ℕ := (k - (-1074)).toNat
  have hd : (d : ℤ) = k + 1074 := by
    have := Int.toNat_of_nonneg (show 0 ≤ k - (-1074) by omega)
    omega
  refine ⟨M * (2 : ℤ) ^ d, ?_⟩
  unfold etaMin
  push_cast
  rw [mul_assoc]
  congr 1
  rw [← zpow_natCast (2 : ℝ) d, hd, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 1; omega

private lemma exists_nextAfterUp_nonneg {xv : ℝ} (hxv : IsFloat64 xv) (h0 : 0 ≤ xv)
    (hlt : xv < omegaMax) :
    ∃ (nv : ℝ) (hnv : IsFloat64 nv),
      xv < nv ∧ IsNextAfterUp (.finite xv hxv) (.finite nv hnv) := by
  by_cases hsub : xv < (2 : ℝ) ^ (-1022 : ℤ)
  · rcases multiple_of_eta_of_float hxv.1 with ⟨m, hm_eq⟩
    have hpos_eta : 0 < etaMin := zpow_pos (by norm_num : (0 : ℝ) < 2) _
    have hm_nn : 0 ≤ m := by
      have : (0 : ℝ) ≤ (m : ℝ) * etaMin := by linarith
      have : (0 : ℝ) ≤ (m : ℝ) := nonneg_of_mul_nonneg_left this hpos_eta
      exact_mod_cast this
    have hm_lt : m < (2 : ℤ) ^ 52 := by
      have h1 : (m : ℝ) * (2 : ℝ) ^ (-1074 : ℤ) < (2 : ℝ) ^ (52 : ℤ) * (2 : ℝ) ^ (-1074 : ℤ) := by
        calc (m : ℝ) * (2 : ℝ) ^ (-1074 : ℤ)
            = xv := hm_eq.symm
          _ < (2 : ℝ) ^ (-1022 : ℤ) := hsub
          _ = (2 : ℝ) ^ (52 : ℤ) * (2 : ℝ) ^ (-1074 : ℤ) := by
              rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
      have h2 : (m : ℝ) < (2 : ℝ) ^ (52 : ℤ) := lt_of_mul_lt_mul_right h1 hpos_eta.le
      exact_mod_cast h2
    let nv : ℝ := ((m + 1 : ℤ) : ℝ) * etaMin
    have hnv_unb : IsFloat64Unbounded nv :=
      ⟨m + 1, -1074, by rw [abs_of_nonneg (by omega)]; omega, le_rfl, rfl⟩
    have hnv_le : nv ≤ (2 : ℝ) ^ (-1022 : ℤ) := by
      have hm1 : ((m + 1 : ℤ) : ℝ) ≤ (2 : ℝ) ^ (52 : ℤ) := by
        exact_mod_cast (show m + 1 ≤ (2 : ℤ) ^ 52 by omega)
      calc nv = ((m + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-1074 : ℤ) := rfl
        _ ≤ (2 : ℝ) ^ (52 : ℤ) * (2 : ℝ) ^ (-1074 : ℤ) :=
            mul_le_mul_of_nonneg_right hm1 hpos_eta.le
        _ = (2 : ℝ) ^ (-1022 : ℤ) := by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    have hnv_nn : 0 ≤ nv :=
      mul_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ m + 1 by omega)) hpos_eta.le
    have hnv_fin : IsFloat64 nv :=
      ⟨hnv_unb, by
        rw [abs_of_nonneg hnv_nn]
        exact le_trans hnv_le (pow_le_omegaMax (-1022) (by norm_num))⟩
    have hxv_lt_nv : xv < nv := by
      rw [hm_eq]; dsimp [nv]; push_cast; linarith
    refine ⟨nv, hnv_fin, hxv_lt_nv, ?_, ?_⟩
    · intro y hy hxy
      rcases multiple_of_eta_of_float hy.1 with ⟨m', hm'_eq⟩
      have hm_lt_m' : (m : ℝ) < (m' : ℝ) := by
        have : (m : ℝ) * etaMin < (m' : ℝ) * etaMin := by linarith
        exact lt_of_mul_lt_mul_right this hpos_eta.le
      have hm_lt_m'_int : m < m' := by exact_mod_cast hm_lt_m'
      refine ⟨hxv_lt_nv, ?_⟩
      rw [hm'_eq]; dsimp [nv]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show m + 1 ≤ m' by omega)) hpos_eta.le
    · intro hall
      have hcontra := hall omegaMax isFloat64_omegaMax
      linarith
  · push Not at hsub
    have hpos_xv : 0 < xv := lt_of_lt_of_le (zpow_pos (by norm_num : (0 : ℝ) < 2) _) hsub
    rcases exists_pow2_sandwich hpos_xv with ⟨e, hle_e, hlt_e1⟩
    have he_lo : (-1022 : ℤ) ≤ e := by
      by_contra h; push Not at h
      have : (2 : ℝ) ^ (e + 1) ≤ (2 : ℝ) ^ (-1022 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      linarith
    have he_hi : e ≤ 1023 := by
      by_contra h; push Not at h
      have : (2 : ℝ) ^ (1024 : ℤ) ≤ (2 : ℝ) ^ e :=
        zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      linarith [omegaMax_lt_pow1024]
    have hstep_lo : (-1074 : ℤ) ≤ e - 52 := by omega
    have hpos_step : 0 < (2 : ℝ) ^ (e - 52) := zpow_pos (by norm_num : (0 : ℝ) < 2) _
    have hlb_xv : (2 : ℝ) ^ ((e - 52) + 52) ≤ |xv| := by
      rw [abs_of_nonneg h0, show (e - 52) + 52 = e by omega]
      exact hle_e
    rcases multiple_of_step_of_float hxv.1 hlb_xv with ⟨m, hm_eq⟩
    have hm_nn : 0 ≤ m := by
      have : (0 : ℝ) ≤ (m : ℝ) * (2 : ℝ) ^ (e - 52) := by linarith
      have : (0 : ℝ) ≤ (m : ℝ) := nonneg_of_mul_nonneg_left this hpos_step
      exact_mod_cast this
    have hm_lt : m < (2 : ℤ) ^ 53 := by
      have h1 : (m : ℝ) * (2 : ℝ) ^ (e - 52) < (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ (e - 52) := by
        calc (m : ℝ) * (2 : ℝ) ^ (e - 52)
            = xv := hm_eq.symm
          _ < (2 : ℝ) ^ (e + 1) := hlt_e1
          _ = (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ (e - 52) := by
              rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega
      have h2 : (m : ℝ) < (2 : ℝ) ^ (53 : ℤ) := lt_of_mul_lt_mul_right h1 hpos_step.le
      exact_mod_cast h2
    let nv : ℝ := ((m + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (e - 52)
    have hnv_nn : 0 ≤ nv :=
      mul_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ m + 1 by omega)) hpos_step.le
    have hnv_fin : IsFloat64 nv := by
      by_cases htop : m + 1 = (2 : ℤ) ^ 53
      · have he_lt_1023 : e < 1023 := by
          by_contra h
          have he_eq : e = 1023 := by omega
          have hxv_eq : xv = omegaMax := by
            rw [hm_eq, he_eq, show m = (2 : ℤ) ^ 53 - 1 by omega, omegaMax_eq_mul]
            norm_num
          linarith
        have hnv_eq : nv = (2 : ℝ) ^ (e + 1) := by
          dsimp [nv]
          rw [htop]
          have : (((2 : ℤ) ^ 53 : ℤ) : ℝ) = (2 : ℝ) ^ (53 : ℤ) := by norm_num
          rw [this, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 1; omega
        rw [hnv_eq]
        exact isFloat64_zpow (e + 1) (by omega) (by omega)
      · have hm1_le : m + 1 ≤ (2 : ℤ) ^ 53 - 1 := by omega
        have hnv_unb : IsFloat64Unbounded nv :=
          ⟨m + 1, e - 52, by rw [abs_of_nonneg (by omega)]; omega, hstep_lo, rfl⟩
        have hnv_le : nv ≤ omegaMax := by
          have h1 : ((m + 1 : ℤ) : ℝ) ≤ (((2 : ℤ) ^ 53 - 1 : ℤ) : ℝ) := by exact_mod_cast hm1_le
          have h2 : (2 : ℝ) ^ (e - 52) ≤ (2 : ℝ) ^ (971 : ℤ) :=
            zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
          rw [omegaMax_eq_mul]
          exact mul_le_mul h1 h2 hpos_step.le (by norm_num)
        exact ⟨hnv_unb, by rwa [abs_of_nonneg hnv_nn]⟩
    have hxv_lt_nv : xv < nv := by
      rw [hm_eq]; dsimp [nv]; push_cast; linarith
    refine ⟨nv, hnv_fin, hxv_lt_nv, ?_, ?_⟩
    · intro y hy hxy
      have hlb_y : (2 : ℝ) ^ ((e - 52) + 52) ≤ |y| := by
        have hy_nn : 0 ≤ y := le_trans h0 hxy.le
        rw [abs_of_nonneg hy_nn, show (e - 52) + 52 = e by omega]
        exact le_trans hle_e hxy.le
      rcases multiple_of_step_of_float hy.1 hlb_y with ⟨m', hm'_eq⟩
      have hm_lt_m' : (m : ℝ) < (m' : ℝ) := by
        have : (m : ℝ) * (2 : ℝ) ^ (e - 52) < (m' : ℝ) * (2 : ℝ) ^ (e - 52) := by linarith
        exact lt_of_mul_lt_mul_right this hpos_step.le
      have hm_lt_m'_int : m < m' := by exact_mod_cast hm_lt_m'
      refine ⟨hxv_lt_nv, ?_⟩
      rw [hm'_eq]; dsimp [nv]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show m + 1 ≤ m' by omega)) hpos_step.le
    · intro hall
      have hcontra := hall omegaMax isFloat64_omegaMax
      linarith

private lemma lo_bound (M : ArithModel) {xv hi : ℝ} (h_rn : M.rn xv = hi) :
    |M.rn (xv - hi)| ≤ u * |hi| ∧ |xv - hi| ≤ max (u * |hi|) (etaMin / 2) := by
  have h1 := rnd_01 M
  by_cases hsmall : |xv| ≤ (2 : ℝ) ^ (-1021 : ℤ)
  · have hdiff : |xv - hi| ≤ etaMin / 2 := by
      have hd := h1.2.2.1 (-1022) xv (by norm_num) (by simpa using hsmall)
      rw [h_rn, abs_sub_comm] at hd
      calc |xv - hi| ≤ u * (2 : ℝ) ^ (-1022 : ℤ) := hd
        _ = etaMin / 2 := by
            unfold u etaMin
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
            rw [div_eq_mul_inv, show (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-1 : ℤ) by norm_num,
                ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
            norm_num
    have hlo0 : M.rn (xv - hi) = 0 := rn_eq_zero_of_abs_le_half_eta M hdiff
    refine ⟨by simp [hlo0]; exact mul_nonneg (zpow_nonneg (by norm_num) _) (abs_nonneg _),
            le_trans hdiff (le_max_right _ _)⟩
  · push Not at hsmall
    have hpos : 0 < |xv| := lt_trans (zpow_pos (by norm_num : (0 : ℝ) < 2) _) hsmall
    rcases exists_pow2_sandwich hpos with ⟨j, hj_le, hj_lt⟩
    have hj_lo : (-1021 : ℤ) ≤ j := by
      by_contra h; push Not at h
      have : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ (-1021 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      linarith
    have hdiff : |xv - hi| ≤ u * (2 : ℝ) ^ j := by
      have hd := h1.2.2.1 j xv (by omega) hj_lt.le
      rwa [h_rn, abs_sub_comm] at hd
    have hu_pow_unb : IsFloat64Unbounded (u * (2 : ℝ) ^ j) := by
      unfold u
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      exact isFloat64Unbounded_zpow (-53 + j) (by omega)
    have hlo_le : |M.rn (xv - hi)| ≤ u * (2 : ℝ) ^ j := by
      rw [← rn_abs M (xv - hi)]
      calc M.rn |xv - hi| ≤ M.rn (u * (2 : ℝ) ^ j) := h1.1.1 hdiff
        _ = u * (2 : ℝ) ^ j := h1.1.2.2.1 _ hu_pow_unb
    have hpow_le_hi : (2 : ℝ) ^ j ≤ |hi| := by
      have hpow_unb : IsFloat64Unbounded ((2 : ℝ) ^ j) :=
        isFloat64Unbounded_zpow j (by omega)
      rw [← h_rn, ← rn_abs M xv]
      calc (2 : ℝ) ^ j = M.rn ((2 : ℝ) ^ j) := (h1.1.2.2.1 _ hpow_unb).symm
        _ ≤ M.rn |xv| := h1.1.1 hj_le
    have hu_nn : 0 ≤ u := zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _
    refine ⟨le_trans hlo_le (mul_le_mul_of_nonneg_left hpow_le_hi hu_nn),
            le_trans (le_trans hdiff (mul_le_mul_of_nonneg_left hpow_le_hi hu_nn))
              (le_max_left _ _)⟩

private lemma err_le_pow971 (M : ArithModel) {xv hi : ℝ} (hhi : IsFloat64 hi)
    (h_rn : M.rn xv = hi) :
    |xv - hi - M.rn (xv - hi)| ≤ (2 : ℝ) ^ (971 : ℤ) := by
  have hnear : |M.rn (xv - hi) - (xv - hi)| ≤ |0 - (xv - hi)| :=
    M.rn_nearest (xv - hi) 0 isFloat64Unbounded_zero
  rw [abs_sub_comm, zero_sub, abs_neg] at hnear
  have hdiff := (lo_bound M h_rn).2
  have hmax : max (u * |hi|) (etaMin / 2) ≤ (2 : ℝ) ^ (971 : ℤ) := by
    apply max_le
    · have h1 : u * |hi| ≤ u * omegaMax :=
        mul_le_mul_of_nonneg_left hhi.2 (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
      have h2 : u * omegaMax ≤ (2 : ℝ) ^ (971 : ℤ) := by
        unfold u
        calc (2 : ℝ) ^ (-53 : ℤ) * omegaMax
            ≤ (2 : ℝ) ^ (-53 : ℤ) * (2 : ℝ) ^ (1024 : ℤ) :=
                mul_le_mul_of_nonneg_left omegaMax_lt_pow1024.le
                  (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
          _ = (2 : ℝ) ^ (971 : ℤ) := by
              rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
      linarith
    · unfold etaMin
      have h1 : (2 : ℝ) ^ (-1074 : ℤ) ≤ (2 : ℝ) ^ (971 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-1074 : ℤ) ≤ 971)
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (-1074 : ℤ) := zpow_pos (by norm_num : (0 : ℝ) < 2) _
      exact le_trans (half_le_self hpos.le) h1
  exact le_trans hnear (le_trans hdiff hmax)

private lemma rad_bounds_of_spec (M : ArithModel) {xv hi lo rad : ℝ} (hhi : IsFloat64 hi)
    (hrad : IsFloat64 rad) (h_rn_x : M.rn xv = hi) (h_rn_lo : M.rn (xv - hi) = lo)
    (hspec : let err : ℝ := |xv - hi - lo|
             let rad0 := roundRNVal M.rn M.rn_mem err
             ∃ v h, rad0 = .finite v h ∧
               ((v < err ∧ IsNextAfterUp rad0 (.finite rad hrad)) ∨
                (err ≤ v ∧ rad = v))) :
    0 ≤ rad ∧ |xv - hi - lo| ≤ rad ∧ rad ≤ (2 : ℝ) ^ (971 : ℤ) := by
  have h1 := rnd_01 M
  set err : ℝ := |xv - hi - lo|
  have herr_nn : 0 ≤ err := abs_nonneg _
  have herr_le : err ≤ (2 : ℝ) ^ (971 : ℤ) := by
    simpa [err, h_rn_lo] using err_le_pow971 M hhi h_rn_x
  rcases hspec with ⟨v, hv, hrad0_eq, hcase⟩
  have hv_eq : v = M.rn err := by
    unfold roundRNVal at hrad0_eq
    split_ifs at hrad0_eq with hle
    · cases hrad0_eq; rfl
  have hv_nn : 0 ≤ v := by
    rw [hv_eq]; simpa [rn_zero M] using h1.1.1 herr_nn
  have hv_le : v ≤ (2 : ℝ) ^ (971 : ℤ) := by
    rw [hv_eq]
    calc M.rn err ≤ M.rn ((2 : ℝ) ^ (971 : ℤ)) := h1.1.1 herr_le
      _ = (2 : ℝ) ^ (971 : ℤ) := h1.1.2.2.1 _ (isFloat64Unbounded_zpow 971 (by norm_num))
  rcases hcase with ⟨hv_lt_err, hnext⟩ | ⟨herr_le_v, hrad_eq⟩
  · rw [hrad0_eq] at hnext
    have hpow_fin : IsFloat64 ((2 : ℝ) ^ (971 : ℤ)) :=
      isFloat64_zpow 971 (by norm_num) (by norm_num)
    have hstep := hnext.1 ((2 : ℝ) ^ (971 : ℤ)) hpow_fin (lt_of_lt_of_le hv_lt_err herr_le)
    have hv_lt_rad : v < rad := hstep.1
    have hrad_le : rad ≤ (2 : ℝ) ^ (971 : ℤ) := hstep.2
    have herr_le_rad : err ≤ rad := by
      by_contra hlt; push Not at hlt
      have hnear := M.rn_nearest err rad hrad.1
      rw [← hv_eq] at hnear
      rw [abs_of_neg (sub_neg.mpr hlt), abs_of_neg (sub_neg.mpr hv_lt_err)] at hnear
      linarith
    exact ⟨le_trans hv_nn hv_lt_rad.le, herr_le_rad, hrad_le⟩
  · rw [hrad_eq]
    exact ⟨hv_nn, herr_le_v, hv_le⟩

private lemma rn_add_eq_zero_imp_zero_of_nonneg (M : ArithModel) {a b : ℝ}
    (ha : IsFloat64Unbounded a) (hb : IsFloat64Unbounded b)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (h0 : M.rn (a + b) = 0) : a + b = 0 := by
  have h1 := rnd_01 M
  have hz : 0 ≤ a + b := add_nonneg ha0 hb0
  have hle : |a + b| ≤ (2 : ℝ) ^ (-1021 : ℤ) := by
    rw [abs_of_nonneg hz]
    by_contra hgt; push Not at hgt
    have hge : (2 : ℝ) ^ (-1021 : ℤ) ≤ M.rn (a + b) := by
      calc (2 : ℝ) ^ (-1021 : ℤ)
          = M.rn ((2 : ℝ) ^ (-1021 : ℤ)) :=
              (h1.1.2.2.1 _ (isFloat64Unbounded_zpow (-1021) (by norm_num))).symm
        _ ≤ M.rn (a + b) := h1.1.1 hgt.le
    rw [h0] at hge
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-1021 : ℤ) := zpow_pos (by norm_num : (0 : ℝ) < 2) _
    linarith
  have hd := (h1.2.2.2.2 a b ha hb).2.2.2.2 hle
  simpa [h0] using hd

end Rnd19Main

theorem rnd_19 : RND_19 := by
  intro M
  constructor
  · intro x hi hhi h_rn_x
    set lo : ℝ := M.rn ((x : ℝ) - hi)
    have hlo_bound := Rnd19Main.lo_bound M h_rn_x
    have hlo_abs_le : |lo| ≤ u * |hi| := hlo_bound.1
    have hu_le_one : u ≤ 1 := by
      unfold u
      exact zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-53 : ℤ) ≤ 0)
    have hlo_fin : IsFloat64 lo :=
      ⟨M.rn_mem _, le_trans hlo_abs_le (le_trans (mul_le_mul_of_nonneg_right hu_le_one (abs_nonneg hi))
        (by simpa using hhi.2))⟩
    set err : ℝ := |(x : ℝ) - hi - lo|
    have herr_nn : 0 ≤ err := abs_nonneg _
    have herr_le : err ≤ (2 : ℝ) ^ (971 : ℤ) :=
      Rnd19Main.err_le_pow971 M hhi h_rn_x
    set rad0v : ℝ := M.rn err
    have hrad0_nn : 0 ≤ rad0v := by
      simpa [Rnd19Main.rn_zero M] using (rnd_01 M).1.1 herr_nn
    have hrad0_le : rad0v ≤ (2 : ℝ) ^ (971 : ℤ) := by
      calc M.rn err ≤ M.rn ((2 : ℝ) ^ (971 : ℤ)) := (rnd_01 M).1.1 herr_le
        _ = (2 : ℝ) ^ (971 : ℤ) :=
            (rnd_01 M).1.2.2.1 _ (Rnd19Main.isFloat64Unbounded_zpow 971 (by norm_num))
    have hrad0_lt_omega : rad0v < omegaMax :=
      lt_of_le_of_lt hrad0_le (Rnd19Main.pow_lt_omegaMax 971 (by norm_num))
    have hrad0_fin : IsFloat64 rad0v :=
      ⟨M.rn_mem _, by rw [abs_of_nonneg hrad0_nn]; exact hrad0_lt_omega.le⟩
    have hrad0_eq : roundRNVal M.rn M.rn_mem err = .finite rad0v hrad0_fin := by
      unfold roundRNVal
      rw [dif_pos hrad0_fin.2]
    by_cases hlt : rad0v < err
    · rcases Rnd19Main.exists_nextAfterUp_nonneg hrad0_fin hrad0_nn hrad0_lt_omega with
        ⟨rad, hrad, hrad0_lt_rad, hnext⟩
      have hspec : ∃ v h, roundRNVal M.rn M.rn_mem err = .finite v h ∧
          ((v < err ∧ IsNextAfterUp (roundRNVal M.rn M.rn_mem err) (.finite rad hrad)) ∨
           (err ≤ v ∧ rad = v)) :=
        ⟨rad0v, hrad0_fin, hrad0_eq, Or.inl ⟨hlt, by rwa [hrad0_eq]⟩⟩
      have hrb := Rnd19Main.rad_bounds_of_spec M hhi hrad h_rn_x rfl hspec
      refine ⟨lo, hlo_fin, rad, hrad, rfl, hspec, ?_, hlo_abs_le⟩
      refine ⟨hrb.1, ⟨hhi, hlo_fin, hrad, hrb.1, Or.inl hlo_abs_le⟩, ?_⟩
      have : |(x : ℝ) - (hi + lo)| = |(x : ℝ) - hi - lo| := by ring_nf
      rw [this]; exact hrb.2.1
    · push Not at hlt
      have hspec : ∃ v h, roundRNVal M.rn M.rn_mem err = .finite v h ∧
          ((v < err ∧ IsNextAfterUp (roundRNVal M.rn M.rn_mem err) (.finite rad0v hrad0_fin)) ∨
           (err ≤ v ∧ rad0v = v)) :=
        ⟨rad0v, hrad0_fin, hrad0_eq, Or.inr ⟨hlt, rfl⟩⟩
      refine ⟨lo, hlo_fin, rad0v, hrad0_fin, rfl, hspec, ?_, hlo_abs_le⟩
      refine ⟨hrad0_nn, ⟨hhi, hlo_fin, hrad0_fin, hrad0_nn, Or.inl hlo_abs_le⟩, ?_⟩
      have : |(x : ℝ) - (hi + lo)| = |(x : ℝ) - hi - lo| := by ring_nf
      rw [this]; exact hlt
  · intro x₁ x₂ hi₁ hhi₁ lo₁ hlo₁ rad₁ hrad₁ hi₂ hhi₂ lo₂ hlo₂ rad₂ hrad₂
      h_rn_x₁ h_rn_lo₁ hspec₁ h_rn_x₂ h_rn_lo₂ hspec₂
    have hlo₁_le : |lo₁| ≤ u * |hi₁| := by
      simpa [h_rn_lo₁] using (Rnd19Main.lo_bound M h_rn_x₁).1
    have hlo₂_le : |lo₂| ≤ u * |hi₂| := by
      simpa [h_rn_lo₂] using (Rnd19Main.lo_bound M h_rn_x₂).1
    have hrb₁ := Rnd19Main.rad_bounds_of_spec M hhi₁ hrad₁ h_rn_x₁ h_rn_lo₁ hspec₁
    have hrb₂ := Rnd19Main.rad_bounds_of_spec M hhi₂ hrad₂ h_rn_x₂ h_rn_lo₂ hspec₂
    set s : ℝ := M.rn (rad₁ + rad₂)
    have hs_nn : 0 ≤ s := by
      simpa [Rnd19Main.rn_zero M] using (rnd_01 M).1.1 (add_nonneg hrb₁.1 hrb₂.1)
    have hsum_le : rad₁ + rad₂ ≤ (2 : ℝ) ^ (972 : ℤ) := by
      have hsum_eq : (2 : ℝ) ^ (971 : ℤ) + (2 : ℝ) ^ (971 : ℤ) = (2 : ℝ) ^ (972 : ℤ) := by
        calc (2 : ℝ) ^ (971 : ℤ) + (2 : ℝ) ^ (971 : ℤ)
            = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (971 : ℤ) := by rw [zpow_one]; ring
          _ = (2 : ℝ) ^ (972 : ℤ) := by
              rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
      calc rad₁ + rad₂ ≤ (2 : ℝ) ^ (971 : ℤ) + (2 : ℝ) ^ (971 : ℤ) :=
            add_le_add hrb₁.2.2 hrb₂.2.2
        _ = (2 : ℝ) ^ (972 : ℤ) := hsum_eq
    have hs_le : s ≤ (2 : ℝ) ^ (972 : ℤ) := by
      calc M.rn (rad₁ + rad₂) ≤ M.rn ((2 : ℝ) ^ (972 : ℤ)) := (rnd_01 M).1.1 hsum_le
        _ = (2 : ℝ) ^ (972 : ℤ) :=
            (rnd_01 M).1.2.2.1 _ (Rnd19Main.isFloat64Unbounded_zpow 972 (by norm_num))
    have hs_lt_omega : s < omegaMax :=
      lt_of_le_of_lt hs_le (Rnd19Main.pow_lt_omegaMax 972 (by norm_num))
    have hs_fin : IsFloat64 s :=
      ⟨M.rn_mem _, by rw [abs_of_nonneg hs_nn]; exact hs_lt_omega.le⟩
    have hadd_eq : M.add_rn (.finite rad₁ hrad₁) (.finite rad₂ hrad₂) = .finite s hs_fin := by
      rw [M.add_rn_eq]; dsimp [ieeeAdd, roundRNVal]
      rw [dif_pos hs_fin.2]
    rcases Rnd19Main.exists_nextAfterUp_nonneg hs_fin hs_nn hs_lt_omega with
      ⟨R, hR, hs_lt_R, hnextR⟩
    have hsum_le_R : rad₁ + rad₂ ≤ R := by
      by_cases hle : rad₁ + rad₂ ≤ s
      · linarith
      · push Not at hle
        by_contra hlt; push Not at hlt
        have hnear := M.rn_nearest (rad₁ + rad₂) R hR.1
        change |s - (rad₁ + rad₂)| ≤ |R - (rad₁ + rad₂)| at hnear
        rw [abs_of_neg (sub_neg.mpr hle), abs_of_neg (sub_neg.mpr hlt)] at hnear
        linarith
    have hR_nn : 0 ≤ R := le_trans hs_nn hs_lt_R.le
    refine ⟨s, hs_fin, R, hR, hadd_eq, hnextR, ?_, hlo₁_le, hlo₂_le, ?_⟩
    · refine ⟨hR_nn,
        ⟨hhi₁, hlo₁, hR, hR_nn, Or.inl hlo₁_le⟩,
        ⟨hhi₂, hlo₂, hR, hR_nn, Or.inl hlo₂_le⟩, ?_⟩
      dsimp [partErrSq]
      have he1 : ((x₁ : ℝ) - hi₁ - lo₁) ^ 2 ≤ rad₁ ^ 2 := by
        rw [← sq_abs ((x₁ : ℝ) - hi₁ - lo₁)]
        exact pow_le_pow_left₀ (abs_nonneg _) hrb₁.2.1 2
      have he2 : ((x₂ : ℝ) - hi₂ - lo₂) ^ 2 ≤ rad₂ ^ 2 := by
        rw [← sq_abs ((x₂ : ℝ) - hi₂ - lo₂)]
        exact pow_le_pow_left₀ (abs_nonneg _) hrb₂.2.1 2
      have hsq : rad₁ ^ 2 + rad₂ ^ 2 ≤ (rad₁ + rad₂) ^ 2 := by nlinarith [hrb₁.1, hrb₂.1]
      have hsqR : (rad₁ + rad₂) ^ 2 ≤ R ^ 2 :=
        pow_le_pow_left₀ (add_nonneg hrb₁.1 hrb₂.1) hsum_le_R 2
      linarith
    · intro hs0
      have hsum0 : rad₁ + rad₂ = 0 :=
        Rnd19Main.rn_add_eq_zero_imp_zero_of_nonneg M hrad₁.1 hrad₂.1 hrb₁.1 hrb₂.1 hs0
      have hrad₁0 : rad₁ = 0 := by linarith [hrb₁.1, hrb₂.1]
      have hrad₂0 : rad₂ = 0 := by linarith [hrb₁.1, hrb₂.1]
      have herr₁0 : (x₁ : ℝ) - hi₁ - lo₁ = 0 := abs_nonpos_iff.mp (by simpa [hrad₁0] using hrb₁.2.1)
      have herr₂0 : (x₂ : ℝ) - hi₂ - lo₂ = 0 := abs_nonpos_iff.mp (by simpa [hrad₂0] using hrb₂.2.1)
      refine ⟨le_rfl,
        ⟨hhi₁, hlo₁, RoundingBallsAux.isFloat64_zero, le_rfl, Or.inl hlo₁_le⟩,
        ⟨hhi₂, hlo₂, RoundingBallsAux.isFloat64_zero, le_rfl, Or.inl hlo₂_le⟩, ?_⟩
      simp [partErrSq, herr₁0, herr₂0]

end NSOrbit
