import NSOrbit.Statements.RoundingBalls
import NSOrbit.Proofs.Rnd01Main
import NSOrbit.Proofs.Rnd04Main

namespace NSOrbit.Rnd09Main

private lemma two_pos : (0 : ℝ) < 2 := by norm_num
private lemma two_ne_zero : (2 : ℝ) ≠ 0 := by norm_num

private lemma zpow_two_pos (e : ℤ) : (0 : ℝ) < (2 : ℝ) ^ e := zpow_pos two_pos e

private lemma zpow_two_add (a b : ℤ) : (2 : ℝ) ^ (a + b) = (2 : ℝ) ^ a * (2 : ℝ) ^ b :=
  zpow_add₀ two_ne_zero a b

private lemma u_pos : 0 < u := by unfold u; exact zpow_two_pos (-53)

private lemma u_nonneg : 0 ≤ u := le_of_lt u_pos

private lemma isFloat64Unbounded_neg {x : ℝ} (hx : IsFloat64Unbounded x) :
    IsFloat64Unbounded (-x) := by
  rcases hx with ⟨M, e, hM, he, rfl⟩
  exact ⟨-M, e, by simpa [abs_neg] using hM, he, by push_cast; ring⟩

private lemma isFloat64Unbounded_mul_zpow (m e : ℤ) (hm : |m| ≤ (2 : ℤ) ^ 53 - 1)
    (he : (-1074 : ℤ) ≤ e) : IsFloat64Unbounded ((m : ℝ) * (2 : ℝ) ^ e) :=
  ⟨m, e, hm, he, rfl⟩

private lemma rn_abs_le_of_mem (M : ArithModel) {x c : ℝ}
    (hc : IsFloat64Unbounded c) (hx : |x| ≤ c) : |M.rn x| ≤ c := by
  have h1 := rnd_01 M
  have hmono : Monotone M.rn := h1.1.1
  have hid_c : M.rn c = c := h1.1.2.2.1 c hc
  have hid_nc : M.rn (-c) = -c := h1.1.2.2.1 (-c) (isFloat64Unbounded_neg hc)
  rcases abs_le.mp hx with ⟨hlo, hhi⟩
  refine abs_le.mpr ⟨?_, ?_⟩
  · have := hmono hlo; rwa [hid_nc] at this
  · have := hmono hhi; rwa [hid_c] at this

private lemma add_rn_finite_inv (M : ArithModel) {a b : Float64Val} {y : ℝ} {hy : IsFloat64 y}
    (h : M.add_rn a b = .finite y hy) :
    ∃ (av : ℝ) (ha : IsFloat64 av) (bv : ℝ) (hb : IsFloat64 bv),
      a = .finite av ha ∧ b = .finite bv hb ∧ y = M.rn (av + bv) := by
  rw [M.add_rn_eq] at h
  cases a with
  | finite av ha =>
    cases b with
    | finite bv hb =>
      refine ⟨av, ha, bv, hb, rfl, rfl, ?_⟩
      simp only [ieeeAdd, roundRNVal] at h
      split_ifs at h
      · exact (Float64Val.finite.inj h).symm
    | posInf => simp [ieeeAdd] at h
    | negInf => simp [ieeeAdd] at h
    | nan => simp [ieeeAdd] at h
  | posInf => cases b <;> simp [ieeeAdd] at h
  | negInf => cases b <;> simp [ieeeAdd] at h
  | nan => cases b <;> simp [ieeeAdd] at h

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

private lemma rn_sum_err_le_pow (M : ArithModel) {a b : ℝ} {j : ℤ}
    (ha : IsFloat64Unbounded a) (hb : IsFloat64Unbounded b)
    (hbd : |a + b| ≤ (2 : ℝ) ^ (j + 1)) :
    |M.rn (a + b) - (a + b)| ≤ u * (2 : ℝ) ^ j := by
  by_cases hj : (-1022 : ℤ) ≤ j
  · exact (rnd_01 M).2.2.1 j (a + b) hj hbd
  · have hsmall : |a + b| ≤ (2 : ℝ) ^ (-1021 : ℤ) :=
      le_trans hbd (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))
    have hd0 : a + b - M.rn (a + b) = 0 := ((rnd_01 M).2.2.2.2 a b ha hb).2.2.2.2 hsmall
    rw [show M.rn (a + b) - (a + b) = -(a + b - M.rn (a + b)) by ring, hd0, neg_zero, abs_zero]
    exact mul_nonneg u_nonneg (le_of_lt (zpow_two_pos j))

end NSOrbit.Rnd09Main

namespace NSOrbit

theorem rnd_09 : RND_09 := by
  intro M ah al bh bl hv hhv hfin hal_bd hbl_bd
  dsimp only [pairSum] at hfin ⊢
  set st := sumExact M ah bh with hst_def
  set w := M.add_rn al bl with hw_def
  set v := M.add_rn st.2 w with hv_def
  set l' := (sumExact M st.1 v).2 with hl'_def

  have hadd_sv : M.add_rn st.1 v = .finite hv hhv := hfin
  rcases Rnd09Main.add_rn_finite_inv M hadd_sv with ⟨sv, hsv, vv, hvv, hst1, hv_eq, hhv_rn⟩
  have hadd_tw : M.add_rn st.2 w = .finite vv hvv := by rw [← hv_def, hv_eq]
  rcases Rnd09Main.add_rn_finite_inv M hadd_tw with ⟨tv, htv, wv, hwv, hst2, hw_eq, hvv_rn⟩
  have hadd_albl : M.add_rn al bl = .finite wv hwv := by rw [← hw_def, hw_eq]
  rcases Rnd09Main.add_rn_finite_inv M hadd_albl with ⟨alv, hal, blv, hbl, hal_eq, hbl_eq, hwv_rn⟩
  have hst_pair : st = (.finite sv hsv, .finite tv htv) := by
    exact Prod.ext hst1 hst2

  have hr4_ab := (rnd_04 M ah bh).1.2.1 sv hsv tv htv hst_pair
  rcases hr4_ab with ⟨ahv, hah, bhv, hbh, hah_eq, hbh_eq, hsv_rn, hst_exact, htv_le⟩

  have htv_971 : |tv| ≤ (2 : ℝ) ^ (971 : ℤ) := by
    have hs_le : |sv| ≤ (2 : ℝ) ^ (1024 : ℤ) := by
      have := hsv.2
      unfold omegaMax at this
      exact le_trans this (sub_le_self _ (le_of_lt (Rnd09Main.zpow_two_pos 971)))
    calc |tv| ≤ u * |sv| := htv_le
      _ ≤ u * (2 : ℝ) ^ (1024 : ℤ) := mul_le_mul_of_nonneg_left hs_le Rnd09Main.u_nonneg
      _ = (2 : ℝ) ^ (971 : ℤ) := by
          unfold u; rw [← Rnd09Main.zpow_two_add]; norm_num
  have hwv_1001 : |wv| ≤ (2 : ℝ) ^ (1001 : ℤ) := by
    have hab_le : |alv + blv| ≤ (2 : ℝ) ^ (1001 : ℤ) := by
      have h1 := hal_bd alv hal hal_eq
      have h2 := hbl_bd blv hbl hbl_eq
      calc |alv + blv| ≤ |alv| + |blv| := abs_add_le _ _
        _ ≤ (2 : ℝ) ^ (1000 : ℤ) + (2 : ℝ) ^ (1000 : ℤ) := add_le_add h1 h2
        _ = (2 : ℝ) ^ (1001 : ℤ) := by
            calc (2 : ℝ) ^ (1000 : ℤ) + (2 : ℝ) ^ (1000 : ℤ)
                = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (1000 : ℤ) := by rw [zpow_one]; ring
              _ = (2 : ℝ) ^ (1001 : ℤ) := by rw [← Rnd09Main.zpow_two_add]; norm_num
    rw [hwv_rn]
    exact Rnd09Main.rn_abs_le_of_mem M
      ⟨1, 1001, by norm_num, by norm_num, by simp⟩ hab_le
  have hvv_lt : |vv| < omegaMax := by
    have htw_le : |tv + wv| ≤ (2 : ℝ) ^ (1002 : ℤ) := by
      have h971_1001 : (2 : ℝ) ^ (971 : ℤ) ≤ (2 : ℝ) ^ (1001 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      calc |tv + wv| ≤ |tv| + |wv| := abs_add_le _ _
        _ ≤ (2 : ℝ) ^ (1001 : ℤ) + (2 : ℝ) ^ (1001 : ℤ) := add_le_add (le_trans htv_971 h971_1001) hwv_1001
        _ = (2 : ℝ) ^ (1002 : ℤ) := by
            calc (2 : ℝ) ^ (1001 : ℤ) + (2 : ℝ) ^ (1001 : ℤ)
                = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (1001 : ℤ) := by rw [zpow_one]; ring
              _ = (2 : ℝ) ^ (1002 : ℤ) := by rw [← Rnd09Main.zpow_two_add]; norm_num
    have hvv_1002 : |vv| ≤ (2 : ℝ) ^ (1002 : ℤ) := by
      rw [hvv_rn]
      exact Rnd09Main.rn_abs_le_of_mem M
        ⟨1, 1002, by norm_num, by norm_num, by simp⟩ htw_le
    have hlt_om : (2 : ℝ) ^ (1002 : ℤ) < omegaMax := by
      unfold omegaMax
      have h1 : (2 : ℝ) ^ (1002 : ℤ) + (2 : ℝ) ^ (971 : ℤ) ≤ (2 : ℝ) ^ (1003 : ℤ) := by
        have h971 : (2 : ℝ) ^ (971 : ℤ) ≤ (2 : ℝ) ^ (1002 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
        calc (2 : ℝ) ^ (1002 : ℤ) + (2 : ℝ) ^ (971 : ℤ)
            ≤ (2 : ℝ) ^ (1002 : ℤ) + (2 : ℝ) ^ (1002 : ℤ) := add_le_add le_rfl h971
          _ = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (1002 : ℤ) := by rw [zpow_one]; ring
          _ = (2 : ℝ) ^ (1003 : ℤ) := by rw [← Rnd09Main.zpow_two_add]; norm_num
      have h2 : (2 : ℝ) ^ (1003 : ℤ) < (2 : ℝ) ^ (1024 : ℤ) :=
        zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)
      exact lt_sub_iff_add_lt.mpr (lt_of_le_of_lt h1 h2)
    exact lt_of_le_of_lt hvv_1002 hlt_om

  have hl'_fin : l'.IsFin :=
    (rnd_04 M st.1 v).1.2.2 sv hsv vv hvv hv hhv hst1 hv_eq hfin hvv_lt
  cases hl'_cases : l' with
  | posInf => simp [hl'_cases, Float64Val.IsFin] at hl'_fin
  | negInf => simp [hl'_cases, Float64Val.IsFin] at hl'_fin
  | nan => simp [hl'_cases, Float64Val.IsFin] at hl'_fin
  | finite lv hlv =>
    have hsv_pair : sumExact M st.1 v = (.finite hv hhv, .finite lv hlv) :=
      Prod.ext hfin hl'_cases
    rcases (rnd_04 M st.1 v).1.2.1 hv hhv lv hlv hsv_pair with
      ⟨sv', hsv', vv', hvv', hst1', hv_eq', _, hhl_exact, hlv_le⟩
    have hsv_eq : sv' = sv := Float64Val.finite.inj (hst1'.symm.trans hst1)
    have hvv_eq : vv' = vv := Float64Val.finite.inj (hv_eq'.symm.trans hv_eq)
    rw [hsv_eq, hvv_eq] at hhl_exact
    refine ⟨ahv, hah, alv, hal, bhv, hbh, blv, hbl, sv, hsv, tv, htv, wv, hwv, vv, hvv, lv, hlv,
      hah_eq, hal_eq, hbh_eq, hbl_eq, hst_pair, hw_eq, hv_eq, rfl, hlv_le, ?_, ?_⟩
    ·
      have htv_eq : tv = ahv + bhv - M.rn (ahv + bhv) := by linarith
      rw [← htv_eq, ← hwv_rn]
      have herr_eq : hv + lv - (ahv + alv + bhv + blv) =
          (vv - (tv + wv)) + (wv - (alv + blv)) := by linarith
      rw [herr_eq]
      have hb1 : |vv - (tv + wv)| ≤ u * |tv + wv| := by
        rw [hvv_rn, abs_sub_comm]
        exact ((rnd_01 M).2.2.2.2 tv wv htv.1 hwv.1).2.2.1
      have hb2 : |wv - (alv + blv)| ≤ u * |alv + blv| := by
        rw [hwv_rn, abs_sub_comm]
        exact ((rnd_01 M).2.2.2.2 alv blv hal.1 hbl.1).2.2.1
      linarith [abs_add_le (vv - (tv + wv)) (wv - (alv + blv))]
    ·
      rintro ⟨hal_u, hbl_u⟩
      set T : ℝ := |ahv| + |bhv|
      have herr_split : |hv + lv - (ahv + alv + bhv + blv)| ≤
          |M.rn (tv + wv) - (tv + wv)| + |M.rn (alv + blv) - (alv + blv)| := by
        have herr_eq : hv + lv - (ahv + alv + bhv + blv) =
            (M.rn (tv + wv) - (tv + wv)) + (M.rn (alv + blv) - (alv + blv)) := by
          rw [← hvv_rn, ← hwv_rn]; linarith
        rw [herr_eq]
        exact abs_add_le _ _
      by_cases hT0 : T = 0
      · have hah0 : ahv = 0 := abs_eq_zero.mp (by linarith [abs_nonneg ahv, abs_nonneg bhv])
        have hbh0 : bhv = 0 := abs_eq_zero.mp (by linarith [abs_nonneg ahv, abs_nonneg bhv])
        have hal0 : alv = 0 := abs_eq_zero.mp (by
          have : |alv| ≤ 0 := by simpa [hah0] using hal_u
          linarith [abs_nonneg alv])
        have hbl0 : blv = 0 := abs_eq_zero.mp (by
          have : |blv| ≤ 0 := by simpa [hbh0] using hbl_u
          linarith [abs_nonneg blv])
        have htv0 : tv = 0 := by
          rw [hah0, hbh0, add_zero, (rnd_01 M).1.2.2.1 0 ⟨0, -1074, by norm_num, le_rfl, by norm_num⟩] at hsv_rn
          linarith
        have hwv0 : wv = 0 := by
          rw [hwv_rn, hal0, hbl0, add_zero, (rnd_01 M).1.2.2.1 0 ⟨0, -1074, by norm_num, le_rfl, by norm_num⟩]
        have hvv0 : vv = 0 := by
          rw [hvv_rn, htv0, hwv0, add_zero, (rnd_01 M).1.2.2.1 0 ⟨0, -1074, by norm_num, le_rfl, by norm_num⟩]
        have hhv0 : hv = 0 := by
          rw [hhv_rn, hsv_rn, hah0, hbh0, hvv0, add_zero, add_zero,
            (rnd_01 M).1.2.2.1 0 ⟨0, -1074, by norm_num, le_rfl, by norm_num⟩,
            (rnd_01 M).1.2.2.1 0 ⟨0, -1074, by norm_num, le_rfl, by norm_num⟩]
        have hlv0 : lv = 0 := by linarith
        simp [hah0, hbh0, hal0, hbl0, hhv0, hlv0]; positivity
      · have hTpos : 0 < T := lt_of_le_of_ne (add_nonneg (abs_nonneg _) (abs_nonneg _)) (Ne.symm hT0)
        rcases Rnd09Main.exists_zpow_bracket hTpos with ⟨k, hk_lo, hk_hi⟩
        have hab_le_T : |ahv + bhv| ≤ T := abs_add_le _ _
        have halbl_le_T : |alv + blv| ≤ 2 * u * T := by
          calc |alv + blv| ≤ |alv| + |blv| := abs_add_le _ _
            _ ≤ 2 * u * |ahv| + 2 * u * |bhv| := add_le_add hal_u hbl_u
            _ = 2 * u * T := by ring
        by_cases hk_small : k ≤ -1022
        · have hT_small : T ≤ (2 : ℝ) ^ (-1021 : ℤ) :=
            le_trans (le_of_lt hk_hi)
              (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))
          have htv0 : tv = 0 := by
            have hd0 := ((rnd_01 M).2.2.2.2 ahv bhv hah.1 hbh.1).2.2.2.2 (le_trans hab_le_T hT_small)
            linarith
          have hw_small : |alv + blv| ≤ (2 : ℝ) ^ (-1021 : ℤ) := by
            have h2u_le : 2 * u ≤ 1 := by unfold u; norm_num
            calc |alv + blv| ≤ 2 * u * T := halbl_le_T
              _ ≤ 1 * T := mul_le_mul_of_nonneg_right h2u_le (le_of_lt hTpos)
              _ ≤ (2 : ℝ) ^ (-1021 : ℤ) := by linarith
          have hw_err0 : M.rn (alv + blv) - (alv + blv) = 0 := by
            have hd0 := ((rnd_01 M).2.2.2.2 alv blv hal.1 hbl.1).2.2.2.2 hw_small
            linarith
          have hv_err0 : M.rn (tv + wv) - (tv + wv) = 0 := by
            have htw_small : |tv + wv| ≤ (2 : ℝ) ^ (-1021 : ℤ) := by
              rw [htv0, zero_add, hwv_rn]
              have : M.rn (alv + blv) = alv + blv := by linarith
              rw [this]; exact hw_small
            have hd0 := ((rnd_01 M).2.2.2.2 tv wv htv.1 hwv.1).2.2.2.2 htw_small
            linarith
          calc |hv + lv - (ahv + alv + bhv + blv)|
              ≤ |M.rn (tv + wv) - (tv + wv)| + |M.rn (alv + blv) - (alv + blv)| := herr_split
            _ = 0 := by rw [hv_err0, hw_err0]; simp
            _ ≤ 4 * u ^ 2 * T := by positivity
        ·
          have hk_ge : (-1021 : ℤ) ≤ k := by omega
          have htk_bd : |tv| ≤ u * (2 : ℝ) ^ k := by
            have hd := (rnd_01 M).2.2.1 k (ahv + bhv) (by omega) (le_trans hab_le_T (le_of_lt hk_hi))
            have htv_eq : tv = -(M.rn (ahv + bhv) - (ahv + bhv)) := by linarith
            rw [htv_eq, abs_neg]; exact hd
          have hw_err_bd : |M.rn (alv + blv) - (alv + blv)| ≤ 2 * u ^ 2 * (2 : ℝ) ^ k := by
            have halbl_bd : |alv + blv| ≤ (2 : ℝ) ^ ((k - 52) + 1) := by
              calc |alv + blv| ≤ 2 * u * T := halbl_le_T
                _ ≤ 2 * u * (2 : ℝ) ^ (k + 1) :=
                    mul_le_mul_of_nonneg_left (le_of_lt hk_hi) (by linarith [Rnd09Main.u_nonneg])
                _ = (2 : ℝ) ^ ((k - 52) + 1) := by
                    unfold u
                    calc 2 * (2 : ℝ) ^ (-53 : ℤ) * (2 : ℝ) ^ (k + 1)
                        = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (-53 : ℤ) * (2 : ℝ) ^ (k + 1) := by
                          rw [zpow_one]
                      _ = (2 : ℝ) ^ ((1 : ℤ) + (-53) + (k + 1)) := by
                          rw [← Rnd09Main.zpow_two_add, ← Rnd09Main.zpow_two_add]
                      _ = (2 : ℝ) ^ ((k - 52) + 1) := by ring_nf
            have h := Rnd09Main.rn_sum_err_le_pow M hal.1 hbl.1 halbl_bd
            calc |M.rn (alv + blv) - (alv + blv)| ≤ u * (2 : ℝ) ^ (k - 52) := h
              _ = 2 * u ^ 2 * (2 : ℝ) ^ k := by
                  unfold u
                  calc (2 : ℝ) ^ (-53 : ℤ) * (2 : ℝ) ^ (k - 52)
                      = (2 : ℝ) ^ ((-53 : ℤ) + (k - 52)) := (Rnd09Main.zpow_two_add _ _).symm
                    _ = (2 : ℝ) ^ ((1 : ℤ) + (-53) + (-53) + k) := by ring_nf
                    _ = 2 * ((2 : ℝ) ^ (-53 : ℤ)) ^ 2 * (2 : ℝ) ^ k := by
                        rw [Rnd09Main.zpow_two_add, Rnd09Main.zpow_two_add,
                          Rnd09Main.zpow_two_add, zpow_one]; ring
          by_cases hT_mid : T < (3 / 2 : ℝ) * (2 : ℝ) ^ k
          · have h3_mem : IsFloat64Unbounded (3 * u * (2 : ℝ) ^ k) := by
              have : 3 * u * (2 : ℝ) ^ k = ((3 : ℤ) : ℝ) * (2 : ℝ) ^ (k - 53) := by
                unfold u; rw [mul_assoc, ← Rnd09Main.zpow_two_add]; push_cast; ring_nf
              rw [this]
              exact Rnd09Main.isFloat64Unbounded_mul_zpow 3 (k - 53) (by norm_num) (by omega)
            have hwv_le : |wv| ≤ 3 * u * (2 : ℝ) ^ k := by
              rw [hwv_rn]
              refine Rnd09Main.rn_abs_le_of_mem M h3_mem ?_
              calc |alv + blv| ≤ 2 * u * T := halbl_le_T
                _ ≤ 2 * u * ((3 / 2 : ℝ) * (2 : ℝ) ^ k) :=
                    mul_le_mul_of_nonneg_left (le_of_lt hT_mid) (by linarith [Rnd09Main.u_nonneg])
                _ = 3 * u * (2 : ℝ) ^ k := by ring
            have htw_bd : |tv + wv| ≤ (2 : ℝ) ^ ((k - 52) + 1) := by
              calc |tv + wv| ≤ |tv| + |wv| := abs_add_le _ _
                _ ≤ u * (2 : ℝ) ^ k + 3 * u * (2 : ℝ) ^ k := add_le_add htk_bd hwv_le
                _ = (2 : ℝ) ^ ((k - 52) + 1) := by
                    unfold u
                    calc (2 : ℝ) ^ (-53 : ℤ) * (2 : ℝ) ^ k + 3 * (2 : ℝ) ^ (-53 : ℤ) * (2 : ℝ) ^ k
                        = (2 : ℝ) ^ (2 : ℤ) * (2 : ℝ) ^ (-53 : ℤ) * (2 : ℝ) ^ k := by norm_num; ring
                      _ = (2 : ℝ) ^ ((2 : ℤ) + (-53) + k) := by
                          rw [← Rnd09Main.zpow_two_add, ← Rnd09Main.zpow_two_add]
                      _ = (2 : ℝ) ^ ((k - 52) + 1) := by ring_nf
            have hv_err_bd : |M.rn (tv + wv) - (tv + wv)| ≤ 2 * u ^ 2 * (2 : ℝ) ^ k := by
              have h := Rnd09Main.rn_sum_err_le_pow M htv.1 hwv.1 htw_bd
              calc |M.rn (tv + wv) - (tv + wv)| ≤ u * (2 : ℝ) ^ (k - 52) := h
                _ = 2 * u ^ 2 * (2 : ℝ) ^ k := by
                    unfold u
                    calc (2 : ℝ) ^ (-53 : ℤ) * (2 : ℝ) ^ (k - 52)
                        = (2 : ℝ) ^ ((-53 : ℤ) + (k - 52)) := (Rnd09Main.zpow_two_add _ _).symm
                      _ = (2 : ℝ) ^ ((1 : ℤ) + (-53) + (-53) + k) := by ring_nf
                      _ = 2 * ((2 : ℝ) ^ (-53 : ℤ)) ^ 2 * (2 : ℝ) ^ k := by
                          rw [Rnd09Main.zpow_two_add, Rnd09Main.zpow_two_add,
                            Rnd09Main.zpow_two_add, zpow_one]; ring
            have h4u2_nn : 0 ≤ 4 * u ^ 2 := by positivity
            calc |hv + lv - (ahv + alv + bhv + blv)|
                ≤ |M.rn (tv + wv) - (tv + wv)| + |M.rn (alv + blv) - (alv + blv)| := herr_split
              _ ≤ 2 * u ^ 2 * (2 : ℝ) ^ k + 2 * u ^ 2 * (2 : ℝ) ^ k :=
                  add_le_add hv_err_bd hw_err_bd
              _ = 4 * u ^ 2 * (2 : ℝ) ^ k := by ring
              _ ≤ 4 * u ^ 2 * T := mul_le_mul_of_nonneg_left hk_lo h4u2_nn
          · have hT_hi : (3 / 2 : ℝ) * (2 : ℝ) ^ k ≤ T := le_of_not_gt hT_mid
            have h4_mem : IsFloat64Unbounded (4 * u * (2 : ℝ) ^ k) := by
              have : 4 * u * (2 : ℝ) ^ k = ((4 : ℤ) : ℝ) * (2 : ℝ) ^ (k - 53) := by
                unfold u; rw [mul_assoc, ← Rnd09Main.zpow_two_add]; push_cast; ring_nf
              rw [this]
              exact Rnd09Main.isFloat64Unbounded_mul_zpow 4 (k - 53) (by norm_num) (by omega)
            have hwv_le : |wv| ≤ 4 * u * (2 : ℝ) ^ k := by
              rw [hwv_rn]
              refine Rnd09Main.rn_abs_le_of_mem M h4_mem ?_
              calc |alv + blv| ≤ 2 * u * T := halbl_le_T
                _ ≤ 2 * u * (2 : ℝ) ^ (k + 1) :=
                    mul_le_mul_of_nonneg_left (le_of_lt hk_hi) (by linarith [Rnd09Main.u_nonneg])
                _ = 4 * u * (2 : ℝ) ^ k := by
                    rw [show (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ k by
                      rw [← Rnd09Main.zpow_two_add]; ring_nf, zpow_one]
                    ring
            have htw_bd : |tv + wv| ≤ (2 : ℝ) ^ ((k - 51) + 1) := by
              calc |tv + wv| ≤ |tv| + |wv| := abs_add_le _ _
                _ ≤ u * (2 : ℝ) ^ k + 4 * u * (2 : ℝ) ^ k := add_le_add htk_bd hwv_le
                _ ≤ 8 * u * (2 : ℝ) ^ k := by
                    linarith [mul_nonneg Rnd09Main.u_nonneg (le_of_lt (Rnd09Main.zpow_two_pos k))]
                _ = (2 : ℝ) ^ ((k - 51) + 1) := by
                    unfold u
                    calc 8 * (2 : ℝ) ^ (-53 : ℤ) * (2 : ℝ) ^ k
                        = (2 : ℝ) ^ (3 : ℤ) * (2 : ℝ) ^ (-53 : ℤ) * (2 : ℝ) ^ k := by norm_num
                      _ = (2 : ℝ) ^ ((3 : ℤ) + (-53) + k) := by
                          rw [← Rnd09Main.zpow_two_add, ← Rnd09Main.zpow_two_add]
                      _ = (2 : ℝ) ^ ((k - 51) + 1) := by ring_nf
            have hv_err_bd : |M.rn (tv + wv) - (tv + wv)| ≤ 4 * u ^ 2 * (2 : ℝ) ^ k := by
              have h := Rnd09Main.rn_sum_err_le_pow M htv.1 hwv.1 htw_bd
              calc |M.rn (tv + wv) - (tv + wv)| ≤ u * (2 : ℝ) ^ (k - 51) := h
                _ = 4 * u ^ 2 * (2 : ℝ) ^ k := by
                    unfold u
                    calc (2 : ℝ) ^ (-53 : ℤ) * (2 : ℝ) ^ (k - 51)
                        = (2 : ℝ) ^ ((-53 : ℤ) + (k - 51)) := (Rnd09Main.zpow_two_add _ _).symm
                      _ = (2 : ℝ) ^ ((2 : ℤ) + (-53) + (-53) + k) := by ring_nf
                      _ = 4 * ((2 : ℝ) ^ (-53 : ℤ)) ^ 2 * (2 : ℝ) ^ k := by
                          rw [Rnd09Main.zpow_two_add, Rnd09Main.zpow_two_add,
                            Rnd09Main.zpow_two_add]; norm_num
            have h4u2_nn : 0 ≤ 4 * u ^ 2 := by positivity
            calc |hv + lv - (ahv + alv + bhv + blv)|
                ≤ |M.rn (tv + wv) - (tv + wv)| + |M.rn (alv + blv) - (alv + blv)| := herr_split
              _ ≤ 4 * u ^ 2 * (2 : ℝ) ^ k + 2 * u ^ 2 * (2 : ℝ) ^ k :=
                  add_le_add hv_err_bd hw_err_bd
              _ = 4 * u ^ 2 * ((3 / 2 : ℝ) * (2 : ℝ) ^ k) := by ring
              _ ≤ 4 * u ^ 2 * T := mul_le_mul_of_nonneg_left hT_hi h4u2_nn

end NSOrbit
