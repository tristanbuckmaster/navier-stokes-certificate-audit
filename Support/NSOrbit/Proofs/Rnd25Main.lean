import Mathlib
import NSOrbit.Statements.RoundingProducts
import NSOrbit.Proofs.Rnd01Main
import NSOrbit.Proofs.Rnd04Main

open scoped BigOperators Classical

namespace NSOrbit.Rnd25Main

private lemma pow2_pos (k : ℤ) : (0 : ℝ) < (2 : ℝ) ^ k :=
  zpow_pos (by norm_num) k

private lemma pow2_le_pow2 {a b : ℤ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b :=
  zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h

private lemma le_omegaMax_of_le_pow1023 {x : ℝ} (hx : x ≤ (2 : ℝ) ^ (1023 : ℤ)) : x ≤ omegaMax := by
  unfold omegaMax
  have h1 : (2 : ℝ) ^ (971 : ℤ) ≤ (2 : ℝ) ^ (1023 : ℤ) := pow2_le_pow2 (by norm_num)
  have h2 : (2 : ℝ) ^ (1023 : ℤ) + (2 : ℝ) ^ (1023 : ℤ) = (2 : ℝ) ^ (1024 : ℤ) := by
    rw [show (1024 : ℤ) = 1023 + 1 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    ring
  have h3 : (2 : ℝ) ^ (1023 : ℤ) ≤ (2 : ℝ) ^ (1024 : ℤ) - (2 : ℝ) ^ (971 : ℤ) := by
    rw [← h2]
    exact le_sub_iff_add_le.mpr (add_le_add_right h1 _)
  exact le_trans hx h3

private lemma lt_omegaMax_of_le_four_sg {k : ℤ} (hk2 : k ≤ 1017) {x : ℝ}
    (hx : |x| ≤ 4 * (2 : ℝ) ^ k) : |x| < omegaMax := by
  have h4 : 4 * (2 : ℝ) ^ k = (2 : ℝ) ^ (k + 2) := by
    calc 4 * (2 : ℝ) ^ k = (2 : ℝ) ^ (2 : ℤ) * (2 : ℝ) ^ k := by norm_num
      _ = (2 : ℝ) ^ (k + 2) := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring_nf
  have h1 : (2 : ℝ) ^ (k + 2) ≤ (2 : ℝ) ^ (1019 : ℤ) := pow2_le_pow2 (by omega)
  have h2 : (2 : ℝ) ^ (1019 : ℤ) < (2 : ℝ) ^ (1023 : ℤ) :=
    zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by norm_num)
  exact lt_of_le_of_lt (by linarith) (lt_of_lt_of_le h2 (le_omegaMax_of_le_pow1023 le_rfl))

private lemma isFloat64_zero' : IsFloat64 0 :=
  ⟨⟨0, -1074, by norm_num, le_rfl, by norm_num⟩, by
    have : (0 : ℝ) ≤ omegaMax := le_trans (by norm_num) (le_omegaMax_of_le_pow1023 le_rfl)
    simpa using this⟩

private lemma isFloat64_neg' {x : ℝ} (hx : IsFloat64 x) : IsFloat64 (-x) := by
  rcases hx.1 with ⟨m, e, hm, he, rfl⟩
  refine ⟨⟨-m, e, by simpa [abs_neg] using hm, he, by push_cast; ring⟩, ?_⟩
  simpa [abs_neg] using hx.2

private lemma isFloat64_shift {k : ℤ} (hk1 : -850 ≤ k) (hk2 : k ≤ 1017) :
    IsFloat64 ((3 / 2 : ℝ) * (2 : ℝ) ^ k) := by
  have hpos : 0 ≤ (3 / 2 : ℝ) * (2 : ℝ) ^ k := mul_nonneg (by norm_num) (pow2_pos k).le
  refine ⟨⟨3, k - 1, by norm_num, by omega, ?_⟩, ?_⟩
  · calc (3 / 2 : ℝ) * (2 : ℝ) ^ k
        = (3 : ℝ) * ((2 : ℝ) ^ (-1 : ℤ) * (2 : ℝ) ^ k) := by norm_num; ring
      _ = (3 : ℝ) * (2 : ℝ) ^ (k - 1) := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring_nf
      _ = ((3 : ℤ) : ℝ) * (2 : ℝ) ^ (k - 1) := by norm_num
  · have h := lt_omegaMax_of_le_four_sg hk2 (x := (3 / 2 : ℝ) * (2 : ℝ) ^ k)
      (by rw [abs_of_nonneg hpos]; linarith [pow2_pos k])
    exact h.le

private lemma isFloat64_two_u_sg {k : ℤ} (hk1 : -850 ≤ k) (hk2 : k ≤ 1017) :
    IsFloat64Unbounded (2 * u * (2 : ℝ) ^ k) := by
  refine ⟨1, k - 52, by norm_num, by omega, ?_⟩
  unfold u
  push_cast
  calc 2 * (2 : ℝ) ^ (-53 : ℤ) * (2 : ℝ) ^ k
      = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (-53 : ℤ) * (2 : ℝ) ^ k := by rw [zpow_one]
    _ = 1 * (2 : ℝ) ^ (k - 52) := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        ring_nf

private lemma isFloat64Unbounded_neg {x : ℝ} (hx : IsFloat64Unbounded x) :
    IsFloat64Unbounded (-x) := by
  rcases hx with ⟨m, e, hm, he, rfl⟩
  exact ⟨-m, e, by simpa [abs_neg] using hm, he, by push_cast; ring⟩

private lemma isMultiple_u_sg_of_ge {x : ℝ} {k : ℤ}
    (hx : IsFloat64Unbounded x) (hge : (2 : ℝ) ^ (k - 1) ≤ |x|) :
    ∃ m : ℤ, x = (m : ℝ) * (u * (2 : ℝ) ^ k) := by
  rcases hx with ⟨m, e, hm, he, rfl⟩
  have husg : u * (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 53) := by
    unfold u; rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring_nf
  rw [husg]
  have he_ge : k - 53 ≤ e := by
    by_contra hlt
    push Not at hlt
    have hm_lt : |(m : ℝ)| < (2 : ℝ) ^ (53 : ℤ) := by
      have : |(m : ℝ)| ≤ (((2 : ℤ) ^ 53 - 1 : ℤ) : ℝ) := by exact_mod_cast hm
      have : (((2 : ℤ) ^ 53 - 1 : ℤ) : ℝ) < (2 : ℝ) ^ (53 : ℤ) := by norm_num
      linarith
    have hpow_le : (2 : ℝ) ^ e ≤ (2 : ℝ) ^ (k - 54) := pow2_le_pow2 (by omega)
    have hlt_x : |(m : ℝ) * (2 : ℝ) ^ e| < (2 : ℝ) ^ (k - 1) := by
      rw [abs_mul, abs_of_pos (pow2_pos e)]
      calc |(m : ℝ)| * (2 : ℝ) ^ e
          ≤ |(m : ℝ)| * (2 : ℝ) ^ (k - 54) :=
            mul_le_mul_of_nonneg_left hpow_le (abs_nonneg _)
        _ < (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ (k - 54) :=
            mul_lt_mul_of_pos_right hm_lt (pow2_pos _)
        _ = (2 : ℝ) ^ (k - 1) := by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring_nf
    linarith
  refine ⟨m * (2 : ℤ) ^ (e - (k - 53)).toNat, ?_⟩
  push_cast
  have hcast : ((2 : ℝ) ^ (e - (k - 53)).toNat) = (2 : ℝ) ^ (e - (k - 53)) := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
  rw [hcast, mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  ring_nf

private lemma two_mul_Mval_lt_sg (Mval : ℝ) :
    2 * Mval < (2 : ℝ) ^ (gridExpUncapped Mval - 1023) := by
  unfold gridExpUncapped float64ExpField
  by_cases hlt : Mval < (2 : ℝ) ^ (-1022 : ℤ)
  · rw [if_pos hlt]
    have h1 : 2 * Mval < (2 : ℝ) ^ (-1021 : ℤ) := by
      calc 2 * Mval < 2 * (2 : ℝ) ^ (-1022 : ℤ) := by linarith
        _ = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (-1022 : ℤ) := by rw [zpow_one]
        _ = (2 : ℝ) ^ (-1021 : ℤ) := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    have h2 : (2 : ℝ) ^ (-1021 : ℤ) ≤ (2 : ℝ) ^ (max ((0 : ℤ) + 2) 173 - 1023) :=
      pow2_le_pow2 (by omega)
    linarith
  · rw [if_neg hlt]
    push Not at hlt
    have hlog := Int.lt_zpow_succ_log_self (by norm_num : 1 < (2 : ℕ)) Mval
    have hlog' : Mval < (2 : ℝ) ^ (Int.log 2 Mval + 1) := by exact_mod_cast hlog
    have h1 : 2 * Mval < (2 : ℝ) ^ (Int.log 2 Mval + 2) := by
      calc 2 * Mval < 2 * (2 : ℝ) ^ (Int.log 2 Mval + 1) := by linarith
        _ = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (Int.log 2 Mval + 1) := by rw [zpow_one]
        _ = (2 : ℝ) ^ (Int.log 2 Mval + 2) := by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring_nf
    have h2 : (2 : ℝ) ^ (Int.log 2 Mval + 2) ≤
        (2 : ℝ) ^ (max (Int.log 2 Mval + 1023 + 2) 173 - 1023) :=
      pow2_le_pow2 (by omega)
    linarith

private lemma roundRNVal_eq_of_isFloat64 (M : ArithModel) {x : ℝ} (hx : IsFloat64 x) :
    roundRNVal M.rn M.rn_mem x = .finite x hx := by
  have hid := (rnd_01 M).1.2.2.1 x hx.1
  simp only [roundRNVal, hid, dif_pos hx.2]

private lemma roundRNVal_eq_finite (M : ArithModel) {x : ℝ} (h : |M.rn x| ≤ omegaMax) :
    roundRNVal M.rn M.rn_mem x = .finite (M.rn x) ⟨M.rn_mem x, h⟩ := by
  unfold roundRNVal
  rw [dif_pos h]

private lemma etaMin_le_u_sq_sg {k : ℤ} (hk1 : -850 ≤ k) :
    etaMin ≤ (2 : ℝ) ^ (-118 : ℤ) * (u ^ 2 * (2 : ℝ) ^ k) := by
  unfold etaMin u
  have h1 : (2 : ℝ) ^ (-118 : ℤ) * (((2 : ℝ) ^ (-53 : ℤ)) ^ 2 * (2 : ℝ) ^ k) =
      (2 : ℝ) ^ (k - 224) := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    ring_nf
  rw [h1]
  exact pow2_le_pow2 (by omega)

private lemma twoPassRun_zero (M : ArithModel) (shiftv : ℝ) (hshift : IsFloat64 shiftv)
    (groups : List (List (Float64Val × Float64Val × Float64Val × Float64Val)))
    (hzero : ∀ q ∈ groups.flatten, ∃ ahv hah alv hal bhv hbh blv hbl,
      q = (.finite ahv hah, .finite alv hal, .finite bhv hbh, .finite blv hbl) ∧
      |alv| ≤ 2 * u * |ahv| ∧ |blv| ≤ 2 * u * |bhv| ∧ ahv * bhv = 0) :
    twoPassRun M (.finite shiftv hshift) groups = (float64Zero, float64Zero) := by
  have hz : IsFloat64 0 := isFloat64_zero'
  have hstep : ∀ q : Float64Val × Float64Val × Float64Val × Float64Val,
      (∃ ahv hah alv hal bhv hbh blv hbl,
      q = (.finite ahv hah, .finite alv hal, .finite bhv hbh, .finite blv hbl) ∧
      |alv| ≤ 2 * u * |ahv| ∧ |blv| ≤ 2 * u * |bhv| ∧ ahv * bhv = 0) →
      gridFma M (.finite shiftv hshift) float64Zero q.1 q.2.1 q.2.2.1 q.2.2.2 =
        (.finite shiftv hshift, float64Zero) := by
    intro q ⟨ahv, hah, alv, hal, bhv, hbh, blv, hbl, hq, hal_le, hbl_le, hprod⟩
    subst hq
    have h12 : alv * bhv = 0 ∧ ahv * blv = 0 := by
      rcases mul_eq_zero.mp hprod with ha | hb
      · have hal0 : alv = 0 := by
          have : |alv| ≤ 0 := by simpa [ha] using hal_le
          exact abs_nonpos_iff.mp this
        exact ⟨by simp [hal0], by simp [ha]⟩
      · have hbl0 : blv = 0 := by
          have : |blv| ≤ 0 := by simpa [hb] using hbl_le
          exact abs_nonpos_iff.mp this
        exact ⟨by simp [hb], by simp [hbl0]⟩
    have hsub0 : M.sub_rn (.finite shiftv hshift) (.finite shiftv hshift) = float64Zero := by
      rw [M.sub_rn_eq]; change roundRNVal M.rn M.rn_mem (shiftv + -shiftv) = .finite 0 hz
      rw [show shiftv + -shiftv = 0 by ring]
      exact roundRNVal_eq_of_isFloat64 M hz
    have ht : M.fma_rn (.finite ahv hah) (.finite bhv hbh) (.finite shiftv hshift) =
        .finite shiftv hshift := by
      rw [M.fma_rn_eq]; change roundRNVal M.rn M.rn_mem (ahv * bhv + shiftv) = _
      rw [hprod, zero_add]
      exact roundRNVal_eq_of_isFloat64 M hshift
    have hdneg : float64Zero.neg = float64Zero := by
      change Float64Val.finite (-0) _ = Float64Val.finite 0 _
      simp
    have hf1 : M.fma_rn (.finite ahv hah) (.finite bhv hbh) float64Zero = float64Zero := by
      rw [M.fma_rn_eq]; change roundRNVal M.rn M.rn_mem (ahv * bhv + 0) = _
      rw [hprod, add_zero]; exact roundRNVal_eq_of_isFloat64 M hz
    have hf2 : M.fma_rn (.finite ahv hah) (.finite blv hbl) float64Zero = float64Zero := by
      rw [M.fma_rn_eq]; change roundRNVal M.rn M.rn_mem (ahv * blv + 0) = _
      rw [h12.2, add_zero]; exact roundRNVal_eq_of_isFloat64 M hz
    have hf3 : M.fma_rn (.finite alv hal) (.finite bhv hbh) float64Zero = float64Zero := by
      rw [M.fma_rn_eq]; change roundRNVal M.rn M.rn_mem (alv * bhv + 0) = _
      rw [h12.1, add_zero]; exact roundRNVal_eq_of_isFloat64 M hz
    have hg' : M.add_rn float64Zero float64Zero = float64Zero := by
      rw [M.add_rn_eq]; change roundRNVal M.rn M.rn_mem (0 + 0) = _
      rw [add_zero]; exact roundRNVal_eq_of_isFloat64 M hz
    simp only [gridFma, ht, hsub0, hdneg, hf1, hf2, hf3, hg']
  have hgrp : ∀ grp : List (Float64Val × Float64Val × Float64Val × Float64Val),
      (∀ q ∈ grp, ∃ ahv hah alv hal bhv hbh blv hbl,
      q = (.finite ahv hah, .finite alv hal, .finite bhv hbh, .finite blv hbl) ∧
      |alv| ≤ 2 * u * |ahv| ∧ |blv| ≤ 2 * u * |bhv| ∧ ahv * bhv = 0) →
      grp.foldl (fun sg0 q => gridFma M sg0.1 sg0.2 q.1 q.2.1 q.2.2.1 q.2.2.2)
        (.finite shiftv hshift, float64Zero) = (.finite shiftv hshift, float64Zero) := by
    intro grp hg
    induction grp with
    | nil => rfl
    | cons q qs ih =>
      simp only [List.foldl_cons]
      rw [hstep q (hg q (by simp))]
      exact ih (fun r hr => hg r (by simp [hr]))
  have hgrps : ∀ gs : List (List (Float64Val × Float64Val × Float64Val × Float64Val)),
      (∀ q ∈ gs.flatten, ∃ ahv hah alv hal bhv hbh blv hbl,
        q = (.finite ahv hah, .finite alv hal, .finite bhv hbh, .finite blv hbl) ∧
        |alv| ≤ 2 * u * |ahv| ∧ |blv| ≤ 2 * u * |bhv| ∧ ahv * bhv = 0) →
      gs.foldl (fun sg grp =>
        let (s1, g1) := grp.foldl
          (fun sg0 q => gridFma M sg0.1 sg0.2 q.1 q.2.1 q.2.2.1 q.2.2.2) sg
        sumExactOrdered M s1 g1) (.finite shiftv hshift, float64Zero) =
        (.finite shiftv hshift, float64Zero) := by
    intro gs hgs
    induction gs with
    | nil => rfl
    | cons grp rest ih =>
      simp only [List.foldl_cons]
      rw [hgrp grp (fun q hq => hgs q (List.mem_flatten.mpr ⟨grp, by simp, hq⟩))]
      have hseo : sumExactOrdered M (.finite shiftv hshift) float64Zero =
          (.finite shiftv hshift, float64Zero) := by
        have ha : M.add_rn (.finite shiftv hshift) float64Zero = .finite shiftv hshift := by
          rw [M.add_rn_eq]; change roundRNVal M.rn M.rn_mem (shiftv + 0) = _
          rw [add_zero]; exact roundRNVal_eq_of_isFloat64 M hshift
        have hs : M.sub_rn (.finite shiftv hshift) (.finite shiftv hshift) = float64Zero := by
          rw [M.sub_rn_eq]; change roundRNVal M.rn M.rn_mem (shiftv + -shiftv) = _
          rw [show shiftv + -shiftv = 0 by ring]; exact roundRNVal_eq_of_isFloat64 M hz
        have hs2 : M.sub_rn float64Zero float64Zero = float64Zero := by
          rw [M.sub_rn_eq]; change roundRNVal M.rn M.rn_mem (0 + -0) = _
          rw [show (0 : ℝ) + -0 = 0 by ring]; exact roundRNVal_eq_of_isFloat64 M hz
        simp only [sumExactOrdered, ha, hs, hs2]
      rw [hseo]
      exact ih (fun q hq => hgs q (by
        rcases List.mem_flatten.mp hq with ⟨g, hg1, hg2⟩
        exact List.mem_flatten.mpr ⟨g, by simp [hg1], hg2⟩))
  unfold twoPassRun
  rw [hgrps groups hzero]
  have hs0 : M.sub_rn (.finite shiftv hshift) (.finite shiftv hshift) = float64Zero := by
    rw [M.sub_rn_eq]; change roundRNVal M.rn M.rn_mem (shiftv + -shiftv) = _
    rw [show shiftv + -shiftv = 0 by ring]; exact roundRNVal_eq_of_isFloat64 M hz
  have ha0 : M.add_rn float64Zero float64Zero = float64Zero := by
    rw [M.add_rn_eq]; change roundRNVal M.rn M.rn_mem (0 + 0) = _
    rw [add_zero]; exact roundRNVal_eq_of_isFloat64 M hz
  have hs0' : M.sub_rn float64Zero float64Zero = float64Zero := by
    rw [M.sub_rn_eq]; change roundRNVal M.rn M.rn_mem (0 + -0) = _
    rw [show (0 : ℝ) + -0 = 0 by ring]; exact roundRNVal_eq_of_isFloat64 M hz
  simp only [sumExact, hs0, ha0, hs0']

private lemma u_small_bounds :
    u ≤ (1 : ℝ) / 10 ^ 15 ∧
    (2 : ℝ) ^ (-118 : ℤ) ≤ (1 : ℝ) / 10 ^ 35 ∧
    25 * (2 : ℝ) ^ (21 : ℤ) * u < (2 : ℝ) ^ (-27 : ℤ) := by
  unfold u
  refine ⟨by norm_num, by norm_num, by norm_num⟩

private lemma gridFma_tail_step (M : ArithModel) (k : ℤ) (hk1 : -850 ≤ k) (hk2 : k ≤ 1017)
    (j : ℕ) (hj : j ≤ 7)
    (sg ahv alv bhv blv dv gv W dl : ℝ) (hsg_eq : sg = (2 : ℝ) ^ k)
    (hdv_eq : ahv * bhv + -dv = -dl) (hdl_le : |dl| ≤ 2 * u * sg)
    (hal_le : |alv| ≤ 2 * u * |ahv|) (hbl_le : |blv| ≤ 2 * u * |bhv|)
    (hW_nn : 0 ≤ W) (hWQ_lt : W + |ahv * bhv| < sg / 2)
    (hg_bd : |gv| ≤ 2 * u * sg + (j : ℝ) * (202 / 100 * u * sg) + 402 / 100 * u * W) :
    let f1 := M.rn (ahv * bhv + -dv)
    let f2 := M.rn (ahv * blv + f1)
    let f3 := M.rn (alv * bhv + f2)
    let gv' := M.rn (gv + f3)
    IsFloat64 f1 ∧ IsFloat64 f2 ∧ IsFloat64 f3 ∧ IsFloat64 gv' ∧
    |gv'| ≤ 2 * u * sg + ((j + 1 : ℕ) : ℝ) * (202 / 100 * u * sg) +
      402 / 100 * u * (W + |ahv * bhv|) ∧
    |f3 - (ahv * blv + alv * bhv + alv * blv - dl)| ≤
      601 / 100 * u ^ 2 * sg + 1001 / 100 * u ^ 2 * |ahv * bhv| + 2 * etaMin ∧
    |gv' - (gv + f3)| ≤ 2016 / 100 * u ^ 2 * sg := by
  subst hsg_eq
  set sg : ℝ := (2 : ℝ) ^ k
  set Q : ℝ := |ahv * bhv|
  have hsg_pos : 0 < sg := pow2_pos k
  have hu_pos : 0 < u := by unfold u; exact pow2_pos (-53)
  have ⟨hu_le, heta_c, _⟩ := u_small_bounds
  have heta_pos : 0 < etaMin := by unfold etaMin; exact pow2_pos (-1074)
  have heta_sg : etaMin ≤ (1 : ℝ) / 10 ^ 35 * (u ^ 2 * sg) :=
    le_trans (etaMin_le_u_sq_sg hk1) (mul_le_mul_of_nonneg_right heta_c (by positivity))
  have husg_pos : 0 < u * sg := mul_pos hu_pos hsg_pos
  have hu2sg_pos : 0 < u ^ 2 * sg := mul_pos (pow_pos hu_pos 2) hsg_pos
  have husg_le : u * sg ≤ (1 : ℝ) / 10 ^ 15 * sg :=
    mul_le_mul_of_nonneg_right hu_le hsg_pos.le
  have hu2sg_le : u ^ 2 * sg ≤ (1 : ℝ) / 10 ^ 15 * (u * sg) := by
    calc u ^ 2 * sg = u * (u * sg) := by ring
      _ ≤ (1 : ℝ) / 10 ^ 15 * (u * sg) := mul_le_mul_of_nonneg_right hu_le husg_pos.le
  have hQ_nn : 0 ≤ Q := abs_nonneg _
  have hQ_lt : Q < sg / 2 := by linarith only [hWQ_lt, hW_nn]
  have huQ_nn : 0 ≤ u * Q := mul_nonneg hu_pos.le hQ_nn
  have hu2Q_nn : 0 ≤ u ^ 2 * Q := mul_nonneg (pow_pos hu_pos 2).le hQ_nn
  have huQ_lt : u * Q ≤ u * sg / 2 := by
    have := mul_le_mul_of_nonneg_left hQ_lt.le hu_pos.le; linarith only [this]
  have hu2Q_le : u ^ 2 * Q ≤ (1 : ℝ) / 10 ^ 15 * (u * Q) := by
    calc u ^ 2 * Q = u * (u * Q) := by ring
      _ ≤ (1 : ℝ) / 10 ^ 15 * (u * Q) := mul_le_mul_of_nonneg_right hu_le huQ_nn
  have hu3sg_le : u * (u ^ 2 * sg) ≤ (1 : ℝ) / 10 ^ 15 * (u ^ 2 * sg) :=
    mul_le_mul_of_nonneg_right hu_le hu2sg_pos.le
  have hu3Q_le : u * (u ^ 2 * Q) ≤ (1 : ℝ) / 10 ^ 15 * (u ^ 2 * Q) :=
    mul_le_mul_of_nonneg_right hu_le hu2Q_nn
  have heta_usg : etaMin ≤ (1 : ℝ) / 10 ^ 35 * (u * sg) := by
    have := mul_le_mul_of_nonneg_left (show u ^ 2 * sg ≤ u * sg by linarith only [hu2sg_le, hu2sg_pos])
      (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 35)
    linarith only [heta_sg, this]
  have hj_r : (j : ℝ) ≤ 7 := by exact_mod_cast hj

  set f1 : ℝ := M.rn (ahv * bhv + -dv)
  have hf1_bd : |f1| ≤ 2 * u * sg := by
    have hmem := isFloat64_two_u_sg hk1 hk2
    have hlo : -(2 * u * sg) ≤ -dl := by linarith only [(abs_le.mp hdl_le).2]
    have hhi : -dl ≤ 2 * u * sg := by linarith only [(abs_le.mp hdl_le).1]
    have hm1 := (rnd_01 M).1.1 hlo
    have hm2 := (rnd_01 M).1.1 hhi
    rw [(rnd_01 M).1.2.2.1 _ (isFloat64Unbounded_neg hmem)] at hm1
    rw [(rnd_01 M).1.2.2.1 _ hmem] at hm2
    exact abs_le.mpr ⟨by simp only [f1, hdv_eq]; exact hm1, by simp only [f1, hdv_eq]; exact hm2⟩
  have hf1_fin : IsFloat64 f1 := ⟨M.rn_mem _, le_of_lt (lt_omegaMax_of_le_four_sg hk2
    (by linarith only [hf1_bd, husg_le, hsg_pos]))⟩
  have hf1_err : |f1 - (-dl)| ≤ 2 * u ^ 2 * sg + etaMin / 2 := by
    have h := ((rnd_01 M).2.2.2.1 (-dl)).2
    have hmax : max (u * |-dl|) (etaMin / 2) ≤ u * |-dl| + etaMin / 2 :=
      max_le (by linarith only [heta_pos]) (by linarith only [mul_nonneg hu_pos.le (abs_nonneg (-dl))])
    simp only [f1, hdv_eq]
    rw [abs_neg] at h hmax
    have hmul : u * |dl| ≤ 2 * u ^ 2 * sg := by
      calc u * |dl| ≤ u * (2 * u * sg) := mul_le_mul_of_nonneg_left hdl_le hu_pos.le
        _ = 2 * u ^ 2 * sg := by ring
    exact le_trans h (le_trans hmax (add_le_add_left hmul _))

  have hahbl : |ahv * blv| ≤ 2 * u * Q := by
    rw [abs_mul]
    calc |ahv| * |blv| ≤ |ahv| * (2 * u * |bhv|) :=
          mul_le_mul_of_nonneg_left hbl_le (abs_nonneg _)
      _ = 2 * u * |ahv * bhv| := by rw [abs_mul]; ring
  have halbh : |alv * bhv| ≤ 2 * u * Q := by
    rw [abs_mul]
    calc |alv| * |bhv| ≤ (2 * u * |ahv|) * |bhv| :=
          mul_le_mul_of_nonneg_right hal_le (abs_nonneg _)
      _ = 2 * u * |ahv * bhv| := by rw [abs_mul]; ring
  have halbl : |alv * blv| ≤ 4 * u ^ 2 * Q := by
    rw [abs_mul]
    calc |alv| * |blv| ≤ (2 * u * |ahv|) * (2 * u * |bhv|) :=
          mul_le_mul hal_le hbl_le (abs_nonneg _) (by positivity)
      _ = 4 * u ^ 2 * |ahv * bhv| := by rw [abs_mul]; ring

  set f2 : ℝ := M.rn (ahv * blv + f1)
  have harg2_bd : |ahv * blv + f1| ≤ 2 * u * sg + 2 * u * Q := by
    have htri := abs_add_le (ahv * blv) f1
    linarith only [htri, hahbl, hf1_bd]
  have hf2_err : |f2 - (ahv * blv + f1)| ≤ 2 * u ^ 2 * sg + 2 * u ^ 2 * Q + etaMin / 2 := by
    have h := ((rnd_01 M).2.2.2.1 (ahv * blv + f1)).2
    have hmax : max (u * |ahv * blv + f1|) (etaMin / 2) ≤ u * |ahv * blv + f1| + etaMin / 2 :=
      max_le (by linarith only [heta_pos])
        (by linarith only [mul_nonneg hu_pos.le (abs_nonneg (ahv * blv + f1))])
    have hmul : u * |ahv * blv + f1| ≤ 2 * u ^ 2 * sg + 2 * u ^ 2 * Q := by
      calc u * |ahv * blv + f1| ≤ u * (2 * u * sg + 2 * u * Q) :=
            mul_le_mul_of_nonneg_left harg2_bd hu_pos.le
        _ = 2 * u ^ 2 * sg + 2 * u ^ 2 * Q := by ring
    exact le_trans h (le_trans hmax (add_le_add_left hmul _))
  have hf2_bd : |f2| ≤ (1 + u) * (2 * u * sg + 2 * u * Q) + etaMin / 2 := by
    have htri := abs_add_le (f2 - (ahv * blv + f1)) (ahv * blv + f1)
    rw [show f2 - (ahv * blv + f1) + (ahv * blv + f1) = f2 by ring] at htri
    rw [show (1 + u) * (2 * u * sg + 2 * u * Q) =
      2 * u * sg + 2 * u * Q + 2 * u ^ 2 * sg + 2 * u ^ 2 * Q by ring]
    linarith only [htri, hf2_err, harg2_bd]
  have hf2_fin : IsFloat64 f2 := ⟨M.rn_mem _, le_of_lt (lt_omegaMax_of_le_four_sg hk2 (by
    rw [show (1 + u) * (2 * u * sg + 2 * u * Q) =
      2 * u * sg + 2 * u * Q + 2 * u ^ 2 * sg + 2 * u ^ 2 * Q by ring] at hf2_bd
    linarith only [hf2_bd, huQ_lt, hu2sg_le, hu2Q_le, heta_usg, husg_le, hsg_pos, huQ_nn]))⟩

  set f3 : ℝ := M.rn (alv * bhv + f2)
  have harg3_bd : |alv * bhv + f2| ≤ (1 + u) * (2 * u * sg + 4 * u * Q) + etaMin / 2 := by
    have htri := abs_add_le (alv * bhv) f2
    rw [show (1 + u) * (2 * u * sg + 2 * u * Q) =
      2 * u * sg + 2 * u * Q + 2 * u ^ 2 * sg + 2 * u ^ 2 * Q by ring] at hf2_bd
    rw [show (1 + u) * (2 * u * sg + 4 * u * Q) =
      2 * u * sg + 4 * u * Q + 2 * u ^ 2 * sg + 4 * u ^ 2 * Q by ring]
    linarith only [htri, halbh, hf2_bd, hu2Q_nn]
  have hf3_err : |f3 - (alv * bhv + f2)| ≤
      (1 + u) * (2 * u ^ 2 * sg + 4 * u ^ 2 * Q) + etaMin := by
    have h := ((rnd_01 M).2.2.2.1 (alv * bhv + f2)).2
    have hmax : max (u * |alv * bhv + f2|) (etaMin / 2) ≤ u * |alv * bhv + f2| + etaMin / 2 :=
      max_le (by linarith only [heta_pos])
        (by linarith only [mul_nonneg hu_pos.le (abs_nonneg (alv * bhv + f2))])
    have hmul : u * |alv * bhv + f2| ≤
        (1 + u) * (2 * u ^ 2 * sg + 4 * u ^ 2 * Q) + u * (etaMin / 2) := by
      calc u * |alv * bhv + f2| ≤ u * ((1 + u) * (2 * u * sg + 4 * u * Q) + etaMin / 2) :=
            mul_le_mul_of_nonneg_left harg3_bd hu_pos.le
        _ = (1 + u) * (2 * u ^ 2 * sg + 4 * u ^ 2 * Q) + u * (etaMin / 2) := by ring
    have hue : u * (etaMin / 2) ≤ etaMin / 2 :=
      mul_le_of_le_one_left (by linarith only [heta_pos]) (by linarith only [hu_le])
    linarith only [h, hmax, hmul, hue]
  have hf3_bd : |f3| ≤ 201 / 100 * u * sg + 401 / 100 * u * Q := by
    have htri := abs_add_le (f3 - (alv * bhv + f2)) (alv * bhv + f2)
    rw [show f3 - (alv * bhv + f2) + (alv * bhv + f2) = f3 by ring] at htri
    have he1 : (1 + u) * (2 * u ^ 2 * sg + 4 * u ^ 2 * Q) =
        2 * u ^ 2 * sg + 4 * u ^ 2 * Q + 2 * (u * (u ^ 2 * sg)) + 4 * (u * (u ^ 2 * Q)) := by ring
    have he2 : (1 + u) * (2 * u * sg + 4 * u * Q) =
        2 * u * sg + 4 * u * Q + 2 * u ^ 2 * sg + 4 * u ^ 2 * Q := by ring
    rw [he1] at hf3_err
    rw [he2] at harg3_bd
    have hs1 : 4 * (u ^ 2 * sg) + 2 * (u * (u ^ 2 * sg)) + 3 / 2 * etaMin ≤ 1 / 100 * (u * sg) := by
      linarith only [hu2sg_le, hu3sg_le, heta_usg, husg_pos]
    have hs2 : 8 * (u ^ 2 * Q) + 4 * (u * (u ^ 2 * Q)) ≤ 1 / 100 * (u * Q) := by
      linarith only [hu2Q_le, hu3Q_le, huQ_nn]
    linarith only [htri, hf3_err, harg3_bd, hs1, hs2]
  have hf3_fin : IsFloat64 f3 := ⟨M.rn_mem _, le_of_lt (lt_omegaMax_of_le_four_sg hk2
    (by linarith only [hf3_bd, huQ_lt, husg_le, hsg_pos]))⟩
  have hf3_tot_err : |f3 - (ahv * blv + alv * bhv + alv * blv - dl)| ≤
      601 / 100 * u ^ 2 * sg + 1001 / 100 * u ^ 2 * Q + 2 * etaMin := by
    have htri1 := abs_add_le (f3 - (alv * bhv + f2)) (f2 - (ahv * blv + f1))
    have htri2 := abs_add_le (f3 - (alv * bhv + f2) + (f2 - (ahv * blv + f1))) (f1 - (-dl))
    have htri3 := abs_add_le
      (f3 - (alv * bhv + f2) + (f2 - (ahv * blv + f1)) + (f1 - (-dl))) (-(alv * blv))
    have heq : f3 - (alv * bhv + f2) + (f2 - (ahv * blv + f1)) + (f1 - (-dl)) + -(alv * blv) =
        f3 - (ahv * blv + alv * bhv + alv * blv - dl) := by ring
    rw [heq, abs_neg] at htri3
    have he1 : (1 + u) * (2 * u ^ 2 * sg + 4 * u ^ 2 * Q) =
        2 * u ^ 2 * sg + 4 * u ^ 2 * Q + 2 * (u * (u ^ 2 * sg)) + 4 * (u * (u ^ 2 * Q)) := by ring
    rw [he1] at hf3_err
    linarith only [htri1, htri2, htri3, hf3_err, hf2_err, hf1_err, halbl, hu3sg_le, hu3Q_le,
      hu2sg_pos, hu2Q_nn]

  have huWQ_lt : u * W + u * Q ≤ u * sg / 2 := by
    have := mul_le_mul_of_nonneg_left (show W + Q ≤ sg / 2 by linarith only [hWQ_lt]) hu_pos.le
    rw [mul_add] at this
    linarith only [this]
  set gv' : ℝ := M.rn (gv + f3)
  have hgf3_bd : |gv + f3| ≤ 2016 / 100 * u * sg := by
    have htri := abs_add_le gv f3
    have hj_usg : (j : ℝ) * (202 / 100 * u * sg) ≤ 7 * (202 / 100 * u * sg) :=
      mul_le_mul_of_nonneg_right hj_r (by linarith only [husg_pos])
    linarith only [htri, hg_bd, hf3_bd, hj_usg, huWQ_lt, husg_pos, huQ_nn]
  have hgf3_err : |gv' - (gv + f3)| ≤ 2016 / 100 * u ^ 2 * sg := by
    have h := ((rnd_01 M).2.2.2.1 (gv + f3)).2
    have h1 : u * |gv + f3| ≤ 2016 / 100 * u ^ 2 * sg := by
      calc u * |gv + f3| ≤ u * (2016 / 100 * u * sg) :=
            mul_le_mul_of_nonneg_left hgf3_bd hu_pos.le
        _ = 2016 / 100 * u ^ 2 * sg := by ring
    have h2 : etaMin / 2 ≤ 2016 / 100 * u ^ 2 * sg := by linarith only [heta_sg, hu2sg_pos]
    exact le_trans h (max_le h1 h2)
  have hgv'_bd : |gv'| ≤ 2 * u * sg + ((j + 1 : ℕ) : ℝ) * (202 / 100 * u * sg) +
      402 / 100 * u * (W + Q) := by
    have htri1 := abs_add_le (gv' - (gv + f3)) (gv + f3)
    rw [show gv' - (gv + f3) + (gv + f3) = gv' by ring] at htri1
    have htri2 := abs_add_le gv f3
    have hWQ_mul : 402 / 100 * u * (W + Q) = 402 / 100 * (u * W + u * Q) := by ring
    rw [hWQ_mul]
    push_cast
    linarith only [htri1, htri2, hgf3_err, hg_bd, hf3_bd, hu2sg_le, huQ_nn, husg_pos]
  have hgv'_fin : IsFloat64 gv' := ⟨M.rn_mem _, le_of_lt (lt_omegaMax_of_le_four_sg hk2 (by
    have hj1 : ((j + 1 : ℕ) : ℝ) ≤ 8 := by exact_mod_cast (by omega : j + 1 ≤ 8)
    have hj1_usg : ((j + 1 : ℕ) : ℝ) * (202 / 100 * u * sg) ≤ 8 * (202 / 100 * u * sg) :=
      mul_le_mul_of_nonneg_right hj1 (by linarith only [husg_pos])
    have hWQ_mul : 402 / 100 * u * (W + Q) = 402 / 100 * (u * W + u * Q) := by ring
    rw [hWQ_mul] at hgv'_bd
    linarith only [hgv'_bd, hj1_usg, huWQ_lt, husg_le, hsg_pos]))⟩
  exact ⟨hf1_fin, hf2_fin, hf3_fin, hgv'_fin, hgv'_bd, hf3_tot_err, hgf3_err⟩

private lemma gridFma_step (M : ArithModel) (k : ℤ) (hk1 : -850 ≤ k) (hk2 : k ≤ 1017)
    (count0 j : ℕ) (hcnt : count0 + j + 1 < 2 ^ 21) (hj : j ≤ 7)
    (Mval : ℝ) (hMlt : Mval < (2 : ℝ) ^ k / 2)
    (sv : ℝ) (hsv : IsFloat64 sv) (gv : ℝ) (hgv : IsFloat64 gv)
    (psum0 epartial W0 W err0 : ℝ)
    (hsm : ∃ m : ℤ, sv = (m : ℝ) * (u * (2 : ℝ) ^ k))
    (hs_trk : |sv - (3 / 2 : ℝ) * (2 : ℝ) ^ k - psum0| ≤
      (25 * (count0 : ℝ) + 2 * (j : ℝ)) * u * (2 : ℝ) ^ k)
    (hg_bd : |gv| ≤ 2 * u * (2 : ℝ) ^ k + (j : ℝ) * (202 / 100 * u * (2 : ℝ) ^ k) +
      402 / 100 * u * W)
    (herr : |sv + gv - (3 / 2 : ℝ) * (2 : ℝ) ^ k - epartial| ≤
      err0 + 2617 / 100 * (j : ℝ) * u ^ 2 * (2 : ℝ) ^ k + 1001 / 100 * u ^ 2 * W +
        2 * (j : ℝ) * etaMin)
    (ahv : ℝ) (hah : IsFloat64 ahv) (alv : ℝ) (hal : IsFloat64 alv)
    (bhv : ℝ) (hbh : IsFloat64 bhv) (blv : ℝ) (hbl : IsFloat64 blv)
    (hal_le : |alv| ≤ 2 * u * |ahv|) (hbl_le : |blv| ≤ 2 * u * |bhv|)
    (hW0_nn : 0 ≤ W0) (hW_nn : 0 ≤ W)
    (hpart_le : |psum0| ≤ W0 + W)
    (hWQ_le : W0 + W + |ahv * bhv| ≤ Mval) :
    let sg := (2 : ℝ) ^ k
    let p := gridFma M (.finite sv hsv) (.finite gv hgv)
      (.finite ahv hah) (.finite alv hal) (.finite bhv hbh) (.finite blv hbl)
    ∃ (sv' : ℝ) (hsv' : IsFloat64 sv') (gv' : ℝ) (hgv' : IsFloat64 gv'),
      p = (.finite sv' hsv', .finite gv' hgv') ∧
      (∃ m : ℤ, sv' = (m : ℝ) * (u * sg)) ∧
      |sv' - (3 / 2 : ℝ) * sg - (psum0 + ahv * bhv)| ≤
        (25 * (count0 : ℝ) + 2 * ((j + 1 : ℕ) : ℝ)) * u * sg ∧
      |gv'| ≤ 2 * u * sg + ((j + 1 : ℕ) : ℝ) * (202 / 100 * u * sg) +
        402 / 100 * u * (W + |ahv * bhv|) ∧
      |sv' + gv' - (3 / 2 : ℝ) * sg - (epartial + (ahv + alv) * (bhv + blv))| ≤
        err0 + 2617 / 100 * ((j + 1 : ℕ) : ℝ) * u ^ 2 * sg +
          1001 / 100 * u ^ 2 * (W + |ahv * bhv|) + 2 * ((j + 1 : ℕ) : ℝ) * etaMin := by
  set sg : ℝ := (2 : ℝ) ^ k
  set Q : ℝ := |ahv * bhv|
  have hsg_pos : 0 < sg := pow2_pos k
  have hu_pos : 0 < u := by unfold u; exact pow2_pos (-53)
  have ⟨hu_le, heta_c, h25_lt⟩ := u_small_bounds
  have heta_pos : 0 < etaMin := by unfold etaMin; exact pow2_pos (-1074)
  have heta_le : etaMin ≤ (2 : ℝ) ^ (-118 : ℤ) * (u ^ 2 * sg) := etaMin_le_u_sq_sg hk1
  have heta_sg : etaMin ≤ (1 : ℝ) / 10 ^ 35 * (u ^ 2 * sg) :=
    le_trans heta_le (mul_le_mul_of_nonneg_right heta_c (by positivity))
  have hQ_nn : 0 ≤ Q := abs_nonneg _
  have hWQ_le' : W + Q ≤ Mval := by linarith
  have hQ_lt : Q < sg / 2 := by linarith
  have hpart_add_le : |psum0 + ahv * bhv| ≤ Mval := by
    have := abs_add_le psum0 (ahv * bhv)
    linarith [hpart_le, hWQ_le]
  have husg_pos : 0 < u * sg := mul_pos hu_pos hsg_pos
  have hu2sg_pos : 0 < u ^ 2 * sg := mul_pos (pow_pos hu_pos 2) hsg_pos
  have husg_le : u * sg ≤ (1 : ℝ) / 10 ^ 15 * sg :=
    mul_le_mul_of_nonneg_right hu_le hsg_pos.le
  have hu2sg_le : u ^ 2 * sg ≤ (1 : ℝ) / 10 ^ 15 * (u * sg) := by
    calc u ^ 2 * sg = u * (u * sg) := by ring
      _ ≤ (1 : ℝ) / 10 ^ 15 * (u * sg) := mul_le_mul_of_nonneg_right hu_le husg_pos.le
  set p27 : ℝ := (2 : ℝ) ^ (-27 : ℤ)
  have h25_lt' : 25 * (2 : ℝ) ^ (21 : ℤ) * u < p27 := h25_lt
  have hcnt_r : ((count0 : ℝ) + (j : ℝ) + 1) < (2 : ℝ) ^ (21 : ℤ) := by
    have hnat : ((count0 + j + 1 : ℕ) : ℝ) < ((2 ^ 21 : ℕ) : ℝ) := by exact_mod_cast hcnt
    have hpow : ((2 ^ 21 : ℕ) : ℝ) = (2 : ℝ) ^ (21 : ℤ) := by norm_num
    rw [hpow] at hnat
    push_cast at hnat
    exact hnat
  have hj_r : (j : ℝ) ≤ 7 := by exact_mod_cast hj
  have htrack_p : |sv + ahv * bhv - (3 / 2 : ℝ) * sg - (psum0 + ahv * bhv)| ≤
      (25 * (count0 : ℝ) + 2 * (j : ℝ)) * u * sg := by
    have : sv + ahv * bhv - (3 / 2 : ℝ) * sg - (psum0 + ahv * bhv) =
        sv - (3 / 2 : ℝ) * sg - psum0 := by ring
    rwa [this]
  have hpow27_half : p27 ≤ (1 : ℝ) / 2 := by simp only [p27]; norm_num
  have h27sg : p27 * sg ≤ sg / 2 := by
    calc p27 * sg ≤ (1 / 2) * sg := mul_le_mul_of_nonneg_right hpow27_half hsg_pos.le
      _ = sg / 2 := by ring
  have hsv_add_abs : |ahv * bhv + sv| ≤ 4 * sg := by
    have h1a : 25 * (count0 : ℝ) + 2 * (j : ℝ) ≤ 25 * (2 : ℝ) ^ (21 : ℤ) := by linarith
    have h1b : (25 * (count0 : ℝ) + 2 * (j : ℝ)) * u < p27 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1a hu_pos.le) h25_lt'
    have h1 : (25 * (count0 : ℝ) + 2 * (j : ℝ)) * u * sg < p27 * sg :=
      mul_lt_mul_of_pos_right h1b hsg_pos
    have h2 : |ahv * bhv + sv - (3 / 2 : ℝ) * sg| ≤ p27 * sg + sg / 2 := by
      have htri := abs_add_le (sv + ahv * bhv - (3 / 2 : ℝ) * sg - (psum0 + ahv * bhv)) (psum0 + ahv * bhv)
      rw [show (sv + ahv * bhv - (3 / 2 : ℝ) * sg - (psum0 + ahv * bhv)) + (psum0 + ahv * bhv) =
        ahv * bhv + sv - (3 / 2 : ℝ) * sg by ring] at htri
      exact le_trans htri (add_le_add (le_trans htrack_p h1.le) (le_trans hpart_add_le hMlt.le))
    have htri2 := abs_add_le (ahv * bhv + sv - (3 / 2 : ℝ) * sg) ((3 / 2 : ℝ) * sg)
    rw [show ahv * bhv + sv - (3 / 2 : ℝ) * sg + (3 / 2 : ℝ) * sg = ahv * bhv + sv by ring,
      abs_of_pos (by positivity : 0 < (3 / 2 : ℝ) * sg)] at htri2
    linarith [htri2, h2, h27sg, hsg_pos]

  set tv : ℝ := M.rn (ahv * bhv + sv)
  set dl : ℝ := tv - sv - ahv * bhv
  have hdl_le : |dl| ≤ 2 * u * sg := by
    have h := (rnd_01 M).2.2.1 (k + 1) (ahv * bhv + sv) (by omega) (by
      have : (2 : ℝ) ^ (k + 1 + 1) = 4 * sg := by
        calc (2 : ℝ) ^ (k + 1 + 1) = (2 : ℝ) ^ (2 : ℤ) * (2 : ℝ) ^ k := by
              rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring_nf
          _ = 4 * sg := by change (2 : ℝ) ^ (2 : ℤ) * sg = 4 * sg; norm_num
      rwa [this])
    have h2 : u * (2 : ℝ) ^ (k + 1) = 2 * u * sg := by
      calc u * (2 : ℝ) ^ (k + 1) = u * ((2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ k) := by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring_nf
        _ = 2 * u * sg := by rw [zpow_one]; change u * (2 * sg) = 2 * u * sg; ring
    have heq : dl = M.rn (ahv * bhv + sv) - (ahv * bhv + sv) := by simp only [dl, tv]; ring
    rw [heq]; linarith
  have ht_trk : |tv - (3 / 2 : ℝ) * sg - (psum0 + ahv * bhv)| ≤
      (25 * (count0 : ℝ) + 2 * ((j + 1 : ℕ) : ℝ)) * u * sg := by
    have htri := abs_add_le (sv + ahv * bhv - (3 / 2 : ℝ) * sg - (psum0 + ahv * bhv)) dl
    have heq : (sv + ahv * bhv - (3 / 2 : ℝ) * sg - (psum0 + ahv * bhv)) + dl =
        tv - (3 / 2 : ℝ) * sg - (psum0 + ahv * bhv) := by simp only [dl]; ring
    rw [heq] at htri
    push_cast
    linarith [htrack_p, hdl_le]
  have ht_small : |tv - (3 / 2 : ℝ) * sg - (psum0 + ahv * bhv)| < p27 * sg := by
    have h1a : 25 * (count0 : ℝ) + 2 * ((j + 1 : ℕ) : ℝ) ≤ 25 * (2 : ℝ) ^ (21 : ℤ) := by
      push_cast; linarith
    have h1b : (25 * (count0 : ℝ) + 2 * ((j + 1 : ℕ) : ℝ)) * u < p27 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1a hu_pos.le) h25_lt'
    exact lt_of_le_of_lt ht_trk (mul_lt_mul_of_pos_right h1b hsg_pos)
  have ht_bounds : (1 - p27) * sg ≤ tv ∧ tv ≤ (2 + p27) * sg := by
    have hab : |tv - (3 / 2 : ℝ) * sg| < p27 * sg + sg / 2 := by
      have htri := abs_add_le (tv - (3 / 2 : ℝ) * sg - (psum0 + ahv * bhv)) (psum0 + ahv * bhv)
      rw [show tv - (3 / 2 : ℝ) * sg - (psum0 + ahv * bhv) + (psum0 + ahv * bhv) =
        tv - (3 / 2 : ℝ) * sg by ring] at htri
      exact lt_of_le_of_lt htri (add_lt_add ht_small (lt_of_le_of_lt hpart_add_le hMlt))
    have ⟨hlo, hhi⟩ := abs_lt.mp hab
    constructor
    · calc (1 - p27) * sg = 3 / 2 * sg + -(p27 * sg + sg / 2) := by ring
        _ ≤ 3 / 2 * sg + (tv - 3 / 2 * sg) := add_le_add_right hlo.le _
        _ = tv := by ring
    · calc tv = 3 / 2 * sg + (tv - 3 / 2 * sg) := by ring
        _ ≤ 3 / 2 * sg + (p27 * sg + sg / 2) := add_le_add_right hhi.le _
        _ = (2 + p27) * sg := by ring
  have ht_ge_half_val : sg / 2 ≤ tv :=
    calc sg / 2 = sg - sg / 2 := by ring
      _ ≤ sg - p27 * sg := sub_le_sub_left h27sg sg
      _ = (1 - p27) * sg := by ring
      _ ≤ tv := ht_bounds.1
  have ht_fin_bd : |tv| ≤ 4 * sg := by
    rw [abs_of_pos (lt_of_lt_of_le (by linarith [hsg_pos]) ht_ge_half_val)]
    calc tv ≤ (2 + p27) * sg := ht_bounds.2
      _ = 2 * sg + p27 * sg := by ring
      _ ≤ 2 * sg + sg / 2 := add_le_add_right h27sg _
      _ ≤ 4 * sg := by linarith [hsg_pos]
  have htv : IsFloat64 tv := ⟨M.rn_mem _, le_of_lt (lt_omegaMax_of_le_four_sg hk2 ht_fin_bd)⟩
  have htm : ∃ m : ℤ, tv = (m : ℝ) * (u * sg) :=
    isMultiple_u_sg_of_ge htv.1 (by
      have ht_ge_half : sg / 2 ≤ |tv| := by
        rw [abs_of_pos (by linarith [ht_ge_half_val, hsg_pos])]
        exact ht_ge_half_val
      have : (2 : ℝ) ^ (k - 1) = sg / 2 := by
        simp only [sg]; rw [show k - 1 = k + (-1) by ring, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        norm_num; ring
      rwa [this])

  have hd_val : IsFloat64 (tv - sv) := by
    rcases htm with ⟨mt, hmt⟩
    rcases hsm with ⟨ms, hms⟩
    have hdiff : tv - sv = ((mt - ms : ℤ) : ℝ) * (2 : ℝ) ^ (k - 53) := by
      rw [hmt, hms]
      have husg : u * sg = (2 : ℝ) ^ (k - 53) := by
        unfold u; simp only [sg]; rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring_nf
      rw [husg]; push_cast; ring
    have hd_abs : |tv - sv| ≤ sg := by
      have : tv - sv = dl + ahv * bhv := by simp only [dl]; ring
      rw [this]
      have := abs_add_le dl (ahv * bhv)
      linarith [hdl_le, hQ_lt, husg_le, hsg_pos]
    have hpow_eq : (2 : ℝ) ^ ((k - 53) + 53) = sg := by
      simp only [sg]; ring_nf
    refine ⟨?_, le_of_lt (lt_omegaMax_of_le_four_sg hk2 (by linarith))⟩
    rw [hdiff]
    exact (rnd_01 M).2.1 (k - 53) (mt - ms) (by omega) (by rw [← hdiff, hpow_eq]; exact hd_abs)

  have hdv_eq : ahv * bhv + -(tv - sv) = -dl := by simp only [dl]; ring
  have htail := gridFma_tail_step M k hk1 hk2 j hj sg ahv alv bhv blv (tv - sv) gv W dl
    rfl hdv_eq hdl_le hal_le hbl_le hW_nn (by linarith only [hWQ_le', hMlt]) hg_bd
  rcases htail with ⟨hf1_fin, hf2_fin, hf3_fin, hgv'_fin, hgv'_bd, hf3_tot_err, hgf3_err⟩
  set f1 : ℝ := M.rn (ahv * bhv + -(tv - sv))
  set f2 : ℝ := M.rn (ahv * blv + f1)
  set f3 : ℝ := M.rn (alv * bhv + f2)
  set gv' : ℝ := M.rn (gv + f3)

  refine ⟨tv, htv, gv', hgv'_fin, ?_, htm, ht_trk, hgv'_bd, ?_⟩
  · have ht_op : M.fma_rn (.finite ahv hah) (.finite bhv hbh) (.finite sv hsv) = .finite tv htv := by
      rw [M.fma_rn_eq]; exact roundRNVal_eq_finite M htv.2
    have hd_op : M.sub_rn (.finite tv htv) (.finite sv hsv) = .finite (tv - sv) hd_val := by
      rw [M.sub_rn_eq]; change roundRNVal M.rn M.rn_mem (tv + -sv) = _
      rw [show tv + -sv = tv - sv by ring]
      exact roundRNVal_eq_of_isFloat64 M hd_val
    have hf1_op : M.fma_rn (.finite ahv hah) (.finite bhv hbh)
        (.finite (-(tv - sv)) (isFloat64_neg' hd_val)) = .finite f1 hf1_fin := by
      rw [M.fma_rn_eq]; exact roundRNVal_eq_finite M hf1_fin.2
    have hf2_op : M.fma_rn (.finite ahv hah) (.finite blv hbl) (.finite f1 hf1_fin) =
        .finite f2 hf2_fin := by
      rw [M.fma_rn_eq]; exact roundRNVal_eq_finite M hf2_fin.2
    have hf3_op : M.fma_rn (.finite alv hal) (.finite bhv hbh) (.finite f2 hf2_fin) =
        .finite f3 hf3_fin := by
      rw [M.fma_rn_eq]; exact roundRNVal_eq_finite M hf3_fin.2
    have hg_op : M.add_rn (.finite gv hgv) (.finite f3 hf3_fin) = .finite gv' hgv'_fin := by
      rw [M.add_rn_eq]; exact roundRNVal_eq_finite M hgv'_fin.2
    simp only [gridFma, ht_op, hd_op, Float64Val.neg, hf1_op, hf2_op, hf3_op, hg_op]
  · have heq : tv + gv' - (3 / 2 : ℝ) * sg - (epartial + (ahv + alv) * (bhv + blv)) =
        (sv + gv - (3 / 2 : ℝ) * sg - epartial) +
        (f3 - (ahv * blv + alv * bhv + alv * blv - dl)) +
        (gv' - (gv + f3)) := by
      simp only [dl]; ring
    rw [heq]
    have htri1 := abs_add_le
      ((sv + gv - (3 / 2 : ℝ) * sg - epartial) +
        (f3 - (ahv * blv + alv * bhv + alv * blv - dl)))
      (gv' - (gv + f3))
    have htri2 := abs_add_le
      (sv + gv - (3 / 2 : ℝ) * sg - epartial)
      (f3 - (ahv * blv + alv * bhv + alv * blv - dl))
    push_cast
    linarith [htri1, htri2, herr, hf3_tot_err, hgf3_err]

private lemma group_fold_ind (M : ArithModel) (k : ℤ) (hk1 : -850 ≤ k) (hk2 : k ≤ 1017)
    (count0 : ℕ) (Mval : ℝ) (hMlt : Mval < (2 : ℝ) ^ k / 2)
    (err0 W0 : ℝ) (hW0_nn : 0 ≤ W0)
    (grp : List (Float64Val × Float64Val × Float64Val × Float64Val))
    (j : ℕ) (hcnt : count0 + j + grp.length < 2 ^ 21) (hjlen : j + grp.length ≤ 8)
    (sv : ℝ) (hsv : IsFloat64 sv) (gv : ℝ) (hgv : IsFloat64 gv)
    (psum0 epartial W : ℝ) (hW_nn : 0 ≤ W) (hpart_le : |psum0| ≤ W0 + W)
    (hsm : ∃ m : ℤ, sv = (m : ℝ) * (u * (2 : ℝ) ^ k))
    (hs_trk : |sv - (3 / 2 : ℝ) * (2 : ℝ) ^ k - psum0| ≤
      (25 * (count0 : ℝ) + 2 * (j : ℝ)) * u * (2 : ℝ) ^ k)
    (hg_bd : |gv| ≤ 2 * u * (2 : ℝ) ^ k + (j : ℝ) * (202 / 100 * u * (2 : ℝ) ^ k) +
      402 / 100 * u * W)
    (herr : |sv + gv - (3 / 2 : ℝ) * (2 : ℝ) ^ k - epartial| ≤
      err0 + 2617 / 100 * (j : ℝ) * u ^ 2 * (2 : ℝ) ^ k + 1001 / 100 * u ^ 2 * W +
        2 * (j : ℝ) * etaMin)
    (hwords : ∀ q ∈ grp, ∃ ahv hah alv hal bhv hbh blv hbl,
      q = (.finite ahv hah, .finite alv hal, .finite bhv hbh, .finite blv hbl) ∧
      |alv| ≤ 2 * u * |ahv| ∧ |blv| ≤ 2 * u * |bhv|)
    (hWQ : W0 + W + (grp.map (fun q => |q.1.val * q.2.2.1.val|)).sum ≤ Mval) :
    let sg := (2 : ℝ) ^ k
    let p := grp.foldl (fun sg0 q => gridFma M sg0.1 sg0.2 q.1 q.2.1 q.2.2.1 q.2.2.2)
      (.finite sv hsv, .finite gv hgv)
    let psum := (grp.map (fun q => q.1.val * q.2.2.1.val)).sum
    let esum := (grp.map (fun q => (q.1.val + q.2.1.val) * (q.2.2.1.val + q.2.2.2.val))).sum
    let qsum := (grp.map (fun q => |q.1.val * q.2.2.1.val|)).sum
    ∃ (sv' : ℝ) (hsv' : IsFloat64 sv') (gv' : ℝ) (hgv' : IsFloat64 gv'),
      p = (.finite sv' hsv', .finite gv' hgv') ∧
      (∃ m : ℤ, sv' = (m : ℝ) * (u * sg)) ∧
      |sv' - (3 / 2 : ℝ) * sg - (psum0 + psum)| ≤
        (25 * (count0 : ℝ) + 2 * ((j + grp.length : ℕ) : ℝ)) * u * sg ∧
      |gv'| ≤ 2 * u * sg + ((j + grp.length : ℕ) : ℝ) * (202 / 100 * u * sg) +
        402 / 100 * u * (W + qsum) ∧
      |sv' + gv' - (3 / 2 : ℝ) * sg - (epartial + esum)| ≤
        err0 + 2617 / 100 * ((j + grp.length : ℕ) : ℝ) * u ^ 2 * sg +
          1001 / 100 * u ^ 2 * (W + qsum) + 2 * ((j + grp.length : ℕ) : ℝ) * etaMin := by
  induction grp generalizing j sv hsv gv hgv psum0 epartial W with
  | nil =>
    exact ⟨sv, hsv, gv, hgv, rfl, hsm, by simpa using hs_trk, by simpa using hg_bd,
      by simpa using herr⟩
  | cons q qs ih =>
    rcases hwords q (by simp) with ⟨ahv, hah, alv, hal, bhv, hbh, blv, hbl, hq, hal_le, hbl_le⟩
    subst hq
    have hqsum_nn : 0 ≤ (qs.map (fun q => |q.1.val * q.2.2.1.val|)).sum :=
      List.sum_nonneg (fun r hr => by
        rcases List.mem_map.mp hr with ⟨x, _, rfl⟩; exact abs_nonneg _)
    have hWQ1 : W0 + W + |ahv * bhv| ≤ Mval := by
      simp only [List.map_cons, List.sum_cons] at hWQ
      change W0 + W + (|ahv * bhv| + (qs.map (fun q => |q.1.val * q.2.2.1.val|)).sum) ≤ Mval at hWQ
      linarith
    have hstep := gridFma_step M k hk1 hk2 count0 j (by simp at hcnt; omega)
      (by simp at hjlen; omega) Mval hMlt sv hsv gv hgv psum0 epartial W0 W err0
      hsm hs_trk hg_bd herr
      ahv hah alv hal bhv hbh blv hbl hal_le hbl_le hW0_nn hW_nn hpart_le hWQ1
    rcases hstep with ⟨sv1, hsv1, gv1, hgv1, hpeq, hsm1, hs1_trk, hg1_bd, herr1⟩
    simp only [List.foldl_cons]
    rw [hpeq]
    have hpart1 : |psum0 + ahv * bhv| ≤ W0 + (W + |ahv * bhv|) := by
      have := abs_add_le psum0 (ahv * bhv); linarith
    have hih := ih (j + 1) (by simp at hcnt; omega) (by simp at hjlen; omega)
      sv1 hsv1 gv1 hgv1 (psum0 + ahv * bhv) (epartial + (ahv + alv) * (bhv + blv))
      (W + |ahv * bhv|) (by positivity) hpart1 hsm1 hs1_trk hg1_bd herr1
      (fun r hr => hwords r (by simp [hr]))
      (by
        simp only [List.map_cons, List.sum_cons] at hWQ
        change W0 + W + (|ahv * bhv| + (qs.map (fun q => |q.1.val * q.2.2.1.val|)).sum) ≤ Mval at hWQ
        linarith)
    rcases hih with ⟨sv', hsv', gv', hgv', hpeq', hsm', hs'_trk, hg'_bd, herr'⟩
    refine ⟨sv', hsv', gv', hgv', hpeq', hsm', ?_, ?_, ?_⟩
    · have hlen : j + 1 + qs.length = j + (qs.length + 1) := by omega
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      change |sv' - 3 / 2 * 2 ^ k - (psum0 + (ahv * bhv + (qs.map (fun q => q.1.val * q.2.2.1.val)).sum))| ≤ _
      rw [← hlen, ← add_assoc psum0]
      exact hs'_trk
    · have hlen : j + 1 + qs.length = j + (qs.length + 1) := by omega
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      change |gv'| ≤ 2 * u * 2 ^ k + ↑(j + (qs.length + 1)) * (202 / 100 * u * 2 ^ k) +
        402 / 100 * u * (W + (|ahv * bhv| + (qs.map (fun q => |q.1.val * q.2.2.1.val|)).sum))
      rw [← hlen, ← add_assoc W]
      exact hg'_bd
    · have hlen : j + 1 + qs.length = j + (qs.length + 1) := by omega
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      change |sv' + gv' - 3 / 2 * 2 ^ k -
        (epartial + ((ahv + alv) * (bhv + blv) +
          (qs.map (fun q => (q.1.val + q.2.1.val) * (q.2.2.1.val + q.2.2.2.val))).sum))| ≤
        err0 + 2617 / 100 * ↑(j + (qs.length + 1)) * u ^ 2 * 2 ^ k +
        1001 / 100 * u ^ 2 * (W + (|ahv * bhv| + (qs.map (fun q => |q.1.val * q.2.2.1.val|)).sum)) +
        2 * ↑(j + (qs.length + 1)) * etaMin
      rw [← hlen, ← add_assoc epartial, ← add_assoc W]
      exact herr'

private lemma group_step (M : ArithModel) (k : ℤ) (hk1 : -850 ≤ k) (hk2 : k ≤ 1017)
    (count0 : ℕ) (Mval : ℝ) (hMlt : Mval < (2 : ℝ) ^ k / 2)
    (grp : List (Float64Val × Float64Val × Float64Val × Float64Val))
    (hg1 : 1 ≤ grp.length) (hg8 : grp.length ≤ 8) (hcnt : count0 + grp.length < 2 ^ 21)
    (sv : ℝ) (hsv : IsFloat64 sv) (gv : ℝ) (hgv : IsFloat64 gv)
    (psum0 epartial W0 : ℝ) (hW0_nn : 0 ≤ W0) (hpart_le : |psum0| ≤ W0)
    (hsm : ∃ m : ℤ, sv = (m : ℝ) * (u * (2 : ℝ) ^ k))
    (hs_trk : |sv - (3 / 2 : ℝ) * (2 : ℝ) ^ k - psum0| ≤ 25 * (count0 : ℝ) * u * (2 : ℝ) ^ k)
    (hg_bd : |gv| ≤ 2 * u * (2 : ℝ) ^ k)
    (herr : |sv + gv - (3 / 2 : ℝ) * (2 : ℝ) ^ k - epartial| ≤
      2617 / 100 * (count0 : ℝ) * u ^ 2 * (2 : ℝ) ^ k + 1001 / 100 * u ^ 2 * W0 +
        2 * (count0 : ℝ) * etaMin)
    (hwords : ∀ q ∈ grp, ∃ ahv hah alv hal bhv hbh blv hbl,
      q = (.finite ahv hah, .finite alv hal, .finite bhv hbh, .finite blv hbl) ∧
      |alv| ≤ 2 * u * |ahv| ∧ |blv| ≤ 2 * u * |bhv|)
    (hWQ : W0 + (grp.map (fun q => |q.1.val * q.2.2.1.val|)).sum ≤ Mval) :
    let sg := (2 : ℝ) ^ k
    let (s1, g1) := grp.foldl
      (fun sg0 q => gridFma M sg0.1 sg0.2 q.1 q.2.1 q.2.2.1 q.2.2.2)
      (.finite sv hsv, .finite gv hgv)
    let p := sumExactOrdered M s1 g1
    let psum := (grp.map (fun q => q.1.val * q.2.2.1.val)).sum
    let esum := (grp.map (fun q => (q.1.val + q.2.1.val) * (q.2.2.1.val + q.2.2.2.val))).sum
    let qsum := (grp.map (fun q => |q.1.val * q.2.2.1.val|)).sum
    ∃ (sv' : ℝ) (hsv' : IsFloat64 sv') (gv' : ℝ) (hgv' : IsFloat64 gv'),
      p = (.finite sv' hsv', .finite gv' hgv') ∧
      (∃ m : ℤ, sv' = (m : ℝ) * (u * sg)) ∧
      |sv' - (3 / 2 : ℝ) * sg - (psum0 + psum)| ≤
        25 * ((count0 + grp.length : ℕ) : ℝ) * u * sg ∧
      |gv'| ≤ 2 * u * sg ∧
      |sv' + gv' - (3 / 2 : ℝ) * sg - (epartial + esum)| ≤
        2617 / 100 * ((count0 + grp.length : ℕ) : ℝ) * u ^ 2 * sg +
          1001 / 100 * u ^ 2 * (W0 + qsum) + 2 * ((count0 + grp.length : ℕ) : ℝ) * etaMin := by
  set sg : ℝ := (2 : ℝ) ^ k
  set err0 : ℝ := 2617 / 100 * (count0 : ℝ) * u ^ 2 * sg + 1001 / 100 * u ^ 2 * W0 +
    2 * (count0 : ℝ) * etaMin
  have hsg_pos : 0 < sg := pow2_pos k
  have hu_pos : 0 < u := by unfold u; exact pow2_pos (-53)
  have ⟨hu_le, _, h25_lt⟩ := u_small_bounds
  have hfold := group_fold_ind M k hk1 hk2 count0 Mval hMlt err0 W0 hW0_nn grp 0
    (by omega) (by omega) sv hsv gv hgv psum0 epartial 0 le_rfl (by simpa using hpart_le)
    hsm (by simpa using hs_trk) (by simpa using hg_bd) (by simpa [err0] using herr)
    hwords (by simpa using hWQ)
  rcases hfold with ⟨s1, hs1, g1, hg1f, hpeq, _, hs1_trk, hg1_bd, herr1⟩
  dsimp only
  rw [hpeq]
  set psum := (grp.map (fun q => q.1.val * q.2.2.1.val)).sum
  set esum := (grp.map (fun q => (q.1.val + q.2.1.val) * (q.2.2.1.val + q.2.2.2.val))).sum
  set qsum := (grp.map (fun q => |q.1.val * q.2.2.1.val|)).sum
  have hqsum_nn : 0 ≤ qsum := List.sum_nonneg (fun r hr => by
    rcases List.mem_map.mp hr with ⟨x, _, rfl⟩; exact abs_nonneg _)
  have hpsum_le : |psum| ≤ qsum := by
    have : ∀ l : List (Float64Val × Float64Val × Float64Val × Float64Val),
        |(l.map (fun q => q.1.val * q.2.2.1.val)).sum| ≤
        (l.map (fun q => |q.1.val * q.2.2.1.val|)).sum := by
      intro l; induction l with
      | nil => simp
      | cons q qs ih =>
        simp only [List.map_cons, List.sum_cons]
        exact le_trans (abs_add_le _ _) (add_le_add le_rfl ih)
    exact this grp
  have hpp_lt : |psum0 + psum| < sg / 2 := by
    have := abs_add_le psum0 psum; linarith
  have husg_pos : 0 < u * sg := mul_pos hu_pos hsg_pos
  have husg_le : u * sg ≤ (1 : ℝ) / 10 ^ 15 * sg := mul_le_mul_of_nonneg_right hu_le hsg_pos.le
  set p27 : ℝ := (2 : ℝ) ^ (-27 : ℤ)
  have h25_lt' : 25 * (2 : ℝ) ^ (21 : ℤ) * u < p27 := h25_lt
  have hcnt_r : ((count0 + grp.length : ℕ) : ℝ) < (2 : ℝ) ^ (21 : ℤ) := by
    have hnat : ((count0 + grp.length : ℕ) : ℝ) < ((2 ^ 21 : ℕ) : ℝ) := by exact_mod_cast hcnt
    have hpow : ((2 ^ 21 : ℕ) : ℝ) = (2 : ℝ) ^ (21 : ℤ) := by norm_num
    rw [hpow] at hnat
    exact hnat
  have hgrp_r : (grp.length : ℝ) ≤ 8 := by exact_mod_cast hg8
  have hgrp_ge1 : (1 : ℝ) ≤ (grp.length : ℝ) := by exact_mod_cast hg1
  have hs1_small : |s1 - (3 / 2 : ℝ) * sg - (psum0 + psum)| < p27 * sg := by
    simp only [zero_add] at hs1_trk
    have h1a : 25 * (count0 : ℝ) + 2 * (grp.length : ℝ) ≤ 25 * (2 : ℝ) ^ (21 : ℤ) := by
      push_cast at hcnt_r; linarith
    have h1b : (25 * (count0 : ℝ) + 2 * (grp.length : ℝ)) * u < p27 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1a hu_pos.le) h25_lt'
    exact lt_of_le_of_lt hs1_trk (mul_lt_mul_of_pos_right h1b hsg_pos)
  have hs1_bds : (1 - p27) * sg ≤ s1 ∧ s1 ≤ (2 + p27) * sg := by
    have htri := abs_add_le (s1 - (3 / 2 : ℝ) * sg - (psum0 + psum)) (psum0 + psum)
    rw [show s1 - (3 / 2 : ℝ) * sg - (psum0 + psum) + (psum0 + psum) =
      s1 - (3 / 2 : ℝ) * sg by ring] at htri
    have ⟨hlo, hhi⟩ := abs_lt.mp (lt_of_le_of_lt htri (add_lt_add hs1_small hpp_lt))
    constructor
    · calc (1 - p27) * sg = 3 / 2 * sg + -(p27 * sg + sg / 2) := by ring
        _ ≤ 3 / 2 * sg + (s1 - 3 / 2 * sg) := add_le_add_right hlo.le _
        _ = s1 := by ring
    · calc s1 = 3 / 2 * sg + (s1 - 3 / 2 * sg) := by ring
        _ ≤ 3 / 2 * sg + (p27 * sg + sg / 2) := add_le_add_right hhi.le _
        _ = (2 + p27) * sg := by ring
  have hg1_21 : |g1| ≤ 21 * u * sg := by
    simp only [zero_add] at hg1_bd
    have hq_usg : u * qsum ≤ u * sg / 2 := by
      have := mul_le_mul_of_nonneg_left (show qsum ≤ sg / 2 by linarith) hu_pos.le; linarith
    have hgr_usg : (grp.length : ℝ) * (202 / 100 * u * sg) ≤ 8 * (202 / 100 * u * sg) :=
      mul_le_mul_of_nonneg_right hgrp_r (by linarith [husg_pos])
    linarith [hg1_bd, hgr_usg, hq_usg, husg_pos]
  have hpow27 : p27 ≤ (1 : ℝ) / 4 := by simp only [p27]; norm_num
  have h27sg : p27 * sg ≤ sg / 4 := by
    calc p27 * sg ≤ (1 / 4) * sg := mul_le_mul_of_nonneg_right hpow27 hsg_pos.le
      _ = sg / 4 := by ring
  have hs1_lo : 3 / 4 * sg ≤ s1 :=
    calc 3 / 4 * sg = sg - sg / 4 := by ring
      _ ≤ sg - p27 * sg := sub_le_sub_left h27sg sg
      _ = (1 - p27) * sg := by ring
      _ ≤ s1 := hs1_bds.1
  have hs1_hi : s1 ≤ 9 / 4 * sg :=
    calc s1 ≤ (2 + p27) * sg := hs1_bds.2
      _ = 2 * sg + p27 * sg := by ring
      _ ≤ 2 * sg + sg / 4 := add_le_add_right h27sg _
      _ = 9 / 4 * sg := by ring
  have hs1_pos : 0 < s1 := by linarith [hs1_lo, hsg_pos]
  have hord : |g1| ≤ |s1| ∨ s1 = 0 := by
    left
    rw [abs_of_pos hs1_pos]
    linarith [hg1_21, hs1_lo, husg_le, hsg_pos]
  have hsum_abs : |s1 + g1| ≤ 4 * sg := by
    have htri := abs_add_le s1 g1
    rw [abs_of_pos hs1_pos] at htri
    linarith [htri, hs1_hi, hg1_21, husg_le, hsg_pos]
  have hgp_le : |M.rn (s1 + g1) - (s1 + g1)| ≤ 2 * u * sg := by
    have h := (rnd_01 M).2.2.1 (k + 1) (s1 + g1) (by omega) (by
      have : (2 : ℝ) ^ (k + 1 + 1) = 4 * sg := by
        calc (2 : ℝ) ^ (k + 1 + 1) = (2 : ℝ) ^ (2 : ℤ) * (2 : ℝ) ^ k := by
              rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring_nf
          _ = 4 * sg := by change (2 : ℝ) ^ (2 : ℤ) * sg = 4 * sg; norm_num
      rwa [this])
    have h2 : u * (2 : ℝ) ^ (k + 1) = 2 * u * sg := by
      calc u * (2 : ℝ) ^ (k + 1) = u * ((2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ k) := by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring_nf
        _ = 2 * u * sg := by rw [zpow_one]; change u * (2 * sg) = 2 * u * sg; ring
    linarith
  have hsv'_abs : |M.rn (s1 + g1)| ≤ 4 * sg := by
    have htri := abs_add_le (M.rn (s1 + g1) - (s1 + g1)) (s1 + g1)
    rw [show M.rn (s1 + g1) - (s1 + g1) + (s1 + g1) = M.rn (s1 + g1) by ring] at htri
    have htri2 := abs_add_le s1 g1
    rw [abs_of_pos hs1_pos] at htri2
    linarith [htri, htri2, hs1_hi, hg1_21, hgp_le, husg_le, hsg_pos]
  have hsv'_fin : IsFloat64 (M.rn (s1 + g1)) :=
    ⟨M.rn_mem _, le_of_lt (lt_omegaMax_of_le_four_sg hk2 hsv'_abs)⟩
  have hr4 := (rnd_04 M (.finite s1 hs1) (.finite g1 hg1f)).2 (by
    intro av ha bv hb h1 h2
    cases h1; cases h2; exact hord)
  have hp1_eq : (sumExactOrdered M (.finite s1 hs1) (.finite g1 hg1f)).1 =
      .finite (M.rn (s1 + g1)) hsv'_fin := by
    change M.add_rn (.finite s1 hs1) (.finite g1 hg1f) = _
    rw [M.add_rn_eq]; exact roundRNVal_eq_finite M hsv'_fin.2
  have hp2_fin : (sumExactOrdered M (.finite s1 hs1) (.finite g1 hg1f)).2.IsFin :=
    hr4.2.2 s1 hs1 g1 hg1f (M.rn (s1 + g1)) hsv'_fin rfl rfl hp1_eq
  cases h2 : (sumExactOrdered M (.finite s1 hs1) (.finite g1 hg1f)).2 with
  | posInf => simp [h2, Float64Val.IsFin] at hp2_fin
  | negInf => simp [h2, Float64Val.IsFin] at hp2_fin
  | nan => simp [h2, Float64Val.IsFin] at hp2_fin
  | finite gv' hgv' =>
    have hpair : sumExactOrdered M (.finite s1 hs1) (.finite g1 hg1f) =
        (.finite (M.rn (s1 + g1)) hsv'_fin, .finite gv' hgv') :=
      Prod.ext hp1_eq h2
    rcases hr4.2.1 (M.rn (s1 + g1)) hsv'_fin gv' hgv' hpair with
      ⟨av, ha, bv, hb, h1', h2', _, hadd_eq, _⟩
    cases h1'; cases h2'
    have hgv'_le : |gv'| ≤ 2 * u * sg := by
      have : gv' = -(M.rn (s1 + g1) - (s1 + g1)) := by linarith
      rw [this, abs_neg]; exact hgp_le
    have hsv'_ge : sg / 2 ≤ |M.rn (s1 + g1)| := by
      have hlo : s1 - |g1| - |gv'| ≤ M.rn (s1 + g1) := by
        have h1 : g1 ≥ -|g1| := neg_abs_le g1
        have h2 : gv' ≤ |gv'| := le_abs_self gv'
        linarith
      have hpos : sg / 2 ≤ M.rn (s1 + g1) := by
        linarith [hlo, hs1_lo, hg1_21, hgv'_le, husg_le, hsg_pos]
      rw [abs_of_pos (by linarith)]; exact hpos
    have hsv'_m : ∃ m : ℤ, M.rn (s1 + g1) = (m : ℝ) * (u * sg) :=
      isMultiple_u_sg_of_ge hsv'_fin.1 (by
        have : (2 : ℝ) ^ (k - 1) = sg / 2 := by
          simp only [sg]; rw [show k - 1 = k + (-1) by ring, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          norm_num; ring
        rwa [this])
    refine ⟨M.rn (s1 + g1), hsv'_fin, gv', hgv', hpair, hsv'_m, ?_, hgv'_le, ?_⟩
    · simp only [zero_add] at hs1_trk
      have htri1 := abs_add_le (s1 - (3 / 2 : ℝ) * sg - (psum0 + psum)) (g1 - gv')
      have htri2 := abs_add_le g1 (-gv')
      rw [show (s1 - (3 / 2 : ℝ) * sg - (psum0 + psum)) + (g1 - gv') =
        M.rn (s1 + g1) - (3 / 2 : ℝ) * sg - (psum0 + psum) by linarith] at htri1
      rw [show g1 + -gv' = g1 - gv' by ring, abs_neg] at htri2
      have h23 : 23 * u * sg ≤ 23 * (grp.length : ℝ) * u * sg := by
        have := mul_le_mul_of_nonneg_right hgrp_ge1 (show 0 ≤ 23 * u * sg by linarith [husg_pos])
        linarith
      push_cast
      linarith [htri1, htri2, hs1_trk, hg1_21, hgv'_le, h23]
    · simp only [zero_add] at herr1
      rw [hadd_eq]
      simp only [err0] at herr1
      push_cast
      linarith [herr1]

private lemma groups_ind (M : ArithModel) (k : ℤ) (hk1 : -850 ≤ k) (hk2 : k ≤ 1017)
    (Mval : ℝ) (hMlt : Mval < (2 : ℝ) ^ k / 2)
    (groups : List (List (Float64Val × Float64Val × Float64Val × Float64Val)))
    (count0 : ℕ) (hcnt : count0 + groups.flatten.length < 2 ^ 21)
    (sv : ℝ) (hsv : IsFloat64 sv) (gv : ℝ) (hgv : IsFloat64 gv)
    (psum0 epartial W0 : ℝ) (hW0_nn : 0 ≤ W0) (hpart_le : |psum0| ≤ W0)
    (hsm : ∃ m : ℤ, sv = (m : ℝ) * (u * (2 : ℝ) ^ k))
    (hs_trk : |sv - (3 / 2 : ℝ) * (2 : ℝ) ^ k - psum0| ≤ 25 * (count0 : ℝ) * u * (2 : ℝ) ^ k)
    (hg_bd : |gv| ≤ 2 * u * (2 : ℝ) ^ k)
    (herr : |sv + gv - (3 / 2 : ℝ) * (2 : ℝ) ^ k - epartial| ≤
      2617 / 100 * (count0 : ℝ) * u ^ 2 * (2 : ℝ) ^ k + 1001 / 100 * u ^ 2 * W0 +
        2 * (count0 : ℝ) * etaMin)
    (hlen : ∀ grp ∈ groups, 1 ≤ grp.length ∧ grp.length ≤ 8)
    (hwords : ∀ q ∈ groups.flatten, ∃ ahv hah alv hal bhv hbh blv hbl,
      q = (.finite ahv hah, .finite alv hal, .finite bhv hbh, .finite blv hbl) ∧
      |alv| ≤ 2 * u * |ahv| ∧ |blv| ≤ 2 * u * |bhv|)
    (hWQ : W0 + (groups.flatten.map (fun q => |q.1.val * q.2.2.1.val|)).sum ≤ Mval) :
    let sg := (2 : ℝ) ^ k
    let p := groups.foldl
      (fun sg0 grp =>
        let (s1, g1) := grp.foldl
          (fun sg1 q => gridFma M sg1.1 sg1.2 q.1 q.2.1 q.2.2.1 q.2.2.2) sg0
        sumExactOrdered M s1 g1)
      (.finite sv hsv, .finite gv hgv)
    let psum := (groups.flatten.map (fun q => q.1.val * q.2.2.1.val)).sum
    let esum := (groups.flatten.map (fun q => (q.1.val + q.2.1.val) * (q.2.2.1.val + q.2.2.2.val))).sum
    let qsum := (groups.flatten.map (fun q => |q.1.val * q.2.2.1.val|)).sum
    ∃ (sv' : ℝ) (hsv' : IsFloat64 sv') (gv' : ℝ) (hgv' : IsFloat64 gv'),
      p = (.finite sv' hsv', .finite gv' hgv') ∧
      (∃ m : ℤ, sv' = (m : ℝ) * (u * sg)) ∧
      |sv' - (3 / 2 : ℝ) * sg - (psum0 + psum)| ≤
        25 * ((count0 + groups.flatten.length : ℕ) : ℝ) * u * sg ∧
      |gv'| ≤ 2 * u * sg ∧
      |sv' + gv' - (3 / 2 : ℝ) * sg - (epartial + esum)| ≤
        2617 / 100 * ((count0 + groups.flatten.length : ℕ) : ℝ) * u ^ 2 * sg +
          1001 / 100 * u ^ 2 * (W0 + qsum) +
          2 * ((count0 + groups.flatten.length : ℕ) : ℝ) * etaMin := by
  induction groups generalizing count0 sv hsv gv hgv psum0 epartial W0 with
  | nil =>
    exact ⟨sv, hsv, gv, hgv, rfl, hsm, by simpa using hs_trk, hg_bd, by simpa using herr⟩
  | cons grp rest ih =>
    have ⟨hg1, hg8⟩ := hlen grp (by simp)
    have hrest_q_nn : 0 ≤ (rest.flatten.map (fun q => |q.1.val * q.2.2.1.val|)).sum :=
      List.sum_nonneg (fun r hr => by
        rcases List.mem_map.mp hr with ⟨x, _, rfl⟩; exact abs_nonneg _)
    have hgrp_q_nn : 0 ≤ (grp.map (fun q => |q.1.val * q.2.2.1.val|)).sum :=
      List.sum_nonneg (fun r hr => by
        rcases List.mem_map.mp hr with ⟨x, _, rfl⟩; exact abs_nonneg _)
    have hWQ_flat : W0 + (grp.map (fun q => |q.1.val * q.2.2.1.val|)).sum +
        (rest.flatten.map (fun q => |q.1.val * q.2.2.1.val|)).sum ≤ Mval := by
      simpa [List.flatten_cons, List.map_append, List.sum_append, add_assoc] using hWQ
    have hcnt_flat : count0 + grp.length + rest.flatten.length < 2 ^ 21 := by
      simpa [List.flatten_cons, List.length_append, add_assoc] using hcnt
    have hstep := group_step M k hk1 hk2 count0 Mval hMlt grp hg1 hg8 (by omega)
      sv hsv gv hgv psum0 epartial W0 hW0_nn hpart_le hsm hs_trk hg_bd herr
      (fun q hq => hwords q (List.mem_flatten.mpr ⟨grp, by simp, hq⟩))
      (by linarith)
    rcases hstep with ⟨sv1, hsv1, gv1, hgv1, hpeq, hsm1, hs1_trk, hg1_bd, herr1⟩
    simp only [List.foldl_cons]
    rw [hpeq]
    have hpsum_le : |(grp.map (fun q => q.1.val * q.2.2.1.val)).sum| ≤
        (grp.map (fun q => |q.1.val * q.2.2.1.val|)).sum := by
      clear * -
      induction grp with
      | nil => simp
      | cons q qs ih =>
        simp only [List.map_cons, List.sum_cons] at ih ⊢
        exact le_trans (abs_add_le _ _) (add_le_add le_rfl ih)
    have hpart1 : |psum0 + (grp.map (fun q => q.1.val * q.2.2.1.val)).sum| ≤
        W0 + (grp.map (fun q => |q.1.val * q.2.2.1.val|)).sum := by
      have := abs_add_le psum0 (grp.map (fun q => q.1.val * q.2.2.1.val)).sum
      linarith
    have hih := ih (count0 + grp.length) hcnt_flat sv1 hsv1 gv1 hgv1
      (psum0 + (grp.map (fun q => q.1.val * q.2.2.1.val)).sum)
      (epartial + (grp.map (fun q => (q.1.val + q.2.1.val) * (q.2.2.1.val + q.2.2.2.val))).sum)
      (W0 + (grp.map (fun q => |q.1.val * q.2.2.1.val|)).sum)
      (by linarith) hpart1 hsm1 hs1_trk hg1_bd herr1
      (fun g hg => hlen g (by simp [hg]))
      (fun q hq => hwords q (by
        rcases List.mem_flatten.mp hq with ⟨g, hg1', hg2'⟩
        exact List.mem_flatten.mpr ⟨g, by simp [hg1'], hg2'⟩))
      hWQ_flat
    rcases hih with ⟨sv', hsv', gv', hgv', hpeq', hsm', hs'_trk, hg'_bd, herr'⟩
    refine ⟨sv', hsv', gv', hgv', hpeq', hsm', ?_, hg'_bd, ?_⟩
    · simpa [List.flatten_cons, List.length_append, List.map_append, List.sum_append,
        add_assoc] using hs'_trk
    · simpa [List.flatten_cons, List.length_append, List.map_append, List.sum_append,
        add_assoc] using herr'

end NSOrbit.Rnd25Main

namespace NSOrbit

open NSOrbit.Rnd25Main

theorem rnd_25 : RND_25 := by
  intro M n f Mval _hMval groups hn hf hM0 unc hunc calls hcalls_len hlen hwords hQsum
    sg shift
  set k : ℤ := unc - 1023
  have hk1 : -850 ≤ k := by
    have : 173 ≤ unc := le_max_right _ _
    omega
  have hk2 : k ≤ 1017 := by omega
  have hsg_pos : 0 < sg := pow2_pos k
  have hshift_fin : IsFloat64 ((3 / 2 : ℝ) * sg) := isFloat64_shift hk1 hk2
  have hshift_eq : shift = .finite ((3 / 2 : ℝ) * sg) hshift_fin := by
    change M.mul_rn float64ThreeHalves (.finite sg _) = _
    rw [M.mul_rn_eq]
    change roundRNVal M.rn M.rn_mem ((3 / 2 : ℝ) * sg) = _
    exact roundRNVal_eq_of_isFloat64 M hshift_fin
  have hMlt : Mval < sg / 2 := by
    have := two_mul_Mval_lt_sg Mval
    linarith
  have hcalls_lt : calls.length < 2 ^ 21 := by
    rcases hf with rfl | rfl <;> omega

  by_cases hMzero : Mval = 0
  · have hzero_all : ∀ q ∈ calls, ∃ ahv hah alv hal bhv hbh blv hbl,
        q = (.finite ahv hah, .finite alv hal, .finite bhv hbh, .finite blv hbl) ∧
        |alv| ≤ 2 * u * |ahv| ∧ |blv| ≤ 2 * u * |bhv| ∧ ahv * bhv = 0 := by
      have hsum0 : (calls.map (fun q => |q.1.val * q.2.2.1.val|)).sum = 0 := by
        have hnn : 0 ≤ (calls.map (fun q => |q.1.val * q.2.2.1.val|)).sum :=
          List.sum_nonneg (fun r hr => by
            rcases List.mem_map.mp hr with ⟨x, _, rfl⟩; exact abs_nonneg _)
        linarith
      intro q hq
      rcases hwords q hq with ⟨ahv, hah, alv, hal, bhv, hbh, blv, hbl, hqeq, hal_le, hbl_le⟩
      have hmem : |ahv * bhv| ∈ calls.map (fun q => |q.1.val * q.2.2.1.val|) := by
        refine List.mem_map.mpr ⟨q, hq, ?_⟩
        rw [hqeq]; rfl
      have hle0 : |ahv * bhv| ≤ 0 := by
        rw [← hsum0]
        exact List.single_le_sum (fun r hr => by
          rcases List.mem_map.mp hr with ⟨x, _, rfl⟩; exact abs_nonneg _) _ hmem
      exact ⟨ahv, hah, alv, hal, bhv, hbh, blv, hbl, hqeq, hal_le, hbl_le,
        abs_nonpos_iff.mp hle0⟩
    have hrun := twoPassRun_zero M ((3 / 2 : ℝ) * sg) hshift_fin groups hzero_all
    rw [hshift_eq, hrun]
    have hes0 : (calls.map (fun q => (q.1.val + q.2.1.val) * (q.2.2.1.val + q.2.2.2.val))).sum = 0 := by
      refine List.sum_eq_zero fun r hr => ?_
      rcases List.mem_map.mp hr with ⟨q, hq, rfl⟩
      rcases hzero_all q hq with ⟨ahv, hah, alv, hal, bhv, hbh, blv, hbl, hqeq, hal_le, hbl_le, hp0⟩
      rw [hqeq]
      rcases mul_eq_zero.mp hp0 with ha | hb
      · have : alv = 0 := abs_nonpos_iff.mp (by simpa [ha] using hal_le)
        simp [Float64Val.val, ha, this]
      · have : blv = 0 := abs_nonpos_iff.mp (by simpa [hb] using hbl_le)
        simp [Float64Val.val, hb, this]
    have hz := isFloat64_zero'
    exact ⟨0, hz, 0, hz, rfl, rfl, by simp, by
      rw [hes0]; simp
      have h1 : (0 : ℝ) ≤ u ^ 2 * sg := mul_nonneg (sq_nonneg u) hsg_pos.le
      have h2 : (0 : ℝ) ≤ etaMin := by unfold etaMin; exact (pow2_pos (-1074)).le
      exact add_nonneg (by positivity) (mul_nonneg (by positivity) h2), fun _ => ⟨rfl, rfl⟩⟩

  by_cases hempty : calls.length = 0
  · have hgrps_nil : groups = [] := by
      cases groups with
      | nil => rfl
      | cons grp rest =>
        have h1 := (hlen grp (by simp)).1
        have : grp.length ≤ calls.length := by
          change grp.length ≤ (grp :: rest).flatten.length
          simp [List.flatten_cons]
        omega
    have hz := isFloat64_zero'
    rw [hshift_eq]
    have hrun := twoPassRun_zero M ((3 / 2 : ℝ) * sg) hshift_fin groups (by
      intro q hq; rw [hgrps_nil] at hq; simp at hq)
    rw [hrun]
    refine ⟨0, hz, 0, hz, rfl, rfl, by simp, ?_, fun h => (hMzero h).elim⟩
    simp [calls, hgrps_nil]

  have hcalls_ge1 : (1 : ℝ) ≤ (calls.length : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hempty)
  have hu_pos : 0 < u := by unfold u; exact pow2_pos (-53)
  have ⟨hu_le, _, h25_lt⟩ := u_small_bounds
  have hshift_m : ∃ m : ℤ, (3 / 2 : ℝ) * sg = (m : ℝ) * (u * sg) := by
    refine ⟨3 * (2 : ℤ) ^ 52, ?_⟩
    unfold u
    have : (2 : ℝ) ^ (52 : ℤ) * (2 : ℝ) ^ (-53 : ℤ) = (2 : ℝ) ^ (-1 : ℤ) := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    calc (3 / 2 : ℝ) * sg = 3 * (2 : ℝ) ^ (-1 : ℤ) * sg := by norm_num
      _ = 3 * ((2 : ℝ) ^ (52 : ℤ) * (2 : ℝ) ^ (-53 : ℤ)) * sg := by rw [this]
      _ = ((3 * (2 : ℤ) ^ 52 : ℤ) : ℝ) * ((2 : ℝ) ^ (-53 : ℤ) * sg) := by push_cast; ring
  have hrun_ind := groups_ind M k hk1 hk2 Mval hMlt groups 0
    (by change 0 + calls.length < 2 ^ 21; omega)
    ((3 / 2 : ℝ) * sg) hshift_fin 0 isFloat64_zero' 0 0 0 le_rfl (by simp)
    hshift_m
    (by change |(3 / 2 : ℝ) * sg - (3 / 2 : ℝ) * sg - 0| ≤ _; simp)
    (by simp only [abs_zero]; exact mul_nonneg (mul_nonneg (by norm_num) hu_pos.le) hsg_pos.le)
    (by change |(3 / 2 : ℝ) * sg + 0 - (3 / 2 : ℝ) * sg - 0| ≤ _; simp)
    hlen hwords (by rw [zero_add]; exact hQsum)
  rcases hrun_ind with ⟨sv, hsv, gv, hgv, hpeq, hsm, hs_trk, hg_bd, herr⟩
  rw [hshift_eq]
  have hrun_eq : twoPassRun M (.finite ((3 / 2 : ℝ) * sg) hshift_fin) groups =
      sumExact M (M.sub_rn (.finite sv hsv) (.finite ((3 / 2 : ℝ) * sg) hshift_fin))
        (.finite gv hgv) := by
    unfold twoPassRun
    change sumExact M
      (M.sub_rn (groups.foldl
        (fun sg0 grp =>
          let (s1, g1) := grp.foldl
            (fun sg1 q => gridFma M sg1.1 sg1.2 q.1 q.2.1 q.2.2.1 q.2.2.2) sg0
          sumExactOrdered M s1 g1)
        (.finite ((3 / 2 : ℝ) * sg) hshift_fin, float64Zero)).1
        (.finite ((3 / 2 : ℝ) * sg) hshift_fin))
      (groups.foldl
        (fun sg0 grp =>
          let (s1, g1) := grp.foldl
            (fun sg1 q => gridFma M sg1.1 sg1.2 q.1 q.2.1 q.2.2.1 q.2.2.2) sg0
          sumExactOrdered M s1 g1)
        (.finite ((3 / 2 : ℝ) * sg) hshift_fin, float64Zero)).2 = _
    have hpeq' : groups.foldl
        (fun sg0 grp =>
          let (s1, g1) := grp.foldl
            (fun sg1 q => gridFma M sg1.1 sg1.2 q.1 q.2.1 q.2.2.1 q.2.2.2) sg0
          sumExactOrdered M s1 g1)
        (.finite ((3 / 2 : ℝ) * sg) hshift_fin, float64Zero) =
        (.finite sv hsv, .finite gv hgv) := hpeq
    rw [hpeq']
  rw [hrun_eq]
  set psum := (calls.map (fun q => q.1.val * q.2.2.1.val)).sum
  set esum := (calls.map (fun q => (q.1.val + q.2.1.val) * (q.2.2.1.val + q.2.2.2.val))).sum
  set qsum := (calls.map (fun q => |q.1.val * q.2.2.1.val|)).sum
  simp only [zero_add] at hs_trk herr
  have hpsum_le : |psum| ≤ qsum := by
    have : ∀ l : List (Float64Val × Float64Val × Float64Val × Float64Val),
        |(l.map (fun q => q.1.val * q.2.2.1.val)).sum| ≤
        (l.map (fun q => |q.1.val * q.2.2.1.val|)).sum := by
      intro l; induction l with
      | nil => simp
      | cons q qs ih =>
        simp only [List.map_cons, List.sum_cons]
        exact le_trans (abs_add_le _ _) (add_le_add le_rfl ih)
    exact this calls
  have husg_le : u * sg ≤ (1 : ℝ) / 10 ^ 15 * sg := mul_le_mul_of_nonneg_right hu_le hsg_pos.le
  set p27 : ℝ := (2 : ℝ) ^ (-27 : ℤ)
  have h25_lt' : 25 * (2 : ℝ) ^ (21 : ℤ) * u < p27 := h25_lt
  have hcnt_r : (calls.length : ℝ) < (2 : ℝ) ^ (21 : ℤ) := by
    have hnat : (calls.length : ℝ) < ((2 ^ 21 : ℕ) : ℝ) := by exact_mod_cast hcalls_lt
    have hpow : ((2 ^ 21 : ℕ) : ℝ) = (2 : ℝ) ^ (21 : ℤ) := by norm_num
    rw [hpow] at hnat
    exact hnat
  have htrk_small : |sv - (3 / 2 : ℝ) * sg - psum| < p27 * sg := by
    have h1a : 25 * (calls.length : ℝ) ≤ 25 * (2 : ℝ) ^ (21 : ℤ) := by linarith
    have h1b : 25 * (calls.length : ℝ) * u < p27 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1a hu_pos.le) h25_lt'
    exact lt_of_le_of_lt hs_trk (mul_lt_mul_of_pos_right h1b hsg_pos)
  have hdiff_abs : |sv - (3 / 2 : ℝ) * sg| < sg := by
    have htri := abs_add_le (sv - (3 / 2 : ℝ) * sg - psum) psum
    rw [show sv - (3 / 2 : ℝ) * sg - psum + psum = sv - (3 / 2 : ℝ) * sg by ring] at htri
    have hp27 : p27 * sg ≤ sg / 4 := by
      calc p27 * sg ≤ (1 / 4) * sg :=
            mul_le_mul_of_nonneg_right (by simp only [p27]; norm_num) hsg_pos.le
        _ = sg / 4 := by ring
    linarith [htri, htrk_small, hpsum_le, hQsum, hMlt, hp27, hsg_pos]
  have hdiff_fin : IsFloat64 (sv - (3 / 2 : ℝ) * sg) := by
    rcases hsm with ⟨ms, hms⟩
    rcases hshift_m with ⟨m0, hm0⟩
    have hdiff_eq : sv - (3 / 2 : ℝ) * sg = ((ms - m0 : ℤ) : ℝ) * (2 : ℝ) ^ (k - 53) := by
      rw [hms, hm0]
      have husg : u * sg = (2 : ℝ) ^ (k - 53) := by
        unfold u
        change (2 : ℝ) ^ (-53 : ℤ) * (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 53)
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega
      rw [husg]; push_cast; ring
    have hpow_eq : (2 : ℝ) ^ ((k - 53) + 53) = sg := by
      change (2 : ℝ) ^ ((k - 53) + 53) = (2 : ℝ) ^ k; congr 1; omega
    refine ⟨?_, le_of_lt (lt_omegaMax_of_le_four_sg hk2 (by linarith))⟩
    rw [hdiff_eq]
    exact (rnd_01 M).2.1 (k - 53) (ms - m0) (by omega)
      (by rw [← hdiff_eq, hpow_eq]; exact hdiff_abs.le)
  have hsub_op : M.sub_rn (.finite sv hsv) (.finite ((3 / 2 : ℝ) * sg) hshift_fin) =
      .finite (sv - (3 / 2 : ℝ) * sg) hdiff_fin := by
    rw [M.sub_rn_eq]; change roundRNVal M.rn M.rn_mem (sv + -((3 / 2 : ℝ) * sg)) = _
    rw [show sv + -((3 / 2 : ℝ) * sg) = sv - (3 / 2 : ℝ) * sg by ring]
    exact roundRNVal_eq_of_isFloat64 M hdiff_fin
  rw [hsub_op]
  have hhv_fin : IsFloat64 (M.rn ((sv - (3 / 2 : ℝ) * sg) + gv)) :=
    ⟨M.rn_mem _, le_of_lt (lt_omegaMax_of_le_four_sg hk2 (by
      have hfinal_abs : |(sv - (3 / 2 : ℝ) * sg) + gv| ≤ 4 * sg := by
        have := abs_add_le (sv - (3 / 2 : ℝ) * sg) gv
        linarith [this, hdiff_abs, hg_bd, husg_le, hsg_pos]
      have h := (rnd_01 M).2.2.1 (k + 1) ((sv - (3 / 2 : ℝ) * sg) + gv) (by omega) (by
        have : (2 : ℝ) ^ (k + 1 + 1) = 4 * sg := by
          calc (2 : ℝ) ^ (k + 1 + 1) = (2 : ℝ) ^ (2 : ℤ) * (2 : ℝ) ^ k := by
                rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring_nf
            _ = 4 * sg := by change (2 : ℝ) ^ (2 : ℤ) * sg = 4 * sg; norm_num
        rwa [this])
      have h2 : u * (2 : ℝ) ^ (k + 1) = 2 * u * sg := by
        calc u * (2 : ℝ) ^ (k + 1) = u * ((2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ k) := by
              rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring_nf
          _ = 2 * u * sg := by rw [zpow_one]; change u * (2 * sg) = 2 * u * sg; ring
      have htri := abs_add_le (M.rn ((sv - (3 / 2 : ℝ) * sg) + gv) - ((sv - (3 / 2 : ℝ) * sg) + gv))
        ((sv - (3 / 2 : ℝ) * sg) + gv)
      rw [show M.rn ((sv - (3 / 2 : ℝ) * sg) + gv) - ((sv - (3 / 2 : ℝ) * sg) + gv) +
        ((sv - (3 / 2 : ℝ) * sg) + gv) = M.rn ((sv - (3 / 2 : ℝ) * sg) + gv) by ring] at htri
      have htri2 := abs_add_le (sv - (3 / 2 : ℝ) * sg) gv
      linarith [htri, htri2, h, h2, hdiff_abs, hg_bd, husg_le, hsg_pos]))⟩
  have hr4 := (rnd_04 M (.finite (sv - (3 / 2 : ℝ) * sg) hdiff_fin) (.finite gv hgv)).1
  have hse1_eq : (sumExact M (.finite (sv - (3 / 2 : ℝ) * sg) hdiff_fin) (.finite gv hgv)).1 =
      .finite (M.rn ((sv - (3 / 2 : ℝ) * sg) + gv)) hhv_fin := by
    change M.add_rn _ _ = _
    rw [M.add_rn_eq]; exact roundRNVal_eq_finite M hhv_fin.2
  have hg_lt_omega : |gv| < omegaMax :=
    lt_omegaMax_of_le_four_sg hk2 (by linarith [hg_bd, husg_le, hsg_pos])
  have hse2_fin : (sumExact M (.finite (sv - (3 / 2 : ℝ) * sg) hdiff_fin) (.finite gv hgv)).2.IsFin :=
    hr4.2.2 (sv - (3 / 2 : ℝ) * sg) hdiff_fin gv hgv
      (M.rn ((sv - (3 / 2 : ℝ) * sg) + gv)) hhv_fin rfl rfl hse1_eq hg_lt_omega
  cases h2 : (sumExact M (.finite (sv - (3 / 2 : ℝ) * sg) hdiff_fin) (.finite gv hgv)).2 with
  | posInf => simp [h2, Float64Val.IsFin] at hse2_fin
  | negInf => simp [h2, Float64Val.IsFin] at hse2_fin
  | nan => simp [h2, Float64Val.IsFin] at hse2_fin
  | finite lv hlv =>
    have hpair : sumExact M (.finite (sv - (3 / 2 : ℝ) * sg) hdiff_fin) (.finite gv hgv) =
        (.finite (M.rn ((sv - (3 / 2 : ℝ) * sg) + gv)) hhv_fin, .finite lv hlv) :=
      Prod.ext hse1_eq h2
    rcases hr4.2.1 (M.rn ((sv - (3 / 2 : ℝ) * sg) + gv)) hhv_fin lv hlv hpair with
      ⟨av, ha, bv, hb, h1', h2', _, hadd_eq, hl_le⟩
    cases h1'; cases h2'
    rw [hpair]
    refine ⟨M.rn ((sv - (3 / 2 : ℝ) * sg) + gv), hhv_fin, lv, hlv, rfl, rfl, hl_le, ?_,
      fun h => (hMzero h).elim⟩
    have heq : M.rn ((sv - (3 / 2 : ℝ) * sg) + gv) + lv - esum =
        sv + gv - (3 / 2 : ℝ) * sg - esum := by linarith
    rw [heq]
    have hu2sg_pos : 0 < u ^ 2 * sg := mul_pos (pow_pos hu_pos 2) hsg_pos
    have hq_u2sg : u ^ 2 * qsum ≤ u ^ 2 * sg / 2 := by
      have := mul_le_mul_of_nonneg_left (show qsum ≤ sg / 2 by linarith) (pow_pos hu_pos 2).le
      linarith
    have hge1_u2sg : u ^ 2 * sg ≤ (calls.length : ℝ) * (u ^ 2 * sg) := by
      have := mul_le_mul_of_nonneg_right hcalls_ge1 hu2sg_pos.le; linarith
    linarith [herr, hq_u2sg, hge1_u2sg, hu2sg_pos]

end NSOrbit
