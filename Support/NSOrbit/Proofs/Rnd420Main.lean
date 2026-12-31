import Mathlib
import NSOrbit.Statements.Rnd5aB
import NSOrbit.Proofs.Rnd400V2Main
import NSOrbit.Proofs.Rnd401Main
import NSOrbit.Proofs.OutsideV5NormBoundMain

namespace NSOrbit

namespace Rnd420Main

open NSOrbit.OutsideV5NormBoundMain
open NSOrbit.Rnd3a NSOrbit.Rnd5a NSOrbit.Rnd5aB

private lemma pow2_le_pow2 {a b : ℤ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b :=
  zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h

private lemma le_rn_of_le (M : ArithModel) {x f : ℝ} (hf : IsFloat64Unbounded f) (h : f ≤ x) :
    f ≤ M.rn x := by
  by_contra hlt
  push Not at hlt
  have hnear := M.rn_nearest x f hf
  rw [abs_of_neg (by linarith), abs_of_nonpos (by linarith)] at hnear
  linarith

private lemma two_le_omegaMax : (2 : ℝ) ≤ omegaMax := by
  unfold omegaMax
  have h1 : (2 : ℝ) ^ (971 : ℤ) + (2 : ℝ) ^ (971 : ℤ) ≤ (2 : ℝ) ^ (1024 : ℤ) := by
    have : (2 : ℝ) ^ (971 : ℤ) + (2 : ℝ) ^ (971 : ℤ) = (2 : ℝ) ^ (972 : ℤ) := by
      rw [show (972 : ℤ) = 971 + 1 by norm_num, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
    rw [this]; exact pow2_le_pow2 (by norm_num)
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (971 : ℤ) := by
    simpa using pow2_le_pow2 (a := 1) (b := 971) (by norm_num)
  exact le_sub_iff_add_le.mpr (le_trans (add_le_add h2 le_rfl) h1)

private lemma toFloat_three_halves (M : ArithModel) :
    (toFloat M (3 / 2)).IsFin ∧ (toFloat M (3 / 2)).val = 3 / 2 := by
  have hmem : IsFloat64Unbounded (3 / 2 : ℝ) :=
    ⟨3, -1, by norm_num, by norm_num, by norm_num⟩
  have hnear := M.rn_nearest (3 / 2) (3 / 2) hmem
  have hrn : M.rn (3 / 2) = 3 / 2 := by
    have : |M.rn (3 / 2) - 3 / 2| = 0 := le_antisymm (by simpa using hnear) (abs_nonneg _)
    linarith [abs_eq_zero.mp this]
  have habs : |M.rn (3 / 2)| ≤ omegaMax := by
    rw [hrn, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    linarith [two_le_omegaMax]
  unfold toFloat roundRNVal
  rw [dif_pos habs]
  exact ⟨trivial, hrn⟩

private lemma toFloat_val_of_isFin (M : ArithModel) {x : ℝ} (hf : (toFloat M x).IsFin) :
    (toFloat M x).val = M.rn x := by
  unfold toFloat roundRNVal at hf ⊢
  split_ifs with h1 h2
  · rfl
  · simp [h1, h2, Float64Val.IsFin] at hf
  · simp [h1, h2, Float64Val.IsFin] at hf

private lemma add_rn_fin_val (M : ArithModel) {a b : Float64Val}
    (ha : a.IsFin) (hb : b.IsFin) (hab : (M.add_rn a b).IsFin) :
    (M.add_rn a b).val = M.rn (a.val + b.val) := by
  rw [M.add_rn_eq] at hab ⊢
  cases a with
  | finite x hx =>
    cases b with
    | finite y hy =>
      simp only [ieeeAdd] at hab ⊢
      exact toFloat_val_of_isFin M hab
    | posInf => simp [Float64Val.IsFin] at hb
    | negInf => simp [Float64Val.IsFin] at hb
    | nan => simp [Float64Val.IsFin] at hb
  | posInf => simp [Float64Val.IsFin] at ha
  | negInf => simp [Float64Val.IsFin] at ha
  | nan => simp [Float64Val.IsFin] at ha

private lemma mul_rn_fin_val (M : ArithModel) {a b : Float64Val}
    (ha : a.IsFin) (hb : b.IsFin) (hab : (M.mul_rn a b).IsFin) :
    (M.mul_rn a b).val = M.rn (a.val * b.val) := by
  rw [M.mul_rn_eq] at hab ⊢
  cases a with
  | finite x hx =>
    cases b with
    | finite y hy =>
      simp only [ieeeMul] at hab ⊢
      exact toFloat_val_of_isFin M hab
    | posInf => simp [Float64Val.IsFin] at hb
    | negInf => simp [Float64Val.IsFin] at hb
    | nan => simp [Float64Val.IsFin] at hb
  | posInf => simp [Float64Val.IsFin] at ha
  | negInf => simp [Float64Val.IsFin] at ha
  | nan => simp [Float64Val.IsFin] at ha

private lemma mul_rn_isFin_of_le_omegaMax (M : ArithModel) {a b : Float64Val}
    (ha : a.IsFin) (hb : b.IsFin) (h0 : 0 ≤ a.val * b.val) (hle : a.val * b.val ≤ omegaMax) :
    (M.mul_rn a b).IsFin := by
  rw [M.mul_rn_eq]
  cases a with
  | finite x hx =>
    cases b with
    | finite y hy =>
      simp only [ieeeMul]
      have hom_mem : IsFloat64Unbounded omegaMax :=
        ⟨(2 : ℤ) ^ 53 - 1, 971, by norm_num, by norm_num, by
          unfold omegaMax
          have hpow : (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ (971 : ℤ) = (2 : ℝ) ^ (1024 : ℤ) := by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
          rw [show (((2 : ℤ) ^ 53 - 1 : ℤ) : ℝ) = (2 : ℝ) ^ (53 : ℤ) - 1 by norm_num,
            sub_mul, one_mul, hpow]⟩
      have hle' : M.rn (x * y) ≤ omegaMax := by
        by_contra hgt; push Not at hgt
        have hnear := M.rn_nearest (x * y) omegaMax hom_mem
        simp only [Float64Val.val] at hle
        rw [abs_of_pos (by linarith), abs_of_nonneg (by linarith)] at hnear
        linarith
      have hnn : 0 ≤ M.rn (x * y) := rn_nonneg M h0
      have habs : |M.rn (x * y)| ≤ omegaMax := by rwa [abs_of_nonneg hnn]
      unfold roundRNVal; rw [dif_pos habs]; trivial
    | posInf => simp [Float64Val.IsFin] at hb
    | negInf => simp [Float64Val.IsFin] at hb
    | nan => simp [Float64Val.IsFin] at hb
  | posInf => simp [Float64Val.IsFin] at ha
  | negInf => simp [Float64Val.IsFin] at ha
  | nan => simp [Float64Val.IsFin] at ha

private lemma div_rn_isFin_of_le_omegaMax (M : ArithModel) {a b : Float64Val}
    (ha : a.IsFin) (hb : b.IsFin) (hbne : b.val ≠ 0)
    (h0 : 0 ≤ a.val / b.val) (hle : a.val / b.val ≤ omegaMax) :
    (M.div_rn a b).IsFin := by
  cases a with
  | finite x hx =>
    cases b with
    | finite y hy =>
      simp only [Float64Val.val] at hbne h0 hle
      rw [M.div_rn_fin x hx y hy hbne]
      have hom_mem : IsFloat64Unbounded omegaMax :=
        ⟨(2 : ℤ) ^ 53 - 1, 971, by norm_num, by norm_num, by
          unfold omegaMax
          have hpow : (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ (971 : ℤ) = (2 : ℝ) ^ (1024 : ℤ) := by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
          rw [show (((2 : ℤ) ^ 53 - 1 : ℤ) : ℝ) = (2 : ℝ) ^ (53 : ℤ) - 1 by norm_num,
            sub_mul, one_mul, hpow]⟩
      have hle' : M.rn (x / y) ≤ omegaMax := by
        by_contra hgt; push Not at hgt
        have hnear := M.rn_nearest (x / y) omegaMax hom_mem
        rw [abs_of_pos (by linarith), abs_of_nonneg (by linarith)] at hnear
        linarith
      have hnn : 0 ≤ M.rn (x / y) := rn_nonneg M h0
      have habs : |M.rn (x / y)| ≤ omegaMax := by rwa [abs_of_nonneg hnn]
      unfold roundRNVal; rw [dif_pos habs]; trivial
    | posInf => simp [Float64Val.IsFin] at hb
    | negInf => simp [Float64Val.IsFin] at hb
    | nan => simp [Float64Val.IsFin] at hb
  | posInf => simp [Float64Val.IsFin] at ha
  | negInf => simp [Float64Val.IsFin] at ha
  | nan => simp [Float64Val.IsFin] at ha

private lemma hasCount_zero (x : ℝ) : HasCount 0 x x :=
  ⟨1, by norm_num, by norm_num, by ring⟩

private lemma hasCount_mono {j k : ℕ} {x x' : ℝ} (hjk : j ≤ k) (h : HasCount j x x') :
    HasCount k x x' := by
  rcases h with ⟨rho, hlo, hhi, heq⟩
  have hu0 : 0 ≤ 1 - u := by unfold u; norm_num
  have hu1 : 1 - u ≤ 1 := by unfold u; norm_num
  have hpow_pos : 0 < (1 - u) ^ k := pow_pos (by unfold u; norm_num) k
  have hpow_le : (1 - u) ^ k ≤ (1 - u) ^ j := pow_le_pow_of_le_one hu0 hu1 hjk
  exact ⟨rho, le_trans hpow_le hlo, le_trans hhi (inv_anti₀ hpow_pos hpow_le), heq⟩

private lemma hasCount_trans {j k : ℕ} {x y z : ℝ}
    (h1 : HasCount j x y) (h2 : HasCount k y z) : HasCount (j + k) x z := by
  rcases h1 with ⟨r1, h1lo, h1hi, rfl⟩
  rcases h2 with ⟨r2, h2lo, h2hi, rfl⟩
  have hp1 : 0 < (1 - u) ^ j := pow_pos (by unfold u; norm_num) j
  have hp2 : 0 < (1 - u) ^ k := pow_pos (by unfold u; norm_num) k
  refine ⟨r1 * r2, ?_, ?_, by ring⟩
  · rw [pow_add]
    exact mul_le_mul h1lo h2lo (le_of_lt hp2) (le_trans (le_of_lt hp1) h1lo)
  · rw [pow_add, mul_inv_rev, mul_comm (((1 - u) ^ k)⁻¹)]
    exact mul_le_mul h1hi h2hi (le_trans (le_of_lt hp2) h2lo) (by positivity)

private lemma hasCount_add {j k : ℕ} {x y x' y' : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hcx : HasCount j x x') (hcy : HasCount k y y') :
    HasCount (max j k) (x + y) (x' + y') := by
  rcases hasCount_mono (le_max_left j k) hcx with ⟨r1, h1lo, h1hi, rfl⟩
  rcases hasCount_mono (le_max_right j k) hcy with ⟨r2, h2lo, h2hi, rfl⟩
  set m := max j k
  have hm_pos : 0 < (1 - u) ^ m := pow_pos (by unfold u; norm_num) m
  by_cases hs : x + y = 0
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    subst hx0; subst hy0
    exact ⟨1, le_trans (pow_le_one₀ (by unfold u; norm_num) (by unfold u; norm_num)) le_rfl,
      one_le_inv₀ hm_pos |>.mpr (pow_le_one₀ (by unfold u; norm_num) (by unfold u; norm_num)),
      by ring⟩
  · have hs_pos : 0 < x + y := lt_of_le_of_ne (add_nonneg hx hy) (Ne.symm hs)
    refine ⟨(x * r1 + y * r2) / (x + y), ?_, ?_, by field_simp [ne_of_gt hs_pos]⟩
    · rw [le_div_iff₀ hs_pos]
      have h1 := mul_le_mul_of_nonneg_left h1lo hx
      have h2 := mul_le_mul_of_nonneg_left h2lo hy
      linarith
    · rw [div_le_iff₀ hs_pos]
      have h1 := mul_le_mul_of_nonneg_left h1hi hx
      have h2 := mul_le_mul_of_nonneg_left h2hi hy
      linarith

private lemma hasCount_one_of_abs_le {x x' : ℝ} (hx : 0 ≤ x) (h : |x' - x| ≤ u * x) :
    HasCount 1 x x' := by
  by_cases hx0 : x = 0
  · subst hx0
    have : x' = 0 := by have h' := abs_le.mp h; linarith
    subst this
    exact hasCount_mono (Nat.zero_le 1) (hasCount_zero 0)
  · have hpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    have hlo : 1 - u ≤ x' / x := by
      rw [le_div_iff₀ hpos]; linarith [(abs_le.mp h).1]
    have hhi : x' / x ≤ (1 - u)⁻¹ := by
      have h1 : x' / x ≤ 1 + u := by rw [div_le_iff₀ hpos]; linarith [(abs_le.mp h).2]
      have h2 : 1 + u ≤ (1 - u)⁻¹ := by
        rw [← one_div, le_div_iff₀ (by unfold u; norm_num : (0 : ℝ) < 1 - u)]
        nlinarith [sq_nonneg u]
      exact le_trans h1 h2
    exact ⟨x' / x, by simpa using hlo, by simpa using hhi, by field_simp [hx0]⟩

private lemma hasCount_max {j k : ℕ} {x y x' y' : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hcx : HasCount j x x') (hcy : HasCount k y y') :
    HasCount (max j k) (max x y) (max x' y') := by
  rcases hasCount_mono (le_max_left j k) hcx with ⟨r1, h1lo, h1hi, rfl⟩
  rcases hasCount_mono (le_max_right j k) hcy with ⟨r2, h2lo, h2hi, rfl⟩
  set m := max j k
  have hm_pos : 0 < (1 - u) ^ m := pow_pos (by unfold u; norm_num) m
  have hlo_all : (1 - u) ^ m * max x y ≤ max (x * r1) (y * r2) := by
    rw [mul_max_of_nonneg _ _ (le_of_lt hm_pos)]
    apply max_le
    · calc (1 - u) ^ m * x ≤ r1 * x := mul_le_mul_of_nonneg_right h1lo hx
        _ = x * r1 := mul_comm _ _
        _ ≤ max (x * r1) (y * r2) := le_max_left _ _
    · calc (1 - u) ^ m * y ≤ r2 * y := mul_le_mul_of_nonneg_right h2lo hy
        _ = y * r2 := mul_comm _ _
        _ ≤ max (x * r1) (y * r2) := le_max_right _ _
  have hhi_all : max (x * r1) (y * r2) ≤ ((1 - u) ^ m)⁻¹ * max x y := by
    apply max_le
    · calc x * r1 = r1 * x := mul_comm _ _
        _ ≤ ((1 - u) ^ m)⁻¹ * x := mul_le_mul_of_nonneg_right h1hi hx
        _ ≤ ((1 - u) ^ m)⁻¹ * max x y := mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    · calc y * r2 = r2 * y := mul_comm _ _
        _ ≤ ((1 - u) ^ m)⁻¹ * y := mul_le_mul_of_nonneg_right h2hi hy
        _ ≤ ((1 - u) ^ m)⁻¹ * max x y := mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  by_cases hmx : max x y = 0
  · have hx0 : x = 0 := le_antisymm (by linarith [le_max_left x y]) hx
    have hy0 : y = 0 := le_antisymm (by linarith [le_max_right x y]) hy
    subst hx0; subst hy0
    simpa using hasCount_mono (Nat.zero_le m) (hasCount_zero 0)
  · have hmx_pos : 0 < max x y := lt_of_le_of_ne (le_trans hx (le_max_left _ _)) (Ne.symm hmx)
    exact ⟨max (x * r1) (y * r2) / max x y,
      (le_div_iff₀ hmx_pos).mpr hlo_all,
      (div_le_iff₀ hmx_pos).mpr hhi_all,
      by field_simp [hmx]⟩

private lemma pyMax_val_of_fin {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) :
    (pyMax a b).val = max a.val b.val := by
  cases a with
  | finite x hx =>
    cases b with
    | finite y hy =>
      unfold pyMax flt
      split_ifs with h
      · exact (max_eq_right (le_of_lt h)).symm
      · push Not at h; exact (max_eq_left h).symm
    | posInf => simp [Float64Val.IsFin] at hb
    | negInf => simp [Float64Val.IsFin] at hb
    | nan => simp [Float64Val.IsFin] at hb
  | posInf => simp [Float64Val.IsFin] at ha
  | negInf => simp [Float64Val.IsFin] at ha
  | nan => simp [Float64Val.IsFin] at ha

private lemma pyMin_val_of_fin {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) :
    (pyMin a b).val = min a.val b.val := by
  cases a with
  | finite x hx =>
    cases b with
    | finite y hy =>
      unfold pyMin flt
      split_ifs with h
      · exact (min_eq_right (le_of_lt h)).symm
      · push Not at h; exact (min_eq_left h).symm
    | posInf => simp [Float64Val.IsFin] at hb
    | negInf => simp [Float64Val.IsFin] at hb
    | nan => simp [Float64Val.IsFin] at hb
  | posInf => simp [Float64Val.IsFin] at ha
  | negInf => simp [Float64Val.IsFin] at ha
  | nan => simp [Float64Val.IsFin] at ha

private lemma margin_isFin_pos (M : ArithModel) :
    (margin M).IsFin ∧ 0 < (margin M).val := by
  have hc11_le : M.rn ((1 : ℝ) / 10 ^ 11) ≤ 1 := by
    by_contra hgt; push Not at hgt
    have hnear := M.rn_nearest ((1 : ℝ) / 10 ^ 11) 1 ⟨1, 0, by norm_num, by norm_num, by norm_num⟩
    rw [abs_of_pos (by linarith), abs_of_nonneg (by norm_num)] at hnear
    linarith
  have hc11_nn : 0 ≤ M.rn ((1 : ℝ) / 10 ^ 11) := rn_nonneg M (by norm_num)
  have hc11_F : (c11 M).IsFin ∧ (c11 M).val = M.rn ((1 : ℝ) / 10 ^ 11) := by
    have habs : |M.rn ((1 : ℝ) / 10 ^ 11)| ≤ omegaMax := by
      rw [abs_of_nonneg hc11_nn]; linarith [two_le_omegaMax]
    unfold c11 toFloat roundRNVal
    rw [dif_pos habs]
    exact ⟨trivial, rfl⟩
  have h1_le_om : (2 : ℝ) ≤ omegaMax := two_le_omegaMax
  have hm_le : M.rn (1 + (c11 M).val) ≤ 2 := by
    by_contra hgt; push Not at hgt
    have hnear := M.rn_nearest (1 + (c11 M).val) 2 ⟨1, 1, by norm_num, by norm_num, by norm_num⟩
    rw [abs_of_pos (by linarith), abs_of_nonneg (by linarith [hc11_F.2])] at hnear
    linarith
  have hm_ge : (1 : ℝ) ≤ M.rn (1 + (c11 M).val) :=
    le_rn_of_le M ⟨1, 0, by norm_num, by norm_num, by norm_num⟩ (by linarith [hc11_F.2])
  have habs : |M.rn (1 + (c11 M).val)| ≤ omegaMax := by
    rw [abs_of_pos (by linarith)]; linarith
  have hmF : (margin M).IsFin := by
    unfold margin
    rw [M.add_rn_eq]
    have : float64One = .finite 1 (by
      refine ⟨⟨1, 0, by norm_num, by norm_num, by norm_num⟩, ?_⟩
      norm_num; linarith [two_le_omegaMax]) := rfl
    cases hc : c11 M with
    | finite x hx =>
      rw [this]
      simp only [ieeeAdd, roundRNVal]
      have hxv : x = (c11 M).val := by rw [hc]; rfl
      rw [dif_pos (by rwa [hxv])]
      trivial
    | posInf => rw [hc] at hc11_F; simp [Float64Val.IsFin] at hc11_F
    | negInf => rw [hc] at hc11_F; simp [Float64Val.IsFin] at hc11_F
    | nan => rw [hc] at hc11_F; simp [Float64Val.IsFin] at hc11_F
  have hmval : (margin M).val = M.rn (1 + (c11 M).val) :=
    add_rn_fin_val M (trivial : float64One.IsFin) hc11_F.1 hmF
  exact ⟨hmF, by rw [hmval]; linarith⟩

private lemma hasCount_nonneg {k : ℕ} {x x' : ℝ} (hx : 0 ≤ x) (h : HasCount k x x') : 0 ≤ x' := by
  rcases h with ⟨rho, hlo, _, rfl⟩
  exact mul_nonneg hx (le_trans (pow_nonneg (by unfold u; norm_num) k) hlo)

end Rnd420Main

open NSOrbit.Rnd3a NSOrbit.Rnd5a NSOrbit.Rnd5aB in
theorem rnd_420 : RND_420 := by
  intro M outside sLo sUp L0 H ellMin ellMax cex chMax sLoE sUpE ellK chK r z
    hsLoF hsUpF hL0F hHF hellMinF hellMaxF hcexF hchMaxF
    hL0pos hHpos hcexpos hellMinpos hellMin_le hellK_le hchK0 hchK_le
    hsLoE0 hsLo_le_sUp hc_sLo hc_sUp hr0 hrH hz0 hzH
    s farExact far ellHi ellLo chOut hsLo_le_s hs_le_sUp
    hfarF hellHiF hellLoF hchOutF
    hNR_32H haddF hNR_div hNR_ellMax_sUp hNR_ellHi hNR_ellMin_far hNR_ellLo hNR_ch
  have hsUpE0 : 0 ≤ sUpE := le_trans hsLoE0 hsLo_le_sUp
  have hsqrt_le : Real.sqrt (r ^ 2 + z ^ 2) ≤ (3 / 2 : ℝ) * H.val := by
    have h1 : r ^ 2 + z ^ 2 ≤ ((3 / 2 : ℝ) * H.val) ^ 2 := by nlinarith
    calc Real.sqrt (r ^ 2 + z ^ 2)
        ≤ Real.sqrt (((3 / 2 : ℝ) * H.val) ^ 2) := Real.sqrt_le_sqrt h1
      _ = (3 / 2 : ℝ) * H.val := Real.sqrt_sq (by linarith)
  have hdE_le_s : L0.val / ((3 / 2 : ℝ) * H.val + L0.val) ≤ s := by
    apply div_le_div_of_nonneg_left (le_of_lt hL0pos)
    · linarith [Real.sqrt_nonneg (r ^ 2 + z ^ 2)]
    · linarith
  have hfarExact_le_s : farExact ≤ s := max_le hsLo_le_s hdE_le_s
  have hfarExact_nn : 0 ≤ farExact := le_trans hsLoE0 (le_max_left _ _)

  have ⟨h32F, h32val⟩ := Rnd420Main.toFloat_three_halves M
  set p32H := M.mul_rn (toFloat M (3 / 2)) H
  have hp32H_F : p32H.IsFin :=
    Rnd420Main.mul_rn_isFin_of_le_omegaMax M h32F hHF
      (by rw [h32val]; linarith) (by rw [h32val]; exact le_trans (le_abs_self _) hNR_32H.2)
  have hc_32H : HasCount 1 ((3 / 2 : ℝ) * H.val) p32H.val := by
    have h := (rnd_400_v2.1 M 0 0 (3 / 2) H.val (toFloat M (3 / 2)) H
      (by norm_num) (le_of_lt hHpos) h32F hHF
      (by rw [h32val]; exact Rnd420Main.hasCount_zero _)
      (Rnd420Main.hasCount_zero _)).1 (by rwa [h32val])
    simpa using h
  have hp32H_lo : (2 : ℝ) ^ (-1022 : ℤ) ≤ p32H.val := by
    have h32H_ge : (2 : ℝ) ^ (-1022 : ℤ) ≤ (3 / 2 : ℝ) * H.val := by
      rcases hNR_32H.1 with hz | hlo
      · linarith
      · rwa [abs_of_pos (by linarith)] at hlo
    rw [Rnd420Main.mul_rn_fin_val M h32F hHF hp32H_F, h32val]
    exact Rnd420Main.le_rn_of_le M ⟨1, -1022, by norm_num, by norm_num, by norm_num⟩ h32H_ge
  set den := M.add_rn p32H L0
  have hden_pos : 0 < den.val := by
    rw [Rnd420Main.add_rn_fin_val M hp32H_F hL0F haddF]
    have hge : (2 : ℝ) ^ (-1022 : ℤ) ≤ p32H.val + L0.val := by linarith
    have := Rnd420Main.le_rn_of_le M ⟨1, -1022, by norm_num, by norm_num, by norm_num⟩ hge
    exact lt_of_lt_of_le (zpow_pos (by norm_num : (0 : ℝ) < 2) _) this
  have hc_den_step : HasCount 1 (p32H.val + L0.val) den.val := by
    rw [Rnd420Main.add_rn_fin_val M hp32H_F hL0F haddF]
    have hge : (2 : ℝ) ^ (-1022 : ℤ) ≤ p32H.val + L0.val := by linarith
    have hsum_pos : 0 < p32H.val + L0.val :=
      lt_of_lt_of_le (zpow_pos (by norm_num : (0 : ℝ) < 2) _) hge
    have hrel := OutsideV5NormBoundMain.rn_rel_err_of_ge M
      (by rwa [abs_of_pos hsum_pos] : (2 : ℝ) ^ (-1022 : ℤ) ≤ |p32H.val + L0.val|)
    rw [abs_of_pos hsum_pos] at hrel
    exact Rnd420Main.hasCount_one_of_abs_le (le_of_lt hsum_pos) hrel
  have hc_den : HasCount 2 ((3 / 2 : ℝ) * H.val + L0.val) den.val := by
    have h1 := Rnd420Main.hasCount_add (by linarith) (le_of_lt hL0pos) hc_32H
      (Rnd420Main.hasCount_zero L0.val)
    exact Rnd420Main.hasCount_trans h1 hc_den_step
  set q := M.div_rn L0 den
  have hqF : q.IsFin :=
    Rnd420Main.div_rn_isFin_of_le_omegaMax M hL0F haddF (ne_of_gt hden_pos)
      (div_nonneg (le_of_lt hL0pos) (le_of_lt hden_pos))
      (le_trans (le_abs_self _) hNR_div.2)
  have hc_q : HasCount 3 (L0.val / ((3 / 2 : ℝ) * H.val + L0.val)) q.val :=
    (rnd_400_v2.1 M 0 2 L0.val ((3 / 2 : ℝ) * H.val + L0.val) L0 den
      (le_of_lt hL0pos) (by linarith) hL0F haddF
      (Rnd420Main.hasCount_zero _) hc_den).2 (by linarith) hNR_div
  have hc_far : HasCount 3 farExact far.val := by
    show HasCount 3 (max sLoE (L0.val / ((3 / 2 : ℝ) * H.val + L0.val))) (pyMax sLo q).val
    rw [Rnd420Main.pyMax_val_of_fin hsLoF hqF]
    exact Rnd420Main.hasCount_max hsLoE0 (div_nonneg (le_of_lt hL0pos) (by linarith)) hc_sLo hc_q

  set prodHi := M.mul_rn ellMax sUp
  have hellMax_nn : 0 ≤ ellMax.val := le_trans (le_of_lt hellMinpos) (le_trans hellMin_le hellK_le)
  have hprodHi_F : prodHi.IsFin :=
    Rnd420Main.mul_rn_isFin_of_le_omegaMax M hellMaxF hsUpF
      (mul_nonneg hellMax_nn (Rnd420Main.hasCount_nonneg hsUpE0 hc_sUp))
      (le_trans (le_abs_self _) hNR_ellMax_sUp.2)
  have hc_prodHi : HasCount 2 (ellMax.val * sUpE) prodHi.val := by
    have h := (rnd_400_v2.1 M 0 1 ellMax.val sUpE ellMax sUp
      hellMax_nn hsUpE0 hellMaxF hsUpF (Rnd420Main.hasCount_zero _) hc_sUp).1 hNR_ellMax_sUp
    simpa using h
  have ⟨hmarF, hmar_pos⟩ := Rnd420Main.margin_isFin_pos M
  set vHi := M.mul_rn prodHi (margin M)
  have hvHiF : vHi.IsFin :=
    Rnd420Main.mul_rn_isFin_of_le_omegaMax M hprodHi_F hmarF
      (mul_nonneg (Rnd420Main.hasCount_nonneg (mul_nonneg hellMax_nn hsUpE0) hc_prodHi) (le_of_lt hmar_pos))
      (le_trans (le_abs_self _) hNR_ellHi.2)
  have hvHi_ge : ellMax.val * sUpE ≤ vHi.val :=
    ((rnd_401 M (OutsideFactsV5.witnessLibsV5 M) 0 2 (ellMax.val * sUpE) prodHi
      (mul_nonneg hellMax_nn hsUpE0) hprodHi_F (by omega) hc_prodHi).1 hNR_ellHi).2
  have hs_nn : 0 ≤ s := le_trans hsLoE0 hsLo_le_s
  have hellK_s_le_vHi : ellK * s ≤ vHi.val :=
    le_trans (mul_le_mul hellK_le hs_le_sUp hs_nn hellMax_nn) hvHi_ge
  have hellHi_ge_vHi : vHi.val ≤ ellHi.val := by
    show vHi.val ≤ (if outside then pyMax vHi cex else vHi).val
    cases outside
    · exact le_rfl
    · simp only [↓reduceIte]
      rw [Rnd420Main.pyMax_val_of_fin hvHiF hcexF]
      exact le_max_left _ _

  set prodLo := M.mul_rn ellMin far
  have hprodLo_F : prodLo.IsFin :=
    Rnd420Main.mul_rn_isFin_of_le_omegaMax M hellMinF hfarF
      (mul_nonneg (le_of_lt hellMinpos) (Rnd420Main.hasCount_nonneg hfarExact_nn hc_far))
      (le_trans (le_abs_self _) hNR_ellMin_far.2)
  have hc_prodLo : HasCount 4 (ellMin.val * farExact) prodLo.val := by
    have h := (rnd_400_v2.1 M 0 3 ellMin.val farExact ellMin far
      (le_of_lt hellMinpos) hfarExact_nn hellMinF hfarF
      (Rnd420Main.hasCount_zero _) hc_far).1 hNR_ellMin_far
    simpa using h
  set vLo := M.div_rn prodLo (margin M)
  have hvLoF : vLo.IsFin :=
    Rnd420Main.div_rn_isFin_of_le_omegaMax M hprodLo_F hmarF (ne_of_gt hmar_pos)
      (div_nonneg (Rnd420Main.hasCount_nonneg (mul_nonneg (le_of_lt hellMinpos) hfarExact_nn) hc_prodLo)
        (le_of_lt hmar_pos))
      (le_trans (le_abs_self _) hNR_ellLo.2)
  have hvLo_le : vLo.val ≤ ellMin.val * farExact :=
    ((rnd_401 M (OutsideFactsV5.witnessLibsV5 M) 0 4 (ellMin.val * farExact) prodLo
      (mul_nonneg (le_of_lt hellMinpos) hfarExact_nn) hprodLo_F (by omega) hc_prodLo).2.1 hNR_ellLo).2
  have hvLo_le_ellK_s : vLo.val ≤ ellK * s :=
    le_trans hvLo_le (mul_le_mul hellMin_le hfarExact_le_s hfarExact_nn
      (le_trans (le_of_lt hellMinpos) hellMin_le))
  have hellLo_le_vLo : ellLo.val ≤ vLo.val := by
    show (if outside then pyMin vLo cex else vLo).val ≤ vLo.val
    cases outside
    · exact le_rfl
    · simp only [↓reduceIte]
      rw [Rnd420Main.pyMin_val_of_fin hvLoF hcexF]
      exact min_le_left _ _

  have hch_bound : (1 + 90000 * u) * chK ≤ chOut.val := by
    have hchMax_nn : 0 ≤ chMax.val := le_trans hchK0 hchK_le
    have h1 := ((rnd_401 M (OutsideFactsV5.witnessLibsV5 M) 0 0 chMax.val chMax
      hchMax_nn hchMaxF (by omega) (Rnd420Main.hasCount_zero _)).1 hNR_ch).1
    have hu_nn : 0 ≤ u := by unfold u; norm_num
    calc (1 + 90000 * u) * chK
        ≤ (1 + (90070 - (0 : ℝ)) * u) * chK := by nlinarith
      _ ≤ (1 + (90070 - (0 : ℝ)) * u) * chMax.val := by nlinarith
      _ ≤ chOut.val := by simpa [chOut, meshChargeOut] using h1

  have houtside : outside = true → ellLo.val ≤ cex.val ∧ cex.val ≤ ellHi.val := by
    intro hout
    subst hout
    constructor
    · show (if true then pyMin vLo cex else vLo).val ≤ cex.val
      simp only [↓reduceIte]
      rw [Rnd420Main.pyMin_val_of_fin hvLoF hcexF]
      exact min_le_right _ _
    · show cex.val ≤ (if true then pyMax vHi cex else vHi).val
      simp only [↓reduceIte]
      rw [Rnd420Main.pyMax_val_of_fin hvHiF hcexF]
      exact le_max_right _ _
  exact ⟨le_trans hellLo_le_vLo hvLo_le_ellK_s, le_trans hellK_s_le_vHi hellHi_ge_vHi,
    houtside, hch_bound, hc_far, hfarExact_le_s⟩

end NSOrbit
