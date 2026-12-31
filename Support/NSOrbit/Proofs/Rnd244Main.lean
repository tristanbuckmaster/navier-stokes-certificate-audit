import NSOrbit.Statements.Rnd3aC
import NSOrbit.Proofs.Rnd01Main
import NSOrbit.Proofs.Rnd03Main
import NSOrbit.Proofs.Rnd245Main

open scoped BigOperators Classical
open NSOrbit.Rnd3a

namespace NSOrbit.Rnd244Main

private lemma u_pos : (0 : ℝ) < u := by norm_num [u]

private lemma etaMin_pos : (0 : ℝ) < etaMin := by norm_num [etaMin]

private lemma omegaMax_eq_pow : omegaMax = (2 : ℝ) ^ (1024 : ℤ) * (1 - u) := by
  unfold omegaMax u
  rw [mul_sub, mul_one, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  norm_num

private lemma omegaMax_ge_pow1023 : (2 : ℝ) ^ (1023 : ℤ) ≤ omegaMax := by
  rw [omegaMax_eq_pow]
  have hpow : (2 : ℝ) ^ (1024 : ℤ) = 2 * (2 : ℝ) ^ (1023 : ℤ) := by
    rw [show (1024 : ℤ) = 1 + 1023 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  rw [hpow]
  have h1 : (1 : ℝ) / 2 ≤ 1 - u := by norm_num [u]
  have hp : (0 : ℝ) ≤ (2 : ℝ) ^ (1023 : ℤ) := zpow_nonneg (by norm_num) _
  have hm := mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hp)
  have heq : 2 * (2 : ℝ) ^ (1023 : ℤ) * (1 / 2) = (2 : ℝ) ^ (1023 : ℤ) := by ring
  rwa [heq] at hm

private lemma one_le_omegaMax : (1 : ℝ) ≤ omegaMax :=
  le_trans (one_le_zpow₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)) omegaMax_ge_pow1023

private lemma two_le_omegaMax : (2 : ℝ) ≤ omegaMax :=
  le_trans (by
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℤ) := by simp
      _ ≤ (2 : ℝ) ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num))
    omegaMax_ge_pow1023

private lemma omegaMax_pos : 0 < omegaMax :=
  lt_of_lt_of_le (zpow_pos (by norm_num : (0 : ℝ) < 2) 1023) omegaMax_ge_pow1023

private lemma omegaMax_le_pow1024 : omegaMax ≤ (2 : ℝ) ^ (1024 : ℤ) := by
  rw [omegaMax_eq_pow]
  have hp : (0 : ℝ) ≤ (2 : ℝ) ^ (1024 : ℤ) := zpow_nonneg (by norm_num) _
  have hm := mul_le_mul_of_nonneg_left (show 1 - u ≤ 1 by linarith [u_pos]) hp
  linarith

private lemma etaMin_le_u : etaMin ≤ u := by
  unfold etaMin u
  exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)

private lemma etaMin_mul_omegaMax_le : etaMin * omegaMax ≤ 8 * u := by
  calc etaMin * omegaMax
      ≤ etaMin * (2 : ℝ) ^ (1024 : ℤ) := mul_le_mul_of_nonneg_left omegaMax_le_pow1024 etaMin_pos.le
    _ = 8 * u := by
        unfold etaMin u
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        norm_num

private lemma etaMin_le_tiny_u_om : etaMin ≤ u * omegaMax / (10 : ℝ) ^ 20 := by
  have h1_le_om : (1 : ℝ) ≤ omegaMax := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
    exact le_trans h1 omegaMax_ge_pow1023
  have h2 : etaMin ≤ u / (10 : ℝ) ^ 20 := by
    unfold etaMin u
    rw [le_div_iff₀ (by positivity)]
    have h10 : (10 : ℝ) ^ 20 ≤ (2 : ℝ) ^ (80 : ℤ) := by
      have : (10 : ℝ) ^ 20 ≤ ((2 : ℝ) ^ 4) ^ 20 := pow_le_pow_left₀ (by norm_num) (by norm_num) 20
      have hpow : ((2 : ℝ) ^ 4) ^ 20 = (2 : ℝ) ^ (80 : ℤ) := by
        rw [← pow_mul, show (80 : ℤ) = (80 : ℕ) by norm_num, zpow_natCast]
      linarith
    calc (2 : ℝ) ^ (-1074 : ℤ) * (10 : ℝ) ^ 20
        ≤ (2 : ℝ) ^ (-1074 : ℤ) * (2 : ℝ) ^ (80 : ℤ) :=
          mul_le_mul_of_nonneg_left h10 (by positivity)
      _ = (2 : ℝ) ^ (-994 : ℤ) := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
      _ ≤ (2 : ℝ) ^ (-53 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h3 : u / (10 : ℝ) ^ 20 ≤ u * omegaMax / (10 : ℝ) ^ 20 :=
    div_le_div_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left h1_le_om u_pos.le]) (by positivity)
  linarith

private lemma etaMin_om_le_tiny_u_om : etaMin * omegaMax ≤ u * omegaMax / (10 : ℝ) ^ 20 := by
  have h1 : (10 : ℝ) ^ 20 ≤ (2 : ℝ) ^ (80 : ℤ) := by
    have : (10 : ℝ) ^ 20 ≤ ((2 : ℝ) ^ 4) ^ 20 := pow_le_pow_left₀ (by norm_num) (by norm_num) 20
    have hpow : ((2 : ℝ) ^ 4) ^ 20 = (2 : ℝ) ^ (80 : ℤ) := by
      rw [← pow_mul, show (80 : ℤ) = (80 : ℕ) by norm_num, zpow_natCast]
    linarith
  have h2 : etaMin ≤ u / (10 : ℝ) ^ 20 := by
    unfold etaMin u; rw [le_div_iff₀ (by positivity)]
    calc (2 : ℝ) ^ (-1074 : ℤ) * (10 : ℝ) ^ 20
        ≤ (2 : ℝ) ^ (-1074 : ℤ) * (2 : ℝ) ^ (80 : ℤ) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (2 : ℝ) ^ (-994 : ℤ) := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
      _ ≤ (2 : ℝ) ^ (-53 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  calc etaMin * omegaMax
      ≤ (u / (10 : ℝ) ^ 20) * omegaMax := mul_le_mul_of_nonneg_right h2 omegaMax_pos.le
    _ = u * omegaMax / (10 : ℝ) ^ 20 := by ring

private lemma rn_zero (M : ArithModel) : M.rn 0 = 0 :=
  (rnd_01 M).1.2.2.1 0 RoundingBallsAux.isFloat64_zero.1

private lemma rn_mono (M : ArithModel) {x y : ℝ} (h : x ≤ y) : M.rn x ≤ M.rn y :=
  (rnd_01 M).1.1 h

private lemma rn_neg (M : ArithModel) (x : ℝ) : M.rn (-x) = -M.rn x :=
  (rnd_01 M).1.2.1 x

private lemma rn_id (M : ArithModel) {x : ℝ} (hx : IsFloat64Unbounded x) : M.rn x = x :=
  (rnd_01 M).1.2.2.1 x hx

private lemma rn_abs_err (M : ArithModel) (x : ℝ) :
    |M.rn x - x| ≤ u * |x| + etaMin / 2 := by
  have h := ((rnd_01 M).2.2.2.1 x).2
  exact le_trans h (max_le (by linarith [etaMin_pos]) (by nlinarith [u_pos, abs_nonneg x]))

private lemma rn_isFin_of_abs_le_om_half (M : ArithModel) {x : ℝ}
    (hx : |x| ≤ omegaMax * (1 + u / 2)) :
    (roundRNVal M.rn M.rn_mem x).IsFin := by
  have hbd : |M.rn x| ≤ omegaMax := by
    have hlt_mid : |x| < (2 : ℝ) ^ (1024 : ℤ) - (2 : ℝ) ^ (970 : ℤ) := by
      have h1 : omegaMax * (1 + u / 2) = (2 : ℝ) ^ (1024 : ℤ) * (1 - u / 2 - u ^ 2 / 2) := by
        rw [omegaMax_eq_pow]; ring
      have h2 : (2 : ℝ) ^ (1024 : ℤ) - (2 : ℝ) ^ (970 : ℤ) = (2 : ℝ) ^ (1024 : ℤ) * (1 - u / 2) := by
        unfold u
        rw [mul_sub, mul_one, mul_div_assoc', show (2 : ℝ) ^ (1024 : ℤ) * (2 : ℝ) ^ (-53 : ℤ) =
            (2 : ℝ) ^ (971 : ℤ) by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num]
        rw [show (971 : ℤ) = 970 + 1 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
        ring
      have hp : (0 : ℝ) < (2 : ℝ) ^ (1024 : ℤ) := zpow_pos (by norm_num) _
      have hu2 : (0 : ℝ) < u ^ 2 / 2 := div_pos (sq_pos_of_pos u_pos) (by norm_num)
      have hdiff : (2 : ℝ) ^ (1024 : ℤ) * (1 - u / 2 - u ^ 2 / 2) < (2 : ℝ) ^ (1024 : ℤ) * (1 - u / 2) :=
        mul_lt_mul_of_pos_left (by linarith [hu2]) hp
      have hle1 : |x| ≤ (2 : ℝ) ^ (1024 : ℤ) * (1 - u / 2 - u ^ 2 / 2) := by rwa [← h1]
      rw [h2]; exact lt_of_le_of_lt hle1 hdiff
    have hOm_mem : IsFloat64Unbounded omegaMax := RoundingBallsAux.isFloat64_omegaMax.1
    have hpos_le : ∀ y : ℝ, 0 ≤ y → y < (2 : ℝ) ^ (1024 : ℤ) - (2 : ℝ) ^ (970 : ℤ) →
        M.rn y ≤ omegaMax := by
      intro y hy hylt
      by_contra hgt; push Not at hgt
      have hnear := M.rn_nearest y omegaMax hOm_mem

      have hrn_ge : (2 : ℝ) ^ (1024 : ℤ) ≤ M.rn y := by
        have hstep : ∀ (n : ℕ) (m e : ℤ), 0 < m → m ≤ (2 : ℤ) ^ 53 - 1 → (-1074 : ℤ) ≤ e →
            omegaMax < (m : ℝ) * (2 : ℝ) ^ e → (e - 971).toNat = n →
            (2 : ℝ) ^ (1024 : ℤ) ≤ (m : ℝ) * (2 : ℝ) ^ e := by
          intro n
          induction n with
          | zero =>
            intro m e _ hm _ hgt hn
            have he_le : e ≤ 971 := by omega
            have hm_le : (m : ℝ) ≤ (2 : ℝ) ^ (53 : ℤ) - 1 := by exact_mod_cast hm
            have hOm_eq : omegaMax = ((2 : ℝ) ^ (53 : ℤ) - 1) * (2 : ℝ) ^ (971 : ℤ) := by
              unfold omegaMax
              rw [sub_mul, one_mul, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
            have hpos_e : (0 : ℝ) < (2 : ℝ) ^ e := zpow_pos (by norm_num) e
            have : (m : ℝ) * (2 : ℝ) ^ e ≤ omegaMax := by
              rw [hOm_eq]
              exact mul_le_mul hm_le (zpow_le_zpow_right₀ (by norm_num) he_le) hpos_e.le (by norm_num)
            linarith
          | succ n ih =>
            intro m e hm0 hm he hgt hn
            by_cases hnorm : (2 : ℤ) ^ 52 ≤ m
            · have h1 : (2 : ℝ) ^ (52 : ℤ) ≤ (m : ℝ) := by exact_mod_cast hnorm
              have h2 : (2 : ℝ) ^ (972 : ℤ) ≤ (2 : ℝ) ^ e := zpow_le_zpow_right₀ (by norm_num) (by omega)
              calc (2 : ℝ) ^ (1024 : ℤ)
                  = (2 : ℝ) ^ (52 : ℤ) * (2 : ℝ) ^ (972 : ℤ) := by
                      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
                _ ≤ (m : ℝ) * (2 : ℝ) ^ e := mul_le_mul h1 h2 (by positivity) (by positivity)
            · have heq : ((2 * m : ℤ) : ℝ) * (2 : ℝ) ^ (e - 1) = (m : ℝ) * (2 : ℝ) ^ e := by
                push_cast
                rw [show e = 1 + (e - 1) by omega, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
                ring
              rw [← heq] at hgt ⊢
              exact ih (2 * m) (e - 1) (by omega) (by omega) (by omega) hgt (by omega)
        rcases M.rn_mem y with ⟨m, e, hm, he, heq⟩
        rw [heq] at hgt ⊢
        have hpos_e : (0 : ℝ) < (2 : ℝ) ^ e := zpow_pos (by norm_num) e
        have hm0 : 0 < m := by
          have : (0 : ℝ) < (m : ℝ) * (2 : ℝ) ^ e := lt_trans omegaMax_pos hgt
          have : (0 : ℝ) < (m : ℝ) := pos_of_mul_pos_left this hpos_e.le
          exact_mod_cast this
        exact hstep (e - 971).toNat m e hm0 (abs_le.mp hm).2 he hgt rfl
      have hOm_lt : omegaMax < y := by
        by_contra hle; push Not at hle
        have := rn_mono M hle
        rw [rn_id M hOm_mem] at this; linarith
      have hpos_970 : (0 : ℝ) < (2 : ℝ) ^ (970 : ℤ) := zpow_pos (by norm_num) _
      have hsub_nn : 0 ≤ M.rn y - y :=
        (sub_pos.mpr (lt_of_lt_of_le (lt_trans hylt (sub_lt_self _ hpos_970)) hrn_ge)).le
      rw [abs_of_nonneg hsub_nn, abs_of_neg (by linarith : omegaMax - y < 0)] at hnear
      have hmid : omegaMax + (2 : ℝ) ^ (1024 : ℤ) = 2 * ((2 : ℝ) ^ (1024 : ℤ) - (2 : ℝ) ^ (970 : ℤ)) := by
        unfold omegaMax
        rw [show (971 : ℤ) = 970 + 1 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
        ring
      linarith
    rcases le_total 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0] at hlt_mid
      rw [abs_of_nonneg (by rw [← rn_zero M]; exact rn_mono M hx0)]
      exact hpos_le x hx0 hlt_mid
    · rw [abs_of_nonpos hx0] at hlt_mid
      have hle : M.rn (-x) ≤ omegaMax := hpos_le (-x) (by linarith) hlt_mid
      rw [rn_neg] at hle
      have hneg_rn : M.rn x ≤ 0 := by rw [← rn_zero M]; exact rn_mono M hx0
      rw [abs_of_nonpos hneg_rn]
      linarith
  unfold roundRNVal
  rw [dif_pos hbd]; trivial

private lemma val_abs_le_om {v : Float64Val} (hv : v.IsFin) : |v.val| ≤ omegaMax := by
  cases v with
  | finite x hx => exact hx.2
  | _ => simp [Float64Val.IsFin] at hv

private lemma add_rn_isFin_args (M : ArithModel) {a b : Float64Val}
    (h : (M.add_rn a b).IsFin) : a.IsFin ∧ b.IsFin := by
  rw [M.add_rn_eq] at h
  cases a <;> cases b <;> simp [ieeeAdd, Float64Val.IsFin] at h ⊢

private lemma sub_rn_isFin_args (M : ArithModel) {a b : Float64Val}
    (h : (M.sub_rn a b).IsFin) : a.IsFin ∧ b.IsFin := by
  rw [M.sub_rn_eq] at h
  cases a <;> cases b <;> simp [ieeeAdd, Float64Val.neg, Float64Val.IsFin] at h ⊢

private lemma mul_rn_isFin_args (M : ArithModel) {a b : Float64Val}
    (h : (M.mul_rn a b).IsFin) : a.IsFin ∧ b.IsFin := by
  rw [M.mul_rn_eq] at h
  cases a <;> cases b <;> simp [ieeeMul, Float64Val.IsFin] at h ⊢
  all_goals split_ifs at h <;> simp at h

private lemma fma_rn_isFin_args (M : ArithModel) {a b c : Float64Val}
    (h : (M.fma_rn a b c).IsFin) : a.IsFin ∧ b.IsFin ∧ c.IsFin := by
  rw [M.fma_rn_eq] at h
  cases a <;> cases b <;> cases c <;>
    simp [ieeeFma, ieeeMul, ieeeAdd, Float64Val.IsFin] at h ⊢
  all_goals try (split_ifs at h <;> simp at h)

private lemma add_rn_val (M : ArithModel) {a b : Float64Val}
    (h : (M.add_rn a b).IsFin) : (M.add_rn a b).val = M.rn (a.val + b.val) := by
  have ⟨ha, hb⟩ := add_rn_isFin_args M h
  cases a with
  | finite av hav =>
    cases b with
    | finite bv hbv =>
      have heq : M.add_rn (.finite av hav) (.finite bv hbv) = roundRNVal M.rn M.rn_mem (av + bv) := by
        rw [M.add_rn_eq]; rfl
      rw [heq] at h ⊢
      unfold roundRNVal at h ⊢
      by_cases hbd : |M.rn (av + bv)| ≤ omegaMax
      · rw [dif_pos hbd]; rfl
      · rw [dif_neg hbd] at h; split_ifs at h <;> simp [Float64Val.IsFin] at h
    | _ => simp [Float64Val.IsFin] at hb
  | _ => simp [Float64Val.IsFin] at ha

private lemma sub_rn_val (M : ArithModel) {a b : Float64Val}
    (h : (M.sub_rn a b).IsFin) : (M.sub_rn a b).val = M.rn (a.val - b.val) := by
  have ⟨ha, hb⟩ := sub_rn_isFin_args M h
  cases a with
  | finite av hav =>
    cases b with
    | finite bv hbv =>
      have heq : M.sub_rn (.finite av hav) (.finite bv hbv) = roundRNVal M.rn M.rn_mem (av - bv) := by
        rw [M.sub_rn_eq]
        change ieeeAdd (roundRNVal M.rn M.rn_mem) (.finite av hav) (.finite (-bv) _) = _
        simp only [ieeeAdd, ← sub_eq_add_neg]
      rw [heq] at h ⊢
      unfold roundRNVal at h ⊢
      by_cases hbd : |M.rn (av - bv)| ≤ omegaMax
      · rw [dif_pos hbd]; rfl
      · rw [dif_neg hbd] at h; split_ifs at h <;> simp [Float64Val.IsFin] at h
    | _ => simp [Float64Val.IsFin] at hb
  | _ => simp [Float64Val.IsFin] at ha

private lemma mul_rn_val (M : ArithModel) {a b : Float64Val}
    (h : (M.mul_rn a b).IsFin) : (M.mul_rn a b).val = M.rn (a.val * b.val) := by
  have ⟨ha, hb⟩ := mul_rn_isFin_args M h
  cases a with
  | finite av hav =>
    cases b with
    | finite bv hbv =>
      have heq : M.mul_rn (.finite av hav) (.finite bv hbv) = roundRNVal M.rn M.rn_mem (av * bv) := by
        rw [M.mul_rn_eq]; rfl
      rw [heq] at h ⊢
      unfold roundRNVal at h ⊢
      by_cases hbd : |M.rn (av * bv)| ≤ omegaMax
      · rw [dif_pos hbd]; rfl
      · rw [dif_neg hbd] at h; split_ifs at h <;> simp [Float64Val.IsFin] at h
    | _ => simp [Float64Val.IsFin] at hb
  | _ => simp [Float64Val.IsFin] at ha

private lemma add_rn_isFin_of_le (M : ArithModel) {a b : Float64Val}
    (ha : a.IsFin) (hb : b.IsFin) (hle : |a.val + b.val| ≤ omegaMax * (1 + u / 2)) :
    (M.add_rn a b).IsFin := by
  cases a with
  | finite av hav =>
    cases b with
    | finite bv hbv =>
      rw [M.add_rn_eq]; exact rn_isFin_of_abs_le_om_half M hle
    | _ => simp [Float64Val.IsFin] at hb
  | _ => simp [Float64Val.IsFin] at ha

private lemma sub_rn_isFin_of_le (M : ArithModel) {a b : Float64Val}
    (ha : a.IsFin) (hb : b.IsFin) (hle : |a.val - b.val| ≤ omegaMax * (1 + u / 2)) :
    (M.sub_rn a b).IsFin := by
  cases a with
  | finite av hav =>
    cases b with
    | finite bv hbv =>
      rw [M.sub_rn_eq]
      change (roundRNVal M.rn M.rn_mem (av + -bv)).IsFin
      rw [← sub_eq_add_neg]
      exact rn_isFin_of_abs_le_om_half M hle
    | _ => simp [Float64Val.IsFin] at hb
  | _ => simp [Float64Val.IsFin] at ha

private lemma mul_rn_isFin_of_le (M : ArithModel) {a b : Float64Val}
    (ha : a.IsFin) (hb : b.IsFin) (hle : |a.val * b.val| ≤ omegaMax * (1 + u / 2)) :
    (M.mul_rn a b).IsFin := by
  cases a with
  | finite av hav =>
    cases b with
    | finite bv hbv =>
      rw [M.mul_rn_eq]; exact rn_isFin_of_abs_le_om_half M hle
    | _ => simp [Float64Val.IsFin] at hb
  | _ => simp [Float64Val.IsFin] at ha

private lemma mul_rn_isFin_of_sq_isFin (M : ArithModel) {a b : Float64Val}
    (ha : (M.mul_rn a a).IsFin) (hb : (M.mul_rn b b).IsFin) :
    (M.mul_rn a b).IsFin := by
  have haf := (mul_rn_isFin_args M ha).1
  have hbf := (mul_rn_isFin_args M hb).1
  cases a with
  | finite av hav =>
    cases b with
    | finite bv hbv =>
      have hsqa : |M.rn (av * av)| ≤ omegaMax := by
        have h := val_abs_le_om ha; rw [mul_rn_val M ha] at h; exact h
      have hsqb : |M.rn (bv * bv)| ≤ omegaMax := by
        have h := val_abs_le_om hb; rw [mul_rn_val M hb] at h; exact h
      have hle_max : |av * bv| ≤ max (av * av) (bv * bv) := by
        rw [abs_mul]
        rcases le_total |av| |bv| with h | h
        · exact le_trans (mul_le_mul_of_nonneg_right h (abs_nonneg _))
            (by rw [abs_mul_abs_self]; exact le_max_right _ _)
        · exact le_trans (mul_le_mul_of_nonneg_left h (abs_nonneg _))
            (by rw [abs_mul_abs_self]; exact le_max_left _ _)
      have hbd : |M.rn (av * bv)| ≤ omegaMax := by
        rcases le_total (av * av) (bv * bv) with h | h
        · have hle : |av * bv| ≤ bv * bv := by rwa [max_eq_right h] at hle_max
          have h1 : M.rn (av * bv) ≤ M.rn (bv * bv) := rn_mono M (le_trans (le_abs_self _) hle)
          have h2 : M.rn (-(av * bv)) ≤ M.rn (bv * bv) := rn_mono M (le_trans (neg_le_abs _) hle)
          rw [rn_neg] at h2
          exact abs_le.mpr ⟨by linarith [(abs_le.mp hsqb).2], by linarith [(abs_le.mp hsqb).2]⟩
        · have hle : |av * bv| ≤ av * av := by rwa [max_eq_left h] at hle_max
          have h1 : M.rn (av * bv) ≤ M.rn (av * av) := rn_mono M (le_trans (le_abs_self _) hle)
          have h2 : M.rn (-(av * bv)) ≤ M.rn (av * av) := rn_mono M (le_trans (neg_le_abs _) hle)
          rw [rn_neg] at h2
          exact abs_le.mpr ⟨by linarith [(abs_le.mp hsqa).2], by linarith [(abs_le.mp hsqa).2]⟩
      rw [M.mul_rn_eq]; change (roundRNVal M.rn M.rn_mem (av * bv)).IsFin
      unfold roundRNVal; rw [dif_pos hbd]; trivial
    | _ => simp [Float64Val.IsFin] at hbf
  | _ => simp [Float64Val.IsFin] at haf

private lemma rn_add_self_exact (M : ArithModel) {a : ℝ} (ha : IsFloat64 a)
    (_hbd : |2 * a| ≤ omegaMax) :
    M.rn (a + a) = 2 * a := by
  have heq : a + a = a * (2 : ℝ) ^ (1 : ℤ) := by norm_num; ring
  rw [heq]
  by_cases hsm : |a * (2 : ℝ) ^ (1 : ℤ)| < (2 : ℝ) ^ (-1022 : ℤ)
  · have hsm' : |a + a| ≤ (2 : ℝ) ^ (-1021 : ℤ) := by
      rw [heq]
      exact le_trans hsm.le (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    have hd := ((rnd_01 M).2.2.2.2 a a ha.1 ha.1).2.2.2.2 hsm'
    rw [heq] at hd; linarith
  · push Not at hsm
    exact ((rnd_03 M a 1 ha.1 (Or.inr hsm)).2).trans (by norm_num; ring)

private lemma mul_rn_nonneg_of_nonneg (M : ArithModel) {a b : Float64Val}
    (ha : 0 ≤ a.val) (hb : 0 ≤ b.val) (hfin : (M.mul_rn a b).IsFin) :
    0 ≤ (M.mul_rn a b).val := by
  rw [mul_rn_val M hfin, ← rn_zero M]
  exact rn_mono M (mul_nonneg ha hb)

private lemma add_rn_nonneg_of_nonneg (M : ArithModel) {a b : Float64Val}
    (ha : 0 ≤ a.val) (hb : 0 ≤ b.val) (hfin : (M.add_rn a b).IsFin) :
    0 ≤ (M.add_rn a b).val := by
  rw [add_rn_val M hfin, ← rn_zero M]
  exact rn_mono M (add_nonneg ha hb)

private lemma sub_rn_not_posInf_of_nonneg (M : ArithModel) {a b : Float64Val}
    (ha : a.IsFin) (hb : b.IsFin) (hbn : 0 ≤ b.val) :
    M.sub_rn a b ≠ .posInf := by
  cases a with
  | finite av hav =>
    cases b with
    | finite bv hbv =>
      intro h
      rw [M.sub_rn_eq] at h
      change roundRNVal M.rn M.rn_mem (av + -bv) = .posInf at h
      unfold roundRNVal at h
      split_ifs at h with hbd hpos
      have h1 : M.rn (av + -bv) ≤ omegaMax := by
        have : M.rn (av + -bv) ≤ M.rn av := rn_mono M (by change 0 ≤ bv at hbn; linarith)
        rw [rn_id M hav.1] at this
        exact le_trans this (abs_le.mp hav.2).2
      have h2 : M.rn (av + -bv) ≥ -omegaMax := by
        have hnn : 0 ≤ M.rn (av + -bv) := by rw [← rn_zero M]; exact rn_mono M hpos.le
        linarith [omegaMax_pos]
      exact hbd (abs_le.mpr ⟨h2, h1⟩)
    | _ => simp [Float64Val.IsFin] at hb
  | _ => simp [Float64Val.IsFin] at ha

private lemma sub_rn_not_posInf_of_le (M : ArithModel) {a b : Float64Val}
    (ha : a.IsFin) (hb : b.IsFin) (hle : a.val - b.val ≤ omegaMax * (1 + u / 2)) :
    M.sub_rn a b ≠ .posInf := by
  cases a with
  | finite av hav =>
    cases b with
    | finite bv hbv =>
      intro h
      rw [M.sub_rn_eq] at h
      change roundRNVal M.rn M.rn_mem (av + -bv) = .posInf at h
      unfold roundRNVal at h
      split_ifs at h with hbd hpos
      have hfin := rn_isFin_of_abs_le_om_half M (x := av - bv) (by
        rw [abs_of_pos (by linarith : 0 < av - bv)]; exact hle)
      unfold roundRNVal at hfin
      rw [sub_eq_add_neg] at hfin
      rw [dif_neg hbd] at hfin
      split_ifs at hfin <;> simp [Float64Val.IsFin] at hfin
    | _ => simp [Float64Val.IsFin] at hb
  | _ => simp [Float64Val.IsFin] at ha

private lemma sub_rn_not_nan (M : ArithModel) {a b : Float64Val}
    (ha : a.IsFin) (hb : b.IsFin) : M.sub_rn a b ≠ .nan := by
  cases a with
  | finite av hav =>
    cases b with
    | finite bv hbv =>
      rw [M.sub_rn_eq]; change roundRNVal M.rn M.rn_mem (av + -bv) ≠ .nan
      unfold roundRNVal; split_ifs <;> simp
    | _ => simp [Float64Val.IsFin] at hb
  | _ => simp [Float64Val.IsFin] at ha

private lemma add_rn_not_nan (M : ArithModel) {a b : Float64Val}
    (ha : a.IsFin) (hb : b.IsFin) : M.add_rn a b ≠ .nan := by
  cases a with
  | finite av hav =>
    cases b with
    | finite bv hbv =>
      rw [M.add_rn_eq]; change roundRNVal M.rn M.rn_mem (av + bv) ≠ .nan
      unfold roundRNVal; split_ifs <;> simp
    | _ => simp [Float64Val.IsFin] at hb
  | _ => simp [Float64Val.IsFin] at ha

private lemma sub_rn_negInf_of_negInf_left (M : ArithModel) {b : Float64Val} (hb : b.IsFin) :
    M.sub_rn .negInf b = .negInf := by
  cases b with
  | finite bv hbv => rw [M.sub_rn_eq]; simp [ieeeAdd, Float64Val.neg]
  | _ => simp [Float64Val.IsFin] at hb

private lemma norm_sq_eq (z : CF) : ‖z.val‖ ^ 2 = z.1.val ^ 2 + z.2.val ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  change z.1.val * z.1.val + z.2.val * z.2.val = _; ring

private lemma norm_le_norm1 (z : CF) : ‖z.val‖ ≤ z.norm1 := by
  have h1 : ‖z.val‖ ^ 2 ≤ z.norm1 ^ 2 := by
    rw [norm_sq_eq]; unfold CF.norm1
    nlinarith [abs_nonneg z.1.val, abs_nonneg z.2.val, sq_abs z.1.val, sq_abs z.2.val]
  exact (sq_le_sq₀ (norm_nonneg z.val) (add_nonneg (abs_nonneg z.1.val) (abs_nonneg z.2.val))).mp h1

private lemma norm1_le_two_norm (z : CF) : z.norm1 ≤ (3 / 2 : ℝ) * ‖z.val‖ := by
  have h1 : z.norm1 ^ 2 ≤ ((3 / 2 : ℝ) * ‖z.val‖) ^ 2 := by
    rw [mul_pow, norm_sq_eq]; unfold CF.norm1
    nlinarith [sq_nonneg (|z.1.val| - |z.2.val|), sq_abs z.1.val, sq_abs z.2.val]
  exact (sq_le_sq₀ (add_nonneg (abs_nonneg z.1.val) (abs_nonneg z.2.val))
    (mul_nonneg (by norm_num) (norm_nonneg z.val))).mp h1

private lemma sq_sum_le_of_rn_sq_sum (M : ArithModel) {a b : Float64Val}
    (hfin : (M.add_rn (M.mul_rn a a) (M.mul_rn b b)).IsFin) :
    a.val ^ 2 + b.val ^ 2 ≤
      (M.add_rn (M.mul_rn a a) (M.mul_rn b b)).val * (1 + (21 / 10 : ℝ) * u) + 2 * etaMin := by
  have ⟨hsqa, hsqb⟩ := add_rn_isFin_args M hfin
  have ha2 : (M.mul_rn a a).val = M.rn (a.val * a.val) := mul_rn_val M hsqa
  have hb2 : (M.mul_rn b b).val = M.rn (b.val * b.val) := mul_rn_val M hsqb
  have hm : (M.add_rn (M.mul_rn a a) (M.mul_rn b b)).val =
      M.rn ((M.mul_rn a a).val + (M.mul_rn b b).val) := add_rn_val M hfin
  have h1 := rn_abs_err M (a.val * a.val)
  have h2 := rn_abs_err M (b.val * b.val)
  have h3 := rn_abs_err M ((M.mul_rn a a).val + (M.mul_rn b b).val)
  rw [abs_of_nonneg (mul_self_nonneg a.val)] at h1
  rw [abs_of_nonneg (mul_self_nonneg b.val)] at h2
  have hsqa_nn : 0 ≤ (M.mul_rn a a).val := by
    rw [ha2, ← rn_zero M]; exact rn_mono M (mul_self_nonneg _)
  have hsqb_nn : 0 ≤ (M.mul_rn b b).val := by
    rw [hb2, ← rn_zero M]; exact rn_mono M (mul_self_nonneg _)
  rw [abs_of_nonneg (add_nonneg hsqa_nn hsqb_nn)] at h3
  have hm_nn : 0 ≤ (M.add_rn (M.mul_rn a a) (M.mul_rn b b)).val :=
    add_rn_nonneg_of_nonneg M hsqa_nn hsqb_nn hfin
  set m := (M.add_rn (M.mul_rn a a) (M.mul_rn b b)).val
  have hstep1 : (1 - u) * ((M.mul_rn a a).val + (M.mul_rn b b).val) ≤ m + etaMin / 2 := by
    linarith [(abs_le.mp h3).1, hm]
  have hstep2 : (1 - u) * (a.val ^ 2 + b.val ^ 2) ≤ (M.mul_rn a a).val + (M.mul_rn b b).val + etaMin := by
    have ha' : (1 - u) * a.val ^ 2 ≤ (M.mul_rn a a).val + etaMin / 2 := by
      have hsq : a.val * a.val = a.val ^ 2 := (sq _).symm
      rw [hsq] at h1 ha2; linarith [(abs_le.mp h1).1, ha2]
    have hb' : (1 - u) * b.val ^ 2 ≤ (M.mul_rn b b).val + etaMin / 2 := by
      have hsq : b.val * b.val = b.val ^ 2 := (sq _).symm
      rw [hsq] at h2 hb2; linarith [(abs_le.mp h2).1, hb2]
    linarith
  have hu_sm : u ≤ (1 : ℝ) / 10 ^ 10 := by norm_num [u]
  have hmul : (1 - u) ^ 2 * (a.val ^ 2 + b.val ^ 2) ≤ m + (3 / 2 : ℝ) * etaMin := by
    have h1u : 0 ≤ 1 - u := by linarith
    have h := mul_le_mul_of_nonneg_left hstep2 h1u
    have hl : (1 - u) * ((1 - u) * (a.val ^ 2 + b.val ^ 2)) =
        (1 - u) ^ 2 * (a.val ^ 2 + b.val ^ 2) := by ring
    have hr : (1 - u) * ((M.mul_rn a a).val + (M.mul_rn b b).val + etaMin) =
        (1 - u) * ((M.mul_rn a a).val + (M.mul_rn b b).val) + (1 - u) * etaMin := by ring
    rw [hl, hr] at h
    have he : (1 - u) * etaMin ≤ etaMin := by nlinarith [u_pos, etaMin_pos]
    linarith [h, hstep1, he]
  have hcoef : 1 ≤ (1 - u) ^ 2 * (1 + (21 / 10 : ℝ) * u) := by
    have : (1 - u) ^ 2 * (1 + (21 / 10 : ℝ) * u) = 1 + (1 / 10 : ℝ) * u - (32 / 10 : ℝ) * u ^ 2 + (21 / 10 : ℝ) * u ^ 3 := by ring
    rw [this]; nlinarith [u_pos, pow_nonneg u_pos.le 3]
  have h1 := mul_le_mul_of_nonneg_right hmul (by linarith [u_pos] : 0 ≤ 1 + (21 / 10 : ℝ) * u)
  have h2 := mul_le_mul_of_nonneg_right hcoef (add_nonneg (sq_nonneg a.val) (sq_nonneg b.val))
  nlinarith [etaMin_pos]

private lemma cauchy_2d (a b c d : ℝ) :
    |a * c + b * d| ≤ Real.sqrt (a ^ 2 + b ^ 2) * Real.sqrt (c ^ 2 + d ^ 2) := by
  rw [← Real.sqrt_mul (by positivity)]
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (a * d - b * c)])

private lemma cauchy_2d_abs (a b c d : ℝ) :
    |a * c| + |b * d| ≤ Real.sqrt (a ^ 2 + b ^ 2) * Real.sqrt (c ^ 2 + d ^ 2) := by
  have h := cauchy_2d |a| |b| |c| |d|
  rw [sq_abs, sq_abs, sq_abs, sq_abs,
    abs_of_nonneg (add_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)))] at h
  simpa [abs_mul] using h

private lemma sq_sum_val_nonneg (M : ArithModel) {a b : Float64Val}
    (hfin : (M.add_rn (M.mul_rn a a) (M.mul_rn b b)).IsFin) :
    0 ≤ (M.add_rn (M.mul_rn a a) (M.mul_rn b b)).val := by
  have ⟨hsqa, hsqb⟩ := add_rn_isFin_args M hfin
  have h1 : 0 ≤ (M.mul_rn a a).val := by
    rw [mul_rn_val M hsqa, ← rn_zero M]; exact rn_mono M (mul_self_nonneg _)
  have h2 : 0 ≤ (M.mul_rn b b).val := by
    rw [mul_rn_val M hsqb, ← rn_zero M]; exact rn_mono M (mul_self_nonneg _)
  exact add_rn_nonneg_of_nonneg M h1 h2 hfin

private lemma t3_isFin (M : ArithModel) {sc : Float64Val} (hsc : sc.IsFin) :
    (M.fma_rn sc (toFloat M (16 * u)) (toFloat M (1 / 10 ^ 290))).IsFin := by
  have h16u : IsFloat64 (16 * u) :=
    ⟨⟨16, -53, by norm_num, by norm_num, by norm_num [u]⟩, by
      rw [abs_of_nonneg (mul_nonneg (by norm_num) u_pos.le)]
      exact le_trans (by norm_num [u]) one_le_omegaMax⟩
  have h16 : (toFloat M (16 * u)).IsFin := by
    unfold toFloat roundRNVal
    rw [dif_pos (by rw [rn_id M h16u.1]; exact h16u.2)]; trivial
  have h290_nn : 0 ≤ M.rn (1 / 10 ^ 290) := by rw [← rn_zero M]; exact rn_mono M (by positivity)
  have h290_le1 : M.rn (1 / 10 ^ 290) ≤ 1 := by
    have h1 := RoundingBallsAux.isFloat64_one
    have hm := rn_mono M (show (1 : ℝ) / 10 ^ 290 ≤ 1 by
      exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))
    rwa [rn_id M h1.1] at hm
  have h290_bd : |M.rn (1 / 10 ^ 290)| ≤ omegaMax := by
    rw [abs_of_nonneg h290_nn]; exact le_trans h290_le1 one_le_omegaMax
  have h290_fin : (toFloat M (1 / 10 ^ 290)).IsFin := by
    unfold toFloat roundRNVal; rw [dif_pos h290_bd]; trivial
  cases hs : sc with
  | finite sv hsv =>
    cases h16' : toFloat M (16 * u) with
    | finite c16 hc16 =>
      cases h290' : toFloat M (1 / 10 ^ 290) with
      | finite c290 hc290 =>
        have h16eq : c16 = 16 * u := by
          unfold toFloat roundRNVal at h16'
          rw [dif_pos (by rw [rn_id M h16u.1]; exact h16u.2)] at h16'
          have hc := (Float64Val.finite.inj h16').symm
          rwa [rn_id M h16u.1] at hc
        have h290le : |c290| ≤ 1 := by
          unfold toFloat roundRNVal at h290'
          rw [dif_pos h290_bd] at h290'
          have hc := (Float64Val.finite.inj h290').symm
          rw [hc, abs_of_nonneg h290_nn]; exact h290_le1
        rw [M.fma_rn_eq]
        change (roundRNVal M.rn M.rn_mem (sv * c16 + c290)).IsFin
        apply rn_isFin_of_abs_le_om_half M
        rw [h16eq]
        have hsv_le : |sv| ≤ omegaMax := hsv.2
        have h1 : |sv * (16 * u) + c290| ≤ |sv| * (16 * u) + |c290| := by
          calc |sv * (16 * u) + c290| ≤ |sv * (16 * u)| + |c290| := abs_add_le _ _
            _ = |sv| * (16 * u) + |c290| := by
                rw [abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) u_pos.le)]
        have h16u_sm : 16 * u ≤ 1 / 2 := by norm_num [u]
        have hterm1 : |sv| * (16 * u) ≤ omegaMax * (1 / 2) :=
          mul_le_mul hsv_le h16u_sm (mul_nonneg (by norm_num) u_pos.le) omegaMax_pos.le
        have h2 : (1 : ℝ) ≤ omegaMax / 2 := by linarith [two_le_omegaMax]
        have h3 : 0 ≤ omegaMax * (u / 2) := mul_nonneg omegaMax_pos.le (div_nonneg u_pos.le (by norm_num))
        linarith only [h1, hterm1, h290le, h2, h3]
      | _ => rw [h290'] at h290_fin; exact h290_fin.elim
    | _ => rw [h16'] at h16; exact h16.elim
  | _ => rw [hs] at hsc; exact hsc.elim

private lemma bracket_mul_bd {b e : Float64Val} {B N E : ℝ}
    (hB_err : |b.val - B| ≤ (21 / 10 : ℝ) * u * N + 2 * etaMin)
    (hB_le : |B| ≤ N) (he_le : |e.val| ≤ E) (he_om : |e.val| ≤ omegaMax) :
    |b.val * e.val| ≤ (1 + (21 / 10 : ℝ) * u) * (N * E) + 2 * etaMin * omegaMax := by
  have h1 : |b.val| ≤ (1 + (21 / 10 : ℝ) * u) * N + 2 * etaMin := by
    linarith only [abs_sub_abs_le_abs_sub b.val B, hB_err, hB_le]
  have hN_nn : 0 ≤ N := le_trans (abs_nonneg B) hB_le
  have hc_nn : 0 ≤ (1 + (21 / 10 : ℝ) * u) * N :=
    mul_nonneg (by linarith only [u_pos]) hN_nn
  rw [abs_mul]
  calc |b.val| * |e.val|
      ≤ ((1 + (21 / 10 : ℝ) * u) * N + 2 * etaMin) * |e.val| :=
        mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    _ = (1 + (21 / 10 : ℝ) * u) * N * |e.val| + 2 * etaMin * |e.val| := by ring
    _ ≤ (1 + (21 / 10 : ℝ) * u) * N * E + 2 * etaMin * omegaMax :=
        add_le_add (mul_le_mul_of_nonneg_left he_le hc_nn)
          (mul_le_mul_of_nonneg_left he_om (by linarith only [etaMin_pos]))
    _ = (1 + (21 / 10 : ℝ) * u) * (N * E) + 2 * etaMin * omegaMax := by ring

private lemma two_mul_bd (M : ArithModel) {a b c : Float64Val}
    (h1 : (M.mul_rn a b).IsFin) (h2 : (M.mul_rn (M.mul_rn a b) c).IsFin) :
    |(M.mul_rn (M.mul_rn a b) c).val| ≤
      (1 + (21 / 10 : ℝ) * u) * |a.val * b.val * c.val| + 2 * etaMin * omegaMax := by
  have hu_sm : u ≤ (1 : ℝ) / 10 ^ 10 := by norm_num [u]
  have hc_fin := (mul_rn_isFin_args M h2).2
  have hr1 : |(M.mul_rn a b).val - a.val * b.val| ≤ u * |a.val * b.val| + etaMin / 2 := by
    have h := rn_abs_err M (a.val * b.val); rwa [← mul_rn_val M h1] at h
  have hr2 : |(M.mul_rn (M.mul_rn a b) c).val - (M.mul_rn a b).val * c.val| ≤
      u * |(M.mul_rn a b).val * c.val| + etaMin / 2 := by
    have h := rn_abs_err M ((M.mul_rn a b).val * c.val); rwa [← mul_rn_val M h2] at h
  have hm1 : |(M.mul_rn a b).val| ≤ (1 + u) * |a.val * b.val| + etaMin / 2 := by
    linarith only [abs_sub_abs_le_abs_sub (M.mul_rn a b).val (a.val * b.val), hr1]
  have hm2 : |(M.mul_rn (M.mul_rn a b) c).val| ≤
      (1 + u) * |(M.mul_rn a b).val * c.val| + etaMin / 2 := by
    linarith only [abs_sub_abs_le_abs_sub (M.mul_rn (M.mul_rn a b) c).val ((M.mul_rn a b).val * c.val), hr2]
  rw [abs_mul] at hm2
  have hmul := mul_le_mul_of_nonneg_right hm1 (abs_nonneg c.val)
  have hc_le := val_abs_le_om hc_fin
  have h_abs : |a.val * b.val| * |c.val| = |a.val * b.val * c.val| := (abs_mul _ _).symm
  have h_u2 : u * u ≤ u / 10 := by nlinarith only [u_pos, hu_sm]
  have h_e_le : etaMin * |c.val| ≤ etaMin * omegaMax := mul_le_mul_of_nonneg_left hc_le etaMin_pos.le
  have h_e1 : etaMin ≤ etaMin * omegaMax := by nlinarith only [one_le_omegaMax, etaMin_pos]
  nlinarith only [hm2, hmul, h_abs, h_u2, h_e_le, h_e1, u_pos, hu_sm, etaMin_pos, omegaMax_pos,
    abs_nonneg c.val, abs_nonneg (a.val * b.val * c.val)]

private lemma triple_step (M : ArithModel) (e12 e13 e23 : CF)
    (he13 : e13.IsFin)
    (hm12_fin : (M.add_rn (M.mul_rn e12.1 e12.1) (M.mul_rn e12.2 e12.2)).IsFin)
    (hm23_fin : (M.add_rn (M.mul_rn e23.1 e23.1) (M.mul_rn e23.2 e23.2)).IsFin)
    (hm12_le : (M.add_rn (M.mul_rn e12.1 e12.1) (M.mul_rn e12.2 e12.2)).val ≤
      omegaMax * (1 - (97 / 10 : ℝ) * u))
    (hG_quarter : ‖e12.val‖ * ‖e13.val‖ * ‖e23.val‖ ≤ (1 / 4 : ℝ) * omegaMax * (1 + 10 * u)) :
    let p1 := M.mul_rn e12.1 e23.1
    let p2 := M.mul_rn e12.2 e23.2
    let p3 := M.mul_rn e12.1 e23.2
    let p4 := M.mul_rn e12.2 e23.1
    let b1 := M.sub_rn p1 p2
    let b2 := M.add_rn p3 p4
    let t1 := M.mul_rn b1 e13.1
    let t2 := M.mul_rn b2 e13.2
    let tr := M.add_rn t1 t2
    let tw := M.add_rn tr tr
    b1.IsFin ∧ b2.IsFin ∧ t1.IsFin ∧ t2.IsFin ∧ tr.IsFin ∧ tw.IsFin ∧
      |tw.val| ≤ (1 + (63 / 10 : ℝ) * u) * (2 * (‖e12.val‖ * ‖e13.val‖ * ‖e23.val‖)) + 16 * etaMin * omegaMax := by
  intro p1 p2 p3 p4 b1 b2 t1 t2 tr tw
  have hu_sm : u ≤ (1 : ℝ) / 10 ^ 10 := by norm_num [u]
  set G : ℝ := ‖e12.val‖ * ‖e13.val‖ * ‖e23.val‖
  have hG_nn : 0 ≤ G := by positivity
  have ⟨hsq12x_fin, hsq12y_fin⟩ := add_rn_isFin_args M hm12_fin
  have ⟨hsq23x_fin, hsq23y_fin⟩ := add_rn_isFin_args M hm23_fin
  have hp1_fin : p1.IsFin := mul_rn_isFin_of_sq_isFin M hsq12x_fin hsq23x_fin
  have hp2_fin : p2.IsFin := mul_rn_isFin_of_sq_isFin M hsq12y_fin hsq23y_fin
  have hp3_fin : p3.IsFin := mul_rn_isFin_of_sq_isFin M hsq12x_fin hsq23y_fin
  have hp4_fin : p4.IsFin := mul_rn_isFin_of_sq_isFin M hsq12y_fin hsq23x_fin
  have he12_sq_le : ‖e12.val‖ ^ 2 ≤ omegaMax * (1 - (75 / 10 : ℝ) * u) := by
    have h1 := sq_sum_le_of_rn_sq_sum M hm12_fin
    rw [← norm_sq_eq e12] at h1
    have h2 := mul_le_mul_of_nonneg_right hm12_le (by linarith only [u_pos] : 0 ≤ 1 + (21 / 10 : ℝ) * u)
    have h3 : (1 - (97 / 10 : ℝ) * u) * (1 + (21 / 10 : ℝ) * u) ≤ 1 - (76 / 10 : ℝ) * u := by
      nlinarith only [u_pos]
    have h4 : omegaMax * (1 - (97 / 10 : ℝ) * u) * (1 + (21 / 10 : ℝ) * u) ≤
        omegaMax * (1 - (76 / 10 : ℝ) * u) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h3 omegaMax_pos.le
    have h5 : 2 * etaMin ≤ (1 / 10 : ℝ) * u * omegaMax := by
      nlinarith only [etaMin_le_tiny_u_om, u_pos, omegaMax_pos]
    linarith only [h1, h2, h4, h5]
  have he23_sq_le : ‖e23.val‖ ^ 2 ≤ omegaMax * (1 + (22 / 10 : ℝ) * u) := by
    have h1 := sq_sum_le_of_rn_sq_sum M hm23_fin
    rw [← norm_sq_eq e23] at h1
    have hm23_le := (abs_le.mp (val_abs_le_om hm23_fin)).2
    have h2 := mul_le_mul_of_nonneg_right hm23_le (by linarith only [u_pos] : 0 ≤ 1 + (21 / 10 : ℝ) * u)
    have h3 : 2 * etaMin ≤ (1 / 10 : ℝ) * u * omegaMax := by
      nlinarith only [etaMin_le_tiny_u_om, u_pos, omegaMax_pos]
    linarith only [h1, h2, h3]
  have he12_e23_le : ‖e12.val‖ * ‖e23.val‖ ≤ omegaMax * (1 - (26 / 10 : ℝ) * u) := by
    have hsq : (‖e12.val‖ * ‖e23.val‖) ^ 2 ≤ (omegaMax * (1 - (26 / 10 : ℝ) * u)) ^ 2 := by
      rw [mul_pow]
      have h1 := mul_le_mul he12_sq_le he23_sq_le (sq_nonneg _)
        (mul_nonneg omegaMax_pos.le (by linarith only [hu_sm]))
      have h2 : (1 - (75 / 10 : ℝ) * u) * (1 + (22 / 10 : ℝ) * u) ≤ (1 - (26 / 10 : ℝ) * u) ^ 2 := by
        nlinarith only [u_pos, hu_sm]
      calc ‖e12.val‖ ^ 2 * ‖e23.val‖ ^ 2
          ≤ omegaMax * (1 - (75 / 10 : ℝ) * u) * (omegaMax * (1 + (22 / 10 : ℝ) * u)) := h1
        _ = omegaMax ^ 2 * ((1 - (75 / 10 : ℝ) * u) * (1 + (22 / 10 : ℝ) * u)) := by ring
        _ ≤ omegaMax ^ 2 * (1 - (26 / 10 : ℝ) * u) ^ 2 := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
        _ = (omegaMax * (1 - (26 / 10 : ℝ) * u)) ^ 2 := by ring
    exact (sq_le_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_nonneg omegaMax_pos.le (by linarith only [hu_sm]))).mp hsq
  have hcs_abs1 : |e12.1.val * e23.1.val| + |e12.2.val * e23.2.val| ≤ ‖e12.val‖ * ‖e23.val‖ := by
    have h := cauchy_2d_abs e12.1.val e12.2.val e23.1.val e23.2.val
    rwa [← norm_sq_eq e12, ← norm_sq_eq e23,
      Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h
  have hcs_abs2 : |e12.1.val * e23.2.val| + |e12.2.val * e23.1.val| ≤ ‖e12.val‖ * ‖e23.val‖ := by
    have h := cauchy_2d_abs e12.1.val e12.2.val e23.2.val e23.1.val
    have hswap : e23.2.val ^ 2 + e23.1.val ^ 2 = ‖e23.val‖ ^ 2 := by rw [norm_sq_eq]; ring
    rwa [← norm_sq_eq e12, hswap, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h
  have hp1_err : |p1.val - e12.1.val * e23.1.val| ≤ u * |e12.1.val * e23.1.val| + etaMin / 2 := by
    have h := rn_abs_err M (e12.1.val * e23.1.val); rwa [← mul_rn_val M hp1_fin] at h
  have hp2_err : |p2.val - e12.2.val * e23.2.val| ≤ u * |e12.2.val * e23.2.val| + etaMin / 2 := by
    have h := rn_abs_err M (e12.2.val * e23.2.val); rwa [← mul_rn_val M hp2_fin] at h
  have hp3_err : |p3.val - e12.1.val * e23.2.val| ≤ u * |e12.1.val * e23.2.val| + etaMin / 2 := by
    have h := rn_abs_err M (e12.1.val * e23.2.val); rwa [← mul_rn_val M hp3_fin] at h
  have hp4_err : |p4.val - e12.2.val * e23.1.val| ≤ u * |e12.2.val * e23.1.val| + etaMin / 2 := by
    have h := rn_abs_err M (e12.2.val * e23.1.val); rwa [← mul_rn_val M hp4_fin] at h
  have hprod_sum1 : |p1.val| + |p2.val| ≤ (1 + u) * (‖e12.val‖ * ‖e23.val‖) + etaMin := by
    have h1 : |p1.val| ≤ (1 + u) * |e12.1.val * e23.1.val| + etaMin / 2 := by
      linarith only [abs_sub_abs_le_abs_sub p1.val (e12.1.val * e23.1.val), hp1_err]
    have h2 : |p2.val| ≤ (1 + u) * |e12.2.val * e23.2.val| + etaMin / 2 := by
      linarith only [abs_sub_abs_le_abs_sub p2.val (e12.2.val * e23.2.val), hp2_err]
    have h3 := mul_le_mul_of_nonneg_left hcs_abs1 (by linarith only [u_pos] : 0 ≤ 1 + u)
    linarith only [h1, h2, h3]
  have hprod_sum2 : |p3.val| + |p4.val| ≤ (1 + u) * (‖e12.val‖ * ‖e23.val‖) + etaMin := by
    have h1 : |p3.val| ≤ (1 + u) * |e12.1.val * e23.2.val| + etaMin / 2 := by
      linarith only [abs_sub_abs_le_abs_sub p3.val (e12.1.val * e23.2.val), hp3_err]
    have h2 : |p4.val| ≤ (1 + u) * |e12.2.val * e23.1.val| + etaMin / 2 := by
      linarith only [abs_sub_abs_le_abs_sub p4.val (e12.2.val * e23.1.val), hp4_err]
    have h3 := mul_le_mul_of_nonneg_left hcs_abs2 (by linarith only [u_pos] : 0 ≤ 1 + u)
    linarith only [h1, h2, h3]
  have hbound : (1 + u) * (‖e12.val‖ * ‖e23.val‖) + etaMin ≤ omegaMax * (1 + u / 2) := by
    have h2 := mul_le_mul_of_nonneg_left he12_e23_le (by linarith only [u_pos] : 0 ≤ 1 + u)
    have h3 : (1 + u) * (1 - (26 / 10 : ℝ) * u) ≤ 1 - (16 / 10 : ℝ) * u := by nlinarith only [u_pos]
    have h4 : (1 + u) * (omegaMax * (1 - (26 / 10 : ℝ) * u)) ≤ omegaMax * (1 - (16 / 10 : ℝ) * u) := by
      rw [show (1 + u) * (omegaMax * (1 - (26 / 10 : ℝ) * u)) =
        omegaMax * ((1 + u) * (1 - (26 / 10 : ℝ) * u)) by ring]
      exact mul_le_mul_of_nonneg_left h3 omegaMax_pos.le
    have h5 : etaMin ≤ omegaMax * u := by nlinarith only [etaMin_le_tiny_u_om, u_pos, omegaMax_pos]
    have h6 : omegaMax * (1 - (16 / 10 : ℝ) * u) + omegaMax * u ≤ omegaMax * (1 + u / 2) := by
      nlinarith only [u_pos, omegaMax_pos]
    linarith only [h2, h4, h5, h6]
  have hb1_fin : b1.IsFin := sub_rn_isFin_of_le M hp1_fin hp2_fin (le_trans (abs_sub _ _) (le_trans hprod_sum1 hbound))
  have hb2_fin : b2.IsFin := add_rn_isFin_of_le M hp3_fin hp4_fin (le_trans (abs_add_le _ _) (le_trans hprod_sum2 hbound))
  set B1 : ℝ := e12.1.val * e23.1.val - e12.2.val * e23.2.val
  set B2 : ℝ := e12.1.val * e23.2.val + e12.2.val * e23.1.val
  have hnm_nn : 0 ≤ ‖e12.val‖ * ‖e23.val‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hu2 : u * u ≤ (1 / 10 : ℝ) * u := by nlinarith only [u_pos, hu_sm]
  have hterm_u : u * u * (‖e12.val‖ * ‖e23.val‖) ≤ (1 / 10 : ℝ) * u * (‖e12.val‖ * ‖e23.val‖) :=
    mul_le_mul_of_nonneg_right hu2 hnm_nn
  have hterm_e : u * etaMin ≤ (1 / 2 : ℝ) * etaMin := by nlinarith only [u_pos, hu_sm, etaMin_pos]
  have hB1_err : |b1.val - B1| ≤ (21 / 10 : ℝ) * u * (‖e12.val‖ * ‖e23.val‖) + 2 * etaMin := by
    have hr : |b1.val - (p1.val - p2.val)| ≤ u * |p1.val - p2.val| + etaMin / 2 := by
      have h := rn_abs_err M (p1.val - p2.val); rwa [← sub_rn_val M hb1_fin] at h
    have htri := abs_sub_le b1.val (p1.val - p2.val) B1
    have hsub : |(p1.val - p2.val) - B1| ≤
        |p1.val - e12.1.val * e23.1.val| + |p2.val - e12.2.val * e23.2.val| := by
      have : (p1.val - p2.val) - B1 = (p1.val - e12.1.val * e23.1.val) -
          (p2.val - e12.2.val * e23.2.val) := by simp only [B1]; ring
      rw [this]; exact abs_sub _ _
    have hmul_abs := mul_le_mul_of_nonneg_left (le_trans (abs_sub _ _) hprod_sum1) u_pos.le
    have hmul_cs := mul_le_mul_of_nonneg_left hcs_abs1 u_pos.le
    linarith only [htri, hr, hsub, hp1_err, hp2_err, hmul_abs, hmul_cs, hterm_u, hterm_e]
  have hB2_err : |b2.val - B2| ≤ (21 / 10 : ℝ) * u * (‖e12.val‖ * ‖e23.val‖) + 2 * etaMin := by
    have hr : |b2.val - (p3.val + p4.val)| ≤ u * |p3.val + p4.val| + etaMin / 2 := by
      have h := rn_abs_err M (p3.val + p4.val); rwa [← add_rn_val M hb2_fin] at h
    have htri := abs_sub_le b2.val (p3.val + p4.val) B2
    have hsub : |(p3.val + p4.val) - B2| ≤
        |p3.val - e12.1.val * e23.2.val| + |p4.val - e12.2.val * e23.1.val| := by
      have : (p3.val + p4.val) - B2 = (p3.val - e12.1.val * e23.2.val) +
          (p4.val - e12.2.val * e23.1.val) := by simp only [B2]; ring
      rw [this]; exact abs_add_le _ _
    have hmul_abs := mul_le_mul_of_nonneg_left (le_trans (abs_add_le _ _) hprod_sum2) u_pos.le
    have hmul_cs := mul_le_mul_of_nonneg_left hcs_abs2 u_pos.le
    linarith only [htri, hr, hsub, hp3_err, hp4_err, hmul_abs, hmul_cs, hterm_u, hterm_e]
  have hB_sq : B1 ^ 2 + B2 ^ 2 = (‖e12.val‖ * ‖e23.val‖) ^ 2 := by
    rw [mul_pow, norm_sq_eq e12, norm_sq_eq e23]; simp only [B1, B2]; ring
  have hB1_le : |B1| ≤ ‖e12.val‖ * ‖e23.val‖ :=
    (sq_le_sq₀ (abs_nonneg _) hnm_nn).mp (by rw [sq_abs]; linarith only [hB_sq, sq_nonneg B2])
  have hB2_le : |B2| ≤ ‖e12.val‖ * ‖e23.val‖ :=
    (sq_le_sq₀ (abs_nonneg _) hnm_nn).mp (by rw [sq_abs]; linarith only [hB_sq, sq_nonneg B1])
  have he13x_le : |e13.1.val| ≤ ‖e13.val‖ :=
    (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp (by rw [sq_abs]; linarith only [norm_sq_eq e13, sq_nonneg e13.2.val])
  have he13y_le : |e13.2.val| ≤ ‖e13.val‖ :=
    (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp (by rw [sq_abs]; linarith only [norm_sq_eq e13, sq_nonneg e13.1.val])
  have hb1_e13x : |b1.val * e13.1.val| ≤ (1 + (21 / 10 : ℝ) * u) * G + 2 * etaMin * omegaMax := by
    have h := bracket_mul_bd hB1_err hB1_le he13x_le (val_abs_le_om he13.1)
    rwa [show ‖e12.val‖ * ‖e23.val‖ * ‖e13.val‖ = G by simp only [G]; ring] at h
  have hb2_e13y : |b2.val * e13.2.val| ≤ (1 + (21 / 10 : ℝ) * u) * G + 2 * etaMin * omegaMax := by
    have h := bracket_mul_bd hB2_err hB2_le he13y_le (val_abs_le_om he13.2)
    rwa [show ‖e12.val‖ * ‖e23.val‖ * ‖e13.val‖ = G by simp only [G]; ring] at h
  have hG_third : G ≤ omegaMax / 3 := by
    nlinarith only [hG_quarter, u_pos, hu_sm, omegaMax_pos]
  have hterm_om : (1 + (21 / 10 : ℝ) * u) * G + 2 * etaMin * omegaMax ≤ omegaMax * (1 + u / 2) := by
    have h1 := mul_le_mul_of_nonneg_left hG_third (by linarith only [u_pos] : 0 ≤ 1 + (21 / 10 : ℝ) * u)
    nlinarith only [h1, u_pos, hu_sm, omegaMax_pos, etaMin_om_le_tiny_u_om]
  have ht1_fin : t1.IsFin := mul_rn_isFin_of_le M hb1_fin he13.1 (le_trans hb1_e13x hterm_om)
  have ht2_fin : t2.IsFin := mul_rn_isFin_of_le M hb2_fin he13.2 (le_trans hb2_e13y hterm_om)
  have htr_exact : |B1 * e13.1.val + B2 * e13.2.val| ≤ G := by
    have h := cauchy_2d B1 B2 e13.1.val e13.2.val
    rw [hB_sq, ← norm_sq_eq e13, Real.sqrt_sq hnm_nn, Real.sqrt_sq (norm_nonneg _)] at h
    rwa [show ‖e12.val‖ * ‖e23.val‖ * ‖e13.val‖ = G by simp only [G]; ring] at h
  have ht12_sum_le : |t1.val + t2.val| ≤ (1 + (52 / 10 : ℝ) * u) * G + 6 * etaMin * omegaMax := by
    have hr1 : |t1.val - b1.val * e13.1.val| ≤ u * |b1.val * e13.1.val| + etaMin / 2 := by
      have h := rn_abs_err M (b1.val * e13.1.val); rwa [← mul_rn_val M ht1_fin] at h
    have hr2 : |t2.val - b2.val * e13.2.val| ≤ u * |b2.val * e13.2.val| + etaMin / 2 := by
      have h := rn_abs_err M (b2.val * e13.2.val); rwa [← mul_rn_val M ht2_fin] at h
    have hsplit : t1.val + t2.val = (B1 * e13.1.val + B2 * e13.2.val) +
        ((t1.val - b1.val * e13.1.val) + (t2.val - b2.val * e13.2.val) +
          ((b1.val - B1) * e13.1.val + (b2.val - B2) * e13.2.val)) := by ring
    have hbr_sum : |(b1.val - B1) * e13.1.val + (b2.val - B2) * e13.2.val| ≤
        (315 / 100 : ℝ) * u * G + 4 * etaMin * omegaMax := by
      have h1 : |(b1.val - B1) * e13.1.val + (b2.val - B2) * e13.2.val| ≤
          ((21 / 10 : ℝ) * u * (‖e12.val‖ * ‖e23.val‖) + 2 * etaMin) * (|e13.1.val| + |e13.2.val|) := by
        calc |(b1.val - B1) * e13.1.val + (b2.val - B2) * e13.2.val|
            ≤ |b1.val - B1| * |e13.1.val| + |b2.val - B2| * |e13.2.val| := by
                simpa [abs_mul] using abs_add_le ((b1.val - B1) * e13.1.val) ((b2.val - B2) * e13.2.val)
          _ ≤ ((21 / 10 : ℝ) * u * (‖e12.val‖ * ‖e23.val‖) + 2 * etaMin) * |e13.1.val| +
              ((21 / 10 : ℝ) * u * (‖e12.val‖ * ‖e23.val‖) + 2 * etaMin) * |e13.2.val| :=
              add_le_add (mul_le_mul_of_nonneg_right hB1_err (abs_nonneg _))
                (mul_le_mul_of_nonneg_right hB2_err (abs_nonneg _))
          _ = _ := by ring
      have hn13 := norm1_le_two_norm e13; unfold CF.norm1 at hn13
      have h_u_term : (21 / 10 : ℝ) * u * (‖e12.val‖ * ‖e23.val‖) * (|e13.1.val| + |e13.2.val|) ≤
          (315 / 100 : ℝ) * u * G := by
        have hcoef_nn : 0 ≤ (21 / 10 : ℝ) * u * (‖e12.val‖ * ‖e23.val‖) :=
          mul_nonneg (mul_nonneg (by norm_num) u_pos.le) hnm_nn
        have h2 := mul_le_mul_of_nonneg_left hn13 hcoef_nn
        have h3 : (21 / 10 : ℝ) * u * (‖e12.val‖ * ‖e23.val‖) * ((3 / 2 : ℝ) * ‖e13.val‖) =
            (315 / 100 : ℝ) * u * G := by simp only [G]; ring
        linarith only [h2, h3]
      have h_e_term : 2 * etaMin * (|e13.1.val| + |e13.2.val|) ≤ 4 * etaMin * omegaMax := by
        nlinarith only [etaMin_pos, val_abs_le_om he13.1, val_abs_le_om he13.2]
      linarith only [h1, h_u_term, h_e_term]
    have htri : |t1.val + t2.val| ≤ |B1 * e13.1.val + B2 * e13.2.val| +
        |t1.val - b1.val * e13.1.val| + |t2.val - b2.val * e13.2.val| +
        |(b1.val - B1) * e13.1.val + (b2.val - B2) * e13.2.val| := by
      rw [hsplit]
      have ha1 := abs_add_le (B1 * e13.1.val + B2 * e13.2.val)
        ((t1.val - b1.val * e13.1.val) + (t2.val - b2.val * e13.2.val) +
          ((b1.val - B1) * e13.1.val + (b2.val - B2) * e13.2.val))
      have ha2 := abs_add_le ((t1.val - b1.val * e13.1.val) + (t2.val - b2.val * e13.2.val))
        ((b1.val - B1) * e13.1.val + (b2.val - B2) * e13.2.val)
      have ha3 := abs_add_le (t1.val - b1.val * e13.1.val) (t2.val - b2.val * e13.2.val)
      linarith only [ha1, ha2, ha3]
    have h1 : etaMin ≤ etaMin * omegaMax := by nlinarith only [one_le_omegaMax, etaMin_pos]
    have hu2' : u * u ≤ (1 / 100 : ℝ) * u := by nlinarith only [u_pos, hu_sm]
    have hm1 := mul_le_mul_of_nonneg_left hb1_e13x u_pos.le
    have hm2 := mul_le_mul_of_nonneg_left hb2_e13y u_pos.le
    rw [show u * ((1 + (21 / 10 : ℝ) * u) * G + 2 * etaMin * omegaMax) =
      u * G + (21 / 10 : ℝ) * (u * u * G) + 2 * (u * (etaMin * omegaMax)) by ring] at hm1 hm2
    have hu_g : u * u * G ≤ (1 / 100 : ℝ) * (u * G) := by
      have := mul_le_mul_of_nonneg_right hu2' hG_nn; linarith only [this]
    have hu_eo : u * (etaMin * omegaMax) ≤ (1 / 10 : ℝ) * (etaMin * omegaMax) :=
      mul_le_mul_of_nonneg_right (by linarith only [hu_sm]) (mul_nonneg etaMin_pos.le omegaMax_pos.le)
    have hug_nn : 0 ≤ u * G := mul_nonneg u_pos.le hG_nn
    have heo_nn : 0 ≤ etaMin * omegaMax := mul_nonneg etaMin_pos.le omegaMax_pos.le
    have hg_eq : (1 + (52 / 10 : ℝ) * u) * G = G + (52 / 10 : ℝ) * (u * G) := by ring
    have heo_eq : 6 * etaMin * omegaMax = 6 * (etaMin * omegaMax) := by ring
    linarith only [htri, htr_exact, hr1, hr2, hm1, hm2, hbr_sum, h1, hu_g, hu_eo, hug_nn, heo_nn, hg_eq, heo_eq]
  have htr_fin : tr.IsFin := add_rn_isFin_of_le M ht1_fin ht2_fin (by
    have h1 := mul_le_mul_of_nonneg_left hG_third (by linarith only [u_pos] : 0 ≤ 1 + (52 / 10 : ℝ) * u)
    nlinarith only [ht12_sum_le, h1, u_pos, hu_sm, omegaMax_pos, etaMin_om_le_tiny_u_om])
  have htr_le : |tr.val| ≤ (1 + (63 / 10 : ℝ) * u) * G + 8 * etaMin * omegaMax := by
    have hr : |tr.val - (t1.val + t2.val)| ≤ u * |t1.val + t2.val| + etaMin / 2 := by
      have h := rn_abs_err M (t1.val + t2.val); rwa [← add_rn_val M htr_fin] at h
    have h1 : |tr.val| ≤ (1 + u) * |t1.val + t2.val| + etaMin / 2 := by
      linarith only [abs_sub_abs_le_abs_sub tr.val (t1.val + t2.val), hr]
    have h2 : etaMin ≤ etaMin * omegaMax := by nlinarith only [one_le_omegaMax, etaMin_pos]
    have h3 := mul_le_mul_of_nonneg_left ht12_sum_le (by linarith only [u_pos] : 0 ≤ 1 + u)
    rw [show (1 + u) * ((1 + (52 / 10 : ℝ) * u) * G + 6 * etaMin * omegaMax) =
      G + (62 / 10 : ℝ) * (u * G) + (52 / 10 : ℝ) * (u * u * G) + 6 * (etaMin * omegaMax) +
        6 * (u * (etaMin * omegaMax)) by ring] at h3
    have hu2' : u * u ≤ (1 / 100 : ℝ) * u := by nlinarith only [u_pos, hu_sm]
    have hu_g : u * u * G ≤ (1 / 100 : ℝ) * (u * G) := by
      have := mul_le_mul_of_nonneg_right hu2' hG_nn; linarith only [this]
    have hu_eo : u * (etaMin * omegaMax) ≤ (1 / 10 : ℝ) * (etaMin * omegaMax) :=
      mul_le_mul_of_nonneg_right (by linarith only [hu_sm]) (mul_nonneg etaMin_pos.le omegaMax_pos.le)
    have hug_nn : 0 ≤ u * G := mul_nonneg u_pos.le hG_nn
    have heo_nn : 0 ≤ etaMin * omegaMax := mul_nonneg etaMin_pos.le omegaMax_pos.le
    have hg_eq : (1 + (63 / 10 : ℝ) * u) * G = G + (63 / 10 : ℝ) * (u * G) := by ring
    have heo_eq : 8 * etaMin * omegaMax = 8 * (etaMin * omegaMax) := by ring
    linarith only [h1, h2, h3, hu_g, hu_eo, hug_nn, heo_nn, hg_eq, heo_eq]
  have htw_le_om : |2 * tr.val| ≤ omegaMax := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have h1 := mul_le_mul_of_nonneg_left hG_third (by linarith only [u_pos] : 0 ≤ 1 + (63 / 10 : ℝ) * u)
    nlinarith only [htr_le, h1, u_pos, hu_sm, omegaMax_pos, etaMin_om_le_tiny_u_om]
  have htw_fin : tw.IsFin := add_rn_isFin_of_le M htr_fin htr_fin
    (by rw [show tr.val + tr.val = 2 * tr.val by ring]; nlinarith only [htw_le_om, u_pos, omegaMax_pos])
  have htw_eq : tw.val = 2 * tr.val := by
    rw [show tw.val = M.rn (tr.val + tr.val) from add_rn_val M htw_fin]
    cases ht : tr with
    | finite tv htv => exact rn_add_self_exact M htv (by simpa [ht, Float64Val.val] using htw_le_om)
    | _ => simp [ht, Float64Val.IsFin] at htr_fin
  have htw_le : |tw.val| ≤ (1 + (63 / 10 : ℝ) * u) * (2 * G) + 16 * etaMin * omegaMax := by
    rw [htw_eq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith only [htr_le]
  exact ⟨hb1_fin, hb2_fin, ht1_fin, ht2_fin, htr_fin, htw_fin, htw_le⟩

private lemma a0_posInf_contra {d1 d2 d3 n12 n13 n23 d123v twv : ℝ}
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hd3 : 0 < d3)
    (hn12 : 0 ≤ n12) (hn13 : 0 ≤ n13) (hn23 : 0 ≤ n23)
    (hd12_e12 : 0 < d1 * d2 - n12 ^ 2)
    (hS : d1 * d2 * d3 + 2 * (n12 * n13 * n23) + d1 * n23 ^ 2 + d2 * n13 ^ 2 + d3 * n12 ^ 2 ≤
      omegaMax * (1 + 10 * u))
    (hd123_le : d123v ≤ omegaMax)
    (h1 : d123v ≤ (1 + (21 / 10 : ℝ) * u) * (d1 * d2 * d3) + 2 * etaMin * omegaMax)
    (h2 : twv ≤ (1 + (63 / 10 : ℝ) * u) * (2 * (n12 * n13 * n23)) + 16 * etaMin * omegaMax)
    (hsum_gt : omegaMax < d123v + twv) :
    d123v + twv ≤ omegaMax * (1 + u / 2) := by
  have hu_sm : u ≤ (1 : ℝ) / 10 ^ 10 := by norm_num [u]
  set G : ℝ := n12 * n13 * n23
  set w1e : ℝ := d1 * n23 ^ 2
  set w2e : ℝ := d2 * n13 ^ 2
  set w3e : ℝ := d3 * n12 ^ 2
  set d123e : ℝ := d1 * d2 * d3
  have hw1e_nn : 0 ≤ w1e := mul_nonneg hd1.le (sq_nonneg _)
  have hw2e_nn : 0 ≤ w2e := mul_nonneg hd2.le (sq_nonneg _)
  have hw3e_nn : 0 ≤ w3e := mul_nonneg hd3.le (sq_nonneg _)
  have hd123e_nn : 0 ≤ d123e := mul_nonneg (mul_nonneg hd1.le hd2.le) hd3.le
  have hG_nn : 0 ≤ G := mul_nonneg (mul_nonneg hn12 hn13) hn23
  have h2G_le_w12 : 2 * G ≤ w1e + w2e := by
    have hsq : (2 * G) ^ 2 ≤ (w1e + w2e) ^ 2 := by
      have hw12 : 4 * w1e * w2e ≤ (w1e + w2e) ^ 2 := by nlinarith only [sq_nonneg (w1e - w2e)]
      have hG2 : (2 * G) ^ 2 = 4 * n12 ^ 2 * n13 ^ 2 * n23 ^ 2 := by simp only [G]; ring
      have hw12_eq : 4 * w1e * w2e = 4 * (d1 * d2) * n13 ^ 2 * n23 ^ 2 := by simp only [w1e, w2e]; ring
      rw [hG2]
      have hmono : 4 * n12 ^ 2 * n13 ^ 2 * n23 ^ 2 ≤ 4 * (d1 * d2) * n13 ^ 2 * n23 ^ 2 := by
        have hpos : 0 ≤ 4 * n13 ^ 2 * n23 ^ 2 := by positivity
        nlinarith only [hd12_e12, hpos]
      linarith only [hw12, hw12_eq, hmono]
    exact (sq_le_sq₀ (by linarith only [hG_nn]) (add_nonneg hw1e_nn hw2e_nn)).mp hsq
  have hlow : omegaMax * (1 - (64 / 10 : ℝ) * u) ≤ d123e + 2 * G := by
    have h1' : (1 + (21 / 10 : ℝ) * u) * d123e ≤ (1 + (63 / 10 : ℝ) * u) * d123e :=
      mul_le_mul_of_nonneg_right (by linarith only [u_pos]) hd123e_nn
    have h3 : omegaMax * (1 - (1 / 10 : ℝ) * u) ≤ (1 + (63 / 10 : ℝ) * u) * (d123e + 2 * G) := by
      nlinarith only [hsum_gt, h1, h1', h2, etaMin_om_le_tiny_u_om, u_pos, hu_sm, omegaMax_pos]
    have h4 : (1 + (63 / 10 : ℝ) * u) * (1 - (64 / 10 : ℝ) * u) ≤ 1 - (1 / 10 : ℝ) * u := by
      nlinarith only [u_pos]
    have h5 : (1 + (63 / 10 : ℝ) * u) * (omegaMax * (1 - (64 / 10 : ℝ) * u)) ≤
        (1 + (63 / 10 : ℝ) * u) * (d123e + 2 * G) := by
      calc (1 + (63 / 10 : ℝ) * u) * (omegaMax * (1 - (64 / 10 : ℝ) * u))
          = omegaMax * ((1 + (63 / 10 : ℝ) * u) * (1 - (64 / 10 : ℝ) * u)) := by ring
        _ ≤ omegaMax * (1 - (1 / 10 : ℝ) * u) := mul_le_mul_of_nonneg_left h4 omegaMax_pos.le
        _ ≤ (1 + (63 / 10 : ℝ) * u) * (d123e + 2 * G) := h3
    exact le_of_mul_le_mul_left h5 (by linarith only [u_pos] : 0 < 1 + (63 / 10 : ℝ) * u)
  have huom_nn : 0 ≤ u * omegaMax := mul_nonneg u_pos.le omegaMax_pos.le
  have hw_sum : w1e + w2e + w3e ≤ (165 / 10 : ℝ) * u * omegaMax := by
    rw [show omegaMax * (1 + 10 * u) = omegaMax + 10 * (u * omegaMax) by ring] at hS
    rw [show omegaMax * (1 - (64 / 10 : ℝ) * u) = omegaMax - (64 / 10 : ℝ) * (u * omegaMax) by ring] at hlow
    rw [show (165 / 10 : ℝ) * u * omegaMax = (165 / 10 : ℝ) * (u * omegaMax) by ring]
    linarith only [hS, hlow, huom_nn]
  have h2G_sm : 2 * G ≤ (165 / 10 : ℝ) * u * omegaMax := by linarith only [h2G_le_w12, hw_sum, hw3e_nn]
  have hd123e_lo : omegaMax * (1 - 23 * u) ≤ d123e := by
    rw [show omegaMax * (1 - 23 * u) = omegaMax - 23 * (u * omegaMax) by ring]
    rw [show omegaMax * (1 - (64 / 10 : ℝ) * u) = omegaMax - (64 / 10 : ℝ) * (u * omegaMax) by ring] at hlow
    rw [show (165 / 10 : ℝ) * u * omegaMax = (165 / 10 : ℝ) * (u * omegaMax) by ring] at h2G_sm
    linarith only [hlow, h2G_sm, huom_nn]
  have hd123e_pos : 0 < d123e :=
    lt_of_lt_of_le (mul_pos omegaMax_pos (by linarith only [hu_sm])) hd123e_lo
  have hratio : w3e / d123e ≤ (166 / 10 : ℝ) * u := by
    rw [div_le_iff₀ hd123e_pos]
    have hw3_le : w3e ≤ (165 / 10 : ℝ) * u * omegaMax := by linarith only [hw_sum, hw1e_nn, hw2e_nn]
    have h_a : (165 / 10 : ℝ) * u * omegaMax ≤ (166 / 10 : ℝ) * u * (omegaMax * (1 - 23 * u)) := by
      rw [show (165 / 10 : ℝ) * u * omegaMax = (165 / 10 : ℝ) * (u * omegaMax) by ring,
        show (166 / 10 : ℝ) * u * (omegaMax * (1 - 23 * u)) = ((166 / 10 : ℝ) * (1 - 23 * u)) * (u * omegaMax) by ring]
      exact mul_le_mul_of_nonneg_right (by linarith only [hu_sm]) huom_nn
    have h_b := mul_le_mul_of_nonneg_left hd123e_lo (mul_nonneg (by norm_num : (0 : ℝ) ≤ 166 / 10) u_pos.le)
    linarith only [hw3_le, h_a, h_b]
  have h2G_tiny : 2 * G ≤ u * omegaMax / (10 : ℝ) ^ 6 := by
    have hG2 : (2 * G) ^ 2 = (w3e / d123e) * (4 * w1e * w2e) := by
      simp only [G, w1e, w2e, w3e, d123e]
      field_simp [hd1.ne', hd2.ne', hd3.ne']
      ring
    have h4w12 : 4 * w1e * w2e ≤ (w1e + w2e) ^ 2 := by nlinarith only [sq_nonneg (w1e - w2e)]
    have hw12_le : w1e + w2e ≤ (165 / 10 : ℝ) * u * omegaMax := by linarith only [hw_sum, hw3e_nn]
    have hsq : (2 * G) ^ 2 ≤ (u * omegaMax / (10 : ℝ) ^ 6) ^ 2 := by
      rw [hG2]
      have h_a : 4 * w1e * w2e ≤ ((165 / 10 : ℝ) * u * omegaMax) ^ 2 :=
        le_trans h4w12 (pow_le_pow_left₀ (add_nonneg hw1e_nn hw2e_nn) hw12_le 2)
      have h_b := mul_le_mul hratio h_a (mul_nonneg (mul_nonneg (by norm_num) hw1e_nn) hw2e_nn)
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 166 / 10) u_pos.le)
      have hu_tiny : (166 / 10 : ℝ) * (165 / 10 : ℝ) ^ 2 * u ≤ 1 / (10 : ℝ) ^ 12 := by norm_num [u]
      have h_c : ((166 / 10 : ℝ) * u) * ((165 / 10 : ℝ) * u * omegaMax) ^ 2 ≤
          (u * omegaMax / (10 : ℝ) ^ 6) ^ 2 := by
        rw [show ((166 / 10 : ℝ) * u) * ((165 / 10 : ℝ) * u * omegaMax) ^ 2 =
            ((166 / 10 : ℝ) * (165 / 10 : ℝ) ^ 2 * u) * (u * omegaMax) ^ 2 by ring,
          show (u * omegaMax / (10 : ℝ) ^ 6) ^ 2 = (1 / (10 : ℝ) ^ 12) * (u * omegaMax) ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right hu_tiny (sq_nonneg _)
      linarith only [h_b, h_c]
    exact (sq_le_sq₀ (by linarith only [hG_nn])
      (div_nonneg (mul_nonneg u_pos.le omegaMax_pos.le) (pow_nonneg (by norm_num) _))).mp hsq
  have htw_le : twv ≤ (1 + (63 / 10 : ℝ) * u) * (u * omegaMax / (10 : ℝ) ^ 6) + 16 * etaMin * omegaMax := by
    have hm := mul_le_mul_of_nonneg_left h2G_tiny (by linarith only [u_pos] : 0 ≤ 1 + (63 / 10 : ℝ) * u)
    linarith only [h2, hm]
  have h1 : (1 + (63 / 10 : ℝ) * u) * (u * omegaMax / (10 : ℝ) ^ 6) ≤ (2 : ℝ) * (u * omegaMax / (10 : ℝ) ^ 6) :=
    mul_le_mul_of_nonneg_right (by linarith only [hu_sm]) (div_nonneg huom_nn (by norm_num))
  have h2' : 16 * etaMin * omegaMax ≤ 16 * (u * omegaMax / (10 : ℝ) ^ 20) := by
    have := mul_le_mul_of_nonneg_left etaMin_om_le_tiny_u_om (by norm_num : (0 : ℝ) ≤ 16)
    linarith only [this]
  have h3 : (2 : ℝ) * (u * omegaMax / (10 : ℝ) ^ 6) + 16 * (u * omegaMax / (10 : ℝ) ^ 20) ≤
      omegaMax * (u / 2) := by
    rw [show omegaMax * (u / 2) = (1 / 2 : ℝ) * (u * omegaMax) by ring,
      show (2 : ℝ) * (u * omegaMax / (10 : ℝ) ^ 6) + 16 * (u * omegaMax / (10 : ℝ) ^ 20) =
        (2 / (10 : ℝ) ^ 6 + 16 / (10 : ℝ) ^ 20) * (u * omegaMax) by ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) huom_nn
  rw [show omegaMax * (1 + u / 2) = omegaMax + omegaMax * (u / 2) by ring]
  linarith only [hd123_le, htw_le, h1, h2', h3]

private lemma w3_bd (M : ArithModel) (d3 : Float64Val) (e12 : CF)
    (hd3 : d3.IsFin)
    (hm12_fin : (M.add_rn (M.mul_rn e12.1 e12.1) (M.mul_rn e12.2 e12.2)).IsFin)
    (hw3_fin : (M.mul_rn d3 (M.add_rn (M.mul_rn e12.1 e12.1) (M.mul_rn e12.2 e12.2))).IsFin) :
    |(M.mul_rn d3 (M.add_rn (M.mul_rn e12.1 e12.1) (M.mul_rn e12.2 e12.2))).val| ≤
      (1 + (32 / 10 : ℝ) * u) * |d3.val * ‖e12.val‖ ^ 2| + 3 * etaMin * omegaMax := by
  have hu_sm : u ≤ (1 : ℝ) / 10 ^ 10 := by norm_num [u]
  set sx := M.mul_rn e12.1 e12.1
  set sy := M.mul_rn e12.2 e12.2
  set m := M.add_rn sx sy
  set w3 := M.mul_rn d3 m
  have ⟨hsx_fin, hsy_fin⟩ := add_rn_isFin_args M hm12_fin
  have hm_nn : 0 ≤ m.val := sq_sum_val_nonneg M hm12_fin
  have h1 : |sx.val - e12.1.val * e12.1.val| ≤ u * |e12.1.val * e12.1.val| + etaMin / 2 := by
    have h := rn_abs_err M (e12.1.val * e12.1.val); rwa [← mul_rn_val M hsx_fin] at h
  have h2 : |sy.val - e12.2.val * e12.2.val| ≤ u * |e12.2.val * e12.2.val| + etaMin / 2 := by
    have h := rn_abs_err M (e12.2.val * e12.2.val); rwa [← mul_rn_val M hsy_fin] at h
  have h3 : |m.val - (sx.val + sy.val)| ≤ u * |sx.val + sy.val| + etaMin / 2 := by
    have h := rn_abs_err M (sx.val + sy.val); rwa [← add_rn_val M hm12_fin] at h
  have h4 : |w3.val - d3.val * m.val| ≤ u * |d3.val * m.val| + etaMin / 2 := by
    have h := rn_abs_err M (d3.val * m.val); rwa [← mul_rn_val M hw3_fin] at h
  have hu2' : u * u ≤ (1 / 100 : ℝ) * u := by nlinarith only [u_pos, hu_sm]
  have hm12_up : m.val ≤ (1 + (21 / 10 : ℝ) * u) * ‖e12.val‖ ^ 2 + 2 * etaMin := by
    have hsx : sx.val ≤ (1 + u) * e12.1.val ^ 2 + etaMin / 2 := by
      have hx := (abs_le.mp h1).2
      rw [abs_of_nonneg (mul_self_nonneg _), show e12.1.val * e12.1.val = e12.1.val ^ 2 by ring] at hx
      linarith only [hx]
    have hsy : sy.val ≤ (1 + u) * e12.2.val ^ 2 + etaMin / 2 := by
      have hy := (abs_le.mp h2).2
      rw [abs_of_nonneg (mul_self_nonneg _), show e12.2.val * e12.2.val = e12.2.val ^ 2 by ring] at hy
      linarith only [hy]
    have hsx_nn : 0 ≤ sx.val := by
      rw [mul_rn_val M hsx_fin, ← rn_zero M]; exact rn_mono M (mul_self_nonneg _)
    have hsy_nn : 0 ≤ sy.val := by
      rw [mul_rn_val M hsy_fin, ← rn_zero M]; exact rn_mono M (mul_self_nonneg _)
    have h3u := (abs_le.mp h3).2
    rw [abs_of_nonneg (add_nonneg hsx_nn hsy_nn)] at h3u
    have hmul_s := mul_le_mul_of_nonneg_left (add_le_add hsx hsy) (by linarith only [u_pos] : 0 ≤ 1 + u)
    have hnsq_nn : 0 ≤ e12.1.val ^ 2 + e12.2.val ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hu_n : u * u * (e12.1.val ^ 2 + e12.2.val ^ 2) ≤ (1 / 100 : ℝ) * (u * (e12.1.val ^ 2 + e12.2.val ^ 2)) := by
      have := mul_le_mul_of_nonneg_right hu2' hnsq_nn; linarith only [this]
    have hu_e : u * etaMin ≤ (1 / 2 : ℝ) * etaMin := by nlinarith only [u_pos, hu_sm, etaMin_pos]
    have hmul_eq : (1 + u) * ((1 + u) * e12.1.val ^ 2 + etaMin / 2 + ((1 + u) * e12.2.val ^ 2 + etaMin / 2)) =
        (e12.1.val ^ 2 + e12.2.val ^ 2) + 2 * (u * (e12.1.val ^ 2 + e12.2.val ^ 2)) +
          u * u * (e12.1.val ^ 2 + e12.2.val ^ 2) + etaMin + u * etaMin := by ring
    have hrhs_eq : (1 + (21 / 10 : ℝ) * u) * (e12.1.val ^ 2 + e12.2.val ^ 2) =
        (e12.1.val ^ 2 + e12.2.val ^ 2) + (21 / 10 : ℝ) * (u * (e12.1.val ^ 2 + e12.2.val ^ 2)) := by ring
    have hun_nn : 0 ≤ u * (e12.1.val ^ 2 + e12.2.val ^ 2) := mul_nonneg u_pos.le hnsq_nn
    rw [norm_sq_eq e12, hrhs_eq]; rw [hmul_eq] at hmul_s
    linarith only [h3u, hmul_s, hu_n, hu_e, hun_nn]
  have hm_abs : |w3.val| ≤ (1 + u) * (|d3.val| * m.val) + etaMin / 2 := by
    have h := abs_sub_abs_le_abs_sub w3.val (d3.val * m.val)
    rw [abs_mul, abs_of_nonneg hm_nn] at h h4
    linarith only [h, h4]
  have hmul' := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hm12_up (abs_nonneg d3.val)) (by linarith only [u_pos] : 0 ≤ 1 + u)
  have hd3_le := val_abs_le_om hd3
  have hw3_eq : |d3.val| * ‖e12.val‖ ^ 2 = |d3.val * ‖e12.val‖ ^ 2| := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖e12.val‖)]
  have h_e_le : etaMin * |d3.val| ≤ etaMin * omegaMax := mul_le_mul_of_nonneg_left hd3_le etaMin_pos.le
  have h_e1 : etaMin ≤ etaMin * omegaMax := by nlinarith only [one_le_omegaMax, etaMin_pos]
  have hu_w : u * u * |d3.val * ‖e12.val‖ ^ 2| ≤ (1 / 100 : ℝ) * (u * |d3.val * ‖e12.val‖ ^ 2|) := by
    have := mul_le_mul_of_nonneg_right hu2' (abs_nonneg (d3.val * ‖e12.val‖ ^ 2)); linarith only [this]
  have hu_eo : u * (etaMin * omegaMax) ≤ (1 / 10 : ℝ) * (etaMin * omegaMax) :=
    mul_le_mul_of_nonneg_right (by linarith only [hu_sm]) (mul_nonneg etaMin_pos.le omegaMax_pos.le)
  have h_ueo : 2 * u * (etaMin * |d3.val|) ≤ 2 * (u * (etaMin * omegaMax)) := by
    have := mul_le_mul_of_nonneg_left h_e_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) u_pos.le)
    linarith only [this]
  have huw_nn : 0 ≤ u * |d3.val * ‖e12.val‖ ^ 2| := mul_nonneg u_pos.le (abs_nonneg _)
  have heo_nn : 0 ≤ etaMin * omegaMax := mul_nonneg etaMin_pos.le omegaMax_pos.le
  rw [show (1 + u) * (|d3.val| * ((1 + (21 / 10 : ℝ) * u) * ‖e12.val‖ ^ 2 + 2 * etaMin)) =
    (|d3.val| * ‖e12.val‖ ^ 2) + (31 / 10 : ℝ) * (u * (|d3.val| * ‖e12.val‖ ^ 2)) +
      (21 / 10 : ℝ) * (u * u * (|d3.val| * ‖e12.val‖ ^ 2)) +
      2 * (etaMin * |d3.val|) + 2 * u * (etaMin * |d3.val|) by ring, hw3_eq] at hmul'
  rw [show (1 + (32 / 10 : ℝ) * u) * |d3.val * ‖e12.val‖ ^ 2| =
    |d3.val * ‖e12.val‖ ^ 2| + (32 / 10 : ℝ) * (u * |d3.val * ‖e12.val‖ ^ 2|) by ring,
    show 3 * etaMin * omegaMax = 3 * (etaMin * omegaMax) by ring]
  linarith only [hm_abs, hmul', h_e_le, h_e1, hu_w, h_ueo, hu_eo, huw_nn, heo_nn]

private lemma minor3_neg_diff_le {a2v w3v G w3e : ℝ}
    (h2G_w3 : 2 * G + |w3e| ≤ omegaMax * (1 + 10 * u) / 2)
    (ha2_tw : a2v ≤ (1 + (63 / 10 : ℝ) * u) * (2 * G) + 16 * etaMin * omegaMax)
    (hw3_neg : -w3v ≤ (1 + (32 / 10 : ℝ) * u) * |w3e| + 3 * etaMin * omegaMax) :
    a2v - w3v ≤ omegaMax * (1 + u / 2) := by
  have hu_sm : u ≤ (1 : ℝ) / 10 ^ 10 := by norm_num [u]
  have h1 : (1 + (32 / 10 : ℝ) * u) * |w3e| ≤ (1 + (63 / 10 : ℝ) * u) * |w3e| :=
    mul_le_mul_of_nonneg_right (by linarith only [u_pos]) (abs_nonneg _)
  have h2 := mul_le_mul_of_nonneg_left h2G_w3 (by linarith only [u_pos] : 0 ≤ 1 + (63 / 10 : ℝ) * u)
  have hc : (1 + (63 / 10 : ℝ) * u) * (1 + 10 * u) / 2 ≤ 3 / 4 := by nlinarith only [u_pos, hu_sm]
  have hcm : (1 + (63 / 10 : ℝ) * u) * (omegaMax * (1 + 10 * u) / 2) ≤ (3 / 4 : ℝ) * omegaMax := by
    rw [show (1 + (63 / 10 : ℝ) * u) * (omegaMax * (1 + 10 * u) / 2) =
      ((1 + (63 / 10 : ℝ) * u) * (1 + 10 * u) / 2) * omegaMax by ring]
    exact mul_le_mul_of_nonneg_right hc omegaMax_pos.le
  have he : 19 * etaMin * omegaMax ≤ (1 / 4 : ℝ) * omegaMax := by
    have := mul_le_mul_of_nonneg_left etaMin_om_le_tiny_u_om (by norm_num : (0 : ℝ) ≤ 19)
    have huom := mul_le_mul_of_nonneg_right (by linarith only [hu_sm] : 19 * (u / (10 : ℝ) ^ 20) ≤ 1 / 4) omegaMax_pos.le
    have heq1 : 19 * (u * omegaMax / (10 : ℝ) ^ 20) = 19 * (u / (10 : ℝ) ^ 20) * omegaMax := by ring
    linarith only [this, heq1, huom]
  have huom_nn : 0 ≤ omegaMax * (u / 2) := mul_nonneg omegaMax_pos.le (div_nonneg u_pos.le (by norm_num))
  linarith only [ha2_tw, hw3_neg, h1, h2, hcm, he, huom_nn]

end NSOrbit.Rnd244Main

namespace NSOrbit

open NSOrbit.Rnd244Main

theorem rnd_244 : RND_244 := by
  intro M d1 d2 d3 e12 e13 e23 hd1 hd2 hd3 he12 he13 he23 hpos
  obtain ⟨hd1_pos_f, htwo, hthree⟩ := hpos
  have h245a := rnd_245.1 M d1 d2 d3 e12 e13 e23 hd1 hd2 hd3 he12 he13 he23 hd1_pos_f htwo
  have h245b := rnd_245.2.1 M d1 d2 d3 e12 e13 e23 hd1 hd2 hd3 he12 he13 he23 hd1_pos_f htwo hthree
  set v := hermitianValues M d1 d2 d3 e12 e13 e23
  obtain ⟨hd12_fin, hm12_fin, ht2_fin, hminor2_gap, _, hd12_e12_pos, hd2_pos⟩ := h245a
  obtain ⟨hscale_fin, hd123_fin, hw1_fin, hw2_fin, hw3_fin, hm13_fin, hm23_fin, hprod3_fin,
    hscale_lo, _⟩ := h245b
  have hd1_pos : 0 < d1.val := by
    cases d1 with
    | finite x hx => exact hd1_pos_f
    | _ => simp [Float64Val.IsFin] at hd1

  have ⟨hsq12x_fin, hsq12y_fin⟩ := add_rn_isFin_args M hm12_fin
  have ⟨hsq13x_fin, hsq13y_fin⟩ := add_rn_isFin_args M hm13_fin
  have ⟨hsq23x_fin, hsq23y_fin⟩ := add_rn_isFin_args M hm23_fin
  have ⟨hprod2_fin, hn23_fin⟩ := mul_rn_isFin_args M hprod3_fin
  have ⟨hdbl12_fin, hn13_fin⟩ := mul_rn_isFin_args M hprod2_fin
  have ⟨_, hn12_fin⟩ := mul_rn_isFin_args M hdbl12_fin
  have ⟨hs3_fin, _⟩ := add_rn_isFin_args M hscale_fin
  have ⟨hs2_fin, _⟩ := add_rn_isFin_args M hs3_fin
  have ⟨hs1_fin, _⟩ := add_rn_isFin_args M hs2_fin
  have hsize2_fin : v.size2.IsFin := (fma_rn_isFin_args M ht2_fin).1
  have hm12_nn : 0 ≤ v.m12.val := sq_sum_val_nonneg M hm12_fin
  have hgap_nn_m2 : 0 ≤ (49 / 10 : ℝ) * u * (|v.d12.val| + v.m12.val) + (99 / 100 : ℝ) / 10 ^ 290 :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) u_pos.le) (add_nonneg (abs_nonneg _) hm12_nn))
      (div_nonneg (by norm_num) (pow_nonneg (by norm_num) _))
  have hminor2_fin : v.minor2.IsFin := by
    have hdiff_nn : 0 ≤ v.d12.val - v.m12.val := by linarith only [hminor2_gap, hgap_nn_m2]
    have hle : |v.d12.val - v.m12.val| ≤ omegaMax * (1 + u / 2) := by
      rw [abs_of_nonneg hdiff_nn]
      have hd12_le := (abs_le.mp (val_abs_le_om hd12_fin)).2
      have huom : 0 ≤ omegaMax * (u / 2) := mul_nonneg omegaMax_pos.le (div_nonneg u_pos.le (by norm_num))
      linarith only [hd12_le, hm12_nn, huom]
    exact sub_rn_isFin_of_le M hd12_fin hm12_fin hle
  have ht3_fin : v.t3.IsFin := t3_isFin M hscale_fin

  set S : ℝ := minorsScale d1 d2 d3 e12 e13 e23
  set G : ℝ := ‖e12.val‖ * ‖e13.val‖ * ‖e23.val‖
  set w1e : ℝ := d1.val * ‖e23.val‖ ^ 2
  set w2e : ℝ := d2.val * ‖e13.val‖ ^ 2
  set w3e : ℝ := d3.val * ‖e12.val‖ ^ 2
  set d123e : ℝ := d1.val * d2.val * d3.val
  have hw1e_nn : 0 ≤ w1e := mul_nonneg hd1_pos.le (sq_nonneg _)
  have hw2e_nn : 0 ≤ w2e := mul_nonneg hd2_pos.le (sq_nonneg _)
  have hG_nn : 0 ≤ G := by positivity
  have hS_le : S ≤ omegaMax * (1 + 10 * u) := by
    have hY_le : minorsSize d1 d2 d3 e12 e13 e23 ≤ 2 * omegaMax := by
      unfold minorsSize CF.norm1
      have h1 := val_abs_le_om hd1; have h2 := val_abs_le_om hd2; have h3 := val_abs_le_om hd3
      have h4 := val_abs_le_om he12.1; have h5 := val_abs_le_om he12.2
      have h6 := val_abs_le_om he13.1; have h7 := val_abs_le_om he13.2
      have h8 := val_abs_le_om he23.1; have h9 := val_abs_le_om he23.2
      simp only [max_le_iff]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩ <;> linarith [omegaMax_pos, h1, h2, h3, h4, h5, h6, h7, h8, h9]
    have hsc_le : v.scale.val ≤ omegaMax := (abs_le.mp (val_abs_le_om hscale_fin)).2
    have heta_term : 12 * (etaMin / 2) * (minorsSize d1 d2 d3 e12 e13 e23 + 1) ≤ u * omegaMax / 100 := by
      have h1 : 12 * (etaMin / 2) * (minorsSize d1 d2 d3 e12 e13 e23 + 1) ≤ 18 * etaMin * omegaMax := by
        have h1_le_om : (1 : ℝ) ≤ omegaMax := one_le_omegaMax
        nlinarith [etaMin_pos]
      have h2 : 18 * (etaMin * omegaMax) ≤ 18 * (u * omegaMax / (10 : ℝ) ^ 20) :=
        mul_le_mul_of_nonneg_left etaMin_om_le_tiny_u_om (by norm_num)
      have huom_nn : 0 ≤ u * omegaMax := mul_nonneg u_pos.le omegaMax_pos.le
      have h3 : 18 * (u * omegaMax / (10 : ℝ) ^ 20) ≤ u * omegaMax / 100 := by
        have heq1 : 18 * (u * omegaMax / (10 : ℝ) ^ 20) = (18 / (10 : ℝ) ^ 20) * (u * omegaMax) := by ring
        have heq2 : u * omegaMax / 100 = (1 / 100 : ℝ) * (u * omegaMax) := by ring
        rw [heq1, heq2]
        exact mul_le_mul_of_nonneg_right (by norm_num) huom_nn
      linarith [h1, h2, h3]
    have h1 : S * (1 - 9 * u) ≤ omegaMax * (1 + u / 100) := by linarith [hscale_lo]
    have h2 : omegaMax * (1 + u / 100) ≤ omegaMax * (1 + 10 * u) * (1 - 9 * u) := by
      have heq : (1 + 10 * u) * (1 - 9 * u) = 1 + u - 90 * u ^ 2 := by ring
      have hu_sm : u ≤ (1 : ℝ) / 10 ^ 10 := by norm_num [u]
      have : 90 * u ^ 2 ≤ u / 2 := by nlinarith [u_pos]
      nlinarith [omegaMax_pos]
    have h19 : 0 < 1 - 9 * u := by norm_num [u]
    nlinarith
  have hS_ge : |d123e| + 2 * G + w1e + w2e + |w3e| ≤ S := by
    have hseq : S = |d123e| + 2 * e12.norm1 * e13.norm1 * e23.norm1 + w1e + w2e + |w3e| := by
      unfold S minorsScale
      rw [abs_of_pos hd1_pos, abs_of_pos hd2_pos]
      have : |d3.val| * ‖e12.val‖ ^ 2 = |w3e| := by
        simp only [w3e, abs_mul, abs_of_nonneg (sq_nonneg ‖e12.val‖)]
      rw [this]
    rw [hseq]
    have hG_le : G ≤ e12.norm1 * e13.norm1 * e23.norm1 := by
      apply mul_le_mul (mul_le_mul (norm_le_norm1 e12) (norm_le_norm1 e13) (norm_nonneg _)
        (add_nonneg (abs_nonneg _) (abs_nonneg _))) (norm_le_norm1 e23) (norm_nonneg _)
        (mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (add_nonneg (abs_nonneg _) (abs_nonneg _)))
    linarith
  have h2G_le_w12 : 2 * G ≤ w1e + w2e := by
    have hsq : (2 * G) ^ 2 ≤ (w1e + w2e) ^ 2 := by
      have hw12 : 4 * w1e * w2e ≤ (w1e + w2e) ^ 2 := by nlinarith [sq_nonneg (w1e - w2e)]
      have hG2 : (2 * G) ^ 2 = 4 * ‖e12.val‖ ^ 2 * ‖e13.val‖ ^ 2 * ‖e23.val‖ ^ 2 := by
        simp only [G]; ring
      have hw12_eq : 4 * w1e * w2e = 4 * (d1.val * d2.val) * ‖e13.val‖ ^ 2 * ‖e23.val‖ ^ 2 := by
        simp only [w1e, w2e]; ring
      rw [hG2]
      have hmono : 4 * ‖e12.val‖ ^ 2 * ‖e13.val‖ ^ 2 * ‖e23.val‖ ^ 2 ≤
          4 * (d1.val * d2.val) * ‖e13.val‖ ^ 2 * ‖e23.val‖ ^ 2 := by
        have hpos : 0 ≤ 4 * ‖e13.val‖ ^ 2 * ‖e23.val‖ ^ 2 := by positivity
        nlinarith [hd12_e12_pos]
      linarith
    nlinarith
  have h4G_le : 4 * G ≤ omegaMax * (1 + 10 * u) := by linarith [hS_ge, hS_le, h2G_le_w12, abs_nonneg d123e, abs_nonneg w3e]
  have hu_sm : u ≤ (1 : ℝ) / 10 ^ 10 := by norm_num [u]

  have hp1_fin : v.p1.IsFin := mul_rn_isFin_of_sq_isFin M hsq12x_fin hsq23x_fin
  have hp2_fin : v.p2.IsFin := mul_rn_isFin_of_sq_isFin M hsq12y_fin hsq23y_fin
  have hp3_fin : v.p3.IsFin := mul_rn_isFin_of_sq_isFin M hsq12x_fin hsq23y_fin
  have hp4_fin : v.p4.IsFin := mul_rn_isFin_of_sq_isFin M hsq12y_fin hsq23x_fin

  have hm12_le : v.m12.val ≤ omegaMax * (1 - (97 / 10 : ℝ) * u) := by
    have h99_nn : (0 : ℝ) ≤ (99 / 100 : ℝ) / 10 ^ 290 :=
      div_nonneg (by norm_num) (pow_nonneg (by norm_num) _)
    have hd12_pos : 0 ≤ v.d12.val := by linarith only [hminor2_gap, hm12_nn, hgap_nn_m2]
    have hd12_le : v.d12.val ≤ omegaMax := (abs_le.mp (val_abs_le_om hd12_fin)).2
    have h1 : v.m12.val * (1 + (49 / 10 : ℝ) * u) ≤ omegaMax * (1 - (49 / 10 : ℝ) * u) := by
      rw [abs_of_nonneg hd12_pos] at hminor2_gap
      have hmul : v.d12.val * (1 - (49 / 10 : ℝ) * u) ≤ omegaMax * (1 - (49 / 10 : ℝ) * u) :=
        mul_le_mul_of_nonneg_right hd12_le (by linarith only [hu_sm])
      have hstep : v.m12.val * (1 + (49 / 10 : ℝ) * u) ≤ v.d12.val * (1 - (49 / 10 : ℝ) * u) := by
        nlinarith only [hminor2_gap, h99_nn]
      exact le_trans hstep hmul
    have h2 : omegaMax * (1 - (49 / 10 : ℝ) * u) ≤
        omegaMax * (1 - (97 / 10 : ℝ) * u) * (1 + (49 / 10 : ℝ) * u) := by
      have heq : (1 - (97 / 10 : ℝ) * u) * (1 + (49 / 10 : ℝ) * u) =
          1 - (48 / 10 : ℝ) * u - (4753 / 100 : ℝ) * u ^ 2 := by ring
      have hc : 1 - (49 / 10 : ℝ) * u ≤ (1 - (97 / 10 : ℝ) * u) * (1 + (49 / 10 : ℝ) * u) := by
        rw [heq]; nlinarith only [u_pos, hu_sm]
      calc omegaMax * (1 - (49 / 10 : ℝ) * u)
          ≤ omegaMax * ((1 - (97 / 10 : ℝ) * u) * (1 + (49 / 10 : ℝ) * u)) :=
            mul_le_mul_of_nonneg_left hc omegaMax_pos.le
        _ = omegaMax * (1 - (97 / 10 : ℝ) * u) * (1 + (49 / 10 : ℝ) * u) := by ring
    exact le_of_mul_le_mul_right (le_trans h1 h2) (by linarith only [u_pos] : 0 < 1 + (49 / 10 : ℝ) * u)
  have hG_quarter : G ≤ (1 / 4 : ℝ) * omegaMax * (1 + 10 * u) := by linarith only [h4G_le]
  have ⟨hb1_fin, hb2_fin, ht1_fin, ht2_fin, htriple_fin, htwice_fin, htwice_le⟩ :=
    triple_step M e12 e13 e23 he13 hm12_fin hm23_fin hm12_le hG_quarter
  change |v.twice.val| ≤ (1 + (63 / 10 : ℝ) * u) * (2 * G) + 16 * etaMin * omegaMax at htwice_le

  have hd123_bd : |v.d123.val| ≤ (1 + (21 / 10 : ℝ) * u) * |d123e| + 2 * etaMin * omegaMax :=
    two_mul_bd M hd12_fin hd123_fin
  have hw3_bd : |v.w3.val| ≤ (1 + (32 / 10 : ℝ) * u) * |w3e| + 3 * etaMin * omegaMax :=
    w3_bd M d3 e12 hd3 hm12_fin hw3_fin
  have hw1_nn : 0 ≤ v.w1.val := mul_rn_nonneg_of_nonneg M hd1_pos.le (sq_sum_val_nonneg M hm23_fin) hw1_fin
  have hw2_nn : 0 ≤ v.w2.val := mul_rn_nonneg_of_nonneg M hd2_pos.le (sq_sum_val_nonneg M hm13_fin) hw2_fin

  have hminor3_ne_negInf : v.minor3 ≠ .negInf := by
    intro h; change flt v.t3 v.minor3 at hthree; rw [h] at hthree
    cases ht3 : v.t3 <;> simp [ht3, flt] at hthree
  have ha2_ne_negInf : v.a2 ≠ .negInf := by
    intro h
    have : v.minor3 = .negInf := by
      change M.sub_rn v.a2 v.w3 = .negInf; rw [h]; exact sub_rn_negInf_of_negInf_left M hw3_fin
    exact hminor3_ne_negInf this
  have ha1_ne_negInf : v.a1 ≠ .negInf := by
    intro h
    have : v.a2 = .negInf := by
      change M.sub_rn v.a1 v.w2 = .negInf; rw [h]; exact sub_rn_negInf_of_negInf_left M hw2_fin
    exact ha2_ne_negInf this
  have ha0_ne_negInf : v.a0 ≠ .negInf := by
    intro h
    have : v.a1 = .negInf := by
      change M.sub_rn v.a0 v.w1 = .negInf; rw [h]; exact sub_rn_negInf_of_negInf_left M hw1_fin
    exact ha1_ne_negInf this

  have ha0_fin : v.a0.IsFin := by
    cases ha0 : v.a0 with
    | finite _ _ => trivial
    | nan => exact absurd ha0 (add_rn_not_nan M hd123_fin htwice_fin)
    | negInf => exact absurd ha0 ha0_ne_negInf
    | posInf =>
      exfalso
      have hsum_gt : omegaMax < v.d123.val + v.twice.val := by
        by_contra hle; push Not at hle
        have hfin : (M.add_rn v.d123 v.twice).IsFin := by
          by_contra hinf
          change M.add_rn v.d123 v.twice = .posInf at ha0
          have hnn : 0 ≤ v.d123.val + v.twice.val := by
            by_contra hneg; push Not at hneg
            cases hd123' : v.d123 with
            | finite x hx =>
              cases htw' : v.twice with
              | finite y hy =>
                rw [hd123', htw', M.add_rn_eq] at ha0
                change roundRNVal M.rn M.rn_mem (x + y) = .posInf at ha0
                unfold roundRNVal at ha0
                split_ifs at ha0 with hbd hpos
                simp only [hd123', htw', Float64Val.val] at hneg
                linarith
              | _ => change v.twice.IsFin at htwice_fin; rw [htw'] at htwice_fin; exact htwice_fin.elim
            | _ => change v.d123.IsFin at hd123_fin; rw [hd123'] at hd123_fin; exact hd123_fin.elim
          exact hinf (add_rn_isFin_of_le M hd123_fin htwice_fin
            (by rw [abs_of_nonneg hnn]; nlinarith only [hle, omegaMax_pos, u_pos]))
        change M.add_rn v.d123 v.twice = .posInf at ha0
        rw [ha0] at hfin; exact hfin
      have hd123_pos : 0 < v.d123.val := by
        have h2G_le : 2 * G ≤ omegaMax * (1 + 10 * u) / 2 := by linarith only [hG_quarter]
        have hmul := mul_le_mul_of_nonneg_left h2G_le (by linarith only [u_pos] : 0 ≤ 1 + (63 / 10 : ℝ) * u)
        have hc : (1 + (63 / 10 : ℝ) * u) * (1 + 10 * u) / 2 ≤ 55 / 100 := by
          nlinarith only [u_pos, hu_sm]
        have hcm : (1 + (63 / 10 : ℝ) * u) * (omegaMax * (1 + 10 * u) / 2) ≤ (55 / 100 : ℝ) * omegaMax := by
          rw [show (1 + (63 / 10 : ℝ) * u) * (omegaMax * (1 + 10 * u) / 2) =
            ((1 + (63 / 10 : ℝ) * u) * (1 + 10 * u) / 2) * omegaMax by ring]
          exact mul_le_mul_of_nonneg_right hc omegaMax_pos.le
        have he : 16 * etaMin * omegaMax ≤ (5 / 100 : ℝ) * omegaMax := by
          have := mul_le_mul_of_nonneg_left etaMin_om_le_tiny_u_om (by norm_num : (0 : ℝ) ≤ 16)
          have huom := mul_le_mul_of_nonneg_right (by linarith only [hu_sm] : 16 * (u / (10 : ℝ) ^ 20) ≤ 5 / 100) omegaMax_pos.le
          have heq1 : 16 * (u * omegaMax / (10 : ℝ) ^ 20) = 16 * (u / (10 : ℝ) ^ 20) * omegaMax := by ring
          linarith only [this, heq1, huom]
        have htw_half : |v.twice.val| ≤ (6 / 10 : ℝ) * omegaMax := by
          linarith only [htwice_le, hmul, hcm, he]
        linarith only [hsum_gt, (abs_le.mp htw_half).2, omegaMax_pos]
      have hd3_pos : 0 < d3.val := by
        by_contra hle; push Not at hle
        have hd12_nn : 0 ≤ v.d12.val := by linarith only [hminor2_gap, hm12_nn, hgap_nn_m2]
        have : v.d123.val ≤ 0 := by
          rw [show v.d123.val = M.rn (v.d12.val * d3.val) from mul_rn_val M hd123_fin, ← rn_zero M]
          exact rn_mono M (mul_nonpos_of_nonneg_of_nonpos hd12_nn hle)
        linarith only [hd123_pos, this]
      have hd123e_nn : 0 ≤ d123e := mul_nonneg (mul_nonneg hd1_pos.le hd2_pos.le) hd3_pos.le
      have hw3e_nn : 0 ≤ w3e := mul_nonneg hd3_pos.le (sq_nonneg _)
      have hS' : d1.val * d2.val * d3.val + 2 * (‖e12.val‖ * ‖e13.val‖ * ‖e23.val‖) +
          d1.val * ‖e23.val‖ ^ 2 + d2.val * ‖e13.val‖ ^ 2 + d3.val * ‖e12.val‖ ^ 2 ≤ omegaMax * (1 + 10 * u) := by
        have h := le_trans hS_ge hS_le
        rwa [abs_of_nonneg hd123e_nn, abs_of_nonneg hw3e_nn] at h
      have hcontra : v.d123.val + v.twice.val ≤ omegaMax * (1 + u / 2) :=
        a0_posInf_contra hd1_pos hd2_pos hd3_pos (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
          hd12_e12_pos hS' (abs_le.mp (val_abs_le_om hd123_fin)).2
          (by have := le_trans (le_abs_self _) hd123_bd; rwa [abs_of_nonneg hd123e_nn] at this)
          (le_trans (le_abs_self _) htwice_le) hsum_gt
      have hfin : v.a0.IsFin := add_rn_isFin_of_le M hd123_fin htwice_fin
        (by rw [abs_of_nonneg (by change 0 ≤ v.d123.val + v.twice.val; linarith only [hsum_gt, omegaMax_pos])]; exact hcontra)
      rw [ha0] at hfin; exact hfin

  have ha1_fin : v.a1.IsFin := by
    cases ha1 : v.a1 with
    | finite _ _ => trivial
    | nan => exact absurd ha1 (sub_rn_not_nan M ha0_fin hw1_fin)
    | negInf => exact absurd ha1 ha1_ne_negInf
    | posInf => exact absurd ha1 (sub_rn_not_posInf_of_nonneg M ha0_fin hw1_fin hw1_nn)
  have ha2_fin : v.a2.IsFin := by
    cases ha2 : v.a2 with
    | finite _ _ => trivial
    | nan => exact absurd ha2 (sub_rn_not_nan M ha1_fin hw2_fin)
    | negInf => exact absurd ha2 ha2_ne_negInf
    | posInf => exact absurd ha2 (sub_rn_not_posInf_of_nonneg M ha1_fin hw2_fin hw2_nn)
  have hminor3_fin : v.minor3.IsFin := by
    cases hm3 : v.minor3 with
    | finite _ _ => trivial
    | nan => exact absurd hm3 (sub_rn_not_nan M ha2_fin hw3_fin)
    | negInf => exact absurd hm3 hminor3_ne_negInf
    | posInf =>
      exfalso
      rcases le_or_gt 0 d3.val with hd3_nn | hd3_neg
      · have hw3_nn : 0 ≤ v.w3.val := mul_rn_nonneg_of_nonneg M hd3_nn hm12_nn hw3_fin
        exact sub_rn_not_posInf_of_nonneg M ha2_fin hw3_fin hw3_nn hm3
      · have hd12_nn : 0 ≤ v.d12.val := by linarith only [hminor2_gap, hm12_nn, hgap_nn_m2]
        have hd123_np : v.d123.val ≤ 0 := by
          rw [show v.d123.val = M.rn (v.d12.val * d3.val) from mul_rn_val M hd123_fin, ← rn_zero M]
          exact rn_mono M (mul_nonpos_of_nonneg_of_nonpos hd12_nn hd3_neg.le)
        have ha0_le : v.a0.val ≤ v.twice.val := by
          rw [show v.a0.val = M.rn (v.d123.val + v.twice.val) from add_rn_val M ha0_fin]
          cases htw : v.twice with
          | finite tv htv =>
            have h1 := rn_mono M (by linarith only [hd123_np] : v.d123.val + tv ≤ tv)
            rwa [rn_id M htv.1] at h1
          | _ => change v.twice.IsFin at htwice_fin; rw [htw] at htwice_fin; exact htwice_fin.elim
        have ha1_le : v.a1.val ≤ v.a0.val := by
          rw [show v.a1.val = M.rn (v.a0.val - v.w1.val) from sub_rn_val M ha1_fin]
          cases ha0' : v.a0 with
          | finite a0v ha0v =>
            have h1 := rn_mono M (by linarith only [hw1_nn] : a0v - v.w1.val ≤ a0v)
            rwa [rn_id M ha0v.1] at h1
          | _ => change v.a0.IsFin at ha0_fin; rw [ha0'] at ha0_fin; exact ha0_fin.elim
        have ha2_le : v.a2.val ≤ v.a1.val := by
          rw [show v.a2.val = M.rn (v.a1.val - v.w2.val) from sub_rn_val M ha2_fin]
          cases ha1' : v.a1 with
          | finite a1v ha1v =>
            have h1 := rn_mono M (by linarith only [hw2_nn] : a1v - v.w2.val ≤ a1v)
            rwa [rn_id M ha1v.1] at h1
          | _ => change v.a1.IsFin at ha1_fin; rw [ha1'] at ha1_fin; exact ha1_fin.elim
        have hw3_le_d123 : |w3e| ≤ |d123e| := by
          simp only [w3e, d123e, abs_mul, abs_of_pos hd1_pos, abs_of_pos hd2_pos,
            abs_of_neg hd3_neg, abs_of_nonneg (sq_nonneg ‖e12.val‖)]
          nlinarith only [hd12_e12_pos, hd3_neg]
        have h2G_w3 : 2 * G + |w3e| ≤ omegaMax * (1 + 10 * u) / 2 := by
          linarith only [hS_ge, hS_le, hw3_le_d123, h2G_le_w12]
        have hdiff_le : v.a2.val - v.w3.val ≤ omegaMax * (1 + u / 2) :=
          minor3_neg_diff_le h2G_w3
            (le_trans (le_trans ha2_le (le_trans ha1_le ha0_le)) (le_trans (le_abs_self _) htwice_le))
            (le_trans (neg_le_abs _) hw3_bd)
        exact sub_rn_not_posInf_of_le M ha2_fin hw3_fin hdiff_le hm3

  intro x hx
  simp only [HermitianValues.all, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;> assumption

end NSOrbit
