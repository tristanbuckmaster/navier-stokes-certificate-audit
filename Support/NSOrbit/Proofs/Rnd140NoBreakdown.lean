import NSOrbit.Statements.Rnd2bA
import NSOrbit.Proofs.CntNoBreakdown
import NSOrbit.Proofs.Rnd111Main
import NSOrbit.Proofs.Rnd112Main
import NSOrbit.Proofs.Rnd205Main

open scoped BigOperators Classical Matrix
open NSOrbit.Rnd2aDefs NSOrbit.Rnd2aA NSOrbit.Rnd2bDefs

namespace NSOrbit

namespace Rnd140Main

private lemma isFloat64Unbounded_of_isFin {x : Float64Val} (hx : x.IsFin) :
    IsFloat64Unbounded x.val := by
  cases x with
  | finite v hv => exact hv.1
  | posInf | negInf | nan => simp [Float64Val.IsFin] at hx

private lemma isFloat64Unbounded_add_of_small {a b : ℝ}
    (ha : IsFloat64Unbounded a) (hb : IsFloat64Unbounded b)
    (hsm : |a + b| < (2 : ℝ) ^ (-1022 : ℤ)) : IsFloat64Unbounded (a + b) := by
  rcases ha with ⟨m1, e1, _, he1, rfl⟩
  rcases hb with ⟨m2, e2, _, he2, rfl⟩
  have hd1 : 0 ≤ e1 + 1074 := by omega
  have hd2 : 0 ≤ e2 + 1074 := by omega
  set k1 : ℕ := (e1 + 1074).toNat
  set k2 : ℕ := (e2 + 1074).toNat
  set M : ℤ := m1 * (2 : ℤ) ^ k1 + m2 * (2 : ℤ) ^ k2
  have hsum : (m1 : ℝ) * (2 : ℝ) ^ e1 + (m2 : ℝ) * (2 : ℝ) ^ e2 = (M : ℝ) * (2 : ℝ) ^ (-1074 : ℤ) := by
    have h1 : (2 : ℝ) ^ e1 = (2 : ℝ) ^ k1 * (2 : ℝ) ^ (-1074 : ℤ) := by
      rw [← zpow_natCast (2 : ℝ) k1, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega
    have h2 : (2 : ℝ) ^ e2 = (2 : ℝ) ^ k2 * (2 : ℝ) ^ (-1074 : ℤ) := by
      rw [← zpow_natCast (2 : ℝ) k2, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega
    rw [h1, h2]; push_cast [M]; ring
  refine ⟨M, -1074, ?_, by omega, hsum⟩
  rw [hsum, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) (-1074 : ℤ))] at hsm
  have hM_lt_real : |(M : ℝ)| < (2 : ℝ) ^ (52 : ℤ) := by
    have hmul : (2 : ℝ) ^ (-1022 : ℤ) = (2 : ℝ) ^ (52 : ℤ) * (2 : ℝ) ^ (-1074 : ℤ) := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1
    rw [hmul] at hsm
    exact lt_of_mul_lt_mul_right hsm (le_of_lt (zpow_pos (by norm_num : (0 : ℝ) < 2) (-1074 : ℤ)))
  have hM_lt : |M| < (2 : ℤ) ^ 52 := by exact_mod_cast hM_lt_real
  omega

private lemma rn_eq_self (M : ArithModel) {x : ℝ} (hx : IsFloat64Unbounded x) : M.rn x = x := by
  have h := M.rn_nearest x x hx
  simp only [sub_self, abs_zero] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

private lemma isFin_add_rn_args {M : ArithModel} {a b : Float64Val}
    (h : (M.add_rn a b).IsFin) : a.IsFin ∧ b.IsFin := by
  rw [M.add_rn_eq] at h
  cases a <;> cases b <;> simp [ieeeAdd, Float64Val.IsFin] at h ⊢

private lemma isFin_mul_rn_args {M : ArithModel} {a b : Float64Val}
    (h : (M.mul_rn a b).IsFin) : a.IsFin ∧ b.IsFin := by
  rw [M.mul_rn_eq] at h
  cases a <;> cases b <;> simp [ieeeMul, Float64Val.IsFin] at h ⊢
  all_goals split_ifs at h <;> simp at h

private lemma isFin_fClampMin_right_of_ne_negInf {lo x : Float64Val} (hlo : lo.IsFin)
    (hne : x ≠ .negInf) (h : (fClampMin lo x).IsFin) : x.IsFin := by
  cases lo <;> cases x <;> simp [fClampMin, fMax, Float64Val.IsFin] at hlo hne h ⊢

private lemma fClampMin_val_ge_left {lo x : Float64Val} (hlo : lo.IsFin) (hx : x.IsFin) :
    lo.val ≤ (fClampMin lo x).val := by
  cases lo with
  | finite lv hlv =>
    cases x with
    | finite xv hxv =>
      simp only [fClampMin, fMax, Float64Val.val]
      split_ifs with h
      · exact h
      · exact le_refl lv
    | posInf | negInf | nan => simp [Float64Val.IsFin] at hx
  | posInf | negInf | nan => simp [Float64Val.IsFin] at hlo

private lemma fClampMin_val_ge_right {lo x : Float64Val} (hlo : lo.IsFin) (hx : x.IsFin) :
    x.val ≤ (fClampMin lo x).val := by
  cases lo with
  | finite lv hlv =>
    cases x with
    | finite xv hxv =>
      simp only [fClampMin, fMax, Float64Val.val]
      split_ifs with h
      · exact le_refl xv
      · exact le_of_not_ge h
    | posInf | negInf | nan => simp [Float64Val.IsFin] at hx
  | posInf | negInf | nan => simp [Float64Val.IsFin] at hlo

private lemma pow2_1022_le_half_600 : (2 : ℝ) ^ (-1022 : ℤ) ≤ (1 - u) * (2 : ℝ) ^ (-600 : ℤ) := by
  have h12 : (2 : ℝ) ^ (-1022 : ℤ) ≤ (2 : ℝ) ^ (-601 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)
  have h601 : (2 : ℝ) ^ (-601 : ℤ) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-600 : ℤ) := by
    rw [show (-601 : ℤ) = (-1) + (-600) by omega, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  have hu : (1 / 2 : ℝ) ≤ 1 - u := by unfold u; norm_num
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (-600 : ℤ) := le_of_lt (zpow_pos (by norm_num : (0 : ℝ) < 2) (-600 : ℤ))
  calc (2 : ℝ) ^ (-1022 : ℤ)
      ≤ (2 : ℝ) ^ (-601 : ℤ) := h12
    _ = (1 / 2 : ℝ) * (2 : ℝ) ^ (-600 : ℤ) := h601
    _ ≤ (1 - u) * (2 : ℝ) ^ (-600 : ℤ) := mul_le_mul_of_nonneg_right hu hpos

private lemma one_le_one_sub_u_mul_SF : (1 : ℝ) ≤ (1 - u) * (1 + (2 : ℝ) ^ (-30 : ℤ)) := by
  unfold u; norm_num

private lemma one_le_pow4_SF2 : (1 : ℝ) ≤ (1 - u) ^ 4 * (1 + (2 : ℝ) ^ (-30 : ℤ)) ^ 2 := by
  unfold u; norm_num

private lemma pow2_1023_le_omegaMax : (2 : ℝ) ^ (1023 : ℤ) ≤ omegaMax := by
  unfold omegaMax
  calc (2 : ℝ) ^ (1023 : ℤ)
      = (2 : ℝ) ^ (1024 : ℤ) - (2 : ℝ) ^ (1023 : ℤ) := by
          rw [show (1024 : ℤ) = 1 + 1023 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          have h21 : (2 : ℝ) ^ (1 : ℤ) = 2 := by norm_num
          rw [h21]; ring
    _ ≤ (2 : ℝ) ^ (1024 : ℤ) - (2 : ℝ) ^ (971 : ℤ) :=
          sub_le_sub_left (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)) _

private lemma f64_pow2_neg600_spec :
    (f64 ((2 : ℝ) ^ (-600 : ℤ))).IsFin ∧
    (f64 ((2 : ℝ) ^ (-600 : ℤ))).val = (2 : ℝ) ^ (-600 : ℤ) := by
  have h : IsFloat64 ((2 : ℝ) ^ (-600 : ℤ)) :=
    ⟨⟨1, -600, by norm_num, by omega, by simp⟩, by
      rw [abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)]
      exact le_trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)) pow2_1023_le_omegaMax⟩
  unfold f64
  rw [dif_pos h]
  exact ⟨trivial, rfl⟩

private lemma sumFactor_spec :
    sumFactor.IsFin ∧ sumFactor.val = 1 + (2 : ℝ) ^ (-30 : ℤ) := by
  have hmem : IsFloat64Unbounded (1 + (2 : ℝ) ^ (-30 : ℤ)) :=
    ⟨(2 : ℤ) ^ 30 + 1, -30, by norm_num, by omega, by norm_num⟩
  have hle : |1 + (2 : ℝ) ^ (-30 : ℤ)| ≤ omegaMax := by
    rw [abs_of_pos (by positivity)]
    have h1 : 1 + (2 : ℝ) ^ (-30 : ℤ) ≤ (2 : ℝ) ^ (1 : ℤ) := by norm_num
    have h2 : (2 : ℝ) ^ (1 : ℤ) ≤ (2 : ℝ) ^ (1023 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)
    exact le_trans h1 (le_trans h2 pow2_1023_le_omegaMax)
  have h : IsFloat64 (1 + (2 : ℝ) ^ (-30 : ℤ)) := ⟨hmem, hle⟩
  unfold sumFactor f64
  rw [dif_pos h]
  exact ⟨trivial, rfl⟩

private lemma pow2Exponent_ge (x : Float64Val) : -149 ≤ pow2Exponent x := by
  cases x with
  | finite v hv =>
    simp only [pow2Exponent]
    split_ifs with hlt
    · have hlt2 : (2 : ℝ) ^ (-150 : ℤ) < (2 : ℝ) ^ (Int.log 2 v + 1) :=
        lt_trans hlt (Int.lt_zpow_succ_log_self (by norm_num : 1 < 2) v)
      have hidx : (-150 : ℤ) < Int.log 2 v + 1 :=
        (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlt2
      omega
    · omega
  | posInf | negInf | nan => simp [pow2Exponent]

private lemma exactPow2_val_of_isFin {e : ℤ} (he_lo : -1074 ≤ e) (hfin : (exactPow2 e).IsFin) :
    e ≤ 1023 ∧ (exactPow2 e).val = (2 : ℝ) ^ e := by
  have he_hi : e ≤ 1023 := by
    by_contra hgt; push Not at hgt
    simp [exactPow2, hgt, Float64Val.IsFin] at hfin
  refine ⟨he_hi, ?_⟩
  have hmem : IsFloat64 ((2 : ℝ) ^ e) :=
    ⟨⟨1, e, by norm_num, he_lo, by simp⟩, by
      rw [abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) e)]
      exact le_trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he_hi) pow2_1023_le_omegaMax⟩
  have hne : ¬ (1023 < e) := by omega
  unfold exactPow2
  rw [if_neg hne, if_pos he_lo]
  unfold f64; rw [dif_pos hmem]; rfl

private lemma exactPow2_isFin_of_bounds {e : ℤ} (hlo : -1074 ≤ e) (hhi : e ≤ 1023) :
    (exactPow2 e).IsFin ∧ (exactPow2 e).val = (2 : ℝ) ^ e := by
  have hmem : IsFloat64 ((2 : ℝ) ^ e) :=
    ⟨⟨1, e, by norm_num, hlo, by simp⟩, by
      rw [abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) e)]
      exact le_trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hhi) pow2_1023_le_omegaMax⟩
  have hne : ¬ (1023 < e) := by omega
  unfold exactPow2
  rw [if_neg hne, if_pos hlo]
  unfold f64; rw [dif_pos hmem]
  exact ⟨trivial, rfl⟩

private lemma add_rn_lo (M : ArithModel) {a b : Float64Val}
    (ha : a.IsFin) (hb : b.IsFin) (hf : (M.add_rn a b).IsFin)
    (hann : 0 ≤ a.val) (hbnn : 0 ≤ b.val) :
    0 ≤ (M.add_rn a b).val ∧ (1 - u) * (a.val + b.val) ≤ (M.add_rn a b).val := by
  rw [Rnd205Main.add_rn_val M ha hb hf]
  have hsum_nn : 0 ≤ a.val + b.val := add_nonneg hann hbnn
  refine ⟨Rnd205Main.rn_nonneg M hsum_nn, ?_⟩
  by_cases h : (2 : ℝ) ^ (-1022 : ℤ) ≤ |a.val + b.val|
  · have herr := Rnd205Main.rn_rel_err_of_ge M h
    rw [abs_of_nonneg hsum_nn] at herr
    linarith [(abs_le.mp herr).1]
  · push Not at h
    rw [rn_eq_self M (isFloat64Unbounded_add_of_small (isFloat64Unbounded_of_isFin ha)
      (isFloat64Unbounded_of_isFin hb) h)]
    have hu_pos : 0 < u := by unfold u; positivity
    nlinarith

private lemma mul_rn_lo_ge (M : ArithModel) {a b : Float64Val}
    (ha : a.IsFin) (hb : b.IsFin) (hf : (M.mul_rn a b).IsFin)
    (hann : 0 ≤ a.val) (hbnn : 0 ≤ b.val) (hge : (2 : ℝ) ^ (-1022 : ℤ) ≤ a.val * b.val) :
    (1 - u) * (a.val * b.val) ≤ (M.mul_rn a b).val := by
  rw [Rnd205Main.mul_rn_val M ha hb hf]
  have hprod_nn : 0 ≤ a.val * b.val := mul_nonneg hann hbnn
  have herr := Rnd205Main.rn_rel_err_of_ge M (by rwa [abs_of_nonneg hprod_nn])
  rw [abs_of_nonneg hprod_nn] at herr
  linarith [(abs_le.mp herr).1]

private lemma omegaMax_mem : IsFloat64Unbounded omegaMax :=
  ⟨(2 : ℤ) ^ 53 - 1, 971, by norm_num, by omega, by
    unfold omegaMax
    have h1 : (((2 : ℤ) ^ 53 - 1 : ℤ) : ℝ) = (2 : ℝ) ^ (53 : ℤ) - 1 := by norm_num
    rw [h1, sub_mul, one_mul, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num⟩

private lemma add_ru_nonNegOrInf (M : ArithModel) {a b : Float64Val}
    (ha : a ≠ .negInf ∧ (a.IsFin → 0 ≤ a.val)) (hb : b ≠ .negInf ∧ (b.IsFin → 0 ≤ b.val)) :
    M.add_ru a b ≠ .negInf ∧ ((M.add_ru a b).IsFin → 0 ≤ (M.add_ru a b).val) := by
  rw [M.add_ru_eq]
  cases a with
  | finite av hav =>
    cases b with
    | finite bv hbv =>
      change (roundRUVal M.ru M.ru_mem (av + bv) ≠ .negInf) ∧
        ((roundRUVal M.ru M.ru_mem (av + bv)).IsFin → 0 ≤ (roundRUVal M.ru M.ru_mem (av + bv)).val)
      have hnn : 0 ≤ M.ru (av + bv) := le_trans (add_nonneg (ha.2 trivial) (hb.2 trivial)) (M.ru_ge _)
      unfold roundRUVal
      split_ifs with h1 h2 <;> simp [Float64Val.IsFin, Float64Val.val, hnn]
      have hle_ω : M.ru (av + bv) ≤ omegaMax := M.ru_least (av + bv) omegaMax omegaMax_mem (le_of_not_gt h2)
      exact absurd (by rwa [abs_of_nonneg hnn]) h1
    | posInf => simp [ieeeAdd, Float64Val.IsFin]
    | negInf => exact absurd rfl hb.1
    | nan => simp [ieeeAdd, Float64Val.IsFin]
  | posInf =>
    cases b with
    | finite _ _ => simp [ieeeAdd, Float64Val.IsFin]
    | posInf => simp [ieeeAdd, Float64Val.IsFin]
    | negInf => exact absurd rfl hb.1
    | nan => simp [ieeeAdd, Float64Val.IsFin]
  | negInf => exact absurd rfl ha.1
  | nan => simp [ieeeAdd, Float64Val.IsFin]

private lemma mul_ru_nonNegOrInf (M : ArithModel) {a b : Float64Val}
    (ha : a ≠ .negInf ∧ (a.IsFin → 0 ≤ a.val)) (hb : b ≠ .negInf ∧ (b.IsFin → 0 ≤ b.val)) :
    M.mul_ru a b ≠ .negInf ∧ ((M.mul_ru a b).IsFin → 0 ≤ (M.mul_ru a b).val) := by
  rw [M.mul_ru_eq]
  cases a with
  | finite av hav =>
    cases b with
    | finite bv hbv =>
      change (roundRUVal M.ru M.ru_mem (av * bv) ≠ .negInf) ∧
        ((roundRUVal M.ru M.ru_mem (av * bv)).IsFin → 0 ≤ (roundRUVal M.ru M.ru_mem (av * bv)).val)
      have hnn : 0 ≤ M.ru (av * bv) := le_trans (mul_nonneg (ha.2 trivial) (hb.2 trivial)) (M.ru_ge _)
      unfold roundRUVal
      split_ifs with h1 h2 <;> simp [Float64Val.IsFin, Float64Val.val, hnn]
      have hle_ω : M.ru (av * bv) ≤ omegaMax := M.ru_least (av * bv) omegaMax omegaMax_mem (le_of_not_gt h2)
      exact absurd (by rwa [abs_of_nonneg hnn]) h1
    | posInf =>
      simp only [ieeeMul]
      split_ifs with h0 h1
      · simp [Float64Val.IsFin]
      · simp [Float64Val.IsFin]
      · exfalso; exact h1 (lt_of_le_of_ne (ha.2 trivial) (Ne.symm h0))
    | negInf => exact absurd rfl hb.1
    | nan => simp [ieeeMul, Float64Val.IsFin]
  | posInf =>
    cases b with
    | finite bv hbv =>
      simp only [ieeeMul]
      split_ifs with h0 h1
      · simp [Float64Val.IsFin]
      · simp [Float64Val.IsFin]
      · exfalso; exact h1 (lt_of_le_of_ne (hb.2 trivial) (Ne.symm h0))
    | posInf => simp [ieeeMul, Float64Val.IsFin]
    | negInf => exact absurd rfl hb.1
    | nan => simp [ieeeMul, Float64Val.IsFin]
  | negInf => exact absurd rfl ha.1
  | nan => simp [ieeeMul, Float64Val.IsFin]

private lemma fma_ru_nonNegOrInf (M : ArithModel) {a b c : Float64Val}
    (ha : a ≠ .negInf ∧ (a.IsFin → 0 ≤ a.val)) (hb : b ≠ .negInf ∧ (b.IsFin → 0 ≤ b.val))
    (hc : c ≠ .negInf ∧ (c.IsFin → 0 ≤ c.val)) :
    M.fma_ru a b c ≠ .negInf ∧ ((M.fma_ru a b c).IsFin → 0 ≤ (M.fma_ru a b c).val) := by
  rw [M.fma_ru_eq]
  cases a with
  | finite av hav =>
    cases b with
    | finite bv hbv =>
      cases c with
      | finite cv hcv =>
        change (roundRUVal M.ru M.ru_mem (av * bv + cv) ≠ .negInf) ∧
          ((roundRUVal M.ru M.ru_mem (av * bv + cv)).IsFin → 0 ≤ (roundRUVal M.ru M.ru_mem (av * bv + cv)).val)
        have hnn : 0 ≤ M.ru (av * bv + cv) :=
          le_trans (add_nonneg (mul_nonneg (ha.2 trivial) (hb.2 trivial)) (hc.2 trivial)) (M.ru_ge _)
        unfold roundRUVal
        split_ifs with h1 h2 <;> simp [Float64Val.IsFin, Float64Val.val, hnn]
        have hle_ω : M.ru (av * bv + cv) ≤ omegaMax := M.ru_least (av * bv + cv) omegaMax omegaMax_mem (le_of_not_gt h2)
        exact absurd (by rwa [abs_of_nonneg hnn]) h1
      | posInf => simp [ieeeFma, Float64Val.IsFin]
      | negInf => exact absurd rfl hc.1
      | nan => simp [ieeeFma, Float64Val.IsFin]
    | posInf =>
      cases c with
      | finite _ _ | posInf =>
        simp only [ieeeFma, ieeeMul]; split_ifs with h0 h1 <;> simp [ieeeAdd, Float64Val.IsFin]
        all_goals exfalso; exact h1 (lt_of_le_of_ne (ha.2 trivial) (Ne.symm h0))
      | negInf => exact absurd rfl hc.1
      | nan => simp [ieeeFma, Float64Val.IsFin]
    | negInf => exact absurd rfl hb.1
    | nan => simp [ieeeFma, Float64Val.IsFin]
  | posInf =>
    cases b with
    | finite bv hbv =>
      cases c with
      | finite _ _ | posInf =>
        simp only [ieeeFma, ieeeMul]; split_ifs with h0 h1 <;> simp [ieeeAdd, Float64Val.IsFin]
        all_goals exfalso; exact h1 (lt_of_le_of_ne (hb.2 trivial) (Ne.symm h0))
      | negInf => exact absurd rfl hc.1
      | nan => simp [ieeeFma, Float64Val.IsFin]
    | posInf =>
      cases c with
      | finite _ _ | posInf => simp [ieeeFma, ieeeMul, ieeeAdd, Float64Val.IsFin]
      | negInf => exact absurd rfl hc.1
      | nan => simp [ieeeFma, Float64Val.IsFin]
    | negInf => exact absurd rfl hb.1
    | nan => simp [ieeeFma, Float64Val.IsFin]
  | negInf => exact absurd rfl ha.1
  | nan => simp [ieeeFma, Float64Val.IsFin]

private lemma abs_nonNegOrInf (x : Float64Val) :
    x.abs ≠ .negInf ∧ (x.abs.IsFin → 0 ≤ x.abs.val) := by
  cases x <;> simp [Float64Val.abs, Float64Val.IsFin, Float64Val.val]

private lemma absSumsSame_nonNegOrInf (M : ArithModel) (cx : Bool) (hi : Words) (lo : Option Words)
    (n : ℕ) (w : Option (ℕ → Float64Val)) (lower : Option ℤ) (r : ℕ → Float64Val) (i : ℕ)
    (hw : ∀ f, w = some f → ∀ j, (f j) ≠ .negInf ∧ ((f j).IsFin → 0 ≤ (f j).val))
    (hr : r i ≠ .negInf ∧ ((r i).IsFin → 0 ≤ (r i).val)) :
    absSumsSame M cx hi lo n w lower r i ≠ .negInf ∧
    ((absSumsSame M cx hi lo n w lower r i).IsFin → 0 ≤ (absSumsSame M cx hi lo n w lower r i).val) := by
  have hwt : ∀ j, weightOr1 w j ≠ .negInf ∧ ((weightOr1 w j).IsFin → 0 ≤ (weightOr1 w j).val) := by
    intro j; cases hw_c : w with
    | none => simp [weightOr1, float64One, Float64Val.val]
    | some f => exact hw f hw_c j
  have hent : ∀ a b, absEntry M cx hi lo lower n a b ≠ .negInf ∧
      ((absEntry M cx hi lo lower n a b).IsFin → 0 ≤ (absEntry M cx hi lo lower n a b).val) := by
    intro a b
    unfold absEntry
    by_cases hst : absStored lower n a b
    · rw [if_pos hst]
      cases cx with
      | false =>
        cases lo with
        | none =>
          dsimp only [Bool.false_eq_true, ↓reduceIte]
          exact abs_nonNegOrInf (hi a b 0)
        | some l =>
          dsimp only [Bool.false_eq_true, ↓reduceIte]
          exact add_ru_nonNegOrInf M (abs_nonNegOrInf (hi a b 0)) (abs_nonNegOrInf (l a b 0))
      | true =>
        cases lo with
        | none =>
          dsimp only [↓reduceIte]
          exact add_ru_nonNegOrInf M (abs_nonNegOrInf (hi a b 0)) (abs_nonNegOrInf (hi a b 1))
        | some l =>
          dsimp only [↓reduceIte]
          exact add_ru_nonNegOrInf M
            (add_ru_nonNegOrInf M (add_ru_nonNegOrInf M (abs_nonNegOrInf (hi a b 0)) (abs_nonNegOrInf (hi a b 1)))
              (abs_nonNegOrInf (l a b 0))) (abs_nonNegOrInf (l a b 1))
    · rw [if_neg hst]
      exact ⟨by simp [float64Zero], fun _ => by simp [float64Zero, Float64Val.val]⟩
  have hwarp : ∀ (s : ℕ → Float64Val), (∀ k, s k ≠ .negInf ∧ ((s k).IsFin → 0 ≤ (s k).val)) →
      ∀ k, warpSumRU M s k ≠ .negInf ∧ ((warpSumRU M s k).IsFin → 0 ≤ (warpSumRU M s k).val) := by
    intro s hs
    have hstep : ∀ d (t : ℕ → Float64Val), (∀ k, t k ≠ .negInf ∧ ((t k).IsFin → 0 ≤ (t k).val)) →
        ∀ k, warpStep M d t k ≠ .negInf ∧ ((warpStep M d t k).IsFin → 0 ≤ (warpStep M d t k).val) := by
      intro d t ht k; unfold warpStep
      exact add_ru_nonNegOrInf M (ht k) (ht (k ^^^ d))
    exact hstep 1 _ (hstep 2 _ (hstep 4 _ (hstep 8 _ (hstep 16 s hs))))
  have hfold_add : ∀ (l : List ℕ) (f : ℕ → Float64Val) (acc : Float64Val),
      (∀ k, f k ≠ .negInf ∧ ((f k).IsFin → 0 ≤ (f k).val)) →
      (acc ≠ .negInf ∧ (acc.IsFin → 0 ≤ acc.val)) →
      l.foldl (fun s k => M.add_ru s (f k)) acc ≠ .negInf ∧
      ((l.foldl (fun s k => M.add_ru s (f k)) acc).IsFin →
        0 ≤ (l.foldl (fun s k => M.add_ru s (f k)) acc).val) := by
    intro l f acc hf hacc
    induction l generalizing acc with
    | nil => exact hacc
    | cons a rest ih => exact ih _ (add_ru_nonNegOrInf M hacc (hf a))
  have hrow : absSumsRow M cx hi lo n w lower (r i) i ≠ .negInf ∧
      ((absSumsRow M cx hi lo n w lower (r i) i).IsFin → 0 ≤ (absSumsRow M cx hi lo n w lower (r i) i).val) := by
    apply hfold_add _ _ _ ?_ hr
    intro bx; unfold absPartRow; split_ifs
    · simp [float64Zero, Float64Val.val]
    · apply hfold_add _ _ _ ?_ (by simp [float64Zero, Float64Val.val])
      intro w0; apply hwarp; intro lane
      apply mul_ru_nonNegOrInf M (hent _ _)
      split_ifs
      · exact hwt _
      · simp [float64Zero, Float64Val.val]
  unfold absSumsSame absSumsCol
  apply hfold_add _ _ _ ?_ hrow
  intro blkY; unfold absPartCol; split_ifs
  · simp [float64Zero, Float64Val.val]
  · have hfold_fma : ∀ (l : List ℕ) (acc : Float64Val),
        (acc ≠ .negInf ∧ (acc.IsFin → 0 ≤ acc.val)) →
        l.foldl (fun col t =>
          let i' := blkY * 64 + t
          if (match lower with | none => False | some d => (i : ℤ) = i' + d) then col
          else M.fma_ru (absEntry M cx hi lo lower n i' i) (weightOr1 w i') col) acc ≠ .negInf ∧
        ((l.foldl (fun col t =>
          let i' := blkY * 64 + t
          if (match lower with | none => False | some d => (i : ℤ) = i' + d) then col
          else M.fma_ru (absEntry M cx hi lo lower n i' i) (weightOr1 w i') col) acc).IsFin →
          0 ≤ (l.foldl (fun col t =>
            let i' := blkY * 64 + t
            if (match lower with | none => False | some d => (i : ℤ) = i' + d) then col
            else M.fma_ru (absEntry M cx hi lo lower n i' i) (weightOr1 w i') col) acc).val) := by
      intro l acc hacc
      induction l generalizing acc with
      | nil => exact hacc
      | cons t rest ih =>
        apply ih
        dsimp only
        split_ifs
        · exact hacc
        · exact fma_ru_nonNegOrInf M (hent _ _) (hwt _) hacc
    exact hfold_fma _ _ (by simp [float64Zero, Float64Val.val])

private lemma cAdd_nonneg (M : ArithModel) (nAdd : ℕ) (hf : (M.mul_rn float64Pow2Neg103 (f64 (nAdd : ℝ))).IsFin) :
    0 ≤ (M.mul_rn float64Pow2Neg103 (f64 (nAdd : ℝ))).val := by
  have hargs := isFin_mul_rn_args hf
  rw [Rnd205Main.mul_rn_val M hargs.1 hargs.2 hf]
  have hp_nn : 0 ≤ float64Pow2Neg103.val := by
    unfold float64Pow2Neg103 Float64Val.val; positivity
  have hn_nn : 0 ≤ (f64 (nAdd : ℝ)).val := by
    unfold f64
    split_ifs with h
    · simp [Float64Val.val]
    · simp [Float64Val.val]
  exact Rnd205Main.rn_nonneg M (mul_nonneg hp_nn hn_nn)

private lemma zeroDiagImag_herm_dist (cx : Bool) (B : BallMat) (X : ℕ → ℕ → ℂ) (i j : ℕ)
    (hX_diag : i = j → (X i j).im = 0)
    (hdist : ‖X i j - entryValue cx (fun c => (B.hi i j c, B.lo i j c))‖ ≤ (B.rad i j 0).val) :
    ‖X i j - entryValue cx (fun c => (zeroDiagImag cx B.hi i j c, zeroDiagImag cx B.lo i j c))‖ ≤
      (B.rad i j 0).val := by
  by_cases h : cx = true ∧ i = j
  · rcases h with ⟨rfl, rfl⟩
    have hre_eq : (entryValue true (fun c => (zeroDiagImag true B.hi i i c, zeroDiagImag true B.lo i i c))).re =
        (entryValue true (fun c => (B.hi i i c, B.lo i i c))).re := by
      simp [entryValue, zeroDiagImag]
    have him_zero : (entryValue true (fun c => (zeroDiagImag true B.hi i i c, zeroDiagImag true B.lo i i c))).im = 0 := by
      simp [entryValue, zeroDiagImag, float64Zero, Float64Val.val]
    have hnorm_eq : ‖X i i - entryValue true (fun c => (zeroDiagImag true B.hi i i c, zeroDiagImag true B.lo i i c))‖ =
        |(X i i).re - (entryValue true (fun c => (B.hi i i c, B.lo i i c))).re| := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      simp [hre_eq, him_zero, hX_diag rfl, Real.sqrt_sq_eq_abs]
    have hre_le : |(X i i).re - (entryValue true (fun c => (B.hi i i c, B.lo i i c))).re| ≤
        ‖X i i - entryValue true (fun c => (B.hi i i c, B.lo i i c))‖ := by
      simpa using Complex.abs_re_le_norm (X i i - entryValue true (fun c => (B.hi i i c, B.lo i i c)))
    linarith [hnorm_eq, hre_le, hdist]
  · have h0 : ∀ c, zeroDiagImag cx B.hi i j c = B.hi i j c := by
      intro c; simp only [zeroDiagImag]; rw [if_neg]; intro ⟨h1, h2, _⟩; exact h ⟨h1, h2⟩
    have h1 : ∀ c, zeroDiagImag cx B.lo i j c = B.lo i j c := by
      intro c; simp only [zeroDiagImag]; rw [if_neg]; intro ⟨h1, h2, _⟩; exact h ⟨h1, h2⟩
    simpa only [h0, h1] using hdist

end Rnd140Main

theorem rnd_140 : RND_140 := by
  intro M Lb cx n nAdd B weights X x hO hn hcont hXherm hnor
  dsimp only
  intro hdiag
  set h0 := zeroDiagImag cx B.hi
  set l0 := zeroDiagImag cx B.lo
  let scales : ℕ → Float64Val := fun i =>
    weights.casesOn (M.sqrt_rn (h0 i i 0).abs) (fun p => if i < p.1 then M.sqrt_rn (h0 i i 0).abs else p.2 i)
  let ew : ℕ → ℤ := fun i => pow2Exponent (scales i)
  let w : ℕ → Float64Val := fun i => exactPow2 (ew i)
  let iw : ℕ → Float64Val := fun i => exactPow2 (-ew i)
  let S0 : ℕ → Float64Val := absSumsSame M false B.rad none n (some iw) (some 0) zeroVec
  let S1 : ℕ → Float64Val := if nAdd = 0 then zeroVec else absSumsSame M cx h0 (some l0) n (some iw) (some 0) zeroVec
  let cAdd : Float64Val := M.mul_rn float64Pow2Neg103 (f64 (nAdd : ℝ))
  let rb : ℕ → Float64Val := fun i => fClampMin (f64 ((2 : ℝ) ^ (-600 : ℤ)))
    (M.mul_rn (M.mul_rn (M.mul_rn (w i) (M.add_rn (S0 i) (M.mul_rn (S1 i) cAdd))) sumFactor) sumFactor)
  set res := formBelowBall M Lb cx n nAdd B weights
  have hrb_fin : ∀ i < n, (rb i).IsFin := by
    intro i hi
    have h := hnor i hi
    cases weights <;> simpa [FormBelowBallNoReport, formBelowBall, rb, w, iw, ew, scales, S0, S1, cAdd, h0, l0] using h
  have hf600 := Rnd140Main.f64_pow2_neg600_spec
  have hSF := Rnd140Main.sumFactor_spec

  have hcomp_fin : ∀ i < n,
      (w i).IsFin ∧ (iw i).IsFin ∧ (w i).val = (2 : ℝ) ^ (ew i) ∧ (iw i).val = (2 : ℝ) ^ (-ew i) ∧
      (S0 i).IsFin ∧ (S1 i).IsFin ∧ (M.mul_rn (S1 i) cAdd).IsFin ∧
      (M.add_rn (S0 i) (M.mul_rn (S1 i) cAdd)).IsFin ∧
      (M.mul_rn (w i) (M.add_rn (S0 i) (M.mul_rn (S1 i) cAdd))).IsFin ∧
      (M.mul_rn (M.mul_rn (w i) (M.add_rn (S0 i) (M.mul_rn (S1 i) cAdd))) sumFactor).IsFin ∧
      (M.mul_rn (M.mul_rn (M.mul_rn (w i) (M.add_rn (S0 i) (M.mul_rn (S1 i) cAdd))) sumFactor) sumFactor).IsFin := by
    intro i hi
    have hmul_ne_negInf : ∀ a b : Float64Val, (a.IsFin → 0 ≤ a.val) → (b.IsFin → 0 ≤ b.val) →
        a ≠ .negInf → b ≠ .negInf → M.mul_rn a b ≠ .negInf := by
      intro a b ha hb hna hnb
      rw [M.mul_rn_eq]
      cases a with
      | finite av hav =>
        cases b with
        | finite bv hbv =>
          change roundRNVal M.rn M.rn_mem (av * bv) ≠ .negInf
          unfold roundRNVal
          split_ifs with h1 h2
          · simp
          · simp
          · exfalso
            have h0_eq : av * bv = 0 := le_antisymm (le_of_not_gt h2) (mul_nonneg (ha trivial) (hb trivial))
            rw [h0_eq, Rnd205Main.rn_zero M, abs_zero] at h1
            exact h1 (le_trans (le_of_lt (zpow_pos (by norm_num : (0 : ℝ) < 2) (1023 : ℤ))) Rnd140Main.pow2_1023_le_omegaMax)
        | posInf =>
          simp [ieeeMul]
          split_ifs with h0 h1
          · simp
          · simp
          · exfalso; have := ha trivial; change 0 ≤ av at this; exact h1 (lt_of_le_of_ne this (Ne.symm h0))
        | negInf => exact absurd rfl hnb
        | nan => simp [ieeeMul]
      | posInf =>
        cases b with
        | finite bv hbv =>
          simp [ieeeMul]
          split_ifs with h0 h1
          · simp
          · simp
          · exfalso; have := hb trivial; change 0 ≤ bv at this; exact h1 (lt_of_le_of_ne this (Ne.symm h0))
        | posInf => simp [ieeeMul]
        | negInf => exact absurd rfl hnb
        | nan => simp [ieeeMul]
      | negInf => exact absurd rfl hna
      | nan => simp [ieeeMul]
    have hSF_nn : sumFactor.IsFin → 0 ≤ sumFactor.val := fun _ => by rw [hSF.2]; positivity
    have hSF_ne : sumFactor ≠ .negInf := by intro heq; have := hSF.1; simp [heq, Float64Val.IsFin] at this

    have hp_fin : (M.mul_rn (M.mul_rn (M.mul_rn (w i) (M.add_rn (S0 i) (M.mul_rn (S1 i) cAdd))) sumFactor) sumFactor).IsFin := by
      have h_inner_ne : ∀ (a b : Float64Val), (a.IsFin → 0 ≤ a.val) → (b.IsFin → 0 ≤ b.val) →
          a ≠ .negInf → b ≠ .negInf → M.mul_rn a b ≠ .negInf := hmul_ne_negInf
      have hadd_ne : ∀ (a b : Float64Val), (a.IsFin → 0 ≤ a.val) → (b.IsFin → 0 ≤ b.val) →
          a ≠ .negInf → b ≠ .negInf → M.add_rn a b ≠ .negInf := by
        intro a b ha hb hna hnb
        rw [M.add_rn_eq]
        cases a with
        | finite av hav =>
          cases b with
          | finite bv hbv =>
            change roundRNVal M.rn M.rn_mem (av + bv) ≠ .negInf
            unfold roundRNVal
            split_ifs with h1 h2
            · simp
            · simp
            · exfalso
              have h0_eq : av + bv = 0 := le_antisymm (le_of_not_gt h2) (add_nonneg (ha trivial) (hb trivial))
              rw [h0_eq, Rnd205Main.rn_zero M, abs_zero] at h1
              exact h1 (le_trans (le_of_lt (zpow_pos (by norm_num : (0 : ℝ) < 2) (1023 : ℤ))) Rnd140Main.pow2_1023_le_omegaMax)
          | posInf => simp [ieeeAdd]
          | negInf => exact absurd rfl hnb
          | nan => simp [ieeeAdd]
        | posInf =>
          cases b with
          | finite _ _ => simp [ieeeAdd]
          | posInf => simp [ieeeAdd]
          | negInf => exact absurd rfl hnb
          | nan => simp [ieeeAdd]
        | negInf => exact absurd rfl hna
        | nan => simp [ieeeAdd]
      have hw_ne : w i ≠ .negInf := by
        change exactPow2 (ew i) ≠ .negInf; unfold exactPow2
        split_ifs with h1 h2
        · simp
        · unfold f64; split_ifs <;> simp
        · simp [float64Zero]
      have hw_nn_imp : (w i).IsFin → 0 ≤ (w i).val := fun hfin => by
        have hew_lo : -149 ≤ ew i := Rnd140Main.pow2Exponent_ge (scales i)
        rw [(Rnd140Main.exactPow2_val_of_isFin (by omega : -1074 ≤ ew i) hfin).2]; positivity
      have hiw_nn_imp : ∀ j < n, (iw j).IsFin ∧ 0 ≤ (iw j).val := by
        intro j _
        have hewj : -149 ≤ ew j := Rnd140Main.pow2Exponent_ge (scales j)
        by_cases h1 : -1074 ≤ -ew j
        · exact ⟨(Rnd140Main.exactPow2_isFin_of_bounds h1 (by omega : -ew j ≤ 1023)).1,
                 by rw [(Rnd140Main.exactPow2_isFin_of_bounds h1 (by omega : -ew j ≤ 1023)).2]; positivity⟩
        · exact ⟨by change (exactPow2 (-ew j)).IsFin; unfold exactPow2; rw [if_neg (by omega), if_neg h1]; trivial,
                 by change 0 ≤ (exactPow2 (-ew j)).val; unfold exactPow2; rw [if_neg (by omega), if_neg h1]; simp [float64Zero, Float64Val.val]⟩
      have h_absSums_ne : ∀ (cx' : Bool) (W : Words) (lo' : Option Words),
          M.add_rn float64Zero float64Zero = float64Zero → True := fun _ _ _ _ => trivial
      have hS0_nn_imp : (S0 i).IsFin → 0 ≤ (S0 i).val := by
        intro hfin
        have h111 := rnd_111.2 M false n B.rad none (some iw) zeroVec hn
          (fun wf hwf j hj => by cases hwf; exact hiw_nn_imp j hj)
          (fun j _ => ⟨trivial, by simp [zeroVec, float64Zero, Float64Val.val]⟩)
          i hi hfin
        have h0_val : (zeroVec i).val = 0 := by simp [zeroVec, float64Zero, Float64Val.val]
        have hnn1 : 0 ≤ ∑ j ∈ (Finset.range n).filter (· ≤ i),
            entryWordSum false B.rad none i j * (weightOr1 (some iw) j).val := by
          apply Finset.sum_nonneg; intro j hj
          exact mul_nonneg (by simp only [entryWordSum]; split_ifs <;> positivity)
            (hiw_nn_imp j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)).2
        have hnn2 : 0 ≤ ∑ j ∈ (Finset.range n).filter (i < ·),
            entryWordSum false B.rad none j i * (weightOr1 (some iw) j).val := by
          apply Finset.sum_nonneg; intro j hj
          exact mul_nonneg (by simp only [entryWordSum]; split_ifs <;> positivity)
            (hiw_nn_imp j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)).2
        linarith [h111, h0_val, hnn1, hnn2]
      have hS1_nn_imp : (S1 i).IsFin → 0 ≤ (S1 i).val := by
        intro hfin; simp only [S1] at hfin ⊢; split_ifs with hnA
        · simp [zeroVec, float64Zero, Float64Val.val]
        · have hfS1 : (absSumsSame M cx h0 (some l0) n (some iw) (some 0) zeroVec i).IsFin := by
            simpa [hnA] using hfin
          have h111 := rnd_111.2 M cx n h0 (some l0) (some iw) zeroVec hn
            (fun wf hwf j hj => by cases hwf; exact hiw_nn_imp j hj)
            (fun j _ => ⟨trivial, by simp [zeroVec, float64Zero, Float64Val.val]⟩)
            i hi hfS1
          have h0_val : (zeroVec i).val = 0 := by simp [zeroVec, float64Zero, Float64Val.val]
          have hnn1 : 0 ≤ ∑ j ∈ (Finset.range n).filter (· ≤ i),
              entryWordSum cx h0 (some l0) i j * (weightOr1 (some iw) j).val := by
            apply Finset.sum_nonneg; intro j hj
            exact mul_nonneg (by simp only [entryWordSum]; split_ifs <;> positivity)
              (hiw_nn_imp j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)).2
          have hnn2 : 0 ≤ ∑ j ∈ (Finset.range n).filter (i < ·),
              entryWordSum cx h0 (some l0) j i * (weightOr1 (some iw) j).val := by
            apply Finset.sum_nonneg; intro j hj
            exact mul_nonneg (by simp only [entryWordSum]; split_ifs <;> positivity)
              (hiw_nn_imp j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)).2
          linarith [h111, h0_val, hnn1, hnn2]
      have h_no_neg_abs : ∀ (cx' : Bool) (W : Words) (lo' : Option Words),
          absSumsSame M cx' W lo' n (some iw) (some 0) zeroVec i ≠ .negInf := by
        intro cx' W lo'
        exact (Rnd140Main.absSumsSame_nonNegOrInf M cx' W lo' n (some iw) (some 0) zeroVec i
          (fun f hf j => by
            cases hf
            change exactPow2 (-ew j) ≠ .negInf ∧ ((exactPow2 (-ew j)).IsFin → 0 ≤ (exactPow2 (-ew j)).val)
            unfold exactPow2; split_ifs with h1 h2
            · simp [Float64Val.IsFin]
            · unfold f64; split_ifs <;> simp [Float64Val.IsFin, Float64Val.val]
              positivity
            · simp [float64Zero, Float64Val.IsFin, Float64Val.val])
          (by simp [zeroVec, float64Zero, Float64Val.val])).1
      have hS0_ne : S0 i ≠ .negInf := h_no_neg_abs false B.rad none
      have hS1_ne : S1 i ≠ .negInf := by
        simp only [S1]; split_ifs
        · simp [zeroVec, float64Zero]
        · exact h_no_neg_abs cx h0 (some l0)
      have hcAdd_ne : cAdd ≠ .negInf := by
        apply h_inner_ne
        · intro _; unfold float64Pow2Neg103 Float64Val.val; positivity
        · intro _; unfold f64; split_ifs <;> simp [Float64Val.val]
        · unfold float64Pow2Neg103; simp
        · unfold f64; split_ifs <;> simp
      have ht1_nn_imp : (M.mul_rn (S1 i) cAdd).IsFin → 0 ≤ (M.mul_rn (S1 i) cAdd).val := by
        intro hf; have ha := Rnd140Main.isFin_mul_rn_args hf
        rw [Rnd205Main.mul_rn_val M ha.1 ha.2 hf]
        exact Rnd205Main.rn_nonneg M (mul_nonneg (hS1_nn_imp ha.1) (Rnd140Main.cAdd_nonneg M nAdd ha.2))
      have ht1_ne : M.mul_rn (S1 i) cAdd ≠ .negInf :=
        h_inner_ne (S1 i) cAdd hS1_nn_imp (fun hf => Rnd140Main.cAdd_nonneg M nAdd hf) hS1_ne hcAdd_ne
      have ht_nn_imp : (M.add_rn (S0 i) (M.mul_rn (S1 i) cAdd)).IsFin →
          0 ≤ (M.add_rn (S0 i) (M.mul_rn (S1 i) cAdd)).val := by
        intro hf; have ha := Rnd140Main.isFin_add_rn_args hf
        exact (Rnd140Main.add_rn_lo M ha.1 ha.2 hf (hS0_nn_imp ha.1) (ht1_nn_imp ha.2)).1
      have ht_ne : M.add_rn (S0 i) (M.mul_rn (S1 i) cAdd) ≠ .negInf :=
        hadd_ne (S0 i) (M.mul_rn (S1 i) cAdd) hS0_nn_imp ht1_nn_imp hS0_ne ht1_ne
      have hp1_nn_imp : (M.mul_rn (w i) (M.add_rn (S0 i) (M.mul_rn (S1 i) cAdd))).IsFin →
          0 ≤ (M.mul_rn (w i) (M.add_rn (S0 i) (M.mul_rn (S1 i) cAdd))).val := by
        intro hf; have ha := Rnd140Main.isFin_mul_rn_args hf
        rw [Rnd205Main.mul_rn_val M ha.1 ha.2 hf]
        exact Rnd205Main.rn_nonneg M (mul_nonneg (hw_nn_imp ha.1) (ht_nn_imp ha.2))
      have hp1_ne : M.mul_rn (w i) (M.add_rn (S0 i) (M.mul_rn (S1 i) cAdd)) ≠ .negInf :=
        h_inner_ne _ _ hw_nn_imp ht_nn_imp hw_ne ht_ne
      have hp2_nn_imp : (M.mul_rn (M.mul_rn (w i) (M.add_rn (S0 i) (M.mul_rn (S1 i) cAdd))) sumFactor).IsFin →
          0 ≤ (M.mul_rn (M.mul_rn (w i) (M.add_rn (S0 i) (M.mul_rn (S1 i) cAdd))) sumFactor).val := by
        intro hf; have ha := Rnd140Main.isFin_mul_rn_args hf
        rw [Rnd205Main.mul_rn_val M ha.1 ha.2 hf]
        exact Rnd205Main.rn_nonneg M (mul_nonneg (hp1_nn_imp ha.1) (hSF_nn ha.2))
      have hp2_ne : M.mul_rn (M.mul_rn (w i) (M.add_rn (S0 i) (M.mul_rn (S1 i) cAdd))) sumFactor ≠ .negInf :=
        h_inner_ne _ _ hp1_nn_imp hSF_nn hp1_ne hSF_ne
      have hne_negInf : M.mul_rn (M.mul_rn (M.mul_rn (w i) (M.add_rn (S0 i) (M.mul_rn (S1 i) cAdd))) sumFactor) sumFactor ≠ .negInf :=
        h_inner_ne _ _ hp2_nn_imp hSF_nn hp2_ne hSF_ne
      exact Rnd140Main.isFin_fClampMin_right_of_ne_negInf hf600.1 hne_negInf (hrb_fin i hi)
    have hf1 := Rnd140Main.isFin_mul_rn_args hp_fin
    have hf2 := Rnd140Main.isFin_mul_rn_args hf1.1
    have hf3 := Rnd140Main.isFin_mul_rn_args hf2.1
    have hf4 := Rnd140Main.isFin_add_rn_args hf3.2
    have hew_lo : -149 ≤ ew i := Rnd140Main.pow2Exponent_ge (scales i)
    have hw_spec := Rnd140Main.exactPow2_val_of_isFin (by omega : -1074 ≤ ew i) hf3.1
    have hiw_spec := Rnd140Main.exactPow2_isFin_of_bounds (by omega : -1074 ≤ -ew i) (by omega : -ew i ≤ 1023)
    exact ⟨hf3.1, hiw_spec.1, hw_spec.2, hiw_spec.2, hf4.1,
      (Rnd140Main.isFin_mul_rn_args hf4.2).1, hf4.2, hf3.2, hf2.1, hf1.1, hp_fin⟩

  set G : Matrix (Fin n) (Fin n) ℝ := fun i j =>
    if j.val ≤ i.val then (B.rad i.val j.val 0).val else (B.rad j.val i.val 0).val
  have hG_symm : Gᵀ = G := by
    funext i j
    change (if i.val ≤ j.val then (B.rad j.val i.val 0).val else (B.rad i.val j.val 0).val) =
           (if j.val ≤ i.val then (B.rad i.val j.val 0).val else (B.rad j.val i.val 0).val)
    by_cases h1 : i.val ≤ j.val <;> by_cases h2 : j.val ≤ i.val
    · have hij : i.val = j.val := le_antisymm h1 h2; rw [if_pos h1, if_pos h2, hij]
    · simp [h1, h2]
    · simp [h1, h2]
    · omega
  have hG_nn : ∀ i j : Fin n, 0 ≤ G i j := by
    intro i j; simp only [G]; split_ifs
    · exact (hcont i.val i.isLt j.val j.isLt).2.2.2.2.1
    · exact (hcont j.val j.isLt i.val i.isLt).2.2.2.2.1

  set H : ℕ → ℕ → ℂ := PairMat.herm cx ⟨h0, l0⟩
  have hH_herm : ∀ i j, H j i = starRingEnd ℂ (H i j) := by
    intro i j; simp only [H, PairMat.herm]
    by_cases h1 : i ≤ j
    · by_cases h2 : j ≤ i
      · have hij : i = j := le_antisymm h1 h2
        subst hij
        simp only [le_refl, ↓reduceIte]
        cases cx <;> apply Complex.ext <;> simp [entryValue, PairMat.entry, l0, h0, zeroDiagImag, float64Zero, Float64Val.val]
      · simp [h1, h2]
    · have h2 : j ≤ i := le_of_not_ge h1
      simp [h1, h2]

  have hX_diag : ∀ i < n, (X i i).im = 0 := by
    intro i hi
    have hh := hXherm i hi i hi
    have him : (X i i).im = -(X i i).im := by
      have := congrArg Complex.im hh; simpa using this
    linarith
  have hdiff_le : ∀ i j : Fin n, ‖X i.val j.val - H i.val j.val‖ ≤ G i j := by
    intro i j
    simp only [G, H, PairMat.herm]
    by_cases hij : j.val ≤ i.val
    · rw [if_pos hij, if_pos hij]
      exact Rnd140Main.zeroDiagImag_herm_dist cx B X i.val j.val
        (fun heq => by simpa [heq] using hX_diag i.val i.isLt)
        (hcont i.val i.isLt j.val j.isLt).2.2.2.2.2
    · rw [if_neg hij, if_neg hij]
      have hconj : X i.val j.val - starRingEnd ℂ (entryValue cx (({ hi := h0, lo := l0 } : PairMat).entry j.val i.val)) =
          starRingEnd ℂ (X j.val i.val - entryValue cx (fun c => (h0 j.val i.val c, l0 j.val i.val c))) := by
        change X i.val j.val - starRingEnd ℂ (entryValue cx (fun c => (h0 j.val i.val c, l0 j.val i.val c))) = _
        rw [map_sub, hXherm j.val j.isLt i.val i.isLt]
      rw [hconj, Complex.norm_conj]
      exact Rnd140Main.zeroDiagImag_herm_dist cx B X j.val i.val
        (fun heq => by simpa [heq] using hX_diag j.val j.isLt)
        (hcont j.val j.isLt i.val i.isLt).2.2.2.2.2

  have hS0_lo : ∀ i : Fin n,
      (∑ j : Fin n, G i j / (w j.val).val) ≤ (S0 i.val).val := by
    intro i
    have h111 := rnd_111.2 M false n B.rad none (some iw) zeroVec hn
      (fun wf hwf j hj => by
        cases hwf
        refine ⟨(hcomp_fin j hj).2.1, ?_⟩
        rw [(hcomp_fin j hj).2.2.2.1]; positivity)
      (fun j _ => ⟨trivial, by simp [zeroVec, float64Zero, Float64Val.val]⟩)
      i.val i.isLt (hcomp_fin i.val i.isLt).2.2.2.2.1
    have hsum_eq :
        (∑ j ∈ (Finset.range n).filter (· ≤ i.val),
          entryWordSum false B.rad none i.val j * (weightOr1 (some iw) j).val) +
        (∑ j ∈ (Finset.range n).filter (i.val < ·),
          entryWordSum false B.rad none j i.val * (weightOr1 (some iw) j).val) =
        ∑ j : Fin n, G i j / (w j.val).val := by
      have hterm : ∀ j : Fin n,
          (if j.val ≤ i.val then entryWordSum false B.rad none i.val j.val * (weightOr1 (some iw) j.val).val
           else entryWordSum false B.rad none j.val i.val * (weightOr1 (some iw) j.val).val) =
          G i j / (w j.val).val := by
        intro j
        have hjn : j.val < n := j.isLt
        have hw_inv : (iw j.val).val = ((w j.val).val)⁻¹ := by
          rw [(hcomp_fin j.val hjn).2.2.2.1, (hcomp_fin j.val hjn).2.2.1, zpow_neg]
        simp only [G, entryWordSum, weightOr1, hw_inv, div_eq_mul_inv]
        by_cases hji : j.val ≤ i.val
        · simp [hji, abs_of_nonneg (hcont i.val i.isLt j.val hjn).2.2.2.2.1]
        · simp [hji, abs_of_nonneg (hcont j.val hjn i.val i.isLt).2.2.2.2.1]
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      have hcombine : ∑ x ∈ Finset.range n,
          ((if x ≤ i.val then entryWordSum false B.rad none i.val x * (weightOr1 (some iw) x).val else 0) +
           (if i.val < x then entryWordSum false B.rad none x i.val * (weightOr1 (some iw) x).val else 0)) =
          ∑ x ∈ Finset.range n,
            (if x ≤ i.val then entryWordSum false B.rad none i.val x * (weightOr1 (some iw) x).val
             else entryWordSum false B.rad none x i.val * (weightOr1 (some iw) x).val) := by
        apply Finset.sum_congr rfl; intro x _
        by_cases hx : x ≤ i.val
        · have : ¬ (i.val < x) := by omega
          simp [hx, this]
        · have : i.val < x := by omega
          simp [hx, this]
      rw [hcombine, ← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl; intro j _
      exact hterm j
    have h0_val : (zeroVec i.val).val = 0 := by simp [zeroVec, float64Zero, Float64Val.val]
    linarith [h111, hsum_eq, h0_val]
  have hS0_nn : ∀ i : Fin n, 0 ≤ (S0 i.val).val := fun i =>
    le_trans (Finset.sum_nonneg fun j _ => div_nonneg (hG_nn i j) (by rw [(hcomp_fin j.val j.isLt).2.2.1]; positivity))
      (hS0_lo i)
  have hS1_nn : ∀ i : Fin n, 0 ≤ (S1 i.val).val := by
    intro i; simp only [S1]
    split_ifs with hnA
    · simp [zeroVec, float64Zero, Float64Val.val]
    · have hfS1 : (absSumsSame M cx h0 (some l0) n (some iw) (some 0) zeroVec i.val).IsFin := by
        have := (hcomp_fin i.val i.isLt).2.2.2.2.2.1
        simpa [S1, hnA] using this
      have h111 := rnd_111.2 M cx n h0 (some l0) (some iw) zeroVec hn
        (fun wf hwf j hj => by
          cases hwf; exact ⟨(hcomp_fin j hj).2.1, by rw [(hcomp_fin j hj).2.2.2.1]; positivity⟩)
        (fun j _ => ⟨trivial, by simp [zeroVec, float64Zero, Float64Val.val]⟩)
        i.val i.isLt hfS1
      have hnn1 : 0 ≤ ∑ j ∈ (Finset.range n).filter (· ≤ i.val),
          entryWordSum cx h0 (some l0) i.val j * (weightOr1 (some iw) j).val := by
        apply Finset.sum_nonneg; intro j hj
        have hjn : j < n := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        apply mul_nonneg
        · simp only [entryWordSum]; split_ifs <;> positivity
        · simp only [weightOr1]; rw [(hcomp_fin j hjn).2.2.2.1]; positivity
      have hnn2 : 0 ≤ ∑ j ∈ (Finset.range n).filter (i.val < ·),
          entryWordSum cx h0 (some l0) j i.val * (weightOr1 (some iw) j).val := by
        apply Finset.sum_nonneg; intro j hj
        have hjn : j < n := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        apply mul_nonneg
        · simp only [entryWordSum]; split_ifs <;> positivity
        · simp only [weightOr1]; rw [(hcomp_fin j hjn).2.2.2.1]; positivity
      have h0_val : (zeroVec i.val).val = 0 := by simp [zeroVec, float64Zero, Float64Val.val]
      linarith [h111, hnn1, hnn2, h0_val]

  have hrb_ge : ∀ i : Fin n,
      (w i.val).val * ∑ j : Fin n, (‖X i.val j.val - H i.val j.val‖ + 0) / (w j.val).val ≤
        (rb i.val).val := by
    intro i
    have hc := hcomp_fin i.val i.isLt
    have hw_pos : 0 < (w i.val).val := by rw [hc.2.2.1]; positivity
    have hsum_le : ∑ j : Fin n, (‖X i.val j.val - H i.val j.val‖ + 0) / (w j.val).val ≤
        (S0 i.val).val := by
      have h1 : ∑ j : Fin n, (‖X i.val j.val - H i.val j.val‖ + 0) / (w j.val).val ≤
          ∑ j : Fin n, G i j / (w j.val).val := by
        apply Finset.sum_le_sum; intro j _
        rw [add_zero]
        exact div_le_div_of_nonneg_right (hdiff_le i j) (by rw [(hcomp_fin j.val j.isLt).2.2.1]; positivity)
      exact le_trans h1 (hS0_lo i)
    set t1 := M.mul_rn (S1 i.val) cAdd
    set t := M.add_rn (S0 i.val) t1
    set p1 := M.mul_rn (w i.val) t
    set p2 := M.mul_rn p1 sumFactor
    set p3 := M.mul_rn p2 sumFactor
    have ht1_nn : 0 ≤ t1.val := by
      have hargs := Rnd140Main.isFin_mul_rn_args hc.2.2.2.2.2.2.1
      rw [Rnd205Main.mul_rn_val M hargs.1 hargs.2 hc.2.2.2.2.2.2.1]
      exact Rnd205Main.rn_nonneg M (mul_nonneg (hS1_nn i) (Rnd140Main.cAdd_nonneg M nAdd hargs.2))
    have ht_lo := Rnd140Main.add_rn_lo M hc.2.2.2.2.1 hc.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.1
      (hS0_nn i) ht1_nn
    have hrb_lo_600 : (2 : ℝ) ^ (-600 : ℤ) ≤ (rb i.val).val := by
      have := Rnd140Main.fClampMin_val_ge_left hf600.1 hc.2.2.2.2.2.2.2.2.2.2
      rwa [hf600.2] at this
    have hrb_lo_p3 : p3.val ≤ (rb i.val).val :=
      Rnd140Main.fClampMin_val_ge_right hf600.1 hc.2.2.2.2.2.2.2.2.2.2
    suffices hgoal : (w i.val).val * (S0 i.val).val ≤ (rb i.val).val by
      exact le_trans (mul_le_mul_of_nonneg_left hsum_le (le_of_lt hw_pos)) hgoal
    by_cases hsmall : (w i.val).val * (S0 i.val).val ≤ (2 : ℝ) ^ (-600 : ℤ)
    · exact le_trans hsmall hrb_lo_600
    · push Not at hsmall
      have hwt_ge : (2 : ℝ) ^ (-1022 : ℤ) ≤ (w i.val).val * t.val := by
        have h1u : 0 ≤ 1 - u := by unfold u; norm_num
        have h1 : (1 - u) * ((w i.val).val * (S0 i.val).val) ≤ (w i.val).val * t.val := by
          have hst : (1 - u) * (S0 i.val).val ≤ t.val := by nlinarith [ht_lo.2, ht1_nn, h1u]
          have hmul := mul_le_mul_of_nonneg_left hst (le_of_lt hw_pos)
          linarith [hmul]
        have h2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ (1 - u) * (2 : ℝ) ^ (-600 : ℤ) :=
          Rnd140Main.pow2_1022_le_half_600
        have h3 : (1 - u) * (2 : ℝ) ^ (-600 : ℤ) ≤ (1 - u) * ((w i.val).val * (S0 i.val).val) :=
          mul_le_mul_of_nonneg_left (le_of_lt hsmall) h1u
        exact le_trans h2 (le_trans h3 h1)
      have hp1_lo : (1 - u) * ((w i.val).val * t.val) ≤ p1.val :=
        Rnd140Main.mul_rn_lo_ge M hc.1 hc.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.1
          (le_of_lt hw_pos) ht_lo.1 hwt_ge
      have hp1_ge : (2 : ℝ) ^ (-1022 : ℤ) ≤ p1.val * sumFactor.val := by
        rw [hSF.2]
        have h1 : (1 - u) * (2 : ℝ) ^ (-1022 : ℤ) ≤ p1.val :=
          le_trans (mul_le_mul_of_nonneg_left hwt_ge (by unfold u; norm_num)) hp1_lo
        have h2 : (1 : ℝ) ≤ (1 - u) * (1 + (2 : ℝ) ^ (-30 : ℤ)) := Rnd140Main.one_le_one_sub_u_mul_SF
        have hpk : 0 ≤ (2 : ℝ) ^ (-1022 : ℤ) := le_of_lt (zpow_pos (by norm_num : (0 : ℝ) < 2) _)
        calc (2 : ℝ) ^ (-1022 : ℤ) = 1 * (2 : ℝ) ^ (-1022 : ℤ) := (one_mul _).symm
          _ ≤ (1 - u) * (1 + (2 : ℝ) ^ (-30 : ℤ)) * (2 : ℝ) ^ (-1022 : ℤ) := mul_le_mul_of_nonneg_right h2 hpk
          _ = (1 - u) * (2 : ℝ) ^ (-1022 : ℤ) * (1 + (2 : ℝ) ^ (-30 : ℤ)) := by ring
          _ ≤ p1.val * (1 + (2 : ℝ) ^ (-30 : ℤ)) := mul_le_mul_of_nonneg_right h1 (by positivity)
      have hp1_nn : 0 ≤ p1.val := le_trans (mul_nonneg (by unfold u; norm_num) (mul_nonneg (le_of_lt hw_pos) ht_lo.1)) hp1_lo
      have hSF_nn : 0 ≤ sumFactor.val := by rw [hSF.2]; positivity
      have hp2_lo : (1 - u) * (p1.val * sumFactor.val) ≤ p2.val :=
        Rnd140Main.mul_rn_lo_ge M hc.2.2.2.2.2.2.2.2.1 hSF.1 hc.2.2.2.2.2.2.2.2.2.1 hp1_nn hSF_nn hp1_ge
      have hp2_nn : 0 ≤ p2.val := le_trans (mul_nonneg (by unfold u; norm_num) (mul_nonneg hp1_nn hSF_nn)) hp2_lo
      have hp2_ge : (2 : ℝ) ^ (-1022 : ℤ) ≤ p2.val * sumFactor.val := by
        rw [hSF.2] at hp2_lo ⊢
        have h1 : (1 - u) * (2 : ℝ) ^ (-1022 : ℤ) ≤ p2.val :=
          le_trans (mul_le_mul_of_nonneg_left (by rwa [hSF.2] at hp1_ge) (by unfold u; norm_num)) hp2_lo
        have h2 : (1 : ℝ) ≤ (1 - u) * (1 + (2 : ℝ) ^ (-30 : ℤ)) := Rnd140Main.one_le_one_sub_u_mul_SF
        have hpk : 0 ≤ (2 : ℝ) ^ (-1022 : ℤ) := le_of_lt (zpow_pos (by norm_num : (0 : ℝ) < 2) _)
        calc (2 : ℝ) ^ (-1022 : ℤ) = 1 * (2 : ℝ) ^ (-1022 : ℤ) := (one_mul _).symm
          _ ≤ (1 - u) * (1 + (2 : ℝ) ^ (-30 : ℤ)) * (2 : ℝ) ^ (-1022 : ℤ) := mul_le_mul_of_nonneg_right h2 hpk
          _ = (1 - u) * (2 : ℝ) ^ (-1022 : ℤ) * (1 + (2 : ℝ) ^ (-30 : ℤ)) := by ring
          _ ≤ p2.val * (1 + (2 : ℝ) ^ (-30 : ℤ)) := mul_le_mul_of_nonneg_right h1 (by positivity)
      have hp3_lo : (1 - u) * (p2.val * sumFactor.val) ≤ p3.val :=
        Rnd140Main.mul_rn_lo_ge M hc.2.2.2.2.2.2.2.2.2.1 hSF.1 hc.2.2.2.2.2.2.2.2.2.2 hp2_nn hSF_nn hp2_ge
      have hcoeff : (1 : ℝ) ≤ (1 - u) ^ 4 * (1 + (2 : ℝ) ^ (-30 : ℤ)) ^ 2 := Rnd140Main.one_le_pow4_SF2
      have h1mu_nn : 0 ≤ 1 - u := by unfold u; norm_num
      have hSF1_pos : 0 < 1 + (2 : ℝ) ^ (-30 : ℤ) := by positivity
      have hchain : (1 - u) ^ 4 * (1 + (2 : ℝ) ^ (-30 : ℤ)) ^ 2 * ((w i.val).val * (S0 i.val).val) ≤ p3.val := by
        rw [hSF.2] at hp2_lo hp3_lo
        have hs0_t : (1 - u) * (S0 i.val).val ≤ t.val := by
          have : (S0 i.val).val ≤ (S0 i.val).val + t1.val := le_add_of_nonneg_right ht1_nn
          exact le_trans (mul_le_mul_of_nonneg_left this h1mu_nn) ht_lo.2
        have h_p1 : (1 - u) ^ 2 * ((w i.val).val * (S0 i.val).val) ≤ p1.val := by
          have := mul_le_mul_of_nonneg_left hs0_t (le_of_lt hw_pos)
          have hmul := mul_le_mul_of_nonneg_left this h1mu_nn
          linarith [hmul, hp1_lo]
        have h_p2 : (1 - u) ^ 3 * (1 + (2 : ℝ) ^ (-30 : ℤ)) * ((w i.val).val * (S0 i.val).val) ≤ p2.val := by
          have hmul := mul_le_mul_of_nonneg_right h_p1 (le_of_lt hSF1_pos)
          have hmul2 := mul_le_mul_of_nonneg_left hmul h1mu_nn
          linarith [hmul2, hp2_lo]
        have hmul := mul_le_mul_of_nonneg_right h_p2 (le_of_lt hSF1_pos)
        have hmul2 := mul_le_mul_of_nonneg_left hmul h1mu_nn
        linarith [hmul2, hp3_lo]
      have h1 : (w i.val).val * (S0 i.val).val ≤
          (1 - u) ^ 4 * (1 + (2 : ℝ) ^ (-30 : ℤ)) ^ 2 * ((w i.val).val * (S0 i.val).val) := by
        have := mul_le_mul_of_nonneg_right hcoeff (mul_nonneg (le_of_lt hw_pos) (hS0_nn i))
        rwa [one_mul] at this
      exact le_trans (le_trans h1 hchain) hrb_lo_p3

  set E : Matrix (Fin n) (Fin n) ℂ := fun i j => X i.val j.val - H i.val j.val
  have hE_herm : E.IsHermitian := by
    funext i j
    change starRingEnd ℂ (X j.val i.val - H j.val i.val) = X i.val j.val - H i.val j.val
    rw [map_sub, hXherm i.val i.isLt j.val j.isLt, hH_herm i.val j.val]
    simp
  have hcnt := cnt_01_nb (Fin n) E (0 : Matrix (Fin n) (Fin n) ℝ)
    (fun i => (w i.val).val) (fun i => (rb i.val).val)
    ⟨hE_herm, by ext i j; simp, fun _ _ => le_refl 0⟩
    (fun i => by rw [(hcomp_fin i.val i.isLt).2.2.1]; positivity)
    hrb_ge
    (fun i => x i.val)
  have hquad_eq : NSOrbit.quadFormNB E (fun i => x i.val) =
      formVal n X x - formVal n H x := by
    simp only [NSOrbit.quadFormNB, dotProduct, Matrix.mulVec, formVal, E,
      Pi.star_apply, RCLike.star_def, Finset.mul_sum, mul_assoc,
      sub_eq_add_neg, mul_add, add_mul, Finset.sum_add_distrib,
      mul_neg, neg_mul, Finset.sum_neg_distrib, Complex.add_re, Complex.neg_re]
    have hX : (∑ i : Fin n, ∑ j : Fin n, (starRingEnd ℂ) (x i.val) * (X i.val j.val * x j.val)) =
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (starRingEnd ℂ) (x i) * X i j * x j := by
      rw [Fin.sum_univ_eq_sum_range (f := fun i => ∑ j : Fin n, (starRingEnd ℂ) (x i) * (X i j.val * x j.val))]
      apply Finset.sum_congr rfl; intro i _
      rw [Fin.sum_univ_eq_sum_range (f := fun j => (starRingEnd ℂ) (x i) * (X i j * x j))]
      apply Finset.sum_congr rfl; intro j _; ring
    have hH : (∑ i : Fin n, ∑ j : Fin n, (starRingEnd ℂ) (x i.val) * (H i.val j.val * x j.val)) =
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (starRingEnd ℂ) (x i) * H i j * x j := by
      rw [Fin.sum_univ_eq_sum_range (f := fun i => ∑ j : Fin n, (starRingEnd ℂ) (x i) * (H i j.val * x j.val))]
      apply Finset.sum_congr rfl; intro i _
      rw [Fin.sum_univ_eq_sum_range (f := fun j => (starRingEnd ℂ) (x i) * (H i j * x j))]
      apply Finset.sum_congr rfl; intro j _; ring
    simp only [mul_assoc] at hX hH ⊢
    rw [hX, hH]
  have hcnt_bd : formVal n H x - ∑ i ∈ Finset.range n, (rb i).val * ‖x i‖ ^ 2 ≤ formVal n X x := by
    simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero] at hcnt
    rw [hquad_eq, Fin.sum_univ_eq_sum_range (f := fun i => (rb i).val * ‖x i‖ ^ 2)] at hcnt
    linarith

  have hdiag_le : ∀ i ∈ Finset.range n,
      (res.1.hi i i 0).val + (res.1.lo i i 0).val ≤ (h0 i i 0).val + (l0 i i 0).val - (rb i).val := by
    intro i hi
    have hin : i < n := Finset.mem_range.mp hi
    have hp_fin : (h0 i i 0).IsFin ∧ (l0 i i 0).IsFin := by
      simpa [h0, l0, zeroDiagImag] using And.intro (hcont i hin i hin).1 (hcont i hin i hin).2.1
    have hv_nn : 0 ≤ (rb i).val := by
      have hf600_val : (f64 ((2 : ℝ) ^ (-600 : ℤ))).val = (2 : ℝ) ^ (-600 : ℤ) := hf600.2
      have hp_fin := (hcomp_fin i hin).2.2.2.2.2.2.2.2.2.2
      have hge := Rnd140Main.fClampMin_val_ge_left hf600.1 hp_fin
      rw [hf600_val] at hge
      exact le_trans (le_of_lt (zpow_pos (by norm_num : (0 : ℝ) < 2) (-600 : ℤ))) hge
    have h112 := rnd_112 M Lb (h0 i i 0, l0 i i 0) (rb i) hO hp_fin.1 hp_fin.2 (hrb_fin i hin) hv_nn
    have hres_hi : res.1.hi i i 0 = (diagAdd M Lb (h0 i i 0, l0 i i 0) (rb i) minusOne).1 := by
      cases weights <;> simp [res, formBelowBall, diagAddMat, hin, rb, w, iw, ew, scales, S0, S1, cAdd, h0, l0]
    have hres_lo : res.1.lo i i 0 = (diagAdd M Lb (h0 i i 0, l0 i i 0) (rb i) minusOne).2 := by
      cases weights <;> simp [res, formBelowBall, diagAddMat, hin, rb, w, iw, ew, scales, S0, S1, cAdd, h0, l0]
    rw [hres_hi, hres_lo]
    exact h112 (hres_hi ▸ (hdiag i hin).1) (hres_lo ▸ (hdiag i hin).2)
  have hform_diff : formVal n (res.1.herm cx) x - formVal n H x =
      ∑ i ∈ Finset.range n,
        ((res.1.hi i i 0).val + (res.1.lo i i 0).val - ((h0 i i 0).val + (l0 i i 0).val)) * ‖x i‖ ^ 2 := by
    simp only [formVal]
    rw [← Complex.sub_re, ← Finset.sum_sub_distrib]
    have hre_sum : (∑ i ∈ Finset.range n,
        ((∑ j ∈ Finset.range n, starRingEnd ℂ (x i) * res.1.herm cx i j * x j) -
         (∑ j ∈ Finset.range n, starRingEnd ℂ (x i) * H i j * x j))).re =
        ∑ i ∈ Finset.range n,
          ((res.1.hi i i 0).val + (res.1.lo i i 0).val - ((h0 i i 0).val + (l0 i i 0).val)) * ‖x i‖ ^ 2 := by
      rw [Complex.re_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hin : i < n := Finset.mem_range.mp hi
      rw [← Finset.sum_sub_distrib, Complex.re_sum]
      have hsingle : ∀ j ∈ Finset.range n, j ≠ i →
          (starRingEnd ℂ (x i) * res.1.herm cx i j * x j - starRingEnd ℂ (x i) * H i j * x j).re = 0 := by
        intro j _ hji
        have heq : res.1.herm cx i j = H i j := by
          simp only [H, PairMat.herm, res, formBelowBall, diagAddMat]
          by_cases hle : j ≤ i
          · simp only [hle, ↓reduceIte, entryValue, PairMat.entry]
            have hne : i ≠ j := Ne.symm hji
            simp [hne, h0, l0]
          · simp only [hle, ↓reduceIte, entryValue, PairMat.entry]
            simp [hji, h0, l0]
        simp [heq]
      rw [Finset.sum_eq_single i hsingle (fun h => absurd hi h)]
      have hdiag_eq : res.1.herm cx i i - H i i =
          (((res.1.hi i i 0).val + (res.1.lo i i 0).val - ((h0 i i 0).val + (l0 i i 0).val) : ℝ) : ℂ) := by
        simp only [H, PairMat.herm, le_refl, ↓reduceIte, entryValue, PairMat.entry, res, formBelowBall, diagAddMat]
        cases cx <;> apply Complex.ext <;> simp [h0, l0, zeroDiagImag, float64Zero, Float64Val.val]
      have hmul : starRingEnd ℂ (x i) * res.1.herm cx i i * x i - starRingEnd ℂ (x i) * H i i * x i =
          (res.1.herm cx i i - H i i) * (starRingEnd ℂ (x i) * x i) := by ring
      rw [hmul, hdiag_eq, Complex.conj_mul']
      simp [Complex.mul_re, ← Complex.ofReal_pow]
    exact hre_sum
  have hstep5 : formVal n (res.1.herm cx) x ≤ formVal n H x - ∑ i ∈ Finset.range n, (rb i).val * ‖x i‖ ^ 2 := by
    have hsum_le : ∑ i ∈ Finset.range n,
        ((res.1.hi i i 0).val + (res.1.lo i i 0).val - ((h0 i i 0).val + (l0 i i 0).val)) * ‖x i‖ ^ 2 ≤
        -(∑ i ∈ Finset.range n, (rb i).val * ‖x i‖ ^ 2) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_le_sum; intro i hi
      have h1 : (res.1.hi i i 0).val + (res.1.lo i i 0).val - ((h0 i i 0).val + (l0 i i 0).val) ≤ -(rb i).val := by
        linarith only [hdiag_le i hi]
      have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖x i‖)
      linarith only [h2]
    linarith [hform_diff, hsum_le]
  exact le_trans hstep5 hcnt_bd

end NSOrbit
