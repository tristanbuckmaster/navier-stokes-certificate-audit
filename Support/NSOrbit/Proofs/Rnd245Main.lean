import NSOrbit.Statements.Rnd3aC
import NSOrbit.Proofs.Rnd01Main
import NSOrbit.Proofs.Rnd200Main

open scoped BigOperators Classical

namespace NSOrbit

open NSOrbit.Rnd3a

namespace Rnd245Main

private lemma u_pos : (0 : ℝ) < u := by unfold u; positivity

private lemma etaMin_pos : (0 : ℝ) < etaMin := by unfold etaMin; positivity

private lemma omegaMax_pos : (0 : ℝ) < omegaMax := by
  unfold omegaMax
  have h1 : (2 : ℝ) ^ (971 : ℤ) < (2 : ℝ) ^ (1024 : ℤ) :=
    zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by norm_num : (971 : ℤ) < 1024)
  exact sub_pos.mpr h1

private lemma one_sub_u_pos : (0 : ℝ) < 1 - u := by unfold u; norm_num

private lemma one_sub_u_le_one : (1 - u : ℝ) ≤ 1 := by linarith [u_pos]

private lemma isFloat64_pow2_mul (m : ℤ) (e : ℤ) (hm : |m| ≤ (2 : ℤ) ^ 53 - 1)
    (helo : (-1074 : ℤ) ≤ e) (hehi : e ≤ 970) :
    IsFloat64 ((m : ℝ) * (2 : ℝ) ^ e) := by
  refine ⟨⟨m, e, hm, helo, rfl⟩, ?_⟩
  rw [abs_mul, abs_of_nonneg (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) e)]
  have hm' : |(m : ℝ)| ≤ (2 : ℝ) ^ (53 : ℤ) - 1 := by
    have : (|m| : ℝ) ≤ ((2 : ℤ) ^ 53 - 1 : ℝ) := by exact_mod_cast hm
    simpa [Int.cast_abs] using this
  have h1 : |(m : ℝ)| * (2 : ℝ) ^ e ≤ ((2 : ℝ) ^ (53 : ℤ) - 1) * (2 : ℝ) ^ (970 : ℤ) :=
    mul_le_mul hm' (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hehi)
      (by positivity) (by norm_num)
  have h2 : ((2 : ℝ) ^ (53 : ℤ) - 1) * (2 : ℝ) ^ (970 : ℤ) ≤ omegaMax := by
    unfold omegaMax
    have hpow : (2 : ℝ) ^ (1023 : ℤ) + (2 : ℝ) ^ (1023 : ℤ) = (2 : ℝ) ^ (1024 : ℤ) := by
      calc (2 : ℝ) ^ (1023 : ℤ) + (2 : ℝ) ^ (1023 : ℤ)
          = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (1023 : ℤ) := by rw [zpow_one]; ring
        _ = (2 : ℝ) ^ (1024 : ℤ) := by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    have hle1 : (2 : ℝ) ^ (971 : ℤ) ≤ (2 : ℝ) ^ (1023 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)
    have ha : (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ (970 : ℤ) = (2 : ℝ) ^ (1023 : ℤ) := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (970 : ℤ) := zpow_nonneg (by norm_num) _
    rw [sub_mul, one_mul, ha]
    have hgoal1 : (2 : ℝ) ^ (1023 : ℤ) - (2 : ℝ) ^ (970 : ℤ) ≤ (2 : ℝ) ^ (1023 : ℤ) :=
      sub_le_self _ hpos
    have hgoal2 : (2 : ℝ) ^ (1023 : ℤ) ≤ (2 : ℝ) ^ (1024 : ℤ) - (2 : ℝ) ^ (971 : ℤ) :=
      le_sub_iff_add_le.mpr (le_trans (add_le_add le_rfl hle1) hpow.le)
    exact le_trans hgoal1 hgoal2
  linarith

private lemma isFloat64_five_u : IsFloat64 (5 * u) := by
  have := isFloat64_pow2_mul 5 (-53) (by norm_num) (by norm_num) (by norm_num)
  simpa [u] using this

private lemma isFloat64_sixteen_u : IsFloat64 (16 * u) := by
  have := isFloat64_pow2_mul 16 (-53) (by norm_num) (by norm_num) (by norm_num)
  simpa [u] using this

private lemma roundRNVal_eq_self (M : ArithModel) {x : ℝ} (hx : IsFloat64 x) :
    roundRNVal M.rn M.rn_mem x = .finite x hx := by
  unfold roundRNVal
  have hr : M.rn x = x := (rnd_01 M).1.2.2.1 x hx.1
  simp only [hr, hx.2, ↓reduceDIte]

private lemma toFloat_five_u (M : ArithModel) :
    toFloat M (5 * u) = .finite (5 * u) isFloat64_five_u :=
  roundRNVal_eq_self M isFloat64_five_u

private lemma toFloat_sixteen_u (M : ArithModel) :
    toFloat M (16 * u) = .finite (16 * u) isFloat64_sixteen_u :=
  roundRNVal_eq_self M isFloat64_sixteen_u

private lemma inv_pow10_290_le_half : (1 : ℝ) / 10 ^ 290 ≤ 1 / 2 := by
  have : (2 : ℝ) ≤ (10 : ℝ) ^ 290 := by
    calc (2 : ℝ) ≤ (10 : ℝ) ^ 1 := by norm_num
      _ ≤ (10 : ℝ) ^ 290 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  exact one_div_le_one_div_of_le (by norm_num) this

private lemma pow2_neg1022_le_inv_pow10_290 : (2 : ℝ) ^ (-1022 : ℤ) ≤ (1 : ℝ) / 10 ^ 290 := by
  rw [zpow_neg, one_div]
  refine inv_anti₀ (by positivity) ?_
  have h10 : (10 : ℝ) ^ 3 ≤ (2 : ℝ) ^ 10 := by norm_num
  have h1 : (10 : ℝ) ^ 290 ≤ (2 : ℝ) ^ 1022 := by
    calc (10 : ℝ) ^ 290 ≤ (10 : ℝ) ^ 291 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ = ((10 : ℝ) ^ 3) ^ 97 := by rw [← pow_mul]
      _ ≤ ((2 : ℝ) ^ 10) ^ 97 := pow_le_pow_left₀ (by positivity) h10 97
      _ = (2 : ℝ) ^ 970 := by rw [← pow_mul]
      _ ≤ (2 : ℝ) ^ 1022 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  exact_mod_cast h1

private lemma etaMin_le_frac_e290 : etaMin ≤ (1 / 1000 : ℝ) / 10 ^ 290 := by
  unfold etaMin
  have h1 : (2 : ℝ) ^ (-1074 : ℤ) = (2 : ℝ) ^ (-52 : ℤ) * (2 : ℝ) ^ (-1022 : ℤ) := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  have h2 : (2 : ℝ) ^ (-52 : ℤ) ≤ (1 / 1000 : ℝ) := by norm_num
  rw [h1]
  have h3 := mul_le_mul h2 pow2_neg1022_le_inv_pow10_290 (by positivity) (by norm_num)
  calc (2 : ℝ) ^ (-52 : ℤ) * (2 : ℝ) ^ (-1022 : ℤ)
      ≤ (1 / 1000 : ℝ) * ((1 : ℝ) / 10 ^ 290) := h3
    _ = (1 / 1000 : ℝ) / 10 ^ 290 := by ring

private lemma one_le_omegaMax : (1 : ℝ) ≤ omegaMax := by
  unfold omegaMax
  have hlt : (1 : ℝ) ≤ (2 : ℝ) ^ (971 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  have hpow : (2 : ℝ) ^ (971 : ℤ) + (2 : ℝ) ^ (971 : ℤ) = (2 : ℝ) ^ (972 : ℤ) := by
    calc (2 : ℝ) ^ (971 : ℤ) + (2 : ℝ) ^ (971 : ℤ)
        = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (971 : ℤ) := by rw [zpow_one]; ring
      _ = (2 : ℝ) ^ (972 : ℤ) := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  have hle2 : (2 : ℝ) ^ (972 : ℤ) ≤ (2 : ℝ) ^ (1024 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  exact le_sub_iff_add_le.mpr (le_trans (add_le_add_left hlt _) (by rw [hpow]; exact hle2))

private lemma e290_bounds (M : ArithModel) :
    ∃ (e : ℝ) (he : IsFloat64 e),
      toFloat M (1 / 10 ^ 290) = .finite e he ∧
      (1 - u) * (1 / 10 ^ 290) ≤ e ∧
      e ≤ (1 + u) * (1 / 10 ^ 290) ∧
      0 < e ∧ e ≤ 1 := by
  have hge := pow2_neg1022_le_inv_pow10_290
  have hhalf := inv_pow10_290_le_half
  have hpos : (0 : ℝ) < (1 : ℝ) / 10 ^ 290 := one_div_pos.mpr (pow_pos (by norm_num) 290)
  have herr : |M.rn (1 / 10 ^ 290) - 1 / 10 ^ 290| ≤ u * (1 / 10 ^ 290) := by
    have h := ((rnd_01 M).2.2.2.1 (1 / 10 ^ 290)).1
      (Or.inl (by rwa [abs_of_pos hpos]))
    rwa [abs_of_pos hpos] at h
  have h2 := abs_le.mp herr
  have hlo : (1 - u) * (1 / 10 ^ 290) ≤ M.rn (1 / 10 ^ 290) := by linarith
  have hhi : M.rn (1 / 10 ^ 290) ≤ (1 + u) * (1 / 10 ^ 290) := by linarith
  have hpos_r : 0 < M.rn (1 / 10 ^ 290) :=
    lt_of_lt_of_le (mul_pos one_sub_u_pos hpos) hlo
  have he_le1 : M.rn (1 / 10 ^ 290) ≤ 1 := by
    have hu1 : u ≤ 1 := by unfold u; norm_num
    nlinarith
  have hle_om : |M.rn (1 / 10 ^ 290)| ≤ omegaMax := by
    rw [abs_of_pos hpos_r]
    exact le_trans he_le1 one_le_omegaMax
  refine ⟨M.rn (1 / 10 ^ 290), ⟨M.rn_mem _, hle_om⟩, ?_, hlo, hhi, hpos_r, he_le1⟩
  unfold toFloat roundRNVal
  simp only [hle_om, ↓reduceDIte]

private lemma roundRNVal_isFin_val (M : ArithModel) {x v : ℝ} {hv : IsFloat64 v}
    (h : roundRNVal M.rn M.rn_mem x = .finite v hv) : v = M.rn x := by
  unfold roundRNVal at h
  split_ifs at h
  cases h; rfl

private lemma rn_abs_err_le (M : ArithModel) (x : ℝ) :
    |M.rn x - x| ≤ u * |x| + etaMin / 2 := by
  have h := ((rnd_01 M).2.2.2.1 x).2
  have h1 : max (u * |x|) (etaMin / 2) ≤ u * |x| + etaMin / 2 :=
    max_le (by linarith [etaMin_pos]) (by linarith [mul_nonneg u_pos.le (abs_nonneg x)])
  exact le_trans h h1

private lemma rn_lower_nonneg (M : ArithModel) {x : ℝ} (hx : 0 ≤ x) :
    (1 - u) * x - etaMin / 2 ≤ M.rn x := by
  have h := abs_le.mp (rn_abs_err_le M x)
  rw [abs_of_nonneg hx] at h
  linarith

private lemma rn_upper_nonneg (M : ArithModel) {x : ℝ} (hx : 0 ≤ x) :
    M.rn x ≤ (1 + u) * x + etaMin / 2 := by
  have h := abs_le.mp (rn_abs_err_le M x)
  rw [abs_of_nonneg hx] at h
  linarith

private lemma add_rn_rel_bounds (M : ArithModel) {a b : Float64Val}
    (ha : a.IsFin) (hb : b.IsFin) (hres : (M.add_rn a b).IsFin) :
    |a.val + b.val - (M.add_rn a b).val| ≤ u * |(M.add_rn a b).val| ∧
    |a.val + b.val - (M.add_rn a b).val| ≤ u * |a.val + b.val| := by
  cases a with
  | posInf => exact absurd ha (by simp [Float64Val.IsFin])
  | negInf => exact absurd ha (by simp [Float64Val.IsFin])
  | nan => exact absurd ha (by simp [Float64Val.IsFin])
  | finite av hav =>
  cases b with
  | posInf => exact absurd hb (by simp [Float64Val.IsFin])
  | negInf => exact absurd hb (by simp [Float64Val.IsFin])
  | nan => exact absurd hb (by simp [Float64Val.IsFin])
  | finite bv hbv =>
  rw [M.add_rn_eq] at hres ⊢
  simp only [ieeeAdd] at hres ⊢
  cases hr : roundRNVal M.rn M.rn_mem (av + bv) with
  | posInf => exact absurd (hr ▸ hres) (by simp [Float64Val.IsFin])
  | negInf => exact absurd (hr ▸ hres) (by simp [Float64Val.IsFin])
  | nan => exact absurd (hr ▸ hres) (by simp [Float64Val.IsFin])
  | finite rv hrv =>
    have hrv_eq : rv = M.rn (av + bv) := roundRNVal_isFin_val M hr
    simp only [Float64Val.val]
    rw [hrv_eq]
    have h := (rnd_01 M).2.2.2.2 av bv hav.1 hbv.1
    exact ⟨h.2.2.2.1, h.2.2.1⟩

private lemma add_rn_nonneg_bounds (M : ArithModel) {a b : Float64Val}
    (ha : a.IsFin) (hb : b.IsFin) (han : 0 ≤ a.val) (hbn : 0 ≤ b.val)
    (hres : (M.add_rn a b).IsFin) :
    0 ≤ (M.add_rn a b).val ∧
    (1 - u) * (a.val + b.val) ≤ (M.add_rn a b).val ∧
    (M.add_rn a b).val ≤ (1 + u) * (a.val + b.val) := by
  have h := abs_le.mp (add_rn_rel_bounds M ha hb hres).2
  have hsn : 0 ≤ a.val + b.val := add_nonneg han hbn
  rw [abs_of_nonneg hsn] at h
  have hlo : (1 - u) * (a.val + b.val) ≤ (M.add_rn a b).val := by linarith
  have hhi : (M.add_rn a b).val ≤ (1 + u) * (a.val + b.val) := by linarith
  exact ⟨le_trans (mul_nonneg one_sub_u_pos.le hsn) hlo, hlo, hhi⟩

private lemma mul_rn_abs_err (M : ArithModel) {a b : Float64Val}
    (ha : a.IsFin) (hb : b.IsFin) (hres : (M.mul_rn a b).IsFin) :
    |(M.mul_rn a b).val - a.val * b.val| ≤ u * |a.val * b.val| + etaMin / 2 := by
  cases a with
  | posInf => exact absurd ha (by simp [Float64Val.IsFin])
  | negInf => exact absurd ha (by simp [Float64Val.IsFin])
  | nan => exact absurd ha (by simp [Float64Val.IsFin])
  | finite av hav =>
  cases b with
  | posInf => exact absurd hb (by simp [Float64Val.IsFin])
  | negInf => exact absurd hb (by simp [Float64Val.IsFin])
  | nan => exact absurd hb (by simp [Float64Val.IsFin])
  | finite bv hbv =>
  rw [M.mul_rn_eq] at hres ⊢
  simp only [ieeeMul] at hres ⊢
  cases hr : roundRNVal M.rn M.rn_mem (av * bv) with
  | posInf => exact absurd (hr ▸ hres) (by simp [Float64Val.IsFin])
  | negInf => exact absurd (hr ▸ hres) (by simp [Float64Val.IsFin])
  | nan => exact absurd (hr ▸ hres) (by simp [Float64Val.IsFin])
  | finite rv hrv =>
    have hrv_eq : rv = M.rn (av * bv) := roundRNVal_isFin_val M hr
    simp only [Float64Val.val]
    rw [hrv_eq]
    exact rn_abs_err_le M (av * bv)

private lemma mul_rn_nonneg_of_nonneg (M : ArithModel) {a b : Float64Val}
    (ha : a.IsFin) (hb : b.IsFin) (han : 0 ≤ a.val) (hbn : 0 ≤ b.val)
    (hres : (M.mul_rn a b).IsFin) : 0 ≤ (M.mul_rn a b).val := by
  cases a with
  | posInf => exact absurd ha (by simp [Float64Val.IsFin])
  | negInf => exact absurd ha (by simp [Float64Val.IsFin])
  | nan => exact absurd ha (by simp [Float64Val.IsFin])
  | finite av hav =>
  cases b with
  | posInf => exact absurd hb (by simp [Float64Val.IsFin])
  | negInf => exact absurd hb (by simp [Float64Val.IsFin])
  | nan => exact absurd hb (by simp [Float64Val.IsFin])
  | finite bv hbv =>
  rw [M.mul_rn_eq] at hres ⊢
  simp only [ieeeMul] at hres ⊢
  cases hr : roundRNVal M.rn M.rn_mem (av * bv) with
  | posInf => exact absurd (hr ▸ hres) (by simp [Float64Val.IsFin])
  | negInf => exact absurd (hr ▸ hres) (by simp [Float64Val.IsFin])
  | nan => exact absurd (hr ▸ hres) (by simp [Float64Val.IsFin])
  | finite rv hrv =>
    have hrv_eq : rv = M.rn (av * bv) := roundRNVal_isFin_val M hr
    simp only [Float64Val.val] at han hbn ⊢
    rw [hrv_eq]
    have h0 : M.rn 0 = 0 := (rnd_01 M).1.2.2.1 0 ⟨0, -1074, by norm_num, le_rfl, by norm_num⟩
    have hmono := (rnd_01 M).1.1 (mul_nonneg han hbn)
    linarith

private lemma sq_sum_bounds (M : ArithModel) (z : CF)
    (hz : z.IsFin)
    (hm : (M.add_rn (M.mul_rn z.1 z.1) (M.mul_rn z.2 z.2)).IsFin) :
    let m' := M.add_rn (M.mul_rn z.1 z.1) (M.mul_rn z.2 z.2)
    0 ≤ m'.val ∧
    (1 - u) ^ 2 * ‖z.val‖ ^ 2 - 2 * (1 - u) * (etaMin / 2) ≤ m'.val ∧
    m'.val ≤ (1 + u) ^ 2 * ‖z.val‖ ^ 2 + 2 * (1 + u) * (etaMin / 2) := by
  have hnorm : ‖z.val‖ ^ 2 = z.1.val * z.1.val + z.2.val * z.2.val := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [CF.val]
  have hadd_fin := hm
  rw [M.add_rn_eq] at hadd_fin
  have ⟨hsx_fin, hsy_fin⟩ : (M.mul_rn z.1 z.1).IsFin ∧ (M.mul_rn z.2 z.2).IsFin := by
    cases h1 : M.mul_rn z.1 z.1 <;> cases h2 : M.mul_rn z.2 z.2 <;>
      simp [h1, h2, ieeeAdd, Float64Val.IsFin] at hadd_fin ⊢
  have h0rn : M.rn 0 = 0 := (rnd_01 M).1.2.2.1 0 ⟨0, -1074, by norm_num, le_rfl, by norm_num⟩
  have hsx_nn' : 0 ≤ (M.mul_rn z.1 z.1).val := by
    cases h1 : z.1 with
    | finite x hx =>
      rw [M.mul_rn_eq] at hsx_fin ⊢
      simp only [ieeeMul] at hsx_fin ⊢
      cases hr : roundRNVal M.rn M.rn_mem (x * x) with
      | finite rv hrv =>
        rw [Float64Val.val, roundRNVal_isFin_val M hr]
        have := (rnd_01 M).1.1 (mul_self_nonneg x); linarith
      | _ => simp [Float64Val.val]
    | _ => simp [h1, CF.IsFin, Float64Val.IsFin] at hz
  have hsy_nn' : 0 ≤ (M.mul_rn z.2 z.2).val := by
    cases h2 : z.2 with
    | finite y hy =>
      rw [M.mul_rn_eq] at hsy_fin ⊢
      simp only [ieeeMul] at hsy_fin ⊢
      cases hr : roundRNVal M.rn M.rn_mem (y * y) with
      | finite rv hrv =>
        rw [Float64Val.val, roundRNVal_isFin_val M hr]
        have := (rnd_01 M).1.1 (mul_self_nonneg y); linarith
      | _ => simp [Float64Val.val]
    | _ => simp [h2, CF.IsFin, Float64Val.IsFin] at hz
  have hex := abs_le.mp (mul_rn_abs_err M hz.1 hz.1 hsx_fin)
  have hey := abs_le.mp (mul_rn_abs_err M hz.2 hz.2 hsy_fin)
  rw [abs_of_nonneg (mul_self_nonneg z.1.val)] at hex
  rw [abs_of_nonneg (mul_self_nonneg z.2.val)] at hey
  have hsum_lo : (1 - u) * ‖z.val‖ ^ 2 - 2 * (etaMin / 2) ≤
      (M.mul_rn z.1 z.1).val + (M.mul_rn z.2 z.2).val := by
    rw [hnorm]; linarith
  have hsum_hi : (M.mul_rn z.1 z.1).val + (M.mul_rn z.2 z.2).val ≤
      (1 + u) * ‖z.val‖ ^ 2 + 2 * (etaMin / 2) := by
    rw [hnorm]; linarith
  have hadd := add_rn_nonneg_bounds M hsx_fin hsy_fin hsx_nn' hsy_nn' hm
  refine ⟨hadd.1, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left hsum_lo one_sub_u_pos.le
    linarith [hadd.2.1]
  · have := mul_le_mul_of_nonneg_left hsum_hi (show 0 ≤ 1 + u by linarith [u_pos])
    linarith [hadd.2.2]

private lemma norm1_le_mag (M : ArithModel) (z : CF) (hz : z.IsFin)
    (hn : (modulusL1 M z).IsFin) :
    0 ≤ (modulusL1 M z).val ∧
    (1 - u) * z.norm1 ≤ (modulusL1 M z).val ∧
    (modulusL1 M z).val ≤ (1 + u) * z.norm1 := by
  have ha : z.1.abs.IsFin := by
    cases h : z.1 <;> simp_all [CF.IsFin, Float64Val.abs, Float64Val.IsFin]
  have hb : z.2.abs.IsFin := by
    cases h : z.2 <;> simp_all [CF.IsFin, Float64Val.abs, Float64Val.IsFin]
  have hav : z.1.abs.val = |z.1.val| := by
    cases h : z.1 <;> simp_all [CF.IsFin, Float64Val.abs, Float64Val.val]
  have hbv : z.2.abs.val = |z.2.val| := by
    cases h : z.2 <;> simp_all [CF.IsFin, Float64Val.abs, Float64Val.val]
  have h := add_rn_nonneg_bounds M ha hb (by rw [hav]; exact abs_nonneg _)
    (by rw [hbv]; exact abs_nonneg _) hn
  rw [hav, hbv] at h
  exact h

private lemma dbl_exact (M : ArithModel) {a : Float64Val} (ha : a.IsFin)
    (hres : (M.mul_rn float64Two a).IsFin) :
    (M.mul_rn float64Two a).val = 2 * a.val := by
  cases a with
  | posInf => exact absurd ha (by simp [Float64Val.IsFin])
  | negInf => exact absurd ha (by simp [Float64Val.IsFin])
  | nan => exact absurd ha (by simp [Float64Val.IsFin])
  | finite av hav =>
    rw [M.mul_rn_eq] at hres ⊢
    simp only [ieeeMul, float64Two] at hres ⊢
    cases hr : roundRNVal M.rn M.rn_mem (2 * av) with
    | finite rv hrv =>
      have hrv_eq : rv = M.rn (2 * av) := roundRNVal_isFin_val M hr
      simp only [Float64Val.val]
      rw [hrv_eq]
      have hmem : IsFloat64Unbounded (2 * av) := by
        rcases hav.1 with ⟨m, e, hm, he, rfl⟩
        refine ⟨m, e + 1, hm, by omega, ?_⟩
        rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; ring
      exact (rnd_01 M).1.2.2.1 (2 * av) hmem
    | _ => simp [hr, Float64Val.IsFin] at hres

private lemma ieeeAdd_isFin_inv {f : ℝ → Float64Val} {a b : Float64Val}
    (h : (ieeeAdd f a b).IsFin) : a.IsFin ∧ b.IsFin := by
  cases a <;> cases b <;> simp [ieeeAdd, Float64Val.IsFin] at h ⊢

private lemma ieeeMul_isFin_inv {f : ℝ → Float64Val} {a b : Float64Val}
    (h : (ieeeMul f a b).IsFin) : a.IsFin ∧ b.IsFin := by
  cases a <;> cases b <;> simp only [ieeeMul] at h
  · exact ⟨trivial, trivial⟩
  all_goals
    first
    | exact h.elim
    | (split_ifs at h <;> exact h.elim)

private lemma ieeeFma_isFin_inv {f : ℝ → Float64Val} {a b c : Float64Val}
    (h : (ieeeFma f a b c).IsFin) : a.IsFin ∧ b.IsFin ∧ c.IsFin := by
  cases a <;> cases b <;> cases c <;> simp only [ieeeFma] at h
  · exact ⟨trivial, trivial, trivial⟩
  all_goals
    first
    | exact h.elim
    | (have h1 := ieeeAdd_isFin_inv (show (ieeeAdd f (ieeeMul f _ _) _).IsFin from h)
       have h2 := ieeeMul_isFin_inv h1.1
       exact ⟨h2.1, h2.2, h1.2⟩)

private lemma add_rn_isFin_inv (M : ArithModel) {a b : Float64Val}
    (h : (M.add_rn a b).IsFin) : a.IsFin ∧ b.IsFin := by
  rw [M.add_rn_eq] at h; exact ieeeAdd_isFin_inv h

private lemma mul_rn_isFin_inv (M : ArithModel) {a b : Float64Val}
    (h : (M.mul_rn a b).IsFin) : a.IsFin ∧ b.IsFin := by
  rw [M.mul_rn_eq] at h; exact ieeeMul_isFin_inv h

private lemma fma_rn_isFin_inv (M : ArithModel) {a b c : Float64Val}
    (h : (M.fma_rn a b c).IsFin) : a.IsFin ∧ b.IsFin ∧ c.IsFin := by
  rw [M.fma_rn_eq] at h; exact ieeeFma_isFin_inv h

private lemma abs_isFin_inv {a : Float64Val} (h : a.abs.IsFin) : a.IsFin := by
  cases a <;> simp [Float64Val.abs, Float64Val.IsFin] at h ⊢

private lemma flt_isFin_left_of_not_posInf {a b : Float64Val} (h : flt a b)
    (hne : a ≠ .negInf) : a.IsFin := by
  cases a <;> cases b <;> simp [flt, Float64Val.IsFin] at h hne ⊢

private lemma roundRNVal_nonneg_ne_negInf (M : ArithModel) {x : ℝ} (hx : 0 ≤ x) :
    (∀ v hv, roundRNVal M.rn M.rn_mem x = .finite v hv → 0 ≤ v) ∧
    roundRNVal M.rn M.rn_mem x ≠ .negInf := by
  have h0rn : M.rn 0 = 0 := (rnd_01 M).1.2.2.1 0 ⟨0, -1074, by norm_num, le_rfl, by norm_num⟩
  have hrm : 0 ≤ M.rn x := by have := (rnd_01 M).1.1 hx; linarith
  unfold roundRNVal
  split_ifs with h1 h2
  · exact ⟨fun v hv heq => by cases heq; exact hrm, by simp⟩
  · exact ⟨fun _ _ heq => heq.elim, by simp⟩
  · exfalso
    have hx0 : x = 0 := le_antisymm (le_of_not_gt h2) hx
    have hgt : omegaMax < |M.rn x| := lt_of_not_ge h1
    rw [hx0, h0rn, abs_zero] at hgt
    linarith [omegaMax_pos]

private lemma add_rn_nonneg_ne_negInf (M : ArithModel) {a b : Float64Val}
    (ha : ∀ x hx, a = .finite x hx → 0 ≤ x) (ha_ni : a ≠ .negInf)
    (hb : ∀ x hx, b = .finite x hx → 0 ≤ x) (hb_ni : b ≠ .negInf) :
    (∀ x hx, M.add_rn a b = .finite x hx → 0 ≤ x) ∧ M.add_rn a b ≠ .negInf := by
  rw [M.add_rn_eq]
  cases a with
  | finite av hav =>
    cases b with
    | finite bv hbv =>
      exact roundRNVal_nonneg_ne_negInf M (add_nonneg (ha av hav rfl) (hb bv hbv rfl))
    | posInf => simp [ieeeAdd]
    | negInf => exact absurd rfl hb_ni
    | nan => simp [ieeeAdd]
  | posInf =>
    cases b with
    | negInf => exact absurd rfl hb_ni
    | _ => simp [ieeeAdd]
  | negInf => exact absurd rfl ha_ni
  | nan => simp [ieeeAdd]

private lemma sq_nonneg_ne_negInf (M : ArithModel) (x : Float64Val) :
    (∀ v hv, M.mul_rn x x = .finite v hv → 0 ≤ v) ∧ M.mul_rn x x ≠ .negInf := by
  rw [M.mul_rn_eq]
  cases x with
  | finite xv _ => exact roundRNVal_nonneg_ne_negInf M (mul_self_nonneg xv)
  | posInf => simp [ieeeMul]
  | negInf => simp [ieeeMul]
  | nan => simp [ieeeMul]

private lemma mul_rn_nonneg_ne_negInf (M : ArithModel) {a b : Float64Val}
    (ha : ∀ x hx, a = .finite x hx → 0 ≤ x) (ha_ni : a ≠ .negInf)
    (hb : ∀ x hx, b = .finite x hx → 0 ≤ x) (hb_ni : b ≠ .negInf) :
    (∀ x hx, M.mul_rn a b = .finite x hx → 0 ≤ x) ∧ M.mul_rn a b ≠ .negInf := by
  rw [M.mul_rn_eq]
  cases a with
  | finite av hav =>
    cases b with
    | finite bv hbv =>
      exact roundRNVal_nonneg_ne_negInf M (mul_nonneg (ha av hav rfl) (hb bv hbv rfl))
    | posInf =>
      have hav_nn := ha av hav rfl
      simp only [ieeeMul]
      split_ifs with h0 hneg
      · simp
      · simp
      · exfalso; linarith [lt_of_le_of_ne hav_nn (Ne.symm h0)]
    | negInf => exact absurd rfl hb_ni
    | nan => simp [ieeeMul]
  | posInf =>
    cases b with
    | finite bv hbv =>
      have hbv_nn := hb bv hbv rfl
      simp only [ieeeMul]
      split_ifs with h0 hneg
      · simp
      · simp
      · exfalso; linarith [lt_of_le_of_ne hbv_nn (Ne.symm h0)]
    | posInf => simp [ieeeMul]
    | negInf => exact absurd rfl hb_ni
    | nan => simp [ieeeMul]
  | negInf => exact absurd rfl ha_ni
  | nan => simp [ieeeMul]

private lemma fma_nonneg_pos_isFin_of_flt (M : ArithModel) {a b : Float64Val}
    {c e : ℝ} {hc : IsFloat64 c} {he : IsFloat64 e}
    (ha : ∀ v hv, a = .finite v hv → 0 ≤ v) (ha_ni : a ≠ .negInf)
    (hc_pos : 0 < c) (_he_pos : 0 < e)
    (hflt : flt (M.fma_rn a (.finite c hc) (.finite e he)) b) :
    a.IsFin := by
  cases a with
  | finite _ _ => trivial
  | posInf =>
    exfalso
    rw [M.fma_rn_eq] at hflt
    simp [ieeeFma, ieeeMul, ieeeAdd, hc_pos, ne_of_gt hc_pos, flt] at hflt
  | negInf => exact absurd rfl ha_ni
  | nan =>
    exfalso
    rw [M.fma_rn_eq] at hflt
    cases b <;> simp [ieeeFma, flt] at hflt

private lemma abs_nonneg_ne_negInf (x : Float64Val) :
    (∀ v hv, x.abs = .finite v hv → 0 ≤ v) ∧ x.abs ≠ .negInf := by
  cases x with
  | finite xv hxv =>
    exact ⟨fun v hv h => by simp [Float64Val.abs] at h; rw [← h]; exact abs_nonneg xv,
           by simp [Float64Val.abs]⟩
  | posInf => simp [Float64Val.abs]
  | negInf => simp [Float64Val.abs]
  | nan => simp [Float64Val.abs]

private lemma one_sub_pow_ge (n : ℕ) : 1 - (n : ℝ) * u ≤ (1 - u) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    have h1 := mul_le_mul_of_nonneg_right ih one_sub_u_pos.le
    have h2 : 0 ≤ (n : ℝ) * u ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg u)
    have h3 : (1 - (n : ℝ) * u) * (1 - u) = 1 - ((n : ℝ) + 1) * u + (n : ℝ) * u ^ 2 := by ring
    have h4 : (1 - u) ^ n * (1 - u) = (1 - u) ^ (n + 1) := by ring
    linarith

private lemma fma_fin_of_small (M : ArithModel) {sv : ℝ} {hs : IsFloat64 sv}
    {c e : ℝ} {hc : IsFloat64 c} {he : IsFloat64 e}
    (hsn : 0 ≤ sv) (hc0 : 0 ≤ c) (hc_le : c ≤ 16 * u) (he0 : 0 < e) (he1 : e ≤ 1) :
    (M.fma_rn (.finite sv hs) (.finite c hc) (.finite e he)).IsFin ∧
    (M.fma_rn (.finite sv hs) (.finite c hc) (.finite e he)).val = M.rn (sv * c + e) := by
  have hsv_le : sv ≤ omegaMax := le_trans (le_abs_self sv) hs.2
  have harg_nn : 0 ≤ sv * c + e := by positivity
  have harg_le : sv * c + e ≤ omegaMax := by
    have hu16 : 16 * u ≤ 1 / 2 := by unfold u; norm_num
    have h2_om : (2 : ℝ) ≤ omegaMax := by
      unfold omegaMax
      have hlt : (2 : ℝ) ≤ (2 : ℝ) ^ (971 : ℤ) := by
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℤ) := (zpow_one 2).symm
          _ ≤ (2 : ℝ) ^ (971 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have hpow : (2 : ℝ) ^ (971 : ℤ) + (2 : ℝ) ^ (971 : ℤ) = (2 : ℝ) ^ (972 : ℤ) := by
        calc (2 : ℝ) ^ (971 : ℤ) + (2 : ℝ) ^ (971 : ℤ)
            = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (971 : ℤ) := by rw [zpow_one]; ring
          _ = (2 : ℝ) ^ (972 : ℤ) := by
              rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
      have hle2 : (2 : ℝ) ^ (972 : ℤ) ≤ (2 : ℝ) ^ (1024 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      exact le_sub_iff_add_le.mpr (le_trans (add_le_add_left hlt _) (by rw [hpow]; exact hle2))
    have h1 : sv * c ≤ omegaMax * (1 / 2) :=
      mul_le_mul hsv_le (le_trans hc_le hu16) hc0 omegaMax_pos.le
    linarith
  have h0rn : M.rn 0 = 0 := (rnd_01 M).1.2.2.1 0 ⟨0, -1074, by norm_num, le_rfl, by norm_num⟩
  have h_om : M.rn omegaMax = omegaMax := by
    refine (rnd_01 M).1.2.2.1 omegaMax ⟨(2 : ℤ) ^ 53 - 1, 971, by norm_num, by norm_num, ?_⟩
    unfold omegaMax
    have hp : (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ (971 : ℤ) = (2 : ℝ) ^ (1024 : ℤ) := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    rw [show (((2 : ℤ) ^ 53 - 1 : ℤ) : ℝ) = (2 : ℝ) ^ (53 : ℤ) - 1 by norm_num]
    rw [sub_mul, one_mul, hp]
  have hrm_nn : 0 ≤ M.rn (sv * c + e) := by have := (rnd_01 M).1.1 harg_nn; linarith
  have hrm_le : M.rn (sv * c + e) ≤ omegaMax := by have := (rnd_01 M).1.1 harg_le; linarith
  have habs_le : |M.rn (sv * c + e)| ≤ omegaMax := by rwa [abs_of_nonneg hrm_nn]
  rw [M.fma_rn_eq]
  simp only [ieeeFma]
  unfold roundRNVal
  simp only [habs_le, ↓reduceDIte, Float64Val.IsFin, Float64Val.val, and_self]

private lemma part_a (M : ArithModel) (d1 d2 d3 : Float64Val) (e12 e13 e23 : CF)
    (hd1 : d1.IsFin) (hd2 : d2.IsFin) (_hd3 : d3.IsFin) (he12 : e12.IsFin)
    (_he13 : e13.IsFin) (_he23 : e23.IsFin)
    (hpos : flt float64Zero d1)
    (htwo : (hermitianValues M d1 d2 d3 e12 e13 e23).two) :
    let v := hermitianValues M d1 d2 d3 e12 e13 e23
    v.d12.IsFin ∧ v.m12.IsFin ∧ v.t2.IsFin ∧
      (49 / 10 : ℝ) * u * (|v.d12.val| + v.m12.val) + (99 / 100 : ℝ) / 10 ^ 290 ≤
        v.d12.val - v.m12.val ∧
      (98 / 100 : ℝ) / 10 ^ 290 ≤ d1.val * d2.val - ‖e12.val‖ ^ 2 ∧
      0 < d1.val * d2.val - ‖e12.val‖ ^ 2 ∧
      0 < d2.val := by
  intro v
  rcases e290_bounds M with ⟨e290, he290, he290_eq, he290_lo, _, he290_pos, he290_le1⟩
  have h5u_eq := toFloat_five_u M
  have hsq1 := sq_nonneg_ne_negInf M e12.1
  have hsq2 := sq_nonneg_ne_negInf M e12.2
  have hm12_nn := add_rn_nonneg_ne_negInf M hsq1.1 hsq1.2 hsq2.1 hsq2.2
  have hd12a_nn := abs_nonneg_ne_negInf v.d12
  have hsize2_nn := add_rn_nonneg_ne_negInf M hd12a_nn.1 hd12a_nn.2 hm12_nn.1 hm12_nn.2
  have hflt2 : flt (M.fma_rn v.size2 (.finite (5 * u) isFloat64_five_u)
      (.finite e290 he290)) v.minor2 := by
    have h := htwo
    unfold HermitianValues.two at h
    simpa only [v, hermitianValues, h5u_eq, he290_eq] using h
  have hsize2_fin : v.size2.IsFin :=
    fma_nonneg_pos_isFin_of_flt M hsize2_nn.1 hsize2_nn.2 (by have := u_pos; positivity)
      he290_pos hflt2
  have ⟨hd12a_fin, hm12_fin⟩ := add_rn_isFin_inv M hsize2_fin
  have hd12_fin : v.d12.IsFin := abs_isFin_inv hd12a_fin
  have hm12_b := sq_sum_bounds M e12 he12 hm12_fin
  have hsize2_val_nn : 0 ≤ v.size2.val := by
    cases h : v.size2 with
    | finite sv hsv => exact hsize2_nn.1 sv hsv h
    | _ => exact absurd (h ▸ hsize2_fin) (by simp [Float64Val.IsFin])
  have he_scaled : etaMin ≤ (1 / 1000 : ℝ) * (1 / 10 ^ 290) := by
    have := etaMin_le_frac_e290
    have heq : (1 / 1000 : ℝ) / 10 ^ 290 = (1 / 1000 : ℝ) * (1 / 10 ^ 290) := by ring
    linarith
  have hm12_def : v.m12 = M.add_rn (M.mul_rn e12.1 e12.1) (M.mul_rn e12.2 e12.2) := rfl
  rw [← hm12_def] at hm12_fin hm12_b
  have hmin2_def : v.minor2 = M.sub_rn v.d12 v.m12 := rfl
  have ht2_def : v.t2 = M.fma_rn v.size2 (.finite (5 * u) isFloat64_five_u) (.finite e290 he290) := by
    dsimp only [v, hermitianValues]
    rw [h5u_eq, he290_eq]
  have ht2_info : v.t2.IsFin ∧ v.t2.val = M.rn (v.size2.val * (5 * u) + e290) := by
    cases hs : v.size2 with
    | finite sv hsv =>
      have h := fma_fin_of_small M (hs := hsv) (hc := isFloat64_five_u) (he := he290)
        (by simpa [hs, Float64Val.val] using hsize2_val_nn)
        (by have := u_pos; positivity) (show 5 * u ≤ 16 * u by linarith [u_pos]) he290_pos he290_le1
      rw [ht2_def, hs]
      exact h
    | _ => exact absurd (hs ▸ hsize2_fin) (by simp [Float64Val.IsFin])
  have ht2_fin : v.t2.IsFin := ht2_info.1

  have hd12a_val : (M.mul_rn d1 d2).abs.val = |(M.mul_rn d1 d2).val| := by
    cases h : M.mul_rn d1 d2 <;> simp_all [Float64Val.abs, Float64Val.val]
  have hsize2_lo : (1 - u) * (|v.d12.val| + v.m12.val) ≤ v.size2.val := by
    have h := (add_rn_nonneg_bounds M hd12a_fin hm12_fin
      (by rw [hd12a_val]; exact abs_nonneg _) hm12_b.1 hsize2_fin).2.1
    rw [hd12a_val] at h
    exact h
  have ht2_lo : (1 - u) * (5 * u * v.size2.val + e290) - etaMin / 2 ≤ v.t2.val := by
    rw [ht2_info.2]
    have := rn_lower_nonneg M (x := v.size2.val * (5 * u) + e290) (by
      have := u_pos; positivity)
    linarith
  have ht2_pos : 0 < v.t2.val := by
    have h1 : (1 - u) * e290 - etaMin / 2 ≤ v.t2.val := by
      have : 0 ≤ (1 - u) * (5 * u * v.size2.val) := by
        have := one_sub_u_pos; have := u_pos; positivity
      linarith
    have h2 : 0 < (1 - u) ^ 2 * (1 / 10 ^ 290) - etaMin / 2 := by
      have hc : (1 / 2 : ℝ) ≤ (1 - u) ^ 2 := by unfold u; norm_num
      have hpos : (0 : ℝ) < (1 : ℝ) / 10 ^ 290 := one_div_pos.mpr (pow_pos (by norm_num) 290)
      have := mul_le_mul_of_nonneg_right hc hpos.le
      linarith [he_scaled]
    have h3 : (1 - u) ^ 2 * (1 / 10 ^ 290) ≤ (1 - u) * e290 := by
      have := mul_le_mul_of_nonneg_left he290_lo one_sub_u_pos.le
      linarith
    linarith

  have hminor2_fin : v.minor2.IsFin := by
    rw [hmin2_def]
    cases h1 : v.d12 with
    | finite d12v hd12v =>
      cases h2 : v.m12 with
      | finite m12v hm12v =>
        have hm12v_nn : 0 ≤ m12v := by simpa [h2, Float64Val.val] using hm12_b.1
        have hd12v_le : d12v ≤ omegaMax := le_trans (le_abs_self d12v) hd12v.2
        have hdiff_le : d12v - m12v ≤ omegaMax := by linarith
        change (M.sub_rn (.finite d12v hd12v) (.finite m12v hm12v)).IsFin
        rw [M.sub_rn_eq]
        simp only [ieeeAdd, Float64Val.neg]
        unfold roundRNVal
        split_ifs with h_ok h_gt
        · trivial
        · exfalso
          have h0rn : M.rn 0 = 0 := (rnd_01 M).1.2.2.1 0 ⟨0, -1074, by norm_num, le_rfl, by norm_num⟩
          have h_om : M.rn omegaMax = omegaMax := by
            refine (rnd_01 M).1.2.2.1 omegaMax ⟨(2 : ℤ) ^ 53 - 1, 971, by norm_num, by norm_num, ?_⟩
            unfold omegaMax
            have hp : (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ (971 : ℤ) = (2 : ℝ) ^ (1024 : ℤ) := by
              rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
            rw [show (((2 : ℤ) ^ 53 - 1 : ℤ) : ℝ) = (2 : ℝ) ^ (53 : ℤ) - 1 by norm_num]
            rw [sub_mul, one_mul, hp]
          have hlo : 0 ≤ M.rn (d12v + -m12v) := by
            have := (rnd_01 M).1.1 h_gt.le; linarith
          have hhi : M.rn (d12v + -m12v) ≤ omegaMax := by
            have := (rnd_01 M).1.1 (show d12v + -m12v ≤ omegaMax by linarith); linarith
          exact h_ok (by rwa [abs_of_nonneg hlo])
        · exfalso
          cases ht : v.t2 with
          | finite t2v ht2v =>
            have hsub_ni : M.sub_rn (.finite d12v hd12v) (.finite m12v hm12v) = .negInf := by
              rw [M.sub_rn_eq]; simp [ieeeAdd, Float64Val.neg, roundRNVal, h_ok, h_gt]
            have htwo' : flt v.t2 v.minor2 := htwo
            rw [ht, hmin2_def, h1, h2, hsub_ni] at htwo'
            simp [flt] at htwo'
          | _ => exact absurd (ht ▸ ht2_fin) (by simp [Float64Val.IsFin])
      | _ => exact absurd (h2 ▸ hm12_fin) (by simp [Float64Val.IsFin])
    | _ => exact absurd (h1 ▸ hd12_fin) (by simp [Float64Val.IsFin])

  have ht2_lt_m2 : v.t2.val < v.minor2.val := by
    cases ht : v.t2 with
    | finite t2v ht2v =>
      cases hm : v.minor2 with
      | finite mv hmv =>
        have htwo' : flt v.t2 v.minor2 := htwo
        rw [ht, hm] at htwo'
        exact htwo'
      | _ => exact absurd (hm ▸ hminor2_fin) (by simp [Float64Val.IsFin])
    | _ => exact absurd (ht ▸ ht2_fin) (by simp [Float64Val.IsFin])
  have hsub_err : |(v.d12.val - v.m12.val) - v.minor2.val| ≤ u * |v.minor2.val| := by
    have hm12n_fin : v.m12.neg.IsFin := by
      cases h : v.m12 with
      | finite _ _ => trivial
      | _ => exact absurd (h ▸ hm12_fin) (by simp [Float64Val.IsFin])
    have hm12n_val : v.m12.neg.val = -v.m12.val := by
      cases h : v.m12 with
      | finite _ _ => rfl
      | _ => exact absurd (h ▸ hm12_fin) (by simp [Float64Val.IsFin])
    have hsub_eq : v.minor2 = M.add_rn v.d12 v.m12.neg := by
      rw [hmin2_def, M.sub_rn_eq, M.add_rn_eq]
    have h := (add_rn_rel_bounds M hd12_fin hm12n_fin (by rwa [← hsub_eq])).1
    rw [hm12n_val, ← hsub_eq] at h
    simpa [sub_eq_add_neg] using h
  have hdm_lo : (1 - u) * v.t2.val ≤ v.d12.val - v.m12.val := by
    have hm2_pos : 0 < v.minor2.val := lt_trans ht2_pos ht2_lt_m2
    rw [abs_of_pos hm2_pos] at hsub_err
    have h1 := (abs_le.mp hsub_err).1
    have h2 : (1 - u) * v.minor2.val ≤ v.d12.val - v.m12.val := by linarith
    have h3 : (1 - u) * v.t2.val ≤ (1 - u) * v.minor2.val :=
      mul_le_mul_of_nonneg_left ht2_lt_m2.le one_sub_u_pos.le
    linarith
  have hdm_bound :
      (49 / 10 : ℝ) * u * (|v.d12.val| + v.m12.val) + (99 / 100 : ℝ) / 10 ^ 290 ≤
        v.d12.val - v.m12.val := by
    have h1 : (1 - u) ^ 3 * (5 * u) * (|v.d12.val| + v.m12.val) +
        (1 - u) ^ 3 * (1 / 10 ^ 290) - (1 - u) * (etaMin / 2) ≤ (1 - u) * v.t2.val := by
      have ha : (1 - u) * (5 * u * ((1 - u) * (|v.d12.val| + v.m12.val)) +
          (1 - u) * (1 / 10 ^ 290)) - etaMin / 2 ≤ v.t2.val := by
        have hstep : 5 * u * ((1 - u) * (|v.d12.val| + v.m12.val)) ≤ 5 * u * v.size2.val :=
          mul_le_mul_of_nonneg_left hsize2_lo (by have := u_pos; positivity)
        have hstep2 := mul_le_mul_of_nonneg_left (add_le_add hstep he290_lo) one_sub_u_pos.le
        linarith
      have hb := mul_le_mul_of_nonneg_left ha one_sub_u_pos.le
      linarith
    have hc1 : (49 / 10 : ℝ) * u ≤ (1 - u) ^ 3 * (5 * u) := by
      have h : (49 / 50 : ℝ) ≤ (1 - u) ^ 3 := by unfold u; norm_num
      have := mul_le_mul_of_nonneg_right h (show 0 ≤ 5 * u by have := u_pos; positivity)
      linarith
    have hc2 : (99 / 100 : ℝ) / 10 ^ 290 ≤
        (1 - u) ^ 3 * (1 / 10 ^ 290) - (1 - u) * (etaMin / 2) := by
      have hc : (995 / 1000 : ℝ) ≤ (1 - u) ^ 3 := by unfold u; norm_num
      have hpos : (0 : ℝ) < (1 : ℝ) / 10 ^ 290 := one_div_pos.mpr (pow_pos (by norm_num) 290)
      have h1 := mul_le_mul_of_nonneg_right hc hpos.le
      have h2 : (1 - u) * (etaMin / 2) ≤ etaMin := by
        have := one_sub_u_le_one; have := etaMin_pos; nlinarith
      have heq99 : (99 / 100 : ℝ) / 10 ^ 290 = (99 / 100 : ℝ) * (1 / 10 ^ 290) := by ring
      linarith [he_scaled]
    have hsum_nn : 0 ≤ |v.d12.val| + v.m12.val := add_nonneg (abs_nonneg _) hm12_b.1
    have hmul_c1 := mul_le_mul_of_nonneg_right hc1 hsum_nn
    linarith

  have hd12_def : v.d12 = M.mul_rn d1 d2 := rfl
  have hd12_err_abs : |v.d12.val - d1.val * d2.val| ≤ u * |d1.val * d2.val| + etaMin / 2 := by
    rw [hd12_def]; exact mul_rn_abs_err M hd1 hd2 hd12_fin
  have hd12_err := abs_le.mp hd12_err_abs
  have hP_ge : v.d12.val - (11 / 10) * u * |v.d12.val| - 2 * (etaMin / 2) ≤ d1.val * d2.val := by
    have h1 : (1 - u) * |d1.val * d2.val| - etaMin / 2 ≤ |v.d12.val| := by
      have hlo : |d1.val * d2.val| - |v.d12.val| ≤ |v.d12.val - d1.val * d2.val| := by
        rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
      linarith [hd12_err_abs]
    have h2 : |d1.val * d2.val| ≤ (|v.d12.val| + etaMin / 2) / (1 - u) := by
      rw [le_div_iff₀ one_sub_u_pos]; linarith
    have h3 : u * |d1.val * d2.val| + etaMin / 2 ≤
        (11 / 10) * u * |v.d12.val| + 2 * (etaMin / 2) := by
      have hdiv : u / (1 - u) ≤ 11 / 10 * u := by
        rw [div_le_iff₀ one_sub_u_pos]; unfold u; norm_num
      have hdiv2 : 1 + u / (1 - u) ≤ 2 := by
        rw [show 1 + u / (1 - u) = 1 / (1 - u) by field_simp [one_sub_u_pos.ne']; ring]
        rw [div_le_iff₀ one_sub_u_pos]; unfold u; norm_num
      have hstep : u * ((|v.d12.val| + etaMin / 2) / (1 - u)) =
          (u / (1 - u)) * |v.d12.val| + (u / (1 - u)) * (etaMin / 2) := by ring
      have ha := mul_le_mul_of_nonneg_left h2 u_pos.le
      have hb := mul_le_mul_of_nonneg_right hdiv (abs_nonneg v.d12.val)
      have hc := mul_le_mul_of_nonneg_right hdiv2 (show 0 ≤ etaMin / 2 by have := etaMin_pos; positivity)
      linarith
    linarith [hd12_err.2]
  have hM_le : ‖e12.val‖ ^ 2 ≤ v.m12.val + (21 / 10) * u * v.m12.val + 4 * (etaMin / 2) := by
    have hlo : (1 - u) ^ 2 * ‖e12.val‖ ^ 2 - 2 * (1 - u) * (etaMin / 2) ≤ v.m12.val := hm12_b.2.1
    have hcoeff : 1 / (1 - u) ^ 2 ≤ 1 + (21 / 10) * u := by
      rw [div_le_iff₀ (sq_pos_of_pos one_sub_u_pos)]; unfold u; norm_num
    have hcoeff2 : 2 * (1 - u) / (1 - u) ^ 2 ≤ 4 := by
      rw [div_le_iff₀ (sq_pos_of_pos one_sub_u_pos)]; unfold u; norm_num
    have h1 : ‖e12.val‖ ^ 2 ≤ (v.m12.val + 2 * (1 - u) * (etaMin / 2)) / (1 - u) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos one_sub_u_pos)]; linarith
    have h2 : (v.m12.val + 2 * (1 - u) * (etaMin / 2)) / (1 - u) ^ 2 =
        (1 / (1 - u) ^ 2) * v.m12.val + (2 * (1 - u) / (1 - u) ^ 2) * (etaMin / 2) := by ring
    have ha := mul_le_mul_of_nonneg_right hcoeff hm12_b.1
    have hb := mul_le_mul_of_nonneg_right hcoeff2 (show 0 ≤ etaMin / 2 by have := etaMin_pos; positivity)
    linarith
  have hminor_lo : (98 / 100 : ℝ) / 10 ^ 290 ≤ d1.val * d2.val - ‖e12.val‖ ^ 2 := by
    have hu_part : 0 ≤ ((49 / 10 : ℝ) - 21 / 10) * u * (|v.d12.val| + v.m12.val) := by
      have := u_pos; have := abs_nonneg v.d12.val; have := hm12_b.1; positivity
    have htail : (98 / 100 : ℝ) / 10 ^ 290 ≤ (99 / 100 : ℝ) / 10 ^ 290 - 6 * (etaMin / 2) := by
      have hpos : (0 : ℝ) < 1 / 10 ^ 290 := one_div_pos.mpr (pow_pos (by norm_num) 290)
      have heq1 : (98 / 100 : ℝ) / 10 ^ 290 = (98 / 100 : ℝ) * (1 / 10 ^ 290) := by ring
      have heq2 : (99 / 100 : ℝ) / 10 ^ 290 = (99 / 100 : ℝ) * (1 / 10 ^ 290) := by ring
      rw [heq1, heq2]
      linarith [he_scaled]
    have h1 : (11 / 10 : ℝ) * u * |v.d12.val| ≤ (21 / 10 : ℝ) * u * |v.d12.val| := by
      have := u_pos; have := abs_nonneg v.d12.val; nlinarith
    linarith
  have hminor_pos : 0 < d1.val * d2.val - ‖e12.val‖ ^ 2 :=
    lt_of_lt_of_le (div_pos (by norm_num) (pow_pos (by norm_num) 290)) hminor_lo
  have hd1_pos : 0 < d1.val := by
    cases h1 : d1 with
    | finite x hx => simpa [h1, flt, float64Zero, Float64Val.val] using hpos
    | _ => exact absurd (h1 ▸ hd1) (by simp [Float64Val.IsFin])
  have hd2_pos : 0 < d2.val := by
    have hP_pos : 0 < d1.val * d2.val := by linarith [sq_nonneg ‖e12.val‖]
    nlinarith
  exact ⟨hd12_fin, hm12_fin, ht2_fin, hdm_bound, hminor_lo, hminor_pos, hd2_pos⟩

private lemma scale_combine_lo {a b c d e sa sb sc sd se Y h0 sv : ℝ}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c) (hd0 : 0 ≤ d) (he0 : 0 ≤ e)
    (hY : 0 ≤ Y) (hh0 : 0 ≤ h0)
    (hsa : (1 - u) ^ 2 * a - Y * h0 - h0 ≤ sa)
    (hsb : (1 - u) ^ 5 * b - Y * h0 - h0 ≤ sb)
    (hsc : (1 - u) ^ 3 * c - 2 * Y * h0 - h0 ≤ sc)
    (hsd : (1 - u) ^ 3 * d - 2 * Y * h0 - h0 ≤ sd)
    (hse : (1 - u) ^ 3 * e - 2 * Y * h0 - h0 ≤ se)
    (hraw : (1 - u) ^ 4 * (sa + sb) + (1 - u) ^ 3 * sc + (1 - u) ^ 2 * sd + (1 - u) * se ≤ sv) :
    (a + b + c + d + e) * (1 - 9 * u) - 12 * h0 * (Y + 1) ≤ sv := by
  have hp9_anti : ∀ k : ℕ, k ≤ 9 → (1 - u) ^ 9 ≤ (1 - u) ^ k := fun k hk =>
    pow_le_pow_of_le_one one_sub_u_pos.le one_sub_u_le_one hk
  have hp4_le1 : (1 - u) ^ 4 ≤ 1 := pow_le_one₀ one_sub_u_pos.le one_sub_u_le_one
  have hp3_le1 : (1 - u) ^ 3 ≤ 1 := pow_le_one₀ one_sub_u_pos.le one_sub_u_le_one
  have hp2_le1 : (1 - u) ^ 2 ≤ 1 := pow_le_one₀ one_sub_u_pos.le one_sub_u_le_one
  have hYh1 : 0 ≤ Y * h0 + h0 := add_nonneg (mul_nonneg hY hh0) hh0
  have hYh2 : 0 ≤ 2 * Y * h0 + h0 := add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hY) hh0) hh0
  have ht1 : (1 - u) ^ 9 * a - Y * h0 - h0 ≤ (1 - u) ^ 4 * sa := by
    have ha := mul_le_mul_of_nonneg_left hsa (pow_nonneg one_sub_u_pos.le 4)
    have hb := mul_le_mul_of_nonneg_right (hp9_anti 6 (by norm_num)) ha0
    have hcl := mul_le_of_le_one_left hYh1 hp4_le1
    have hd : (1 - u) ^ 4 * ((1 - u) ^ 2 * a - Y * h0 - h0) =
        (1 - u) ^ 6 * a - (1 - u) ^ 4 * (Y * h0 + h0) := by ring
    linarith only [ha, hb, hcl, hd]
  have ht2 : (1 - u) ^ 9 * b - Y * h0 - h0 ≤ (1 - u) ^ 4 * sb := by
    have ha := mul_le_mul_of_nonneg_left hsb (pow_nonneg one_sub_u_pos.le 4)
    have hcl := mul_le_of_le_one_left hYh1 hp4_le1
    have hd : (1 - u) ^ 4 * ((1 - u) ^ 5 * b - Y * h0 - h0) =
        (1 - u) ^ 9 * b - (1 - u) ^ 4 * (Y * h0 + h0) := by ring
    linarith only [ha, hcl, hd]
  have ht3 : (1 - u) ^ 9 * c - 2 * Y * h0 - h0 ≤ (1 - u) ^ 3 * sc := by
    have ha := mul_le_mul_of_nonneg_left hsc (pow_nonneg one_sub_u_pos.le 3)
    have hb := mul_le_mul_of_nonneg_right (hp9_anti 6 (by norm_num)) hc0
    have hcl := mul_le_of_le_one_left hYh2 hp3_le1
    have hd : (1 - u) ^ 3 * ((1 - u) ^ 3 * c - 2 * Y * h0 - h0) =
        (1 - u) ^ 6 * c - (1 - u) ^ 3 * (2 * Y * h0 + h0) := by ring
    linarith only [ha, hb, hcl, hd]
  have ht4 : (1 - u) ^ 9 * d - 2 * Y * h0 - h0 ≤ (1 - u) ^ 2 * sd := by
    have ha := mul_le_mul_of_nonneg_left hsd (pow_nonneg one_sub_u_pos.le 2)
    have hb := mul_le_mul_of_nonneg_right (hp9_anti 5 (by norm_num)) hd0
    have hcl := mul_le_of_le_one_left hYh2 hp2_le1
    have hd : (1 - u) ^ 2 * ((1 - u) ^ 3 * d - 2 * Y * h0 - h0) =
        (1 - u) ^ 5 * d - (1 - u) ^ 2 * (2 * Y * h0 + h0) := by ring
    linarith only [ha, hb, hcl, hd]
  have ht5 : (1 - u) ^ 9 * e - 2 * Y * h0 - h0 ≤ (1 - u) * se := by
    have ha := mul_le_mul_of_nonneg_left hse one_sub_u_pos.le
    have hb := mul_le_mul_of_nonneg_right (hp9_anti 4 (by norm_num)) he0
    have hcl := mul_le_of_le_one_left hYh2 one_sub_u_le_one
    have hd : (1 - u) * ((1 - u) ^ 3 * e - 2 * Y * h0 - h0) =
        (1 - u) ^ 4 * e - (1 - u) * (2 * Y * h0 + h0) := by ring
    linarith only [ha, hb, hcl, hd]
  have hS_nn : 0 ≤ a + b + c + d + e := by linarith only [ha0, hb0, hc0, hd0, he0]
  have hbern : 1 - 9 * u ≤ (1 - u) ^ 9 := by simpa using one_sub_pow_ge 9
  have hS_mul := mul_le_mul_of_nonneg_right hbern hS_nn
  have hdist : (1 - u) ^ 9 * (a + b + c + d + e) =
      (1 - u) ^ 9 * a + (1 - u) ^ 9 * b + (1 - u) ^ 9 * c + (1 - u) ^ 9 * d + (1 - u) ^ 9 * e := by ring
  have hdist2 : (1 - 9 * u) * (a + b + c + d + e) = (a + b + c + d + e) * (1 - 9 * u) := by ring
  have hdist3 : (1 - u) ^ 4 * (sa + sb) = (1 - u) ^ 4 * sa + (1 - u) ^ 4 * sb := by ring
  have hloss : (8 * Y + 5) * h0 ≤ 12 * h0 * (Y + 1) := by
    have hdiff : 12 * h0 * (Y + 1) - (8 * Y + 5) * h0 = (4 * Y + 7) * h0 := by ring
    have hpos : 0 ≤ (4 * Y + 7) * h0 := mul_nonneg (by linarith only [hY]) hh0
    linarith only [hdiff, hpos]
  linarith only [hraw, ht1, ht2, ht3, ht4, ht5, hS_mul, hdist, hdist2, hdist3, hloss]

private lemma part_b (M : ArithModel) (d1 d2 d3 : Float64Val) (e12 e13 e23 : CF)
    (hd1 : d1.IsFin) (hd2 : d2.IsFin) (hd3 : d3.IsFin) (he12 : e12.IsFin)
    (he13 : e13.IsFin) (he23 : e23.IsFin)
    (hpos : flt float64Zero d1)
    (htwo : (hermitianValues M d1 d2 d3 e12 e13 e23).two)
    (hthree : (hermitianValues M d1 d2 d3 e12 e13 e23).three) :
    let v := hermitianValues M d1 d2 d3 e12 e13 e23
    v.scale.IsFin ∧ v.d123.IsFin ∧ v.w1.IsFin ∧ v.w2.IsFin ∧ v.w3.IsFin ∧
      v.m13.IsFin ∧ v.m23.IsFin ∧ v.prod3.IsFin ∧
      minorsScale d1 d2 d3 e12 e13 e23 * (1 - 9 * u)
        - 12 * (etaMin / 2) * (minorsSize d1 d2 d3 e12 e13 e23 + 1) ≤ v.scale.val ∧
      (16 * u * v.scale.val + (toFloat M (1 / 10 ^ 290)).val) * (1 - 2 * u) - etaMin / 2 ≤
        v.t3.val := by
  intro v
  have ha := part_a M d1 d2 d3 e12 e13 e23 hd1 hd2 hd3 he12 he13 he23 hpos htwo
  rcases ha with ⟨hd12_fin, hm12_fin, _, _, _, _, hd2_pos⟩
  have hd1_pos : 0 < d1.val := by
    cases h1 : d1 with
    | finite x hx => simpa [h1, flt, float64Zero, Float64Val.val] using hpos
    | _ => exact absurd (h1 ▸ hd1) (by simp [Float64Val.IsFin])
  rcases e290_bounds M with ⟨e290, he290, he290_eq, _, _, he290_pos, he290_le1⟩
  have h16u_eq := toFloat_sixteen_u M

  have h_abs_nn := abs_nonneg_ne_negInf
  have h_n12_nn : (∀ x hx, v.n12 = .finite x hx → 0 ≤ x) ∧ v.n12 ≠ .negInf :=
    add_rn_nonneg_ne_negInf M (h_abs_nn e12.1).1 (h_abs_nn e12.1).2 (h_abs_nn e12.2).1 (h_abs_nn e12.2).2
  have h_n13_nn : (∀ x hx, v.n13 = .finite x hx → 0 ≤ x) ∧ v.n13 ≠ .negInf :=
    add_rn_nonneg_ne_negInf M (h_abs_nn e13.1).1 (h_abs_nn e13.1).2 (h_abs_nn e13.2).1 (h_abs_nn e13.2).2
  have h_n23_nn : (∀ x hx, v.n23 = .finite x hx → 0 ≤ x) ∧ v.n23 ≠ .negInf :=
    add_rn_nonneg_ne_negInf M (h_abs_nn e23.1).1 (h_abs_nn e23.1).2 (h_abs_nn e23.2).1 (h_abs_nn e23.2).2
  have h_two_nn : (∀ x hx, float64Two = .finite x hx → 0 ≤ x) ∧ float64Two ≠ .negInf :=
    ⟨fun x hx h => by simp [float64Two] at h; linarith, by simp [float64Two]⟩
  have h_dbl_nn := mul_rn_nonneg_ne_negInf M h_two_nn.1 h_two_nn.2 h_n12_nn.1 h_n12_nn.2
  have h_p2_nn := mul_rn_nonneg_ne_negInf M h_dbl_nn.1 h_dbl_nn.2 h_n13_nn.1 h_n13_nn.2
  have h_p3_nn := mul_rn_nonneg_ne_negInf M h_p2_nn.1 h_p2_nn.2 h_n23_nn.1 h_n23_nn.2
  have h_s1_nn := add_rn_nonneg_ne_negInf M (h_abs_nn v.d123).1 (h_abs_nn v.d123).2 h_p3_nn.1 h_p3_nn.2
  have h_s2_nn := add_rn_nonneg_ne_negInf M h_s1_nn.1 h_s1_nn.2 (h_abs_nn v.w1).1 (h_abs_nn v.w1).2
  have h_s3_nn := add_rn_nonneg_ne_negInf M h_s2_nn.1 h_s2_nn.2 (h_abs_nn v.w2).1 (h_abs_nn v.w2).2
  have h_sc_nn := add_rn_nonneg_ne_negInf M h_s3_nn.1 h_s3_nn.2 (h_abs_nn v.w3).1 (h_abs_nn v.w3).2
  have hflt3 : flt (M.fma_rn v.scale (.finite (16 * u) isFloat64_sixteen_u)
      (.finite e290 he290)) v.minor3 := by
    have h := hthree
    unfold HermitianValues.three at h
    simpa only [v, hermitianValues, h16u_eq, he290_eq] using h
  have hscale_fin : v.scale.IsFin :=
    fma_nonneg_pos_isFin_of_flt M h_sc_nn.1 h_sc_nn.2 (by have := u_pos; positivity)
      he290_pos hflt3
  have ⟨hs3_fin, hw3a_fin⟩ := add_rn_isFin_inv M hscale_fin
  have ⟨hs2_fin, hw2a_fin⟩ := add_rn_isFin_inv M hs3_fin
  have ⟨hs1_fin, hw1a_fin⟩ := add_rn_isFin_inv M hs2_fin
  have ⟨hd123a_fin, hprod3_fin⟩ := add_rn_isFin_inv M hs1_fin
  have hd123_fin : v.d123.IsFin := abs_isFin_inv hd123a_fin
  have hw1_fin : v.w1.IsFin := abs_isFin_inv hw1a_fin
  have hw2_fin : v.w2.IsFin := abs_isFin_inv hw2a_fin
  have hw3_fin : v.w3.IsFin := abs_isFin_inv hw3a_fin
  have hm23_fin : v.m23.IsFin := (mul_rn_isFin_inv M hw1_fin).2
  have hm13_fin : v.m13.IsFin := (mul_rn_isFin_inv M hw2_fin).2
  have ⟨hprod2_fin, hn23_fin⟩ := mul_rn_isFin_inv M hprod3_fin
  have ⟨hdbl_fin, hn13_fin⟩ := mul_rn_isFin_inv M hprod2_fin
  have hn12_fin : v.n12.IsFin := (mul_rn_isFin_inv M hdbl_fin).2

  set Y : ℝ := minorsSize d1 d2 d3 e12 e13 e23
  set h0 : ℝ := etaMin / 2
  have hh0_pos : 0 < h0 := by have := etaMin_pos; positivity
  have hd1_Y : |d1.val| ≤ Y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
  have hd2_Y : |d2.val| ≤ Y := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
  have hd3_Y : |d3.val| ≤ Y := le_trans (le_max_right _ _) (le_max_left _ _)
  have he12_Y : e12.norm1 ≤ Y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
  have he13_Y : e13.norm1 ≤ Y := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)
  have he23_Y : e23.norm1 ≤ Y := le_trans (le_max_right _ _) (le_max_right _ _)
  have hY_nn : 0 ≤ Y := le_trans (abs_nonneg d1.val) hd1_Y
  have habs_val : ∀ x : Float64Val, x.IsFin → x.abs.val = |x.val| := fun x hx => by
    cases x <;> simp_all [Float64Val.abs, Float64Val.val]

  have hd12_def : v.d12 = M.mul_rn d1 d2 := rfl
  have hd123_def : v.d123 = M.mul_rn v.d12 d3 := rfl
  have hdbl_def : v.dbl12 = M.mul_rn float64Two v.n12 := rfl
  have hp2_def : v.prod2 = M.mul_rn v.dbl12 v.n13 := rfl
  have hp3_def : v.prod3 = M.mul_rn v.prod2 v.n23 := rfl
  have h_d123_lo : (1 - u) ^ 2 * |d1.val * d2.val * d3.val| - Y * h0 - h0 ≤ |v.d123.val| := by
    have hd12_err_abs : |v.d12.val - d1.val * d2.val| ≤ u * |d1.val * d2.val| + h0 := by
      rw [hd12_def]; exact mul_rn_abs_err M hd1 hd2 hd12_fin
    have hd12_lo : (1 - u) * |d1.val * d2.val| - h0 ≤ |v.d12.val| := by
      have : |d1.val * d2.val| - |v.d12.val| ≤ |v.d12.val - d1.val * d2.val| := by
        rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
      linarith [hd12_err_abs]
    have hd123_err_abs : |v.d123.val - v.d12.val * d3.val| ≤ u * |v.d12.val * d3.val| + h0 := by
      rw [hd123_def]; exact mul_rn_abs_err M hd12_fin hd3 hd123_fin
    have hd123_lo : (1 - u) * |v.d12.val * d3.val| - h0 ≤ |v.d123.val| := by
      have : |v.d12.val * d3.val| - |v.d123.val| ≤ |v.d123.val - v.d12.val * d3.val| := by
        rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
      linarith [hd123_err_abs]
    rw [abs_mul] at hd123_lo ⊢
    have hmul := mul_le_mul_of_nonneg_right hd12_lo (abs_nonneg d3.val)
    have hmul2 := mul_le_mul_of_nonneg_left hmul one_sub_u_pos.le
    have hdist : (1 - u) * (((1 - u) * |d1.val * d2.val| - h0) * |d3.val|) =
        (1 - u) ^ 2 * (|d1.val * d2.val| * |d3.val|) - (1 - u) * |d3.val| * h0 := by ring
    have hYh : (1 - u) * |d3.val| * h0 ≤ Y * h0 := by
      have : (1 - u) * |d3.val| ≤ Y := le_trans (mul_le_of_le_one_left (abs_nonneg _) one_sub_u_le_one) hd3_Y
      exact mul_le_mul_of_nonneg_right this hh0_pos.le
    rw [abs_mul] at hmul2 ⊢
    linarith only [hd123_lo, hmul2, hdist, hYh]

  have hn12_def : v.n12 = modulusL1 M e12 := rfl
  have hn13_def : v.n13 = modulusL1 M e13 := rfl
  have hn23_def : v.n23 = modulusL1 M e23 := rfl
  have h_p3_lo : (1 - u) ^ 5 * (2 * e12.norm1 * e13.norm1 * e23.norm1) - Y * h0 - h0 ≤ v.prod3.val := by
    have hn12 : 0 ≤ v.n12.val ∧ (1 - u) * e12.norm1 ≤ v.n12.val ∧ v.n12.val ≤ (1 + u) * e12.norm1 := by
      rw [hn12_def]; exact norm1_le_mag M e12 he12 (by rwa [← hn12_def])
    have hn13 : 0 ≤ v.n13.val ∧ (1 - u) * e13.norm1 ≤ v.n13.val ∧ v.n13.val ≤ (1 + u) * e13.norm1 := by
      rw [hn13_def]; exact norm1_le_mag M e13 he13 (by rwa [← hn13_def])
    have hn23 : 0 ≤ v.n23.val ∧ (1 - u) * e23.norm1 ≤ v.n23.val ∧ v.n23.val ≤ (1 + u) * e23.norm1 := by
      rw [hn23_def]; exact norm1_le_mag M e23 he23 (by rwa [← hn23_def])
    have hdbl : v.dbl12.val = 2 * v.n12.val := by
      rw [hdbl_def]; exact dbl_exact M hn12_fin hdbl_fin
    have hdbl_nn : 0 ≤ v.dbl12.val := by rw [hdbl]; linarith [hn12.1]
    have hp2_nn : 0 ≤ v.prod2.val := by
      rw [hp2_def]; exact mul_rn_nonneg_of_nonneg M hdbl_fin hn13_fin hdbl_nn hn13.1 hprod2_fin
    have hp2_lo : (1 - u) * (v.dbl12.val * v.n13.val) - h0 ≤ v.prod2.val := by
      have hp2_err : |v.prod2.val - v.dbl12.val * v.n13.val| ≤ u * |v.dbl12.val * v.n13.val| + h0 := by
        rw [hp2_def]; exact mul_rn_abs_err M hdbl_fin hn13_fin hprod2_fin
      have := abs_le.mp hp2_err
      rw [abs_of_nonneg (mul_nonneg hdbl_nn hn13.1)] at this
      linarith
    have hp2_lo' : (1 - u) ^ 3 * (2 * e12.norm1 * e13.norm1) - h0 ≤ v.prod2.val := by
      have hm1 : (1 - u) * e12.norm1 * ((1 - u) * e13.norm1) ≤ v.n12.val * v.n13.val :=
        mul_le_mul hn12.2.1 hn13.2.1 (mul_nonneg one_sub_u_pos.le (add_nonneg (abs_nonneg _) (abs_nonneg _))) hn12.1
      rw [hdbl] at hp2_lo
      have hm2 := mul_le_mul_of_nonneg_left hm1 (show 0 ≤ 2 * (1 - u) by linarith [one_sub_u_pos])
      have hL : (1 - u) ^ 3 * (2 * e12.norm1 * e13.norm1) =
          2 * (1 - u) * ((1 - u) * e12.norm1 * ((1 - u) * e13.norm1)) := by ring
      have hR : 2 * (1 - u) * (v.n12.val * v.n13.val) =
          (1 - u) * (2 * v.n12.val * v.n13.val) := by ring
      linarith [hL, hR]
    have hp3_lo : (1 - u) * (v.prod2.val * v.n23.val) - h0 ≤ v.prod3.val := by
      have hp3_err : |v.prod3.val - v.prod2.val * v.n23.val| ≤ u * |v.prod2.val * v.n23.val| + h0 := by
        rw [hp3_def]; exact mul_rn_abs_err M hprod2_fin hn23_fin hprod3_fin
      have := abs_le.mp hp3_err
      rw [abs_of_nonneg (mul_nonneg hp2_nn hn23.1)] at this
      linarith
    have hmul := mul_le_mul_of_nonneg_right hp2_lo' hn23.1
    have hmul2 := mul_le_mul_of_nonneg_left hmul one_sub_u_pos.le
    have hdist : (1 - u) * (((1 - u) ^ 3 * (2 * e12.norm1 * e13.norm1) - h0) * v.n23.val) =
        (1 - u) * ((1 - u) ^ 3 * (2 * e12.norm1 * e13.norm1) * v.n23.val) - (1 - u) * v.n23.val * h0 := by ring
    have hterm : (1 - u) ^ 5 * (2 * e12.norm1 * e13.norm1 * e23.norm1) ≤
        (1 - u) * ((1 - u) ^ 3 * (2 * e12.norm1 * e13.norm1) * v.n23.val) := by
      have h0' : 0 ≤ (1 - u) ^ 4 * (2 * e12.norm1 * e13.norm1) := by
        have := one_sub_u_pos
        have : 0 ≤ e12.norm1 := add_nonneg (abs_nonneg _) (abs_nonneg _)
        have : 0 ≤ e13.norm1 := add_nonneg (abs_nonneg _) (abs_nonneg _)
        positivity
      have hm := mul_le_mul_of_nonneg_left hn23.2.1 h0'
      have hL : (1 - u) ^ 5 * (2 * e12.norm1 * e13.norm1 * e23.norm1) =
          (1 - u) ^ 4 * (2 * e12.norm1 * e13.norm1) * ((1 - u) * e23.norm1) := by ring
      have hR : (1 - u) * ((1 - u) ^ 3 * (2 * e12.norm1 * e13.norm1) * v.n23.val) =
          (1 - u) ^ 4 * (2 * e12.norm1 * e13.norm1) * v.n23.val := by ring
      linarith [hL, hR]
    have hYh : (1 - u) * v.n23.val * h0 ≤ Y * h0 := by
      have h1 : (1 - u) * v.n23.val ≤ (1 - u) * ((1 + u) * e23.norm1) :=
        mul_le_mul_of_nonneg_left hn23.2.2 one_sub_u_pos.le
      have h2 : (1 - u) * (1 + u) ≤ 1 := by
        have hsq : (1 - u) * (1 + u) = 1 - u ^ 2 := by ring
        linarith only [hsq, sq_nonneg u]
      have h3 : 0 ≤ e23.norm1 := add_nonneg (abs_nonneg _) (abs_nonneg _)
      have h4 : (1 - u) * ((1 + u) * e23.norm1) ≤ Y := by
        have hm := mul_le_mul_of_nonneg_right h2 h3
        have hA : (1 - u) * ((1 + u) * e23.norm1) = (1 - u) * (1 + u) * e23.norm1 := by ring
        linarith only [hm, hA, he23_Y]
      exact mul_le_mul_of_nonneg_right (le_trans h1 h4) hh0_pos.le
    linarith only [hp3_lo, hmul2, hdist, hterm, hYh]

  have hw_lo : ∀ (dk : Float64Val) (eij : CF),
      dk.IsFin → eij.IsFin → |dk.val| ≤ Y →
      let mij := M.add_rn (M.mul_rn eij.1 eij.1) (M.mul_rn eij.2 eij.2)
      let wk := M.mul_rn dk mij
      mij.IsFin → wk.IsFin →
      (1 - u) ^ 3 * (|dk.val| * ‖eij.val‖ ^ 2) - 2 * Y * h0 - h0 ≤ |wk.val| := by
    intro dk eij hdk heij hdkY mij wk hmij hwk
    have hmb := sq_sum_bounds M eij heij hmij
    have hmb_nn : 0 ≤ mij.val := hmb.1
    have hmb_lo : (1 - u) ^ 2 * ‖eij.val‖ ^ 2 - 2 * (1 - u) * h0 ≤ mij.val := hmb.2.1
    have hwk_err : (1 - u) * |dk.val * mij.val| - h0 ≤ |wk.val| := by
      have herr : |wk.val - dk.val * mij.val| ≤ u * |dk.val * mij.val| + h0 :=
        mul_rn_abs_err M hdk hmij hwk
      have htri : |dk.val * mij.val| - |wk.val| ≤ |wk.val - dk.val * mij.val| := by
        rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
      linarith only [herr, htri]
    rw [abs_mul, abs_of_nonneg hmb_nn] at hwk_err
    have h1 := mul_le_mul_of_nonneg_left hmb_lo (abs_nonneg dk.val)
    have h2 := mul_le_mul_of_nonneg_left h1 one_sub_u_pos.le
    have hdist : (1 - u) * (|dk.val| * ((1 - u) ^ 2 * ‖eij.val‖ ^ 2 - 2 * (1 - u) * h0)) =
        (1 - u) ^ 3 * (|dk.val| * ‖eij.val‖ ^ 2) - 2 * (1 - u) ^ 2 * |dk.val| * h0 := by ring
    have hYh : 2 * (1 - u) ^ 2 * |dk.val| * h0 ≤ 2 * Y * h0 := by
      have hc : (1 - u) ^ 2 ≤ 1 := pow_le_one₀ one_sub_u_pos.le one_sub_u_le_one
      have h3 : (1 - u) ^ 2 * |dk.val| ≤ Y := le_trans (mul_le_of_le_one_left (abs_nonneg _) hc) hdkY
      linarith only [mul_le_mul_of_nonneg_right h3 hh0_pos.le]
    linarith only [hwk_err, h2, hdist, hYh]
  have h_w1_lo := hw_lo d1 e23 hd1 he23 hd1_Y hm23_fin hw1_fin
  have h_w2_lo := hw_lo d2 e13 hd2 he13 hd2_Y hm13_fin hw2_fin
  have h_w3_lo := hw_lo d3 e12 hd3 he12 hd3_Y hm12_fin hw3_fin
  change _ ≤ |v.w1.val| at h_w1_lo
  change _ ≤ |v.w2.val| at h_w2_lo
  change _ ≤ |v.w3.val| at h_w3_lo

  have hd123a_fin' : v.d123.abs.IsFin := hd123a_fin
  have hprod3_fin' : v.prod3.IsFin := hprod3_fin
  have hw1a_fin' : v.w1.abs.IsFin := hw1a_fin
  have hw2a_fin' : v.w2.abs.IsFin := hw2a_fin
  have hw3a_fin' : v.w3.abs.IsFin := hw3a_fin
  have hs1_fin' : (M.add_rn v.d123.abs v.prod3).IsFin := hs1_fin
  have hs2_fin' : (M.add_rn (M.add_rn v.d123.abs v.prod3) v.w1.abs).IsFin := hs2_fin
  have hs3_fin' : (M.add_rn (M.add_rn (M.add_rn v.d123.abs v.prod3) v.w1.abs) v.w2.abs).IsFin := hs3_fin
  have hsc_fin' : (M.add_rn (M.add_rn (M.add_rn (M.add_rn v.d123.abs v.prod3) v.w1.abs) v.w2.abs) v.w3.abs).IsFin := hscale_fin
  have h_p3_nn' : 0 ≤ v.prod3.val := by
    cases h : v.prod3 with
    | finite pv hpv => exact h_p3_nn.1 pv hpv h
    | _ => exact absurd (h ▸ hprod3_fin') (by simp [Float64Val.IsFin])
  have hs1 := add_rn_nonneg_bounds M hd123a_fin' hprod3_fin'
    (by rw [habs_val v.d123 hd123_fin]; exact abs_nonneg _) h_p3_nn' hs1_fin'
  have hs2 := add_rn_nonneg_bounds M hs1_fin' hw1a_fin' hs1.1
    (by rw [habs_val v.w1 hw1_fin]; exact abs_nonneg _) hs2_fin'
  have hs3 := add_rn_nonneg_bounds M hs2_fin' hw2a_fin' hs2.1
    (by rw [habs_val v.w2 hw2_fin]; exact abs_nonneg _) hs3_fin'
  have hsc := add_rn_nonneg_bounds M hs3_fin' hw3a_fin' hs3.1
    (by rw [habs_val v.w3 hw3_fin]; exact abs_nonneg _) hsc_fin'
  rw [habs_val v.d123 hd123_fin] at hs1
  rw [habs_val v.w1 hw1_fin] at hs2
  rw [habs_val v.w2 hw2_fin] at hs3
  rw [habs_val v.w3 hw3_fin] at hsc
  have hsc_nn' : 0 ≤ v.scale.val := hsc.1
  have hscale_lo_raw :
      (1 - u) ^ 4 * (|v.d123.val| + v.prod3.val) +
      (1 - u) ^ 3 * |v.w1.val| +
      (1 - u) ^ 2 * |v.w2.val| +
      (1 - u) * |v.w3.val| ≤ v.scale.val := by
    have h1 := mul_le_mul_of_nonneg_left hs1.2.1 (pow_nonneg one_sub_u_pos.le 3)
    have h2 := mul_le_mul_of_nonneg_left hs2.2.1 (pow_nonneg one_sub_u_pos.le 2)
    have h3 := mul_le_mul_of_nonneg_left hs3.2.1 one_sub_u_pos.le
    have hsc_lo := hsc.2.1
    change _ ≤ v.scale.val at hsc_lo
    have hd1 : (1 - u) ^ 3 * ((1 - u) * (|v.d123.val| + v.prod3.val)) =
        (1 - u) ^ 4 * (|v.d123.val| + v.prod3.val) := by ring
    have hd2 : (1 - u) ^ 2 * ((1 - u) * ((M.add_rn v.d123.abs v.prod3).val + |v.w1.val|)) =
        (1 - u) ^ 3 * (M.add_rn v.d123.abs v.prod3).val + (1 - u) ^ 3 * |v.w1.val| := by ring
    have hd3 : (1 - u) * ((1 - u) * ((M.add_rn (M.add_rn v.d123.abs v.prod3) v.w1.abs).val + |v.w2.val|)) =
        (1 - u) ^ 2 * (M.add_rn (M.add_rn v.d123.abs v.prod3) v.w1.abs).val + (1 - u) ^ 2 * |v.w2.val| := by ring
    have hd4 : (1 - u) * ((M.add_rn (M.add_rn (M.add_rn v.d123.abs v.prod3) v.w1.abs) v.w2.abs).val + |v.w3.val|) =
        (1 - u) * (M.add_rn (M.add_rn (M.add_rn v.d123.abs v.prod3) v.w1.abs) v.w2.abs).val + (1 - u) * |v.w3.val| := by ring
    linarith only [h1, h2, h3, hsc_lo, hd1, hd2, hd3, hd4]
  have hscale_lo :
      minorsScale d1 d2 d3 e12 e13 e23 * (1 - 9 * u) - 12 * h0 * (Y + 1) ≤ v.scale.val := by
    unfold minorsScale
    have hn12_nn : 0 ≤ e12.norm1 := add_nonneg (abs_nonneg _) (abs_nonneg _)
    have hn13_nn : 0 ≤ e13.norm1 := add_nonneg (abs_nonneg _) (abs_nonneg _)
    have hn23_nn : 0 ≤ e23.norm1 := add_nonneg (abs_nonneg _) (abs_nonneg _)
    have hb0 : 0 ≤ 2 * e12.norm1 * e13.norm1 * e23.norm1 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hn12_nn) hn13_nn) hn23_nn
    exact scale_combine_lo (abs_nonneg _) hb0
      (mul_nonneg (abs_nonneg _) (sq_nonneg _))
      (mul_nonneg (abs_nonneg _) (sq_nonneg _))
      (mul_nonneg (abs_nonneg _) (sq_nonneg _))
      hY_nn hh0_pos.le h_d123_lo h_p3_lo h_w1_lo h_w2_lo h_w3_lo hscale_lo_raw

  have ht3_def : v.t3 = M.fma_rn v.scale (.finite (16 * u) isFloat64_sixteen_u) (.finite e290 he290) := by
    dsimp only [v, hermitianValues]
    rw [h16u_eq, he290_eq]
  have ht3_lo : (16 * u * v.scale.val + (toFloat M (1 / 10 ^ 290)).val) * (1 - 2 * u) - etaMin / 2 ≤
      v.t3.val := by
    cases hsc_eq : v.scale with
    | finite sv hsv =>
      have hsc_nn : 0 ≤ sv := by simpa [hsc_eq, Float64Val.val] using hsc_nn'
      have ht3_info := fma_fin_of_small M (hs := hsv) (hc := isFloat64_sixteen_u) (he := he290)
        hsc_nn (by have := u_pos; positivity) le_rfl he290_pos he290_le1
      have ht3_val : v.t3.val = M.rn (sv * (16 * u) + e290) := by
        rw [ht3_def, hsc_eq]
        exact ht3_info.2
      rw [ht3_val, he290_eq]
      simp only [Float64Val.val]
      have harg_nn : 0 ≤ sv * (16 * u) + e290 := by have := u_pos; positivity
      have hr := rn_lower_nonneg M (x := sv * (16 * u) + e290) harg_nn
      have hdiff : (1 - u) * (sv * (16 * u) + e290) - (16 * u * sv + e290) * (1 - 2 * u) =
          u * (sv * (16 * u) + e290) := by ring
      linarith only [hr, hdiff, mul_nonneg u_pos.le harg_nn]
    | _ => exact absurd (hsc_eq ▸ hscale_fin) (by simp [Float64Val.IsFin])
  exact ⟨hscale_fin, hd123_fin, hw1_fin, hw2_fin, hw3_fin, hm13_fin, hm23_fin, hprod3_fin,
    hscale_lo, ht3_lo⟩

private lemma mul_fin_right_of_ne_zero (M : ArithModel) {a b : Float64Val}
    {av : ℝ} {hav : IsFloat64 av} (ha : a = .finite av hav) (hne : av ≠ 0)
    (hres : (M.mul_rn a b).IsFin) : b.IsFin := by
  subst ha
  rw [M.mul_rn_eq] at hres
  cases b with
  | finite _ _ => trivial
  | posInf => simp [ieeeMul, hne] at hres; split_ifs at hres <;> simp [Float64Val.IsFin] at hres
  | negInf => simp [ieeeMul, hne] at hres; split_ifs at hres <;> simp [Float64Val.IsFin] at hres
  | nan => simp [ieeeMul, Float64Val.IsFin] at hres

private lemma part_c (M : ArithModel) (d1 d2 d3 : Float64Val) (e12 e13 e23 : CF)
    (h : HermitianPositive M d1 d2 d3 e12 e13 e23) :
    d1.IsFin ∧ d2.IsFin ∧ d3.IsFin ∧ e12.IsFin ∧ e13.IsFin ∧ e23.IsFin := by
  rcases h with ⟨hpos, htwo, hthree⟩
  set v := hermitianValues M d1 d2 d3 e12 e13 e23

  rcases e290_bounds M with ⟨e290, he290, he290_eq, _, _, he290_pos, _⟩
  have h5u_eq := toFloat_five_u M
  have h16u_eq := toFloat_sixteen_u M
  have hsq12x_nn := sq_nonneg_ne_negInf M e12.1
  have hsq12y_nn := sq_nonneg_ne_negInf M e12.2
  have hm12_nn := add_rn_nonneg_ne_negInf M hsq12x_nn.1 hsq12x_nn.2 hsq12y_nn.1 hsq12y_nn.2
  have hd12a_nn := abs_nonneg_ne_negInf v.d12
  have hsize2_nn := add_rn_nonneg_ne_negInf M hd12a_nn.1 hd12a_nn.2 hm12_nn.1 hm12_nn.2
  have hflt2 : flt (M.fma_rn v.size2 (.finite (5 * u) isFloat64_five_u)
      (.finite e290 he290)) v.minor2 := by
    have h := htwo
    unfold HermitianValues.two at h
    simpa only [v, hermitianValues, h5u_eq, he290_eq] using h
  have hsize2_fin : v.size2.IsFin :=
    fma_nonneg_pos_isFin_of_flt M hsize2_nn.1 hsize2_nn.2 (by have := u_pos; positivity)
      he290_pos hflt2
  have ⟨hd12a_fin, hm12_fin⟩ := add_rn_isFin_inv M hsize2_fin
  have hm12_def : v.m12 = M.add_rn (M.mul_rn e12.1 e12.1) (M.mul_rn e12.2 e12.2) := rfl
  rw [← hm12_def] at hm12_fin
  have hd12_fin : v.d12.IsFin := abs_isFin_inv hd12a_fin
  have ⟨hd1_fin, hd2_fin⟩ := mul_rn_isFin_inv M hd12_fin
  cases hd1_eq : d1 with
  | posInf => exact absurd (hd1_eq ▸ hd1_fin) (by simp [Float64Val.IsFin])
  | negInf => exact absurd (hd1_eq ▸ hd1_fin) (by simp [Float64Val.IsFin])
  | nan => exact absurd (hd1_eq ▸ hd1_fin) (by simp [Float64Val.IsFin])
  | finite d1v hd1v =>
  have hd1_pos : 0 < d1v := by simpa [hd1_eq, flt, float64Zero] using hpos
  have ⟨hsq12x_fin, hsq12y_fin⟩ := add_rn_isFin_inv M (hm12_def ▸ hm12_fin)
  have he12_fin : e12.IsFin :=
    ⟨(mul_rn_isFin_inv M hsq12x_fin).1, (mul_rn_isFin_inv M hsq12y_fin).1⟩

  have htwo_dummy : (hermitianValues M d1 d2 float64Zero e12 (float64Zero, float64Zero)
      (float64Zero, float64Zero)).two := by
    simpa [HermitianValues.two, hermitianValues, v] using htwo
  have ha := part_a M d1 d2 float64Zero e12 (float64Zero, float64Zero) (float64Zero, float64Zero)
    (by rw [hd1_eq]; trivial) hd2_fin trivial he12_fin ⟨trivial, trivial⟩ ⟨trivial, trivial⟩
    hpos htwo_dummy
  have hd2_pos : 0 < d2.val := ha.2.2.2.2.2.2
  have hm12_nn_val : 0 ≤ v.m12.val := by
    cases h : v.m12 with
    | finite mv hmv => exact hm12_nn.1 mv hmv h
    | _ => exact absurd (h ▸ hm12_fin) (by simp [Float64Val.IsFin])
  have hd12_pos : 0 < v.d12.val := by
    have hdm : (49 / 10 : ℝ) * u * (|v.d12.val| + v.m12.val) + (99 / 100 : ℝ) / 10 ^ 290 ≤
        v.d12.val - v.m12.val := by
      simpa [hermitianValues, v] using ha.2.2.2.1
    have h1 : 0 ≤ (49 / 10 : ℝ) * u * (|v.d12.val| + v.m12.val) := by
      have := u_pos; have := abs_nonneg v.d12.val; positivity
    have h2 : (0 : ℝ) < (99 / 100 : ℝ) / 10 ^ 290 := div_pos (by norm_num) (pow_pos (by norm_num) 290)
    linarith

  have h_abs_nn := abs_nonneg_ne_negInf
  have h_n12_nn := add_rn_nonneg_ne_negInf M (h_abs_nn e12.1).1 (h_abs_nn e12.1).2 (h_abs_nn e12.2).1 (h_abs_nn e12.2).2
  have h_n13_nn := add_rn_nonneg_ne_negInf M (h_abs_nn e13.1).1 (h_abs_nn e13.1).2 (h_abs_nn e13.2).1 (h_abs_nn e13.2).2
  have h_n23_nn := add_rn_nonneg_ne_negInf M (h_abs_nn e23.1).1 (h_abs_nn e23.1).2 (h_abs_nn e23.2).1 (h_abs_nn e23.2).2
  have h_two_nn : (∀ x hx, float64Two = .finite x hx → 0 ≤ x) ∧ float64Two ≠ .negInf :=
    ⟨fun x hx h => by simp [float64Two] at h; linarith, by simp [float64Two]⟩
  have h_dbl_nn := mul_rn_nonneg_ne_negInf M h_two_nn.1 h_two_nn.2 h_n12_nn.1 h_n12_nn.2
  have h_p2_nn := mul_rn_nonneg_ne_negInf M h_dbl_nn.1 h_dbl_nn.2 h_n13_nn.1 h_n13_nn.2
  have h_p3_nn := mul_rn_nonneg_ne_negInf M h_p2_nn.1 h_p2_nn.2 h_n23_nn.1 h_n23_nn.2
  have h_s1_nn := add_rn_nonneg_ne_negInf M (h_abs_nn v.d123).1 (h_abs_nn v.d123).2 h_p3_nn.1 h_p3_nn.2
  have h_s2_nn := add_rn_nonneg_ne_negInf M h_s1_nn.1 h_s1_nn.2 (h_abs_nn v.w1).1 (h_abs_nn v.w1).2
  have h_s3_nn := add_rn_nonneg_ne_negInf M h_s2_nn.1 h_s2_nn.2 (h_abs_nn v.w2).1 (h_abs_nn v.w2).2
  have h_sc_nn := add_rn_nonneg_ne_negInf M h_s3_nn.1 h_s3_nn.2 (h_abs_nn v.w3).1 (h_abs_nn v.w3).2
  have hflt3 : flt (M.fma_rn v.scale (.finite (16 * u) isFloat64_sixteen_u)
      (.finite e290 he290)) v.minor3 := by
    have h := hthree
    unfold HermitianValues.three at h
    simpa only [v, hermitianValues, h16u_eq, he290_eq] using h
  have hscale_fin : v.scale.IsFin :=
    fma_nonneg_pos_isFin_of_flt M h_sc_nn.1 h_sc_nn.2 (by have := u_pos; positivity)
      he290_pos hflt3
  have ⟨hs3_fin, _⟩ := add_rn_isFin_inv M hscale_fin
  have ⟨hs2_fin, hw2a_fin⟩ := add_rn_isFin_inv M hs3_fin
  have ⟨hs1_fin, hw1a_fin⟩ := add_rn_isFin_inv M hs2_fin
  have ⟨hd123a_fin, _⟩ := add_rn_isFin_inv M hs1_fin
  have hd123_fin : v.d123.IsFin := abs_isFin_inv hd123a_fin
  have hw1_fin : v.w1.IsFin := abs_isFin_inv hw1a_fin
  have hw2_fin : v.w2.IsFin := abs_isFin_inv hw2a_fin
  have hd3_fin : d3.IsFin := by
    cases hd12_eq : v.d12 with
    | finite d12v hd12v =>
      have hne : d12v ≠ 0 := by
        rw [hd12_eq, Float64Val.val] at hd12_pos; exact ne_of_gt hd12_pos
      exact mul_fin_right_of_ne_zero M hd12_eq hne hd123_fin
    | _ => exact absurd (hd12_eq ▸ hd12_fin) (by simp [Float64Val.IsFin])
  have hm23_fin : v.m23.IsFin := mul_fin_right_of_ne_zero M hd1_eq (ne_of_gt hd1_pos) hw1_fin
  have hm13_fin : v.m13.IsFin := by
    cases hd2_eq : d2 with
    | finite d2v hd2v =>
      have hne : d2v ≠ 0 := by
        rw [hd2_eq, Float64Val.val] at hd2_pos; exact ne_of_gt hd2_pos
      exact mul_fin_right_of_ne_zero M hd2_eq hne hw2_fin
    | _ => exact absurd (hd2_eq ▸ hd2_fin) (by simp [Float64Val.IsFin])
  have ⟨hsq13x_fin, hsq13y_fin⟩ := add_rn_isFin_inv M hm13_fin
  have ⟨hsq23x_fin, hsq23y_fin⟩ := add_rn_isFin_inv M hm23_fin
  have he13_fin : e13.IsFin :=
    ⟨(mul_rn_isFin_inv M hsq13x_fin).1, (mul_rn_isFin_inv M hsq13y_fin).1⟩
  have he23_fin : e23.IsFin :=
    ⟨(mul_rn_isFin_inv M hsq23x_fin).1, (mul_rn_isFin_inv M hsq23y_fin).1⟩
  exact ⟨trivial, hd2_fin, hd3_fin, he12_fin, he13_fin, he23_fin⟩

end Rnd245Main

theorem rnd_245 : RND_245 :=
  ⟨Rnd245Main.part_a, Rnd245Main.part_b, Rnd245Main.part_c⟩

end NSOrbit
