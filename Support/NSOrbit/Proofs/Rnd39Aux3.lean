import Mathlib
import NSOrbit.Statements.Rnd1bA
import NSOrbit.Proofs.Rnd01Main
import NSOrbit.Proofs.Rnd03Main
import NSOrbit.Proofs.Rnd39Aux1

open scoped Classical
open NSOrbit NSOrbit.Rnd1b NSOrbit.Rnd39Aux1

namespace NSOrbit.Rnd39Aux3

private lemma etaMin_le_delta : etaMin ≤ (2 : ℝ) ^ (-1019 : ℤ) :=
  zpow_le_zpow_right₀ (by norm_num) (by norm_num)

private lemma two_delta_le_pow1000 : 2 * (2 : ℝ) ^ (-1019 : ℤ) ≤ (2 : ℝ) ^ (-1000 : ℤ) := by
  have h1 : (2 : ℝ) * (2 : ℝ) ^ (-1019 : ℤ) = (2 : ℝ) ^ (-1018 : ℤ) := by
    calc (2 : ℝ) * (2 : ℝ) ^ (-1019 : ℤ)
        = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (-1019 : ℤ) := by norm_num
      _ = (2 : ℝ) ^ (-1018 : ℤ) := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  rw [h1]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

private lemma roundRNVal_neg (M : ArithModel) (x : ℝ) :
    roundRNVal M.rn M.rn_mem (-x) = (roundRNVal M.rn M.rn_mem x).neg := by
  have hodd : M.rn (-x) = -M.rn x := (rnd_01 M).1.2.1 x
  have hzero : M.rn 0 = 0 := (rnd_01 M).1.2.2.1 0 isFloat64Unbounded_zero
  unfold roundRNVal
  by_cases h : |M.rn x| ≤ omegaMax
  · have h' : |M.rn (-x)| ≤ omegaMax := by rw [hodd, abs_neg]; exact h
    simp only [dif_pos h, dif_pos h', Float64Val.neg]; simp [hodd]
  · have h' : ¬ |M.rn (-x)| ≤ omegaMax := by rw [hodd, abs_neg]; exact h
    have hx_ne : x ≠ 0 := fun hx0 => h (by rw [hx0, hzero, abs_zero]; exact isFloat64_zero.2 |> fun _ => by unfold omegaMax; exact sub_nonneg.mpr (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
    simp only [dif_neg h, dif_neg h', Float64Val.neg]
    rcases lt_or_gt_of_ne hx_ne with hx_lt | hx_gt
    · simp [not_lt.mpr hx_lt.le, (by linarith : 0 < -x)]
    · simp [hx_gt, (by linarith : ¬ 0 < -x)]

private lemma mul_rn_neg_fin (M : ArithModel) (a : Float64Val) (v : ℝ)
    (hv : IsFloat64 v) (hvn : IsFloat64 (-v)) :
    M.mul_rn a (.finite (-v) hvn) = (M.mul_rn a (.finite v hv)).neg := by
  rw [M.mul_rn_eq, M.mul_rn_eq]
  cases a with
  | finite x _ => simp only [ieeeMul]; rw [show x * -v = -(x * v) by ring, roundRNVal_neg]
  | posInf =>
    simp only [ieeeMul, Float64Val.neg]
    by_cases hv0 : v = 0
    · simp [hv0]
    · rcases lt_or_gt_of_ne hv0 with h | h
      · have h1 : ¬(0 : ℝ) < v := not_lt.mpr h.le
        have h2 : (0 : ℝ) < -v := neg_pos.mpr h
        simp [hv0, h1, h2]
      · have h1 : ¬(0 : ℝ) < -v := not_lt.mpr (by linarith)
        simp [hv0, h, h1]
  | negInf =>
    simp only [ieeeMul, Float64Val.neg]
    by_cases hv0 : v = 0
    · simp [hv0]
    · rcases lt_or_gt_of_ne hv0 with h | h
      · have h1 : ¬(0 : ℝ) < v := not_lt.mpr h.le
        have h2 : (0 : ℝ) < -v := neg_pos.mpr h
        simp [hv0, h1, h2]
      · have h1 : ¬(0 : ℝ) < -v := not_lt.mpr (by linarith)
        simp [hv0, h, h1]
  | nan => simp [ieeeMul, Float64Val.neg]

private lemma scaledLowPart_neg_fin (M : ArithModel) (keepLow : Bool) (h lo : Float64Val)
    (v : ℝ) (hv : IsFloat64 v) (hvn : IsFloat64 (-v)) :
    scaledLowPart M keepLow h.neg lo (.finite (-v) hvn) =
      (scaledLowPart M keepLow h lo (.finite v hv)).neg := by
  have habs_neg : h.neg.abs = h.abs := by cases h <;> simp [Float64Val.neg, Float64Val.abs]
  unfold scaledLowPart; rw [habs_neg]
  split_ifs <;> first | exact mul_rn_neg_fin M lo v hv hvn | simp [float64Zero, Float64Val.neg]

private lemma abs_neg_float64 (v : ℝ) (hv : IsFloat64 v) (hvn : IsFloat64 (-v)) :
    (Float64Val.finite (-v) hvn).abs = (Float64Val.finite v hv).abs := by
  simp only [Float64Val.abs, abs_neg]

private lemma rn_zpow_err_le_half_eta (M : ArithModel) {a : ℝ} (ha : IsFloat64Unbounded a) (j : ℤ) :
    |M.rn (a * (2 : ℝ) ^ j) - a * (2 : ℝ) ^ j| ≤ etaMin / 2 := by
  by_cases hbig : (2 : ℝ) ^ (-1022 : ℤ) ≤ |a * (2 : ℝ) ^ j|
  · rw [(rnd_03 M a j ha (Or.inr hbig)).2, sub_self, abs_zero]; linarith [etaMin_pos]
  · have hlt := not_le.mp hbig
    have hbound := ((rnd_01 M).2.2.2.1 (a * (2 : ℝ) ^ j)).2
    refine hbound.trans (max_le ?_ le_rfl)
    have h1 : u * (2 : ℝ) ^ (-1022 : ℤ) = etaMin / 2 := by
      unfold u etaMin
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
          show (2 : ℝ) ^ (-1074 : ℤ) / 2 = (2 : ℝ) ^ (-1074 : ℤ) * (2 : ℝ) ^ (-1 : ℤ) by
            rw [zpow_neg_one, div_eq_mul_inv], ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num
    nlinarith [u_pos]

private lemma roundRUVal_fin_ge (M : ArithModel) {x r' : ℝ} {hr' : IsFloat64 r'}
    (hx : 0 ≤ x) (h : roundRUVal M.ru M.ru_mem x = .finite r' hr') : x ≤ r' := by
  unfold roundRUVal at h
  split_ifs at h with h1 h2
  · cases h; exact M.ru_ge x
  · exfalso
    have hle := M.ru_least x omegaMax RoundingBallsAux.isFloat64_omegaMax.1 (le_of_not_gt h2)
    rw [abs_of_nonneg (le_trans hx (M.ru_ge x))] at h1; exact h1 hle

private lemma abs_rn_eta_spec' (M : ArithModel) {x : ℝ}
    (herr : |M.rn x - x| ≤ etaMin / 2) (hne : M.rn x ≠ 0) :
    ∃ m' : ℤ, |M.rn x| = (m' : ℝ) * etaMin ∧ 1 ≤ m' ∧
      (m' : ℝ) - 1 / 2 ≤ |x| / etaMin ∧ (m' = 1 → (1 : ℝ) / 2 < |x| / etaMin) := by
  obtain ⟨m1, hm1⟩ := isFloat64Unbounded_int_mul_eta (M.rn_mem x)
  let m' : ℤ := |m1|
  have hmeq : |M.rn x| = (m' : ℝ) * etaMin := by
    rw [hm1, abs_mul, abs_of_pos etaMin_pos]; simp [m']
  have hm'_ge : 1 ≤ m' := by
    have : 0 < (m' : ℝ) * etaMin := by rw [← hmeq]; exact abs_pos.mpr hne
    have : (0 : ℝ) < (m' : ℝ) := by nlinarith [etaMin_pos]
    have : (0 : ℤ) < m' := by exact_mod_cast this
    omega
  have hdiff : |(|M.rn x| - |x|)| ≤ etaMin / 2 := (abs_abs_sub_abs_le_abs_sub _ _).trans herr
  have hlo : (m' : ℝ) - 1 / 2 ≤ |x| / etaMin := by
    have := (abs_le.mp hdiff).2; rw [hmeq] at this
    exact (le_div_iff₀ etaMin_pos).mpr (by linarith)
  refine ⟨m', hmeq, hm'_ge, hlo, fun hm1' => ?_⟩
  rcases lt_or_eq_of_le (by rwa [hm1', Int.cast_one, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hlo) with hlt | heq
  · exact hlt
  · exfalso
    have habs_half : |x| = etaMin / 2 := by
      have : |x| / etaMin = 1 / 2 := heq.symm
      field_simp [etaMin_pos.ne'] at this; linarith
    rcases le_or_gt 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0] at habs_half; exact hne (by rw [habs_half, rn_half_eta_eq_zero M])
    · rw [abs_of_neg hx0] at habs_half
      exact hne (by rw [show x = -(etaMin / 2) by linarith, (rnd_01 M).1.2.1, rn_half_eta_eq_zero M, neg_zero])

private def partErr (hc lc : Float64Val) (xc : ℝ) : ℝ :=
  match hc, lc with
  | .finite h _, .finite l _ => |xc - h - l|
  | _, _ => 0

private lemma partErr_nonneg (hc lc : Float64Val) (xc : ℝ) : 0 ≤ partErr hc lc xc := by
  cases hc <;> cases lc <;> simp [partErr]

private lemma partErr_sq_eq (hc lc : Float64Val) (xc : ℝ) :
    partErrSq hc lc xc = (partErr hc lc xc) ^ 2 := by
  cases hc <;> cases lc <;> simp [partErrSq, partErr, sq_abs]

private lemma wide_scale2_shift_neg (M : ArithModel) (j : ℤ)
    (h l _r dl r' : ℝ) (hh : IsFloat64 h) (_hl : IsFloat64 l) (hr' : IsFloat64 r') (hr'_nn : 0 ≤ r')
    (hfin : |M.rn (h * (2 : ℝ) ^ j)| ≤ omegaMax) (hl_fin : |M.rn (l * (2 : ℝ) ^ j)| ≤ omegaMax)
    (h1000_le_r' : (2 : ℝ) ^ (-1000 : ℤ) ≤ r')
    (m' g m M0 : ℤ) (hm'_ge : 1 ≤ m')
    (hl'_eta : |M.rn (l * (2 : ℝ) ^ j)| = (m' : ℝ) * etaMin)
    (hm'_sub_le : (m' : ℝ) - 1 / 2 ≤ |l * (2 : ℝ) ^ j| / etaMin)
    (hm1_strict : m' = 1 → 1 / 2 < |l * (2 : ℝ) ^ j| / etaMin)
    (hM0_eq : |h| = (M0 : ℝ) * (2 : ℝ) ^ g * etaMin)
    (hm0_eq : |l| = (m : ℝ) * (2 : ℝ) ^ g * etaMin)
    (hM0_ge : max (2 * m - 2) 1 * (2 : ℤ) ^ 52 + 1 ≤ M0)
    (hgj : ¬ 0 ≤ g + j) :
    WideSizeCond (M.rn (h * (2 : ℝ) ^ j)) (M.rn (l * (2 : ℝ) ^ j)) r' (dl * (2 : ℝ) ^ j) := by
  have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos (by norm_num) j
  set h' := M.rn (h * (2 : ℝ) ^ j) with hh'_def
  set k : ℤ := -(g + j)
  have hk_pos : 1 ≤ k := by omega
  have h2mk_pos : (0 : ℝ) < (2 : ℝ) ^ (-k) := zpow_pos (by norm_num) (-k)
  have hz_eq : |l * (2 : ℝ) ^ j| / etaMin = (m : ℝ) * (2 : ℝ) ^ (-k) := by
    rw [abs_mul, abs_of_pos h2j_pos, hm0_eq,
        show (m : ℝ) * (2 : ℝ) ^ g * etaMin * (2 : ℝ) ^ j = (m : ℝ) * ((2 : ℝ) ^ g * (2 : ℝ) ^ j) * etaMin by ring,
        mul_div_cancel_right₀ _ etaMin_pos.ne', ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 2; omega
  have hZ_eq : |h * (2 : ℝ) ^ j| / etaMin = (M0 : ℝ) * (2 : ℝ) ^ (-k) := by
    rw [abs_mul, abs_of_pos h2j_pos, hM0_eq,
        show (M0 : ℝ) * (2 : ℝ) ^ g * etaMin * (2 : ℝ) ^ j = (M0 : ℝ) * ((2 : ℝ) ^ g * (2 : ℝ) ^ j) * etaMin by ring,
        mul_div_cancel_right₀ _ etaMin_pos.ne', ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 2; omega
  have hZ_bd : ((max (2 * m' - 2) 1 : ℤ) : ℝ) * ((2 : ℤ) ^ 52 : ℝ) < |h * (2 : ℝ) ^ j| / etaMin := by
    rw [hZ_eq]
    by_cases hm1 : m' = 1
    · rw [hm1]; norm_num
      have hz_gt := hm1_strict hm1; rw [hz_eq] at hz_gt
      have hm_gt : (2 : ℝ) ^ (k - 1) < (m : ℝ) := by
        have hmul := mul_lt_mul_of_pos_right hz_gt (zpow_pos (by norm_num : (0 : ℝ) < 2) k)
        have h1 : (m : ℝ) * (2 : ℝ) ^ (-k) * (2 : ℝ) ^ k = (m : ℝ) := by
          rw [mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero, mul_one]
        have h2 : (1 : ℝ) / 2 * (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) := by
          calc (1 : ℝ) / 2 * (2 : ℝ) ^ k
              = (2 : ℝ) ^ (-1 : ℤ) * (2 : ℝ) ^ k := by norm_num
            _ = (2 : ℝ) ^ (-1 + k) := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
            _ = (2 : ℝ) ^ (k - 1) := by congr 1; omega
        rwa [h1, h2] at hmul
      have hm_int : (2 : ℤ) ^ (k - 1).toNat + 1 ≤ m := by
        have hltZ : (2 : ℤ) ^ (k - 1).toNat < m := by
          refine Int.cast_lt (R := ℝ).mp ?_
          rw [Int.cast_pow, Int.cast_ofNat, ← zpow_natCast (2 : ℝ) (k - 1).toNat,
              show ((k - 1).toNat : ℤ) = k - 1 by omega]
          exact hm_gt
        omega
      have h2m_ge : (2 : ℤ) ^ k.toNat ≤ 2 * m - 2 := by
        rw [show k.toNat = (k - 1).toNat + 1 by omega, pow_succ]; omega
      have hM0_ge' : (2 : ℤ) ^ k.toNat * (2 : ℤ) ^ 52 + 1 ≤ M0 := by
        have hmul := Int.mul_le_mul_of_nonneg_right (le_trans h2m_ge (le_max_left (2 * m - 2) 1)) (by norm_num : (0 : ℤ) ≤ (2 : ℤ) ^ 52)
        omega
      have hM0_real : (2 : ℝ) ^ k * (2 : ℝ) ^ 52 < (M0 : ℝ) := by
        have hltZ : (2 : ℤ) ^ k.toNat * (2 : ℤ) ^ 52 < M0 := by omega
        have hcast : (((2 : ℤ) ^ k.toNat * (2 : ℤ) ^ 52 : ℤ) : ℝ) < (M0 : ℝ) := Int.cast_lt.mpr hltZ
        rw [Int.cast_mul, Int.cast_pow, Int.cast_pow, Int.cast_ofNat,
            ← zpow_natCast (2 : ℝ) k.toNat, show (k.toNat : ℤ) = k by omega] at hcast
        exact hcast
      have hmul := mul_lt_mul_of_pos_right hM0_real h2mk_pos
      have hsimp : (2 : ℝ) ^ k * (2 : ℝ) ^ 52 * (2 : ℝ) ^ (-k) = (2 : ℝ) ^ 52 := by
        rw [mul_comm ((2 : ℝ) ^ k), mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
            add_neg_cancel, zpow_zero, mul_one]
      rw [hsimp] at hmul; norm_num at hmul ⊢; exact hmul
    · have hm2 : 2 ≤ m' := by omega
      rw [max_eq_left (by omega)]
      have h2k_le : (2 : ℝ) * (2 : ℝ) ^ (-k) ≤ 1 := by
        calc (2 : ℝ) * (2 : ℝ) ^ (-k)
            = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (-k) := by norm_num
          _ = (2 : ℝ) ^ (1 + -k) := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          _ ≤ (2 : ℝ) ^ (0 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
          _ = 1 := by norm_num
      have h2m_lb : ((2 * m' - 2 : ℤ) : ℝ) ≤ ((2 * m - 2 : ℤ) : ℝ) * (2 : ℝ) ^ (-k) := by
        rw [hz_eq] at hm'_sub_le; push_cast; linarith
      have hM0_lb : ((2 * m - 2 : ℤ) : ℝ) * ((2 : ℤ) ^ 52 : ℝ) < (M0 : ℝ) := by
        have hmul := Int.mul_le_mul_of_nonneg_right (le_max_left (2 * m - 2) 1) (by norm_num : (0 : ℤ) ≤ (2 : ℤ) ^ 52)
        have hltZ : (2 * m - 2) * (2 : ℤ) ^ 52 < M0 := by omega
        exact_mod_cast hltZ
      have hmul := mul_lt_mul_of_pos_right hM0_lb h2mk_pos
      calc ((2 * m' - 2 : ℤ) : ℝ) * ((2 : ℤ) ^ 52 : ℝ)
          ≤ (((2 * m - 2 : ℤ) : ℝ) * (2 : ℝ) ^ (-k)) * ((2 : ℤ) ^ 52 : ℝ) :=
            mul_le_mul_of_nonneg_right h2m_lb (by norm_num)
        _ = (((2 * m - 2 : ℤ) : ℝ) * ((2 : ℤ) ^ 52 : ℝ)) * (2 : ℝ) ^ (-k) := by ring
        _ < (M0 : ℝ) * (2 : ℝ) ^ (-k) := hmul
  have hh_gt52 : (2 : ℝ) ^ 52 < |h * (2 : ℝ) ^ j| / etaMin := by
    refine lt_of_le_of_lt ?_ hZ_bd
    have h1 : (1 : ℝ) ≤ ((max (2 * m' - 2) 1 : ℤ) : ℝ) := by exact_mod_cast (le_max_right (2 * m' - 2) 1)
    have h52 : (0 : ℝ) ≤ (2 : ℝ) ^ 52 := by norm_num
    have := mul_le_mul_of_nonneg_right h1 h52
    simpa only [one_mul, Int.cast_pow, Int.cast_ofNat] using this
  have hh_big : (2 : ℝ) ^ (-1022 : ℤ) ≤ |h * (2 : ℝ) ^ j| := by
    have h1 : (2 : ℝ) ^ 52 * etaMin = (2 : ℝ) ^ (-1022 : ℤ) := by
      unfold etaMin
      calc (2 : ℝ) ^ 52 * (2 : ℝ) ^ (-1074 : ℤ)
          = (2 : ℝ) ^ (52 : ℤ) * (2 : ℝ) ^ (-1074 : ℤ) := by norm_num
        _ = (2 : ℝ) ^ (-1022 : ℤ) := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    have := (lt_div_iff₀ etaMin_pos).mp hh_gt52; linarith
  have hh'_eq := (rnd_03 M h j hh.1 (Or.inr hh_big)).2
  obtain ⟨M1, hM1⟩ := isFloat64Unbounded_int_mul_eta (M.rn_mem (h * (2 : ℝ) ^ j))
  let M' : ℤ := |M1|
  have hM'_eq : |h'| = (M' : ℝ) * etaMin := by rw [hh'_def, hM1, abs_mul, abs_of_pos etaMin_pos]; simp [M']
  have hM'_real : (M' : ℝ) = |h * (2 : ℝ) ^ j| / etaMin := by
    rw [← hh'_eq, hM'_eq, mul_div_cancel_right₀ _ etaMin_pos.ne']
  have hM'_bd : max (2 * m' - 2) 1 * (2 : ℤ) ^ 52 + 1 ≤ M' := by
    have : max (2 * m' - 2) 1 * (2 : ℤ) ^ 52 < M' := by
      refine Int.cast_lt (R := ℝ).mp ?_
      rw [hM'_real, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
      simpa only [Int.cast_pow, Int.cast_ofNat] using hZ_bd
    omega
  exact ⟨⟨M.rn_mem _, hfin⟩, ⟨M.rn_mem _, hl_fin⟩, hr', hr'_nn,
    Or.inr ⟨0, m', M', le_rfl, hm'_ge, by simpa using hM'_eq, by simpa using hl'_eta, hM'_bd,
      Or.inl (by simpa using h1000_le_r')⟩⟩

private lemma part_scale2_drop_wide (M : ArithModel) (j : ℤ)
    (h l _r _dl r' dl' xc : ℝ) (hh : IsFloat64 h) (hr' : IsFloat64 r') (hr'_nn : 0 ≤ r')
    (hfin : |M.rn (h * (2 : ℝ) ^ j)| ≤ omegaMax)
    (hl_le_u : |l| ≤ (2 - u) * u * |h|)
    (hlt969 : |M.rn (h * (2 : ℝ) ^ j)| < (2 : ℝ) ^ (-969 : ℤ)) :
    WidePart (.finite (M.rn (h * (2 : ℝ) ^ j)) ⟨M.rn_mem _, hfin⟩) float64Zero r' dl' ((2 : ℝ) ^ j * xc) ∧
    |(2 : ℝ) ^ j * xc - M.rn (h * (2 : ℝ) ^ j) - 0| ≤ (2 : ℝ) ^ j * |xc - h - l| + (2 : ℝ) ^ (-1019 : ℤ) := by
  have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos (by norm_num) j
  set h' := M.rn (h * (2 : ℝ) ^ j) with hh'_def
  have hh'_err := rn_zpow_err_le_half_eta M hh.1 j
  refine ⟨wideSizeCond_of_le_u ⟨M.rn_mem _, hfin⟩ isFloat64_zero hr' hr'_nn
    (by rw [abs_zero]; exact mul_nonneg u_nonneg (abs_nonneg _)), ?_⟩
  have hh_bd : |h * (2 : ℝ) ^ j| ≤ (2 : ℝ) ^ (-969 : ℤ) + etaMin / 2 := by
    have := abs_sub_abs_le_abs_sub (h * (2 : ℝ) ^ j) h'; rw [abs_sub_comm] at this; linarith
  have h2uu_nn : 0 ≤ (2 - u) * u := mul_nonneg (by unfold u; norm_num) u_nonneg
  have hl_bd : |l * (2 : ℝ) ^ j| ≤ (2 - u) * u * ((2 : ℝ) ^ (-969 : ℤ) + etaMin / 2) := by
    rw [abs_mul, abs_of_pos h2j_pos] at hh_bd ⊢
    calc |l| * (2 : ℝ) ^ j
        ≤ ((2 - u) * u * |h|) * (2 : ℝ) ^ j := mul_le_mul_of_nonneg_right hl_le_u h2j_pos.le
      _ = (2 - u) * u * (|h| * (2 : ℝ) ^ j) := by ring
      _ ≤ (2 - u) * u * ((2 : ℝ) ^ (-969 : ℤ) + etaMin / 2) := mul_le_mul_of_nonneg_left hh_bd h2uu_nn
  have hmid_err : |h' - (h * (2 : ℝ) ^ j + l * (2 : ℝ) ^ j)| ≤ (2 : ℝ) ^ (-1019 : ℤ) := by
    have h1 := abs_sub (h' - h * (2 : ℝ) ^ j) (l * (2 : ℝ) ^ j)
    rw [show h' - h * (2 : ℝ) ^ j - l * (2 : ℝ) ^ j = h' - (h * (2 : ℝ) ^ j + l * (2 : ℝ) ^ j) by ring] at h1
    have heta : etaMin / 2 ≤ (2 : ℝ) ^ (-1021 : ℤ) :=
      (by linarith [etaMin_pos] : etaMin / 2 ≤ etaMin).trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    have h969 : etaMin / 2 ≤ (2 : ℝ) ^ (-969 : ℤ) :=
      heta.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    have hprod : 2 * u * (2 * (2 : ℝ) ^ (-969 : ℤ)) = (2 : ℝ) ^ (-1020 : ℤ) := by
      unfold u
      calc 2 * (2 : ℝ) ^ (-53 : ℤ) * (2 * (2 : ℝ) ^ (-969 : ℤ))
          = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (-53 : ℤ) * ((2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (-969 : ℤ)) := by simp
        _ = (2 : ℝ) ^ (-1020 : ℤ) := by simp only [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    have hsum : (2 : ℝ) ^ (-1021 : ℤ) + (2 : ℝ) ^ (-1020 : ℤ) ≤ (2 : ℝ) ^ (-1019 : ℤ) := by
      have h1' : (2 : ℝ) ^ (-1021 : ℤ) ≤ (2 : ℝ) ^ (-1020 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have h2' : 2 * (2 : ℝ) ^ (-1020 : ℤ) = (2 : ℝ) ^ (-1019 : ℤ) := by
        calc (2 : ℝ) * (2 : ℝ) ^ (-1020 : ℤ)
            = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (-1020 : ℤ) := by norm_num
          _ = (2 : ℝ) ^ (-1019 : ℤ) := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
      linarith
    have hhl : |l * (2 : ℝ) ^ j| ≤ (2 : ℝ) ^ (-1020 : ℤ) := by
      have hc : (2 - u) * u ≤ 2 * u := mul_le_mul_of_nonneg_right (by linarith [u_nonneg]) u_nonneg
      have hle2 : (2 : ℝ) ^ (-969 : ℤ) + etaMin / 2 ≤ 2 * (2 : ℝ) ^ (-969 : ℤ) := by linarith
      calc |l * (2 : ℝ) ^ j|
          ≤ (2 - u) * u * ((2 : ℝ) ^ (-969 : ℤ) + etaMin / 2) := hl_bd
        _ ≤ (2 * u) * (2 * (2 : ℝ) ^ (-969 : ℤ)) :=
            mul_le_mul hc hle2 (by linarith [zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-969 : ℤ), etaMin_pos]) (by linarith [u_nonneg])
        _ = (2 : ℝ) ^ (-1020 : ℤ) := hprod
    linarith
  have htri := abs_sub ((2 : ℝ) ^ j * (xc - h - l)) (h' - (h * (2 : ℝ) ^ j + l * (2 : ℝ) ^ j))
  rw [show (2 : ℝ) ^ j * (xc - h - l) - (h' - (h * (2 : ℝ) ^ j + l * (2 : ℝ) ^ j)) =
      (2 : ℝ) ^ j * xc - h' - 0 by ring, abs_mul, abs_of_pos h2j_pos] at htri
  linarith

private lemma part_scale2_type1_inexact (M : ArithModel) (j : ℤ)
    (h l r' dl' : ℝ) (hh : IsFloat64 h) (hr' : IsFloat64 r') (hr'_nn : 0 ≤ r')
    (hfin : |M.rn (h * (2 : ℝ) ^ j)| ≤ omegaMax) (hl_fin : |M.rn (l * (2 : ℝ) ^ j)| ≤ omegaMax)
    (h1000_le_r' : (2 : ℝ) ^ (-1000 : ℤ) ≤ r')
    (htype1 : |l| ≤ u * |h|)
    (m' : ℤ) (hm'_ge : 1 ≤ m')
    (hl'_eta : |M.rn (l * (2 : ℝ) ^ j)| = (m' : ℝ) * etaMin)
    (hm'_sub_le : (m' : ℝ) - 1 / 2 ≤ |l * (2 : ℝ) ^ j| / etaMin)
    (hm1_strict : m' = 1 → (1 : ℝ) / 2 < |l * (2 : ℝ) ^ j| / etaMin) :
    WideSizeCond (M.rn (h * (2 : ℝ) ^ j)) (M.rn (l * (2 : ℝ) ^ j)) r' dl' := by
  have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos (by norm_num) j
  set h' := M.rn (h * (2 : ℝ) ^ j) with hh'_def
  have hh_z : (2 : ℝ) ^ 53 * (|l * (2 : ℝ) ^ j| / etaMin) ≤ |h * (2 : ℝ) ^ j| / etaMin := by
    rw [show (2 : ℝ) ^ 53 * (|l * (2 : ℝ) ^ j| / etaMin) = ((2 : ℝ) ^ 53 * |l * (2 : ℝ) ^ j|) / etaMin by ring]
    refine div_le_div_of_nonneg_right ?_ etaMin_pos.le
    have hu53 : (2 : ℝ) ^ 53 * u = 1 := by unfold u; norm_num
    calc (2 : ℝ) ^ 53 * |l * (2 : ℝ) ^ j|
        = (2 : ℝ) ^ 53 * (|l| * (2 : ℝ) ^ j) := by rw [abs_mul, abs_of_pos h2j_pos]
      _ ≤ (2 : ℝ) ^ 53 * (u * |h| * (2 : ℝ) ^ j) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htype1 h2j_pos.le) (by norm_num)
      _ = ((2 : ℝ) ^ 53 * u) * (|h| * (2 : ℝ) ^ j) := by ring
      _ = |h * (2 : ℝ) ^ j| := by rw [hu53, one_mul, abs_mul, abs_of_pos h2j_pos]
  have hh_gt52 : (2 : ℝ) ^ 52 < |h * (2 : ℝ) ^ j| / etaMin := by
    by_cases hm1 : m' = 1
    · have hgt := mul_lt_mul_of_pos_left (hm1_strict hm1) (by norm_num : (0 : ℝ) < (2 : ℝ) ^ 53)
      have hhalf : (2 : ℝ) ^ 53 * ((1 : ℝ) / 2) = (2 : ℝ) ^ 52 := by norm_num
      linarith
    · have hm2 : (2 : ℝ) ≤ (m' : ℝ) := by exact_mod_cast (by omega : 2 ≤ m')
      have hge := mul_le_mul_of_nonneg_left ((by linarith : (3 : ℝ) / 2 ≤ (m' : ℝ) - 1 / 2).trans hm'_sub_le)
        (by norm_num : (0 : ℝ) ≤ (2 : ℝ) ^ 53)
      have h32 : (2 : ℝ) ^ 52 < (2 : ℝ) ^ 53 * ((3 : ℝ) / 2) := by norm_num
      linarith
  have hh_big : (2 : ℝ) ^ (-1022 : ℤ) ≤ |h * (2 : ℝ) ^ j| := by
    have h1 : (2 : ℝ) ^ 52 * etaMin = (2 : ℝ) ^ (-1022 : ℤ) := by
      unfold etaMin
      calc (2 : ℝ) ^ 52 * (2 : ℝ) ^ (-1074 : ℤ)
          = (2 : ℝ) ^ (52 : ℤ) * (2 : ℝ) ^ (-1074 : ℤ) := by norm_num
        _ = (2 : ℝ) ^ (-1022 : ℤ) := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    have := (lt_div_iff₀ etaMin_pos).mp hh_gt52; linarith
  have hh'_eq := (rnd_03 M h j hh.1 (Or.inr hh_big)).2
  obtain ⟨M1, hM1⟩ := isFloat64Unbounded_int_mul_eta (M.rn_mem (h * (2 : ℝ) ^ j))
  let M' : ℤ := |M1|
  have hM'_eq : |h'| = (M' : ℝ) * etaMin := by
    rw [hh'_def, hM1, abs_mul, abs_of_pos etaMin_pos]; simp [M']
  have hM'_real : (M' : ℝ) = |h * (2 : ℝ) ^ j| / etaMin := by
    rw [← hh'_eq, hM'_eq, mul_div_cancel_right₀ _ etaMin_pos.ne']
  have hM'_bd : max (2 * m' - 2) 1 * (2 : ℤ) ^ 52 + 1 ≤ M' := by
    by_cases hm1 : m' = 1
    · rw [hm1]; norm_num
      have hltZ : (2 : ℤ) ^ 52 < M' := by
        refine Int.cast_lt (R := ℝ).mp ?_
        rw [hM'_real, Int.cast_pow, Int.cast_ofNat]; exact hh_gt52
      omega
    · have hm2 : 2 ≤ m' := by omega
      rw [max_eq_left (by omega)]
      have h1 : ((2 * m' - 2 : ℤ) : ℝ) * ((2 : ℤ) ^ 52 : ℝ) < (2 : ℝ) ^ 53 * ((m' : ℝ) - 1 / 2) := by
        push_cast
        have heq : (2 * (m' : ℝ) - 2) * (2 : ℝ) ^ 52 = (2 : ℝ) ^ 53 * ((m' : ℝ) - 1) := by ring
        rw [heq]; exact mul_lt_mul_of_pos_left (by linarith) (by norm_num)
      have h2 : (2 : ℝ) ^ 53 * ((m' : ℝ) - 1 / 2) ≤ (2 : ℝ) ^ 53 * (|l * (2 : ℝ) ^ j| / etaMin) :=
        mul_le_mul_of_nonneg_left hm'_sub_le (by norm_num)
      have hreal : ((2 * m' - 2 : ℤ) : ℝ) * ((2 : ℤ) ^ 52 : ℝ) < (M' : ℝ) := by
        rw [hM'_real]; exact lt_of_lt_of_le h1 (h2.trans hh_z)
      have hltZ : (2 * m' - 2) * (2 : ℤ) ^ 52 < M' := by
        refine Int.cast_lt (R := ℝ).mp ?_
        simpa only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using hreal
      omega
  exact ⟨⟨M.rn_mem _, hfin⟩, ⟨M.rn_mem _, hl_fin⟩, hr', hr'_nn,
    Or.inr ⟨0, m', M', le_rfl, hm'_ge, by simpa using hM'_eq, by simpa using hl'_eta, hM'_bd,
      Or.inl (by simpa using h1000_le_r')⟩⟩

private lemma part_scale2_type2_nonneg (M : ArithModel) (j : ℤ)
    (h l r dl r' dl' : ℝ) (hh : IsFloat64 h) (hl : IsFloat64 l) (hr' : IsFloat64 r') (hr'_nn : 0 ≤ r')
    (hfin : |M.rn (h * (2 : ℝ) ^ j)| ≤ omegaMax) (hl_fin : |M.rn (l * (2 : ℝ) ^ j)| ≤ omegaMax)
    (hrf_le_r' : r * (2 : ℝ) ^ j ≤ r') (hdl'_ge : dl * (2 : ℝ) ^ j ≤ dl')
    (g m M0 : ℤ) (hm_ge : 1 ≤ m)
    (hM0_eq : |h| = (M0 : ℝ) * (2 : ℝ) ^ g * etaMin)
    (hm0_eq : |l| = (m : ℝ) * (2 : ℝ) ^ g * etaMin)
    (hM0_ge : max (2 * m - 2) 1 * (2 : ℤ) ^ 52 + 1 ≤ M0)
    (hbound : (2 : ℝ) ^ g * (2 : ℝ) ^ (-1000 : ℤ) ≤ r ∨ (2 : ℝ) ^ (g + 1) * etaMin ≤ dl)
    (hgj : 0 ≤ g + j) :
    WideSizeCond (M.rn (h * (2 : ℝ) ^ j)) (M.rn (l * (2 : ℝ) ^ j)) r' dl' := by
  have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos (by norm_num) j
  have hh_eq_pow : |h * (2 : ℝ) ^ j| = (M0 : ℝ) * (2 : ℝ) ^ (g + j) * etaMin := by
    rw [abs_mul, abs_of_pos h2j_pos, hM0_eq, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
  have hl_eq_pow : |l * (2 : ℝ) ^ j| = (m : ℝ) * (2 : ℝ) ^ (g + j) * etaMin := by
    rw [abs_mul, abs_of_pos h2j_pos, hm0_eq, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
  have hmult : ∀ (z : ℝ) (c : ℤ), |z| = (c : ℝ) * (2 : ℝ) ^ (g + j) * etaMin →
      ∃ q : ℤ, z = (q : ℝ) * etaMin := fun z c hz => by
    have heq : |z| = ((c * (2 : ℤ) ^ (g + j).toNat : ℤ) : ℝ) * etaMin := by
      rw [hz]; push_cast; rw [← zpow_natCast (2 : ℝ) (g + j).toNat, show ((g + j).toNat : ℤ) = g + j by omega]
    rcases le_or_gt 0 z with hp | hn
    · exact ⟨c * (2 : ℤ) ^ (g + j).toNat, by rwa [abs_of_nonneg hp] at heq⟩
    · exact ⟨-(c * (2 : ℤ) ^ (g + j).toNat), by rw [abs_of_neg hn] at heq; rw [Int.cast_neg]; linarith⟩
  have hh'_eq := (rnd_03 M h j hh.1 (Or.inl (hmult _ M0 hh_eq_pow))).2
  have hl'_eq := (rnd_03 M l j hl.1 (Or.inl (hmult _ m hl_eq_pow))).2
  refine ⟨⟨M.rn_mem _, hfin⟩, ⟨M.rn_mem _, hl_fin⟩, hr', hr'_nn,
    Or.inr ⟨g + j, m, M0, hgj, hm_ge, by rw [hh'_eq]; exact hh_eq_pow,
      by rw [hl'_eq]; exact hl_eq_pow, hM0_ge, ?_⟩⟩
  rcases hbound with hrg_le | hdlg_le
  · left
    calc (2 : ℝ) ^ (g + j) * (2 : ℝ) ^ (-1000 : ℤ)
        = ((2 : ℝ) ^ g * (2 : ℝ) ^ (-1000 : ℤ)) * (2 : ℝ) ^ j := by
          rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
      _ ≤ r * (2 : ℝ) ^ j := mul_le_mul_of_nonneg_right hrg_le h2j_pos.le
      _ ≤ r' := hrf_le_r'
  · right
    calc (2 : ℝ) ^ (g + j + 1) * etaMin
        = ((2 : ℝ) ^ (g + 1) * etaMin) * (2 : ℝ) ^ j := by
          rw [show g + j + 1 = (g + 1) + j by ring, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
      _ ≤ dl * (2 : ℝ) ^ j := mul_le_mul_of_nonneg_right hdlg_le h2j_pos.le
      _ ≤ dl' := hdl'_ge

private lemma part_scale2_pos_wide (M : ArithModel) (keepLow : Bool) (j : ℤ)
    (hf : IsFloat64 ((2 : ℝ) ^ j))
    (hc lc : Float64Val) (r dl r' dl' xc : ℝ)
    (hr : 0 ≤ r) (hr' : IsFloat64 r')
    (hr'_ge : r * (2 : ℝ) ^ j + (2 : ℝ) ^ (-1000 : ℤ) ≤ r')
    (hdl'_ge : dl * (2 : ℝ) ^ j ≤ dl')
    (hpart : WidePart hc lc r dl xc)
    (herr_le : partErr hc lc xc ≤ r) :
    let hc' := M.mul_rn hc (.finite ((2 : ℝ) ^ j) hf)
    let lc' := scaledLowPart M keepLow hc' lc (.finite ((2 : ℝ) ^ j) hf)
    WidePart hc' lc' r' dl' ((2 : ℝ) ^ j * xc) ∧
    partErr hc' lc' ((2 : ℝ) ^ j * xc) ≤ (2 : ℝ) ^ j * partErr hc lc xc + (2 : ℝ) ^ (-1019 : ℤ) := by
  dsimp only
  have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos (by norm_num) j
  have h1000_le_r' : (2 : ℝ) ^ (-1000 : ℤ) ≤ r' := by linarith [mul_nonneg hr h2j_pos.le]
  have hr'_nn : 0 ≤ r' := le_trans (zpow_nonneg (by norm_num) (-1000)) h1000_le_r'
  have hrf_le_r' : r * (2 : ℝ) ^ j ≤ r' := by
    linarith [zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-1000)]
  have hdelta_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (-1019 : ℤ) := zpow_nonneg (by norm_num) (-1019)
  cases hc with
  | nan => simp [M.mul_rn_eq, ieeeMul, WidePart, partErr]
  | posInf =>
    have hmul : M.mul_rn .posInf (.finite ((2 : ℝ) ^ j) hf) = .posInf := by
      rw [M.mul_rn_eq]; simp [ieeeMul, h2j_pos, h2j_pos.ne']
    rw [hmul]
    have hlc_eq : scaledLowPart M keepLow .posInf lc (.finite ((2 : ℝ) ^ j) hf) =
        M.mul_rn lc (.finite ((2 : ℝ) ^ j) hf) := by
      unfold scaledLowPart; cases keepLow <;> simp [Float64Val.abs, Float64Val.ltReal]
    rw [hlc_eq]
    cases lc with
    | finite lv _ =>
      simp only [WidePart] at hpart; simp only [partErr, mul_zero, zero_add]
      constructor
      · rw [M.mul_rn_eq]; simp only [ieeeMul]
        cases roundRNVal M.rn M.rn_mem (lv * (2 : ℝ) ^ j) <;>
          first | (simp only [WidePart]; linarith [mul_le_mul_of_nonneg_right hpart h2j_pos.le]) | simp [WidePart]
      · exact hdelta_nn
    | posInf => rw [M.mul_rn_eq]; simp [ieeeMul, h2j_pos, h2j_pos.ne', WidePart, partErr]
    | negInf => rw [M.mul_rn_eq]; simp [ieeeMul, h2j_pos, h2j_pos.ne', WidePart, partErr]
    | nan => rw [M.mul_rn_eq]; simp [ieeeMul, WidePart, partErr]
  | negInf =>
    have hmul : M.mul_rn .negInf (.finite ((2 : ℝ) ^ j) hf) = .negInf := by
      rw [M.mul_rn_eq]; simp [ieeeMul, h2j_pos, h2j_pos.ne']
    rw [hmul]
    have hlc_eq : scaledLowPart M keepLow .negInf lc (.finite ((2 : ℝ) ^ j) hf) =
        M.mul_rn lc (.finite ((2 : ℝ) ^ j) hf) := by
      unfold scaledLowPart; cases keepLow <;> simp [Float64Val.abs, Float64Val.ltReal]
    rw [hlc_eq]
    cases lc with
    | finite lv _ =>
      simp only [WidePart] at hpart; simp only [partErr, mul_zero, zero_add]
      constructor
      · rw [M.mul_rn_eq]; simp only [ieeeMul]
        cases roundRNVal M.rn M.rn_mem (lv * (2 : ℝ) ^ j) <;>
          first | (simp only [WidePart]; linarith [mul_le_mul_of_nonneg_right hpart h2j_pos.le]) | simp [WidePart]
      · exact hdelta_nn
    | posInf => rw [M.mul_rn_eq]; simp [ieeeMul, h2j_pos, h2j_pos.ne', WidePart, partErr]
    | negInf => rw [M.mul_rn_eq]; simp [ieeeMul, h2j_pos, h2j_pos.ne', WidePart, partErr]
    | nan => rw [M.mul_rn_eq]; simp [ieeeMul, WidePart, partErr]
  | finite h hh =>
    cases lc with
    | posInf => exact absurd hpart (by simp [WidePart])
    | negInf => exact absurd hpart (by simp [WidePart])
    | nan => exact absurd hpart (by simp [WidePart])
    | finite l hl =>
      simp only [WidePart] at hpart; simp only [partErr] at herr_le ⊢
      have hl_le_u : |l| ≤ (2 - u) * u * |h| := wideSizeCond_part_a hpart
      have hl_le_h : |l| ≤ |h| :=
        hl_le_u.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (show (2 - u) * u ≤ 1 by unfold u; norm_num) (abs_nonneg h))
      rw [show M.mul_rn (.finite h hh) (.finite ((2 : ℝ) ^ j) hf) = roundRNVal M.rn M.rn_mem (h * (2 : ℝ) ^ j) by
        rw [M.mul_rn_eq]; rfl]
      unfold roundRNVal
      by_cases hfin : |M.rn (h * (2 : ℝ) ^ j)| ≤ omegaMax
      · simp only [dif_pos hfin]
        set h' := M.rn (h * (2 : ℝ) ^ j) with hh'_def
        have hh'_err := rn_zpow_err_le_half_eta M hh.1 j
        have hl_err := rn_zpow_err_le_half_eta M hl.1 j
        have hl_fin : |M.rn (l * (2 : ℝ) ^ j)| ≤ omegaMax := by
          have hmono := (rnd_01 M).1.1; have hodd := (rnd_01 M).1.2.1
          have hle_abs : |l * (2 : ℝ) ^ j| ≤ |h * (2 : ℝ) ^ j| := by
            rw [abs_mul, abs_mul, abs_of_pos h2j_pos]
            exact mul_le_mul_of_nonneg_right hl_le_h h2j_pos.le
          have h1 : -|h * (2 : ℝ) ^ j| ≤ l * (2 : ℝ) ^ j := (neg_le_neg hle_abs).trans (neg_abs_le _)
          have h2 : l * (2 : ℝ) ^ j ≤ |h * (2 : ℝ) ^ j| := (le_abs_self _).trans hle_abs
          have habs_rn : |M.rn (h * (2 : ℝ) ^ j)| = M.rn |h * (2 : ℝ) ^ j| := by
            have h0 := (rnd_01 M).1.2.2.1 0 isFloat64Unbounded_zero
            rcases le_or_gt 0 (h * (2 : ℝ) ^ j) with hp | hn
            · rw [abs_of_nonneg hp, abs_of_nonneg (by rw [← h0]; exact hmono hp)]
            · rw [abs_of_neg hn, hodd, abs_of_nonpos (by rw [← h0]; exact hmono hn.le)]
          have hm1 : -M.rn |h * (2 : ℝ) ^ j| ≤ M.rn (l * (2 : ℝ) ^ j) := by rw [← hodd]; exact hmono h1
          exact (abs_le.mpr ⟨hm1, hmono h2⟩).trans (by rwa [← habs_rn])
        have hlmul : M.mul_rn (.finite l hl) (.finite ((2 : ℝ) ^ j) hf) =
            .finite (M.rn (l * (2 : ℝ) ^ j)) ⟨M.rn_mem _, hl_fin⟩ := by
          rw [M.mul_rn_eq]; simp [ieeeMul, roundRNVal, hl_fin]
        have hkeep_case :
            WidePart (.finite h' ⟨M.rn_mem _, hfin⟩)
              (.finite (M.rn (l * (2 : ℝ) ^ j)) ⟨M.rn_mem _, hl_fin⟩) r' dl' ((2 : ℝ) ^ j * xc) ∧
            |(2 : ℝ) ^ j * xc - h' - M.rn (l * (2 : ℝ) ^ j)| ≤
              (2 : ℝ) ^ j * |xc - h - l| + (2 : ℝ) ^ (-1019 : ℤ) := by
          set l' := M.rn (l * (2 : ℝ) ^ j) with hl'_def
          constructor
          · simp only [WidePart]
            by_cases hl'0 : l' = 0
            · exact wideSizeCond_of_le_u ⟨M.rn_mem _, hfin⟩ ⟨M.rn_mem _, hl_fin⟩ hr' hr'_nn
                (by rw [← hl'_def, hl'0, abs_zero]; exact mul_nonneg u_nonneg (abs_nonneg _))
            · obtain ⟨m', hl'_eta, hm'_ge, hm'_sub_le, hm1_strict⟩ := abs_rn_eta_spec' M hl_err hl'0
              rcases hpart.2.2.2.2 with htype1 | ⟨g, m, M0, _hg_nn, hm_ge, hM0_eq, hm0_eq, hM0_ge, hbound⟩
              · by_cases hl_exact : IsFloat64Unbounded (l * (2 : ℝ) ^ j)
                · have hl'_eq : l' = l * (2 : ℝ) ^ j := (rnd_01 M).1.2.2.1 _ hl_exact
                  have hge1 : etaMin ≤ |l * (2 : ℝ) ^ j| := by
                    rw [← hl'_eq, hl'_eta]
                    simpa only [one_mul] using mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (m' : ℝ) by exact_mod_cast hm'_ge) etaMin_pos.le
                  have hlu : |l * (2 : ℝ) ^ j| ≤ u * |h * (2 : ℝ) ^ j| := by
                    rw [abs_mul, abs_mul, abs_of_pos h2j_pos, ← mul_assoc]
                    exact mul_le_mul_of_nonneg_right htype1 h2j_pos.le
                  have hh_big : (2 : ℝ) ^ (-1022 : ℤ) ≤ |h * (2 : ℝ) ^ j| := by
                    have h2 : (2 : ℝ) ^ (-1021 : ℤ) = etaMin / u := by
                      unfold etaMin u; rw [div_eq_mul_inv, ← zpow_neg, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
                    have h3 := (div_le_iff₀ u_pos).mpr (by linarith : etaMin ≤ |h * (2 : ℝ) ^ j| * u)
                    exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -1021)).trans (by rwa [h2])
                  have hh'_eq := (rnd_03 M h j hh.1 (Or.inr hh_big)).2
                  exact wideSizeCond_of_le_u ⟨M.rn_mem _, hfin⟩ ⟨M.rn_mem _, hl_fin⟩ hr' hr'_nn (by
                    rw [← hl'_def, hl'_eq, hh'_def, hh'_eq]; exact hlu)
                · exact part_scale2_type1_inexact M j h l r' dl' hh hr' hr'_nn hfin hl_fin h1000_le_r'
                    htype1 m' hm'_ge hl'_eta hm'_sub_le hm1_strict
              · by_cases hgj : 0 ≤ g + j
                · exact part_scale2_type2_nonneg M j h l r dl r' dl' hh hl hr' hr'_nn hfin hl_fin
                    hrf_le_r' hdl'_ge g m M0 hm_ge hM0_eq hm0_eq hM0_ge hbound hgj
                · exact wideSizeCond_mono hr' le_rfl hdl'_ge
                    (wide_scale2_shift_neg M j h l r dl r' hh hl hr' hr'_nn hfin hl_fin
                      h1000_le_r' m' g m M0 hm'_ge hl'_eta hm'_sub_le hm1_strict hM0_eq hm0_eq hM0_ge hgj)
          · have hmid_err : |h' + l' - (h * (2 : ℝ) ^ j + l * (2 : ℝ) ^ j)| ≤ (2 : ℝ) ^ (-1019 : ℤ) := by
              have h1 := abs_add_le (h' - h * (2 : ℝ) ^ j) (l' - l * (2 : ℝ) ^ j)
              rw [show (h' - h * (2 : ℝ) ^ j) + (l' - l * (2 : ℝ) ^ j) = h' + l' - (h * (2 : ℝ) ^ j + l * (2 : ℝ) ^ j) by ring] at h1
              linarith [etaMin_le_delta]
            have htri := abs_sub ((2 : ℝ) ^ j * (xc - h - l)) (h' + l' - (h * (2 : ℝ) ^ j + l * (2 : ℝ) ^ j))
            rw [show (2 : ℝ) ^ j * (xc - h - l) - (h' + l' - (h * (2 : ℝ) ^ j + l * (2 : ℝ) ^ j)) =
                (2 : ℝ) ^ j * xc - h' - l' by ring, abs_mul, abs_of_pos h2j_pos] at htri
            linarith
        unfold scaledLowPart
        split_ifs with hk hlt969
        · rw [hlmul]; exact hkeep_case
        · exact part_scale2_drop_wide M j h l r dl r' dl' xc hh hr' hr'_nn hfin hl_le_u hlt969
        · rw [hlmul]; exact hkeep_case
      · have hh_ne : h ≠ 0 := fun h0 => hfin (by
          rw [h0, zero_mul, (rnd_01 M).1.2.2.1 0 isFloat64Unbounded_zero, abs_zero]
          exact sub_nonneg.mpr (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
        by_cases hpos_h : 0 < h * (2 : ℝ) ^ j
        · simp only [dif_neg hfin, if_pos hpos_h]
          have hh_pos := pos_of_mul_pos_left hpos_h h2j_pos.le
          have hxc_ge : -r ≤ xc := by
            have := abs_le.mp herr_le; have := neg_abs_le l; rw [abs_of_pos hh_pos] at hl_le_h; linarith
          have hlc_eq : scaledLowPart M keepLow .posInf (.finite l hl) (.finite ((2 : ℝ) ^ j) hf) =
              M.mul_rn (.finite l hl) (.finite ((2 : ℝ) ^ j) hf) := by
            unfold scaledLowPart; cases keepLow <;> simp [Float64Val.abs, Float64Val.ltReal]
          rw [hlc_eq]
          constructor
          · rw [M.mul_rn_eq]; simp only [ieeeMul]
            cases roundRNVal M.rn M.rn_mem (l * (2 : ℝ) ^ j) with
            | finite _ _ =>
              simp only [WidePart]
              have h := mul_le_mul_of_nonneg_right hxc_ge h2j_pos.le
              linarith
            | _ => simp [WidePart]
          · cases M.mul_rn (.finite l hl) (.finite ((2 : ℝ) ^ j) hf) <;> exact add_nonneg (mul_nonneg h2j_pos.le (abs_nonneg _)) hdelta_nn
        · simp only [dif_neg hfin, if_neg hpos_h]
          have hh_neg : h < 0 := lt_of_le_of_ne (nonpos_of_mul_nonpos_left (not_lt.mp hpos_h) h2j_pos) hh_ne
          have hxc_le : xc ≤ r := by
            have := abs_le.mp herr_le; have := le_abs_self l; rw [abs_of_neg hh_neg] at hl_le_h; linarith
          have hlc_eq : scaledLowPart M keepLow .negInf (.finite l hl) (.finite ((2 : ℝ) ^ j) hf) =
              M.mul_rn (.finite l hl) (.finite ((2 : ℝ) ^ j) hf) := by
            unfold scaledLowPart; cases keepLow <;> simp [Float64Val.abs, Float64Val.ltReal]
          rw [hlc_eq]
          constructor
          · rw [M.mul_rn_eq]; simp only [ieeeMul]
            cases roundRNVal M.rn M.rn_mem (l * (2 : ℝ) ^ j) with
            | finite _ _ =>
              simp only [WidePart]
              have h := mul_le_mul_of_nonneg_right hxc_le h2j_pos.le
              linarith
            | _ => simp [WidePart]
          · cases M.mul_rn (.finite l hl) (.finite ((2 : ℝ) ^ j) hf) <;> exact add_nonneg (mul_nonneg h2j_pos.le (abs_nonneg _)) hdelta_nn

private lemma ballScale2Real_pos_wide (M : ArithModel) (keepLow : Bool) (j : ℤ)
    (hf : IsFloat64 ((2 : ℝ) ^ j)) (a : RealBall) (x : ℝ) (ha : WideValidReal a x) :
    WideValidReal (ballScale2Real M keepLow a (.finite ((2 : ℝ) ^ j) hf)) ((2 : ℝ) ^ j * x) := by
  have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos (by norm_num) j
  unfold WideValidReal ballScale2Real; dsimp only
  cases hrad : M.fma_ru a.rad (Float64Val.finite ((2 : ℝ) ^ j) hf).abs float64Pow2Neg1000 with
  | posInf => trivial | negInf => trivial | nan => trivial
  | finite r' hr' =>
    have hrad' := hrad; rw [M.fma_ru_eq] at hrad'
    cases h_arad : a.rad with
    | posInf => rw [h_arad] at hrad'; simp [ieeeFma, ieeeMul, ieeeAdd, float64Pow2Neg1000, Float64Val.abs, abs_of_pos h2j_pos, h2j_pos, h2j_pos.ne'] at hrad'
    | negInf => rw [h_arad] at hrad'; simp [ieeeFma, ieeeMul, ieeeAdd, float64Pow2Neg1000, Float64Val.abs, abs_of_pos h2j_pos, h2j_pos, h2j_pos.ne'] at hrad'
    | nan => rw [h_arad] at hrad'; simp [ieeeFma] at hrad'
    | finite r hr =>
      have hr_nn : 0 ≤ r := wideValidReal_rad_nn ha r hr h_arad
      rw [h_arad] at hrad'
      simp only [ieeeFma, float64Pow2Neg1000, Float64Val.abs, abs_of_pos h2j_pos] at hrad'
      have hrad_ge := roundRUVal_fin_ge M (add_nonneg (mul_nonneg hr_nn h2j_pos.le) (zpow_nonneg (by norm_num) (-1000))) hrad'
      have hr'_nn : 0 ≤ r' := by nlinarith [zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-1000)]
      have hpart := wideValidReal_to_part ha h_arad le_rfl
      have herr_le : partErr a.hi a.lo x ≤ r := by
        unfold WideValidReal at ha; rw [h_arad] at ha
        cases hh : a.hi <;> cases hl : a.lo <;> simp only [hh, hl, partErr] at ha ⊢
        · rw [sub_sub]; exact ha.2.2
        all_goals exact hr_nn
      set dl := r - |x - (a.hi.val + a.lo.val)|
      have h1000 : (2 : ℝ) ^ (-1019 : ℤ) ≤ (2 : ℝ) ^ (-1000 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have ⟨hp', he'⟩ := part_scale2_pos_wide M keepLow j hf a.hi a.lo r dl r' (dl * (2 : ℝ) ^ j) x
        hr_nn hr' hrad_ge le_rfl hpart herr_le
      refine ⟨hr'_nn, ?_⟩
      cases hhi' : M.mul_rn a.hi (.finite ((2 : ℝ) ^ j) hf) with
      | finite h' hh' =>
        cases hlo' : scaledLowPart M keepLow (M.mul_rn a.hi (.finite ((2 : ℝ) ^ j) hf)) a.lo (.finite ((2 : ℝ) ^ j) hf) with
        | finite l' hl' =>
          have hhe' : |(2 : ℝ) ^ j * x - h' - l'| ≤ (2 : ℝ) ^ j * partErr a.hi a.lo x + (2 : ℝ) ^ (-1019 : ℤ) := by
            rw [hhi'] at hlo' he'; rw [hlo'] at he'; exact he'
          rw [hhi'] at hlo' hp'; rw [hlo'] at hp' ⊢
          simp only [WidePart] at hp'
          have herr' : |(2 : ℝ) ^ j * x - (h' + l')| ≤ r' := by
            rw [show (2 : ℝ) ^ j * x - (h' + l') = (2 : ℝ) ^ j * x - h' - l' by ring]
            have : (2 : ℝ) ^ j * partErr a.hi a.lo x ≤ (2 : ℝ) ^ j * r := mul_le_mul_of_nonneg_left herr_le h2j_pos.le
            linarith
          have hdl_new : dl * (2 : ℝ) ^ j ≤ r' - |(2 : ℝ) ^ j * x - (h' + l')| := by
            have hpe_eq : partErr a.hi a.lo x = |x - (a.hi.val + a.lo.val)| := by
              cases hh : a.hi with
              | finite hv _ =>
                cases hl : a.lo with
                | finite lv _ => simp [partErr, Float64Val.val, sub_sub]
                | _ => rw [hh, hl] at hpart; exact False.elim hpart
              | _ =>
                exfalso
                have hmul := hhi'; rw [hh, M.mul_rn_eq] at hmul; simp [ieeeMul, h2j_pos, h2j_pos.ne'] at hmul
            rw [hpe_eq] at hhe'
            rw [show (2 : ℝ) ^ j * x - (h' + l') = (2 : ℝ) ^ j * x - h' - l' by ring]
            dsimp [dl]; linarith
          exact ⟨wideSizeCond_mono hr' le_rfl hdl_new hp', herr'⟩
        | _ => rw [hhi'] at hlo' hp'; rw [hlo'] at hp' ⊢; exact False.elim hp'
      | posInf =>
        cases hlo' : scaledLowPart M keepLow (M.mul_rn a.hi (.finite ((2 : ℝ) ^ j) hf)) a.lo (.finite ((2 : ℝ) ^ j) hf)
        all_goals (rw [hhi'] at hlo' hp'; rw [hlo'] at hp' ⊢; exact hp')
      | negInf =>
        cases hlo' : scaledLowPart M keepLow (M.mul_rn a.hi (.finite ((2 : ℝ) ^ j) hf)) a.lo (.finite ((2 : ℝ) ^ j) hf)
        all_goals (rw [hhi'] at hlo' hp'; rw [hlo'] at hp' ⊢; exact hp')
      | nan => trivial

private lemma ballScale2Complex_pos_wide (M : ArithModel) (keepLow : Bool) (j : ℤ)
    (hf : IsFloat64 ((2 : ℝ) ^ j)) (a : ComplexBall) (x : ℂ) (ha : WideValidComplex a x) :
    WideValidComplex (ballScale2Complex M keepLow a (.finite ((2 : ℝ) ^ j) hf))
      ((((2 : ℝ) ^ j : ℝ) : ℂ) * x) := by
  have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos (by norm_num) j
  unfold WideValidComplex ballScale2Complex; dsimp only
  cases hrad : M.fma_ru a.rad (Float64Val.finite ((2 : ℝ) ^ j) hf).abs float64Pow2Neg1000 with
  | posInf => trivial | negInf => trivial | nan => trivial
  | finite r' hr' =>
    have hrad' := hrad; rw [M.fma_ru_eq] at hrad'
    cases h_arad : a.rad with
    | posInf => rw [h_arad] at hrad'; simp [ieeeFma, ieeeMul, ieeeAdd, float64Pow2Neg1000, Float64Val.abs, abs_of_pos h2j_pos, h2j_pos, h2j_pos.ne'] at hrad'
    | negInf => rw [h_arad] at hrad'; simp [ieeeFma, ieeeMul, ieeeAdd, float64Pow2Neg1000, Float64Val.abs, abs_of_pos h2j_pos, h2j_pos, h2j_pos.ne'] at hrad'
    | nan => rw [h_arad] at hrad'; simp [ieeeFma] at hrad'
    | finite r hr =>
      unfold WideValidComplex at ha; rw [h_arad] at ha hrad'
      simp only [ieeeFma, float64Pow2Neg1000, Float64Val.abs, abs_of_pos h2j_pos] at hrad'
      rcases ha with ⟨hr_nn, hdist_le, hp1, hp2⟩
      have hrad_ge := roundRUVal_fin_ge M (add_nonneg (mul_nonneg hr_nn h2j_pos.le) (zpow_nonneg (by norm_num) (-1000))) hrad'
      have hr'_nn : 0 ≤ r' := by nlinarith [zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-1000)]
      have hre : ((((2 : ℝ) ^ j : ℝ) : ℂ) * x).re = (2 : ℝ) ^ j * x.re := by
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have him : ((((2 : ℝ) ^ j : ℝ) : ℂ) * x).im = (2 : ℝ) ^ j * x.im := by
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      set dist := Real.sqrt (partErrSq a.hi a.lo x.re + partErrSq a.ihi a.ilo x.im)
      set dl := r - dist
      have hdist_sq : partErr a.hi a.lo x.re ^ 2 + partErr a.ihi a.ilo x.im ^ 2 = dist ^ 2 := by
        rw [← partErr_sq_eq, ← partErr_sq_eq, Real.sq_sqrt (add_nonneg (partErrSq_nonneg _ _ _) (partErrSq_nonneg _ _ _))]
      have he1_le : partErr a.hi a.lo x.re ≤ r := by
        nlinarith [partErr_nonneg a.hi a.lo x.re, partErr_nonneg a.ihi a.ilo x.im, Real.sqrt_nonneg (partErrSq a.hi a.lo x.re + partErrSq a.ihi a.ilo x.im)]
      have he2_le : partErr a.ihi a.ilo x.im ≤ r := by
        nlinarith [partErr_nonneg a.hi a.lo x.re, partErr_nonneg a.ihi a.ilo x.im, Real.sqrt_nonneg (partErrSq a.hi a.lo x.re + partErrSq a.ihi a.ilo x.im)]
      have ⟨hp1', he1'⟩ := part_scale2_pos_wide M keepLow j hf a.hi a.lo r dl r' (dl * (2 : ℝ) ^ j) x.re hr_nn hr' hrad_ge le_rfl hp1 he1_le
      have ⟨hp2', he2'⟩ := part_scale2_pos_wide M keepLow j hf a.ihi a.ilo r dl r' (dl * (2 : ℝ) ^ j) x.im hr_nn hr' hrad_ge le_rfl hp2 he2_le
      set δ : ℝ := (2 : ℝ) ^ (-1019 : ℤ)
      have hδ_nn : 0 ≤ δ := zpow_nonneg (by norm_num) (-1019)
      set dist' : ℝ := Real.sqrt (partErrSq (M.mul_rn a.hi (.finite ((2 : ℝ) ^ j) hf))
          (scaledLowPart M keepLow (M.mul_rn a.hi (.finite ((2 : ℝ) ^ j) hf)) a.lo (.finite ((2 : ℝ) ^ j) hf)) ((2 : ℝ) ^ j * x.re) +
          partErrSq (M.mul_rn a.ihi (.finite ((2 : ℝ) ^ j) hf))
          (scaledLowPart M keepLow (M.mul_rn a.ihi (.finite ((2 : ℝ) ^ j) hf)) a.ilo (.finite ((2 : ℝ) ^ j) hf)) ((2 : ℝ) ^ j * x.im))
      have hdist'_le : dist' ≤ (2 : ℝ) ^ j * dist + 2 * δ := by
        refine (Real.sqrt_le_left (by positivity [Real.sqrt_nonneg (partErrSq a.hi a.lo x.re + partErrSq a.ihi a.ilo x.im)])).mpr ?_
        rw [partErr_sq_eq, partErr_sq_eq]
        have h1_sq := pow_le_pow_left₀ (partErr_nonneg _ _ _) he1' 2
        have h2_sq := pow_le_pow_left₀ (partErr_nonneg _ _ _) he2' 2
        have hsum_le : partErr a.hi a.lo x.re + partErr a.ihi a.ilo x.im ≤ 2 * dist := by
          nlinarith [sq_nonneg (partErr a.hi a.lo x.re - partErr a.ihi a.ilo x.im),
            Real.sqrt_nonneg (partErrSq a.hi a.lo x.re + partErrSq a.ihi a.ilo x.im)]
        have hcross : (2 : ℝ) ^ j * (partErr a.hi a.lo x.re + partErr a.ihi a.ilo x.im) ≤ (2 : ℝ) ^ j * (2 * dist) :=
          mul_le_mul_of_nonneg_left hsum_le h2j_pos.le
        have h2d := mul_le_mul_of_nonneg_right hcross hδ_nn
        have hsq_exp : ((2 : ℝ) ^ j * partErr a.hi a.lo x.re + δ) ^ 2 + ((2 : ℝ) ^ j * partErr a.ihi a.ilo x.im + δ) ^ 2 =
            ((2 : ℝ) ^ j) ^ 2 * (partErr a.hi a.lo x.re ^ 2 + partErr a.ihi a.ilo x.im ^ 2) +
            2 * ((2 : ℝ) ^ j * (partErr a.hi a.lo x.re + partErr a.ihi a.ilo x.im)) * δ + 2 * δ ^ 2 := by ring
        rw [hdist_sq] at hsq_exp
        have hrhs : ((2 : ℝ) ^ j * dist + 2 * δ) ^ 2 =
            ((2 : ℝ) ^ j) ^ 2 * dist ^ 2 + 2 * ((2 : ℝ) ^ j * (2 * dist)) * δ + 4 * δ ^ 2 := by ring
        have h2d2 : 2 * δ ^ 2 ≤ 4 * δ ^ 2 := by linarith [sq_nonneg δ]
        linarith
      have h2δ' : 2 * δ ≤ (2 : ℝ) ^ (-1000 : ℤ) := two_delta_le_pow1000
      have hdist_mul : (2 : ℝ) ^ j * dist ≤ (2 : ℝ) ^ j * r := mul_le_mul_of_nonneg_left hdist_le h2j_pos.le
      have hdist'_r' : dist' ≤ r' := by linarith
      have hdl'_ge : dl * (2 : ℝ) ^ j ≤ r' - dist' := by dsimp [dl]; linarith
      rw [hre, him]
      exact ⟨hr'_nn, hdist'_r', widePart_mono hr' le_rfl hdl'_ge hp1', widePart_mono hr' le_rfl hdl'_ge hp2'⟩

lemma wide_rnd_15 (M : ArithModel) (keepLow : Bool) (f : Float64Val) (hf_pow : IsPow2Float64 f) :
    (∀ (a : RealBall) (x : ℝ), WideValidReal a x →
      WideValidReal (ballScale2Real M keepLow a f) (f.val * x)) ∧
    (∀ (a : ComplexBall) (x : ℂ), WideValidComplex a x →
      WideValidComplex (ballScale2Complex M keepLow a f) ((f.val : ℂ) * x)) := by
  rcases hf_pow with ⟨s, j, hf, hs, rfl⟩
  rcases hs with rfl | rfl
  · have hf1 : IsFloat64 ((2 : ℝ) ^ j) := by simpa using hf
    have heq : Float64Val.finite ((1 : ℝ) * (2 : ℝ) ^ j) hf = Float64Val.finite ((2 : ℝ) ^ j) hf1 := by congr 1; ring
    rw [heq]; simp only [Float64Val.val]
    exact ⟨ballScale2Real_pos_wide M keepLow j hf1, ballScale2Complex_pos_wide M keepLow j hf1⟩
  · have hpos : IsFloat64 ((2 : ℝ) ^ j) := by simpa using isFloat64_neg hf
    have hneg_val : (-1 : ℝ) * (2 : ℝ) ^ j = -((2 : ℝ) ^ j) := by ring
    have hfn : Float64Val.finite ((-1 : ℝ) * (2 : ℝ) ^ j) hf = Float64Val.finite (-((2 : ℝ) ^ j)) (by rwa [← hneg_val]) := by congr 1
    constructor
    · intro a x ha
      have hscale_eq : ballScale2Real M keepLow a (.finite ((-1 : ℝ) * (2 : ℝ) ^ j) hf) =
          ballNegReal (ballScale2Real M keepLow a (.finite ((2 : ℝ) ^ j) hpos)) := by
        unfold ballScale2Real ballNegReal; rw [hfn]
        simp only [mul_rn_neg_fin M _ ((2 : ℝ) ^ j) hpos _, scaledLowPart_neg_fin M keepLow _ _ ((2 : ℝ) ^ j) hpos _,
          abs_neg_float64 ((2 : ℝ) ^ j) hpos _]
      rw [hscale_eq]; simp only [Float64Val.val, neg_mul, one_mul]
      exact wideValidReal_neg (ballScale2Real_pos_wide M keepLow j hpos a x ha)
    · intro a x ha
      have hscale_eq : ballScale2Complex M keepLow a (.finite ((-1 : ℝ) * (2 : ℝ) ^ j) hf) =
          ballNegComplex (ballScale2Complex M keepLow a (.finite ((2 : ℝ) ^ j) hpos)) := by
        unfold ballScale2Complex ballNegComplex; rw [hfn]
        simp only [mul_rn_neg_fin M _ ((2 : ℝ) ^ j) hpos _, scaledLowPart_neg_fin M keepLow _ _ ((2 : ℝ) ^ j) hpos _,
          abs_neg_float64 ((2 : ℝ) ^ j) hpos _]
      rw [hscale_eq]
      change WideValidComplex _ ((((-1 : ℝ) * (2 : ℝ) ^ j : ℝ) : ℂ) * x)
      rw [show (((-1 : ℝ) * (2 : ℝ) ^ j : ℝ) : ℂ) * x = -((((2 : ℝ) ^ j : ℝ) : ℂ) * x) by push_cast; ring]
      exact (wide_rnd_14.2 _ _ (ballScale2Complex_pos_wide M keepLow j hpos a x ha)).1

end NSOrbit.Rnd39Aux3
