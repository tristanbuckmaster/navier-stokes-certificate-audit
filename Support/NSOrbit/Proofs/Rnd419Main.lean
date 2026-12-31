import NSOrbit.Statements.Rnd5aB
import NSOrbit.Proofs.KitFloat
import NSOrbit.Proofs.Rnd400V2Main

open scoped Classical
open NSOrbit.KitFloat
open NSOrbit.Rnd3a NSOrbit.Rnd5a NSOrbit.Rnd5aB

namespace NSOrbit.Rnd419Main

private lemma u_le_exact : u ≤ 11103 / 10 ^ 20 := by
  rw [u_eq]
  norm_num

private lemma mul_rn_isFin_of_abs_le (M : ArithModel) {a b : Float64Val}
    (ha : a.IsFin) (hb : b.IsFin) (h : |a.val * b.val| ≤ omegaMax) :
    (M.mul_rn a b).IsFin :=
  (mul_rn_isFin_iff M).mpr ⟨ha, hb, abs_rn_le_omegaMax M h⟩

private lemma div_rn_isFin_of_abs_le (M : ArithModel) {a b : Float64Val}
    (ha : a.IsFin) (hb : b.IsFin) (hb0 : b.val ≠ 0) (h : |a.val / b.val| ≤ omegaMax) :
    (M.div_rn a b).IsFin := by
  obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin ha
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin hb
  rw [val_finite] at hb0 h
  rw [M.div_rn_fin x hx y hy hb0]
  exact (roundRNVal_isFin_iff M).mpr (abs_rn_le_omegaMax M h)

private lemma mul_rn_rel_err (M : ArithModel) {a b : Float64Val}
    (hNR : InNormRange (a.val * b.val)) (hF : (M.mul_rn a b).IsFin) :
    |(M.mul_rn a b).val - a.val * b.val| ≤ u * |a.val * b.val| := by
  rw [mul_rn_val M hF]
  exact rn_rel_err M hNR.1

private lemma sqrt_rn_rel_err (M : ArithModel) {a : Float64Val}
    (hNR : InNormRange (Real.sqrt a.val)) (hF : (M.sqrt_rn a).IsFin) :
    |(M.sqrt_rn a).val - Real.sqrt a.val| ≤ u * Real.sqrt a.val := by
  rw [sqrt_rn_val M hF]
  have h := rn_rel_err M hNR.1
  rwa [abs_of_nonneg (Real.sqrt_nonneg _)] at h

private lemma hasCount_zero (y : ℝ) : HasCount 0 y y :=
  ⟨1, by simp, by simp, by simp⟩

private lemma mul_rn_posInf_pos (M : ArithModel) {a : Float64Val}
    (ha : a.IsFin) (hpos : 0 < a.val) :
    M.mul_rn .posInf a = .posInf := by
  obtain ⟨s, hs, rfl⟩ := exists_finite_of_isFin ha
  rw [val_finite] at hpos
  rw [M.mul_rn_eq]
  simp [ieeeMul, hpos.ne', hpos]

private lemma nanToInfPos_of_isFin {a : Float64Val} (ha : a.IsFin) :
    nanToInfPos a = a := by
  obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin ha
  rfl

private lemma nanToInfZero_of_isFin {a : Float64Val} (ha : a.IsFin) :
    nanToInfZero a = a := by
  obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin ha
  rfl

private lemma c12_bounds (M : ArithModel) :
    (c12 M).IsFin ∧ (1 - u) * (1 / 10 ^ 12 : ℝ) ≤ (c12 M).val ∧
      (c12 M).val ≤ (1 + u) * (1 / 10 ^ 12 : ℝ) := by
  have hge : (2 : ℝ) ^ (-1022 : ℤ) ≤ (1 / 10 ^ 12 : ℝ) := by
    have h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ (2 : ℝ) ^ (-40 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)
    exact le_trans h1 (by norm_num)
  have hle : |(1 / 10 ^ 12 : ℝ)| ≤ omegaMax := by
    rw [abs_of_nonneg (by norm_num)]
    linarith [one_le_omegaMax]
  have hF : (c12 M).IsFin := by
    unfold c12 toFloat
    exact (roundRNVal_isFin_iff M).mpr (abs_rn_le_omegaMax M hle)
  have hval : (c12 M).val = M.rn (1 / 10 ^ 12 : ℝ) := by
    unfold c12 toFloat
    exact roundRNVal_val M hF
  refine ⟨hF, ?_, ?_⟩ <;> rw [hval]
  · exact rn_ge_of_normal M hge
  · exact rn_le_of_normal M hge

private lemma loFac_bounds (M : ArithModel) :
    let loFac := M.sub_rn float64One (c12 M)
    loFac.IsFin ∧ 0 < loFac.val ∧ loFac.val ≤ 1 - 9000 * u := by
  intro loFac
  obtain ⟨hcF, hcLo, hcHi⟩ := c12_bounds M
  have hule : u ≤ 11103 / 10 ^ 20 := u_le_exact
  have hu_nn : 0 ≤ u := u_nonneg
  have hdiff_abs : |1 - (c12 M).val| ≤ omegaMax := by
    rw [abs_of_nonneg (by linarith only [hcHi, hule])]
    linarith only [hcLo, one_le_omegaMax, hule, hu_nn]
  have hF : loFac.IsFin := (sub_rn_isFin_iff M).mpr
    ⟨isFin_float64One, hcF, by simpa [val_float64One] using abs_rn_le_omegaMax M hdiff_abs⟩
  have herr := sub_rn_rel_err M hF
  rw [val_float64One, abs_of_nonneg (show 0 ≤ 1 - (c12 M).val by linarith only [hcHi, hule])] at herr
  have hlo : (1 - u) * (1 - (1 + u) * (1 / 10 ^ 12 : ℝ)) ≤ loFac.val := by
    have h1 : (1 - u) * (1 - (c12 M).val) ≤ loFac.val := by linarith only [(abs_le.mp herr).1]
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith only [hcHi]) one_sub_u_nonneg) h1
  have hhi : loFac.val ≤ (1 + u) * (1 - (1 - u) * (1 / 10 ^ 12 : ℝ)) := by
    have h1 : loFac.val ≤ (1 + u) * (1 - (c12 M).val) := by linarith only [(abs_le.mp herr).2]
    exact le_trans h1 (mul_le_mul_of_nonneg_left (by linarith only [hcLo]) (by linarith only [hu_nn]))
  refine ⟨hF, ?_, ?_⟩
  · have hpos : (0 : ℝ) < (1 - u) * (1 - (1 + u) * (1 / 10 ^ 12 : ℝ)) := by
      nlinarith only [hule, hu_nn]
    linarith only [hpos, hlo]
  · have hbd : (1 + u) * (1 - (1 - u) * (1 / 10 ^ 12 : ℝ)) ≤ 1 - 9000 * u := by
      nlinarith only [hule, hu_nn]
    linarith only [hhi, hbd]

private lemma hiFac_bounds (M : ArithModel) :
    let hiFac := oneAdd1e12 M
    hiFac.IsFin ∧ 0 < hiFac.val ∧ 1 + 9000 * u ≤ hiFac.val := by
  intro hiFac
  obtain ⟨hcF, hcLo, hcHi⟩ := c12_bounds M
  have hule : u ≤ 11103 / 10 ^ 20 := u_le_exact
  have hu_nn : 0 ≤ u := u_nonneg
  have hsum_abs : |1 + (c12 M).val| ≤ omegaMax := by
    have hnn : 0 ≤ (c12 M).val := le_trans (mul_nonneg one_sub_u_nonneg (by norm_num)) hcLo
    rw [abs_of_nonneg (by linarith only [hnn])]
    linarith only [hcHi, two_le_omegaMax, hule]
  have hF : hiFac.IsFin := (add_rn_isFin_iff M).mpr
    ⟨isFin_float64One, hcF, by simpa [val_float64One] using abs_rn_le_omegaMax M hsum_abs⟩
  have herr := add_rn_rel_err M hF
  have hc_nn : 0 ≤ (c12 M).val := le_trans (mul_nonneg one_sub_u_nonneg (by norm_num)) hcLo
  rw [val_float64One, abs_of_nonneg (show 0 ≤ 1 + (c12 M).val by linarith only [hc_nn])] at herr
  have hlo : (1 - u) * (1 + (1 - u) * (1 / 10 ^ 12 : ℝ)) ≤ hiFac.val := by
    have h1 : (1 - u) * (1 + (c12 M).val) ≤ hiFac.val := by
      dsimp only [hiFac, oneAdd1e12]; linarith only [(abs_le.mp herr).1]
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith only [hcLo]) one_sub_u_nonneg) h1
  have hbd : 1 + 9000 * u ≤ (1 - u) * (1 + (1 - u) * (1 / 10 ^ 12 : ℝ)) := by
    nlinarith only [hule, hu_nn]
  have hge : 1 + 9000 * u ≤ hiFac.val := le_trans hbd hlo
  exact ⟨hF, by linarith only [hge, hu_nn], hge⟩

private lemma r_count3_bounds (M : ArithModel) {L0 b : Float64Val}
    (hL0F : L0.IsFin) (hbF : b.IsFin) (hL0pos : 0 < L0.val)
    (hb0 : 0 ≤ b.val) (hb1 : b.val < 1)
    (hNR1 : InNormRange (L0.val * b.val))
    (hNR2 : InNormRange ((M.mul_rn L0 b).val / (M.sub_rn float64One b).val)) :
    let r := M.div_rn (M.mul_rn L0 b) (M.sub_rn float64One b)
    let rE := L0.val * b.val / (1 - b.val)
    r.IsFin ∧ 0 ≤ r.val ∧ (1 - 3 * u) * rE ≤ r.val ∧ r.val ≤ (1 + 4 * u) * rE := by
  intro r rE
  have hule : u ≤ 11103 / 10 ^ 20 := u_le_exact
  have hu_nn : 0 ≤ u := u_nonneg
  have hnumF : (M.mul_rn L0 b).IsFin := mul_rn_isFin_of_abs_le M hL0F hbF hNR1.2
  have hden_abs : |1 - b.val| ≤ omegaMax := by
    rw [abs_of_nonneg (by linarith only [hb1])]
    linarith only [hb0, one_le_omegaMax]
  have hdenF : (M.sub_rn float64One b).IsFin := (sub_rn_isFin_iff M).mpr
    ⟨isFin_float64One, hbF, by simpa [val_float64One] using abs_rn_le_omegaMax M hden_abs⟩
  have hdenE := sub_rn_rel_err M hdenF
  rw [val_float64One, abs_of_nonneg (show 0 ≤ 1 - b.val by linarith only [hb1])] at hdenE
  have hden_lo : (1 - u) * (1 - b.val) ≤ (M.sub_rn float64One b).val := by
    linarith only [(abs_le.mp hdenE).1]
  have hden_hi : (M.sub_rn float64One b).val ≤ (1 + u) * (1 - b.val) := by
    linarith only [(abs_le.mp hdenE).2]
  have hden_pos : 0 < (M.sub_rn float64One b).val :=
    lt_of_lt_of_le (mul_pos one_sub_u_pos (by linarith only [hb1])) hden_lo
  have hnum_nn : 0 ≤ (M.mul_rn L0 b).val := by
    rw [mul_rn_val M hnumF]
    exact rn_nonneg M (mul_nonneg hL0pos.le hb0)
  have hrF : r.IsFin := div_rn_isFin_of_abs_le M hnumF hdenF hden_pos.ne' hNR2.2
  have hr_nn : 0 ≤ r.val := by
    rw [div_rn_val M hnumF hdenF hrF]
    exact rn_nonneg M (div_nonneg hnum_nn hden_pos.le)
  have hcNum : HasCount 1 (L0.val * b.val) (M.mul_rn L0 b).val := by
    have h := (rnd_400_v2.1 M 0 0 L0.val b.val L0 b hL0pos.le hb0 hL0F hbF
      (hasCount_zero _) (hasCount_zero _)).1 ⟨hNR1.1, hNR1.2⟩
    simpa using h
  have hcDen : HasCount 1 (1 - b.val) (M.sub_rn float64One b).val := by
    have h1mu_pos : 0 < 1 - u := one_sub_u_pos
    have hinv_ge : 1 + u ≤ (1 - u)⁻¹ := by
      rw [le_inv_comm₀ (by linarith only [hu_nn]) h1mu_pos]
      have : (1 - u) * (1 + u) ≤ 1 := by nlinarith only [hu_nn]
      have h1u_pos : 0 < 1 + u := by linarith only [hu_nn]
      have := (le_div_iff₀ h1u_pos).mpr this
      simpa [one_div] using this
    refine ⟨(M.sub_rn float64One b).val / (1 - b.val), ?_, ?_, ?_⟩
    · rw [pow_one, le_div_iff₀ (by linarith only [hb1])]; exact hden_lo
    · rw [pow_one]
      have h1 : (M.sub_rn float64One b).val / (1 - b.val) ≤ 1 + u :=
        (div_le_iff₀ (by linarith only [hb1])).mpr hden_hi
      exact le_trans h1 hinv_ge
    · field_simp [show (1 - b.val : ℝ) ≠ 0 by linarith only [hb1]]
  have hcR : HasCount 3 rE r.val := by
    have h := (rnd_400_v2.1 M 1 1 (L0.val * b.val) (1 - b.val) (M.mul_rn L0 b)
      (M.sub_rn float64One b) (mul_nonneg hL0pos.le hb0) (by linarith only [hb1])
      hnumF hdenF hcNum hcDen).2 (by linarith only [hb1]) ⟨hNR2.1, hNR2.2⟩
    simpa [r, rE] using h
  obtain ⟨rho, hrhoLo, hrhoHi, hreq⟩ := hcR
  have hf := rnd_400_v2.2.2.2.2.2 3 (by push_cast; linarith only [hule])
  have hlo_f : 1 - 3 * u ≤ rho := by
    have h1 : 1 - 3 * u ≤ (1 - u) ^ 3 := by simpa using hf.1
    exact le_trans h1 hrhoLo
  have hhi_f : rho ≤ 1 + 4 * u := by
    have h1 : ((1 - u) ^ 3)⁻¹ ≤ 1 + 3 * u + 2 * 3 ^ 2 * u ^ 2 := by simpa using hf.2
    have h2 : 1 + 3 * u + 2 * (3 : ℝ) ^ 2 * u ^ 2 ≤ 1 + 4 * u := by nlinarith only [hule, hu_nn]
    exact le_trans hrhoHi (le_trans h1 h2)
  have hrE_nn : 0 ≤ rE := div_nonneg (mul_nonneg hL0pos.le hb0) (by linarith only [hb1])
  refine ⟨hrF, hr_nn, ?_, ?_⟩ <;> rw [hreq]
  · nlinarith only [hlo_f, hrE_nn]
  · nlinarith only [hhi_f, hrE_nn]

private lemma one_sub_sq_bounds (M : ArithModel) {x : Float64Val}
    (hxF : x.IsFin) (hx0 : 0 ≤ x.val) (hx1 : x.val ≤ 1)
    (hgap : 0 < x.val → x.val < 1 → 1 / 10 ^ 4 ≤ 1 - x.val)
    (hNR : InNormRange (x.val * x.val)) :
    let y' := M.sub_rn float64One (M.mul_rn x x)
    let y := 1 - x.val ^ 2
    y'.IsFin ∧ 0 ≤ y'.val ∧
      (1 - 10002 * u) * y ≤ y'.val ∧ y'.val ≤ (1 + 10002 * u) * y := by
  intro y' y
  have hule : u ≤ 11103 / 10 ^ 20 := u_le_exact
  have hu_nn : 0 ≤ u := u_nonneg
  have hxx_abs : |x.val * x.val| ≤ omegaMax := hNR.2
  have hxxF : (M.mul_rn x x).IsFin := mul_rn_isFin_of_abs_le M hxF hxF hxx_abs
  have hxx_nn : 0 ≤ (M.mul_rn x x).val := by
    rw [mul_rn_val M hxxF]; exact rn_nonneg M (mul_nonneg hx0 hx0)
  have hxx_le1 : (M.mul_rn x x).val ≤ 1 := by
    rw [mul_rn_val M hxxF]
    exact rn_le_of_le M isFloat64Unbounded_one (by nlinarith only [hx0, hx1])
  have hy'_abs : |1 - (M.mul_rn x x).val| ≤ omegaMax := by
    rw [abs_of_nonneg (by linarith only [hxx_le1])]
    linarith only [hxx_nn, one_le_omegaMax]
  have hy'F : y'.IsFin := (sub_rn_isFin_iff M).mpr
    ⟨isFin_float64One, hxxF, by simpa [val_float64One] using abs_rn_le_omegaMax M hy'_abs⟩
  have hy'_nn : 0 ≤ y'.val := by
    rw [sub_rn_val M hy'F, val_float64One]
    exact rn_nonneg M (by linarith only [hxx_le1])
  by_cases h0 : x.val = 0
  · have hs0 : (M.mul_rn x x).val = 0 := by
      rw [mul_rn_val M hxxF, h0, zero_mul, rn_zero]
    have hy'1 : y'.val = 1 := by
      rw [sub_rn_val M hy'F, val_float64One, hs0, sub_zero, rn_one]
    have hy1 : y = 1 := by dsimp [y]; rw [h0]; norm_num
    refine ⟨hy'F, hy'_nn, ?_, ?_⟩ <;> rw [hy'1, hy1] <;> linarith only [hu_nn]
  · by_cases h1 : x.val = 1
    · have hs1 : (M.mul_rn x x).val = 1 := by
        rw [mul_rn_val M hxxF, h1, mul_one, rn_one]
      have hy'0 : y'.val = 0 := by
        rw [sub_rn_val M hy'F, val_float64One, hs1, sub_self, rn_zero]
      have hy0 : y = 0 := by dsimp [y]; rw [h1]; norm_num
      refine ⟨hy'F, hy'_nn, ?_, ?_⟩ <;> rw [hy'0, hy0] <;> simp
    · have hx_pos : 0 < x.val := lt_of_le_of_ne hx0 (Ne.symm h0)
      have hx_lt1 : x.val < 1 := lt_of_le_of_ne hx1 h1
      have hg := hgap hx_pos hx_lt1
      have hy_pos : 0 < y := by dsimp [y]; nlinarith only [hx_pos, hx_lt1]
      have hx2_le : x.val ^ 2 ≤ 10 ^ 4 * y := by
        have h1y : 1 ≤ 10 ^ 4 * (1 - x.val) := by linarith only [hg]
        have h2y : 1 - x.val ≤ y := by dsimp [y]; nlinarith only [hx_pos, hx_lt1]
        nlinarith only [hx_pos, hx_lt1, h1y, h2y]
      have hsE := mul_rn_rel_err M hNR hxxF
      rw [abs_of_nonneg (mul_nonneg hx0 hx0)] at hsE
      have hsq_eq : x.val * x.val = x.val ^ 2 := by ring
      rw [hsq_eq] at hsE
      have hs_err_y : |(1 - (M.mul_rn x x).val) - y| ≤ 10 ^ 4 * u * y := by
        have heq : (1 - (M.mul_rn x x).val) - y = -((M.mul_rn x x).val - x.val ^ 2) := by
          dsimp [y]; ring
        rw [heq, abs_neg]
        have := mul_le_mul_of_nonneg_left hx2_le hu_nn
        linarith only [hsE, this]
      have hy'E := sub_rn_rel_err M hy'F
      rw [val_float64One, abs_of_nonneg (show 0 ≤ 1 - (M.mul_rn x x).val by linarith only [hxx_le1])] at hy'E
      have ht_lo : (1 - 10 ^ 4 * u) * y ≤ 1 - (M.mul_rn x x).val := by
        linarith only [(abs_le.mp hs_err_y).1]
      have ht_hi : 1 - (M.mul_rn x x).val ≤ (1 + 10 ^ 4 * u) * y := by
        linarith only [(abs_le.mp hs_err_y).2]
      have hy'_lo : (1 - u) * ((1 - 10 ^ 4 * u) * y) ≤ y'.val := by
        have h1 : (1 - u) * (1 - (M.mul_rn x x).val) ≤ y'.val := by linarith only [(abs_le.mp hy'E).1]
        exact le_trans (mul_le_mul_of_nonneg_left ht_lo one_sub_u_nonneg) h1
      have hy'_hi : y'.val ≤ (1 + u) * ((1 + 10 ^ 4 * u) * y) := by
        have h1 : y'.val ≤ (1 + u) * (1 - (M.mul_rn x x).val) := by linarith only [(abs_le.mp hy'E).2]
        exact le_trans h1 (mul_le_mul_of_nonneg_left ht_hi (by linarith only [hu_nn]))
      refine ⟨hy'F, hy'_nn, ?_, ?_⟩
      · have hfac : 1 - 10002 * u ≤ (1 - u) * (1 - 10 ^ 4 * u) := by nlinarith only [hu_nn]
        have := mul_le_mul_of_nonneg_right hfac hy_pos.le
        linarith only [this, hy'_lo]
      · have hfac : (1 + u) * (1 + 10 ^ 4 * u) ≤ 1 + 10002 * u := by nlinarith only [hule, hu_nn]
        have := mul_le_mul_of_nonneg_right hfac hy_pos.le
        linarith only [this, hy'_hi]

private lemma sqrt_one_sub_sq_bounds (M : ArithModel) {x : Float64Val}
    (hxF : x.IsFin) (hx0 : 0 ≤ x.val) (hx1 : x.val ≤ 1)
    (hgap : 0 < x.val → x.val < 1 → 1 / 10 ^ 4 ≤ 1 - x.val)
    (hNR1 : InNormRange (x.val * x.val))
    (hNR2 : InNormRange (Real.sqrt (M.sub_rn float64One (M.mul_rn x x)).val)) :
    let y' := M.sub_rn float64One (M.mul_rn x x)
    let s := M.sqrt_rn y'
    let sy := Real.sqrt (1 - x.val ^ 2)
    s.IsFin ∧ 0 ≤ s.val ∧ (1 - 5004 * u) * sy ≤ s.val ∧ s.val ≤ (1 + 5004 * u) * sy := by
  intro y' s sy
  have hule : u ≤ 11103 / 10 ^ 20 := u_le_exact
  have hu_nn : 0 ≤ u := u_nonneg
  obtain ⟨hy'F, hy'_nn, hy'_lo, hy'_hi⟩ := one_sub_sq_bounds M hxF hx0 hx1 hgap hNR1
  have hsF : s.IsFin := by
    obtain ⟨v, hv, hvEq⟩ := exists_finite_of_isFin hy'F
    have hv_nn : 0 ≤ v := by rwa [hvEq, val_finite] at hy'_nn
    change (M.sqrt_rn (M.sub_rn float64One (M.mul_rn x x))).IsFin
    rw [hvEq, M.sqrt_rn_eq]; dsimp only
    rw [if_pos hv_nn]
    refine (roundRNVal_isFin_iff M).mpr (abs_rn_le_omegaMax M ?_)
    have h2 : |Real.sqrt (M.sub_rn float64One (M.mul_rn x x)).val| ≤ omegaMax := hNR2.2
    rwa [hvEq, val_finite] at h2
  have hs_nn : 0 ≤ s.val := by
    rw [sqrt_rn_val M hsF]; exact rn_nonneg M (Real.sqrt_nonneg _)
  have hsE := sqrt_rn_rel_err M hNR2 hsF
  have hy_nn : 0 ≤ 1 - x.val ^ 2 := by nlinarith only [hx0, hx1]
  have hrt_lo : (1 - 5002 * u) * sy ≤ Real.sqrt y'.val := by
    have hsq : ((1 - 5002 * u) * sy) ^ 2 ≤ y'.val := by
      have h1 : (1 - 5002 * u) ^ 2 ≤ 1 - 10002 * u := by nlinarith only [hule, hu_nn]
      calc ((1 - 5002 * u) * sy) ^ 2
          = (1 - 5002 * u) ^ 2 * sy ^ 2 := by ring
        _ = (1 - 5002 * u) ^ 2 * (1 - x.val ^ 2) := by rw [Real.sq_sqrt hy_nn]
        _ ≤ (1 - 10002 * u) * (1 - x.val ^ 2) := mul_le_mul_of_nonneg_right h1 hy_nn
        _ ≤ y'.val := hy'_lo
    exact Real.le_sqrt_of_sq_le hsq
  have hrt_hi : Real.sqrt y'.val ≤ (1 + 5002 * u) * sy := by
    have hsq : y'.val ≤ ((1 + 5002 * u) * sy) ^ 2 := by
      have h1 : 1 + 10002 * u ≤ (1 + 5002 * u) ^ 2 := by nlinarith only [hu_nn]
      calc y'.val
          ≤ (1 + 10002 * u) * (1 - x.val ^ 2) := hy'_hi
        _ ≤ (1 + 5002 * u) ^ 2 * (1 - x.val ^ 2) := mul_le_mul_of_nonneg_right h1 hy_nn
        _ = (1 + 5002 * u) ^ 2 * sy ^ 2 := by rw [Real.sq_sqrt hy_nn]
        _ = ((1 + 5002 * u) * sy) ^ 2 := by ring
    exact Real.sqrt_le_iff.mpr ⟨mul_nonneg (by linarith only [hu_nn]) (Real.sqrt_nonneg _), hsq⟩
  have hs_lo : (1 - u) * ((1 - 5002 * u) * sy) ≤ s.val := by
    have h1 : (1 - u) * Real.sqrt y'.val ≤ s.val := by linarith only [(abs_le.mp hsE).1]
    exact le_trans (mul_le_mul_of_nonneg_left hrt_lo one_sub_u_nonneg) h1
  have hs_hi : s.val ≤ (1 + u) * ((1 + 5002 * u) * sy) := by
    have h1 : s.val ≤ (1 + u) * Real.sqrt y'.val := by linarith only [(abs_le.mp hsE).2]
    exact le_trans h1 (mul_le_mul_of_nonneg_left hrt_hi (by linarith only [hu_nn]))
  refine ⟨hsF, hs_nn, ?_, ?_⟩
  · have hfac : 1 - 5004 * u ≤ (1 - u) * (1 - 5002 * u) := by nlinarith only [hu_nn]
    have := mul_le_mul_of_nonneg_right hfac (Real.sqrt_nonneg (1 - x.val ^ 2))
    linarith only [this, hs_lo]
  · have hfac : (1 + u) * (1 + 5002 * u) ≤ 1 + 5004 * u := by nlinarith only [hule, hu_nn]
    have := mul_le_mul_of_nonneg_right hfac (Real.sqrt_nonneg (1 - x.val ^ 2))
    linarith only [this, hs_hi]

private lemma fle_of_isFin_le {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin)
    (h : a.val ≤ b.val) : fle a b := by
  obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin ha
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin hb
  rw [val_finite, val_finite] at h
  rcases lt_or_eq_of_le h with hlt | heq
  · exact Or.inl hlt
  · subst heq; exact Or.inr ⟨rfl, by simp⟩

private lemma fle_posInf_of_isFin {a : Float64Val} (ha : a.IsFin) : fle a .posInf := by
  obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin ha
  exact Or.inl trivial

end NSOrbit.Rnd419Main

namespace NSOrbit

open NSOrbit.KitFloat NSOrbit.Rnd3a NSOrbit.Rnd5a NSOrbit.Rnd5aB NSOrbit.Rnd419Main

theorem rnd_419 : RND_419 := by
  intro M L0 bi bnext xj xnext r1 r2 z1 z2 H topRing R x
    hL0F hbiF hbnF hxjF hxnF hr1F hr2F hz1F hz2F hHF
    hL0pos hbi0 hbibn hbn1 htop_iff hxj0 hxjxn hxn1 hxjGap hxnGap
    hR_lo hR_hi hx_lo hx_hi
    mc rLo rHi oneMR oneML loFac hiFac rho z
    hmc1F hmc3F hTopF
    hNR_Lbi hNR_rLo hNR_xn2 hNR_xj2 hNR_sR hNR_sL hNR_rLosR hNR_rhoLo hNR_rLoxj hNR_zLo
  have hule : u ≤ 11103 / 10 ^ 20 := u_le_exact
  have hu_nn : 0 ≤ u := u_nonneg
  obtain ⟨hloFacF, hloFac_pos, hloFac_hi⟩ := loFac_bounds M
  obtain ⟨hhiFacF, hhiFac_pos, hhiFac_lo⟩ := hiFac_bounds M
  have hbi1 : bi.val < 1 := lt_of_lt_of_le hbibn hbn1
  obtain ⟨hrLoF, hrLo_nn, _, hrLo_hi⟩ :=
    r_count3_bounds M hL0F hbiF hL0pos hbi0 hbi1 hNR_Lbi hNR_rLo
  obtain ⟨hsRF, hsR_nn, _, hsR_hi⟩ :=
    sqrt_one_sub_sq_bounds M hxnF (le_trans hxj0 hxjxn.le) hxn1 (fun _ hlt => hxnGap hlt) hNR_xn2 hNR_sR
  obtain ⟨hsLF, hsL_nn, hsL_lo, _⟩ :=
    sqrt_one_sub_sq_bounds M hxjF hxj0 (le_trans hxjxn.le hxn1) (fun hpos _ => hxjGap hpos) hNR_xj2 hNR_sL
  have hR_nn : 0 ≤ R := le_trans (div_nonneg (mul_nonneg hL0pos.le hbi0) (by linarith only [hbi1])) hR_lo

  have hrhoLo_le : mc.1.val ≤ rho := by
    have hp1F : (M.mul_rn rLo (M.sqrt_rn oneMR)).IsFin := (mul_rn_isFin_args M hmc1F).1
    have hp1E := mul_rn_rel_err M hNR_rLosR hp1F
    rw [abs_of_nonneg (mul_nonneg hrLo_nn hsR_nn)] at hp1E
    have hp1_hi : (M.mul_rn rLo (M.sqrt_rn oneMR)).val ≤ (1 + u) * (rLo.val * (M.sqrt_rn oneMR).val) := by
      linarith only [(abs_le.mp hp1E).2]
    have hp1_nn : 0 ≤ (M.mul_rn rLo (M.sqrt_rn oneMR)).val := by
      rw [mul_rn_val M hp1F]; exact rn_nonneg M (mul_nonneg hrLo_nn hsR_nn)
    have hmc1E := mul_rn_rel_err M hNR_rhoLo hmc1F
    rw [abs_of_nonneg (mul_nonneg hp1_nn hloFac_pos.le)] at hmc1E
    have hmc1_hi : mc.1.val ≤ (1 + u) * ((M.mul_rn rLo (M.sqrt_rn oneMR)).val * loFac.val) := by
      change (M.mul_rn (M.mul_rn rLo (M.sqrt_rn oneMR)) loFac).val ≤ _
      linarith only [(abs_le.mp hmc1E).2]
    have hfac : (1 + u) * ((1 + u) * ((1 + 4 * u) * (1 + 5004 * u) * (1 - 9000 * u))) ≤ 1 := by
      have ha : (1 + 4 * u) * (1 + 5004 * u) ≤ 1 + 5009 * u := by nlinarith only [hule, hu_nn]
      have hb : (1 + u) * (1 + u) ≤ 1 + 3 * u := by nlinarith only [hule, hu_nn]
      have hc : (1 + 3 * u) * (1 + 5009 * u) ≤ 1 + 5013 * u := by nlinarith only [hule, hu_nn]
      have hd : (1 + 5013 * u) * (1 - 9000 * u) ≤ 1 := by nlinarith only [hu_nn]
      have h1 : ((1 + u) * (1 + u)) * ((1 + 4 * u) * (1 + 5004 * u)) ≤ 1 + 5013 * u :=
        le_trans (mul_le_mul hb ha (by positivity) (by linarith only [hu_nn])) hc
      calc (1 + u) * ((1 + u) * ((1 + 4 * u) * (1 + 5004 * u) * (1 - 9000 * u)))
          = (((1 + u) * (1 + u)) * ((1 + 4 * u) * (1 + 5004 * u))) * (1 - 9000 * u) := by ring
        _ ≤ (1 + 5013 * u) * (1 - 9000 * u) := mul_le_mul_of_nonneg_right h1 (by linarith only [hule])
        _ ≤ 1 := hd
    have hpr_hi : rLo.val * (M.sqrt_rn oneMR).val ≤
        ((1 + 4 * u) * (1 + 5004 * u)) *
        ((L0.val * bi.val / (1 - bi.val)) * Real.sqrt (1 - xnext.val ^ 2)) := by
      have h := mul_le_mul hrLo_hi hsR_hi hsR_nn
        (mul_nonneg (by linarith only [hu_nn]) (div_nonneg (mul_nonneg hL0pos.le hbi0) (by linarith only [hbi1])))
      calc rLo.val * (M.sqrt_rn oneMR).val
          ≤ ((1 + 4 * u) * (L0.val * bi.val / (1 - bi.val))) *
            ((1 + 5004 * u) * Real.sqrt (1 - xnext.val ^ 2)) := h
        _ = ((1 + 4 * u) * (1 + 5004 * u)) *
            ((L0.val * bi.val / (1 - bi.val)) * Real.sqrt (1 - xnext.val ^ 2)) := by ring
    have hstep1 : (M.mul_rn rLo (M.sqrt_rn oneMR)).val * loFac.val ≤
        ((1 + u) * ((1 + 4 * u) * (1 + 5004 * u) * (1 - 9000 * u))) *
        ((L0.val * bi.val / (1 - bi.val)) * Real.sqrt (1 - xnext.val ^ 2)) := by
      have h1 : (M.mul_rn rLo (M.sqrt_rn oneMR)).val ≤
          (1 + u) * ((1 + 4 * u) * (1 + 5004 * u)) *
          ((L0.val * bi.val / (1 - bi.val)) * Real.sqrt (1 - xnext.val ^ 2)) := by
        have := mul_le_mul_of_nonneg_left hpr_hi (by linarith only [hu_nn] : 0 ≤ 1 + u)
        linarith only [hp1_hi, this]
      have h2 := mul_le_mul h1 hloFac_hi hloFac_pos.le
        (mul_nonneg (mul_nonneg (by linarith only [hu_nn]) (mul_nonneg (by linarith only [hu_nn]) (by linarith only [hu_nn])))
          (mul_nonneg (div_nonneg (mul_nonneg hL0pos.le hbi0) (by linarith only [hbi1])) (Real.sqrt_nonneg _)))
      calc (M.mul_rn rLo (M.sqrt_rn oneMR)).val * loFac.val
          ≤ _ * (1 - 9000 * u) := h2
        _ = _ := by ring
    have hbase_nn : 0 ≤ (L0.val * bi.val / (1 - bi.val)) * Real.sqrt (1 - xnext.val ^ 2) :=
      mul_nonneg (div_nonneg (mul_nonneg hL0pos.le hbi0) (by linarith only [hbi1])) (Real.sqrt_nonneg _)
    have hrho_lo_ex : (L0.val * bi.val / (1 - bi.val)) * Real.sqrt (1 - xnext.val ^ 2) ≤ rho := by
      have hsq : 1 - xnext.val ^ 2 ≤ 1 - x ^ 2 := by nlinarith only [hxj0, hx_lo, hx_hi, hxn1]
      exact mul_le_mul hR_lo (Real.sqrt_le_sqrt hsq) (Real.sqrt_nonneg _) hR_nn
    calc mc.1.val
        ≤ (1 + u) * ((M.mul_rn rLo (M.sqrt_rn oneMR)).val * loFac.val) := hmc1_hi
      _ ≤ (1 + u) * (((1 + u) * ((1 + 4 * u) * (1 + 5004 * u) * (1 - 9000 * u))) *
          ((L0.val * bi.val / (1 - bi.val)) * Real.sqrt (1 - xnext.val ^ 2))) :=
          mul_le_mul_of_nonneg_left hstep1 (by linarith only [hu_nn])
      _ = ((1 + u) * ((1 + u) * ((1 + 4 * u) * (1 + 5004 * u) * (1 - 9000 * u)))) *
          ((L0.val * bi.val / (1 - bi.val)) * Real.sqrt (1 - xnext.val ^ 2)) := by ring
      _ ≤ 1 * ((L0.val * bi.val / (1 - bi.val)) * Real.sqrt (1 - xnext.val ^ 2)) :=
          mul_le_mul_of_nonneg_right hfac hbase_nn
      _ = (L0.val * bi.val / (1 - bi.val)) * Real.sqrt (1 - xnext.val ^ 2) := one_mul _
      _ ≤ rho := hrho_lo_ex

  have hzLo_le : mc.2.2.1.val ≤ z := by
    have hp1F : (M.mul_rn rLo xj).IsFin := (mul_rn_isFin_args M hmc3F).1
    have hp1E := mul_rn_rel_err M hNR_rLoxj hp1F
    rw [abs_of_nonneg (mul_nonneg hrLo_nn hxj0)] at hp1E
    have hp1_hi : (M.mul_rn rLo xj).val ≤ (1 + u) * (rLo.val * xj.val) := by
      linarith only [(abs_le.mp hp1E).2]
    have hp1_nn : 0 ≤ (M.mul_rn rLo xj).val := by
      rw [mul_rn_val M hp1F]; exact rn_nonneg M (mul_nonneg hrLo_nn hxj0)
    have hmc3E := mul_rn_rel_err M hNR_zLo hmc3F
    rw [abs_of_nonneg (mul_nonneg hp1_nn hloFac_pos.le)] at hmc3E
    have hmc3_hi : mc.2.2.1.val ≤ (1 + u) * ((M.mul_rn rLo xj).val * loFac.val) := by
      change (M.mul_rn (M.mul_rn rLo xj) loFac).val ≤ _
      linarith only [(abs_le.mp hmc3E).2]
    have hfac : (1 + u) * ((1 + u) * ((1 + 4 * u) * (1 - 9000 * u))) ≤ 1 := by
      have ha : (1 + u) * (1 + u) ≤ 1 + 3 * u := by nlinarith only [hule, hu_nn]
      have hb : (1 + 3 * u) * (1 + 4 * u) ≤ 1 + 8 * u := by nlinarith only [hule, hu_nn]
      have hc : (1 + 8 * u) * (1 - 9000 * u) ≤ 1 := by nlinarith only [hu_nn]
      have h1 : ((1 + u) * (1 + u)) * (1 + 4 * u) ≤ 1 + 8 * u :=
        le_trans (mul_le_mul_of_nonneg_right ha (by linarith only [hu_nn])) hb
      calc (1 + u) * ((1 + u) * ((1 + 4 * u) * (1 - 9000 * u)))
          = (((1 + u) * (1 + u)) * (1 + 4 * u)) * (1 - 9000 * u) := by ring
        _ ≤ (1 + 8 * u) * (1 - 9000 * u) := mul_le_mul_of_nonneg_right h1 (by linarith only [hule])
        _ ≤ 1 := hc
    have hbase_nn : 0 ≤ (L0.val * bi.val / (1 - bi.val)) * xj.val :=
      mul_nonneg (div_nonneg (mul_nonneg hL0pos.le hbi0) (by linarith only [hbi1])) hxj0
    have hstep1 : (M.mul_rn rLo xj).val * loFac.val ≤
        ((1 + u) * ((1 + 4 * u) * (1 - 9000 * u))) * ((L0.val * bi.val / (1 - bi.val)) * xj.val) := by
      have h1 : (M.mul_rn rLo xj).val ≤ (1 + u) * (1 + 4 * u) * ((L0.val * bi.val / (1 - bi.val)) * xj.val) := by
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrLo_hi hxj0)
          (by linarith only [hu_nn] : 0 ≤ 1 + u)
        linarith only [hp1_hi, this]
      have h2 := mul_le_mul h1 hloFac_hi hloFac_pos.le
        (mul_nonneg (mul_nonneg (by linarith only [hu_nn]) (by linarith only [hu_nn])) hbase_nn)
      calc (M.mul_rn rLo xj).val * loFac.val
          ≤ _ * (1 - 9000 * u) := h2
        _ = _ := by ring
    have hz_lo_ex : (L0.val * bi.val / (1 - bi.val)) * xj.val ≤ z :=
      mul_le_mul hR_lo hx_lo hxj0 hR_nn
    calc mc.2.2.1.val
        ≤ (1 + u) * ((M.mul_rn rLo xj).val * loFac.val) := hmc3_hi
      _ ≤ (1 + u) * (((1 + u) * ((1 + 4 * u) * (1 - 9000 * u))) * ((L0.val * bi.val / (1 - bi.val)) * xj.val)) :=
          mul_le_mul_of_nonneg_left hstep1 (by linarith only [hu_nn])
      _ = ((1 + u) * ((1 + u) * ((1 + 4 * u) * (1 - 9000 * u)))) * ((L0.val * bi.val / (1 - bi.val)) * xj.val) := by ring
      _ ≤ 1 * ((L0.val * bi.val / (1 - bi.val)) * xj.val) := mul_le_mul_of_nonneg_right hfac hbase_nn
      _ = (L0.val * bi.val / (1 - bi.val)) * xj.val := one_mul _
      _ ≤ z := hz_lo_ex

  have hup : (mc.2.1 = .posInf ∨ (mc.2.1.IsFin ∧ rho ≤ mc.2.1.val)) ∧
      (mc.2.2.2 = .posInf ∨ (mc.2.2.2.IsFin ∧ z ≤ mc.2.2.2.val)) := by
    cases htr : topRing
    · obtain ⟨hmc2F, hmc4F, hNR_Lbn, hNR_rHi, hNR_rHisL, hNR_rhoHi, hNR_rHixn, hNR_zHi⟩ := hTopF htr
      have hbn_lt1 : bnext.val < 1 := lt_of_le_of_ne hbn1 (fun heq => by
        have := htop_iff.mpr heq; rw [htr] at this; exact Bool.noConfusion this)
      have hbn0 : 0 ≤ bnext.val := le_trans hbi0 hbibn.le
      set rHi := M.div_rn (M.mul_rn L0 bnext) (M.sub_rn float64One bnext)
      obtain ⟨hrHiF, hrHi_nn, hrHi_lo, _⟩ :=
        r_count3_bounds M hL0F hbnF hL0pos hbn0 hbn_lt1 hNR_Lbn hNR_rHi
      have hp1rF : (M.mul_rn rHi (M.sqrt_rn oneML)).IsFin :=
        mul_rn_isFin_of_abs_le M hrHiF hsLF hNR_rHisL.2
      have hp1zF : (M.mul_rn rHi xnext).IsFin :=
        mul_rn_isFin_of_abs_le M hrHiF hxnF hNR_rHixn.2
      have hmc2_eq : mc.2.1 = M.mul_rn (M.mul_rn rHi (M.sqrt_rn oneML)) hiFac := by
        simp only [mc, meshCorners, htr, Bool.false_eq_true, ↓reduceIte, rHi, oneML, hiFac,
          nanToInfPos_of_isFin hp1rF]
      have hmc4_eq : mc.2.2.2 = M.mul_rn (M.mul_rn rHi xnext) hiFac := by
        simp only [mc, meshCorners, htr, Bool.false_eq_true, ↓reduceIte, rHi, hiFac,
          nanToInfZero_of_isFin hp1zF]
      have hrho_up : rho ≤ mc.2.1.val := by
        have hp1E := mul_rn_rel_err M hNR_rHisL hp1rF
        rw [abs_of_nonneg (mul_nonneg hrHi_nn hsL_nn)] at hp1E
        have hp1_lo : (1 - u) * (rHi.val * (M.sqrt_rn oneML).val) ≤ (M.mul_rn rHi (M.sqrt_rn oneML)).val := by
          linarith only [(abs_le.mp hp1E).1]
        have hp1_nn : 0 ≤ (M.mul_rn rHi (M.sqrt_rn oneML)).val :=
          le_trans (mul_nonneg one_sub_u_nonneg (mul_nonneg hrHi_nn hsL_nn)) hp1_lo
        have hmc2E := mul_rn_rel_err M hNR_rhoHi (by simpa only [hmc2_eq] using hmc2F)
        rw [abs_of_nonneg (mul_nonneg hp1_nn hhiFac_pos.le)] at hmc2E
        have hmc2_lo : (1 - u) * ((M.mul_rn rHi (M.sqrt_rn oneML)).val * hiFac.val) ≤ mc.2.1.val := by
          rw [hmc2_eq]; linarith only [(abs_le.mp hmc2E).1]
        have hfac : 1 ≤ (1 - u) * ((1 - u) * ((1 - 3 * u) * (1 - 5004 * u) * (1 + 9000 * u))) := by
          have ha : 1 - 5007 * u ≤ (1 - 3 * u) * (1 - 5004 * u) := by nlinarith only [hu_nn]
          have hb : 1 - 2 * u ≤ (1 - u) * (1 - u) := by nlinarith only [hu_nn]
          have hc : 1 - 5009 * u ≤ (1 - 2 * u) * (1 - 5007 * u) := by nlinarith only [hu_nn]
          have hd : 1 ≤ (1 - 5009 * u) * (1 + 9000 * u) := by nlinarith only [hule, hu_nn]
          have h1 : 1 - 5009 * u ≤ ((1 - u) * (1 - u)) * ((1 - 3 * u) * (1 - 5004 * u)) :=
            le_trans hc (mul_le_mul hb ha (by linarith only [hule]) (mul_nonneg one_sub_u_nonneg one_sub_u_nonneg))
          calc (1 : ℝ)
              ≤ (1 - 5009 * u) * (1 + 9000 * u) := hd
            _ ≤ (((1 - u) * (1 - u)) * ((1 - 3 * u) * (1 - 5004 * u))) * (1 + 9000 * u) :=
                mul_le_mul_of_nonneg_right h1 (by linarith only [hu_nn])
            _ = (1 - u) * ((1 - u) * ((1 - 3 * u) * (1 - 5004 * u) * (1 + 9000 * u))) := by ring
        have hpr_lo : ((1 - 3 * u) * (1 - 5004 * u)) *
            ((L0.val * bnext.val / (1 - bnext.val)) * Real.sqrt (1 - xj.val ^ 2)) ≤
            rHi.val * (M.sqrt_rn oneML).val := by
          have h := mul_le_mul hrHi_lo hsL_lo
            (mul_nonneg (by linarith only [hule] : 0 ≤ 1 - 5004 * u) (Real.sqrt_nonneg _)) hrHi_nn
          calc ((1 - 3 * u) * (1 - 5004 * u)) *
                ((L0.val * bnext.val / (1 - bnext.val)) * Real.sqrt (1 - xj.val ^ 2))
              = ((1 - 3 * u) * (L0.val * bnext.val / (1 - bnext.val))) *
                ((1 - 5004 * u) * Real.sqrt (1 - xj.val ^ 2)) := by ring
            _ ≤ rHi.val * (M.sqrt_rn oneML).val := h
        have hbase_nn : 0 ≤ (L0.val * bnext.val / (1 - bnext.val)) * Real.sqrt (1 - xj.val ^ 2) :=
          mul_nonneg (div_nonneg (mul_nonneg hL0pos.le hbn0) (by linarith only [hbn_lt1])) (Real.sqrt_nonneg _)
        have hstep1 : ((1 - u) * ((1 - 3 * u) * (1 - 5004 * u) * (1 + 9000 * u))) *
            ((L0.val * bnext.val / (1 - bnext.val)) * Real.sqrt (1 - xj.val ^ 2)) ≤
            (M.mul_rn rHi (M.sqrt_rn oneML)).val * hiFac.val := by
          have h1 : (1 - u) * ((1 - 3 * u) * (1 - 5004 * u)) *
              ((L0.val * bnext.val / (1 - bnext.val)) * Real.sqrt (1 - xj.val ^ 2)) ≤
              (M.mul_rn rHi (M.sqrt_rn oneML)).val := by
            have := mul_le_mul_of_nonneg_left hpr_lo one_sub_u_nonneg
            linarith only [hp1_lo, this]
          have h2 := mul_le_mul h1 hhiFac_lo (by linarith only [hu_nn] : 0 ≤ 1 + 9000 * u) hp1_nn
          calc ((1 - u) * ((1 - 3 * u) * (1 - 5004 * u) * (1 + 9000 * u))) *
                ((L0.val * bnext.val / (1 - bnext.val)) * Real.sqrt (1 - xj.val ^ 2))
              = _ * (1 + 9000 * u) := by ring
            _ ≤ _ := h2
        have hrho_hi_ex : rho ≤ (L0.val * bnext.val / (1 - bnext.val)) * Real.sqrt (1 - xj.val ^ 2) := by
          have hsq : 1 - x ^ 2 ≤ 1 - xj.val ^ 2 := by nlinarith only [hxj0, hx_lo, hx_hi, hxn1]
          exact mul_le_mul (hR_hi htr) (Real.sqrt_le_sqrt hsq) (Real.sqrt_nonneg _)
            (div_nonneg (mul_nonneg hL0pos.le hbn0) (by linarith only [hbn_lt1]))
        calc rho
            ≤ (L0.val * bnext.val / (1 - bnext.val)) * Real.sqrt (1 - xj.val ^ 2) := hrho_hi_ex
          _ = 1 * ((L0.val * bnext.val / (1 - bnext.val)) * Real.sqrt (1 - xj.val ^ 2)) := (one_mul _).symm
          _ ≤ ((1 - u) * ((1 - u) * ((1 - 3 * u) * (1 - 5004 * u) * (1 + 9000 * u)))) *
              ((L0.val * bnext.val / (1 - bnext.val)) * Real.sqrt (1 - xj.val ^ 2)) :=
              mul_le_mul_of_nonneg_right hfac hbase_nn
          _ = (1 - u) * (((1 - u) * ((1 - 3 * u) * (1 - 5004 * u) * (1 + 9000 * u))) *
              ((L0.val * bnext.val / (1 - bnext.val)) * Real.sqrt (1 - xj.val ^ 2))) := by ring
          _ ≤ (1 - u) * ((M.mul_rn rHi (M.sqrt_rn oneML)).val * hiFac.val) :=
              mul_le_mul_of_nonneg_left hstep1 one_sub_u_nonneg
          _ ≤ mc.2.1.val := hmc2_lo
      have hz_up : z ≤ mc.2.2.2.val := by
        have hp1E := mul_rn_rel_err M hNR_rHixn hp1zF
        have hxn0 : 0 ≤ xnext.val := le_trans hxj0 hxjxn.le
        rw [abs_of_nonneg (mul_nonneg hrHi_nn hxn0)] at hp1E
        have hp1_lo : (1 - u) * (rHi.val * xnext.val) ≤ (M.mul_rn rHi xnext).val := by
          linarith only [(abs_le.mp hp1E).1]
        have hp1_nn : 0 ≤ (M.mul_rn rHi xnext).val :=
          le_trans (mul_nonneg one_sub_u_nonneg (mul_nonneg hrHi_nn hxn0)) hp1_lo
        have hmc4E := mul_rn_rel_err M hNR_zHi (by simpa only [hmc4_eq] using hmc4F)
        rw [abs_of_nonneg (mul_nonneg hp1_nn hhiFac_pos.le)] at hmc4E
        have hmc4_lo : (1 - u) * ((M.mul_rn rHi xnext).val * hiFac.val) ≤ mc.2.2.2.val := by
          rw [hmc4_eq]; linarith only [(abs_le.mp hmc4E).1]
        have hfac : 1 ≤ (1 - u) * ((1 - u) * ((1 - 3 * u) * (1 + 9000 * u))) := by
          have ha : 1 - 2 * u ≤ (1 - u) * (1 - u) := by nlinarith only [hu_nn]
          have hb : 1 - 5 * u ≤ (1 - 2 * u) * (1 - 3 * u) := by nlinarith only [hu_nn]
          have hc : 1 ≤ (1 - 5 * u) * (1 + 9000 * u) := by nlinarith only [hule, hu_nn]
          have h1 : 1 - 5 * u ≤ ((1 - u) * (1 - u)) * (1 - 3 * u) :=
            le_trans hb (mul_le_mul_of_nonneg_right ha (by linarith only [hule]))
          calc (1 : ℝ)
              ≤ (1 - 5 * u) * (1 + 9000 * u) := hc
            _ ≤ (((1 - u) * (1 - u)) * (1 - 3 * u)) * (1 + 9000 * u) :=
                mul_le_mul_of_nonneg_right h1 (by linarith only [hu_nn])
            _ = (1 - u) * ((1 - u) * ((1 - 3 * u) * (1 + 9000 * u))) := by ring
        have hbase_nn : 0 ≤ (L0.val * bnext.val / (1 - bnext.val)) * xnext.val :=
          mul_nonneg (div_nonneg (mul_nonneg hL0pos.le hbn0) (by linarith only [hbn_lt1])) hxn0
        have hstep1 : ((1 - u) * ((1 - 3 * u) * (1 + 9000 * u))) *
            ((L0.val * bnext.val / (1 - bnext.val)) * xnext.val) ≤
            (M.mul_rn rHi xnext).val * hiFac.val := by
          have h1 : (1 - u) * (1 - 3 * u) * ((L0.val * bnext.val / (1 - bnext.val)) * xnext.val) ≤
              (M.mul_rn rHi xnext).val := by
            have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrHi_lo hxn0) one_sub_u_nonneg
            linarith only [hp1_lo, this]
          have h2 := mul_le_mul h1 hhiFac_lo (by linarith only [hu_nn] : 0 ≤ 1 + 9000 * u) hp1_nn
          calc ((1 - u) * ((1 - 3 * u) * (1 + 9000 * u))) *
                ((L0.val * bnext.val / (1 - bnext.val)) * xnext.val)
              = _ * (1 + 9000 * u) := by ring
            _ ≤ _ := h2
        have hz_hi_ex : z ≤ (L0.val * bnext.val / (1 - bnext.val)) * xnext.val :=
          mul_le_mul (hR_hi htr) hx_hi (le_trans hxj0 hx_lo)
            (div_nonneg (mul_nonneg hL0pos.le hbn0) (by linarith only [hbn_lt1]))
        calc z
            ≤ (L0.val * bnext.val / (1 - bnext.val)) * xnext.val := hz_hi_ex
          _ = 1 * ((L0.val * bnext.val / (1 - bnext.val)) * xnext.val) := (one_mul _).symm
          _ ≤ ((1 - u) * ((1 - u) * ((1 - 3 * u) * (1 + 9000 * u)))) *
              ((L0.val * bnext.val / (1 - bnext.val)) * xnext.val) :=
              mul_le_mul_of_nonneg_right hfac hbase_nn
          _ = (1 - u) * (((1 - u) * ((1 - 3 * u) * (1 + 9000 * u))) *
              ((L0.val * bnext.val / (1 - bnext.val)) * xnext.val)) := by ring
          _ ≤ (1 - u) * ((M.mul_rn rHi xnext).val * hiFac.val) :=
              mul_le_mul_of_nonneg_left hstep1 one_sub_u_nonneg
          _ ≤ mc.2.2.2.val := hmc4_lo
      exact ⟨Or.inr ⟨hmc2F, hrho_up⟩, Or.inr ⟨hmc4F, hz_up⟩⟩
    ·
      have hxj_lt1 : xj.val < 1 := lt_of_lt_of_le hxjxn hxn1
      have hsy_pos : 0 < Real.sqrt (1 - xj.val ^ 2) :=
        Real.sqrt_pos.mpr (by nlinarith only [hxj0, hxj_lt1])
      have hsL_pos : 0 < (M.sqrt_rn oneML).val :=
        lt_of_lt_of_le (mul_pos (by linarith only [hule]) hsy_pos) hsL_lo
      have hxn_pos : 0 < xnext.val := lt_of_le_of_lt hxj0 hxjxn
      have hmc2_inf : mc.2.1 = .posInf := by
        simp only [mc, meshCorners, htr, ↓reduceIte]
        rw [mul_rn_posInf_pos M hsLF hsL_pos]
        simp only [nanToInfPos]
        exact mul_rn_posInf_pos M hhiFacF hhiFac_pos
      have hmc4_inf : mc.2.2.2 = .posInf := by
        simp only [mc, meshCorners, htr, ↓reduceIte]
        rw [mul_rn_posInf_pos M hxnF hxn_pos]
        simp only [nanToInfZero]
        exact mul_rn_posInf_pos M hhiFacF hhiFac_pos
      exact ⟨Or.inl hmc2_inf, Or.inl hmc4_inf⟩
  refine ⟨hrhoLo_le, hup.1, hzLo_le, hup.2, ?_, ?_⟩
  ·
    intro h1 h2 h3 h4
    simp only [meshMeetsRect, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨?_, fle_of_isFin_le hmc1F hr2F (le_trans hrhoLo_le h2)⟩, ?_⟩,
            fle_of_isFin_le hmc3F hz2F (le_trans hzLo_le h4)⟩
    · rcases hup.1 with hinf | ⟨hF, hle⟩
      · rw [hinf]; exact fle_posInf_of_isFin hr1F
      · exact fle_of_isFin_le hr1F hF (le_trans h1 hle)
    · rcases hup.2 with hinf | ⟨hF, hle⟩
      · rw [hinf]; exact fle_posInf_of_isFin hz1F
      · exact fle_of_isFin_le hz1F hF (le_trans h3 hle)
  ·
    intro hH
    simp only [meshOutside, Bool.or_eq_true, decide_eq_true_eq]
    rcases hH with hHr | hHz
    · left
      rcases hup.1 with hinf | ⟨hF, hle⟩
      · rw [hinf]; exact fle_posInf_of_isFin hHF
      · exact fle_of_isFin_le hHF hF (le_trans hHr hle)
    · right
      rcases hup.2 with hinf | ⟨hF, hle⟩
      · rw [hinf]; exact fle_posInf_of_isFin hHF
      · exact fle_of_isFin_le hHF hF (le_trans hHz hle)

end NSOrbit
