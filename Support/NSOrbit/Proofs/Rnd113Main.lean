import Mathlib
import NSOrbit.Statements.Rnd2aB

open NSOrbit NSOrbit.Rnd2aDefs

namespace NSOrbit.Rnd113Main

private lemma pow_le_omegaMax {k : ℤ} (hk : k ≤ 1023) : (2 : ℝ) ^ k ≤ omegaMax := by
  have h1 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (1023 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk
  have h2 : (2 : ℝ) ^ (1023 : ℤ) ≤ omegaMax := by
    unfold omegaMax
    apply le_sub_iff_add_le.mpr
    have hsplit : (2 : ℝ) ^ (1024 : ℤ) = (2 : ℝ) ^ (1023 : ℤ) + (2 : ℝ) ^ (1023 : ℤ) := by
      have : (2 : ℝ) ^ (1024 : ℤ) = (2 : ℝ) ^ (1023 : ℤ) * 2 := by
        rw [show (1024 : ℤ) = 1023 + 1 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
      rw [this, mul_two]
    have hle : (2 : ℝ) ^ (971 : ℤ) ≤ (2 : ℝ) ^ (1023 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (971 : ℤ) ≤ 1023)
    rw [hsplit]
    exact add_le_add (le_refl ((2 : ℝ) ^ (1023 : ℤ))) hle
  exact le_trans h1 h2

private lemma rn_eq_self (M : ArithModel) {x : ℝ} (hx : IsFloat64Unbounded x) :
    M.rn x = x := by
  have h := M.rn_nearest x x hx
  simp only [sub_self, abs_zero] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

private lemma isFloat64Unbounded_zpow {e : ℤ} (he : (-1074 : ℤ) ≤ e) :
    IsFloat64Unbounded ((2 : ℝ) ^ e) :=
  ⟨1, e, by norm_num, he, by simp⟩

private lemma isFloat64Unbounded_neg_zpow {e : ℤ} (he : (-1074 : ℤ) ≤ e) :
    IsFloat64Unbounded (-((2 : ℝ) ^ e)) :=
  ⟨-1, e, by norm_num, he, by simp⟩

private lemma isFloat64Unbounded_mul_zpow_of_nonneg {x : ℝ} {E : ℤ}
    (hx : IsFloat64Unbounded x) (hE : 0 ≤ E) :
    IsFloat64Unbounded (x * (2 : ℝ) ^ E) := by
  rcases hx with ⟨m, e, hm, he, rfl⟩
  refine ⟨m, e + E, hm, by omega, ?_⟩
  rw [mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]

private lemma isFloat64Unbounded_mul_zpow_of_ge_normal {x : ℝ} {E : ℤ}
    (hx : IsFloat64Unbounded x) (hge : (2 : ℝ) ^ (-1022 : ℤ) ≤ |x * (2 : ℝ) ^ E|) :
    IsFloat64Unbounded (x * (2 : ℝ) ^ E) := by
  rcases hx with ⟨m, e, hm, _, rfl⟩
  by_cases hsum : (-1074 : ℤ) ≤ e + E
  · refine ⟨m, e + E, hm, hsum, ?_⟩
    rw [mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  · exfalso
    have hm_lt : |(m : ℝ)| < (2 : ℝ) ^ (53 : ℤ) := by
      have : (|m| : ℝ) < ((2 : ℤ) ^ 53 : ℝ) := by exact_mod_cast (by omega : |m| < (2 : ℤ) ^ 53)
      simpa [Int.cast_abs] using this
    have he_le : (2 : ℝ) ^ (e + E) ≤ (2 : ℝ) ^ (-1075 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : e + E ≤ -1075)
    have hpos : 0 < (2 : ℝ) ^ (e + E) := by positivity
    have hlt : |(m : ℝ) * (2 : ℝ) ^ e * (2 : ℝ) ^ E| < (2 : ℝ) ^ (-1022 : ℤ) := by
      rw [mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), abs_mul, abs_of_pos hpos]
      calc |(m : ℝ)| * (2 : ℝ) ^ (e + E)
          < (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ (e + E) := mul_lt_mul_of_pos_right hm_lt hpos
        _ ≤ (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ (-1075 : ℤ) :=
            mul_le_mul_of_nonneg_left he_le (by positivity)
        _ = (2 : ℝ) ^ (-1022 : ℤ) := by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    linarith

private lemma rn_abs_le_normal (M : ArithModel) {z : ℝ} (hz : |z| ≤ (2 : ℝ) ^ (-1022 : ℤ)) :
    |M.rn z| ≤ (2 : ℝ) ^ (-1022 : ℤ) := by
  rcases le_or_gt 0 z with hnn | hneg
  · rw [abs_of_nonneg hnn] at hz
    have hnear := M.rn_nearest z ((2 : ℝ) ^ (-1022 : ℤ)) (isFloat64Unbounded_zpow (by norm_num))
    have hnear0 := M.rn_nearest z 0 ⟨0, -1074, by norm_num, le_rfl, by norm_num⟩
    simp only [zero_sub, abs_neg, abs_of_nonneg hnn] at hnear0
    rw [abs_of_nonneg (sub_nonneg.mpr hz)] at hnear
    have hub : M.rn z ≤ (2 : ℝ) ^ (-1022 : ℤ) := by linarith [(abs_le.mp hnear).2]
    have hlb : -((2 : ℝ) ^ (-1022 : ℤ)) ≤ M.rn z := by linarith [(abs_le.mp hnear0).1]
    exact abs_le.mpr ⟨hlb, hub⟩
  · rw [abs_of_neg hneg] at hz
    have hnear := M.rn_nearest z (-((2 : ℝ) ^ (-1022 : ℤ))) (isFloat64Unbounded_neg_zpow (by norm_num))
    have hnear0 := M.rn_nearest z 0 ⟨0, -1074, by norm_num, le_rfl, by norm_num⟩
    simp only [zero_sub, abs_neg, abs_of_neg hneg] at hnear0
    have hrh : |-((2 : ℝ) ^ (-1022 : ℤ)) - z| = z + (2 : ℝ) ^ (-1022 : ℤ) := by
      rw [abs_of_nonpos (by linarith : -((2 : ℝ) ^ (-1022 : ℤ)) - z ≤ 0)]
      ring
    rw [hrh] at hnear
    have hlb : -((2 : ℝ) ^ (-1022 : ℤ)) ≤ M.rn z := by linarith [(abs_le.mp hnear).1]
    have hub : M.rn z ≤ (2 : ℝ) ^ (-1022 : ℤ) := by linarith [(abs_le.mp hnear0).2]
    exact abs_le.mpr ⟨hlb, hub⟩

private lemma rn_subnormal_err (M : ArithModel) {z : ℝ} (hz : |z| ≤ (2 : ℝ) ^ (-1022 : ℤ)) :
    |M.rn z - z| ≤ (2 : ℝ) ^ (-1075 : ℤ) := by
  set n : ℤ := ⌊z * (2 : ℝ) ^ (1074 : ℤ) + 1 / 2⌋
  have hlo : (n : ℝ) ≤ z * (2 : ℝ) ^ (1074 : ℤ) + 1 / 2 := Int.floor_le _
  have hhi : z * (2 : ℝ) ^ (1074 : ℤ) + 1 / 2 < (n : ℝ) + 1 := Int.lt_floor_add_one _
  have hdist : |(n : ℝ) - z * (2 : ℝ) ^ (1074 : ℤ)| ≤ 1 / 2 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have h2_1074 : 0 < (2 : ℝ) ^ (1074 : ℤ) := by positivity
  have hz_scaled : |z * (2 : ℝ) ^ (1074 : ℤ)| ≤ (2 : ℝ) ^ (52 : ℤ) := by
    rw [abs_mul, abs_of_pos h2_1074]
    calc |z| * (2 : ℝ) ^ (1074 : ℤ)
        ≤ (2 : ℝ) ^ (-1022 : ℤ) * (2 : ℝ) ^ (1074 : ℤ) :=
          mul_le_mul_of_nonneg_right hz h2_1074.le
      _ = (2 : ℝ) ^ (52 : ℤ) := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  have hn_abs_r : |(n : ℝ)| ≤ (2 : ℝ) ^ (52 : ℤ) + 1 := by
    calc |(n : ℝ)| = |((n : ℝ) - z * (2 : ℝ) ^ (1074 : ℤ)) + z * (2 : ℝ) ^ (1074 : ℤ)| := by ring_nf
      _ ≤ |(n : ℝ) - z * (2 : ℝ) ^ (1074 : ℤ)| + |z * (2 : ℝ) ^ (1074 : ℤ)| := abs_add_le _ _
      _ ≤ 1 / 2 + (2 : ℝ) ^ (52 : ℤ) := add_le_add hdist hz_scaled
      _ ≤ (2 : ℝ) ^ (52 : ℤ) + 1 := by linarith
  have hn_abs : |n| ≤ (2 : ℤ) ^ 53 - 1 := by
    have h1 : |(n : ℝ)| ≤ (((2 : ℤ) ^ 53 - 1 : ℤ) : ℝ) := by
      calc |(n : ℝ)| ≤ (2 : ℝ) ^ (52 : ℤ) + 1 := hn_abs_r
        _ ≤ (((2 : ℤ) ^ 53 - 1 : ℤ) : ℝ) := by norm_num
    have h2 : ((|n| : ℤ) : ℝ) ≤ (((2 : ℤ) ^ 53 - 1 : ℤ) : ℝ) := by
      simpa [Int.cast_abs] using h1
    exact_mod_cast h2
  have hgrid : IsFloat64Unbounded ((n : ℝ) * (2 : ℝ) ^ (-1074 : ℤ)) :=
    ⟨n, -1074, hn_abs, le_rfl, rfl⟩
  have hnear := M.rn_nearest z ((n : ℝ) * (2 : ℝ) ^ (-1074 : ℤ)) hgrid
  have hgrid_dist : |(n : ℝ) * (2 : ℝ) ^ (-1074 : ℤ) - z| ≤ (2 : ℝ) ^ (-1075 : ℤ) := by
    have h2n_pos : 0 < (2 : ℝ) ^ (-1074 : ℤ) := by positivity
    have heq : (n : ℝ) * (2 : ℝ) ^ (-1074 : ℤ) - z =
        ((n : ℝ) - z * (2 : ℝ) ^ (1074 : ℤ)) * (2 : ℝ) ^ (-1074 : ℤ) := by
      rw [sub_mul, mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num
    rw [heq, abs_mul, abs_of_pos h2n_pos]
    calc |(n : ℝ) - z * (2 : ℝ) ^ (1074 : ℤ)| * (2 : ℝ) ^ (-1074 : ℤ)
        ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-1074 : ℤ) := mul_le_mul_of_nonneg_right hdist h2n_pos.le
      _ = (2 : ℝ) ^ (-1075 : ℤ) := by
          rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℤ) by norm_num,
            ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          norm_num
  exact le_trans hnear hgrid_dist

private lemma pow2_neg1022_le_inv_10_290 :
    (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / (10 : ℝ) ^ (290 : ℕ) := by
  have h10_pos : (0 : ℝ) < (10 : ℝ) ^ (290 : ℕ) := by positivity
  rw [show (2 : ℝ) ^ (-1022 : ℤ) = 1 / (2 : ℝ) ^ (1022 : ℕ) by rw [zpow_neg, ← one_div]; rfl]
  apply one_div_le_one_div_of_le h10_pos
  have h1 : (10 : ℝ) ^ (290 : ℕ) ≤ (10 : ℝ) ^ (291 : ℕ) :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num)
  have h2 : (10 : ℝ) ^ (291 : ℕ) = ((10 : ℝ) ^ (3 : ℕ)) ^ (97 : ℕ) := by
    rw [← pow_mul]
  have h3 : ((10 : ℝ) ^ (3 : ℕ)) ^ (97 : ℕ) ≤ ((2 : ℝ) ^ (10 : ℕ)) ^ (97 : ℕ) :=
    pow_le_pow_left₀ (by positivity) (by norm_num) 97
  have h4 : ((2 : ℝ) ^ (10 : ℕ)) ^ (97 : ℕ) = (2 : ℝ) ^ (970 : ℕ) := by
    rw [← pow_mul]
  have h5 : (2 : ℝ) ^ (970 : ℕ) ≤ (2 : ℝ) ^ (1022 : ℕ) :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)
  refine le_trans h1 ?_
  rw [h2]
  refine le_trans h3 ?_
  rw [h4]
  exact h5

end NSOrbit.Rnd113Main

namespace NSOrbit

theorem rnd_113 : RND_113 := by
  intro M strict high E x hx_fin hNR
  rcases hNR with ⟨hE_lo, hE_hi, hnotLost, _⟩
  have hE_abs : |E| ≤ 900 := abs_le.mpr ⟨hE_lo, hE_hi⟩
  have hy_eq : scalePow2 M E x = M.mul_rn x (pow2i E) := by
    unfold scalePow2
    rw [if_neg (by omega)]
  have hpowE : pow2i E = .finite ((2 : ℝ) ^ E)
      ⟨Rnd113Main.isFloat64Unbounded_zpow (by omega),
       by rw [abs_of_pos (by positivity)]; exact Rnd113Main.pow_le_omegaMax (by omega)⟩ :=
    pow2i_eq E (by omega) (by omega)
  have hpowNegE : pow2i (-E) = .finite ((2 : ℝ) ^ (-E))
      ⟨Rnd113Main.isFloat64Unbounded_zpow (by omega),
       by rw [abs_of_pos (by positivity)]; exact Rnd113Main.pow_le_omegaMax (by omega)⟩ :=
    pow2i_eq (-E) (by omega) (by omega)
  obtain ⟨xv, hxv, rfl⟩ : ∃ xv hxv, x = .finite xv hxv := by
    cases x with
    | finite a ha => exact ⟨a, ha, rfl⟩
    | posInf => simp [Float64Val.IsFin] at hx_fin
    | negInf => simp [Float64Val.IsFin] at hx_fin
    | nan => simp [Float64Val.IsFin] at hx_fin
  have h2E_pos : 0 < (2 : ℝ) ^ E := by positivity
  have h2negE_pos : 0 < (2 : ℝ) ^ (-E) := by positivity
  have hlit_fin : (lit M (1 / (10 : ℝ) ^ (290 : ℕ))).IsFin := by
    have hval_le : |M.rn (1 / (10 : ℝ) ^ (290 : ℕ))| ≤ omegaMax := by
      have hpos : (0 : ℝ) ≤ 1 / (10 : ℝ) ^ (290 : ℕ) := by positivity
      have hle1 : 1 / (10 : ℝ) ^ (290 : ℕ) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)
      have hn0 := M.rn_nearest (1 / (10 : ℝ) ^ (290 : ℕ)) 0 ⟨0, -1074, by norm_num, le_rfl, by norm_num⟩
      simp only [zero_sub, abs_neg, abs_of_nonneg hpos] at hn0
      have habs : |M.rn (1 / (10 : ℝ) ^ (290 : ℕ))| ≤ 2 := by
        have h1 : |M.rn (1 / (10 : ℝ) ^ (290 : ℕ))| ≤
            |M.rn (1 / (10 : ℝ) ^ (290 : ℕ)) - 1 / (10 : ℝ) ^ (290 : ℕ)| + 1 / (10 : ℝ) ^ (290 : ℕ) := by
          have := abs_add_le (M.rn (1 / (10 : ℝ) ^ (290 : ℕ)) - 1 / (10 : ℝ) ^ (290 : ℕ))
            (1 / (10 : ℝ) ^ (290 : ℕ))
          simpa [abs_of_nonneg hpos] using this
        linarith
      exact le_trans habs (by simpa using Rnd113Main.pow_le_omegaMax (k := 1) (by norm_num))
    simp only [lit, roundRNVal, hval_le, ↓reduceDIte, Float64Val.IsFin]

  have hy_fin : (M.mul_rn (.finite xv hxv) (pow2i E)).IsFin := by
    by_contra hnotfin
    rw [M.mul_rn_eq, hpowE] at hnotfin
    simp only [ieeeMul, roundRNVal] at hnotfin
    split_ifs at hnotfin with hle hpos
    · exact hnotfin trivial
    ·
      have hy_inf : M.mul_rn (.finite xv hxv) (pow2i E) = .posInf := by
        rw [M.mul_rn_eq, hpowE]
        simp only [ieeeMul, roundRNVal, dif_neg hle, if_pos hpos]
      apply hnotLost
      unfold ScaleLost
      rw [hy_inf]
      refine ⟨?_, Or.inr ?_⟩
      · rw [M.mul_rn_eq, hpowNegE]
        simp [ieeeMul, if_neg (ne_of_gt h2E_pos), if_pos h2E_pos, fEq]
      · cases hlit : lit M (1 / (10 : ℝ) ^ (290 : ℕ)) with
        | finite a ha => simp [Float64Val.abs, fLt]
        | posInf => rw [one_div] at hlit; simp [hlit, Float64Val.IsFin] at hlit_fin
        | negInf => rw [one_div] at hlit; simp [hlit, Float64Val.IsFin] at hlit_fin
        | nan => rw [one_div] at hlit; simp [hlit, Float64Val.IsFin] at hlit_fin
    ·
      have hy_inf : M.mul_rn (.finite xv hxv) (pow2i E) = .negInf := by
        rw [M.mul_rn_eq, hpowE]
        simp only [ieeeMul, roundRNVal, dif_neg hle, if_neg hpos]
      apply hnotLost
      unfold ScaleLost
      rw [hy_inf]
      refine ⟨?_, Or.inr ?_⟩
      · rw [M.mul_rn_eq, hpowNegE]
        simp [ieeeMul, if_neg (ne_of_gt h2E_pos), if_pos h2E_pos, fEq]
      · cases hlit : lit M (1 / (10 : ℝ) ^ (290 : ℕ)) with
        | finite a ha => simp [Float64Val.abs, fLt]
        | posInf => rw [one_div] at hlit; simp [hlit, Float64Val.IsFin] at hlit_fin
        | negInf => rw [one_div] at hlit; simp [hlit, Float64Val.IsFin] at hlit_fin
        | nan => rw [one_div] at hlit; simp [hlit, Float64Val.IsFin] at hlit_fin
  have hprod_le_omega : |M.rn (xv * (2 : ℝ) ^ E)| ≤ omegaMax := by
    rw [M.mul_rn_eq, hpowE] at hy_fin
    simp only [ieeeMul, roundRNVal] at hy_fin
    split_ifs at hy_fin with h
    · exact h
    · exact absurd hy_fin (by simp [Float64Val.IsFin])
    · exact absurd hy_fin (by simp [Float64Val.IsFin])
  have hy_val : M.mul_rn (.finite xv hxv) (pow2i E) =
      .finite (M.rn (xv * (2 : ℝ) ^ E)) ⟨M.rn_mem _, hprod_le_omega⟩ := by
    rw [M.mul_rn_eq, hpowE]
    simp only [ieeeMul, roundRNVal, hprod_le_omega, ↓reduceDIte]
  refine ⟨hE_abs, ?_, ?_⟩
  · rw [hy_eq]; exact hy_fin
  · rw [hy_eq, hy_val]
    change M.rn (xv * (2 : ℝ) ^ E) = xv * (2 : ℝ) ^ E ∨
      strict = false ∧ (-400 : ℤ) ≤ E ∧
        |M.rn (xv * (2 : ℝ) ^ E)| ≤ 1 / (10 : ℝ) ^ (290 : ℕ) ∧
        |M.rn (xv * (2 : ℝ) ^ E) - xv * (2 : ℝ) ^ E| ≤ (2 : ℝ) ^ (-1075 : ℤ)
    by_cases heq : M.rn (xv * (2 : ℝ) ^ E) = xv * (2 : ℝ) ^ E
    · exact Or.inl heq
    · right
      have hE_neg : E < 0 := by
        by_contra hnn
        push Not at hnn
        exact heq (Rnd113Main.rn_eq_self M (Rnd113Main.isFloat64Unbounded_mul_zpow_of_nonneg hxv.1 hnn))
      have hsub : |xv * (2 : ℝ) ^ E| ≤ (2 : ℝ) ^ (-1022 : ℤ) := by
        by_contra hgt
        push Not at hgt
        exact heq (Rnd113Main.rn_eq_self M
          (Rnd113Main.isFloat64Unbounded_mul_zpow_of_ge_normal hxv.1 hgt.le))
      have hy_normal : |M.rn (xv * (2 : ℝ) ^ E)| ≤ (2 : ℝ) ^ (-1022 : ℤ) :=
        Rnd113Main.rn_abs_le_normal M hsub
      have hy_err : |M.rn (xv * (2 : ℝ) ^ E) - xv * (2 : ℝ) ^ E| ≤ (2 : ℝ) ^ (-1075 : ℤ) :=
        Rnd113Main.rn_subnormal_err M hsub
      have hback_abs : |M.rn (xv * (2 : ℝ) ^ E) * (2 : ℝ) ^ (-E)| ≤ omegaMax := by
        rw [abs_mul, abs_of_pos h2negE_pos]
        have h1 : |M.rn (xv * (2 : ℝ) ^ E)| * (2 : ℝ) ^ (-E) ≤
            (2 : ℝ) ^ (-1022 : ℤ) * (2 : ℝ) ^ (900 : ℤ) :=
          mul_le_mul hy_normal (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))
            h2negE_pos.le (by positivity)
        have h2 : (2 : ℝ) ^ (-1022 : ℤ) * (2 : ℝ) ^ (900 : ℤ) = (2 : ℝ) ^ (-122 : ℤ) := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
        refine le_trans h1 ?_
        rw [h2]
        exact Rnd113Main.pow_le_omegaMax (by norm_num)
      have hback_unb : IsFloat64Unbounded (M.rn (xv * (2 : ℝ) ^ E) * (2 : ℝ) ^ (-E)) :=
        Rnd113Main.isFloat64Unbounded_mul_zpow_of_nonneg (M.rn_mem _) (by omega)
      have hback_eq : M.mul_rn (M.mul_rn (.finite xv hxv) (pow2i E)) (pow2i (-E)) =
          .finite (M.rn (xv * (2 : ℝ) ^ E) * (2 : ℝ) ^ (-E)) ⟨hback_unb, hback_abs⟩ := by
        rw [hy_val, M.mul_rn_eq, hpowNegE]
        simp only [ieeeMul, roundRNVal, Rnd113Main.rn_eq_self M hback_unb, hback_abs, ↓reduceDIte]
      have hneq_back : ¬ fEq (M.mul_rn (M.mul_rn (.finite xv hxv) (pow2i E)) (pow2i (-E)))
          (.finite xv hxv) := by
        rw [hback_eq]
        simp only [fEq]
        intro hb
        apply heq
        have hmul : M.rn (xv * (2 : ℝ) ^ E) * (2 : ℝ) ^ (-E) * (2 : ℝ) ^ E = xv * (2 : ℝ) ^ E :=
          congrArg (· * (2 : ℝ) ^ E) hb
        rwa [mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero,
          mul_one] at hmul
      have hflags : ¬ ((strict = true ∨ E < -400) ∨
          fLt (lit M (1 / (10 : ℝ) ^ (290 : ℕ)))
            (M.mul_rn (.finite xv hxv) (pow2i E)).abs) := by
        intro hbad
        exact hnotLost ⟨hneq_back, hbad⟩
      have hstrict : strict = false := by
        cases strict
        · rfl
        · exact absurd (Or.inl (Or.inl rfl)) hflags
      have hE_400 : (-400 : ℤ) ≤ E := by
        by_contra hlt
        exact hflags (Or.inl (Or.inr (lt_of_not_ge hlt)))
      exact ⟨hstrict, hE_400, le_trans hy_normal Rnd113Main.pow2_neg1022_le_inv_10_290, hy_err⟩

end NSOrbit
