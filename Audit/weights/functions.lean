import Audit.bounds.bernstein
import Audit.Common.Library

/-!
# `weights/functions.py`: `real_upper`, `real_lower`, `_inverse_t`, `decaying_enclosure`, `angular_enclosure`

Page: `Audit/weights/functions.md`. One entry of an array each.
-/


open NSOrbit NSOrbit.KitFloat Common

namespace weights.functions

/-! ## Two facts on floats -/

/-- A sum of two floats that is below the normal range is a float. -/
private lemma float_add_small {x y : ℝ} (hx : IsFloat64Unbounded x) (hy : IsFloat64Unbounded y) (h0 : 0 ≤ x + y)
    (h1 : x + y < (2 : ℝ) ^ (-1022 : ℤ)) : IsFloat64Unbounded (x + y) := by
  obtain ⟨i, hi⟩ := exists_int_mul_etaMin hx
  obtain ⟨j, hj⟩ := exists_int_mul_etaMin hy
  have hij : x + y = ((i + j : ℤ) : ℝ) * (2 : ℝ) ^ (-1074 : ℤ) := by
    rw [hi, hj, etaMin_eq]; push_cast; ring
  rw [hij]
  refine isFloat64Unbounded_of_mul_zpow (by norm_num) ?_
  rw [← hij, abs_of_nonneg h0]
  exact h1.le.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))

/-- A decimal literal in `(0, 1]` of the normal range, with its relative error. -/
private lemma lit_small (M : ArithModel) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (hn : (2 : ℝ) ^ (-1022 : ℤ) ≤ x) :
    (lit M x).IsFin ∧ (1 - u) * x ≤ (lit M x).val ∧ (lit M x).val ≤ (1 + u) * x := by
  have h := lit_val M (x := x) (by rw [abs_of_nonneg h0]; exact le_trans h1 one_le_omegaMax)
  exact ⟨h.1, by rw [h.2]; exact rn_ge_of_normal M hn, by rw [h.2]; exact rn_le_of_normal M hn⟩

/-- `1 + 1e-15` is at least `1 + 10 u`: the floats from 1 on are multiples of `2 u`. -/
private lemma one_add_1e15 (M : ArithModel) :
    (M.add_rn float64One (lit M (1 / 10 ^ 15))).IsFin ∧
    1 + 10 * u ≤ (M.add_rn float64One (lit M (1 / 10 ^ 15))).val ∧
    (M.add_rn float64One (lit M (1 / 10 ^ 15))).val ≤ 1 + 1003 / 100 * u := by
  have h15 := lit_small M (x := 1 / 10 ^ 15) (by positivity) (by norm_num)
    (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -60)) (by norm_num))
  have hu0 := u_nonneg
  have hu : u ≤ 1 / 1000000 := le_trans u_le (by norm_num)
  have huu : u * u ≤ u * (1 / 1000000) := mul_le_mul_of_nonneg_left hu hu0
  have hupos : 0 < u := by unfold u; norm_num
  have hc1 : (9006 / 1000 : ℝ) * u ≤ (lit M (1 / 10 ^ 15)).val := by
    refine le_trans ?_ h15.2.1
    have h9 : (9007 / 1000 : ℝ) * u ≤ 1 / 10 ^ 15 := by unfold u; norm_num
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h9 one_sub_u_nonneg)
    nlinarith
  have hc2 : (lit M (1 / 10 ^ 15)).val ≤ (901 / 100 : ℝ) * u := by
    refine h15.2.2.trans ?_
    have h9 : (1 : ℝ) / 10 ^ 15 ≤ (9008 / 1000 : ℝ) * u := by unfold u; norm_num
    refine le_trans (mul_le_mul_of_nonneg_left h9 one_add_u_pos.le) ?_
    nlinarith
  set c := (lit M (1 / 10 ^ 15)).val with hc
  have hx1 : (1 : ℝ) ≤ 1 + c := by linarith
  have hfin : (M.add_rn float64One (lit M (1 / 10 ^ 15))).IsFin := by
    rw [add_rn_finite M isFin_float64One h15.1, val_float64One, ← hc, roundRNVal_isFin_iff]
    refine abs_rn_le_omegaMax M ?_
    rw [abs_of_nonneg (by linarith)]
    exact le_trans (by linarith) two_le_omegaMax
  have hv : (M.add_rn float64One (lit M (1 / 10 ^ 15))).val = M.rn (1 + c) := by
    rw [add_rn_val M hfin, val_float64One]
  -- the float `1 + 10 u` is near, so the rounding is within `u`
  have hf : IsFloat64Unbounded (1 + 10 * u) := by
    have : (1 : ℝ) + 10 * u = ((2 ^ 52 + 5 : ℤ) : ℝ) * (2 : ℝ) ^ (-52 : ℤ) := by unfold u; norm_num
    rw [this]; exact isFloat64Unbounded_of_mul_zpow (by norm_num) (by norm_num)
  have hnear := M.rn_nearest (1 + c) (1 + 10 * u) hf
  have hdist : |1 + 10 * u - (1 + c)| ≤ u := by
    rw [abs_le]; constructor <;> linarith
  have hk := abs_le.1 (hnear.trans hdist)
  have hkU : IsFloat64Unbounded (M.rn (1 + c)) := M.rn_mem _
  have hlow : 1 + 8 * u < M.rn (1 + c) := by linarith [hk.1]
  refine ⟨hfin, ?_, ?_⟩
  swap
  · rw [hv]
    have h1 : M.rn (1 + c) ≤ 1 + 10 * u := by
      refine rn_le_of_le M hf (by linarith)
    linarith
  rw [hv]
  obtain ⟨m, e, hm, _, hme⟩ := hkU
  have h52 : -52 ≤ e := by
    by_contra hcon
    have he : e ≤ -53 := by omega
    have h1 : (m : ℝ) * (2 : ℝ) ^ e < 1 := by
      have h2 : (m : ℝ) ≤ (2 : ℝ) ^ (53 : ℤ) - 1 := by
        have : m ≤ 2 ^ 53 - 1 := le_trans (le_abs_self m) hm
        have h3 : (m : ℝ) ≤ ((2 ^ 53 - 1 : ℤ) : ℝ) := by exact_mod_cast this
        refine h3.trans (le_of_eq (by norm_num))
      have h4 : (2 : ℝ) ^ e ≤ (2 : ℝ) ^ (-53 : ℤ) := zpow_le_zpow_right₀ (by norm_num) he
      have h5 : (0 : ℝ) < (2 : ℝ) ^ e := zpow_pos (by norm_num) _
      have h6 : (m : ℝ) * (2 : ℝ) ^ e ≤ ((2 : ℝ) ^ (53 : ℤ) - 1) * (2 : ℝ) ^ (-53 : ℤ) :=
        mul_le_mul h2 h4 h5.le (by norm_num)
      refine lt_of_le_of_lt h6 (by norm_num)
    rw [← hme] at h1
    linarith
  -- `k * 2^52` is a whole number
  obtain ⟨n, hn⟩ : ∃ n : ℤ, M.rn (1 + c) * (2 : ℝ) ^ (52 : ℤ) = n := by
    refine ⟨m * 2 ^ (e + 52).toNat, ?_⟩
    rw [hme, mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    push_cast
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
  have h1 : ((2 ^ 52 + 4 : ℤ) : ℝ) < (n : ℝ) := by
    rw [← hn]
    have h2 := mul_lt_mul_of_pos_right hlow (zpow_pos (by norm_num : (0 : ℝ) < 2) 52)
    refine lt_of_eq_of_lt ?_ h2
    unfold u; norm_num
  have h2 : (2 ^ 52 + 5 : ℤ) ≤ n := by
    have : (2 ^ 52 + 4 : ℤ) < n := by exact_mod_cast h1
    omega
  have h3 : ((2 ^ 52 + 5 : ℤ) : ℝ) ≤ M.rn (1 + c) * (2 : ℝ) ^ (52 : ℤ) := by
    rw [hn]; exact_mod_cast h2
  have h4 : (1 + 10 * u) * (2 : ℝ) ^ (52 : ℤ) = ((2 ^ 52 + 5 : ℤ) : ℝ) := by unfold u; norm_num
  rw [← h4] at h3
  exact le_of_mul_le_mul_right h3 (zpow_pos (by norm_num) _)

/-! ## `real_upper` (lines 22-26) and `real_lower` (lines 29-33) -/

/-- `v.mid.real`. -/
noncomputable def reMid : {k : Kind} → NumOf k → Float64Val
  | .real, x => x
  | .complex, z => z.1

/-- `np.abs(v.mid.imag)`; the imaginary part of a real number is 0. -/
noncomputable def absIm : {k : Kind} → NumOf k → Float64Val
  | .real, _ => float64Zero
  | .complex, z => z.2.abs

/-- Line 25: `((v.mid.real + v.rad) + np.abs(v.mid.imag)) * (1 + 1e-15) + 1e-300`. -/
noncomputable def real_upper (M : ArithModel) {k : Kind} (p : _root_.MidRad k) : Float64Val :=
  M.add_rn
    (M.mul_rn (M.add_rn (M.add_rn (reMid p.1) p.2) (absIm p.1)) (M.add_rn float64One (lit M (1 / 10 ^ 15))))
    (lit M (1 / 10 ^ 300))

/-- Line 32: `((v.mid.real - v.rad) - np.abs(v.mid.imag)) - 1e-15 * np.abs(v.mid.real)`. -/
noncomputable def real_lower (M : ArithModel) {k : Kind} (p : _root_.MidRad k) : Float64Val :=
  M.sub_rn (M.sub_rn (M.sub_rn (reMid p.1) p.2) (absIm p.1)) (M.mul_rn (lit M (1 / 10 ^ 15)) (reMid p.1).abs)

/-- What `real_upper` and `real_lower` use of a finite pair: its real and imaginary parts. -/
private lemma parts {k : Kind} (x : NumOf k) (hr : (reMid x).IsFin) (hi : (absIm x).IsFin) :
    x.IsFin ∧ ‖x.val‖ ≤ |(reMid x).val| + (absIm x).val ∧ |(reMid x).val| ≤ ‖x.val‖ ∧ 0 ≤ (absIm x).val := by
  cases k with
  | real =>
    change Float64Val at x
    refine ⟨hr, ?_, ?_, le_rfl⟩
    · change ‖((x.val : ℝ) : ℂ)‖ ≤ |x.val| + 0
      rw [Complex.norm_real, Real.norm_eq_abs, add_zero]
    · change |x.val| ≤ ‖((x.val : ℝ) : ℂ)‖
      rw [Complex.norm_real, Real.norm_eq_abs]
  | complex =>
    change ComplexF at x
    have h2 : x.2.IsFin := isFin_abs_iff.1 hi
    have hv : (ComplexF.val x).re = x.1.val ∧ (ComplexF.val x).im = x.2.val := by
      unfold ComplexF.val
      exact ⟨by simp, by simp⟩
    refine ⟨⟨hr, h2⟩, ?_, ?_, ?_⟩
    · change ‖ComplexF.val x‖ ≤ |x.1.val| + x.2.abs.val
      rw [val_abs, ← hv.1, ← hv.2]
      exact Complex.norm_le_abs_re_add_abs_im _
    · change |x.1.val| ≤ ‖ComplexF.val x‖
      rw [← hv.1]; exact Complex.abs_re_le_norm _
    · change 0 ≤ x.2.abs.val
      rw [val_abs]; exact abs_nonneg _

/-- The literal `1e-300` of line 25, and how small `etaMin` is beside it. -/
private lemma tiny_const (M : ArithModel) :
    (lit M (1 / 10 ^ 300)).IsFin ∧ 999 / 1000 * (1 / 10 ^ 300) ≤ (lit M (1 / 10 ^ 300)).val ∧
    (lit M (1 / 10 ^ 300)).val ≤ (1 / 10 ^ 300) * (1 + u) ∧ etaMin ≤ (1 / 10 ^ 300) / 10 ^ 20 := by
  have h10 : (2 : ℝ) ^ (-10 : ℤ) ≤ 1 / 10 ^ 3 := by norm_num
  have h10' : (0 : ℝ) ≤ (2 : ℝ) ^ (-10 : ℤ) := zpow_nonneg (by norm_num) _
  have hn : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 10 ^ 300 := by
    have h2 := pow_le_pow_left₀ h10' h10 100
    rw [← zpow_natCast ((2 : ℝ) ^ (-10 : ℤ)), ← zpow_mul, div_pow, one_pow, ← pow_mul] at h2
    exact le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num)) h2
  have h := lit_small M (x := 1 / 10 ^ 300) (by positivity)
    (div_le_self zero_le_one (one_le_pow₀ (by norm_num))) hn
  have hu : u ≤ 1 / 1000 := le_trans u_le (by norm_num)
  refine ⟨h.1, le_trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) h.2.1,
    le_of_le_of_eq h.2.2 (mul_comm _ _), ?_⟩
  have h3 := pow_le_pow_left₀ h10' h10 107
  rw [← zpow_natCast ((2 : ℝ) ^ (-10 : ℤ)), ← zpow_mul, div_pow, one_pow, ← pow_mul] at h3
  rw [etaMin_eq, div_div, ← pow_add]
  refine le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num)) (le_trans h3 ?_)
  exact one_div_le_one_div_of_le (pow_pos (by norm_num) _) (pow_le_pow_right₀ (by norm_num) (by norm_num))

/-- The arithmetic of line 25, lower side: little is lost in the three roundings after `m + r`. -/
private lemma upper_low {a T b s1 s2 K q w e : ℝ} (hT0 : 0 ≤ T) (hb0 : 0 ≤ b) (hs1l : -(u * T) ≤ s1 - a)
    (hs1T : |s1| ≤ (1 + u) * T) (hs12 : s1 ≤ s2) (hs2low : a + (1 - u) * b - u * T - u * ((1 + u) * T) ≤ s2)
    (hK1 : 1 ≤ K) (hK2 : K ≤ 1 + 1003 / 100 * u) (hpq : 0 ≤ s2 → s2 ≤ q) (hpw : 0 ≤ s2 → s2 ≤ w)
    (hqe : |q - s2 * K| ≤ u * |s2 * K| + etaMin / 2) (hw : |w - (q + e)| ≤ u * |q + e|)
    (he : 1000 * etaMin ≤ e) : a + (1 - u) * b - 1422 / 100 * u * T ≤ w := by
  have hu0 := u_nonneg
  have hu : u ≤ 1 / 1000000 := le_trans u_le (by norm_num)
  have huu : u * u ≤ u * (1 / 1000000) := mul_le_mul_of_nonneg_left hu hu0
  have heta := etaMin_nonneg
  have he0 : 0 ≤ e := le_trans (by linarith) he
  have huT : 0 ≤ u * T := mul_nonneg hu0 hT0
  have hub : 0 ≤ u * b := mul_nonneg hu0 hb0
  have huuT : u * u * T ≤ u * (1 / 1000000) * T := mul_le_mul_of_nonneg_right huu hT0
  by_cases hpos : 0 ≤ s2
  · have h5 := hpw hpos
    linarith
  -- a negative sum: then it lies between `s1` and 0
  have hneg : s2 < 0 := not_le.1 hpos
  have hs2abs : |s2| ≤ (1 + u) * T := by
    rw [abs_of_neg hneg]
    linarith [neg_abs_le s1]
  have hsK : |s2 * K| = -(s2 * K) := abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hneg.le
    (le_trans zero_le_one hK1))
  rw [hsK] at hqe
  have hqe' := abs_le.1 hqe
  have h5 : 0 ≤ -(s2 * K) := by rw [← hsK]; exact abs_nonneg _
  have hqabs : |q| ≤ (1 + u) * (-(s2 * K)) + etaMin / 2 := by
    rw [abs_le]
    constructor <;> linarith [hqe'.1, hqe'.2, mul_nonneg hu0 h5]
  have h6 : q + e - u * (|q| + e) ≤ w := by
    have h7 : |q + e| ≤ |q| + e := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg he0]
    linarith [(abs_le.1 hw).1, mul_le_mul_of_nonneg_left h7 hu0]
  have h8 : s2 * K * (1 + u * (2 + u)) ≤ w := by
    have h9 := mul_le_mul_of_nonneg_left hqabs hu0
    have h10 : (1 + u) * (etaMin / 2) ≤ (1 - u) * e := by
      have h11 : (1 + u) * (etaMin / 2) ≤ etaMin := by
        have := mul_le_mul_of_nonneg_right (show 1 + u ≤ 2 by linarith) (show 0 ≤ etaMin / 2 by linarith)
        linarith
      have h12 : e / 2 ≤ (1 - u) * e := by
        have := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ≤ 1 - u by linarith) he0
        linarith
      linarith
    linarith [hqe'.1]
  have h13 : s2 - 1210 / 100 * u * (-s2) ≤ s2 * K * (1 + u * (2 + u)) := by
    have h14 : K * (1 + u * (2 + u)) ≤ 1 + 1210 / 100 * u := by
      have h15 : K * (1 + u * (2 + u)) ≤ (1 + 1003 / 100 * u) * (1 + u * (2 + u)) :=
        mul_le_mul_of_nonneg_right hK2 (by positivity)
      refine h15.trans ?_
      have : u * u * u ≤ u * (1 / 1000000) * u := mul_le_mul_of_nonneg_right huu hu0
      nlinarith
    have h16 := mul_le_mul_of_nonneg_left h14 (show 0 ≤ -s2 by linarith)
    linarith
  have h17 : u * (-s2) ≤ u * ((1 + u) * T) :=
    mul_le_mul_of_nonneg_left (by rw [← abs_of_neg hneg]; exact hs2abs) hu0
  linarith

/-- The arithmetic of line 25, size of the result, without an imaginary part. -/
private lemma upper_size {T s K q w e E : ℝ} (hT0 : 0 ≤ T) (hs : |s| ≤ (1 + u) * T) (hK1 : 1 ≤ K)
    (hK2 : K ≤ 1 + 1003 / 100 * u) (hqe : |q - s * K| ≤ u * |s * K| + etaMin / 2)
    (hw : |w - (q + e)| ≤ u * |q + e|) (he0 : 0 ≤ e) (he1 : e ≤ E * (1 + u)) (heta : etaMin ≤ E) (hE : 0 ≤ E) :
    |w| ≤ (1 + 20 * u) * T + 10 * E := by
  have hu0 := u_nonneg
  have hu : u ≤ 1 / 1000000 := le_trans u_le (by norm_num)
  have huu : u * u ≤ u * (1 / 1000000) := mul_le_mul_of_nonneg_left hu hu0
  have heta0 := etaMin_nonneg
  have hsK : |s * K| ≤ (1 + u) * T * (1 + 1003 / 100 * u) := by
    rw [abs_mul, abs_of_nonneg (le_trans zero_le_one hK1)]
    exact mul_le_mul hs hK2 (le_trans zero_le_one hK1) (mul_nonneg one_add_u_pos.le hT0)
  have hqabs : |q| ≤ (1 + u) * ((1 + u) * T * (1 + 1003 / 100 * u)) + etaMin / 2 := by
    have h5 := abs_sub_abs_le_abs_sub q (s * K)
    have h7 := mul_le_mul_of_nonneg_left hsK one_add_u_pos.le
    linarith
  have hwabs : |w| ≤ (1 + u) * (|q| + e) := by
    have h5 := abs_sub_abs_le_abs_sub w (q + e)
    have h7 : |q + e| ≤ |q| + e := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg he0]
    have h8 := mul_le_mul_of_nonneg_left h7 one_add_u_pos.le
    linarith
  have h9 : (1 + u) * (|q| + e)
      ≤ (1 + u) * ((1 + u) * ((1 + u) * T * (1 + 1003 / 100 * u)) + etaMin / 2 + e) :=
    mul_le_mul_of_nonneg_left (by linarith) one_add_u_pos.le
  have h10 : (1 + u) * ((1 + u) * ((1 + u) * (1 + 1003 / 100 * u))) ≤ 1 + 20 * u := by
    have h11 : (1 + u) * ((1 + u) * (1 + u)) ≤ 1 + 31 / 10 * u := by
      have : u * u * u ≤ u * (1 / 1000000) * u := mul_le_mul_of_nonneg_right huu hu0
      nlinarith
    have h12 := mul_le_mul_of_nonneg_right h11 (show 0 ≤ 1 + 1003 / 100 * u by linarith)
    refine le_trans (le_of_eq (by ring)) (h12.trans ?_)
    nlinarith
  have h13 := mul_le_mul_of_nonneg_right h10 hT0
  have h14 : (1 + u) * (etaMin / 2 + e) ≤ 10 * E := by
    have h15 : e ≤ 2 * E := by
      refine he1.trans ?_
      have := mul_le_mul_of_nonneg_left (show 1 + u ≤ 2 by linarith) hE
      linarith
    have h17 : (1 + u) * (etaMin / 2 + e) ≤ 2 * (3 * E) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
    linarith
  linarith

/-- The arithmetic of line 32, size of the result, without an imaginary part. -/
private lemma lower_size {T m s1 z w c : ℝ} (hT0 : 0 ≤ T) (hm0 : 0 ≤ m) (hmT : m ≤ T) (hc0 : 0 ≤ c)
    (hc2 : c ≤ 901 / 100 * u) (hs1T : |s1| ≤ (1 + u) * T) (hwabs : |w| ≤ (1 + u) * (|s1| + z))
    (hz : (etaMin / 2 ≤ u * T ∧ z ≤ c * m + u * (c * m) + etaMin / 2) ∨ (|s1| ≤ T ∧ z ≤ 2 * (c * m))) :
    |w| ≤ (1 + 20 * u) * T := by
  have hu0 := u_nonneg
  have hu : u ≤ 1 / 1000000 := le_trans u_le (by norm_num)
  refine hwabs.trans ?_
  have hcm : c * m ≤ 901 / 100 * u * T :=
    le_trans (mul_le_mul_of_nonneg_right hc2 hm0) (mul_le_mul_of_nonneg_left hmT (by linarith))
  have huT := mul_nonneg hu0 hT0
  rcases hz with ⟨h6, hz1⟩ | ⟨hs1s, hz2⟩
  · have h8 : u * (c * m) ≤ u * (901 / 100 * u * T) := mul_le_mul_of_nonneg_left hcm hu0
    have h9 : u * (901 / 100 * u * T) ≤ 1 / 1000 * (u * T) := by
      have := mul_le_mul_of_nonneg_right (show 901 / 100 * u ≤ 1 / 1000 by linarith) huT
      linarith
    have h10 : |s1| + z ≤ (1 + 1203 / 100 * u) * T := by linarith
    refine (mul_le_mul_of_nonneg_left h10 one_add_u_pos.le).trans ?_
    have h11 : (1 + u) * (1 + 1203 / 100 * u) ≤ 1 + 20 * u := by nlinarith
    have := mul_le_mul_of_nonneg_right h11 hT0
    linarith
  · have h10 : |s1| + z ≤ (1 + 1802 / 100 * u) * T := by linarith
    refine (mul_le_mul_of_nonneg_left h10 one_add_u_pos.le).trans ?_
    have h11 : (1 + u) * (1 + 1802 / 100 * u) ≤ 1 + 20 * u := by nlinarith
    have := mul_le_mul_of_nonneg_right h11 hT0
    linarith

/-- `real_upper`. The pair encloses the real number `v` with reserve (`v` is compared with the real part of the
middle; this is weaker than the page's reserve with the modulus). The last three clauses are the finer form and the
size for a real middle. -/
theorem real_upper.contract (M : ArithModel) {k : Kind} (p : _root_.MidRad k) (v : ℝ)
    -- contracts of the functions that make the pairs: the radius is `≥ 0`, `+∞` or "not a number" (`MidRad.Encloses`)
    (r_nonneg : NonNegOrInf p.2)
    -- page, Assumes: the pair encloses `v` with reserve (callers: `weights/tail.py:122, 174, 175, 232, 233, 437, 439`)
    (reserve : p.2.IsFin → |v - (reMid p.1).val| ≤ p.2.val - (2 : ℝ) ^ (-45 : ℤ) * (|(reMid p.1).val| + p.2.val))
    (hf : (real_upper M p).IsFin) :
    p.1.IsFin ∧ p.2.IsFin ∧ v + 240 * u * (‖p.1.val‖ + p.2.val) ≤ (real_upper M p).val ∧
    (∀ S : ℝ, 0 ≤ S → v ≤ (reMid p.1).val + p.2.val - 850 * u * S → ‖p.1.val‖ + p.2.val ≤ (3 + 1 / 10 ^ 9) * S →
      v + 800 * u * S ≤ (real_upper M p).val) ∧
    (k = .real → |(real_upper M p).val| ≤ (1 + 20 * u) * (‖p.1.val‖ + p.2.val) + 1 / 10 ^ 299) := by
  set m := reMid p.1 with hm
  set r := p.2 with hr
  set b := absIm p.1 with hb
  set s1 := M.add_rn m r with hs1
  set s2 := M.add_rn s1 b with hs2
  set K := M.add_rn float64One (lit M (1 / 10 ^ 15)) with hK
  set q := M.mul_rn s2 K with hq
  set e := lit M (1 / 10 ^ 300) with he
  have hw : real_upper M p = M.add_rn q e := rfl
  rw [hw] at hf ⊢
  have h1 := add_rn_isFin_args M hf
  have h2 := mul_rn_isFin_args M h1.1
  have h3 := add_rn_isFin_args M h2.1
  have h4 := add_rn_isFin_args M h3.1
  have hmf : m.IsFin := h4.1
  have hrf : r.IsFin := h4.2
  have hbf : b.IsFin := h3.2
  have hp := parts p.1 hmf hbf
  rw [← hm, ← hb] at hp
  have hr0 : 0 ≤ r.val := r_nonneg.2 hrf
  have hres := abs_le.1 (reserve hrf)
  have h45 : (2 : ℝ) ^ (-45 : ℤ) = 256 * u := by unfold u; norm_num
  rw [h45] at hres
  have hu0 := u_nonneg
  have hu : u ≤ 1 / 1000000 := le_trans u_le (by norm_num)
  have huu : u * u ≤ u * (1 / 1000000) := mul_le_mul_of_nonneg_left hu hu0
  have hKv := one_add_1e15 M
  rw [← hK] at hKv
  have h299 : (1 : ℝ) / 10 ^ 299 = 10 * (1 / 10 ^ 300) := by
    rw [show (300 : ℕ) = 299 + 1 by norm_num, pow_succ]; field_simp
  have htiny := tiny_const M
  rw [← he] at htiny
  obtain ⟨_, t2, t3, t4⟩ := htiny
  have hE0 : (0 : ℝ) ≤ 1 / 10 ^ 300 := by positivity
  rw [h299]
  clear h299
  generalize (1 : ℝ) / 10 ^ 300 = E at t2 t3 t4 hE0 ⊢
  have heta := etaMin_nonneg
  have heps : 1000 * etaMin ≤ e.val := by linarith
  have heta1 : etaMin ≤ E := by linarith
  have he0 : 0 ≤ e.val := le_trans (by linarith) heps
  clear_value e
  set T := |m.val| + r.val with hT
  have hT0 : 0 ≤ T := add_nonneg (abs_nonneg _) hr0
  set a := m.val + r.val with ha
  have haT : |a| ≤ T := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg hr0]
  -- the two sums
  have e1 := add_rn_rel_err M h3.1
  rw [← hs1, ← ha] at e1
  have e1' : |s1.val - a| ≤ u * T := e1.trans (mul_le_mul_of_nonneg_left haT hu0)
  have e1a := abs_le.1 e1'
  have hs1T : |s1.val| ≤ (1 + u) * T := by
    have := abs_sub_abs_le_abs_sub s1.val a
    linarith
  have hb0 : 0 ≤ b.val := hp.2.2.2
  have hs2v : s2.val = M.rn (s1.val + b.val) := by rw [hs2, add_rn_val M (hs2 ▸ h2.1)]
  have hs12 : s1.val ≤ s2.val := by
    rw [hs2v]
    exact le_rn_of_le M (isFloat64Unbounded_val h3.1) (by linarith)
  have e2 := add_rn_rel_err M h2.1
  rw [← hs2] at e2
  have e2a := abs_le.1 e2
  have hsb : |s1.val + b.val| ≤ (1 + u) * T + b.val := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg hb0]
    linarith
  have hs2low : a + (1 - u) * b.val - u * T - u * ((1 + u) * T) ≤ s2.val := by
    have h5 := mul_le_mul_of_nonneg_left hsb hu0
    linarith [e2a.1, e1a.1]
  -- the product and the last sum
  have hK1 : 1 ≤ K.val := le_trans (by linarith) hKv.2.1
  have hqv : q.val = M.rn (s2.val * K.val) := by rw [hq, mul_rn_val M (hq ▸ h1.1)]
  have hwv : (M.add_rn q e).val = M.rn (q.val + e.val) := add_rn_val M hf
  have hqe : |q.val - s2.val * K.val| ≤ u * |s2.val * K.val| + etaMin / 2 := by
    rw [hqv]; exact abs_rn_sub_le M _
  have ew := add_rn_rel_err M hf
  have hpq : 0 ≤ s2.val → s2.val ≤ q.val := fun hpos => by
    rw [hqv]
    exact le_rn_of_le M (isFloat64Unbounded_val h2.1) (le_mul_of_one_le_right hpos hK1)
  have hpw : 0 ≤ s2.val → s2.val ≤ (M.add_rn q e).val := fun hpos => by
    have h5 := hpq hpos
    rw [hwv]
    exact le_rn_of_le M (isFloat64Unbounded_val h2.1) (by linarith)
  have hfinal : a + (1 - u) * b.val - 1422 / 100 * u * T ≤ (M.add_rn q e).val :=
    upper_low hT0 hb0 e1a.1 hs1T hs12 hs2low hK1 hKv.2.2 hpq hpw hqe ew heps
  have hnorm : ‖p.1.val‖ ≤ |m.val| + b.val := hp.2.1
  have hmn : |m.val| ≤ ‖p.1.val‖ := hp.2.2.1
  have hv : v ≤ a - 256 * u * T := by
    rw [ha]; linarith [hres.2]
  refine ⟨hp.1, hrf, ?_, ?_, ?_⟩
  · have h5 : 240 * u * (‖p.1.val‖ + r.val) ≤ 240 * u * (T + b.val) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h6 : 241 * u * b.val ≤ (1 - u) * b.val := by
      have := mul_le_mul_of_nonneg_right (show 241 * u ≤ 1 - u by linarith) hb0
      linarith
    linarith
  · intro S hS hvS hTS
    have h5 : T ≤ (3 + 1 / 10 ^ 9) * S := le_trans (by linarith) hTS
    have h6 : u * T ≤ u * ((3 + 1 / 10 ^ 9) * S) := mul_le_mul_of_nonneg_left h5 hu0
    have h7 : 0 ≤ (1 - u) * b.val := mul_nonneg one_sub_u_nonneg hb0
    have h8 : 0 ≤ u * S := mul_nonneg hu0 hS
    linarith
  · intro hk
    have hbz : b = float64Zero := by
      rw [hb]; subst hk; rfl
    have hbv : b.val = 0 := by rw [hbz]; rfl
    have hs21 : s2.val = s1.val := by
      rw [hs2v, hbv, add_zero, rn_of_unbounded M (isFloat64Unbounded_val h3.1)]
    have hs2abs : |s2.val| ≤ (1 + u) * T := by rw [hs21]; exact hs1T
    have h := upper_size hT0 hs2abs hK1 hKv.2.2 hqe ew he0 t3 heta1 hE0
    have hTn : (1 + 20 * u) * T ≤ (1 + 20 * u) * (‖p.1.val‖ + r.val) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith

/-- `x - (+∞)` is never `+∞`. -/
private lemma sub_posInf_ne (M : ArithModel) (x : Float64Val) : M.sub_rn x .posInf ≠ .posInf := by
  rw [M.sub_rn_eq]
  rcases x with ⟨x, hx⟩ | _ | _ | _ <;> simp [Float64Val.neg, ieeeAdd]

/-- A difference of a number that is not `+∞` and a number `≥ 0` (or `+∞`, or "not a number") is never `+∞`. -/
private lemma sub_ne_posInf (M : ArithModel) {x y : Float64Val} (hx : x ≠ .posInf) (hy : NonNegOrInf y) :
    M.sub_rn x y ≠ .posInf := by
  rw [M.sub_rn_eq]
  rcases x with ⟨x, hxf⟩ | _ | _ | _
  · rcases y with ⟨y, hyf⟩ | _ | _ | _
    · have hy0 : 0 ≤ y := hy.2 trivial
      change roundRNVal M.rn M.rn_mem (x + -y) ≠ .posInf
      unfold roundRNVal
      split_ifs with h1 h2
      · simp
      · refine absurd ?_ h1
        have h3 : M.rn (x + -y) ≤ x := rn_le_of_le M hxf.1 (by linarith)
        have h4 : 0 ≤ M.rn (x + -y) := rn_nonneg M h2.le
        rw [abs_of_nonneg h4]
        exact h3.trans ((le_abs_self x).trans hxf.2)
      · simp
    · simp [Float64Val.neg, ieeeAdd]
    · exact absurd rfl hy.1
    · simp [Float64Val.neg, ieeeAdd]
  · exact absurd rfl hx
  · rcases y with ⟨y, hyf⟩ | _ | _ | _ <;> simp [ieeeAdd, Float64Val.neg]
  · rcases y with ⟨y, hyf⟩ | _ | _ | _ <;> simp [ieeeAdd, Float64Val.neg]

private lemma nni_abs (x : Float64Val) : NonNegOrInf x.abs := by
  refine ⟨?_, fun _ => by rw [val_abs]; exact abs_nonneg _⟩
  rcases x with ⟨x, hx⟩ | _ | _ | _ <;> simp [Float64Val.abs]

/-- Line 32 never returns `+∞`, also for infinite inputs and "not a number". -/
private lemma real_lower_ne_posInf (M : ArithModel) {k : Kind} (p : _root_.MidRad k) (r_nonneg : NonNegOrInf p.2) :
    real_lower M p ≠ .posInf := by
  have h15 := lit_small M (x := 1 / 10 ^ 15) (by positivity) (by norm_num)
    (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -60)) (by norm_num))
  have hcpos : 0 < (lit M (1 / 10 ^ 15)).val :=
    lt_of_lt_of_le (mul_pos (by have := u_le; have : u < 1 := lt_of_le_of_lt this (by norm_num); linarith)
      (by positivity)) h15.2.1
  have hb : NonNegOrInf (absIm p.1) := by
    cases k with
    | real => exact nonNegOrInf_zero
    | complex => exact nni_abs _
  unfold real_lower
  by_cases hz : M.mul_rn (lit M (1 / 10 ^ 15)) (reMid p.1).abs = .posInf
  · rw [hz]; exact sub_posInf_ne M _
  have hm : reMid p.1 ≠ .posInf := by
    intro h
    refine hz ?_
    obtain ⟨c, hc, hce⟩ := exists_finite_of_isFin h15.1
    have hc0 : 0 < c := by rw [hce] at hcpos; exact hcpos
    rw [h, hce, M.mul_rn_eq]
    simp [Float64Val.abs, ieeeMul, hc0, hc0.ne']
  exact sub_ne_posInf M (sub_ne_posInf M (sub_ne_posInf M hm r_nonneg) hb)
    (nonNegOrInf_mul_rn M (nonNegOrInf_of_fin h15.1 hcpos.le) (nni_abs _))

/-- `real_lower`. Same assumption as `real_upper`. The result is never `+∞` (also if nothing is finite). If it is
finite, it is a lower bound. -/
theorem real_lower.contract (M : ArithModel) {k : Kind} (p : _root_.MidRad k) (v : ℝ)
    (r_nonneg : NonNegOrInf p.2)
    -- page, Assumes: the pair encloses `v` with reserve (callers: `weights/tail.py:122, 174, 175, 232, 233`)
    (reserve : p.2.IsFin → |v - (reMid p.1).val| ≤ p.2.val - (2 : ℝ) ^ (-45 : ℤ) * (|(reMid p.1).val| + p.2.val)) :
    real_lower M p ≠ .posInf ∧ ((real_lower M p).IsFin →
      p.1.IsFin ∧ p.2.IsFin ∧ (real_lower M p).val ≤ v - 250 * u * (‖p.1.val‖ + p.2.val) ∧
      (∀ S : ℝ, 0 ≤ S → (reMid p.1).val - p.2.val + 850 * u * S ≤ v → ‖p.1.val‖ + p.2.val ≤ 4 * S →
        (real_lower M p).val ≤ v - 800 * u * S) ∧
      (k = .real → |(real_lower M p).val| ≤ (1 + 20 * u) * (‖p.1.val‖ + p.2.val))) := by
  refine ⟨real_lower_ne_posInf M p r_nonneg, fun hf => ?_⟩
  set m := reMid p.1 with hm
  set r := p.2 with hr
  set b := absIm p.1 with hb
  set s1 := M.sub_rn m r with hs1
  set s2 := M.sub_rn s1 b with hs2
  set z := M.mul_rn (lit M (1 / 10 ^ 15)) m.abs with hz
  have hw : real_lower M p = M.sub_rn s2 z := rfl
  rw [hw] at hf ⊢
  have h1 := sub_rn_isFin_args M hf
  have h3 := sub_rn_isFin_args M h1.1
  have h4 := sub_rn_isFin_args M h3.1
  have h5 := mul_rn_isFin_args M h1.2
  have hmf : m.IsFin := h4.1
  have hrf : r.IsFin := h4.2
  have hbf : b.IsFin := h3.2
  have hp := parts p.1 hmf hbf
  rw [← hm, ← hb] at hp
  have hr0 : 0 ≤ r.val := r_nonneg.2 hrf
  have hres := abs_le.1 (reserve hrf)
  have h45 : (2 : ℝ) ^ (-45 : ℤ) = 256 * u := by unfold u; norm_num
  rw [h45] at hres
  have hu0 := u_nonneg
  have hu : u ≤ 1 / 1000000 := le_trans u_le (by norm_num)
  have huu : u * u ≤ u * (1 / 1000000) := mul_le_mul_of_nonneg_left hu hu0
  have h15 := lit_small M (x := 1 / 10 ^ 15) (by positivity) (by norm_num)
    (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -60)) (by norm_num))
  have hc0 : 0 ≤ (lit M (1 / 10 ^ 15)).val := le_trans (mul_nonneg one_sub_u_nonneg (by positivity)) h15.2.1
  have hc2 : (lit M (1 / 10 ^ 15)).val ≤ (901 / 100 : ℝ) * u := by
    refine h15.2.2.trans ?_
    have h9 : (1 : ℝ) / 10 ^ 15 ≤ (9008 / 1000 : ℝ) * u := by unfold u; norm_num
    refine le_trans (mul_le_mul_of_nonneg_left h9 one_add_u_pos.le) ?_
    nlinarith
  set c := (lit M (1 / 10 ^ 15)).val with hc
  have hzv : z.val = M.rn (c * |m.val|) := by rw [hz, mul_rn_val M (hz ▸ h1.2), val_abs]
  have hz0 : 0 ≤ z.val := by rw [hzv]; exact rn_nonneg M (mul_nonneg hc0 (abs_nonneg _))
  set T := |m.val| + r.val with hT
  have hT0 : 0 ≤ T := add_nonneg (abs_nonneg _) hr0
  set a := m.val - r.val with ha
  have haT : |a| ≤ T := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg hr0]
  have e1 := sub_rn_rel_err M h3.1
  rw [← hs1, ← ha] at e1
  have e1a := abs_le.1 (e1.trans (mul_le_mul_of_nonneg_left haT hu0))
  have hs1T : |s1.val| ≤ (1 + u) * T := by
    have := abs_sub_abs_le_abs_sub s1.val a
    have h6 := e1.trans (mul_le_mul_of_nonneg_left haT hu0)
    linarith
  have hb0 : 0 ≤ b.val := hp.2.2.2
  have hs2v : s2.val = M.rn (s1.val - b.val) := by rw [hs2, sub_rn_val M (hs2 ▸ h1.1)]
  have hs21 : s2.val ≤ s1.val := by
    rw [hs2v]
    exact rn_le_of_le M (isFloat64Unbounded_val h3.1) (by linarith)
  have hwv : (M.sub_rn s2 z).val = M.rn (s2.val - z.val) := sub_rn_val M hf
  have hws2 : (M.sub_rn s2 z).val ≤ s2.val := by
    rw [hwv]
    exact rn_le_of_le M (isFloat64Unbounded_val h1.1) (by linarith)
  have e2 := sub_rn_rel_err M h1.1
  rw [← hs2] at e2
  have e2a := abs_le.1 e2
  have hsb : |s1.val - b.val| ≤ (1 + u) * T + b.val := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg hb0]
    linarith
  have huT : 0 ≤ u * T := mul_nonneg hu0 hT0
  have hub : 0 ≤ u * b.val := mul_nonneg hu0 hb0
  have huuT : u * u * T ≤ u * (1 / 1000000) * T := mul_le_mul_of_nonneg_right huu hT0
  have hfinal : (M.sub_rn s2 z).val ≤ a - (1 - u) * b.val + u * T + u * ((1 + u) * T) := by
    have h6 := mul_le_mul_of_nonneg_left hsb hu0
    linarith [e2a.2, e1a.2]
  have hnorm : ‖p.1.val‖ ≤ |m.val| + b.val := hp.2.1
  have hmn : |m.val| ≤ ‖p.1.val‖ := hp.2.2.1
  have hv : a + 256 * u * T ≤ v := by
    rw [ha]; linarith [hres.1]
  refine ⟨hp.1, hrf, ?_, ?_, ?_⟩
  · have h6 : 250 * u * (‖p.1.val‖ + r.val) ≤ 250 * u * (T + b.val) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h7 : 251 * u * b.val ≤ (1 - u) * b.val := by
      have := mul_le_mul_of_nonneg_right (show 251 * u ≤ 1 - u by linarith) hb0
      linarith
    linarith
  · intro S hS hvS hTS
    have h6 : T ≤ 4 * S := le_trans (by linarith) hTS
    have h7 : u * T ≤ u * (4 * S) := mul_le_mul_of_nonneg_left h6 hu0
    have h8 : 0 ≤ (1 - u) * b.val := mul_nonneg one_sub_u_nonneg hb0
    have h9 : 0 ≤ u * S := mul_nonneg hu0 hS
    linarith
  · intro hk
    have hbz : b = float64Zero := by
      rw [hb]; subst hk; rfl
    have hbv : b.val = 0 := by rw [hbz]; rfl
    have hs2s : s2.val = s1.val := by
      rw [hs2v, hbv, sub_zero, rn_of_unbounded M (isFloat64Unbounded_val h3.1)]
    have hwabs : |(M.sub_rn s2 z).val| ≤ (1 + u) * (|s1.val| + z.val) := by
      have h6 := abs_sub_abs_le_abs_sub (M.sub_rn s2 z).val (s2.val - z.val)
      have h7 := sub_rn_rel_err M hf
      have h8 : |s2.val - z.val| ≤ |s1.val| + z.val := by
        rw [hs2s]
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg hz0]
      have h9 := mul_le_mul_of_nonneg_left h8 one_add_u_pos.le
      linarith
    have hm1 : |m.val| ≤ T := le_add_of_nonneg_right hr0
    have hcm0 : 0 ≤ c * |m.val| := mul_nonneg hc0 (abs_nonneg _)
    have hz' : (etaMin / 2 ≤ u * T ∧ z.val ≤ c * |m.val| + u * (c * |m.val|) + etaMin / 2) ∨
        (|s1.val| ≤ T ∧ z.val ≤ 2 * (c * |m.val|)) := by
      by_cases hbig : (2 : ℝ) ^ (-1022 : ℤ) ≤ T
      · refine Or.inl ⟨?_, ?_⟩
        · have h7 : etaMin / 2 = u * (2 : ℝ) ^ (-1022 : ℤ) := by
            rw [etaMin_eq]; unfold u
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), div_eq_iff (by norm_num : (2 : ℝ) ≠ 0),
              ← zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
            norm_num
          rw [h7]; exact mul_le_mul_of_nonneg_left hbig hu0
        · rw [hzv]
          have := (abs_le.1 (abs_rn_sub_le_of_nonneg M hcm0)).2
          linarith
      · refine Or.inr ⟨?_, ?_⟩
        · have hTf : IsFloat64Unbounded T := by
            refine float_add_small ?_ (isFloat64Unbounded_val hrf) hT0 (not_le.1 hbig)
            have := isFloat64Unbounded_val (isFin_abs_iff.2 hmf)
            rwa [val_abs] at this
          rw [hs1, sub_rn_val M (hs1 ▸ h3.1), ← ha]
          exact abs_rn_le_of_abs_le M hTf haT
        · have h6 := M.rn_nearest (c * |m.val|) 0 ⟨0, 0, by norm_num, by norm_num, by norm_num⟩
          rw [zero_sub, abs_neg, abs_of_nonneg hcm0, ← hzv] at h6
          linarith [(abs_le.1 h6).2]
    have h := lower_size hT0 (abs_nonneg _) hm1 hc0 hc2 hs1T hwabs hz'
    have hTn : (1 + 20 * u) * T ≤ (1 + 20 * u) * (‖p.1.val‖ + r.val) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith

/-! ## `_inverse_t` (lines 139-143) -/

open Classical in
/-- `_inverse_t`, one entry: `a` is the left end of the interval in `t`. -/
noncomputable def _inverse_t (M : ArithModel) (a : Float64Val) : Prop × Float64Val :=
  (a = float64Zero,
    M.mul_rn (if a = float64Zero then float64Zero else M.div_rn float64One (if a = float64Zero then float64One else a))
      (M.add_rn float64One (lit M (1 / 10 ^ 15))))

/-- `_inverse_t`. The first output is true exactly if `a = 0`; then `inv = 0`. If `a > 0`, then `inv` is `+∞` or a
finite number `≥ (1 + 7u) / a`, so `≥ (1 + 7u) / t` for every `t ≥ a`. -/
theorem _inverse_t.contract (M : ArithModel) (a : Float64Val)
    -- page, Assumes: the mesh points are finite, from 0 to 1 (test: `weights/tail.py:82`)
    (a_fin : a.IsFin) (a_nonneg : 0 ≤ a.val) (a_le_one : a.val ≤ 1) :
    ((_inverse_t M a).1 ↔ a.val = 0) ∧
    (a.val = 0 → (_inverse_t M a).2.IsFin ∧ (_inverse_t M a).2.val = 0) ∧
    (0 < a.val → (_inverse_t M a).2 = .posInf ∨
      ((_inverse_t M a).2.IsFin ∧ ∀ t : ℝ, a.val ≤ t → (1 + 7 * u) / t ≤ (_inverse_t M a).2.val)) := by
  have hu0 := u_nonneg
  have hu : u ≤ 1 / 1000000 := le_trans u_le (by norm_num)
  have huu : u * u ≤ u * (1 / 1000000) := mul_le_mul_of_nonneg_left hu hu0
  have hk := one_add_1e15 M
  have hzero : a = float64Zero ↔ a.val = 0 := by
    obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin a_fin
    constructor
    · intro h; rw [h]; rfl
    · intro h
      change x = 0 at h
      subst h; rfl
  set K := M.add_rn float64One (lit M (1 / 10 ^ 15)) with hK
  have hK1 : 1 ≤ K.val := le_trans (by linarith) hk.2.1
  refine ⟨hzero, fun h0 => ?_, fun hpos => ?_⟩
  · have h1 : (_inverse_t M a).2 = M.mul_rn float64Zero K := by
      unfold _inverse_t
      rw [hK]; simp only [if_pos (hzero.2 h0)]
    have h2 : M.mul_rn float64Zero K = roundRNVal M.rn M.rn_mem 0 := by
      rw [mul_rn_finite M isFin_float64Zero hk.1]
      simp [float64Zero, Float64Val.val]
    have h3 : (roundRNVal M.rn M.rn_mem 0).IsFin := by
      rw [roundRNVal_isFin_iff, rn_zero, abs_zero]; exact omegaMax_nonneg
    rw [h1, h2]
    exact ⟨h3, by rw [roundRNVal_val M h3, rn_zero]⟩
  have hne : ¬ a = float64Zero := fun h => hpos.ne' (hzero.1 h)
  have h1 : (_inverse_t M a).2 = M.mul_rn (M.div_rn float64One a) K := by
    unfold _inverse_t
    rw [hK]; simp only [if_neg hne]
  have hq1 : 1 ≤ 1 / a.val := by rw [le_div_iff₀ hpos]; linarith
  have hQ1 : 1 ≤ M.rn (1 / a.val) := le_rn_of_le M isFloat64Unbounded_one hq1
  have hdiv : M.div_rn float64One a = roundRNVal M.rn M.rn_mem (1 / a.val) := by
    rw [div_rn_finite M isFin_float64One a_fin hpos.ne', val_float64One]
  by_cases hQ : |M.rn (1 / a.val)| ≤ omegaMax
  swap
  · left
    have h2 : M.div_rn float64One a = .posInf := by
      rw [hdiv]; unfold roundRNVal
      rw [dif_neg hQ, if_pos (lt_of_lt_of_le one_pos hq1)]
    obtain ⟨k, hk', hke⟩ := exists_finite_of_isFin hk.1
    have hk0 : 0 < k := by
      have := hK1
      rw [hke] at this
      exact lt_of_lt_of_le one_pos this
    rw [h1, h2, hke, M.mul_rn_eq]
    simp [ieeeMul, hk0, hk0.ne']
  have hqf : (M.div_rn float64One a).IsFin := by
    rw [hdiv, roundRNVal_isFin_iff]; exact hQ
  have hqv : (M.div_rn float64One a).val = M.rn (1 / a.val) := by
    rw [hdiv] at hqf ⊢; exact roundRNVal_val M hqf
  have hprod : 1 ≤ M.rn (1 / a.val) * K.val := one_le_mul_of_one_le_of_one_le hQ1 hK1
  have hmul : M.mul_rn (M.div_rn float64One a) K = roundRNVal M.rn M.rn_mem (M.rn (1 / a.val) * K.val) := by
    rw [mul_rn_finite M hqf hk.1, hqv]
  by_cases hR : |M.rn (M.rn (1 / a.val) * K.val)| ≤ omegaMax
  swap
  · left
    rw [h1, hmul]; unfold roundRNVal
    rw [dif_neg hR, if_pos (lt_of_lt_of_le one_pos hprod)]
  right
  have hf : (M.mul_rn (M.div_rn float64One a) K).IsFin := by
    rw [hmul, roundRNVal_isFin_iff]; exact hR
  refine ⟨h1 ▸ hf, fun t ht => ?_⟩
  have hv : (M.mul_rn (M.div_rn float64One a) K).val = M.rn (M.rn (1 / a.val) * K.val) := by
    rw [mul_rn_val M hf, hqv]
  rw [h1, hv]
  have hn : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have h2 := rn_ge_of_normal M (hn.trans hq1)
  have h3 := rn_ge_of_normal M (hn.trans hprod)
  have h4 : (1 - u) * (1 / a.val) * (1 + 10 * u) ≤ M.rn (1 / a.val) * K.val :=
    mul_le_mul h2 hk.2.1 (by linarith) (le_trans zero_le_one hQ1)
  have h5 : 1 + 7 * u ≤ (1 - u) * ((1 - u) * (1 + 10 * u)) := by
    have : 0 ≤ u * u * u := mul_nonneg (mul_nonneg hu0 hu0) hu0
    nlinarith
  have h6 : (1 + 7 * u) / a.val ≤ (1 - u) * ((1 - u) * (1 / a.val) * (1 + 10 * u)) := by
    have h7 := mul_le_mul_of_nonneg_right h5 (show 0 ≤ 1 / a.val by positivity)
    rw [mul_one_div] at h7
    exact le_trans h7 (le_of_eq (by ring))
  have h8 : (1 + 7 * u) / t ≤ (1 + 7 * u) / a.val :=
    div_le_div_of_nonneg_left (by linarith) hpos ht
  exact h8.trans (h6.trans ((mul_le_mul_of_nonneg_left h4 one_sub_u_nonneg).trans h3))

/-! ## Calls of NumPy (`Assumptions.md`, section 8, L7) -/

/-- `np.hypot` of two arrays: a finite result comes from finite arguments, is `≥ 0`, and has a relative error `50 u`
if the exact value is in the normal range. -/
def npHypot (a b : Float64Val) : Prog Float64Val := Prog.any fun h =>
  h ≠ .negInf ∧ (h.IsFin → a.IsFin ∧ b.IsFin ∧ 0 ≤ h.val ∧
    ((2 : ℝ) ^ (-1022 : ℤ) ≤ Real.sqrt (a.val ^ 2 + b.val ^ 2) →
      |h.val - Real.sqrt (a.val ^ 2 + b.val ^ 2)| ≤ 50 * u * Real.sqrt (a.val ^ 2 + b.val ^ 2)))

/-- `x ** 2` of an array: the square of `±∞` or "not a number" is not finite; relative error `30 u` in the normal
range. -/
def npSquare (x : Float64Val) : Prog Float64Val := Prog.any fun f =>
  f ≠ .negInf ∧ (f.IsFin → x.IsFin ∧ 0 ≤ f.val ∧
    ((2 : ℝ) ^ (-1022 : ℤ) ≤ x.val ^ 2 → |f.val - x.val ^ 2| ≤ 30 * u * x.val ^ 2))

open Classical in
/-- `np.maximum`: "not a number" is handed on. -/
noncomputable def npMaximum (a b : Float64Val) : Float64Val :=
  if a = .nan ∨ b = .nan then .nan else if a.lt b then b else a

/-- `1 + 1e-14`. -/
private lemma one_add_1e14 (M : ArithModel) :
    (M.add_rn float64One (lit M (1 / 10 ^ 14))).IsFin ∧
    1 + 88 * u ≤ (M.add_rn float64One (lit M (1 / 10 ^ 14))).val := by
  have h14 := lit_small M (x := 1 / 10 ^ 14) (by positivity) (by norm_num)
    (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -60)) (by norm_num))
  have hu0 := u_nonneg
  have hu : u ≤ 1 / 1000000 := le_trans u_le (by norm_num)
  have huu : u * u ≤ u * (1 / 1000000) := mul_le_mul_of_nonneg_left hu hu0
  have hc1 : (90 : ℝ) * u ≤ (lit M (1 / 10 ^ 14)).val := by
    refine le_trans ?_ h14.2.1
    have h9 : (9004 / 100 : ℝ) * u ≤ 1 / 10 ^ 14 := by unfold u; norm_num
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h9 one_sub_u_nonneg)
    nlinarith
  have hc2 : (lit M (1 / 10 ^ 14)).val ≤ 1 / 2 :=
    h14.2.2.trans (le_trans (mul_le_mul_of_nonneg_right (by linarith : 1 + u ≤ 2) (by positivity)) (by norm_num))
  set c := (lit M (1 / 10 ^ 14)).val with hc
  have hc0 : 0 ≤ c := le_trans (by positivity) hc1
  have hfin : (M.add_rn float64One (lit M (1 / 10 ^ 14))).IsFin := by
    rw [add_rn_finite M isFin_float64One h14.1, val_float64One, ← hc, roundRNVal_isFin_iff]
    refine abs_rn_le_omegaMax M ?_
    rw [abs_of_nonneg (by linarith)]
    exact le_trans (by linarith) two_le_omegaMax
  refine ⟨hfin, ?_⟩
  rw [add_rn_val M hfin, val_float64One, ← hc]
  have hn : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 + c :=
    le_trans (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)) (by linarith)
  refine le_trans ?_ (rn_ge_of_normal M hn)
  have h1 := mul_le_mul_of_nonneg_left (show 1 + 90 * u ≤ 1 + c by linarith) one_sub_u_nonneg
  refine le_trans ?_ h1
  nlinarith

/-- What `MidRad.upper` gives for a real pair whose radius is at least `2^-1022`. -/
private lemma upper_facts (M : ArithModel) (p : _root_.MidRad .real) {x : ℝ}
    (encloses : _root_.MidRad.Encloses p (x : ℂ))
    (floor : p.2.IsFin → (2 : ℝ) ^ (-1022 : ℤ) ≤ p.2.val)
    {v : Float64Val} (call : v ∈ bounds.bernstein.MidRad.upper M p) :
    v ≠ .negInf ∧ (v.IsFin → (1 + 29 * u) * |x| ≤ v.val ∧ (1 + 29 * u) * (2 : ℝ) ^ (-1022 : ℤ) ≤ v.val) := by
  have h := bounds.bernstein.MidRad.upper.contract M p (x : ℂ) encloses (fun h => by cases h) call
  refine ⟨h.1, fun hf => ?_⟩
  obtain ⟨_, h2, h3, _, _, h6⟩ := h.2 hf
  have hr := floor h2
  set S := ‖NumOf.val (k := .real) p.1‖ + p.2.val with hS
  have hn : (2 : ℝ) ^ (-1022 : ℤ) ≤ S := le_trans hr (le_add_of_nonneg_left (norm_nonneg _))
  have h29 : 0 ≤ 1 + 29 * u := by linarith [u_nonneg]
  rw [Complex.norm_real, Real.norm_eq_abs] at h3
  exact ⟨(mul_le_mul_of_nonneg_left h3 h29).trans (h6 hn), (mul_le_mul_of_nonneg_left hn h29).trans (h6 hn)⟩

/-! ## The operations of `MidRad` that the two enclosures call

`MidRad.__add__` and `MidRad.__mul__` (`bounds/bernstein.py:57-61, 71-76`) have their own theorems. Here the definitions of
`decaying_enclosure` and `angular_enclosure` follow their lines with the two operations as arguments, and the contracts
assume of them what `PairOps` says (page `Audit/bounds/bernstein.md`). `__sub__`, `__rsub__`: an exact change of sign,
then `__add__` (lines 65-69). A plain number `c` is the pair `(c, 0)` (lines 27-38). -/

/-- The middle of a real pair, as a float. -/
def midF (p : _root_.MidRad .real) : Float64Val := p.1

/-- `-v` of a pair (line 55): exact. -/
def pairNeg (p : _root_.MidRad .real) : _root_.MidRad .real := (Float64Val.neg (midF p), p.2)

/-- A plain number as a pair. -/
def pairNum (c : Float64Val) : _root_.MidRad .real := (c, float64Zero)

/-- What is used of `__add__` and `__mul__`. -/
structure PairOps (add mul : _root_.MidRad .real → _root_.MidRad .real → Prog (_root_.MidRad .real)) : Prop where
  add_total : ∀ a b, ∃ p, p ∈ add a b
  mul_total : ∀ a b, ∃ p, p ∈ mul a b
  -- page, `__add__`, Concludes: enclosure; a finite radius shows finite inputs and is at least each radius
  add_spec : ∀ a b (x y : ℝ), _root_.MidRad.Encloses a (x : ℂ) → _root_.MidRad.Encloses b (y : ℂ) → ∀ p ∈ add a b,
    _root_.MidRad.Encloses p ((x + y : ℝ) : ℂ) ∧ (p.2.IsFin → a.2.IsFin ∧ a.2.val ≤ p.2.val)
  -- page, `__mul__`, Concludes: enclosure; a finite radius is at least `RN(1e-300) ≥ 2^-1022`
  mul_spec : ∀ a b (x y : ℝ), _root_.MidRad.Encloses a (x : ℂ) → _root_.MidRad.Encloses b (y : ℂ) → ∀ p ∈ mul a b,
    _root_.MidRad.Encloses p ((x * y : ℝ) : ℂ) ∧ (p.2.IsFin → (2 : ℝ) ^ (-1022 : ℤ) ≤ p.2.val)

private lemma encloses_congr {p : _root_.MidRad .real} {a b : ℝ} (h : _root_.MidRad.Encloses p (a : ℂ)) (e : a = b) :
    _root_.MidRad.Encloses p (b : ℂ) := e ▸ h

private lemma pairNeg_encloses {p : _root_.MidRad .real} {x : ℝ} (h : _root_.MidRad.Encloses p (x : ℂ)) :
    _root_.MidRad.Encloses (pairNeg p) ((-x : ℝ) : ℂ) := by
  refine ⟨h.1, fun _ => Complex.ofReal_im _, fun hf => ?_⟩
  obtain ⟨h1, h2⟩ := h.2.2 hf
  refine ⟨isFin_neg_iff.2 h1, ?_⟩
  change ‖((-x : ℝ) : ℂ) - (((Float64Val.neg (midF p)).val : ℝ) : ℂ)‖ ≤ p.2.val
  change ‖((x : ℝ) : ℂ) - ((Float64Val.val (midF p) : ℝ) : ℂ)‖ ≤ p.2.val at h2
  have e : ((-x : ℝ) : ℂ) - (((Float64Val.neg (midF p)).val : ℝ) : ℂ)
      = -(((x : ℝ) : ℂ) - ((Float64Val.val (midF p) : ℝ) : ℂ)) := by
    rw [val_neg]; push_cast; ring
  rw [e, norm_neg]
  exact h2

private lemma pairNum_encloses {c : Float64Val} (hc : c.IsFin) :
    _root_.MidRad.Encloses (pairNum c) ((c.val : ℝ) : ℂ) := by
  refine ⟨nonNegOrInf_zero, fun _ => Complex.ofReal_im _, fun _ => ⟨hc, ?_⟩⟩
  change ‖((c.val : ℝ) : ℂ) - ((c.val : ℝ) : ℂ)‖ ≤ float64Zero.val
  rw [sub_self, norm_zero, val_float64Zero]

/-! ## `decaying_enclosure` (lines 156-165)

The pairs that other functions make are arguments: `s`, `Q` (`SplineCells.__init__`), `D00`, `D10`, `D01`
(`_derivative_hulls`), and the number of `_mixed_bound`. -/

/-- Line 164 before `.upper()`: the pair `s * D[1, 0] - e1 * D[0, 0]`. -/
noncomputable def decaying_enclosure.radial (add mul : _root_.MidRad .real → _root_.MidRad .real → Prog (_root_.MidRad .real))
    (s D10 D00 : _root_.MidRad .real) (e1 : Float64Val) : Prog (_root_.MidRad .real) := do
  let p ← mul s D10
  let q ← mul D00 (pairNum e1)
  add p (pairNeg q)

open Classical in
/-- Lines 162-165 after the pair of line 164 (`radial`). -/
noncomputable def decaying_enclosure.lines (M : ArithModel) (a : Float64Val)
    (D00 D01 radial Q : _root_.MidRad .real) (mixed : Float64Val) : Prog (_root_.MidRad .real × Float64Val) := do
  let inv := (_inverse_t M a).2
  let v01 ← bounds.bernstein.MidRad.upper M D01
  let gX := if a = float64Zero then mixed else M.mul_rn v01 inv
  let A ← bounds.bernstein.MidRad.upper M radial
  let vQ ← bounds.bernstein.MidRad.upper M Q
  let h ← npHypot A (M.mul_rn vQ gX)
  pure (D00, M.mul_rn h (M.add_rn float64One (lit M (1 / 10 ^ 14))))

private lemma decaying_enclosure.lines_exists (M : ArithModel) (a : Float64Val)
    (D00 D01 radial Q : _root_.MidRad .real) (mixed : Float64Val) :
    ∃ r, r ∈ decaying_enclosure.lines M a D00 D01 radial Q mixed := by
  refine Prog.exists_bind (bounds.bernstein.MidRad.upper.exists_result M _) fun _ _ => ?_
  refine Prog.exists_bind (bounds.bernstein.MidRad.upper.exists_result M _) fun _ _ => ?_
  refine Prog.exists_bind (bounds.bernstein.MidRad.upper.exists_result M _) fun _ _ => ?_
  refine Prog.exists_bind ⟨.nan, by simp, fun h => h.elim⟩ fun _ _ => ?_
  exact Prog.exists_pure _

/-- A watched product of numbers `≥ 0` is 0, or in the normal range: then little is lost. -/
private lemma mul_kept (M : ArithModel) {c d : Float64Val} (hc : 0 ≤ c.val) (hd : 0 ≤ d.val)
    (hfin : (M.mul_rn c d).IsFin) (hq : Monitor.small (c.val * d.val) (M.mul_rn c d) = false)
    (hne : c.val * d.val ≠ 0) : (1 - u) * (c.val * d.val) ≤ (M.mul_rn c d).val := by
  have hn : (2 : ℝ) ^ (-1022 : ℤ) < (2 : ℝ) ^ (-1000 : ℤ) := zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
  have hnU : IsFloat64Unbounded ((2 : ℝ) ^ (-1022 : ℤ)) := isFloat64Unbounded_zpow (by norm_num)
  rw [mul_rn_val M hfin]
  refine rn_ge_of_normal M ?_
  by_contra hcon
  refine hne ((Monitor.small_eq_false _ _).1 hq hfin ?_)
  rw [mul_rn_val M hfin, abs_of_nonneg (rn_nonneg M (mul_nonneg hc hd))]
  exact lt_of_le_of_lt (rn_le_of_le M hnU (le_of_lt (not_le.1 hcon))) hn

/-- Lines 163: the number `gX` is at least `|P_x| / t`. -/
private lemma decay_gX (M : ArithModel) {a mixed v01 : Float64Val} (D01 : _root_.MidRad .real) {t Px : ℝ}
    (a_fin : a.IsFin) (a_nonneg : 0 ≤ a.val) (a_le_one : a.val ≤ 1) (a_le_t : a.val ≤ t) (t_pos : 0 < t)
    (D01_encloses : _root_.MidRad.Encloses D01 (Px : ℂ))
    (mixed_bound : a.val = 0 → mixed.IsFin → |Px| / t ≤ mixed.val)
    (kept_g : a ≠ float64Zero → ∀ v ∈ bounds.bernstein.MidRad.upper M D01,
      Monitor.small (v.val * (_inverse_t M a).2.val) (M.mul_rn v (_inverse_t M a).2) = false)
    (hv01 : v01 ∈ bounds.bernstein.MidRad.upper M D01)
    (hf : (open Classical in if a = float64Zero then mixed else M.mul_rn v01 (_inverse_t M a).2).IsFin) :
    |Px| / t ≤ (open Classical in if a = float64Zero then mixed else M.mul_rn v01 (_inverse_t M a).2).val := by
  have hu0 := u_nonneg
  have hu : u ≤ 1 / 1000000 := le_trans u_le (by norm_num)
  have huu : u * u ≤ u * (1 / 1000000) := mul_le_mul_of_nonneg_left hu hu0
  have hzero : a = float64Zero ↔ a.val = 0 := by
    obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin a_fin
    constructor
    · intro e; rw [e]; rfl
    · intro e
      change x = 0 at e
      subst e; rfl
  have hP0 : 0 ≤ |Px| / t := div_nonneg (abs_nonneg _) t_pos.le
  by_cases ha : a = float64Zero
  · rw [if_pos ha] at hf ⊢
    exact mixed_bound (hzero.1 ha) hf
  rw [if_neg ha] at hf ⊢
  have h4 := mul_rn_isFin_args M hf
  have h5 := bounds.bernstein.MidRad.upper.contract M D01 (Px : ℂ) D01_encloses (fun h => by cases h) hv01
  have h6 := (h5.2 h4.1).2.2.2.2.1
  rw [Complex.norm_real, Real.norm_eq_abs] at h6
  have hapos : 0 < a.val := lt_of_le_of_ne a_nonneg fun e => ha (hzero.2 e.symm)
  have hinv := (_inverse_t.contract M a a_fin a_nonneg a_le_one).2.2 hapos
  rcases hinv with hinv | ⟨_, hinv⟩
  · have := h4.2; rw [hinv] at this; exact this.elim
  have hit := hinv t a_le_t
  have hit0 : 0 ≤ (1 + 7 * u) / t := div_nonneg (by linarith) t_pos.le
  have hv0 : 0 ≤ v01.val := (abs_nonneg _).trans h6
  have hi0 : 0 < (_inverse_t M a).2.val := lt_of_lt_of_le (div_pos (by linarith) t_pos) hit
  by_cases hz : v01.val * (_inverse_t M a).2.val = 0
  · have hv : v01.val = 0 := (mul_eq_zero.1 hz).resolve_right hi0.ne'
    have hPx : |Px| = 0 := le_antisymm (hv ▸ h6) (abs_nonneg _)
    rw [mul_rn_val M hf, hz, rn_zero, hPx, zero_div]
  have h7 := mul_kept M hv0 hi0.le hf (kept_g ha v01 hv01) hz
  refine le_trans ?_ h7
  have h8 : |Px| * ((1 + 7 * u) / t) ≤ v01.val * (_inverse_t M a).2.val := mul_le_mul h6 hit hit0 hv0
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h8 one_sub_u_nonneg)
  have h9 : 1 ≤ (1 - u) * (1 + 7 * u) := by nlinarith
  have h10 := mul_le_mul_of_nonneg_right h9 hP0
  rw [one_mul] at h10
  exact h10.trans (le_of_eq (by ring))

/-- Line 165: the product of `vQ` with `gX`. -/
private lemma decay_B (M : ArithModel) {vQ gX : Float64Val} {ω P : ℝ} (hQ0 : 0 < vQ.val) (hgX : P ≤ gX.val)
    (hP0 : 0 ≤ P) (ω_nonneg : 0 ≤ ω) (hQω : (1 + 29 * u) * ω ≤ vQ.val) (hf : (M.mul_rn vQ gX).IsFin)
    (kept : Monitor.small (vQ.val * gX.val) (M.mul_rn vQ gX) = false) :
    (1 + 27 * u) * (ω * P) ≤ (M.mul_rn vQ gX).val := by
  have hu0 := u_nonneg
  have hu : u ≤ 1 / 1000000 := le_trans u_le (by norm_num)
  have huu : u * u ≤ u * (1 / 1000000) := mul_le_mul_of_nonneg_left hu hu0
  have hgX0 : 0 ≤ gX.val := hP0.trans hgX
  by_cases hz : vQ.val * gX.val = 0
  · have hg : gX.val = 0 := (mul_eq_zero.1 hz).resolve_left hQ0.ne'
    have hPz : P = 0 := le_antisymm (hg ▸ hgX) hP0
    rw [mul_rn_val M hf, hz, rn_zero, hPz]; simp
  have h7 := mul_kept M hQ0.le hgX0 hf kept hz
  refine le_trans ?_ h7
  have h8 : (1 + 29 * u) * ω * P ≤ vQ.val * gX.val := mul_le_mul hQω hgX hP0 hQ0.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h8 one_sub_u_nonneg)
  have h9 : 1 + 27 * u ≤ (1 - u) * (1 + 29 * u) := by nlinarith
  have h10 := mul_le_mul_of_nonneg_right h9 (mul_nonneg ω_nonneg hP0)
  exact h10.trans (le_of_eq (by ring))

/-- The arithmetic of line 165 after the two arguments of `hypot`. -/
private lemma decay_arith {R ω P A B h K η : ℝ} (hRA : (1 + 29 * u) * |R| ≤ A) (hηA : (1 + 29 * u) * η ≤ A)
    (hB : (1 + 27 * u) * (ω * P) ≤ B) (ω_nonneg : 0 ≤ ω) (hP0 : 0 ≤ P) (hη : 0 < η) (hK : 1 + 88 * u ≤ K)
    (hyp : η ≤ Real.sqrt (A ^ 2 + B ^ 2) → |h - Real.sqrt (A ^ 2 + B ^ 2)| ≤ 50 * u * Real.sqrt (A ^ 2 + B ^ 2))
    (h0 : 0 ≤ h) : η ≤ h * K ∧ (1 + 60 * u) * Real.sqrt (R ^ 2 + ω ^ 2 * P ^ 2) ≤ (1 - u) * (h * K) := by
  have hu0 := u_nonneg
  have hu : u ≤ 1 / 1000000 := le_trans u_le (by norm_num)
  have huu : u * u ≤ u * (1 / 1000000) := mul_le_mul_of_nonneg_left hu hu0
  set N := Real.sqrt (R ^ 2 + ω ^ 2 * P ^ 2) with hN
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  set Z := Real.sqrt (A ^ 2 + B ^ 2) with hZ
  have h27 : 0 ≤ 1 + 27 * u := by linarith
  have hZN : (1 + 27 * u) * N ≤ Z := by
    have hRA' : (1 + 27 * u) * |R| ≤ A := le_trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)) hRA
    have h4 : ((1 + 27 * u) * N) ^ 2 ≤ A ^ 2 + B ^ 2 := by
      rw [mul_pow, hN, Real.sq_sqrt (by positivity)]
      have h5 := pow_le_pow_left₀ (mul_nonneg h27 (abs_nonneg _)) hRA' 2
      have h6 := pow_le_pow_left₀ (mul_nonneg h27 (mul_nonneg ω_nonneg hP0)) hB 2
      rw [mul_pow, sq_abs] at h5
      rw [mul_pow, mul_pow] at h6
      linarith
    exact Real.le_sqrt_of_sq_le h4
  have hAZ : A ≤ Z := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have hZn : (1 + 29 * u) * η ≤ Z := hηA.trans hAZ
  have hZn' : η ≤ Z := le_trans (le_mul_of_one_le_left hη.le (by linarith)) hZn
  have hhZ : (1 - 50 * u) * Z ≤ h := by
    have := (abs_le.1 (hyp hZn')).1
    linarith
  have h50 : 0 ≤ 1 - 50 * u := by linarith
  have hhK : (1 - 50 * u) * Z * (1 + 88 * u) ≤ h * K := mul_le_mul hhZ hK (by linarith) h0
  constructor
  · refine le_trans ?_ hhK
    have h4 : (1 - 50 * u) * ((1 + 29 * u) * η) * (1 + 88 * u) ≤ (1 - 50 * u) * Z * (1 + 88 * u) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZn h50) (by linarith)
    refine le_trans ?_ h4
    have h5 : 1 ≤ (1 - 50 * u) * (1 + 29 * u) * (1 + 88 * u) := by
      have h6 : 1 + 37 * u ≤ (1 - 50 * u) * (1 + 88 * u) := by nlinarith
      have h7 : 1 ≤ (1 + 37 * u) * (1 + 29 * u) := by nlinarith
      exact h7.trans (le_of_le_of_eq (mul_le_mul_of_nonneg_right h6 (by linarith)) (by ring))
    exact le_trans (le_mul_of_one_le_left hη.le h5) (le_of_eq (by ring))
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hhK one_sub_u_nonneg)
    have h4 : (1 - 50 * u) * ((1 + 27 * u) * N) * (1 + 88 * u) ≤ (1 - 50 * u) * Z * (1 + 88 * u) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZN h50) (by linarith)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h4 one_sub_u_nonneg)
    have h5 : 1 + 60 * u ≤ (1 - u) * ((1 - 50 * u) * (1 + 27 * u) * (1 + 88 * u)) := by
      have h6 : 1 - 51 * u ≤ (1 - u) * (1 - 50 * u) := by nlinarith
      have h7 : 1 + 115 * u ≤ (1 + 27 * u) * (1 + 88 * u) := by nlinarith
      have h8 := mul_le_mul h6 h7 (by linarith) (mul_nonneg one_sub_u_nonneg h50)
      refine le_trans ?_ (le_of_le_of_eq h8 (by ring))
      nlinarith
    have h9 := mul_le_mul_of_nonneg_right h5 hN0
    exact h9.trans (le_of_eq (by ring))

/-- Lines 162-165, with the pair of line 164 given: `R = s P_t - e P`, `Px = P_x`, `ω = sqrt(1 - x^2)`. -/
private lemma decaying_enclosure.lines_contract (M : ArithModel) (a : Float64Val)
    (D00 D01 radial Q : _root_.MidRad .real) (mixed : Float64Val) {t R Px ω : ℝ}
    -- the mesh (`weights/tail.py:82`); the point lies in the cell
    (a_fin : a.IsFin) (a_nonneg : 0 ≤ a.val) (a_le_one : a.val ≤ 1) (a_le_t : a.val ≤ t) (t_pos : 0 < t)
    -- contracts of `_derivative_hulls` and `MidRad.__mul__`, `__sub__`: the pair `s D10 - e D00`, with its floor
    (radial_encloses : _root_.MidRad.Encloses radial (R : ℂ))
    (radial_floor : radial.2.IsFin → (2 : ℝ) ^ (-1022 : ℤ) ≤ radial.2.val)
    -- contract of `_derivative_hulls`
    (D01_encloses : _root_.MidRad.Encloses D01 (Px : ℂ))
    -- contract of `SplineCells.__init__`: `Q` encloses `sqrt(1 - x^2)`, with its floor
    (Q_encloses : _root_.MidRad.Encloses Q (ω : ℂ))
    (Q_floor : Q.2.IsFin → (2 : ℝ) ^ (-1022 : ℤ) ≤ Q.2.val) (ω_nonneg : 0 ≤ ω)
    -- contract of `_mixed_bound` with `_check_spline` (6): on the first ring `|P_x| / t` is at most its number
    (mixed_bound : a.val = 0 → mixed.IsFin → |Px| / t ≤ mixed.val)
    -- page, Assumes, last item: nothing is lost by underflow (test: range monitor, lines 163 and 165)
    (kept_g : a ≠ float64Zero → ∀ v ∈ bounds.bernstein.MidRad.upper M D01,
      Monitor.small (v.val * (_inverse_t M a).2.val) (M.mul_rn v (_inverse_t M a).2) = false)
    (kept_B : ∀ v ∈ bounds.bernstein.MidRad.upper M D01, ∀ w ∈ bounds.bernstein.MidRad.upper M Q,
      let gX := open Classical in if a = float64Zero then mixed else M.mul_rn v (_inverse_t M a).2
      Monitor.small (w.val * gX.val) (M.mul_rn w gX) = false)
    {out : _root_.MidRad .real × Float64Val} (call : out ∈ decaying_enclosure.lines M a D00 D01 radial Q mixed) :
    out.1 = D00 ∧ out.2 ≠ .negInf ∧
    (out.2.IsFin → 0 ≤ out.2.val ∧ (1 + 60 * u) * Real.sqrt (R ^ 2 + ω ^ 2 * (Px / t) ^ 2) ≤ out.2.val) := by
  obtain ⟨v01, hv01, A, hA, vQ, hvQ, h, hh, hout⟩ := call
  have hout' : out = (D00, M.mul_rn h (M.add_rn float64One (lit M (1 / 10 ^ 14)))) := hout
  subst hout'
  have hu0 := u_nonneg
  have hu : u ≤ 1 / 1000000 := le_trans u_le (by norm_num)
  have huu : u * u ≤ u * (1 / 1000000) := mul_le_mul_of_nonneg_left hu hu0
  have hk := one_add_1e14 M
  set K := M.add_rn float64One (lit M (1 / 10 ^ 14)) with hK
  have hhnn : NonNegOrInf h := ⟨hh.1, fun hf => (hh.2 hf).2.2.1⟩
  have hKnn : NonNegOrInf K := nonNegOrInf_of_fin hk.1 (le_trans (by linarith) hk.2)
  refine ⟨rfl, (nonNegOrInf_mul_rn M hhnn hKnn).1, fun hf => ⟨(nonNegOrInf_mul_rn M hhnn hKnn).2 hf, ?_⟩⟩
  change (M.mul_rn h K).IsFin at hf
  change _ ≤ (M.mul_rn h K).val
  have h1 := mul_rn_isFin_args M hf
  have h2 := hh.2 h1.1
  have hAf := h2.1
  have hBf := h2.2.1
  have h3 := mul_rn_isFin_args M hBf
  have hfA := (upper_facts M radial radial_encloses radial_floor hA).2 hAf
  have hfQ := (upper_facts M Q Q_encloses Q_floor hvQ).2 h3.1
  have hgX1 := decay_gX M D01 a_fin a_nonneg a_le_one a_le_t t_pos D01_encloses mixed_bound kept_g hv01 h3.2
  have hηpos : (0 : ℝ) < (2 : ℝ) ^ (-1022 : ℤ) := zpow_pos (by norm_num) _
  have hP0 : 0 ≤ |Px| / t := div_nonneg (abs_nonneg _) t_pos.le
  have hQ0 : 0 < vQ.val := lt_of_lt_of_le (mul_pos (by linarith) hηpos) hfQ.2
  have hQω : (1 + 29 * u) * ω ≤ vQ.val := by rw [← abs_of_nonneg ω_nonneg]; exact hfQ.1
  have hBge := decay_B M hQ0 hgX1 hP0 ω_nonneg hQω hBf (kept_B v01 hv01 vQ hvQ)
  have hPsq : (Px / t) ^ 2 = (|Px| / t) ^ 2 := by rw [div_pow, div_pow, sq_abs]
  have key := decay_arith hfA.1 hfA.2 hBge ω_nonneg hP0 hηpos hk.2 h2.2.2.2 h2.2.2.1
  rw [← hPsq] at key
  rw [mul_rn_val M hf]
  exact key.2.trans (rn_ge_of_normal M key.1)

/-- `decaying_enclosure`, lines 161-165, one cell. `a` is the left end of the cell in `t`; `e1` the power of `s`. -/
noncomputable def decaying_enclosure (M : ArithModel) (a : Float64Val)
    (add mul : _root_.MidRad .real → _root_.MidRad .real → Prog (_root_.MidRad .real))
    (s Q D00 D10 D01 : _root_.MidRad .real) (e1 mixed : Float64Val) : Prog (_root_.MidRad .real × Float64Val) := do
  let radial ← decaying_enclosure.radial add mul s D10 D00 e1
  decaying_enclosure.lines M a D00 D01 radial Q mixed

theorem decaying_enclosure.exists_result (M : ArithModel) (a : Float64Val)
    {add mul : _root_.MidRad .real → _root_.MidRad .real → Prog (_root_.MidRad .real)} (ops : PairOps add mul)
    (s Q D00 D10 D01 : _root_.MidRad .real) (e1 mixed : Float64Val) :
    ∃ r, r ∈ decaying_enclosure M a add mul s Q D00 D10 D01 e1 mixed := by
  refine Prog.exists_bind ?_ fun _ _ => decaying_enclosure.lines_exists M _ _ _ _ _ _
  refine Prog.exists_bind (ops.mul_total _ _) fun _ _ => ?_
  refine Prog.exists_bind (ops.mul_total _ _) fun _ _ => ?_
  exact ops.add_total _ _

/-- The step of the page "Why" for the first ring: `P_x(0, x) = 0`, so `|P_x(t, x)| / t` is at most a bound of the mixed
derivative on `[0, t]` (mean value theorem). -/
private lemma first_ring {f f' : ℝ → ℝ} {t C : ℝ} (t_pos : 0 < t) (f_zero : f 0 = 0)
    (f_deriv : ∀ τ ∈ Set.Icc 0 t, HasDerivWithinAt f (f' τ) (Set.Icc 0 t) τ)
    (bound : ∀ τ ∈ Set.Icc 0 t, |f' τ| ≤ C) : |f t| / t ≤ C := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := C) f_deriv
    (fun τ hτ => by rw [Real.norm_eq_abs]; exact bound τ hτ) (convex_Icc 0 t)
    (Set.left_mem_Icc.2 t_pos.le) (Set.right_mem_Icc.2 t_pos.le)
  rw [f_zero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos t_pos] at h
  exact (div_le_iff₀ t_pos).2 h

/-- `decaying_enclosure`, at one point `(t, x)` of the cell with `t > 0`. `P00`, `P10` are `P`, `P_t` there, and `f τ`
is `P_x(τ, x)` with derivative `f'`. If `G` is finite, it is at least `(1 + 60 u)` times the root of the page. The first
output is the pair `D00` of `_derivative_hulls`, unchanged. The facts behind the hypotheses `Px_zero`, `Px_deriv` and
`mixed_bound` are `MixedBound.first_ring_zero`, `MixedBound.first_ring_deriv` and `MixedBound.mixed_bound.contract`
(`Audit/Common/MixedBound.lean`); `DecayFirstRing.decaying_on_cell` (`Audit/Common/DecayFirstRing.lean`) puts them into this theorem. -/
theorem decaying_enclosure.contract (M : ArithModel) (a : Float64Val)
    {add mul : _root_.MidRad .real → _root_.MidRad .real → Prog (_root_.MidRad .real)} (ops : PairOps add mul)
    (s Q D00 D10 D01 : _root_.MidRad .real) (e1 mixed : Float64Val) {t x P00 P10 : ℝ} {f f' : ℝ → ℝ}
    -- the mesh (`weights/tail.py:82`); the point lies in the cell
    (a_fin : a.IsFin) (a_nonneg : 0 ≤ a.val) (a_le_one : a.val ≤ 1) (a_le_t : a.val ≤ t) (t_pos : 0 < t)
    -- the power of `s` is 1 or 2 (test: line 46)
    (e1_fin : e1.IsFin)
    -- contract of `SplineCells.__init__`: `s` encloses `1 - t`, `Q` encloses `sqrt(1 - x^2)` with its floor
    (s_encloses : _root_.MidRad.Encloses s ((1 - t : ℝ) : ℂ))
    (Q_encloses : _root_.MidRad.Encloses Q ((Real.sqrt (1 - x ^ 2) : ℝ) : ℂ))
    (Q_floor : Q.2.IsFin → (2 : ℝ) ^ (-1022 : ℤ) ≤ Q.2.val)
    -- contract of `_derivative_hulls`: the pairs for `P`, `P_t`, `P_x`
    (D00_encloses : _root_.MidRad.Encloses D00 (P00 : ℂ))
    (D10_encloses : _root_.MidRad.Encloses D10 (P10 : ℂ))
    (D01_encloses : _root_.MidRad.Encloses D01 ((f t : ℝ) : ℂ))
    -- the first ring: `P_x(0, x) = 0` (`_check_spline`, conclusion 6; test: lines 87, 88)
    (Px_zero : a.val = 0 → f 0 = 0)
    -- `P` is a polynomial on the cell, `f'` its mixed derivative
    (Px_deriv : a.val = 0 → ∀ τ ∈ Set.Icc 0 t, HasDerivWithinAt f (f' τ) (Set.Icc 0 t) τ)
    -- contract of `_mixed_bound` (page, its Concludes; `MixedBound.mixed_bound.contract`, `Common/MixedBound.lean`)
    (mixed_bound : a.val = 0 → mixed.IsFin → ∀ τ ∈ Set.Icc 0 t, |f' τ| ≤ mixed.val)
    -- page, Assumes, last item: nothing is lost by underflow (test: range monitor, lines 163 and 165)
    (kept_g : a ≠ float64Zero → ∀ v ∈ bounds.bernstein.MidRad.upper M D01,
      Monitor.small (v.val * (_inverse_t M a).2.val) (M.mul_rn v (_inverse_t M a).2) = false)
    (kept_B : ∀ v ∈ bounds.bernstein.MidRad.upper M D01, ∀ w ∈ bounds.bernstein.MidRad.upper M Q,
      let gX := open Classical in if a = float64Zero then mixed else M.mul_rn v (_inverse_t M a).2
      Monitor.small (w.val * gX.val) (M.mul_rn w gX) = false)
    {out : _root_.MidRad .real × Float64Val}
    (call : out ∈ decaying_enclosure M a add mul s Q D00 D10 D01 e1 mixed) :
    out.1 = D00 ∧ out.2 ≠ .negInf ∧
    (out.2.IsFin → 0 ≤ out.2.val ∧
      (1 + 60 * u) * Real.sqrt (((1 - t) * P10 - e1.val * P00) ^ 2
        + (Real.sqrt (1 - x ^ 2)) ^ 2 * (f t / t) ^ 2) ≤ out.2.val) := by
  obtain ⟨radial, ⟨p, hp, q, hq, hadd⟩, htail⟩ := call
  have h1 := ops.mul_spec s D10 _ _ s_encloses D10_encloses p hp
  have h2 := ops.mul_spec D00 (pairNum e1) _ _ D00_encloses (pairNum_encloses e1_fin) q hq
  have h3 := ops.add_spec p (pairNeg q) _ _ h1.1 (pairNeg_encloses h2.1) radial hadd
  have radial_encloses : _root_.MidRad.Encloses radial (((1 - t) * P10 - e1.val * P00 : ℝ) : ℂ) :=
    encloses_congr h3.1 (by ring)
  have radial_floor : radial.2.IsFin → (2 : ℝ) ^ (-1022 : ℤ) ≤ radial.2.val := fun hf =>
    (h1.2 (h3.2 hf).1).trans (h3.2 hf).2
  exact decaying_enclosure.lines_contract M a D00 D01 radial Q mixed a_fin a_nonneg a_le_one a_le_t t_pos
    radial_encloses radial_floor D01_encloses Q_encloses Q_floor (Real.sqrt_nonneg _)
    (fun h0 hf => first_ring t_pos (Px_zero h0) (Px_deriv h0) (mixed_bound h0 hf)) kept_g kept_B htail

/-! ## `angular_enclosure` (lines 168-184)

The pairs that other functions make are arguments: `t`, `s`, `x`, `q`, `Q` (`SplineCells.__init__`) and
`D00 .. D02` (`_derivative_hulls`). `D10` is `D[1, 0]` of the program. -/

/-- Lines 175-181 up to `.upper()`: the pairs for `(h1 + h2)/2`, `(h1 - h2)/2`, `h3`, `h4`. (`s` is not used by these
lines; `ts = t * s` is formed anew where the program writes it.) -/
noncomputable def angular_enclosure.pairs (M : ArithModel)
    (add mul : _root_.MidRad .real → _root_.MidRad .real → Prog (_root_.MidRad .real))
    (t s x q Q D10 D01 D20 D11 D02 : _root_.MidRad .real) :
    Prog (_root_.MidRad .real × _root_.MidRad .real × _root_.MidRad .real × _root_.MidRad .real) := do
  -- line 175: `radial_first`
  let ts ← mul t s
  let first ← mul ts D10
  -- line 176: `h_rr`
  let ts1 ← mul t s
  let twoT ← mul t (pairNum float64Two)
  let c ← add (pairNeg twoT) (pairNum float64One)
  let a1 ← mul c D10
  let ts2 ← mul t s
  let a2 ← mul ts2 D20
  let inner ← add a1 a2
  let a3 ← mul ts1 inner
  let hrr ← add a3 (pairNeg first)
  -- line 177: `h_rtheta`
  let ts3 ← mul t s
  let b1 ← mul ts3 D11
  let b2 ← add b1 (pairNeg D01)
  let hrt ← mul Q b2
  -- line 178: `h_thetatheta`
  let c1 ← mul q D02
  let c2 ← mul x D01
  let c3 ← add c1 (pairNeg c2)
  let htt ← add c3 first
  -- line 179: `h_phiphi`
  let c4 ← mul x D01
  let hpp ← add first (pairNeg c4)
  -- line 180: `mean`
  let total ← add hrr htt
  let mean ← mul total (pairNum (lit M (1 / 2)))
  -- line 181: the first argument of `spread`
  let gap ← add hrr (pairNeg htt)
  let diff ← mul gap (pairNum (lit M (1 / 2)))
  pure (mean, diff, hrt, hpp)

/-- Lines 181-184 after the four pairs, one cell `[a, b]` in `t`. -/
noncomputable def angular_enclosure.lines (M : ArithModel) (a b tStar : Float64Val)
    (D00 mean diff h3 h4 : _root_.MidRad .real) : Prog (_root_.MidRad .real × Float64Val) := do
  let inv := (_inverse_t M a).2
  let K := M.add_rn float64One (lit M (1 / 10 ^ 14))
  let β ← bounds.bernstein.MidRad.upper M diff
  let γ ← bounds.bernstein.MidRad.upper M h3
  let sβ ← npSquare β
  let sγ ← npSquare γ
  let spread := M.mul_rn (M.sqrt_rn (M.add_rn sβ sγ)) K
  let α ← bounds.bernstein.MidRad.upper M mean
  let δ ← bounds.bernstein.MidRad.upper M h4
  let top := npMaximum (M.add_rn α spread) δ
  let sinv ← npSquare inv
  let d ← pure (M.mul_rn (M.mul_rn top sinv) K)
  pure (D00, open Classical in if b.le tStar then float64Zero else d)

private lemma angular_enclosure.lines_exists (M : ArithModel) (a b tStar : Float64Val)
    (D00 mean diff h3 h4 : _root_.MidRad .real) :
    ∃ r, r ∈ angular_enclosure.lines M a b tStar D00 mean diff h3 h4 := by
  have hsq : ∀ x, ∃ f, f ∈ npSquare x := fun _ => ⟨.nan, by simp, fun h => h.elim⟩
  refine Prog.exists_bind (bounds.bernstein.MidRad.upper.exists_result M _) fun _ _ => ?_
  refine Prog.exists_bind (bounds.bernstein.MidRad.upper.exists_result M _) fun _ _ => ?_
  refine Prog.exists_bind (hsq _) fun _ _ => ?_
  refine Prog.exists_bind (hsq _) fun _ _ => ?_
  refine Prog.exists_bind (bounds.bernstein.MidRad.upper.exists_result M _) fun _ _ => ?_
  refine Prog.exists_bind (bounds.bernstein.MidRad.upper.exists_result M _) fun _ _ => ?_
  refine Prog.exists_bind (hsq _) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_pure _) fun _ _ => ?_
  exact Prog.exists_pure _

/-- A finite maximum of two numbers that are not `-∞` has two finite arguments. -/
private lemma npMaximum_facts {c e : Float64Val} (hc : c ≠ .negInf) (he : e ≠ .negInf)
    (hfin : (npMaximum c e).IsFin) : c.IsFin ∧ e.IsFin ∧ c.val ≤ (npMaximum c e).val ∧ e.val ≤ (npMaximum c e).val := by
  unfold npMaximum at hfin ⊢
  split at hfin
  · exact hfin.elim
  rename_i hnan
  rw [if_neg hnan]
  rcases c with ⟨x, hx⟩ | _ | _ | _
  · rcases e with ⟨y, hy⟩ | _ | _ | _
    · split
      · rename_i hlt
        exact ⟨trivial, trivial, le_of_lt hlt, le_rfl⟩
      · rename_i hlt
        exact ⟨trivial, trivial, le_rfl, not_lt.1 hlt⟩
    · simp [Float64Val.lt, Float64Val.IsFin] at hfin
    · exact absurd rfl he
    · exact absurd (Or.inr rfl) hnan
  · rcases e with ⟨y, hy⟩ | _ | _ | _
    · simp [Float64Val.lt, Float64Val.IsFin] at hfin
    · simp [Float64Val.lt, Float64Val.IsFin] at hfin
    · exact absurd rfl he
    · exact absurd (Or.inr rfl) hnan
  · exact absurd rfl hc
  · exact absurd (Or.inl rfl) hnan

private lemma sqrt_nonNegOrInf (M : ArithModel) (w : Float64Val) : NonNegOrInf (M.sqrt_rn w) := by
  refine ⟨fun h => ?_, fun h => by rw [sqrt_rn_val M h]; exact rn_nonneg M (Real.sqrt_nonneg _)⟩
  rw [M.sqrt_rn_eq] at h
  rcases w with ⟨x, hx⟩ | _ | _ | _
  · dsimp only at h
    split at h
    · unfold roundRNVal at h
      split at h
      · cases h
      rename_i h3'
      split at h
      · cases h
      rename_i h4'
      have h5 : Real.sqrt x = 0 := le_antisymm (not_lt.1 h4') (Real.sqrt_nonneg _)
      exact h3' (by rw [h5, rn_zero, abs_zero]; exact omegaMax_nonneg)
    · cases h
  all_goals simp at h

/-- Line 181: the computed `spread` is at least `(1 + 29 u)` times the root of the two exact squares. -/
private lemma spread_ge (M : ArithModel) {β γ sβ sγ K : Float64Val} {x y : ℝ}
    (hβ : (1 + 29 * u) * |x| ≤ β.val) (hγ : (1 + 29 * u) * |y| ≤ γ.val)
    (hβη : (1 + 29 * u) * (2 : ℝ) ^ (-1022 : ℤ) ≤ β.val) (hγ0 : 0 ≤ γ.val)
    (hβn : (2 : ℝ) ^ (-1022 : ℤ) ≤ β.val ^ 2)
    (hsqβ : (1 - 30 * u) * β.val ^ 2 ≤ sβ.val) (hsqγ : (1 - 30 * u) * γ.val ^ 2 ≤ sγ.val)
    (hsβf : sβ.IsFin) (hsγf : sγ.IsFin) (hsβ0 : 0 ≤ sβ.val) (hsγ0 : 0 ≤ sγ.val) (hK : 1 + 88 * u ≤ K.val)
    (hwf : (M.add_rn sβ sγ).IsFin) (hsqf : (M.sqrt_rn (M.add_rn sβ sγ)).IsFin)
    (hspf : (M.mul_rn (M.sqrt_rn (M.add_rn sβ sγ)) K).IsFin) :
    (1 + 29 * u) * Real.sqrt (x ^ 2 + y ^ 2) ≤ (M.mul_rn (M.sqrt_rn (M.add_rn sβ sγ)) K).val := by
  have hu0 := u_nonneg
  have hu : u ≤ 1 / 1000000 := le_trans u_le (by norm_num)
  have huu : u * u ≤ u * (1 / 1000000) := mul_le_mul_of_nonneg_left hu hu0
  have h29 : 0 ≤ 1 + 29 * u := by linarith
  have h31 : 0 ≤ 1 - 31 * u := by linarith
  have hηpos : (0 : ℝ) < (2 : ℝ) ^ (-1022 : ℤ) := zpow_pos (by norm_num) _
  have hK1 : 1 ≤ K.val := le_trans (by linarith) hK
  have hβ0 : 0 ≤ β.val := le_trans (mul_nonneg h29 hηpos.le) hβη
  set Z := Real.sqrt (β.val ^ 2 + γ.val ^ 2) with hZ
  have hZ0 : 0 ≤ Z := Real.sqrt_nonneg _
  have hwge : (1 - 31 * u) ^ 2 * (β.val ^ 2 + γ.val ^ 2) ≤ (M.add_rn sβ sγ).val := by
    have h7 : (1 - u) * (sβ.val + sγ.val) ≤ (M.add_rn sβ sγ).val := by
      rw [add_rn_val M hwf]
      exact rn_add_ge M (isFloat64Unbounded_val hsβf) (isFloat64Unbounded_val hsγf) (add_nonneg hsβ0 hsγ0)
    have h8 : (1 - 30 * u) * (β.val ^ 2 + γ.val ^ 2) ≤ sβ.val + sγ.val := by linarith
    have h9 : (1 - 31 * u) ^ 2 ≤ (1 - u) * (1 - 30 * u) := by nlinarith
    refine le_trans (mul_le_mul_of_nonneg_right h9 (by positivity)) (le_trans ?_ h7)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h8 one_sub_u_nonneg
  have hroot : (1 - 31 * u) * Z ≤ Real.sqrt (M.add_rn sβ sγ).val := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, hZ, Real.sq_sqrt (by positivity)]
    exact hwge
  set N1 := Real.sqrt (x ^ 2 + y ^ 2) with hN1
  have hN10 : 0 ≤ N1 := Real.sqrt_nonneg _
  have hZN : (1 + 29 * u) * N1 ≤ Z := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, hN1, Real.sq_sqrt (by positivity)]
    have h7 := pow_le_pow_left₀ (mul_nonneg h29 (abs_nonneg _)) hβ 2
    have h8 := pow_le_pow_left₀ (mul_nonneg h29 (abs_nonneg _)) hγ 2
    rw [mul_pow, sq_abs] at h7 h8
    linarith
  -- the root is in the normal range, so the root and the product have relative errors
  have hZbig : (2 : ℝ) ^ (-600 : ℤ) ≤ Z := by
    have h7 : β.val ≤ Z := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
    refine le_trans ?_ h7
    have h9 : ((2 : ℝ) ^ (-600 : ℤ)) ^ 2 ≤ β.val ^ 2 := by
      refine le_trans ?_ hβn
      rw [← zpow_natCast, ← zpow_mul]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact (sq_le_sq₀ (zpow_nonneg (by norm_num) _) hβ0).1 h9
  have hrn : (2 : ℝ) ^ (-700 : ℤ) ≤ Real.sqrt (M.add_rn sβ sγ).val := by
    refine le_trans ?_ hroot
    have h7 : (2 : ℝ) ^ (-700 : ℤ) ≤ 1 / 2 * (2 : ℝ) ^ (-600 : ℤ) := by
      have : (1 : ℝ) / 2 * (2 : ℝ) ^ (-600 : ℤ) = (2 : ℝ) ^ (-601 : ℤ) := by
        rw [show (-601 : ℤ) = -1 + -600 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
      rw [this]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact h7.trans (mul_le_mul (by linarith) hZbig (zpow_nonneg (by norm_num) _) h31)
  have hn700 : (2 : ℝ) ^ (-1022 : ℤ) ≤ (2 : ℝ) ^ (-700 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hsqv : (1 - u) * Real.sqrt (M.add_rn sβ sγ).val ≤ (M.sqrt_rn (M.add_rn sβ sγ)).val := by
    rw [sqrt_rn_val M hsqf]
    exact rn_ge_of_normal M (hn700.trans hrn)
  have hsq0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ (M.sqrt_rn (M.add_rn sβ sγ)).val := by
    rw [sqrt_rn_val M hsqf]
    exact le_rn_of_le M (isFloat64Unbounded_zpow (by norm_num)) (hn700.trans hrn)
  generalize M.sqrt_rn (M.add_rn sβ sγ) = sq at hsqv hsq0 hspf ⊢
  have hspv : (1 - u) * (sq.val * K.val) ≤ (M.mul_rn sq K).val := by
    rw [mul_rn_val M hspf]
    exact rn_ge_of_normal M (le_trans hsq0 (le_mul_of_one_le_right (le_trans hηpos.le hsq0) hK1))
  have h7 : (1 - u) * ((1 - u) * ((1 - 31 * u) * ((1 + 29 * u) * N1)) * (1 + 88 * u)) ≤ (M.mul_rn sq K).val := by
    refine le_trans ?_ hspv
    refine mul_le_mul_of_nonneg_left ?_ one_sub_u_nonneg
    refine mul_le_mul (le_trans ?_ hsqv) hK (by linarith) (le_trans hηpos.le hsq0)
    exact mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left hZN h31) hroot) one_sub_u_nonneg
  refine le_trans ?_ h7
  have h8 : 1 ≤ (1 - u) * ((1 - u) * (1 - 31 * u) * (1 + 88 * u)) := by
    have h9 : 1 - 33 * u ≤ (1 - u) * (1 - u) * (1 - 31 * u) := by
      have : 0 ≤ u * u * (63 - 31 * u) := mul_nonneg (mul_nonneg hu0 hu0) (by linarith)
      nlinarith
    have h10 := mul_le_mul_of_nonneg_right h9 (show 0 ≤ 1 + 88 * u by linarith)
    refine le_trans ?_ (le_of_le_of_eq h10 (by ring))
    nlinarith
  have h11 := mul_le_mul_of_nonneg_right h8 (mul_nonneg h29 hN10)
  rw [one_mul] at h11
  exact h11.trans (le_of_eq (by ring))

/-- The factor of the last line of `angular_enclosure`. -/
private lemma angular_factor : 1 + 90 * u ≤
    (1 - u) * (1 - u) * (1 + 27 * u) * (1 - 30 * u) * (1 + 7 * u) ^ 2 * (1 + 88 * u) := by
  have hu0 := u_nonneg
  have hu : u ≤ 1 / 1000000 := le_trans u_le (by norm_num)
  have huu : u * u ≤ u * (1 / 1000000) := mul_le_mul_of_nonneg_left hu hu0
  have a1 : 1 - 2 * u ≤ (1 - u) * (1 - u) := by nlinarith
  have a2 : 1 - 4 * u ≤ (1 + 27 * u) * (1 - 30 * u) := by nlinarith
  have a3 : 1 + 14 * u ≤ (1 + 7 * u) ^ 2 := by nlinarith
  have a12 : 1 - 7 * u ≤ (1 - u) * (1 - u) * ((1 + 27 * u) * (1 - 30 * u)) := by
    refine le_trans ?_ (mul_le_mul a1 a2 (by linarith) (mul_nonneg one_sub_u_nonneg one_sub_u_nonneg))
    nlinarith
  have a123 : 1 + 6 * u ≤ (1 - u) * (1 - u) * ((1 + 27 * u) * (1 - 30 * u)) * (1 + 7 * u) ^ 2 := by
    refine le_trans ?_ (mul_le_mul a12 a3 (by linarith) (le_trans (by linarith) a12))
    nlinarith
  have a4 := mul_le_mul_of_nonneg_right a123 (show 0 ≤ 1 + 88 * u by linarith)
  refine le_trans ?_ (le_of_le_of_eq a4 (by ring))
  nlinarith

/-- Line 182: `top * inv ** 2 * K`. -/
private lemma angular_last (M : ArithModel) {top si K : Float64Val} {Mx t : ℝ} (t_pos : 0 < t) (hMx0 : 0 ≤ Mx)
    (htopMx : (1 + 27 * u) * Mx ≤ top.val) (htopη : (1 + 29 * u) * (2 : ℝ) ^ (-1022 : ℤ) ≤ top.val)
    (hsi1 : (1 - 30 * u) * (1 + 7 * u) ^ 2 ≤ si.val) (hsit : (1 - 30 * u) * ((1 + 7 * u) / t) ^ 2 ≤ si.val)
    (hK : 1 + 88 * u ≤ K.val) (h1 : (M.mul_rn top si).IsFin) (hf : (M.mul_rn (M.mul_rn top si) K).IsFin) :
    (1 + 90 * u) * (Mx / t ^ 2) ≤ (M.mul_rn (M.mul_rn top si) K).val := by
  have hu0 := u_nonneg
  have hu : u ≤ 1 / 1000000 := le_trans u_le (by norm_num)
  have huu : u * u ≤ u * (1 / 1000000) := mul_le_mul_of_nonneg_left hu hu0
  have h29 : 0 ≤ 1 + 29 * u := by linarith
  have h30 : 0 ≤ 1 - 30 * u := by linarith
  have hηpos : (0 : ℝ) < (2 : ℝ) ^ (-1022 : ℤ) := zpow_pos (by norm_num) _
  have hK1 : 1 ≤ K.val := le_trans (by linarith) hK
  have htop0 : 0 ≤ top.val := le_trans (mul_nonneg h29 hηpos.le) htopη
  have hprod : (2 : ℝ) ^ (-1022 : ℤ) ≤ top.val * si.val := by
    have h8 := mul_le_mul htopη hsi1 (mul_nonneg h30 (sq_nonneg _)) htop0
    refine le_trans ?_ h8
    have h9 : 1 ≤ (1 + 29 * u) * ((1 - 30 * u) * (1 + 7 * u) ^ 2) := by
      have h10 : 1 - 17 * u ≤ (1 - 30 * u) * (1 + 7 * u) ^ 2 := by
        have a2 : 1 + 14 * u ≤ (1 + 7 * u) ^ 2 := by nlinarith
        refine le_trans ?_ (mul_le_mul_of_nonneg_left a2 h30)
        nlinarith
      have h11 := mul_le_mul_of_nonneg_left h10 h29
      refine le_trans ?_ h11
      nlinarith
    exact le_trans (le_mul_of_one_le_left hηpos.le h9) (le_of_eq (by ring))
  have hmv : (1 - u) * (top.val * si.val) ≤ (M.mul_rn top si).val := by
    rw [mul_rn_val M h1]
    exact rn_ge_of_normal M hprod
  have hm0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ (M.mul_rn top si).val := by
    rw [mul_rn_val M h1]
    exact le_rn_of_le M (isFloat64Unbounded_zpow (by norm_num)) hprod
  have h8 : (1 + 27 * u) * Mx * ((1 - 30 * u) * ((1 + 7 * u) / t) ^ 2) ≤ top.val * si.val :=
    mul_le_mul htopMx hsit (mul_nonneg h30 (sq_nonneg _)) htop0
  generalize M.mul_rn top si = d at hmv hm0 hf ⊢
  have hfin : (1 - u) * (d.val * K.val) ≤ (M.mul_rn d K).val := by
    rw [mul_rn_val M hf]
    exact rn_ge_of_normal M (le_trans hm0 (le_mul_of_one_le_right (le_trans hηpos.le hm0) hK1))
  refine le_trans ?_ hfin
  have h9 : (1 - u) * ((1 + 27 * u) * Mx * ((1 - 30 * u) * ((1 + 7 * u) / t) ^ 2)) * (1 + 88 * u)
      ≤ d.val * K.val :=
    mul_le_mul (le_trans (mul_le_mul_of_nonneg_left h8 one_sub_u_nonneg) hmv) hK (by linarith)
      (le_trans hηpos.le hm0)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h9 one_sub_u_nonneg)
  have h11 := mul_le_mul_of_nonneg_right angular_factor (div_nonneg hMx0 (sq_nonneg t))
  refine h11.trans (le_of_eq ?_)
  ring

/-- Lines 181-184 with the four pairs given; `H1 H2 H3 H4` are the four exact numbers of the page. -/
private lemma angular_enclosure.lines_contract (M : ArithModel) (a b tStar : Float64Val)
    (D00 mean diff h3 h4 : _root_.MidRad .real) {t H1 H2 H3 H4 : ℝ}
    -- the mesh (`weights/tail.py:82`); the point lies in the cell
    (a_fin : a.IsFin) (a_nonneg : 0 ≤ a.val) (a_le_one : a.val ≤ 1) (a_le_t : a.val ≤ t)
    (a_lt_b : a.val < b.val) (b_fin : b.IsFin)
    -- page: `t* > 0` (test: line 77)
    (tStar_fin : tStar.IsFin) (tStar_pos : 0 < tStar.val)
    -- contracts of `_derivative_hulls`, `SplineCells.__init__`, `MidRad.__add__`, `__sub__`, `__mul__`:
    -- the four pairs of lines 172-180, each with its floor
    (mean_encloses : _root_.MidRad.Encloses mean (((H1 + H2) / 2 : ℝ) : ℂ))
    (mean_floor : mean.2.IsFin → (2 : ℝ) ^ (-1022 : ℤ) ≤ mean.2.val)
    (diff_encloses : _root_.MidRad.Encloses diff (((H1 - H2) / 2 : ℝ) : ℂ))
    (diff_floor : diff.2.IsFin → (2 : ℝ) ^ (-1022 : ℤ) ≤ diff.2.val)
    (h3_encloses : _root_.MidRad.Encloses h3 (H3 : ℂ))
    (h3_floor : h3.2.IsFin → (2 : ℝ) ^ (-1022 : ℤ) ≤ h3.2.val)
    (h4_encloses : _root_.MidRad.Encloses h4 (H4 : ℂ))
    (h4_floor : h4.2.IsFin → (2 : ℝ) ^ (-1022 : ℤ) ≤ h4.2.val)
    -- page, Assumes, last item: no square is lost by underflow (test: range monitor, line 181)
    (kept_diff : ∀ v ∈ bounds.bernstein.MidRad.upper M diff, v.IsFin → (2 : ℝ) ^ (-1022 : ℤ) ≤ v.val ^ 2)
    (kept_h3 : ∀ v ∈ bounds.bernstein.MidRad.upper M h3, v.IsFin → (2 : ℝ) ^ (-1022 : ℤ) ≤ v.val ^ 2)
    {out : _root_.MidRad .real × Float64Val} (call : out ∈ angular_enclosure.lines M a b tStar D00 mean diff h3 h4) :
    out.1 = D00 ∧ (b.val ≤ tStar.val → out.2 = float64Zero) ∧
    (tStar.val ≤ a.val → out.2.IsFin →
      (1 + 90 * u) * (max (|H1 + H2| / 2 + Real.sqrt (((H1 - H2) / 2) ^ 2 + H3 ^ 2)) |H4| / t ^ 2) ≤ out.2.val) := by
  obtain ⟨β, hβ, γ, hγ, sβ, hsβ, sγ, hsγ, α, hα, δ, hδ, si, hsi, d, hd, hout⟩ := call
  have hd' : d = M.mul_rn (M.mul_rn (npMaximum (M.add_rn α (M.mul_rn (M.sqrt_rn (M.add_rn sβ sγ))
      (M.add_rn float64One (lit M (1 / 10 ^ 14))))) δ) si) (M.add_rn float64One (lit M (1 / 10 ^ 14))) := hd
  have hout' : out = (D00, open Classical in if b.le tStar then float64Zero else d) := hout
  subst hout'
  have hle : b.le tStar ↔ b.val ≤ tStar.val := by
    obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin b_fin
    obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin tStar_fin
    rfl
  refine ⟨rfl, fun h => ?_, fun hta hf => ?_⟩
  · change (open Classical in if b.le tStar then float64Zero else d) = float64Zero
    rw [if_pos (hle.2 h)]
  have hnle : ¬ b.le tStar := fun h => absurd (hle.1 h) (not_le.2 (lt_of_le_of_lt hta a_lt_b))
  change (open Classical in if b.le tStar then float64Zero else d).IsFin at hf
  change _ ≤ (open Classical in if b.le tStar then float64Zero else d).val
  rw [if_neg hnle] at hf ⊢
  have hapos : 0 < a.val := lt_of_lt_of_le tStar_pos hta
  have htpos : 0 < t := lt_of_lt_of_le hapos a_le_t
  have hu0 := u_nonneg
  have hu : u ≤ 1 / 1000000 := le_trans u_le (by norm_num)
  have huu : u * u ≤ u * (1 / 1000000) := mul_le_mul_of_nonneg_left hu hu0
  have hk := one_add_1e14 M
  set K := M.add_rn float64One (lit M (1 / 10 ^ 14)) with hK
  have hKv := hk.2
  have hK1 : 1 ≤ K.val := le_trans (by linarith) hKv
  subst hd'
  have h1 := mul_rn_isFin_args M hf
  have h2 := mul_rn_isFin_args M h1.1
  have hsif : si.IsFin := h2.2
  have hfβ := upper_facts M diff diff_encloses diff_floor hβ
  have hfγ := upper_facts M h3 h3_encloses h3_floor hγ
  have hfα := upper_facts M mean mean_encloses mean_floor hα
  have hfδ := upper_facts M h4 h4_encloses h4_floor hδ
  have hsqnn := sqrt_nonNegOrInf M (M.add_rn sβ sγ)
  have hKnn : NonNegOrInf K := nonNegOrInf_of_fin hk.1 (le_trans zero_le_one hK1)
  have hspnn : NonNegOrInf (M.mul_rn (M.sqrt_rn (M.add_rn sβ sγ)) K) := nonNegOrInf_mul_rn M hsqnn hKnn
  have hαnn : NonNegOrInf α := by
    have h := bounds.bernstein.MidRad.upper.contract M mean _ mean_encloses (fun h => by cases h) hα
    exact ⟨h.1, fun hf => (norm_nonneg _).trans (h.2 hf).2.2.2.2.1⟩
  have hsum := nonNegOrInf_add_rn M hαnn hspnn
  have hm := npMaximum_facts hsum.1 hfδ.1 h2.1
  have hsumf := hm.1
  have hδf := hm.2.1
  have h3s := add_rn_isFin_args M hsumf
  have hαf := h3s.1
  have hspf := h3s.2
  have h4s := mul_rn_isFin_args M hspf
  have hsqf := h4s.1
  have h5s := sqrt_rn_isFin_args M hsqf
  have h6s := add_rn_isFin_args M h5s.1
  have hsβv := hsβ.2 h6s.1
  have hsγv := hsγ.2 h6s.2
  have hβf := hsβv.1
  have hγf := hsγv.1
  have hβv := hfβ.2 hβf
  have hγv := hfγ.2 hγf
  have hαv := hfα.2 hαf
  have hδv := hfδ.2 hδf
  have hβn := kept_diff β hβ hβf
  have hγn := kept_h3 γ hγ hγf
  have h29 : 0 ≤ 1 + 29 * u := by linarith
  have h30 : 0 ≤ 1 - 30 * u := by linarith
  have hηpos : (0 : ℝ) < (2 : ℝ) ^ (-1022 : ℤ) := zpow_pos (by norm_num) _
  have hγ0 : 0 ≤ γ.val := le_trans (mul_nonneg h29 hηpos.le) hγv.2
  have hsqβ : (1 - 30 * u) * β.val ^ 2 ≤ sβ.val := by
    have := (abs_le.1 (hsβv.2.2 hβn)).1
    linarith
  have hsqγ : (1 - 30 * u) * γ.val ^ 2 ≤ sγ.val := by
    have := (abs_le.1 (hsγv.2.2 hγn)).1
    linarith
  have hspN := spread_ge M hβv.1 hγv.1 hβv.2 hγ0 hβn hsqβ hsqγ h6s.1 h6s.2 hsβv.2.1 hsγv.2.1 hKv h5s.1 hsqf hspf
  generalize M.mul_rn (M.sqrt_rn (M.add_rn sβ sγ)) K = spread at hf h1 h2 hm hsumf hspf hspnn hspN ⊢
  set N1 := Real.sqrt (((H1 - H2) / 2) ^ 2 + H3 ^ 2) with hN1
  have hN10 : 0 ≤ N1 := Real.sqrt_nonneg _
  set Mx := max (|H1 + H2| / 2 + N1) |H4| with hMx
  have hMx0 : 0 ≤ Mx := le_trans (abs_nonneg _) (le_max_right _ _)
  have habs : |(H1 + H2) / 2| = |H1 + H2| / 2 := by
    rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
  have htopMx : (1 + 27 * u) * Mx ≤ (npMaximum (M.add_rn α spread) δ).val := by
    have h7 : (1 + 27 * u) * (|H1 + H2| / 2 + N1) ≤ (M.add_rn α spread).val := by
      have h8 : (1 - u) * (α.val + spread.val) ≤ (M.add_rn α spread).val := by
        rw [add_rn_val M hsumf]
        exact rn_add_ge M (isFloat64Unbounded_val hαf) (isFloat64Unbounded_val hspf)
          (add_nonneg (hαnn.2 hαf) (hspnn.2 hspf))
      refine le_trans ?_ h8
      have h9 : (1 + 29 * u) * (|H1 + H2| / 2 + N1) ≤ α.val + spread.val := by
        rw [mul_add, ← habs]
        exact add_le_add hαv.1 hspN
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h9 one_sub_u_nonneg)
      have h10 : 1 + 27 * u ≤ (1 - u) * (1 + 29 * u) := by nlinarith
      have h11 := mul_le_mul_of_nonneg_right h10 (add_nonneg (div_nonneg (abs_nonneg (H1 + H2)) zero_le_two) hN10)
      exact h11.trans (le_of_eq (by ring))
    have h12 : (1 + 27 * u) * |H4| ≤ δ.val :=
      le_trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)) hδv.1
    rw [hMx, mul_max_of_nonneg _ _ (show 0 ≤ 1 + 27 * u by linarith)]
    exact max_le (h7.trans hm.2.2.1) (h12.trans hm.2.2.2)
  have htopα : (1 + 29 * u) * (2 : ℝ) ^ (-1022 : ℤ) ≤ (npMaximum (M.add_rn α spread) δ).val := by
    refine le_trans hαv.2 (le_trans ?_ hm.2.2.1)
    rw [add_rn_val M hsumf]
    exact le_rn_of_le M (isFloat64Unbounded_val hαf) (le_add_of_nonneg_right (hspnn.2 hspf))
  -- the square of `inv`
  have hinv := (_inverse_t.contract M a a_fin a_nonneg a_le_one).2.2 hapos
  have hsiv := hsi.2 hsif
  have hinvf : (_inverse_t M a).2.IsFin := hsiv.1
  rcases hinv with hinv | ⟨_, hinv⟩
  · rw [hinv] at hinvf; exact hinvf.elim
  set iv := (_inverse_t M a).2.val with hiv
  have h7u : 0 ≤ 1 + 7 * u := by linarith
  have hiva : (1 + 7 * u) / a.val ≤ iv := hinv _ le_rfl
  have hivt : (1 + 7 * u) / t ≤ iv := hinv _ a_le_t
  have hiv1 : 1 + 7 * u ≤ iv := by
    refine le_trans ?_ hiva
    rw [le_div_iff₀ hapos]
    exact mul_le_of_le_one_right h7u a_le_one
  have hiv0 : 0 ≤ iv := h7u.trans hiv1
  have hivsq : 1 ≤ iv ^ 2 := one_le_pow₀ (by linarith)
  have hsige : (1 - 30 * u) * iv ^ 2 ≤ si.val := by
    have hn1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ iv ^ 2 :=
      le_trans (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)) hivsq
    have := (abs_le.1 (hsiv.2.2 hn1)).1
    linarith
  have hsi1 : (1 - 30 * u) * (1 + 7 * u) ^ 2 ≤ si.val :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h7u hiv1 2) h30) hsige
  have hsit : (1 - 30 * u) * ((1 + 7 * u) / t) ^ 2 ≤ si.val :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg h7u htpos.le) hivt 2) h30) hsige
  exact angular_last M htpos hMx0 htopMx htopα hsi1 hsit hKv h1.1 hf

/-- `angular_enclosure`, lines 174-184, one cell `[a, b]` in `t`. -/
noncomputable def angular_enclosure (M : ArithModel) (a b tStar : Float64Val)
    (add mul : _root_.MidRad .real → _root_.MidRad .real → Prog (_root_.MidRad .real))
    (t s x q Q D00 D10 D01 D20 D11 D02 : _root_.MidRad .real) : Prog (_root_.MidRad .real × Float64Val) := do
  let h ← angular_enclosure.pairs M add mul t s x q Q D10 D01 D20 D11 D02
  angular_enclosure.lines M a b tStar D00 h.1 h.2.1 h.2.2.1 h.2.2.2

private lemma angular_enclosure.pairs_exists (M : ArithModel)
    {add mul : _root_.MidRad .real → _root_.MidRad .real → Prog (_root_.MidRad .real)} (ops : PairOps add mul)
    (t s x q Q D10 D01 D20 D11 D02 : _root_.MidRad .real) :
    ∃ r, r ∈ angular_enclosure.pairs M add mul t s x q Q D10 D01 D20 D11 D02 := by
  unfold angular_enclosure.pairs
  repeat' first
    | exact Prog.exists_pure _
    | refine Prog.exists_bind (ops.mul_total _ _) fun _ _ => ?_
    | refine Prog.exists_bind (ops.add_total _ _) fun _ _ => ?_

theorem angular_enclosure.exists_result (M : ArithModel) (a b tStar : Float64Val)
    {add mul : _root_.MidRad .real → _root_.MidRad .real → Prog (_root_.MidRad .real)} (ops : PairOps add mul)
    (t s x q Q D00 D10 D01 D20 D11 D02 : _root_.MidRad .real) :
    ∃ r, r ∈ angular_enclosure M a b tStar add mul t s x q Q D00 D10 D01 D20 D11 D02 :=
  Prog.exists_bind (angular_enclosure.pairs_exists M ops _ _ _ _ _ _ _ _ _ _)
    fun _ _ => angular_enclosure.lines_exists M _ _ _ _ _ _ _ _

private lemma half_val (M : ArithModel) : (lit M (1 / 2)).IsFin ∧ (lit M (1 / 2)).val = 1 / 2 := by
  have h := lit_val M (x := 1 / 2) (by
    rw [abs_of_nonneg (by norm_num)]; exact le_trans (by norm_num) one_le_omegaMax)
  have e : IsFloat64Unbounded ((1 : ℝ) / 2) := by
    have h2 := isFloat64Unbounded_zpow (e := -1) (by norm_num)
    have e2 : (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 := by norm_num
    rwa [e2] at h2
  exact ⟨h.1, h.2.trans (rn_of_unbounded M e)⟩

/-- The four pairs of lines 175-181 enclose the four numbers of the page, and each radius is at least `2^-1022`. -/
private lemma angular_enclosure.pairs_contract (M : ArithModel)
    {add mul : _root_.MidRad .real → _root_.MidRad .real → Prog (_root_.MidRad .real)} (ops : PairOps add mul)
    (t s x q Q D10 D01 D20 D11 D02 : _root_.MidRad .real) {τ ξ P10 P01 P20 P11 P02 : ℝ}
    (ht : _root_.MidRad.Encloses t (τ : ℂ)) (hs : _root_.MidRad.Encloses s ((1 - τ : ℝ) : ℂ))
    (hx : _root_.MidRad.Encloses x (ξ : ℂ)) (hq : _root_.MidRad.Encloses q ((1 - ξ ^ 2 : ℝ) : ℂ))
    (hQ : _root_.MidRad.Encloses Q ((Real.sqrt (1 - ξ ^ 2) : ℝ) : ℂ))
    (h10 : _root_.MidRad.Encloses D10 (P10 : ℂ)) (h01 : _root_.MidRad.Encloses D01 (P01 : ℂ))
    (h20 : _root_.MidRad.Encloses D20 (P20 : ℂ)) (h11 : _root_.MidRad.Encloses D11 (P11 : ℂ))
    (h02 : _root_.MidRad.Encloses D02 (P02 : ℂ))
    {H1 H2 H3 H4 : ℝ}
    (e1 : H1 = τ * (1 - τ) * ((1 - 2 * τ) * P10 + τ * (1 - τ) * P20) - τ * (1 - τ) * P10)
    (e2 : H2 = (1 - ξ ^ 2) * P02 - ξ * P01 + τ * (1 - τ) * P10)
    (e3 : H3 = Real.sqrt (1 - ξ ^ 2) * (τ * (1 - τ) * P11 - P01))
    (e4 : H4 = τ * (1 - τ) * P10 - ξ * P01)
    {r : _root_.MidRad .real × _root_.MidRad .real × _root_.MidRad .real × _root_.MidRad .real}
    (call : r ∈ angular_enclosure.pairs M add mul t s x q Q D10 D01 D20 D11 D02) :
    (_root_.MidRad.Encloses r.1 (((H1 + H2) / 2 : ℝ) : ℂ) ∧ (r.1.2.IsFin → (2 : ℝ) ^ (-1022 : ℤ) ≤ r.1.2.val)) ∧
    (_root_.MidRad.Encloses r.2.1 (((H1 - H2) / 2 : ℝ) : ℂ) ∧
      (r.2.1.2.IsFin → (2 : ℝ) ^ (-1022 : ℤ) ≤ r.2.1.2.val)) ∧
    (_root_.MidRad.Encloses r.2.2.1 (H3 : ℂ) ∧ (r.2.2.1.2.IsFin → (2 : ℝ) ^ (-1022 : ℤ) ≤ r.2.2.1.2.val)) ∧
    (_root_.MidRad.Encloses r.2.2.2 (H4 : ℂ) ∧ (r.2.2.2.2.IsFin → (2 : ℝ) ^ (-1022 : ℤ) ≤ r.2.2.2.2.val)) := by
  obtain ⟨ts, c_ts, first, c_first, ts1, c_ts1, twoT, c_twoT, c, c_c, a1, c_a1, ts2, c_ts2, a2, c_a2, inner, c_inner,
    a3, c_a3, hrr, c_hrr, ts3, c_ts3, b1, c_b1, b2, c_b2, hrt, c_hrt, c1, c_c1, c2, c_c2, c3, c_c3, htt, c_htt,
    c4, c_c4, hpp, c_hpp, total, c_total, mean, c_mean, gap, c_gap, diff, c_diff, hout⟩ := call
  have hr : r = (mean, diff, hrt, hpp) := hout
  subst hr
  have two : float64Two.IsFin := isFin_float64Two
  have one : float64One.IsFin := isFin_float64One
  have half := half_val M
  have ets := (ops.mul_spec _ _ _ _ ht hs _ c_ts).1
  have efirst := ops.mul_spec _ _ _ _ ets h10 _ c_first
  have ets1 := (ops.mul_spec _ _ _ _ ht hs _ c_ts1).1
  have etwo := (ops.mul_spec _ _ _ _ ht (pairNum_encloses two) _ c_twoT).1
  have ec := (ops.add_spec _ _ _ _ (pairNeg_encloses etwo) (pairNum_encloses one) _ c_c).1
  have ea1 := (ops.mul_spec _ _ _ _ ec h10 _ c_a1).1
  have ets2 := (ops.mul_spec _ _ _ _ ht hs _ c_ts2).1
  have ea2 := (ops.mul_spec _ _ _ _ ets2 h20 _ c_a2).1
  have einner := (ops.add_spec _ _ _ _ ea1 ea2 _ c_inner).1
  have ea3 := (ops.mul_spec _ _ _ _ ets1 einner _ c_a3).1
  have ehrr := (ops.add_spec _ _ _ _ ea3 (pairNeg_encloses efirst.1) _ c_hrr).1
  have ets3 := (ops.mul_spec _ _ _ _ ht hs _ c_ts3).1
  have eb1 := (ops.mul_spec _ _ _ _ ets3 h11 _ c_b1).1
  have eb2 := (ops.add_spec _ _ _ _ eb1 (pairNeg_encloses h01) _ c_b2).1
  have ehrt := ops.mul_spec _ _ _ _ hQ eb2 _ c_hrt
  have ec1 := (ops.mul_spec _ _ _ _ hq h02 _ c_c1).1
  have ec2 := (ops.mul_spec _ _ _ _ hx h01 _ c_c2).1
  have ec3 := (ops.add_spec _ _ _ _ ec1 (pairNeg_encloses ec2) _ c_c3).1
  have ehtt := (ops.add_spec _ _ _ _ ec3 efirst.1 _ c_htt).1
  have ec4 := (ops.mul_spec _ _ _ _ hx h01 _ c_c4).1
  have ehpp := ops.add_spec _ _ _ _ efirst.1 (pairNeg_encloses ec4) _ c_hpp
  have etotal := (ops.add_spec _ _ _ _ ehrr ehtt _ c_total).1
  have emean := ops.mul_spec _ _ _ _ etotal (pairNum_encloses half.1) _ c_mean
  have egap := (ops.add_spec _ _ _ _ ehrr (pairNeg_encloses ehtt) _ c_gap).1
  have ediff := ops.mul_spec _ _ _ _ egap (pairNum_encloses half.1) _ c_diff
  refine ⟨⟨encloses_congr emean.1 ?_, emean.2⟩, ⟨encloses_congr ediff.1 ?_, ediff.2⟩,
    ⟨encloses_congr ehrt.1 ?_, ehrt.2⟩, ⟨encloses_congr ehpp.1 ?_,
      fun hf => (efirst.2 (ehpp.2 hf).1).trans (ehpp.2 hf).2⟩⟩
  · rw [e1, e2, half.2, val_float64Two, val_float64One]; ring
  · rw [e1, e2, half.2, val_float64Two, val_float64One]; ring
  · rw [e3]; ring
  · rw [e4]; ring

/-- `angular_enclosure`, at one point `(τ, ξ)` of the cell. `P10 .. P02` are the derivatives of `P` there. If `b ≤ t*`,
then `d2 = 0`, and a function that is constant for `τ' ≤ t*` is constant on the cell. If `a ≥ t*` and `d2` is finite, then
`d2 ≥ (1 + 90 u) M / τ^2` with the four numbers of the page. The first output is the pair `D00` of `_derivative_hulls`,
unchanged. -/
theorem angular_enclosure.contract (M : ArithModel) (a b tStar : Float64Val)
    {add mul : _root_.MidRad .real → _root_.MidRad .real → Prog (_root_.MidRad .real)} (ops : PairOps add mul)
    (t s x q Q D00 D10 D01 D20 D11 D02 : _root_.MidRad .real) {τ ξ P10 P01 P20 P11 P02 : ℝ}
    -- the mesh (`weights/tail.py:82`); the point lies in the cell
    (a_fin : a.IsFin) (a_nonneg : 0 ≤ a.val) (a_le_one : a.val ≤ 1) (a_le_t : a.val ≤ τ)
    (a_lt_b : a.val < b.val) (b_fin : b.IsFin)
    -- page: `t* > 0` (test: line 77)
    (tStar_fin : tStar.IsFin) (tStar_pos : 0 < tStar.val)
    -- contract of `SplineCells.__init__`
    (t_encloses : _root_.MidRad.Encloses t (τ : ℂ))
    (s_encloses : _root_.MidRad.Encloses s ((1 - τ : ℝ) : ℂ))
    (x_encloses : _root_.MidRad.Encloses x (ξ : ℂ))
    (q_encloses : _root_.MidRad.Encloses q ((1 - ξ ^ 2 : ℝ) : ℂ))
    (Q_encloses : _root_.MidRad.Encloses Q ((Real.sqrt (1 - ξ ^ 2) : ℝ) : ℂ))
    -- contract of `_derivative_hulls`: the pairs for `P_t`, `P_x`, `P_tt`, `P_tx`, `P_xx`
    (D10_encloses : _root_.MidRad.Encloses D10 (P10 : ℂ))
    (D01_encloses : _root_.MidRad.Encloses D01 (P01 : ℂ))
    (D20_encloses : _root_.MidRad.Encloses D20 (P20 : ℂ))
    (D11_encloses : _root_.MidRad.Encloses D11 (P11 : ℂ))
    (D02_encloses : _root_.MidRad.Encloses D02 (P02 : ℂ))
    -- page, Assumes, last item: no square is lost by underflow (test: range monitor, line 181)
    (kept_diff : ∀ h ∈ angular_enclosure.pairs M add mul t s x q Q D10 D01 D20 D11 D02,
      ∀ v ∈ bounds.bernstein.MidRad.upper M h.2.1, v.IsFin → (2 : ℝ) ^ (-1022 : ℤ) ≤ v.val ^ 2)
    (kept_h3 : ∀ h ∈ angular_enclosure.pairs M add mul t s x q Q D10 D01 D20 D11 D02,
      ∀ v ∈ bounds.bernstein.MidRad.upper M h.2.2.1, v.IsFin → (2 : ℝ) ^ (-1022 : ℤ) ≤ v.val ^ 2)
    {out : _root_.MidRad .real × Float64Val}
    (call : out ∈ angular_enclosure M a b tStar add mul t s x q Q D00 D10 D01 D20 D11 D02) :
    let H1 := τ * (1 - τ) * ((1 - 2 * τ) * P10 + τ * (1 - τ) * P20) - τ * (1 - τ) * P10
    let H2 := (1 - ξ ^ 2) * P02 - ξ * P01 + τ * (1 - τ) * P10
    let H3 := Real.sqrt (1 - ξ ^ 2) * (τ * (1 - τ) * P11 - P01)
    let H4 := τ * (1 - τ) * P10 - ξ * P01
    out.1 = D00 ∧
    (b.val ≤ tStar.val → out.2 = float64Zero ∧
      ∀ (E : ℝ → ℝ → ℝ) (c₀ : ℝ),
        -- `_check_spline`, (d): `E` is constant for `t ≤ t*`
        (∀ τ' ξ', τ' ≤ tStar.val → E τ' ξ' = c₀) → ∀ τ' ξ', τ' ≤ b.val → E τ' ξ' = c₀) ∧
    (tStar.val ≤ a.val → out.2.IsFin →
      (1 + 90 * u) * (max (|H1 + H2| / 2 + Real.sqrt (((H1 - H2) / 2) ^ 2 + H3 ^ 2)) |H4| / τ ^ 2) ≤ out.2.val) := by
  intro H1 H2 H3 H4
  obtain ⟨h, hh, htail⟩ := call
  have hp := angular_enclosure.pairs_contract M ops t s x q Q D10 D01 D20 D11 D02 t_encloses s_encloses x_encloses
    q_encloses Q_encloses D10_encloses D01_encloses D20_encloses D11_encloses D02_encloses
    (H1 := H1) (H2 := H2) (H3 := H3) (H4 := H4) rfl rfl rfl rfl hh
  have key := angular_enclosure.lines_contract M a b tStar D00 h.1 h.2.1 h.2.2.1 h.2.2.2 (t := τ) (H1 := H1)
    (H2 := H2) (H3 := H3) (H4 := H4) a_fin a_nonneg a_le_one a_le_t a_lt_b b_fin tStar_fin tStar_pos hp.1.1 hp.1.2
    hp.2.1.1 hp.2.1.2 hp.2.2.1.1 hp.2.2.1.2 hp.2.2.2.1 hp.2.2.2.2 (kept_diff h hh) (kept_h3 h hh) htail
  exact ⟨key.1, fun hb => ⟨key.2.1 hb, fun E c₀ hE τ' ξ' hτ => hE τ' ξ' (hτ.trans hb)⟩, key.2.2⟩

/-! ### The assumptions can hold together -/

/-- The middle 0 with a radius `r ≥ 0` encloses 0. -/
private lemma encloses_zero {r : Float64Val} (hr : NonNegOrInf r) (h0 : 0 ≤ r.val) :
    _root_.MidRad.Encloses (k := .real) (float64Zero, r) ((0 : ℝ) : ℂ) := by
  refine ⟨hr, fun _ => Complex.ofReal_im 0, fun _ => ⟨isFin_float64Zero, ?_⟩⟩
  change ‖((0 : ℝ) : ℂ) - ((float64Zero.val : ℝ) : ℂ)‖ ≤ r.val
  rwa [val_float64Zero, sub_self, norm_zero]

private lemma one_floor : (2 : ℝ) ^ (-1022 : ℤ) ≤ float64One.val := by
  rw [val_float64One]; exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)

private lemma zero_sub_zero (M : ArithModel) : (M.sub_rn float64Zero float64Zero) = float64Zero := by
  have h : (M.sub_rn float64Zero float64Zero).IsFin := by
    rw [sub_rn_finite M isFin_float64Zero isFin_float64Zero, val_float64Zero, sub_zero, roundRNVal_isFin_iff,
      rn_zero, abs_zero]
    exact omegaMax_nonneg
  exact eq_of_isFin_val h isFin_float64Zero (by rw [sub_rn_val M h, val_float64Zero, sub_zero, rn_zero])

/-- `real_upper.contract`: the pair `(0, 0)` and `v = 0`. -/
example (M : ArithModel) := real_upper.contract M (k := .real) (float64Zero, float64Zero) 0 nonNegOrInf_zero
  (fun _ => by
    change |0 - float64Zero.val| ≤ float64Zero.val - (2 : ℝ) ^ (-45 : ℤ) * (|float64Zero.val| + float64Zero.val)
    simp [val_float64Zero])
  (by
    change (M.add_rn (M.mul_rn (M.add_rn (M.add_rn float64Zero float64Zero) float64Zero)
      (M.add_rn float64One (lit M (1 / 10 ^ 15)))) (lit M (1 / 10 ^ 300))).IsFin
    have he : (lit M (1 / 10 ^ 300)).IsFin := (lit_val M (by
      rw [abs_of_nonneg (by positivity)]
      exact le_trans (div_le_self zero_le_one (one_le_pow₀ (by norm_num))) one_le_omegaMax)).1
    rw [add_rn_zero_zero, add_rn_zero_zero, mul_rn_zero_left M (one_add_1e15 M).1,
      add_rn_finite M isFin_float64Zero he, val_float64Zero, zero_add, roundRNVal_isFin_iff]
    exact abs_rn_le_omegaMax M (abs_val_le_omegaMax he))

/-- `real_lower.contract`: the same pair. -/
example (M : ArithModel) := (real_lower.contract M (k := .real) (float64Zero, float64Zero) 0 nonNegOrInf_zero
  (fun _ => by
    change |0 - float64Zero.val| ≤ float64Zero.val - (2 : ℝ) ^ (-45 : ℤ) * (|float64Zero.val| + float64Zero.val)
    simp [val_float64Zero])).2
  (by
    change (M.sub_rn (M.sub_rn (M.sub_rn float64Zero float64Zero) float64Zero)
      (M.mul_rn (lit M (1 / 10 ^ 15)) float64Zero.abs)).IsFin
    have he : (lit M (1 / 10 ^ 15)).IsFin := (lit_val M (by
      rw [abs_of_nonneg (by positivity)]
      exact le_trans (div_le_self zero_le_one (one_le_pow₀ (by norm_num))) one_le_omegaMax)).1
    have habs : float64Zero.abs = float64Zero :=
      eq_of_isFin_val (isFin_abs_iff.2 isFin_float64Zero) isFin_float64Zero
        (by rw [val_abs, val_float64Zero, abs_zero])
    rw [zero_sub_zero, zero_sub_zero, habs, mul_rn_zero_right M he, zero_sub_zero]
    exact isFin_float64Zero)

/-- `_inverse_t.contract`: `a = 1`. -/
example (M : ArithModel) := _inverse_t.contract M float64One isFin_float64One (by simp [val_float64One])
  (by simp [val_float64One])

/-! Two operations that satisfy `PairOps` with finite results: middle 0, radius from upward rounding. -/

private noncomputable def reach (M : ArithModel) (p : _root_.MidRad .real) : Float64Val :=
  M.add_ru (Float64Val.abs (midF p)) p.2

private noncomputable def addUp (M : ArithModel) (a b : _root_.MidRad .real) : Prog (_root_.MidRad .real) :=
  pure (float64Zero, M.add_ru (M.add_ru (reach M a) (reach M b)) float64One)

private noncomputable def mulUp (M : ArithModel) (a b : _root_.MidRad .real) : Prog (_root_.MidRad .real) :=
  pure (float64Zero, M.add_ru (M.mul_ru (reach M a) (reach M b)) float64One)

private lemma reach_nni (M : ArithModel) {a : _root_.MidRad .real} {x : ℝ} (h : _root_.MidRad.Encloses a (x : ℂ)) :
    NonNegOrInf (reach M a) := nonNegOrInf_add_ru M (nni_abs _) h.1

private lemma reach_ge (M : ArithModel) {a : _root_.MidRad .real} {x : ℝ} (h : _root_.MidRad.Encloses a (x : ℂ))
    (hf : (reach M a).IsFin) : |x| ≤ (reach M a).val ∧ a.2.IsFin ∧ a.2.val ≤ (reach M a).val := by
  have hab := add_ru_isFin_args M hf
  have h2 := (h.2.2 hab.2).2
  change ‖((x : ℝ) : ℂ) - (((Float64Val.val (midF a)) : ℝ) : ℂ)‖ ≤ a.2.val at h2
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h2
  have h3 := le_add_ru_val M hf
  change (Float64Val.abs (midF a)).val + a.2.val ≤ (reach M a).val at h3
  rw [val_abs] at h3
  have h4 := abs_sub_abs_le_abs_sub x (Float64Val.val (midF a))
  exact ⟨by linarith, hab.2, by linarith [abs_nonneg (Float64Val.val (midF a))]⟩

private lemma up_encloses (M : ArithModel) {w : Float64Val} {z : ℝ} (hw : NonNegOrInf w)
    (hz : w.IsFin → |z| ≤ w.val) :
    _root_.MidRad.Encloses (k := .real) (float64Zero, M.add_ru w float64One) (z : ℂ) ∧
    ((M.add_ru w float64One).IsFin → w.IsFin ∧ w.val + 1 ≤ (M.add_ru w float64One).val) := by
  have h1 : (M.add_ru w float64One).IsFin → w.IsFin ∧ w.val + 1 ≤ (M.add_ru w float64One).val := by
    intro hf
    have h := le_add_ru_val M hf
    rw [val_float64One] at h
    exact ⟨(add_ru_isFin_args M hf).1, h⟩
  refine ⟨⟨nonNegOrInf_add_ru M hw nonNegOrInf_one, fun _ => Complex.ofReal_im _,
    fun hf => ⟨isFin_float64Zero, ?_⟩⟩, h1⟩
  change ‖((z : ℝ) : ℂ) - ((float64Zero.val : ℝ) : ℂ)‖ ≤ (M.add_ru w float64One).val
  rw [val_float64Zero, Complex.ofReal_zero, sub_zero, Complex.norm_real, Real.norm_eq_abs]
  have h := h1 hf
  linarith [hz h.1]

private lemma upOps (M : ArithModel) : PairOps (addUp M) (mulUp M) where
  add_total _ _ := Prog.exists_pure _
  mul_total _ _ := Prog.exists_pure _
  add_spec a b x y ha hb p hp := by
    have e : p = (float64Zero, M.add_ru (M.add_ru (reach M a) (reach M b)) float64One) := hp
    subst e
    have hw := nonNegOrInf_add_ru M (reach_nni M ha) (reach_nni M hb)
    have hsum : (M.add_ru (reach M a) (reach M b)).IsFin →
        |x + y| ≤ (M.add_ru (reach M a) (reach M b)).val ∧ a.2.IsFin ∧
          a.2.val ≤ (M.add_ru (reach M a) (reach M b)).val := by
      intro hf
      have hab := add_ru_isFin_args M hf
      have h1 := reach_ge M ha hab.1
      have h2 := reach_ge M hb hab.2
      have h3 := le_add_ru_val M hf
      exact ⟨(abs_add_le _ _).trans (by linarith [h1.1, h2.1]), h1.2.1,
        by linarith [h1.2.2, (abs_nonneg y).trans h2.1]⟩
    have h := up_encloses M hw (z := x + y) fun hf => (hsum hf).1
    refine ⟨h.1, fun hf => ?_⟩
    have h1 := h.2 hf
    have h2 := hsum h1.1
    exact ⟨h2.2.1, h2.2.2.trans (by change _ ≤ (M.add_ru _ float64One).val; linarith [h1.2])⟩
  mul_spec a b x y ha hb p hp := by
    have e : p = (float64Zero, M.add_ru (M.mul_ru (reach M a) (reach M b)) float64One) := hp
    subst e
    have hw := nonNegOrInf_mul_ru M (reach_nni M ha) (reach_nni M hb)
    have h := up_encloses M hw (z := x * y) fun hf => by
      have hab := mul_ru_isFin_args M hf
      have h1 := reach_ge M ha hab.1
      have h2 := reach_ge M hb hab.2
      have h3 := le_mul_ru_val M hf
      rw [abs_mul]
      exact (mul_le_mul h1.1 h2.1 (abs_nonneg _) ((abs_nonneg _).trans h1.1)).trans h3
    refine ⟨h.1, fun hf => ?_⟩
    have h1 := h.2 hf
    refine le_trans (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)) ?_
    change 1 ≤ (M.add_ru _ float64One).val
    linarith [h1.2, hw.2 h1.1]

/-- `decaying_enclosure.contract`: the first ring, the point `t = x = 1`, the spline 0, the pair `Q = (0, 1)`. -/
example (M : ArithModel) {out : _root_.MidRad .real × Float64Val}
    (h : out ∈ decaying_enclosure M float64Zero (addUp M) (mulUp M) (float64Zero, float64Zero)
      (float64Zero, float64One) (float64Zero, float64Zero) (float64Zero, float64Zero) (float64Zero, float64Zero)
      float64One float64Zero) :=
  decaying_enclosure.contract M float64Zero (upOps M) (float64Zero, float64Zero) (float64Zero, float64One)
    (float64Zero, float64Zero) (float64Zero, float64Zero) (float64Zero, float64Zero) float64One float64Zero
    (t := 1) (x := 1) (P00 := 0) (P10 := 0) (f := fun _ => 0) (f' := fun _ => 0)
    isFin_float64Zero (by simp [val_float64Zero]) (by simp [val_float64Zero]) (by simp [val_float64Zero]) one_pos
    isFin_float64One
    (by simpa using encloses_zero nonNegOrInf_zero (by simp [val_float64Zero]))
    (by simpa using encloses_zero nonNegOrInf_one (by simp [val_float64One]))
    (fun _ => one_floor)
    (encloses_zero nonNegOrInf_zero (by simp [val_float64Zero]))
    (encloses_zero nonNegOrInf_zero (by simp [val_float64Zero]))
    (encloses_zero nonNegOrInf_zero (by simp [val_float64Zero]))
    (fun _ => rfl) (fun _ τ _ => hasDerivWithinAt_const τ _ (0 : ℝ))
    (fun _ _ τ _ => by simp [val_float64Zero])
    (fun h => absurd rfl h)
    (fun v _ w _ => by
      refine (Monitor.small_eq_false _ _).2 fun _ _ => ?_
      rw [if_pos rfl, val_float64Zero, mul_zero])
    h

/-- `angular_enclosure.contract`: the cell `[1, 2]`, `t* = 1`, the point `t = 1`, `x = 0`, the spline 0. -/
example (M : ArithModel) {out : _root_.MidRad .real × Float64Val}
    (h : out ∈ angular_enclosure M float64One float64Two float64One (addUp M) (mulUp M)
      (pairNum float64One) (float64Zero, float64Zero) (float64Zero, float64Zero) (pairNum float64One)
      (pairNum float64One) (float64Zero, float64Zero) (float64Zero, float64Zero) (float64Zero, float64Zero)
      (float64Zero, float64Zero) (float64Zero, float64Zero) (float64Zero, float64Zero)) := by
  have zero : _root_.MidRad.Encloses (k := .real) (float64Zero, float64Zero) ((0 : ℝ) : ℂ) :=
    encloses_zero nonNegOrInf_zero (by simp [val_float64Zero])
  have one : _root_.MidRad.Encloses (pairNum float64One) ((1 : ℝ) : ℂ) :=
    encloses_congr (pairNum_encloses isFin_float64One) val_float64One
  -- a radius of `mulUp` is at least 1, so the square of its upper bound is not small
  have big : ∀ (a b p : _root_.MidRad .real) {x y : ℝ}, _root_.MidRad.Encloses a (x : ℂ) →
      _root_.MidRad.Encloses b (y : ℂ) → p ∈ mulUp M a b →
      ∀ v ∈ bounds.bernstein.MidRad.upper M p, v.IsFin → (2 : ℝ) ^ (-1022 : ℤ) ≤ v.val ^ 2 := by
    intro a b p x y ha hb hp v hv hf
    have enc := ((upOps M).mul_spec a b x y ha hb p hp).1
    have h := ((bounds.bernstein.MidRad.upper.contract M (k := .real) p _ enc (fun h => by cases h) hv).2 hf)
    have hr : (1 : ℝ) ≤ p.2.val := by
      have e : p = (float64Zero, M.add_ru (M.mul_ru (reach M a) (reach M b)) float64One) := hp
      subst e
      have hw := nonNegOrInf_mul_ru M (reach_nni M ha) (reach_nni M hb)
      have hfin : (M.add_ru (M.mul_ru (reach M a) (reach M b)) float64One).IsFin := h.2.1
      have h1 := le_add_ru_val M hfin
      rw [val_float64One] at h1
      change (1 : ℝ) ≤ (M.add_ru _ float64One).val
      linarith [hw.2 (add_ru_isFin_args M hfin).1]
    have h1 : (1 : ℝ) ≤ v.val := le_trans hr (le_trans (le_add_of_nonneg_left (norm_nonneg _)) h.2.2.2.1)
    exact le_trans (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)) (one_le_pow₀ h1)
  -- what the four pairs enclose, for the two squares
  have last : ∀ r ∈ angular_enclosure.pairs M (addUp M) (mulUp M) (pairNum float64One) (float64Zero, float64Zero)
        (float64Zero, float64Zero) (pairNum float64One) (pairNum float64One) (float64Zero, float64Zero)
        (float64Zero, float64Zero) (float64Zero, float64Zero) (float64Zero, float64Zero) (float64Zero, float64Zero),
      (∀ v ∈ bounds.bernstein.MidRad.upper M r.2.1, v.IsFin → (2 : ℝ) ^ (-1022 : ℤ) ≤ v.val ^ 2) ∧
      (∀ v ∈ bounds.bernstein.MidRad.upper M r.2.2.1, v.IsFin → (2 : ℝ) ^ (-1022 : ℤ) ≤ v.val ^ 2) := by
    intro r call
    have ops := upOps M
    obtain ⟨ts, c_ts, first, c_first, ts1, c_ts1, twoT, c_twoT, c, c_c, a1, c_a1, ts2, c_ts2, a2, c_a2, inner,
      c_inner, a3, c_a3, hrr, c_hrr, ts3, c_ts3, b1, c_b1, b2, c_b2, hrt, c_hrt, c1, c_c1, c2, c_c2, c3, c_c3,
      htt, c_htt, c4, c_c4, hpp, c_hpp, total, c_total, mean, c_mean, gap, c_gap, diff, c_diff, hout⟩ := call
    have hr : r = (mean, diff, hrt, hpp) := hout
    subst hr
    have half := half_val M
    have etwoNum := pairNum_encloses isFin_float64Two
    have ets := (ops.mul_spec _ _ _ _ one zero _ c_ts).1
    have efirst := (ops.mul_spec _ _ _ _ ets zero _ c_first).1
    have ets1 := (ops.mul_spec _ _ _ _ one zero _ c_ts1).1
    have etwo := (ops.mul_spec _ _ _ _ one etwoNum _ c_twoT).1
    have ec := (ops.add_spec _ _ _ _ (pairNeg_encloses etwo) one _ c_c).1
    have ea1 := (ops.mul_spec _ _ _ _ ec zero _ c_a1).1
    have ets2 := (ops.mul_spec _ _ _ _ one zero _ c_ts2).1
    have ea2 := (ops.mul_spec _ _ _ _ ets2 zero _ c_a2).1
    have einner := (ops.add_spec _ _ _ _ ea1 ea2 _ c_inner).1
    have ea3 := (ops.mul_spec _ _ _ _ ets1 einner _ c_a3).1
    have ehrr := (ops.add_spec _ _ _ _ ea3 (pairNeg_encloses efirst) _ c_hrr).1
    have ets3 := (ops.mul_spec _ _ _ _ one zero _ c_ts3).1
    have eb1 := (ops.mul_spec _ _ _ _ ets3 zero _ c_b1).1
    have eb2 := (ops.add_spec _ _ _ _ eb1 (pairNeg_encloses zero) _ c_b2).1
    have ec1 := (ops.mul_spec _ _ _ _ one zero _ c_c1).1
    have ec2 := (ops.mul_spec _ _ _ _ zero zero _ c_c2).1
    have ec3 := (ops.add_spec _ _ _ _ ec1 (pairNeg_encloses ec2) _ c_c3).1
    have ehtt := (ops.add_spec _ _ _ _ ec3 efirst _ c_htt).1
    have egap := (ops.add_spec _ _ _ _ ehrr (pairNeg_encloses ehtt) _ c_gap).1
    exact ⟨big _ _ _ egap (pairNum_encloses half.1) c_diff, big _ _ _ one eb2 c_hrt⟩
  exact angular_enclosure.contract M float64One float64Two float64One (upOps M)
    (pairNum float64One) (float64Zero, float64Zero) (float64Zero, float64Zero) (pairNum float64One)
    (pairNum float64One) (float64Zero, float64Zero) (float64Zero, float64Zero) (float64Zero, float64Zero)
    (float64Zero, float64Zero) (float64Zero, float64Zero) (float64Zero, float64Zero)
    (τ := 1) (ξ := 0) (P10 := 0) (P01 := 0) (P20 := 0) (P11 := 0) (P02 := 0)
    isFin_float64One (by simp [val_float64One]) (by simp [val_float64One]) (by simp [val_float64One])
    (by rw [val_float64One, val_float64Two]; norm_num) isFin_float64Two isFin_float64One
    (by simp [val_float64One]) one
    (by simpa using zero) zero (by simpa using one) (by simpa using one)
    zero zero zero zero zero (fun r hr => (last r hr).1) (fun r hr => (last r hr).2) h

end weights.functions

section

/-!
# `weights/functions.py`: `_derivative_hulls` (lines 119-136)

Page: `Audit/weights/functions.md`. `T` and `X` are the two knot vectors with the degree `d` of the spline and, for each
cell, the span that `knot_spans` finds. A derived knot vector (`knots[1:-1]`, `i` times) has the knot `n` equal to the
knot `n + i`, and in each cell the span is `i` smaller.
-/

open scoped BigOperators
open NSOrbit NSOrbit.KitFloat Common
open arith.range_monitor_numpy (Operand _sum_of_products)
open bounds.bernstein

namespace weights.functions

/-- The two operations on real pairs of `bounds/bernstein.py` have the properties that `PairOps` asks for. -/
theorem pairOps_midRad (M : ArithModel) :
    PairOps (fun a b => pure (bounds.bernstein.MidRad.__add__ M a b))
      (fun a b => pure (bounds.bernstein.MidRad.__mul__ M a b)) := by
  refine ⟨fun _ _ => Prog.exists_pure _, fun _ _ => Prog.exists_pure _, fun a b x y ha hb p hp => ?_,
    fun a b x y ha hb p hp => ?_⟩
  · have e : p = bounds.bernstein.MidRad.__add__ M a b := Prog.mem_pure.1 hp
    subst e
    have h := bounds.bernstein.MidRad.__add__.contract M a b x y ha hb
    refine ⟨h.1, fun hf => ?_⟩
    obtain ⟨_, _, _, a2, _, le, _⟩ := h.2 hf
    exact ⟨a2, le⟩
  · have e : p = bounds.bernstein.MidRad.__mul__ M a b := Prog.mem_pure.1 hp
    subst e
    have h := bounds.bernstein.MidRad.__mul__.contract M a b x y ha hb
    exact ⟨h.1, fun hf => (h.2 hf).2.2.2.2.2.2⟩

end weights.functions

namespace bounds.bernstein

/-! ## Derivatives of the polynomial of a cell -/

/-- The knot vector `knots[i:-i]` with the degree `d - i`, lines 132-136. -/
def Axis.deriv {ncell : ℕ} (A : Axis ncell) (i : ℕ) : Axis ncell :=
  ⟨fun n => A.k (n + i), A.nk - 2 * i, A.d - i, fun c => A.mu c - i, A.a, A.b⟩

lemma Axis.deriv_zero {ncell : ℕ} (A : Axis ncell) : A.deriv 0 = A := rfl

lemma Axis.deriv_succ {ncell : ℕ} (A : Axis ncell) (i : ℕ) : (A.deriv i).deriv 1 = A.deriv (i + 1) := by
  have h1 : (fun n => A.k (n + 1 + i)) = fun n => A.k (n + (i + 1)) := funext fun n => by
    rw [add_assoc, add_comm 1 i]
  have h2 : A.nk - 2 * i - 2 * 1 = A.nk - 2 * (i + 1) := by omega
  have h3 : A.d - i - 1 = A.d - (i + 1) := by omega
  have h4 : (fun c => A.mu c - i - 1) = fun c => A.mu c - (i + 1) := funext fun c => by omega
  unfold Axis.deriv
  simp only [h1, h2, h3, h4]

lemma BezierData.deriv {ncell : ℕ} {A : Axis ncell} {c : Fin ncell} {i : ℕ}
    (h : BezierData A.k A.nk A.d (A.mu c) (A.a c) (A.b c)) (hi : i ≤ A.d)
    (size : ∀ j ≤ A.d - i, ∀ r ≤ A.d - i,
      (exactWeight (A.deriv i).k (A.d - i) (A.mu c - i) (A.a c) (A.b c) j r).num < 2 ^ 1022 ∧
        ((exactWeight (A.deriv i).k (A.d - i) (A.mu c - i) (A.a c) (A.b c) j r).den : ℤ) < 2 ^ 1022) :
    BezierData (A.deriv i).k (A.deriv i).nk (A.deriv i).d ((A.deriv i).mu c) ((A.deriv i).a c)
      ((A.deriv i).b c) := by
  have low := h.low
  have high := h.high
  have e : A.mu c - i + i = A.mu c := by omega
  have e1 : A.mu c - i + 1 + i = A.mu c + 1 := by omega
  refine ⟨fun m n hmn => h.mono (by omega), ?_, ?_, ?_, h.lt, ?_, size⟩
  · change A.d - i ≤ A.mu c - i
    omega
  · change A.mu c - i + (A.d - i) + 2 ≤ A.nk - 2 * i
    omega
  · change A.k (A.mu c - i + i) ≤ A.a c
    rw [e]; exact h.left
  · change A.b c ≤ A.k (A.mu c - i + 1 + i)
    rw [e1]; exact h.right

/-- `deg * difference / gap` in `t`, the real coefficients. -/
noncomputable def diffT {ncell : ℕ} (A : Axis ncell) (f : ℕ → ℕ → ℝ) (r l : ℕ) : ℝ :=
  (A.d : ℝ) * ((f (r + 1) l - f r l) / ((A.k (r + A.d + 1) : ℝ) - A.k (r + 1)))

/-- The same in `x`. -/
noncomputable def diffX {ncell : ℕ} (A : Axis ncell) (f : ℕ → ℕ → ℝ) (r l : ℕ) : ℝ :=
  (A.d : ℝ) * ((f r (l + 1) - f r l) / ((A.k (l + A.d + 1) : ℝ) - A.k (l + 1)))

lemma derivCoef_real {ncell : ℕ} (A : Axis ncell) (g : ℕ → ℝ) :
    Blossom.derivCoef (realKnots A.k) A.d (fun n => (g n : ℂ)) =
      fun n => (((A.d : ℝ) * ((g (n + 1) - g n) / ((A.k (n + A.d + 1) : ℝ) - A.k (n + 1))) : ℝ) : ℂ) := by
  funext n
  unfold Blossom.derivCoef Blossom.delta realKnots
  push_cast
  ring

/-- `cellPoly` as the polar form in `t` of the polar forms in `x`. -/
lemma cellPoly_poly {nct ncx : ℕ} (T : Axis nct) (X : Axis ncx) (f : ℕ → ℕ → ℝ) (c : Fin nct) (n : Fin ncx)
    (dataT : BezierData T.k T.nk T.d (T.mu c) (T.a c) (T.b c))
    (dataX : BezierData X.k X.nk X.d (X.mu n) (X.a n) (X.b n)) (t x : ℝ) :
    (cellPoly T X f c n t x : ℂ) = Blossom.poly (realKnots T.k) T.d (T.mu c)
      (fun r => Blossom.poly (realKnots X.k) X.d (X.mu n) (fun l => (f r l : ℂ)) x) t := by
  have one : ∀ {ncell : ℕ} (A : Axis ncell) (e : Fin ncell)
      (data : BezierData A.k A.nk A.d (A.mu e) (A.a e) (A.b e)) (s : ℝ) (g : ℕ → ℂ),
      Blossom.poly (realKnots A.k) A.d (A.mu e) g s
        = ∑ j : Fin (A.d + 1), (Blossom.basis A.d j ((s - A.a e) / (A.b e - A.a e)) : ℂ) *
            ∑ α : Fin (A.d + 1), (A.weight e j α : ℂ) * g (A.row e α) := by
    intro ncell A e data s g
    obtain ⟨mono, lt, ab, _, _⟩ := data.cell
    have ex := Blossom.poly_expand (c := g) data.low mono lt (A.a e : ℝ) (A.b e) ((s - A.a e) / (A.b e - A.a e))
    have ba : (0 : ℝ) < (A.b e : ℝ) - A.a e := sub_pos.2 ab
    have te : (1 - (s - A.a e) / (A.b e - A.a e)) * (A.a e : ℝ) + (s - A.a e) / (A.b e - A.a e) * A.b e = s := by
      field_simp
      ring
    rw [te] at ex
    rw [ex, ← Fin.sum_univ_eq_sum_range (fun j => (Blossom.basis A.d j ((s - A.a e) / (A.b e - A.a e)) : ℂ) *
      Blossom.blossom (realKnots A.k) A.d (A.mu e) g (Blossom.rowArgs (A.a e : ℝ) (A.b e) A.d j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(exactWeight_facts data j).2.2 g, ← Fin.sum_univ_eq_sum_range
      (fun r => ((exactWeight A.k A.d (A.mu e) (A.a e) (A.b e) j r : ℝ) : ℂ) * g (A.mu e - A.d + r))]
    rfl
  rw [one T c dataT t]
  simp only [one X n dataX x]
  unfold cellPoly cellSum
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun β _ => by ring

/-- A derivative in the coefficients passes through the recursion. -/
lemma hasDerivAt_blossomLevel (k : ℕ → ℝ) (d mu : ℕ) (u : ℕ → ℝ) {F : ℝ → ℕ → ℂ} {F' : ℕ → ℂ} {x : ℝ}
    (h : ∀ r, HasDerivAt (fun y => F y r) (F' r) x) : ∀ m i,
    HasDerivAt (fun y => Blossom.blossomLevel k d mu (F y) u m i) (Blossom.blossomLevel k d mu F' u m i) x
  | 0, i => h _
  | m + 1, i => by
    simp only [Blossom.blossomLevel]
    exact ((hasDerivAt_blossomLevel k d mu u h m (i - 1)).const_mul _).add
      ((hasDerivAt_blossomLevel k d mu u h m i).const_mul _)

/-- The derivative in `x`. -/
lemma hasDerivAt_cellPoly_x {nct ncx : ℕ} (T : Axis nct) (X : Axis ncx) (f : ℕ → ℕ → ℝ) (c : Fin nct)
    (n : Fin ncx) (dataT : BezierData T.k T.nk T.d (T.mu c) (T.a c) (T.b c))
    (dataX : BezierData X.k X.nk X.d (X.mu n) (X.a n) (X.b n))
    (dataX' : BezierData (X.deriv 1).k (X.deriv 1).nk (X.deriv 1).d ((X.deriv 1).mu n) ((X.deriv 1).a n)
      ((X.deriv 1).b n))
    (hd : 1 ≤ X.d) (t x : ℝ) :
    HasDerivAt (fun y => cellPoly T X f c n t y) (cellPoly T (X.deriv 1) (diffX X f) c n t x) x := by
  obtain ⟨mono, lt, _, _, _⟩ := dataX.cell
  have inner : ∀ r, HasDerivAt
      (fun y => Blossom.poly (realKnots X.k) X.d (X.mu n) (fun l => (f r l : ℂ)) y)
      (Blossom.poly (realKnots (X.deriv 1).k) (X.deriv 1).d ((X.deriv 1).mu n) (fun l => (diffX X f r l : ℂ)) x) x := by
    intro r
    have h := Blossom.hasDerivAt_poly (c := fun l => (f r l : ℂ)) dataX.low hd mono lt x
    rw [derivCoef_real X (f r)] at h
    exact h
  have h : HasDerivAt (fun y => (cellPoly T X f c n t y : ℂ))
      (cellPoly T (X.deriv 1) (diffX X f) c n t x : ℂ) x := by
    simp only [cellPoly_poly T X f c n dataT dataX, cellPoly_poly T (X.deriv 1) (diffX X f) c n dataT dataX']
    exact hasDerivAt_blossomLevel _ _ _ _ inner _ _
  have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h
  simpa [Function.comp_def] using this

/-- The derivative in `t`. -/
lemma hasDerivAt_cellPoly_t {nct ncx : ℕ} (T : Axis nct) (X : Axis ncx) (f : ℕ → ℕ → ℝ) (c : Fin nct)
    (n : Fin ncx) (dataT : BezierData T.k T.nk T.d (T.mu c) (T.a c) (T.b c))
    (dataX : BezierData X.k X.nk X.d (X.mu n) (X.a n) (X.b n))
    (dataT' : BezierData (T.deriv 1).k (T.deriv 1).nk (T.deriv 1).d ((T.deriv 1).mu c) ((T.deriv 1).a c)
      ((T.deriv 1).b c))
    (hd : 1 ≤ T.d) (t x : ℝ) :
    HasDerivAt (fun s => cellPoly T X f c n s x) (cellPoly (T.deriv 1) X (diffT T f) c n t x) t := by
  obtain ⟨mono, lt, _, _, _⟩ := dataT.cell
  set g : ℕ → ℂ := fun r => Blossom.poly (realKnots X.k) X.d (X.mu n) (fun l => (f r l : ℂ)) x with hg
  have e : (fun r => Blossom.poly (realKnots X.k) X.d (X.mu n) (fun l => (diffT T f r l : ℂ)) x)
      = Blossom.derivCoef (realKnots T.k) T.d g := by
    funext r
    set w : ℂ := (T.d : ℂ) / (((T.k (r + T.d + 1) : ℝ) - T.k (r + 1) : ℝ) : ℂ) with hw
    have e1 : (fun l => (diffT T f r l : ℂ)) = fun l => w * (f (r + 1) l : ℂ) + (-w) * (f r l : ℂ) := by
      funext l
      rw [hw]
      unfold diffT
      push_cast
      ring
    unfold Blossom.poly
    rw [e1, Blossom.blossom_linear]
    unfold Blossom.derivCoef Blossom.delta realKnots
    rw [hw, hg]
    unfold Blossom.poly
    have hk : realKnots X.k = fun m => ((X.k m : ℚ) : ℝ) := rfl
    simp only [hk]
    push_cast
    ring
  have h : HasDerivAt (fun s => (cellPoly T X f c n s x : ℂ))
      (cellPoly (T.deriv 1) X (diffT T f) c n t x : ℂ) t := by
    simp only [cellPoly_poly T X f c n dataT dataX]
    rw [cellPoly_poly (T.deriv 1) X (diffT T f) c n dataT' dataX]
    have k := Blossom.hasDerivAt_poly (c := g) dataT.low hd mono lt t
    rw [← e] at k
    exact k
  have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
  simpa [Function.comp_def] using this

/-- The coefficients after `i` differences in `t`. -/
noncomputable def coefT {ncell : ℕ} (T : Axis ncell) (f : ℕ → ℕ → ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0 => f
  | i + 1 => diffT (T.deriv i) (coefT T f i)

/-- Then `j` differences in `x`. -/
noncomputable def coefX {ncell : ℕ} (X : Axis ncell) (f : ℕ → ℕ → ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0 => f
  | j + 1 => diffX (X.deriv j) (coefX X f j)

/-- `∂ₓʲ ∂ₜⁱ` of the polynomial of the cell is the polynomial of the differenced coefficients. -/
lemma iteratedDeriv_cellPoly {nct ncx : ℕ} (T : Axis nct) (X : Axis ncx) (f : ℕ → ℕ → ℝ) (c : Fin nct)
    (n : Fin ncx) {p q : ℕ} (hp : p ≤ T.d) (hq : q ≤ X.d)
    (dataT : ∀ i ≤ p, BezierData (T.deriv i).k (T.deriv i).nk (T.deriv i).d ((T.deriv i).mu c) ((T.deriv i).a c)
      ((T.deriv i).b c))
    (dataX : ∀ j ≤ q, BezierData (X.deriv j).k (X.deriv j).nk (X.deriv j).d ((X.deriv j).mu n) ((X.deriv j).a n)
      ((X.deriv j).b n)) (t x : ℝ) :
    iteratedDeriv q (fun y => iteratedDeriv p (fun s => cellPoly T X f c n s y) t) x
      = cellPoly (T.deriv p) (X.deriv q) (coefX X (coefT T f p) q) c n t x := by
  have dt : ∀ i ≤ p, ∀ y s, iteratedDeriv i (fun s => cellPoly T X f c n s y) s
      = cellPoly (T.deriv i) X (coefT T f i) c n s y := by
    intro i
    induction i with
    | zero => intro _ y s; rw [iteratedDeriv_zero]; rfl
    | succ i ih =>
      intro hi y s
      have e : iteratedDeriv i (fun s => cellPoly T X f c n s y) =
          fun s => cellPoly (T.deriv i) X (coefT T f i) c n s y := funext fun s => ih (by omega) y s
      have d1 : BezierData ((T.deriv i).deriv 1).k ((T.deriv i).deriv 1).nk ((T.deriv i).deriv 1).d
          (((T.deriv i).deriv 1).mu c) (((T.deriv i).deriv 1).a c) (((T.deriv i).deriv 1).b c) := by
        rw [Axis.deriv_succ]; exact dataT (i + 1) hi
      have hX : BezierData X.k X.nk X.d (X.mu n) (X.a n) (X.b n) := dataX 0 (Nat.zero_le _)
      have h := hasDerivAt_cellPoly_t (T.deriv i) X (coefT T f i) c n (dataT i (by omega)) hX d1
        (show 1 ≤ T.d - i by omega) s y
      rw [iteratedDeriv_succ, e, h.deriv, Axis.deriv_succ]
      rfl
  have dx : ∀ j ≤ q, ∀ y, iteratedDeriv j (fun y => iteratedDeriv p (fun s => cellPoly T X f c n s y) t) y
      = cellPoly (T.deriv p) (X.deriv j) (coefX X (coefT T f p) j) c n t y := by
    intro j
    induction j with
    | zero => intro _ y; rw [iteratedDeriv_zero]; exact dt p le_rfl y t
    | succ j ih =>
      intro hj y
      have e : iteratedDeriv j (fun y => iteratedDeriv p (fun s => cellPoly T X f c n s y) t) =
          fun y => cellPoly (T.deriv p) (X.deriv j) (coefX X (coefT T f p) j) c n t y :=
        funext fun y => ih (by omega) y
      have d1 : BezierData ((X.deriv j).deriv 1).k ((X.deriv j).deriv 1).nk ((X.deriv j).deriv 1).d
          (((X.deriv j).deriv 1).mu n) (((X.deriv j).deriv 1).a n) (((X.deriv j).deriv 1).b n) := by
        rw [Axis.deriv_succ]; exact dataX (j + 1) hj
      have h := hasDerivAt_cellPoly_x (T.deriv p) (X.deriv j) (coefX X (coefT T f p) j) c n (dataT p le_rfl)
        (dataX j (by omega)) d1 (show 1 ≤ X.d - j by omega) t y
      rw [iteratedDeriv_succ, e, h.deriv, Axis.deriv_succ]
      rfl
  exact dx q le_rfl x

end bounds.bernstein

namespace weights.functions

open bounds.bernstein (Axis)

/-! ## `_derivative_hulls` (lines 119-136) -/

/-- `a_x.astype(complex)`: the real part is the extended number rounded to a double; not finite if it is not. -/
def longToDouble (M : ArithModel) (d : Extended) : Prog Float64Val := Prog.any fun f =>
  (d.isFin = true → f = roundRNVal M.rn M.rn_mem d.val) ∧ (d.isFin = false → ¬ f.IsFin)

theorem exists_longToDouble (M : ArithModel) (d : Extended) : ∃ f, f ∈ longToDouble M d := by
  cases h : d.isFin
  · exact ⟨.posInf, fun h' => (by rw [h] at h'; cases h'), fun _ h => h.elim⟩
  · exact ⟨_, fun _ => rfl, fun h' => (by rw [h] at h'; cases h')⟩

/-- `ULP = 2^-52`, line 19. -/
noncomputable def ULP (M : ArithModel) : Float64Val := lit M ((2 : ℝ) ^ (-52 : ℤ))

/-- The degree as a float (`deg / gap` converts the Python integer). -/
noncomputable def degF (M : ArithModel) (n : ℕ) : Float64Val := lit M (n : ℝ)

/-- `g["C"][:, ::side]`: the coefficients, in reversed order in `x` if `side = -1`. -/
def sided (rev : Bool) (nx : ℕ) (C : ℕ → ℕ → Float64Val) (r l : ℕ) : Float64Val :=
  C r (if rev then nx - 1 - l else l)

/-- All that one call of `_derivative_hulls` makes. `dt i` is difference number `i + 1` in `t`, `dx i j` difference
number `j + 1` in `x` after `i` in `t`. -/
structure _derivative_hulls.Run {nct ncx : ℕ} (T : Axis nct) (X : Axis ncx) where
  dt : ℕ → ℕ → ℕ → differenced_coefficients.Run
  dx : ℕ → ℕ → ℕ → ℕ → differenced_coefficients.Run
  re : ℕ → ℕ → ℕ → ℕ → Float64Val
  absA : ℕ → ℕ → ℕ → ℕ → Float64Val
  hull : (i j : ℕ) → bernstein_hull.Run (T.deriv i) (X.deriv j)

section arrays

variable {nct ncx : ℕ} {T : Axis nct} {X : Axis ncx} (rev : Bool) (C : ℕ → ℕ → Float64Val)
  (run : _derivative_hulls.Run T X)

/-- `a_t` after `i` differences; at the start the coefficients in extended precision, without error. -/
def aT : ℕ → ℕ → ℕ → Extended
  | 0, r, l => ⟨(sided rev X.size C r l).val, true⟩
  | i + 1, r, l => (run.dt i r l).D

/-- `err_t`; at the start `0 * g["C"]`. -/
def eT : ℕ → ℕ → ℕ → Float64Val
  | 0, _, _ => float64Zero
  | i + 1, r, l => (run.dt i r l).E

/-- `a_x` after `i` differences in `t` and `j` in `x`. -/
def aX (i : ℕ) : ℕ → ℕ → ℕ → Extended
  | 0, r, l => aT rev C run i r l
  | j + 1, r, l => (run.dx i j r l).D

/-- `err_x`. -/
def eX (i : ℕ) : ℕ → ℕ → ℕ → Float64Val
  | 0, r, l => eT run i r l
  | j + 1, r, l => (run.dx i j r l).E

/-- The first argument of `bernstein_hull`: `a_x.astype(complex)`. -/
def hullA (i j r l : ℕ) : ComplexF := (run.re i j r l, float64Zero)

/-- The second: `err_x + ULP * np.abs(a_x).astype(np.float64)`, line 127. -/
noncomputable def hullE (M : ArithModel) (i j r l : ℕ) : Float64Val :=
  M.add_rn (eX run i j r l) (M.mul_rn (ULP M) (run.absA i j r l))

end arrays

/-- The steps of the function. `FT`, `FX` are the two knot vectors as floats. -/
structure _derivative_hulls.IsRun (M : ArithModel) {nct ncx : ℕ} (T : Axis nct) (X : Axis ncx)
    (FT FX : ℕ → Float64Val) (C : ℕ → ℕ → Float64Val) (rev : Bool) (order : ℕ)
    (run : _derivative_hulls.Run T X) : Prop where
  -- line 135
  dt : ∀ i < order, ∀ r l, run.dt i r l ∈ differenced_coefficients M (aT rev C run i r l)
    (aT rev C run i (r + 1) l) (eT run i r l) (eT run i (r + 1) l) (FT (r + 1 + i)) (FT (r + T.d + 1))
    (degF M (T.d - i))
  -- line 131
  dx : ∀ i j, i + j < order → ∀ r l, run.dx i j r l ∈ differenced_coefficients M (aX rev C run i j r l)
    (aX rev C run i j r (l + 1)) (eX run i j r l) (eX run i j r (l + 1)) (FX (l + 1 + j)) (FX (l + X.d + 1))
    (degF M (X.d - j))
  -- lines 127-128
  re : ∀ i j, i + j ≤ order → ∀ r l, run.re i j r l ∈ longToDouble M (aX rev C run i j r l)
  absA : ∀ i j, i + j ≤ order → ∀ r l, run.absA i j r l ∈ longAbsToDouble M (aX rev C run i j r l)
  hull : ∀ i j, i + j ≤ order → run.hull i j ∈ bernstein_hull M (T.deriv i) (X.deriv j) (hullA run i j)
    (hullE run M i j)

/-- `_derivative_hulls`. -/
def _derivative_hulls (M : ArithModel) {nct ncx : ℕ} (T : Axis nct) (X : Axis ncx) (FT FX : ℕ → Float64Val)
    (C : ℕ → ℕ → Float64Val) (rev : Bool) (order : ℕ) : Prog (_derivative_hulls.Run T X) :=
  Prog.any (_derivative_hulls.IsRun M T X FT FX C rev order)

/-- The output `hulls[i, j]`, line 129: the real part of the middle and the radius. -/
noncomputable def _derivative_hulls.pair (M : ArithModel) {nct ncx : ℕ} {T : Axis nct} {X : Axis ncx}
    (run : _derivative_hulls.Run T X) (i j : ℕ) (c : Fin nct) (n : Fin ncx) : _root_.MidRad .real :=
  ((bernstein_hull.mid M (run.hull i j) c n).1, bernstein_hull.rad M (run.hull i j) c n)

theorem _derivative_hulls.exists_result (M : ArithModel) {nct ncx : ℕ} (T : Axis nct) (X : Axis ncx)
    (FT FX : ℕ → Float64Val) (C : ℕ → ℕ → Float64Val) (rev : Bool) (order : ℕ) :
    ∃ run, run ∈ _derivative_hulls M T X FT FX C rev order := by
  choose f hf using fun a0 a1 e0 e1 k0 k1 deg => differenced_coefficients.exists_result M a0 a1 e0 e1 k0 k1 deg
  -- the differences in `t`, one after the other
  let stT : ℕ → (ℕ → ℕ → Extended) × (ℕ → ℕ → Float64Val) := fun i => Nat.rec
    (motive := fun _ => (ℕ → ℕ → Extended) × (ℕ → ℕ → Float64Val))
    (fun r l => ⟨(sided rev X.size C r l).val, true⟩, fun _ _ => float64Zero)
    (fun i p =>
      (fun r l => (f (p.1 r l) (p.1 (r + 1) l) (p.2 r l) (p.2 (r + 1) l) (FT (r + 1 + i)) (FT (r + T.d + 1))
        (degF M (T.d - i))).D,
      fun r l => (f (p.1 r l) (p.1 (r + 1) l) (p.2 r l) (p.2 (r + 1) l) (FT (r + 1 + i)) (FT (r + T.d + 1))
        (degF M (T.d - i))).E)) i
  let dt := fun i r l => f ((stT i).1 r l) ((stT i).1 (r + 1) l) ((stT i).2 r l) ((stT i).2 (r + 1) l)
    (FT (r + 1 + i)) (FT (r + T.d + 1)) (degF M (T.d - i))
  let stX : ℕ → ℕ → (ℕ → ℕ → Extended) × (ℕ → ℕ → Float64Val) := fun i j => Nat.rec
    (motive := fun _ => (ℕ → ℕ → Extended) × (ℕ → ℕ → Float64Val))
    (stT i)
    (fun j p =>
      (fun r l => (f (p.1 r l) (p.1 r (l + 1)) (p.2 r l) (p.2 r (l + 1)) (FX (l + 1 + j)) (FX (l + X.d + 1))
        (degF M (X.d - j))).D,
      fun r l => (f (p.1 r l) (p.1 r (l + 1)) (p.2 r l) (p.2 r (l + 1)) (FX (l + 1 + j)) (FX (l + X.d + 1))
        (degF M (X.d - j))).E)) j
  let dx := fun i j r l => f ((stX i j).1 r l) ((stX i j).1 r (l + 1)) ((stX i j).2 r l) ((stX i j).2 r (l + 1))
    (FX (l + 1 + j)) (FX (l + X.d + 1)) (degF M (X.d - j))
  choose re hre using fun i j r l => exists_longToDouble M ((stX i j).1 r l)
  choose ab hab using fun i j r l => exists_longAbsToDouble M ((stX i j).1 r l)
  choose hu hhu using fun i j => bernstein_hull.exists_result M (T.deriv i) (X.deriv j)
    (fun r l => (re i j r l, float64Zero))
    (fun r l => M.add_rn ((stX i j).2 r l) (M.mul_rn (ULP M) (ab i j r l)))
  let run : _derivative_hulls.Run T X := ⟨dt, dx, re, ab, hu⟩
  have hT : ∀ i, aT rev C run i = (stT i).1 ∧ eT run i = (stT i).2 := by
    intro i
    cases i with
    | zero => exact ⟨rfl, rfl⟩
    | succ i => exact ⟨rfl, rfl⟩
  have hX : ∀ i j, aX rev C run i j = (stX i j).1 ∧ eX run i j = (stX i j).2 := by
    intro i j
    cases j with
    | zero =>
      exact ⟨funext fun r => funext fun l => congrFun (congrFun (hT i).1 r) l,
        funext fun r => funext fun l => congrFun (congrFun (hT i).2 r) l⟩
    | succ j => exact ⟨rfl, rfl⟩
  refine ⟨run, ⟨fun i _ r l => ?_, fun i j _ r l => ?_, fun i j _ r l => ?_, fun i j _ r l => ?_,
    fun i j _ => ?_⟩⟩
  · rw [(hT i).1, (hT i).2]; exact hf _ _ _ _ _ _ _
  · rw [(hX i j).1, (hX i j).2]; exact hf _ _ _ _ _ _ _
  · rw [(hX i j).1]; exact hre i j r l
  · rw [(hX i j).1]; exact hab i j r l
  · have e : hullE run M i j = fun r l => M.add_rn ((stX i j).2 r l) (M.mul_rn (ULP M) (ab i j r l)) := by
      funext r l
      unfold hullE
      rw [(hX i j).2]
    rw [e]
    exact hhu i j

/-- What the monitors and NumPy's own reports guarantee when nothing was counted. -/
structure _derivative_hulls.Quiet (M : ArithModel) {nct ncx : ℕ} (T : Axis nct) (X : Axis ncx)
    (FT FX : ℕ → Float64Val) (C : ℕ → ℕ → Float64Val) (rev : Bool) (order : ℕ)
    (run : _derivative_hulls.Run T X) : Prop where
  -- lines 162 and 166 inside `differenced_coefficients`, for the entries of the arrays
  dt : ∀ i < order, ∀ r < T.size - (i + 1), ∀ l < X.size,
    ((run.dt i r l).D.isFin = true →
      ((run.dt i r l).first.val * (differenced_coefficients.factor M (FT (r + 1 + i)) (FT (r + T.d + 1))
          (degF M (T.d - i))).val = 0 → (run.dt i r l).D.val = 0) ∧
      ((run.dt i r l).first.val * (differenced_coefficients.factor M (FT (r + 1 + i)) (FT (r + T.d + 1))
          (degF M (T.d - i))).val ≠ 0 → (2 : ℝ) ^ (-1000 : ℤ) ≤ |(run.dt i r l).D.val|)) ∧
    Monitor.small ((M.add_rn (eT run i (r + 1) l) (eT run i r l)).val *
        (differenced_coefficients.factor M (FT (r + 1 + i)) (FT (r + T.d + 1)) (degF M (T.d - i))).val)
      (M.mul_rn (M.add_rn (eT run i (r + 1) l) (eT run i r l))
        (differenced_coefficients.factor M (FT (r + 1 + i)) (FT (r + T.d + 1)) (degF M (T.d - i)))) = false ∧
    Monitor.small ((lit M ((2 : ℝ) ^ (-51 : ℤ))).val * (run.dt i r l).absD.val)
      (M.mul_rn (lit M ((2 : ℝ) ^ (-51 : ℤ))) (run.dt i r l).absD) = false
  dx : ∀ i j, i + j < order → ∀ r < T.size - i, ∀ l < X.size - (j + 1),
    ((run.dx i j r l).D.isFin = true →
      ((run.dx i j r l).first.val * (differenced_coefficients.factor M (FX (l + 1 + j)) (FX (l + X.d + 1))
          (degF M (X.d - j))).val = 0 → (run.dx i j r l).D.val = 0) ∧
      ((run.dx i j r l).first.val * (differenced_coefficients.factor M (FX (l + 1 + j)) (FX (l + X.d + 1))
          (degF M (X.d - j))).val ≠ 0 → (2 : ℝ) ^ (-1000 : ℤ) ≤ |(run.dx i j r l).D.val|)) ∧
    Monitor.small ((M.add_rn (eX run i j r (l + 1)) (eX run i j r l)).val *
        (differenced_coefficients.factor M (FX (l + 1 + j)) (FX (l + X.d + 1)) (degF M (X.d - j))).val)
      (M.mul_rn (M.add_rn (eX run i j r (l + 1)) (eX run i j r l))
        (differenced_coefficients.factor M (FX (l + 1 + j)) (FX (l + X.d + 1)) (degF M (X.d - j)))) = false ∧
    Monitor.small ((lit M ((2 : ℝ) ^ (-51 : ℤ))).val * (run.dx i j r l).absD.val)
      (M.mul_rn (lit M ((2 : ℝ) ^ (-51 : ℤ))) (run.dx i j r l).absD) = false
  -- the product `ULP * abs`, line 127
  ulp : ∀ i j, i + j ≤ order → ∀ r < T.size - i, ∀ l < X.size - j,
    Monitor.small ((ULP M).val * (run.absA i j r l).val) (M.mul_rn (ULP M) (run.absA i j r l)) = false
  -- the calls of `bernstein_hull`
  hull : ∀ i j, i + j ≤ order → ∃ (modulus : ComplexF → ℝ) (nonneg : ∀ z, 0 ≤ modulus z),
    (∀ z : ComplexF, z.IsFin → z.2.val = 0 → modulus z = |z.1.val|) ∧
      bernstein_hull.Quiet M (T.deriv i) (X.deriv j) (hullA run i j) (hullE run M i j) (run.hull i j)
        modulus nonneg

/-- What is known of one entry `a` with bound `e` and exact value `c`: a stored double, exact, or the output of a
difference. -/
private def Entry (a : Extended) (e : Float64Val) (c : ℝ) : Prop :=
  NonNegOrInf e ∧ (e.IsFin → a.isFin = true ∧
    ((IsFloat64 a.val ∧ a.val = c) ∨
      ((a.val = 0 ∨ (2 : ℝ) ^ (-1000 : ℤ) ≤ |a.val|) ∧ |a.val - c| ≤ (1 - 8000 * u) * e.val)))

private lemma Entry.near {a : Extended} {e : Float64Val} {c : ℝ} (h : Entry a e c) :
    e.IsFin → a.isFin = true ∧ |a.val - c| ≤ e.val := by
  intro he
  have e0 : 0 ≤ e.val := h.1.2 he
  obtain ⟨af, h'⟩ := h.2 he
  refine ⟨af, ?_⟩
  rcases h' with ⟨_, h1⟩ | ⟨_, h1⟩
  · rw [h1, sub_self, abs_zero]; exact e0
  · exact h1.trans (mul_le_of_le_one_left e0 (by linarith [u_nonneg]))

private lemma degF_facts (M : ArithModel) {n : ℕ} (hn : n ≤ 12) :
    (degF M n).IsFin ∧ (degF M n).val = (n : ℝ) := by
  have h12 : (n : ℝ) ≤ 12 := by exact_mod_cast hn
  have h := lit_val M (x := (n : ℝ)) (by
    rw [Nat.abs_cast]
    have big : (12 : ℝ) ≤ omegaMax := by
      have h1 : (2 : ℝ) ^ (4 : ℤ) ≤ omegaMax := by
        unfold omegaMax
        have q : (2 : ℝ) ^ (971 : ℤ) + (2 : ℝ) ^ (4 : ℤ) ≤ (2 : ℝ) ^ (1024 : ℤ) := by
          have a1 : (2 : ℝ) ^ (4 : ℤ) ≤ (2 : ℝ) ^ (971 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
          have a2 : (2 : ℝ) ^ (972 : ℤ) ≤ (2 : ℝ) ^ (1024 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
          have a3 : (2 : ℝ) ^ (972 : ℤ) = (2 : ℝ) ^ (971 : ℤ) + (2 : ℝ) ^ (971 : ℤ) := by
            rw [show (972 : ℤ) = 1 + 971 by norm_num, zpow_add₀ (two_ne_zero), zpow_one, two_mul]
          generalize (2 : ℝ) ^ (1024 : ℤ) = Z at a2 ⊢
          generalize (2 : ℝ) ^ (972 : ℤ) = Y at a2 a3
          generalize (2 : ℝ) ^ (971 : ℤ) = P at a1 a3 ⊢
          generalize (2 : ℝ) ^ (4 : ℤ) = Q at a1 ⊢
          linarith
        exact le_sub_iff_add_le'.2 q
      exact le_trans (by norm_num) h1
    exact le_trans h12 big)
  refine ⟨h.1, h.2.trans (rn_of_unbounded M ?_)⟩
  have e : (n : ℝ) = ((n : ℤ) : ℝ) * (2 : ℝ) ^ (0 : ℤ) := by simp
  rw [e]
  refine isFloat64Unbounded_of_mul_zpow (by norm_num) ?_
  rw [Int.cast_natCast, zpow_zero, mul_one, Nat.abs_cast]
  exact le_trans h12 (by norm_num)

/-- One difference, from the contract of `differenced_coefficients`. -/
private lemma entry_step (M : ArithModel) {a0 a1 : Extended} {e0 e1 k0 k1 : Float64Val} {c0 c1 q0 q1 : ℝ} {d : ℕ}
    {run : differenced_coefficients.Run} (h0 : Entry a0 e0 c0) (h1 : Entry a1 e1 c1)
    (k0f : k0.IsFin) (k0v : k0.val = q0) (k1f : k1.IsFin) (k1v : k1.val = q1) (gap : q0 < q1) (gap2 : q1 - q0 ≤ 2)
    (d1 : 1 ≤ d) (d12 : d ≤ 12) (call : run ∈ differenced_coefficients M a0 a1 e0 e1 k0 k1 (degF M d))
    (quiet : (run.D.isFin = true →
        (run.first.val * (differenced_coefficients.factor M k0 k1 (degF M d)).val = 0 → run.D.val = 0) ∧
        (run.first.val * (differenced_coefficients.factor M k0 k1 (degF M d)).val ≠ 0 →
          (2 : ℝ) ^ (-1000 : ℤ) ≤ |run.D.val|)) ∧
      Monitor.small ((M.add_rn e1 e0).val * (differenced_coefficients.factor M k0 k1 (degF M d)).val)
        (M.mul_rn (M.add_rn e1 e0) (differenced_coefficients.factor M k0 k1 (degF M d))) = false ∧
      Monitor.small ((lit M ((2 : ℝ) ^ (-51 : ℤ))).val * run.absD.val)
        (M.mul_rn (lit M ((2 : ℝ) ^ (-51 : ℤ))) run.absD) = false) :
    Entry run.D run.E ((d : ℝ) * ((c1 - c0) / (q1 - q0))) := by
  have df := degF_facts M d12
  have h := differenced_coefficients.contract M a0 a1 e0 e1 k0 k1 (degF M d) c0 c1 h0.1 h1.1 h0.near h1.near
    k0f k1f (by rw [k0v, k1v]; exact gap) (by rw [k0v, k1v]; exact gap2) df.1
    (by rw [df.2]; exact_mod_cast d1) call quiet.1 quiet.2.1 quiet.2.2
  refine ⟨h.1, fun hE => ?_⟩
  obtain ⟨Df, _, _, small, bound⟩ := h.2 hE
  refine ⟨Df, Or.inr ⟨small, ?_⟩⟩
  rw [df.2, k0v, k1v, mul_div_assoc] at bound
  exact bound

/-- Lines 127-128: the double `a'` and its bound `e'`. -/
private lemma entry_double (M : ArithModel) {a : Extended} {e re ab : Float64Val} {c : ℝ} (h : Entry a e c)
    (hre : re ∈ longToDouble M a) (hab : ab ∈ longAbsToDouble M a)
    (quiet : Monitor.small ((ULP M).val * ab.val) (M.mul_rn (ULP M) ab) = false) :
    NonNegOrInf (M.add_rn e (M.mul_rn (ULP M) ab)) ∧
      (re.IsFin → (M.add_rn e (M.mul_rn (ULP M) ab)).IsFin →
        |re.val - c| ≤ (M.add_rn e (M.mul_rn (ULP M) ab)).val) := by
  have hu0 := u_nonneg
  have hu : u ≤ 1 / 1000000 := le_trans u_le (by norm_num)
  have U := lit_zpow M (e := -52) (by norm_num) (by norm_num)
  have U2 : (2 : ℝ) ^ (-52 : ℤ) = 2 * u := by unfold u; norm_num
  have Unn : NonNegOrInf (ULP M) := nonNegOrInf_lit M (zpow_nonneg zero_le_two _)
  have nn := nonNegOrInf_add_rn M h.1 (nonNegOrInf_mul_rn M Unn (longAbsToDouble_nonNeg M hab))
  refine ⟨nn, fun _ Ef => ?_⟩
  have parts := add_rn_isFin_args M Ef
  have ef := parts.1
  have Tf := parts.2
  have abf := (mul_rn_isFin_args M Tf).2
  obtain ⟨af, h'⟩ := h.2 ef
  have e0 : 0 ≤ e.val := h.1.2 ef
  have E0 := nn.2 Ef
  have reval : re = roundRNVal M.rn M.rn_mem a.val := hre.1 af
  have refin : re.IsFin := by
    have abval := hab.1 af
    rw [abval, roundRNVal_isFin_iff] at abf
    rw [reval, roundRNVal_isFin_iff]
    rcases le_total 0 a.val with h0 | h0
    · rwa [abs_of_nonneg h0] at abf
    · rw [abs_of_nonpos h0, rn_neg, abs_neg] at abf
      exact abf
  have rev' : re.val = M.rn a.val := by
    rw [reval] at refin ⊢
    exact roundRNVal_val M refin
  rcases h' with ⟨fl, hc⟩ | ⟨small, bound⟩
  · rw [rev', rn_of_isFloat64 M fl, hc, sub_self, abs_zero]; exact E0
  have abv : ab.val = M.rn |a.val| := by
    have abval := hab.1 af
    rw [abval] at abf ⊢
    exact roundRNVal_val M abf
  have n22 : (2 : ℝ) ^ (-1022 : ℤ) ≤ (2 : ℝ) ^ (-1000 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
  have errd : |M.rn a.val - a.val| ≤ u * |a.val| := by
    rcases small with h0 | h0
    · rw [h0, rn_zero, sub_self, abs_zero, mul_zero]
    · exact rn_rel_err_of_ge M (le_trans n22 h0)
  have ablow : (1 - u) * |a.val| ≤ ab.val := by
    rw [abv]
    rcases small with h0 | h0
    · rw [h0, abs_zero, rn_zero, mul_zero]
    · exact rn_ge_of_normal M (le_trans n22 h0)
  have ab0 := (longAbsToDouble_nonNeg M hab).2 abf
  have Tq := quiet_mul M quiet Tf
  have Tlow : (1 - u) * (2 * u * ab.val) ≤ (M.mul_rn (ULP M) ab).val := by
    have k := (abs_le.1 Tq.1).1
    have Uv : (ULP M).val = 2 * u := U.2.trans U2
    rw [Uv, abs_of_nonneg (mul_nonneg (by linarith) ab0)] at k
    linarith
  set T := (M.mul_rn (ULP M) ab).val with hT
  have T0 : 0 ≤ T := le_trans (mul_nonneg one_sub_u_nonneg (mul_nonneg (by linarith) ab0)) Tlow
  have Elow : (1 - u) * (e.val + T) ≤ (M.add_rn e (M.mul_rn (ULP M) ab)).val :=
    one_sub_mul_le_add_rn M Ef (add_nonneg e0 T0)
  have T2 : (1 - 3 * u) * (2 * u * |a.val|) ≤ T := by
    have h1 : (1 - u) * (2 * u * ((1 - u) * |a.val|)) ≤ (1 - u) * (2 * u * ab.val) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ablow (by linarith)) one_sub_u_nonneg
    have h2 : 1 - 3 * u ≤ (1 - u) * (1 - u) := by nlinarith [mul_nonneg hu0 hu0]
    have h3 := mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ 2 * u * |a.val| from
      mul_nonneg (by linarith) (abs_nonneg _))
    have e3 : (1 - u) * (1 - u) * (2 * u * |a.val|) = (1 - u) * (2 * u * ((1 - u) * |a.val|)) := by ring
    linarith
  have tri : |re.val - c| ≤ |M.rn a.val - a.val| + |a.val - c| := by rw [rev']; exact abs_sub_le _ _ _
  have ua : 0 ≤ u * |a.val| := mul_nonneg hu0 (abs_nonneg _)
  have h4 : u * |a.val| ≤ (1 - u) * T := by
    have h5 := mul_le_mul_of_nonneg_left T2 one_sub_u_nonneg
    have h6 : 1 ≤ 2 * ((1 - u) * (1 - 3 * u)) := by nlinarith [mul_nonneg hu0 hu0]
    have h7 := mul_le_mul_of_nonneg_right h6 ua
    have e3 : 2 * ((1 - u) * (1 - 3 * u)) * (u * |a.val|) = (1 - u) * ((1 - 3 * u) * (2 * u * |a.val|)) := by ring
    linarith
  have h8 : (1 - 8000 * u) * e.val ≤ (1 - u) * e.val := mul_le_mul_of_nonneg_right (by linarith) e0
  have e4 : (1 - u) * (e.val + T) = (1 - u) * e.val + (1 - u) * T := by ring
  linarith

/-- `_derivative_hulls`. `P` is the polynomial of the cell, made with the coefficients `g["C"][:, ::side]` (on the
half-open cell it is the spline, `cellPoly_eq_spline`). For `i + j ≤ order`, `v = ∂ₓʲ ∂ₜⁱ P (t, x)` and the pair
`(m, r) = hulls[i, j]` at the cell: `r` is never below 0; if `m` and `r` are finite, `v` is within
`r - 2^-45 (|m| + r)` of `m` on the whole closed cell, and within `r - 850 u S` with the `S` of `bernstein_hull`.
The last part is `MidRad.Encloses`, which the callers use: a finite `r` also gives a finite `m`. -/
theorem _derivative_hulls.contract (M : ArithModel) {nct ncx : ℕ} (T : Axis nct) (X : Axis ncx)
    (FT FX : ℕ → Float64Val) (C : ℕ → ℕ → Float64Val) (rev : Bool) (order : ℕ)
    -- page, third item: the order is 1 or 2; degrees at most 12 (data check), at least the order (`_check_spline`)
    (order2 : order ≤ 2) (degT : T.d ≤ 12) (degX : X.d ≤ 12) (orderT : order ≤ T.d) (orderX : order ≤ X.d)
    -- the knot vectors as floats
    (knotT : ∀ m, (FT m).IsFin ∧ (FT m).val = (T.k m : ℝ)) (knotX : ∀ m, (FX m).IsFin ∧ (FX m).val = (X.k m : ℝ))
    -- page, second item (`_check_spline`: finite coefficients; multiplicities and clamped ends give positive gaps of at
    -- most 2)
    (C_fin : ∀ r < T.size, ∀ l < X.size, (sided rev X.size C r l).IsFin)
    (gapT : ∀ i < order, ∀ r < T.size - (i + 1), T.k (r + 1 + i) < T.k (r + T.d + 1) ∧
      T.k (r + T.d + 1) - T.k (r + 1 + i) ≤ 2)
    (gapX : ∀ j < order, ∀ l < X.size - (j + 1), X.k (l + 1 + j) < X.k (l + X.d + 1) ∧
      X.k (l + X.d + 1) - X.k (l + 1 + j) ≤ 2)
    -- page, fifth item: `bernstein_hull` for the spline (contract of `knot_spans`) ...
    (dataT : ∀ c, BezierData T.k T.nk T.d (T.mu c) (T.a c) (T.b c))
    (dataX : ∀ n, BezierData X.k X.nk X.d (X.mu n) (X.a n) (X.b n))
    -- ... and for all derivatives, the size of the exact weights (data check, `data_conditions.py:1857-1858, 1878`)
    (sizeT : ∀ c, ∀ i ≤ order, ∀ j ≤ T.d - i, ∀ r ≤ T.d - i,
      (exactWeight (T.deriv i).k (T.d - i) (T.mu c - i) (T.a c) (T.b c) j r).num < 2 ^ 1022 ∧
        ((exactWeight (T.deriv i).k (T.d - i) (T.mu c - i) (T.a c) (T.b c) j r).den : ℤ) < 2 ^ 1022)
    (sizeX : ∀ n, ∀ i ≤ order, ∀ j ≤ X.d - i, ∀ r ≤ X.d - i,
      (exactWeight (X.deriv i).k (X.d - i) (X.mu n - i) (X.a n) (X.b n) j r).num < 2 ^ 1022 ∧
        ((exactWeight (X.deriv i).k (X.d - i) (X.mu n - i) (X.a n) (X.b n) j r).den : ℤ) < 2 ^ 1022)
    {run : _derivative_hulls.Run T X} (call : run ∈ _derivative_hulls M T X FT FX C rev order)
    -- page, last item: the monitors counted nothing
    (quiet : _derivative_hulls.Quiet M T X FT FX C rev order run)
    (i j : ℕ) (hij : i + j ≤ order) (c : Fin nct) (n : Fin ncx) :
    let P : ℝ → ℝ → ℝ := fun t x => cellPoly T X (fun r l => (sided rev X.size C r l).val) c n t x
    let v : ℝ → ℝ → ℝ := fun t x => iteratedDeriv j (fun y => iteratedDeriv i (fun s => P s y) t) x
    let p := _derivative_hulls.pair M run i j c n
    let m := (midR p).val
    let r := p.2.val
    NonNegOrInf p.2 ∧
      ((midR p).IsFin → p.2.IsFin → ∃ S : ℝ, 0 ≤ S ∧ |m| ≤ (1 + 50 * u) * S ∧ r ≤ (2 + 1 / 10 ^ 10) * S ∧
        -- `S` is the largest exact Bernstein coefficient formed from `|a'| + e'`
        (∀ jj mm, cellSum (T.deriv i) (X.deriv j)
          (fun k l => |(hullA run i j k l).1.val| + (hullE run M i j k l).val) c n jj mm ≤ S) ∧
        (∃ jj mm, S = cellSum (T.deriv i) (X.deriv j)
          (fun k l => |(hullA run i j k l).1.val| + (hullE run M i j k l).val) c n jj mm) ∧
        ∀ t x : ℝ, (T.a c : ℝ) ≤ t → t ≤ T.b c → (X.a n : ℝ) ≤ x → x ≤ X.b n →
          |v t x - m| ≤ r - 850 * u * S ∧ |v t x - m| ≤ r - (2 : ℝ) ^ (-45 : ℤ) * (|m| + r)) ∧
      -- the pair encloses the derivative
      (∀ t x : ℝ, (T.a c : ℝ) ≤ t → t ≤ T.b c → (X.a n : ℝ) ≤ x → x ≤ X.b n →
        _root_.MidRad.Encloses p ((v t x : ℝ) : ℂ)) := by
  intro P v p m r
  have io : i ≤ order := by omega
  have jo : j ≤ order := by omega
  set f : ℕ → ℕ → ℝ := fun r l => (sided rev X.size C r l).val with hf
  have sizeTd : ∀ i ≤ order, (T.deriv i).size = T.size - i := by
    intro i hi
    have h1 := (dataT c).high
    have h2 := (dataT c).low
    change T.nk - 2 * i - (T.d - i) - 1 = T.nk - T.d - 1 - i
    omega
  have sizeXd : ∀ i ≤ order, (X.deriv i).size = X.size - i := by
    intro i hi
    have h1 := (dataX n).high
    have h2 := (dataX n).low
    change X.nk - 2 * i - (X.d - i) - 1 = X.nk - X.d - 1 - i
    omega
  -- the differences in `t`
  have entT : ∀ i ≤ order, ∀ r < T.size - i, ∀ l < X.size,
      Entry (aT rev C run i r l) (eT run i r l) (coefT T f i r l) := by
    intro i
    induction i with
    | zero =>
      intro _ r hr l hl
      have fin := C_fin r (by omega) l hl
      refine ⟨nonNegOrInf_zero, fun _ => ⟨rfl, Or.inl ⟨isFloat64_val fin, rfl⟩⟩⟩
    | succ i ih =>
      intro hi r hr l hl
      have h0 := ih (by omega) r (by omega) l hl
      have h1 := ih (by omega) (r + 1) (by omega) l hl
      have g := gapT i (by omega) r hr
      have step := entry_step M (d := T.d - i) (q0 := (T.k (r + 1 + i) : ℝ)) (q1 := (T.k (r + T.d + 1) : ℝ)) h0 h1
        (knotT _).1 (knotT _).2 (knotT _).1 (knotT _).2 (by exact_mod_cast g.1) (by exact_mod_cast g.2)
        (by omega) (by omega) (call.dt i (by omega) r l) (quiet.dt i (by omega) r hr l hl)
      have e : coefT T f (i + 1) r l = ((T.d - i : ℕ) : ℝ) *
          ((coefT T f i (r + 1) l - coefT T f i r l) / ((T.k (r + T.d + 1) : ℝ) - T.k (r + 1 + i))) := by
        have e1 : r + (T.d - i) + 1 + i = r + T.d + 1 := by omega
        change ((T.d - i : ℕ) : ℝ) * ((coefT T f i (r + 1) l - coefT T f i r l) /
          ((T.k (r + (T.d - i) + 1 + i) : ℝ) - T.k (r + 1 + i))) = _
        rw [e1]
      rw [e]
      exact step
  -- then the differences in `x`
  have entX : ∀ i j, i + j ≤ order → ∀ r < T.size - i, ∀ l < X.size - j,
      Entry (aX rev C run i j r l) (eX run i j r l) (coefX X (coefT T f i) j r l) := by
    intro i j
    induction j with
    | zero => intro hi r hr l hl; exact entT i (by omega) r hr l hl
    | succ j ih =>
      intro hi r hr l hl
      have h0 := ih (by omega) r hr l (by omega)
      have h1 := ih (by omega) r hr (l + 1) (by omega)
      have g := gapX j (by omega) l hl
      have step := entry_step M (d := X.d - j) (q0 := (X.k (l + 1 + j) : ℝ)) (q1 := (X.k (l + X.d + 1) : ℝ)) h0 h1
        (knotX _).1 (knotX _).2 (knotX _).1 (knotX _).2 (by exact_mod_cast g.1) (by exact_mod_cast g.2)
        (by omega) (by omega) (call.dx i j (by omega) r l) (quiet.dx i j (by omega) r hr l hl)
      have e : coefX X (coefT T f i) (j + 1) r l = ((X.d - j : ℕ) : ℝ) *
          ((coefX X (coefT T f i) j r (l + 1) - coefX X (coefT T f i) j r l) /
            ((X.k (l + X.d + 1) : ℝ) - X.k (l + 1 + j))) := by
        have e1 : l + (X.d - j) + 1 + j = l + X.d + 1 := by omega
        change ((X.d - j : ℕ) : ℝ) * ((coefX X (coefT T f i) j r (l + 1) - coefX X (coefT T f i) j r l) /
          ((X.k (l + (X.d - j) + 1 + j) : ℝ) - X.k (l + 1 + j))) = _
        rw [e1]
      rw [e]
      exact step
  -- the doubles given to `bernstein_hull`
  have dbl : ∀ r < (T.deriv i).size, ∀ l < (X.deriv j).size,
      NonNegOrInf (hullE run M i j r l) ∧ ((hullA run i j r l).1.IsFin → (hullE run M i j r l).IsFin →
        |(hullA run i j r l).1.val - coefX X (coefT T f i) j r l| ≤ (hullE run M i j r l).val) := by
    intro r hr l hl
    rw [sizeTd i io] at hr
    rw [sizeXd j jo] at hl
    exact entry_double M (entX i j hij r hr l hl) (call.re i j hij r l) (call.absA i j hij r l)
      (quiet.ulp i j hij r hr l hl)
  have dT : ∀ i ≤ order, ∀ c, BezierData (T.deriv i).k (T.deriv i).nk (T.deriv i).d ((T.deriv i).mu c)
      ((T.deriv i).a c) ((T.deriv i).b c) := fun i hi c => (dataT c).deriv (by omega) (sizeT c i hi)
  have dX : ∀ j ≤ order, ∀ n, BezierData (X.deriv j).k (X.deriv j).nk (X.deriv j).d ((X.deriv j).mu n)
      ((X.deriv j).a n) ((X.deriv j).b n) := fun j hj n => (dataX n).deriv (by omega) (sizeX n j hj)
  obtain ⟨modulus, nonneg, modulus_real, hq⟩ := quiet.hull i j hij
  have H := bernstein_hull.contract M (T.deriv i) (X.deriv j) (hullA run i j) (hullE run M i j)
    (coefX X (coefT T f i) j) (show T.d - i ≤ 12 by omega) (show X.d - j ≤ 12 by omega) (dT i io) (dX j jo)
    (fun r hr l hl => (dbl r hr l hl).1) (fun _ _ _ _ => rfl) (fun r hr l hl => (dbl r hr l hl).2)
    (call.hull i j hij) modulus nonneg modulus_real hq c n
  have deriv : ∀ t x, v t x = cellPoly (T.deriv i) (X.deriv j) (coefX X (coefT T f i) j) c n t x := fun t x =>
    iteratedDeriv_cellPoly T X f c n (p := i) (q := j) (by omega) (by omega) (fun k hk => dT k (by omega) c)
      (fun k hk => dX k (by omega) n) t x
  have main : (midR p).IsFin → p.2.IsFin → ∃ S : ℝ, 0 ≤ S ∧ |m| ≤ (1 + 50 * u) * S ∧
      r ≤ (2 + 1 / 10 ^ 10) * S ∧
      (∀ jj mm, cellSum (T.deriv i) (X.deriv j)
        (fun k l => |(hullA run i j k l).1.val| + (hullE run M i j k l).val) c n jj mm ≤ S) ∧
      (∃ jj mm, S = cellSum (T.deriv i) (X.deriv j)
        (fun k l => |(hullA run i j k l).1.val| + (hullE run M i j k l).val) c n jj mm) ∧
      ∀ t x : ℝ, (T.a c : ℝ) ≤ t → t ≤ T.b c → (X.a n : ℝ) ≤ x → x ≤ X.b n →
        |v t x - m| ≤ r - 850 * u * S ∧ |v t x - m| ≤ r - (2 : ℝ) ^ (-45 : ℤ) * (|m| + r) := by
    intro mf rf
    obtain ⟨S, S0, le, att, _, mb, rb, poly⟩ := H.2.2.2.2 mf rf
    refine ⟨S, S0, mb, rb, le, att, fun t x t1 t2 x1 x2 => ?_⟩
    rw [deriv]
    exact poly t x t1 t2 x1 x2
  refine ⟨H.1, main, fun t x t1 t2 x1 x2 => ?_⟩
  refine (encloses_real_iff p (v t x)).2 ⟨H.1, fun rf => ?_⟩
  have mf : (midR p).IsFin := H.2.2.2.1 rf
  obtain ⟨S, S0, _, _, _, _, b⟩ := main mf rf
  refine ⟨mf, ?_⟩
  have h := (b t x t1 t2 x1 x2).2
  have r0 : 0 ≤ r := H.1.2 rf
  have res : 0 ≤ (2 : ℝ) ^ (-45 : ℤ) * (|m| + r) :=
    mul_nonneg (zpow_nonneg zero_le_two _) (add_nonneg (abs_nonneg _) r0)
  change |v t x - m| ≤ r
  linarith

/-- All assumptions of `_derivative_hulls.contract` at once: one cell, degree 0, order 0, zero coefficients. -/
example (M : ArithModel) :
    let T : Axis 1 := bounds.bernstein.oneCell
    let F : ℕ → Float64Val := fun m => if m = 0 then float64Zero else float64One
    let C : ℕ → ℕ → Float64Val := fun _ _ => float64Zero
    (∀ m, (F m).IsFin ∧ (F m).val = (T.k m : ℝ)) ∧ (∀ r l, (sided false T.size C r l).IsFin) ∧
    (∀ c, BezierData T.k T.nk T.d (T.mu c) (T.a c) (T.b c)) ∧
    (∀ c : Fin 1, ∀ i ≤ 0, ∀ j ≤ T.d - i, ∀ r ≤ T.d - i,
      (exactWeight (T.deriv i).k (T.d - i) (T.mu c - i) (T.a c) (T.b c) j r).num < 2 ^ 1022 ∧
        ((exactWeight (T.deriv i).k (T.d - i) (T.mu c - i) (T.a c) (T.b c) j r).den : ℤ) < 2 ^ 1022) ∧
    ∃ run, run ∈ _derivative_hulls M T T F F C false 0 ∧ _derivative_hulls.Quiet M T T F F C false 0 run := by
  intro T F C
  have knots : ∀ m, (F m).IsFin ∧ (F m).val = (T.k m : ℝ) := by
    intro m
    change (F m).IsFin ∧ (F m).val = (((if m = 0 then 0 else 1 : ℚ)) : ℝ)
    by_cases h : m = 0
    · simp only [F, if_pos h]
      exact ⟨isFin_float64Zero, by rw [val_float64Zero, Rat.cast_zero]⟩
    · simp only [F, if_neg h]
      exact ⟨isFin_float64One, by rw [val_float64One, Rat.cast_one]⟩
  have size : ∀ c : Fin 1, ∀ i ≤ 0, ∀ j ≤ T.d - i, ∀ r ≤ T.d - i,
      (exactWeight (T.deriv i).k (T.d - i) (T.mu c - i) (T.a c) (T.b c) j r).num < 2 ^ 1022 ∧
        ((exactWeight (T.deriv i).k (T.d - i) (T.mu c - i) (T.a c) (T.b c) j r).den : ℤ) < 2 ^ 1022 := by
    intro c i hi j hj r hr
    obtain rfl : i = 0 := by omega
    exact (bounds.bernstein.oneCell_data c).size j hj r hr
  refine ⟨knots, fun _ _ => isFin_float64Zero, bounds.bernstein.oneCell_data, size, ?_⟩
  obtain ⟨run0, call0, quiet0⟩ := bounds.bernstein.zero_run M
  have other : ∀ i j, Nonempty (bernstein_hull.Run (T.deriv i) (T.deriv j)) := fun i j =>
    let ⟨r, _⟩ := bernstein_hull.exists_result M (T.deriv i) (T.deriv j) (fun _ _ => (float64Zero, float64Zero))
      (fun _ _ => float64Zero)
    ⟨r⟩
  let hu : (i j : ℕ) → bernstein_hull.Run (T.deriv i) (T.deriv j) := fun i j =>
    match i, j with
    | 0, 0 => run0
    | i + 1, j => Classical.choice (other (i + 1) j)
    | 0, j + 1 => Classical.choice (other 0 (j + 1))
  let d0 : differenced_coefficients.Run := ⟨⟨0, true⟩, ⟨0, true⟩, float64Zero, float64Zero⟩
  let run : _derivative_hulls.Run T T :=
    ⟨fun _ _ _ => d0, fun _ _ _ _ => d0, fun _ _ _ _ => float64Zero, fun _ _ _ _ => float64Zero, hu⟩
  have ulp : (ULP M).IsFin := (bounds.bernstein.lit_zpow M (e := -52) (by norm_num) (by norm_num)).1
  have m0 : M.mul_rn (ULP M) float64Zero = float64Zero :=
    bounds.bernstein.mul_rn_zero_of M ulp isFin_float64Zero (by rw [val_float64Zero, mul_zero])
  have r0 : roundRNVal M.rn M.rn_mem 0 = float64Zero := roundRNVal_eq_self M isFloat64_zero
  have a0 : ∀ r l, aX false C run 0 0 r l = ⟨0, true⟩ := by
    intro r l
    change (⟨float64Zero.val, true⟩ : Extended) = ⟨0, true⟩
    rw [val_float64Zero]
  have hA : hullA run 0 0 = fun _ _ => (float64Zero, float64Zero) := rfl
  have hE : hullE run M 0 0 = fun _ _ => float64Zero := by
    funext r l
    change M.add_rn float64Zero (M.mul_rn (ULP M) float64Zero) = float64Zero
    rw [m0, add_rn_finite M isFin_float64Zero isFin_float64Zero, val_float64Zero, add_zero]
    exact r0
  refine ⟨run, ⟨fun i hi => absurd hi (Nat.not_lt_zero _), fun i j h => absurd h (Nat.not_lt_zero _),
    fun i j h r l => ?_, fun i j h r l => ?_, fun i j h => ?_⟩,
    ⟨fun i hi => absurd hi (Nat.not_lt_zero _), fun i j h => absurd h (Nat.not_lt_zero _),
      fun i j h r _ l _ => ?_, fun i j h => ?_⟩⟩
  · obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    rw [a0]
    exact ⟨fun _ => r0.symm, fun h => Bool.noConfusion h⟩
  · obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    rw [a0]
    refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
    change float64Zero = roundRNVal M.rn M.rn_mem |(0 : ℝ)|
    rw [abs_zero, r0]
  · obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    rw [hA, hE]
    exact call0
  · refine (Monitor.small_eq_false _ _).2 fun _ _ => ?_
    change _ * float64Zero.val = 0
    rw [val_float64Zero, mul_zero]
  · obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    refine ⟨fun z => |z.1.val|, fun _ => abs_nonneg _, fun _ _ _ => rfl, ?_⟩
    rw [hA, hE]
    exact quiet0

end weights.functions

end
