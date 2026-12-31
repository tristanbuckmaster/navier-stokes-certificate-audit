import NSOrbit.Statements.Rnd3aA
import NSOrbit.Proofs.Rnd01Main

open NSOrbit.Rnd3a

namespace NSOrbit.Rnd204Main

private lemma two_le_ten_pow300 : (2 : ℝ) ≤ (10 : ℝ) ^ (300 : ℕ) := by
  calc (2 : ℝ) ≤ (10 : ℝ) ^ (1 : ℕ) := by norm_num
    _ ≤ (10 : ℝ) ^ (300 : ℕ) := pow_le_pow_right₀ (by norm_num) (by norm_num)

private lemma two_pow_neg1022_le_inv_pow12 :
    (2 : ℝ) ^ (-1022 : ℤ) ≤ (1 : ℝ) / (10 : ℝ) ^ (12 : ℕ) := by
  have h1 : (10 : ℝ) ^ (12 : ℕ) ≤ (2 : ℝ) ^ (40 : ℕ) := by norm_num
  have h2 : (2 : ℝ) ^ (40 : ℕ) ≤ (2 : ℝ) ^ (1022 : ℤ) := by
    rw [show (2 : ℝ) ^ (40 : ℕ) = (2 : ℝ) ^ (40 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  rw [zpow_neg, one_div]
  exact inv_anti₀ (by positivity) (le_trans h1 h2)

private lemma ten_pow300_le_two_pow1000 :
    (10 : ℝ) ^ (300 : ℕ) ≤ (2 : ℝ) ^ (1000 : ℕ) := by
  have h10 : (10 : ℝ) ^ (3 : ℕ) ≤ (2 : ℝ) ^ (10 : ℕ) := by norm_num
  have := pow_le_pow_left₀ (by positivity) h10 100
  simpa [← pow_mul] using this

private lemma two_pow_neg1022_le_inv_pow300 :
    (2 : ℝ) ^ (-1022 : ℤ) ≤ (1 : ℝ) / (10 : ℝ) ^ (300 : ℕ) := by
  have h2 : (2 : ℝ) ^ (1000 : ℕ) ≤ (2 : ℝ) ^ (1022 : ℤ) := by
    rw [show (2 : ℝ) ^ (1000 : ℕ) = (2 : ℝ) ^ (1000 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  rw [zpow_neg, one_div]
  exact inv_anti₀ (by positivity) (le_trans ten_pow300_le_two_pow1000 h2)

private lemma eight_etaMin_le_inv_pow300 :
    8 * etaMin ≤ (1 : ℝ) / (10 : ℝ) ^ (300 : ℕ) := by
  unfold etaMin
  have h8 : 8 * (2 : ℝ) ^ (-1074 : ℤ) = (2 : ℝ) ^ (-1071 : ℤ) := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℤ) by norm_num, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  rw [h8, zpow_neg, one_div]
  apply inv_anti₀ (by positivity)
  have h2 : (2 : ℝ) ^ (1000 : ℕ) ≤ (2 : ℝ) ^ (1071 : ℤ) := by
    rw [show (2 : ℝ) ^ (1000 : ℕ) = (2 : ℝ) ^ (1000 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  exact le_trans ten_pow300_le_two_pow1000 h2

private lemma omegaMax_ge_one : (1 : ℝ) ≤ omegaMax := by
  have h1 : (2 : ℝ) ^ (971 : ℤ) ≤ (2 : ℝ) ^ (1023 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h2 : (2 : ℝ) ^ (1024 : ℤ) = (2 : ℝ) ^ (1023 : ℤ) + (2 : ℝ) ^ (1023 : ℤ) := by
    rw [show (1024 : ℤ) = 1 + 1023 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one,
      two_mul]
  have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ (1023 : ℤ) := by
    simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (0 : ℤ) ≤ 1023)
  show (1 : ℝ) ≤ (2 : ℝ) ^ (1024 : ℤ) - (2 : ℝ) ^ (971 : ℤ)
  have h4 : (2 : ℝ) ^ (1023 : ℤ) ≤ (2 : ℝ) ^ (1024 : ℤ) - (2 : ℝ) ^ (971 : ℤ) := by
    rw [h2]; exact sub_le_sub_left h1 _ |>.trans_eq' (add_sub_cancel_left _ _)
  exact le_trans h3 h4

private lemma rn_val_bounds_small (M : ArithModel) {y : ℝ}
    (hy_nn : 0 ≤ y) (hy_norm : (2 : ℝ) ^ (-1022 : ℤ) ≤ y) (hy_le : y ≤ 1 / 2) :
    (toFloat M y).IsFin ∧ |(toFloat M y).val - y| ≤ u * y := by
  have h1 := (rnd_01 M).2.2.2.1 y
  have hnorm : (2 : ℝ) ^ (-1022 : ℤ) ≤ |y| := by rwa [abs_of_nonneg hy_nn]
  have herr : |M.rn y - y| ≤ u * y := by
    simpa [abs_of_nonneg hy_nn] using h1.1 (Or.inl hnorm)
  have hu_le : u ≤ 1 / 2 := by unfold u; norm_num
  have habs : |M.rn y| ≤ omegaMax := by
    have hle : M.rn y ≤ y + u * y := by linarith [(abs_le.mp herr).2]
    have hge : 0 ≤ M.rn y := by
      have hsub : y - u * y ≤ M.rn y := by linarith [(abs_le.mp herr).1]
      nlinarith
    rw [abs_of_nonneg hge]
    have homega := omegaMax_ge_one
    nlinarith
  refine ⟨?_, ?_⟩
  · simp [toFloat, roundRNVal, habs, Float64Val.IsFin]
  · simp [toFloat, roundRNVal, habs, Float64Val.val, herr]

private lemma rn_zero (M : ArithModel) : M.rn 0 = 0 :=
  (rnd_01 M).1.2.2.1 0 ⟨0, -1074, by norm_num, le_rfl, by norm_num⟩

private lemma rn_nonneg (M : ArithModel) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ M.rn x := by
  rw [← rn_zero M]
  exact (rnd_01 M).1.1 hx

private lemma isFloat64_abs {x : ℝ} (hx : IsFloat64 x) : IsFloat64 |x| := by
  refine ⟨?_, by simpa [abs_abs] using hx.2⟩
  rcases hx.1 with ⟨m, e, he, hm, hval⟩
  refine ⟨|m|, e, ?_, hm, ?_⟩
  · rwa [abs_abs]
  · rw [hval, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ e), Int.cast_abs]

private lemma lit_1e12 : (1e-12 : FloatExpr) = FloatExpr.lit ((1 : ℝ) / (10 : ℝ) ^ (12 : ℕ)) := by
  change FloatExpr.lit ((OfScientific.ofScientific 1 true 12 : ℚ) : ℝ) = _
  congr 1
  norm_num [OfScientific.ofScientific]

private lemma lit_1e300 : (1e-300 : FloatExpr) = FloatExpr.lit ((1 : ℝ) / (10 : ℝ) ^ (300 : ℕ)) := by
  change FloatExpr.lit ((OfScientific.ofScientific 1 true 300 : ℚ) : ℝ) = _
  congr 1
  change ((Rat.ofScientific 1 true 300 : ℚ) : ℝ) = _
  rw [show (Rat.ofScientific 1 true 300 : ℚ) = (1 : ℚ) / (10 : ℚ) ^ (300 : ℕ) by
    unfold Rat.ofScientific
    simp only [↓reduceIte, Nat.cast_one]
    rw [show Rat.normalize 1 (10 ^ 300) (by positivity) = mkRat 1 (10 ^ 300) from rfl]
    simp only [Rat.mkRat_eq_div, Int.cast_one, Nat.cast_pow, Nat.cast_ofNat]]
  push_cast
  rfl

end NSOrbit.Rnd204Main

namespace NSOrbit

theorem rnd_204 : RND_204 := by
  intro M L v hv hfin
  cases v with
  | posInf => simp [Float64Val.IsFin] at hv
  | negInf => simp [Float64Val.IsFin] at hv
  | nan => simp [Float64Val.IsFin] at hv
  | finite vv hvv =>

    have hinv300_le : (1 : ℝ) / (10 : ℝ) ^ (300 : ℕ) ≤ 1 / 2 := by
      rw [one_div, one_div]
      exact inv_anti₀ (by norm_num) Rnd204Main.two_le_ten_pow300
    have hc_b := Rnd204Main.rn_val_bounds_small M (by positivity : (0 : ℝ) ≤ 1 / 10 ^ 12)
      Rnd204Main.two_pow_neg1022_le_inv_pow12 (by norm_num)
    have he0_b := Rnd204Main.rn_val_bounds_small M (by positivity : (0 : ℝ) ≤ 1 / 10 ^ 300)
      Rnd204Main.two_pow_neg1022_le_inv_pow300 hinv300_le
    set cVal : Float64Val := toFloat M (1 / 10 ^ 12)
    set e0Val : Float64Val := toFloat M (1 / 10 ^ 300)
    set cv : ℝ := cVal.val
    set e0v : ℝ := e0Val.val
    have hc_fin : ∃ hc, cVal = .finite cv hc := by
      cases h : cVal with
      | finite x hx =>
        have hxeq : cv = x := by simp [cv, h, Float64Val.val]
        exact ⟨hxeq.symm ▸ hx, by simp [hxeq]⟩
      | posInf => simp [h, Float64Val.IsFin] at hc_b
      | negInf => simp [h, Float64Val.IsFin] at hc_b
      | nan => simp [h, Float64Val.IsFin] at hc_b
    have he0_fin : ∃ he0, e0Val = .finite e0v he0 := by
      cases h : e0Val with
      | finite x hx =>
        have hxeq : e0v = x := by simp [e0v, h, Float64Val.val]
        exact ⟨hxeq.symm ▸ hx, by simp [hxeq]⟩
      | posInf => simp [h, Float64Val.IsFin] at he0_b
      | negInf => simp [h, Float64Val.IsFin] at he0_b
      | nan => simp [h, Float64Val.IsFin] at he0_b
    rcases hc_fin with ⟨hc, hc_eq⟩
    rcases he0_fin with ⟨he0, he0_eq⟩
    have hu_pos : (0 : ℝ) < u := by unfold u; positivity
    have hu_le : u ≤ 1 / 10 ^ 15 := by unfold u; norm_num
    have hc_lo : 9007 * u ≤ cv := by
      have h1 := (abs_le.mp hc_b.2).1
      have h2 : (9007 : ℝ) * u ≤ (1 / 10 ^ 12 : ℝ) * (1 - u) := by
        unfold u; norm_num
      linarith
    have hc_hi : cv ≤ 9008 * u := by
      have h1 := (abs_le.mp hc_b.2).2
      have h2 : (1 / 10 ^ 12 : ℝ) * (1 + u) ≤ 9008 * u := by
        unfold u; norm_num
      linarith
    have hc_pos : 0 < cv := by nlinarith
    have he0_lo : (1 / 10 ^ 300 : ℝ) * (1 - u) ≤ e0v := by
      have h1 := (abs_le.mp he0_b.2).1
      linarith
    have he0_pos : 0 < e0v := by
      have hinv : (0 : ℝ) < 1 / 10 ^ 300 := by positivity
      nlinarith
    have h4eta : 4 * etaMin ≤ e0v * (1 - 2 * u) := by
      have h8 := Rnd204Main.eight_etaMin_le_inv_pow300
      have h1 : (1 - u) * (1 - 2 * u) ≥ 1 / 2 := by nlinarith
      nlinarith
    have hvv_abs : IsFloat64 |vv| := Rnd204Main.isFloat64_abs hvv

    have heval_eq : (raiseUp (.held (.finite vv hvv))).eval M L =
        M.add_rn (M.add_rn (.finite vv hvv) (M.mul_rn cVal (.finite |vv| hvv_abs))) e0Val := by
      unfold raiseUp
      rw [Rnd204Main.lit_1e12, Rnd204Main.lit_1e300]
      simp [FloatExpr.eval, Float64Val.abs, cVal, e0Val]

    set tVal : Float64Val := M.mul_rn (.finite cv hc) (.finite |vv| hvv_abs)
    have ht_eq : tVal = roundRNVal M.rn M.rn_mem (cv * |vv|) := by
      simp [tVal, M.mul_rn_eq, ieeeMul]
    rw [heval_eq, hc_eq, he0_eq] at hfin
    have ht_fin : ∃ tv ht, tVal = .finite tv ht := by
      change (M.add_rn (M.add_rn (.finite vv hvv) tVal) (.finite e0v he0)).IsFin at hfin
      rw [ht_eq] at hfin ⊢
      unfold roundRNVal at hfin ⊢
      by_cases h : |M.rn (cv * |vv|)| ≤ omegaMax
      · exact ⟨M.rn (cv * |vv|), ⟨M.rn_mem _, h⟩, by simp [h]⟩
      · exfalso
        have hpos : 0 < cv * |vv| := by
          by_contra hnp
          have h0 : cv * |vv| = 0 := le_antisymm (not_lt.mp hnp) (by positivity)
          rw [h0, Rnd204Main.rn_zero M, abs_zero] at h
          exact h (le_trans (by norm_num) Rnd204Main.omegaMax_ge_one)
        simp [h, hpos, M.add_rn_eq, ieeeAdd, Float64Val.IsFin] at hfin
    rcases ht_fin with ⟨tv, ht, ht_eq_fin⟩
    have htv_eq : tv = M.rn (cv * |vv|) := by
      rw [ht_eq] at ht_eq_fin
      unfold roundRNVal at ht_eq_fin
      split_ifs at ht_eq_fin
      injection ht_eq_fin with h; exact h.symm

    set xVal : Float64Val := M.add_rn (.finite vv hvv) (.finite tv ht)
    have hx_eq : xVal = roundRNVal M.rn M.rn_mem (vv + tv) := by
      simp [xVal, M.add_rn_eq, ieeeAdd]
    have hx_fin : ∃ xv hx, xVal = .finite xv hx := by
      change (M.add_rn (M.add_rn (.finite vv hvv) tVal) (.finite e0v he0)).IsFin at hfin
      rw [ht_eq_fin] at hfin
      change (M.add_rn xVal (.finite e0v he0)).IsFin at hfin
      rw [hx_eq] at hfin ⊢
      unfold roundRNVal at hfin ⊢
      by_cases h : |M.rn (vv + tv)| ≤ omegaMax
      · exact ⟨M.rn (vv + tv), ⟨M.rn_mem _, h⟩, by simp [h]⟩
      · exfalso
        split_ifs at hfin <;> simp [M.add_rn_eq, ieeeAdd, Float64Val.IsFin] at hfin
    rcases hx_fin with ⟨xv, hx, hx_eq_fin⟩
    have hxv_eq : xv = M.rn (vv + tv) := by
      rw [hx_eq] at hx_eq_fin
      unfold roundRNVal at hx_eq_fin
      split_ifs at hx_eq_fin
      injection hx_eq_fin with h; exact h.symm

    change (M.add_rn (M.add_rn (.finite vv hvv) tVal) (.finite e0v he0)).IsFin at hfin
    rw [ht_eq_fin] at hfin
    change (M.add_rn xVal (.finite e0v he0)).IsFin at hfin
    rw [hx_eq_fin] at hfin
    have hr_eq : M.add_rn (.finite xv hx) (.finite e0v he0) =
        roundRNVal M.rn M.rn_mem (xv + e0v) := by
      simp [M.add_rn_eq, ieeeAdd]
    have hr_num : (raiseUp (.held (.finite vv hvv))).num M L = M.rn (xv + e0v) := by
      unfold FloatExpr.num
      rw [heval_eq, hc_eq, he0_eq]
      change (M.add_rn (M.add_rn (.finite vv hvv) tVal) (.finite e0v he0)).val = _
      rw [ht_eq_fin]
      change (M.add_rn xVal (.finite e0v he0)).val = _
      rw [hx_eq_fin, hr_eq]
      rw [hr_eq] at hfin
      unfold roundRNVal at hfin ⊢
      split_ifs at hfin ⊢ <;> simp [Float64Val.IsFin, Float64Val.val] at hfin ⊢
    rw [hr_num]

    have hcv_nn : 0 ≤ cv * |vv| := by positivity
    have htv_nn : 0 ≤ tv := htv_eq ▸ Rnd204Main.rn_nonneg M hcv_nn
    have heta_nn : 0 ≤ etaMin := by unfold etaMin; positivity
    have ht_err : |tv - cv * (|vv|)| ≤ u * (cv * |vv|) + etaMin / 2 := by
      rw [htv_eq]
      have hmax := ((rnd_01 M).2.2.2.1 (cv * |vv|)).2
      rw [abs_of_nonneg hcv_nn] at hmax
      exact le_trans hmax (max_le (by linarith) (by nlinarith))
    have ht_lo : 9007 * u * |vv| * (1 - u) - etaMin / 2 ≤ tv := by
      have h1 := (abs_le.mp ht_err).1
      nlinarith
    have ht_hi : tv ≤ 9008 * u * |vv| * (1 + u) + etaMin / 2 := by
      have h1 := (abs_le.mp ht_err).2
      have hcv_hi : cv * |vv| ≤ 9008 * u * |vv| :=
        mul_le_mul_of_nonneg_right hc_hi (abs_nonneg vv)
      have h1u_nn : 0 ≤ 1 + u := by linarith
      calc tv ≤ cv * |vv| + u * (cv * |vv|) + etaMin / 2 := by linarith
        _ = (cv * |vv|) * (1 + u) + etaMin / 2 := by ring
        _ ≤ (9008 * u * |vv|) * (1 + u) + etaMin / 2 := by
            linarith [mul_le_mul_of_nonneg_right hcv_hi h1u_nn]

    have hx_err : |vv + tv - xv| ≤ u * |vv + tv| := by
      rw [hxv_eq]
      exact ((rnd_01 M).2.2.2.2 vv tv hvv.1 ht.1).2.2.1
    have hsum_x : |vv + tv - xv| ≤ u * (|vv| + tv) := by
      calc |vv + tv - xv| ≤ u * |vv + tv| := hx_err
        _ ≤ u * (|vv| + |tv|) := mul_le_mul_of_nonneg_left (abs_add_le vv tv) hu_pos.le
        _ = u * (|vv| + tv) := by rw [abs_of_nonneg htv_nn]
    have hx_lo : vv + 9005 * u * |vv| - etaMin ≤ xv := by
      have h1 := (abs_le.mp hsum_x).2
      nlinarith
    have hx_abs : |xv| ≤ (101 / 100 : ℝ) * |vv| + etaMin := by
      have h1 := (abs_le.mp hsum_x).1
      have h2 := (abs_le.mp hsum_x).2
      have h3 : |xv| ≤ |vv + tv| + |vv + tv - xv| := by
        have := abs_sub_le xv (vv + tv) 0
        rw [sub_zero, sub_zero, abs_sub_comm] at this
        linarith
      have h4 : |vv + tv| ≤ |vv| + tv := by
        simpa [abs_of_nonneg htv_nn] using abs_add_le vv tv
      have h5 : |vv + tv - xv| ≤ u * (|vv| + tv) := hsum_x
      have h6 : |xv| ≤ (1 + u) * (|vv| + tv) := by linarith
      have h7 : (1 + u) * (9008 * u * (1 + u) + 1) ≤ 101 / 100 := by unfold u; norm_num
      have h8 : (1 + u) * (etaMin / 2) ≤ etaMin := by nlinarith
      calc |xv| ≤ (1 + u) * (|vv| + tv) := h6
        _ ≤ (1 + u) * (|vv| + (9008 * u * |vv| * (1 + u) + etaMin / 2)) := by
            exact mul_le_mul_of_nonneg_left (by linarith [ht_hi]) (by linarith)
        _ = (1 + u) * (9008 * u * (1 + u) + 1) * |vv| + (1 + u) * (etaMin / 2) := by ring
        _ ≤ (101 / 100 : ℝ) * |vv| + etaMin := by
            exact add_le_add (mul_le_mul_of_nonneg_right h7 (abs_nonneg vv)) h8

    have hr_err : |xv + e0v - M.rn (xv + e0v)| ≤ u * |xv + e0v| :=
      ((rnd_01 M).2.2.2.2 xv e0v hx.1 he0.1).2.2.1
    have hsum_r : |xv + e0v - M.rn (xv + e0v)| ≤ u * (|xv| + e0v) := by
      calc |xv + e0v - M.rn (xv + e0v)| ≤ u * |xv + e0v| := hr_err
        _ ≤ u * (|xv| + |e0v|) := mul_le_mul_of_nonneg_left (abs_add_le xv e0v) hu_pos.le
        _ = u * (|xv| + e0v) := by rw [abs_of_pos he0_pos]
    have hr_lo : xv + e0v - u * (|xv| + e0v) ≤ M.rn (xv + e0v) := by
      linarith [(abs_le.mp hsum_r).2]
    change vv + 8990 * u * |vv| + e0v / 2 ≤ M.rn (xv + e0v)
    nlinarith

end NSOrbit
