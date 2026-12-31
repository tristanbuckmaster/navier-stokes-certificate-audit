import Mathlib
import NSOrbit.Statements.RoundingProducts
import NSOrbit.Proofs.Rnd01Main

open NSOrbit

namespace NSOrbit.Rnd21Main

private lemma roundRNVal_eq_finite (M : ArithModel) {x : ℝ} (h : |M.rn x| ≤ omegaMax) :
    roundRNVal M.rn M.rn_mem x = .finite (M.rn x) ⟨M.rn_mem x, h⟩ := by
  unfold roundRNVal
  exact dif_pos h

private lemma onePassXnNat_bounds {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 4095) :
    14 ≤ onePassXnNat n ∧ onePassXnNat n < 2 ^ 24 := by
  unfold onePassXnNat
  have h1 : 1 * 2 ≤ n * (n + 1) := Nat.mul_le_mul hn1 (Nat.succ_le_succ hn1)
  have h2 : n * (n + 1) ≤ 4095 * 4096 := Nat.mul_le_mul hn2 (Nat.succ_le_succ hn2)
  have hd1 : 1 ≤ n * (n + 1) / 2 := by omega
  have hd2 : n * (n + 1) / 2 ≤ 4095 * 4096 / 2 := Nat.div_le_div_right h2
  omega

private lemma isFloat64_xn_mul_u2 {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 4095) :
    IsFloat64 ((onePassXnNat n : ℝ) * (2 : ℝ) ^ (-106 : ℤ)) := by
  have ⟨_, hlt⟩ := onePassXnNat_bounds hn1 hn2
  refine ⟨⟨(onePassXnNat n : ℤ), -106, ?_, by norm_num, by norm_num⟩, ?_⟩
  · rw [abs_of_nonneg (Nat.cast_nonneg _)]
    omega
  · rw [abs_of_nonneg (by positivity)]
    refine RoundingProductsAux.le_omegaMax_of_le_pow53 ?_
    have hX : (onePassXnNat n : ℝ) ≤ (2 : ℝ) ^ (24 : ℤ) := by
      rw [show (2 : ℝ) ^ (24 : ℤ) = ((2 ^ 24 : ℕ) : ℝ) by norm_num]
      exact_mod_cast hlt.le
    have hu2 : (2 : ℝ) ^ (-106 : ℤ) ≤ 1 := by norm_num
    calc (onePassXnNat n : ℝ) * (2 : ℝ) ^ (-106 : ℤ)
        ≤ (2 : ℝ) ^ (24 : ℤ) * 1 := mul_le_mul hX hu2 (by positivity) (by positivity)
      _ ≤ (2 : ℝ) ^ (53 : ℤ) := by norm_num

private lemma bernoulli_sub (k : ℕ) (t : ℝ) (ht1 : t ≤ 1) :
    1 - (k : ℝ) * t ≤ (1 - t) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc 1 - ((k + 1 : ℕ) : ℝ) * t
        = 1 - (k : ℝ) * t - t := by push_cast; ring
      _ ≤ (1 - (k : ℝ) * t) * (1 - t) := by
          have : 0 ≤ (k : ℝ) * t ^ 2 := by positivity
          nlinarith
      _ ≤ (1 - t) ^ k * (1 - t) :=
          mul_le_mul_of_nonneg_right ih (by linarith)
      _ = (1 - t) ^ (k + 1) := by ring

private lemma scalar_const_ineq (n : ℕ) (hn2 : n ≤ 4095) :
    (1 + (2 : ℝ) ^ (-40 : ℤ)) * (1 + u) ^ (n + 2) ≤
      (1 - u) ^ 2 * (1 + (2 : ℝ) ^ (-39 : ℤ)) := by
  have hu_pos : 0 ≤ u := by unfold u; positivity
  have hu_le_one : u ≤ 1 := by unfold u; norm_num
  have h1u_ge1 : (1 : ℝ) ≤ 1 + u := by linarith
  have hpow_mono : (1 + u) ^ (n + 2) ≤ (1 + u) ^ 4097 :=
    pow_le_pow_right₀ h1u_ge1 (by omega)
  have hbern : 1 - 4097 * u ≤ (1 - u) ^ 4097 := by
    have h := bernoulli_sub 4097 u hu_le_one
    simpa only [Nat.cast_ofNat] using h
  have h1m_pos : 0 < 1 - 4097 * u := by unfold u; norm_num
  have hprod_le_one : (1 + u) ^ 4097 * (1 - u) ^ 4097 ≤ 1 := by
    rw [← mul_pow]
    have hsq : (1 + u) * (1 - u) = 1 - u ^ 2 := by ring
    rw [hsq]
    have hbase0 : 0 ≤ 1 - u ^ 2 := by nlinarith only [hu_pos, hu_le_one]
    have hbase1 : 1 - u ^ 2 ≤ 1 := sub_le_self 1 (sq_nonneg u)
    exact pow_le_one₀ hbase0 hbase1
  have hpow_le : (1 + u) ^ 4097 ≤ 1 + 4098 * u := by
    have h1 : (1 + u) ^ 4097 * (1 - 4097 * u) ≤ 1 := by
      calc (1 + u) ^ 4097 * (1 - 4097 * u)
          ≤ (1 + u) ^ 4097 * (1 - u) ^ 4097 :=
            mul_le_mul_of_nonneg_left hbern (by positivity)
        _ ≤ 1 := hprod_le_one
    have h2 : (1 : ℝ) ≤ (1 + 4098 * u) * (1 - 4097 * u) := by
      unfold u; norm_num
    exact le_of_mul_le_mul_right (h1.trans h2) h1m_pos
  have hmain : (1 + (2 : ℝ) ^ (-40 : ℤ)) * (1 + 4098 * u) ≤
      (1 - u) ^ 2 * (1 + (2 : ℝ) ^ (-39 : ℤ)) := by
    unfold u; norm_num
  calc (1 + (2 : ℝ) ^ (-40 : ℤ)) * (1 + u) ^ (n + 2)
      ≤ (1 + (2 : ℝ) ^ (-40 : ℤ)) * (1 + u) ^ 4097 :=
        mul_le_mul_of_nonneg_left hpow_mono (by positivity)
    _ ≤ (1 + (2 : ℝ) ^ (-40 : ℤ)) * (1 + 4098 * u) :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)
    _ ≤ (1 - u) ^ 2 * (1 + (2 : ℝ) ^ (-39 : ℤ)) := hmain

private lemma one_add_2u_le_pow (n : ℕ) :
    1 + 2 * u ≤ (1 + u) ^ (n + 2) := by
  have hu_pos : 0 ≤ u := by unfold u; positivity
  have h2 : 1 + 2 * u ≤ (1 + u) ^ 2 := by nlinarith
  exact h2.trans (pow_le_pow_right₀ (by linarith) (by omega))

private lemma u_sq_eq : u ^ 2 = (2 : ℝ) ^ (-106 : ℤ) := by
  unfold u
  norm_num

end NSOrbit.Rnd21Main

namespace NSOrbit

theorem rnd_21 : RND_21 := by
  intro M n hn1 hn2 kap hkap hkap0 hkap_lt
  have hrnd := rnd_01 M
  have hrn_id := hrnd.1.2.2.1
  have hrn_rel := fun x => (hrnd.2.2.2.1 x).1
  set X : ℝ := (onePassXnNat n : ℝ)
  set p : ℝ := X * (2 : ℝ) ^ (-106 : ℤ)
  have ⟨hX_lo, hX_hi⟩ := Rnd21Main.onePassXnNat_bounds hn1 hn2
  have hp_fin : IsFloat64 p := Rnd21Main.isFloat64_xn_mul_u2 hn1 hn2
  have hX1 : (1 : ℝ) ≤ X := by
    have : (14 : ℝ) ≤ (onePassXnNat n : ℝ) := by exact_mod_cast hX_lo
    linarith
  have hp_ge_106 : (2 : ℝ) ^ (-106 : ℤ) ≤ p := by
    calc (2 : ℝ) ^ (-106 : ℤ) = (1 : ℝ) * (2 : ℝ) ^ (-106 : ℤ) := by ring
      _ ≤ X * (2 : ℝ) ^ (-106 : ℤ) := mul_le_mul_of_nonneg_right hX1 (by positivity)
  have h1022_le_107 : (2 : ℝ) ^ (-1022 : ℤ) ≤ (2 : ℝ) ^ (-107 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-1022 : ℤ) ≤ -107)
  have h107_le_106 : (2 : ℝ) ^ (-107 : ℤ) ≤ (2 : ℝ) ^ (-106 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-107 : ℤ) ≤ -106)
  have hp_lo : (2 : ℝ) ^ (-1022 : ℤ) ≤ p :=
    h1022_le_107.trans (h107_le_106.trans hp_ge_106)
  have hp_hi : p ≤ (2 : ℝ) ^ (-82 : ℤ) := by
    have hX24 : X ≤ (2 : ℝ) ^ (24 : ℤ) := by
      change (onePassXnNat n : ℝ) ≤ (2 : ℝ) ^ (24 : ℤ)
      rw [show (2 : ℝ) ^ (24 : ℤ) = ((2 ^ 24 : ℕ) : ℝ) by norm_num]
      exact_mod_cast hX_hi.le
    calc X * (2 : ℝ) ^ (-106 : ℤ)
        ≤ (2 : ℝ) ^ (24 : ℤ) * (2 : ℝ) ^ (-106 : ℤ) :=
          mul_le_mul_of_nonneg_right hX24 (by positivity)
      _ = (2 : ℝ) ^ (-82 : ℤ) := by norm_num
  have hp_pos : 0 < p := lt_of_lt_of_le (by positivity) hp_lo

  have hstep1 :
      M.mul_rn (.finite X (RoundingProductsAux.isFloat64_of_nat_lt_2_53 (onePassXnNat n)
        (RoundingProductsAux.onePassXnNat_lt n hn2))) float64Pow2Neg106 =
      .finite p hp_fin := by
    rw [M.mul_rn_eq]
    simp only [float64Pow2Neg106, ieeeMul]
    have heq : M.rn (X * (2 : ℝ) ^ (-106 : ℤ)) = p := hrn_id p hp_fin.1
    rw [Rnd21Main.roundRNVal_eq_finite M (by rw [heq]; exact hp_fin.2)]
    exact (Float64Val.finite.injEq _ _ _ _).mpr heq

  set s : ℝ := M.rn (p + kap)
  have hpk_lo : (2 : ℝ) ^ (-1022 : ℤ) ≤ p + kap := by linarith
  have hpk_pos : 0 < p + kap := by linarith
  have hpk_hi : p + kap ≤ (2 : ℝ) ^ (-59 : ℤ) := by
    have h1 : (2 : ℝ) ^ (-82 : ℤ) + (2 : ℝ) ^ (-60 : ℤ) ≤ (2 : ℝ) ^ (-59 : ℤ) := by norm_num
    linarith
  have hs_err : |s - (p + kap)| ≤ u * (p + kap) := by
    have h := hrn_rel (p + kap) (Or.inl (by rw [abs_of_pos hpk_pos]; exact hpk_lo))
    rwa [abs_of_pos hpk_pos] at h
  have hs_ge : (1 - u) * (p + kap) ≤ s := by
    have := (abs_le.mp hs_err).1; linarith
  have hs_le : s ≤ (1 + u) * (p + kap) := by
    have := (abs_le.mp hs_err).2; linarith
  have hs_lo : (2 : ℝ) ^ (-1022 : ℤ) ≤ s := by
    have h1 : (2 : ℝ) ^ (-107 : ℤ) ≤ (1 - u) * (2 : ℝ) ^ (-106 : ℤ) := by
      unfold u; norm_num
    have h2 : (1 - u) * (2 : ℝ) ^ (-106 : ℤ) ≤ (1 - u) * (p + kap) :=
      mul_le_mul_of_nonneg_left (by linarith) (by unfold u; norm_num)
    exact (h1022_le_107.trans (h1.trans h2)).trans hs_ge
  have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) hs_lo
  have hs_hi : s ≤ (2 : ℝ) ^ (-58 : ℤ) := by
    calc s ≤ (1 + u) * (p + kap) := hs_le
      _ ≤ (1 + u) * (2 : ℝ) ^ (-59 : ℤ) :=
          mul_le_mul_of_nonneg_left hpk_hi (by unfold u; norm_num)
      _ ≤ (2 : ℝ) ^ (-58 : ℤ) := by unfold u; norm_num
  have hs_omega : |s| ≤ omegaMax := by
    rw [abs_of_pos hs_pos]
    exact RoundingProductsAux.le_omegaMax_of_le_pow53 (hs_hi.trans (by norm_num))
  have hs_fin : IsFloat64 s := ⟨M.rn_mem (p + kap), hs_omega⟩
  have hstep2 : M.add_rn (.finite p hp_fin) (.finite kap hkap) = .finite s hs_fin := by
    rw [M.add_rn_eq]
    simp only [ieeeAdd]
    exact Rnd21Main.roundRNVal_eq_finite M hs_omega

  set c39 : ℝ := 1 + (2 : ℝ) ^ (-39 : ℤ)
  set cmv : ℝ := M.rn (s * c39)
  have hc39_lo : (1 : ℝ) ≤ c39 := by unfold c39; norm_num
  have hc39_hi : c39 ≤ 2 := by unfold c39; norm_num
  have hsc_lo : (2 : ℝ) ^ (-1022 : ℤ) ≤ s * c39 := by
    calc (2 : ℝ) ^ (-1022 : ℤ) = (2 : ℝ) ^ (-1022 : ℤ) * 1 := by ring
      _ ≤ s * c39 := mul_le_mul hs_lo hc39_lo (by norm_num) hs_pos.le
  have hsc_pos : 0 < s * c39 := lt_of_lt_of_le (by positivity) hsc_lo
  have hsc_err : |cmv - s * c39| ≤ u * (s * c39) := by
    have h := hrn_rel (s * c39) (Or.inl (by rw [abs_of_pos hsc_pos]; exact hsc_lo))
    rwa [abs_of_pos hsc_pos] at h
  have hcmv_ge : (1 - u) * (s * c39) ≤ cmv := by
    have := (abs_le.mp hsc_err).1; linarith
  have hcmv_le : cmv ≤ (1 + u) * (s * c39) := by
    have := (abs_le.mp hsc_err).2; linarith
  have hcmv_nonneg : 0 ≤ cmv := by
    calc (0 : ℝ) ≤ (1 - u) * (s * c39) :=
          mul_nonneg (by unfold u; norm_num) hsc_pos.le
      _ ≤ cmv := hcmv_ge
  have hcmv_omega : |cmv| ≤ omegaMax := by
    rw [abs_of_nonneg hcmv_nonneg]
    refine RoundingProductsAux.le_omegaMax_of_le_pow53 ?_
    calc cmv ≤ (1 + u) * (s * c39) := hcmv_le
      _ ≤ (1 + u) * ((2 : ℝ) ^ (-58 : ℤ) * 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hs_hi hc39_hi (by linarith) (by norm_num))
            (by unfold u; norm_num)
      _ ≤ (2 : ℝ) ^ (53 : ℤ) := by unfold u; norm_num
  have hcmv_fin : IsFloat64 cmv := ⟨M.rn_mem (s * c39), hcmv_omega⟩
  refine ⟨cmv, hcmv_fin, ?_, ?_⟩
  · unfold onePassConst
    simp only []
    rw [hstep1, hstep2, M.mul_rn_eq]
    simp only [float64OneAddPow2Neg39, ieeeMul]
    exact Rnd21Main.roundRNVal_eq_finite M hcmv_omega
  · have hlower : (1 - u) ^ 2 * c39 * (p + kap) ≤ cmv := by
      calc (1 - u) ^ 2 * c39 * (p + kap)
          = (1 - u) * (((1 - u) * (p + kap)) * c39) := by ring
        _ ≤ (1 - u) * (s * c39) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hs_ge (by linarith))
              (by unfold u; norm_num)
        _ ≤ cmv := hcmv_ge
    have hscalar := Rnd21Main.scalar_const_ineq n hn2
    have h12u := Rnd21Main.one_add_2u_le_pow n
    have hbound_lhs :
        (1 + u) ^ (n + 2) * X * u ^ 2 + (1 + 2 * u) * kap ≤
          (1 + u) ^ (n + 2) * (p + kap) := by
      rw [mul_assoc, show X * u ^ 2 = p by rw [Rnd21Main.u_sq_eq]]
      have : (1 + 2 * u) * kap ≤ (1 + u) ^ (n + 2) * kap :=
        mul_le_mul_of_nonneg_right h12u hkap0
      linarith
    calc (1 + (2 : ℝ) ^ (-40 : ℤ)) *
            ((1 + u) ^ (n + 2) * X * u ^ 2 + (1 + 2 * u) * kap)
        ≤ (1 + (2 : ℝ) ^ (-40 : ℤ)) * ((1 + u) ^ (n + 2) * (p + kap)) :=
          mul_le_mul_of_nonneg_left hbound_lhs (by positivity)
      _ = ((1 + (2 : ℝ) ^ (-40 : ℤ)) * (1 + u) ^ (n + 2)) * (p + kap) := by ring
      _ ≤ ((1 - u) ^ 2 * c39) * (p + kap) :=
          mul_le_mul_of_nonneg_right hscalar (by linarith)
      _ ≤ cmv := hlower

end NSOrbit
