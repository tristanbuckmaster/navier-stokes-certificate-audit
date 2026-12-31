import NSOrbit.Statements.Rnd6aA

open NSOrbit.Rnd3a NSOrbit.Rnd6a

namespace NSOrbit.LapRnd510Main

lemma sin_grid (n : ℕ) (hn : 0 < n) (t : ℤ)
    (h : Real.sin (Real.pi * (t : ℝ) / (2 * (n : ℝ))) ≠ 0) :
    (1 : ℝ) / n ≤ |Real.sin (Real.pi * (t : ℝ) / (2 * (n : ℝ)))| := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hpi := Real.pi_pos
  set q : ℤ := t / (2 * (n : ℤ)) with hq
  set r : ℤ := t % (2 * (n : ℤ)) with hr
  have hmod : (0 : ℤ) < 2 * (n : ℤ) := by omega
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (ne_of_gt hmod)
  have hr1 : r < 2 * (n : ℤ) := Int.emod_lt_of_pos _ hmod
  have htr : t = r + 2 * (n : ℤ) * q := by rw [hr, hq]; exact (Int.emod_add_mul_ediv t _).symm
  have harg : Real.pi * (t : ℝ) / (2 * (n : ℝ))
      = Real.pi * (r : ℝ) / (2 * (n : ℝ)) + (q : ℝ) * Real.pi := by
    have : (t : ℝ) = (r : ℝ) + 2 * (n : ℝ) * (q : ℝ) := by
      conv_lhs => rw [htr]
      push_cast; ring
    rw [this]
    field_simp
  have habs : |Real.sin (Real.pi * (t : ℝ) / (2 * (n : ℝ)))|
      = |Real.sin (Real.pi * (r : ℝ) / (2 * (n : ℝ)))| := by
    rw [harg, Real.sin_add_int_mul_pi, abs_mul, abs_neg_one_zpow, one_mul]
  rw [habs]
  have hrne : r ≠ 0 := by
    intro h0
    apply h
    have : |Real.sin (Real.pi * (t : ℝ) / (2 * (n : ℝ)))| = 0 := by
      rw [habs, h0]; simp
    exact abs_eq_zero.mp this
  have key : ∀ s : ℤ, 1 ≤ s → s ≤ (n : ℤ) →
      (1 : ℝ) / n ≤ Real.sin (Real.pi * (s : ℝ) / (2 * (n : ℝ))) := by
    intro s hs1 hs2
    have hs1r : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
    have hs2r : (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hs2
    have h0 : 0 ≤ Real.pi * (s : ℝ) / (2 * (n : ℝ)) :=
      div_nonneg (mul_nonneg hpi.le (by linarith)) (by linarith)
    have h1 : Real.pi * (s : ℝ) / (2 * (n : ℝ)) ≤ Real.pi / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith [mul_le_mul_of_nonneg_left hs2r hpi.le]
    refine le_trans ?_ (Real.mul_le_sin h0 h1)
    have e : 2 / Real.pi * (Real.pi * (s : ℝ) / (2 * (n : ℝ))) = (s : ℝ) / n := by
      field_simp
    rw [e]
    exact div_le_div_of_nonneg_right hs1r hnr.le
  refine le_trans ?_ (le_abs_self _)
  by_cases hrn : r ≤ (n : ℤ)
  · exact key r (by omega) hrn
  · have h2 := key (2 * (n : ℤ) - r) (by omega) (by omega)
    have e : Real.pi * ((2 * (n : ℤ) - r : ℤ) : ℝ) / (2 * (n : ℝ))
        = Real.pi - Real.pi * (r : ℝ) / (2 * (n : ℝ)) := by
      push_cast
      field_simp
    rwa [e, Real.sin_pi_sub] at h2

lemma cos_low (n k i : ℕ) (hn : 0 < n)
    (h : Real.cos (Real.pi * (k : ℝ) * (2 * (i : ℝ) + 1) / (2 * (n : ℝ))) ≠ 0) :
    (1 : ℝ) / n ≤ |Real.cos (Real.pi * (k : ℝ) * (2 * (i : ℝ) + 1) / (2 * (n : ℝ)))| := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  set t : ℤ := (k : ℤ) * (2 * (i : ℤ) + 1) - (n : ℤ) with ht
  have e : Real.pi * (k : ℝ) * (2 * (i : ℝ) + 1) / (2 * (n : ℝ))
      = Real.pi * (t : ℝ) / (2 * (n : ℝ)) + Real.pi / 2 := by
    rw [ht]; push_cast; field_simp; ring
  rw [e, Real.cos_add_pi_div_two] at h ⊢
  rw [abs_neg]
  exact sin_grid n hn t (neg_ne_zero.mp h)

lemma entry_low (n k i : ℕ) (hn : 0 < n) (hn' : n ≤ 100) (h : cosMatrixExact n k i ≠ 0) :
    (1 : ℝ) / 10000 ≤ |cosMatrixExact n k i| := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hn100 : (n : ℝ) ≤ 100 := by exact_mod_cast hn'
  unfold cosMatrixExact at h ⊢
  have hc := cos_low n k i hn (right_ne_zero_of_mul (left_ne_zero_of_mul h))
  have hw : (1 : ℝ) / n ≤ (if k = 0 then (1 : ℝ) / n else 2 / n) := by
    split_ifs
    · exact le_rfl
    · exact div_le_div_of_nonneg_right (by norm_num) hnr.le
  have h100 : (1 : ℝ) / 100 ≤ 1 / n := one_div_le_one_div_of_le hnr hn100
  have hw0 : (0 : ℝ) ≤ (if k = 0 then (1 : ℝ) / n else 2 / n) :=
    le_trans (by positivity) hw
  rw [abs_mul, abs_mul, abs_neg_one_pow, mul_one, abs_of_nonneg hw0]
  have := mul_le_mul (le_trans h100 hw) (le_trans h100 hc) (by norm_num) hw0
  refine le_trans (le_of_eq ?_) this
  norm_num

end NSOrbit.LapRnd510Main

namespace NSOrbit

open NSOrbit.LapRnd510Main

theorem rnd_510 : RND_510 := by
  intro M L n Mheld hOut hheld hballs
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have h12 : (1 : ℝ) ≤ 2 := by norm_num
  have hn : 0 < n := by have := hheld.1; omega
  have hn' : n ≤ 100 := hheld.2.1
  have hu0 : (0 : ℝ) < u := by unfold u; positivity
  have hu1 : u ≤ 1 / 1000 := by unfold u; norm_num
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (2 : ℝ) ^ (-288 : ℤ) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; exact zpow_pos (by norm_num) _
  have h280 : (2 : ℝ) ^ (-280 : ℤ) = 256 * a := by
    rw [ha, show (-280 : ℤ) = 8 + (-288) by norm_num, zpow_add₀ h2]
    norm_num
  have heta : etaMin ≤ a := by
    rw [ha]; unfold etaMin
    exact zpow_le_zpow_right₀ h12 (by norm_num)
  have h1022 : (2 : ℝ) ^ (-1022 : ℤ) ≤ a := by
    rw [ha]; exact zpow_le_zpow_right₀ h12 (by norm_num)
  have hsmall : a ≤ (2 : ℝ) ^ (-100 : ℤ) := by
    rw [ha]; exact zpow_le_zpow_right₀ h12 (by norm_num)
  have ha30 : a ≤ 1 / 10 ^ 30 := le_trans hsmall (by norm_num)
  have harb := hOut.out7_arb_flint.2.1
  refine ⟨fun k i => ?_, fun largest hl => ?_⟩
  · obtain ⟨ball, hr0, hr1, hball, hfl, hM⟩ := hballs k i
    rw [← ha] at hr1
    have hMv : Mheld k i = .finite (L.arbFloat ball.1) hfl := by
      rw [hM]
      unfold toFloat roundRNVal
      have h1 : M.rn (L.arbFloat ball.1) = L.arbFloat ball.1 := by
        have h := M.rn_nearest (L.arbFloat ball.1) (L.arbFloat ball.1) hfl.1
        rw [sub_self, abs_zero] at h
        have h0 := abs_nonpos_iff.mp h
        linarith
      have h3 : |M.rn (L.arbFloat ball.1)| ≤ omegaMax := by rw [h1]; exact hfl.2
      rw [dif_pos h3]
      simp only [h1]
    rw [hMv]
    refine ⟨trivial, ?_, ?_⟩
    · intro hz
      show |L.arbFloat ball.1| ≤ _
      rw [hz, zero_sub, abs_neg] at hball
      have hy : |ball.1| ≤ a := le_trans hball hr1
      have herr : |L.arbFloat ball.1 - ball.1| ≤ 2 * u * a + a := by
        have h2ua : 0 ≤ 2 * u * a := by positivity
        by_cases hc : (2 : ℝ) ^ (-1022 : ℤ) ≤ |ball.1|
        · have h := (harb ball.1).1 hc
          have h' := mul_le_mul_of_nonneg_left hy (show (0 : ℝ) ≤ 2 * u by positivity)
          linarith
        · have h := (harb ball.1).2 (not_le.mp hc)
          linarith
      have htri : |L.arbFloat ball.1| ≤ |ball.1| + |L.arbFloat ball.1 - ball.1| := by
        have := abs_add_le ball.1 (L.arbFloat ball.1 - ball.1)
        rwa [add_sub_cancel] at this
      have hua : u * a ≤ 1 / 1000 * a := mul_le_mul_of_nonneg_right hu1 ha0.le
      rw [h280]
      linarith
    · intro hnz
      show |L.arbFloat ball.1 - cosMatrixExact n k.val i.val| ≤ _
      have hlow := entry_low n k.val i.val hn hn' hnz
      set c := cosMatrixExact n k.val i.val
      have hd : |c - ball.1| ≤ a := le_trans hball hr1
      have hyc : |ball.1| ≤ |c| + a := by
        have := abs_add_le c (ball.1 - c)
        rw [add_sub_cancel, abs_sub_comm ball.1 c] at this
        linarith
      have hyl : |c| - a ≤ |ball.1| := by
        have := abs_add_le ball.1 (c - ball.1)
        rw [add_sub_cancel] at this
        linarith
      have hbig : (2 : ℝ) ^ (-1022 : ℤ) ≤ |ball.1| := by
        have : a ≤ |ball.1| := by linarith
        exact le_trans h1022 this
      have herr := (harb ball.1).1 hbig
      have herr' : |L.arbFloat ball.1 - ball.1| ≤ 2 * u * (|c| + a) :=
        le_trans herr (mul_le_mul_of_nonneg_left hyc (by positivity))
      have htri : |L.arbFloat ball.1 - c|
          ≤ |L.arbFloat ball.1 - ball.1| + |c - ball.1| := by
        have := abs_sub_le (L.arbFloat ball.1) ball.1 c
        rwa [abs_sub_comm ball.1 c] at this
      have hu53 : (1 : ℝ) / 10 ^ 16 ≤ u := by unfold u; norm_num
      have h1 : 20 * a ≤ u * |c| := by
        have h3 : (1 : ℝ) / 10 ^ 16 * (1 / 10000) ≤ u * |c| :=
          mul_le_mul hu53 hlow (by norm_num) hu0.le
        have h4 : 20 * a ≤ (1 : ℝ) / 10 ^ 16 * (1 / 10000) :=
          le_trans (mul_le_mul_of_nonneg_left ha30 (by norm_num)) (by norm_num)
        exact le_trans h4 h3
      have hua : u * a ≤ 1 / 1000 * a := mul_le_mul_of_nonneg_right hu1 ha0.le
      linarith
  · have h270 : (2 : ℝ) ^ (-270 : ℤ) = 262144 * a := by
      rw [ha, show (-270 : ℤ) = 18 + (-288) by norm_num, zpow_add₀ h2]
      norm_num
    constructor
    · refine mul_le_mul_of_nonneg_right ?_ hl
      rw [h280, h270]
      linarith
    · refine mul_le_mul_of_nonneg_right ?_ hl
      rw [h270]
      have hu53 : (1 : ℝ) / 10 ^ 16 ≤ u := by unfold u; norm_num
      have h4 : 262144 * a ≤ (1 : ℝ) / 10 * (1 / 10 ^ 16) :=
        le_trans (mul_le_mul_of_nonneg_left ha30 (by norm_num)) (by norm_num)
      linarith

end NSOrbit
