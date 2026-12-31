import Mathlib
import NSOrbit.Statements.ChebyshevSeries

open scoped ComplexConjugate

namespace NSOrbit.Est18Main

private lemma bernsteinA_pos {ρ : ℝ} (hρ : 1 < ρ) : 0 < bernsteinA ρ := by
  unfold bernsteinA
  have hρ_pos : 0 < ρ := by linarith
  have hinv_pos : 0 < ρ⁻¹ := inv_pos.mpr hρ_pos
  linarith

private lemma bernsteinB_pos {ρ : ℝ} (hρ : 1 < ρ) : 0 < bernsteinB ρ := by
  unfold bernsteinB
  have hρ_pos : 0 < ρ := by linarith
  have hinv_lt : ρ⁻¹ < ρ := by
    have h1 : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
    linarith
  linarith

private lemma ellipse_bounds {mid A B : ℝ} (hA : 0 < A) (hB : 0 < B) {z : ℂ}
    (hz : ((z.re - mid) / A) ^ 2 + (z.im / B) ^ 2 ≤ 1) :
    |z.re - mid| ≤ A ∧ |z.im| ≤ B := by
  have h1 : ((z.re - mid) / A) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (z.im / B)]
  have h2 : (z.im / B) ^ 2 ≤ 1 := by nlinarith [sq_nonneg ((z.re - mid) / A)]
  have h1' : |(z.re - mid) / A| ≤ 1 := (sq_le_one_iff_abs_le_one _).mp h1
  have h2' : |z.im / B| ≤ 1 := (sq_le_one_iff_abs_le_one _).mp h2
  rw [abs_div, abs_of_pos hA, div_le_one hA] at h1'
  rw [abs_div, abs_of_pos hB, div_le_one hB] at h2'
  exact ⟨h1', h2'⟩

private lemma radialDenom_factor (L0 r_c : ℝ) (hden : L0 ^ 2 + r_c ^ 2 ≠ 0) (t : ℂ) :
    radialDenom L0 r_c t =
      ((L0 ^ 2 + r_c ^ 2 : ℝ) : ℂ) * (t - radialPole L0 r_c) * (t - conj (radialPole L0 r_c)) := by
  have hd : ((L0 ^ 2 + r_c ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast hden
  unfold radialDenom radialPole
  have hc : conj ((((r_c ^ 2 : ℝ) : ℂ) + ((L0 * r_c : ℝ) : ℂ) * Complex.I) /
      ((L0 ^ 2 + r_c ^ 2 : ℝ) : ℂ)) =
      (((r_c ^ 2 : ℝ) : ℂ) - ((L0 * r_c : ℝ) : ℂ) * Complex.I) /
      ((L0 ^ 2 + r_c ^ 2 : ℝ) : ℂ) := by
    simp [map_div₀, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [hc]
  field_simp [hd]
  push_cast
  ring_nf
  simp [Complex.I_sq]

private lemma norm_radialDenom_ge {L0 r_c mid A B : ℝ}
    (hL0 : 0 < L0) (hrc : 0 < r_c) {t : ℂ}
    (hre : |t.re - mid| ≤ A) (him : |t.im| ≤ B) :
    (L0 ^ 2 + r_c ^ 2) * radialGapSq L0 r_c mid A B ≤ ‖radialDenom L0 r_c t‖ := by
  have hden_pos : 0 < L0 ^ 2 + r_c ^ 2 := by positivity
  set p := radialPole L0 r_c
  set gr := max (|p.re - mid| - A) 0
  set gi := max (p.im - B) 0
  have hgr_nn : 0 ≤ gr := le_max_right _ _
  have hgi_nn : 0 ≤ gi := le_max_right _ _
  have hre_p : gr ≤ |(t - p).re| := by
    apply max_le _ (abs_nonneg _)
    have htri : |p.re - mid| ≤ |p.re - t.re| + |t.re - mid| := by
      have := abs_sub_le p.re t.re mid
      linarith
    have hsym : |p.re - t.re| = |(t - p).re| := by
      rw [Complex.sub_re, abs_sub_comm]
    linarith
  have hre_cp : gr ≤ |(t - conj p).re| := by
    have : (t - conj p).re = (t - p).re := by simp
    rwa [this]
  have him_p : gi ≤ |(t - p).im| := by
    apply max_le _ (abs_nonneg _)
    have h1 : p.im - t.im ≤ |p.im - t.im| := le_abs_self _
    have h2 : t.im ≤ B := (abs_le.mp him).2
    have h3 : |p.im - t.im| = |(t - p).im| := by
      rw [Complex.sub_im, abs_sub_comm]
    linarith
  have him_cp : gi ≤ |(t - conj p).im| := by
    apply max_le _ (abs_nonneg _)
    have h1 : p.im + t.im ≤ |p.im + t.im| := le_abs_self _
    have h2 : -B ≤ t.im := (abs_le.mp him).1
    have h3 : |p.im + t.im| = |(t - conj p).im| := by
      simp [add_comm]
    linarith
  have hnorm_sq : ∀ w : ℂ, gr ≤ |w.re| → gi ≤ |w.im| → gr ^ 2 + gi ^ 2 ≤ ‖w‖ ^ 2 := by
    intro w hr hi
    have hw : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [hw]
    have h1 : gr ^ 2 ≤ w.re ^ 2 := by
      calc gr ^ 2 ≤ |w.re| ^ 2 := sq_le_sq' (by linarith) hr
        _ = w.re ^ 2 := sq_abs _
    have h2 : gi ^ 2 ≤ w.im ^ 2 := by
      calc gi ^ 2 ≤ |w.im| ^ 2 := sq_le_sq' (by linarith) hi
        _ = w.im ^ 2 := sq_abs _
    linarith
  have hgap_nn : 0 ≤ gr ^ 2 + gi ^ 2 := by positivity
  have htp_sq : gr ^ 2 + gi ^ 2 ≤ ‖t - p‖ ^ 2 := hnorm_sq (t - p) hre_p him_p
  have htcp_sq : gr ^ 2 + gi ^ 2 ≤ ‖t - conj p‖ ^ 2 := hnorm_sq (t - conj p) hre_cp him_cp
  have hsqrt_tp : Real.sqrt (gr ^ 2 + gi ^ 2) ≤ ‖t - p‖ :=
    (Real.sqrt_le_iff).mpr ⟨norm_nonneg _, htp_sq⟩
  have hsqrt_tcp : Real.sqrt (gr ^ 2 + gi ^ 2) ≤ ‖t - conj p‖ :=
    (Real.sqrt_le_iff).mpr ⟨norm_nonneg _, htcp_sq⟩
  have hprod : gr ^ 2 + gi ^ 2 ≤ ‖t - p‖ * ‖t - conj p‖ := by
    calc gr ^ 2 + gi ^ 2 = Real.sqrt (gr ^ 2 + gi ^ 2) * Real.sqrt (gr ^ 2 + gi ^ 2) :=
          (Real.mul_self_sqrt hgap_nn).symm
      _ ≤ ‖t - p‖ * ‖t - conj p‖ :=
          mul_le_mul hsqrt_tp hsqrt_tcp (Real.sqrt_nonneg _) (norm_nonneg _)
  rw [radialDenom_factor L0 r_c hden_pos.ne', norm_mul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hden_pos, mul_assoc]
  exact mul_le_mul_of_nonneg_left hprod hden_pos.le

private lemma norm_zpow_neg_le {w : ℂ} {c : ℝ} {k : ℕ}
    (h : k = 0 ∨ (0 < c ∧ c ≤ ‖w‖)) :
    ‖w ^ (-(k : ℤ))‖ ≤ c ^ (-(k : ℤ)) := by
  rcases h with rfl | ⟨hc, hcw⟩
  · simp
  · rw [norm_zpow, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (pow_pos hc k) (pow_le_pow_left₀ hc.le hcw k)

private lemma analyticAt_zpow_neg_comp {f : ℂ → ℂ} {z : ℂ} {k : ℕ}
    (hf : AnalyticAt ℂ f z) (hne : k = 0 ∨ f z ≠ 0) :
    AnalyticAt ℂ (fun w => (f w) ^ (-(k : ℤ))) z := by
  rcases hne with rfl | hfne
  · simp [analyticAt_const]
  · have : (fun w => (f w) ^ (-(k : ℤ))) = (fun w => ((f w) ^ k)⁻¹) := by
      ext w
      rw [zpow_neg, zpow_natCast]
    rw [this]
    exact (hf.pow k).inv (pow_ne_zero k hfne)

end NSOrbit.Est18Main

namespace NSOrbit

open NSOrbit.Est18Main

theorem est_18 : EST_18 := by
  constructor
  · intro a b L0 r_c ρ kt ks kd ha hab hb hL0 hrc hρ mid h A B E M hkt hks hkd
    have hA : 0 < A := by
      dsimp only [A, h]
      exact mul_pos (by linarith) (bernsteinA_pos hρ)
    have hB : 0 < B := by
      dsimp only [B, h]
      exact mul_pos (by linarith) (bernsteinB_pos hρ)
    have hden_pos : 0 < L0 ^ 2 + r_c ^ 2 := by positivity
    have hbounds : ∀ t ∈ E,
        (kt = 0 ∨ (0 < mid - A ∧ mid - A ≤ ‖t‖)) ∧
        (ks = 0 ∨ (0 < 1 - mid - A ∧ 1 - mid - A ≤ ‖1 - t‖)) ∧
        (kd = 0 ∨ (0 < (L0 ^ 2 + r_c ^ 2) * radialGapSq L0 r_c mid A B ∧
          (L0 ^ 2 + r_c ^ 2) * radialGapSq L0 r_c mid A B ≤ ‖radialDenom L0 r_c t‖)) := by
      intro t ht
      obtain ⟨hre, him⟩ := ellipse_bounds hA hB ht
      refine ⟨?_, ?_, ?_⟩
      · rcases hkt with rfl | hpos
        · exact Or.inl rfl
        · right
          refine ⟨hpos, ?_⟩
          calc mid - A ≤ t.re := by linarith [(abs_le.mp hre).1]
            _ ≤ |t.re| := le_abs_self _
            _ ≤ ‖t‖ := Complex.abs_re_le_norm t
      · rcases hks with rfl | hpos
        · exact Or.inl rfl
        · right
          refine ⟨hpos, ?_⟩
          calc 1 - mid - A ≤ (1 - t).re := by simp; linarith [(abs_le.mp hre).2]
            _ ≤ |(1 - t).re| := le_abs_self _
            _ ≤ ‖1 - t‖ := Complex.abs_re_le_norm (1 - t)
      · rcases hkd with rfl | hpos
        · exact Or.inl rfl
        · exact Or.inr ⟨mul_pos hden_pos hpos, norm_radialDenom_ge hL0 hrc hre him⟩
    constructor
    · let U : Set ℂ :=
        {t | (kt = 0 ∨ t ≠ 0) ∧ (ks = 0 ∨ 1 - t ≠ 0) ∧ (kd = 0 ∨ radialDenom L0 r_c t ≠ 0)}
      have hU1 : IsOpen {t : ℂ | kt = 0 ∨ t ≠ 0} := by
        rcases eq_or_ne kt 0 with rfl | hne
        · simp
        · simp only [hne, false_or]
          exact isOpen_ne (x := (0 : ℂ))
      have hU2 : IsOpen {t : ℂ | ks = 0 ∨ 1 - t ≠ 0} := by
        rcases eq_or_ne ks 0 with rfl | hne
        · simp
        · simp only [hne, false_or]
          exact isOpen_ne.preimage (continuous_const.sub continuous_id : Continuous fun t : ℂ => 1 - t)
      have hU3 : IsOpen {t : ℂ | kd = 0 ∨ radialDenom L0 r_c t ≠ 0} := by
        rcases eq_or_ne kd 0 with rfl | hne
        · simp
        · have hcont : Continuous (radialDenom L0 r_c) := by
            unfold radialDenom
            fun_prop
          simp only [hne, false_or]
          exact isOpen_ne.preimage hcont
      refine ⟨U, hU1.inter (hU2.inter hU3), ?_, ?_⟩
      · intro t ht
        obtain ⟨b1, b2, b3⟩ := hbounds t ht
        refine ⟨?_, ?_, ?_⟩
        · rcases b1 with rfl | ⟨hpos, hle⟩
          · exact Or.inl rfl
          · exact Or.inr (norm_pos_iff.mp (lt_of_lt_of_le hpos hle))
        · rcases b2 with rfl | ⟨hpos, hle⟩
          · exact Or.inl rfl
          · exact Or.inr (norm_pos_iff.mp (lt_of_lt_of_le hpos hle))
        · rcases b3 with rfl | ⟨hpos, hle⟩
          · exact Or.inl rfl
          · exact Or.inr (norm_pos_iff.mp (lt_of_lt_of_le hpos hle))
      · intro t ht
        obtain ⟨ht1, ht2, ht3⟩ := ht
        unfold radialWeight
        have ha1 : AnalyticAt ℂ (fun w : ℂ => w ^ (-(kt : ℤ))) t :=
          analyticAt_zpow_neg_comp analyticAt_id ht1
        have ha2 : AnalyticAt ℂ (fun w : ℂ => (1 - w) ^ (-(ks : ℤ))) t :=
          analyticAt_zpow_neg_comp (analyticAt_const.sub analyticAt_id) ht2
        have ha_d : AnalyticAt ℂ (radialDenom L0 r_c) t := by
          unfold radialDenom
          exact (analyticAt_const.mul (analyticAt_id.pow 2)).add
            (analyticAt_const.mul ((analyticAt_const.sub analyticAt_id).pow 2))
        have ha3 : AnalyticAt ℂ (fun w : ℂ => (radialDenom L0 r_c w) ^ (-(kd : ℤ))) t :=
          analyticAt_zpow_neg_comp ha_d ht3
        exact (ha1.mul ha2).mul ha3
    · intro t ht
      obtain ⟨b1, b2, b3⟩ := hbounds t ht
      unfold radialWeight
      rw [norm_mul, norm_mul]
      have h1 : ‖t ^ (-(kt : ℤ))‖ ≤ (mid - A) ^ (-(kt : ℤ)) := norm_zpow_neg_le b1
      have h2 : ‖(1 - t) ^ (-(ks : ℤ))‖ ≤ (1 - mid - A) ^ (-(ks : ℤ)) := norm_zpow_neg_le b2
      have h3 : ‖(radialDenom L0 r_c t) ^ (-(kd : ℤ))‖ ≤
          ((L0 ^ 2 + r_c ^ 2) * radialGapSq L0 r_c mid A B) ^ (-(kd : ℤ)) :=
        norm_zpow_neg_le b3
      have hM1_nn : 0 ≤ (mid - A) ^ (-(kt : ℤ)) := by
        rcases b1 with rfl | ⟨hp, _⟩
        · simp
        · exact zpow_nonneg hp.le _
      have hM2_nn : 0 ≤ (1 - mid - A) ^ (-(ks : ℤ)) := by
        rcases b2 with rfl | ⟨hp, _⟩
        · simp
        · exact zpow_nonneg hp.le _
      exact mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) hM1_nn) h3 (norm_nonneg _)
        (mul_nonneg hM1_nn hM2_nn)
  · intro a b ρ ky kv ha hab hb hρ mid h A B E M hky hkv
    have hA : 0 < A := by
      dsimp only [A, h]
      exact mul_pos (by linarith) (bernsteinA_pos hρ)
    have hB : 0 < B := by
      dsimp only [B, h]
      exact mul_pos (by linarith) (bernsteinB_pos hρ)
    have hbounds : ∀ x ∈ E,
        (ky = 0 ∨ (0 < 1 - mid - A ∧ 1 - mid - A ≤ ‖1 - x‖)) ∧
        (kv = 0 ∨ (0 < 1 + mid - A ∧ 1 + mid - A ≤ ‖1 + x‖)) := by
      intro x hx
      obtain ⟨hre, _⟩ := ellipse_bounds hA hB hx
      constructor
      · rcases hky with rfl | hpos
        · exact Or.inl rfl
        · right
          refine ⟨hpos, ?_⟩
          calc 1 - mid - A ≤ (1 - x).re := by simp; linarith [(abs_le.mp hre).2]
            _ ≤ |(1 - x).re| := le_abs_self _
            _ ≤ ‖1 - x‖ := Complex.abs_re_le_norm (1 - x)
      · rcases hkv with rfl | hpos
        · exact Or.inl rfl
        · right
          refine ⟨hpos, ?_⟩
          calc 1 + mid - A ≤ (1 + x).re := by simp; linarith [(abs_le.mp hre).1]
            _ ≤ |(1 + x).re| := le_abs_self _
            _ ≤ ‖1 + x‖ := Complex.abs_re_le_norm (1 + x)
    constructor
    · let U : Set ℂ := {x | (ky = 0 ∨ 1 - x ≠ 0) ∧ (kv = 0 ∨ 1 + x ≠ 0)}
      have hU1 : IsOpen {x : ℂ | ky = 0 ∨ 1 - x ≠ 0} := by
        rcases eq_or_ne ky 0 with rfl | hne
        · simp
        · simp only [hne, false_or]
          exact isOpen_ne.preimage (continuous_const.sub continuous_id : Continuous fun x : ℂ => 1 - x)
      have hU2 : IsOpen {x : ℂ | kv = 0 ∨ 1 + x ≠ 0} := by
        rcases eq_or_ne kv 0 with rfl | hne
        · simp
        · simp only [hne, false_or]
          exact isOpen_ne.preimage (continuous_const.add continuous_id : Continuous fun x : ℂ => 1 + x)
      refine ⟨U, hU1.inter hU2, ?_, ?_⟩
      · intro x hx
        obtain ⟨b1, b2⟩ := hbounds x hx
        constructor
        · rcases b1 with rfl | ⟨hpos, hle⟩
          · exact Or.inl rfl
          · exact Or.inr (norm_pos_iff.mp (lt_of_lt_of_le hpos hle))
        · rcases b2 with rfl | ⟨hpos, hle⟩
          · exact Or.inl rfl
          · exact Or.inr (norm_pos_iff.mp (lt_of_lt_of_le hpos hle))
      · intro x hx
        obtain ⟨hx1, hx2⟩ := hx
        unfold angularWeight
        exact (analyticAt_zpow_neg_comp (analyticAt_const.sub analyticAt_id) hx1).mul
          (analyticAt_zpow_neg_comp (analyticAt_const.add analyticAt_id) hx2)
    · intro x hx
      obtain ⟨b1, b2⟩ := hbounds x hx
      unfold angularWeight
      rw [norm_mul]
      have h1 : ‖(1 - x) ^ (-(ky : ℤ))‖ ≤ (1 - mid - A) ^ (-(ky : ℤ)) := norm_zpow_neg_le b1
      have h2 : ‖(1 + x) ^ (-(kv : ℤ))‖ ≤ (1 + mid - A) ^ (-(kv : ℤ)) := norm_zpow_neg_le b2
      have hM1_nn : 0 ≤ (1 - mid - A) ^ (-(ky : ℤ)) := by
        rcases b1 with rfl | ⟨hp, _⟩
        · simp
        · exact zpow_nonneg hp.le _
      exact mul_le_mul h1 h2 (norm_nonneg _) hM1_nn

end NSOrbit
