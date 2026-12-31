import NSOrbit.Statements.ChebyshevSeries

open scoped BigOperators Real Topology
open Metric Filter Set Polynomial

namespace NSOrbit.Sup46aMain

noncomputable def joukowsky (z : ℂ) : ℂ := (z + z⁻¹) / 2

lemma joukowsky_inv (z : ℂ) : joukowsky z⁻¹ = joukowsky z := by
  simp [joukowsky, add_comm]

lemma joukowsky_re {z : ℂ} (hz : z ≠ 0) :
    (joukowsky z).re = bernsteinA ‖z‖ * (z.re / ‖z‖) := by
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hnorm_ne : ‖z‖ ≠ 0 := hnorm_pos.ne'
  have hsq : Complex.normSq z = ‖z‖ ^ 2 := Complex.normSq_eq_norm_sq z
  rw [joukowsky, bernsteinA, Complex.div_ofNat_re, Complex.add_re, Complex.inv_re, hsq]
  field_simp

lemma joukowsky_im {z : ℂ} (hz : z ≠ 0) :
    (joukowsky z).im = bernsteinB ‖z‖ * (z.im / ‖z‖) := by
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hnorm_ne : ‖z‖ ≠ 0 := hnorm_pos.ne'
  have hsq : Complex.normSq z = ‖z‖ ^ 2 := Complex.normSq_eq_norm_sq z
  rw [joukowsky, bernsteinB, Complex.div_ofNat_im, Complex.add_im, Complex.inv_im, hsq]
  field_simp
  ring

lemma bernsteinA_pos {ρ : ℝ} (hρ : 1 < ρ) : 0 < bernsteinA ρ := by
  rw [bernsteinA]
  have hρ0 : 0 < ρ := by linarith
  positivity

lemma bernsteinB_pos {ρ : ℝ} (hρ : 1 < ρ) : 0 < bernsteinB ρ := by
  rw [bernsteinB]
  have hρ0 : 0 < ρ := by linarith
  have hinv : ρ⁻¹ < ρ := by
    calc ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
      _ < ρ := hρ
  linarith

lemma joukowsky_mem_bernsteinRegion {ρ : ℝ} (hρ : 1 < ρ) {z : ℂ}
    (hlo : ρ⁻¹ ≤ ‖z‖) (hhi : ‖z‖ ≤ ρ) :
    joukowsky z ∈ bernsteinRegion ρ := by
  have hρ0 : 0 < ρ := by linarith
  have hr0 : 0 < ‖z‖ := lt_of_lt_of_le (inv_pos.mpr hρ0) hlo
  have hz : z ≠ 0 := norm_pos_iff.mp hr0
  have hApos : 0 < bernsteinA ρ := bernsteinA_pos hρ
  have hBpos : 0 < bernsteinB ρ := bernsteinB_pos hρ
  have hpr : 1 ≤ ρ * ‖z‖ := by
    calc (1 : ℝ) = ρ * ρ⁻¹ := (mul_inv_cancel₀ hρ0.ne').symm
      _ ≤ ρ * ‖z‖ := by gcongr
  have hAr_nonneg : 0 ≤ bernsteinA ‖z‖ := by
    rw [bernsteinA]; positivity
  have hAr_le : bernsteinA ‖z‖ ≤ bernsteinA ρ := by
    rw [bernsteinA, bernsteinA]
    have hdiff : (ρ + ρ⁻¹) / 2 - (‖z‖ + ‖z‖⁻¹) / 2 =
        (ρ - ‖z‖) * (ρ * ‖z‖ - 1) / (2 * ρ * ‖z‖) := by
      field_simp; ring
    have : 0 ≤ (ρ - ‖z‖) * (ρ * ‖z‖ - 1) / (2 * ρ * ‖z‖) := by
      apply div_nonneg <;> nlinarith
    linarith
  have hBr_le : bernsteinB ‖z‖ ≤ bernsteinB ρ := by
    rw [bernsteinB, bernsteinB]
    have hdiff : (ρ - ρ⁻¹) / 2 - (‖z‖ - ‖z‖⁻¹) / 2 =
        (ρ - ‖z‖) * (ρ * ‖z‖ + 1) / (2 * ρ * ‖z‖) := by
      field_simp; ring
    have : 0 ≤ (ρ - ‖z‖) * (ρ * ‖z‖ + 1) / (2 * ρ * ‖z‖) := by
      apply div_nonneg <;> nlinarith
    linarith
  have hBr_ge : -bernsteinB ρ ≤ bernsteinB ‖z‖ := by
    rw [bernsteinB, bernsteinB]
    have hsum : (ρ - ρ⁻¹) / 2 + (‖z‖ - ‖z‖⁻¹) / 2 =
        (ρ * ‖z‖ - 1) * (ρ + ‖z‖) / (2 * ρ * ‖z‖) := by
      field_simp; ring
    have : 0 ≤ (ρ * ‖z‖ - 1) * (ρ + ‖z‖) / (2 * ρ * ‖z‖) := by
      apply div_nonneg <;> nlinarith
    linarith
  have hA_ratio : (bernsteinA ‖z‖ / bernsteinA ρ) ^ 2 ≤ 1 := by
    rw [div_pow, div_le_one (sq_pos_of_pos hApos)]
    nlinarith
  have hB_ratio : (bernsteinB ‖z‖ / bernsteinB ρ) ^ 2 ≤ 1 := by
    rw [div_pow, div_le_one (sq_pos_of_pos hBpos)]
    nlinarith
  have hunit : (z.re / ‖z‖) ^ 2 + (z.im / ‖z‖) ^ 2 = 1 := by
    have hsq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
      have := Complex.normSq_eq_norm_sq z
      rw [Complex.normSq_apply] at this
      linarith
    rw [div_pow, div_pow, ← add_div, hsq, div_self (sq_pos_of_pos hr0).ne']
  simp only [bernsteinRegion, Set.mem_ofPred_eq, joukowsky_re hz, joukowsky_im hz]
  have h1 : (bernsteinA ‖z‖ * (z.re / ‖z‖) / bernsteinA ρ) ^ 2 =
      (bernsteinA ‖z‖ / bernsteinA ρ) ^ 2 * (z.re / ‖z‖) ^ 2 := by ring
  have h2 : (bernsteinB ‖z‖ * (z.im / ‖z‖) / bernsteinB ρ) ^ 2 =
      (bernsteinB ‖z‖ / bernsteinB ρ) ^ 2 * (z.im / ‖z‖) ^ 2 := by ring
  rw [h1, h2]
  nlinarith [sq_nonneg (z.re / ‖z‖), sq_nonneg (z.im / ‖z‖)]

lemma joukowsky_mem_bernsteinEllipse {ρ : ℝ} (hρ : 1 < ρ) {z : ℂ} (hz_norm : ‖z‖ = ρ) :
    joukowsky z ∈ bernsteinEllipse ρ := by
  have hρ0 : 0 < ρ := by linarith
  have hz : z ≠ 0 := by
    intro h; simp [h] at hz_norm; linarith
  have hA_ne : bernsteinA ρ ≠ 0 := (bernsteinA_pos hρ).ne'
  have hB_ne : bernsteinB ρ ≠ 0 := (bernsteinB_pos hρ).ne'
  simp only [bernsteinEllipse, Set.mem_ofPred_eq, joukowsky_re hz, joukowsky_im hz, hz_norm]
  rw [mul_div_cancel_left₀ _ hA_ne, mul_div_cancel_left₀ _ hB_ne]
  have hsq : z.re ^ 2 + z.im ^ 2 = ρ ^ 2 := by
    have := Complex.normSq_eq_norm_sq z
    rw [Complex.normSq_apply, hz_norm] at this
    linarith
  rw [div_pow, div_pow, ← add_div, hsq, div_self (sq_pos_of_pos hρ0).ne']

lemma joukowsky_exp_mul_I (θ : ℝ) :
    joukowsky (Complex.exp ((θ : ℂ) * Complex.I)) = (Real.cos θ : ℂ) := by
  rw [joukowsky, ← Complex.exp_neg, Complex.ofReal_cos, Complex.cos, neg_mul]

lemma differentiableOn_joukowsky : DifferentiableOn ℂ joukowsky {z : ℂ | z ≠ 0} := by
  intro z hz
  exact (((differentiableAt_id.add (differentiableAt_inv hz)).div_const 2)).differentiableWithinAt

lemma analyticOnNhd_joukowsky : AnalyticOnNhd ℂ joukowsky {z : ℂ | z ≠ 0} :=
  differentiableOn_joukowsky.analyticOnNhd isOpen_ne

section Main

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

noncomputable def laurentCoeff (ρ : ℝ) (f : ℂ → E) (k : ℤ) : E :=
  (2 * Real.pi * Complex.I : ℂ)⁻¹ •
    ∮ z in C(0, ρ), z ^ (-k - 1) • f (joukowsky z)

omit [CompleteSpace E] in
lemma chebCoeff_zero (ρ : ℝ) (f : ℂ → E) :
    chebCoeff ρ f 0 = laurentCoeff ρ f 0 := by
  simp [chebCoeff, laurentCoeff, joukowsky]

omit [CompleteSpace E] in
lemma chebCoeff_pos (ρ : ℝ) (f : ℂ → E) {k : ℕ} (hk : 1 ≤ k) :
    chebCoeff ρ f k = (2 : ℂ) • laurentCoeff ρ f (k : ℤ) := by
  have hk0 : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk
  simp [chebCoeff, laurentCoeff, joukowsky, hk0, div_eq_mul_inv, mul_smul]

omit [CompleteSpace E] in
lemma norm_laurentCoeff_le {ρ M : ℝ} {f : ℂ → E}
    (hρ : 1 < ρ)
    (hb : ∀ z ∈ bernsteinEllipse ρ, ‖f z‖ ≤ M) (k : ℤ) :
    ‖laurentCoeff ρ f k‖ ≤ M * ρ ^ (-k) := by
  have hρ0 : 0 < ρ := by linarith
  have htwo_pi_pos : 0 < 2 * Real.pi := by positivity
  have hint_le : ‖∮ z in C(0, ρ), z ^ (-k - 1) • f (joukowsky z)‖ ≤
      2 * Real.pi * ρ * (ρ ^ (-k - 1) * M) := by
    apply circleIntegral.norm_integral_le_of_norm_le_const hρ0.le
    intro z hz
    have hzn : ‖z‖ = ρ := by simpa [mem_sphere_zero_iff_norm] using hz
    rw [norm_smul, norm_zpow, hzn]
    gcongr
    exact hb _ (joukowsky_mem_bernsteinEllipse hρ hzn)
  rw [laurentCoeff, norm_smul, norm_inv]
  have hnorm_2piI : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
    simp [abs_of_pos Real.pi_pos]
  rw [hnorm_2piI]
  calc (2 * Real.pi)⁻¹ * ‖∮ z in C(0, ρ), z ^ (-k - 1) • f (joukowsky z)‖
      ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * ρ * (ρ ^ (-k - 1) * M)) := by gcongr
    _ = M * (ρ * ρ ^ (-k - 1)) := by field_simp
    _ = M * ρ ^ (-k) := by
        congr 1
        rw [← zpow_one_add₀ hρ0.ne']
        congr 1
        ring

omit [CompleteSpace E] in
lemma laurentCoeff_eq_inner_circle {ρ : ℝ} {U : Set ℂ} {f : ℂ → E}
    (hρ : 1 < ρ) (hU : IsOpen U) (hsub : bernsteinRegion ρ ⊆ U)
    (hf : AnalyticOnNhd ℂ f U) (k : ℤ) :
    ∮ z in C(0, ρ), z ^ (-k - 1) • f (joukowsky z) =
      ∮ z in C(0, ρ⁻¹), z ^ (-k - 1) • f (joukowsky z) := by
  have hρ0 : 0 < ρ := by linarith
  have hinv_pos : 0 < ρ⁻¹ := inv_pos.mpr hρ0
  have hle : ρ⁻¹ ≤ ρ := by
    calc ρ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hρ.le
      _ ≤ ρ := hρ.le
  let V : Set ℂ := {z : ℂ | z ≠ 0} ∩ joukowsky ⁻¹' U
  have hV_open : IsOpen V :=
    differentiableOn_joukowsky.continuousOn.isOpen_inter_preimage isOpen_ne hU
  have hF_diff : DifferentiableOn ℂ (fun z => f (joukowsky z)) V :=
    hf.differentiableOn.comp (differentiableOn_joukowsky.mono (fun _ hz => hz.1)) (fun _ hz => hz.2)
  have h_diff : DifferentiableOn ℂ (fun z => z ^ (-k - 1) • f (joukowsky z)) V := by
    intro z hz
    exact ((differentiableAt_zpow.mpr (Or.inl hz.1)).smul
      (hF_diff.differentiableAt (hV_open.mem_nhds hz))).differentiableWithinAt
  have hann_sub : closedBall (0 : ℂ) ρ \ ball (0 : ℂ) ρ⁻¹ ⊆ V := by
    intro z hz
    have hhi : ‖z‖ ≤ ρ := by simpa [mem_closedBall_zero_iff] using hz.1
    have hlo : ρ⁻¹ ≤ ‖z‖ := by simpa [mem_ball_zero_iff] using hz.2
    have hne : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hinv_pos hlo)
    exact ⟨hne, hsub (joukowsky_mem_bernsteinRegion hρ hlo hhi)⟩
  exact Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
    hinv_pos hle countable_empty (h_diff.continuousOn.mono hann_sub)
    (fun z hz => h_diff.differentiableAt (hV_open.mem_nhds (hann_sub
      ⟨ball_subset_closedBall hz.1.1, fun h => hz.1.2 (ball_subset_closedBall h)⟩)))

omit [CompleteSpace E] in
lemma laurentCoeff_neg {ρ : ℝ} {U : Set ℂ} {f : ℂ → E}
    (hρ : 1 < ρ) (hU : IsOpen U) (hsub : bernsteinRegion ρ ⊆ U)
    (hf : AnalyticOnNhd ℂ f U) (k : ℤ) :
    laurentCoeff ρ f (-k) = laurentCoeff ρ f k := by
  have hρ0 : 0 < ρ := by linarith
  rw [laurentCoeff, laurentCoeff, laurentCoeff_eq_inner_circle hρ hU hsub hf k]
  congr 1
  simp only [circleIntegral, neg_neg]
  have hcomp : ∀ θ : ℝ,
      deriv (circleMap 0 ρ⁻¹) (2 * Real.pi - θ) •
        (circleMap 0 ρ⁻¹ (2 * Real.pi - θ)) ^ (-k - 1) •
        f (joukowsky (circleMap 0 ρ⁻¹ (2 * Real.pi - θ))) =
      deriv (circleMap 0 ρ) θ •
        (circleMap 0 ρ θ) ^ (k - 1) •
        f (joukowsky (circleMap 0 ρ θ)) := by
    intro θ
    have hmap : circleMap 0 ρ⁻¹ (2 * Real.pi - θ) = (circleMap 0 ρ θ)⁻¹ := by
      simp only [circleMap, zero_add]
      push_cast
      rw [show (2 * (Real.pi : ℂ) - (θ : ℂ)) * Complex.I =
          (2 * Real.pi * Complex.I) + -((θ : ℂ) * Complex.I) by ring,
          Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul,
          mul_inv, Complex.exp_neg]
    rw [deriv_circleMap, deriv_circleMap, hmap]
    rw [joukowsky_inv, smul_smul, smul_smul]
    congr 1
    have hne : circleMap 0 ρ θ ≠ 0 := circleMap_ne_center hρ0.ne'
    calc (circleMap 0 ρ θ)⁻¹ * Complex.I * ((circleMap 0 ρ θ)⁻¹) ^ (-k - 1)
        = Complex.I * ((circleMap 0 ρ θ)⁻¹ * ((circleMap 0 ρ θ)⁻¹) ^ (-k - 1)) := by ring
      _ = Complex.I * (circleMap 0 ρ θ) ^ k := by
            congr 1
            rw [inv_zpow, ← zpow_neg, show -(-k - 1) = k + 1 by ring,
              ← zpow_neg_one, ← zpow_add₀ hne]
            congr 1; ring
      _ = circleMap 0 ρ θ * Complex.I * (circleMap 0 ρ θ) ^ (k - 1) := by
            rw [show circleMap 0 ρ θ * Complex.I * (circleMap 0 ρ θ) ^ (k - 1) =
              Complex.I * (circleMap 0 ρ θ * (circleMap 0 ρ θ) ^ (k - 1)) by ring,
              ← zpow_one_add₀ hne]
            congr 2; ring
  have hsub_eq := intervalIntegral.integral_comp_sub_left
    (fun θ => deriv (circleMap 0 ρ⁻¹) θ •
      (circleMap 0 ρ⁻¹ θ) ^ (-k - 1) •
      f (joukowsky (circleMap 0 ρ⁻¹ θ)))
    (2 * Real.pi) (a := 0) (b := 2 * Real.pi)
  simp only [sub_self, sub_zero] at hsub_eq
  rw [← hsub_eq]
  exact intervalIntegral.integral_congr (fun θ _ => (hcomp θ).symm)

lemma circleIntegral_sub_inv_outer {ρ : ℝ} {w : ℂ} (hρ : 1 < ρ) (hw : ‖w‖ = 1) :
    ∮ z in C(0, ρ), (z - w)⁻¹ = 2 * Real.pi * Complex.I := by
  exact circleIntegral.integral_sub_inv_of_mem_ball (by simpa [mem_ball_zero_iff, hw] using hρ)

lemma circleIntegral_sub_inv_inner {ρ : ℝ} {w : ℂ} (hρ : 1 < ρ) (hw : ‖w‖ = 1) :
    ∮ z in C(0, ρ⁻¹), (z - w)⁻¹ = 0 := by
  have hρ0 : 0 < ρ := by linarith
  have hinv_lt : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  have hd : DifferentiableOn ℂ (fun z : ℂ => (z - w)⁻¹) (closedBall 0 ρ⁻¹) := by
    intro z hz
    have hzn : ‖z‖ ≤ ρ⁻¹ := by simpa [mem_closedBall_zero_iff] using hz
    have hne : z - w ≠ 0 := by
      intro h
      have hzw : z = w := sub_eq_zero.mp h
      rw [hzw, hw] at hzn
      linarith
    exact ((differentiableAt_id.sub_const w).inv hne).differentiableWithinAt
  exact Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable
    (inv_nonneg.mpr hρ0.le) countable_empty hd.continuousOn
    (fun z hz => hd.differentiableAt (closedBall_mem_nhds_of_mem hz.1))

lemma cauchy_annulus_formula {ρ : ℝ} {U : Set ℂ} {f : ℂ → E} {w : ℂ}
    (hρ : 1 < ρ) (hU : IsOpen U) (hsub : bernsteinRegion ρ ⊆ U)
    (hf : AnalyticOnNhd ℂ f U) (hw : ‖w‖ = 1) :
    (2 * Real.pi * Complex.I : ℂ)⁻¹ • (∮ z in C(0, ρ), (z - w)⁻¹ • f (joukowsky z)) -
      (2 * Real.pi * Complex.I : ℂ)⁻¹ • (∮ z in C(0, ρ⁻¹), (z - w)⁻¹ • f (joukowsky z)) =
      f (joukowsky w) := by
  have hρ0 : 0 < ρ := by linarith
  have hinv_pos : 0 < ρ⁻¹ := inv_pos.mpr hρ0
  have hinv_lt : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  let V : Set ℂ := {z : ℂ | z ≠ 0} ∩ joukowsky ⁻¹' U
  let F : ℂ → E := fun z => f (joukowsky z)
  have hV_open : IsOpen V :=
    differentiableOn_joukowsky.continuousOn.isOpen_inter_preimage isOpen_ne hU
  have hF_diff : DifferentiableOn ℂ F V :=
    hf.differentiableOn.comp (differentiableOn_joukowsky.mono (fun _ hz => hz.1)) (fun _ hz => hz.2)
  have hwV : w ∈ V :=
    ⟨by intro h; simp [h] at hw, hsub (joukowsky_mem_bernsteinRegion hρ (by rw [hw]; linarith) (by rw [hw]; linarith))⟩
  have hd_diff : DifferentiableOn ℂ (dslope F w) V :=
    (Complex.differentiableOn_dslope (hV_open.mem_nhds hwV)).mpr hF_diff
  have hann_sub : closedBall (0 : ℂ) ρ \ ball (0 : ℂ) ρ⁻¹ ⊆ V := by
    intro z hz
    have hhi : ‖z‖ ≤ ρ := by simpa [mem_closedBall_zero_iff] using hz.1
    have hlo : ρ⁻¹ ≤ ‖z‖ := by simpa [mem_ball_zero_iff] using hz.2
    have hne : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hinv_pos hlo)
    exact ⟨hne, hsub (joukowsky_mem_bernsteinRegion hρ hlo hhi)⟩
  have hd_eq : ∮ z in C(0, ρ), dslope F w z = ∮ z in C(0, ρ⁻¹), dslope F w z :=
    Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
      hinv_pos (hinv_lt.le.trans hρ.le) countable_empty (hd_diff.continuousOn.mono hann_sub)
      (fun z hz => hd_diff.differentiableAt (hV_open.mem_nhds (hann_sub
        ⟨ball_subset_closedBall hz.1.1, fun h => hz.1.2 (ball_subset_closedBall h)⟩)))
  have hsplit : ∀ r : ℝ, 0 < r → r ≠ 1 → (sphere (0 : ℂ) r ⊆ V) →
      ∮ z in C(0, r), dslope F w z =
        (∮ z in C(0, r), (z - w)⁻¹ • F z) - (∮ z in C(0, r), (z - w)⁻¹) • F w := by
    intro r hr hr1 hsr
    have hne_w : ∀ z ∈ sphere (0 : ℂ) r, z ≠ w := by
      intro z hz hzw
      rw [hzw, mem_sphere_zero_iff_norm, hw] at hz
      exact hr1 hz.symm
    have hcongr : ∮ z in C(0, r), dslope F w z =
        ∮ z in C(0, r), ((z - w)⁻¹ • F z - (z - w)⁻¹ • F w) := by
      apply circleIntegral.integral_congr hr.le
      intro z hz
      rw [dslope_of_ne F (hne_w z hz), slope_def_module, smul_sub]
    have hinv_cont : ContinuousOn (fun z : ℂ => (z - w)⁻¹) (sphere 0 r) :=
      (continuousOn_id.sub continuousOn_const).inv₀ (fun z hz => sub_ne_zero.mpr (hne_w z hz))
    have hF_cont : ContinuousOn F (sphere 0 r) := hF_diff.continuousOn.mono hsr
    have hsub_int := circleIntegral.integral_sub
      (f := fun z => (z - w)⁻¹ • F z) (g := fun z => (z - w)⁻¹ • F w) (c := 0) (R := r)
      (hinv_cont.smul hF_cont |>.circleIntegrable hr.le)
      (hinv_cont.smul continuousOn_const |>.circleIntegrable hr.le)
    rw [hcongr, hsub_int, circleIntegral.integral_smul_const]
  have hs_outer : sphere (0 : ℂ) ρ ⊆ V := fun z hz =>
    hann_sub ⟨sphere_subset_closedBall hz, fun h => by
      have hn : ‖z‖ = ρ := by simpa [mem_sphere_zero_iff_norm] using hz
      have hlt : ‖z‖ < ρ⁻¹ := by simpa [mem_ball_zero_iff] using h
      linarith⟩
  have hs_inner : sphere (0 : ℂ) ρ⁻¹ ⊆ V := fun z hz =>
    hann_sub ⟨by
      have hn : ‖z‖ = ρ⁻¹ := by simpa [mem_sphere_zero_iff_norm] using hz
      rw [mem_closedBall_zero_iff, hn]; linarith,
      by
      have hn : ‖z‖ = ρ⁻¹ := by simpa [mem_sphere_zero_iff_norm] using hz
      rw [mem_ball_zero_iff, hn]; exact lt_irrefl _⟩
  rw [hsplit ρ hρ0 hρ.ne' hs_outer, hsplit ρ⁻¹ hinv_pos hinv_lt.ne hs_inner,
    circleIntegral_sub_inv_outer hρ hw, circleIntegral_sub_inv_inner hρ hw, zero_smul, sub_zero]
    at hd_eq
  have hdiff_eq : (∮ z in C(0, ρ), (z - w)⁻¹ • F z) - (∮ z in C(0, ρ⁻¹), (z - w)⁻¹ • F z) =
      (2 * Real.pi * Complex.I : ℂ) • F w := by
    rw [← hd_eq]
    abel
  rw [← smul_sub, hdiff_eq, smul_smul]
  have h2piI_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [inv_mul_cancel₀ h2piI_ne, one_smul]

lemma hasSum_outer_integral {ρ M : ℝ} {U : Set ℂ} {f : ℂ → E} {w : ℂ}
    (hρ : 1 < ρ) (hM : 0 ≤ M) (hU : IsOpen U) (hsub : bernsteinRegion ρ ⊆ U)
    (hf : AnalyticOnNhd ℂ f U) (hb : ∀ z ∈ bernsteinEllipse ρ, ‖f z‖ ≤ M) (hw : ‖w‖ = 1) :
    HasSum (fun k : ℕ => w ^ k • laurentCoeff ρ f (k : ℤ))
      ((2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(0, ρ), (z - w)⁻¹ • f (joukowsky z)) := by
  have hρ0 : 0 < ρ := by linarith
  have hinv_lt : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  let F : ℂ → E := fun z => f (joukowsky z)
  let g : ℕ → ℂ → E := fun k z => (w ^ k * z ^ (-(k : ℤ) - 1)) • F z
  let u : ℕ → ℝ := fun k => (ρ⁻¹ * M) * (ρ⁻¹) ^ k
  have hF_cont : ContinuousOn F (sphere 0 ρ) := by
    intro z hz
    have hzn : ‖z‖ = ρ := by simpa [mem_sphere_zero_iff_norm] using hz
    have hz_ne : z ≠ 0 := by intro h; simp [h] at hzn; linarith
    have hzU : joukowsky z ∈ U := hsub (joukowsky_mem_bernsteinRegion hρ (by rw [hzn]; linarith) (by rw [hzn]))
    exact ((hf.continuousOn.continuousAt (hU.mem_nhds hzU)).comp
      (differentiableOn_joukowsky.continuousOn.continuousAt (isOpen_ne.mem_nhds hz_ne))).continuousWithinAt
  have hbound : ∀ k z, z ∈ sphere (0 : ℂ) ρ → ‖g k z‖ ≤ u k := by
    intro k z hz
    have hzn : ‖z‖ = ρ := by simpa [mem_sphere_zero_iff_norm] using hz
    have hFz : ‖F z‖ ≤ M := hb _ (joukowsky_mem_bernsteinEllipse hρ hzn)
    simp only [g, u, norm_smul, norm_mul, norm_pow, norm_zpow, hw, one_pow, one_mul, hzn]
    have hpow : ρ ^ (-(k : ℤ) - 1) = ρ⁻¹ * (ρ⁻¹) ^ k := by
      rw [sub_eq_add_neg, zpow_add₀ hρ0.ne', zpow_neg_one, zpow_neg, zpow_natCast, inv_pow, mul_comm]
    rw [hpow]
    calc ρ⁻¹ * (ρ⁻¹) ^ k * ‖F z‖ ≤ ρ⁻¹ * (ρ⁻¹) ^ k * M := by gcongr
      _ = ρ⁻¹ * M * (ρ⁻¹) ^ k := by ring
  have hu : Summable u := (summable_geometric_of_lt_one (inv_nonneg.mpr hρ0.le) hinv_lt).mul_left _
  have hunif : TendstoUniformlyOn (fun N z => ∑ k ∈ Finset.range N, g k z)
      (fun z => (z - w)⁻¹ • F z) atTop (sphere 0 ρ) := by
    have htsum := tendstoUniformlyOn_tsum_nat hu hbound
    refine htsum.congr_right ?_
    intro z hz
    have hzn : ‖z‖ = ρ := by simpa [mem_sphere_zero_iff_norm] using hz
    have hz_ne : z ≠ 0 := by intro h; simp [h] at hzn; linarith
    have hwz_norm : ‖w / z‖ < 1 := by
      rw [norm_div, hw, hzn, one_div]; exact hinv_lt
    have hgeom : HasSum (fun k : ℕ => (w / z) ^ k * z⁻¹) ((z - w)⁻¹) := by
      have hg := (hasSum_geometric_of_norm_lt_one hwz_norm).mul_right z⁻¹
      have heq : (1 - w / z)⁻¹ * z⁻¹ = (z - w)⁻¹ := by
        rw [← mul_inv, mul_comm, mul_sub, mul_one, mul_div_cancel₀ _ hz_ne]
      rwa [heq] at hg
    have hterm : ∀ k : ℕ, g k z = ((w / z) ^ k * z⁻¹) • F z := by
      intro k
      simp only [g]
      congr 1
      rw [div_pow, div_eq_mul_inv, mul_assoc,
        show (z ^ k)⁻¹ = z ^ (-(k : ℤ)) by rw [zpow_neg, zpow_natCast],
        ← zpow_neg_one, ← zpow_add₀ hz_ne]
      congr 2
    simp_rw [hterm]
    exact (hgeom.smul_const (F z)).tsum_eq
  have hg_cont : ∀ k, ContinuousOn (g k) (sphere 0 ρ) := by
    intro k
    have hc : ContinuousOn (fun z : ℂ => w ^ k * z ^ (-(k : ℤ) - 1)) (sphere 0 ρ) := by
      refine continuousOn_const.mul (fun z hz => ?_)
      have hzn : ‖z‖ = ρ := by simpa [mem_sphere_zero_iff_norm] using hz
      have hz_ne : z ≠ 0 := by intro h; simp [h] at hzn; linarith
      exact (differentiableAt_zpow.mpr (Or.inl hz_ne)).continuousAt.continuousWithinAt
    exact hc.smul hF_cont
  have htend := hunif.tendsto_circleIntegral_of_continuousOn hρ0.le
    (Eventually.of_forall fun N => continuousOn_finsetSum _ (fun k _ => hg_cont k))
  have htend' : Tendsto (fun N => ∑ k ∈ Finset.range N, ∮ z in C(0, ρ), g k z) atTop
      (𝓝 (∮ z in C(0, ρ), (z - w)⁻¹ • F z)) := by
    refine htend.congr fun N => ?_
    simp only [circleIntegral, Finset.smul_sum]
    exact intervalIntegral.integral_finsetSum fun k _ =>
      (Continuous.smul
        (f := fun θ : ℝ => deriv (circleMap 0 ρ) θ)
        (by
          convert (continuous_circleMap 0 ρ).mul (continuous_const (y := Complex.I)) using 1
          ext θ; exact deriv_circleMap 0 ρ θ)
        ((hg_cont k).comp_continuous (continuous_circleMap 0 ρ)
          (circleMap_mem_sphere 0 hρ0.le))).intervalIntegrable _ _
  have hhas : HasSum (fun k : ℕ => ∮ z in C(0, ρ), g k z) (∮ z in C(0, ρ), (z - w)⁻¹ • F z) :=
    (hasSum_iff_tendsto_nat_of_summable_norm (by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
        (hu.mul_left (2 * Real.pi * ρ))
      exact circleIntegral.norm_integral_le_of_norm_le_const hρ0.le (hbound k))).mpr htend'
  have hhas_scaled := hhas.const_smul (2 * Real.pi * Complex.I : ℂ)⁻¹
  refine hhas_scaled.congr_fun fun k => ?_
  simp only [g, mul_smul, circleIntegral.integral_smul, laurentCoeff]
  exact smul_comm _ _ _

lemma hasSum_inner_integral {ρ M : ℝ} {U : Set ℂ} {f : ℂ → E} {w : ℂ}
    (hρ : 1 < ρ) (hM : 0 ≤ M) (hU : IsOpen U) (hsub : bernsteinRegion ρ ⊆ U)
    (hf : AnalyticOnNhd ℂ f U) (hb : ∀ z ∈ bernsteinEllipse ρ, ‖f z‖ ≤ M) (hw : ‖w‖ = 1) :
    HasSum (fun k : ℕ => w ^ (-((k + 1 : ℕ) : ℤ)) • laurentCoeff ρ f ((k + 1 : ℕ) : ℤ))
      (-((2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(0, ρ⁻¹), (z - w)⁻¹ • f (joukowsky z))) := by
  have hρ0 : 0 < ρ := by linarith
  have hinv_pos : 0 < ρ⁻¹ := inv_pos.mpr hρ0
  have hinv_lt : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  let F : ℂ → E := fun z => f (joukowsky z)
  let g : ℕ → ℂ → E := fun k z => (w ^ (-((k + 1 : ℕ) : ℤ)) * z ^ (k : ℤ)) • F z
  let u : ℕ → ℝ := fun k => M * (ρ⁻¹) ^ k
  have hF_cont : ContinuousOn F (sphere 0 ρ⁻¹) := by
    intro z hz
    have hzn : ‖z‖ = ρ⁻¹ := by simpa [mem_sphere_zero_iff_norm] using hz
    have hz_ne : z ≠ 0 := by intro h; simp [h] at hzn; linarith
    have hzU : joukowsky z ∈ U := hsub (joukowsky_mem_bernsteinRegion hρ (by rw [hzn]) (by rw [hzn]; linarith))
    exact ((hf.continuousOn.continuousAt (hU.mem_nhds hzU)).comp
      (differentiableOn_joukowsky.continuousOn.continuousAt (isOpen_ne.mem_nhds hz_ne))).continuousWithinAt
  have hbound : ∀ k z, z ∈ sphere (0 : ℂ) ρ⁻¹ → ‖g k z‖ ≤ u k := by
    intro k z hz
    have hzn : ‖z‖ = ρ⁻¹ := by simpa [mem_sphere_zero_iff_norm] using hz
    have hzn_inv : ‖z⁻¹‖ = ρ := by rw [norm_inv, hzn, inv_inv]
    have hFz : ‖F z‖ ≤ M := by
      have : F z = f (joukowsky z⁻¹) := by simp [F, joukowsky_inv]
      rw [this]
      exact hb _ (joukowsky_mem_bernsteinEllipse hρ hzn_inv)
    simp only [g, u, norm_smul, norm_mul, norm_zpow, hw, one_zpow, one_mul, zpow_natCast,
      norm_pow, hzn]
    calc (ρ⁻¹) ^ k * ‖F z‖ ≤ (ρ⁻¹) ^ k * M := by gcongr
      _ = M * (ρ⁻¹) ^ k := mul_comm _ _
  have hu : Summable u := (summable_geometric_of_lt_one hinv_pos.le hinv_lt).mul_left M
  have hunif : TendstoUniformlyOn (fun N z => ∑ k ∈ Finset.range N, g k z)
      (fun z => -((z - w)⁻¹ • F z)) atTop (sphere 0 ρ⁻¹) := by
    have htsum := tendstoUniformlyOn_tsum_nat hu hbound
    refine htsum.congr_right ?_
    intro z hz
    have hzn : ‖z‖ = ρ⁻¹ := by simpa [mem_sphere_zero_iff_norm] using hz
    have hw_ne : w ≠ 0 := by intro h; simp [h] at hw
    have hzw_norm : ‖z / w‖ < 1 := by
      rw [norm_div, hzn, hw, div_one]; exact hinv_lt
    have hgeom : HasSum (fun k : ℕ => (z / w) ^ k * w⁻¹) (-(z - w)⁻¹) := by
      have hg := (hasSum_geometric_of_norm_lt_one hzw_norm).mul_right w⁻¹
      have heq : (1 - z / w)⁻¹ * w⁻¹ = -(z - w)⁻¹ := by
        rw [← mul_inv, mul_comm, mul_sub, mul_one, mul_div_cancel₀ _ hw_ne, ← neg_sub z w, inv_neg]
      rwa [heq] at hg
    have hterm : ∀ k : ℕ, g k z = ((z / w) ^ k * w⁻¹) • F z := by
      intro k
      simp only [g, zpow_natCast, div_eq_mul_inv]
      congr 1
      rw [mul_pow, mul_assoc,
        show (w⁻¹) ^ k = w ^ (-(k : ℤ)) by rw [← zpow_natCast, inv_zpow, zpow_neg],
        ← zpow_neg_one, ← zpow_add₀ hw_ne, mul_comm (z ^ k)]
      congr 2; push_cast; ring
    simp_rw [hterm]
    rw [← neg_smul]
    exact (hgeom.smul_const (F z)).tsum_eq
  have hg_cont : ∀ k, ContinuousOn (g k) (sphere 0 ρ⁻¹) := by
    intro k
    have hc : ContinuousOn (fun z : ℂ => w ^ (-((k + 1 : ℕ) : ℤ)) * z ^ (k : ℤ)) (sphere 0 ρ⁻¹) := by
      refine continuousOn_const.mul (fun z _ => ?_)
      simp_rw [zpow_natCast]
      exact (continuous_pow k).continuousAt.continuousWithinAt
    exact hc.smul hF_cont
  have htend := hunif.tendsto_circleIntegral_of_continuousOn hinv_pos.le
    (Eventually.of_forall fun N => continuousOn_finsetSum _ (fun k _ => hg_cont k))
  have htend' : Tendsto (fun N => ∑ k ∈ Finset.range N, ∮ z in C(0, ρ⁻¹), g k z) atTop
      (𝓝 (-(∮ z in C(0, ρ⁻¹), (z - w)⁻¹ • F z))) := by
    have hneg : ∮ z in C(0, ρ⁻¹), -((z - w)⁻¹ • F z) = -(∮ z in C(0, ρ⁻¹), (z - w)⁻¹ • F z) := by
      simp only [circleIntegral, smul_neg, intervalIntegral.integral_neg]
    rw [← hneg]
    refine htend.congr fun N => ?_
    simp only [circleIntegral, Finset.smul_sum]
    exact intervalIntegral.integral_finsetSum fun k _ =>
      (Continuous.smul
        (f := fun θ : ℝ => deriv (circleMap 0 ρ⁻¹) θ)
        (by
          convert (continuous_circleMap 0 ρ⁻¹).mul (continuous_const (y := Complex.I)) using 1
          ext θ; exact deriv_circleMap 0 ρ⁻¹ θ)
        ((hg_cont k).comp_continuous (continuous_circleMap 0 ρ⁻¹)
          (circleMap_mem_sphere 0 hinv_pos.le))).intervalIntegrable _ _
  have hhas : HasSum (fun k : ℕ => ∮ z in C(0, ρ⁻¹), g k z)
      (-(∮ z in C(0, ρ⁻¹), (z - w)⁻¹ • F z)) :=
    (hasSum_iff_tendsto_nat_of_summable_norm (by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
        (hu.mul_left (2 * Real.pi * ρ⁻¹))
      exact circleIntegral.norm_integral_le_of_norm_le_const hinv_pos.le (hbound k))).mpr htend'
  have hhas_scaled := hhas.const_smul (2 * Real.pi * Complex.I : ℂ)⁻¹
  rw [smul_neg] at hhas_scaled
  refine hhas_scaled.congr_fun fun k => ?_
  simp only [g, mul_smul, circleIntegral.integral_smul]
  rw [smul_comm]
  congr 1
  rw [← laurentCoeff_neg hρ hU hsub hf ((k + 1 : ℕ) : ℤ), laurentCoeff]
  congr 1
  rw [laurentCoeff_eq_inner_circle hρ hU hsub hf (-((k + 1 : ℕ) : ℤ))]
  congr 2; ext z; congr 2; push_cast; ring

end Main

end NSOrbit.Sup46aMain

namespace NSOrbit

open NSOrbit.Sup46aMain

theorem sup_46a : SUP_46a := by
  intro E _ _ _ ρ M U f hρ hM hU hsub hf hb
  have hρ0 : 0 < ρ := by linarith
  have hinv_lt : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  have hbound0 : ‖chebCoeff ρ f 0‖ ≤ M := by
    rw [chebCoeff_zero]
    simpa using norm_laurentCoeff_le hρ hb 0
  have hboundk : ∀ k : ℕ, 1 ≤ k → ‖chebCoeff ρ f k‖ ≤ 2 * M * ρ ^ (-(k : ℤ)) := by
    intro k hk
    rw [chebCoeff_pos ρ f hk, norm_smul, Complex.norm_ofNat]
    have h := norm_laurentCoeff_le hρ hb (k : ℤ)
    linarith
  have hHasSum : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      HasSum (fun k : ℕ => (Polynomial.Chebyshev.T ℂ (k : ℤ)).eval (x : ℂ) • chebCoeff ρ f k)
        (f (x : ℂ)) := by
    intro x hx
    let θ : ℝ := Real.arccos x
    let w : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have hcos_x : (Real.cos θ : ℂ) = (x : ℂ) := by
      exact_mod_cast Real.cos_arccos hx.1 hx.2
    have hjw : joukowsky w = (x : ℂ) := by
      rw [joukowsky_exp_mul_I, hcos_x]
    have hw : ‖w‖ = 1 := by
      simp [w, Complex.norm_exp_ofReal_mul_I]
    have h1 := hasSum_outer_integral hρ hM hU hsub hf hb hw
    have h2 := hasSum_inner_integral hρ hM hU hsub hf hb hw
    have h1_shift : HasSum (fun k : ℕ => w ^ (k + 1) • laurentCoeff ρ f ((k + 1 : ℕ) : ℤ))
        ((2 * Real.pi * Complex.I : ℂ)⁻¹ • (∮ z in C(0, ρ), (z - w)⁻¹ • f (joukowsky z)) -
          laurentCoeff ρ f 0) := by
      rw [← hasSum_nat_add_iff' 1] at h1
      simpa [Finset.sum_range_one] using h1
    have hsum_tail := h1_shift.add h2
    have hsum_val :
        ((2 * Real.pi * Complex.I : ℂ)⁻¹ • (∮ z in C(0, ρ), (z - w)⁻¹ • f (joukowsky z)) -
          laurentCoeff ρ f 0) +
        (-((2 * Real.pi * Complex.I : ℂ)⁻¹ • (∮ z in C(0, ρ⁻¹), (z - w)⁻¹ • f (joukowsky z)))) =
        f (x : ℂ) - chebCoeff ρ f 0 := by
      have hc := cauchy_annulus_formula hρ hU hsub hf hw
      rw [hjw] at hc
      rw [chebCoeff_zero, ← hc]
      abel
    rw [hsum_val] at hsum_tail
    have hterm_eq : ∀ k : ℕ,
        w ^ (k + 1) • laurentCoeff ρ f ((k + 1 : ℕ) : ℤ) +
          w ^ (-((k + 1 : ℕ) : ℤ)) • laurentCoeff ρ f ((k + 1 : ℕ) : ℤ) =
        (Polynomial.Chebyshev.T ℂ ((k + 1 : ℕ) : ℤ)).eval (x : ℂ) • chebCoeff ρ f (k + 1) := by
      intro k
      rw [← add_smul, chebCoeff_pos ρ f (Nat.succ_pos k), smul_smul]
      congr 1
      rw [← hcos_x, Complex.ofReal_cos, Polynomial.Chebyshev.T_complex_cos,
        Complex.cos, show ((k + 1 : ℕ) : ℤ) * (θ : ℂ) * Complex.I =
          ((k + 1 : ℕ) : ℂ) * ((θ : ℂ) * Complex.I) by push_cast; ring,
        show -((((k + 1 : ℕ) : ℤ) : ℂ) * (θ : ℂ)) * Complex.I =
          (-((k + 1 : ℕ) : ℤ) : ℂ) * ((θ : ℂ) * Complex.I) by push_cast; ring]
      simp only [w, ← Complex.exp_nat_mul, ← Complex.exp_int_mul]
      field_simp
      congr 2; push_cast; ring
    have hsum_tail' : HasSum
        (fun k : ℕ => (Polynomial.Chebyshev.T ℂ ((k + 1 : ℕ) : ℤ)).eval (x : ℂ) •
          chebCoeff ρ f (k + 1))
        (f (x : ℂ) - (Polynomial.Chebyshev.T ℂ 0).eval (x : ℂ) • chebCoeff ρ f 0) := by
      have hT0 : (Polynomial.Chebyshev.T ℂ 0).eval (x : ℂ) • chebCoeff ρ f 0 = chebCoeff ρ f 0 := by
        simp
      rw [hT0]
      exact hsum_tail.congr_fun fun k => (hterm_eq k).symm
    exact (hasSum_nat_add_iff' (f := fun k : ℕ =>
      (Polynomial.Chebyshev.T ℂ (k : ℤ)).eval (x : ℂ) • chebCoeff ρ f k)
      (g := f (x : ℂ)) 1).mp (by simpa [Finset.sum_range_one] using hsum_tail')
  have hunif : TendstoUniformlyOn
      (fun N (x : ℝ) => ∑ k ∈ Finset.range N,
        (Polynomial.Chebyshev.T ℂ (k : ℤ)).eval (x : ℂ) • chebCoeff ρ f k)
      (fun x : ℝ => f (x : ℂ)) Filter.atTop (Set.Icc (-1 : ℝ) 1) := by
    let u : ℕ → ℝ := fun k => 2 * M * (ρ⁻¹) ^ k
    have hu : Summable u := (summable_geometric_of_lt_one (inv_nonneg.mpr hρ0.le) hinv_lt).mul_left _
    have hMtest := tendstoUniformlyOn_tsum_nat hu
      (f := fun k (x : ℝ) => (Polynomial.Chebyshev.T ℂ (k : ℤ)).eval (x : ℂ) • chebCoeff ρ f k)
      (s := Set.Icc (-1 : ℝ) 1) ?_
    · exact hMtest.congr_right fun x hx => (hHasSum x hx).tsum_eq
    · intro k x hx
      have hT_le : ‖(Polynomial.Chebyshev.T ℂ (k : ℤ)).eval (x : ℂ)‖ ≤ 1 := by
        have hcos : (x : ℂ) = Complex.cos (Real.arccos x : ℂ) := by
          rw [← Complex.ofReal_cos, Real.cos_arccos hx.1 hx.2]
        rw [hcos, Polynomial.Chebyshev.T_complex_cos,
          show ((k : ℤ) : ℂ) * (Real.arccos x : ℂ) = (((k : ℝ) * Real.arccos x : ℝ) : ℂ) by
            push_cast; ring,
          ← Complex.ofReal_cos, Complex.norm_real, Real.norm_eq_abs]
        exact Real.abs_cos_le_one _
      rw [norm_smul]
      by_cases hk : k = 0
      · subst hk
        simp only [u, pow_zero, mul_one, Nat.cast_zero, Polynomial.Chebyshev.T_zero,
          Polynomial.eval_one, norm_one, one_mul]
        linarith
      · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
        calc ‖(Polynomial.Chebyshev.T ℂ (k : ℤ)).eval (x : ℂ)‖ * ‖chebCoeff ρ f k‖
            ≤ 1 * (2 * M * ρ ^ (-(k : ℤ))) := by gcongr; exact hboundk k hk1
          _ = u k := by simp [u, zpow_neg, zpow_natCast, inv_pow]
  exact ⟨hHasSum, hunif, hbound0, hboundk⟩

end NSOrbit
