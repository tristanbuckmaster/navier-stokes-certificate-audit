import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# The inequality of step 4 on one line (used by `Square.lean`)

A half line `(c, ∞)`, a function `g` that is the integral of `g'` between any two points of it, a weight `A`,
a potential `Q` and a function `w` with `w' + w²/A ≤ Q`. Then `A |g'|² + Q |g|² ≥ (w |g|²)'`, and the integral of
the left side is `≥ 0` if the boundary terms `w |g|²` are small, or have the good sign, along points that tend to
the two ends (`halfline_nonneg`). The rest of the file shows this for the ends that step 4 needs.
-/

namespace Common.ExteriorForm.Line

open MeasureTheory Set Filter
open scoped Topology

/-! ## One line -/

/-- The inequality on a bounded piece of a line. `w` is `r F`, `A` the weight, `Q` the potential. -/
lemma piece_le {c x y : ℝ} (hcx : c < x) (hxy : x ≤ y) {g g' : ℝ → ℂ} {A Q w w' : ℝ → ℝ}
    (hg : ∀ a b, c < a → a ≤ b → IntervalIntegrable g' volume a b ∧ g b - g a = ∫ t in a..b, g' t)
    (hwc : ContDiffOn ℝ 1 w (Ioi c)) (hw : ∀ t, c < t → HasDerivAt w (w' t) t)
    (hpt : ∀ t, c < t → 0 < A t ∧ w' t + w t ^ 2 / A t ≤ Q t)
    (hint : IntervalIntegrable (fun t => A t * ‖g' t‖ ^ 2 + Q t * ‖g t‖ ^ 2) volume x y) :
    w y * ‖g y‖ ^ 2 - w x * ‖g x‖ ^ 2 ≤ ∫ t in x..y, (A t * ‖g' t‖ ^ 2 + Q t * ‖g t‖ ^ 2) := by
  have hsub : uIcc x y ⊆ Ioi c := by
    rw [uIcc_of_le hxy]; exact fun t ht => lt_of_lt_of_le hcx ht.1
  have hg' : IntervalIntegrable g' volume x y := (hg x y hcx hxy).1
  -- the real and the imaginary part, each as a primitive
  have key : ∀ L : ℂ →L[ℝ] ℝ, ∃ U : ℝ → ℝ, AbsolutelyContinuousOnInterval U x y ∧
      (∀ t ∈ Icc x y, U t = L (g t)) ∧ (∀ᵐ t, t ∈ uIcc x y → HasDerivAt U (L (g' t)) t) := by
    intro L
    have hL : IntervalIntegrable (fun t => L (g' t)) volume x y :=
      ⟨L.integrable_comp hg'.1, L.integrable_comp hg'.2⟩
    refine ⟨fun t => L (g x) + ∫ s in x..t, L (g' s), ?_, ?_, ?_⟩
    · have h1 : AbsolutelyContinuousOnInterval (fun _ : ℝ => L (g x)) x y :=
        ContDiffOn.absolutelyContinuousOnInterval contDiffOn_const
      exact h1.add (hL.absolutelyContinuousOnInterval_intervalIntegral (c := x) left_mem_uIcc)
    · intro t ht
      have h := hg x t hcx ht.1
      show L (g x) + ∫ s in x..t, L (g' s) = L (g t)
      rw [L.intervalIntegral_comp_comm h.1, ← h.2, map_sub]; ring
    · filter_upwards [hL.ae_hasDerivAt_integral] with t ht htm
      exact (ht htm x left_mem_uIcc).const_add _
  obtain ⟨U, hUac, hUeq, hUd⟩ := key Complex.reCLM
  obtain ⟨V, hVac, hVeq, hVd⟩ := key Complex.imCLM
  have hwac : AbsolutelyContinuousOnInterval w x y := (hwc.mono hsub).absolutelyContinuousOnInterval
  have hac : AbsolutelyContinuousOnInterval (fun t => (U t * U t + V t * V t) * w t) x y :=
    ((hUac.mul hUac).add (hVac.mul hVac)).mul hwac
  have hftc := hac.integral_deriv_eq_sub
  have hn : ∀ t ∈ Icc x y, ‖g t‖ ^ 2 = U t * U t + V t * V t := by
    intro t ht
    rw [hUeq t ht, hVeq t ht, Complex.sq_norm, Complex.normSq_apply]
    rfl
  have hx : x ∈ Icc x y := left_mem_Icc.2 hxy
  have hy : y ∈ Icc x y := right_mem_Icc.2 hxy
  have hend : w y * ‖g y‖ ^ 2 - w x * ‖g x‖ ^ 2
      = (U y * U y + V y * V y) * w y - (U x * U x + V x * V x) * w x := by
    rw [hn y hy, hn x hx]; ring
  rw [hend, ← hftc]
  refine intervalIntegral.integral_mono_ae_restrict hxy hac.intervalIntegrable_deriv hint ?_
  have h1 : ∀ᵐ t ∂(volume.restrict (Icc x y)), t ∈ Icc x y := ae_restrict_mem measurableSet_Icc
  filter_upwards [h1, ae_restrict_of_ae hUd, ae_restrict_of_ae hVd] with t ht hu hv
  have htu : t ∈ uIcc x y := by rwa [uIcc_of_le hxy]
  have hct : c < t := lt_of_lt_of_le hcx ht.1
  have hd : HasDerivAt (fun t => (U t * U t + V t * V t) * w t)
      (((Complex.reCLM (g' t)) * U t + U t * (Complex.reCLM (g' t))
        + ((Complex.imCLM (g' t)) * V t + V t * (Complex.imCLM (g' t)))) * w t
        + (U t * U t + V t * V t) * w' t) t :=
    (((hu htu).mul (hu htu)).add ((hv htu).mul (hv htu))).mul (hw t hct)
  rw [hd.deriv, hn t ht]
  have hg'n : ‖g' t‖ ^ 2
      = Complex.reCLM (g' t) * Complex.reCLM (g' t) + Complex.imCLM (g' t) * Complex.imCLM (g' t) := by
    rw [Complex.sq_norm, Complex.normSq_apply]; rfl
  rw [hg'n]
  obtain ⟨hA, hQ⟩ := hpt t hct
  generalize Complex.reCLM (g' t) = p
  generalize Complex.imCLM (g' t) = q
  generalize U t = a
  generalize V t = b
  have h2 : 0 ≤ ((A t * p - w t * a) ^ 2 + (A t * q - w t * b) ^ 2) / A t :=
    div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) hA.le
  have h3 : ((A t * p - w t * a) ^ 2 + (A t * q - w t * b) ^ 2) / A t
      = A t * (p * p + q * q) - 2 * w t * (a * p + b * q) + w t ^ 2 / A t * (a * a + b * b) := by
    field_simp
    ring
  have h4 := mul_le_mul_of_nonneg_right hQ (add_nonneg (mul_self_nonneg a) (mul_self_nonneg b))
  nlinarith [h2, h3, h4]

/-- The inequality on a half line `(c, ∞)`. The boundary terms only need to be small, or of the good sign, along
some points that tend to the ends. -/
lemma halfline_nonneg {c : ℝ} {g g' : ℝ → ℂ} {A Q w w' : ℝ → ℝ}
    (hg : ∀ a b, c < a → a ≤ b → IntervalIntegrable g' volume a b ∧ g b - g a = ∫ t in a..b, g' t)
    (hwc : ContDiffOn ℝ 1 w (Ioi c)) (hw : ∀ t, c < t → HasDerivAt w (w' t) t)
    (hpt : ∀ t, c < t → 0 < A t ∧ w' t + w t ^ 2 / A t ≤ Q t)
    (hint : IntegrableOn (fun t => A t * ‖g' t‖ ^ 2 + Q t * ‖g t‖ ^ 2) (Ioi c))
    (hlow : ∀ ε > 0, ∃ᶠ x in 𝓝[>] c, w x * ‖g x‖ ^ 2 ≤ ε)
    (hup : ∀ ε > 0, ∃ᶠ y in atTop, -ε ≤ w y * ‖g y‖ ^ 2) :
    0 ≤ ∫ t in Ioi c, (A t * ‖g' t‖ ^ 2 + Q t * ‖g t‖ ^ 2) := by
  set F : ℝ → ℝ := fun t => A t * ‖g' t‖ ^ 2 + Q t * ‖g t‖ ^ 2 with hF
  by_contra hI
  rw [not_le] at hI
  set I := ∫ t in Ioi c, F t with hIdef
  obtain ⟨ε, hε, hεI⟩ : ∃ ε : ℝ, 0 < ε ∧ I = -(4 * ε) := ⟨-I / 4, by linarith, by ring⟩
  have hFc : ∀ y, c ≤ y → IntervalIntegrable F volume c y := fun y hy =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hy).2 (hint.mono_set Ioc_subset_Ioi_self)
  have hlo : Tendsto (fun x => ∫ t in c..x, F t) (𝓝[>] c) (𝓝 0) := by
    have h1 : IntegrableOn F (uIcc c (c + 1)) := by
      rw [uIcc_of_le (by linarith), integrableOn_Icc_iff_integrableOn_Ioc]
      exact hint.mono_set Ioc_subset_Ioi_self
    have h2 := intervalIntegral.continuousOn_primitive_interval h1 c left_mem_uIcc
    rw [ContinuousWithinAt, intervalIntegral.integral_same, uIcc_of_le (by linarith : c ≤ c + 1)] at h2
    exact h2.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT (by linarith)))
  have hhi : Tendsto (fun y => ∫ t in c..y, F t) atTop (𝓝 I) :=
    intervalIntegral_tendsto_integral_Ioi c hint tendsto_id
  have e1 : ∀ᶠ x in 𝓝[>] c, c < x ∧ -ε < ∫ t in c..x, F t :=
    Filter.Eventually.and self_mem_nhdsWithin (hlo.eventually (lt_mem_nhds (by linarith)))
  obtain ⟨x, hxw, hcx, hxF⟩ := ((hlow ε hε).and_eventually e1).exists
  have e2 : ∀ᶠ y in atTop, x ≤ y ∧ (∫ t in c..y, F t) < I + ε :=
    (eventually_ge_atTop x).and (hhi.eventually (gt_mem_nhds (by linarith)))
  obtain ⟨y, hyw, hxy, hyF⟩ := ((hup ε hε).and_eventually e2).exists
  have hsplit : (∫ t in c..y, F t) - (∫ t in c..x, F t) = ∫ t in x..y, F t :=
    intervalIntegral.integral_interval_sub_left (hFc y (hcx.le.trans hxy)) (hFc x hcx.le)
  have hxyF : IntervalIntegrable F volume x y :=
    (hFc x hcx.le).symm.trans (hFc y (hcx.le.trans hxy))
  have h := piece_le hcx hxy hg hwc hw hpt hxyF
  change _ ≤ ∫ t in x..y, F t at h
  linarith

/-! ## The ends of a line -/

lemma small_atTop {c m : ℝ} {φ k : ℝ → ℝ} (hm : 0 < m) (hint : IntegrableOn (fun t => φ t * k t) (Ioi c))
    (hk : ∀ᶠ t in atTop, m / t ≤ k t) {ε : ℝ} (hε : 0 < ε) : ∃ᶠ t in atTop, φ t ≤ ε := by
  intro h
  obtain ⟨T, hT⟩ := eventually_atTop.1 (h.and (hk.and (eventually_gt_atTop (0:ℝ))))
  have h1 : IntegrableOn (fun t : ℝ => t⁻¹) (Ioi (max T c)) := by
    have h2 : IntegrableOn (fun t => (ε * m)⁻¹ * (φ t * k t)) (Ioi (max T c)) :=
      (hint.mono_set (Ioi_subset_Ioi (le_max_right _ _))).const_mul _
    refine Integrable.mono' h2 measurable_inv.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    obtain ⟨hφ, hkt, ht0⟩ := hT t ((le_max_left _ _).trans (le_of_lt ht))
    rw [Real.norm_of_nonneg (inv_nonneg.2 ht0.le), le_inv_mul_iff₀ (mul_pos hε hm)]
    have h3 : ε * (m / t) ≤ φ t * k t :=
      mul_le_mul (le_of_lt (not_le.1 hφ)) hkt (div_pos hm ht0).le (hε.le.trans (le_of_lt (not_le.1 hφ)))
    calc ε * m * t⁻¹ = ε * (m / t) := by ring
      _ ≤ _ := h3
  exact not_integrableOn_Ioi_inv h1

lemma small_atZero {φ : ℝ → ℝ} (hint : IntegrableOn (fun t => φ t * t⁻¹) (Ioi 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ t in 𝓝[>] (0:ℝ), φ t ≤ ε := by
  intro h
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 h
  have hu0 : (0:ℝ) < u := hu
  have h1 : IntegrableOn (fun t : ℝ => t⁻¹) (Ioc 0 u) := by
    have h2 : IntegrableOn (fun t => ε⁻¹ * (φ t * t⁻¹)) (Ioc 0 u) :=
      (hint.mono_set Ioc_subset_Ioi_self).const_mul _
    refine Integrable.mono' h2 measurable_inv.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hφ : ε < φ t := not_le.1 (hsub ht)
    rw [Real.norm_of_nonneg (inv_nonneg.2 ht.1.le), le_inv_mul_iff₀ hε]
    exact mul_le_mul_of_nonneg_right hφ.le (inv_nonneg.2 ht.1.le)
  have h3 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hu0.le).2 h1
  rcases intervalIntegrable_inv_iff.1 h3 with h4 | h4
  · exact hu0.ne h4
  · exact h4 left_mem_uIcc

/-- Upper end with a bounded `w`. -/
lemma up_bounded {c z C : ℝ} {g : ℝ → ℂ} {w : ℝ → ℝ}
    (hint : IntegrableOn (fun t => t * (‖g t‖ ^ 2 / (t ^ 2 + z ^ 2))) (Ioi c)) (hC : 0 < C)
    (hw : ∀ t, 0 < t → |w t| ≤ C) : ∀ ε > 0, ∃ᶠ y in atTop, -ε ≤ w y * ‖g y‖ ^ 2 := by
  intro ε hε
  have h1 : ∃ᶠ t in atTop, ‖g t‖ ^ 2 ≤ ε / C := by
    refine small_atTop (c := c) (m := 1 / 2) (k := fun t => t / (t ^ 2 + z ^ 2)) (by norm_num) ?_ ?_
      (div_pos hε hC)
    · exact hint.congr_fun (fun t _ => by ring) measurableSet_Ioi
    · filter_upwards [eventually_ge_atTop |z|, eventually_gt_atTop (0:ℝ)] with t htz ht
      have h2 : z ^ 2 ≤ t ^ 2 := sq_le_sq' (by linarith [neg_abs_le z]) ((le_abs_self z).trans htz)
      rw [div_le_div_iff₀ ht (by positivity)]
      nlinarith
  refine (h1.and_eventually (eventually_gt_atTop (0:ℝ))).mono fun t ht => ?_
  have h2 : |w t * ‖g t‖ ^ 2| ≤ C * (ε / C) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖g t‖)]
    exact mul_le_mul (hw t ht.2) ht.1 (sq_nonneg _) hC.le
  rw [mul_div_cancel₀ _ hC.ne'] at h2
  exact (abs_le.1 h2).1

/-- Upper end with `w = O(1/t)`. -/
lemma up_decay {c r C : ℝ} {g : ℝ → ℂ} {w : ℝ → ℝ} (hr : 0 < r)
    (hint : IntegrableOn (fun t => r * (‖g t‖ ^ 2 / (r ^ 2 + t ^ 2))) (Ioi c)) (hC : 0 < C)
    (hw : ∀ t, r ≤ t → |w t| ≤ C / t) : ∀ ε > 0, ∃ᶠ y in atTop, -ε ≤ w y * ‖g y‖ ^ 2 := by
  intro ε hε
  have h1 : ∃ᶠ t in atTop, ‖g t‖ ^ 2 / t ≤ ε / C := by
    refine small_atTop (c := max c 0) (m := r / 2) (k := fun t => r * t / (r ^ 2 + t ^ 2)) (by positivity) ?_ ?_
      (div_pos hε hC)
    · refine (hint.mono_set (Ioi_subset_Ioi (le_max_left _ _))).congr_fun (fun t ht => ?_) measurableSet_Ioi
      have ht0 : t ≠ 0 := (lt_of_le_of_lt (le_max_right _ _) ht).ne'
      field_simp
    · filter_upwards [eventually_ge_atTop r] with t htr
      have ht : 0 < t := lt_of_lt_of_le hr htr
      have h2 : r ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hr.le htr 2
      rw [div_le_div_iff₀ ht (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left h2 hr.le]
  refine (h1.and_eventually (eventually_ge_atTop r)).mono fun t ht => ?_
  have ht0 : 0 < t := lt_of_lt_of_le hr ht.2
  have h2 : |w t * ‖g t‖ ^ 2| ≤ C * (ε / C) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖g t‖)]
    calc |w t| * ‖g t‖ ^ 2 ≤ C / t * ‖g t‖ ^ 2 := mul_le_mul_of_nonneg_right (hw t ht.2) (sq_nonneg _)
      _ = C * (‖g t‖ ^ 2 / t) := by ring
      _ ≤ C * (ε / C) := mul_le_mul_of_nonneg_left ht.1 hC.le
  rw [mul_div_cancel₀ _ hC.ne'] at h2
  exact (abs_le.1 h2).1

/-- The lower end `z = 0` in (i): `f = 0` there and `∂_z f ∈ L²`. -/
lemma near_plane {r : ℝ} {g g' : ℝ → ℂ}
    (h0 : ∀ b : ℝ, 0 < b → IntervalIntegrable g' volume 0 b ∧ g b = ∫ t in (0:ℝ)..b, g' t)
    (h2 : IntegrableOn (fun t => ‖g' t‖ ^ 2) (Ioi 0)) (hr : 0 < r) :
    ∀ ε > 0, ∀ᶠ x in 𝓝[>] (0:ℝ), r / x * ‖g x‖ ^ 2 ≤ ε := by
  intro ε hε
  have hlo : Tendsto (fun x => ∫ t in (0:ℝ)..x, ‖g' t‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have h1 : IntegrableOn (fun t => ‖g' t‖ ^ 2) (uIcc (0:ℝ) 1) := by
      rw [uIcc_of_le zero_le_one, integrableOn_Icc_iff_integrableOn_Ioc]
      exact h2.mono_set Ioc_subset_Ioi_self
    have h3 := intervalIntegral.continuousOn_primitive_interval h1 0 left_mem_uIcc
    rw [ContinuousWithinAt, intervalIntegral.integral_same, uIcc_of_le (zero_le_one' ℝ)] at h3
    exact h3.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT zero_lt_one))
  have e1 : ∀ᶠ x in 𝓝[>] (0:ℝ), (∫ t in (0:ℝ)..x, ‖g' t‖ ^ 2) < ε / r :=
    hlo.eventually (gt_mem_nhds (div_pos hε hr))
  filter_upwards [e1, self_mem_nhdsWithin] with x hx hx0
  have hx0 : (0:ℝ) < x := hx0
  obtain ⟨hi, he⟩ := h0 x hx0
  have hN : IntervalIntegrable (fun t => ‖g' t‖) volume 0 x := hi.norm
  have hN2 : IntervalIntegrable (fun t => ‖g' t‖ ^ 2) volume 0 x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx0.le).2 (h2.mono_set Ioc_subset_Ioi_self)
  set S := ∫ t in (0:ℝ)..x, ‖g' t‖ with hS
  set T := ∫ t in (0:ℝ)..x, ‖g' t‖ ^ 2 with hT
  have hgS : ‖g x‖ ≤ S := by
    rw [he]; exact intervalIntegral.norm_integral_le_integral_norm hx0.le
  -- Cauchy-Schwarz
  have hCS : S ^ 2 ≤ x * T := by
    set m := S / x with hm
    have h3 : 0 ≤ ∫ t in (0:ℝ)..x, (‖g' t‖ - m) ^ 2 :=
      intervalIntegral.integral_nonneg hx0.le (fun t _ => sq_nonneg _)
    have h4 : (∫ t in (0:ℝ)..x, (‖g' t‖ - m) ^ 2) = T - 2 * m * S + x * m ^ 2 := by
      have h5 : (fun t => (‖g' t‖ - m) ^ 2) = fun t => (‖g' t‖ ^ 2 - 2 * m * ‖g' t‖) + m ^ 2 := by
        funext t; ring
      rw [h5, intervalIntegral.integral_add (hN2.sub (hN.const_mul _)) intervalIntegrable_const,
        intervalIntegral.integral_sub hN2 (hN.const_mul _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have h6 : T - 2 * m * S + x * m ^ 2 = (x * T - S ^ 2) / x := by
      rw [hm]; field_simp; ring
    rw [h4, h6] at h3
    have h7 := mul_nonneg h3 hx0.le
    rw [div_mul_cancel₀ _ hx0.ne'] at h7
    linarith
  have h8 : ‖g x‖ ^ 2 ≤ x * T := (pow_le_pow_left₀ (norm_nonneg _) hgS 2).trans hCS
  calc r / x * ‖g x‖ ^ 2 ≤ r / x * (x * T) := mul_le_mul_of_nonneg_left h8 (div_pos hr hx0).le
    _ = r * T := by field_simp
    _ ≤ r * (ε / r) := mul_le_mul_of_nonneg_left hx.le hr.le
    _ = ε := mul_div_cancel₀ _ hr.ne'

end Common.ExteriorForm.Line
