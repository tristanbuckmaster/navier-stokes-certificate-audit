import Mathlib

/-!
# A maximum principle on the filled ellipse with foci `-1`, `1`

Neutral complex analysis, used for `HoldErrors._bounds`. `foc z` is the sum of the distances of `z` to the two foci, so
`{foc <= rho + 1/rho}` is the closed ellipse with sum of half axes `rho`. For a function holomorphic on an open set
around it, bounds of the norm, of `foc (f z)` and of `|arg (w z)|` (with `Re w > 0`) on the level set hold inside.
-/

open Complex

namespace holds.enclosures.ellipsemax

/-- Sum of the distances to the two foci. -/
noncomputable def foc (z : ℂ) : ℝ := ‖z - 1‖ + ‖z + 1‖

private lemma norm_two_complex : ‖(2 : ℂ)‖ = 2 := by
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

private lemma sq_norm_eq (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  have h1 : w * (starRingEnd ℂ) w = ((w.re ^ 2 + w.im ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [sq] <;> ring
  have h2 : ‖w‖ ^ 2 = ‖w * (starRingEnd ℂ) w‖ := by
    rw [sq, norm_mul, Complex.norm_conj]
  rw [h2, h1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

private lemma continuous_foc : Continuous foc := by
  change Continuous (fun z : ℂ => ‖z - 1‖ + ‖z + 1‖)
  exact ((continuous_id.sub continuous_const).norm).add
    ((continuous_id.add continuous_const).norm)

private lemma foc_ellipse_id (z : ℂ) :
    (foc z / 2) ^ 2 * z.im ^ 2 + ((foc z / 2) ^ 2 - 1) * z.re ^ 2 =
      (foc z / 2) ^ 2 * ((foc z / 2) ^ 2 - 1) ∧ z.re ^ 2 ≤ (foc z / 2) ^ 2 := by
  set p := ‖z - 1‖
  set q := ‖z + 1‖
  set t := foc z / 2
  have hp_nn : 0 ≤ p := norm_nonneg _
  have hq_nn : 0 ≤ q := norm_nonneg _
  have ht_eq : 2 * t = p + q := by
    simp only [t, foc, p, q]
    ring
  have hp2 : p ^ 2 = (z.re - 1) ^ 2 + z.im ^ 2 := by
    simpa [p] using sq_norm_eq (z - 1)
  have hq2 : q ^ 2 = (z.re + 1) ^ 2 + z.im ^ 2 := by
    simpa [q] using sq_norm_eq (z + 1)
  have h4x : q ^ 2 - p ^ 2 = 4 * z.re := by
    rw [hq2, hp2]
    ring
  have hsum : 2 * (p ^ 2 + q ^ 2) = 4 * (z.re ^ 2 + z.im ^ 2 + 1) := by
    rw [hp2, hq2]
    ring
  have h3 : q + p = 2 * t := by linarith
  have hid : t ^ 2 * z.im ^ 2 + (t ^ 2 - 1) * z.re ^ 2 = t ^ 2 * (t ^ 2 - 1) := by
    have h16 : 16 * (t ^ 2 * z.im ^ 2 + (t ^ 2 - 1) * z.re ^ 2 - t ^ 2 * (t ^ 2 - 1)) = 0 := by
      calc 16 * (t ^ 2 * z.im ^ 2 + (t ^ 2 - 1) * z.re ^ 2 - t ^ 2 * (t ^ 2 - 1))
          = (2 * t) ^ 2 * (4 * (z.re ^ 2 + z.im ^ 2 + 1) - (2 * t) ^ 2) - (4 * z.re) ^ 2 := by ring
        _ = (q + p) ^ 2 * (2 * (p ^ 2 + q ^ 2) - (q + p) ^ 2) - (q ^ 2 - p ^ 2) ^ 2 := by
            rw [h3, hsum, h4x]
        _ = 0 := by ring
    linarith
  have hre : z.re ^ 2 ≤ t ^ 2 := by
    have h1 : (z.re - 1) ^ 2 ≤ p ^ 2 := by nlinarith [sq_nonneg z.im]
    have h2 : (z.re + 1) ^ 2 ≤ q ^ 2 := by nlinarith [sq_nonneg z.im]
    have h1a : -p ≤ z.re - 1 := by nlinarith
    have h1b : z.re - 1 ≤ p := by nlinarith
    have h2a : -q ≤ z.re + 1 := by nlinarith
    have h2b : z.re + 1 ≤ q := by nlinarith
    have hta : -t ≤ z.re := by linarith
    have htb : z.re ≤ t := by linarith
    nlinarith
  exact ⟨hid, hre⟩

private lemma abs_lt_pi_div_two_of_cos_pos {θ : ℝ} (hlo : -Real.pi < θ) (hhi : θ ≤ Real.pi)
    (hcos : 0 < Real.cos θ) : -(Real.pi / 2) < θ ∧ θ < Real.pi / 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsub : ∀ α : ℝ, Real.pi / 2 ≤ α → α ≤ Real.pi → Real.cos α ≤ 0 := by
    intro α h1 h2
    have hsin : 0 ≤ Real.sin (α - Real.pi / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have heq : Real.sin (α - Real.pi / 2) = -Real.cos α := by
      rw [Real.sin_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]
      ring
    linarith
  constructor
  · by_contra hle
    push Not at hle
    have h := hsub (-θ) (by linarith) (by linarith)
    rw [Real.cos_neg] at h
    linarith
  · by_contra hle
    push Not at hle
    have h := hsub θ hle hhi
    linarith

private lemma arg_bounds_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    -(Real.pi / 2) < arg z ∧ arg z < Real.pi / 2 := by
  have hne : z ≠ 0 := by
    intro h0
    rw [h0] at hz
    simp at hz
  have hcos : 0 < Real.cos (arg z) := by
    rw [Complex.cos_arg hne]
    exact div_pos hz (norm_pos_iff.mpr hne)
  exact abs_lt_pi_div_two_of_cos_pos (Complex.neg_pi_lt_arg z) (Complex.arg_le_pi z) hcos

theorem two_le_foc (z : ℂ) : 2 ≤ foc z := by
  unfold foc
  have h1 : ‖(z + 1) - (z - 1)‖ ≤ ‖z + 1‖ + ‖z - 1‖ := norm_sub_le (z + 1) (z - 1)
  have h2 : (z + 1) - (z - 1) = (2 : ℂ) := by ring
  rw [h2, norm_two_complex] at h1
  linarith

theorem foc_conj (z : ℂ) : foc ((starRingEnd ℂ) z) = foc z := by
  unfold foc
  have h1 : (starRingEnd ℂ) z - 1 = (starRingEnd ℂ) (z - 1) := by simp
  have h2 : (starRingEnd ℂ) z + 1 = (starRingEnd ℂ) (z + 1) := by simp
  rw [h1, h2, Complex.norm_conj, Complex.norm_conj]

theorem max_of_level {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : ℂ → E) (c C : ℝ) (V : Set ℂ)
    (hV : IsOpen V) (hK : {z | foc z ≤ c} ⊆ V) (hf : DifferentiableOn ℂ f V)
    (hb : ∀ z, foc z = c → ‖f z‖ ≤ C) (z : ℂ) (hz : foc z ≤ c) : ‖f z‖ ≤ C := by
  rcases eq_or_lt_of_le hz with hzeq | hzlt
  · exact hb z hzeq
  · let U : Set ℂ := {w | foc w < c}
    have hnorm_le : ∀ w : ℂ, 2 * ‖w‖ ≤ foc w := by
      intro w
      unfold foc
      have h1 : ‖(w - 1) + (w + 1)‖ ≤ ‖w - 1‖ + ‖w + 1‖ := norm_add_le (w - 1) (w + 1)
      have h2 : (w - 1) + (w + 1) = (2 : ℂ) * w := by ring
      rw [h2, norm_mul, norm_two_complex] at h1
      linarith
    have hsub : U ⊆ Metric.closedBall (0 : ℂ) c := fun w hw => by
      rw [Metric.mem_closedBall, dist_zero_right]
      have h2w := hnorm_le w
      have hw' : foc w < c := hw
      have hnn : 0 ≤ ‖w‖ := norm_nonneg w
      linarith
    have hU : Bornology.IsBounded U := Metric.isBounded_closedBall.subset hsub
    have hclosed : IsClosed {w : ℂ | foc w ≤ c} := isClosed_le continuous_foc continuous_const
    have hclose : closure U ⊆ {w : ℂ | foc w ≤ c} :=
      closure_minimal (fun w hw => show foc w ≤ c from le_of_lt (show foc w < c from hw)) hclosed
    have hd : DiffContOnCl ℂ f U :=
      ⟨hf.mono (subset_closure.trans (hclose.trans hK)),
       hf.continuousOn.mono (hclose.trans hK)⟩
    have hopenU : IsOpen U := isOpen_lt continuous_foc continuous_const
    have hC : ∀ w ∈ frontier U, ‖f w‖ ≤ C := by
      intro w hw
      apply hb w
      have hle : foc w ≤ c := hclose hw.1
      have hnotlt : ¬ foc w < c := by
        intro hlt
        have hwU : w ∈ U := hlt
        rw [← hopenU.interior_eq] at hwU
        exact hw.2 hwU
      exact le_antisymm hle (not_lt.mp hnotlt)
    have hzcl : z ∈ closure U := subset_closure hzlt
    apply Complex.norm_le_of_forall_mem_frontier_norm_le <;>
      first | exact hU | exact hd | exact hC | exact hzcl

theorem foc_max (f : ℂ → ℂ) (c C : ℝ) (V : Set ℂ) (hV : IsOpen V) (hK : {z | foc z ≤ c} ⊆ V)
    (hf : DifferentiableOn ℂ f V) (hb : ∀ z, foc z = c → foc (f z) ≤ C) (z : ℂ) (hz : foc z ≤ c) :
    foc (f z) ≤ C := by
  let u : ℂ := f z - 1
  let v : ℂ := f z + 1
  let α : ℂ := if u = 0 then 0 else ((‖u‖ : ℝ) : ℂ) / u
  let β : ℂ := if v = 0 then 0 else ((‖v‖ : ℝ) : ℂ) / v
  have hunit : ∀ w : ℂ,
      let γ : ℂ := if w = 0 then 0 else ((‖w‖ : ℝ) : ℂ) / w
      ‖γ‖ ≤ 1 ∧ γ * w = ((‖w‖ : ℝ) : ℂ) := by
    intro w
    dsimp only
    by_cases hw : w = 0
    · rw [if_pos hw, hw]
      simp
    · rw [if_neg hw]
      constructor
      · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg w),
            div_self (norm_ne_zero_iff.mpr hw)]
      · exact div_mul_cancel₀ _ hw
  have hα : ‖α‖ ≤ 1 ∧ α * u = ((‖u‖ : ℝ) : ℂ) := hunit u
  have hβ : ‖β‖ ≤ 1 ∧ β * v = ((‖v‖ : ℝ) : ℂ) := hunit v
  let g : ℂ → ℂ := fun w => α * (f w - 1) + β * (f w + 1)
  have hg : DifferentiableOn ℂ g V :=
    ((differentiableOn_const α).mul (hf.sub (differentiableOn_const 1))).add
      ((differentiableOn_const β).mul (hf.add (differentiableOn_const 1)))
  have hgb : ∀ w, foc w = c → ‖g w‖ ≤ C := by
    intro w hw
    have hle : ‖g w‖ ≤ foc (f w) := by
      calc ‖g w‖ = ‖α * (f w - 1) + β * (f w + 1)‖ := rfl
        _ ≤ ‖α * (f w - 1)‖ + ‖β * (f w + 1)‖ := norm_add_le _ _
        _ = ‖α‖ * ‖f w - 1‖ + ‖β‖ * ‖f w + 1‖ := by rw [norm_mul, norm_mul]
        _ ≤ 1 * ‖f w - 1‖ + 1 * ‖f w + 1‖ :=
            add_le_add
              (mul_le_mul_of_nonneg_right hα.1 (norm_nonneg _))
              (mul_le_mul_of_nonneg_right hβ.1 (norm_nonneg _))
        _ = foc (f w) := by unfold foc; ring
    exact le_trans hle (hb w hw)
  have hgz : ‖g z‖ ≤ C := max_of_level g c C V hV hK hg hgb z hz
  have hgz_eq : g z = ((foc (f z) : ℝ) : ℂ) := by
    change α * u + β * v = ((‖u‖ + ‖v‖ : ℝ) : ℂ)
    rw [hα.2, hβ.2, Complex.ofReal_add]
  have hfoc_nn : 0 ≤ foc (f z) := add_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [hgz_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hfoc_nn] at hgz
  exact hgz

theorem arg_max (w : ℂ → ℂ) (c C : ℝ) (V : Set ℂ) (hV : IsOpen V) (hK : {z | foc z ≤ c} ⊆ V)
    (hw : DifferentiableOn ℂ w V) (hre : ∀ z ∈ V, 0 < (w z).re)
    (hb : ∀ z, foc z = c → |arg (w z)| ≤ C) (z : ℂ) (hz : foc z ≤ c) : |arg (w z)| ≤ C := by
  have hg_diff : ∀ s : ℂ, DifferentiableOn ℂ (fun u => Complex.exp (s * Complex.log (w u))) V := by
    intro s u hu
    have hw_at : DifferentiableAt ℂ w u := hw.differentiableAt (hV.mem_nhds hu)
    have hlog_at : DifferentiableAt ℂ (fun t => Complex.log (w t)) u :=
      DifferentiableAt.comp u
        (Complex.differentiableAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl (hre u hu))))
        hw_at
    have hmul_at : DifferentiableAt ℂ (fun t => s * Complex.log (w t)) u :=
      (differentiableAt_const s).mul hlog_at
    exact (DifferentiableAt.comp u (Complex.differentiable_exp _) hmul_at).differentiableWithinAt
  have hnorm_pos : ∀ u : ℂ, ‖Complex.exp (-I * Complex.log (w u))‖ = Real.exp (arg (w u)) := by
    intro u
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re, Complex.log_im]
  have hnorm_neg : ∀ u : ℂ, ‖Complex.exp (I * Complex.log (w u))‖ = Real.exp (-arg (w u)) := by
    intro u
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re, Complex.log_im]
  have hle_pos : arg (w z) ≤ C := by
    have hbound : ∀ u, foc u = c → ‖Complex.exp (-I * Complex.log (w u))‖ ≤ Real.exp C := by
      intro u hu
      rw [hnorm_pos u]
      exact Real.exp_le_exp.mpr (le_trans (le_abs_self _) (hb u hu))
    have hres := max_of_level (fun u => Complex.exp (-I * Complex.log (w u)))
      c (Real.exp C) V hV hK (hg_diff (-I)) hbound z hz
    rw [hnorm_pos z] at hres
    exact Real.exp_le_exp.mp hres
  have hle_neg : -arg (w z) ≤ C := by
    have hbound : ∀ u, foc u = c → ‖Complex.exp (I * Complex.log (w u))‖ ≤ Real.exp C := by
      intro u hu
      rw [hnorm_neg u]
      exact Real.exp_le_exp.mpr (le_trans (neg_le_abs _) (hb u hu))
    have hres := max_of_level (fun u => Complex.exp (I * Complex.log (w u)))
      c (Real.exp C) V hV hK (hg_diff I) hbound z hz
    rw [hnorm_neg z] at hres
    exact Real.exp_le_exp.mp hres
  exact abs_le.mpr ⟨by linarith, hle_pos⟩

theorem inside_quad (ρ : ℝ) (hρ : 1 < ρ) (z : ℂ) (h : foc z ≤ ρ + 1 / ρ) :
    (z.re / ((ρ + 1 / ρ) / 2)) ^ 2 + (z.im / ((ρ - 1 / ρ) / 2)) ^ 2 ≤ 1 := by
  set a := (ρ + 1 / ρ) / 2
  set b := (ρ - 1 / ρ) / 2
  set t := foc z / 2
  have hρ_pos : 0 < ρ := by linarith
  have hρ_ne : ρ ≠ 0 := ne_of_gt hρ_pos
  have hρ1 : 0 < ρ - 1 := by linarith
  have hρ2 : 0 < ρ + 1 := by linarith
  have ha_gt : 1 < a := by
    have h1 : a - 1 = (ρ - 1) ^ 2 / (2 * ρ) := by
      simp only [a]
      field_simp
      ring
    have h2 : 0 < (ρ - 1) ^ 2 / (2 * ρ) := by positivity
    linarith
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by
    have h1 : b = (ρ - 1) * (ρ + 1) / (2 * ρ) := by
      simp only [b]
      field_simp
      ring
    rw [h1]
    positivity
  have hab : a ^ 2 - b ^ 2 = 1 := by
    simp only [a, b]
    field_simp
    ring
  have ht_ge : 1 ≤ t := by
    have h2 := two_le_foc z
    simp only [t]
    linarith
  have ht_le : t ≤ a := by
    simp only [t, a]
    linarith
  obtain ⟨hid, hre⟩ := foc_ellipse_id z
  have hid' : t ^ 2 * z.im ^ 2 + (t ^ 2 - 1) * z.re ^ 2 = t ^ 2 * (t ^ 2 - 1) := hid
  have hre' : z.re ^ 2 ≤ t ^ 2 := hre
  have hkey : t ^ 2 * (a ^ 2 * b ^ 2 - b ^ 2 * z.re ^ 2 - a ^ 2 * z.im ^ 2) =
      (a ^ 2 - t ^ 2) * (a ^ 2 * t ^ 2 - z.re ^ 2) := by
    have hb2 : b ^ 2 = a ^ 2 - 1 := by linarith
    have hy2 : t ^ 2 * z.im ^ 2 = t ^ 2 * (t ^ 2 - 1) - (t ^ 2 - 1) * z.re ^ 2 := by linarith
    rw [hb2]
    calc t ^ 2 * (a ^ 2 * (a ^ 2 - 1) - (a ^ 2 - 1) * z.re ^ 2 - a ^ 2 * z.im ^ 2)
        = t ^ 2 * a ^ 2 * (a ^ 2 - 1) - t ^ 2 * (a ^ 2 - 1) * z.re ^ 2
          - a ^ 2 * (t ^ 2 * z.im ^ 2) := by ring
      _ = t ^ 2 * a ^ 2 * (a ^ 2 - 1) - t ^ 2 * (a ^ 2 - 1) * z.re ^ 2
          - a ^ 2 * (t ^ 2 * (t ^ 2 - 1) - (t ^ 2 - 1) * z.re ^ 2) := by rw [hy2]
      _ = (a ^ 2 - t ^ 2) * (a ^ 2 * t ^ 2 - z.re ^ 2) := by ring
  have hnonneg : 0 ≤ a ^ 2 * b ^ 2 - b ^ 2 * z.re ^ 2 - a ^ 2 * z.im ^ 2 := by
    have hf1 : 0 ≤ a ^ 2 - t ^ 2 := by nlinarith
    have ha2 : 1 ≤ a ^ 2 := by nlinarith
    have ht2_nn : 0 ≤ t ^ 2 := sq_nonneg t
    have hf2 : 0 ≤ a ^ 2 * t ^ 2 - z.re ^ 2 := by nlinarith
    have hprod : 0 ≤ t ^ 2 * (a ^ 2 * b ^ 2 - b ^ 2 * z.re ^ 2 - a ^ 2 * z.im ^ 2) := by
      rw [hkey]
      exact mul_nonneg hf1 hf2
    have ht2 : 0 < t ^ 2 := by nlinarith
    exact nonneg_of_mul_nonneg_right hprod ht2
  have ha_ne : a ≠ 0 := ne_of_gt ha_pos
  have hb_ne : b ≠ 0 := ne_of_gt hb_pos
  have hdiv : (z.re / a) ^ 2 + (z.im / b) ^ 2 =
      (b ^ 2 * z.re ^ 2 + a ^ 2 * z.im ^ 2) / (a ^ 2 * b ^ 2) := by
    field_simp
  rw [hdiv, div_le_one (by positivity)]
  linarith

theorem level_param (ρ : ℝ) (hρ : 1 < ρ) (z : ℂ) (h : foc z = ρ + 1 / ρ) (hz : 0 ≤ z.im) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ Real.pi ∧
      z = ⟨(ρ + 1 / ρ) / 2 * Real.cos θ, (ρ - 1 / ρ) / 2 * Real.sin θ⟩ := by
  set a := (ρ + 1 / ρ) / 2
  set b := (ρ - 1 / ρ) / 2
  have hρ_pos : 0 < ρ := by linarith
  have hρ_ne : ρ ≠ 0 := ne_of_gt hρ_pos
  have hρ1 : 0 < ρ - 1 := by linarith
  have hρ2 : 0 < ρ + 1 := by linarith
  have ha_gt : 1 < a := by
    have h1 : a - 1 = (ρ - 1) ^ 2 / (2 * ρ) := by
      simp only [a]
      field_simp
      ring
    have h2 : 0 < (ρ - 1) ^ 2 / (2 * ρ) := by positivity
    linarith
  have ha_pos : 0 < a := by linarith
  have ha_ne : a ≠ 0 := ne_of_gt ha_pos
  have hb_pos : 0 < b := by
    have h1 : b = (ρ - 1) * (ρ + 1) / (2 * ρ) := by
      simp only [b]
      field_simp
      ring
    rw [h1]
    positivity
  have hb_ne : b ≠ 0 := ne_of_gt hb_pos
  have hab : a ^ 2 - b ^ 2 = 1 := by
    simp only [a, b]
    field_simp
    ring
  have hta : foc z / 2 = a := by
    simp only [a]
    linarith
  obtain ⟨hid, hre⟩ := foc_ellipse_id z
  rw [hta] at hid hre
  have hquad : (z.re / a) ^ 2 + (z.im / b) ^ 2 = 1 := by
    have hb2 : b ^ 2 = a ^ 2 - 1 := by linarith
    have hid2 : a ^ 2 * z.im ^ 2 + b ^ 2 * z.re ^ 2 = a ^ 2 * b ^ 2 := by
      rw [hb2]
      linarith
    have hdiv : (z.re / a) ^ 2 + (z.im / b) ^ 2 =
        (b ^ 2 * z.re ^ 2 + a ^ 2 * z.im ^ 2) / (a ^ 2 * b ^ 2) := by
      field_simp
    rw [hdiv, show b ^ 2 * z.re ^ 2 + a ^ 2 * z.im ^ 2 = a ^ 2 * b ^ 2 by linarith]
    exact div_self (ne_of_gt (by positivity))
  have hlo : -1 ≤ z.re / a := by
    rw [le_div_iff₀ ha_pos]
    nlinarith
  have hhi : z.re / a ≤ 1 := by
    rw [div_le_iff₀ ha_pos]
    nlinarith
  refine ⟨Real.arccos (z.re / a), Real.arccos_nonneg _, Real.arccos_le_pi _, ?_⟩
  apply Complex.ext
  · dsimp only
    rw [Real.cos_arccos hlo hhi, mul_div_cancel₀ _ ha_ne]
  · dsimp only
    rw [Real.sin_arccos]
    have h1 : 1 - (z.re / a) ^ 2 = (z.im / b) ^ 2 := by linarith
    rw [h1, Real.sqrt_sq (div_nonneg hz (le_of_lt hb_pos)), mul_div_cancel₀ _ hb_ne]

theorem half_sum_bound (s q : ℝ) (hs : 2 ≤ s) (h : s / 2 + Real.sqrt ((s / 2) ^ 2 - 1) ≤ q) :
    1 ≤ q ∧ s ≤ q + 1 / q := by
  set t := s / 2
  set m := t + Real.sqrt (t ^ 2 - 1)
  have ht : 1 ≤ t := by
    simp only [t]
    linarith
  have hsqrt_nn : 0 ≤ Real.sqrt (t ^ 2 - 1) := Real.sqrt_nonneg _
  have hm_ge : 1 ≤ m := by
    simp only [m]
    linarith
  have hq_ge : 1 ≤ q := le_trans hm_ge h
  have hm_pos : 0 < m := by linarith
  have hq_pos : 0 < q := by linarith
  have hm_ne : m ≠ 0 := ne_of_gt hm_pos
  have hq_ne : q ≠ 0 := ne_of_gt hq_pos
  have hsq : Real.sqrt (t ^ 2 - 1) ^ 2 = t ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hm_quad : m ^ 2 + 1 = s * m := by
    calc m ^ 2 + 1
        = (t + Real.sqrt (t ^ 2 - 1)) ^ 2 + 1 := rfl
      _ = t ^ 2 + 2 * t * Real.sqrt (t ^ 2 - 1) + Real.sqrt (t ^ 2 - 1) ^ 2 + 1 := by ring
      _ = t ^ 2 + 2 * t * Real.sqrt (t ^ 2 - 1) + (t ^ 2 - 1) + 1 := by rw [hsq]
      _ = (2 * t) * (t + Real.sqrt (t ^ 2 - 1)) := by ring
      _ = s * m := by simp only [t, m]; ring
  have hm_id : m + 1 / m = s := by
    apply mul_right_cancel₀ hm_ne
    calc (m + 1 / m) * m = m ^ 2 + 1 := by field_simp
      _ = s * m := hm_quad
  have hmono : m + 1 / m ≤ q + 1 / q := by
    have hdiff : (q + 1 / q) - (m + 1 / m) = (q - m) * (q * m - 1) / (q * m) := by
      field_simp
      ring
    have h1 : 0 ≤ q - m := by linarith
    have h2 : 0 ≤ q * m - 1 := by nlinarith
    have h3 : 0 ≤ (q - m) * (q * m - 1) / (q * m) := div_nonneg (mul_nonneg h1 h2) (by positivity)
    linarith
  exact ⟨hq_ge, by linarith⟩

end holds.enclosures.ellipsemax
