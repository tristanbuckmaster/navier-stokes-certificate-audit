import Audit.Common.ExteriorForm.Line
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The inequality with the constant 2 outside a square (`ExteriorForm.md`, step 4)

`Ω = {r, z > 0 : r > H or z > H}`, `f : Ω → ℂ`, all integrals with the weight `r`.

## The class of functions

`f`, `fr`, `fz` are functions of `(r, z)`. `LineRegular H f fr fz` says: on almost every horizontal line and on
almost every vertical line, `f` is the integral of `fr` (of `fz`) between any two points of the part of the line
inside `Ω`. So `f` is locally absolutely continuous on almost every line, and `fr`, `fz` are its derivatives there.
Nothing is asked at the axis and nothing on the two sides of the square. In (i), `ZeroOnPlane` says in addition that
on almost every vertical line `r > H` the function is the integral of `fz` from `z = 0`: so `f → 0` as `z → 0`.

## Why the use in step 5 falls under it

Step 5 applies the lemma to the components `v_j(r, z)` of the Fourier coefficient of a label with `n = 0` of the
field `U`. By (E2), `U`, `∇U`, `∇²U` are square-integrable on ℝ³, so `v_j` is in H² on every bounded part of the half
plane `r > 0` away from the axis, `z ∈ ℝ`, with a continuous representative, and `v_j`, `∂_r v_j`, `∂_z v_j`, `v_j/R`
are square-integrable on `Ω`. For `v₀`, `v₁` also `v_j/r` is, because it is a part of the gradient `s`: they take (ii).
A function of class H¹_loc has a representative that is absolutely
continuous on almost every line parallel to an axis, and its classical derivatives there are the weak ones (the ACL
property; it is not proved here, Mathlib has no such theorem). Here that representative is the continuous one.
`v_z` is odd in `z` for `n = 0`, hence `v_z(r, 0) = 0`, and `v_z(r, b) = ∫₀ᵇ ∂_z v_z`. This is `ZeroOnPlane`.
As a check that the class is not empty or narrow, `LineRegular.of_contDiff` shows that it contains every C¹ function.

## The proof

No divergence theorem in the plane is used. With `F = ∇log(z/R²)` in (i) and `F = ∇log(r/R²)` in (ii), the
inequality `|∂f − f F|² ≥ 0` is used for each direction alone, on each line (`Line.lean`). The two potentials
add up to `-2/R²` in (i) and to `1/r² - 2/R²` in (ii). At infinity (and at the axis in (ii)) the boundary terms are
small along a sequence, because `∫ dt/t` diverges.
-/

namespace Common.ExteriorForm

open MeasureTheory Set Filter Line
open scoped Topology

/-- The part of the quarter plane outside the square `[0, H]²`. `p.1` is `r`, `p.2` is `z`. -/
def outside (H : ℝ) : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2 ∧ (H < p.1 ∨ H < p.2)}

/-- `f` is absolutely continuous on almost every line of `outside H`, with the derivatives `fr` and `fz`. -/
structure LineRegular (H : ℝ) (f fr fz : ℝ → ℝ → ℂ) : Prop where
  in_r : ∀ᵐ z : ℝ, 0 < z → ∀ a b : ℝ, 0 < a → (H < a ∨ H < z) → a ≤ b →
    IntervalIntegrable (fun r => fr r z) volume a b ∧ f b z - f a z = ∫ r in a..b, fr r z
  in_z : ∀ᵐ r : ℝ, 0 < r → ∀ a b : ℝ, 0 < a → (H < r ∨ H < a) → a ≤ b →
    IntervalIntegrable (fun z => fz r z) volume a b ∧ f r b - f r a = ∫ z in a..b, fz r z

/-- `f = 0` on the plane `z = 0`, right of the square: on almost every vertical line `r > H`, `f` is the integral of
`fz` from `0`. -/
def ZeroOnPlane (H : ℝ) (f fz : ℝ → ℝ → ℂ) : Prop :=
  ∀ᵐ r : ℝ, H < r → ∀ b : ℝ, 0 < b →
    IntervalIntegrable (fun z => fz r z) volume 0 b ∧ f r b = ∫ z in (0:ℝ)..b, fz r z

/-- Every C¹ function is in the class; if it vanishes on `z = 0` it satisfies the condition of (i). -/
theorem LineRegular.of_contDiff (H : ℝ) {f : ℝ → ℝ → ℂ}
    (hf : ContDiff ℝ 1 (fun p : ℝ × ℝ => f p.1 p.2)) :
    LineRegular H f (fun r z => deriv (fun s => f s z) r) (fun r z => deriv (fun s => f r s) z) ∧
      ((∀ r, f r 0 = 0) → ZeroOnPlane H f (fun r z => deriv (fun s => f r s) z)) := by
  have key : ∀ g : ℝ → ℂ, ContDiff ℝ 1 g → ∀ a b : ℝ,
      IntervalIntegrable (deriv g) volume a b ∧ g b - g a = ∫ t in a..b, deriv g t := by
    intro g hg a b
    have hi : IntervalIntegrable (deriv g) volume a b := (hg.continuous_deriv le_rfl).intervalIntegrable a b
    exact ⟨hi, (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => (hg.differentiable one_ne_zero t).hasDerivAt) hi).symm⟩
  have hr : ∀ z, ContDiff ℝ 1 (fun s => f s z) := fun z => hf.comp (contDiff_id.prodMk contDiff_const)
  have hz : ∀ r, ContDiff ℝ 1 (fun s => f r s) := fun r => hf.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨⟨Eventually.of_forall fun z _ a b _ _ _ => key _ (hr z) a b,
    Eventually.of_forall fun r _ a b _ _ _ => key _ (hz r) a b⟩, fun h0 => ?_⟩
  refine Eventually.of_forall fun r _ b _ => ?_
  have := key _ (hz r) 0 b
  exact ⟨this.1, by simpa [h0 r] using this.2⟩

/-! ## The region -/

/-- Where the part of a line inside `outside H` begins, for the line at the distance `s` from the other side. -/
private noncomputable def start (H s : ℝ) : ℝ := if H < s then 0 else H

private lemma measurableSet_outside (H : ℝ) : MeasurableSet (outside H) :=
  (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_const measurable_snd).inter
      ((measurableSet_lt measurable_const measurable_fst).union
        (measurableSet_lt measurable_const measurable_snd)))

private lemma start_nonneg {H : ℝ} (hH : 0 < H) (s : ℝ) : 0 ≤ start H s := by
  unfold start; split_ifs <;> linarith

private lemma of_start_lt {H s t : ℝ} (hH : 0 < H) (h : start H s < t) : 0 < t ∧ (H < t ∨ H < s) := by
  refine ⟨lt_of_le_of_lt (start_nonneg hH s) h, ?_⟩
  unfold start at h; split_ifs at h with hs
  · exact Or.inr hs
  · exact Or.inl h

private lemma section_r {H z : ℝ} (hH : 0 < H) (hz : 0 < z) (G : ℝ × ℝ → ℝ) :
    (fun r => (outside H).indicator G (r, z)) = (Ioi (start H z)).indicator (fun r => G (r, z)) := by
  have h : ∀ r, (r, z) ∈ outside H ↔ r ∈ Ioi (start H z) := by
    intro r
    refine ⟨fun h => ?_, fun h => ⟨(of_start_lt hH h).1, hz, (of_start_lt hH h).2⟩⟩
    obtain ⟨h1, _, h3⟩ := h
    show start H z < r
    unfold start; split_ifs with hs
    · exact h1
    · exact h3.resolve_right hs
  funext r
  by_cases hr : r ∈ Ioi (start H z)
  · rw [indicator_of_mem hr, indicator_of_mem ((h r).2 hr)]
  · rw [indicator_of_notMem hr, indicator_of_notMem (mt (h r).1 hr)]

private lemma section_z {H r : ℝ} (hH : 0 < H) (hr : 0 < r) (G : ℝ × ℝ → ℝ) :
    (fun z => (outside H).indicator G (r, z)) = (Ioi (start H r)).indicator (fun z => G (r, z)) := by
  have h : ∀ z, (r, z) ∈ outside H ↔ z ∈ Ioi (start H r) := by
    intro z
    refine ⟨fun h => ?_, fun h => ⟨hr, (of_start_lt hH h).1, (of_start_lt hH h).2.symm⟩⟩
    obtain ⟨_, h2, h3⟩ := h
    show start H r < z
    unfold start; split_ifs with hs
    · exact h2
    · exact h3.resolve_left hs
  funext z
  by_cases hz : z ∈ Ioi (start H r)
  · rw [indicator_of_mem hz, indicator_of_mem ((h z).2 hz)]
  · rw [indicator_of_notMem hz, indicator_of_notMem (mt (h z).1 hz)]

private lemma lines_r {H : ℝ} (hH : 0 < H) {G : ℝ × ℝ → ℝ} (hG : IntegrableOn G (outside H)) :
    ∀ᵐ z : ℝ, 0 < z → IntegrableOn (fun r => G (r, z)) (Ioi (start H z)) := by
  have h : Integrable ((outside H).indicator G) ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    rw [← Measure.volume_eq_prod]
    exact (integrable_indicator_iff (measurableSet_outside H)).2 hG
  filter_upwards [h.prod_left_ae] with z hz hz0
  rw [section_r hH hz0] at hz
  exact (integrable_indicator_iff measurableSet_Ioi).1 hz

private lemma lines_z {H : ℝ} (hH : 0 < H) {G : ℝ × ℝ → ℝ} (hG : IntegrableOn G (outside H)) :
    ∀ᵐ r : ℝ, 0 < r → IntegrableOn (fun z => G (r, z)) (Ioi (start H r)) := by
  have h : Integrable ((outside H).indicator G) ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    rw [← Measure.volume_eq_prod]
    exact (integrable_indicator_iff (measurableSet_outside H)).2 hG
  filter_upwards [h.prod_right_ae] with r hr hr0
  rw [section_z hH hr0] at hr
  exact (integrable_indicator_iff measurableSet_Ioi).1 hr

private lemma nonneg_of_lines_r {H : ℝ} (hH : 0 < H) {G : ℝ × ℝ → ℝ} (hG : IntegrableOn G (outside H))
    (h : ∀ᵐ z : ℝ, 0 < z → 0 ≤ ∫ r in Ioi (start H z), G (r, z)) : 0 ≤ ∫ p in outside H, G p := by
  have hi : Integrable ((outside H).indicator G) ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    rw [← Measure.volume_eq_prod]
    exact (integrable_indicator_iff (measurableSet_outside H)).2 hG
  rw [← integral_indicator (measurableSet_outside H), Measure.volume_eq_prod, integral_prod_symm _ hi]
  refine integral_nonneg_of_ae ?_
  filter_upwards [h] with z hz
  show 0 ≤ ∫ r, (outside H).indicator G (r, z)
  by_cases hz0 : 0 < z
  · rw [section_r hH hz0, integral_indicator measurableSet_Ioi]
    exact hz hz0
  · have h0 : ∀ r, (outside H).indicator G (r, z) = 0 := fun r => indicator_of_notMem (fun hm => hz0 hm.2.1) _
    simp [h0]

private lemma nonneg_of_lines_z {H : ℝ} (hH : 0 < H) {G : ℝ × ℝ → ℝ} (hG : IntegrableOn G (outside H))
    (h : ∀ᵐ r : ℝ, 0 < r → 0 ≤ ∫ z in Ioi (start H r), G (r, z)) : 0 ≤ ∫ p in outside H, G p := by
  have hi : Integrable ((outside H).indicator G) ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    rw [← Measure.volume_eq_prod]
    exact (integrable_indicator_iff (measurableSet_outside H)).2 hG
  rw [← integral_indicator (measurableSet_outside H), Measure.volume_eq_prod, integral_prod _ hi]
  refine integral_nonneg_of_ae ?_
  filter_upwards [h] with r hr
  show 0 ≤ ∫ z, (outside H).indicator G (r, z)
  by_cases hr0 : 0 < r
  · rw [section_z hH hr0, integral_indicator measurableSet_Ioi]
    exact hr hr0
  · have h0 : ∀ z, (outside H).indicator G (r, z) = 0 := fun z => indicator_of_notMem (fun hm => hr0 hm.1) _
    simp [h0]

private lemma times_bounded {H C : ℝ} {h b : ℝ × ℝ → ℝ} (hh : IntegrableOn h (outside H)) (hb : Measurable b)
    (hC : ∀ p ∈ outside H, |b p| ≤ C) : IntegrableOn (fun p => h p * b p) (outside H) := by
  refine Integrable.mul_bdd (c := C) hh hb.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_outside H)] with p hp
  exact hC p hp

/-! ## The lemma -/

/-- Step 4, (i). -/
private lemma square_one {H : ℝ} (hH : 0 < H) {f fr fz : ℝ → ℝ → ℂ} (hac : LineRegular H f fr fz)
    (hfr : IntegrableOn (fun p : ℝ × ℝ => p.1 * ‖fr p.1 p.2‖ ^ 2) (outside H))
    (hfz : IntegrableOn (fun p : ℝ × ℝ => p.1 * ‖fz p.1 p.2‖ ^ 2) (outside H))
    (hfR : IntegrableOn (fun p : ℝ × ℝ => p.1 * (‖f p.1 p.2‖ ^ 2 / (p.1 ^ 2 + p.2 ^ 2))) (outside H))
    (h0 : ZeroOnPlane H f fz) :
    2 * ∫ p in outside H, p.1 * (‖f p.1 p.2‖ ^ 2 / (p.1 ^ 2 + p.2 ^ 2))
      ≤ ∫ p in outside H, p.1 * (‖fr p.1 p.2‖ ^ 2 + ‖fz p.1 p.2‖ ^ 2) := by
  -- the two potentials
  set Vr : ℝ → ℝ → ℝ := fun r z => 4 * (r ^ 2 - z ^ 2) / (r ^ 2 + z ^ 2) ^ 2 with hVr
  set Vz : ℝ → ℝ → ℝ := fun r z => (2 * z ^ 2 - 6 * r ^ 2) / (r ^ 2 + z ^ 2) ^ 2 with hVz
  set Gr : ℝ × ℝ → ℝ := fun p => p.1 * ‖fr p.1 p.2‖ ^ 2 + p.1 * Vr p.1 p.2 * ‖f p.1 p.2‖ ^ 2 with hGr
  set Gz : ℝ × ℝ → ℝ := fun p => p.1 * ‖fz p.1 p.2‖ ^ 2 + p.1 * Vz p.1 p.2 * ‖f p.1 p.2‖ ^ 2 with hGz
  have iGr : IntegrableOn Gr (outside H) := by
    have h1 := times_bounded (C := 4) (b := fun p => 4 * (p.1 ^ 2 - p.2 ^ 2) / (p.1 ^ 2 + p.2 ^ 2)) hfR
      (by fun_prop) (fun p hp => by
        have hr : 0 < p.1 := hp.1
        have hR : 0 < p.1 ^ 2 + p.2 ^ 2 := by positivity
        rw [abs_div, abs_of_pos hR, div_le_iff₀ hR, abs_le]
        constructor <;> nlinarith [sq_nonneg p.1, sq_nonneg p.2])
    refine (hfr.add h1).congr_fun (fun p hp => ?_) (measurableSet_outside H)
    have hr : 0 < p.1 := hp.1
    have hR : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := by positivity
    simp only [Pi.add_apply, hGr, hVr]
    field_simp
  have iGz : IntegrableOn Gz (outside H) := by
    have h1 := times_bounded (C := 6) (b := fun p => (2 * p.2 ^ 2 - 6 * p.1 ^ 2) / (p.1 ^ 2 + p.2 ^ 2)) hfR
      (by fun_prop) (fun p hp => by
        have hr : 0 < p.1 := hp.1
        have hR : 0 < p.1 ^ 2 + p.2 ^ 2 := by positivity
        rw [abs_div, abs_of_pos hR, div_le_iff₀ hR, abs_le]
        constructor <;> nlinarith [sq_nonneg p.1, sq_nonneg p.2])
    refine (hfz.add h1).congr_fun (fun p hp => ?_) (measurableSet_outside H)
    have hr : 0 < p.1 := hp.1
    have hR : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := by positivity
    simp only [Pi.add_apply, hGz, hVz]
    field_simp
  have Ar : 0 ≤ ∫ p in outside H, Gr p := by
    refine nonneg_of_lines_r hH iGr ?_
    filter_upwards [hac.in_r, lines_r hH iGr, lines_r hH hfR] with z hz1 hz2 hz3 hz
    have hz' : z ≠ 0 := hz.ne'
    refine halfline_nonneg (c := start H z) (g := fun r => f r z) (g' := fun r => fr r z) (A := fun t => t)
      (Q := fun t => t * Vr t z) (w := fun t => -2 * t ^ 2 / (t ^ 2 + z ^ 2))
      (w' := fun t => -4 * t * z ^ 2 / (t ^ 2 + z ^ 2) ^ 2) ?_ ?_ ?_ ?_ (hz2 hz) ?_ ?_
    · intro a b ha hab
      exact hz1 hz a b (of_start_lt hH ha).1 (of_start_lt hH ha).2 hab
    · exact ContDiffOn.div (by fun_prop) (by fun_prop) (fun t _ => by positivity)
    · intro t _
      have hR : t ^ 2 + z ^ 2 ≠ 0 := by positivity
      refine (((hasDerivAt_pow 2 t).const_mul (-2)).div ((hasDerivAt_pow 2 t).add_const (z ^ 2)) hR).congr_deriv ?_
      field_simp
      ring
    · intro t ht
      have ht0 : 0 < t := (of_start_lt hH ht).1
      have hR : t ^ 2 + z ^ 2 ≠ 0 := by positivity
      refine ⟨ht0, le_of_eq ?_⟩
      simp only [hVr]
      field_simp
      ring
    · intro ε hε
      refine (Eventually.of_forall fun x => ?_).frequently
      have h1 : -2 * x ^ 2 / (x ^ 2 + z ^ 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg x]) (by positivity)
      exact (mul_nonpos_of_nonpos_of_nonneg h1 (sq_nonneg _)).trans hε.le
    · refine up_bounded (hz3 hz) (C := 2) two_pos (fun t _ => ?_)
      have hR : 0 < t ^ 2 + z ^ 2 := by positivity
      rw [abs_div, abs_of_pos hR, div_le_iff₀ hR, abs_le]
      constructor <;> nlinarith [sq_nonneg t, sq_nonneg z]
  have Az : 0 ≤ ∫ p in outside H, Gz p := by
    refine nonneg_of_lines_z hH iGz ?_
    filter_upwards [hac.in_z, h0, lines_z hH iGz, lines_z hH hfR, lines_z hH hfz] with r hr1 hr0 hr2 hr3 hr4 hr
    have hr' : r ≠ 0 := hr.ne'
    refine halfline_nonneg (c := start H r) (g := fun z => f r z) (g' := fun z => fz r z) (A := fun _ => r)
      (Q := fun t => r * Vz r t) (w := fun t => r * (r ^ 2 - t ^ 2) / (t * (r ^ 2 + t ^ 2)))
      (w' := fun t => r * (-1 / t ^ 2 - 2 * (r ^ 2 - t ^ 2) / (r ^ 2 + t ^ 2) ^ 2)) ?_ ?_ ?_ ?_ (hr2 hr) ?_ ?_
    · intro a b ha hab
      exact hr1 hr a b (of_start_lt hH ha).1 (of_start_lt hH ha).2.symm hab
    · refine ContDiffOn.div (by fun_prop) (by fun_prop) (fun t ht => ?_)
      have ht0 : 0 < t := (of_start_lt hH ht).1
      positivity
    · intro t ht
      have ht0 : 0 < t := (of_start_lt hH ht).1
      have ht' : t ≠ 0 := ht0.ne'
      have hR : r ^ 2 + t ^ 2 ≠ 0 := by positivity
      have h1 : HasDerivAt (fun t => r * (r ^ 2 - t ^ 2)) (r * -(2 * t ^ (2 - 1))) t :=
        ((hasDerivAt_pow 2 t).const_sub (r ^ 2)).const_mul r
      have h2 : HasDerivAt (fun t => t * (r ^ 2 + t ^ 2)) (1 * (r ^ 2 + t ^ 2) + t * (2 * t ^ (2 - 1))) t :=
        (hasDerivAt_id' t).mul ((hasDerivAt_pow 2 t).const_add (r ^ 2))
      refine (h1.div h2 (mul_ne_zero ht' hR)).congr_deriv ?_
      field_simp
      ring
    · intro t ht
      have ht0 : 0 < t := (of_start_lt hH ht).1
      have ht' : t ≠ 0 := ht0.ne'
      have hR : r ^ 2 + t ^ 2 ≠ 0 := by positivity
      refine ⟨hr, le_of_eq ?_⟩
      simp only [hVz]
      field_simp
      ring
    · intro ε hε
      by_cases hs : H < r
      · have hc : start H r = 0 := if_pos hs
        rw [hc]
        have h2 : IntegrableOn (fun t => ‖fz r t‖ ^ 2) (Ioi 0) := by
          have h3 := hr4 hr
          rw [hc] at h3
          refine IntegrableOn.congr_fun (h3.const_mul r⁻¹) (fun t _ => ?_) measurableSet_Ioi
          show r⁻¹ * (r * ‖fz r t‖ ^ 2) = ‖fz r t‖ ^ 2
          rw [inv_mul_cancel_left₀ hr']
        refine Eventually.frequently ?_
        filter_upwards [near_plane (hr0 hs) h2 hr ε hε, self_mem_nhdsWithin] with x hx hx0
        have hx0 : (0:ℝ) < x := hx0
        refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) hx
        have hR : 0 < r ^ 2 + x ^ 2 := by positivity
        rw [div_le_div_iff₀ (mul_pos hx0 hR) hx0]
        nlinarith [mul_nonneg (mul_nonneg hr.le hx0.le) (sq_nonneg x)]
      · have hc : start H r = H := if_neg hs
        rw [hc]
        refine Eventually.frequently ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        have hx : H < x := hx
        have hrx : r ≤ x := (not_lt.1 hs).trans hx.le
        have hx0 : 0 < x := hH.trans hx
        have h1 : r * (r ^ 2 - x ^ 2) / (x * (r ^ 2 + x ^ 2)) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos hr.le (sub_nonpos.2 (pow_le_pow_left₀ hr.le hrx 2)))
            (by positivity)
        exact (mul_nonpos_of_nonpos_of_nonneg h1 (sq_nonneg _)).trans hε.le
    · refine up_decay hr (hr3 hr) (C := r) hr (fun t ht => ?_)
      have ht0 : 0 < t := lt_of_lt_of_le hr ht
      have hR : 0 < r ^ 2 + t ^ 2 := by positivity
      have h1 : r ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hr.le ht 2
      rw [abs_div, abs_of_pos (mul_pos ht0 hR), abs_mul, abs_of_pos hr,
        abs_of_nonpos (sub_nonpos.2 h1), div_le_div_iff₀ (mul_pos ht0 hR) ht0]
      nlinarith [mul_nonneg (mul_nonneg hr.le ht0.le) (sq_nonneg r)]
  have hsum : (∫ p in outside H, Gr p) + (∫ p in outside H, Gz p)
      = (∫ p in outside H, p.1 * (‖fr p.1 p.2‖ ^ 2 + ‖fz p.1 p.2‖ ^ 2))
        - 2 * ∫ p in outside H, p.1 * (‖f p.1 p.2‖ ^ 2 / (p.1 ^ 2 + p.2 ^ 2)) := by
    have h1 : IntegrableOn (fun p : ℝ × ℝ => p.1 * (‖fr p.1 p.2‖ ^ 2 + ‖fz p.1 p.2‖ ^ 2)) (outside H) :=
      (hfr.add hfz).congr_fun (fun p _ => by simp only [Pi.add_apply]; ring) (measurableSet_outside H)
    rw [← integral_add iGr iGz, ← integral_const_mul, ← integral_sub h1 (hfR.const_mul 2)]
    refine setIntegral_congr_fun (measurableSet_outside H) (fun p hp => ?_)
    have hr : 0 < p.1 := hp.1
    have hR : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := by positivity
    simp only [hGr, hGz, hVr, hVz]
    field_simp
    ring
  linarith

/-- Step 4, (ii). -/
private lemma square_two {H : ℝ} (hH : 0 < H) {f fr fz : ℝ → ℝ → ℂ} (hac : LineRegular H f fr fz)
    (hfr : IntegrableOn (fun p : ℝ × ℝ => p.1 * ‖fr p.1 p.2‖ ^ 2) (outside H))
    (hfz : IntegrableOn (fun p : ℝ × ℝ => p.1 * ‖fz p.1 p.2‖ ^ 2) (outside H))
    (hfR : IntegrableOn (fun p : ℝ × ℝ => p.1 * (‖f p.1 p.2‖ ^ 2 / (p.1 ^ 2 + p.2 ^ 2))) (outside H))
    (hfa : IntegrableOn (fun p : ℝ × ℝ => p.1 * (‖f p.1 p.2‖ ^ 2 / p.1 ^ 2)) (outside H)) :
    2 * ∫ p in outside H, p.1 * (‖f p.1 p.2‖ ^ 2 / (p.1 ^ 2 + p.2 ^ 2))
      ≤ ∫ p in outside H, p.1 * (‖fr p.1 p.2‖ ^ 2 + ‖fz p.1 p.2‖ ^ 2 + ‖f p.1 p.2‖ ^ 2 / p.1 ^ 2) := by
  set Vr : ℝ → ℝ → ℝ := fun r z => 1 / r ^ 2 - 8 * z ^ 2 / (r ^ 2 + z ^ 2) ^ 2 with hVr
  set Vz : ℝ → ℝ → ℝ := fun r z => (6 * z ^ 2 - 2 * r ^ 2) / (r ^ 2 + z ^ 2) ^ 2 with hVz
  set Gr : ℝ × ℝ → ℝ := fun p => p.1 * ‖fr p.1 p.2‖ ^ 2 + p.1 * Vr p.1 p.2 * ‖f p.1 p.2‖ ^ 2 with hGr
  set Gz : ℝ × ℝ → ℝ := fun p => p.1 * ‖fz p.1 p.2‖ ^ 2 + p.1 * Vz p.1 p.2 * ‖f p.1 p.2‖ ^ 2 with hGz
  have iGr : IntegrableOn Gr (outside H) := by
    have h1 := times_bounded (C := 8) (b := fun p => -(8 * p.2 ^ 2) / (p.1 ^ 2 + p.2 ^ 2)) hfR
      (by fun_prop) (fun p hp => by
        have hr : 0 < p.1 := hp.1
        have hR : 0 < p.1 ^ 2 + p.2 ^ 2 := by positivity
        rw [abs_div, abs_of_pos hR, div_le_iff₀ hR, abs_le]
        constructor <;> nlinarith [sq_nonneg p.1, sq_nonneg p.2])
    refine ((hfr.add hfa).add h1).congr_fun (fun p hp => ?_) (measurableSet_outside H)
    have hr : p.1 ≠ 0 := hp.1.ne'
    have hr0 : 0 < p.1 := hp.1
    have hR : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := by positivity
    simp only [Pi.add_apply, hGr, hVr]
    field_simp
    ring
  have iGz : IntegrableOn Gz (outside H) := by
    have h1 := times_bounded (C := 6) (b := fun p => (6 * p.2 ^ 2 - 2 * p.1 ^ 2) / (p.1 ^ 2 + p.2 ^ 2)) hfR
      (by fun_prop) (fun p hp => by
        have hr : 0 < p.1 := hp.1
        have hR : 0 < p.1 ^ 2 + p.2 ^ 2 := by positivity
        rw [abs_div, abs_of_pos hR, div_le_iff₀ hR, abs_le]
        constructor <;> nlinarith [sq_nonneg p.1, sq_nonneg p.2])
    refine (hfz.add h1).congr_fun (fun p hp => ?_) (measurableSet_outside H)
    have hr : 0 < p.1 := hp.1
    have hR : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := by positivity
    simp only [Pi.add_apply, hGz, hVz]
    field_simp
  have Ar : 0 ≤ ∫ p in outside H, Gr p := by
    refine nonneg_of_lines_r hH iGr ?_
    filter_upwards [hac.in_r, lines_r hH iGr, lines_r hH hfR, lines_r hH hfa] with z hz1 hz2 hz3 hz4 hz
    have hz' : z ≠ 0 := hz.ne'
    refine halfline_nonneg (c := start H z) (g := fun r => f r z) (g' := fun r => fr r z) (A := fun t => t)
      (Q := fun t => t * Vr t z) (w := fun t => (z ^ 2 - t ^ 2) / (t ^ 2 + z ^ 2))
      (w' := fun t => -4 * t * z ^ 2 / (t ^ 2 + z ^ 2) ^ 2) ?_ ?_ ?_ ?_ (hz2 hz) ?_ ?_
    · intro a b ha hab
      exact hz1 hz a b (of_start_lt hH ha).1 (of_start_lt hH ha).2 hab
    · exact ContDiffOn.div (by fun_prop) (by fun_prop) (fun t _ => by positivity)
    · intro t _
      have hR : t ^ 2 + z ^ 2 ≠ 0 := by positivity
      refine (((hasDerivAt_pow 2 t).const_sub (z ^ 2)).div ((hasDerivAt_pow 2 t).add_const (z ^ 2)) hR).congr_deriv ?_
      field_simp
      ring
    · intro t ht
      have ht0 : 0 < t := (of_start_lt hH ht).1
      have ht' : t ≠ 0 := ht0.ne'
      have hR : t ^ 2 + z ^ 2 ≠ 0 := by positivity
      refine ⟨ht0, le_of_eq ?_⟩
      simp only [hVr]
      field_simp
      ring
    · intro ε hε
      by_cases hs : H < z
      · have hc : start H z = 0 := if_pos hs
        rw [hc]
        have h2 : IntegrableOn (fun t => ‖f t z‖ ^ 2 * t⁻¹) (Ioi 0) := by
          have h3 := hz4 hz
          rw [hc] at h3
          refine h3.congr_fun (fun t ht => ?_) measurableSet_Ioi
          have ht' : t ≠ 0 := ne_of_gt ht
          show t * (‖f t z‖ ^ 2 / t ^ 2) = ‖f t z‖ ^ 2 * t⁻¹
          field_simp
        refine (small_atZero h2 hε).mono fun x hx => ?_
        have hR : 0 < x ^ 2 + z ^ 2 := by positivity
        have h1 : (z ^ 2 - x ^ 2) / (x ^ 2 + z ^ 2) ≤ 1 := by
          rw [div_le_one hR]; nlinarith [sq_nonneg x]
        exact (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)).trans (by rw [one_mul]; exact hx)
      · have hc : start H z = H := if_neg hs
        rw [hc]
        refine Eventually.frequently ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        have hx : H < x := hx
        have hzx : z ≤ x := (not_lt.1 hs).trans hx.le
        have h1 : (z ^ 2 - x ^ 2) / (x ^ 2 + z ^ 2) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (pow_le_pow_left₀ hz.le hzx 2)) (by positivity)
        exact (mul_nonpos_of_nonpos_of_nonneg h1 (sq_nonneg _)).trans hε.le
    · refine up_bounded (hz3 hz) (C := 1) one_pos (fun t _ => ?_)
      have hR : 0 < t ^ 2 + z ^ 2 := by positivity
      rw [abs_div, abs_of_pos hR, div_le_iff₀ hR, abs_le]
      constructor <;> nlinarith [sq_nonneg t, sq_nonneg z]
  have Az : 0 ≤ ∫ p in outside H, Gz p := by
    refine nonneg_of_lines_z hH iGz ?_
    filter_upwards [hac.in_z, lines_z hH iGz, lines_z hH hfR] with r hr1 hr2 hr3 hr
    have hr' : r ≠ 0 := hr.ne'
    refine halfline_nonneg (c := start H r) (g := fun z => f r z) (g' := fun z => fz r z) (A := fun _ => r)
      (Q := fun t => r * Vz r t) (w := fun t => -(2 * r) * t / (r ^ 2 + t ^ 2))
      (w' := fun t => -(2 * r) * (r ^ 2 - t ^ 2) / (r ^ 2 + t ^ 2) ^ 2) ?_ ?_ ?_ ?_ (hr2 hr) ?_ ?_
    · intro a b ha hab
      exact hr1 hr a b (of_start_lt hH ha).1 (of_start_lt hH ha).2.symm hab
    · exact ContDiffOn.div (by fun_prop) (by fun_prop) (fun t _ => by positivity)
    · intro t _
      have hR : r ^ 2 + t ^ 2 ≠ 0 := by positivity
      refine (((hasDerivAt_id' t).const_mul (-(2 * r))).div ((hasDerivAt_pow 2 t).const_add (r ^ 2)) hR).congr_deriv ?_
      field_simp
      ring
    · intro t _
      have hR : r ^ 2 + t ^ 2 ≠ 0 := by positivity
      refine ⟨hr, le_of_eq ?_⟩
      simp only [hVz]
      field_simp
      ring
    · intro ε hε
      refine Eventually.frequently ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx0 : 0 < x := (of_start_lt hH hx).1
      have h1 : -(2 * r) * x / (r ^ 2 + x ^ 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by nlinarith [mul_pos hr hx0]) (by positivity)
      exact (mul_nonpos_of_nonpos_of_nonneg h1 (sq_nonneg _)).trans hε.le
    · refine up_decay hr (hr3 hr) (C := 2 * r) (by positivity) (fun t ht => ?_)
      have ht0 : 0 < t := lt_of_lt_of_le hr ht
      have hR : 0 < r ^ 2 + t ^ 2 := by positivity
      rw [abs_div, abs_of_pos hR, abs_mul, abs_neg, abs_of_pos (by positivity : (0:ℝ) < 2 * r),
        abs_of_pos ht0, div_le_div_iff₀ hR ht0]
      nlinarith [mul_nonneg hr.le (sq_nonneg r)]
  have hsum : (∫ p in outside H, Gr p) + (∫ p in outside H, Gz p)
      = (∫ p in outside H, p.1 * (‖fr p.1 p.2‖ ^ 2 + ‖fz p.1 p.2‖ ^ 2 + ‖f p.1 p.2‖ ^ 2 / p.1 ^ 2))
        - 2 * ∫ p in outside H, p.1 * (‖f p.1 p.2‖ ^ 2 / (p.1 ^ 2 + p.2 ^ 2)) := by
    have h1 : IntegrableOn (fun p : ℝ × ℝ => p.1 * (‖fr p.1 p.2‖ ^ 2 + ‖fz p.1 p.2‖ ^ 2
        + ‖f p.1 p.2‖ ^ 2 / p.1 ^ 2)) (outside H) :=
      ((hfr.add hfz).add hfa).congr_fun (fun p _ => by simp only [Pi.add_apply]; ring) (measurableSet_outside H)
    rw [← integral_add iGr iGz, ← integral_const_mul, ← integral_sub h1 (hfR.const_mul 2)]
    refine setIntegral_congr_fun (measurableSet_outside H) (fun p hp => ?_)
    have hr : p.1 ≠ 0 := hp.1.ne'
    have hr0 : 0 < p.1 := hp.1
    have hR : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := by positivity
    simp only [hGr, hGz, hVr, hVz]
    field_simp
    ring
  linarith

/-- **`ExteriorForm.md`, step 4, the lemma.** Outside a square of the quarter plane, with the weight `r`, for a
complex function with `∂_r f`, `∂_z f`, `f/R` square-integrable:
(i) if `f = 0` on `z = 0`, then `∫ |∂_r f|² + |∂_z f|² ≥ 2 ∫ |f|²/R²`;
(ii) if `f/r` is square-integrable, then `∫ |∂_r f|² + |∂_z f|² + |f|²/r² ≥ 2 ∫ |f|²/R²`. -/
theorem square_inequality {H : ℝ} (hH : 0 < H) {f fr fz : ℝ → ℝ → ℂ} (hac : LineRegular H f fr fz)
    (hfr : IntegrableOn (fun p : ℝ × ℝ => p.1 * ‖fr p.1 p.2‖ ^ 2) (outside H))
    (hfz : IntegrableOn (fun p : ℝ × ℝ => p.1 * ‖fz p.1 p.2‖ ^ 2) (outside H))
    (hfR : IntegrableOn (fun p : ℝ × ℝ => p.1 * (‖f p.1 p.2‖ ^ 2 / (p.1 ^ 2 + p.2 ^ 2))) (outside H)) :
    (ZeroOnPlane H f fz →
      2 * ∫ p in outside H, p.1 * (‖f p.1 p.2‖ ^ 2 / (p.1 ^ 2 + p.2 ^ 2))
        ≤ ∫ p in outside H, p.1 * (‖fr p.1 p.2‖ ^ 2 + ‖fz p.1 p.2‖ ^ 2)) ∧
    (IntegrableOn (fun p : ℝ × ℝ => p.1 * (‖f p.1 p.2‖ ^ 2 / p.1 ^ 2)) (outside H) →
      2 * ∫ p in outside H, p.1 * (‖f p.1 p.2‖ ^ 2 / (p.1 ^ 2 + p.2 ^ 2))
        ≤ ∫ p in outside H,
            p.1 * (‖fr p.1 p.2‖ ^ 2 + ‖fz p.1 p.2‖ ^ 2 + ‖f p.1 p.2‖ ^ 2 / p.1 ^ 2)) :=
  ⟨square_one hH hac hfr hfz hfR, square_two hH hac hfr hfz hfR⟩

end Common.ExteriorForm

#print axioms Common.ExteriorForm.square_inequality
