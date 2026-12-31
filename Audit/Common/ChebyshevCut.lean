import Mathlib
import NSOrbit.Proofs.Sup46aMain

/-!
# The Chebyshev series cut after degree n

`holds/enclosures.md`, `HoldErrors.cell_errors`, "Cutting the series" (`lebesgue_eighteen`, `cut_error`, `cut_two`,
`cut_holds`), and `models/cell_models.md`, `enclose`: the constant of the cut series (`lebesgue_log`,
`norm_cut_le_log`).

`chebCut n g` is the Chebyshev series of `g` cut after degree `n`; its coefficients are the integrals
`(2/pi) int_0^pi cos(j t) g(cos t) dt` (for `j = 0` half of it).
-/

open Real MeasureTheory Polynomial
open Polynomial.Chebyshev (T U)

namespace ChebyshevCut

/-! ## The kernel of the cut series -/

/-- `1/2 + cos t + ... + cos n t`. -/
noncomputable def dir (n : ℕ) (t : ℝ) : ℝ := 1 / 2 + ∑ j ∈ Finset.range n, cos (((j : ℝ) + 1) * t)

/-- The norm of the cut after degree `n`: `(2/pi) int_0^pi |dir n|`. -/
noncomputable def leb (n : ℕ) : ℝ := 2 / π * ∫ t in (0 : ℝ)..π, |dir n t|

lemma continuous_dir (n : ℕ) : Continuous (dir n) := by
  unfold dir; fun_prop

lemma dir_even (n : ℕ) (t : ℝ) : dir n (-t) = dir n t := by
  unfold dir; simp only [mul_neg, cos_neg]

lemma dir_periodic (n : ℕ) : Function.Periodic (dir n) (2 * π) := by
  intro t
  unfold dir
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have := cos_add_nat_mul_two_pi (((j : ℝ) + 1) * t) (j + 1)
  push_cast at this
  rw [← this]; congr 1; ring

lemma two_sin_mul_dir (n : ℕ) (t : ℝ) : 2 * sin (t / 2) * dir n t = sin (((n : ℝ) + 1 / 2) * t) := by
  induction n with
  | zero => simp [dir]; ring_nf
  | succ n ih =>
    have step : dir (n + 1) t = dir n t + cos (((n : ℝ) + 1) * t) := by
      unfold dir; rw [Finset.sum_range_succ]; ring
    rw [step, mul_add, ih, two_mul_sin_mul_cos]
    have a : t / 2 - ((n : ℝ) + 1) * t = -(((n : ℝ) + 1 / 2) * t) := by ring
    have b : t / 2 + ((n : ℝ) + 1) * t = (((n + 1 : ℕ) : ℝ) + 1 / 2) * t := by push_cast; ring
    rw [a, b, sin_neg]; ring

lemma abs_dir_le (n : ℕ) (t : ℝ) : |dir n t| ≤ (n : ℝ) + 1 / 2 := by
  unfold dir
  refine (abs_add_le _ _).trans ?_
  have h : |∑ j ∈ Finset.range n, cos (((j : ℝ) + 1) * t)| ≤ (n : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => abs_cos_le_one _).trans ?_
    simp
  have e : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
  linarith

lemma sin_half_pos {t : ℝ} (t0 : 0 < t) (t1 : t ≤ π) : 0 < sin (t / 2) :=
  sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])

lemma abs_dir_eq (n : ℕ) {t : ℝ} (t0 : 0 < t) (t1 : t ≤ π) :
    |dir n t| = |sin (((n : ℝ) + 1 / 2) * t)| / (2 * sin (t / 2)) := by
  have s := sin_half_pos t0 t1
  rw [← two_sin_mul_dir n t, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * sin (t / 2))]
  field_simp

/-- `1 / (2 sin (t/2)) <= 1/t + 1/4` on `(0, pi]`. -/
lemma inv_two_sin_le {t : ℝ} (t0 : 0 < t) (t1 : t ≤ π) : 1 / (2 * sin (t / 2)) ≤ 1 / t + 1 / 4 := by
  have s := sin_half_pos t0 t1
  set x := t / 2 with hx
  have x0 : 0 < x := by positivity
  have x1 : x ≤ π / 2 := by rw [hx]; linarith
  have j : 2 / π * x ≤ sin x := mul_le_sin x0.le x1
  have c : x - x ^ 3 / 6 ≤ sin x := sin_ge_sub_cube x0.le
  have p3 : π < 3.15 := pi_lt_d2
  have xs : x ≤ 1.6 := by linarith
  have a : 1 - x ^ 2 / 6 ≤ sin x / x := by
    rw [le_div_iff₀ x0]; linarith [show (1 - x ^ 2 / 6) * x = x - x ^ 3 / 6 by ring]
  have b : x / π ≤ sin x / 2 := by
    have : x / π = (2 / π * x) / 2 := by ring
    rw [this]; linarith
  have d : x ^ 2 / 6 ≤ x / π := by
    rw [div_le_div_iff₀ (by norm_num) pi_pos]
    have : x * π ≤ 6 := by nlinarith [pi_pos]
    nlinarith [mul_le_mul_of_nonneg_left this x0.le]
  have key : 1 ≤ sin x / x + sin x / 2 := by linarith
  have t2 : t = 2 * x := by rw [hx]; ring
  rw [div_le_iff₀ (by positivity), t2]
  have : (1 / (2 * x) + 1 / 4) * (2 * sin x) = sin x / x + sin x / 2 := by
    field_simp; ring
  rw [this]; exact key

lemma abs_dir_le_sinc (n : ℕ) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ π) :
    |dir n t| ≤ ((n : ℝ) + 1 / 2) * |sinc (((n : ℝ) + 1 / 2) * t)| + 1 / 4 := by
  set m : ℝ := (n : ℝ) + 1 / 2 with hm
  have m0 : 0 < m := by positivity
  rcases t0.eq_or_lt with h | h
  · subst h
    have := abs_dir_le n 0
    rw [← hm] at this
    simp only [mul_zero, sinc_zero, abs_one, mul_one]
    linarith
  · rw [abs_dir_eq n h t1, ← hm, div_eq_mul_one_div]
    have i := inv_two_sin_le h t1
    refine (mul_le_mul_of_nonneg_left i (abs_nonneg _)).trans ?_
    have e : |sin (m * t)| * (1 / t) = m * |sinc (m * t)| := by
      rw [sinc_of_ne_zero (mul_pos m0 h).ne', abs_div, abs_of_pos (mul_pos m0 h)]
      field_simp
    have s1 : |sin (m * t)| ≤ 1 := abs_sin_le_one _
    have := abs_nonneg (sin (m * t))
    rw [mul_add, e]; linarith

lemma periodic_abs_sin : Function.Periodic (fun s => |sin s|) π := by
  intro s
  simp only [sin_add_pi, abs_neg]

lemma integral_abs_sin_period (a : ℝ) : (∫ s in a..a + π, |sin s|) = 2 := by
  rw [periodic_abs_sin.intervalIntegral_add_eq a 0, zero_add]
  have : (∫ s in (0 : ℝ)..π, |sin s|) = ∫ s in (0 : ℝ)..π, sin s := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le pi_pos.le] at hs
    exact abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hs.1 hs.2)
  rw [this, integral_sin, cos_zero, cos_pi]; norm_num

/-- `int_0^{(n+1) pi} |sin s / s| ds <= pi + (2/pi)(1 + log n)`. -/
lemma integral_abs_sinc_le (n : ℕ) :
    (∫ s in (0 : ℝ)..((n : ℝ) + 1) * π, |sinc s|) ≤ π + 2 / π * (1 + log n) := by
  have ci : ∀ a b : ℝ, IntervalIntegrable (fun s => |sinc s|) volume a b := fun a b =>
    (continuous_sinc.abs).intervalIntegrable a b
  have split : (∫ s in (0 : ℝ)..((n : ℝ) + 1) * π, |sinc s|) =
      ∑ k ∈ Finset.range (n + 1), ∫ s in ((k : ℕ) : ℝ) * π..(((k + 1 : ℕ)) : ℝ) * π, |sinc s| := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => (k : ℝ) * π)
      (fun k _ => ci _ _)]
    push_cast; rw [zero_mul]
  have first : (∫ s in ((0 : ℕ) : ℝ) * π..(((0 + 1 : ℕ)) : ℝ) * π, |sinc s|) ≤ π := by
    have h := intervalIntegral.integral_mono_on (μ := volume) (a := 0) (b := π) pi_pos.le (ci _ _)
      (_root_.intervalIntegrable_const (c := (1 : ℝ))) fun s _ => abs_sinc_le_one s
    simpa using h
  have other : ∀ k : ℕ, (∫ s in (((k + 1 : ℕ)) : ℝ) * π..(((k + 1 + 1 : ℕ)) : ℝ) * π, |sinc s|) ≤
      2 / π * (((k : ℝ) + 1)⁻¹) := by
    intro k
    set a : ℝ := (((k + 1 : ℕ)) : ℝ) * π with ha
    have b : (((k + 1 + 1 : ℕ)) : ℝ) * π = a + π := by rw [ha]; push_cast; ring
    have a0 : 0 < a := by rw [ha]; have := pi_pos; positivity
    rw [b]
    have h := intervalIntegral.integral_mono_on (μ := volume) (a := a) (b := a + π)
      (by linarith [pi_pos]) (ci _ _)
      (((continuous_sin.abs).div_const a).intervalIntegrable _ _) (fun s hs => by
        have s0 : 0 < s := lt_of_lt_of_le a0 hs.1
        rw [sinc_of_ne_zero s0.ne', abs_div, abs_of_pos s0]
        exact div_le_div_of_nonneg_left (abs_nonneg _) a0 hs.1)
    refine h.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_div, integral_abs_sin_period, ha]
    push_cast; field_simp
  rw [split, Finset.sum_range_succ']
  have h1 := Finset.sum_le_sum (s := Finset.range n) fun k _ => other k
  rw [← Finset.mul_sum] at h1
  have h2 : ∑ k ∈ Finset.range n, (((k : ℝ) + 1)⁻¹) ≤ 1 + log n := by
    have := harmonic_le_one_add_log n
    simpa [harmonic] using this
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 / π)
  exact (add_le_add (h1.trans h3) first).trans (le_of_eq (add_comm _ _))

lemma leb_nonneg (n : ℕ) : 0 ≤ leb n := by
  unfold leb
  refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg pi_pos.le fun t _ => abs_nonneg _)

/-- For all `n` the norm of the cut is at most `4 + (4/pi^2) log (n+1)`. -/
theorem leb_le_log (n : ℕ) : leb n ≤ 4 + 4 / π ^ 2 * log (n + 1) := by
  set m : ℝ := (n : ℝ) + 1 / 2 with hm
  have m0 : 0 < m := by positivity
  have cs : Continuous fun t : ℝ => m * |sinc (m * t)| :=
    continuous_const.mul ((continuous_sinc.comp (continuous_const.mul continuous_id)).abs)
  have ir : IntervalIntegrable (fun t : ℝ => m * |sinc (m * t)| + 1 / 4) volume 0 π :=
    (cs.add continuous_const).intervalIntegrable _ _
  have h := intervalIntegral.integral_mono_on (μ := volume) (a := 0) (b := π) pi_pos.le
    ((continuous_dir n).abs.intervalIntegrable _ _) ir (fun t ht => abs_dir_le_sinc n ht.1 ht.2)
  have e : (∫ t in (0 : ℝ)..π, (m * |sinc (m * t)| + 1 / 4)) = (∫ s in (0 : ℝ)..m * π, |sinc s|) + π / 4 := by
    rw [intervalIntegral.integral_add (cs.intervalIntegrable _ _) _root_.intervalIntegrable_const,
      intervalIntegral.integral_const_mul,
      intervalIntegral.mul_integral_comp_mul_left (f := fun s => |sinc s|), mul_zero,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [e] at h
  have mono : (∫ s in (0 : ℝ)..m * π, |sinc s|) ≤ ∫ s in (0 : ℝ)..((n : ℝ) + 1) * π, |sinc s| := by
    refine intervalIntegral.integral_mono_interval le_rfl (by positivity) ?_
      (ae_of_all _ fun s => abs_nonneg _) ((continuous_sinc.abs).intervalIntegrable _ _)
    exact mul_le_mul_of_nonneg_right (by rw [hm]; linarith) pi_pos.le
  have t := h.trans (add_le_add (mono.trans (integral_abs_sinc_le n)) le_rfl)
  have p0 := pi_pos
  have u := mul_le_mul_of_nonneg_left t (by positivity : (0 : ℝ) ≤ 2 / π)
  have v : 2 / π * (π + 2 / π * (1 + log n) + π / 4) = 5 / 2 + 4 / π ^ 2 * (1 + log n) := by
    field_simp; ring
  rw [v] at u
  have w : 4 / π ^ 2 ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [pi_gt_three]
  have l : log n ≤ log (n + 1) := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp
    · exact log_le_log (by exact_mod_cast h0) (by linarith)
  have l' := mul_le_mul_of_nonneg_left l (by positivity : (0 : ℝ) ≤ 4 / π ^ 2)
  unfold leb
  refine u.trans ?_
  rw [mul_add, mul_one]; linarith

/-- The cut after degree 18 has norm at most `1 + log (18.5 pi)`. -/
theorem leb_eighteen_le_log : leb 18 ≤ 1 + log (18.5 * π) := by
  have p0 := pi_pos
  have p3 := pi_gt_three
  have ci : ∀ a b : ℝ, IntervalIntegrable (fun t => |dir 18 t|) volume a b := fun a b =>
    ((continuous_dir 18).abs).intervalIntegrable a b
  set c : ℝ := 2 / 37 with hc
  have c0 : 0 < c := by norm_num [hc]
  have cp : c ≤ π := by rw [hc]; linarith
  have first : (∫ t in (0 : ℝ)..c, |dir 18 t|) ≤ 1 := by
    have h := intervalIntegral.integral_mono_on (μ := volume) c0.le (ci 0 c)
      (_root_.intervalIntegrable_const (c := (37 / 2 : ℝ))) fun t _ => by
        have := abs_dir_le 18 t; norm_num at this ⊢; linarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    exact h.trans (by norm_num [hc])
  have inv : IntervalIntegrable (fun t : ℝ => π / 2 * t⁻¹) volume c π := by
    refine (ContinuousOn.intervalIntegrable ?_)
    refine continuousOn_const.mul (continuousOn_inv₀.mono fun t ht => ?_)
    rw [Set.uIcc_of_le cp] at ht
    exact (lt_of_lt_of_le c0 ht.1).ne'
  have second : (∫ t in c..π, |dir 18 t|) ≤ π / 2 * log (18.5 * π) := by
    have h := intervalIntegral.integral_mono_on (μ := volume) cp (ci c π) inv fun t ht => by
      have t0 : 0 < t := lt_of_lt_of_le c0 ht.1
      have s := sin_half_pos t0 ht.2
      have j : 2 / π * (t / 2) ≤ sin (t / 2) := mul_le_sin (by linarith) (by linarith [ht.2])
      have j' : t / π ≤ sin (t / 2) := by
        have : 2 / π * (t / 2) = t / π := by ring
        rwa [this] at j
      rw [abs_dir_eq 18 t0 ht.2]
      refine (div_le_div_of_nonneg_right (abs_sin_le_one _) (by positivity)).trans ?_
      have : π / 2 * t⁻¹ = 1 / (2 * (t / π)) := by field_simp
      rw [this]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos c0 p0] at h
    have : π / c = 18.5 * π := by rw [hc]; ring
    rwa [this] at h
  have sum := intervalIntegral.integral_add_adjacent_intervals (ci 0 c) (ci c π)
  have u := mul_le_mul_of_nonneg_left (add_le_add first second) (by positivity : (0 : ℝ) ≤ 2 / π)
  rw [sum] at u
  have v : 2 / π * (1 + π / 2 * log (18.5 * π)) = 2 / π + log (18.5 * π) := by
    field_simp
  rw [v] at u
  have w : 2 / π ≤ 1 := by rw [div_le_one p0]; linarith
  unfold leb
  linarith

lemma one_add_log_le : 1 + log (18.5 * π) ≤ 5.19 := by
  have p0 := pi_pos
  have h : log (18.5 * π) ≤ log ((2 : ℝ) ^ 6) :=
    log_le_log (by positivity) (by have := pi_lt_d2; norm_num; linarith)
  rw [log_pow] at h
  have := log_two_lt_d9
  push_cast at h
  norm_num at this ⊢
  linarith

/-- **H3 (a).** `(1/pi) int_0^pi |sin (18.5 s)| / sin (s/2) ds <= 1 + log (18.5 pi) <= 5.19`. -/
theorem lebesgue_eighteen :
    1 / π * (∫ s in (0 : ℝ)..π, |sin (18.5 * s)| / sin (s / 2)) ≤ 1 + log (18.5 * π) ∧
      1 + log (18.5 * π) ≤ 5.19 := by
  refine ⟨?_, one_add_log_le⟩
  have e : (∫ s in (0 : ℝ)..π, |sin (18.5 * s)| / sin (s / 2)) = ∫ s in (0 : ℝ)..π, 2 * |dir 18 s| := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs => ?_)
    rw [Set.uIoc_of_le pi_pos.le] at hs
    have h := sin_half_pos hs.1 hs.2
    have c : ((18 : ℕ) : ℝ) + 1 / 2 = 18.5 := by norm_num
    rw [abs_dir_eq 18 hs.1 hs.2, c]
    field_simp
  rw [e, intervalIntegral.integral_const_mul]
  refine le_trans (le_of_eq ?_) leb_eighteen_le_log
  unfold leb; ring

lemma leb_eighteen : leb 18 ≤ 5.19 := leb_eighteen_le_log.trans one_add_log_le

/-- `int_{-pi}^{pi} |dir| = 2 int_0^pi |dir|`. -/
lemma integral_abs_dir_symm (n : ℕ) :
    (∫ t in (-π)..π, |dir n t|) = 2 * ∫ t in (0 : ℝ)..π, |dir n t| := by
  have ci : ∀ a b : ℝ, IntervalIntegrable (fun t => |dir n t|) volume a b := fun a b =>
    ((continuous_dir n).abs).intervalIntegrable a b
  have neg : (∫ t in (-π)..(0 : ℝ), |dir n t|) = ∫ t in (0 : ℝ)..π, |dir n t| := by
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := π) (fun t => |dir n t|)
    rw [neg_zero] at h
    rw [← h]
    simp only [dir_even]
  rw [← intervalIntegral.integral_add_adjacent_intervals (ci (-π) 0) (ci 0 π), neg, two_mul]

/-- **cells-M1 (a)**, the constant, in the form of the page. -/
theorem lebesgue_log (n : ℕ) :
    1 / π * (∫ s in (-π)..π, |sin (((n : ℝ) + 1 / 2) * s) / (2 * sin (s / 2))|) ≤
      4 + 4 / π ^ 2 * log (n + 1) := by
  have e : (∫ s in (-π)..π, |sin (((n : ℝ) + 1 / 2) * s) / (2 * sin (s / 2))|) =
      ∫ s in (-π)..π, |dir n s| := by
    refine intervalIntegral.integral_congr_ae ?_
    have z : ∀ᵐ s : ℝ ∂volume, s ≠ 0 := by
      refine (ae_iff.2 ?_)
      simp
    filter_upwards [z] with s s0 hs
    rw [Set.uIoc_of_le (by linarith [pi_pos])] at hs
    have h : sin (s / 2) ≠ 0 := by
      intro h
      have := (sin_eq_zero_iff_of_lt_of_lt (x := s / 2) (by linarith [hs.1, pi_pos])
        (by linarith [hs.2, pi_pos])).1 h
      exact s0 (by linarith)
    rw [← two_sin_mul_dir n s, mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero h)]
  rw [e, integral_abs_dir_symm]
  refine le_trans (le_of_eq ?_) (leb_le_log n)
  unfold leb; ring

/-! ## The cut series -/

section Cut

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The `j`-th Chebyshev coefficient of `g` on `[-1, 1]`. -/
noncomputable def chebCoef (g : ℝ → E) (j : ℕ) : E :=
  (if j = 0 then 1 / π else 2 / π) • ∫ t in (0 : ℝ)..π, cos (j * t) • g (cos t)

/-- The Chebyshev series of `g`, cut after degree `n`: a polynomial of degree `<= n`. -/
noncomputable def chebCut (n : ℕ) (g : ℝ → E) (x : ℝ) : E :=
  ∑ j ∈ Finset.range (n + 1), (T ℝ (j : ℤ)).eval x • chebCoef g j

lemma continuous_comp_cos {g : ℝ → E} (hg : ContinuousOn g (Set.Icc (-1) 1)) :
    Continuous fun t => g (cos t) :=
  hg.comp_continuous continuous_cos fun t => cos_mem_Icc t

lemma chebCut_cos (n : ℕ) {g : ℝ → E} (hg : ContinuousOn g (Set.Icc (-1) 1)) (a : ℝ) :
    chebCut n g (cos a) =
      (1 / π) • ∫ t in (0 : ℝ)..π, (dir n (t - a) + dir n (t + a)) • g (cos t) := by
  have h := continuous_comp_cos hg
  have ci : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable (fun t => f t • g (cos t)) volume 0 π :=
    fun f hf => (hf.smul h).intervalIntegrable _ _
  have term : ∀ j : ℕ, (T ℝ ((j + 1 : ℕ) : ℤ)).eval (cos a) • chebCoef g (j + 1) =
      (1 / π) • ∫ t in (0 : ℝ)..π,
        (cos (((j : ℝ) + 1) * (t - a)) + cos (((j : ℝ) + 1) * (t + a))) • g (cos t) := by
    intro j
    have e : ∀ t : ℝ, (cos (((j : ℝ) + 1) * (t - a)) + cos (((j : ℝ) + 1) * (t + a))) • g (cos t) =
        (2 * cos (((j : ℝ) + 1) * a)) • (cos (((j + 1 : ℕ) : ℝ) * t) • g (cos t)) := by
      intro t
      rw [smul_smul]; congr 1
      rw [mul_sub, mul_add, cos_sub, cos_add]; push_cast; ring
    unfold chebCoef
    rw [if_neg (Nat.succ_ne_zero j), Polynomial.Chebyshev.T_real_cos,
      intervalIntegral.integral_congr (g := fun t => (2 * cos (((j : ℝ) + 1) * a)) •
        (cos (((j + 1 : ℕ) : ℝ) * t) • g (cos t))) (fun t _ => e t),
      intervalIntegral.integral_smul, smul_smul, smul_smul]
    congr 1
    push_cast; ring
  have zero : (T ℝ ((0 : ℕ) : ℤ)).eval (cos a) • chebCoef g 0 =
      (1 / π) • ∫ t in (0 : ℝ)..π, g (cos t) := by
    simp [chebCoef]
  unfold chebCut
  rw [Finset.sum_range_succ', zero]
  simp only [term]
  rw [← Finset.smul_sum, ← smul_add]
  congr 1
  rw [← intervalIntegral.integral_finsetSum
    (f := fun (j : ℕ) t => (cos (((j : ℝ) + 1) * (t - a)) + cos (((j : ℝ) + 1) * (t + a))) • g (cos t))
    (fun j _ => ci _ (by fun_prop)), ← intervalIntegral.integral_add]
  · refine intervalIntegral.integral_congr fun t _ => ?_
    have d : dir n (t - a) + dir n (t + a) =
        (∑ j ∈ Finset.range n, (cos (((j : ℝ) + 1) * (t - a)) + cos (((j : ℝ) + 1) * (t + a)))) + 1 := by
      unfold dir; rw [Finset.sum_add_distrib]; ring
    simp only [d, add_smul, one_smul, Finset.sum_smul]
  · refine Continuous.intervalIntegrable (continuous_finsetSum _ fun j _ => ?_) _ _
    exact (by fun_prop : Continuous fun t : ℝ =>
      cos (((j : ℝ) + 1) * (t - a)) + cos (((j : ℝ) + 1) * (t + a))).smul h
  · exact h.intervalIntegrable _ _

/-- The cut has norm at most `leb n` in the maximum norm, for values in any normed space. -/
theorem norm_cut_le (n : ℕ) {g : ℝ → E} (hg : ContinuousOn g (Set.Icc (-1) 1)) {M : ℝ}
    (hM : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖g x‖ ≤ M) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ‖chebCut n g x‖ ≤ leb n * M := by
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM x hx)
  obtain ⟨a, rfl⟩ : ∃ a, x = cos a := ⟨arccos x, (cos_arccos hx.1 hx.2).symm⟩
  rw [chebCut_cos n hg]
  have c1 : Continuous fun t => |dir n (t - a)| :=
    ((continuous_dir n).comp (continuous_id.sub continuous_const)).abs
  have c2 : Continuous fun t => |dir n (t + a)| :=
    ((continuous_dir n).comp (continuous_id.add continuous_const)).abs
  have bound : ‖∫ t in (0 : ℝ)..π, (dir n (t - a) + dir n (t + a)) • g (cos t)‖ ≤
      ∫ t in (0 : ℝ)..π, (|dir n (t - a)| + |dir n (t + a)|) * M := by
    refine intervalIntegral.norm_integral_le_of_norm_le pi_pos.le (ae_of_all _ fun t _ => ?_)
      (((c1.add c2).mul continuous_const).intervalIntegrable _ _)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (abs_add_le _ _) (hM _ (cos_mem_Icc t)) (norm_nonneg _) (by positivity)
  have ci : ∀ u v : ℝ, IntervalIntegrable (fun t => |dir n t|) volume u v := fun u v =>
    ((continuous_dir n).abs).intervalIntegrable u v
  have total : (∫ t in (0 : ℝ)..π, (|dir n (t - a)| + |dir n (t + a)|)) =
      2 * ∫ t in (0 : ℝ)..π, |dir n t| := by
    have p : (∫ t in (0 : ℝ)..π, |dir n (t + a)|) = ∫ t in a..π + a, |dir n t| := by
      rw [intervalIntegral.integral_comp_add_right (fun t => |dir n t|), zero_add]
    have q : (∫ t in (0 : ℝ)..π, |dir n (t - a)|) = ∫ t in a - π..a, |dir n t| := by
      have s : ∀ t, |dir n (t - a)| = |dir n (a - t)| := fun t => by rw [← dir_even, neg_sub]
      simp only [s]
      rw [intervalIntegral.integral_comp_sub_left (fun t => |dir n t|), sub_zero]
    rw [intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _), p, q,
      intervalIntegral.integral_add_adjacent_intervals (ci _ _) (ci _ _), ← integral_abs_dir_symm]
    have per : Function.Periodic (fun t => |dir n t|) (2 * π) := fun t => by
      show |dir n (t + 2 * π)| = |dir n t|
      rw [dir_periodic n t]
    have h := per.intervalIntegral_add_eq (a - π) (-π)
    have e1 : a - π + 2 * π = π + a := by ring
    have e2 : -π + 2 * π = π := by ring
    rwa [e1, e2] at h
  rw [intervalIntegral.integral_mul_const, total] at bound
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by have := pi_pos; positivity : (0 : ℝ) < 1 / π)]
  refine (mul_le_mul_of_nonneg_left bound (by have := pi_pos; positivity)).trans (le_of_eq ?_)
  unfold leb; ring

/-- **cells-M1 (a)**: `|P_n g| <= lambda sup |g|` with `lambda = 4 + (4/pi^2) log (n+1)`. -/
theorem norm_cut_le_log (n : ℕ) {g : ℝ → E} (hg : ContinuousOn g (Set.Icc (-1) 1)) {M : ℝ}
    (hM : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖g x‖ ≤ M) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ‖chebCut n g x‖ ≤ (4 + 4 / π ^ 2 * log (n + 1)) * M :=
  (norm_cut_le n hg hM hx).trans
    (mul_le_mul_of_nonneg_right (leb_le_log n) ((norm_nonneg _).trans (hM x hx)))

/-! ### A series that converges geometrically -/

lemma integral_cos_int (m : ℤ) : (∫ t in (0 : ℝ)..π, cos (m * t)) = if m = 0 then π else 0 := by
  split_ifs with h
  · simp [h]
  · have m0 : (m : ℝ) ≠ 0 := by exact_mod_cast h
    rw [intervalIntegral.integral_comp_mul_left (fun t => cos t) m0, integral_cos]
    simp [sin_int_mul_pi]

lemma integral_cos_cos (j k : ℕ) : (∫ t in (0 : ℝ)..π, cos (j * t) * cos (k * t)) =
    if k = j then (if j = 0 then π else π / 2) else 0 := by
  have e : ∀ t : ℝ, cos (j * t) * cos (k * t) =
      (cos ((((j : ℤ) - k : ℤ) : ℝ) * t) + cos ((((j : ℤ) + k : ℤ) : ℝ) * t)) / 2 := by
    intro t
    push_cast
    rw [sub_mul, add_mul, cos_sub, cos_add]; ring
  simp only [e]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _), integral_cos_int, integral_cos_int]
  by_cases h : k = j
  · subst h
    by_cases h0 : k = 0
    · subst h0; simp
    · have : ¬ ((k : ℤ) + k = 0) := by omega
      simp [h0, this]
  · have a : ¬ ((j : ℤ) - k = 0) := by omega
    have b : ¬ ((j : ℤ) + k = 0) := by omega
    simp [h, a, b]

variable [CompleteSpace E]

/-- If `g = sum T_k c_k` on `[-1, 1]` and `|c_k| <= 2 M r^k`, then cutting after degree `n` errs by at most
`2 M r^(n+1) / (1-r)`. -/
lemma series_cut_error {g : ℝ → E} {c : ℕ → E} {M r : ℝ} (M0 : 0 ≤ M) (r0 : 0 ≤ r) (r1 : r < 1)
    (hc : ∀ k, ‖c k‖ ≤ 2 * M * r ^ k)
    (hs : ∀ x ∈ Set.Icc (-1 : ℝ) 1, HasSum (fun k : ℕ => (T ℝ (k : ℤ)).eval x • c k) (g x))
    (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ‖g x - chebCut n g x‖ ≤ 2 * M * r ^ (n + 1) / (1 - r) := by
  have sb : Summable fun k => 2 * M * r ^ k := (summable_geometric_of_lt_one r0 r1).mul_left _
  have coef : ∀ j : ℕ, chebCoef g j = c j := by
    intro j
    have hf : HasSum (fun k : ℕ => ∫ t in (0 : ℝ)..π, (cos (j * t) * cos (k * t)) • c k)
        (∫ t in (0 : ℝ)..π, cos (j * t) • g (cos t)) := by
      refine intervalIntegral.hasSum_integral_of_dominated_convergence
        (fun k _ => 2 * M * r ^ k) (fun k => ?_) (fun k => ?_) (ae_of_all _ fun _ _ => sb)
        _root_.intervalIntegrable_const (ae_of_all _ fun t _ => ?_)
      · exact ((by fun_prop : Continuous fun t : ℝ => cos (j * t) * cos (k * t)).smul
          continuous_const).aestronglyMeasurable
      · refine ae_of_all _ fun t _ => ?_
        rw [norm_smul, Real.norm_eq_abs, abs_mul]
        have : |cos (j * t)| * |cos (k * t)| ≤ 1 :=
          mul_le_one₀ (abs_cos_le_one _) (abs_nonneg _) (abs_cos_le_one _)
        exact (mul_le_mul this (hc k) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      · have h := (hs (cos t) (cos_mem_Icc t)).const_smul (cos (j * t))
        simp only [Polynomial.Chebyshev.T_real_cos, smul_smul] at h
        exact_mod_cast h
    have one : ∀ k : ℕ, (∫ t in (0 : ℝ)..π, (cos (j * t) * cos (k * t)) • c k) =
        if k = j then (if j = 0 then π else π / 2) • c j else 0 := by
      intro k
      rw [intervalIntegral.integral_smul_const, integral_cos_cos]
      by_cases h : k = j
      · subst h; simp
      · simp [h]
    simp only [one] at hf
    have v := hf.unique (hasSum_ite_eq j ((if j = 0 then π else π / 2) • c j))
    unfold chebCoef
    rw [v, smul_smul]
    have p := pi_pos.ne'
    have : (if j = 0 then 1 / π else 2 / π) * (if j = 0 then π else π / 2) = 1 := by
      split_ifs <;> field_simp
    rw [this, one_smul]
  have h := hs x hx
  have cut : chebCut n g x = ∑ k ∈ Finset.range (n + 1), (T ℝ (k : ℤ)).eval x • c k := by
    unfold chebCut; simp only [coef]
  have tail := (hasSum_nat_add_iff' (n + 1)).2 h
  rw [← cut] at tail
  have geo : HasSum (fun k => 2 * M * r ^ (k + (n + 1))) (2 * M * r ^ (n + 1) / (1 - r)) := by
    have := (hasSum_geometric_of_lt_one r0 r1).mul_left (2 * M * r ^ (n + 1))
    rw [div_eq_mul_inv]
    refine this.congr_fun fun k => ?_
    rw [pow_add]; ring
  rw [← tail.tsum_eq]
  refine tsum_of_norm_bounded geo fun k => ?_
  rw [norm_smul, Real.norm_eq_abs]
  have t1 : |(T ℝ ((k + (n + 1) : ℕ) : ℤ)).eval x| ≤ 1 :=
    Polynomial.Chebyshev.abs_eval_T_real_le_one _ (abs_le.2 hx)
  exact (mul_le_mul t1 (hc _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

end Cut

/-! ## H3 (b), (c) -/

section Ellipse

open NSOrbit

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

lemma real_mem_region {ρ : ℝ} (hρ : 1 < ρ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (x : ℂ) ∈ bernsteinRegion ρ := by
  have r0 : 0 < ρ := by linarith
  have a1 : 1 ≤ bernsteinA ρ := by
    unfold bernsteinA
    have : 2 ≤ ρ + ρ⁻¹ := by
      have h : ρ + ρ⁻¹ - 2 = (ρ - 1) ^ 2 / ρ := by field_simp; ring
      have : 0 ≤ (ρ - 1) ^ 2 / ρ := by positivity
      linarith
    linarith
  show (((x : ℂ).re / bernsteinA ρ) ^ 2 + ((x : ℂ).im / bernsteinB ρ) ^ 2 ≤ 1)
  rw [Complex.ofReal_re, Complex.ofReal_im, zero_div, zero_pow two_ne_zero, add_zero, div_pow,
    div_le_one (by positivity)]
  exact sq_le_sq' (by linarith [hx.1]) (hx.2.trans a1)

/-- **H3 (b).** `F` holomorphic on a neighbourhood of the closed ellipse `E_rho`, `|F| <= M` on the ellipse: cutting
the Chebyshev series after degree `n` errs by at most `2M / ((rho-1) rho^n)` on `[-1, 1]`. -/
theorem cut_error {ρ M : ℝ} {V : Set ℂ} {F : ℂ → E} (hρ : 1 < ρ) (M0 : 0 ≤ M) (hV : IsOpen V)
    (sub : bernsteinRegion ρ ⊆ V) (hF : AnalyticOnNhd ℂ F V) (hb : ∀ z ∈ bernsteinEllipse ρ, ‖F z‖ ≤ M)
    (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ‖F (x : ℂ) - chebCut n (fun t : ℝ => F (t : ℂ)) x‖ ≤ 2 * M / ((ρ - 1) * ρ ^ n) := by
  have r0 : 0 < ρ := by linarith
  obtain ⟨hsum, -, c0, ck⟩ := sup_46a E ρ M V F hρ M0 hV sub hF hb
  have hc : ∀ k : ℕ, ‖chebCoeff ρ F k‖ ≤ 2 * M * (ρ⁻¹) ^ k := by
    intro k
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; rw [pow_zero]; linarith
    · have := ck k h
      rwa [zpow_neg, zpow_natCast, ← inv_pow] at this
  have hs : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      HasSum (fun k : ℕ => (T ℝ (k : ℤ)).eval y • chebCoeff ρ F k) (F (y : ℂ)) := by
    intro y hy
    refine (hsum y hy).congr_fun fun k => ?_
    rw [← Polynomial.Chebyshev.complex_ofReal_eval_T, Complex.coe_smul]
  refine (series_cut_error (g := fun t : ℝ => F (t : ℂ)) M0 (inv_nonneg.2 r0.le)
    (inv_lt_one_of_one_lt₀ hρ) hc hs n hx).trans (le_of_eq ?_)
  have h1 : ρ - 1 ≠ 0 := by linarith
  rw [inv_pow, pow_succ]
  field_simp

lemma continuous_cut_param {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (D : ℝ → ℝ → F) (hD : Continuous fun p : ℝ × ℝ => D p.1 p.2) (n : ℕ) (y : ℝ) :
    Continuous fun s => chebCut n (D s) y := by
  unfold chebCut chebCoef
  refine continuous_finsetSum _ fun j _ => (Continuous.const_smul (Continuous.const_smul ?_ _) _)
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
  have h : Continuous fun p : ℝ × ℝ => D p.1 (cos p.2) :=
    hD.comp (continuous_fst.prodMk (continuous_cos.comp continuous_snd))
  exact (continuous_cos.comp (continuous_const.mul continuous_snd)).smul h

/-- **H3 (c).** Two variables, `p = P1 (P2 D)`: `|D - p| <= delta0 + leb n * delta1`. `delta0` bounds the error of the
cut in the first variable, `delta1` that in the second, both on the square. -/
theorem cut_two {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (D : ℝ → ℝ → F) (hD : Continuous fun p : ℝ × ℝ => D p.1 p.2) (n : ℕ) {δ0 δ1 : ℝ}
    (h0 : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1, ‖D x y - chebCut n (fun s => D s y) x‖ ≤ δ0)
    (h1 : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1, ‖D x y - chebCut n (D x) y‖ ≤ δ1)
    {x y : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    ‖D x y - chebCut n (fun s => chebCut n (D s) y) x‖ ≤ δ0 + leb n * δ1 := by
  have c1 : Continuous fun s => D s y := hD.comp (continuous_id.prodMk continuous_const)
  have c2 := continuous_cut_param D hD n y
  have lin : chebCut n (fun s => D s y - chebCut n (D s) y) x =
      chebCut n (fun s => D s y) x - chebCut n (fun s => chebCut n (D s) y) x := by
    unfold chebCut
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_sub]
    congr 1
    unfold chebCoef
    rw [← smul_sub, ← intervalIntegral.integral_sub]
    · simp only [smul_sub]
    · exact ((continuous_cos.comp (continuous_const.mul continuous_id)).smul
        (c1.comp continuous_cos)).intervalIntegrable _ _
    · exact ((continuous_cos.comp (continuous_const.mul continuous_id)).smul
        (c2.comp continuous_cos)).intervalIntegrable _ _
  have second := norm_cut_le n (g := fun s => D s y - chebCut n (D s) y) (c1.sub c2).continuousOn
    (M := δ1) (fun s hs => h1 s hs y hy) hx
  rw [lin] at second
  have e : D x y - chebCut n (fun s => chebCut n (D s) y) x =
      (D x y - chebCut n (fun s => D s y) x) +
        (chebCut n (fun s => D s y) x - chebCut n (fun s => chebCut n (D s) y) x) := by abel
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add (h0 x hx y hy) second)

/-- **H3.** `D` of two variables which, in each variable on `[-1, 1]`, is the restriction of a function holomorphic
near the closed ellipse `E_rho` and at most `M` on the ellipse. Then the polynomial `p = P1 (P2 D)` of degree at most
18 in each variable has `|D - p| <= delta0 + 5.19 delta1` with `delta = 2M / ((rho-1) rho^18)`. -/
theorem cut_holds (D : ℝ → ℝ → E) (hD : Continuous fun p : ℝ × ℝ => D p.1 p.2)
    {ρ0 ρ1 M0 M1 : ℝ} (r0 : 1 < ρ0) (r1 : 1 < ρ1) (m0 : 0 ≤ M0) (m1 : 0 ≤ M1)
    (first : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∃ (V : Set ℂ) (F : ℂ → E), IsOpen V ∧ bernsteinRegion ρ0 ⊆ V ∧
      AnalyticOnNhd ℂ F V ∧ (∀ z ∈ bernsteinEllipse ρ0, ‖F z‖ ≤ M0) ∧ ∀ x ∈ Set.Icc (-1 : ℝ) 1, F (x : ℂ) = D x y)
    (second : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∃ (V : Set ℂ) (F : ℂ → E), IsOpen V ∧ bernsteinRegion ρ1 ⊆ V ∧
      AnalyticOnNhd ℂ F V ∧ (∀ z ∈ bernsteinEllipse ρ1, ‖F z‖ ≤ M1) ∧ ∀ y ∈ Set.Icc (-1 : ℝ) 1, F (y : ℂ) = D x y)
    {x y : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    ‖D x y - chebCut 18 (fun s => chebCut 18 (D s) y) x‖ ≤
      2 * M0 / ((ρ0 - 1) * ρ0 ^ 18) + 5.19 * (2 * M1 / ((ρ1 - 1) * ρ1 ^ 18)) := by
  have congr_cut : ∀ (f g : ℝ → E), (∀ t ∈ Set.Icc (-1 : ℝ) 1, f t = g t) → ∀ z, chebCut 18 f z = chebCut 18 g z := by
    intro f g h z
    unfold chebCut chebCoef
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 2
    exact intervalIntegral.integral_congr fun t _ => by simp only [h _ (cos_mem_Icc t)]
  have d0 : 0 ≤ 2 * M1 / ((ρ1 - 1) * ρ1 ^ 18) := by
    have : 0 < ρ1 - 1 := by linarith
    have : 0 < ρ1 := by linarith
    positivity
  refine (cut_two D hD 18 (δ0 := 2 * M0 / ((ρ0 - 1) * ρ0 ^ 18)) (δ1 := 2 * M1 / ((ρ1 - 1) * ρ1 ^ 18))
    (fun a ha b hb => ?_) (fun a ha b hb => ?_) hx hy).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right leb_eighteen d0))
  · obtain ⟨V, F, o, s, an, bd, eq⟩ := first b hb
    have h := cut_error r0 m0 o s an bd 18 ha
    rwa [eq a ha, congr_cut _ (fun t => D t b) eq] at h
  · obtain ⟨V, F, o, s, an, bd, eq⟩ := second a ha
    have h := cut_error r1 m1 o s an bd 18 hb
    rwa [eq b hb, congr_cut _ (D a) eq] at h

end Ellipse

end ChebyshevCut

#print axioms ChebyshevCut.leb_le_log
#print axioms ChebyshevCut.leb_eighteen_le_log
#print axioms ChebyshevCut.lebesgue_eighteen
#print axioms ChebyshevCut.lebesgue_log
#print axioms ChebyshevCut.norm_cut_le
#print axioms ChebyshevCut.norm_cut_le_log
#print axioms ChebyshevCut.cut_error
#print axioms ChebyshevCut.cut_two
#print axioms ChebyshevCut.cut_holds
