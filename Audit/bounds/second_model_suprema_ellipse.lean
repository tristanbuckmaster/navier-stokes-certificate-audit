import Mathlib

/-!
# Helper of `second_model_suprema.lean`: the ellipse with foci `±1`

Pure mathematics, no rounding. The region bounded by the ellipse with foci `±1` and half axes `a` and
`b = sqrt (a^2 - 1)` is the set of the `z` with `|z-1| + |z+1| ≤ 2a`. Here: its boundary points, the maximum
principle on it, and the growth of sine and cosine off the real axis.
-/

open Complex
open scoped ComplexConjugate

namespace bounds.second_model_suprema.ellipse

/-- The sum of the distances to `1` and `-1`. -/
noncomputable def foci (z : ℂ) : ℝ := ‖z - 1‖ + ‖z + 1‖

theorem foci_conj (z : ℂ) : foci (conj z) = foci z := by
  unfold foci
  have h1 : conj z - 1 = conj (z - 1) := by simp
  have h2 : conj z + 1 = conj (z + 1) := by simp
  rw [h1, h2, Complex.norm_conj, Complex.norm_conj]

theorem continuous_foci : Continuous foci := by
  unfold foci; fun_prop

/-- The point of parameter `φ` on the ellipse. -/
noncomputable def point (a φ : ℝ) : ℂ := ⟨a * Real.cos φ, Real.sqrt (a ^ 2 - 1) * Real.sin φ⟩

theorem norm_le_of_foci {z : ℂ} {a : ℝ} (h : foci z ≤ 2 * a) : ‖z‖ ≤ a := by
  have t := norm_add_le (z - 1) (z + 1)
  have e : z - 1 + (z + 1) = 2 * z := by ring
  rw [e, norm_mul, Complex.norm_two] at t
  unfold foci at h
  linarith

theorem im_sq_le_of_foci {z : ℂ} {a : ℝ} (h : foci z ≤ 2 * a) : z.im ^ 2 ≤ a ^ 2 - 1 := by
  have t := norm_add_le (-(conj (z - 1))) (z + 1)
  rw [norm_neg, Complex.norm_conj] at t
  set w : ℂ := ⟨1, z.im⟩ with hw
  have e : -(conj (z - 1)) + (z + 1) = 2 * w := by
    apply Complex.ext
    · simp [hw]; ring
    · simp [hw]; ring
  rw [e, norm_mul, Complex.norm_two] at t
  have hn : ‖w‖ ≤ a := by unfold foci at h; linarith
  have s := pow_le_pow_left₀ (norm_nonneg w) hn 2
  rw [Complex.sq_norm, Complex.normSq_apply] at s
  simp only [hw] at s
  nlinarith

/-- A real number with `|x| > a ≥ 1` is outside. -/
theorem abs_le_of_foci_real {x a : ℝ} (h : foci (x : ℂ) ≤ 2 * a) : |x| ≤ a := by
  have := norm_le_of_foci h
  rwa [Complex.norm_real, Real.norm_eq_abs] at this

/-- A boundary point with imaginary part `≥ 0` has a parameter in `[0, π]`. -/
theorem exists_point {z : ℂ} {a : ℝ} (a1 : 1 < a) (h : foci z = 2 * a) (hy : 0 ≤ z.im) :
    ∃ φ ∈ Set.Icc (0 : ℝ) Real.pi, z = point a φ := by
  set x := z.re with hx
  set y := z.im with hy'
  have a0 : 0 < a := lt_trans one_pos a1
  set d1 := ‖z - 1‖ with hd1
  set d2 := ‖z + 1‖ with hd2
  have s1 : d1 ^ 2 = (x - 1) ^ 2 + y ^ 2 := by
    rw [hd1, Complex.sq_norm, Complex.normSq_apply]
    simp [hx, hy']; ring
  have s2 : d2 ^ 2 = (x + 1) ^ 2 + y ^ 2 := by
    rw [hd2, Complex.sq_norm, Complex.normSq_apply]
    simp [hx, hy']; ring
  have sum : d1 + d2 = 2 * a := h
  have diff : (d2 - d1) * a = 2 * x := by
    have e : (d2 - d1) * (d1 + d2) = d2 ^ 2 - d1 ^ 2 := by ring
    rw [sum, s1, s2] at e
    nlinarith
  have e1 : d1 = a - x / a := by
    have : d2 - d1 = 2 * x / a := by
      rw [eq_div_iff a0.ne']; exact diff
    have h2 : 2 * x / a = 2 * (x / a) := by ring
    linarith
  have key : y ^ 2 = (a ^ 2 - 1) * (1 - (x / a) ^ 2) := by
    have h1 := s1
    rw [e1] at h1
    have h2 : (x / a) * a = x := div_mul_cancel₀ x a0.ne'
    have h3 : (a - x / a) ^ 2 = a ^ 2 - 2 * x + (x / a) ^ 2 := by
      have : (a - x / a) ^ 2 = a ^ 2 - 2 * ((x / a) * a) + (x / a) ^ 2 := by ring
      rw [this, h2]
    have h4 : (a ^ 2 - 1) * (1 - (x / a) ^ 2) = a ^ 2 - 1 - ((x / a) * a) ^ 2 + (x / a) ^ 2 := by ring
    rw [h4, h2]
    rw [h3] at h1
    nlinarith
  have b0 : 0 < a ^ 2 - 1 := by nlinarith
  have q : (x / a) ^ 2 ≤ 1 := by
    have h1 : 0 ≤ (a ^ 2 - 1) * (1 - (x / a) ^ 2) := key ▸ sq_nonneg y
    have := nonneg_of_mul_nonneg_right h1 b0
    linarith
  have q' := abs_le.1 ((sq_le_one_iff_abs_le_one _).1 q)
  refine ⟨Real.arccos (x / a), ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩, ?_⟩
  apply Complex.ext
  · change x = a * Real.cos (Real.arccos (x / a))
    rw [Real.cos_arccos q'.1 q'.2, mul_div_cancel₀ x a0.ne']
  · change y = Real.sqrt (a ^ 2 - 1) * Real.sin (Real.arccos (x / a))
    rw [Real.sin_arccos, ← Real.sqrt_mul b0.le, ← key, Real.sqrt_sq hy]

/-- **Maximum principle** on the region, for a function whose modulus is the same at `z` and at its conjugate:
the upper half of the boundary is enough. -/
theorem norm_le_on {a : ℝ} (a1 : 1 < a) {f : ℂ → ℂ} (diff : ∀ z, foci z ≤ 2 * a → DifferentiableAt ℂ f z)
    (sym : ∀ z, ‖f (conj z)‖ = ‖f z‖) {C : ℝ} (upper : ∀ φ ∈ Set.Icc (0 : ℝ) Real.pi, ‖f (point a φ)‖ ≤ C)
    {z : ℂ} (hz : foci z ≤ 2 * a) : ‖f z‖ ≤ C := by
  have boundary : ∀ w, foci w = 2 * a → ‖f w‖ ≤ C := by
    intro w hw
    rcases le_total 0 w.im with h | h
    · obtain ⟨φ, hφ, e⟩ := exists_point a1 hw h
      rw [e]; exact upper φ hφ
    · obtain ⟨φ, hφ, e⟩ := exists_point (z := conj w) a1 (by rw [foci_conj]; exact hw)
        (by rw [Complex.conj_im]; linarith)
      rw [← sym w, e]; exact upper φ hφ
  rcases hz.lt_or_eq with h | h
  swap
  · exact boundary z h
  set U : Set ℂ := {w | foci w < 2 * a} with hU
  have Uo : IsOpen U := isOpen_lt continuous_foci continuous_const
  have Ub : Bornology.IsBounded U := by
    refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := a)).subset fun w hw => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_le_of_foci (le_of_lt hw)
  have cl : closure U ⊆ {w | foci w ≤ 2 * a} :=
    closure_minimal (fun w (hw : foci w < 2 * a) => le_of_lt hw) (isClosed_le continuous_foci continuous_const)
  have dc : DiffContOnCl ℂ f U :=
    ⟨fun w hw => (diff w (le_of_lt hw)).differentiableWithinAt,
      fun w hw => (diff w (cl hw)).continuousAt.continuousWithinAt⟩
  refine Complex.norm_le_of_forall_mem_frontier_norm_le Ub dc (fun w hw => ?_) (subset_closure h)
  rw [Uo.frontier_eq] at hw
  exact boundary w (le_antisymm (cl hw.1) (not_lt.1 hw.2))

/-- The same for a lower bound of a function without zeros in the region. -/
theorem le_norm_on {a : ℝ} (a1 : 1 < a) {f : ℂ → ℂ} (diff : ∀ z, foci z ≤ 2 * a → DifferentiableAt ℂ f z)
    (sym : ∀ z, ‖f (conj z)‖ = ‖f z‖) (ne : ∀ z, foci z ≤ 2 * a → f z ≠ 0) {γ : ℝ} (γ0 : 0 < γ)
    (upper : ∀ φ ∈ Set.Icc (0 : ℝ) Real.pi, γ ≤ ‖f (point a φ)‖) {z : ℂ} (hz : foci z ≤ 2 * a) :
    γ ≤ ‖f z‖ := by
  have onpt : ∀ φ, foci (point a φ) ≤ 2 * a := by
    intro φ
    have a0 : 0 < a := lt_trans one_pos a1
    have b0 : 0 ≤ a ^ 2 - 1 := by nlinarith
    set c := Real.cos φ with hc
    have c1 : |c| ≤ 1 := Real.abs_cos_le_one φ
    have hs : Real.sin φ ^ 2 = 1 - c ^ 2 := by rw [hc]; linarith [Real.sin_sq_add_cos_sq φ]
    have dist : ∀ e : ℝ, e ^ 2 = 1 → ‖point a φ - (e : ℂ)‖ = a - e * c := by
      intro e he
      have nn : 0 ≤ a - e * c := by
        have h1 : |e| = 1 := by
          have := (sq_eq_sq_iff_abs_eq_abs e 1).1 (by rw [he]; norm_num)
          rwa [abs_one] at this
        have h2 : |e * c| ≤ 1 := by rw [abs_mul, h1, one_mul]; exact c1
        linarith [(abs_le.1 h2).2]
      refine (sq_eq_sq₀ (norm_nonneg _) nn).1 ?_
      rw [Complex.sq_norm, Complex.normSq_apply]
      have re : (point a φ - (e : ℂ)).re = a * c - e := by simp [point, hc]
      have im : (point a φ - (e : ℂ)).im = Real.sqrt (a ^ 2 - 1) * Real.sin φ := by simp [point]
      rw [re, im]
      have h3 : Real.sqrt (a ^ 2 - 1) * Real.sin φ * (Real.sqrt (a ^ 2 - 1) * Real.sin φ)
          = (a ^ 2 - 1) * (1 - c ^ 2) := by
        rw [← hs, ← pow_two, mul_pow, Real.sq_sqrt b0]
      rw [h3]
      linear_combination (1 - c ^ 2) * he
    have h1 := dist 1 (by norm_num)
    have h2 := dist (-1) (by norm_num)
    push_cast at h1 h2
    rw [sub_neg_eq_add] at h2
    unfold foci
    rw [h1, h2]
    linarith
  have h := norm_le_on (C := γ⁻¹) a1 (f := fun w => (f w)⁻¹)
    (fun w hw => (diff w hw).inv (ne w hw)) (fun w => by rw [norm_inv, norm_inv, sym w])
    (fun φ hφ => by
      rw [norm_inv]
      exact inv_anti₀ γ0 (upper φ hφ)) hz
  rw [norm_inv] at h
  exact (inv_le_inv₀ (norm_pos_iff.2 (ne z hz)) γ0).1 h

theorem norm_point_le {a φ : ℝ} (a1 : 1 < a) : ‖point a φ‖ ≤ a := by
  have a0 : 0 ≤ a := le_of_lt (lt_trans one_pos a1)
  have b0 : 0 ≤ a ^ 2 - 1 := by nlinarith
  refine (sq_le_sq₀ (norm_nonneg _) a0).1 ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  change a * Real.cos φ * (a * Real.cos φ)
    + Real.sqrt (a ^ 2 - 1) * Real.sin φ * (Real.sqrt (a ^ 2 - 1) * Real.sin φ) ≤ a ^ 2
  have h : Real.sqrt (a ^ 2 - 1) * Real.sin φ * (Real.sqrt (a ^ 2 - 1) * Real.sin φ)
      = (a ^ 2 - 1) * Real.sin φ ^ 2 := by
    rw [← pow_two, mul_pow, Real.sq_sqrt b0]
  rw [h]
  have h2 := Real.sin_sq_add_cos_sq φ
  nlinarith [sq_nonneg (Real.sin φ)]

/-! ### Sine and cosine off the real axis -/

theorem norm_cos_le (w : ℂ) : ‖Complex.cos w‖ ≤ Real.cosh w.im := by
  have h := norm_add_le (Complex.exp (w * I)) (Complex.exp (-w * I))
  rw [Complex.norm_exp, Complex.norm_exp] at h
  have r1 : (w * I).re = -w.im := by simp
  have r2 : (-w * I).re = w.im := by simp
  rw [r1, r2] at h
  have e : Complex.cos w = (Complex.exp (w * I) + Complex.exp (-w * I)) / 2 := by
    rw [Complex.cos]
  rw [e, norm_div, Complex.norm_two, Real.cosh_eq]
  linarith

theorem norm_sin_le (w : ℂ) : ‖Complex.sin w‖ ≤ Real.cosh w.im := by
  have e : Complex.sin w = Complex.cos (w - (Real.pi : ℂ) / 2) := by rw [Complex.cos_sub_pi_div_two]
  have i : (w - (Real.pi : ℂ) / 2).im = w.im := by simp
  rw [e, ← i]
  exact norm_cos_le _

private lemma sub_le_of_deriv {f f' : ℂ → ℂ} (d : ∀ x, HasDerivAt f (f' x) x)
    (bound : ∀ x, ‖f' x‖ ≤ Real.cosh x.im) (p q : ℂ) :
    ‖f p - f q‖ ≤ ‖p - q‖ * Real.cosh (|q.im| + ‖p - q‖) := by
  set r := ‖p - q‖ with hr
  have r0 : 0 ≤ r := norm_nonneg _
  have mem : p ∈ Metric.closedBall q r := by rw [Metric.mem_closedBall, dist_eq_norm]
  have self : q ∈ Metric.closedBall q r := Metric.mem_closedBall_self r0
  have h := (convex_closedBall q r).norm_image_sub_le_of_norm_deriv_le (f := f) (C := Real.cosh (|q.im| + r))
    (fun x _ => (d x).differentiableAt) (fun x hx => ?_) self mem
  · rw [← hr, mul_comm] at h; exact h
  rw [(d x).deriv]
  refine (bound x).trans (Real.cosh_le_cosh.2 ?_)
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  have h1 := Complex.abs_im_le_norm (x - q)
  rw [Complex.sub_im] at h1
  have h2 := abs_sub_abs_le_abs_sub x.im q.im
  rw [abs_of_nonneg (add_nonneg (abs_nonneg q.im) r0)]
  linarith

theorem norm_sin_sub_le (p q : ℂ) :
    ‖Complex.sin p - Complex.sin q‖ ≤ ‖p - q‖ * Real.cosh (|q.im| + ‖p - q‖) :=
  sub_le_of_deriv Complex.hasDerivAt_sin norm_cos_le p q

theorem norm_cos_sub_le (p q : ℂ) :
    ‖Complex.cos p - Complex.cos q‖ ≤ ‖p - q‖ * Real.cosh (|q.im| + ‖p - q‖) :=
  sub_le_of_deriv (f' := fun x => -Complex.sin x) Complex.hasDerivAt_cos
    (fun x => by rw [norm_neg]; exact norm_sin_le x) p q

theorem cosh_le_mul_exp (x y : ℝ) : Real.cosh x ≤ Real.cosh y * Real.exp |x - y| := by
  have h1 : Real.exp x ≤ Real.exp y * Real.exp |x - y| := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [le_abs_self (x - y)])
  have h2 : Real.exp (-x) ≤ Real.exp (-y) * Real.exp |x - y| := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [neg_le_abs (x - y)])
  have e : Real.cosh y * Real.exp |x - y|
      = (Real.exp y * Real.exp |x - y| + Real.exp (-y) * Real.exp |x - y|) / 2 := by
    rw [Real.cosh_eq]; ring
  rw [e, Real.cosh_eq]
  linarith

/-- The Chebyshev polynomials have real coefficients. -/
theorem norm_T_conj (n : ℤ) (z : ℂ) :
    ‖(Polynomial.Chebyshev.T ℂ n).eval (conj z)‖ = ‖(Polynomial.Chebyshev.T ℂ n).eval z‖ := by
  have h : (Polynomial.Chebyshev.T ℂ n).eval (conj z) = conj ((Polynomial.Chebyshev.T ℂ n).eval z) := by
    have m : (Polynomial.Chebyshev.T ℂ n).map (starRingEnd ℂ) = Polynomial.Chebyshev.T ℂ n :=
      Polynomial.Chebyshev.map_T _ n
    conv_lhs => rw [← m]
    rw [Polynomial.eval_map_apply]
  rw [h, Complex.norm_conj]

end bounds.second_model_suprema.ellipse
