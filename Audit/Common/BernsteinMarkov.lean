import Audit.Common.ChebyshevCut
import NSOrbit.Proofs.SamplingS0
import NSOrbit.Proofs.SamplingS1Cos

/-!
# The inequalities of Bernstein and Markov

`models/cell_models.md`, `enclose`: `BernsteinMarkov.bernstein_trig`, `bernstein_cos`, `markov`, and the growth
outside `[-1, 1]` (`abs_eval_le_mul_abs_T`). Bernstein's inequality comes from the compiled comparison near a maximum,
`NSOrbit.SamplingS0Compare.trig_compare`.
-/

open Real Polynomial
open Polynomial.Chebyshev (T U)
open ChebyshevCut

namespace BernsteinMarkov

/-! ## cells-M1 (b): Bernstein and Markov -/

/-- **Bernstein's inequality** for a real trigonometric polynomial of degree `<= n`. -/
theorem bernstein_trig (n : ℕ) (c : ℤ → ℂ) (t : ℝ → ℝ) (M : ℝ)
    (ht : ∀ θ, (t θ : ℂ) = NSOrbit.trigSum n c θ) (hM : ∀ θ, |t θ| ≤ M) (θ : ℝ) :
    DifferentiableAt ℝ t θ ∧ |deriv t θ| ≤ n * M := by
  set c' : ℤ → ℂ := fun k => (k : ℂ) * Complex.I * c k with hc'
  have d : ∀ a : ℝ, HasDerivAt (NSOrbit.trigSum n c) (NSOrbit.trigSum n c' a) a := by
    intro a
    unfold NSOrbit.trigSum
    refine HasDerivAt.fun_sum fun k _ => ?_
    have e : HasDerivAt (fun u : ℝ => (k : ℂ) * (u : ℂ) * Complex.I) ((k : ℂ) * Complex.I) a := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := a)).const_mul (k : ℂ)).mul_const Complex.I
      simpa using this
    have h := (e.cexp).smul_const (c k)
    refine h.congr_deriv ?_
    simp only [hc', smul_eq_mul]; ring
  have te : t = fun a => (NSOrbit.trigSum n c a).re := by
    funext a; rw [← ht a, Complex.ofReal_re]
  have dt : ∀ a : ℝ, HasDerivAt t ((NSOrbit.trigSum n c' a).re) a := by
    intro a
    rw [te]
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt a (d a)
  have dreal : ∀ a : ℝ, ((deriv t a : ℝ) : ℂ) = NSOrbit.trigSum n c' a := by
    intro a
    have hi : HasDerivAt (fun u => (NSOrbit.trigSum n c u).im) ((NSOrbit.trigSum n c' a).im) a :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt a (d a)
    have z : (fun u => (NSOrbit.trigSum n c u).im) = fun _ => (0 : ℝ) := by
      funext u; rw [← ht u, Complex.ofReal_im]
    rw [z] at hi
    have i0 : (NSOrbit.trigSum n c' a).im = 0 := hi.unique (hasDerivAt_const a 0)
    rw [(dt a).deriv]
    exact Complex.ext (by simp) (by simp [i0])
  refine ⟨(dt θ).differentiableAt, ?_⟩
  have M0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  obtain ⟨θ1, h1⟩ := NSOrbit.SamplingS0.exists_global_max_trigSum n c'
  have big : ∀ a, |deriv t a| ≤ |deriv t θ1| := by
    intro a
    have := h1 a
    rwa [← dreal a, ← dreal θ1, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs] at this
  refine (big θ).trans ?_
  set D := |deriv t θ1| with hD
  rcases (show 0 ≤ D from abs_nonneg _).eq_or_lt with z | D0
  · rw [← z]; positivity
  rcases Nat.eq_zero_or_pos n with n0 | n1
  · exfalso
    have : NSOrbit.trigSum n c' θ1 = 0 := by
      subst n0
      simp [NSOrbit.trigSum, hc']
    rw [← dreal θ1] at this
    have z : deriv t θ1 = 0 := by exact_mod_cast this
    rw [hD, z, abs_zero] at D0
    exact lt_irrefl _ D0
  have nr : (0 : ℝ) < n := by exact_mod_cast n1
  obtain ⟨ε, ε1, εD⟩ : ∃ ε : ℝ, |ε| = 1 ∧ ε * deriv t θ1 = D := by
    rcases le_total 0 (deriv t θ1) with h | h
    · exact ⟨1, abs_one, by rw [one_mul, hD, abs_of_nonneg h]⟩
    · exact ⟨-1, by rw [abs_neg, abs_one], by rw [neg_one_mul, hD, abs_of_nonpos h]⟩
  have cmp := NSOrbit.SamplingS0Compare.trig_compare n (fun k => (ε : ℂ) * c' k) (fun a => ε * deriv t a) D θ1 n1 D0
    (fun a => by
      rw [Complex.ofReal_mul, dreal a]
      unfold NSOrbit.trigSum
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [smul_eq_mul]; ring)
    (fun a => by rw [abs_mul, ε1, one_mul]; exact big a) εD
  set w : ℝ := π / (2 * n) with hw
  have w0 : 0 < w := by have := pi_pos; positivity
  have nw : (n : ℝ) * w = π / 2 := by rw [hw]; field_simp
  set h : ℝ → ℝ := fun a => ε * t a - D / n * sin (n * (a - θ1)) with hh
  have dh : ∀ a, HasDerivAt h (ε * deriv t a - D * cos (n * (a - θ1))) a := by
    intro a
    have e1 : HasDerivAt (fun u => ε * t u) (ε * deriv t a) a := by
      rw [(dt a).deriv]; exact (dt a).const_mul ε
    have e2 : HasDerivAt (fun u : ℝ => (n : ℝ) * (u - θ1)) n a := by
      simpa using ((hasDerivAt_id a).sub_const θ1).const_mul (n : ℝ)
    have e3 := (e2.sin).const_mul (D / n)
    refine (e1.sub e3).congr_deriv ?_
    field_simp
  have mono : MonotoneOn h (Set.Icc (θ1 - w) (θ1 + w)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun a _ => (dh a).continuousAt.continuousWithinAt)
      (fun a _ => (dh a).differentiableAt.differentiableWithinAt) (fun a ha => ?_)
    rw [interior_Icc] at ha
    rw [(dh a).deriv]
    have near : |a - θ1| ≤ π / n := by
      have hw2 : w ≤ π / n := by
        rw [hw]
        exact div_le_div_of_nonneg_left pi_pos.le nr (by linarith)
      exact (abs_le.2 ⟨by linarith [ha.1], by linarith [ha.2]⟩).trans hw2
    have := cmp a near
    linarith
  have m := mono (Set.left_mem_Icc.2 (by linarith)) (Set.right_mem_Icc.2 (by linarith)) (by linarith)
  have s1 : sin (n * (θ1 - w - θ1)) = -1 := by
    rw [show (n : ℝ) * (θ1 - w - θ1) = -(π / 2) by rw [← nw]; ring, sin_neg, sin_pi_div_two]
  have s2 : sin (n * (θ1 + w - θ1)) = 1 := by
    rw [show (n : ℝ) * (θ1 + w - θ1) = π / 2 by rw [← nw]; ring, sin_pi_div_two]
  simp only [hh, s1, s2] at m
  have v : ∀ a, |ε * t a| ≤ M := fun a => by rw [abs_mul, ε1, one_mul]; exact hM a
  have va := (abs_le.1 (v (θ1 - w))).1
  have vb := (abs_le.1 (v (θ1 + w))).2
  have key : D / n ≤ M := by linarith
  rw [div_le_iff₀ nr] at key
  linarith

/-- Bernstein for `p (cos θ)`: `|p' (cos θ) sin θ| <= n M`. -/
theorem bernstein_cos (p : ℝ[X]) (n : ℕ) (hp : p.natDegree ≤ n) (M : ℝ)
    (hM : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x| ≤ M) (θ : ℝ) :
    |p.derivative.eval (cos θ) * sin θ| ≤ n * M := by
  obtain ⟨d, hd⟩ := NSOrbit.SamplingS1Cos.exists_trigSum_eq_eval_cos p n hp
  have h := (bernstein_trig n d (fun a => p.eval (cos a)) M (fun a => (hd a).symm)
    (fun a => hM _ (cos_mem_Icc a)) θ).2
  have e : HasDerivAt (fun a => p.eval (cos a)) (p.derivative.eval (cos θ) * -sin θ) θ :=
    (p.hasDerivAt (cos θ)).comp θ (hasDerivAt_cos θ)
  rw [e.deriv, mul_neg, abs_neg] at h
  exact h

/-- **Markov's inequality** on `[-1, 1]` (page line: "Let p be a real polynomial of degree <= n"). -/
theorem markov (p : ℝ[X]) (n : ℕ) (hp : p.natDegree ≤ n) (M : ℝ)
    (hM : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x| ≤ M) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |p.derivative.eval x| ≤ (n : ℝ) ^ 2 * M := by
  have M0 : 0 ≤ M := (abs_nonneg _).trans (hM x hx)
  rcases Nat.eq_zero_or_pos n with n0 | n1
  · have : p.natDegree = 0 := by omega
    rw [derivative_of_natDegree_zero this, eval_zero, abs_zero]; positivity
  have nr : (0 : ℝ) < n := by exact_mod_cast n1
  have n1r : (1 : ℝ) ≤ n := by exact_mod_cast n1
  have p0 := pi_pos
  set c : ℝ := cos (π / (2 * n)) with hc
  have half : π / (2 * n) ≤ π / 2 := div_le_div_of_nonneg_left p0.le two_pos (by linarith)
  have q0 : 0 < π / (2 * n) := by positivity
  have sinc0 : 1 / (n : ℝ) ≤ sin (π / (2 * n)) := by
    have := mul_le_sin q0.le half
    have e : 2 / π * (π / (2 * n)) = 1 / n := by field_simp
    rwa [e] at this
  have c0 : 0 ≤ c := cos_nonneg_of_mem_Icc ⟨by linarith, half⟩
  by_cases small : |x| ≤ c
  · have s : sin (π / (2 * n)) ≤ sin (arccos x) := by
      rw [sin_arccos, sin_eq_sqrt_one_sub_cos_sq q0.le (by linarith), ← hc]
      refine sqrt_le_sqrt ?_
      have := pow_le_pow_left₀ (abs_nonneg x) small 2
      rw [sq_abs] at this
      linarith
    have b := bernstein_cos p n hp M hM (arccos x)
    rw [cos_arccos hx.1 hx.2, abs_mul, abs_of_nonneg (le_trans (by positivity) (sinc0.trans s))] at b
    have t := mul_le_mul_of_nonneg_left (sinc0.trans s) (abs_nonneg (p.derivative.eval x))
    have u := t.trans b
    rw [mul_one_div, div_le_iff₀ nr] at u
    linarith [show (n : ℝ) * M * n = (n : ℝ) ^ 2 * M by ring]
  replace small : c < |x| := lt_of_not_ge small
  -- the zeros of T_n
  set θ : ℕ → ℝ := fun k => (2 * k + 1) * π / (2 * n) with hθ
  set v : ℕ → ℝ := fun k => cos (θ k) with hv
  set s := Finset.range n with hs
  have θmem : ∀ k ∈ s, π / (2 * n) ≤ θ k ∧ θ k ≤ π - π / (2 * n) := by
    intro k hk
    have kn : (k : ℝ) + 1 ≤ n := by
      have : k + 1 ≤ n := by simpa [hs] using hk
      exact_mod_cast this
    have e : π - π / (2 * n) = (2 * n - 1) * π / (2 * n) := by field_simp
    have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    constructor
    · rw [hθ]; exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    · rw [e, hθ]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) p0.le) (by positivity)
  have sinpos : ∀ k ∈ s, 0 < sin (θ k) := fun k hk => by
    have := θmem k hk
    exact sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have vabs : ∀ k ∈ s, |v k| ≤ c := by
    intro k hk
    have m := θmem k hk
    refine abs_le.2 ⟨?_, ?_⟩
    · have := cos_le_cos_of_nonneg_of_le_pi (x := θ k) (y := π - π / (2 * n)) (by linarith)
        (by linarith) m.2
      rwa [cos_pi_sub] at this
    · exact cos_le_cos_of_nonneg_of_le_pi q0.le (by linarith) m.1
  have inj : Set.InjOn v s := by
    intro a ha b hb e
    have ma := θmem a ha
    have mb := θmem b hb
    have : θ a = θ b := injOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ e
    simp only [hθ] at this
    rw [div_left_inj' (by positivity), mul_left_inj' p0.ne'] at this
    exact_mod_cast (by linarith : (a : ℝ) = b)
  -- T_n = 2^(n-1) * nodal
  have Tn : T ℝ (n : ℤ) = C (2 ^ (n - 1)) * Lagrange.nodal s v := by
    have roots : (T ℝ (n : ℤ)).roots = (s.image v).val := Polynomial.Chebyshev.roots_T_real n
    have card : (s.image v).card = n := by rw [Finset.card_image_of_injOn inj, hs, Finset.card_range]
    have h := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := T ℝ (n : ℤ)) (by
      rw [roots, Finset.card_val, card, Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast])
    rw [roots, Polynomial.Chebyshev.leadingCoeff_T, Int.natAbs_natCast, Finset.prod_map_val,
      Finset.prod_image inj] at h
    rw [← h, Lagrange.nodal_eq]
  have two : (0 : ℝ) < 2 ^ (n - 1) := by positivity
  set N' : ℕ → ℝ := fun k => ∏ j ∈ s.erase k, (v k - v j) with hN'
  have N'abs : ∀ k ∈ s, |N' k| * (2 ^ (n - 1) * sin (θ k)) = n := by
    intro k hk
    have a : (T ℝ (n : ℤ)).derivative.eval (v k) = 2 ^ (n - 1) * N' k := by
      rw [Tn, derivative_C_mul, eval_C_mul, Lagrange.eval_nodal_derivative_eval_node_eq hk,
        Lagrange.eval_nodal]
    have b : (T ℝ (n : ℤ)).derivative.eval (v k) * sin (θ k) = n * sin (n * θ k) := by
      rw [Polynomial.Chebyshev.T_derivative_eq_U, eval_mul, mul_assoc, hv]
      simp only []
      rw [Polynomial.Chebyshev.U_real_cos]
      simp
    have d : |sin (n * θ k)| = 1 := by
      have e : (n : ℝ) * θ k = π / 2 + k * π := by
        rw [hθ]; field_simp; ring
      rw [e, sin_add_nat_mul_pi, sin_pi_div_two, mul_one, abs_pow, abs_neg, abs_one, one_pow]
    have h := congrArg abs b
    rw [a, abs_mul, abs_mul, abs_mul, abs_of_pos two, abs_of_pos (sinpos k hk), abs_of_pos nr, d,
      mul_one] at h
    rw [← h]; ring
  have Nne : ∀ k ∈ s, N' k ≠ 0 := by
    intro k hk z
    have h := N'abs k hk
    rw [z, abs_zero, zero_mul] at h
    exact nr.ne h
  -- interpolation of p' at the zeros
  have deg : p.derivative.degree < (s.card : ℕ) := by
    rw [hs, Finset.card_range]
    rcases eq_or_ne p.derivative 0 with z | z
    · rw [z, degree_zero]; exact WithBot.bot_lt_coe _
    · refine (natDegree_lt_iff_degree_lt z).1 ?_
      have := natDegree_derivative_lt (p := p) (fun h => z (derivative_of_natDegree_zero h))
      omega
  have interp := Lagrange.eq_interpolate (v := v) inj deg
  set prodx : ℕ → ℝ := fun k => ∏ j ∈ s.erase k, (x - v j) with hprod
  have ev : p.derivative.eval x = ∑ k ∈ s, p.derivative.eval (v k) / N' k * prodx k := by
    conv_lhs => rw [interp]
    rw [Lagrange.interpolate_apply, eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eval_C_mul]
    unfold Lagrange.basis Lagrange.basisDivisor
    rw [eval_prod]
    simp only [eval_mul, eval_C, eval_sub, eval_X]
    rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, hN', hprod]
    ring
  have coef : ∀ k ∈ s, |p.derivative.eval (v k) / N' k| ≤ 2 ^ (n - 1) * M := by
    intro k hk
    have b := bernstein_cos p n hp M hM (θ k)
    rw [abs_mul, abs_of_pos (sinpos k hk)] at b
    change |p.derivative.eval (v k)| * sin (θ k) ≤ n * M at b
    rw [abs_div, div_le_iff₀ (abs_pos.2 (Nne k hk))]
    refine le_of_mul_le_mul_right ?_ (sinpos k hk)
    refine b.trans (le_of_eq ?_)
    rw [← N'abs k hk]; ring
  -- all the products have the same sign
  have sign : |∑ k ∈ s, prodx k| = ∑ k ∈ s, |prodx k| := by
    have card : ∀ k ∈ s, (s.erase k).card = n - 1 := fun k hk => by
      rw [Finset.card_erase_of_mem hk, hs, Finset.card_range]
    rcases lt_abs.1 small with h | h
    · have pos : ∀ k ∈ s, 0 ≤ prodx k := fun k _ => Finset.prod_nonneg fun j hj => by
        have := (abs_le.1 (vabs j (Finset.mem_of_mem_erase hj))).2
        linarith
      rw [abs_of_nonneg (Finset.sum_nonneg pos)]
      exact Finset.sum_congr rfl fun k hk => (abs_of_nonneg (pos k hk)).symm
    · have pos : ∀ k ∈ s, 0 ≤ (-1 : ℝ) ^ (n - 1) * prodx k := fun k hk => by
        have e : (-1 : ℝ) ^ (n - 1) * prodx k = ∏ j ∈ s.erase k, (v j - x) := by
          rw [← card k hk, hprod]
          simp only []
          rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun j _ => by ring
        rw [e]
        refine Finset.prod_nonneg fun j hj => ?_
        have := (abs_le.1 (vabs j (Finset.mem_of_mem_erase hj))).1
        linarith
      have one : |(-1 : ℝ) ^ (n - 1)| = 1 := by rw [abs_pow, abs_neg, abs_one, one_pow]
      have each : ∀ k ∈ s, |prodx k| = (-1 : ℝ) ^ (n - 1) * prodx k := fun k hk => by
        rw [← abs_of_nonneg (pos k hk), abs_mul, one, one_mul]
      rw [Finset.sum_congr rfl each, ← Finset.mul_sum]
      have t := Finset.sum_nonneg pos
      rw [← Finset.mul_sum] at t
      rw [← abs_of_nonneg t, abs_mul, one, one_mul]
  have der : (Lagrange.nodal s v).derivative.eval x = ∑ k ∈ s, prodx k := by
    rw [Lagrange.derivative_nodal, eval_finsetSum]
    simp only [Lagrange.eval_nodal, hprod]
  have Tder : |(T ℝ (n : ℤ)).derivative.eval x| ≤ (n : ℝ) ^ 2 := by
    have h := Polynomial.Chebyshev.abs_iterate_derivative_T_real_le (n : ℤ) 1 (abs_le.2 hx)
    simp only [Function.iterate_one] at h
    refine h.trans (le_of_eq ?_)
    rw [Polynomial.Chebyshev.T_derivative_eq_U, eval_mul, Polynomial.Chebyshev.U_eval_one]
    simp [sq]
  rw [ev]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have le1 : ∑ k ∈ s, |p.derivative.eval (v k) / N' k * prodx k| ≤
      ∑ k ∈ s, 2 ^ (n - 1) * M * |prodx k| := by
    refine Finset.sum_le_sum fun k hk => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (coef k hk) (abs_nonneg _)
  refine le1.trans ?_
  rw [← Finset.mul_sum, ← sign, ← der]
  have e : 2 ^ (n - 1) * M * |(Lagrange.nodal s v).derivative.eval x| =
      M * |(T ℝ (n : ℤ)).derivative.eval x| := by
    rw [Tn, derivative_C_mul, eval_C_mul, abs_mul, abs_of_pos two]; ring
  rw [e, mul_comm ((n : ℝ) ^ 2)]
  exact mul_le_mul_of_nonneg_left Tder M0

/-- **cells-M1 (c)**: outside `[-1, 1]` a polynomial of degree `<= n` grows at most like `T_n`. -/
theorem abs_eval_le_mul_abs_T (p : ℝ[X]) (n : ℕ) (hp : p.natDegree ≤ n) (M : ℝ)
    (hM : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x| ≤ M) {x : ℝ} (hx : 1 ≤ |x|) :
    |p.eval x| ≤ M * |(T ℝ (n : ℤ)).eval x| := by
  have M0 : 0 ≤ M := (abs_nonneg _).trans (hM 1 (by norm_num))
  have unit : ∀ q : ℝ[X], q.natDegree ≤ n → (∀ y ∈ Set.Icc (-1 : ℝ) 1, |q.eval y| ≤ 1) →
      ∀ y : ℝ, 1 ≤ y → |q.eval y| ≤ (T ℝ (n : ℤ)).eval y := by
    intro q hq hb y hy
    have a := Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one (k := 0) hy
      (degree_le_of_natDegree_le hq) hb
    have b := Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one (k := 0) (P := -q) hy
      (by rw [degree_neg]; exact degree_le_of_natDegree_le hq)
      (fun z hz => by rw [eval_neg, abs_neg]; exact hb z hz)
    simp only [Function.iterate_zero, id_eq, eval_neg] at a b
    exact abs_le.2 ⟨by linarith, a⟩
  have key : ∀ q : ℝ[X], q.natDegree ≤ n → (∀ y ∈ Set.Icc (-1 : ℝ) 1, |q.eval y| ≤ 1) →
      |q.eval x| ≤ |(T ℝ (n : ℤ)).eval x| := by
    intro q hq hb
    rcases le_abs.1 hx with h | h
    · exact (unit q hq hb x h).trans (le_abs_self _)
    · have hq' : (q.comp (-X)).natDegree ≤ n := by
        refine natDegree_comp_le.trans ?_
        rw [natDegree_neg, natDegree_X, mul_one]; exact hq
      have a := unit (q.comp (-X)) hq' (fun y hy => by
        rw [eval_comp, eval_neg, eval_X]
        exact hb _ ⟨by linarith [hy.2], by linarith [hy.1]⟩) (-x) h
      rw [eval_comp, eval_neg, eval_X, neg_neg] at a
      refine a.trans ?_
      rw [Polynomial.Chebyshev.T_eval_neg]
      refine (le_abs_self _).trans (le_of_eq ?_)
      rw [abs_mul]
      rcases Int.even_or_odd (n : ℤ) with e | e
      · rw [Int.negOnePow_even _ e]; simp
      · rw [Int.negOnePow_odd _ e]; simp
  refine le_of_forall_pos_le_add fun ε ε0 => ?_
  set B := |(T ℝ (n : ℤ)).eval x| with hB
  have B0 : 0 ≤ B := abs_nonneg _
  set δ := ε / (B + 1) with hδ
  have δ0 : 0 < δ := by positivity
  have Md : 0 < M + δ := by linarith
  have h := key (C ((M + δ)⁻¹) * p) ((natDegree_C_mul_le _ _).trans hp) (fun y hy => by
    rw [eval_C_mul, abs_mul, abs_inv, abs_of_pos Md, inv_mul_le_one₀ Md]
    exact (hM y hy).trans (by linarith))
  rw [eval_C_mul, abs_mul, abs_inv, abs_of_pos Md, inv_mul_le_iff₀ Md] at h
  have : δ * B ≤ ε := by
    rw [hδ, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  nlinarith

end BernsteinMarkov

#print axioms BernsteinMarkov.bernstein_trig
#print axioms BernsteinMarkov.bernstein_cos
#print axioms BernsteinMarkov.markov
#print axioms BernsteinMarkov.abs_eval_le_mul_abs_T
