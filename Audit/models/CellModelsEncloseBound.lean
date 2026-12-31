import Audit.models.CellModelsEncloseStmt

/-!
# `models/cell_models.py`, `majorants`: the mathematics (step 1 of "Why")

Proof of `majorants.bound` of `CellModelsEncloseStmt.lean`: a polynomial of degree `n` that is at most `C` on
`[-1, 1]` is at most `C r^n` at a point on the ellipse with sum of half axes `r`.
-/

open NSOrbit NSOrbit.KitFloat Common Polynomial Metric

namespace models.cell_models

/-- `x = (w + 1/w)/2` with `|w| = halfAxes x >= 1`. -/
lemma joukowski (x : ℂ) : ∃ w : ℂ, w ≠ 0 ∧ 1 ≤ ‖w‖ ∧ ‖w‖ = halfAxes x ∧ x = (w + w⁻¹) / 2 := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ 2 - 1) (n := 2) two_pos
  have prod : (x + s) * (x - s) = 1 := by
    have e : (x + s) * (x - s) = x ^ 2 - s ^ 2 := by ring
    rw [e, hs]; ring
  have pick : ∃ w : ℂ, w ≠ 0 ∧ 1 ≤ ‖w‖ ∧ x = (w + w⁻¹) / 2 := by
    have w0 : x + s ≠ 0 := left_ne_zero_of_mul_eq_one prod
    have inv : (x + s)⁻¹ = x - s := inv_eq_of_mul_eq_one_right prod
    have xe : x = (x + s + (x + s)⁻¹) / 2 := by rw [inv]; ring
    by_cases h : 1 ≤ ‖x + s‖
    · exact ⟨x + s, w0, h, xe⟩
    · refine ⟨(x + s)⁻¹, inv_ne_zero w0, ?_, by rw [inv_inv, add_comm]; exact xe⟩
      rw [norm_inv]
      exact (one_le_inv₀ (norm_pos_iff.2 w0)).2 (not_le.1 h).le
  obtain ⟨w, w0, w1, xe⟩ := pick
  refine ⟨w, w0, w1, ?_, xe⟩
  set R := ‖w‖ with hR
  have R0 : 0 < R := lt_of_lt_of_le one_pos w1
  have a : x - 1 = (w - 1) ^ 2 / (2 * w) := by
    rw [xe]; field_simp <;> ring
  have b : x + 1 = (w + 1) ^ 2 / (2 * w) := by
    rw [xe]; field_simp <;> ring
  have na : ‖x - 1‖ = ‖w - 1‖ ^ 2 / (2 * R) := by
    rw [a, norm_div, norm_pow, norm_mul, ← hR]; norm_num
  have nb : ‖x + 1‖ = ‖w + 1‖ ^ 2 / (2 * R) := by
    rw [b, norm_div, norm_pow, norm_mul, ← hR]; norm_num
  have par : ‖w - 1‖ ^ 2 + ‖w + 1‖ ^ 2 = 2 * R ^ 2 + 2 := by
    rw [hR, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im]
    ring
  have half : (‖x - 1‖ + ‖x + 1‖) / 2 = (R + R⁻¹) / 2 := by
    rw [na, nb, ← add_div, par]; field_simp <;> ring
  have root : Real.sqrt (((R + R⁻¹) / 2) ^ 2 - 1) = (R - R⁻¹) / 2 := by
    have e : ((R + R⁻¹) / 2) ^ 2 - 1 = ((R - R⁻¹) / 2) ^ 2 := by field_simp <;> ring
    have le : R⁻¹ ≤ R := le_trans (inv_le_one_of_one_le₀ w1) w1
    rw [e, Real.sqrt_sq (by linarith)]
  unfold halfAxes
  rw [half, root]; ring

lemma halfAxes_nonneg (x : ℂ) : 0 ≤ halfAxes x := by
  unfold halfAxes; positivity

/-- **Bernstein-Walsh.** -/
lemma walsh (p : ℂ[X]) {n : ℕ} (hn : p.natDegree ≤ n) {C : ℝ} (hC : ∀ t : ℝ, |t| ≤ 1 → ‖p.eval (t : ℂ)‖ ≤ C)
    (x : ℂ) : ‖p.eval x‖ ≤ C * halfAxes x ^ n := by
  obtain ⟨w, w0, w1, wr, xe⟩ := joukowski x
  set g : ℂ → ℂ := fun v => ∑ k ∈ Finset.range (n + 1), p.coeff k * ((v ^ 2 + 1) / 2) ^ k * v ^ (n - k) with hg
  have gp : ∀ v : ℂ, v ≠ 0 → g v = v ^ n * p.eval ((v + v⁻¹) / 2) := by
    intro v v0
    rw [eval_eq_sum_range' (n := n + 1) (by omega), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have kn : k ≤ n := by
      have := Finset.mem_range.1 hk; omega
    have e : (v + v⁻¹) / 2 = ((v ^ 2 + 1) / 2) * v⁻¹ := by field_simp <;> ring
    have e2 : v ^ n = v ^ (n - k) * v ^ k := by rw [← pow_add, Nat.sub_add_cancel kn]
    have e3 : v ^ k * v⁻¹ ^ k = 1 := by rw [← mul_pow, mul_inv_cancel₀ v0, one_pow]
    rw [e, mul_pow, e2]
    calc p.coeff k * ((v ^ 2 + 1) / 2) ^ k * v ^ (n - k)
        = p.coeff k * ((v ^ 2 + 1) / 2) ^ k * v ^ (n - k) * (v ^ k * v⁻¹ ^ k) := by rw [e3, mul_one]
      _ = v ^ (n - k) * v ^ k * (p.coeff k * (((v ^ 2 + 1) / 2) ^ k * v⁻¹ ^ k)) := by ring
  have gd : Differentiable ℂ g := by
    rw [hg]
    refine Differentiable.fun_sum fun k _ => ?_
    fun_prop
  have circle : ∀ v ∈ sphere (0 : ℂ) 1, ‖g v‖ ≤ C := by
    intro v hv
    rw [mem_sphere_zero_iff_norm] at hv
    have v0 : v ≠ 0 := by
      intro h; rw [h, norm_zero] at hv; exact zero_ne_one hv
    have conj : v⁻¹ = (starRingEnd ℂ) v := Complex.inv_eq_conj hv
    have real : (v + v⁻¹) / 2 = ((v.re : ℝ) : ℂ) := by
      rw [conj, Complex.add_conj]; push_cast; ring
    rw [gp v v0, real, norm_mul, norm_pow, hv, one_pow, one_mul]
    exact hC _ ((Complex.abs_re_le_norm v).trans hv.le)
  have disc : ∀ v : ℂ, ‖v‖ ≤ 1 → ‖g v‖ ≤ C := by
    intro v hv
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) 1) isBounded_ball gd.diffContOnCl
      (fun z hz => ?_) ?_
    · rw [frontier_ball (0 : ℂ) one_ne_zero] at hz
      exact circle z hz
    · rw [closure_ball (0 : ℂ) one_ne_zero, mem_closedBall_zero_iff]
      exact hv
  have wi : ‖w⁻¹‖ ≤ 1 := by
    rw [norm_inv]; exact inv_le_one_of_one_le₀ w1
  have key := disc w⁻¹ wi
  have arg : (w⁻¹ + w⁻¹⁻¹) / 2 = x := by rw [inv_inv, add_comm]; exact xe.symm
  rw [gp w⁻¹ (inv_ne_zero w0), arg, norm_mul, norm_pow, norm_inv, inv_pow, wr] at key
  have r0 : 0 < halfAxes x ^ n := by
    rw [← wr]; exact pow_pos (lt_of_lt_of_le one_pos w1) n
  rw [mul_comm]
  rwa [inv_mul_le_iff₀ r0] at key

/-- On the ellipse with sum of half axes `r`, `|T_k| <= r^k`. -/
lemma chebyshev_bound (k : ℕ) (x : ℂ) : ‖(Chebyshev.T ℂ (k : ℤ)).eval x‖ ≤ halfAxes x ^ k := by
  have h := walsh (Chebyshev.T ℂ (k : ℤ)) (n := k) (by rw [Chebyshev.natDegree_T]; simp) (C := 1) (fun t ht => by
    rw [← Chebyshev.complex_ofReal_eval_T, Complex.norm_real, Real.norm_eq_abs]
    exact Chebyshev.abs_eval_T_real_le_one _ ht) x
  rwa [one_mul] at h

/-- The same for Legendre polynomials. -/
lemma legendre_bound_ellipse (a : ℕ) (x : ℂ) : ‖legendreC a x‖ ≤ halfAxes x ^ a := by
  set p : ℂ[X] := ((shiftedLegendre a).map (Int.castRingHom ℂ)).comp (C (1 / 2) - C (1 / 2) * X) with hp
  have ev : ∀ z : ℂ, p.eval z = legendreC a z := by
    intro z
    rw [hp, eval_comp, eval_map]
    unfold legendreC
    rw [aeval_def]
    have e : (C (1 / 2) - C (1 / 2) * X : ℂ[X]).eval z = (1 - z) / 2 := by
      simp only [eval_sub, eval_mul, eval_C, eval_X]; ring
    rw [e]
    rfl
  have deg : p.natDegree ≤ a := by
    rw [hp]
    refine natDegree_comp_le.trans ?_
    have h1 : ((shiftedLegendre a).map (Int.castRingHom ℂ)).natDegree ≤ a :=
      natDegree_map_le.trans (natDegree_shiftedLegendre a).le
    have h2 : (C (1 / 2) - C (1 / 2) * X : ℂ[X]).natDegree ≤ 1 := by
      refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      exact (natDegree_C_mul_le _ _).trans natDegree_X_le
    have := Nat.mul_le_mul h1 h2
    rwa [mul_one] at this
  have real : ∀ t : ℝ, |t| ≤ 1 → ‖p.eval (t : ℂ)‖ ≤ 1 := by
    intro t ht
    rw [ev]
    have e : legendreC a (t : ℂ) = ((Cells.legendre a t : ℝ) : ℂ) := by
      unfold legendreC Cells.legendre
      have k := aeval_algebraMap_apply ℂ ((1 - t) / 2 : ℝ) (shiftedLegendre a)
      have e1 : (algebraMap ℝ ℂ) ((1 - t) / 2) = (1 - (t : ℂ)) / 2 := by
        simp
      rw [e1] at k
      exact k
    rw [e, Complex.norm_real, Real.norm_eq_abs]
    refine (holds.fields.abs_legendre_le t a).trans (le_of_eq ?_)
    rw [holds.fields.TA_eq, max_eq_right ht, Chebyshev.T_eval_one]
  have h := walsh p deg real x
  rwa [one_mul, ev] at h

theorem majorants.bound_proof : majorants.bound := by
  intro m nt nx d coef A pt ps pd nq p ν1 ν2 n w β ξ η urho uz t s Q dinv logW hc v1 v2 hξ hη hrho hz ht hs hQ
    htinv hsinv hd hlog amp Amp phase
  have n0 : 0 ≤ n 0 := (halfAxes_nonneg _).trans hξ
  have n1 : 0 ≤ n 1 := (halfAxes_nonneg _).trans hη
  have n2 : 0 ≤ n 2 := (halfAxes_nonneg _).trans hrho
  have n3 : 0 ≤ n 3 := (halfAxes_nonneg _).trans hz
  have n4 : 0 ≤ n 4 := (norm_nonneg _).trans ht
  have n5 : 0 ≤ n 5 := (norm_nonneg _).trans hs
  have n6 : 0 ≤ n 6 := (norm_nonneg _).trans hQ
  have n8 : 0 ≤ n 8 := (norm_nonneg _).trans hsinv
  have n9 : 0 ≤ n 9 := (norm_nonneg _).trans hd
  -- a whole power with a bound for each sign
  have zp : ∀ (z : ℂ) (up down : ℝ) (k : ℤ), ‖z‖ ≤ up → (k < 0 → ‖z⁻¹‖ ≤ down) → ‖z ^ k‖ ≤ tpow up down k := by
    intro z up down k hu' hd'
    unfold tpow
    split_ifs with h
    · have e : z ^ k = z ^ k.toNat := by
        rw [← zpow_natCast, Int.toNat_of_nonneg h]
      rw [e, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hu' _
    · have e : z ^ k = z⁻¹ ^ (-k).toNat := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg, inv_zpow, inv_inv]
      rw [e, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hd' (by omega)) _
  have tp0 : ∀ (up down : ℝ) (k : ℤ), 0 ≤ up → (k < 0 → 0 ≤ down) → 0 ≤ tpow up down k := by
    intro up down k u0 d0
    unfold tpow
    split_ifs with h
    · exact pow_nonneg u0 _
    · exact pow_nonneg (d0 (by omega)) _
  have Ab : ∀ c, ‖Amp c‖ ≤ maj_comp n (A c) (pt c) (ps c) (pd c) (nq c) := by
    intro c
    have T1 : ‖t ^ pt c‖ ≤ tpow (n 4) (n 7) (pt c) := zp _ _ _ _ ht fun h => htinv c h
    have S1 : ‖s ^ ps c‖ ≤ tpow (n 5) (n 8) (ps c) := zp _ _ _ _ hs fun _ => hsinv
    have sum : ‖∑ k : Fin nt, ∑ l : Fin nx, coef c k l
        * ((Chebyshev.T ℂ (k.val : ℤ)).eval ξ * (Chebyshev.T ℂ (l.val : ℤ)).eval η)‖
        ≤ ∑ k : Fin nt, ∑ l : Fin nx, n 0 ^ k.val * n 1 ^ l.val * A c k l := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
      have a1 := (chebyshev_bound k.val ξ).trans (pow_le_pow_left₀ (halfAxes_nonneg _) hξ _)
      have a2 := (chebyshev_bound l.val η).trans (pow_le_pow_left₀ (halfAxes_nonneg _) hη _)
      rw [norm_mul, norm_mul, mul_comm (n 0 ^ k.val * n 1 ^ l.val)]
      exact mul_le_mul (hc c k l) (mul_le_mul a1 a2 (norm_nonneg _) (pow_nonneg n0 _))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ((norm_nonneg _).trans (hc c k l))
    have T0 : 0 ≤ tpow (n 4) (n 7) (pt c) := (norm_nonneg _).trans T1
    have S0 : 0 ≤ tpow (n 5) (n 8) (ps c) := (norm_nonneg _).trans S1
    show ‖amp_fun (coef c) (pt c) (ps c) (pd c) (nq c) ξ η t s Q dinv‖ ≤ _
    unfold amp_fun maj_comp
    rw [norm_mul, mul_comm (∑ k : Fin nt, ∑ l : Fin nx, n 0 ^ k.val * n 1 ^ l.val * A c k l), norm_mul,
      norm_mul, norm_mul, norm_pow, norm_pow]
    refine mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul T1 S1 (norm_nonneg _) T0)
      (pow_le_pow_left₀ (norm_nonneg _) hd _) (pow_nonneg (norm_nonneg _) _) (mul_nonneg T0 S0))
      (pow_le_pow_left₀ (norm_nonneg _) hQ _) (pow_nonneg (norm_nonneg _) _)
      (mul_nonneg (mul_nonneg T0 S0) (pow_nonneg n9 _))) sum (norm_nonneg _)
      (mul_nonneg (mul_nonneg (mul_nonneg T0 S0) (pow_nonneg n9 _)) (pow_nonneg n6 _))
  have l2A : l2 Amp ≤ amp := by
    unfold l2
    exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun c _ => pow_le_pow_left₀ (norm_nonneg _) (Ab c) 2)
  refine ⟨?_, l2A⟩
  -- the phase
  have ph : ‖phase‖ ≤ Real.exp (|w| * |β| * n 10) := by
    show ‖Complex.exp (Complex.I * ((w * (β / 2) : ℝ) : ℂ) * logW)‖ ≤ _
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.2 ?_
    have e : (Complex.I * ((w * (β / 2) : ℝ) : ℂ) * logW).re = -(w * (β / 2) * logW.im) := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [e]
    refine (neg_le_abs _).trans ?_
    rw [abs_mul, abs_mul, abs_div, abs_two]
    have e2 : |w| * (|β| / 2) * |logW.im| = |w| * |β| * (|logW.im| / 2) := by ring
    rw [e2]
    exact mul_le_mul_of_nonneg_left hlog (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have amp0 : 0 ≤ amp := Real.sqrt_nonneg _
  have first : l2 (fun c => Amp c * phase) ≤ amp * Real.exp (|w| * |β| * n 10) := by
    have e : (fun c => Amp c * phase) = fun c => phase * Amp c := by funext c; ring
    have h1 : l2 (fun c => phase * Amp c) = ‖phase‖ * l2 Amp := by
      unfold l2
      have h2 : ∑ c, ‖phase * Amp c‖ ^ 2 = ‖phase‖ ^ 2 * ∑ c, ‖Amp c‖ ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => by rw [norm_mul, mul_pow]
      rw [h2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    rw [e, h1, mul_comm amp]
    exact mul_le_mul ph l2A (l2_nonneg _) (Real.exp_pos _).le
  -- the model
  have second : l2 (fun c => model_fun (p c) ν1 ν2 urho uz)
      ≤ ∑ a, ∑ b, (∑ c, ‖p c a b‖) * (ν1 a * ν2 b) * n 2 ^ a.val * n 3 ^ b.val := by
    have l1 : ∀ f : Fin m → ℂ, l2 f ≤ ∑ c, ‖f c‖ := by
      intro f
      unfold l2
      rw [Real.sqrt_le_left (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _
    refine (l1 _).trans ?_
    have one : ∀ c, ‖model_fun (p c) ν1 ν2 urho uz‖
        ≤ ∑ a, ∑ b, ‖p c a b‖ * (ν1 a * ν2 b) * n 2 ^ a.val * n 3 ^ b.val := by
      intro c
      unfold model_fun
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
      have a1 := (legendre_bound_ellipse a.val urho).trans (pow_le_pow_left₀ (halfAxes_nonneg _) hrho _)
      have a2 := (legendre_bound_ellipse b.val uz).trans (pow_le_pow_left₀ (halfAxes_nonneg _) hz _)
      have nv : ‖(ν1 a : ℂ) * (ν2 b : ℂ)‖ = ν1 a * ν2 b := by
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (v1 a), abs_of_nonneg (v2 b)]
      rw [norm_mul, norm_mul, nv, norm_mul]
      have e : ‖p c a b‖ * (ν1 a * ν2 b) * n 2 ^ a.val * n 3 ^ b.val
          = ‖p c a b‖ * (ν1 a * ν2 b) * (n 2 ^ a.val * n 3 ^ b.val) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left (mul_le_mul a1 a2 (norm_nonneg _) (pow_nonneg n2 _))
        (mul_nonneg (norm_nonneg _) (mul_nonneg (v1 a) (v2 b)))
    refine (Finset.sum_le_sum fun c _ => one c).trans (le_of_eq ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  have tri := l2_add_le (fun c => Amp c * phase) (fun c => -model_fun (p c) ν1 ν2 urho uz)
  have neg : l2 (fun c => -model_fun (p c) ν1 ν2 urho uz) = l2 (fun c => model_fun (p c) ν1 ν2 urho uz) := by
    unfold l2; congr 1
    exact Finset.sum_congr rfl fun c _ => by rw [norm_neg]
  simp only [← sub_eq_add_neg] at tri
  linarith

end models.cell_models
