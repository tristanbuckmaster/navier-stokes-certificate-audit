import Audit.Common.BeyondRightAngle

/-!
# A piece that reaches beyond the right angle: the change of the angle and the sum

`models/cell_models.md`, `enclose`, "Why" item 6 (e) and (f).

* `markov_arc`, `angle_change`: a trigonometric polynomial of degree at most 200 on an arc.
* `sum_step`, `factor_10`, `factor_2`: the sum.

The degree 200 of the family and its values on the arc are hypotheses.
-/

open Real Polynomial
open Polynomial.Chebyshev (T U)

namespace BeyondRightAngle

/-! ## (e) The change of the angle -/

/-- A shifted trigonometric sum has the same form. -/
private lemma shift (N : ℕ) (a b : ℕ → ℝ) (c ψ : ℝ) :
    ∑ j ∈ Finset.range N, (a j * cos (j * (c + ψ)) + b j * sin (j * (c + ψ)))
      = ∑ j ∈ Finset.range N, ((a j * cos (j * c) + b j * sin (j * c)) * cos (j * ψ)
          + (b j * cos (j * c) - a j * sin (j * c)) * sin (j * ψ)) := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_add, cos_add, sin_add]; ring

/-- **Markov's inequality on an arc.** `g` of degree at most 200, `|g| <= Z` for `|psi| <= h`,
`0.0141 <= h <= 0.015`. Then `g` changes by at most `1.14e7 Z` per unit of the angle there. -/
theorem markov_arc (a b : ℕ → ℝ) (g : ℝ → ℝ)
    (hg : ∀ ψ, g ψ = ∑ j ∈ Finset.range 201, (a j * cos (j * ψ) + b j * sin (j * ψ)))
    (h Z : ℝ) (h0 : 0.0141 ≤ h) (h1 : h ≤ 0.015) (hZ : ∀ ψ, |ψ| ≤ h → |g ψ| ≤ Z)
    {ψ1 ψ2 : ℝ} (m1 : |ψ1| ≤ h) (m2 : |ψ2| ≤ h) : |g ψ2 - g ψ1| ≤ 1.14e7 * Z * |ψ2 - ψ1| := by
  have pp := pi_gt_three
  set s : ℝ := sin (h / 2) with hs
  set k0 : ℝ := cos (h / 2) with hk0
  have s_lo : 0.007049 ≤ s := by
    have a1 : sin (0.00705 : ℝ) ≤ s :=
      sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    refine le_trans (le_trans ?_ (sin_ge_sub_cube (by norm_num))) a1
    norm_num
  have s_hi : s ≤ 0.0075 := (sin_le (by linarith)).trans (by linarith)
  have s0 : 0 < s := by linarith
  have k_lo : 0.9999 ≤ k0 := by
    have c := one_sub_sq_div_two_le_cos (x := h / 2)
    have q := pow_le_pow_left₀ (by linarith : 0 ≤ h / 2) (by linarith : h / 2 ≤ 0.0075) 2
    rw [hk0]; norm_num at q ⊢; linarith
  have k00 : 0 < k0 := by linarith
  set A : ℝ[X] := ∑ j ∈ Finset.range 201, C (a j) * (T ℝ (j : ℤ)).comp (1 - C 2 * X ^ 2) with hA
  set B : ℝ[X] := ∑ j ∈ Finset.range 201,
    C (b j) * (C 2 * X * (U ℝ ((j : ℤ) - 1)).comp (1 - C 2 * X ^ 2)) with hB
  have Aev : ∀ y, A.eval (-y) = A.eval y := by
    intro y; simp [hA, eval_finsetSum, eval_comp]
  have Bodd : ∀ y, B.eval (-y) = -B.eval y := by
    intro y
    simp only [hB, eval_finsetSum, eval_mul, eval_C, eval_X, eval_comp, eval_sub, eval_one, eval_pow,
      neg_sq]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have split : ∀ ψ, g ψ = A.eval (sin (ψ / 2)) + cos (ψ / 2) * B.eval (sin (ψ / 2)) := by
    intro ψ
    have c : 1 - 2 * sin (ψ / 2) ^ 2 = cos ψ := by
      have h := cos_two_mul' (ψ / 2)
      rw [show 2 * (ψ / 2) = ψ by ring] at h
      have q := sin_sq_add_cos_sq (ψ / 2)
      linarith
    have sn : sin ψ = 2 * sin (ψ / 2) * cos (ψ / 2) := by
      have h := sin_two_mul (ψ / 2)
      rwa [show 2 * (ψ / 2) = ψ by ring] at h
    rw [hg, hA, hB, eval_finsetSum, eval_finsetSum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [eval_mul, eval_C, eval_X, eval_comp, eval_sub, eval_one, eval_pow, c]
    have t := Polynomial.Chebyshev.T_real_cos ψ (j : ℤ)
    have v := Polynomial.Chebyshev.U_real_cos ψ ((j : ℤ) - 1)
    push_cast at t v
    rw [sub_add_cancel] at v
    rw [t, ← v, sn]; ring
  set P : ℝ[X] := A + C k0 * B with hP
  set Q : ℝ[X] := P.comp (C s * X) with hQ
  have inner : (1 - C 2 * X ^ 2 : ℝ[X]).natDegree ≤ 2 := by
    refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    exact (natDegree_C_mul_le _ _).trans (by simp)
  have Qdeg : Q.natDegree ≤ 400 := by
    have Ad : A.natDegree ≤ 400 := by
      refine natDegree_sum_le_of_forall_le _ _ fun j hj => (natDegree_C_mul_le _ _).trans ?_
      have j200 : j ≤ 200 := by have := Finset.mem_range.1 hj; omega
      refine natDegree_comp_le.trans ?_
      rw [Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]
      exact (Nat.mul_le_mul j200 inner).trans (by norm_num)
    have Bd : B.natDegree ≤ 400 := by
      refine natDegree_sum_le_of_forall_le _ _ fun j hj => (natDegree_C_mul_le _ _).trans ?_
      have j200 : j ≤ 200 := by have := Finset.mem_range.1 hj; omega
      rcases Nat.eq_zero_or_pos j with z | z
      · subst z; simp
      have e : ((j : ℤ) - 1) = ((j - 1 : ℕ) : ℤ) := by omega
      rw [e]
      refine natDegree_mul_le.trans ?_
      have l : (C 2 * X : ℝ[X]).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans natDegree_X_le
      have r : ((U ℝ ((j - 1 : ℕ) : ℤ)).comp (1 - C 2 * X ^ 2)).natDegree ≤ 199 * 2 := by
        refine natDegree_comp_le.trans (Nat.mul_le_mul ?_ inner)
        rw [Polynomial.Chebyshev.natDegree_U_natCast]; omega
      omega
    refine natDegree_comp_le.trans ?_
    have Pd : P.natDegree ≤ 400 :=
      (natDegree_add_le _ _).trans (max_le Ad ((natDegree_C_mul_le _ _).trans Bd))
    have l : (C s * X : ℝ[X]).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans natDegree_X_le
    exact (Nat.mul_le_mul Pd l).trans (by norm_num)
  -- |A| + cos |B| <= Z at the points sin(psi/2)
  have both : ∀ ψ, |ψ| ≤ h →
      |A.eval (sin (ψ / 2))| + cos (ψ / 2) * |B.eval (sin (ψ / 2))| ≤ Z ∧ k0 ≤ cos (ψ / 2) := by
    intro ψ hψ
    set y := sin (ψ / 2) with hy
    have c_ge : k0 ≤ cos (ψ / 2) := by
      rw [hk0, ← cos_abs (ψ / 2), abs_div, abs_two]
      exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith)
        (div_le_div_of_nonneg_right hψ (by norm_num))
    have c0 : 0 ≤ cos (ψ / 2) := le_trans k00.le c_ge
    have gp := hZ ψ hψ
    have gm := hZ (-ψ) (by rwa [abs_neg])
    rw [split] at gp gm
    rw [neg_div, sin_neg, cos_neg, ← hy, Aev, Bodd] at gm
    rw [← hy] at gp
    refine ⟨?_, c_ge⟩
    have e : cos (ψ / 2) * |B.eval y| = |cos (ψ / 2) * B.eval y| := by rw [abs_mul, abs_of_nonneg c0]
    rw [e]
    have gp' := abs_le.1 gp
    have gm' := abs_le.1 gm
    rcases abs_cases (A.eval y) with ⟨h, _⟩ | ⟨h, _⟩ <;>
      rcases abs_cases (cos (ψ / 2) * B.eval y) with ⟨h', _⟩ | ⟨h', _⟩ <;>
      rw [h, h'] <;> linarith [gp'.1, gp'.2, gm'.1, gm'.2]
  have Z0 : 0 ≤ Z := (abs_nonneg _).trans (hZ 0 (by rw [abs_zero]; linarith))
  have Qev : ∀ z, Q.eval z = A.eval (s * z) + k0 * B.eval (s * z) := by
    intro z; simp [hQ, hP, eval_comp]
  have Qmax : ∀ z ∈ Set.Icc (-1 : ℝ) 1, |Q.eval z| ≤ Z := by
    intro z hz
    have z1 : |z| ≤ 1 := abs_le.2 hz
    have sz : |s * z| ≤ s := by
      rw [abs_mul, abs_of_pos s0]; exact mul_le_of_le_one_right s0.le z1
    have sz1 : |s * z| ≤ 1 := sz.trans (by linarith)
    set ψ := 2 * arcsin (s * z) with hψdef
    have half : ψ / 2 = arcsin (s * z) := by rw [hψdef]; ring
    have sn : sin (ψ / 2) = s * z := by rw [half, sin_arcsin (abs_le.1 sz1).1 (abs_le.1 sz1).2]
    have hi : |ψ| ≤ h := by
      have up := monotone_arcsin (abs_le.1 sz).2
      have dn := monotone_arcsin (abs_le.1 sz).1
      have e : arcsin s = h / 2 := by rw [hs, arcsin_sin (by linarith) (by linarith)]
      rw [arcsin_neg] at dn
      rw [e] at up dn
      exact abs_le.2 ⟨by rw [hψdef]; linarith, by rw [hψdef]; linarith⟩
    obtain ⟨le, c_ge⟩ := both ψ hi
    rw [sn] at le
    rw [Qev]
    refine (abs_add_le _ _).trans (le_trans (add_le_add le_rfl ?_) le)
    rw [abs_mul, abs_of_nonneg k00.le]
    exact mul_le_mul_of_nonneg_right c_ge (abs_nonneg _)
  have PQ : ∀ η : ℝ, P.eval η = Q.eval (η / s) := by
    intro η
    rw [hQ, eval_comp, eval_C_mul, eval_X, mul_div_cancel₀ _ s0.ne']
  have dQ : ∀ η : ℝ, P.derivative.eval η = Q.derivative.eval (η / s) / s := by
    intro η
    have d : Q.derivative.eval (η / s) = P.derivative.eval η * s := by
      rw [hQ, derivative_comp, derivative_C_mul, derivative_X, mul_one, eval_mul, eval_C, eval_comp,
        eval_C_mul, eval_X, mul_div_cancel₀ _ s0.ne', mul_comm]
    rw [d, mul_div_cancel_right₀ _ s0.ne']
  have dP : ∀ η : ℝ, |η| ≤ s → |P.derivative.eval η| ≤ 160000 * Z / s := by
    intro η hη
    have m : η / s ∈ Set.Icc (-1 : ℝ) 1 := by
      refine abs_le.1 ?_
      rw [abs_div, abs_of_pos s0, div_le_one s0]
      exact hη
    have mk := BernsteinMarkov.markov Q 400 Qdeg Z Qmax m
    rw [dQ, abs_div, abs_of_pos s0]
    exact div_le_div_of_nonneg_right (mk.trans_eq (by norm_num)) s0.le
  -- the derivatives of the even and the odd part
  have dev : ∀ η : ℝ, A.derivative.eval (-η) = -A.derivative.eval η := by
    intro η
    have e : A.comp (-X) = A := Polynomial.funext fun y => by simp [eval_comp, Aev]
    have := congrArg (fun q : ℝ[X] => q.derivative.eval η) e
    simp only [derivative_comp, derivative_neg, derivative_X, eval_mul, eval_neg, eval_one, eval_comp,
      eval_X, neg_mul, one_mul] at this
    linarith
  have dod : ∀ η : ℝ, B.derivative.eval (-η) = B.derivative.eval η := by
    intro η
    have e : B.comp (-X) = -B := Polynomial.funext fun y => by simp [eval_comp, Bodd]
    have := congrArg (fun q : ℝ[X] => q.derivative.eval η) e
    simp only [derivative_comp, derivative_neg, derivative_X, eval_mul, eval_neg, eval_one, eval_comp,
      eval_X, neg_mul, one_mul, neg_inj] at this
    exact this
  have der : ∀ ψ, |ψ| ≤ h → HasDerivAt g
      (A.derivative.eval (sin (ψ / 2)) * (cos (ψ / 2) * (1 / 2))
        + (-sin (ψ / 2) * (1 / 2) * B.eval (sin (ψ / 2))
          + cos (ψ / 2) * (B.derivative.eval (sin (ψ / 2)) * (cos (ψ / 2) * (1 / 2))))) ψ := by
    intro ψ _
    have half : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) ψ := (hasDerivAt_id ψ).div_const 2
    have sn := half.sin
    have cs := half.cos
    have a1 := (A.hasDerivAt (sin (ψ / 2))).comp ψ sn
    have b1 := (B.hasDerivAt (sin (ψ / 2))).comp ψ sn
    have all := a1.add (cs.mul b1)
    refine all.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    rw [split]
    rfl
  have bound : ∀ ψ, |ψ| ≤ h → ‖deriv g ψ‖ ≤ 1.14e7 * Z := by
    intro ψ hψ
    rw [(der ψ hψ).deriv, Real.norm_eq_abs]
    set η := sin (ψ / 2) with hη
    set c := cos (ψ / 2) with hc
    have ηs : |η| ≤ s := by
      have e : |η| = sin (|ψ| / 2) := by
        rcases le_total 0 ψ with p | p
        · rw [hη, abs_of_nonneg p, abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by
            rw [abs_of_nonneg p] at hψ; linarith))]
        · rw [abs_of_nonpos p] at hψ ⊢
          rw [hη, abs_of_nonpos (sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)), neg_div, sin_neg]
      rw [e, hs]
      exact sin_le_sin_of_le_of_le_pi_div_two (by have := abs_nonneg ψ; linarith) (by linarith) (by linarith)
    obtain ⟨le, c_ge⟩ := both ψ hψ
    rw [← hη, ← hc] at le
    rw [← hc] at c_ge
    have c1 : c ≤ 1 := cos_le_one _
    have c0 : 0 ≤ c := le_trans k00.le c_ge
    have Bb : k0 * |B.eval η| ≤ Z := by
      have t := mul_le_mul_of_nonneg_right c_ge (abs_nonneg (B.eval η))
      have := abs_nonneg (A.eval η)
      linarith
    have sumd : |A.derivative.eval η| + k0 * |B.derivative.eval η| ≤ 160000 * Z / s := by
      have p := dP η ηs
      have m := dP (-η) (by rwa [abs_neg])
      simp only [hP, derivative_add, derivative_C_mul, eval_add, eval_C_mul, dev, dod] at p m
      have p' := abs_le.1 p
      have m' := abs_le.1 m
      have e : k0 * |B.derivative.eval η| = |k0 * B.derivative.eval η| := by rw [abs_mul, abs_of_nonneg k00.le]
      rw [e]
      rcases abs_cases (A.derivative.eval η) with ⟨h, _⟩ | ⟨h, _⟩ <;>
        rcases abs_cases (k0 * B.derivative.eval η) with ⟨h', _⟩ | ⟨h', _⟩ <;>
        rw [h, h'] <;> linarith [p'.1, p'.2, m'.1, m'.2]
    have e : A.derivative.eval η * (c * (1 / 2)) + (-η * (1 / 2) * B.eval η
          + c * (B.derivative.eval η * (c * (1 / 2))))
        = c * (1 / 2) * (A.derivative.eval η + c * B.derivative.eval η) - η * (1 / 2) * B.eval η := by ring
    rw [e]
    have first : |c * (1 / 2) * (A.derivative.eval η + c * B.derivative.eval η)| * (2 * k0)
        ≤ 160000 * Z / s := by
      have inside : |A.derivative.eval η + c * B.derivative.eval η| * k0 ≤ 160000 * Z / s := by
        refine le_trans (mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add le_rfl
          (show |c * B.derivative.eval η| ≤ |B.derivative.eval η| by
            rw [abs_mul, abs_of_nonneg c0]; exact mul_le_of_le_one_left (abs_nonneg _) c1))) k00.le) ?_
        have k1 : k0 ≤ 1 := cos_le_one _
        have := mul_le_of_le_one_right (abs_nonneg (A.derivative.eval η)) k1
        linarith
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ c * (1 / 2))]
      refine le_trans ?_ inside
      have : c * (1 / 2) * (2 * k0) ≤ k0 := by
        have := mul_le_of_le_one_left k00.le c1
        linarith
      have := mul_le_mul_of_nonneg_left this (abs_nonneg (A.derivative.eval η + c * B.derivative.eval η))
      linarith
    have second : |η * (1 / 2) * B.eval η| ≤ 0.004 * Z := by
      rw [abs_mul, abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
      have Bz : |B.eval η| ≤ 1.001 * Z := by
        have := mul_le_mul_of_nonneg_right k_lo (abs_nonneg (B.eval η))
        have := abs_nonneg (B.eval η)
        norm_num at this ⊢
        linarith
      have := mul_le_mul (mul_le_mul_of_nonneg_right (ηs.trans s_hi) (by norm_num : (0 : ℝ) ≤ 1 / 2)) Bz
        (abs_nonneg _) (by norm_num)
      refine this.trans ?_
      have e : (0.0075 : ℝ) * (1 / 2) * (1.001 * Z) = 0.00375375 * Z := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (by norm_num) Z0
    have firstZ : |c * (1 / 2) * (A.derivative.eval η + c * B.derivative.eval η)| ≤ 1.136e7 * Z := by
      have d : 160000 * Z / s ≤ 1.136e7 * Z * (2 * 0.9999) := by
        rw [div_le_iff₀ s0]
        have := mul_le_mul_of_nonneg_left s_lo (by positivity : 0 ≤ 1.136e7 * Z * (2 * 0.9999))
        refine le_trans ?_ this
        have e : 1.136e7 * Z * (2 * 0.9999) * 0.007049 = (1.136e7 * (2 * 0.9999) * 0.007049) * Z := by ring
        rw [e]
        exact mul_le_mul_of_nonneg_right (by norm_num) Z0
      have k2 : |c * (1 / 2) * (A.derivative.eval η + c * B.derivative.eval η)| * (2 * 0.9999)
          ≤ |c * (1 / 2) * (A.derivative.eval η + c * B.derivative.eval η)| * (2 * k0) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      exact le_of_mul_le_mul_right (k2.trans (first.trans d)) (by norm_num)
    refine (abs_sub _ _).trans ((add_le_add firstZ second).trans ?_)
    have e : 1.136e7 * Z + 0.004 * Z = (1.136e7 + 0.004) * Z := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (by norm_num) Z0
  have mv := (convex_Icc (-h) h).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := g) (C := 1.14e7 * Z)
    (fun z hz => (der z (abs_le.2 hz)).differentiableAt) (fun z hz => bound z (abs_le.2 hz))
    (abs_le.1 m1) (abs_le.1 m2)
  rwa [Real.norm_eq_abs, Real.norm_eq_abs] at mv

/-- **Item 6 (e).** `g` of degree at most 200 with `g ψs = S`, `|g| <= S` on `[ψs, ψs + 0.0282]`, `|ψ0 - ψs| <= J`.
If `1.14e7 J <= δ (1 - 1.14e7 J)`, then `g ψ0 >= (1 - δ) S`. -/
theorem angle_change (a b : ℕ → ℝ) (g : ℝ → ℝ)
    (hg : ∀ ψ, g ψ = ∑ j ∈ Finset.range 201, (a j * cos (j * ψ) + b j * sin (j * ψ)))
    (ψs ψ0 S J δ : ℝ) (at_s : g ψs = S) (arc : ∀ ψ ∈ Set.Icc ψs (ψs + 0.0282), |g ψ| ≤ S)
    (near : |ψ0 - ψs| ≤ J) (J1 : J ≤ 1e-8) (δ0 : 0 ≤ δ) (hδ : 1.14e7 * J ≤ δ * (1 - 1.14e7 * J)) :
    (1 - δ) * S ≤ g ψ0 := by
  have J0 : 0 ≤ J := (abs_nonneg _).trans near
  set d : ℝ := max 0 (ψs - ψ0) with hd
  have d0 : 0 ≤ d := le_max_left _ _
  have dJ : d ≤ J := max_le J0 (by rw [abs_sub_comm] at near; exact (le_abs_self _).trans near)
  set h : ℝ := (0.0282 + d) / 2 with hh
  set c : ℝ := ψs - d + h with hc
  have h_lo : 0.0141 ≤ h := by rw [hh]; linarith
  have h_hi : h ≤ 0.015 := by
    have : d ≤ 1e-8 := dJ.trans J1
    rw [hh]; norm_num at this ⊢; linarith
  set f : ℝ → ℝ := fun t => g (c + t) with hf
  have hf' : ∀ t, f t = ∑ j ∈ Finset.range 201,
      ((a j * cos (j * c) + b j * sin (j * c)) * cos (j * t)
        + (b j * cos (j * c) - a j * sin (j * c)) * sin (j * t)) := by
    intro t
    rw [hf]; simp only []
    rw [hg, shift]
  have fc : Continuous f := by
    have e : f = fun t => _ := funext hf'
    rw [e]
    exact continuous_finsetSum _ fun j _ => by fun_prop
  obtain ⟨tm, tmem, tmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 (by linarith : -h ≤ h))
    (fc.abs.continuousOn)
  set Z := |f tm| with hZ
  have Zmax : ∀ t, |t| ≤ h → |f t| ≤ Z := fun t ht => tmax (abs_le.1 ht)
  have Z0 : 0 ≤ Z := abs_nonneg _
  have S0 : 0 ≤ S := (abs_nonneg _).trans (arc ψs ⟨le_rfl, by norm_num⟩)
  have at_s' : |ψs - c| ≤ h := by
    rw [hc]; refine abs_le.2 ⟨?_, ?_⟩ <;> rw [hh] <;> norm_num <;> linarith
  have change : ∀ ψ, |ψ - c| ≤ h → |ψ - ψs| ≤ J → |g ψ - S| ≤ 1.14e7 * J * Z := by
    intro ψ h1 h2
    have m := markov_arc _ _ f hf' h Z h_lo h_hi Zmax at_s' h1
    have e1 : f (ψ - c) = g ψ := by rw [hf]; simp
    have e2 : f (ψs - c) = S := by rw [hf]; simp [at_s]
    rw [e1, e2, show ψ - c - (ψs - c) = ψ - ψs by ring] at m
    refine m.trans ((mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num) Z0)).trans_eq ?_)
    ring
  have ZS : Z ≤ S + 1.14e7 * J * Z := by
    have t1 := tmem.1
    have t2 := tmem.2
    have e : Z = |g (c + tm)| := rfl
    rcases le_or_gt ψs (c + tm) with p | p
    · have top : c + tm ≤ ψs + 0.0282 := by
        have : c + h = ψs + 0.0282 := by rw [hc, hh]; ring
        linarith
      have := arc (c + tm) ⟨p, top⟩
      rw [← e] at this
      have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1.14e7) J0) Z0
      linarith
    · have low : ψs - d ≤ c + tm := by
        have : c - h = ψs - d := by rw [hc]; ring
        linarith
      have m := change (c + tm) (by rwa [add_sub_cancel_left, abs_le]) (abs_le.2 ⟨by linarith, by linarith⟩)
      have t := abs_add_le (g (c + tm) - S) S
      rw [sub_add_cancel, abs_of_nonneg S0, ← e] at t
      linarith
  have at0 : |g ψ0 - S| ≤ 1.14e7 * J * Z := by
    refine change ψ0 ?_ near
    have e1 : ψs - ψ0 ≤ d := le_max_right _ _
    have e2 : ψ0 - ψs ≤ J := (le_abs_self _).trans near
    have J8 : J ≤ 0.0001 := J1.trans (by norm_num)
    have top : c + h = ψs + 0.0282 := by rw [hc, hh]; ring
    have bot : c - h = ψs - d := by rw [hc]; ring
    have : (0.0001 : ℝ) ≤ 0.0282 := by norm_num
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have small : 1.14e7 * J < 1 := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left J1 (by norm_num)) (by norm_num)
  have key : 1.14e7 * J * Z ≤ δ * S := by
    set L := 1.14e7 * J with hL
    have L0 : 0 ≤ L := mul_nonneg (by norm_num) J0
    have Z1 : Z * (1 - L) ≤ S := by linarith
    have a1 := mul_le_mul_of_nonneg_right hδ Z0
    have a2 := mul_le_mul_of_nonneg_left Z1 δ0
    have e : δ * (1 - L) * Z = δ * (Z * (1 - L)) := by ring
    rw [e] at a1
    exact a1.trans a2
  have := (abs_le.1 at0).1
  linarith

/-- `J <= 3.57e-9` (`n_1 <= 48`) gives `δ = 0.043`. -/
theorem delta_48 {J : ℝ} (J0 : 0 ≤ J) (h : J ≤ 3.57e-9) : 1.14e7 * J ≤ 0.043 * (1 - 1.14e7 * J) := by
  norm_num at h ⊢; linarith

/-- `J <= 1.41e-10` (`n_1 <= 9`) gives `δ = 0.0017`. -/
theorem delta_9 {J : ℝ} (J0 : 0 ≤ J) (h : J ≤ 1.41e-10) : 1.14e7 * J ≤ 0.0017 * (1 - 1.14e7 * J) := by
  norm_num at h ⊢; linarith

/-! ## (f) The sum -/

/-- **Item 6 (f).** `S <= F1 Y0 + T`, the number that is at most the bound of the piece. -/
theorem sum_step {S Y0 T F1 δ : ℝ} (S0 : 0 ≤ S) (T0 : 0 ≤ T) (TY : T ≤ Y0) (δ0 : 0 ≤ δ) (δ1 : δ ≤ 0.043)
    (F12 : F1 ≤ 1.2) (big : 1 + δ + 0.04 ≤ F1 * (1 - δ))
    (h : (1 - δ - 1e-12) * S ≤ (1 + 4e-10) * Y0 + (1 + 3e-5) * T) : S ≤ F1 * Y0 + T := by
  have Y00 : 0 ≤ Y0 := T0.trans TY
  have k0 : (0 : ℝ) < 1 - δ - 1e-12 := by
    have : (0.043 : ℝ) + 1e-12 < 1 := by norm_num
    linarith
  refine le_of_mul_le_mul_left (h.trans ?_) k0
  have a : (δ + 1e-12 + 3e-5) * T ≤ (δ + 1e-12 + 3e-5) * Y0 :=
    mul_le_mul_of_nonneg_left TY (by positivity)
  have b : (1 + 4e-10) + (δ + 1e-12 + 3e-5) ≤ (1 - δ - 1e-12) * F1 := by
    have s : 1e-12 * F1 ≤ 1e-12 * 1.2 := mul_le_mul_of_nonneg_left F12 (by norm_num)
    have e : (1 - δ - 1e-12) * F1 = F1 * (1 - δ) - 1e-12 * F1 := by ring
    have n : (4e-10 : ℝ) + 1e-12 + 3e-5 + 1e-12 * 1.2 ≤ 0.04 := by norm_num
    rw [e]
    linarith
  have c := mul_le_mul_of_nonneg_right b Y00
  have e : (1 - δ - 1e-12) * (F1 * Y0 + T) = (1 - δ - 1e-12) * F1 * Y0 + (1 - δ - 1e-12) * T := by ring
  rw [e]
  linarith

/-- `n_1 >= 10`: `F1 >= 1.133` and `F1 (1 - 0.043) >= 1 + 0.043 + 0.04`. -/
theorem factor_10 {n : ℕ} (h10 : 10 ≤ n) {F1 : ℝ} (hF : 1 ≤ F1 * cos (n * (π / (2 * (3 * n + 2)))))
    (F0 : 0 ≤ F1) : 1 + 0.043 + 0.04 ≤ F1 * (1 - 0.043) := by
  have lo := pi_gt_d4
  have hi := pi_lt_d4
  have nr : (10 : ℝ) ≤ n := by exact_mod_cast h10
  set θ : ℝ := n * (π / (2 * (3 * n + 2))) with hθ
  have d : (0 : ℝ) < 2 * (3 * n + 2) := by positivity
  have low : (0.4908 : ℝ) ≤ θ := by
    rw [hθ, ← mul_div_assoc, le_div_iff₀ d]
    have := mul_le_mul_of_nonneg_left lo.le (Nat.cast_nonneg (α := ℝ) n)
    norm_num at this ⊢; linarith
  have up : θ ≤ 0.53 := by
    rw [hθ, ← mul_div_assoc, div_le_iff₀ d]
    have := mul_le_mul_of_nonneg_left hi.le (Nat.cast_nonneg (α := ℝ) n)
    norm_num at this ⊢; linarith
  have c : cos θ ≤ 0.8826 := by
    have m : cos θ ≤ cos 0.4908 := cos_le_cos_of_nonneg_of_le_pi (by norm_num)
      (up.trans (le_trans (by norm_num) lo.le)) low
    have b := cos_bound (x := 0.4908) (by rw [abs_of_nonneg] <;> norm_num)
    have := (abs_le.1 b).2
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.4908)] at this
    norm_num at this m ⊢; linarith
  have := mul_le_mul_of_nonneg_left c F0
  have F : (1.133 : ℝ) ≤ F1 := by norm_num at this hF ⊢; linarith
  have := mul_le_mul_of_nonneg_right F (by norm_num : (0 : ℝ) ≤ 1 - 0.043)
  exact le_trans (by norm_num) this

/-- `2 <= n_1`: `F1 (1 - 0.0017) >= 1 + 0.0017 + 0.04` (the proof uses `F1 >= 1.07`). -/
theorem factor_2 {n : ℕ} (h2 : 2 ≤ n) {F1 : ℝ} (hF : 1 ≤ F1 * cos (n * (π / (2 * (3 * n + 2)))))
    (F0 : 0 ≤ F1) : 1 + 0.0017 + 0.04 ≤ F1 * (1 - 0.0017) := by
  have lo := pi_gt_d4
  have hi := pi_lt_d4
  have nr : (2 : ℝ) ≤ n := by exact_mod_cast h2
  set θ : ℝ := n * (π / (2 * (3 * n + 2))) with hθ
  have d : (0 : ℝ) < 2 * (3 * n + 2) := by positivity
  have low : (0.39 : ℝ) ≤ θ := by
    rw [hθ, ← mul_div_assoc, le_div_iff₀ d]
    have := mul_le_mul_of_nonneg_left lo.le (Nat.cast_nonneg (α := ℝ) n)
    norm_num at this ⊢; linarith
  have up : θ ≤ 0.53 := by
    rw [hθ, ← mul_div_assoc, div_le_iff₀ d]
    have := mul_le_mul_of_nonneg_left hi.le (Nat.cast_nonneg (α := ℝ) n)
    norm_num at this ⊢; linarith
  have c : cos θ ≤ 0.926 := by
    have m : cos θ ≤ cos 0.39 := cos_le_cos_of_nonneg_of_le_pi (by norm_num)
      (up.trans (le_trans (by norm_num) lo.le)) low
    have b := cos_bound (x := 0.39) (by rw [abs_of_nonneg] <;> norm_num)
    have := (abs_le.1 b).2
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.39)] at this
    norm_num at this m ⊢; linarith
  have := mul_le_mul_of_nonneg_left c F0
  have F : (1.07 : ℝ) ≤ F1 := by norm_num at this hF ⊢; linarith
  have := mul_le_mul_of_nonneg_right F (by norm_num : (0 : ℝ) ≤ 1 - 0.0017)
  exact le_trans (by norm_num) this

/-- The hypotheses of `angle_change` hold together: `g = 1`. -/
example : (1 - 0.043) * (1 : ℝ) ≤ 1 :=
  angle_change (fun j => if j = 0 then 1 else 0) 0 (fun _ => 1)
    (fun ψ => by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ j0; simp [j0]
      · simp)
    0 0 1 0 0.043 rfl (fun _ _ => by simp) (by simp) (by norm_num) (by norm_num) (by norm_num)

end BeyondRightAngle

#print axioms BeyondRightAngle.angle_change
#print axioms BeyondRightAngle.sum_step
#print axioms BeyondRightAngle.factor_10
#print axioms BeyondRightAngle.factor_2
