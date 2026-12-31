import Audit.Common.BernsteinMarkov

/-!
# The arc next to the axis

`models/cell_models.md`, `enclose`, item 5 (d)-(f) under "Why" (`AxisArc.arc_change`). It takes the bound of the arc
(items (a) to (c)) as given.
-/

open Real Polynomial
open Polynomial.Chebyshev (T U)
open ChebyshevCut BernsteinMarkov

namespace AxisArc

/-! ## cells-M1 (d): item 5 (d)-(f), the arc next to the axis -/

/-- The scalar case of `arc_change`, degree at most 46. -/
lemma arc_change_real (a b : ℕ → ℝ) (g : ℝ → ℝ)
    (hg : ∀ ψ, g ψ = ∑ j ∈ Finset.range 47, (a j * cos (j * ψ) + b j * sin (j * ψ)))
    (ψ0 ψ' Z : ℝ) (h0 : |ψ0| ≤ 1.12e-4)
    (hZ : ∀ ψ, |ψ0| ≤ |ψ| → |ψ| ≤ 0.0282 → |g ψ| ≤ Z)
    (hψ : |ψ' - ψ0| ≤ 2.05 * (2 : ℝ) ^ (-53 : ℤ)) :
    |g ψ' - g ψ0| ≤ 7200 * (2 : ℝ) ^ (-53 : ℤ) * Z := by
  set u : ℝ := (2 : ℝ) ^ (-53 : ℤ) with hu
  have u0 : 0 < u := by positivity
  have u1 : u ≤ 1.2e-16 := by rw [hu]; norm_num
  set w : ℝ := 0.0282 with hw
  set s : ℝ := sin (w / 2) with hs
  set k0 : ℝ := cos (w / 2) with hk0
  have sdef : s = sin 0.0141 := by rw [hs, hw]; norm_num
  have s_lo : 0.0140995 ≤ s := by
    rw [sdef]
    refine le_trans ?_ (sin_ge_sub_cube (by norm_num))
    norm_num
  have s_hi : s ≤ 0.0141 := by rw [sdef]; exact sin_le (by norm_num)
  have s0 : 0 < s := by linarith
  have k_lo : 0.999 ≤ k0 := by
    have h := one_sub_sq_div_two_le_cos (x := w / 2)
    rw [hk0]; refine le_trans ?_ h; rw [hw]; norm_num
  -- the numbers are kept opaque: the linear arithmetic must not unfold them
  clear_value u w s k0
  -- the even and the odd part
  set A : ℝ[X] := ∑ j ∈ Finset.range 47, C (a j) * (T ℝ (j : ℤ)).comp (1 - C 2 * X ^ 2) with hA
  set B : ℝ[X] := ∑ j ∈ Finset.range 47,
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
  have Qev : ∀ z, Q.eval z = A.eval (s * z) + k0 * B.eval (s * z) := by
    intro z; simp [hQ, hP, eval_comp]
  have Qdeg : Q.natDegree ≤ 92 := by
    have inner : (1 - C 2 * X ^ 2 : ℝ[X]).natDegree ≤ 2 := by
      refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      exact (natDegree_C_mul_le _ _).trans (by simp)
    have Ad : A.natDegree ≤ 92 := by
      refine natDegree_sum_le_of_forall_le _ _ fun j hj => (natDegree_C_mul_le _ _).trans ?_
      have j46 : j ≤ 46 := by have := Finset.mem_range.1 hj; omega
      refine natDegree_comp_le.trans ?_
      rw [Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]
      exact (Nat.mul_le_mul j46 inner).trans (by norm_num)
    have Bd : B.natDegree ≤ 92 := by
      refine natDegree_sum_le_of_forall_le _ _ fun j hj => (natDegree_C_mul_le _ _).trans ?_
      have j46 : j ≤ 46 := by have := Finset.mem_range.1 hj; omega
      rcases Nat.eq_zero_or_pos j with z | z
      · subst z; simp
      have e : ((j : ℤ) - 1) = ((j - 1 : ℕ) : ℤ) := by omega
      rw [e]
      refine natDegree_mul_le.trans ?_
      have l : (C 2 * X : ℝ[X]).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans natDegree_X_le
      have r : ((U ℝ ((j - 1 : ℕ) : ℤ)).comp (1 - C 2 * X ^ 2)).natDegree ≤ 45 * 2 := by
        refine natDegree_comp_le.trans (Nat.mul_le_mul ?_ inner)
        rw [Polynomial.Chebyshev.natDegree_U_natCast]; omega
      omega
    refine natDegree_comp_le.trans ?_
    have Pd : P.natDegree ≤ 92 :=
      (natDegree_add_le _ _).trans (max_le Ad ((natDegree_C_mul_le _ _).trans Bd))
    have l : (C s * X : ℝ[X]).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans natDegree_X_le
    exact (Nat.mul_le_mul Pd l).trans (by norm_num)
  -- |P| <= Z at the points +-sin(psi/2)
  have atψ : ∀ ψ, |ψ0| ≤ |ψ| → |ψ| ≤ w → |P.eval (sin (ψ / 2))| ≤ Z ∧ |P.eval (-sin (ψ / 2))| ≤ Z := by
    intro ψ h1 h2
    set y := sin (ψ / 2) with hy
    have c_ge : k0 ≤ cos (ψ / 2) := by
      rw [hk0, ← cos_abs (ψ / 2), abs_div, abs_two]
      exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by rw [hw]; linarith [pi_gt_three])
        (div_le_div_of_nonneg_right h2 (by norm_num))
    have c0 : 0 ≤ cos (ψ / 2) := le_trans (by linarith) c_ge
    have gp := hZ ψ h1 h2
    have gm := hZ (-ψ) (by rwa [abs_neg]) (by rwa [abs_neg])
    rw [split] at gp gm
    rw [neg_div, sin_neg, cos_neg, ← hy, Aev, Bodd] at gm
    rw [← hy] at gp
    have both : |A.eval y| + cos (ψ / 2) * |B.eval y| ≤ Z := by
      have e : cos (ψ / 2) * |B.eval y| = |cos (ψ / 2) * B.eval y| := by rw [abs_mul, abs_of_nonneg c0]
      rw [e]
      have gp' := abs_le.1 gp
      have gm' := abs_le.1 gm
      rcases abs_cases (A.eval y) with ⟨h, _⟩ | ⟨h, _⟩ <;>
        rcases abs_cases (cos (ψ / 2) * B.eval y) with ⟨h', _⟩ | ⟨h', _⟩ <;>
        rw [h, h'] <;> linarith [gp'.1, gp'.2, gm'.1, gm'.2]
    have le : ∀ z : ℝ, |z| = |B.eval y| → |A.eval y| + |k0 * z| ≤ Z := by
      intro z hz
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ k0), hz]
      exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right c_ge (abs_nonneg _))) both
    constructor
    · rw [hP, eval_add, eval_C_mul]
      exact (abs_add_le _ _).trans (le _ rfl)
    · rw [hP, eval_add, eval_C_mul, Aev, Bodd]
      exact (abs_add_le _ _).trans (le _ (abs_neg _))
  have Z0 : 0 ≤ Z := (abs_nonneg _).trans (hZ ψ0 le_rfl (h0.trans (by rw [hw]; norm_num)))
  set σ : ℝ := sin (|ψ0| / 2) / s with hσ
  have half0 : 0 ≤ |ψ0| / 2 := by positivity
  have sin0 : 0 ≤ sin (|ψ0| / 2) := sin_nonneg_of_nonneg_of_le_pi half0 (by linarith [pi_gt_three])
  have σ0 : 0 ≤ σ := div_nonneg sin0 s0.le
  have σ1 : σ ≤ 0.003972 := by
    rw [hσ, div_le_iff₀ s0]
    have : sin (|ψ0| / 2) ≤ 5.6e-5 := (sin_le half0).trans (by
      have e : (1.12e-4 : ℝ) / 2 = 5.6e-5 := by norm_num
      linarith)
    exact this.trans (le_trans (by norm_num) (mul_le_mul_of_nonneg_left s_lo (by norm_num)))
  have outer : ∀ z : ℝ, σ ≤ |z| → |z| ≤ 1 → |Q.eval z| ≤ Z := by
    intro z z0 z1
    have sz : |s * z| ≤ s := by
      rw [abs_mul, abs_of_pos s0]
      exact mul_le_of_le_one_right s0.le z1
    have sz1 : |s * z| ≤ 1 := sz.trans (by linarith)
    set ψ := 2 * arcsin (s * z) with hψdef
    have half : ψ / 2 = arcsin (s * z) := by rw [hψdef]; ring
    have sn : sin (ψ / 2) = s * z := by rw [half, sin_arcsin (abs_le.1 sz1).1 (abs_le.1 sz1).2]
    have absψ : |ψ| = 2 * arcsin |s * z| := by
      rw [hψdef, abs_mul, abs_two]
      congr 1
      rcases le_total 0 (s * z) with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (arcsin_nonneg.2 h)]
      · rw [abs_of_nonpos h, arcsin_neg, abs_of_nonpos (arcsin_nonpos.2 h)]
    have lo : |ψ0| ≤ |ψ| := by
      have le : sin (|ψ0| / 2) ≤ |s * z| := by
        rw [abs_mul, abs_of_pos s0]
        have := mul_le_mul_of_nonneg_left z0 s0.le
        rwa [hσ, mul_div_cancel₀ _ s0.ne'] at this
      have m := monotone_arcsin le
      rw [arcsin_sin (by linarith [pi_pos]) (by linarith [pi_gt_three])] at m
      rw [absψ]; linarith
    have hi : |ψ| ≤ w := by
      have m := monotone_arcsin sz
      rw [hs, arcsin_sin (by rw [hw]; linarith [pi_pos]) (by rw [hw]; linarith [pi_gt_three])] at m
      rw [absψ, hs]; linarith
    have h := (atψ ψ lo hi).1
    rw [sn] at h
    rw [Qev]
    rwa [hP, eval_add, eval_C_mul] at h
  -- the maximum of |Q| on [-1, 1]
  obtain ⟨xs, xmem, xmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 (by norm_num : (-1 : ℝ) ≤ 1))
    (Q.continuous.abs.continuousOn)
  set G := |Q.eval xs| with hG
  have Gmax : ∀ z ∈ Set.Icc (-1 : ℝ) 1, |Q.eval z| ≤ G := fun z hz => xmax hz
  have G0 : 0 ≤ G := abs_nonneg _
  have GZ : G ≤ 1.0718 * Z := by
    rcases le_or_gt σ |xs| with h | h
    · have := outer xs h (abs_le.2 xmem)
      linarith
    rcases G0.eq_or_lt with z | Gp
    · rw [← z]; positivity
    obtain ⟨ε, ε1, εG⟩ : ∃ ε : ℝ, |ε| = 1 ∧ ε * Q.eval xs = G := by
      rcases le_total 0 (Q.eval xs) with h | h
      · exact ⟨1, abs_one, by rw [one_mul, hG, abs_of_nonneg h]⟩
      · exact ⟨-1, by rw [abs_neg, abs_one], by rw [neg_one_mul, hG, abs_of_nonpos h]⟩
    obtain ⟨d, hd⟩ := NSOrbit.SamplingS1Cos.exists_trigSum_eq_eval_cos (C ε * Q) 92
      ((natDegree_C_mul_le _ _).trans Qdeg)
    set τs := arccos xs with hτs
    have cτ : cos τs = xs := cos_arccos xmem.1 xmem.2
    have cmp := NSOrbit.SamplingS0Compare.trig_compare 92 d (fun τ => (C ε * Q).eval (cos τ)) G τs (by norm_num) Gp
      (fun τ => (hd τ).symm) (fun τ => by
        rw [eval_C_mul, abs_mul, ε1, one_mul]; exact Gmax _ (cos_mem_Icc τ))
      (by rw [eval_C_mul, cτ, εG])
    set τ0 := arcsin σ with hτ0
    have τ00 : 0 ≤ τ0 := arcsin_nonneg.2 σ0
    have σle : σ ≤ 1 := by linarith
    have τ01 : τ0 ≤ 0.003978 := by
      have s1 : σ ≤ sin 0.003978 := by
        refine σ1.trans (le_trans ?_ (sin_ge_sub_cube (by norm_num)))
        norm_num
      have m := monotone_arcsin s1
      rwa [arcsin_sin (by linarith [pi_pos]) (by linarith [pi_gt_three])] at m
    obtain ⟨z, zabs, near⟩ : ∃ z : ℝ, |z| = σ ∧ |arccos z - τs| ≤ τ0 := by
      have xsmall := abs_lt.1 h
      rcases le_total 0 xs with hx | hx
      · refine ⟨σ, abs_of_nonneg σ0, ?_⟩
        have m1 : arcsin xs ≤ τ0 := monotone_arcsin (by linarith [xsmall.2])
        have m2 : 0 ≤ arcsin xs := arcsin_nonneg.2 hx
        rw [hτs, arccos_eq_pi_div_two_sub_arcsin, arccos_eq_pi_div_two_sub_arcsin, ← hτ0]
        exact abs_le.2 ⟨by linarith, by linarith⟩
      · refine ⟨-σ, by rw [abs_neg, abs_of_nonneg σ0], ?_⟩
        have m1 : -τ0 ≤ arcsin xs := by
          rw [hτ0, ← arcsin_neg]; exact monotone_arcsin (by linarith [xsmall.1])
        have m2 : arcsin xs ≤ 0 := arcsin_nonpos.2 hx
        rw [hτs, arccos_eq_pi_div_two_sub_arcsin, arccos_eq_pi_div_two_sub_arcsin, arcsin_neg, ← hτ0]
        exact abs_le.2 ⟨by linarith, by linarith⟩
    have z1 : |z| ≤ 1 := by rw [zabs]; exact σle
    have zZ := outer z (by rw [zabs]) z1
    have c := cmp (arccos z) (near.trans (τ01.trans (by
      have := pi_gt_three
      push_cast
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 92)]
      linarith)))
    rw [eval_C_mul, cos_arccos (abs_le.1 z1).1 (abs_le.1 z1).2] at c
    have cz : ε * Q.eval z ≤ Z := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, ε1, one_mul]; exact zZ
    have small : |((92 : ℕ) : ℝ) * (arccos z - τs)| ≤ 0.366 := by
      rw [abs_mul]
      push_cast
      rw [show |(92 : ℝ)| = 92 by norm_num]
      have := near.trans τ01
      norm_num at this ⊢ <;> linarith
    have cs : 0.93302 ≤ cos (((92 : ℕ) : ℝ) * (arccos z - τs)) := by
      refine le_trans ?_ (one_sub_sq_div_two_le_cos)
      have := pow_le_pow_left₀ (abs_nonneg _) small 2
      rw [sq_abs] at this
      norm_num at this ⊢ <;> linarith
    have prod := mul_le_mul_of_nonneg_left cs G0
    have : G * 0.93302 ≤ Z := prod.trans (c.trans cz)
    norm_num at this ⊢ <;> linarith
  -- the change
  have der : ∀ z ∈ Set.Icc (-0.01 : ℝ) 0.01, |Q.derivative.eval z| ≤ 92.01 * G := by
    intro z hz
    have z1 : |z| ≤ 0.01 := abs_le.2 hz
    have b := bernstein_cos Q 92 Qdeg G Gmax (arccos z)
    have zz := abs_le.1 (z1.trans (by norm_num : (0.01 : ℝ) ≤ 1))
    rw [cos_arccos zz.1 zz.2, abs_mul, sin_arccos, abs_of_nonneg (sqrt_nonneg _)] at b
    have r : 0.9999 ≤ √(1 - z ^ 2) := by
      refine le_sqrt_of_sq_le ?_
      have := pow_le_pow_left₀ (abs_nonneg _) z1 2
      rw [sq_abs] at this
      norm_num at this ⊢ <;> linarith
    have := le_trans (mul_le_mul_of_nonneg_left r (abs_nonneg (Q.derivative.eval z))) b
    push_cast at this
    norm_num at this ⊢ <;> linarith
  set η0 := sin (ψ0 / 2) with hη0
  set η' := sin (ψ' / 2) with hη'
  have dη : |η' - η0| ≤ 1.025 * u := by
    refine (abs_sin_sub_sin_le _ _).trans ?_
    rw [← sub_div, abs_div, abs_two]
    linarith
  have η0s : |η0| ≤ 5.6e-5 := by
    refine (abs_sin_le_abs).trans ?_
    rw [abs_div, abs_two]
    have e : (1.12e-4 : ℝ) / 2 = 5.6e-5 := by norm_num
    linarith
  have η's : |η'| ≤ 5.7e-5 := by
    have h := abs_add_le (η' - η0) η0
    rw [sub_add_cancel] at h
    have : 1.025 * u + 5.6e-5 ≤ (5.7e-5 : ℝ) := by
      have : u ≤ 1e-7 := u1.trans (by norm_num)
      norm_num at this ⊢ <;> linarith
    linarith
  have inI : ∀ η : ℝ, |η| ≤ 5.7e-5 → η / s ∈ Set.Icc (-0.01 : ℝ) 0.01 := by
    intro η h
    refine abs_le.1 ?_
    rw [abs_div, abs_of_pos s0, div_le_iff₀ s0]
    exact h.trans (le_trans (by norm_num) (mul_le_mul_of_nonneg_left s_lo (by norm_num)))
  have PQ : ∀ η : ℝ, P.eval η = Q.eval (η / s) := by
    intro η
    rw [hQ, eval_comp, eval_C_mul, eval_X, mul_div_cancel₀ _ s0.ne']
  have dP : ∀ η1 η2 : ℝ, |η1| ≤ 5.7e-5 → |η2| ≤ 5.7e-5 → |η2 - η1| ≤ 1.025 * u →
      |P.eval η2 - P.eval η1| ≤ 6690 * u * G := by
    intro η1 η2 h1 h2 hd
    rw [PQ, PQ]
    have mv := (convex_Icc (-0.01 : ℝ) 0.01).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
      (f := fun z => Q.eval z) (C := 92.01 * G) (fun z _ => Q.differentiableAt)
      (fun z hz => by rw [Q.deriv, Real.norm_eq_abs]; exact der z hz) (inI _ h1) (inI _ h2)
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at mv
    have step : |η2 / s - η1 / s| ≤ 72.7 * u := by
      rw [← sub_div, abs_div, abs_of_pos s0, div_le_iff₀ s0]
      refine hd.trans ?_
      have := mul_le_mul_of_nonneg_left s_lo (by positivity : (0 : ℝ) ≤ 72.7 * u)
      refine le_trans ?_ this
      have e : 72.7 * u * 0.0140995 = 1.02503365 * u := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (by norm_num) u0.le
    refine mv.trans ((mul_le_mul_of_nonneg_left step (by positivity)).trans ?_)
    have e : 92.01 * G * (72.7 * u) = 6689.127 * (u * G) := by ring
    rw [e, mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg u0.le G0)
  have Bk : ∀ η : ℝ, k0 * B.eval η = (P.eval η - P.eval (-η)) / 2 := by
    intro η
    simp only [hP, eval_add, eval_C_mul, Aev, Bodd]; ring
  have dB : |B.eval η' - B.eval η0| ≤ 6700 * u * G := by
    have a := dP η0 η' (η0s.trans (by norm_num)) η's dη
    have b := dP (-η0) (-η') (by rw [abs_neg]; exact η0s.trans (by norm_num)) (by rwa [abs_neg])
      (by rw [neg_sub_neg, abs_sub_comm]; exact dη)
    have e : k0 * (B.eval η' - B.eval η0) =
        ((P.eval η' - P.eval η0) - (P.eval (-η') - P.eval (-η0))) / 2 := by
      rw [mul_sub, Bk, Bk]; ring
    have h : k0 * |B.eval η' - B.eval η0| ≤ 6690 * u * G := by
      have := congrArg abs e
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ k0), abs_div, abs_two] at this
      rw [this]
      have t := abs_sub (P.eval η' - P.eval η0) (P.eval (-η') - P.eval (-η0))
      exact (div_le_div_of_nonneg_right (t.trans (add_le_add a b)) (by norm_num)).trans (le_of_eq (by ring))
    have h' := le_trans (mul_le_mul_of_nonneg_right k_lo (abs_nonneg _)) h
    have uG : 0 ≤ u * G := mul_nonneg u0.le G0
    norm_num at h' ⊢ <;> linarith
  have PG : ∀ η : ℝ, |η| ≤ 5.7e-5 → |P.eval η| ≤ G := by
    intro η h
    rw [PQ]
    exact Gmax _ (Set.Icc_subset_Icc (by norm_num) (by norm_num) (inI η h))
  have B0 : |B.eval η0| ≤ 1.002 * G := by
    have a := PG η0 (η0s.trans (by norm_num))
    have b := PG (-η0) (by rw [abs_neg]; exact η0s.trans (by norm_num))
    have h : k0 * |B.eval η0| ≤ G := by
      have := congrArg abs (Bk η0)
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ k0), abs_div, abs_two] at this
      rw [this]
      have t := abs_sub (P.eval η0) (P.eval (-η0))
      linarith
    have h' := le_trans (mul_le_mul_of_nonneg_right k_lo (abs_nonneg _)) h
    norm_num at h' ⊢ <;> linarith
  have cosψ : ∀ ψ : ℝ, |ψ| ≤ 1.2e-4 → |cos (ψ / 2) - k0| ≤ 1e-4 := by
    intro ψ h
    have a : k0 ≤ cos (ψ / 2) := by
      rw [hk0, ← cos_abs (ψ / 2), abs_div, abs_two]
      refine cos_le_cos_of_nonneg_of_le_pi (by positivity) (by rw [hw]; linarith [pi_gt_three]) ?_
      rw [hw]
      have : (1.2e-4 : ℝ) ≤ 0.0282 := by norm_num
      linarith
    have b : 1 - 1e-4 ≤ k0 := by
      have h := one_sub_sq_div_two_le_cos (x := w / 2)
      rw [hk0]; refine le_trans ?_ h; rw [hw]; norm_num
    rw [abs_of_nonneg (by linarith)]
    linarith [cos_le_one (ψ / 2)]
  have ψ'small : |ψ'| ≤ 1.2e-4 := by
    have h := abs_add_le (ψ' - ψ0) ψ0
    rw [sub_add_cancel] at h
    have : 2.05 * u + 1.12e-4 ≤ (1.2e-4 : ℝ) := by
      have : u ≤ 1e-7 := u1.trans (by norm_num)
      norm_num at this ⊢ <;> linarith
    linarith
  have dc : |cos (ψ' / 2) - cos (ψ0 / 2)| ≤ 1.025 * u := by
    refine (abs_cos_sub_cos_le _ _).trans ?_
    rw [← sub_div, abs_div, abs_two]
    linarith
  have gP : ∀ ψ, g ψ = P.eval (sin (ψ / 2)) + (cos (ψ / 2) - k0) * B.eval (sin (ψ / 2)) := by
    intro ψ
    rw [split, hP, eval_add, eval_C_mul]; ring
  have e : g ψ' - g ψ0 = (P.eval η' - P.eval η0) +
      ((cos (ψ' / 2) - k0) * (B.eval η' - B.eval η0) +
        (cos (ψ' / 2) - cos (ψ0 / 2)) * B.eval η0) := by
    rw [gP, gP, ← hη0, ← hη']; ring
  have t1 := dP η0 η' (η0s.trans (by norm_num)) η's dη
  have t2 : |(cos (ψ' / 2) - k0) * (B.eval η' - B.eval η0)| ≤ 1e-4 * (6700 * u * G) := by
    rw [abs_mul]
    exact mul_le_mul (cosψ _ ψ'small) dB (abs_nonneg _) (by norm_num)
  have t3 : |(cos (ψ' / 2) - cos (ψ0 / 2)) * B.eval η0| ≤ 1.025 * u * (1.002 * G) := by
    rw [abs_mul]
    exact mul_le_mul dc B0 (abs_nonneg _) (by positivity)
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add t1 ((abs_add_le _ _).trans (add_le_add t2 t3))).trans ?_)
  have total : 6690 * u * G + (1e-4 * (6700 * u * G) + 1.025 * u * (1.002 * G)) =
      (6690 + 1e-4 * 6700 + 1.025 * 1.002) * (u * G) := by ring
  rw [total]
  refine (mul_le_mul_of_nonneg_right (show (6690 + 1e-4 * 6700 + 1.025 * 1.002 : ℝ) ≤ 6692 by norm_num)
    (mul_nonneg u0.le G0)).trans ?_
  have := mul_le_mul_of_nonneg_left GZ (by positivity : (0 : ℝ) ≤ 6692 * u)
  have e1 : 6692 * u * G = 6692 * (u * G) := by ring
  have e2 : 6692 * u * (1.0718 * Z) = (6692 * 1.0718) * (u * Z) := by ring
  rw [e1, e2] at this
  refine this.trans ?_
  rw [mul_assoc 7200]
  exact mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg u0.le Z0)

/-- **cells-M1 (d)** (item 5 (d)-(f) of `enclose`). `g` a trigonometric polynomial of degree at most 46 with values in
a real normed space, `|psi0| <= 1.12e-4`, `|g psi| <= Z` for `|psi0| <= |psi| <= 0.0282`, `|psi' - psi0| <= 2.05 u`.
Then `|g psi' - g psi0| <= 7200 u Z`. -/
theorem arc_change {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a b : ℕ → E) (g : ℝ → E)
    (hg : ∀ ψ, g ψ = ∑ j ∈ Finset.range 47, (cos (j * ψ) • a j + sin (j * ψ) • b j))
    (ψ0 ψ' Z : ℝ) (h0 : |ψ0| ≤ 1.12e-4)
    (hZ : ∀ ψ, |ψ0| ≤ |ψ| → |ψ| ≤ 0.0282 → ‖g ψ‖ ≤ Z)
    (hψ : |ψ' - ψ0| ≤ 2.05 * (2 : ℝ) ^ (-53 : ℤ)) :
    ‖g ψ' - g ψ0‖ ≤ 7200 * (2 : ℝ) ^ (-53 : ℤ) * Z := by
  obtain ⟨φ, φ1, φv⟩ := exists_dual_vector'' ℝ (g ψ' - g ψ0)
  have le : ∀ v : E, |φ v| ≤ ‖v‖ := fun v => by
    rw [← Real.norm_eq_abs]
    exact (φ.le_of_opNorm_le φ1 v).trans_eq (one_mul _)
  have h := arc_change_real (fun j => φ (a j)) (fun j => φ (b j)) (fun ψ => φ (g ψ))
    (fun ψ => by
      simp only [hg, map_sum, map_add, map_smul, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ => by ring)
    ψ0 ψ' Z h0 (fun ψ x y => (le _).trans (hZ ψ x y)) hψ
  simp only [← map_sub] at h
  rw [φv] at h
  exact (le_abs_self _).trans h

end AxisArc

#print axioms AxisArc.arc_change
