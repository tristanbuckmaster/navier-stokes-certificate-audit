import Mathlib
import NSOrbit.Statements.Rnd3bA

open scoped BigOperators Classical
open Polynomial Polynomial.Chebyshev Real Set Finset

namespace NSOrbit.Rnd250Main

private lemma sq_div_two_le_cosh_sub_one (a : ℝ) : a ^ 2 / 2 ≤ cosh a - 1 := by
  have hnonneg : ∀ t : ℝ, 0 ≤ t → t ^ 2 / 2 ≤ cosh t - 1 := fun t ht => by
    have hsinh : ∀ x : ℝ, 0 ≤ x → x ≤ sinh x := fun x hx => by
      have hd : ∀ u : ℝ, HasDerivAt (fun s => sinh s - s) (cosh u - 1) u :=
        fun u => (hasDerivAt_sinh u).sub (hasDerivAt_id u)
      have hmono : MonotoneOn (fun s => sinh s - s) (Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (continuous_sinh.sub continuous_id).continuousOn
          (fun u _ => (hd u).differentiableAt.differentiableWithinAt)
          (fun u _ => by rw [(hd u).deriv]; linarith [one_le_cosh u])
      have := hmono (show (0 : ℝ) ∈ Set.Ici 0 by simp) hx hx
      simp only [sinh_zero, sub_self] at this
      linarith
    have hderiv : ∀ x : ℝ, HasDerivAt (fun u => cosh u - 1 - u ^ 2 / 2) (sinh x - x) x :=
      fun x => by
        have h := ((hasDerivAt_cosh x).sub_const 1).sub ((hasDerivAt_pow 2 x).div_const 2)
        exact h.congr_deriv (by ring)
    have hmono : MonotoneOn (fun u => cosh u - 1 - u ^ 2 / 2) (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        ((continuous_cosh.sub continuous_const).sub ((continuous_pow 2).div_const 2)).continuousOn
        (fun u _ => (hderiv u).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          rw [(hderiv u).deriv]
          rw [interior_Ici] at hu
          linarith [hsinh u hu.le])
    have := hmono (show (0 : ℝ) ∈ Set.Ici 0 by simp) ht ht
    simp only [cosh_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div] at this
    linarith
  by_cases ha : 0 ≤ a
  · exact hnonneg a ha
  · have := hnonneg (-a) (by linarith)
    rw [cosh_neg] at this
    nlinarith

private lemma exists_nonneg_cosh_eq {t : ℝ} (ht : 1 ≤ t) : ∃ a : ℝ, 0 ≤ a ∧ cosh a = t := by
  refine ⟨Real.log (t + Real.sqrt (t ^ 2 - 1)), ?_, ?_⟩
  · apply Real.log_nonneg
    have : 0 ≤ Real.sqrt (t ^ 2 - 1) := Real.sqrt_nonneg _
    linarith
  · have hpos : 0 < t + Real.sqrt (t ^ 2 - 1) := by
      have : 0 ≤ Real.sqrt (t ^ 2 - 1) := Real.sqrt_nonneg _
      linarith
    have hsq : (t + Real.sqrt (t ^ 2 - 1)) * (t - Real.sqrt (t ^ 2 - 1)) = 1 := by
      have hnonneg : 0 ≤ t ^ 2 - 1 := by nlinarith
      nlinarith [Real.sq_sqrt hnonneg]
    rw [Real.cosh_eq, Real.exp_log hpos, Real.exp_neg, Real.exp_log hpos]
    have hinv : (t + Real.sqrt (t ^ 2 - 1))⁻¹ = t - Real.sqrt (t ^ 2 - 1) := by
      exact inv_eq_of_mul_eq_one_right hsq
    rw [hinv]; ring

private lemma cosh_mono_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : cosh a ≤ cosh b := by
  have hmono : MonotoneOn cosh (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) continuous_cosh.continuousOn
      (fun u _ => (hasDerivAt_cosh u).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        rw [(hasDerivAt_cosh u).deriv]
        rw [interior_Ici] at hu
        exact sinh_nonneg_iff.mpr hu.le)
  exact hmono ha (ha.trans hab) hab

private lemma eval_T_real_neg (n : ℕ) (x : ℝ) :
    (T ℝ (n : ℤ)).eval (-x) = (-1 : ℝ) ^ n * (T ℝ (n : ℤ)).eval x := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | m + 2 =>
      have hrec : T ℝ ((m + 2 : ℕ) : ℤ) = 2 * X * T ℝ ((m + 1 : ℕ) : ℤ) - T ℝ (m : ℤ) := by
        simp [Nat.cast_add, T_add_two]
      rw [hrec]
      simp only [eval_sub, eval_mul, eval_ofNat, eval_X]
      rw [ih (m + 1) (by omega), ih m (by omega)]
      ring

private lemma real_poly_growth {k : ℕ} {y : ℝ} (_hy : 0 ≤ y) {p : ℝ[X]} {A : ℝ}
    (hA : 0 ≤ A) (hdeg : p.natDegree ≤ k)
    (hbd : ∀ x ∈ Icc (-1 : ℝ) 1, |p.eval x| ≤ A) :
    ∀ x : ℝ, |x| ≤ 1 + y → |p.eval x| ≤ Rnd3b.chebGrowthC k y * A := by
  intro x hx
  have hC1 : 1 ≤ Rnd3b.chebGrowthC k y := one_le_cosh _
  by_cases hx1 : |x| ≤ 1
  · have hpx : |p.eval x| ≤ A := hbd x (abs_le.mp hx1)
    nlinarith
  · push Not at hx1
    have hdeg_le : p.degree ≤ (k : WithBot ℕ) :=
      le_trans p.degree_le_natDegree (WithBot.coe_le_coe.mpr hdeg)

    have hcheb : ∀ z : ℝ, 1 ≤ |z| → |p.eval z| ≤ A * |(T ℝ (k : ℤ)).eval z| := by
      intro z hz
      rcases hA.eq_or_lt with rfl | hApos
      · have hzero : p = 0 := by
          by_contra hp
          have hinf : (Icc (-1 : ℝ) 1).Infinite := Set.Icc_infinite (by norm_num)
          have hsub : Icc (-1 : ℝ) 1 ⊆ (p.roots.toFinset : Set ℝ) := by
            intro u hu
            have hpu : p.eval u = 0 := abs_nonpos_iff.mp (hbd u hu)
            simp [Polynomial.mem_roots hp, hpu]
          exact hinf ((p.roots.toFinset.finite_toSet).subset hsub)
        simp [hzero]
      · have hscale : ∀ (q : ℝ[X]), q.degree ≤ (k : WithBot ℕ) →
            (∀ u ∈ Icc (-1 : ℝ) 1, |q.eval u| ≤ 1) →
            ∀ w : ℝ, 1 ≤ w → |q.eval w| ≤ (T ℝ (k : ℤ)).eval w := by
          intro q hqd hqb w hw
          have h1 : q.eval w ≤ (T ℝ (k : ℤ)).eval w := by
            simpa using eval_iterate_derivative_le_of_forall_abs_le_one (n := k) (k := 0) hw hqd hqb
          have h2 : (-q).eval w ≤ (T ℝ (k : ℤ)).eval w := by
            have hqd' : (-q).degree ≤ (k : WithBot ℕ) := by simpa using hqd
            have hqb' : ∀ u ∈ Icc (-1 : ℝ) 1, |(-q).eval u| ≤ 1 := by
              intro u hu; simpa using hqb u hu
            simpa using eval_iterate_derivative_le_of_forall_abs_le_one (n := k) (k := 0) hw hqd' hqb'
          simp only [eval_neg] at h2
          exact abs_le.mpr ⟨by linarith, h1⟩
        let q : ℝ[X] := C A⁻¹ * p
        have hqd : q.degree ≤ (k : WithBot ℕ) := by
          calc (C A⁻¹ * p).degree ≤ (C A⁻¹).degree + p.degree := degree_mul_le _ _
            _ ≤ 0 + (k : WithBot ℕ) := add_le_add degree_C_le hdeg_le
            _ = (k : WithBot ℕ) := zero_add _
        have hqb : ∀ u ∈ Icc (-1 : ℝ) 1, |q.eval u| ≤ 1 := by
          intro u hu
          simp only [q, eval_mul, eval_C, abs_mul, abs_inv, abs_of_pos hApos]
          rw [inv_mul_le_iff₀ hApos, mul_one]
          exact hbd u hu
        by_cases hzn : 0 ≤ z
        · have hz1 : 1 ≤ z := by rwa [abs_of_nonneg hzn] at hz
          have hqle := hscale q hqd hqb z hz1
          have hTpos : 0 ≤ (T ℝ (k : ℤ)).eval z := by
            obtain ⟨a, _, ha⟩ := exists_nonneg_cosh_eq hz1
            rw [← ha, T_real_cosh]
            exact (cosh_pos _).le
          rw [abs_of_nonneg hTpos]
          simp only [q, eval_mul, eval_C, abs_mul, abs_inv, abs_of_pos hApos] at hqle
          rwa [inv_mul_le_iff₀ hApos] at hqle
        · push Not at hzn
          have hz1 : 1 ≤ -z := by rwa [abs_of_neg hzn] at hz
          let q' : ℝ[X] := q.comp (-X)
          have hqd' : q'.degree ≤ (k : WithBot ℕ) := by
            refine le_trans q'.degree_le_natDegree (WithBot.coe_le_coe.mpr ?_)
            have hqnd : q.natDegree ≤ k := le_trans (natDegree_C_mul_le _ _) hdeg
            calc (q.comp (-X)).natDegree
                ≤ q.natDegree * (-X : ℝ[X]).natDegree := natDegree_comp_le
              _ ≤ k * 1 := by simp [natDegree_neg, natDegree_X, hqnd]
              _ = k := mul_one k
          have hqb' : ∀ u ∈ Icc (-1 : ℝ) 1, |q'.eval u| ≤ 1 := by
            intro u hu
            simp only [q', eval_comp, eval_neg, eval_X]
            exact hqb (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
          have hqle := hscale q' hqd' hqb' (-z) hz1
          simp only [q', eval_comp, eval_neg, eval_X, neg_neg, q, eval_mul, eval_C,
            abs_mul, abs_inv, abs_of_pos hApos] at hqle
          have hTneg : |(T ℝ (k : ℤ)).eval z| = (T ℝ (k : ℤ)).eval (-z) := by
            obtain ⟨a, _, ha⟩ := exists_nonneg_cosh_eq hz1
            have hpos : 0 ≤ (T ℝ (k : ℤ)).eval (-z) := by
              rw [← ha, T_real_cosh]; exact (cosh_pos _).le
            have h1 : (T ℝ (k : ℤ)).eval z = (-1 : ℝ) ^ k * (T ℝ (k : ℤ)).eval (-z) := by
              have h2 := eval_T_real_neg k (-z)
              rw [neg_neg] at h2; exact h2
            rw [h1, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hpos]
          rw [hTneg]
          rwa [inv_mul_le_iff₀ hApos] at hqle
    have hpx := hcheb x hx1.le
    obtain ⟨a, ha0, ha⟩ := exists_nonneg_cosh_eq hx1.le
    have hTab : |(T ℝ (k : ℤ)).eval x| = cosh ((k : ℝ) * a) := by
      have habs : |x| = cosh a := ha.symm
      by_cases hxn : 0 ≤ x
      · rw [abs_of_nonneg hxn] at habs
        rw [habs, T_real_cosh, Int.cast_natCast, abs_of_pos (cosh_pos _)]
      · push Not at hxn
        rw [abs_of_neg hxn] at habs
        have hx' : x = -cosh a := by linarith
        rw [hx', eval_T_real_neg, T_real_cosh, Int.cast_natCast, abs_mul, abs_pow, abs_neg,
          abs_one, one_pow, one_mul, abs_of_pos (cosh_pos _)]
    have ha_le : a ≤ Real.sqrt (2 * y) := by
      have hsq : a ^ 2 ≤ 2 * y := by
        have h1 := sq_div_two_le_cosh_sub_one a
        linarith
      exact Real.le_sqrt_of_sq_le hsq
    have hcosh_le : cosh ((k : ℝ) * a) ≤ Rnd3b.chebGrowthC k y := by
      unfold Rnd3b.chebGrowthC
      apply cosh_mono_nonneg (mul_nonneg (Nat.cast_nonneg k) ha0)
      exact mul_le_mul_of_nonneg_left ha_le (Nat.cast_nonneg k)
    rw [hTab] at hpx
    calc |p.eval x| ≤ A * cosh ((k : ℝ) * a) := hpx
      _ ≤ A * Rnd3b.chebGrowthC k y := mul_le_mul_of_nonneg_left hcosh_le hA
      _ = Rnd3b.chebGrowthC k y * A := mul_comm _ _

private noncomputable def liftPoly (k : ℕ) (p : ℝ[X]) : ℂ[X] :=
  ∑ j ∈ Finset.range (k + 1),
    C (((p.coeff j : ℂ) / (2 : ℂ) ^ j)) * (X ^ 2 + 1) ^ j * X ^ (k - j)

private lemma natDegree_liftPoly_le (k : ℕ) (p : ℝ[X]) : (liftPoly k p).natDegree ≤ 2 * k := by
  unfold liftPoly
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  calc (C ((p.coeff j : ℂ) / (2 : ℂ) ^ j) * (X ^ 2 + 1) ^ j * X ^ (k - j)).natDegree
      ≤ (C ((p.coeff j : ℂ) / (2 : ℂ) ^ j) * (X ^ 2 + 1) ^ j).natDegree +
          (X ^ (k - j) : ℂ[X]).natDegree := natDegree_mul_le
    _ ≤ (C ((p.coeff j : ℂ) / (2 : ℂ) ^ j)).natDegree +
          ((X ^ 2 + 1 : ℂ[X]) ^ j).natDegree + (k - j) := by
          gcongr
          · exact natDegree_mul_le
          · exact natDegree_X_pow_le _
    _ ≤ 0 + j * (X ^ 2 + 1 : ℂ[X]).natDegree + (k - j) := by
          gcongr
          · exact natDegree_C _ |>.le
          · exact natDegree_pow_le
    _ ≤ 0 + j * 2 + (k - j) := by
          gcongr
          calc (X ^ 2 + 1 : ℂ[X]).natDegree ≤ max (X ^ 2 : ℂ[X]).natDegree (1 : ℂ[X]).natDegree :=
                natDegree_add_le _ _
            _ ≤ max 2 0 := by
                gcongr
                · exact natDegree_X_pow_le 2
                · simp
            _ = 2 := by norm_num
    _ = k + j := by omega
    _ ≤ 2 * k := by omega

private lemma eval_liftPoly_exp (k : ℕ) {p : ℝ[X]} (hdeg : p.natDegree ≤ k) (θ : ℝ) :
    (liftPoly k p).eval (Complex.exp ((θ : ℂ) * Complex.I)) =
      Complex.exp ((k * θ : ℝ) * Complex.I) * ((p.eval (Real.cos θ) : ℝ) : ℂ) := by
  set z : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hz : z ≠ 0 := Complex.exp_ne_zero _
  have hcos : z ^ 2 + 1 = z * (2 * (Real.cos θ : ℂ)) := by
    have h1 : (Real.cos θ : ℂ) = (z + z⁻¹) / 2 := by
      rw [Complex.ofReal_cos, Complex.cos]
      have hneg : -(θ : ℂ) * Complex.I = -((θ : ℂ) * Complex.I) := by ring
      rw [hneg, Complex.exp_neg]
    rw [h1]
    field_simp [hz]
  have hpowk : z ^ k = Complex.exp ((k * θ : ℝ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  unfold liftPoly
  rw [eval_finsetSum]
  have hp_eval : ((p.eval (Real.cos θ) : ℝ) : ℂ) =
      ∑ j ∈ Finset.range (k + 1), (p.coeff j : ℂ) * (Real.cos θ : ℂ) ^ j := by
    rw [p.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
    push_cast; rfl
  rw [hp_eval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_one]
  rw [hcos, mul_pow, mul_pow]
  have h2ne : (2 : ℂ) ^ j ≠ 0 := pow_ne_zero j two_ne_zero
  have hzj : z ^ j * z ^ (k - j) = z ^ k := by rw [← pow_add, Nat.add_sub_of_le hjk]
  calc (p.coeff j : ℂ) / 2 ^ j * (z ^ j * (2 ^ j * (Real.cos θ : ℂ) ^ j)) * z ^ (k - j)
      = (z ^ j * z ^ (k - j)) * ((p.coeff j : ℂ) * (Real.cos θ : ℂ) ^ j) := by
          field_simp [h2ne]
    _ = Complex.exp ((k * θ : ℝ) * Complex.I) * ((p.coeff j : ℂ) * (Real.cos θ : ℂ) ^ j) := by
          rw [hzj, hpowk]

private noncomputable def diffLift (k : ℕ) (p : ℝ[X]) (c α : ℝ) : ℂ[X] :=
  C ((c / 2 : ℂ) * Complex.exp (-((k * α : ℝ) : ℂ) * Complex.I)) * X ^ (2 * k) +
  C ((c / 2 : ℂ) * Complex.exp (((k * α : ℝ) : ℂ) * Complex.I)) -
  liftPoly k p

private lemma natDegree_diffLift_le (k : ℕ) (p : ℝ[X]) (c α : ℝ) :
    (diffLift k p c α).natDegree ≤ 2 * k := by
  unfold diffLift
  refine le_trans (natDegree_sub_le _ _) (max_le ?_ (natDegree_liftPoly_le k p))
  refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
  · refine le_trans natDegree_mul_le ?_
    rw [natDegree_C, zero_add]
    exact natDegree_X_pow_le _
  · rw [natDegree_C]; exact Nat.zero_le _

private lemma eval_diffLift_exp (k : ℕ) {p : ℝ[X]} (hdeg : p.natDegree ≤ k) (c α θ : ℝ) :
    (diffLift k p c α).eval (Complex.exp ((θ : ℂ) * Complex.I)) =
      Complex.exp ((k * θ : ℝ) * Complex.I) *
        ((c * Real.cos ((k : ℝ) * (θ - α)) - p.eval (Real.cos θ) : ℝ) : ℂ) := by
  unfold diffLift
  rw [eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_C, eval_liftPoly_exp k hdeg θ]
  have hcos : Complex.cos ((k : ℂ) * ((θ : ℂ) - (α : ℂ))) =
      (Complex.exp ((k : ℂ) * ((θ : ℂ) - (α : ℂ)) * Complex.I) +
        Complex.exp (-((k : ℂ) * ((θ : ℂ) - (α : ℂ)) * Complex.I))) / 2 := by
    rw [Complex.cos]
    congr 2; ring
  have hexp1 : Complex.exp (-((k : ℂ) * (α : ℂ)) * Complex.I) *
      Complex.exp ((θ : ℂ) * Complex.I) ^ (2 * k) =
      Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
        Complex.exp ((k : ℂ) * ((θ : ℂ) - (α : ℂ)) * Complex.I) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hexp2 : Complex.exp ((k : ℂ) * (α : ℂ) * Complex.I) =
      Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
        Complex.exp (-((k : ℂ) * ((θ : ℂ) - (α : ℂ)) * Complex.I)) := by
    rw [← Complex.exp_add]
    congr 1; ring
  push_cast
  rw [hcos, mul_sub]
  congr 1
  calc (c : ℂ) / 2 * Complex.exp (-((k : ℂ) * (α : ℂ)) * Complex.I) *
          Complex.exp ((θ : ℂ) * Complex.I) ^ (2 * k) +
        (c : ℂ) / 2 * Complex.exp ((k : ℂ) * (α : ℂ) * Complex.I)
      = (c : ℂ) / 2 * (Complex.exp (-((k : ℂ) * (α : ℂ)) * Complex.I) *
          Complex.exp ((θ : ℂ) * Complex.I) ^ (2 * k)) +
        (c : ℂ) / 2 * Complex.exp ((k : ℂ) * (α : ℂ) * Complex.I) := by ring
    _ = (c : ℂ) / 2 * (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
          Complex.exp ((k : ℂ) * ((θ : ℂ) - (α : ℂ)) * Complex.I)) +
        (c : ℂ) / 2 * (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
          Complex.exp (-((k : ℂ) * ((θ : ℂ) - (α : ℂ)) * Complex.I))) := by rw [hexp1, hexp2]
    _ = Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
          ((c : ℂ) * ((Complex.exp ((k : ℂ) * ((θ : ℂ) - (α : ℂ)) * Complex.I) +
            Complex.exp (-((k : ℂ) * ((θ : ℂ) - (α : ℂ)) * Complex.I))) / 2)) := by ring

private lemma eq_zero_of_roots_and_double {P : ℂ[X]} {d : ℕ} (hdeg : P.natDegree ≤ d)
    (S : Finset ℂ) (z₀ : ℂ) (hz₀ : z₀ ∈ S)
    (hroots : ∀ z ∈ S, P.eval z = 0)
    (hdbl : P.derivative.eval z₀ = 0)
    (hcard : d ≤ S.card) : P = 0 := by
  by_contra hP
  have hdvd : (X - C z₀) ∣ P := Polynomial.dvd_iff_isRoot.mpr (hroots z₀ hz₀)
  obtain ⟨Q, hPQ⟩ := hdvd
  have hQne : Q ≠ 0 := fun hQ => hP (by simp [hPQ, hQ])
  have hQdeg : Q.natDegree < d := by
    have h1 : P.natDegree = (X - C z₀).natDegree + Q.natDegree := by
      rw [hPQ, natDegree_mul (X_sub_C_ne_zero z₀) hQne]
    rw [natDegree_X_sub_C] at h1
    omega
  have hQroots : ∀ z ∈ S, Q.eval z = 0 := by
    intro z hz
    by_cases hzz : z = z₀
    · subst hzz
      have hderiv := congr_arg (fun r : ℂ[X] => r.derivative.eval z) hPQ
      simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero,
        one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at hderiv
      rw [hdbl] at hderiv; exact hderiv.symm
    · have hPz := hroots z hz
      rw [hPQ, eval_mul, eval_sub, eval_X, eval_C] at hPz
      exact (mul_eq_zero.mp hPz).resolve_left (sub_ne_zero.mpr hzz)
  have hsub : S ⊆ Q.roots.toFinset := by
    intro z hz
    simp [Polynomial.mem_roots hQne, hQroots z hz]
  have h1 : S.card ≤ Q.roots.toFinset.card := Finset.card_le_card hsub
  have h2 : Q.roots.toFinset.card ≤ Q.roots.card := Multiset.toFinset_card_le _
  have h3 : Q.roots.card ≤ Q.natDegree := Polynomial.card_roots' Q
  omega

private lemma szego_poly {k : ℕ} (hk : 1 ≤ k) {p : ℝ[X]} (hdeg : p.natDegree ≤ k)
    (hbd : ∀ x ∈ Icc (-1 : ℝ) 1, |p.eval x| ≤ 1) (θ₀ : ℝ) :
    (p.derivative.eval (Real.cos θ₀) * Real.sin θ₀) ^ 2 + (k : ℝ) ^ 2 * (p.eval (Real.cos θ₀)) ^ 2 ≤
      (k : ℝ) ^ 2 := by
  set u : ℝ := p.eval (Real.cos θ₀)
  set v : ℝ := -Real.sin θ₀ * p.derivative.eval (Real.cos θ₀)
  have hgoal : v ^ 2 + (k : ℝ) ^ 2 * u ^ 2 ≤ (k : ℝ) ^ 2 := by
    by_contra hlt
    push Not at hlt
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    set c : ℝ := Real.sqrt (v ^ 2 / (k : ℝ) ^ 2 + u ^ 2)
    have hc_gt : 1 < c := by
      have h1 : 1 < v ^ 2 / (k : ℝ) ^ 2 + u ^ 2 := by
        have hk2 : 0 < (k : ℝ) ^ 2 := by positivity
        have hsum : (k : ℝ) ^ 2 * (v ^ 2 / (k : ℝ) ^ 2 + u ^ 2) = v ^ 2 + (k : ℝ) ^ 2 * u ^ 2 := by
          field_simp [hkpos.ne']
        nlinarith
      calc (1 : ℝ) = Real.sqrt 1 := by simp
        _ < c := Real.sqrt_lt_sqrt (by norm_num) h1
    have hc_pos : 0 < c := by linarith
    have hcsq : c ^ 2 = v ^ 2 / (k : ℝ) ^ 2 + u ^ 2 := Real.sq_sqrt (by positivity)
    set zc : ℂ := ((u / c : ℝ) : ℂ) + ((-(v / ((k : ℝ) * c)) : ℝ) : ℂ) * Complex.I
    have hznorm : ‖zc‖ = 1 := by
      have : ‖zc‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [zc, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
          Complex.add_im, Complex.mul_im, zero_add]
        have hkne : (k : ℝ) ≠ 0 := hkpos.ne'
        have hcne : c ≠ 0 := hc_pos.ne'
        field_simp [hkne, hcne]
        have hcsq' : c ^ 2 * (k : ℝ) ^ 2 = v ^ 2 + (k : ℝ) ^ 2 * u ^ 2 := by
          rw [hcsq]; field_simp [hkne]
        nlinarith [hcsq']
      nlinarith [norm_nonneg zc]
    set β : ℝ := Complex.arg zc
    have hcosβ : Real.cos β = u / c := by
      have := Complex.cos_arg (show zc ≠ 0 by intro h; simp [h] at hznorm)
      rw [this, hznorm, div_one]
      have him : zc.re = u / c := by
        simp only [zc, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
      exact him
    have hsinβ : Real.sin β = -v / ((k : ℝ) * c) := by
      have := Complex.sin_arg zc
      rw [this, hznorm, div_one]
      have him : zc.im = -v / ((k : ℝ) * c) := by
        simp only [zc, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
        ring
      exact him
    set α : ℝ := θ₀ - β / (k : ℝ)
    have hk_eq : (k : ℝ) * (θ₀ - α) = β := by
      have hkne : (k : ℝ) ≠ 0 := hkpos.ne'
      simp only [α]; field_simp [hkne]; ring
    let f : ℝ → ℝ := fun θ => c * Real.cos ((k : ℝ) * (θ - α)) - p.eval (Real.cos θ)
    have hf0 : f θ₀ = 0 := by
      simp only [f, hk_eq, hcosβ, u]
      have hcne : c ≠ 0 := hc_pos.ne'
      field_simp [hcne]; ring
    have hfderiv : ∀ θ : ℝ, HasDerivAt f
        (-c * (k : ℝ) * Real.sin ((k : ℝ) * (θ - α)) +
          Real.sin θ * p.derivative.eval (Real.cos θ)) θ := by
      intro θ
      have h1 : HasDerivAt (fun t => c * Real.cos ((k : ℝ) * (t - α)))
          (-c * (k : ℝ) * Real.sin ((k : ℝ) * (θ - α))) θ := by
        have ht : HasDerivAt (fun t : ℝ => (k : ℝ) * (t - α)) (k : ℝ) θ := by
          simpa using ((hasDerivAt_id θ).sub_const α).const_mul (k : ℝ)
        have hc' := (Real.hasDerivAt_cos ((k : ℝ) * (θ - α))).comp θ ht
        exact (hc'.const_mul c).congr_deriv (by ring)
      have h2 : HasDerivAt (fun t => p.eval (Real.cos t))
          (-Real.sin θ * p.derivative.eval (Real.cos θ)) θ := by
        have hp' := (p.hasDerivAt (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)
        exact hp'.congr_deriv (by ring)
      exact (h1.sub h2).congr_deriv (by ring)
    have hf'0 : -c * (k : ℝ) * Real.sin ((k : ℝ) * (θ₀ - α)) +
        Real.sin θ₀ * p.derivative.eval (Real.cos θ₀) = 0 := by
      rw [hk_eq, hsinβ]
      have hkne : (k : ℝ) ≠ 0 := hkpos.ne'
      have hcne : c ≠ 0 := hc_pos.ne'
      simp only [v]
      field_simp [hkne, hcne]; ring

    let φ : ℕ → ℝ := fun j => α + (j : ℝ) * Real.pi / (k : ℝ)
    have hsign : ∀ j : ℕ, 0 < (-1 : ℝ) ^ j * f (φ j) := by
      intro j
      have harg : (k : ℝ) * (φ j - α) = (j : ℝ) * Real.pi := by
        simp only [φ]; field_simp [hkpos.ne']; ring
      have hcosj : Real.cos ((k : ℝ) * (φ j - α)) = (-1 : ℝ) ^ j := by
        rw [harg, Real.cos_nat_mul_pi]
      have hpb : |p.eval (Real.cos (φ j))| ≤ 1 :=
        hbd _ ⟨neg_one_le_cos _, cos_le_one _⟩
      have hpb' : (-1 : ℝ) ^ j * p.eval (Real.cos (φ j)) ≤ 1 := by
        calc (-1 : ℝ) ^ j * p.eval (Real.cos (φ j))
            ≤ |(-1 : ℝ) ^ j * p.eval (Real.cos (φ j))| := le_abs_self _
          _ = |p.eval (Real.cos (φ j))| := by rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          _ ≤ 1 := hpb
      have h1 : (-1 : ℝ) ^ j * f (φ j) = c - (-1 : ℝ) ^ j * p.eval (Real.cos (φ j)) := by
        simp only [f, hcosj]
        have hsq : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by rw [← mul_pow]; simp
        calc (-1 : ℝ) ^ j * (c * (-1 : ℝ) ^ j - p.eval (Real.cos (φ j)))
            = c * ((-1 : ℝ) ^ j * (-1 : ℝ) ^ j) - (-1 : ℝ) ^ j * p.eval (Real.cos (φ j)) := by ring
          _ = c - (-1 : ℝ) ^ j * p.eval (Real.cos (φ j)) := by rw [hsq, mul_one]
      linarith

    have hroot_exists : ∀ j : Fin (2 * k), ∃ t : ℝ,
        φ j.val < t ∧ t < φ (j.val + 1) ∧ f t = 0 := by
      intro j
      have hltφ : φ j.val < φ (j.val + 1) := by
        simp only [φ, Nat.cast_add, Nat.cast_one]
        have hstep : ((j.val : ℝ) + 1) * Real.pi / (k : ℝ) =
            (j.val : ℝ) * Real.pi / (k : ℝ) + Real.pi / (k : ℝ) := by ring
        rw [hstep]
        linarith [div_pos Real.pi_pos hkpos]
      have hcont : ContinuousOn f (Icc (φ j.val) (φ (j.val + 1))) := by
        refine (Continuous.sub ?_ ?_).continuousOn
        · exact continuous_const.mul (Real.continuous_cos.comp
            (continuous_const.mul (continuous_id.sub continuous_const)))
        · exact p.continuous.comp Real.continuous_cos
      have h1 := hsign j.val
      have h2 := hsign (j.val + 1)
      by_cases heven : Even j.val
      · have hp1 : (-1 : ℝ) ^ j.val = 1 := heven.neg_one_pow
        have hp2 : (-1 : ℝ) ^ (j.val + 1) = -1 := by rw [pow_succ, hp1]; ring
        rw [hp1, one_mul] at h1
        rw [hp2, neg_one_mul] at h2
        have hmem : (0 : ℝ) ∈ Ioo (f (φ (j.val + 1))) (f (φ j.val)) := ⟨by linarith, h1⟩
        have hsub := intermediate_value_Ioo' hltφ.le hcont hmem
        obtain ⟨t, ht, hft⟩ := hsub
        exact ⟨t, ht.1, ht.2, hft⟩
      · have hodd : Odd j.val := Nat.not_even_iff_odd.mp heven
        have hp1 : (-1 : ℝ) ^ j.val = -1 := hodd.neg_one_pow
        have hp2 : (-1 : ℝ) ^ (j.val + 1) = 1 := by rw [pow_succ, hp1]; ring
        rw [hp1, neg_one_mul] at h1
        rw [hp2, one_mul] at h2
        have hmem : (0 : ℝ) ∈ Ioo (f (φ j.val)) (f (φ (j.val + 1))) := ⟨by linarith, h2⟩
        have hsub := intermediate_value_Ioo hltφ.le hcont hmem
        obtain ⟨t, ht, hft⟩ := hsub
        exact ⟨t, ht.1, ht.2, hft⟩
    choose t ht_lo ht_hi hft using hroot_exists
    let P : ℂ[X] := diffLift k p c α
    have hPdeg : P.natDegree ≤ 2 * k := natDegree_diffLift_le k p c α
    let E : ℝ → ℂ := fun θ => Complex.exp ((θ : ℂ) * Complex.I)
    have hE_inj : ∀ a b : ℝ, α < a → a < α + 2 * Real.pi →
        α < b → b < α + 2 * Real.pi → E a = E b → a = b := by
      intro a b ha1 ha2 hb1 hb2 hab
      rw [show E a = Complex.exp ((a : ℂ) * Complex.I) from rfl,
          show E b = Complex.exp ((b : ℂ) * Complex.I) from rfl,
          Complex.exp_eq_exp_iff_exists_int] at hab
      obtain ⟨m, hm⟩ := hab
      have hre : a - b = (m : ℝ) * (2 * Real.pi) := by
        have := congr_arg Complex.im hm
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
          Complex.ofReal_im, Complex.I_re, mul_zero, add_zero,
          Complex.add_im, Complex.intCast_im, Complex.intCast_re, zero_mul,
          Complex.re_ofNat, Complex.im_ofNat] at this
        have h2pi : (2 * (Real.pi : ℂ)).re = 2 * Real.pi := by
          simp [Complex.mul_re]
        rw [h2pi] at this
        linarith
      have hpi : 0 < 2 * Real.pi := by positivity
      have hm_lt : (m : ℝ) < 1 := by nlinarith
      have hm_gt : (-1 : ℝ) < m := by nlinarith
      have hm0 : m = 0 := by
        have : -1 < m := by exact_mod_cast hm_gt
        have : m < 1 := by exact_mod_cast hm_lt
        omega
      rw [hm0] at hre; simp at hre; linarith
    have ht_inj : Function.Injective (fun j : Fin (2 * k) => E (t j)) := by
      intro j₁ j₂ hEq
      have hlo : ∀ j : Fin (2 * k), α < t j := fun j => by
        calc α ≤ φ j.val := by simp only [φ]; linarith [show 0 ≤ (j.val : ℝ) * Real.pi / (k : ℝ) by positivity]
          _ < t j := ht_lo j
      have hhi : ∀ j : Fin (2 * k), t j < α + 2 * Real.pi := fun j => by
        calc t j < φ (j.val + 1) := ht_hi j
          _ ≤ α + 2 * Real.pi := by
              simp only [φ]
              have hle : ((j.val + 1 : ℕ) : ℝ) ≤ (2 * k : ℝ) := by exact_mod_cast j.isLt
              have hdiv : ((j.val + 1 : ℕ) : ℝ) * Real.pi / (k : ℝ) ≤ 2 * Real.pi := by
                rw [div_le_iff₀ hkpos]; nlinarith [Real.pi_pos]
              linarith
      have hteq : t j₁ = t j₂ := hE_inj _ _ (hlo j₁) (hhi j₁) (hlo j₂) (hhi j₂) hEq
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt' | hgt'
      · have hle : φ (j₁.val + 1) ≤ φ j₂.val := by
          simp only [φ]
          have : ((j₁.val + 1 : ℕ) : ℝ) ≤ (j₂.val : ℝ) := by exact_mod_cast hlt'
          have := mul_le_mul_of_nonneg_right this Real.pi_pos.le
          gcongr
        linarith [ht_hi j₁, ht_lo j₂]
      · have hle : φ (j₂.val + 1) ≤ φ j₁.val := by
          simp only [φ]
          have : ((j₂.val + 1 : ℕ) : ℝ) ≤ (j₁.val : ℝ) := by exact_mod_cast hgt'
          have := mul_le_mul_of_nonneg_right this Real.pi_pos.le
          gcongr
        linarith [ht_hi j₂, ht_lo j₁]
    let S₀ : Finset ℂ := Finset.univ.image (fun j : Fin (2 * k) => E (t j))
    have hS₀card : S₀.card = 2 * k := by
      rw [Finset.card_image_of_injective _ ht_inj, Finset.card_fin]
    have hP_eval : ∀ θ : ℝ, P.eval (E θ) =
        Complex.exp ((k * θ : ℝ) * Complex.I) * (f θ : ℂ) :=
      fun θ => eval_diffLift_exp k hdeg c α θ
    have hS₀roots : ∀ z ∈ S₀, P.eval z = 0 := by
      intro z hz
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
      rw [hP_eval, hft j]; simp
    have hz₀_root : P.eval (E θ₀) = 0 := by rw [hP_eval, hf0]; simp

    have hz₀_dbl : P.derivative.eval (E θ₀) = 0 := by
      have hE_deriv : HasDerivAt E (E θ₀ * Complex.I) θ₀ := by
        have hlin : HasDerivAt (fun θ : ℝ => (θ : ℂ) * Complex.I) Complex.I θ₀ := by
          have hcast : HasDerivAt (fun θ : ℝ => (θ : ℂ)) 1 θ₀ :=
            Complex.ofRealCLM.hasDerivAt
          simpa using hcast.mul_const Complex.I
        simpa [E] using hlin.cexp
      have hL : HasDerivAt (fun θ : ℝ => P.eval (E θ))
          (P.derivative.eval (E θ₀) * (E θ₀ * Complex.I)) θ₀ := by
        have hp' : HasDerivAt (fun z : ℂ => P.eval z) (P.derivative.eval (E θ₀)) (E θ₀) :=
          P.hasDerivAt (E θ₀)
        exact hp'.comp θ₀ hE_deriv
      have hR : HasDerivAt
          (fun θ : ℝ => Complex.exp ((k * θ : ℝ) * Complex.I) * (f θ : ℂ)) 0 θ₀ := by
        have hg1 : HasDerivAt (fun θ : ℝ => Complex.exp ((k * θ : ℝ) * Complex.I))
            (Complex.exp ((k * θ₀ : ℝ) * Complex.I) * ((k : ℂ) * Complex.I)) θ₀ := by
          have hlin : HasDerivAt (fun θ : ℝ => ((k * θ : ℝ) : ℂ) * Complex.I)
              ((k : ℂ) * Complex.I) θ₀ := by
            have hcast : HasDerivAt (fun θ : ℝ => (k * θ : ℝ)) (k : ℝ) θ₀ := by
              simpa using (hasDerivAt_id θ₀).const_mul (k : ℝ)
            have hcc : HasDerivAt (fun θ : ℝ => ((k * θ : ℝ) : ℂ)) ((k : ℝ) : ℂ) θ₀ :=
              hcast.ofReal_comp
            simpa using hcc.mul_const Complex.I
          simpa using hlin.cexp
        have hg2 : HasDerivAt (fun θ : ℝ => (f θ : ℂ)) 0 θ₀ := by
          have hd0 : HasDerivAt f 0 θ₀ := (hfderiv θ₀).congr_deriv (by linarith [hf'0])
          simpa using hd0.ofReal_comp
        have hm := HasDerivAt.mul hg1 hg2
        have hfun : (fun θ : ℝ => Complex.exp ((k * θ : ℝ) * Complex.I) * (f θ : ℂ)) =
            (fun θ : ℝ => Complex.exp ((k * θ : ℝ) * Complex.I)) * (fun θ : ℝ => (f θ : ℂ)) := rfl
        rw [hfun]
        exact hm.congr_deriv (by rw [hf0]; simp)
      have hEq : (fun θ : ℝ => P.eval (E θ)) =
          (fun θ : ℝ => Complex.exp ((k * θ : ℝ) * Complex.I) * (f θ : ℂ)) :=
        funext hP_eval
      rw [hEq] at hL
      have huniq := hL.unique hR
      have hne : E θ₀ * Complex.I ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero
      exact (mul_eq_zero.mp huniq).resolve_right hne
    let S : Finset ℂ := insert (E θ₀) S₀
    have hSroots : ∀ z ∈ S, P.eval z = 0 := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hz₀_root
      · exact hS₀roots z hz'
    have hScard : 2 * k ≤ S.card := by
      rw [← hS₀card]; exact Finset.card_le_card (Finset.subset_insert _ _)
    have hP0 : P = 0 :=
      eq_zero_of_roots_and_double hPdeg S (E θ₀) (Finset.mem_insert_self _ _)
        hSroots hz₀_dbl hScard
    have heval0 : P.eval (E (φ 0)) = 0 := by simp [hP0]
    rw [hP_eval] at heval0
    have hfne : f (φ 0) ≠ 0 := by
      have := hsign 0; simp at this; linarith
    exact hfne (Complex.ofReal_eq_zero.mp
      ((mul_eq_zero.mp heval0).resolve_left (Complex.exp_ne_zero _)))
  linarith [show v ^ 2 = (p.derivative.eval (Real.cos θ₀) * Real.sin θ₀) ^ 2 by simp only [v]; ring]

private lemma bernstein_inner {k : ℕ} (hk : 1 ≤ k) {p : ℝ[X]} {A : ℝ} (hA : 0 ≤ A)
    (hdeg : p.natDegree ≤ k) (hbd : ∀ x ∈ Icc (-1 : ℝ) 1, |p.eval x| ≤ A)
    {x : ℝ} (hx : |x| ≤ Real.cos (Real.pi / (2 * (k : ℝ)))) :
    |p.derivative.eval x| ≤ (k : ℝ) ^ 2 * A := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hθ0 : 0 ≤ Real.pi / (2 * (k : ℝ)) := by positivity
  have hθ1 : Real.pi / (2 * (k : ℝ)) ≤ Real.pi / 2 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    gcongr; nlinarith [Real.pi_pos]
  have hsin_lb : 1 / (k : ℝ) ≤ Real.sin (Real.pi / (2 * (k : ℝ))) := by
    have := Real.mul_le_sin hθ0 hθ1
    have hsimp : 2 / Real.pi * (Real.pi / (2 * (k : ℝ))) = 1 / (k : ℝ) := by
      field_simp [Real.pi_ne_zero, hkpos.ne']
    linarith
  have hx1 : x ∈ Icc (-1 : ℝ) 1 := by
    have hc : Real.cos (Real.pi / (2 * (k : ℝ))) ≤ 1 := cos_le_one _
    exact abs_le.mp (hx.trans hc)
  have hsin_sq : (1 / (k : ℝ)) ^ 2 ≤ 1 - x ^ 2 := by
    have hxsq : x ^ 2 ≤ Real.cos (Real.pi / (2 * (k : ℝ))) ^ 2 := by
      have hc0 : 0 ≤ Real.cos (Real.pi / (2 * (k : ℝ))) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ1⟩
      nlinarith [abs_le.mp hx]
    have hpyth : Real.cos (Real.pi / (2 * (k : ℝ))) ^ 2 + Real.sin (Real.pi / (2 * (k : ℝ))) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq _
    have hsin0 : 0 ≤ 1 / (k : ℝ) := by positivity
    nlinarith
  rcases hA.eq_or_lt with rfl | hApos
  · have hzero : p = 0 := by
      by_contra hp
      have hinf : (Icc (-1 : ℝ) 1).Infinite := Set.Icc_infinite (by norm_num)
      have hsub : Icc (-1 : ℝ) 1 ⊆ (p.roots.toFinset : Set ℝ) := by
        intro u hu; simp [Polynomial.mem_roots hp, abs_nonpos_iff.mp (hbd u hu)]
      exact hinf ((p.roots.toFinset.finite_toSet).subset hsub)
    simp [hzero]
  · let q : ℝ[X] := C A⁻¹ * p
    have hqdeg : q.natDegree ≤ k := le_trans (natDegree_C_mul_le _ _) hdeg
    have hqbd : ∀ u ∈ Icc (-1 : ℝ) 1, |q.eval u| ≤ 1 := by
      intro u hu
      simp only [q, eval_mul, eval_C, abs_mul, abs_inv, abs_of_pos hApos]
      rw [inv_mul_le_iff₀ hApos, mul_one]; exact hbd u hu
    have hsz := szego_poly hk hqdeg hqbd (Real.arccos x)
    rw [Real.cos_arccos hx1.1 hx1.2, Real.sin_arccos, mul_pow,
      Real.sq_sqrt (by nlinarith [hx1.1, hx1.2])] at hsz
    have hq'sq : q.derivative.eval x ^ 2 ≤ (k : ℝ) ^ 4 := by
      have h1 : q.derivative.eval x ^ 2 * (1 - x ^ 2) ≤ (k : ℝ) ^ 2 := by
        nlinarith [sq_nonneg ((k : ℝ) * q.eval x)]
      have h2 : q.derivative.eval x ^ 2 * (1 / (k : ℝ)) ^ 2 ≤ (k : ℝ) ^ 2 :=
        le_trans (mul_le_mul_of_nonneg_left hsin_sq (sq_nonneg _)) h1
      have hkne : (k : ℝ) ≠ 0 := hkpos.ne'
      have h3 : (1 / (k : ℝ)) ^ 2 = ((k : ℝ) ^ 2)⁻¹ := by field_simp [hkne]
      rw [h3] at h2
      have hk2pos : 0 < (k : ℝ) ^ 2 := by positivity
      calc q.derivative.eval x ^ 2
          = q.derivative.eval x ^ 2 * ((k : ℝ) ^ 2)⁻¹ * (k : ℝ) ^ 2 := by field_simp [hkne]
        _ ≤ (k : ℝ) ^ 2 * (k : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h2 hk2pos.le
        _ = (k : ℝ) ^ 4 := by ring
    have hq' : |q.derivative.eval x| ≤ (k : ℝ) ^ 2 := by
      nlinarith [sq_abs (q.derivative.eval x), sq_nonneg (k : ℝ)]
    simp only [q, derivative_C_mul, eval_mul, eval_C, abs_mul, abs_inv, abs_of_pos hApos] at hq'
    rwa [inv_mul_le_iff₀ hApos, mul_comm] at hq'

private lemma T_derivative_factored {k : ℕ} (hk : 1 ≤ k) :
    (T ℝ (k : ℤ)).derivative =
      C ((k : ℝ) * (2 : ℝ) ^ (k - 1)) * ∏ m ∈ Finset.Ico 1 k, (X - C (node k m)) := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  let R : ℝ[X] := C ((k : ℝ) * (2 : ℝ) ^ (k - 1)) * ∏ m ∈ Finset.Ico 1 k, (X - C (node k m))
  let D : ℝ[X] := (T ℝ (k : ℤ)).derivative - R
  have hTdeg : (T ℝ (k : ℤ)).natDegree = k := by simp [natDegree_T]
  have hTlc : (T ℝ (k : ℤ)).leadingCoeff = (2 : ℝ) ^ (k - 1) := by
    simp [leadingCoeff_T]
  have hT'deg : (T ℝ (k : ℤ)).derivative.natDegree ≤ k - 1 := by
    have := natDegree_derivative_le (T ℝ (k : ℤ))
    omega
  have hT'lc : (T ℝ (k : ℤ)).derivative.coeff (k - 1) = (k : ℝ) * (2 : ℝ) ^ (k - 1) := by
    rw [coeff_derivative]
    have : k - 1 + 1 = k := by omega
    rw [this, show (T ℝ (k : ℤ)).coeff k = (T ℝ (k : ℤ)).leadingCoeff by
      rw [leadingCoeff, hTdeg]]
    rw [hTlc]; push_cast [show ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) by exact_mod_cast this]; ring
  have hcard : (Finset.Ico 1 k).card = k - 1 := by rw [Nat.card_Ico]
  have hRmonic : (∏ m ∈ Finset.Ico 1 k, (X - C (node k m))).Monic :=
    monic_prod_of_monic _ _ fun m _ => monic_X_sub_C _
  have hRdeg : (∏ m ∈ Finset.Ico 1 k, (X - C (node k m))).natDegree = k - 1 := by
    rw [natDegree_prod_of_monic _ _ fun m _ => monic_X_sub_C _]
    simp [hcard]
  have hRlc : R.coeff (k - 1) = (k : ℝ) * (2 : ℝ) ^ (k - 1) := by
    simp only [R, coeff_C_mul]
    set P : ℝ[X] := ∏ m ∈ Finset.Ico 1 k, (X - C (node k m))
    have hPcoeff : P.coeff (k - 1) = P.leadingCoeff := by
      rw [leadingCoeff, hRdeg]
    rw [hPcoeff, hRmonic.leadingCoeff, mul_one]
  have hDdeg : D.natDegree < k - 1 ∨ D = 0 := by
    by_cases hD0 : D = 0
    · right; exact hD0
    · left
      have hle : D.natDegree ≤ k - 1 := by
        refine le_trans (natDegree_sub_le _ _) (max_le hT'deg ?_)
        calc R.natDegree ≤ (C ((k : ℝ) * (2 : ℝ) ^ (k - 1))).natDegree +
                (∏ m ∈ Finset.Ico 1 k, (X - C (node k m))).natDegree := natDegree_mul_le
          _ ≤ 0 + (k - 1) := by rw [natDegree_C, hRdeg]
          _ = k - 1 := zero_add _
      have hcoeff : D.coeff (k - 1) = 0 := by simp only [D, coeff_sub, hT'lc, hRlc, sub_self]
      have hne : D.natDegree ≠ k - 1 := fun heq => by
        have := Polynomial.leadingCoeff_ne_zero.mpr hD0
        rw [leadingCoeff, heq] at this; exact this hcoeff
      omega
  have hDroots : ∀ m ∈ Finset.Ico 1 k, D.eval (node k m) = 0 := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
    have hmk : m < k := (Finset.mem_Ico.mp hm).2
    have hT'm : (T ℝ (k : ℤ)).derivative.eval (node k m) = 0 := by
      have hU := T_derivative_eq_U (R := ℝ) (k : ℤ)
      rw [hU]
      have hmul : (U ℝ ((k : ℤ) - 1)).eval (Real.cos ((m : ℝ) * Real.pi / (k : ℝ))) *
          Real.sin ((m : ℝ) * Real.pi / (k : ℝ)) = 0 := by
        have h1 := U_real_cos ((m : ℝ) * Real.pi / (k : ℝ)) ((k : ℤ) - 1)
        have hcast : ((↑((k : ℤ) - 1) : ℝ) + 1) = (k : ℝ) := by
          rw [Int.cast_sub, Int.cast_natCast, Int.cast_one]; ring
        rw [h1, hcast, mul_div_cancel₀ _ hkpos.ne', Real.sin_nat_mul_pi]
      have hsin_pos : 0 < Real.sin ((m : ℝ) * Real.pi / (k : ℝ)) := by
        apply Real.sin_pos_of_pos_of_lt_pi
        · positivity
        · rw [div_lt_iff₀ hkpos]
          have : (m : ℝ) < k := by exact_mod_cast hmk
          nlinarith [Real.pi_pos]
      have hU0 : (U ℝ ((k : ℤ) - 1)).eval (Real.cos ((m : ℝ) * Real.pi / (k : ℝ))) = 0 :=
        (mul_eq_zero.mp hmul).resolve_right hsin_pos.ne'
      simp [node, hU0]
    have hRm : R.eval (node k m) = 0 := by
      simp only [R, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
      rw [Finset.prod_eq_zero hm (sub_self _), mul_zero]
    simp [D, hT'm, hRm]
  have hD0 : D = 0 := by
    rcases hDdeg with hlt | h0
    · by_contra hne
      let S : Finset ℝ := (Finset.Ico 1 k).image (node k)
      have hScard : S.card = k - 1 := by
        rw [Finset.card_image_of_injOn, hcard]
        intro a ha b hb hab
        have ha' : a ∈ Finset.range (k + 1) := by
          have := Finset.mem_Ico.mp ha; exact Finset.mem_range.mpr (by omega)
        have hb' : b ∈ Finset.range (k + 1) := by
          have := Finset.mem_Ico.mp hb; exact Finset.mem_range.mpr (by omega)
        exact (strictAntiOn_node k).injOn ha' hb' hab
      have hsub : S ⊆ D.roots.toFinset := by
        intro u hu
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hu
        simp [Polynomial.mem_roots hne, hDroots m hm]
      have h1 : S.card ≤ D.roots.toFinset.card := Finset.card_le_card hsub
      have h2 : D.roots.toFinset.card ≤ D.roots.card := Multiset.toFinset_card_le _
      have h3 : D.roots.card ≤ D.natDegree := Polynomial.card_roots' D
      omega
    · exact h0
  exact sub_eq_zero.mp hD0

private lemma one_sub_X_sq_mul_T'_eq_lagrange {k : ℕ} (hk : 1 ≤ k) (i : ℕ) (hi : i ≤ k) :
    (1 - X ^ 2) * (T ℝ (k : ℤ)).derivative =
      C (-((k : ℝ) * (2 : ℝ) ^ (k - 1)) *
        ∏ j ∈ (Finset.range (k + 1)).erase i, (node k i - node k j)) *
        (X - C (node k i)) * Lagrange.basis (Finset.range (k + 1)) (node k) i := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hprod : ∏ j ∈ Finset.range (k + 1), (X - C (node k j)) =
      -(1 - X ^ 2) * ∏ m ∈ Finset.Ico 1 k, (X - C (node k m)) := by
    have hmem0 : 0 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
    have hmemk : k ∈ (Finset.range (k + 1)).erase 0 :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    rw [← Finset.mul_prod_erase _ _ hmem0, ← Finset.mul_prod_erase _ _ hmemk]
    have hset : ((Finset.range (k + 1)).erase 0).erase k = Finset.Ico 1 k := by
      ext m; simp [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hset, node_eq_one, node_eq_neg_one (by omega)]
    simp only [map_one, map_neg, sub_neg_eq_add]
    ring
  have hfac := T_derivative_factored hk
  have hLHS : (1 - X ^ 2) * (T ℝ (k : ℤ)).derivative =
      C (-((k : ℝ) * (2 : ℝ) ^ (k - 1))) * ∏ j ∈ Finset.range (k + 1), (X - C (node k j)) := by
    rw [hfac, hprod]; simp only [map_neg]; ring
  have hmemi : i ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
  rw [hLHS, ← Finset.mul_prod_erase (Finset.range (k + 1)) (fun j => X - C (node k j)) hmemi]

  have hbasis : (∏ j ∈ (Finset.range (k + 1)).erase i, (X - C (node k j))) =
      C (∏ j ∈ (Finset.range (k + 1)).erase i, (node k i - node k j)) *
        Lagrange.basis (Finset.range (k + 1)) (node k) i := by
    unfold Lagrange.basis
    rw [map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hji : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    have hne : node k i - node k j ≠ 0 := sub_ne_zero.mpr fun heq => by
      exact hji ((strictAntiOn_node k).injOn
        (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by
          exact (Finset.mem_range.mp (Finset.mem_erase.mp hj).2))) heq)
    simp only [Lagrange.basisDivisor, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hne, map_one, one_mul]
  rw [hbasis, map_mul]
  ring

private lemma markov_outer {k : ℕ} (hk : 1 ≤ k) {p : ℝ[X]} {A : ℝ} (hA : 0 ≤ A)
    (hdeg : p.natDegree ≤ k) (hbd : ∀ x ∈ Icc (-1 : ℝ) 1, |p.eval x| ≤ A)
    {x : ℝ} (hxlo : Real.cos (Real.pi / (2 * (k : ℝ))) ≤ x) (hxhi : x ≤ 1) :
    |p.derivative.eval x| ≤ (k : ℝ) ^ 2 * A := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hθhi : Real.pi / (2 * (k : ℝ)) ≤ Real.pi / 2 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    gcongr; nlinarith [Real.pi_pos]
  have hx0 : 0 ≤ x :=
    le_trans (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, show (0 : ℝ) ≤ Real.pi / (2 * (k : ℝ)) by positivity], hθhi⟩) hxlo
  have hθ : ∃ θ ∈ Icc (0 : ℝ) (Real.pi / (2 * (k : ℝ))), Real.cos θ = x := by
    refine ⟨Real.arccos x, ⟨Real.arccos_nonneg x, ?_⟩, Real.cos_arccos (by linarith) hxhi⟩
    have hθ0 : 0 ≤ Real.pi / (2 * (k : ℝ)) := by positivity
    have hθpi : Real.pi / (2 * (k : ℝ)) ≤ Real.pi := by linarith [Real.pi_pos]
    rw [← Real.arccos_cos hθ0 hθpi]
    exact Real.arccos_le_arccos hxlo
  obtain ⟨θ, ⟨hθ0, hθle⟩, hcosθ⟩ := hθ
  have hTx : 0 ≤ (T ℝ (k : ℤ)).eval x := by
    rw [← hcosθ, T_real_cos, Int.cast_natCast]
    apply Real.cos_nonneg_of_mem_Icc
    have : (k : ℝ) * θ ≤ Real.pi / 2 := by
      calc (k : ℝ) * θ ≤ (k : ℝ) * (Real.pi / (2 * (k : ℝ))) :=
            mul_le_mul_of_nonneg_left hθle hkpos.le
        _ = Real.pi / 2 := by field_simp [hkpos.ne']
    exact ⟨by linarith [mul_nonneg hkpos.le hθ0, Real.pi_pos], this⟩

  have hfac := T_derivative_factored hk
  have hfac_pos : ∀ m ∈ Finset.Ico 1 k, 0 < x - node k m := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
    have hmk : m ≤ k := (Finset.mem_Ico.mp hm).2.le
    have hlt1 : Real.pi / (2 * (k : ℝ)) < Real.pi / (k : ℝ) := by
      have hhalf : Real.pi / (2 * (k : ℝ)) = (Real.pi / (k : ℝ)) / 2 := by ring
      rw [hhalf]
      linarith [div_pos Real.pi_pos hkpos]
    have hle2 : Real.pi / (k : ℝ) ≤ (m : ℝ) * Real.pi / (k : ℝ) := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      gcongr; nlinarith [Real.pi_pos]
    have hle3 : (m : ℝ) * Real.pi / (k : ℝ) ≤ Real.pi := by
      rw [div_le_iff₀ hkpos]
      have : (m : ℝ) ≤ k := by exact_mod_cast hmk
      nlinarith [Real.pi_pos]
    have hcos_lt : node k m < Real.cos (Real.pi / (2 * (k : ℝ))) := by
      unfold node
      exact Real.strictAntiOn_cos (⟨by positivity, by linarith⟩)
        (⟨by positivity, hle3⟩) (lt_of_lt_of_le hlt1 hle2)
    linarith
  have hT'nonneg : 0 ≤ (T ℝ (k : ℤ)).derivative.eval x := by
    rw [hfac, eval_mul, eval_C, eval_prod]
    exact mul_nonneg (by positivity) (Finset.prod_nonneg fun m hm => by
      simp only [eval_sub, eval_X, eval_C]; exact (hfac_pos m hm).le)
  have hT''nonneg : 0 ≤ (T ℝ (k : ℤ)).derivative.derivative.eval x := by
    rw [hfac, derivative_C_mul, derivative_prod_finset, eval_mul, eval_C, eval_finsetSum]
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro r hr
    simp only [eval_prod, eval_sub, eval_X, eval_C, derivative_sub, derivative_X,
      derivative_C, sub_zero, mul_one]
    exact Finset.prod_nonneg fun m hm => (hfac_pos m (Finset.mem_erase.mp hm).2).le
  have hT'le : (T ℝ (k : ℤ)).derivative.eval x ≤ (k : ℝ) ^ 2 := by
    have h1 := derivative_T_eval_one (R := ℝ) (k : ℤ)
    have : ((T ℝ (k : ℤ)).derivative.eval 1 : ℝ) = (k : ℝ) ^ 2 := by simpa using h1
    rw [← this, hfac, eval_mul, eval_C, eval_prod, eval_mul, eval_C, eval_prod]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.prod_le_prod
    · intro m hm; simp only [eval_sub, eval_X, eval_C]; exact (hfac_pos m hm).le
    · intro m hm; simp only [eval_sub, eval_X, eval_C]; linarith

  let f : ℝ[X] := (1 - X ^ 2) * (T ℝ (k : ℤ)).derivative
  have hf_nonneg : 0 ≤ f.eval x := by
    simp only [f, eval_mul, eval_sub, eval_one, eval_pow, eval_X]
    exact mul_nonneg (by nlinarith) hT'nonneg
  have hf'_nonpos : f.derivative.eval x ≤ 0 := by
    have hode := one_sub_X_sq_mul_derivative_derivative_T_eq_poly_in_T (R := ℝ) (k : ℤ)
    have hfderiv : f.derivative = -X * (T ℝ (k : ℤ)).derivative - C ((k : ℝ) ^ 2) * T ℝ (k : ℤ) := by
      have h1 : f.derivative = (-2 * X) * (T ℝ (k : ℤ)).derivative +
          (1 - X ^ 2) * (T ℝ (k : ℤ)).derivative.derivative := by
        simp only [f, derivative_mul, derivative_sub, derivative_one, derivative_X_pow,
          Nat.cast_ofNat]
        rw [show Polynomial.C (2 : ℝ) = (2 : ℝ[X]) from by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, map_add, map_one]; norm_num]
        ring
      rw [h1]
      have h2 : (1 - X ^ 2) * (T ℝ (k : ℤ)).derivative.derivative =
          X * (T ℝ (k : ℤ)).derivative - C ((k : ℝ) ^ 2) * T ℝ (k : ℤ) := by
        simpa [Function.iterate_succ_apply', Function.iterate_zero_apply, pow_two] using hode
      rw [h2]; ring
    rw [hfderiv]
    simp only [eval_sub, eval_mul, eval_neg, eval_X, eval_C]
    nlinarith

  let c : ℕ → ℝ := fun i => (Lagrange.basis (Finset.range (k + 1)) (node k) i).derivative.eval x
  have hcsign : ∀ i ≤ k, 0 ≤ (-1 : ℝ) ^ i * c i := by
    intro i hi
    have hrel := one_sub_X_sq_mul_T'_eq_lagrange hk i hi
    set P : ℝ := ∏ j ∈ (Finset.range (k + 1)).erase i, (node k i - node k j)
    have hPpos : 0 < (-1 : ℝ) ^ i * P := zero_lt_prod_node_sub_node hi
    set α : ℝ := -((k : ℝ) * (2 : ℝ) ^ (k - 1)) * P
    have hαsign : 0 < (-1 : ℝ) ^ (i + 1) * α := by
      have : (-1 : ℝ) ^ (i + 1) * α = ((k : ℝ) * (2 : ℝ) ^ (k - 1)) * ((-1 : ℝ) ^ i * P) := by
        rw [pow_succ]; simp only [α]; ring
      rw [this]; exact mul_pos (by positivity) hPpos
    by_cases hi0 : i = 0
    · subst hi0
      have hrel0 : (X + 1) * (T ℝ (k : ℤ)).derivative =
          C (-α) * Lagrange.basis (Finset.range (k + 1)) (node k) 0 := by
        have h1 : (X - C (node k 0)) * ((X + 1) * (T ℝ (k : ℤ)).derivative) =
            (X - C (node k 0)) * (C (-α) * Lagrange.basis (Finset.range (k + 1)) (node k) 0) := by
          rw [node_eq_one, map_one]
          have hL : (X - 1) * ((X + 1) * (T ℝ (k : ℤ)).derivative) =
              -((1 - X ^ 2) * (T ℝ (k : ℤ)).derivative) := by ring
          rw [hL, hrel]
          simp only [α, node_eq_one, map_one, map_neg]; ring
        exact mul_left_cancel₀ (X_sub_C_ne_zero _) h1
      have hderiv := congr_arg (fun r : ℝ[X] => r.derivative.eval x) hrel0
      simp only [derivative_mul, derivative_add, derivative_X, derivative_one, add_zero, one_mul,
        derivative_C, zero_mul, zero_add, eval_add, eval_mul, eval_X, eval_one, eval_C] at hderiv
      have hnegα : 0 < -α := by simpa using hαsign
      have hsum_nn : 0 ≤ (T ℝ (k : ℤ)).derivative.eval x +
          (x + 1) * (T ℝ (k : ℤ)).derivative.derivative.eval x :=
        add_nonneg hT'nonneg (mul_nonneg (by linarith) hT''nonneg)
      have hprod_nn : 0 ≤ (-α) * c 0 := by
        change 0 ≤ (-α) * (Lagrange.basis (Finset.range (k + 1)) (node k) 0).derivative.eval x
        rw [← hderiv]
        exact hsum_nn
      simp only [pow_zero, one_mul]
      exact nonneg_of_mul_nonneg_right hprod_nn hnegα
    · have hlt_i : node k i < x := by
        have hi1 : 1 ≤ i := by omega
        have hlt1 : Real.pi / (2 * (k : ℝ)) < Real.pi / (k : ℝ) := by
          have hhalf : Real.pi / (2 * (k : ℝ)) = (Real.pi / (k : ℝ)) / 2 := by ring
          rw [hhalf]
          linarith [div_pos Real.pi_pos hkpos]
        have hle2 : Real.pi / (k : ℝ) ≤ (i : ℝ) * Real.pi / (k : ℝ) := by
          have : (1 : ℝ) ≤ i := by exact_mod_cast hi1
          gcongr; nlinarith [Real.pi_pos]
        have hle3 : (i : ℝ) * Real.pi / (k : ℝ) ≤ Real.pi := by
          rw [div_le_iff₀ hkpos]
          have : (i : ℝ) ≤ k := by exact_mod_cast hi
          nlinarith [Real.pi_pos]
        have hcos_lt : node k i < Real.cos (Real.pi / (2 * (k : ℝ))) := by
          unfold node
          exact Real.strictAntiOn_cos (⟨by positivity, by linarith⟩)
            (⟨by positivity, hle3⟩) (lt_of_lt_of_le hlt1 hle2)
        linarith
      have hxi : 0 < x - node k i := by linarith
      have hderiv := congr_arg (fun r : ℝ[X] => r.derivative.eval x) hrel
      simp only [derivative_mul, derivative_sub, derivative_X, derivative_C,
        sub_zero, mul_one, zero_mul, zero_add, eval_mul, eval_C, eval_add, eval_sub, eval_X] at hderiv
      have hfx : f.eval x = α * (x - node k i) *
          (Lagrange.basis (Finset.range (k + 1)) (node k) i).eval x := by
        have := congr_arg (fun r : ℝ[X] => r.eval x) hrel
        simpa [f, α] using this
      have hkey : (-1 : ℝ) ^ i * c i * ((-1 : ℝ) ^ (i + 1) * α * (x - node k i) ^ 2) =
          f.eval x - f.derivative.eval x * (x - node k i) := by
        have hpow : (-1 : ℝ) ^ i * (-1 : ℝ) ^ (i + 1) = -1 := by
          rw [pow_succ, ← mul_assoc, ← mul_pow]; simp
        have hfd : f.derivative.eval x =
            α * (Lagrange.basis (Finset.range (k + 1)) (node k) i).eval x +
            α * (x - node k i) * c i := by
          simpa [f, α, c, mul_add, add_mul, mul_assoc] using hderiv
        rw [hfx, hfd]
        calc (-1 : ℝ) ^ i * c i * ((-1 : ℝ) ^ (i + 1) * α * (x - node k i) ^ 2)
            = ((-1 : ℝ) ^ i * (-1 : ℝ) ^ (i + 1)) * (α * (x - node k i) ^ 2 * c i) := by ring
          _ = -1 * (α * (x - node k i) ^ 2 * c i) := by rw [hpow]
          _ = α * (x - node k i) * (Lagrange.basis (Finset.range (k + 1)) (node k) i).eval x -
              (α * (Lagrange.basis (Finset.range (k + 1)) (node k) i).eval x +
                α * (x - node k i) * c i) * (x - node k i) := by ring
      have hRHS : 0 ≤ f.eval x - f.derivative.eval x * (x - node k i) := by nlinarith
      have hden : 0 < (-1 : ℝ) ^ (i + 1) * α * (x - node k i) ^ 2 :=
        mul_pos hαsign (sq_pos_of_pos hxi)
      nlinarith

  have hsum_eq : ∀ q : ℝ[X], q.natDegree ≤ k → sumNodes k c q = q.derivative.eval x := by
    intro q hqd
    have hqlt : q.degree < (Finset.range (k + 1)).card := by
      rw [Finset.card_range]
      exact lt_of_le_of_lt q.degree_le_natDegree (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hqd))
    have hinj : Set.InjOn (node k) (Finset.range (k + 1) : Set ℕ) :=
      (strictAntiOn_node k).injOn
    have hinterp := Lagrange.eq_interpolate (s := Finset.range (k + 1)) (v := node k) hinj hqlt
    have hderiv := congr_arg (fun r : ℝ[X] => r.derivative.eval x) hinterp
    rw [hderiv, Lagrange.interpolate_apply, derivative_sum, eval_finsetSum]
    simp only [sumNodes, c, derivative_C_mul, eval_mul, eval_C]
    rw [show Finset.Iic k = Finset.range (k + 1) by ext j; simp]
  have hTsum : sumNodes k c (T ℝ (k : ℤ)) ≤ (k : ℝ) ^ 2 := by
    rw [hsum_eq (T ℝ (k : ℤ)) (by simp [natDegree_T])]
    exact hT'le
  rcases hA.eq_or_lt with rfl | hApos
  · have hzero : p = 0 := by
      by_contra hp
      have hinf : (Icc (-1 : ℝ) 1).Infinite := Set.Icc_infinite (by norm_num)
      have hsub : Icc (-1 : ℝ) 1 ⊆ (p.roots.toFinset : Set ℝ) := by
        intro u hu; simp [Polynomial.mem_roots hp, abs_nonpos_iff.mp (hbd u hu)]
      exact hinf ((p.roots.toFinset.finite_toSet).subset hsub)
    simp [hzero]
  · let q : ℝ[X] := C A⁻¹ * p
    have hqdeg : q.natDegree ≤ k := le_trans (natDegree_C_mul_le _ _) hdeg
    have hqbd : ∀ u ∈ Icc (-1 : ℝ) 1, |q.eval u| ≤ 1 := by
      intro u hu
      simp only [q, eval_mul, eval_C, abs_mul, abs_inv, abs_of_pos hApos]
      rw [inv_mul_le_iff₀ hApos, mul_one]; exact hbd u hu
    have h1 : q.derivative.eval x ≤ (k : ℝ) ^ 2 := by
      rw [← hsum_eq q hqdeg]
      exact (sumNodes_le_sumNodes_T hcsign hqbd).trans hTsum
    have h2 : (-q).derivative.eval x ≤ (k : ℝ) ^ 2 := by
      rw [← hsum_eq (-q) (by simpa using hqdeg)]
      exact (sumNodes_le_sumNodes_T hcsign fun u hu => by simpa using hqbd u hu).trans hTsum
    simp only [derivative_neg, eval_neg] at h2
    have hq' : |q.derivative.eval x| ≤ (k : ℝ) ^ 2 := abs_le.mpr ⟨by linarith, h1⟩
    simp only [q, derivative_C_mul, eval_mul, eval_C, abs_mul, abs_inv, abs_of_pos hApos] at hq'
    rwa [inv_mul_le_iff₀ hApos, mul_comm] at hq'

private lemma markov_unit {k : ℕ} {p : ℝ[X]} {A : ℝ} (hA : 0 ≤ A)
    (hdeg : p.natDegree ≤ k) (hbd : ∀ x ∈ Icc (-1 : ℝ) 1, |p.eval x| ≤ A)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |p.derivative.eval x| ≤ (k : ℝ) ^ 2 * A := by
  by_cases hk0 : k = 0
  · subst hk0
    have := eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hdeg)
    rw [this, derivative_C]; simp
  · have hk : 1 ≤ k := by omega
    by_cases hin : |x| ≤ Real.cos (Real.pi / (2 * (k : ℝ)))
    · exact bernstein_inner hk hA hdeg hbd hin
    · push Not at hin
      by_cases hxpos : 0 ≤ x
      · exact markov_outer hk hA hdeg hbd (le_of_lt (by rwa [abs_of_nonneg hxpos] at hin)) hx.2
      · push Not at hxpos
        let q : ℝ[X] := p.comp (-X)
        have hqdeg : q.natDegree ≤ k := by
          calc (p.comp (-X)).natDegree ≤ p.natDegree * (-X : ℝ[X]).natDegree := natDegree_comp_le
            _ ≤ k * 1 := by simp [natDegree_neg, natDegree_X, hdeg]
            _ = k := mul_one k
        have hqbd : ∀ u ∈ Icc (-1 : ℝ) 1, |q.eval u| ≤ A := fun u hu => by
          simp only [q, eval_comp, eval_neg, eval_X]
          exact hbd (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
        have hlo : Real.cos (Real.pi / (2 * (k : ℝ))) ≤ -x := by
          rw [abs_of_neg hxpos] at hin; linarith
        have hq' := markov_outer hk hA hqdeg hqbd hlo (by linarith [hx.1])
        have hderiv : q.derivative.eval (-x) = -p.derivative.eval x := by
          simp [q, derivative_comp, derivative_neg, derivative_X]
        rw [hderiv, abs_neg] at hq'
        exact hq'

private lemma real_poly_lip {k : ℕ} {y : ℝ} (hy : 0 ≤ y) {p : ℝ[X]} {A : ℝ}
    (hA : 0 ≤ A) (hdeg : p.natDegree ≤ k)
    (hbd : ∀ x ∈ Icc (-1 : ℝ) 1, |p.eval x| ≤ A)
    {x x' : ℝ} (hx : |x| ≤ 1 + y) (hx' : |x'| ≤ 1 + y) :
    |p.eval x - p.eval x'| ≤ (k : ℝ) ^ 2 * Rnd3b.chebGrowthC k y * A * |x - x'| := by
  by_cases hk0 : k = 0
  · subst hk0
    have := eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hdeg)
    rw [this]; simp
  · have hk : 1 ≤ k := by omega
    have hp'_deg : p.derivative.natDegree ≤ k - 1 := by
      have := natDegree_derivative_le p
      omega
    have hp'_bd : ∀ u ∈ Icc (-1 : ℝ) 1, |p.derivative.eval u| ≤ (k : ℝ) ^ 2 * A :=
      fun u hu => markov_unit hA hdeg hbd hu
    have hp'_ext : ∀ u : ℝ, |u| ≤ 1 + y →
        |p.derivative.eval u| ≤ (k : ℝ) ^ 2 * Rnd3b.chebGrowthC k y * A := by
      intro u hu
      have h1 := real_poly_growth hy (mul_nonneg (sq_nonneg _) hA) hp'_deg hp'_bd u hu
      have hCmono : Rnd3b.chebGrowthC (k - 1) y ≤ Rnd3b.chebGrowthC k y := by
        unfold Rnd3b.chebGrowthC
        apply cosh_mono_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
        exact_mod_cast (Nat.sub_le k 1)
      calc |p.derivative.eval u|
          ≤ Rnd3b.chebGrowthC (k - 1) y * ((k : ℝ) ^ 2 * A) := h1
        _ ≤ Rnd3b.chebGrowthC k y * ((k : ℝ) ^ 2 * A) :=
            mul_le_mul_of_nonneg_right hCmono (mul_nonneg (sq_nonneg _) hA)
        _ = (k : ℝ) ^ 2 * Rnd3b.chebGrowthC k y * A := by ring
    have hconv : Convex ℝ (Icc (-(1 + y)) (1 + y)) := convex_Icc _ _
    have hmv := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun u => p.eval u) (f' := fun u => p.derivative.eval u)
      (C := (k : ℝ) ^ 2 * Rnd3b.chebGrowthC k y * A)
      (fun u _ => (p.hasDerivAt u).hasDerivWithinAt)
      (fun u hu => by simpa [Real.norm_eq_abs] using hp'_ext u (abs_le.mpr hu))
      (abs_le.mp hx') (abs_le.mp hx)
    simpa [Real.norm_eq_abs] using hmv

private lemma dual_real_poly {k : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : Fin (k + 1) → E) (f : StrongDual ℂ E) :
    let q : ℝ[X] := ∑ j : Fin (k + 1), C (f (c j)).re * X ^ j.val
    q.natDegree ≤ k ∧
    ∀ x : ℝ, q.eval x = (f (∑ j : Fin (k + 1), ((x : ℂ) ^ j.val) • c j)).re := by
  refine ⟨?_, ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
    calc (C (f (c j)).re * X ^ j.val).natDegree
        ≤ (C (f (c j)).re).natDegree + (X ^ j.val : ℝ[X]).natDegree := natDegree_mul_le
      _ ≤ 0 + j.val := by simp
      _ ≤ k := by omega
  · intro x
    rw [eval_finsetSum, map_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [eval_mul, eval_C, eval_pow, eval_X, map_smul, smul_eq_mul]
    have hre : (((x : ℂ) ^ j.val) * f (c j)).re = x ^ j.val * (f (c j)).re := by
      rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    linarith

private lemma cosh_le_deg8 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    cosh t ≤ 1 + t ^ 2 / 2 + t ^ 4 / 24 + t ^ 6 / 720 + t ^ 8 * 9 / 322560 := by
  have h1 := Real.exp_bound (x := t) (by rw [abs_of_nonneg ht0]; exact ht1) (n := 8) (by norm_num)
  have h2 := Real.exp_bound (x := -t) (by rw [abs_neg, abs_of_nonneg ht0]; exact ht1) (n := 8) (by norm_num)
  rw [abs_of_nonneg ht0] at h1
  rw [abs_neg, abs_of_nonneg ht0] at h2
  have hb1 : exp t ≤ (∑ m ∈ Finset.range 8, t ^ m / (m.factorial : ℝ)) +
      t ^ 8 * ((8 : ℕ).succ : ℝ) / ((8 : ℕ).factorial * 8 : ℝ) := by
    have := (abs_le.mp h1).2
    linarith [show t ^ 8 * ((8 : ℕ).succ / ((8 : ℕ).factorial * (8 : ℝ))) =
      t ^ 8 * ((8 : ℕ).succ : ℝ) / ((8 : ℕ).factorial * 8 : ℝ) by ring]
  have hb2 : exp (-t) ≤ (∑ m ∈ Finset.range 8, (-t) ^ m / (m.factorial : ℝ)) +
      t ^ 8 * ((8 : ℕ).succ : ℝ) / ((8 : ℕ).factorial * 8 : ℝ) := by
    have := (abs_le.mp h2).2
    linarith [show t ^ 8 * ((8 : ℕ).succ / ((8 : ℕ).factorial * (8 : ℝ))) =
      t ^ 8 * ((8 : ℕ).succ : ℝ) / ((8 : ℕ).factorial * 8 : ℝ) by ring]
  rw [Real.cosh_eq]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb1 hb2
  norm_num at hb1 hb2
  linarith

private lemma chebGrowthC_100_le {y B : ℝ} (hy0 : 0 ≤ y) (h2y : 20000 * y ≤ 1)
    (hpoly : 1 + (20000 * y) / 2 + (20000 * y) ^ 2 / 24 +
      (20000 * y) ^ 3 / 720 + (20000 * y) ^ 4 * 9 / 322560 ≤ B) :
    Rnd3b.chebGrowthC 100 y ≤ B := by
  unfold Rnd3b.chebGrowthC
  set t : ℝ := (100 : ℝ) * Real.sqrt (2 * y)
  have ht0 : 0 ≤ t := by positivity
  have ht2 : t ^ 2 = 20000 * y := by
    simp only [t, mul_pow]
    rw [Real.sq_sqrt (by linarith)]
    ring
  have ht1 : t ≤ 1 := by nlinarith
  have h := cosh_le_deg8 ht0 ht1
  have h4 : t ^ 4 = (20000 * y) ^ 2 := by rw [← ht2]; ring
  have h6 : t ^ 6 = (20000 * y) ^ 3 := by rw [← ht2]; ring
  have h8 : t ^ 8 = (20000 * y) ^ 4 := by rw [← ht2]; ring
  rw [ht2, h4, h6, h8] at h
  exact h.trans hpoly

end NSOrbit.Rnd250Main

namespace NSOrbit

theorem rnd_250 : RND_250 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k y hy E _ _ c A hA p hbd
    refine ⟨?_, ?_⟩
    · intro x hx
      by_cases hsub : Subsingleton E
      · have h0 : p x = 0 := Subsingleton.elim _ _
        rw [h0, norm_zero]
        exact mul_nonneg (cosh_pos _).le hA
      · have : Nontrivial E := not_subsingleton_iff_nontrivial.mp hsub
        obtain ⟨f, hfn, hfv⟩ := exists_dual_vector' ℂ (p x)
        obtain ⟨hqdeg, hqeval⟩ := Rnd250Main.dual_real_poly c f
        let q : ℝ[X] := ∑ j : Fin (k + 1), C (f (c j)).re * X ^ j.val
        have hqbd : ∀ u ∈ Icc (-1 : ℝ) 1, |q.eval u| ≤ A := by
          intro u hu
          rw [hqeval u]
          calc |(f (p u)).re| ≤ ‖f (p u)‖ := Complex.abs_re_le_norm _
            _ ≤ ‖f‖ * ‖p u‖ := f.le_opNorm _
            _ = ‖p u‖ := by rw [hfn, one_mul]
            _ ≤ A := hbd u hu
        have hgrow := Rnd250Main.real_poly_growth hy hA hqdeg hqbd x hx
        have heq : q.eval x = ‖p x‖ := by
          rw [hqeval x, hfv]; simp
        rw [heq, abs_of_nonneg (norm_nonneg _)] at hgrow
        exact hgrow
    · intro x x' hx hx'
      by_cases hsub : Subsingleton E
      · have h0 : p x - p x' = 0 := Subsingleton.elim _ _
        rw [h0, norm_zero]
        exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (cosh_pos _).le) hA) (abs_nonneg _)
      · have : Nontrivial E := not_subsingleton_iff_nontrivial.mp hsub
        obtain ⟨f, hfn, hfv⟩ := exists_dual_vector' ℂ (p x - p x')
        obtain ⟨hqdeg, hqeval⟩ := Rnd250Main.dual_real_poly c f
        let q : ℝ[X] := ∑ j : Fin (k + 1), C (f (c j)).re * X ^ j.val
        have hqbd : ∀ u ∈ Icc (-1 : ℝ) 1, |q.eval u| ≤ A := by
          intro u hu
          rw [hqeval u]
          calc |(f (p u)).re| ≤ ‖f (p u)‖ := Complex.abs_re_le_norm _
            _ ≤ ‖f‖ * ‖p u‖ := f.le_opNorm _
            _ = ‖p u‖ := by rw [hfn, one_mul]
            _ ≤ A := hbd u hu
        have hlip := Rnd250Main.real_poly_lip hy hA hqdeg hqbd hx hx'
        have heq : q.eval x - q.eval x' = ‖p x - p x'‖ := by
          rw [hqeval x, hqeval x', ← Complex.sub_re, ← map_sub, hfv]; simp
        rw [heq, abs_of_nonneg (norm_nonneg _)] at hlip
        exact hlip
  · exact Rnd250Main.chebGrowthC_100_le (by norm_num) (by norm_num) (by norm_num)
  · exact Rnd250Main.chebGrowthC_100_le (by norm_num) (by norm_num) (by norm_num)
  · exact Rnd250Main.chebGrowthC_100_le (by norm_num) (by norm_num) (by norm_num)

end NSOrbit
