import Audit.orbit.tables
import Mathlib.RingTheory.Polynomial.ShiftedLegendre

/-!
# The ends of the Gauss rule

Page: `Common/Lengths.md`, section 2, "The nodes". Every node `y` of a rule with `N` nodes in `(0, 1)` that is exact
for degree `2 N - 1` has `y ≥ 1 / (N (N + 1))` and `1 - y ≥ 1 / (N (N + 1))`. This holds for every `N`; it replaces
the page's bound `1 / (2 N + 1)²`, which it implies, and its calculation up to 144.

Proof: the nodes are roots of the shifted Legendre polynomial `P` (orthogonality and exactness of the rule);
`|P'| ≤ N (N + 1)` on `[0, 1]` (the differential equation and one monotone quantity); `|P 0| = |P 1| = 1`.
-/

namespace Common.Lengths

open Polynomial orbit.tables

/-- The shifted Legendre polynomial of Mathlib, with real coefficients. -/
noncomputable def legendreR (n : ℕ) : ℝ[X] := (shiftedLegendre n).map (Int.castRingHom ℝ)

lemma legendreR_coeff (n k : ℕ) :
    (legendreR n).coeff k = (-1) ^ k * n.choose k * (n + k).choose n := by
  rw [legendreR, coeff_map, coeff_shiftedLegendre, eq_intCast]
  push_cast
  ring

lemma legendreR_natDegree (n : ℕ) : (legendreR n).natDegree = n := by
  rw [legendreR, natDegree_map_eq_of_injective (RingHom.injective_int _), natDegree_shiftedLegendre]

lemma legendreR_coeff_rec (n k : ℕ) : (legendreR n).coeff (k + 1) * ((k : ℝ) + 1) ^ 2 =
    (legendreR n).coeff k * ((k : ℝ) * (k + 1) - n * (n + 1)) := by
  rw [legendreR_coeff, legendreR_coeff]
  rcases le_or_gt k n with h | h
  swap
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega : n < k + 1)]
    simp
  have h1 : ((n.choose (k + 1) : ℕ) : ℝ) * ((k : ℝ) + 1) = (n.choose k : ℝ) * ((n : ℝ) - k) := by
    have := congrArg (fun m : ℕ => (m : ℝ)) (Nat.choose_succ_right_eq n k)
    push_cast [Nat.cast_sub h] at this
    exact this
  have h2 : (((n + (k + 1)).choose n : ℕ) : ℝ) * ((k : ℝ) + 1) =
      ((n + k).choose n : ℝ) * ((n : ℝ) + k + 1) := by
    have h := Nat.choose_mul_succ_eq (n + k) n
    have e : n + k + 1 - n = k + 1 := by omega
    rw [e] at h
    have := congrArg (fun m : ℕ => (m : ℝ)) h
    push_cast at this
    rw [show n + (k + 1) = n + k + 1 by ring]
    linarith
  calc (-1 : ℝ) ^ (k + 1) * (n.choose (k + 1)) * ((n + (k + 1)).choose n) * ((k : ℝ) + 1) ^ 2
      = -((-1) ^ k * (((n.choose (k + 1) : ℕ) : ℝ) * ((k : ℝ) + 1)) *
          ((((n + (k + 1)).choose n : ℕ) : ℝ) * ((k : ℝ) + 1))) := by ring
    _ = _ := by rw [h1, h2]; ring

/-- The differential equation of Legendre on `[0, 1]`. -/
lemma legendreR_ode (n : ℕ) :
    (X - X ^ 2) * derivative (derivative (legendreR n)) + (1 - 2 * X) * derivative (legendreR n) +
      C ((n : ℝ) * (n + 1)) * legendreR n = 0 := by
  set P := legendreR n with hP
  have e : (X - X ^ 2) * derivative (derivative P) + (1 - 2 * X) * derivative P + C ((n : ℝ) * (n + 1)) * P =
      X * derivative (derivative P) - X * (X * derivative (derivative P)) + derivative P
        - C 2 * (X * derivative P) + C ((n : ℝ) * (n + 1)) * P := by
    have two : (C 2 : ℝ[X]) = 2 := rfl
    rw [two]; ring
  rw [e]
  ext k
  have r := legendreR_coeff_rec n k
  rw [← hP] at r
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_zero]
  match k with
  | 0 =>
    simp only [coeff_X_mul_zero, coeff_derivative]
    push_cast at r ⊢
    linear_combination r
  | 1 =>
    simp only [coeff_X_mul, coeff_X_mul_zero, coeff_derivative]
    push_cast at r ⊢
    linear_combination r
  | j + 2 =>
    simp only [coeff_X_mul, coeff_derivative]
    push_cast at r ⊢
    linear_combination r

/-- The same equation, differentiated once. -/
lemma legendreR_ode' (n : ℕ) :
    (X - X ^ 2) * derivative (derivative (derivative (legendreR n))) +
      2 * (1 - 2 * X) * derivative (derivative (legendreR n)) +
      C ((n : ℝ) * (n + 1) - 2) * derivative (legendreR n) = 0 := by
  have h := congrArg derivative (legendreR_ode n)
  have two : (C 2 : ℝ[X]) = 2 := rfl
  simp only [derivative_add, derivative_mul, derivative_sub, derivative_X, derivative_X_sq, derivative_one,
    derivative_C, derivative_ofNat, derivative_zero, two] at h
  rw [C_sub, two]
  linear_combination h

lemma legendreR_eval_zero (n : ℕ) : (legendreR n).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, legendreR_coeff]
  simp

lemma legendreR_eval_one (n : ℕ) : (legendreR n).eval 1 = (-1) ^ n := by
  have h := shiftedLegendre_eval_symm n (1 : ℝ)
  have e : ∀ x : ℝ, aeval x (shiftedLegendre n) = (legendreR n).eval x := fun x => by
    rw [legendreR, eval_map, aeval_def]; rfl
  rw [e, e, sub_self, legendreR_eval_zero, mul_one] at h
  exact h

private lemma abs_end_values (n : ℕ) :
    |(derivative (legendreR n)).eval 0| = n * (n + 1) ∧ |(derivative (legendreR n)).eval 1| = n * (n + 1) := by
  have h0 := congrArg (eval 0) (legendreR_ode n)
  have h1 := congrArg (eval 1) (legendreR_ode n)
  simp only [eval_add, eval_mul, eval_sub, eval_X, eval_pow, eval_one, eval_C, eval_ofNat, eval_zero,
    legendreR_eval_zero, legendreR_eval_one] at h0 h1
  have nn : (0 : ℝ) ≤ n * (n + 1) := by positivity
  have d0 : (derivative (legendreR n)).eval 0 = -(n * (n + 1)) := by linear_combination h0
  have d1 : (derivative (legendreR n)).eval 1 = n * (n + 1) * (-1) ^ n := by linear_combination -h1
  refine ⟨by rw [d0, abs_neg, abs_of_nonneg nn], ?_⟩
  rw [d1, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_of_nonneg nn]

/-- `|P'| ≤ n (n + 1)` on `[0, 1]`. -/
lemma legendreR_deriv_le (n : ℕ) (x : ℝ) (x0 : 0 ≤ x) (x1 : x ≤ 1) :
    |(derivative (legendreR n)).eval x| ≤ n * (n + 1) := by
  have nn : (0 : ℝ) ≤ n * (n + 1) := by positivity
  obtain ⟨e0, e1⟩ := abs_end_values n
  rcases le_or_gt n 1 with small | big
  · have d : (derivative (legendreR n)).natDegree = 0 := by
      have := natDegree_derivative_le (legendreR n)
      rw [legendreR_natDegree] at this; omega
    rw [eq_C_of_natDegree_eq_zero d, eval_C] at e0 ⊢
    exact e0.le
  set z := derivative (legendreR n) with hz
  set l : ℝ := n * (n + 1) - 2 with hl
  have l0 : 0 < l := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast big
    have h6 : (2 : ℝ) * 3 ≤ n * (n + 1) := mul_le_mul this (by linarith) (by norm_num) (by linarith)
    rw [hl]; linarith
  let G : ℝ → ℝ := fun t => z.eval t ^ 2 + t * (1 - t) / l * (derivative z).eval t ^ 2
  have dG : ∀ t : ℝ, HasDerivAt G (-3 * (1 - 2 * t) * (derivative z).eval t ^ 2 / l) t := by
    intro t
    have h1 := (z.hasDerivAt t).pow 2
    have h2 := ((derivative z).hasDerivAt t).pow 2
    have h3 := (((hasDerivAt_id t).mul ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))).div_const l)
    refine (h1.add (h3.mul h2)).congr_deriv ?_
    have o := congrArg (eval t) (legendreR_ode' n)
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_pow, eval_one, eval_C, eval_ofNat, eval_zero] at o
    rw [← hz, ← hl] at o
    simp only [id, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]
    push_cast
    field_simp
    linear_combination (2 * (derivative z).eval t) * o
  have cG : ∀ s : Set ℝ, ContinuousOn G s := fun s =>
    (continuous_iff_continuousAt.2 fun t => (dG t).continuousAt).continuousOn
  have sq_le : z.eval x ^ 2 ≤ G x := by
    have : 0 ≤ x * (1 - x) / l * (derivative z).eval x ^ 2 :=
      mul_nonneg (div_nonneg (mul_nonneg x0 (by linarith)) l0.le) (sq_nonneg _)
    simp only [G]; linarith
  have G0 : G 0 = z.eval 0 ^ 2 := by simp [G]
  have G1 : G 1 = z.eval 1 ^ 2 := by simp [G]
  have bound : G x ≤ (n * (n + 1)) ^ 2 := by
    rcases le_total x (1 / 2) with h | h
    · have anti : AntitoneOn G (Set.Icc 0 (1 / 2)) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (cG _)
          (fun t _ => (dG t).hasDerivWithinAt) fun t ht => ?_
        rw [interior_Icc] at ht
        refine div_nonpos_of_nonpos_of_nonneg ?_ l0.le
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith [ht.2]) (sq_nonneg _)
      have := anti (Set.left_mem_Icc.2 (by norm_num)) ⟨x0, h⟩ x0
      rwa [G0, ← sq_abs, e0] at this
    · have mono : MonotoneOn G (Set.Icc (1 / 2) 1) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (cG _)
          (fun t _ => (dG t).hasDerivWithinAt) fun t ht => ?_
        rw [interior_Icc] at ht
        refine div_nonneg ?_ l0.le
        exact mul_nonneg (by linarith [ht.1]) (sq_nonneg _)
      have := mono ⟨h, x1⟩ (Set.right_mem_Icc.2 (by norm_num)) x1
      rwa [G1, ← sq_abs (z.eval 1), e1] at this
  exact abs_le_of_sq_le_sq (sq_le.trans bound) nn

/-- A root of `P` in `[0, 1]` stays away from both ends. -/
lemma legendreR_root_ends (n : ℕ) {y : ℝ} (y0 : 0 ≤ y) (y1 : y ≤ 1) (root : (legendreR n).eval y = 0) :
    1 ≤ (n : ℝ) * (n + 1) * y ∧ 1 ≤ (n : ℝ) * (n + 1) * (1 - y) := by
  have lip : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖(legendreR n).eval t - (legendreR n).eval s‖ ≤ n * (n + 1) * ‖t - s‖ := fun s hs t ht =>
    (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => ((legendreR n).hasDerivAt x).hasDerivWithinAt)
      (fun x hx => legendreR_deriv_le n x hx.1 hx.2) hs ht
  have a := lip y ⟨y0, y1⟩ 0 (Set.left_mem_Icc.2 zero_le_one)
  have b := lip y ⟨y0, y1⟩ 1 (Set.right_mem_Icc.2 zero_le_one)
  rw [root, sub_zero, legendreR_eval_zero, norm_one, zero_sub, norm_neg, Real.norm_of_nonneg y0] at a
  rw [root, sub_zero, legendreR_eval_one, norm_pow, norm_neg, norm_one, one_pow,
    Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - y)] at b
  exact ⟨a, b⟩

/-- `P` is orthogonal to the powers below its degree. -/
private lemma legendreR_orth_pow (n : ℕ) : ∀ m < n, ∫ x in (0 : ℝ)..1, (legendreR n).eval x * x ^ m = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro mn
    set P := legendreR n with hP
    set F : ℝ[X] := (X - X ^ 2) * (derivative P * X ^ m - C (m : ℝ) * X ^ (m - 1) * P) with hF
    have dF : derivative F = -(C ((n : ℝ) * (n + 1) - m * (m + 1)) * (P * X ^ m)) -
        C ((m : ℝ) ^ 2) * (P * X ^ (m - 1)) := by
      have o := legendreR_ode n
      rw [← hP] at o
      have two : (C 2 : ℝ[X]) = 2 := rfl
      rcases Nat.eq_zero_or_pos m with h | h
      · rw [hF, h]
        simp only [Nat.cast_zero, map_zero, zero_mul, sub_zero, pow_zero, mul_one, zero_add, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        rw [derivative_mul, derivative_sub, derivative_X, derivative_X_sq, two]
        linear_combination o
      obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      have e : F = (X - X ^ 2) * derivative P * X ^ (j + 1) - C ((j : ℝ) + 1) * (X ^ (j + 1) - X ^ (j + 2)) * P := by
        rw [hF, Nat.add_sub_cancel, Nat.cast_add_one]; ring
      have d1 : derivative ((X - X ^ 2) * derivative P) = -(C ((n : ℝ) * (n + 1)) * P) := by
        rw [derivative_mul, derivative_sub, derivative_X, derivative_X_sq, two]
        linear_combination o
      rw [e, derivative_sub, derivative_mul, d1, derivative_mul, derivative_C_mul, derivative_sub,
        derivative_X_pow, derivative_X_pow, Nat.add_sub_cancel,
        show j + 2 - 1 = j + 1 by omega]
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, map_add, map_sub, map_mul, map_pow, map_one,
        map_natCast, two]
      ring
    have int : ∀ Q : ℝ[X], IntervalIntegrable (fun x => Q.eval x) MeasureTheory.volume 0 1 :=
      fun Q => Q.continuous.intervalIntegrable _ _
    have zero : ∫ x in (0 : ℝ)..1, (derivative F).eval x = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => F.hasDerivAt x) (int _)]
      simp [hF]
    rw [dF] at zero
    simp only [eval_sub, eval_neg, eval_mul, eval_C, eval_pow, eval_X] at zero
    have c1 : IntervalIntegrable (fun x => -(((n : ℝ) * (n + 1) - m * (m + 1)) * (P.eval x * x ^ m)))
        MeasureTheory.volume 0 1 := by
      exact (by fun_prop : Continuous fun x : ℝ => -(((n : ℝ) * (n + 1) - m * (m + 1)) * (P.eval x * x ^ m))).intervalIntegrable _ _
    have c2 : IntervalIntegrable (fun x => (m : ℝ) ^ 2 * (P.eval x * x ^ (m - 1))) MeasureTheory.volume 0 1 :=
      (by fun_prop : Continuous fun x : ℝ => (m : ℝ) ^ 2 * (P.eval x * x ^ (m - 1))).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub c1 c2, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at zero
    have second : (m : ℝ) ^ 2 * ∫ x in (0 : ℝ)..1, P.eval x * x ^ (m - 1) = 0 := by
      rcases Nat.eq_zero_or_pos m with h | h
      · simp [h]
      · rw [ih (m - 1) (by omega) (by omega), mul_zero]
    rw [second, sub_zero, neg_eq_zero] at zero
    refine (mul_eq_zero.1 zero).resolve_left (ne_of_gt ?_)
    have : (m : ℝ) + 1 ≤ n := by exact_mod_cast mn
    have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have : (m : ℝ) * (m + 1) < n * (n + 1) := by
      exact mul_lt_mul'' (by linarith) (by linarith) m0 (by linarith)
    linarith

private lemma legendreR_orth (n : ℕ) (Q : ℝ[X]) (hQ : Q.natDegree < n) :
    ∫ x in (0 : ℝ)..1, (legendreR n).eval x * Q.eval x = 0 := by
  have e : ∀ x : ℝ, (legendreR n).eval x * Q.eval x =
      ∑ k ∈ Finset.range n, Q.coeff k * ((legendreR n).eval x * x ^ k) := fun x => by
    rw [eval_eq_sum_range' hQ x, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [e]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_eq_zero fun k hk => ?_
    rw [intervalIntegral.integral_const_mul, legendreR_orth_pow n k (Finset.mem_range.1 hk), mul_zero]
  · intro k _
    exact (by fun_prop : Continuous fun x : ℝ => Q.coeff k * ((legendreR n).eval x * x ^ k)).intervalIntegrable _ _

/-- The nodes of a Gauss rule are roots of the Legendre polynomial. -/
lemma gauss_node_root {N : ℕ} {y c : Fin N → ℝ} (g : GaussRule01 N y c) (i : Fin N) :
    (legendreR N).eval (y i) = 0 := by
  have N0 : 0 < N := i.pos
  set P := legendreR N with hP
  set w : ℝ[X] := ∏ j, (X - C (y j)) with hw
  have wdeg : w.natDegree = N := by
    rw [hw, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, Fintype.card_fin]
  have wmonic : w.Monic := monic_prod_X_sub_C _ _
  have wroot : ∀ j, w.eval (y j) = 0 := fun j => by
    rw [hw, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  have Pdeg : P.natDegree = N := legendreR_natDegree N
  have P0 : P ≠ 0 := fun h => by rw [h, natDegree_zero] at Pdeg; omega
  set k := P.leadingCoeff with hk
  have k0 : k ≠ 0 := leadingCoeff_ne_zero.2 P0
  set D : ℝ[X] := P - C k * w with hD
  have Ddeg : D.natDegree < N := by
    by_cases D0 : D = 0
    · rw [D0, natDegree_zero]; exact N0
    have d : D.degree < P.degree := by
      refine degree_sub_lt_left ?_ P0 ?_
      · rw [degree_C_mul k0, degree_eq_natDegree P0, degree_eq_natDegree wmonic.ne_zero, Pdeg, wdeg]
      · rw [leadingCoeff_mul, leadingCoeff_C, wmonic.leadingCoeff, mul_one]
    rw [degree_eq_natDegree D0, degree_eq_natDegree P0, Pdeg] at d
    exact_mod_cast d
  have PD := legendreR_orth N D Ddeg
  rw [← hP] at PD
  have wD : ∫ x in (0 : ℝ)..1, (w * D).eval x = 0 := by
    rw [g.rule (w * D) (natDegree_mul_le.trans (by omega))]
    exact Finset.sum_eq_zero fun j _ => by rw [eval_mul, wroot, zero_mul, mul_zero]
  have DD : ∫ x in (0 : ℝ)..1, D.eval x ^ 2 = 0 := by
    have e : ∀ x : ℝ, D.eval x ^ 2 = P.eval x * D.eval x - k * (w * D).eval x := fun x => by
      have : D.eval x = P.eval x - k * w.eval x := by rw [hD, eval_sub, eval_mul, eval_C]
      rw [eval_mul, sq]
      linear_combination (D.eval x) * this
    simp only [e]
    rw [intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun x : ℝ => P.eval x * D.eval x).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun x : ℝ => k * (w * D).eval x).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, PD, wD, mul_zero, sub_zero]
  have vanish : ∀ x ∈ Set.Icc (0 : ℝ) 1, D.eval x = 0 := by
    intro x hx
    by_contra h
    have pos := intervalIntegral.integral_pos (f := fun t => D.eval t ^ 2) (a := 0) (b := 1) one_pos
      (by fun_prop : Continuous fun t : ℝ => D.eval t ^ 2).continuousOn (fun t _ => sq_nonneg _)
      ⟨x, hx, lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 h).symm⟩
    rw [DD] at pos
    exact lt_irrefl _ pos
  have D0 : D = 0 :=
    eq_zero_of_infinite_isRoot D ((Set.Icc_infinite (show (0 : ℝ) < 1 by norm_num)).mono vanish)
  have : P = C k * w := sub_eq_zero.1 (hD.symm.trans D0)
  rw [this, eval_mul, wroot, mul_zero]

/-- The nodes of a Gauss rule with `N` nodes are at least `1 / (N (N + 1))` away from `0` and from `1`. -/
theorem gauss_node_ends {N : ℕ} {y c : Fin N → ℝ} (g : GaussRule01 N y c) (i : Fin N) :
    1 ≤ (N : ℝ) * (N + 1) * y i ∧ 1 ≤ (N : ℝ) * (N + 1) * (1 - y i) :=
  legendreR_root_ends N (g.mem i).1.le (g.mem i).2.le (gauss_node_root g i)

end Common.Lengths
