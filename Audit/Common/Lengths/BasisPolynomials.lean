import Audit.holds.fields
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Polynomials on `[-1, 1]`: derivatives, orthogonality, sizes

Page: `Common/Lengths.md`, section 4, "Basis functions" and "Derivatives".

* The page uses Markov's inequality, which Mathlib does not have. Here: the inequality for the outside of the
  interval (Mathlib, Chebyshev), moved to a part of the interval. A derivative of order `k` of a polynomial of degree
  `≤ n` gets the factor `cheb n k` (for `n = 48`: 1, 4608, 7074816, 6508830720).
* The Jacobi polynomials with two equal parameters are orthogonal, and Christoffel's bound for the size of a
  polynomial by the integral of its square.
-/

open Polynomial Set Finset
open holds.fields (jacobi bubble basis vertex vertex_rows bubble_norm legP)

namespace Common.Lengths.Basis

/-! ### Derivatives of bounded polynomials -/

lemma iterate_derivative_affine (P : ℝ[X]) (a b : ℝ) (k : ℕ) :
    derivative^[k] (P.comp (C a * X + C b)) = C (a ^ k) * (derivative^[k] P).comp (C a * X + C b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : derivative (C a * X + C b) = C a := by
      rw [derivative_add, derivative_C_mul, derivative_X, derivative_C, mul_one, add_zero]
    rw [Function.iterate_succ_apply', ih, derivative_C_mul, derivative_comp, Function.iterate_succ_apply', e,
      pow_succ, C_mul]
    ring

/-- At the point 1 the derivatives of a bounded polynomial are at most those of Chebyshev. -/
private lemma end_bound {n k : ℕ} {P : ℝ[X]} {M : ℝ} (M0 : 0 < M) (hP : P.natDegree ≤ n)
    (hM : ∀ x ∈ Icc (-1 : ℝ) 1, |P.eval x| ≤ M) :
    |(derivative^[k] P).eval 1| ≤ M * (derivative^[k] (Chebyshev.T ℝ n)).eval 1 := by
  have one : ∀ Q : ℝ[X], Q.natDegree ≤ n → (∀ x ∈ Icc (-1 : ℝ) 1, |Q.eval x| ≤ M) →
      (derivative^[k] Q).eval 1 ≤ M * (derivative^[k] (Chebyshev.T ℝ n)).eval 1 := by
    intro Q hQ hb
    have h := Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one (n := n) (k := k) (x := 1)
      (P := C M⁻¹ * Q) le_rfl
      (natDegree_le_iff_degree_le.1 ((natDegree_C_mul_le _ _).trans hQ))
      (fun x hx => by
        rw [eval_mul, eval_C, abs_mul, abs_inv, abs_of_pos M0, inv_mul_le_iff₀ M0, mul_one]
        exact hb x hx)
    rwa [iterate_derivative_C_mul, eval_mul, eval_C, inv_mul_le_iff₀ M0] at h
  rw [abs_le]
  refine ⟨?_, one P hP hM⟩
  have h := one (-P) (by rwa [natDegree_neg]) (fun x hx => by rw [eval_neg, abs_neg]; exact hM x hx)
  rw [iterate_derivative_neg, eval_neg] at h
  linarith

/-- The factor for the derivative of order `k` of a polynomial of degree at most `n`. -/
noncomputable def cheb (n k : ℕ) : ℝ := 2 ^ k * (derivative^[k] (Chebyshev.T ℝ n)).eval 1

private lemma inner_bound {n k : ℕ} {P : ℝ[X]} {M : ℝ} (M0 : 0 < M) (hP : P.natDegree ≤ n)
    (hM : ∀ x ∈ Icc (-1 : ℝ) 1, |P.eval x| ≤ M) {y : ℝ} (y0 : 0 ≤ y) (y1 : y ≤ 1) :
    |(derivative^[k] P).eval y| ≤ M * cheb n k := by
  set s : ℝ := (y + 1) / 2 with hs
  have s0 : 0 < s := by rw [hs]; linarith
  set Q := P.comp (C s * X + C (s - 1)) with hQ
  have deg : Q.natDegree ≤ n := by
    have h1 : (C s * X + C (s - 1) : ℝ[X]).natDegree ≤ 1 := natDegree_linear_le
    exact natDegree_comp_le.trans (by nlinarith [Nat.mul_le_mul hP h1])
  have bd : ∀ x ∈ Icc (-1 : ℝ) 1, |Q.eval x| ≤ M := by
    intro x hx
    rw [hQ, eval_comp]
    refine hM _ ?_
    simp only [eval_add, eval_mul, eval_C, eval_X]
    have s1 : s ≤ 1 := by rw [hs]; linarith
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left hx.1 s0.le, hs]
    · nlinarith [mul_le_mul_of_nonneg_left hx.2 s0.le, hs]
  have h := end_bound (k := k) M0 deg bd
  have e : s * 1 + (s - 1) = y := by rw [hs]; ring
  rw [hQ, iterate_derivative_affine, eval_mul, eval_C, eval_comp, eval_add, eval_mul, eval_C, eval_X, eval_C, e,
    abs_mul, abs_of_nonneg (pow_nonneg s0.le k)] at h
  have half : (1 / 2 : ℝ) ^ k ≤ s ^ k := pow_le_pow_left₀ (by norm_num) (by rw [hs]; linarith) k
  have h2 := (mul_le_mul_of_nonneg_right half (abs_nonneg ((derivative^[k] P).eval y))).trans h
  have two : (2 : ℝ) ^ k * (1 / 2) ^ k = 1 := by rw [← mul_pow]; norm_num
  have h3 := mul_le_mul_of_nonneg_left h2 (pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) k)
  rw [← mul_assoc, two, one_mul] at h3
  refine h3.trans (le_of_eq ?_)
  unfold cheb; ring

/-- A polynomial of degree at most `n` with values of modulus at most `M` on `[-1, 1]`. -/
theorem derivative_bound {n k : ℕ} {P : ℝ[X]} {M : ℝ} (hP : P.natDegree ≤ n)
    (hM : ∀ x ∈ Icc (-1 : ℝ) 1, |P.eval x| ≤ M) {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) :
    |(derivative^[k] P).eval y| ≤ M * cheb n k := by
  have M0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨by norm_num, by norm_num⟩)
  rcases M0.eq_or_lt with M0 | M0
  · have z : P = 0 := by
      refine eq_zero_of_infinite_isRoot P ((Icc_infinite (show (-1 : ℝ) < 1 by norm_num)).mono fun x hx => ?_)
      have := hM x hx
      rw [← M0] at this
      exact abs_nonpos_iff.1 this
    rw [z, iterate_derivative_zero, eval_zero, abs_zero, ← M0, zero_mul]
  rcases le_total 0 y with h | h
  · exact inner_bound M0 hP hM h hy.2
  have e : (C (-1) * X + C 0 : ℝ[X]) = -X := by simp
  have r := inner_bound (n := n) (k := k) (P := P.comp (C (-1) * X + C 0)) M0
    (natDegree_comp_le.trans (by rw [e, natDegree_neg, natDegree_X, mul_one]; exact hP))
    (fun x hx => by
      rw [eval_comp, e, eval_neg, eval_X]
      exact hM _ ⟨by linarith [hx.2], by linarith [hx.1]⟩)
    (y := -y) (by linarith) (by linarith [hy.1])
  rw [iterate_derivative_affine, eval_mul, eval_C, eval_comp, e, eval_neg, eval_X, neg_neg, abs_mul, abs_pow,
    abs_neg, abs_one, one_pow, one_mul] at r
  exact r

/-- The factors for degree `n`, written without the degree as a number: the kernel must never compute `T 48`. -/
lemma cheb_values (n : ℕ) : cheb n 0 = 1 ∧ cheb n 1 = 2 * (n : ℝ) ^ 2 ∧
    cheb n 2 = 4 * ((n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1)) / 3 ∧
    cheb n 3 = 8 * ((n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1) * ((n : ℝ) ^ 2 - 4)) / 15 := by
  have h := fun k => Chebyshev.iterate_derivative_T_eval_one (R := ℝ) (n : ℤ) k
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  simp only [prod_range_succ, prod_range_zero] at h1 h2 h3
  push_cast at h1 h2 h3
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [cheb, pow_zero, one_mul, Function.iterate_zero_apply, Chebyshev.T_eval_one]
  · unfold cheb; linear_combination (2 : ℝ) * h1
  · unfold cheb; linear_combination (4 / 3 : ℝ) * h2
  · unfold cheb; linear_combination (8 / 15 : ℝ) * h3

/-- The factors for degree 48: 1, 4608, 7074816, 6508830720. Markov has 1, 2304, 1768704, 813603840. -/
lemma cheb48 : cheb 48 0 = 1 ∧ cheb 48 1 = 4608 ∧ cheb 48 2 = 7074816 ∧ cheb 48 3 = 6508830720 := by
  obtain ⟨h0, h1, h2, h3⟩ := cheb_values 48
  exact ⟨h0, h1.trans (by norm_num), h2.trans (by norm_num), h3.trans (by norm_num)⟩

/-- The factors for degree 6, the degree of `x^e0 (1 - x²)^e1`. -/
lemma cheb6 : cheb 6 0 = 1 ∧ cheb 6 1 = 72 ∧ cheb 6 2 = 1680 ∧ cheb 6 3 = 21504 := by
  obtain ⟨h0, h1, h2, h3⟩ := cheb_values 6
  exact ⟨h0, h1.trans (by norm_num), h2.trans (by norm_num), h3.trans (by norm_num)⟩

/-! ### The Jacobi polynomials with two equal parameters are orthogonal -/

/-- The integral over `[-1, 1]`. -/
noncomputable def I (p : ℝ[X]) : ℝ := ∫ x in (-1 : ℝ)..1, p.eval x

lemma I_add (p q : ℝ[X]) : I (p + q) = I p + I q := by
  simp only [I, eval_add]
  exact intervalIntegral.integral_add (p.continuous.intervalIntegrable _ _) (q.continuous.intervalIntegrable _ _)

lemma I_C_mul (c : ℝ) (p : ℝ[X]) : I (C c * p) = c * I p := by
  simp only [I, eval_mul, eval_C, intervalIntegral.integral_const_mul]

lemma I_sum {ι : Type*} (s : Finset ι) (p : ι → ℝ[X]) : I (∑ i ∈ s, p i) = ∑ i ∈ s, I (p i) := by
  simp only [I, eval_finsetSum]
  exact intervalIntegral.integral_finsetSum fun i _ => (p i).continuous.intervalIntegrable _ _

private lemma I_derivative (p : ℝ[X]) : I (derivative p) = p.eval 1 - p.eval (-1) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => p.hasDerivAt x)
    ((derivative p).continuous.intervalIntegrable _ _)

/-- `1 - x²`. -/
noncomputable def w : ℝ[X] := 1 - X ^ 2

private lemma parts_one {n m : ℕ} (hm : m < n) (q : ℝ[X]) :
    I (derivative^[m + 1] (w ^ n) * q) = -I (derivative^[m] (w ^ n) * derivative q) := by
  have zero : ∀ x : ℝ, w.eval x = 0 → (derivative^[m] (w ^ n)).eval x = 0 := by
    intro x hx
    obtain ⟨g, hg⟩ := pow_sub_dvd_iterate_derivative_pow w n m
    rw [hg, eval_mul, eval_pow, hx, zero_pow (by omega), zero_mul]
  have h := I_derivative (derivative^[m] (w ^ n) * q)
  rw [derivative_mul, I_add, ← Function.iterate_succ_apply' derivative, eval_mul, eval_mul,
    zero 1 (by simp [w]), zero (-1) (by simp [w])] at h
  simp only [zero_mul, sub_self] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma parts {n k : ℕ} (hk : k ≤ n) (q : ℝ[X]) :
    I (derivative^[k] (w ^ n) * q) = (-1) ^ k * I (w ^ n * derivative^[k] q) := by
  induction k generalizing q with
  | zero => simp
  | succ k ih =>
    rw [parts_one (by omega), ih (by omega), ← Function.iterate_succ_apply derivative, pow_succ]
    ring

/-- Rodrigues: the sum of `jacobi` is the `k`-th derivative of `(1 - x²)^(k+a)`. -/
lemma rodrigues (a k : ℕ) :
    derivative^[k] (w ^ (k + a)) = C ((-1 : ℝ) ^ k * 2 ^ k * k.factorial) * (w ^ a * jacobi a k) := by
  set n := k + a with hn
  have e1 : w ^ n = C ((-1) ^ n) * ((X - C 1) ^ n * (X - C (-1)) ^ n) := by
    have : w = -((X - C 1) * (X - C (-1))) := by simp only [w, map_neg, map_one]; ring
    rw [this, neg_pow, mul_pow, map_pow, map_neg, map_one]
  set S : ℝ[X] := ∑ i ∈ range (k + 1),
    C ((n.choose i : ℝ) * (n.choose (k - i) : ℝ)) * (X + 1) ^ i * (X - 1) ^ (k - i) with hS
  have d : derivative^[k] ((X - C 1) ^ n * (X - C (-1)) ^ n : ℝ[X]) =
      (k.factorial : ℝ[X]) * ((X - 1) ^ a * (X + 1) ^ a) * S := by
    have flipped : S = ∑ j ∈ range (k + 1),
        C ((n.choose (k - j) : ℝ) * (n.choose j : ℝ)) * (X + 1) ^ (k - j) * (X - 1) ^ j := by
      rw [hS, ← sum_range_reflect]
      refine sum_congr rfl fun j hj => ?_
      have : j ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hj)
      rw [show k + 1 - 1 - j = k - j by omega, show k - (k - j) = j by omega]
    rw [iterate_derivative_mul, flipped, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have jk : j ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hj)
    rw [iterate_derivative_X_sub_pow, iterate_derivative_X_sub_pow, show n - (k - j) = a + j by omega,
      show n - j = a + (k - j) by omega]
    have nat : k.choose j * n.descFactorial (k - j) * n.descFactorial j =
        k.factorial * n.choose (k - j) * n.choose j := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
        ← Nat.choose_mul_factorial_mul_factorial jk]
      ring
    have cast := congrArg (fun t : ℕ => (t : ℝ[X])) nat
    push_cast at cast
    have x1 : (X - C (-1) : ℝ[X]) = X + 1 := by simp
    have x2 : (X - C 1 : ℝ[X]) = X - 1 := by simp
    have m : (C ((n.choose (k - j) : ℝ) * (n.choose j : ℝ)) : ℝ[X]) =
        (n.choose (k - j) : ℝ[X]) * (n.choose j : ℝ[X]) := by
      rw [map_mul, map_natCast, map_natCast]
    simp only [nsmul_eq_mul, x1, x2, m, pow_add]
    linear_combination ((X - 1) ^ a * (X - 1) ^ j * ((X + 1) ^ a * (X + 1) ^ (k - j)) : ℝ[X]) * cast
  have wa : w ^ a = C ((-1) ^ a) * ((X - 1) ^ a * (X + 1) ^ a) := by
    have : w = -((X - 1) * (X + 1)) := by simp only [w]; ring
    rw [this, neg_pow, mul_pow, map_pow, map_neg, map_one]
  have J : jacobi a k = C (1 / 2 ^ k) * S := rfl
  have c : (C ((-1) ^ n) : ℝ[X]) * (k.factorial : ℝ[X]) =
      C ((-1 : ℝ) ^ k * 2 ^ k * k.factorial) * C ((-1) ^ a) * C (1 / 2 ^ k) := by
    rw [← map_natCast (C : ℝ →+* ℝ[X]) k.factorial, ← map_mul, ← map_mul, ← map_mul]
    congr 1
    rw [hn, pow_add]
    field_simp
  rw [e1, iterate_derivative_C_mul, d, wa, J]
  linear_combination ((X - 1) ^ a * (X + 1) ^ a * S : ℝ[X]) * c

private lemma jacobi_coeff (a k : ℕ) : (jacobi a k).coeff k = ((2 * (k + a)).choose k : ℝ) / 2 ^ k := by
  have one : ∀ i ∈ range (k + 1), (C (((k + a).choose i : ℝ) * ((k + a).choose (k - i) : ℝ)) * (X + 1) ^ i *
      (X - 1) ^ (k - i) : ℝ[X]).coeff k = ((k + a).choose i : ℝ) * ((k + a).choose (k - i) : ℝ) := by
    intro i hi
    have ik : i ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hi)
    have x1 : (X + 1 : ℝ[X]) = X + C 1 := by simp
    have x2 : (X - 1 : ℝ[X]) = X - C 1 := by simp
    have mon : Monic ((X + 1) ^ i * (X - 1) ^ (k - i) : ℝ[X]) := by
      rw [x1, x2]; exact ((monic_X_add_C 1).pow _).mul ((monic_X_sub_C 1).pow _)
    have deg : ((X + 1) ^ i * (X - 1) ^ (k - i) : ℝ[X]).natDegree = k := by
      rw [x1, x2, ((monic_X_add_C (1 : ℝ)).pow _).natDegree_mul ((monic_X_sub_C (1 : ℝ)).pow _),
        natDegree_pow, natDegree_pow, natDegree_X_add_C, natDegree_X_sub_C]
      omega
    have top := mon.coeff_natDegree
    rw [deg] at top
    rw [mul_assoc, coeff_C_mul, top, mul_one]
  have van : ∑ i ∈ range (k + 1), (k + a).choose i * (k + a).choose (k - i) = (2 * (k + a)).choose k := by
    rw [two_mul, Nat.add_choose_eq,
      Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (k + a).choose i * (k + a).choose j)]
  rw [jacobi, coeff_C_mul, finsetSum_coeff, sum_congr rfl one, ← van]
  push_cast
  ring

private lemma iterate_top {p : ℝ[X]} {k : ℕ} (h : p.natDegree ≤ k) :
    derivative^[k] p = C (k.factorial * p.coeff k) := by
  ext m
  rw [coeff_iterate_derivative, coeff_C]
  split_ifs with hm
  · subst hm
    rw [zero_add, Nat.descFactorial_self, nsmul_eq_mul]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), smul_zero]

private lemma I_w_pow (n : ℕ) : I (w ^ n) = 2 ^ (2 * n + 1) * (n.factorial : ℝ) ^ 2 / (2 * n + 1).factorial := by
  induction n with
  | zero =>
    have : ∫ _ in (-1 : ℝ)..1, (1 : ℝ) = 2 := by rw [intervalIntegral.integral_const]; norm_num
    simpa [I] using this
  | succ n ih =>
    have d : derivative (X * w ^ (n + 1)) = C (2 * n + 3 : ℝ) * w ^ (n + 1) + C (-(2 * n + 2) : ℝ) * w ^ n := by
      have dw : derivative w = -(2 * X) := by
        simp only [w, derivative_sub, derivative_one, derivative_X_pow, zero_sub]
        push_cast
        rw [map_ofNat]; ring
      rw [derivative_mul, derivative_X, derivative_pow_succ, dw]
      simp only [map_add, map_neg, map_mul, map_natCast, map_ofNat, map_one, pow_succ, w]
      ring
    have h := I_derivative (X * w ^ (n + 1))
    have z : ∀ x : ℝ, x ^ 2 = 1 → (X * w ^ (n + 1)).eval x = 0 := by
      intro x hx
      simp [w, hx]
    rw [d, I_add, I_C_mul, I_C_mul, ih, z 1 (by norm_num), z (-1) (by norm_num), sub_self] at h
    have e : I (w ^ (n + 1)) = (2 * n + 2) / (2 * n + 3) *
        (2 ^ (2 * n + 1) * (n.factorial : ℝ) ^ 2 / (2 * n + 1).factorial) := by
      have n3 : (2 * n + 3 : ℝ) ≠ 0 := by positivity
      rw [div_mul_eq_mul_div, eq_div_iff n3]
      linear_combination h
    have f1 : (2 * (n + 1) + 1).factorial = (2 * n + 3) * ((2 * n + 2) * (2 * n + 1).factorial) := by
      rw [show 2 * (n + 1) + 1 = (2 * n + 2) + 1 by ring, Nat.factorial_succ,
        show 2 * n + 2 = (2 * n + 1) + 1 by ring, Nat.factorial_succ]
    have p1 : (2 : ℝ) ^ (2 * (n + 1) + 1) = 4 * 2 ^ (2 * n + 1) := by
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring, pow_add]; ring
    rw [e, f1, p1, Nat.factorial_succ n]
    have nz : ((2 * n + 1).factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-- The norm square of `jacobi a k` for the weight `(1 - x²)^a`. -/
noncomputable def hk (a k : ℕ) : ℝ :=
  2 ^ (2 * a + 1) * (k + a).factorial * (k + a).factorial /
    ((2 * k + 2 * a + 1) * k.factorial * (k + 2 * a).factorial)

private lemma inner_le (a : ℕ) {j k : ℕ} (h : j ≤ k) :
    I (w ^ a * jacobi a j * jacobi a k) = if j = k then hk a k else 0 := by
  set c : ℝ := (-1) ^ k * 2 ^ k * k.factorial with hc
  have c0 : c ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))) (by positivity)
  have deg : (jacobi a j).natDegree ≤ k := (holds.fields.jacobi_natDegree a j).trans h
  have lhs : I (derivative^[k] (w ^ (k + a)) * jacobi a j) = c * I (w ^ a * jacobi a j * jacobi a k) := by
    rw [rodrigues a k, ← hc, ← I_C_mul]
    congr 1; ring
  rw [parts (by omega), iterate_top deg] at lhs
  rw [mul_comm (w ^ (k + a)), I_C_mul, I_w_pow] at lhs
  split_ifs with jk
  · subst jk
    rw [jacobi_coeff] at lhs
    refine mul_left_cancel₀ c0 (lhs.symm.trans ?_)
    have ch : ((2 * (j + a)).choose j : ℝ) = (2 * (j + a)).factorial / (j.factorial * (j + 2 * a).factorial) := by
      rw [Nat.cast_choose ℝ (by omega : j ≤ 2 * (j + a)), show 2 * (j + a) - j = j + 2 * a by omega]
    have f1 : (2 * (j + a) + 1).factorial = (2 * j + 2 * a + 1) * (2 * (j + a)).factorial := by
      rw [Nat.factorial_succ]; ring
    have p1 : (2 : ℝ) ^ (2 * (j + a) + 1) = 2 ^ j * 2 ^ j * 2 ^ (2 * a + 1) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [ch, f1, p1, hc, hk]
    have nz : ((2 * (j + a)).factorial : ℝ) ≠ 0 := by positivity
    have nz1 : (j.factorial : ℝ) ≠ 0 := by positivity
    have nz2 : ((j + 2 * a).factorial : ℝ) ≠ 0 := by positivity
    have n3 : (2 * j + 2 * a + 1 : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  · have z : (jacobi a j).coeff k = 0 :=
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (holds.fields.jacobi_natDegree a j) (by omega))
    rw [z, mul_zero, zero_mul, mul_zero] at lhs
    exact (mul_eq_zero.1 lhs.symm).resolve_left c0

/-- The Jacobi polynomials are orthogonal, with the norm of `_normaliser`. -/
theorem jacobi_inner (a j k : ℕ) : I (w ^ a * jacobi a j * jacobi a k) = if j = k then hk a k else 0 := by
  rcases le_total j k with h | h
  · exact inner_le a h
  rw [mul_right_comm, inner_le a h]
  by_cases e : j = k
  · rw [if_pos e, if_pos e.symm, e]
  · rw [if_neg e, if_neg (Ne.symm e)]

/-! ### Christoffel's bound, by the Legendre polynomials -/

private lemma legP_eq (n : ℕ) : legP n = jacobi 0 n := by
  set l : ℝ[X] := C (-(1 / 2)) * X + C (1 / 2) with hl
  have el : (C (1 / 2 : ℝ) * (1 - X)) = l := by rw [hl, map_neg]; ring
  set p : ℝ[X] := X ^ n * (1 - X) ^ n with hp
  have rod : (n.factorial : ℝ[X]) * (shiftedLegendre n).map (Int.castRingHom ℝ) = derivative^[n] p := by
    have h := congrArg (Polynomial.map (Int.castRingHom ℝ)) (factorial_mul_shiftedLegendre_eq n)
    rw [Polynomial.map_mul, Polynomial.map_natCast, ← iterate_derivative_map, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one, map_X] at h
    exact h
  have pl : p.comp l = C ((1 / 4) ^ n) * w ^ n := by
    have : l * (1 - l) = C (1 / 4) * w := by
      have h2 : (C (1 / 2) : ℝ[X]) * C (1 / 2) = C (1 / 4) := by rw [← map_mul]; norm_num
      have h1 : (1 : ℝ[X]) = 2 * C (1 / 2) := by
        rw [← map_ofNat (C : ℝ →+* ℝ[X]) 2, ← map_mul]; norm_num
      rw [← el]
      simp only [w]
      rw [← h2]
      linear_combination (C (1 / 2 : ℝ) * (1 - X) : ℝ[X]) * h1
    rw [hp, mul_comp, pow_comp, pow_comp, X_comp, sub_comp, one_comp, X_comp, ← mul_pow, this, mul_pow, map_pow]
  have chain := iterate_derivative_affine p (-(1 / 2)) (1 / 2) n
  rw [← hl, pl, iterate_derivative_C_mul] at chain
  have r0 := rodrigues 0 n
  rw [add_zero, pow_zero, one_mul] at r0
  rw [r0] at chain
  have q : (derivative^[n] p).comp l = (n.factorial : ℝ[X]) * jacobi 0 n := by
    have s0 : ((-(1 / 2)) ^ n : ℝ) ≠ 0 := pow_ne_zero _ (by norm_num)
    have s : ((1 / 4) ^ n : ℝ) * ((-1) ^ n * 2 ^ n * n.factorial) = (-(1 / 2)) ^ n * n.factorial := by
      rw [← mul_assoc, ← mul_pow, ← mul_pow]; norm_num
    rw [← mul_assoc, ← map_mul, s, map_mul, map_natCast, mul_assoc] at chain
    exact (mul_left_cancel₀ (C_ne_zero.2 s0) chain).symm
  have fin : (n.factorial : ℝ[X]) * legP n = (n.factorial : ℝ[X]) * jacobi 0 n := by
    rw [← q, ← rod, mul_comp, natCast_comp, holds.fields.legP_comp, el]
  exact mul_left_cancel₀ (by exact_mod_cast n.factorial_ne_zero) fin

private lemma abs_legP_le (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : |(legP n).eval x| ≤ 1 := by
  rw [holds.fields.legP_eval]
  refine (holds.fields.abs_legendre_le x n).trans (le_of_eq ?_)
  rw [holds.fields.TA_eq, max_eq_right (abs_le.2 hx), Chebyshev.T_eval_one]

private lemma legP_inner (j k : ℕ) : I (legP j * legP k) = if j = k then (2 / (2 * k + 1) : ℝ) else 0 := by
  have h := jacobi_inner 0 j k
  rw [pow_zero, one_mul] at h
  rw [legP_eq, legP_eq, h]
  have e : hk 0 k = (2 / (2 * k + 1) : ℝ) := by
    have nz : (k.factorial : ℝ) ≠ 0 := by positivity
    simp only [hk]
    push_cast
    simp only [mul_zero, add_zero, pow_one]
    field_simp
  rw [e]

private lemma sum_odd (m : ℕ) : ∑ j ∈ range m, ((2 * j + 1 : ℝ) / 2) = (m : ℝ) ^ 2 / 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

/-- `Q(y)² ≤ (n+1)²/2 · ∫ Q²` for a polynomial of degree at most `n` and `y` in `[-1, 1]`. -/
theorem christoffel {Q : ℝ[X]} {n : ℕ} (hQ : Q.natDegree ≤ n) {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) :
    Q.eval y ^ 2 ≤ ((n : ℝ) + 1) ^ 2 / 2 * I (Q * Q) := by
  set c := (holds.fields.reduce (n + 1) Q).2 with hc
  have ex : Q = ∑ k ∈ range (n + 1), C (c k) * legP k := by
    have h := holds.fields.reduce_sum (n + 1) Q
    rw [holds.fields.reduce_zero (n + 1) Q
      (lt_of_le_of_lt (natDegree_le_iff_degree_le.1 hQ) (by exact_mod_cast Nat.lt_succ_self n)), zero_add] at h
    exact h
  have sq : I (Q * Q) = ∑ k ∈ range (n + 1), c k ^ 2 * (2 / (2 * k + 1)) := by
    conv_lhs => rw [ex]
    rw [sum_mul_sum, I_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [I_sum]
    have t : ∀ k, I (C (c j) * legP j * (C (c k) * legP k)) =
        if j = k then c j * c k * (2 / (2 * k + 1) : ℝ) else 0 := by
      intro k
      rw [show C (c j) * legP j * (C (c k) * legP k) = C (c j * c k) * (legP j * legP k) by rw [map_mul]; ring,
        I_C_mul, legP_inner]
      split_ifs <;> simp
    rw [sum_congr rfl fun k _ => t k, sum_ite_eq, if_pos hj]
    ring
  have val : Q.eval y = ∑ k ∈ range (n + 1), c k * (legP k).eval y := by
    conv_lhs => rw [ex]
    simp only [eval_finsetSum, eval_mul, eval_C]
  have cs := sum_sq_le_sum_mul_sum_of_sq_le_mul (range (n + 1))
    (r := fun k => c k * (legP k).eval y) (f := fun k : ℕ => c k ^ 2 * (2 / (2 * k + 1)))
    (g := fun k : ℕ => (legP k).eval y ^ 2 * ((2 * k + 1) / 2))
    (fun _ _ => by positivity) (fun _ _ => by positivity)
    (fun k _ => le_of_eq (by have : (2 * k + 1 : ℝ) ≠ 0 := by positivity
                             field_simp))
  rw [← val, ← sq] at cs
  have g : ∑ k ∈ range (n + 1), (legP k).eval y ^ 2 * ((2 * k + 1 : ℝ) / 2) ≤ ((n : ℝ) + 1) ^ 2 / 2 := by
    refine (sum_le_sum fun k _ => ?_).trans (le_of_eq (by rw [sum_odd]; push_cast; ring))
    have b := abs_le.1 (abs_legP_le k hy)
    have : (legP k).eval y ^ 2 ≤ 1 := by nlinarith [b.1, b.2]
    exact (mul_le_mul_of_nonneg_right this (by positivity)).trans (le_of_eq (one_mul _))
  have I0 : 0 ≤ I (Q * Q) := by rw [sq]; exact sum_nonneg fun _ _ => by positivity
  exact cs.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right g I0)

end Common.Lengths.Basis
