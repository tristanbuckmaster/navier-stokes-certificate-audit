import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

/-!
# `Common/CellForm.md`, step 1 (e): the orthonormal polynomials on `[r₁, r₂]`

The weight is 1. The orthonormal system is built here (`legendre`, by Rodrigues' formula), so the
statements about "every orthonormal system" are not empty. `ip_X_mul`, `ip_X_mul_sq` give the
coefficient `√c(i)`; `natDegree_X_mul_outside` and `ip_sq_le` are for amount 4.
-/

namespace Common.CellForm

open Polynomial Finset MeasureTheory
open scoped Nat

noncomputable section

/-! ## (e) the orthonormal polynomials -/

/-- `(p, q) = ∫_{r₁}^{r₂} p q dr`, the weight 1. -/
def ip (r₁ r₂ : ℝ) (p q : ℝ[X]) : ℝ := ∫ x in r₁..r₂, p.eval x * q.eval x

/-- An orthonormal system on `[r₁, r₂]`: the polynomial number `i` has degree `i`. -/
def IsOrthonormalSystem (r₁ r₂ : ℝ) (b : ℕ → ℝ[X]) : Prop :=
  (∀ i, (b i).natDegree = i) ∧ ∀ i j, ip r₁ r₂ (b i) (b j) = if i = j then 1 else 0

/-- `c(i) = ((r₂−r₁)²/4)·i²/(4i²−1)`. (In amount 4 it is replaced by 0 on an axis cell.) -/
def topCoef (r₁ r₂ : ℝ) (i : ℕ) : ℝ := (r₂ - r₁) ^ 2 / 4 * (i : ℝ) ^ 2 / (4 * (i : ℝ) ^ 2 - 1)

variable {r₁ r₂ : ℝ}

lemma ip_comm (p q : ℝ[X]) : ip r₁ r₂ p q = ip r₁ r₂ q p := by
  simp only [ip, mul_comm]

lemma ip_sum_left {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (q : ℝ[X]) :
    ip r₁ r₂ (∑ i ∈ s, f i) q = ∑ i ∈ s, ip r₁ r₂ (f i) q := by
  simp only [ip, eval_finsetSum, sum_mul]
  exact intervalIntegral.integral_finsetSum fun i _ =>
    Continuous.intervalIntegrable (by fun_prop) _ _

lemma ip_C_mul_left (a : ℝ) (p q : ℝ[X]) : ip r₁ r₂ (C a * p) q = a * ip r₁ r₂ p q := by
  simp only [ip, eval_mul, eval_C, mul_assoc, intervalIntegral.integral_const_mul]

lemma ip_C_mul_right (a : ℝ) (p q : ℝ[X]) : ip r₁ r₂ p (C a * q) = a * ip r₁ r₂ p q := by
  rw [ip_comm, ip_C_mul_left, ip_comm]

lemma system_ne_zero {b : ℕ → ℝ[X]} (hb : IsOrthonormalSystem r₁ r₂ b) (i : ℕ) : b i ≠ 0 := by
  intro h
  have := hb.2 i i
  simp [h, ip] at this

lemma system_coeff_ne_zero {b : ℕ → ℝ[X]} (hb : IsOrthonormalSystem r₁ r₂ b) (i : ℕ) :
    (b i).coeff i ≠ 0 := by
  have h : (b i).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (system_ne_zero hb i)
  rwa [leadingCoeff, hb.1 i] at h

lemma system_span {b : ℕ → ℝ[X]} (hb : IsOrthonormalSystem r₁ r₂ b) (n : ℕ) :
    ∀ p : ℝ[X], p.natDegree ≤ n → ∃ α : ℕ → ℝ, p = ∑ j ∈ range (n + 1), C (α j) * b j := by
  induction n with
  | zero =>
    intro p hp
    have h0 : b 0 = C ((b 0).coeff 0) := eq_C_of_natDegree_eq_zero (hb.1 0)
    refine ⟨fun _ => p.coeff 0 / (b 0).coeff 0, ?_⟩
    rw [sum_range_one]
    conv_rhs => arg 2; rw [h0]
    rw [← C_mul, div_mul_cancel₀ _ (system_coeff_ne_zero hb 0)]
    exact eq_C_of_natDegree_le_zero hp
  | succ n ih =>
    intro p hp
    set a := p.coeff (n + 1) / (b (n + 1)).coeff (n + 1) with ha
    have hq : (p - C a * b (n + 1)).natDegree ≤ n := by
      refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
      rw [coeff_sub, coeff_C_mul]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with h | h
      · rw [← h, ha, Nat.succ_eq_add_one,
          div_mul_cancel₀ _ (system_coeff_ne_zero hb (n + 1)), sub_self]
      · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp h),
          coeff_eq_zero_of_natDegree_lt (by rw [hb.1]; exact h), mul_zero, sub_self]
    obtain ⟨α, hα⟩ := ih _ hq
    refine ⟨Function.update α (n + 1) a, ?_⟩
    rw [sum_range_succ _ (n + 1), Function.update_self]
    have : ∑ j ∈ range (n + 1), C (Function.update α (n + 1) a j) * b j
        = ∑ j ∈ range (n + 1), C (α j) * b j :=
      sum_congr rfl fun j hj => by
        rw [Function.update_of_ne (ne_of_lt (mem_range.mp hj))]
    rw [this, ← hα, sub_add_cancel]

lemma ip_sum_system {b : ℕ → ℝ[X]} (hb : IsOrthonormalSystem r₁ r₂ b) (α : ℕ → ℝ) {n k : ℕ}
    (hk : k ∈ range (n + 1)) : ip r₁ r₂ (∑ j ∈ range (n + 1), C (α j) * b j) (b k) = α k := by
  rw [ip_sum_left]
  simp only [ip_C_mul_left, hb.2, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq', if_pos hk]

/-- A polynomial of degree at most `n` is the sum of its parts along `b 0, …, b n`. -/
theorem system_expand {b : ℕ → ℝ[X]} (hb : IsOrthonormalSystem r₁ r₂ b) {n : ℕ} {p : ℝ[X]}
    (hp : p.natDegree ≤ n) : p = ∑ j ∈ range (n + 1), C (ip r₁ r₂ p (b j)) * b j := by
  obtain ⟨α, hα⟩ := system_span hb n p hp
  have h : ∀ k ∈ range (n + 1), ip r₁ r₂ p (b k) = α k := fun k hk =>
    (congrArg (fun q => ip r₁ r₂ q (b k)) hα).trans (ip_sum_system hb α hk)
  conv_lhs => rw [hα]
  exact sum_congr rfl fun k hk => by rw [h k hk]

lemma ip_eq_zero_of_natDegree_lt {b : ℕ → ℝ[X]} (hb : IsOrthonormalSystem r₁ r₂ b) {p : ℝ[X]}
    {j : ℕ} (hp : p.natDegree < j) : ip r₁ r₂ p (b j) = 0 := by
  rw [system_expand hb (le_refl p.natDegree), ip_sum_left]
  refine sum_eq_zero fun i hi => ?_
  rw [ip_C_mul_left, hb.2, if_neg, mul_zero]
  have := mem_range.mp hi
  omega

/-! ### Legendre polynomials on `[r₁, r₂]`, by Rodrigues' formula -/

def wpoly (r₁ r₂ : ℝ) : ℝ[X] := (X - C r₁) * (X - C r₂)

def rod (r₁ r₂ : ℝ) (n : ℕ) : ℝ[X] := derivative^[n] (wpoly r₁ r₂ ^ n)

def rodSq (r₁ r₂ : ℝ) (n : ℕ) : ℝ := (n ! : ℝ) ^ 2 * (r₂ - r₁) ^ (2 * n + 1) / (2 * n + 1)

def legendre (r₁ r₂ : ℝ) (n : ℕ) : ℝ[X] := C (√(rodSq r₁ r₂ n))⁻¹ * rod r₁ r₂ n

lemma eval_derivative_wpow {m n : ℕ} (h : m < n) :
    (derivative^[m] (wpoly r₁ r₂ ^ n)).eval r₁ = 0 ∧
      (derivative^[m] (wpoly r₁ r₂ ^ n)).eval r₂ = 0 := by
  have h1 : wpoly r₁ r₂ ∣ derivative^[m] (wpoly r₁ r₂ ^ n) :=
    (dvd_pow_self _ (Nat.sub_ne_zero_of_lt h)).trans (pow_sub_dvd_iterate_derivative_pow _ n m)
  obtain ⟨q, hq⟩ := h1
  rw [hq]
  simp [wpoly]

lemma integral_by_parts (p q : ℝ[X]) :
    ip r₁ r₂ (derivative p) q
      = p.eval r₂ * q.eval r₂ - p.eval r₁ * q.eval r₁ - ip r₁ r₂ p (derivative q) := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := r₁) (b := r₂)
    (u := fun x => q.eval x) (v := fun x => p.eval x)
    (u' := fun x => (derivative q).eval x) (v' := fun x => (derivative p).eval x)
    (fun x _ => q.hasDerivAt x) (fun x _ => p.hasDerivAt x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  simp only [ip]
  simp only [mul_comm] at h ⊢
  exact h

lemma ip_rod (n : ℕ) (p : ℝ[X]) :
    ip r₁ r₂ (rod r₁ r₂ n) p = (-1) ^ n * ip r₁ r₂ (wpoly r₁ r₂ ^ n) (derivative^[n] p) := by
  have key : ∀ m, m ≤ n → ip r₁ r₂ (rod r₁ r₂ n) p
      = (-1) ^ m * ip r₁ r₂ (derivative^[n - m] (wpoly r₁ r₂ ^ n)) (derivative^[m] p) := by
    intro m
    induction m with
    | zero => intro _; simp [rod]
    | succ m ih =>
      intro hm
      have h1 : n - m = (n - (m + 1)) + 1 := by omega
      have h2 := eval_derivative_wpow (r₁ := r₁) (r₂ := r₂) (show n - (m + 1) < n by omega)
      rw [ih (by omega), h1, Function.iterate_succ_apply', integral_by_parts, h2.1, h2.2,
        Function.iterate_succ_apply' (f := derivative) (n := m)]
      ring
  have := key n le_rfl
  rwa [Nat.sub_self, Function.iterate_zero_apply] at this

lemma monic_wpow (n : ℕ) : (wpoly r₁ r₂ ^ n).Monic :=
  ((monic_X_sub_C r₁).mul (monic_X_sub_C r₂)).pow n

lemma natDegree_wpow (n : ℕ) : (wpoly r₁ r₂ ^ n).natDegree = 2 * n := by
  rw [wpoly, ((monic_X_sub_C r₁).mul (monic_X_sub_C r₂)).natDegree_pow,
    (monic_X_sub_C r₁).natDegree_mul (monic_X_sub_C r₂), natDegree_X_sub_C, natDegree_X_sub_C]
  ring

lemma coeff_wpow_top (n : ℕ) : (wpoly r₁ r₂ ^ n).coeff (n + n) = 1 := by
  have := (monic_wpow (r₁ := r₁) (r₂ := r₂) n).coeff_natDegree
  rwa [natDegree_wpow, two_mul] at this

lemma coeff_rod (n : ℕ) : (rod r₁ r₂ n).coeff n = ((n + n).descFactorial n : ℝ) := by
  rw [rod, coeff_iterate_derivative, coeff_wpow_top, nsmul_eq_mul, mul_one]

lemma descFactorial_pos' (n : ℕ) : (0 : ℝ) < ((n + n).descFactorial n : ℝ) := by
  exact_mod_cast Nat.pos_of_ne_zero fun h => by
    have := Nat.descFactorial_eq_zero_iff_lt.mp h
    omega

lemma natDegree_rod (n : ℕ) : (rod r₁ r₂ n).natDegree = n := by
  refine le_antisymm ?_ (le_natDegree_of_ne_zero ?_)
  · have := natDegree_iterate_derivative (wpoly r₁ r₂ ^ n) n
    rw [natDegree_wpow] at this
    exact this.trans (by omega)
  · rw [coeff_rod]; exact (descFactorial_pos' n).ne'

lemma derivative_rod (n : ℕ) : derivative^[n] (rod r₁ r₂ n) = C (((n + n) ! : ℕ) : ℝ) := by
  have h : derivative^[n] (rod r₁ r₂ n) = derivative^[n + n] (wpoly r₁ r₂ ^ n) := by
    rw [rod, ← Function.iterate_add_apply]
  have hd : (derivative^[n + n] (wpoly r₁ r₂ ^ n)).natDegree ≤ 0 := by
    have := natDegree_iterate_derivative (wpoly r₁ r₂ ^ n) (n + n)
    rw [natDegree_wpow] at this
    exact this.trans (by omega)
  rw [h, eq_C_of_natDegree_le_zero hd, coeff_iterate_derivative, zero_add, coeff_wpow_top,
    Nat.descFactorial_self, nsmul_eq_mul, mul_one]

/-- `∫ (x−r₁)^a (r₂−x)^b = a! b! (r₂−r₁)^{a+b+1}/(a+b+1)!`. -/
lemma integral_beta (b : ℕ) : ∀ a : ℕ, ∫ x in r₁..r₂, (x - r₁) ^ a * (r₂ - x) ^ b
    = (a ! : ℝ) * (b ! : ℝ) * (r₂ - r₁) ^ (a + b + 1) / ((a + b + 1) ! : ℝ) := by
  induction b with
  | zero =>
    intro a
    simp only [pow_zero, mul_one, add_zero, Nat.factorial_zero, Nat.cast_one]
    rw [intervalIntegral.integral_comp_sub_right (fun x => x ^ a) r₁, sub_self, integral_pow,
      zero_pow (Nat.succ_ne_zero a), sub_zero, Nat.factorial_succ]
    push_cast
    field_simp
  | succ b ih =>
    intro a
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := r₁) (b := r₂)
      (u := fun x => (r₂ - x) ^ (b + 1)) (v := fun x => (x - r₁) ^ (a + 1) / (a + 1))
      (u' := fun x => -((b + 1 : ℝ) * (r₂ - x) ^ b)) (v' := fun x => (x - r₁) ^ a)
      (fun x _ => by
        have := ((hasDerivAt_id x).const_sub r₂).pow (b + 1)
        refine this.congr_deriv ?_
        simp)
      (fun x _ => by
        have := (((hasDerivAt_id x).sub_const r₁).pow (a + 1)).div_const ((a : ℝ) + 1)
        refine this.congr_deriv ?_
        have : (a : ℝ) + 1 ≠ 0 := by positivity
        simp
        field_simp)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    have h1 : ∫ x in r₁..r₂, (x - r₁) ^ a * (r₂ - x) ^ (b + 1)
        = (b + 1) / (a + 1) * ∫ x in r₁..r₂, (x - r₁) ^ (a + 1) * (r₂ - x) ^ b := by
      rw [← intervalIntegral.integral_const_mul]
      simp only [mul_comm ((_ - r₁) ^ a)]
      rw [h]
      simp only [sub_self, zero_pow (Nat.succ_ne_zero _), zero_mul, zero_div, mul_zero, zero_sub]
      rw [← intervalIntegral.integral_neg]
      congr 1
      funext x
      ring
    rw [h1, ih (a + 1), show a + 1 + b + 1 = a + (b + 1) + 1 by omega, Nat.factorial_succ a,
      Nat.factorial_succ b]
    push_cast
    have : (a : ℝ) + 1 ≠ 0 := by positivity
    field_simp

lemma ip_rod_rod (n : ℕ) : ip r₁ r₂ (rod r₁ r₂ n) (rod r₁ r₂ n) = rodSq r₁ r₂ n := by
  have h : ip r₁ r₂ (wpoly r₁ r₂ ^ n) (C (((n + n) ! : ℕ) : ℝ))
      = (-1) ^ n * ((n + n) ! : ℝ) * ∫ x in r₁..r₂, (x - r₁) ^ n * (r₂ - x) ^ n := by
    rw [ip, ← intervalIntegral.integral_const_mul]
    congr 1
    funext x
    have : (x - r₂) ^ n = (-1) ^ n * (r₂ - x) ^ n := by rw [← mul_pow]; ring_nf
    simp only [wpoly, eval_pow, eval_mul, eval_sub, eval_X, eval_C, mul_pow, this]
    ring
  have h1 : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  rw [ip_rod, derivative_rod, h, integral_beta, ← mul_assoc, ← mul_assoc, h1, one_mul, rodSq,
    Nat.factorial_succ (n + n), show 2 * n + 1 = n + n + 1 by omega]
  have h2 : ((n + n) ! : ℝ) ≠ 0 := by positivity
  have h3 : (n : ℝ) + n + 1 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

lemma rodSq_pos (h : r₁ < r₂) (n : ℕ) : 0 < rodSq r₁ r₂ n := by
  have h1 : 0 < r₂ - r₁ := sub_pos.mpr h
  unfold rodSq
  positivity

lemma ip_rod_of_lt {n : ℕ} {p : ℝ[X]} (hp : p.natDegree < n) : ip r₁ r₂ (rod r₁ r₂ n) p = 0 := by
  rw [ip_rod, iterate_derivative_eq_zero hp]
  simp [ip]

lemma coeff_legendre (n : ℕ) :
    (legendre r₁ r₂ n).coeff n = (√(rodSq r₁ r₂ n))⁻¹ * ((n + n).descFactorial n : ℝ) := by
  rw [legendre, coeff_C_mul, coeff_rod]

lemma natDegree_legendre (h : r₁ < r₂) (n : ℕ) : (legendre r₁ r₂ n).natDegree = n := by
  have : (√(rodSq r₁ r₂ n))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr (rodSq_pos h n))
  rw [legendre, natDegree_C_mul this, natDegree_rod]

lemma leadingCoeff_legendre_pos (h : r₁ < r₂) (n : ℕ) : 0 < (legendre r₁ r₂ n).leadingCoeff := by
  rw [leadingCoeff, natDegree_legendre h, coeff_legendre]
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (rodSq_pos h n))) (descFactorial_pos' n)

/-- The orthonormal system exists. -/
theorem isOrthonormalSystem_legendre (h : r₁ < r₂) :
    IsOrthonormalSystem r₁ r₂ (legendre r₁ r₂) := by
  have lt : ∀ i j, i < j → ip r₁ r₂ (legendre r₁ r₂ j) (legendre r₁ r₂ i) = 0 := by
    intro i j hij
    rw [legendre, ip_C_mul_left, ip_rod_of_lt (by rwa [natDegree_legendre h]), mul_zero]
  refine ⟨natDegree_legendre h, fun i j => ?_⟩
  split_ifs with hij
  · subst hij
    rw [legendre, ip_C_mul_left, ip_C_mul_right, ip_rod_rod, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt (rodSq_pos h i).le, inv_mul_cancel₀ (rodSq_pos h i).ne']
  · rcases lt_or_gt_of_ne hij with h1 | h1
    · rw [ip_comm]; exact lt i j h1
    · exact lt j i h1

/-- Every orthonormal system is the Legendre system up to signs. -/
lemma system_eq_legendre (h : r₁ < r₂) {b : ℕ → ℝ[X]} (hb : IsOrthonormalSystem r₁ r₂ b) (n : ℕ) :
    ∃ α : ℝ, α ^ 2 = 1 ∧ b n = C α * legendre r₁ r₂ n := by
  set L := legendre r₁ r₂ with hL
  have hLs : IsOrthonormalSystem r₁ r₂ L := isOrthonormalSystem_legendre h
  set α := ip r₁ r₂ (L n) (b n) with hα
  have h1 : L n = C α * b n := by
    have h2 := system_expand hb (le_of_eq (hLs.1 n))
    rw [sum_range_succ, sum_eq_zero, zero_add] at h2
    · exact h2
    intro j hj
    have hj' : (b j).natDegree < n := by rw [hb.1]; exact mem_range.mp hj
    rw [ip_comm, ip_eq_zero_of_natDegree_lt hLs hj', map_zero, zero_mul]
  have h3 : α ^ 2 = 1 := by
    have h4 := hLs.2 n n
    rw [if_pos rfl] at h4
    conv at h4 => lhs; rw [h1]
    rw [ip_C_mul_left, ip_C_mul_right, hb.2, if_pos rfl, mul_one] at h4
    rw [sq]; exact h4
  refine ⟨α, h3, ?_⟩
  rw [h1, ← mul_assoc, ← C_mul, ← sq, h3, C_1, one_mul]

lemma natDegree_X_mul_system {b : ℕ → ℝ[X]} (hb : IsOrthonormalSystem r₁ r₂ b) (n : ℕ) :
    (X * b n).natDegree = n + 1 := by
  rw [natDegree_X_mul (system_ne_zero hb n), hb.1]

/-- `r b_n` has no part of degree above `n+1`. -/
theorem ip_X_mul_of_lt {b : ℕ → ℝ[X]} (hb : IsOrthonormalSystem r₁ r₂ b) {n j : ℕ}
    (hj : n + 1 < j) : ip r₁ r₂ (X * b n) (b j) = 0 :=
  ip_eq_zero_of_natDegree_lt hb (by rwa [natDegree_X_mul_system hb])

/-- `r b_n` minus its part along `b_{n+1}` has degree at most `n`. -/
theorem natDegree_X_mul_sub {b : ℕ → ℝ[X]} (hb : IsOrthonormalSystem r₁ r₂ b) (n : ℕ) :
    (X * b n - C (ip r₁ r₂ (X * b n) (b (n + 1))) * b (n + 1)).natDegree ≤ n := by
  have h := system_expand hb (le_of_eq (natDegree_X_mul_system hb n))
  rw [sum_range_succ] at h
  rw [sub_eq_of_eq_add h]
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [hb.1]
  exact Nat.le_of_lt_succ (mem_range.mp hj)

/-- The coefficient is the ratio of the leading coefficients. -/
lemma coeff_ratio {b : ℕ → ℝ[X]} (hb : IsOrthonormalSystem r₁ r₂ b) (n : ℕ) :
    ip r₁ r₂ (X * b n) (b (n + 1)) * (b (n + 1)).coeff (n + 1) = (b n).coeff n := by
  have h := coeff_eq_zero_of_natDegree_lt
    (lt_of_le_of_lt (natDegree_X_mul_sub hb n) (Nat.lt_succ_self n))
  rw [coeff_sub, coeff_C_mul, coeff_X_mul, Nat.succ_eq_add_one] at h
  linarith

lemma ip_X_mul_legendre_sq (h : r₁ < r₂) (n : ℕ) :
    ip r₁ r₂ (X * legendre r₁ r₂ n) (legendre r₁ r₂ (n + 1)) ^ 2 = topCoef r₁ r₂ (n + 1) := by
  have hr := coeff_ratio (isOrthonormalSystem_legendre h) n
  have h0 := system_coeff_ne_zero (isOrthonormalSystem_legendre h) (n + 1)
  rw [(eq_div_iff h0).mpr hr, coeff_legendre, coeff_legendre, div_pow, mul_pow, mul_pow,
    inv_pow, inv_pow, Real.sq_sqrt (rodSq_pos h _).le, Real.sq_sqrt (rodSq_pos h _).le]
  have hD : ∀ m : ℕ, ((m + m).descFactorial m : ℝ) = ((m + m) ! : ℝ) / (m ! : ℝ) := by
    intro m
    have := Nat.factorial_mul_descFactorial (show m ≤ m + m by omega)
    rw [Nat.add_sub_cancel] at this
    rw [eq_div_iff (by positivity), mul_comm]
    exact_mod_cast this
  have hh : r₂ - r₁ ≠ 0 := (sub_pos.mpr h).ne'
  rw [hD, hD, rodSq, rodSq, topCoef, show (n + 1) + (n + 1) = (n + n) + 1 + 1 by omega,
    Nat.factorial_succ (n + n + 1), Nat.factorial_succ (n + n), Nat.factorial_succ n,
    show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, pow_add (r₂ - r₁) (2 * n + 1) 2]
  have h1 : ((n + n) ! : ℝ) ≠ 0 := by positivity
  have h2 : (n ! : ℝ) ≠ 0 := by positivity
  have h3 : 4 * ((n : ℝ) + 1) ^ 2 - 1 ≠ 0 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have h4 : (r₂ - r₁) ^ (2 * n + 1) ≠ 0 := pow_ne_zero _ hh
  push_cast
  rw [show 4 * ((n : ℝ) + 1) ^ 2 - 1 = (2 * n + 1) * (2 * n + 3) by ring]
  have h5 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
  have h6 : 2 * (n : ℝ) + 3 ≠ 0 := by positivity
  field_simp
  ring

/-- Step 1(e): the square of the coefficient of `r b_n` along `b_{n+1}` is `c(n+1)`. -/
theorem ip_X_mul_sq (h : r₁ < r₂) {b : ℕ → ℝ[X]} (hb : IsOrthonormalSystem r₁ r₂ b) (n : ℕ) :
    ip r₁ r₂ (X * b n) (b (n + 1)) ^ 2 = topCoef r₁ r₂ (n + 1) := by
  obtain ⟨α, hα, e1⟩ := system_eq_legendre h hb n
  obtain ⟨β, hβ, e2⟩ := system_eq_legendre h hb (n + 1)
  rw [e1, e2, mul_left_comm, ip_C_mul_left, ip_C_mul_right, mul_pow, mul_pow, hα, hβ, one_mul,
    one_mul, ip_X_mul_legendre_sq h]

/-- Step 1(e) with positive leading coefficients: the coefficient is `√c(n+1)`. -/
theorem ip_X_mul (h : r₁ < r₂) {b : ℕ → ℝ[X]} (hb : IsOrthonormalSystem r₁ r₂ b)
    (hpos : ∀ i, 0 < (b i).leadingCoeff) (n : ℕ) :
    ip r₁ r₂ (X * b n) (b (n + 1)) = √(topCoef r₁ r₂ (n + 1)) := by
  have hl : ∀ i, 0 < (b i).coeff i := fun i => by
    have := hpos i
    rwa [leadingCoeff, hb.1] at this
  have h0 : 0 ≤ ip r₁ r₂ (X * b n) (b (n + 1)) := by
    rw [(eq_div_iff (hl (n + 1)).ne').mpr (coeff_ratio hb n)]
    exact (div_pos (hl n) (hl (n + 1))).le
  rw [← ip_X_mul_sq h hb n, Real.sqrt_sq h0]

/-- For `p` of degree at most `n`: the only part of `r p` above degree `n` is along `b_{n+1}`, with
the factor of `b_n` times the coefficient of `p` along `b_n`. -/
theorem natDegree_X_mul_outside {b : ℕ → ℝ[X]} (hb : IsOrthonormalSystem r₁ r₂ b) {n : ℕ}
    {p : ℝ[X]} (hp : p.natDegree ≤ n) :
    (X * p - C (ip r₁ r₂ (X * b n) (b (n + 1)) * ip r₁ r₂ p (b n)) * b (n + 1)).natDegree ≤ n := by
  set β := ip r₁ r₂ (X * b n) (b (n + 1)) with hβ
  have h : X * p - C (β * ip r₁ r₂ p (b n)) * b (n + 1)
      = (∑ j ∈ range n, C (ip r₁ r₂ p (b j)) * (X * b j))
        + C (ip r₁ r₂ p (b n)) * (X * b n - C β * b (n + 1)) := by
    conv_lhs => arg 1; rw [system_expand hb hp]
    rw [sum_range_succ, mul_add, mul_sum, C_mul]
    simp only [mul_left_comm X]
    ring
  rw [h]
  refine natDegree_add_le_of_degree_le ?_ ?_
  · refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_X_mul_system hb]
    exact Nat.succ_le_of_lt (mem_range.mp hj)
  · exact (natDegree_C_mul_le _ _).trans (natDegree_X_mul_sub hb n)

/-- The coefficient of `p` along `b_n` is at most the norm of `p`. -/
theorem ip_sq_le {b : ℕ → ℝ[X]} (hb : IsOrthonormalSystem r₁ r₂ b) {n : ℕ} {p : ℝ[X]}
    (hp : p.natDegree ≤ n) : ip r₁ r₂ p (b n) ^ 2 ≤ ip r₁ r₂ p p := by
  have h : ip r₁ r₂ p p = ∑ j ∈ range (n + 1), ip r₁ r₂ p (b j) ^ 2 := by
    refine (congrArg (fun q => ip r₁ r₂ q p) (system_expand hb hp)).trans ?_
    rw [ip_sum_left]
    exact sum_congr rfl fun j _ => by rw [ip_C_mul_left, ip_comm (b j), sq]
  rw [h]
  exact single_le_sum (f := fun j => ip r₁ r₂ p (b j) ^ 2) (fun _ _ => sq_nonneg _)
    (self_mem_range_succ n)

end

end Common.CellForm
