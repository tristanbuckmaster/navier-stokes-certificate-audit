import Audit.adjoint.adjoint_defect
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Exact mathematics for `l3_bound` and `cell_norms` of `adjoint/norms.py`

Nothing here is a function of the program and nothing is rounded: a trigonometric sum of degree below `N` has as its
mean over the circle the mean over `N` equally spaced points; the triangle inequality for a weighted root of squares;
and the bound of `I_2^{1/6} I_4^{1/6}` for a small size. Page: `norms.md`, `l3_bound`, **Why**.
-/

open MeasureTheory
open adjoint.adjoint_defect (root)

namespace adjoint.norms.NC

/-- `F` is a finite sum of `b e^{i m a}` with `|m| ≤ D`. -/
def IsTrig (D : ℕ) (F : ℝ → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (b : ι → ℂ) (m : ι → ℤ), (∀ t, |m t| ≤ D) ∧
    ∀ a : ℝ, F a = ∑ t, b t * Complex.exp ((((m t : ℝ) * a : ℝ) : ℂ) * Complex.I)

lemma IsTrig.char {D : ℕ} (b : ℂ) (m : ℤ) (h : |m| ≤ D) :
    IsTrig D (fun a => b * Complex.exp ((((m : ℝ) * a : ℝ) : ℂ) * Complex.I)) :=
  ⟨Unit, inferInstance, fun _ => b, fun _ => m, fun _ => h, fun a => by simp⟩

lemma IsTrig.zero (D : ℕ) : IsTrig D (fun _ => 0) :=
  ⟨Empty, inferInstance, fun t => t.elim, fun t => t.elim, fun t => t.elim, fun a => by simp⟩

lemma IsTrig.add {D : ℕ} {F G : ℝ → ℂ} (hF : IsTrig D F) (hG : IsTrig D G) : IsTrig D (fun a => F a + G a) := by
  obtain ⟨ι, _, b, m, hm, e⟩ := hF
  obtain ⟨κ, _, c, n, hn, f⟩ := hG
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim b c, Sum.elim m n, ?_, fun a => ?_⟩
  · rintro (t | t)
    exacts [hm t, hn t]
  · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, e, f]

lemma IsTrig.sum {κ : Type} (s : Finset κ) {D : ℕ} {F : κ → ℝ → ℂ} (h : ∀ i ∈ s, IsTrig D (F i)) :
    IsTrig D (fun a => ∑ i ∈ s, F i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsTrig.zero D
  | insert i s hi ih =>
    have a := h i (Finset.mem_insert_self _ _)
    have b := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    simpa only [Finset.sum_insert hi] using a.add b

lemma IsTrig.mul {D E : ℕ} {F G : ℝ → ℂ} (hF : IsTrig D F) (hG : IsTrig E G) :
    IsTrig (D + E) (fun a => F a * G a) := by
  obtain ⟨ι, _, b, m, hm, e⟩ := hF
  obtain ⟨κ, _, c, n, hn, f⟩ := hG
  refine ⟨ι × κ, inferInstance, fun t => b t.1 * c t.2, fun t => m t.1 + n t.2, fun t => ?_, fun a => ?_⟩
  · push_cast
    exact (abs_add_le _ _).trans (add_le_add (hm _) (hn _))
  · dsimp only at e f ⊢
    rw [e, f, Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have x : ((((m i + n j : ℤ) : ℝ) * a : ℝ) : ℂ) * Complex.I =
        (((m i : ℝ) * a : ℝ) : ℂ) * Complex.I + (((n j : ℝ) * a : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [x, Complex.exp_add]
    ring

/-- The sum of `e^{2 π i s m / N}` over `s < N`. -/
lemma root_sum {N : ℕ} (N0 : 0 < N) {m : ℤ} (hm : |m| < N) :
    ∑ s : Fin N, root N (((s : ℕ) : ℤ) * m) = if m = 0 then (N : ℂ) else 0 := by
  have pow : ∀ s : ℕ, root N ((s : ℤ) * m) = root N m ^ s := by
    intro s
    unfold root
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast; ring
  rw [Fin.sum_univ_eq_sum_range (fun s : ℕ => root N ((s : ℤ) * m))]
  simp_rw [pow]
  split_ifs with h
  · subst h
    have : root N 0 = 1 := by simp [root]
    simp [this]
  have N' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N0.ne'
  have ne : root N m ≠ 1 := by
    intro c
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 c
    have r : (2 * Real.pi * m / N : ℝ) = k * (2 * Real.pi) := by
      have x : (((2 * Real.pi * m / N : ℝ)) : ℂ) = (((k * (2 * Real.pi) : ℝ)) : ℂ) := by
        refine mul_right_cancel₀ Complex.I_ne_zero (hk.trans ?_)
        push_cast; ring
      exact_mod_cast x
    have p : (2 * Real.pi) ≠ 0 := by positivity
    have mk : (m : ℝ) = k * N := by
      rw [div_eq_iff N'] at r
      refine mul_left_cancel₀ p (r.trans ?_)
      ring
    have mk' : m = k * (N : ℤ) := by exact_mod_cast mk
    have k0 : k = 0 := by
      by_contra k0
      have one : 1 ≤ |k| := Int.one_le_abs k0
      have : (N : ℤ) ≤ |m| := by
        rw [mk', abs_mul, Nat.abs_cast]
        exact le_mul_of_one_le_left (Int.natCast_nonneg _) one
      omega
    exact h (by rw [mk', k0, zero_mul])
  have full : root N m ^ N = 1 := by
    rw [← pow]
    unfold root
    refine Complex.exp_eq_one_iff.2 ⟨m, ?_⟩
    have : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N0.ne'
    push_cast
    field_simp
  rw [geom_sum_eq ne, full, sub_self, zero_div]

/-- The integral of `e^{i m a}` over the circle. -/
lemma int_char (m : ℤ) : ∫ a in (0 : ℝ)..(2 * Real.pi), Complex.exp ((((m : ℝ) * a : ℝ) : ℂ) * Complex.I) =
    if m = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  split_ifs with h
  · subst h; simp
  have c : (m : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.2 h) Complex.I_ne_zero
  have e : (fun a : ℝ => Complex.exp ((((m : ℝ) * a : ℝ) : ℂ) * Complex.I)) =
      fun a : ℝ => Complex.exp ((m : ℂ) * Complex.I * a) := by
    funext a; congr 1; push_cast; ring
  rw [e, integral_exp_mul_complex c]
  have a : Complex.exp ((m : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    refine Complex.exp_eq_one_iff.2 ⟨m, ?_⟩
    push_cast; ring
  rw [a]
  simp

/-- **The mean over `N` points is exact** for a trigonometric sum of degree `D < N`. -/
theorem quadrature {D N : ℕ} (N0 : 0 < N) (DN : D < N) {F : ℝ → ℝ} (h : IsTrig D (fun a => (F a : ℂ))) :
    (∑ s : Fin N, F (2 * Real.pi * (s : ℕ) / N)) / N = (∫ a in (0 : ℝ)..(2 * Real.pi), F a) / (2 * Real.pi) := by
  obtain ⟨ι, _, b, m, hm, e₀⟩ := h
  have e : ∀ a : ℝ, (F a : ℂ) = ∑ t, b t * Complex.exp ((((m t : ℝ) * a : ℝ) : ℂ) * Complex.I) := e₀
  have N' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N0.ne'
  have tp : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
    have : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  have S : ((∑ s : Fin N, F (2 * Real.pi * (s : ℕ) / N) : ℝ) : ℂ) =
      ∑ t, b t * (if m t = 0 then (N : ℂ) else 0) := by
    push_cast
    have one : ∀ s : Fin N, ((F (2 * Real.pi * (s : ℕ) / N) : ℝ) : ℂ) =
        ∑ t, b t * root N (((s : ℕ) : ℤ) * m t) := by
      intro s
      rw [e]
      refine Finset.sum_congr rfl fun t _ => ?_
      unfold root
      congr 3
      push_cast; ring
    simp_rw [one]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.mul_sum, root_sum N0 (lt_of_le_of_lt (hm t) (by exact_mod_cast DN))]
  have J : ((∫ a in (0 : ℝ)..(2 * Real.pi), F a : ℝ) : ℂ) =
      ∑ t, b t * (if m t = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0) := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [e]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun t _ => ?_
      rw [intervalIntegral.integral_const_mul, int_char]
    · intro t _
      exact (Continuous.intervalIntegrable (by fun_prop) _ _)
  have both : ((∑ s : Fin N, F (2 * Real.pi * (s : ℕ) / N) : ℝ) : ℂ) / N =
      ((∫ a in (0 : ℝ)..(2 * Real.pi), F a : ℝ) : ℂ) / ((2 * Real.pi : ℝ) : ℂ) := by
    rw [S, J, Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs
    · rw [mul_div_cancel_right₀ _ N', mul_div_cancel_right₀ _ tp]
    · simp
  exact_mod_cast both

/-! ## Weighted roots of sums of squares -/

lemma sqrt_weighted_add {ι : Type} (s : Finset ι) (c a b : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i) :
    Real.sqrt (∑ i ∈ s, c i * (a i + b i) ^ 2) ≤
      Real.sqrt (∑ i ∈ s, c i * a i ^ 2) + Real.sqrt (∑ i ∈ s, c i * b i ^ 2) := by
  set A := ∑ i ∈ s, c i * a i ^ 2 with hA
  set B := ∑ i ∈ s, c i * b i ^ 2 with hB
  have A0 : 0 ≤ A := Finset.sum_nonneg fun i hi => mul_nonneg (hc i hi) (sq_nonneg _)
  have B0 : 0 ≤ B := Finset.sum_nonneg fun i hi => mul_nonneg (hc i hi) (sq_nonneg _)
  have cs : (∑ i ∈ s, c i * a i * b i) ^ 2 ≤ A * B := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (c i) * a i) (fun i => Real.sqrt (c i) * b i)
    have e1 : ∑ i ∈ s, Real.sqrt (c i) * a i * (Real.sqrt (c i) * b i) = ∑ i ∈ s, c i * a i * b i :=
      Finset.sum_congr rfl fun i hi => by
        have := Real.mul_self_sqrt (hc i hi)
        linear_combination (a i * b i) * this
    have e2 : ∀ f : ι → ℝ, ∑ i ∈ s, (Real.sqrt (c i) * f i) ^ 2 = ∑ i ∈ s, c i * f i ^ 2 := fun f =>
      Finset.sum_congr rfl fun i hi => by rw [mul_pow, Real.sq_sqrt (hc i hi)]
    rw [e1, e2 a, e2 b] at h
    exact h
  have cross : ∑ i ∈ s, c i * a i * b i ≤ Real.sqrt A * Real.sqrt B := by
    rw [← Real.sqrt_mul A0]
    exact Real.le_sqrt_of_sq_le cs
  rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  have e : ∑ i ∈ s, c i * (a i + b i) ^ 2 = A + 2 * (∑ i ∈ s, c i * a i * b i) + B := by
    rw [hA, hB, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, add_sq, Real.sq_sqrt A0, Real.sq_sqrt B0]
  linarith

/-- With weights at most `cm` the root is at most `√cm` times the plain sum. -/
lemma sqrt_weighted_le {ι : Type} (s : Finset ι) (c e : ι → ℝ) {cm : ℝ} (hc : ∀ i ∈ s, c i ≤ cm)
    (cm0 : 0 ≤ cm) (e0 : ∀ i ∈ s, 0 ≤ e i) :
    Real.sqrt (∑ i ∈ s, c i * e i ^ 2) ≤ Real.sqrt cm * ∑ i ∈ s, e i := by
  have E0 : 0 ≤ ∑ i ∈ s, e i := Finset.sum_nonneg e0
  rw [Real.sqrt_le_left (mul_nonneg (Real.sqrt_nonneg _) E0), mul_pow, Real.sq_sqrt cm0]
  refine (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hc i hi) (sq_nonneg _)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Finset.sum_sq_le_sq_sum_of_nonneg e0) cm0

/-- `I_2^{1/6} I_4^{1/6}` if both are bounded through one size. -/
lemma small_group {I J K G : ℝ} (I0 : 0 ≤ I) (J0 : 0 ≤ J) (K0 : 0 ≤ K) (G0 : 0 ≤ G) (hI : I ≤ K * G ^ 2)
    (hJ : J ≤ K * G ^ 4) : I ^ (1 / 6 : ℝ) * J ^ (1 / 6 : ℝ) ≤ K ^ (1 / 3 : ℝ) * G := by
  rw [← Real.mul_rpow I0 J0]
  have p : I * J ≤ K ^ 2 * G ^ 6 := by
    have := mul_le_mul hI hJ J0 (mul_nonneg K0 (pow_nonneg G0 2))
    exact this.trans (le_of_eq (by ring))
  refine (Real.rpow_le_rpow (mul_nonneg I0 J0) p (by norm_num)).trans (le_of_eq ?_)
  rw [Real.mul_rpow (pow_nonneg K0 2) (pow_nonneg G0 6), ← Real.rpow_natCast_mul K0,
    ← Real.rpow_natCast_mul G0]
  norm_num

end adjoint.norms.NC
