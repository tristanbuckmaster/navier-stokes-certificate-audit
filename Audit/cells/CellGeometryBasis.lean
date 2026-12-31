import Audit.cells.cell_geometry
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Matrix.Order

/-!
# The bases of a cell, and Bessel's inequality on the rectangle

Helper file for `cells/cell_geometry.py` (no function of the program is defined here). Page: `cell_geometry.md`,
sections `IntervalBasis.__init__`, `CellGeometry._scalar_forms`.

A basis is a family of polynomials `p j` of degree `j` that is orthonormal on `[a, b]` for a polynomial weight. That
is all that is assumed about `b`, `c` and `W`. Everything else that the proofs use is derived here: the expansion of a
polynomial, the equation of Legendre (and of Jacobi on an axis cell), Gram matrices that are positive definite,
Bessel's inequality for products of two intervals, and integration by parts. Such bases exist (`exists_orthoBasis`).
-/

open NSOrbit NSOrbit.KitFloat Common arith.backends arith.kernels.balls
open Polynomial (C derivative)
open MeasureTheory
open scoped Matrix Polynomial ComplexConjugate ComplexOrder

namespace cells.cell_geometry

/-! ### Integrals of polynomials -/

/-- `∫_a^b P`. -/
noncomputable def pint (a b : ℝ) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun P := ∫ x in a..b, P.eval x
  map_add' P Q := by
    simp only [Polynomial.eval_add]
    exact intervalIntegral.integral_add (P.continuous.intervalIntegrable _ _)
      (Q.continuous.intervalIntegrable _ _)
  map_smul' c P := by
    simp only [Polynomial.eval_smul, smul_eq_mul, RingHom.id_apply]
    exact intervalIntegral.integral_const_mul _ _

lemma pint_deriv (a b : ℝ) (R : ℝ[X]) : pint a b (derivative R) = R.eval b - R.eval a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => R.hasDerivAt x)
    ((derivative R).continuous.intervalIntegrable _ _)

/-- `∫_a^b w P Q`. -/
noncomputable def ip (a b : ℝ) (w P Q : ℝ[X]) : ℝ := pint a b (w * P * Q)

lemma ip_comm (a b : ℝ) (w P Q : ℝ[X]) : ip a b w P Q = ip a b w Q P := by
  unfold ip
  rw [mul_right_comm]

lemma ip_sum_left {ι : Type} (s : Finset ι) (a b : ℝ) (w Q : ℝ[X]) (c : ι → ℝ) (P : ι → ℝ[X]) :
    ip a b w (∑ i ∈ s, c i • P i) Q = ∑ i ∈ s, c i * ip a b w (P i) Q := by
  unfold ip
  rw [Finset.mul_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul]

lemma ip_smul_left (a b c : ℝ) (w P Q : ℝ[X]) : ip a b w (c • P) Q = c * ip a b w P Q := by
  unfold ip
  rw [mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul]

lemma ip_sub_left (a b : ℝ) (w P P' Q : ℝ[X]) : ip a b w (P - P') Q = ip a b w P Q - ip a b w P' Q := by
  unfold ip
  rw [mul_sub, sub_mul, map_sub]

lemma ip_zero_left (a b : ℝ) (w Q : ℝ[X]) : ip a b w 0 Q = 0 := by
  unfold ip
  rw [mul_zero, zero_mul, map_zero]

/-! ### Orthonormal bases -/

/-- `p j` has degree `j`, and the `p j` are orthonormal on `[a, b]` for the weight `w`. -/
structure OrthoBasis (a b : ℝ) (w : ℝ[X]) (p : ℕ → ℝ[X]) : Prop where
  lt : a < b
  degree : ∀ j, (p j).degree = j
  orth : ∀ i j, ip a b w (p i) (p j) = if i = j then 1 else 0

namespace OrthoBasis

variable {a b : ℝ} {w : ℝ[X]} {p : ℕ → ℝ[X]}

lemma natDeg (h : OrthoBasis a b w p) (j : ℕ) : (p j).natDegree = j :=
  Polynomial.natDegree_eq_of_degree_eq_some (h.degree j)

lemma coeff_above (h : OrthoBasis a b w p) {j m : ℕ} (hm : j < m) : (p j).coeff m = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [h.natDeg]; exact hm)

lemma span (h : OrthoBasis a b w p) : ∀ (n : ℕ) (P : ℝ[X]), P.degree < n →
    ∃ c : ℕ → ℝ, P = ∑ i ∈ Finset.range n, c i • p i := by
  intro n
  induction n with
  | zero =>
    intro P hP
    refine ⟨0, ?_⟩
    rw [Finset.sum_range_zero]
    ext m
    rw [Polynomial.coeff_zero]
    exact (Polynomial.degree_lt_iff_coeff_zero P 0).1 hP m (Nat.zero_le _)
  | succ n ih =>
    intro P hP
    have lc : (p n).coeff n ≠ 0 := by
      have ne : p n ≠ 0 := fun e => by simpa [e] using h.degree n
      have := Polynomial.leadingCoeff_ne_zero.2 ne
      rwa [Polynomial.leadingCoeff, h.natDeg] at this
    have low : (P - (P.coeff n / (p n).coeff n) • p n).degree < n := by
      rw [Polynomial.degree_lt_iff_coeff_zero]
      intro m hm
      rw [Polynomial.coeff_sub, Polynomial.coeff_smul, smul_eq_mul]
      rcases eq_or_lt_of_le hm with e | e
      · rw [← e, div_mul_cancel₀ _ lc, sub_self]
      · rw [(Polynomial.degree_lt_iff_coeff_zero P (n + 1)).1 hP m e, h.coeff_above e, mul_zero, sub_zero]
    obtain ⟨c, hc⟩ := ih _ low
    refine ⟨Function.update c n (P.coeff n / (p n).coeff n), ?_⟩
    rw [Finset.sum_range_succ, Function.update_self]
    have e : ∑ i ∈ Finset.range n, Function.update c n (P.coeff n / (p n).coeff n) i • p i =
        ∑ i ∈ Finset.range n, c i • p i :=
      Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.mem_range.1 hi).ne]
    rw [e, ← hc, sub_add_cancel]

lemma coeff_sum (h : OrthoBasis a b w p) (n : ℕ) (c : ℕ → ℝ) (j : ℕ) (hj : j < n) :
    ip a b w (∑ i ∈ Finset.range n, c i • p i) (p j) = c j := by
  rw [ip_sum_left]
  simp only [h.orth, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' (Finset.range n) j c, if_pos (Finset.mem_range.2 hj)]

/-- The expansion of a polynomial of degree `< n`. -/
lemma expand (h : OrthoBasis a b w p) (n : ℕ) (P : ℝ[X]) (hP : P.degree < n) :
    P = ∑ i ∈ Finset.range n, ip a b w P (p i) • p i := by
  obtain ⟨c, hc⟩ := h.span n P hP
  conv_lhs => rw [hc]
  refine Finset.sum_congr rfl fun i hi => ?_
  have e : ip a b w P (p i) = c i := by
    conv_lhs => rw [hc]
    exact h.coeff_sum n c i (Finset.mem_range.1 hi)
  rw [e]

lemma expandF (h : OrthoBasis a b w p) (n : ℕ) (P : ℝ[X]) (hP : P.degree < n) :
    P = ∑ k : Fin n, ip a b w P (p k) • p k := by
  conv_lhs => rw [h.expand n P hP]
  exact (Fin.sum_univ_eq_sum_range (fun i => ip a b w P (p i) • p i) n).symm

lemma ip_low (h : OrthoBasis a b w p) {j : ℕ} {P : ℝ[X]} (hP : P.degree < j) : ip a b w P (p j) = 0 := by
  obtain ⟨c, hc⟩ := h.span j P hP
  rw [hc, ip_sum_left]
  exact Finset.sum_eq_zero fun i hi => by rw [h.orth, if_neg (Finset.mem_range.1 hi).ne, mul_zero]

lemma indep (h : OrthoBasis a b w p) {n : ℕ} (σ : Fin n → ℕ) (inj : Function.Injective σ) (c : Fin n → ℝ)
    (hc : ∑ i, c i • p (σ i) = 0) : c = 0 := by
  funext j
  have := congrArg (fun P => ip a b w P (p (σ j))) hc
  simp only [ip_sum_left, h.orth, inj.eq_iff, ip_zero_left, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at this
  exact this

end OrthoBasis

/-! ### Weights that are positive inside, and Gram matrices -/

lemma sq_pos_of_ne {a b : ℝ} (hab : a < b) (w P : ℝ[X]) (nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ w.eval x)
    (pos : ∀ x ∈ Set.Ioo a b, 0 < w.eval x) (hP : P ≠ 0) : 0 < ip a b w P P := by
  have inf : (Set.Ioo a b).Infinite := Set.Ioo_infinite hab
  have ex : ∃ c ∈ Set.Ioo a b, P.eval c ≠ 0 := by
    by_contra no
    refine hP (Polynomial.eq_zero_of_infinite_isRoot P (inf.mono fun x hx => ?_))
    by_contra h
    exact no ⟨x, hx, h⟩
  obtain ⟨c, hc, hPc⟩ := ex
  have ev : ∀ x, (w * P * P).eval x = w.eval x * (P.eval x * P.eval x) := fun x => by
    simp [mul_assoc]
  refine intervalIntegral.integral_pos hab (Polynomial.continuous _).continuousOn (fun x hx => ?_)
    ⟨c, Set.Ioo_subset_Icc_self hc, ?_⟩
  · rw [ev]
    exact mul_nonneg (nonneg x (Set.Ioc_subset_Icc_self hx)) (mul_self_nonneg _)
  · rw [ev]
    exact mul_pos (pos c hc) (mul_self_pos.2 hPc)

/-- The Gram matrix of the `f i` for the weight `w`. -/
noncomputable def gramI (a b : ℝ) (w : ℝ[X]) {n : ℕ} (f : Fin n → ℝ[X]) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ip a b w (f i) (f j)

lemma gramI_form (a b : ℝ) (w : ℝ[X]) {n : ℕ} (f : Fin n → ℝ[X]) (x : Fin n → ℝ) :
    x ⬝ᵥ (gramI a b w f *ᵥ x) = ip a b w (∑ i, x i • f i) (∑ i, x i • f i) := by
  rw [ip_sum_left]
  unfold dotProduct Matrix.mulVec gramI
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ip_comm, ip_sum_left]
  congr 1
  unfold dotProduct
  refine Finset.sum_congr rfl fun j _ => ?_
  show ip a b w (f i) (f j) * x j = x j * ip a b w (f j) (f i)
  rw [ip_comm a b w (f i) (f j), mul_comm]

lemma gramI_posDef {a b : ℝ} (hab : a < b) (w : ℝ[X]) {n : ℕ} (f : Fin n → ℝ[X])
    (nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ w.eval x) (pos : ∀ x ∈ Set.Ioo a b, 0 < w.eval x)
    (indep : ∀ c : Fin n → ℝ, ∑ i, c i • f i = 0 → c = 0) : (gramI a b w f).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, gramI, Matrix.of_apply]
    exact ip_comm _ _ _ _ _
  · rw [star_trivial, gramI_form]
    exact sq_pos_of_ne hab w _ nonneg pos fun h => hx (indep x h)

/-! ### The equation of Legendre, and of Jacobi on an axis cell -/

/-- The weight `L` of a basis: `r` on an axis cell, 1 otherwise. -/
noncomputable def lw (axis : Bool) : ℝ[X] := if axis then Polynomial.X else 1

/-- `1 - x^2` with `x = k r - c`. -/
noncomputable def legS (k c : ℝ) : ℝ[X] := 1 - (C k * Polynomial.X - C c) * (C k * Polynomial.X - C c)

noncomputable def legT (axis : Bool) (k c : ℝ) : ℝ[X] :=
  derivative (legS k c) + if axis then C (k ^ 2) * (C (2 / k) - Polynomial.X) else 0

/-- `- (L (1 - x^2) P')' / L`. -/
noncomputable def leg (axis : Bool) (k c : ℝ) (P : ℝ[X]) : ℝ[X] :=
  -(legT axis k c * derivative P + legS k c * derivative (derivative P))

/-- `j (j + 1 + axis) k^2`: `lambda_j` with `k = 2 / h`. -/
def lamv (axis : Bool) (k : ℝ) (j : ℕ) : ℝ := j * (j + 1 + if axis then 1 else 0) * k ^ 2

lemma lamv_nonneg (axis : Bool) (k : ℝ) (j : ℕ) : 0 ≤ lamv axis k j := by
  unfold lamv
  have : (0 : ℝ) ≤ if axis = true then (1 : ℝ) else 0 := by split_ifs <;> norm_num
  positivity

lemma legS_eval (k c x : ℝ) : (legS k c).eval x = 1 - (k * x - c) * (k * x - c) := by
  simp [legS]

lemma legS_deriv (k c : ℝ) :
    derivative (legS k c) = -(C k * (C k * Polynomial.X - C c) + (C k * Polynomial.X - C c) * C k) := by
  simp [legS, Polynomial.derivative_mul]

lemma leg_key {axis : Bool} {k c : ℝ} (hk : k ≠ 0) (hc : axis = true → c = 1) (P : ℝ[X]) :
    derivative (lw axis * legS k c * derivative P) = -(lw axis * leg axis k c P) := by
  unfold leg legT lw
  cases axis with
  | false =>
    simp only [Bool.false_eq_true, if_false, one_mul, add_zero, Polynomial.derivative_mul]
    ring
  | true =>
    have factor : legS k c = Polynomial.X * (C (k ^ 2) * (C (2 / k) - Polynomial.X)) := by
      refine Polynomial.funext fun x => ?_
      simp only [legS_eval, hc rfl, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_sub]
      field_simp
      ring
    simp only [if_true, Polynomial.derivative_mul, Polynomial.derivative_X]
    linear_combination (derivative P) * factor

lemma coeff_X_derivative (P : ℝ[X]) (m : ℕ) : (Polynomial.X * derivative P).coeff m = m * P.coeff m := by
  cases m with
  | zero => simp
  | succ m =>
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
    push_cast
    ring

lemma coeff_X2_derivative (P : ℝ[X]) (m : ℕ) :
    (Polynomial.X ^ 2 * derivative (derivative P)).coeff m = m * ((m : ℝ) - 1) * P.coeff m := by
  match m with
  | 0 => simp [Polynomial.coeff_X_pow_mul']
  | 1 => simp [Polynomial.coeff_X_pow_mul']
  | m + 2 =>
    rw [Polynomial.coeff_X_pow_mul, Polynomial.coeff_derivative, Polynomial.coeff_derivative]
    push_cast
    ring

/-- The coefficients of `leg P` from the degree of `P` on. -/
lemma leg_coeff {axis : Bool} {k c : ℝ} (hk : k ≠ 0) (hc : axis = true → c = 1) (P : ℝ[X]) {j m : ℕ}
    (hP : P.natDegree ≤ j) (hm : j ≤ m) : (leg axis k c P).coeff m = lamv axis k m * P.coeff m := by
  have shape : ∃ t0 s0 s1 : ℝ, legT axis k c = C t0 +
        C (-((2 + if axis then 1 else 0) * k ^ 2)) * Polynomial.X ∧
      legS k c = C s0 + C s1 * Polynomial.X + C (-(k ^ 2)) * Polynomial.X ^ 2 := by
    refine ⟨2 * k * c + (if axis then 2 * k else 0), 1 - c ^ 2, 2 * k * c, ?_, ?_⟩
    · unfold legT
      rw [legS_deriv]
      refine Polynomial.funext fun x => ?_
      cases axis
      · simp only [Bool.false_eq_true, if_false, add_zero, Polynomial.eval_neg, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        ring
      · simp only [if_true, Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        field_simp
        ring
    · refine Polynomial.funext fun x => ?_
      simp only [legS_eval, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_pow]
      ring
  obtain ⟨t0, s0, s1, ht, hs⟩ := shape
  have z1 : P.coeff (m + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have z2 : P.coeff (m + 2) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have z3 : P.coeff (m + 1 + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  unfold leg
  rw [ht, hs]
  simp only [add_mul, mul_assoc, Polynomial.coeff_neg, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    coeff_X_derivative, coeff_X2_derivative, Polynomial.coeff_derivative, z1, z2, z3, zero_mul, mul_zero,
    add_zero, zero_add]
  unfold lamv
  ring

/-- The `x` of the interval `[a, b]` is `k r - c` with these. -/
noncomputable def kof (a b : ℝ) : ℝ := 2 / (b - a)

noncomputable def cof (a b : ℝ) : ℝ := (a + b) / (b - a)

lemma kof_ne {a b : ℝ} (h : a < b) : kof a b ≠ 0 := div_ne_zero two_ne_zero (sub_ne_zero.2 h.ne')

lemma cof_axis {a b : ℝ} (h : a < b) (ha : a = 0) : cof a b = 1 := by
  unfold cof
  rw [ha, zero_add, sub_zero, div_self]
  exact (ha ▸ h).ne'

lemma legS_left {a b : ℝ} (h : a < b) : (legS (kof a b) (cof a b)).eval a = 0 := by
  have : kof a b * a - cof a b = -1 := by
    unfold kof cof
    have := sub_ne_zero.2 h.ne'
    field_simp
    ring
  rw [legS_eval, this]
  ring

lemma legS_right {a b : ℝ} (h : a < b) : (legS (kof a b) (cof a b)).eval b = 0 := by
  have : kof a b * b - cof a b = 1 := by
    unfold kof cof
    have := sub_ne_zero.2 h.ne'
    field_simp
    ring
  rw [legS_eval, this]
  ring

/-- `-1 <= x <= 1` on the interval: `0 <= 1 - x^2 <= 1`, and `> 0` inside. -/
lemma legS_bounds {a b x : ℝ} (h : a < b) (hx : x ∈ Set.Icc a b) :
    0 ≤ (legS (kof a b) (cof a b)).eval x ∧ (legS (kof a b) (cof a b)).eval x ≤ 1 := by
  have pos : 0 < b - a := sub_pos.2 h
  have e : kof a b * x - cof a b = (2 * x - a - b) / (b - a) := by
    unfold kof cof
    ring
  have l : -1 ≤ (2 * x - a - b) / (b - a) := by
    rw [le_div_iff₀ pos]
    linarith [hx.1]
  have u : (2 * x - a - b) / (b - a) ≤ 1 := by
    rw [div_le_one pos]
    linarith [hx.2]
  rw [legS_eval, e]
  constructor
  · nlinarith
  · nlinarith [mul_self_nonneg ((2 * x - a - b) / (b - a))]

lemma legS_pos {a b x : ℝ} (h : a < b) (hx : x ∈ Set.Ioo a b) : 0 < (legS (kof a b) (cof a b)).eval x := by
  have pos : 0 < b - a := sub_pos.2 h
  have e : kof a b * x - cof a b = (2 * x - a - b) / (b - a) := by
    unfold kof cof
    ring
  have l : -1 < (2 * x - a - b) / (b - a) := by
    rw [lt_div_iff₀ pos]
    linarith [hx.1]
  have u : (2 * x - a - b) / (b - a) < 1 := by
    rw [div_lt_one pos]
    linarith [hx.2]
  rw [legS_eval, e]
  nlinarith

lemma lw_eval_nonneg {axis : Bool} {a x : ℝ} (ha : 0 ≤ a) (hx : a ≤ x) : 0 ≤ (lw axis).eval x := by
  unfold lw
  split_ifs
  · rw [Polynomial.eval_X]
    linarith
  · simp

lemma leg_ip {axis : Bool} {a b : ℝ} (h : a < b) (ha : axis = true → a = 0) (P Q : ℝ[X]) :
    ip a b (lw axis) (leg axis (kof a b) (cof a b) P) Q =
      ip a b (lw axis * legS (kof a b) (cof a b)) (derivative P) (derivative Q) := by
  have key := leg_key (axis := axis) (kof_ne h) (fun x => cof_axis h (ha x)) P
  have d := pint_deriv a b (lw axis * legS (kof a b) (cof a b) * derivative P * Q)
  rw [Polynomial.derivative_mul, key, map_add] at d
  simp only [Polynomial.eval_mul, legS_left h, legS_right h, mul_zero, zero_mul, sub_self, neg_mul,
    map_neg] at d
  unfold ip
  linarith

namespace OrthoBasis

variable {axis : Bool} {a b : ℝ} {p : ℕ → ℝ[X]}

/-- **The equation of Legendre (Jacobi on an axis cell)**, derived from orthogonality. -/
lemma eigen (h : OrthoBasis a b (lw axis) p) (ha : axis = true → a = 0) (j : ℕ) :
    leg axis (kof a b) (cof a b) (p j) = lamv axis (kof a b) j • p j := by
  have coeff : ∀ i m, i ≤ m → (leg axis (kof a b) (cof a b) (p i)).coeff m =
      lamv axis (kof a b) m * (p i).coeff m := fun i m hm =>
    leg_coeff (kof_ne h.lt) (fun x => cof_axis h.lt (ha x)) (p i) (h.natDeg i).le hm
  have low : (leg axis (kof a b) (cof a b) (p j) - lamv axis (kof a b) j • p j).degree < j := by
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    rw [Polynomial.coeff_sub, Polynomial.coeff_smul, smul_eq_mul, coeff j m hm]
    rcases eq_or_lt_of_le hm with e | e
    · rw [← e, sub_self]
    · rw [h.coeff_above e, mul_zero, mul_zero, sub_zero]
  have zero : leg axis (kof a b) (cof a b) (p j) - lamv axis (kof a b) j • p j = 0 := by
    rw [h.expand j _ low]
    refine Finset.sum_eq_zero fun i hi => ?_
    have ij := Finset.mem_range.1 hi
    have other : (leg axis (kof a b) (cof a b) (p i)).degree < j := by
      rw [Polynomial.degree_lt_iff_coeff_zero]
      intro m hm
      rw [coeff i m (by omega), h.coeff_above (by omega), mul_zero]
    have e : ip a b (lw axis) (leg axis (kof a b) (cof a b) (p j)) (p i) = 0 := by
      rw [leg_ip h.lt ha, ip_comm, ← leg_ip h.lt ha]
      exact h.ip_low other
    rw [ip_sub_left, ip_smul_left, e, h.orth, if_neg (by omega), mul_zero, sub_self, zero_smul]
  exact sub_eq_zero.1 zero

/-- `(L (1 - x^2) p_j')' = - lambda_j L p_j`. -/
lemma deriv_sigma (h : OrthoBasis a b (lw axis) p) (ha : axis = true → a = 0) (j : ℕ) :
    derivative (lw axis * legS (kof a b) (cof a b) * derivative (p j)) =
      -(lamv axis (kof a b) j • (lw axis * p j)) := by
  rw [leg_key (kof_ne h.lt) (fun x => cof_axis h.lt (ha x)), h.eigen ha, mul_smul_comm]

/-- The Gram matrix of the derivatives for the weight `L (1 - x^2)`. -/
lemma orth_deriv (h : OrthoBasis a b (lw axis) p) (ha : axis = true → a = 0) (i j : ℕ) :
    ip a b (lw axis * legS (kof a b) (cof a b)) (derivative (p i)) (derivative (p j)) =
      if i = j then lamv axis (kof a b) i else 0 := by
  rw [← leg_ip h.lt ha, h.eigen ha, ip_smul_left, h.orth, mul_ite, mul_one, mul_zero]

end OrthoBasis

/-! ### Such bases exist -/

/-- Gram-Schmidt on `1, r, r^2, ...`. -/
noncomputable def gsq (a b : ℝ) (w : ℝ[X]) (n : ℕ) : ℝ[X] :=
  let q := Polynomial.X ^ n - ∑ i : Fin n, ip a b w (Polynomial.X ^ n) (gsq a b w i.val) • gsq a b w i.val
  C ((Real.sqrt (ip a b w q q))⁻¹) * q
termination_by n
decreasing_by all_goals exact i.isLt

theorem exists_orthoBasis {a b : ℝ} (hab : a < b) (w : ℝ[X]) (nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ w.eval x)
    (pos : ∀ x ∈ Set.Ioo a b, 0 < w.eval x) : ∃ p, OrthoBasis a b w p := by
  have step : ∀ n, (gsq a b w n).degree = n ∧ ip a b w (gsq a b w n) (gsq a b w n) = 1 ∧
      ∀ i < n, ip a b w (gsq a b w n) (gsq a b w i) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have orth : ∀ i < n, ∀ k < n, ip a b w (gsq a b w k) (gsq a b w i) = if k = i then 1 else 0 := by
        intro i hi k hk
        rcases lt_trichotomy k i with h | h | h
        · rw [ip_comm, (ih i hi).2.2 k h, if_neg h.ne]
        · rw [h, (ih i hi).2.1, if_pos rfl]
        · rw [(ih k hk).2.2 i h, if_neg h.ne']
      set S := ∑ i : Fin n, ip a b w (Polynomial.X ^ n) (gsq a b w i.val) • gsq a b w i.val with hS
      set q := Polynomial.X ^ n - S with hq
      have low : S.degree < n := by
        rw [Polynomial.degree_lt_iff_coeff_zero]
        intro m hm
        rw [hS, Polynomial.finsetSum_coeff]
        refine Finset.sum_eq_zero fun i _ => ?_
        have hi := i.isLt
        have : (gsq a b w i.val).natDegree = i.val := Polynomial.natDegree_eq_of_degree_eq_some (ih _ hi).1
        rw [Polynomial.coeff_smul, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), smul_zero]
      have dq : q.degree = n := by
        rw [hq, Polynomial.degree_sub_eq_left_of_degree_lt, Polynomial.degree_X_pow]
        rw [Polynomial.degree_X_pow]
        exact low
      have q0 : q ≠ 0 := fun e => by simpa [e] using dq
      have N : 0 < ip a b w q q := sq_pos_of_ne hab w q nonneg pos q0
      have r : 0 < Real.sqrt (ip a b w q q) := Real.sqrt_pos.2 N
      have en : gsq a b w n = (Real.sqrt (ip a b w q q))⁻¹ • q := by
        conv_lhs => rw [gsq]
        rw [Polynomial.smul_eq_C_mul]
      refine ⟨?_, ?_, fun i hi => ?_⟩
      · rw [en, Polynomial.smul_eq_C_mul, Polynomial.degree_C_mul (inv_ne_zero r.ne'), dq]
      · rw [en, ip_smul_left, ip_comm a b w q ((Real.sqrt (ip a b w q q))⁻¹ • q), ip_smul_left]
        have s := Real.mul_self_sqrt N.le
        field_simp
        rw [sq]
        exact s.symm
      · have z : ip a b w q (gsq a b w i) = 0 := by
          rw [hq, ip_sub_left, hS, ip_sum_left]
          rw [Finset.sum_eq_single (⟨i, hi⟩ : Fin n)]
          · rw [orth i hi i hi, if_pos rfl, mul_one, sub_self]
          · intro k _ hk
            rw [orth i hi k.val k.isLt, if_neg (fun e => hk (Fin.ext e)), mul_zero]
          · exact fun h => absurd (Finset.mem_univ _) h
        rw [en, ip_smul_left, z, mul_zero]
  refine ⟨gsq a b w, hab, fun j => (step j).1, fun i j => ?_⟩
  rcases lt_trichotomy i j with h | h | h
  · rw [ip_comm, (step j).2.2 i h, if_neg h.ne]
  · rw [h, (step j).2.1, if_pos rfl]
  · rw [(step i).2.2 j h, if_neg h.ne']

end cells.cell_geometry

#print axioms cells.cell_geometry.OrthoBasis.eigen
#print axioms cells.cell_geometry.exists_orthoBasis
