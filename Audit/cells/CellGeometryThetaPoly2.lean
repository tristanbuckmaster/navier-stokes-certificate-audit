import Mathlib

/-!
Neutral lemmas about real polynomials and integrals, second part, used by the proof about
`CellGeometry._construct_theta` (`cell_geometry.md`, lines 204-268). They do not refer to the program.
* `triangular`: two triangular matrices made of an orthonormal family and its derivatives are invertible;
* `ibpExpand`: integration by parts, with the derivative of the polynomial written in an orthonormal basis;
* `changeBasis`: `x P` in an orthonormal basis.
-/

open Polynomial MeasureTheory
open scoped Matrix

noncomputable section
namespace cells.cell_geometry.poly

lemma h_ne_zero {p : ℝ[X]} {j : ℕ} (hp : p.degree = j) : p ≠ 0 := by
  intro h
  rw [h, degree_zero] at hp
  exact WithBot.bot_ne_coe hp

lemma h_natDegree {p : ℝ[X]} {j : ℕ} (hp : p.degree = j) : p.natDegree = j :=
  natDegree_eq_of_degree_eq_some hp

lemma h_coeff_ne_zero {p : ℝ[X]} {j : ℕ} (hp : p.degree = j) : p.coeff j ≠ 0 := by
  have h1 : p.natDegree = j := h_natDegree hp
  rw [← h1, coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr (h_ne_zero hp)

lemma h_degree_lt_of_coeff_zero {P : ℝ[X]} {n : ℕ}
    (h : ∀ m : ℕ, n ≤ m → P.coeff m = 0) : P.degree < n := by
  by_cases hP : P = 0
  · rw [hP, degree_zero]
    exact WithBot.bot_lt_coe n
  · rw [degree_eq_natDegree hP]
    apply WithBot.coe_lt_coe.mpr
    by_contra hge
    have hle : n ≤ P.natDegree := Nat.le_of_not_lt hge
    have hc : P.coeff P.natDegree = 0 := h P.natDegree hle
    rw [coeff_natDegree] at hc
    exact leadingCoeff_ne_zero.mpr hP hc

lemma h_coeff_zero_of_degree_lt {P : ℝ[X]} {n m : ℕ}
    (h : P.degree < n) (hm : n ≤ m) : P.coeff m = 0 := by
  by_cases hP : P = 0
  · simp [hP]
  · rw [degree_eq_natDegree hP] at h
    exact coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (WithBot.coe_lt_coe.mp h) hm)

lemma h_exists_comb (p : ℕ → ℝ[X]) (hp : ∀ j, (p j).degree = j) :
    ∀ (n : ℕ) (P : ℝ[X]), P.degree < n →
      ∃ c : ℕ → ℝ, P = ∑ i ∈ Finset.range n, C (c i) * p i := by
  intro n
  induction n with
  | zero =>
    intro P hP
    have hP0 : P = 0 := by
      ext m
      simp [h_coeff_zero_of_degree_lt hP (Nat.zero_le m)]
    exact ⟨fun _ => 0, by simp [hP0]⟩
  | succ n ih =>
    intro P hP
    let α : ℝ := P.coeff n / (p n).coeff n
    let Q : ℝ[X] := P - C α * p n
    have hQ : Q.degree < n := by
      apply h_degree_lt_of_coeff_zero
      intro m hm
      simp only [Q, coeff_sub, coeff_C_mul]
      by_cases hmn : m = n
      · rw [hmn]
        have hpn : (p n).coeff n ≠ 0 := h_coeff_ne_zero (hp n)
        dsimp only [α]
        rw [div_mul_cancel₀ _ hpn, sub_self]
      · have hgt : n + 1 ≤ m := Nat.succ_le_of_lt (lt_of_le_of_ne hm (Ne.symm hmn))
        have hPm : P.coeff m = 0 := h_coeff_zero_of_degree_lt hP hgt
        have hpm : (p n).coeff m = 0 := by
          apply coeff_eq_zero_of_natDegree_lt
          rw [h_natDegree (hp n)]
          exact lt_of_le_of_ne hm (Ne.symm hmn)
        simp [hPm, hpm]
    obtain ⟨c, hc⟩ := ih Q hQ
    refine ⟨fun i => if i = n then α else c i, ?_⟩
    rw [Finset.sum_range_succ]
    have hsum : ∑ i ∈ Finset.range n, C (if i = n then α else c i) * p i =
        ∑ i ∈ Finset.range n, C (c i) * p i := by
      apply Finset.sum_congr rfl
      intro i hi
      have hne : i ≠ n := ne_of_lt (Finset.mem_range.mp hi)
      rw [if_neg hne]
    rw [hsum, ← hc]
    simp only [if_true]
    exact (sub_add_cancel P (C α * p n)).symm

lemma h_eval_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert hi, eval_add, ih]

lemma h_integral_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (s : Finset ι) (f : ι → ℝ → E) (hf : ∀ i ∈ s, Continuous (f i)) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hfi : Continuous (f i) := hf i (Finset.mem_insert_self i s)
    have hfs : Continuous (fun x => ∑ j ∈ s, f j x) :=
      continuous_finset_sum s (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hfi.intervalIntegrable a b) (hfs.intervalIntegrable a b),
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

lemma h_integral_comb (a b : ℝ) (w : ℝ[X]) (p : ℕ → ℝ[X])
    (horth : ∀ i j, ∫ x in a..b, (w * p i * p j).eval x = if i = j then 1 else 0)
    (n : ℕ) (c : ℕ → ℝ) (j : ℕ) :
    ∫ x in a..b, (w * (∑ i ∈ Finset.range n, C (c i) * p i) * p j).eval x =
      if j < n then c j else 0 := by
  have hpoint : (fun x => (w * (∑ i ∈ Finset.range n, C (c i) * p i) * p j).eval x) =
      fun x => ∑ i ∈ Finset.range n, c i * (w * p i * p j).eval x := by
    ext x
    rw [eval_mul, eval_mul, h_eval_sum, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [eval_mul, eval_C, eval_mul, eval_mul]
    ring
  rw [hpoint, h_integral_sum]
  · have hterm : ∀ i ∈ Finset.range n,
        (∫ x in a..b, c i * (w * p i * p j).eval x) = if i = j then c i else 0 := by
      intro i _
      rw [intervalIntegral.integral_const_mul, horth i j]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [Finset.mem_range]
  · intro i _
    exact continuous_const.mul (w * p i * p j).continuous

lemma h_expand (a b : ℝ) (w : ℝ[X]) (p : ℕ → ℝ[X])
    (hp : ∀ j, (p j).degree = j)
    (horth : ∀ i j, ∫ x in a..b, (w * p i * p j).eval x = if i = j then 1 else 0)
    (n : ℕ) (P : ℝ[X]) (hP : P.degree < n) :
    P = ∑ i ∈ Finset.range n, C (∫ x in a..b, (w * P * p i).eval x) * p i := by
  obtain ⟨c, hc⟩ := h_exists_comb p hp n P hP
  conv_lhs => rw [hc]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j < n := Finset.mem_range.mp hj
  have hint := h_integral_comb a b w p horth n c j
  rw [← hc, if_pos hjn] at hint
  rw [hint]

lemma h_orth_of_degree_lt (a b : ℝ) (w : ℝ[X]) (p : ℕ → ℝ[X])
    (hp : ∀ j, (p j).degree = j)
    (horth : ∀ i j, ∫ x in a..b, (w * p i * p j).eval x = if i = j then 1 else 0)
    (k : ℕ) (P : ℝ[X]) (hP : P.degree < k) :
    ∫ x in a..b, (w * p k * P).eval x = 0 := by
  obtain ⟨c, hc⟩ := h_exists_comb p hp k P hP
  have hcomm : (fun x => (w * p k * P).eval x) = fun x => (w * P * p k).eval x := by
    ext x
    simp only [eval_mul]
    ring
  rw [hcomm, hc]
  have hint := h_integral_comb a b w p horth k c k
  rw [if_neg (lt_irrefl k)] at hint
  exact hint

lemma h_orth_one (a b : ℝ) (p : ℕ → ℝ[X])
    (horth : ∀ i j, ∫ x in a..b, (p i).eval x * (p j).eval x = if i = j then 1 else 0) :
    ∀ i j, ∫ x in a..b, (1 * p i * p j).eval x = if i = j then 1 else 0 := by
  intro i j
  simpa [one_mul, eval_mul] using horth i j

lemma h_deriv_degree_lt {q : ℝ[X]} {k l : ℕ} (hq : q.degree = k) (hkl : k ≤ l) :
    (derivative q).degree < l := by
  apply h_degree_lt_of_coeff_zero
  intro m hm
  rw [coeff_derivative]
  have h0 : q.coeff (m + 1) = 0 := by
    apply coeff_eq_zero_of_natDegree_lt
    rw [h_natDegree hq]
    omega
  simp [h0]

lemma h_X_deriv_degree_lt {q : ℝ[X]} {k l : ℕ} (hq : q.degree = k) (hkl : k < l) :
    (X * derivative q).degree < (l : WithBot ℕ) := by
  apply h_degree_lt_of_coeff_zero
  intro m hm
  cases m with
  | zero => omega
  | succ m =>
    rw [coeff_X_mul, coeff_derivative]
    have h0 : q.coeff (m + 1) = 0 := by
      apply coeff_eq_zero_of_natDegree_lt
      rw [h_natDegree hq]
      omega
    simp [h0]

lemma h_diag_deriv_ne_zero (a b : ℝ) (w : ℝ[X]) (p : ℕ → ℝ[X])
    (hp : ∀ j, (p j).degree = j)
    (horth : ∀ i j, ∫ x in a..b, (w * p i * p j).eval x = if i = j then 1 else 0)
    (i : ℕ) :
    ∫ x in a..b, (w * p i * derivative (p (i + 1))).eval x ≠ 0 := by
  let c : ℝ := ((i : ℝ) + 1) * (p (i + 1)).coeff (i + 1) / (p i).coeff i
  have hpi : (p i).coeff i ≠ 0 := h_coeff_ne_zero (hp i)
  have hpi1 : (p (i + 1)).coeff (i + 1) ≠ 0 := h_coeff_ne_zero (hp (i + 1))
  have hi1 : (i : ℝ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
  have hc : c ≠ 0 := div_ne_zero (mul_ne_zero hi1 hpi1) hpi
  let R : ℝ[X] := derivative (p (i + 1)) - C c * p i
  have hR : R.degree < i := by
    apply h_degree_lt_of_coeff_zero
    intro m hm
    simp only [R, coeff_sub, coeff_derivative, coeff_C_mul]
    by_cases hmi : m = i
    · rw [hmi]
      dsimp only [c]
      rw [div_mul_cancel₀ _ hpi]
      push_cast
      ring
    · have h1 : (p (i + 1)).coeff (m + 1) = 0 := by
        apply coeff_eq_zero_of_natDegree_lt
        rw [h_natDegree (hp (i + 1))]
        omega
      have h2 : (p i).coeff m = 0 := by
        apply coeff_eq_zero_of_natDegree_lt
        rw [h_natDegree (hp i)]
        omega
      simp [h1, h2]
  have hsplit : (fun x => (w * p i * derivative (p (i + 1))).eval x) =
      fun x => c * (w * p i * p i).eval x + (w * p i * R).eval x := by
    ext x
    have hdeq : derivative (p (i + 1)) = R + C c * p i :=
      (sub_add_cancel (derivative (p (i + 1))) (C c * p i)).symm
    conv_lhs => rw [hdeq]
    simp only [eval_mul, eval_add, eval_C]
    ring
  have i1 : IntervalIntegrable (fun x => c * (w * p i * p i).eval x) volume a b :=
    (continuous_const.mul (w * p i * p i).continuous).intervalIntegrable a b
  have i2 : IntervalIntegrable (fun x => (w * p i * R).eval x) volume a b :=
    (w * p i * R).continuous.intervalIntegrable a b
  rw [hsplit]
  erw [intervalIntegral.integral_add i1 i2]
  rw [intervalIntegral.integral_const_mul, horth i i, if_pos rfl,
    h_orth_of_degree_lt a b w p hp horth i R hR]
  simpa using hc

lemma h_diag_X_deriv_ne_zero (a b : ℝ) (w : ℝ[X]) (p : ℕ → ℝ[X])
    (hp : ∀ j, (p j).degree = j)
    (horth : ∀ i j, ∫ x in a..b, (w * p i * p j).eval x = if i = j then 1 else 0)
    (i : ℕ) :
    ∫ x in a..b, (w * p (i + 1) * (X * derivative (p (i + 1)))).eval x ≠ 0 := by
  let c : ℝ := (i : ℝ) + 1
  have hc : c ≠ 0 := by
    show (i : ℝ) + 1 ≠ 0
    positivity
  let R : ℝ[X] := X * derivative (p (i + 1)) - C c * p (i + 1)
  have hR : R.degree < i + 1 := by
    apply h_degree_lt_of_coeff_zero
    intro m hm
    cases m with
    | zero => exact absurd (show i + 1 ≤ 0 from hm) (Nat.not_succ_le_zero _)
    | succ m =>
      have hm' : i + 1 ≤ m + 1 := hm
      simp only [R, coeff_sub, coeff_X_mul, coeff_derivative, coeff_C_mul]
      by_cases hmi : m = i
      · rw [hmi]
        dsimp only [c]
        push_cast
        ring
      · have h1 : (p (i + 1)).coeff (m + 1) = 0 := by
          apply coeff_eq_zero_of_natDegree_lt
          rw [h_natDegree (hp (i + 1))]
          omega
        simp [h1]
  have hsplit : (fun x => (w * p (i + 1) * (X * derivative (p (i + 1)))).eval x) =
      fun x => c * (w * p (i + 1) * p (i + 1)).eval x + (w * p (i + 1) * R).eval x := by
    ext x
    have hdeq : X * derivative (p (i + 1)) = R + C c * p (i + 1) :=
      (sub_add_cancel (X * derivative (p (i + 1))) (C c * p (i + 1))).symm
    conv_lhs => rw [hdeq]
    simp only [eval_mul, eval_add, eval_C]
    ring
  have i1 : IntervalIntegrable (fun x => c * (w * p (i + 1) * p (i + 1)).eval x) volume a b :=
    (continuous_const.mul (w * p (i + 1) * p (i + 1)).continuous).intervalIntegrable a b
  have i2 : IntervalIntegrable (fun x => (w * p (i + 1) * R).eval x) volume a b :=
    (w * p (i + 1) * R).continuous.intervalIntegrable a b
  rw [hsplit]
  erw [intervalIntegral.integral_add i1 i2]
  rw [intervalIntegral.integral_const_mul, horth (i + 1) (i + 1), if_pos rfl,
    h_orth_of_degree_lt a b w p hp horth (i + 1) R hR]
  simpa using hc

theorem triangular :
  ∀ (a b : ℝ) (w : ℝ[X]) (p : ℕ → ℝ[X]), (∀ j, (p j).degree = j) →
    (∀ i j, ∫ x in a..b, (w * p i * p j).eval x = if i = j then 1 else 0) → ∀ n : ℕ,
    IsUnit (Matrix.of fun i l : Fin n => ∫ x in a..b, (w * p l * derivative (p (i + 1))).eval x).det ∧
    IsUnit (Matrix.of fun i l : Fin n =>
      ∫ x in a..b, (w * p (l + 1) * (X * derivative (p (i + 1)))).eval x).det := by
  intro a b w p hp horth n
  constructor
  · rw [isUnit_iff_ne_zero, Matrix.det_of_lowerTriangular]
    · exact Finset.prod_ne_zero_iff.mpr fun i _ => h_diag_deriv_ne_zero a b w p hp horth i
    · intro i l hlt
      have hil : (i : ℕ) < (l : ℕ) := OrderDual.toDual_lt_toDual.mp hlt
      exact h_orth_of_degree_lt a b w p hp horth l (derivative (p ((i : ℕ) + 1)))
        (h_deriv_degree_lt (hp ((i : ℕ) + 1)) (Nat.succ_le_of_lt hil))
  · rw [isUnit_iff_ne_zero, Matrix.det_of_lowerTriangular]
    · exact Finset.prod_ne_zero_iff.mpr fun i _ => h_diag_X_deriv_ne_zero a b w p hp horth i
    · intro i l hlt
      have hil : (i : ℕ) < (l : ℕ) := OrderDual.toDual_lt_toDual.mp hlt
      exact h_orth_of_degree_lt a b w p hp horth ((l : ℕ) + 1) (X * derivative (p ((i : ℕ) + 1)))
        (h_X_deriv_degree_lt (hp ((i : ℕ) + 1)) (Nat.succ_lt_succ hil))

theorem ibpExpand :
  ∀ (a b : ℝ), a < b → ∀ p : ℕ → ℝ[X], (∀ j, (p j).degree = j) →
    (∀ i j, ∫ x in a..b, (p i).eval x * (p j).eval x = if i = j then 1 else 0) →
    ∀ (u u' : ℝ → ℂ), Continuous u' → (∀ x, HasDerivAt u (u' x) x) →
    ∀ (n : ℕ) (P : ℝ[X]), (derivative P).degree < n →
      ∫ x in a..b, ((P.eval x : ℝ) : ℂ) * u' x = ((P.eval b : ℝ) : ℂ) * u b - ((P.eval a : ℝ) : ℂ) * u a -
        ∑ m : Fin n, ((∫ x in a..b, (p m).eval x * (derivative P).eval x : ℝ) : ℂ) *
          ∫ x in a..b, (((p m).eval x : ℝ) : ℂ) * u x := by
  intro a b _ p hp horth u u' hu' hu n P hdeg
  have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu x).continuousAt
  have hcont1 : Continuous (fun x : ℝ => (((derivative P).eval x : ℝ) : ℂ) * u x) :=
    (Complex.continuous_ofReal.comp (derivative P).continuous).mul hu_cont
  have hcont2 : Continuous (fun x : ℝ => ((P.eval x : ℝ) : ℂ) * u' x) :=
    (Complex.continuous_ofReal.comp P.continuous).mul hu'
  have hftc : ∫ x in a..b, ((((derivative P).eval x : ℝ) : ℂ) * u x + ((P.eval x : ℝ) : ℂ) * u' x) =
      ((P.eval b : ℝ) : ℂ) * u b - ((P.eval a : ℝ) : ℂ) * u a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => ((P.eval x : ℝ) : ℂ) * u x)
      (fun x _ => (P.hasDerivAt x).ofReal_comp.mul (hu x))
      ((hcont1.add hcont2).intervalIntegrable a b)
  have hibp : ∫ x in a..b, ((P.eval x : ℝ) : ℂ) * u' x =
      ((P.eval b : ℝ) : ℂ) * u b - ((P.eval a : ℝ) : ℂ) * u a -
      ∫ x in a..b, (((derivative P).eval x : ℝ) : ℂ) * u x := by
    rw [← hftc, intervalIntegral.integral_add (hcont1.intervalIntegrable a b)
      (hcont2.intervalIntegrable a b)]
    ring
  rw [hibp]
  congr 1
  have hexp : derivative P =
      ∑ m ∈ Finset.range n, C (∫ t in a..b, (1 * derivative P * p m).eval t) * p m :=
    h_expand a b 1 p hp (h_orth_one a b p horth) n (derivative P) hdeg
  have hcoeff : ∀ m : ℕ, ∫ t in a..b, (1 * derivative P * p m).eval t =
      ∫ t in a..b, (p m).eval t * (derivative P).eval t := by
    intro m
    congr 1
    ext t
    simp only [one_mul, eval_mul]
    ring
  have hpt : (fun x : ℝ => (((derivative P).eval x : ℝ) : ℂ) * u x) =
      fun x : ℝ => ∑ m ∈ Finset.range n,
        ((∫ t in a..b, (p m).eval t * (derivative P).eval t : ℝ) : ℂ) *
        ((((p m).eval x : ℝ) : ℂ) * u x) := by
    ext x
    conv_lhs => rw [hexp]
    rw [h_eval_sum]
    push_cast
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m _
    rw [eval_mul, eval_C, hcoeff m]
    push_cast
    ring
  rw [hpt, h_integral_sum]
  · rw [Fin.sum_univ_eq_sum_range (fun m : ℕ =>
      ((∫ x in a..b, (p m).eval x * (derivative P).eval x : ℝ) : ℂ) *
        ∫ x in a..b, (((p m).eval x : ℝ) : ℂ) * u x)]
    apply Finset.sum_congr rfl
    intro m _
    rw [intervalIntegral.integral_const_mul]
  · intro m _
    exact continuous_const.mul ((Complex.continuous_ofReal.comp (p m).continuous).mul hu_cont)

theorem changeBasis :
  ∀ (a b : ℝ) (W : ℕ → ℝ[X]), (∀ j, (W j).degree = j) →
    (∀ i j, ∫ x in a..b, (W i).eval x * (W j).eval x = if i = j then 1 else 0) →
    ∀ (n N : ℕ) (P : ℝ[X]), P.natDegree + 1 < n → n ≤ N →
      X * P = ∑ l : Fin n, C (∑ m : Fin N, (∫ x in a..b, (W l).eval x * (x * (W m).eval x)) *
        ∫ x in a..b, (W m).eval x * P.eval x) * W l := by
  intro a b W hW horth n N P hn hnN
  have horth1 := h_orth_one a b W horth
  have hPN : P.degree < N := by
    apply h_degree_lt_of_coeff_zero
    intro m hm
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hXPn : (X * P).degree < (n : WithBot ℕ) := by
    apply h_degree_lt_of_coeff_zero
    intro m hm
    cases m with
    | zero => omega
    | succ m =>
      rw [coeff_X_mul]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hPexp : P = ∑ m ∈ Finset.range N, C (∫ x in a..b, (1 * P * W m).eval x) * W m :=
    h_expand a b 1 W hW horth1 N P hPN
  have hXPexp : X * P = ∑ l ∈ Finset.range n, C (∫ x in a..b, (1 * (X * P) * W l).eval x) * W l :=
    h_expand a b 1 W hW horth1 n (X * P) hXPn
  have hcm : ∀ m : ℕ, ∫ x in a..b, (1 * P * W m).eval x =
      ∫ x in a..b, (W m).eval x * P.eval x := by
    intro m
    congr 1
    ext x
    simp only [one_mul, eval_mul]
    ring
  rw [hXPexp]
  rw [Fin.sum_univ_eq_sum_range (fun l : ℕ =>
    C (∑ m : Fin N, (∫ x in a..b, (W l).eval x * (x * (W m).eval x)) *
      ∫ x in a..b, (W m).eval x * P.eval x) * W l)]
  apply Finset.sum_congr rfl
  intro l _
  apply congrArg (fun r : ℝ => C r * W l)
  rw [Fin.sum_univ_eq_sum_range (fun m : ℕ =>
    (∫ x in a..b, (W l).eval x * (x * (W m).eval x)) *
      ∫ x in a..b, (W m).eval x * P.eval x)]
  have hpt : (fun x : ℝ => (1 * (X * P) * W l).eval x) =
      fun x : ℝ => ∑ m ∈ Finset.range N,
        (∫ t in a..b, (W m).eval t * P.eval t) * ((W l).eval x * (x * (W m).eval x)) := by
    ext x
    conv_lhs => rw [hPexp]
    rw [one_mul, eval_mul, eval_mul, eval_X, h_eval_sum, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m _
    rw [eval_mul, eval_C, hcm m]
    ring
  rw [hpt, h_integral_sum]
  · apply Finset.sum_congr rfl
    intro m _
    rw [intervalIntegral.integral_const_mul, mul_comm]
  · intro m _
    exact continuous_const.mul ((W l).continuous.mul (continuous_id.mul (W m).continuous))

end cells.cell_geometry.poly
end

#print axioms cells.cell_geometry.poly.triangular
#print axioms cells.cell_geometry.poly.ibpExpand
#print axioms cells.cell_geometry.poly.changeBasis
