import Mathlib

/-!
Neutral lemmas about real polynomials and integrals, used by the proof about `CellGeometry._construct_theta`
(`cell_geometry.md`, lines 204-268). They do not refer to the program.
* `derivNe`: the derivative of a polynomial orthogonal to all lower degrees on `[a, b]` has no zero at `x0 <= a`;
* `eulerKernel`: the matrix of `P -> P - x P'` between two ranges of degrees has no kernel;
* `potential`: a stream function on a rectangle.
-/

open Polynomial MeasureTheory
open scoped Matrix

noncomputable section
namespace cells.cell_geometry.poly

lemma h_integral_pos_of_continuous {a b : ℝ} {f : ℝ → ℝ}
    (hf : Continuous f) (hnonneg : ∀ x ∈ Set.Icc a b, 0 ≤ f x)
    (hpos : ∃ c ∈ Set.Ioo a b, 0 < f c) :
    0 < ∫ x in a..b, f x := by
  rcases hpos with ⟨c, ⟨hac, hcb⟩, hfc⟩
  have hfc_cont : ContinuousAt f c := hf.continuousAt
  have hcont := Metric.continuousAt_iff.mp hfc_cont (f c / 2) (by linarith)
  rcases hcont with ⟨δ, hδ, hball⟩
  let r : ℝ := min (δ / 2) (min ((c - a) / 2) ((b - c) / 2))
  have hr_pos : 0 < r := by
    simp only [r]
    exact lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hr_lt_δ : r < δ := by
    have h1 : r ≤ δ / 2 := min_le_left _ _
    linarith
  have hcr_a : a ≤ c - r := by
    have h1 : r ≤ min ((c - a) / 2) ((b - c) / 2) := min_le_right _ _
    have h2 : r ≤ (c - a) / 2 := le_trans h1 (min_le_left _ _)
    linarith
  have hcr_b : c + r ≤ b := by
    have h1 : r ≤ min ((c - a) / 2) ((b - c) / 2) := min_le_right _ _
    have h2 : r ≤ (b - c) / 2 := le_trans h1 (min_le_right _ _)
    linarith
  have hmid_le : ∀ x ∈ Set.Icc (c - r) (c + r), f c / 2 ≤ f x := by
    intro x hx
    have hdist : dist x c < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1, hx.2]
    have hfdist : dist (f x) (f c) < f c / 2 := hball hdist
    rw [Real.dist_eq, abs_lt] at hfdist
    linarith [hfdist.1]
  have h1 : 0 ≤ ∫ x in a..(c - r), f x :=
    intervalIntegral.integral_nonneg hcr_a (fun x hx => hnonneg x ⟨hx.1, by linarith [hx.2]⟩)
  have h3 : 0 ≤ ∫ x in (c + r)..b, f x :=
    intervalIntegral.integral_nonneg hcr_b (fun x hx => hnonneg x ⟨by linarith [hx.1], hx.2⟩)
  have h2 : ∫ _ in (c - r)..(c + r), (f c / 2) ≤ ∫ x in (c - r)..(c + r), f x :=
    intervalIntegral.integral_mono_on (by linarith)
      (continuous_const.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _) hmid_le
  have hconst : ∫ _ in (c - r)..(c + r), (f c / 2) = r * f c := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hadd1 : (∫ x in a..(c - r), f x) + (∫ x in (c - r)..(c + r), f x) =
      ∫ x in a..(c + r), f x :=
    intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable a (c - r)) (hf.intervalIntegrable (c - r) (c + r))
  have hadd2 : (∫ x in a..(c + r), f x) + (∫ x in (c + r)..b, f x) =
      ∫ x in a..b, f x :=
    intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable a (c + r)) (hf.intervalIntegrable (c + r) b)
  have hrf : 0 < r * f c := mul_pos hr_pos hfc
  linarith

lemma h_ne_zero_of_degree_eq {q : ℝ[X]} {k : ℕ} (hq : q.degree = k) : q ≠ 0 := by
  intro h
  rw [h, Polynomial.degree_zero] at hq
  exact WithBot.bot_ne_coe hq

lemma h_natDegree_eq {q : ℝ[X]} {k : ℕ} (hq : q.degree = k) : q.natDegree = k :=
  Polynomial.natDegree_eq_of_degree_eq_some hq

lemma h_coeff_sum {α : Type*} [DecidableEq α] (s : Finset α) (g : α → ℝ[X]) (m : ℕ) :
    (∑ i ∈ s, g i).coeff m = ∑ i ∈ s, (g i).coeff m := by
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro j s hj ih
    rw [Finset.sum_insert hj, Finset.sum_insert hj, Polynomial.coeff_add, ih]

lemma h_derivative_linear_comb {α : Type*} [DecidableEq α] (s : Finset α)
    (c : α → ℝ) (g : α → ℝ[X]) :
    derivative (∑ i ∈ s, C (c i) * g i) = ∑ i ∈ s, C (c i) * derivative (g i) := by
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro j s hj ih
    rw [Finset.sum_insert hj, Finset.sum_insert hj, Polynomial.derivative_add, ih]
    simp [Polynomial.derivative_mul, Polynomial.derivative_C]

lemma h_integral_sum_mul {α : Type*} [DecidableEq α] (a b : ℝ) (s : Finset α)
    (c : α → ℝ) (g : α → ℝ[X]) (r : ℝ[X]) :
    ∫ x in a..b, (∑ i ∈ s, C (c i) * g i).eval x * r.eval x =
      ∑ i ∈ s, c i * ∫ x in a..b, (g i).eval x * r.eval x := by
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro j s hj ih
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    have hfun : (fun x => (C (c j) * g j + ∑ i ∈ s, C (c i) * g i).eval x * r.eval x) =
        (fun x => c j * ((g j).eval x * r.eval x) +
          (∑ i ∈ s, C (c i) * g i).eval x * r.eval x) := by
      ext x
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      ring
    rw [hfun]
    have i1 : IntervalIntegrable (fun x => c j * ((g j).eval x * r.eval x)) volume a b :=
      (continuous_const.mul ((g j).continuous.mul r.continuous)).intervalIntegrable a b
    have i2 : IntervalIntegrable (fun x => (∑ i ∈ s, C (c i) * g i).eval x * r.eval x) volume a b :=
      ((∑ i ∈ s, C (c i) * g i).continuous.mul r.continuous).intervalIntegrable a b
    refine (intervalIntegral.integral_add i1 i2).trans ?_
    rw [intervalIntegral.integral_const_mul, ih]

lemma h_coeff_euler (q : ℝ[X]) (m : ℕ) :
    (q - X * derivative q).coeff m = (1 - (m : ℝ)) * q.coeff m := by
  cases m with
  | zero =>
    simp
  | succ k =>
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
    push_cast
    ring

lemma h_span_basis (p : ℕ → ℝ[X]) (hdeg : ∀ j, (p j).degree = j) :
    ∀ k : ℕ, ∀ q : ℝ[X], (∀ m, k ≤ m → q.coeff m = 0) →
      ∃ c : ℕ → ℝ, q = ∑ i ∈ Finset.range k, C (c i) * p i := by
  intro k
  induction k with
  | zero =>
    intro q hq
    refine ⟨fun _ => 0, ?_⟩
    ext m
    simp [hq m (Nat.zero_le m)]
  | succ k ih =>
    intro q hq
    have hpk_deg : (p k).natDegree = k := h_natDegree_eq (hdeg k)
    have hpk_ne : p k ≠ 0 := h_ne_zero_of_degree_eq (hdeg k)
    have hpk_lc : (p k).coeff k ≠ 0 := by
      have h := Polynomial.leadingCoeff_ne_zero.mpr hpk_ne
      rwa [Polynomial.leadingCoeff, hpk_deg] at h
    let α : ℝ := q.coeff k / (p k).coeff k
    let r : ℝ[X] := q - C α * p k
    have hr : ∀ m, k ≤ m → r.coeff m = 0 := by
      intro m hm
      simp only [r, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      by_cases hmk : m = k
      · rw [hmk]
        have hcancel : α * (p k).coeff k = q.coeff k := div_mul_cancel₀ _ hpk_lc
        linarith
      · have hgt : k < m := lt_of_le_of_ne hm (Ne.symm hmk)
        have hqm : q.coeff m = 0 := hq m hgt
        have hpkm : (p k).coeff m = 0 := by
          apply Polynomial.coeff_eq_zero_of_natDegree_lt
          omega
        rw [hqm, hpkm, mul_zero, sub_zero]
    rcases ih r hr with ⟨c, hc⟩
    refine ⟨fun i => if i = k then α else c i, ?_⟩
    rw [Finset.sum_range_succ]
    have hsum : ∑ i ∈ Finset.range k, C (if i = k then α else c i) * p i =
        ∑ i ∈ Finset.range k, C (c i) * p i := by
      apply Finset.sum_congr rfl
      intro i hi
      have hik : i ≠ k := ne_of_lt (Finset.mem_range.mp hi)
      simp [hik]
    rw [hsum, ← hc]
    simp [r]

theorem derivNe :
  ∀ (a b : ℝ), a < b → ∀ (n : ℕ) (p : ℝ[X]), 1 ≤ n → p.natDegree = n →
    (∀ s : ℝ[X], s.natDegree < n → ∫ x in a..b, p.eval x * s.eval x = 0) →
    ∀ x0 ≤ a, (derivative p).eval x0 ≠ 0 := by
  intro a b hab n p hn hp horth x0 hx0 hroot
  have hp_ne : p ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at hp
    omega
  have hlc : p.coeff n ≠ 0 := by
    rw [← hp]
    exact Polynomial.leadingCoeff_ne_zero.mpr hp_ne
  have hdp_coeff : (derivative p).coeff (n - 1) ≠ 0 := by
    rw [Polynomial.coeff_derivative]
    have hkn : n - 1 + 1 = n := by omega
    rw [hkn]
    have hncast : ((n - 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    have hncast2 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [hlc, hncast, hncast2]
  have hdp_ne : derivative p ≠ 0 := by
    intro h
    rw [h, Polynomial.coeff_zero] at hdp_coeff
    exact hdp_coeff rfl
  have hdp_deg_le : (derivative p).natDegree ≤ n - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [Polynomial.coeff_derivative]
    have hgt : p.natDegree < k + 1 := by omega
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
  have hdp_deg : (derivative p).natDegree = n - 1 :=
    le_antisymm hdp_deg_le (Polynomial.le_natDegree_of_ne_zero hdp_coeff)
  have hdvd : X - C x0 ∣ derivative p := Polynomial.dvd_iff_isRoot.mpr hroot
  rcases hdvd with ⟨s, hs⟩
  have hs_ne : s ≠ 0 := by
    intro h
    rw [h, mul_zero] at hs
    exact hdp_ne hs
  have hX_ne : (X - C x0 : ℝ[X]) ≠ 0 := by
    intro h
    have h1 := congrArg (Polynomial.eval (x0 + 1)) h
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_zero] at h1
    linarith
  have hs_deg_add : 1 + s.natDegree = n - 1 := by
    have h1 : (derivative p).natDegree = (X - C x0).natDegree + s.natDegree := by
      rw [hs, Polynomial.natDegree_mul hX_ne hs_ne]
    rw [hdp_deg, Polynomial.natDegree_X_sub_C] at h1
    exact h1.symm
  let h : ℝ[X] := (X - C a) * (C b - X) * s
  have hha : h.eval a = 0 := by simp [h]
  have hhb : h.eval b = 0 := by simp [h]
  have hcbx_deg : (C b - X : ℝ[X]).natDegree = 1 := by
    have heq : (C b - X : ℝ[X]) = -(X - C b) := by ring
    rw [heq, Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C]
  have hh_deg : h.natDegree ≤ n := by
    have h1 : h.natDegree ≤ ((X - C a) * (C b - X)).natDegree + s.natDegree :=
      Polynomial.natDegree_mul_le
    have h2 : ((X - C a) * (C b - X)).natDegree ≤ (X - C a).natDegree + (C b - X).natDegree :=
      Polynomial.natDegree_mul_le
    rw [Polynomial.natDegree_X_sub_C, hcbx_deg] at h2
    omega
  have hdh_deg : (derivative h).natDegree < n := by
    have hle : (derivative h).natDegree ≤ n - 1 := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [Polynomial.coeff_derivative]
      have hgt : h.natDegree < k + 1 := by omega
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
    omega
  have hftc : ∫ x in a..b, (derivative (p * h)).eval x = (p * h).eval b - (p * h).eval a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => (p * h).hasDerivAt x)
      ((derivative (p * h)).continuous.intervalIntegrable a b)
  have hftc0 : ∫ x in a..b, (derivative (p * h)).eval x = 0 := by
    rw [hftc]
    simp [hha, hhb]
  have hsplit : ∫ x in a..b, (derivative (p * h)).eval x =
      (∫ x in a..b, (derivative p).eval x * h.eval x) +
      (∫ x in a..b, p.eval x * (derivative h).eval x) := by
    have hfun : (fun x => (derivative (p * h)).eval x) =
        (fun x => (derivative p).eval x * h.eval x + p.eval x * (derivative h).eval x) := by
      ext x
      rw [Polynomial.derivative_mul]
      simp only [Polynomial.eval_add, Polynomial.eval_mul]
    rw [hfun]
    exact intervalIntegral.integral_add
      (((derivative p).continuous.mul h.continuous).intervalIntegrable a b)
      ((p.continuous.mul (derivative h).continuous).intervalIntegrable a b)
  have hint0 : ∫ x in a..b, (derivative p).eval x * h.eval x = 0 := by
    have hph := horth (derivative h) hdh_deg
    linarith
  have hprod : ∀ x : ℝ, (derivative p).eval x * h.eval x =
      (x - x0) * (x - a) * (b - x) * (s.eval x) ^ 2 := by
    intro x
    rw [hs]
    simp only [h, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    ring
  have hnonneg : ∀ x ∈ Set.Icc a b, 0 ≤ (derivative p).eval x * h.eval x := by
    intro x hx
    rw [hprod x]
    have h1 : 0 ≤ x - x0 := by linarith [hx.1]
    have h2 : 0 ≤ x - a := by linarith [hx.1]
    have h3 : 0 ≤ b - x := by linarith [hx.2]
    have h4 : 0 ≤ (s.eval x) ^ 2 := sq_nonneg _
    positivity
  have hc : ∃ c ∈ Set.Ioo a b, s.eval c ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have hsub : Set.Ioo a b ⊆ {x : ℝ | s.IsRoot x} := fun x hx => hcon x hx
    have hinf : Set.Infinite {x : ℝ | s.IsRoot x} := (Set.Ioo_infinite hab).mono hsub
    exact hs_ne (Polynomial.eq_zero_of_infinite_isRoot s hinf)
  have hpos : ∃ c ∈ Set.Ioo a b, 0 < (derivative p).eval c * h.eval c := by
    rcases hc with ⟨c, ⟨hac, hcb⟩, hcs⟩
    refine ⟨c, ⟨hac, hcb⟩, ?_⟩
    rw [hprod c]
    have h1 : 0 < c - x0 := by linarith
    have h2 : 0 < c - a := by linarith
    have h3 : 0 < b - c := by linarith
    have h4 : 0 < (s.eval c) ^ 2 := sq_pos_of_ne_zero hcs
    positivity
  have hint_pos : 0 < ∫ x in a..b, (derivative p).eval x * h.eval x :=
    h_integral_pos_of_continuous ((derivative p).continuous.mul h.continuous) hnonneg hpos
  linarith

theorem eulerKernel :
  ∀ (a b : ℝ), 0 < a → a < b → ∀ p : ℕ → ℝ[X], (∀ j, (p j).degree = j) →
    (∀ i j, ∫ x in a..b, (p i).eval x * (p j).eval x = if i = j then 1 else 0) →
    ∀ n : ℕ, (derivative (p (n + 1))).eval 0 ≠ 0 →
    ∀ y : Fin (n + 1) → ℝ,
      (∀ m ≤ n, ∑ j : Fin (n + 1), y j *
        ∫ x in a..b, ((p (j + 1)).eval x - x * (derivative (p (j + 1))).eval x) * (p m).eval x = 0) → y = 0 := by
  intro a b ha hab p hdeg horth n hdp0 y hy
  let P : ℝ[X] := ∑ j : Fin (n + 1), C (y j) * p (j + 1)
  let D : ℝ[X] := P - X * derivative P
  have hP_coeff : ∀ m, n + 2 ≤ m → P.coeff m = 0 := by
    intro m hm
    simp only [P]
    rw [h_coeff_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [Polynomial.coeff_C_mul]
    have hdegj : (p (j + 1)).natDegree = (j : ℕ) + 1 := h_natDegree_eq (hdeg (j + 1))
    have hj := j.isLt
    have hlt : (p (j + 1)).natDegree < m := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
  have hD_coeff : ∀ m, n + 2 ≤ m → D.coeff m = 0 := by
    intro m hm
    simp only [D]
    rw [h_coeff_euler, hP_coeff m hm, mul_zero]
  have hD_eq : D = ∑ j : Fin (n + 1), C (y j) * (p (j + 1) - X * derivative (p (j + 1))) := by
    simp only [D, P]
    rw [h_derivative_linear_comb, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hD_orth : ∀ m ≤ n, ∫ x in a..b, D.eval x * (p m).eval x = 0 := by
    intro m hm
    rw [hD_eq, h_integral_sum_mul]
    have hmatch : ∑ j : Fin (n + 1), y j *
          ∫ x in a..b, (p (j + 1) - X * derivative (p (j + 1))).eval x * (p m).eval x =
        ∑ j : Fin (n + 1), y j *
          ∫ x in a..b, ((p (j + 1)).eval x - x * (derivative (p (j + 1))).eval x) * (p m).eval x := by
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      have hfun : (fun x => (p (j + 1) - X * derivative (p (j + 1))).eval x * (p m).eval x) =
          (fun x => ((p (j + 1)).eval x - x * (derivative (p (j + 1))).eval x) * (p m).eval x) := by
        ext x
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
      rw [hfun]
    rw [hmatch]
    exact hy m hm
  rcases h_span_basis p hdeg (n + 2) D hD_coeff with ⟨c, hc⟩
  have hc_zero : ∀ m ≤ n, c m = 0 := by
    intro m hm
    have hint0 := hD_orth m hm
    rw [hc, h_integral_sum_mul] at hint0
    have hsum_eval : ∑ i ∈ Finset.range (n + 2),
        c i * ∫ x in a..b, (p i).eval x * (p m).eval x = c m := by
      rw [Finset.sum_eq_single m]
      · rw [horth]
        simp
      · intro i _ him
        rw [horth]
        simp [him]
      · intro hm_not
        exact absurd (Finset.mem_range.mpr (by omega)) hm_not
    rw [hsum_eval] at hint0
    exact hint0
  have hD_single : D = C (c (n + 1)) * p (n + 1) := by
    rw [hc, Finset.sum_range_succ]
    have hfirst : ∑ i ∈ Finset.range (n + 1), C (c i) * p i = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [hc_zero i hi_le, map_zero, zero_mul]
    rw [hfirst, zero_add]
  have hp1_coeff : (p (n + 1)).coeff 1 ≠ 0 := by
    have h1 : (derivative (p (n + 1))).coeff 0 = (p (n + 1)).coeff 1 := by
      rw [Polynomial.coeff_derivative]
      simp
    rw [← h1, Polynomial.coeff_zero_eq_eval_zero]
    exact hdp0
  have hcn1 : c (n + 1) = 0 := by
    have hD1 : D.coeff 1 = 0 := by
      simp only [D]
      rw [h_coeff_euler]
      norm_num
    rw [hD_single, Polynomial.coeff_C_mul] at hD1
    exact (mul_eq_zero.mp hD1).resolve_right hp1_coeff
  have hD0 : D = 0 := by
    rw [hD_single, hcn1, map_zero, zero_mul]
  have hP_eq : P = C (P.coeff 1) * X := by
    ext m
    by_cases hm : m = 1
    · subst hm
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one]
    · have hDm : (1 - (m : ℝ)) * P.coeff m = 0 := by
        rw [← h_coeff_euler P m]
        change D.coeff m = 0
        rw [hD0, Polynomial.coeff_zero]
      have h1m : (1 : ℝ) - (m : ℝ) ≠ 0 := by
        intro h
        have hm1 : (m : ℝ) = 1 := by linarith
        exact hm (by exact_mod_cast hm1)
      have hPm : P.coeff m = 0 := (mul_eq_zero.mp hDm).resolve_left h1m
      rw [hPm, Polynomial.coeff_C_mul, Polynomial.coeff_X]
      simp [hm, Ne.symm hm]
  have hP_orth0 : ∫ x in a..b, P.eval x * (p 0).eval x = 0 := by
    simp only [P]
    rw [h_integral_sum_mul]
    apply Finset.sum_eq_zero
    intro j _
    rw [horth]
    simp
  have hp0_deg : (p 0).natDegree = 0 := h_natDegree_eq (hdeg 0)
  have hp0_ne : p 0 ≠ 0 := h_ne_zero_of_degree_eq (hdeg 0)
  have hp0_eq : p 0 = C ((p 0).coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hp0_deg
  have hp0_c0 : (p 0).coeff 0 ≠ 0 := by
    have h := Polynomial.leadingCoeff_ne_zero.mpr hp0_ne
    rwa [Polynomial.leadingCoeff, hp0_deg] at h
  have hint_id_pos : 0 < ∫ x in a..b, x :=
    h_integral_pos_of_continuous (continuous_id : Continuous (fun x : ℝ => x))
      (fun x hx => by linarith [hx.1])
      ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, by linarith⟩
  have hP1 : P.coeff 1 = 0 := by
    have hfun : (fun x => P.eval x * (p 0).eval x) =
        (fun x => (P.coeff 1 * (p 0).coeff 0) * x) := by
      ext x
      have e1 : P.eval x = P.coeff 1 * x := by
        conv_lhs => rw [hP_eq]
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      have e2 : (p 0).eval x = (p 0).coeff 0 := by
        conv_lhs => rw [hp0_eq]
        rw [Polynomial.eval_C]
      rw [e1, e2]
      ring
    rw [hfun, intervalIntegral.integral_const_mul] at hP_orth0
    have h1 : P.coeff 1 * (p 0).coeff 0 = 0 :=
      (mul_eq_zero.mp hP_orth0).resolve_right (ne_of_gt hint_id_pos)
    exact (mul_eq_zero.mp h1).resolve_right hp0_c0
  have hP0 : P = 0 := by
    rw [hP_eq, hP1, map_zero, zero_mul]
  funext k
  have hint_zero : ∫ x in a..b, P.eval x * (p (k + 1)).eval x = 0 := by
    simp [hP0]
  have hint_eval : ∫ x in a..b, P.eval x * (p (k + 1)).eval x = y k := by
    simp only [P]
    rw [h_integral_sum_mul]
    rw [Finset.sum_eq_single k]
    · rw [horth]
      simp
    · intro j _ hjk
      rw [horth]
      have hne : (j : ℕ) + 1 ≠ (k : ℕ) + 1 := by
        intro heq
        exact hjk (Fin.ext (Nat.succ.inj heq))
      rw [if_neg hne, mul_zero]
    · intro hk_not
      exact absurd (Finset.mem_univ k) hk_not
  exact hint_eval.symm.trans hint_zero

lemma h_hasDerivAt_ofReal (x : ℝ) :
    HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) x := by
  simpa [Complex.real_smul] using (hasDerivAt_id x).smul_const (1 : ℂ)

lemma h_hasDerivAt_integral (c y x : ℝ) (u ux : ℝ × ℝ → ℂ)
    (hu : Continuous u) (hux : Continuous ux)
    (hux_deriv : ∀ (t s : ℝ), HasDerivAt (fun r => u (r, s)) (ux (t, s)) t) :
    HasDerivAt (fun t => ∫ s in c..y, u (t, s)) (∫ s in c..y, ux (x, s)) x := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  let K : Set (ℝ × ℝ) := Set.Icc (x - 1) (x + 1) ×ˢ Set.uIcc c y
  have hK : IsCompact K := isCompact_Icc.prod isCompact_uIcc
  have huc : UniformContinuousOn ux K := hK.uniformContinuousOn_of_continuous hux.continuousOn
  have hε' : 0 < ε / (|y - c| + 1) := div_pos hε (by positivity)
  rcases Metric.uniformContinuousOn_iff.mp huc (ε / (|y - c| + 1)) hε' with ⟨δ, hδ_pos, hδ⟩
  have hr : 0 < min δ 1 := lt_min hδ_pos zero_lt_one
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) hr) ?_
  intro h hh
  have hh_abs : |h| < min δ 1 := by
    simpa [Metric.mem_ball, Real.dist_eq] using hh
  have hh_δ : |h| < δ := lt_of_lt_of_le hh_abs (min_le_left δ 1)
  have hh_1 : |h| < 1 := lt_of_lt_of_le hh_abs (min_le_right δ 1)
  have h_sub_eq :
      (∫ s in c..y, u (x + h, s)) - (∫ s in c..y, u (x, s)) - h • (∫ s in c..y, ux (x, s)) =
        ∫ s in c..y, (u (x + h, s) - u (x, s) - h • ux (x, s)) := by
    have h1 : IntervalIntegrable (fun s => u (x + h, s)) volume c y :=
      (by fun_prop : Continuous fun s => u (x + h, s)).intervalIntegrable c y
    have h2 : IntervalIntegrable (fun s => u (x, s)) volume c y :=
      (by fun_prop : Continuous fun s => u (x, s)).intervalIntegrable c y
    have h3 : IntervalIntegrable (fun s => h • ux (x, s)) volume c y :=
      (by fun_prop : Continuous fun s => h • ux (x, s)).intervalIntegrable c y
    rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_sub h1 h2,
      ← intervalIntegral.integral_sub (h1.sub h2) h3]
  rw [h_sub_eq]
  have h_inner_bound :
      ∀ s ∈ Set.uIoc c y,
        ‖u (x + h, s) - u (x, s) - h • ux (x, s)‖ ≤ ε / (|y - c| + 1) * |h| := by
    intro s hs
    have hs_uIcc : s ∈ Set.uIcc c y := Set.Ioc_subset_Icc_self hs
    have h_ftc : ∫ t in x..(x + h), ux (t, s) = u (x + h, s) - u (x, s) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => hux_deriv t s)
        ((by fun_prop : Continuous fun t => ux (t, s)).intervalIntegrable x (x + h))
    have h_const : ∫ _ in x..(x + h), ux (x, s) = h • ux (x, s) := by
      rw [intervalIntegral.integral_const, add_sub_cancel_left]
    have h_diff_int :
        u (x + h, s) - u (x, s) - h • ux (x, s) =
          ∫ t in x..(x + h), (ux (t, s) - ux (x, s)) := by
      rw [← h_ftc, ← h_const, ← intervalIntegral.integral_sub]
      · exact (by fun_prop : Continuous fun t => ux (t, s)).intervalIntegrable x (x + h)
      · exact continuous_const.intervalIntegrable x (x + h)
    rw [h_diff_int]
    have h_pt :
        ∀ t ∈ Set.uIoc x (x + h), ‖ux (t, s) - ux (x, s)‖ ≤ ε / (|y - c| + 1) := by
      intro t ht
      have hh_δ' := abs_lt.mp hh_δ
      have hh_1' := abs_lt.mp hh_1
      have ht_bounds : x - δ < t ∧ t < x + δ ∧ x - 1 ≤ t ∧ t ≤ x + 1 := by
        rcases Set.mem_uIoc.mp ht with ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩ <;>
          exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      have hts_K : (t, s) ∈ K := ⟨⟨ht_bounds.2.2.1, ht_bounds.2.2.2⟩, hs_uIcc⟩
      have hxs_K : (x, s) ∈ K := ⟨⟨by linarith, by linarith⟩, hs_uIcc⟩
      have hdist : dist (t, s) (x, s) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
        exact abs_lt.mpr ⟨by linarith [ht_bounds.1], by linarith [ht_bounds.2.1]⟩
      have h_le := hδ (t, s) hts_K (x, s) hxs_K hdist
      rw [dist_eq_norm] at h_le
      exact le_of_lt h_le
    have h_est := intervalIntegral.norm_integral_le_of_norm_le_const h_pt
    rw [add_sub_cancel_left] at h_est
    exact h_est
  have h_outer := intervalIntegral.norm_integral_le_of_norm_le_const h_inner_bound
  calc ‖∫ s in c..y, (u (x + h, s) - u (x, s) - h • ux (x, s))‖
      ≤ ε / (|y - c| + 1) * |h| * |y - c| := h_outer
    _ = ε * |h| * (|y - c| / (|y - c| + 1)) := by ring
    _ ≤ ε * |h| * 1 :=
        mul_le_mul_of_nonneg_left
          ((div_le_one (by positivity)).mpr (by linarith))
          (mul_nonneg (le_of_lt hε) (abs_nonneg h))
    _ = ε * ‖h‖ := by rw [mul_one, Real.norm_eq_abs]

theorem potential :
  ∀ (a b c d : ℝ), a < b → c < d → ∀ u w ux wx uy wy : ℝ × ℝ → ℂ,
    Continuous u → Continuous w → Continuous ux → Continuous wy →
    (∀ x y, HasDerivAt (fun s => u (s, y)) (ux (x, y)) x) → (∀ x y, HasDerivAt (fun s => u (x, s)) (uy (x, y)) y) →
    (∀ x y, HasDerivAt (fun s => w (s, y)) (wx (x, y)) x) → (∀ x y, HasDerivAt (fun s => w (x, s)) (wy (x, y)) y) →
    (∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, u (x, y) + (x : ℂ) * ux (x, y) + (x : ℂ) * wy (x, y) = 0) →
    ∃ ψ : ℝ × ℝ → ℂ,
      (∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, HasDerivAt (fun s => ψ (s, y)) ((x : ℂ) * w (x, y)) x) ∧
      (∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, HasDerivAt (fun s => ψ (x, s)) (-((x : ℂ) * u (x, y))) y) ∧
      (a = 0 → ∀ y, ψ (a, y) = 0) := by
  intro a b c d _hab _hcd u w ux _wx _uy wy hu hw hux hwy hux_deriv _huy_deriv _hwx_deriv hwy_deriv hpde
  let ψ : ℝ × ℝ → ℂ := fun p =>
    (∫ t in a..p.1, (t : ℂ) * w (t, c)) - (p.1 : ℂ) * (∫ s in c..p.2, u (p.1, s))
  refine ⟨ψ, ?_, ?_, ?_⟩
  · intro x hx y hy
    have hf1 : Continuous (fun r : ℝ => (r : ℂ) * w (r, c)) := by fun_prop
    have h1 : HasDerivAt (fun t : ℝ => ∫ r in a..t, (r : ℂ) * w (r, c)) ((x : ℂ) * w (x, c)) x :=
      intervalIntegral.integral_hasDerivAt_right
        (hf1.intervalIntegrable a x)
        (hf1.stronglyMeasurableAtFilter _ _)
        hf1.continuousAt
    have hg : HasDerivAt (fun t : ℝ => ∫ s in c..y, u (t, s)) (∫ s in c..y, ux (x, s)) x :=
      h_hasDerivAt_integral c y x u ux hu hux hux_deriv
    have h2 :
        HasDerivAt (fun t : ℝ => (t : ℂ) * (∫ s in c..y, u (t, s)))
          (1 * (∫ s in c..y, u (x, s)) + (x : ℂ) * (∫ s in c..y, ux (x, s))) x :=
      (h_hasDerivAt_ofReal x).mul hg
    have h2_val :
        1 * (∫ s in c..y, u (x, s)) + (x : ℂ) * (∫ s in c..y, ux (x, s)) =
          -((x : ℂ) * (w (x, y) - w (x, c))) := by
      rw [one_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
      · have hcongr :
            ∫ s in c..y, (u (x, s) + (x : ℂ) * ux (x, s)) =
              ∫ s in c..y, -((x : ℂ) * wy (x, s)) := by
          apply intervalIntegral.integral_congr
          intro s hs
          rw [Set.uIcc_of_le hy.1] at hs
          exact eq_neg_of_add_eq_zero_left (hpde x hx s ⟨hs.1, le_trans hs.2 hy.2⟩)
        rw [hcongr, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
        have hwy_int : ∫ s in c..y, wy (x, s) = w (x, y) - w (x, c) :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun s _ => hwy_deriv x s)
            ((by fun_prop : Continuous fun s : ℝ => wy (x, s)).intervalIntegrable c y)
        rw [hwy_int]
      · exact (by fun_prop : Continuous fun s : ℝ => u (x, s)).intervalIntegrable c y
      · exact (by fun_prop : Continuous fun s : ℝ => (x : ℂ) * ux (x, s)).intervalIntegrable c y
    rw [h2_val] at h2
    have h_sub := h1.sub h2
    have h_eq :
        (x : ℂ) * w (x, c) - -((x : ℂ) * (w (x, y) - w (x, c))) = (x : ℂ) * w (x, y) := by
      ring
    rw [h_eq] at h_sub
    exact h_sub
  · intro x _hx y _hy
    have hf2 : Continuous (fun r : ℝ => u (x, r)) := by fun_prop
    have h_int : HasDerivAt (fun s : ℝ => ∫ r in c..s, u (x, r)) (u (x, y)) y :=
      intervalIntegral.integral_hasDerivAt_right
        (hf2.intervalIntegrable c y)
        (hf2.stronglyMeasurableAtFilter _ _)
        hf2.continuousAt
    have h_prod := (hasDerivAt_const y (x : ℂ)).mul h_int
    have h_sub := (hasDerivAt_const y (∫ t in a..x, (t : ℂ) * w (t, c))).sub h_prod
    have h_eq :
        (0 : ℂ) - (0 * (∫ r in c..y, u (x, r)) + (x : ℂ) * u (x, y)) = -((x : ℂ) * u (x, y)) := by
      ring
    rw [h_eq] at h_sub
    exact h_sub
  · intro ha y
    dsimp only [ψ]
    rw [ha, intervalIntegral.integral_same, Complex.ofReal_zero, zero_mul, sub_self]

end cells.cell_geometry.poly
end

#print axioms cells.cell_geometry.poly.derivNe
#print axioms cells.cell_geometry.poly.eulerKernel
#print axioms cells.cell_geometry.poly.potential
