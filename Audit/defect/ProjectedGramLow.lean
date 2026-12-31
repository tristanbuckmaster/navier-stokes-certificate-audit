import Audit.defect.ProjectedBoundRun

/-!
# The Gram matrices of `projected_bound` are at least `1/441` (`projected.md`, *Loss* 3)

`Γ = r₀ I + (r₁ - r₀)/2 · (I + J)` with `J` tridiagonal, `b_i = J_{i,i+1} = (i+1)/√(4(i+1)² - 1)`. For order at most 11
the form of `I + J - I/200` is a sum of squares: the pivots `d_i` of its `L D Lᵀ` factorisation are positive rationals.
With `r₀ ≥ 0` and `r₁ - r₀ ≥ 6/5` this gives `Γ ≥ 3/1000 ≥ 1/441`. No rounding and no data.
-/

open scoped ComplexConjugate

namespace defect.projected.Bound

/-- `b_i²`. -/
noncomputable def offSq (i : ℕ) : ℝ := ((i : ℝ) + 1) ^ 2 / (4 * ((i : ℝ) + 1) ^ 2 - 1)

/-- The pivots of the factorisation of `I + J - I/200`. -/
noncomputable def piv : ℕ → ℝ
  | 0 => 199 / 200
  | i + 1 => 199 / 200 - offSq i / piv i

lemma piv_pos {i : ℕ} (h : i ≤ 10) : 0 < piv i := by
  have e0 : piv 0 = 199 / 200 := rfl
  have s : ∀ j, piv (j + 1) = 199 / 200 - offSq j / piv j := fun _ => rfl
  have l : ∀ (j : ℕ) (a b : ℝ), a ≤ piv j → 0 < a → b ≤ 199 / 200 - offSq j / a → b ≤ piv (j + 1) := by
    intro j a b ha a0 hb
    have o : 0 ≤ offSq j := by
      unfold offSq
      have : (1 : ℝ) ≤ (j : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) j; linarith
      exact div_nonneg (sq_nonneg _) (by nlinarith)
    rw [s]
    have := div_le_div_of_nonneg_left o a0 ha
    linarith
  have h0 : (99 : ℝ) / 100 ≤ piv 0 := by rw [e0]; norm_num
  have h1 : (65 : ℝ) / 100 ≤ piv 1 := l 0 _ _ h0 (by norm_num) (by norm_num [offSq])
  have h2 : (58 : ℝ) / 100 ≤ piv 2 := l 1 _ _ h1 (by norm_num) (by norm_num [offSq])
  have h3 : (54 : ℝ) / 100 ≤ piv 3 := l 2 _ _ h2 (by norm_num) (by norm_num [offSq])
  have h4 : (52 : ℝ) / 100 ≤ piv 4 := l 3 _ _ h3 (by norm_num) (by norm_num [offSq])
  have h5 : (50 : ℝ) / 100 ≤ piv 5 := l 4 _ _ h4 (by norm_num) (by norm_num [offSq])
  have h6 : (48 : ℝ) / 100 ≤ piv 6 := l 5 _ _ h5 (by norm_num) (by norm_num [offSq])
  have h7 : (46 : ℝ) / 100 ≤ piv 7 := l 6 _ _ h6 (by norm_num) (by norm_num [offSq])
  have h8 : (44 : ℝ) / 100 ≤ piv 8 := l 7 _ _ h7 (by norm_num) (by norm_num [offSq])
  have h9 : (42 : ℝ) / 100 ≤ piv 9 := l 8 _ _ h8 (by norm_num) (by norm_num [offSq])
  have h10 : (38 : ℝ) / 100 ≤ piv 10 := l 9 _ _ h9 (by norm_num) (by norm_num [offSq])
  interval_cases i <;> linarith

/-- `x* Γ x` for real `x`, order `n`. -/
noncomputable def gq (r0 r1 : ℝ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, Gn r0 r1 i j * (x i * x j)

lemma Gn_symm (r0 r1 : ℝ) (i j : ℕ) : Gn r0 r1 i j = Gn r0 r1 j i := by
  unfold Gn
  by_cases h : i = j
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]
    by_cases a : j = i + 1
    · have c : ¬ i = j + 1 := by omega
      rw [if_pos a, if_neg c, if_pos a]
    · rw [if_neg a]
      by_cases c : i = j + 1
      · rw [if_pos c, if_pos c]
      · rw [if_neg c, if_neg c, if_neg a]

/-- One more row and column: only the diagonal and the neighbour enter. -/
lemma gq_succ (r0 r1 : ℝ) (x : ℕ → ℝ) (m : ℕ) :
    gq r0 r1 x (m + 2) = gq r0 r1 x (m + 1) +
      2 * (Gn r0 r1 m (m + 1) * (x m * x (m + 1))) + (r0 + r1) / 2 * x (m + 1) ^ 2 := by
  have col : ∑ i ∈ Finset.range (m + 1), Gn r0 r1 i (m + 1) * (x i * x (m + 1)) =
      Gn r0 r1 m (m + 1) * (x m * x (m + 1)) := by
    refine Finset.sum_eq_single m (fun i hi ne => ?_) (fun h => absurd (Finset.self_mem_range_succ m) h)
    have := Finset.mem_range.1 hi
    unfold Gn
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), zero_mul]
  have row : ∑ j ∈ Finset.range (m + 1), Gn r0 r1 (m + 1) j * (x (m + 1) * x j) =
      Gn r0 r1 m (m + 1) * (x m * x (m + 1)) := by
    rw [← col]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Gn_symm, mul_comm (x (m + 1))]
  have d : Gn r0 r1 (m + 1) (m + 1) = (r0 + r1) / 2 := if_pos rfl
  unfold gq
  rw [Finset.sum_range_succ _ (m + 1)]
  simp only [Finset.sum_range_succ _ (m + 1), Finset.sum_add_distrib]
  rw [col, row, d]
  ring

/-- The sum of squares, row by row. -/
lemma gq_low {r0 r1 : ℝ} (r00 : 0 ≤ r0) (w : 6 / 5 ≤ r1 - r0) (x : ℕ → ℝ) : ∀ m, m ≤ 10 →
    (r0 + (r1 - r0) / 2 / 200) * ∑ i ∈ Finset.range (m + 1), x i ^ 2 + (r1 - r0) / 2 * piv m * x m ^ 2
      ≤ gq r0 r1 x (m + 1) := by
  intro m
  induction m with
  | zero =>
    intro _
    have d : Gn r0 r1 0 0 = (r0 + r1) / 2 := if_pos rfl
    have e0 : piv 0 = 199 / 200 := rfl
    simp only [gq, zero_add, Finset.sum_range_one, d, e0]
    exact le_of_eq (by ring)
  | succ m ih =>
    intro hm
    have a := ih (by omega)
    have p := piv_pos (show m ≤ 10 by omega)
    set β := (r1 - r0) / 2 with hβ
    have β0 : 0 ≤ β := by rw [hβ]; linarith
    have rt : (0 : ℝ) < 4 * ((m : ℝ) + 1) ^ 2 - 1 := by
      have := Nat.cast_nonneg (α := ℝ) m
      nlinarith
    set b := ((m : ℝ) + 1) / Real.sqrt (4 * ((m : ℝ) + 1) ^ 2 - 1) with hb
    have bsq : b ^ 2 = offSq m := by
      rw [hb, div_pow, Real.sq_sqrt rt.le]
      rfl
    have off : Gn r0 r1 m (m + 1) = β * b := by
      unfold Gn
      rw [if_neg (by omega), if_pos rfl, hb, hβ, mul_div_assoc]
    have sq : 0 ≤ β * (piv m * (x m + b / piv m * x (m + 1)) ^ 2) :=
      mul_nonneg β0 (mul_nonneg p.le (sq_nonneg _))
    have e : β * (piv m * (x m + b / piv m * x (m + 1)) ^ 2) =
        β * piv m * x m ^ 2 + 2 * (β * b * (x m * x (m + 1))) + β * (offSq m / piv m) * x (m + 1) ^ 2 := by
      rw [← bsq]
      field_simp
      ring
    have nx : piv (m + 1) = 199 / 200 - offSq m / piv m := rfl
    have mid : (r0 + r1) / 2 = r0 + β := by rw [hβ]; ring
    rw [gq_succ, off, mid, Finset.sum_range_succ _ (m + 1), nx]
    have t : (r0 + β / 200) * (∑ i ∈ Finset.range (m + 1), x i ^ 2 + x (m + 1) ^ 2) +
        β * (199 / 200 - offSq m / piv m) * x (m + 1) ^ 2 =
        (r0 + β / 200) * ∑ i ∈ Finset.range (m + 1), x i ^ 2 + (r0 + β) * x (m + 1) ^ 2
          - β * (offSq m / piv m) * x (m + 1) ^ 2 := by ring
    linarith

/-- The real form of order `n ≤ 11`. -/
lemma gamma_real {r0 r1 : ℝ} (r00 : 0 ≤ r0) (w : 6 / 5 ≤ r1 - r0) {n : ℕ} (n11 : n ≤ 11) (x : Fin n → ℝ) :
    (∑ i, x i ^ 2) / 441 ≤ ∑ i, ∑ j, gammaExact r0 r1 n i j * (x i * x j) := by
  set y : ℕ → ℝ := fun i => if h : i < n then x ⟨i, h⟩ else 0 with hy
  have yx : ∀ i : Fin n, y i = x i := fun i => by simp [hy, i.isLt]
  have sq : ∑ i, x i ^ 2 = ∑ i ∈ Finset.range n, y i ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => y i ^ 2)]
    exact Finset.sum_congr rfl fun i _ => by rw [yx]
  have fm : ∑ i, ∑ j, gammaExact r0 r1 n i j * (x i * x j) = gq r0 r1 y n := by
    unfold gq
    rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ Finset.range n, Gn r0 r1 i j * (y i * y j))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Fin.sum_univ_eq_sum_range (fun j => Gn r0 r1 i j * (y i * y j))]
    exact Finset.sum_congr rfl fun j _ => by rw [gammaExact_eq, yx, yx]
  rw [sq, fm]
  cases n with
  | zero => simp [gq]
  | succ m =>
    have a := gq_low r00 w y m (by omega)
    have p := piv_pos (show m ≤ 10 by omega)
    have S0 : 0 ≤ ∑ i ∈ Finset.range (m + 1), y i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have t : 0 ≤ (r1 - r0) / 2 * piv m * y m ^ 2 :=
      mul_nonneg (mul_nonneg (by linarith) p.le) (sq_nonneg _)
    have k : (1 : ℝ) / 441 ≤ r0 + (r1 - r0) / 2 / 200 := by linarith
    have c := mul_le_mul_of_nonneg_right k S0
    linarith

/-- **`GramLow`** for the Gram matrices of `projected_bound`. -/
theorem gram_low {q : ℕ} (q10 : q ≤ 10) {r0 r1 : ℝ} (r00 : 0 ≤ r0) (w : 6 / 5 ≤ r1 - r0) :
    GramLow (Gk q r0 r1) := by
  intro i v
  have n11 : gOrd q i ≤ 11 := le_trans (gOrd_le q i) (by omega)
  have one : ∀ f : Fin (gOrd q i) → ℂ, (∑ a, ‖f a‖ ^ 2) / 441 ≤
      ∑ a, ∑ a', gammaExact r0 r1 (gOrd q i) a a' * (f a * conj (f a')).re := by
    intro f
    have re := gamma_real r00 w n11 (fun a => (f a).re)
    have im := gamma_real r00 w n11 (fun a => (f a).im)
    have s : ∑ a, ‖f a‖ ^ 2 = (∑ a, (f a).re ^ 2) + ∑ a, (f a).im ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    have t : ∑ a, ∑ a', gammaExact r0 r1 (gOrd q i) a a' * (f a * conj (f a')).re =
        (∑ a, ∑ a', gammaExact r0 r1 (gOrd q i) a a' * ((f a).re * (f a').re)) +
          ∑ a, ∑ a', gammaExact r0 r1 (gOrd q i) a a' * ((f a).im * (f a').im) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    rw [s, t, add_div]
    exact add_le_add re im
  have lhs : ∑ s : Idx q i, ‖v s‖ ^ 2 = ∑ b : Fin (bOrder q i), ∑ a : Fin (gOrd q i), ‖v (a, b)‖ ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  have rhs : ∑ s : Idx q i, ∑ t : Idx q i, Gk q r0 r1 i s t * (v s * conj (v t)).re =
      ∑ b : Fin (bOrder q i), ∑ a : Fin (gOrd q i), ∑ a' : Fin (gOrd q i),
        gammaExact r0 r1 (gOrd q i) a a' * (v (a, b) * conj (v (a', b))).re := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.sum_eq_single b]
    · simp [Gk, kron]
    · intro c _ ne
      simp [Gk, kron, Ne.symm ne]
    · exact fun h => absurd (Finset.mem_univ b) h
  rw [lhs, rhs, Finset.sum_div]
  exact Finset.sum_le_sum fun b _ => one fun a => v (a, b)

end defect.projected.Bound

#print axioms defect.projected.Bound.gram_low
