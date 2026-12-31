import Audit.defect.ProjectedFloat

/-!
# Helpers for `gram_factors` of `defect/projected.py`

The exact elimination of `norm_bound_holds` and why it is sound, the exact Gram matrix, and the float facts about the
rounded one.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace defect.projected

/-- The elimination of `norm_bound_holds` (lines 755-774), in exact arithmetic: symmetric, without exchange of rows.
It fails if a pivot is negative, or if a pivot is 0 and the rest of its row is not. -/
def NormPass : (n : ℕ) → (Fin n → Fin n → ℝ) → Prop
  | 0, _ => True
  | n + 1, A => 0 ≤ A 0 0 ∧ (A 0 0 = 0 → ∀ j : Fin n, A 0 j.succ = 0) ∧
      NormPass n (fun i j => if A 0 0 = 0 then A i.succ j.succ
        else A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0)

/-- The matrix that `norm_bound_holds` eliminates: `s^2 I - L L^T`. -/
noncomputable def normMatrix {n : ℕ} (L : Fin n → Fin n → ℝ) (s : ℝ) : Fin n → Fin n → ℝ :=
  fun i j => (if i = j then s ^ 2 else 0) - ∑ k, L i k * L j k

/-- The exact Gram matrix `Γ` of `defect_bound_holds`: the form `∫ ρ p_i p_j dρ` on `[r0, r1]` for the orthonormal
Legendre polynomials (the identification with the integral is made by hand on the page). -/
noncomputable def gammaExact (r0 r1 : ℝ) (n : ℕ) : Fin n → Fin n → ℝ := fun i j =>
  if i = j then (r0 + r1) / 2
  else if (j : ℕ) = i + 1 then (r1 - r0) / 2 * ((i : ℕ) + 1) / Real.sqrt (4 * (((i : ℕ) : ℝ) + 1) ^ 2 - 1)
  else if (i : ℕ) = j + 1 then (r1 - r0) / 2 * ((j : ℕ) + 1) / Real.sqrt (4 * (((j : ℕ) : ℝ) + 1) ^ 2 - 1)
  else 0

/-- The entry of `I - L Γ L^T`. -/
noncomputable def defectEntry {n : ℕ} (L Γ : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  (if i = j then 1 else 0) - ∑ a, ∑ b, L i a * Γ a b * L j b

namespace Gram

/-! ### The elimination is sound -/

private lemma form_split {n : ℕ} (A : Fin (n + 1) → Fin (n + 1) → ℝ) (sym : ∀ i j, A i j = A j i)
    (x : Fin (n + 1) → ℝ) :
    ∑ i, ∑ j, x i * A i j * x j = A 0 0 * x 0 ^ 2 + 2 * x 0 * (∑ j : Fin n, A 0 j.succ * x j.succ)
      + ∑ i : Fin n, ∑ j : Fin n, x i.succ * A i.succ j.succ * x j.succ := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.sum_univ_succ (fun j => x _ * A _ j * x j)]
  rw [Finset.sum_add_distrib]
  have h1 : ∑ j : Fin n, x 0 * A 0 j.succ * x j.succ = x 0 * ∑ j : Fin n, A 0 j.succ * x j.succ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ i : Fin n, x i.succ * A i.succ 0 * x 0 = x 0 * ∑ j : Fin n, A 0 j.succ * x j.succ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [sym]; ring
  rw [h1, h2]
  ring

lemma sound : ∀ (n : ℕ) (A : Fin n → Fin n → ℝ), (∀ i j, A i j = A j i) → NormPass n A →
    ∀ x : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, x i * A i j * x j
  | 0, _, _, _, _ => by simp
  | n + 1, A, sym, h, x => by
    obtain ⟨p0, prow, rest⟩ := h
    rw [form_split A sym x]
    set b : ℝ := ∑ j : Fin n, A 0 j.succ * x j.succ with hb
    set y : Fin n → ℝ := fun i => x i.succ with hy
    by_cases hp : A 0 0 = 0
    · have b0 : b = 0 := by
        rw [hb]
        exact Finset.sum_eq_zero fun j _ => by rw [prow hp j, zero_mul]
      have ih := sound n (fun i j => A i.succ j.succ) (fun i j => sym _ _) (by
        simpa only [hp, if_true] using rest) y
      rw [hp, b0, zero_mul, mul_zero, zero_add, zero_add]
      exact ih
    · have pp : 0 < A 0 0 := lt_of_le_of_ne p0 (Ne.symm hp)
      have ih := sound n (fun i j => A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0)
        (fun i j => by
          rw [sym i.succ j.succ, sym i.succ 0, sym 0 j.succ]
          ring) (by simpa only [hp, if_false] using rest) y
      have rest_eq : ∑ i : Fin n, ∑ j : Fin n, y i * (A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0) * y j
          = (∑ i : Fin n, ∑ j : Fin n, x i.succ * A i.succ j.succ * x j.succ) - b * b / A 0 0 := by
        have prod : b * b / A 0 0 = ∑ i : Fin n, ∑ j : Fin n, x i.succ * (A i.succ 0 * A 0 j.succ / A 0 0) * x j.succ := by
          rw [hb, Finset.sum_mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun j _ => by rw [sym i.succ 0]; ring
        rw [prod, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by rw [hy]; ring
      rw [rest_eq] at ih
      have sq : A 0 0 * x 0 ^ 2 + 2 * x 0 * b + b * b / A 0 0 = A 0 0 * (x 0 + b / A 0 0) ^ 2 := by
        field_simp
        ring
      have h0 : 0 ≤ A 0 0 * (x 0 + b / A 0 0) ^ 2 := mul_nonneg pp.le (sq_nonneg _)
      linarith only [ih, sq, h0]

/-- A passed test: `‖L y‖ ≤ |s| ‖y‖`, written with squares. -/
lemma norm_bound {n : ℕ} (L : Fin n → Fin n → ℝ) (s : ℝ) (h : NormPass n (normMatrix L s)) (y : Fin n → ℝ) :
    ∑ i, (∑ j, L i j * y j) ^ 2 ≤ s ^ 2 * ∑ j, y j ^ 2 := by
  have sym : ∀ i j, normMatrix L s i j = normMatrix L s j i := by
    intro i j
    unfold normMatrix
    congr 1
    · simp only [eq_comm]
    · exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  -- the transposed matrix first
  have T : ∀ x : Fin n → ℝ, ∑ k, (∑ i, L i k * x i) ^ 2 ≤ s ^ 2 * ∑ i, x i ^ 2 := by
    intro x
    have q := sound n _ sym h x
    have e : ∑ i, ∑ j, x i * normMatrix L s i j * x j
        = s ^ 2 * ∑ i, x i ^ 2 - ∑ k, (∑ i, L i k * x i) ^ 2 := by
      have a : ∑ i, ∑ j, x i * (if i = j then s ^ 2 else 0) * x j = s ^ 2 * ∑ i, x i ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        ring
      have b : ∑ i, ∑ j, x i * (∑ k, L i k * L j k) * x j = ∑ k, (∑ i, L i k * x i) ^ 2 := by
        have r : ∀ k, (∑ i, L i k * x i) ^ 2 = ∑ i, ∑ j, x i * (L i k * L j k) * x j := by
          intro k
          rw [sq, Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        simp only [r]
        rw [Finset.sum_comm (γ := Fin n) (f := fun k i => ∑ j, x i * (L i k * L j k) * x j)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [← a, ← b, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by unfold normMatrix; ring
    rw [e] at q
    linarith only [q]
  set z : Fin n → ℝ := fun i => ∑ j, L i j * y j with hz
  set S := ∑ i, z i ^ 2 with hS
  change S ≤ _
  have S0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have Y0 : 0 ≤ ∑ j, y j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have dual : S = ∑ k, y k * ∑ i, L i k * z i := by
    have l : S = ∑ i, ∑ k, z i * (L i k * y k) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sq, ← Finset.mul_sum]
    rw [l, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ y (fun k => ∑ i, L i k * z i)
  rw [← dual] at cs
  have c2 : S ^ 2 ≤ (s ^ 2 * ∑ j, y j ^ 2) * S := by
    refine cs.trans ?_
    refine (mul_le_mul_of_nonneg_left (T z) Y0).trans_eq ?_
    rw [← hS]
    ring
  rcases eq_or_lt_of_le S0 with h0 | h0
  · rw [← h0]
    exact mul_nonneg (sq_nonneg _) Y0
  · rw [sq S] at c2
    exact le_of_mul_le_mul_right c2 h0

/-! ### A small defect makes the factor invertible -/

lemma invertible {n : ℕ} (L Γ : Fin n → Fin n → ℝ) (d : ℝ) (d0 : 0 ≤ d) (d1 : d < 1)
    (h : ∑ i, ∑ j, defectEntry L Γ i j ^ 2 ≤ d ^ 2) : (Matrix.of L).det ≠ 0 := by
  intro det
  obtain ⟨x, x0, hx⟩ := Matrix.exists_vecMul_eq_zero_iff.2 det
  have col : ∀ a, ∑ i, x i * L i a = 0 := by
    intro a
    have := congrFun hx a
    simpa [Matrix.vecMul, dotProduct, Matrix.of_apply] using this
  set X := ∑ i, x i ^ 2 with hX
  have Xp : 0 < X := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 x0
    have hi' : x i ≠ 0 := by simpa using hi
    refine Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _, ?_⟩
    exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi'))
  have zero : ∑ i, ∑ j, x i * x j * (∑ a, ∑ b, L i a * Γ a b * L j b) = 0 := by
    have r : ∑ i, ∑ j, x i * x j * (∑ a, ∑ b, L i a * Γ a b * L j b)
        = ∑ a, ∑ b, (∑ i, x i * L i a) * Γ a b * (∑ j, x j * L j b) := by
      have inner : ∀ a b, (∑ i, x i * L i a) * Γ a b * (∑ j, x j * L j b)
          = ∑ i, ∑ j, x i * x j * (L i a * Γ a b * L j b) := by
        intro a b
        rw [Finset.sum_mul, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      simp only [inner, Finset.mul_sum]
      calc ∑ i, ∑ j, ∑ a, ∑ b, x i * x j * (L i a * Γ a b * L j b)
          = ∑ i, ∑ a, ∑ j, ∑ b, x i * x j * (L i a * Γ a b * L j b) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ a, ∑ i, ∑ j, ∑ b, x i * x j * (L i a * Γ a b * L j b) := Finset.sum_comm
        _ = ∑ a, ∑ i, ∑ b, ∑ j, x i * x j * (L i a * Γ a b * L j b) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ a, ∑ b, ∑ i, ∑ j, x i * x j * (L i a * Γ a b * L j b) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
    rw [r]
    exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by rw [col a, zero_mul, zero_mul]
  have quad : ∑ i, ∑ j, x i * x j * defectEntry L Γ i j = X := by
    have a : ∑ i, ∑ j, x i * x j * (if i = j then (1 : ℝ) else 0) = X := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [sq]
    unfold defectEntry
    simp only [mul_sub]
    simp only [Finset.sum_sub_distrib]
    rw [a, zero, sub_zero]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ ×ˢ Finset.univ) (fun p : Fin n × Fin n => x p.1 * x p.2)
    (fun p => defectEntry L Γ p.1 p.2)
  rw [Finset.sum_product, Finset.sum_product, Finset.sum_product] at cs
  simp only at cs
  have xx : ∑ i, ∑ j, (x i * x j) ^ 2 = X ^ 2 := by
    rw [hX, sq (∑ i, x i ^ 2), Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_pow _ _ _
  rw [quad, xx] at cs
  have c2 : X ^ 2 * 1 ≤ X ^ 2 * d ^ 2 := by
    rw [mul_one]
    exact cs.trans (mul_le_mul_of_nonneg_left h (sq_nonneg _))
  have c3 := le_of_mul_le_mul_left c2 (pow_pos Xp 2)
  have c4 : d ^ 2 < 1 := by
    rw [sq]
    exact lt_of_le_of_lt (mul_le_of_le_one_left d0 d1.le) d1
  exact absurd c3 (not_le.2 c4)

/-! ### The rounded matrix -/

/-- Two different doubles, the larger one at least `5/4`, differ by at least `2^-53`. -/
lemma diff_low {a b : ℝ} (ha : IsFloat64Unbounded a) (hb : IsFloat64Unbounded b) (a0 : 0 ≤ a) (ab : a < b)
    (b1 : 5 / 4 ≤ b) : (2 : ℝ) ^ (-53 : ℤ) ≤ b - a := by
  have small : (2 : ℝ) ^ (-53 : ℤ) ≤ 1 / 2 := by
    refine le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-53 : ℤ) ≤ -1)) (le_of_eq ?_)
    norm_num
  rcases le_or_gt a (5 / 8) with h | h
  · refine small.trans (le_sub_iff_add_le.2 ((add_le_add le_rfl h).trans (le_trans ?_ b1)))
    norm_num
  · have half : (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 := by norm_num
    obtain ⟨m, hm⟩ := Rel.grid ha (k := -1) (by
      rw [abs_of_nonneg a0, half]
      linarith only [h])
    obtain ⟨n, hn⟩ := Rel.grid hb (k := -1) (by
      rw [abs_of_nonneg (le_trans a0 ab.le), half]
      linarith only [b1])
    have d : b - a = ((n - m : ℤ) : ℝ) * (2 : ℝ) ^ (-1 - 52 : ℤ) := by
      rw [hn, hm]
      push_cast
      ring
    have h0 : ((n - m : ℤ) : ℝ) * (2 : ℝ) ^ (-1 - 52 : ℤ) ≠ 0 := by
      rw [← d]
      exact (sub_pos.2 ab).ne'
    have g := Rel.grid_size h0
    rw [← d, abs_of_pos (sub_pos.2 ab), show (-1 - 52 : ℤ) = -53 by norm_num] at g
    exact g

/-- `(a ± b) / 2` as the program rounds it: the sum is rounded once and halved exactly. -/
lemma half_sum (M : ArithModel) {a b : ℝ} (ha : IsFloat64Unbounded a) (hb : IsFloat64Unbounded b)
    (low : (2 : ℝ) ^ (-53 : ℤ) ≤ a + b) (high : a + b ≤ 10 ^ 101) :
    (M.div_rn (_root_.lit M (a + b)) float64Two).IsFin ∧
    |(M.div_rn (_root_.lit M (a + b)) float64Two).val - (a + b) / 2| ≤ u * ((a + b) / 2) ∧
    (2 : ℝ) ^ (-55 : ℤ) ≤ (M.div_rn (_root_.lit M (a + b)) float64Two).val ∧
    (M.div_rn (_root_.lit M (a + b)) float64Two).val ≤ 10 ^ 101 := by
  have s0 : 0 < a + b := lt_of_lt_of_le (zpow_pos two_pos _) low
  have big : (10 : ℝ) ^ 101 ≤ omegaMax := by
    have h : ((10 : ℝ) ^ 3) ^ 34 ≤ (2 ^ 10) ^ 34 := pow_le_pow_left₀ (by positivity) (by norm_num) 34
    rw [← pow_mul, ← pow_mul] at h
    have o := two_zpow_le_omegaMax (e := 340) (by norm_num)
    rw [show (340 : ℤ) = ((10 * 34 : ℕ) : ℤ) from rfl, zpow_natCast] at o
    exact ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 101 ≤ 3 * 34)).trans h).trans o
  have om : |a + b| ≤ omegaMax := by
    rw [abs_of_pos s0]
    exact high.trans big
  obtain ⟨sf, sv⟩ := lit_val M om
  have err := rn_add_err M ha hb
  rw [abs_of_pos s0] at err
  have hu1 : u ≤ 1 / 2 := le_trans u_le (by norm_num)
  have ue : u * (a + b) ≤ 1 / 2 * (a + b) := mul_le_mul_of_nonneg_right hu1 s0.le
  have e1 := (abs_le.1 err).1
  have e2 := (abs_le.1 err).2
  have p54 : (2 : ℝ) ^ (-54 : ℤ) = (2 : ℝ) ^ (-53 : ℤ) / 2 := by
    rw [show (-54 : ℤ) = -53 - 1 by norm_num, zpow_sub_one₀ two_ne_zero, div_eq_mul_inv]
  have rlow : (2 : ℝ) ^ (-54 : ℤ) ≤ M.rn (a + b) := by
    rw [p54]
    have h1 : (a + b) - u * (a + b) ≤ M.rn (a + b) := sub_le_iff_le_add.2 (neg_le_sub_iff_le_add.1 e1)
    refine le_trans ((div_le_div_of_nonneg_right low two_pos.le).trans (le_sub_iff_add_le.2 ?_)) h1
    exact (add_le_add le_rfl ue).trans_eq (by ring)
  have r0 : 0 ≤ M.rn (a + b) := le_trans (zpow_nonneg zero_le_two _) rlow
  have hf : IsFloat64Unbounded (M.rn (a + b) / 2) := by
    refine Rel.half_float (M.rn_mem _) (Or.inr ?_)
    rw [abs_of_nonneg r0]
    exact (zpow_le_zpow_right₀ one_le_two (by norm_num)).trans rlow
  have two0 : float64Two.val ≠ 0 := by
    rw [val_float64Two]
    norm_num
  have rhigh : M.rn (a + b) ≤ 2 * (a + b) := by linarith only [e2, ue, s0]
  have om2 : |M.rn (a + b) / 2| ≤ omegaMax := by
    rw [abs_of_nonneg (by positivity)]
    exact le_trans (by linarith only [rhigh, high]) big
  obtain ⟨qf, qv⟩ := lit_val M om2
  have e : M.div_rn (_root_.lit M (a + b)) float64Two = _root_.lit M (M.rn (a + b) / 2) := by
    rw [div_rn_finite M sf isFin_float64Two two0, sv, val_float64Two]
    rfl
  rw [e, qv, rn_of_unbounded M hf]
  refine ⟨qf, ?_, ?_, ?_⟩
  · have h : M.rn (a + b) / 2 - (a + b) / 2 = (M.rn (a + b) - (a + b)) / 2 := by ring
    rw [h, abs_div, abs_two, ← mul_div_assoc]
    exact (div_le_div_iff_of_pos_right two_pos).2 err
  · have p55 : (2 : ℝ) ^ (-55 : ℤ) = (2 : ℝ) ^ (-54 : ℤ) / 2 := by
      rw [show (-55 : ℤ) = -54 - 1 by norm_num, zpow_sub_one₀ two_ne_zero, div_eq_mul_inv]
    rw [p55]
    exact (div_le_div_iff_of_pos_right two_pos).2 rlow
  · linarith only [rhigh, high]

end Gram
end defect.projected
