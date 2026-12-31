import Audit.Common.Lengths.BasisPolynomials

/-!
# The basis functions of one cell and their sizes

Page: `Common/Lengths.md`, section 4, "Basis functions" and "Derivatives". The functions are those of
`orbit/bases.py:165-177` (the functions in the middle) and of `_vertex_functions` (those for the ends). The Lean
definitions of the same formulas are those of `Audit/holds/fields.lean` (`holds/fields.py`): `orbit/bases.py` has no
Lean file of its own.
-/

open Polynomial Set Finset
open holds.fields (jacobi bubble basis vertex vertex_rows bubble_norm legP)

namespace Common.Lengths.Basis

/-! ### The functions in the middle (`_bubble`) -/

/-- The double of `normaliser`, `orbit/bases.py:132-141`: the midpoint of an Arb ball of `h^(-1/2)` at 300 bits, turned
into a double (`Assumptions.md`, section 8, L3). -/
def Normaliser (nl k : ℕ) (c : NSOrbit.Float64Val) : Prop :=
  ∃ m : ℝ, |m - 1 / Real.sqrt (bubble_norm nl k)| ≤ 2 ^ (-290 : ℤ) * (1 / Real.sqrt (bubble_norm nl k)) ∧
    c ∈ Arb.toDouble m

lemma bubble_norm_eq (nl k : ℕ) : bubble_norm nl k = hk (2 * nl) k := by
  unfold bubble_norm hk; push_cast; ring

private lemma fact_sq (k a : ℕ) : (k + a).factorial * (k + a).factorial ≤ k.factorial * (k + 2 * a).factorial := by
  have h1 := Nat.factorial_mul_ascFactorial k a
  have h2 := Nat.factorial_mul_ascFactorial (k + a) a
  have m : (k + 1).ascFactorial a ≤ (k + a + 1).ascFactorial a := by
    rw [Nat.ascFactorial_eq_prod_range, Nat.ascFactorial_eq_prod_range]
    exact prod_le_prod' fun i _ => by omega
  rw [show k + a + a = k + 2 * a by ring] at h2
  calc (k + a).factorial * (k + a).factorial
      = (k + a).factorial * (k.factorial * (k + 1).ascFactorial a) := by rw [h1]
    _ ≤ (k + a).factorial * (k.factorial * (k + a + 1).ascFactorial a) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ m)
    _ = k.factorial * (k + 2 * a).factorial := by rw [← h2]; ring

private lemma norm_range {nl k : ℕ} (hn : nl ≤ 3) (hk48 : k ≤ 48) :
    1 / 10 ^ 150 ≤ bubble_norm nl k ∧ bubble_norm nl k ≤ 2 ^ 13 := by
  set a := 2 * nl with ha
  have a6 : a ≤ 6 := by omega
  have den : (0 : ℝ) < (2 * k + 2 * a + 1) * k.factorial * (k + 2 * a).factorial := by positivity
  rw [bubble_norm_eq, hk, ← ha]
  constructor
  · rw [le_div_iff₀ den]
    have f1 : k.factorial ≤ (48 : ℕ).factorial := Nat.factorial_le hk48
    have f2 : (k + 2 * a).factorial ≤ (60 : ℕ).factorial := Nat.factorial_le (by omega)
    have d : (2 * k + 2 * a + 1 : ℝ) * k.factorial * (k + 2 * a).factorial ≤ 10 ^ 150 := by
      have c1 : (2 * k + 2 * a + 1 : ℝ) ≤ 109 := by exact_mod_cast (by omega : 2 * k + 2 * a + 1 ≤ 109)
      have c2 : (k.factorial : ℝ) ≤ (48 : ℕ).factorial := by exact_mod_cast f1
      have c3 : ((k + 2 * a).factorial : ℝ) ≤ (60 : ℕ).factorial := by exact_mod_cast f2
      refine (mul_le_mul (mul_le_mul c1 c2 (by positivity) (by positivity)) c3 (by positivity)
        (by positivity)).trans ?_
      norm_num [Nat.factorial]
    have num : (1 : ℝ) ≤ 2 ^ (2 * a + 1) * (k + a).factorial * (k + a).factorial := by
      have h1 : (1 : ℝ) ≤ (k + a).factorial := by exact_mod_cast (k + a).factorial_pos
      have h2 : (1 : ℝ) ≤ 2 ^ (2 * a + 1) := one_le_pow₀ (by norm_num)
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h2 h1) h1
    refine le_trans ?_ num
    rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    exact d
  · rw [div_le_iff₀ den]
    have s : ((k + a).factorial : ℝ) * (k + a).factorial ≤ k.factorial * (k + 2 * a).factorial := by
      exact_mod_cast fact_sq k a
    have p : (2 : ℝ) ^ (2 * a + 1) ≤ 2 ^ 13 := pow_le_pow_right₀ (by norm_num) (by omega)
    have one : (1 : ℝ) ≤ 2 * k + 2 * a + 1 := by
      have : (0 : ℝ) ≤ 2 * k + 2 * a := by positivity
      linarith
    rw [mul_assoc]
    refine mul_le_mul p (s.trans ?_) (by positivity) (by positivity)
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) one

/-- The double is the norm to a relative `10^-6`. -/
theorem normaliser_square {nl k : ℕ} (hn : nl ≤ 3) (hk48 : k ≤ 48) {c : NSOrbit.Float64Val}
    (h : Normaliser nl k c) : c.val ^ 2 * bubble_norm nl k ≤ 1001 / 1000 := by
  obtain ⟨m, close, cm⟩ := h
  obtain ⟨lo, up⟩ := norm_range hn hk48
  set H := bubble_norm nl k with hH
  have H0 : 0 < H := lt_of_lt_of_le (by positivity) lo
  set y := 1 / Real.sqrt H with hy
  have y0 : 0 < y := by rw [hy]; exact div_pos one_pos (Real.sqrt_pos.2 H0)
  have yy : y ^ 2 * H = 1 := by
    rw [hy, div_pow, one_pow, Real.sq_sqrt H0.le, one_div, inv_mul_cancel₀ H0.ne']
  have ylo : 1 / 128 ≤ y := by
    have : (1 / 128 : ℝ) ^ 2 ≤ y ^ 2 := by
      refine le_of_mul_le_mul_right ?_ H0
      rw [yy]
      exact (mul_le_mul_of_nonneg_left up (by positivity)).trans (by norm_num)
    exact (pow_le_pow_iff_left₀ (by norm_num) y0.le two_ne_zero).1 this
  have yup : y ≤ 10 ^ 75 := by
    have : y ^ 2 ≤ (10 ^ 75 : ℝ) ^ 2 := by
      refine le_of_mul_le_mul_right ?_ H0
      rw [yy]
      exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left lo (by positivity))
    exact (pow_le_pow_iff_left₀ y0.le (by positivity) two_ne_zero).1 this
  have mb : |m| ≤ y * (1 + 1 / 10 ^ 9) := by
    have t := abs_sub_abs_le_abs_sub m y
    rw [abs_of_pos y0] at t
    have e : (2 : ℝ) ^ (-290 : ℤ) ≤ 1 / 10 ^ 9 :=
      (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-290 : ℤ) ≤ -30)).trans (by norm_num)
    nlinarith [close, mul_le_mul_of_nonneg_right e y0.le]
  have om : |m| ≤ NSOrbit.omegaMax / 2 := by
    have o : (10 : ℝ) ^ 76 ≤ NSOrbit.omegaMax / 2 := by
      have a : (2 : ℝ) ^ (971 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have b : (2 : ℝ) ^ (1024 : ℤ) = 2 * 2 ^ (1023 : ℤ) := by
        rw [show (1024 : ℤ) = 1023 + 1 by norm_num, zpow_add_one₀ (by norm_num), mul_comm]
      have c : (10 : ℝ) ^ 76 * 2 ≤ 2 ^ (256 : ℤ) := by norm_num
      have d : (2 : ℝ) ^ (256 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      unfold NSOrbit.omegaMax
      rw [b]
      generalize (2 : ℝ) ^ (971 : ℤ) = X at a ⊢
      generalize (2 : ℝ) ^ (1023 : ℤ) = B at a d ⊢
      generalize (2 : ℝ) ^ (256 : ℤ) = E at c d
      linarith
    refine le_trans (mb.trans ?_) o
    nlinarith [yup]
  obtain ⟨-, err, -⟩ := cm om
  have cb : |c.val| ≤ y * (1 + 1 / 10 ^ 6) := by
    have t := abs_sub_abs_le_abs_sub c.val m
    have u1 : NSOrbit.u ≤ 1 / 10 ^ 9 := by unfold NSOrbit.u; norm_num
    have e1 : NSOrbit.etaMin ≤ 1 / 10 ^ 30 := by
      unfold NSOrbit.etaMin
      exact (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-1074 : ℤ) ≤ -100)).trans
        (by norm_num)
    have mx : max (2 * NSOrbit.u * |m|) NSOrbit.etaMin ≤ y * (1 / 10 ^ 7) := by
      refine max_le ?_ (e1.trans (le_trans (by norm_num) (mul_le_mul_of_nonneg_right ylo (by norm_num))))
      have := mul_le_mul (mul_le_mul_of_nonneg_left u1 (zero_le_two)) mb (abs_nonneg _) (by positivity)
      nlinarith [this, y0]
    nlinarith [err, mx, mb, t, y0]
  have s : c.val ^ 2 ≤ (y * (1 + 1 / 10 ^ 6)) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) cb 2
  refine (mul_le_mul_of_nonneg_right s H0.le).trans ?_
  rw [mul_pow, mul_right_comm, yy]
  norm_num

lemma bubble_degree (nl k : ℕ) (c : ℝ) : (bubble nl k c).natDegree ≤ k + 2 * nl := holds.fields.bubble_natDegree nl k c

private lemma bubble_inner (nl j k : ℕ) (c c' : ℝ) :
    I (bubble nl j c * bubble nl k c') = if j = k then c * c' * bubble_norm nl k else 0 := by
  have e : bubble nl j c * bubble nl k c' =
      C (c * c') * (w ^ (2 * nl) * jacobi (2 * nl) j * jacobi (2 * nl) k) := by
    simp only [bubble, w, map_mul, two_mul, pow_add]
    ring
  rw [e, I_C_mul, jacobi_inner, bubble_norm_eq]
  split_ifs <;> simp

/-- The sum of the squares and of the moduli of the functions in the middle. -/
theorem bubble_sum {nl m : ℕ} (hn : nl ≤ 3) (hm : m + 2 * nl ≤ 49) (c : ℕ → ℝ)
    (hc : ∀ k < m, c k ^ 2 * bubble_norm nl k ≤ 1001 / 1000) {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) :
    ∑ k ∈ range m, |(bubble nl k (c k)).eval y| ≤ 243 ∧ ∀ k < m, |(bubble nl k (c k)).eval y| ≤ 35 := by
  set b : ℕ → ℝ := fun k => (bubble nl k (c k)).eval y with hb
  set S : ℝ := ∑ k ∈ range m, b k ^ 2 with hS
  have S0 : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  set Q : ℝ[X] := ∑ k ∈ range m, C (b k) * bubble nl k (c k) with hQ
  have deg : Q.natDegree ≤ 48 := by
    refine natDegree_sum_le_of_forall_le _ _ fun k hk => (natDegree_C_mul_le _ _).trans
      ((bubble_degree _ _ _).trans ?_)
    have := mem_range.1 hk
    omega
  have val : Q.eval y = S := by
    rw [hQ, hS, eval_finsetSum]
    exact sum_congr rfl fun k _ => by rw [eval_mul, eval_C, sq]
  have sqI : I (Q * Q) = ∑ k ∈ range m, b k ^ 2 * (c k ^ 2 * bubble_norm nl k) := by
    rw [hQ, sum_mul_sum, I_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [I_sum]
    have t : ∀ k, I (C (b j) * bubble nl j (c j) * (C (b k) * bubble nl k (c k))) =
        if j = k then b j * b k * (c j * c k * bubble_norm nl k) else 0 := by
      intro k
      rw [show C (b j) * bubble nl j (c j) * (C (b k) * bubble nl k (c k)) =
          C (b j * b k) * (bubble nl j (c j) * bubble nl k (c k)) by rw [map_mul]; ring, I_C_mul, bubble_inner]
      split_ifs <;> simp
    rw [sum_congr rfl fun k _ => t k, sum_ite_eq, if_pos hj]
    ring
  have Ib : I (Q * Q) ≤ 1001 / 1000 * S := by
    rw [sqI, hS, mul_sum]
    refine sum_le_sum fun k hk => ?_
    rw [mul_comm (1001 / 1000 : ℝ)]
    exact mul_le_mul_of_nonneg_left (hc k (mem_range.1 hk)) (sq_nonneg _)
  have ch := christoffel deg hy
  rw [val] at ch
  have S1 : S ≤ 1202 := by
    have h : S ^ 2 ≤ 1202 * S := by
      refine ch.trans ((mul_le_mul_of_nonneg_left Ib (by positivity)).trans ?_)
      push_cast
      nlinarith [S0]
    rcases S0.eq_or_lt with z | z
    · rw [← z]; norm_num
    exact le_of_mul_le_mul_right (by rwa [sq] at h) z
  constructor
  · have cs := sq_sum_le_card_mul_sum_sq (s := range m) (f := fun k => |b k|)
    simp only [sq_abs, card_range] at cs
    have m49 : (m : ℝ) ≤ 49 := by exact_mod_cast (by omega : m ≤ 49)
    have h : (∑ k ∈ range m, |b k|) ^ 2 ≤ 243 ^ 2 :=
      cs.trans ((mul_le_mul m49 S1 S0 (by norm_num)).trans (by norm_num))
    exact (pow_le_pow_iff_left₀ (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num) two_ne_zero).1 h
  · intro k hk
    have h1 : b k ^ 2 ≤ S := single_le_sum (f := fun k => b k ^ 2) (fun _ _ => sq_nonneg _) (mem_range.2 hk)
    have h : |b k| ^ 2 ≤ 35 ^ 2 := by rw [sq_abs]; exact h1.trans (S1.trans (by norm_num))
    exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by norm_num) two_ne_zero).1 h

/-! ### The functions for the ends (`_vertex_functions`) -/

/-- The coefficients of the end functions, for `nl = 1, 2, 3`. -/
noncomputable def W1 : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ := !![1/2, 1/2; -1/2, 1/2]

noncomputable def W2 : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ :=
  !![2/4, 1/4, 2/4, -1/4; -3/4, -1/4, 3/4, -1/4; 0, -1/4, 0, 1/4; 1/4, 1/4, -1/4, 1/4]

noncomputable def W3 : Matrix (Fin (2 * 3)) (Fin (2 * 3)) ℝ :=
  !![8/16, 5/16, 1/16, 8/16, -5/16, 1/16;
     -15/16, -7/16, -1/16, 15/16, -7/16, 1/16;
     0, -6/16, -2/16, 0, 6/16, -2/16;
     10/16, 10/16, 2/16, -10/16, 10/16, -2/16;
     0, 1/16, 1/16, 0, -1/16, 1/16;
     -3/16, -3/16, -1/16, 3/16, -3/16, 1/16]

lemma W1_inv : vertex_rows 1 * W1 = 1 := by
  show (vertex_rows 1 : Matrix (Fin 2) (Fin 2) ℝ) * (W1 : Matrix (Fin 2) (Fin 2) ℝ) =
    (1 : Matrix (Fin 2) (Fin 2) ℝ)
  ext i j
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_succ, W1, vertex_rows, Nat.descFactorial] <;> norm_num

lemma W2_inv : vertex_rows 2 * W2 = 1 := by
  show (vertex_rows 2 : Matrix (Fin 4) (Fin 4) ℝ) * (W2 : Matrix (Fin 4) (Fin 4) ℝ) =
    (1 : Matrix (Fin 4) (Fin 4) ℝ)
  ext i j
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_succ, W2, vertex_rows, Nat.descFactorial] <;> norm_num

lemma W3_inv : vertex_rows 3 * W3 = 1 := by
  show (vertex_rows 3 : Matrix (Fin 6) (Fin 6) ℝ) * (W3 : Matrix (Fin 6) (Fin 6) ℝ) =
    (1 : Matrix (Fin 6) (Fin 6) ℝ)
  ext i j
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_succ, W3, vertex_rows, Nat.descFactorial] <;> norm_num

private lemma inverse_unique {n : ℕ} {A W W0 : Matrix (Fin n) (Fin n) ℝ} (h : A * W = 1) (h0 : A * W0 = 1) :
    W = W0 := by
  calc W = (W0 * A) * W := by rw [mul_eq_one_comm.1 h0, one_mul]
    _ = W0 := by rw [mul_assoc, h, mul_one]

/-- With the factors `(half / scale)^a ≤ 10^a` the moduli of the end functions add up to at most 20 (page: the same
number; the largest value is `19.75`, at the middle of the cell for `nl = 3`). -/
theorem vertex_sum {nl : ℕ} (hn : nl ≤ 3) {W : Matrix (Fin (2 * nl)) (Fin (2 * nl)) ℝ}
    (hW : vertex_rows nl * W = 1) {a b : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 10) (b0 : 0 ≤ b) (b1 : b ≤ 10) {y : ℝ}
    (hy : y ∈ Icc (-1 : ℝ) 1) :
    (∑ i : Fin nl, a ^ i.val * |(vertex W ⟨i.val, by omega⟩).eval y|) +
      (∑ i : Fin nl, b ^ i.val * |(vertex W ⟨nl + i.val, by omega⟩).eval y|) ≤ 20 := by
  have m : 0 ≤ 1 - y := by linarith [hy.2]
  have p : 0 ≤ 1 + y := by linarith [hy.1]
  have t0 : 0 ≤ 1 - y ^ 2 := by nlinarith [mul_nonneg m p]
  have t1 : 1 - y ^ 2 ≤ 1 := by nlinarith [sq_nonneg y]
  interval_cases nl
  · simp
  · obtain rfl := inverse_unique hW W1_inv
    have v0 : (vertex (nl := 1) W1 (0 : Fin 2)).eval y = (1 - y) / 2 := by
      show (∑ j : Fin 2, C ((W1 : Matrix (Fin 2) (Fin 2) ℝ) j 0) * X ^ j.val).eval y = _
      simp [W1, Fin.sum_univ_succ]; ring
    have v1 : (vertex (nl := 1) W1 (1 : Fin 2)).eval y = (1 + y) / 2 := by
      show (∑ j : Fin 2, C ((W1 : Matrix (Fin 2) (Fin 2) ℝ) j 1) * X ^ j.val).eval y = _
      simp [W1, Fin.sum_univ_succ]; ring
    simp only [Fin.sum_univ_one, Fin.val_zero, pow_zero, one_mul]
    change |(vertex (nl := 1) W1 (0 : Fin 2)).eval y| + |(vertex (nl := 1) W1 (1 : Fin 2)).eval y| ≤ 20
    rw [v0, v1, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · obtain rfl := inverse_unique hW W2_inv
    have v0 : (vertex (nl := 2) W2 (0 : Fin 4)).eval y = (1 - y) ^ 2 * (2 + y) / 4 := by
      show (∑ j : Fin 4, C ((W2 : Matrix (Fin 4) (Fin 4) ℝ) j 0) * X ^ j.val).eval y = _
      simp [W2, Fin.sum_univ_succ]; ring
    have v1 : (vertex (nl := 2) W2 (1 : Fin 4)).eval y = (1 - y) ^ 2 * (1 + y) / 4 := by
      show (∑ j : Fin 4, C ((W2 : Matrix (Fin 4) (Fin 4) ℝ) j 1) * X ^ j.val).eval y = _
      simp [W2, Fin.sum_univ_succ]; ring
    have v2 : (vertex (nl := 2) W2 (2 : Fin 4)).eval y = (1 + y) ^ 2 * (2 - y) / 4 := by
      show (∑ j : Fin 4, C ((W2 : Matrix (Fin 4) (Fin 4) ℝ) j 2) * X ^ j.val).eval y = _
      simp [W2, Fin.sum_univ_succ]; ring
    have v3 : (vertex (nl := 2) W2 (3 : Fin 4)).eval y = -((1 + y) ^ 2 * (1 - y) / 4) := by
      show (∑ j : Fin 4, C ((W2 : Matrix (Fin 4) (Fin 4) ℝ) j 3) * X ^ j.val).eval y = _
      simp [W2, Fin.sum_univ_succ]; ring
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, one_mul, pow_one]
    change |(vertex (nl := 2) W2 (0 : Fin 4)).eval y| + a * |(vertex (nl := 2) W2 (1 : Fin 4)).eval y| +
      (|(vertex (nl := 2) W2 (2 : Fin 4)).eval y| + b * |(vertex (nl := 2) W2 (3 : Fin 4)).eval y|) ≤ 20
    have n0 : 0 ≤ (1 - y) ^ 2 * (2 + y) / 4 := by
      have : 0 ≤ 2 + y := by linarith [hy.1]
      positivity
    have n1 : 0 ≤ (1 - y) ^ 2 * (1 + y) / 4 := by positivity
    have n2 : 0 ≤ (1 + y) ^ 2 * (2 - y) / 4 := by
      have : 0 ≤ 2 - y := by linarith [hy.2]
      positivity
    have n3 : 0 ≤ (1 + y) ^ 2 * (1 - y) / 4 := by positivity
    rw [v0, v1, v2, v3, abs_neg, abs_of_nonneg n0, abs_of_nonneg n1, abs_of_nonneg n2, abs_of_nonneg n3]
    nlinarith [mul_le_mul_of_nonneg_right a1 n1, mul_le_mul_of_nonneg_right b1 n3]
  · obtain rfl := inverse_unique hW W3_inv
    have v0 : (vertex (nl := 3) W3 (0 : Fin 6)).eval y = (1 - y) ^ 3 * (8 + 9 * y + 3 * y ^ 2) / 16 := by
      show (∑ j : Fin 6, C ((W3 : Matrix (Fin 6) (Fin 6) ℝ) j 0) * X ^ j.val).eval y = _
      simp [W3, Fin.sum_univ_succ]; ring
    have v1 : (vertex (nl := 3) W3 (1 : Fin 6)).eval y = (1 - y) ^ 3 * (1 + y) * (5 + 3 * y) / 16 := by
      show (∑ j : Fin 6, C ((W3 : Matrix (Fin 6) (Fin 6) ℝ) j 1) * X ^ j.val).eval y = _
      simp [W3, Fin.sum_univ_succ]; ring
    have v2 : (vertex (nl := 3) W3 (2 : Fin 6)).eval y = (1 - y) ^ 3 * (1 + y) ^ 2 / 16 := by
      show (∑ j : Fin 6, C ((W3 : Matrix (Fin 6) (Fin 6) ℝ) j 2) * X ^ j.val).eval y = _
      simp [W3, Fin.sum_univ_succ]; ring
    have v3 : (vertex (nl := 3) W3 (3 : Fin 6)).eval y = (1 + y) ^ 3 * (8 - 9 * y + 3 * y ^ 2) / 16 := by
      show (∑ j : Fin 6, C ((W3 : Matrix (Fin 6) (Fin 6) ℝ) j 3) * X ^ j.val).eval y = _
      simp [W3, Fin.sum_univ_succ]; ring
    have v4 : (vertex (nl := 3) W3 (4 : Fin 6)).eval y = -((1 + y) ^ 3 * (1 - y) * (5 - 3 * y) / 16) := by
      show (∑ j : Fin 6, C ((W3 : Matrix (Fin 6) (Fin 6) ℝ) j 4) * X ^ j.val).eval y = _
      simp [W3, Fin.sum_univ_succ]; ring
    have v5 : (vertex (nl := 3) W3 (5 : Fin 6)).eval y = (1 + y) ^ 3 * (1 - y) ^ 2 / 16 := by
      show (∑ j : Fin 6, C ((W3 : Matrix (Fin 6) (Fin 6) ℝ) j 5) * X ^ j.val).eval y = _
      simp [W3, Fin.sum_univ_succ]; ring
    simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, one_mul, pow_one]
    change |(vertex (nl := 3) W3 (0 : Fin 6)).eval y| + a * |(vertex (nl := 3) W3 (1 : Fin 6)).eval y| + a ^ 2 * |(vertex (nl := 3) W3 (2 : Fin 6)).eval y| +
      (|(vertex (nl := 3) W3 (3 : Fin 6)).eval y| + b * |(vertex (nl := 3) W3 (4 : Fin 6)).eval y| + b ^ 2 * |(vertex (nl := 3) W3 (5 : Fin 6)).eval y|) ≤ 20
    have n0 : 0 ≤ (1 - y) ^ 3 * (8 + 9 * y + 3 * y ^ 2) / 16 := by
      have : 0 ≤ 8 + 9 * y + 3 * y ^ 2 := by nlinarith [sq_nonneg (y + 3 / 2)]
      positivity
    have n1 : 0 ≤ (1 - y) ^ 3 * (1 + y) * (5 + 3 * y) / 16 := by
      have : 0 ≤ 5 + 3 * y := by linarith [hy.1]
      positivity
    have n2 : 0 ≤ (1 - y) ^ 3 * (1 + y) ^ 2 / 16 := by positivity
    have n3 : 0 ≤ (1 + y) ^ 3 * (8 - 9 * y + 3 * y ^ 2) / 16 := by
      have : 0 ≤ 8 - 9 * y + 3 * y ^ 2 := by nlinarith [sq_nonneg (y - 3 / 2)]
      positivity
    have n4 : 0 ≤ (1 + y) ^ 3 * (1 - y) * (5 - 3 * y) / 16 := by
      have : 0 ≤ 5 - 3 * y := by linarith [hy.2]
      positivity
    have n5 : 0 ≤ (1 + y) ^ 3 * (1 - y) ^ 2 / 16 := by positivity
    rw [v0, v1, v2, v3, v4, v5, abs_neg, abs_of_nonneg n0, abs_of_nonneg n1, abs_of_nonneg n2, abs_of_nonneg n3,
      abs_of_nonneg n4, abs_of_nonneg n5]
    have a2 : a ^ 2 ≤ 100 := (pow_le_pow_left₀ a0 a1 2).trans (by norm_num)
    have b2 : b ^ 2 ≤ 100 := (pow_le_pow_left₀ b0 b1 2).trans (by norm_num)
    have s1 : (1 - y) ^ 3 * (1 + y) * (5 + 3 * y) / 16 + (1 + y) ^ 3 * (1 - y) * (5 - 3 * y) / 16 =
        (1 - y ^ 2) * (4 + (1 - y ^ 2)) / 8 := by ring
    have s2 : (1 - y) ^ 3 * (1 + y) ^ 2 / 16 + (1 + y) ^ 3 * (1 - y) ^ 2 / 16 = (1 - y ^ 2) ^ 2 / 8 := by ring
    have s0 : (1 - y) ^ 3 * (8 + 9 * y + 3 * y ^ 2) / 16 + (1 + y) ^ 3 * (8 - 9 * y + 3 * y ^ 2) / 16 = 1 := by
      ring
    have q1 : (1 - y ^ 2) * (4 + (1 - y ^ 2)) ≤ 5 := by
      exact (mul_le_mul t1 (by linarith : 4 + (1 - y ^ 2) ≤ 5) (by linarith) zero_le_one).trans (by norm_num)
    have q2 : (1 - y ^ 2) ^ 2 ≤ 1 := pow_le_one₀ t0 t1
    have S1 := s1.trans_le (div_le_div_of_nonneg_right q1 (show (0 : ℝ) ≤ 8 by norm_num))
    have S2 := s2.trans_le (div_le_div_of_nonneg_right q2 (show (0 : ℝ) ≤ 8 by norm_num))
    have h1 := mul_le_mul_of_nonneg_right a1 n1
    have h4 := mul_le_mul_of_nonneg_right b1 n4
    have h2 := mul_le_mul_of_nonneg_right a2 n2
    have h5 := mul_le_mul_of_nonneg_right b2 n5
    clear s1 s2 q1 q2 t0 t1 n0 n3
    generalize (1 - y) ^ 3 * (8 + 9 * y + 3 * y ^ 2) / 16 = N0 at s0 ⊢
    generalize (1 - y) ^ 3 * (1 + y) * (5 + 3 * y) / 16 = N1 at S1 h1 ⊢
    generalize (1 - y) ^ 3 * (1 + y) ^ 2 / 16 = N2 at S2 h2 ⊢
    generalize (1 + y) ^ 3 * (8 - 9 * y + 3 * y ^ 2) / 16 = N3 at s0 ⊢
    generalize (1 + y) ^ 3 * (1 - y) * (5 - 3 * y) / 16 = N4 at S1 h4 ⊢
    generalize (1 + y) ^ 3 * (1 - y) ^ 2 / 16 = N5 at S2 h5 ⊢
    linarith

/-! ### All functions of one cell -/

/-- The factors of `hermite_values`, `orbit/bases.py`: `(half / scale)^a` for the two ends, 1 in the middle. -/
noncomputable def factor (nl p : ℕ) (a b : ℝ) (j : ℕ) : ℝ :=
  if j < nl then a ^ j else if j < p - 1 then 1 else b ^ (j - (p - 1))

/-- The `n` functions on one cell of half width `half`, as polynomials in the local variable `y` of `[-1, 1]`:
either the constant function (`constant_values`), or those of a Hermite space. The assumptions are: `nl ≤ 3` and
`p ≥ nl + 1` (data check `data/read.py:143-149`), degree `p + nl - 2 ≤ 48` (data check `defect/ranges.py:51`), half
width at most ten times the scale of each end (data check `defect/ranges.py:52-53`), `W` the exact inverse of the end
conditions (`Assumptions.md`, section 8, N6), and `c` the doubles of `normaliser`. -/
def SpaceFunctions (half : ℝ) (n : ℕ) (φ : ℕ → ℝ[X]) : Prop :=
  (n = 1 ∧ φ 0 = 1) ∨
  ∃ (nl p : ℕ) (W : Matrix (Fin (2 * nl)) (Fin (2 * nl)) ℝ) (c : ℕ → NSOrbit.Float64Val) (sa sb : ℝ),
    nl ≤ 3 ∧ nl + 1 ≤ p ∧ p + nl ≤ 50 ∧ n = p + nl - 1 ∧ vertex_rows nl * W = 1 ∧
    (∀ k < p - nl - 1, Normaliser nl k (c k)) ∧ 0 < sa ∧ 0 < sb ∧ half ≤ 10 * sa ∧ half ≤ 10 * sb ∧
    ∀ j, φ j = C (factor nl p (half / sa) (half / sb) j) * basis nl p W (fun k => (c k).val) j

/-- There are such functions: the constant one, and for `nl = 3`, `p = 4` with scales equal to the half width. -/
example : SpaceFunctions (1 / 2) 1 (fun _ => 1) := Or.inl ⟨rfl, rfl⟩

example : ∃ φ, SpaceFunctions (1 / 2) 6 φ := by
  have d : ∀ k, ∃ c, Normaliser 3 k c := fun k => by
    obtain ⟨c, hc⟩ := Arb.exists_toDouble (1 / Real.sqrt (bubble_norm 3 k))
    exact ⟨c, _, by rw [sub_self, abs_zero]; positivity, hc⟩
  choose c hc using d
  exact ⟨_, Or.inr ⟨3, 4, W3, c, 1 / 2, 1 / 2, le_rfl, le_rfl, by norm_num, rfl, W3_inv, fun k _ => hc k,
    by norm_num, by norm_num, by norm_num, by norm_num, fun _ => rfl⟩⟩

/-- Section 4, "Basis functions": at most 49 functions of degree at most 48; the moduli add up to at most 300, and
one is at most 35. -/
theorem space_bounds {half : ℝ} {n : ℕ} {φ : ℕ → ℝ[X]} (half0 : 0 ≤ half) (space : SpaceFunctions half n φ) :
    n ≤ 49 ∧ (∀ j < n, (φ j).natDegree ≤ 48) ∧
    ∀ y ∈ Icc (-1 : ℝ) 1, ∑ j ∈ range n, |(φ j).eval y| ≤ 300 ∧ ∀ j < n, |(φ j).eval y| ≤ 35 := by
  rcases space with ⟨rfl, one⟩ | ⟨nl, p, W, c, sa, sb, hn, hp, h50, rfl, hW, hc, sa0, sb0, ha, hb, hφ⟩
  · refine ⟨by norm_num, fun j hj => ?_, fun y _ => ⟨?_, fun j hj => ?_⟩⟩
    · obtain rfl : j = 0 := by omega
      rw [one, natDegree_one]; norm_num
    · rw [sum_range_one, one, eval_one, abs_one]; norm_num
    · obtain rfl : j = 0 := by omega
      rw [one, eval_one, abs_one]; norm_num
  set m := p - nl - 1 with hm
  have en : p + nl - 1 = nl + m + nl := by omega
  set A := half / sa with hA
  set B := half / sb with hB
  have A0 : 0 ≤ A := div_nonneg half0 sa0.le
  have B0 : 0 ≤ B := div_nonneg half0 sb0.le
  have A1 : A ≤ 10 := by rw [hA, div_le_iff₀ sa0]; exact ha
  have B1 : B ≤ 10 := by rw [hB, div_le_iff₀ sb0]; exact hb
  have left : ∀ i (h : i < nl), φ i = C (A ^ i) * vertex W ⟨i, by omega⟩ := by
    intro i h
    rw [hφ, factor, if_pos h, basis, dif_pos h]
  have mid : ∀ k < m, φ (nl + k) = bubble nl k (c k).val := by
    intro k h
    rw [hφ, factor, if_neg (by omega), if_pos (by omega), basis, dif_neg (by omega), if_pos (by omega),
      map_one, one_mul, Nat.add_sub_cancel_left]
  have right : ∀ i (h : i < nl), φ (nl + m + i) = C (B ^ i) * vertex W ⟨nl + i, by omega⟩ := by
    intro i h
    have e1 : nl + m + i - (p - 1) = i := by omega
    rw [hφ, factor, if_neg (by omega), if_neg (by omega), basis, dif_neg (by omega), if_neg (by omega),
      dif_pos (show nl + m + i - (p - 1) + nl < 2 * nl by omega)]
    exact congrArg₂ (fun (t : ℝ[X]) (v : ℝ[X]) => t * v) (congrArg (fun e : ℕ => C (B ^ e)) e1)
      (congrArg (vertex W) (Fin.ext (show nl + m + i - (p - 1) + nl = nl + i by omega)))
  have val : ∀ k < m, (c k).val ^ 2 * bubble_norm nl k ≤ 1001 / 1000 := fun k h =>
    normaliser_square hn (by omega) (hc k h)
  have ends : ∀ y ∈ Icc (-1 : ℝ) 1, (∑ i ∈ range nl, |(φ i).eval y|) +
      (∑ i ∈ range nl, |(φ (nl + m + i)).eval y|) ≤ 20 := by
    intro y hy
    have h := vertex_sum hn hW A0 A1 B0 B1 hy
    rw [← Fin.sum_univ_eq_sum_range (fun i => |(φ i).eval y|),
      ← Fin.sum_univ_eq_sum_range (fun i => |(φ (nl + m + i)).eval y|)]
    refine le_of_eq_of_le (congrArg₂ (· + ·) (sum_congr rfl fun i _ => ?_) (sum_congr rfl fun i _ => ?_)) h
    · rw [left _ i.isLt, eval_mul, eval_C, abs_mul, abs_of_nonneg (pow_nonneg A0 _)]
    · rw [right _ i.isLt, eval_mul, eval_C, abs_mul, abs_of_nonneg (pow_nonneg B0 _)]
  have split : ∀ j < p + nl - 1, j < nl ∨ (∃ k < m, j = nl + k) ∨ ∃ i < nl, j = nl + m + i := by
    intro j hj
    by_cases h1 : j < nl
    · exact Or.inl h1
    by_cases h2 : j < nl + m
    · exact Or.inr (Or.inl ⟨j - nl, by omega, by omega⟩)
    exact Or.inr (Or.inr ⟨j - (nl + m), by omega, by omega⟩)
  refine ⟨by omega, fun j hj => ?_, fun y hy => ?_⟩
  · have vd : ∀ (col : Fin (2 * nl)) (t : ℝ), (C t * vertex W col).natDegree ≤ 48 := fun col t =>
      (natDegree_C_mul_le _ _).trans ((holds.fields.vertex_natDegree W col).trans (by omega))
    rcases split j hj with h | ⟨k, h, rfl⟩ | ⟨i, h, rfl⟩
    · rw [left j h]; exact vd _ _
    · rw [mid k h]; exact (bubble_degree _ _ _).trans (by omega)
    · rw [right i h]; exact vd _ _
  have bub := bubble_sum hn (by omega : m + 2 * nl ≤ 49) (fun k => (c k).val) val hy
  have e := ends y hy
  have L0 : 0 ≤ ∑ i ∈ range nl, |(φ i).eval y| := sum_nonneg fun _ _ => abs_nonneg _
  have R0 : 0 ≤ ∑ i ∈ range nl, |(φ (nl + m + i)).eval y| := sum_nonneg fun _ _ => abs_nonneg _
  have M : ∑ k ∈ range m, |(φ (nl + k)).eval y| ≤ 243 :=
    (sum_congr rfl fun k hk => by rw [mid k (mem_range.1 hk)]).trans_le bub.1
  constructor
  · rw [en, sum_range_add, sum_range_add]
    linarith
  · intro j hj
    rcases split j hj with h | ⟨k, h, rfl⟩ | ⟨i, h, rfl⟩
    · have := single_le_sum (f := fun i => |(φ i).eval y|) (fun _ _ => abs_nonneg _) (mem_range.2 h)
      linarith
    · rw [mid k h]; exact bub.2 k h
    · have := single_le_sum (f := fun i => |(φ (nl + m + i)).eval y|) (fun _ _ => abs_nonneg _) (mem_range.2 h)
      linarith

/-- Section 4, "Derivatives": the factor of a derivative of order `k` is `cheb 48 k` (`cheb48`), also for the sum of
the moduli. -/
theorem space_derivatives {half : ℝ} {n : ℕ} {φ : ℕ → ℝ[X]} (half0 : 0 ≤ half) (space : SpaceFunctions half n φ)
    (k : ℕ) {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) :
    ∑ j ∈ range n, |(derivative^[k] (φ j)).eval y| ≤ 300 * cheb 48 k ∧
      ∀ j < n, |(derivative^[k] (φ j)).eval y| ≤ 35 * cheb 48 k := by
  obtain ⟨-, deg, val⟩ := space_bounds half0 space
  refine ⟨?_, fun j hj => derivative_bound (deg j hj) (fun x hx => (val x hx).2 j hj) hy⟩
  set σ : ℕ → ℝ := fun j => if 0 ≤ (derivative^[k] (φ j)).eval y then 1 else -1 with hσ
  set Q : ℝ[X] := ∑ j ∈ range n, C (σ j) * φ j with hQ
  have σ1 : ∀ j, |σ j| = 1 := fun j => by simp only [hσ]; split_ifs <;> simp
  have dQ : Q.natDegree ≤ 48 :=
    natDegree_sum_le_of_forall_le _ _ fun j hj => (natDegree_C_mul_le _ _).trans (deg j (mem_range.1 hj))
  have bQ : ∀ x ∈ Icc (-1 : ℝ) 1, |Q.eval x| ≤ 300 := by
    intro x hx
    rw [hQ, eval_finsetSum]
    refine (abs_sum_le_sum_abs _ _).trans (le_of_eq_of_le (sum_congr rfl fun j _ => ?_) (val x hx).1)
    rw [eval_mul, eval_C, abs_mul, σ1, one_mul]
  have h := derivative_bound (k := k) dQ bQ hy
  have e : (derivative^[k] Q).eval y = ∑ j ∈ range n, |(derivative^[k] (φ j)).eval y| := by
    rw [hQ, iterate_derivative_sum, eval_finsetSum]
    refine sum_congr rfl fun j _ => ?_
    rw [iterate_derivative_C_mul, eval_mul, eval_C]
    simp only [hσ]
    split_ifs with s
    · rw [one_mul, abs_of_nonneg s]
    · rw [neg_one_mul, abs_of_neg (not_le.1 s)]
  rw [e] at h
  exact (le_abs_self _).trans h

end Common.Lengths.Basis
