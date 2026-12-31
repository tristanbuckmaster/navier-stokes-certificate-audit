import Mathlib


/-!
Two inequalities on finite sums for the columns VALUE and GRADIENT of `cell_bounds` (`AdjointCellValue.lean`):
a weighted Young inequality for samples with an error, and the passage from held sums to the square root of the exact
one, with the losses by underflow.
-/

namespace adjoint.adjoint_defect.CellMath

private lemma young_sq_concrete (x y : ℝ) :
    (x + y) ^ 2 ≤ (1 + 99 / 10 ^ 8 : ℝ) * x ^ 2 + (1 + 10 ^ 8 / 99 : ℝ) * y ^ 2 := by
  have h : (1 + 99 / 10 ^ 8 : ℝ) * x ^ 2 + (1 + 10 ^ 8 / 99 : ℝ) * y ^ 2 - (x + y) ^ 2 =
      (99 * x - 10 ^ 8 * y) ^ 2 / (99 * 10 ^ 8) := by
    ring
  have h0 : 0 ≤ (99 * x - 10 ^ 8 * y) ^ 2 / (99 * 10 ^ 8 : ℝ) := by positivity
  linarith

theorem weighted_young {ι : Type} (s : Finset ι) (ρ a h d : ι → ℝ) (δ l k : ℝ)
    (ρ0 : ∀ i ∈ s, 0 ≤ ρ i) (a0 : ∀ i ∈ s, 0 ≤ a i) (h0 : ∀ i ∈ s, 0 ≤ h i) (d0 : ∀ i ∈ s, 0 ≤ d i)
    (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1 / 10 ^ 12) (l0 : 0 ≤ l) (k2 : 2 ≤ k)
    (ha : ∀ i ∈ s, a i ≤ Real.sqrt (h i) * (1 + δ) + d i + l) :
    ∑ i ∈ s, ρ i * a i ^ 2 ≤
      (1 + 1 / 10 ^ 6) * (1 - 1 / 10 ^ 9) * (∑ i ∈ s, ρ i * h i)
      + 1100000 * (1 - 1 / 10 ^ 9) * (∑ i ∈ s, ρ i * (k * d i) ^ 2)
      + 2100000 * l ^ 2 * (∑ i ∈ s, ρ i) := by
  have hδ_sq : (1 + δ) ^ 2 ≤ (1 + 1 / 10 ^ 12) ^ 2 := by nlinarith
  have hc1 : (1 + 99 / 10 ^ 8 : ℝ) * (1 + 1 / 10 ^ 12) ^ 2 ≤
      (1 + 1 / 10 ^ 6) * (1 - 1 / 10 ^ 9) := by norm_num
  have hc1' : (1 + 99 / 10 ^ 8) * (1 + δ) ^ 2 ≤
      (1 + 1 / 10 ^ 6) * (1 - 1 / 10 ^ 9) := by linarith
  have hc2 : 2 * (1 + 10 ^ 8 / 99 : ℝ) ≤ 1100000 * (1 - 1 / 10 ^ 9) * 4 := by norm_num
  have hc3 : 2 * (1 + 10 ^ 8 / 99 : ℝ) ≤ 2100000 := by norm_num
  have hk2 : (4 : ℝ) ≤ k ^ 2 := by nlinarith
  have hkc : 2 * (1 + 10 ^ 8 / 99 : ℝ) ≤ 1100000 * (1 - 1 / 10 ^ 9) * k ^ 2 := by linarith
  have hpt : ∀ i ∈ s,
      ρ i * a i ^ 2 ≤
        (1 + 1 / 10 ^ 6) * (1 - 1 / 10 ^ 9) * (ρ i * h i)
        + 1100000 * (1 - 1 / 10 ^ 9) * (ρ i * (k * d i) ^ 2)
        + 2100000 * l ^ 2 * ρ i := by
    intro i hi
    have ha_sq : a i ^ 2 ≤ (Real.sqrt (h i) * (1 + δ) + (d i + l)) ^ 2 := by
      have h1 : a i ≤ Real.sqrt (h i) * (1 + δ) + (d i + l) := by
        linarith [ha i hi]
      nlinarith [a0 i hi]
    have hy : (Real.sqrt (h i) * (1 + δ) + (d i + l)) ^ 2 ≤
        (1 + 99 / 10 ^ 8) * (Real.sqrt (h i) * (1 + δ)) ^ 2
        + (1 + 10 ^ 8 / 99) * (d i + l) ^ 2 :=
      young_sq_concrete _ _
    have hx_sq : (Real.sqrt (h i) * (1 + δ)) ^ 2 = h i * (1 + δ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (h0 i hi)]
    have ht1 : (1 + 99 / 10 ^ 8) * (Real.sqrt (h i) * (1 + δ)) ^ 2 ≤
        (1 + 1 / 10 ^ 6) * (1 - 1 / 10 ^ 9) * h i := by
      rw [hx_sq]
      calc (1 + 99 / 10 ^ 8) * (h i * (1 + δ) ^ 2)
          = ((1 + 99 / 10 ^ 8) * (1 + δ) ^ 2) * h i := by ring
        _ ≤ ((1 + 1 / 10 ^ 6) * (1 - 1 / 10 ^ 9)) * h i :=
            mul_le_mul_of_nonneg_right hc1' (h0 i hi)
    have hdl : (d i + l) ^ 2 ≤ 2 * d i ^ 2 + 2 * l ^ 2 := by
      have hsub : 2 * d i ^ 2 + 2 * l ^ 2 - (d i + l) ^ 2 = (d i - l) ^ 2 := by ring
      linarith [sq_nonneg (d i - l)]
    have hkd : 2 * (1 + 10 ^ 8 / 99) * d i ^ 2 ≤
        1100000 * (1 - 1 / 10 ^ 9) * (k * d i) ^ 2 := by
      calc 2 * (1 + 10 ^ 8 / 99) * d i ^ 2
          ≤ (1100000 * (1 - 1 / 10 ^ 9) * k ^ 2) * d i ^ 2 :=
            mul_le_mul_of_nonneg_right hkc (sq_nonneg (d i))
        _ = 1100000 * (1 - 1 / 10 ^ 9) * (k * d i) ^ 2 := by ring
    have hl_term : 2 * (1 + 10 ^ 8 / 99) * l ^ 2 ≤ 2100000 * l ^ 2 :=
      mul_le_mul_of_nonneg_right hc3 (sq_nonneg l)
    have ht2 : (1 + 10 ^ 8 / 99) * (d i + l) ^ 2 ≤
        1100000 * (1 - 1 / 10 ^ 9) * (k * d i) ^ 2 + 2100000 * l ^ 2 := by
      linarith
    have hpt_a : a i ^ 2 ≤
        (1 + 1 / 10 ^ 6) * (1 - 1 / 10 ^ 9) * h i
        + 1100000 * (1 - 1 / 10 ^ 9) * (k * d i) ^ 2
        + 2100000 * l ^ 2 := by
      linarith
    calc ρ i * a i ^ 2
        ≤ ρ i * ((1 + 1 / 10 ^ 6) * (1 - 1 / 10 ^ 9) * h i
            + 1100000 * (1 - 1 / 10 ^ 9) * (k * d i) ^ 2
            + 2100000 * l ^ 2) :=
          mul_le_mul_of_nonneg_left hpt_a (ρ0 i hi)
      _ = (1 + 1 / 10 ^ 6) * (1 - 1 / 10 ^ 9) * (ρ i * h i)
          + 1100000 * (1 - 1 / 10 ^ 9) * (ρ i * (k * d i) ^ 2)
          + 2100000 * l ^ 2 * ρ i := by ring
  calc ∑ i ∈ s, ρ i * a i ^ 2
      ≤ ∑ i ∈ s, ((1 + 1 / 10 ^ 6) * (1 - 1 / 10 ^ 9) * (ρ i * h i)
          + 1100000 * (1 - 1 / 10 ^ 9) * (ρ i * (k * d i) ^ 2)
          + 2100000 * l ^ 2 * ρ i) :=
        Finset.sum_le_sum hpt
    _ = (1 + 1 / 10 ^ 6) * (1 - 1 / 10 ^ 9) * (∑ i ∈ s, ρ i * h i)
        + 1100000 * (1 - 1 / 10 ^ 9) * (∑ i ∈ s, ρ i * (k * d i) ^ 2)
        + 2100000 * l ^ 2 * (∑ i ∈ s, ρ i) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]

private lemma one_le_ten_pow (k : ℕ) : (1 : ℝ) ≤ 10 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    linarith

private lemma ten_pow_pos (k : ℕ) : (0 : ℝ) < 10 ^ k :=
  lt_of_lt_of_le zero_lt_one (one_le_ten_pow k)

private lemma ten_pow_le {m n : ℕ} (h : m ≤ n) : (10 : ℝ) ^ m ≤ 10 ^ n := by
  rw [← Nat.add_sub_of_le h, pow_add]
  simpa [mul_one] using mul_le_mul_of_nonneg_left (one_le_ten_pow (n - m)) (ten_pow_pos m).le

private lemma one_div_ten_pow_le {m n : ℕ} (h : m ≤ n) :
    (1 : ℝ) / 10 ^ n ≤ 1 / 10 ^ m := by
  have hm : (0 : ℝ) < 10 ^ m := ten_pow_pos m
  have hn : (0 : ℝ) < 10 ^ n := ten_pow_pos n
  have hle : (10 : ℝ) ^ m ≤ 10 ^ n := ten_pow_le h
  have hmul : (1 / (10 : ℝ) ^ n) * ((10 : ℝ) ^ n * (10 : ℝ) ^ m) ≤
      (1 / (10 : ℝ) ^ m) * ((10 : ℝ) ^ n * (10 : ℝ) ^ m) := by
    rw [← mul_assoc, div_mul_cancel₀ _ hn.ne', one_mul,
      mul_comm ((10 : ℝ) ^ n), ← mul_assoc, div_mul_cancel₀ _ hm.ne', one_mul]
    exact hle
  exact le_of_mul_le_mul_right hmul (mul_pos hn hm)

private lemma div_ten_pow_mul_ten_pow (c : ℝ) (m n : ℕ) :
    c / (10 : ℝ) ^ (m + n) * (10 : ℝ) ^ n = c / (10 : ℝ) ^ m := by
  have hn : (10 : ℝ) ^ n ≠ 0 := (ten_pow_pos n).ne'
  rw [pow_add, ← div_div, div_mul_cancel₀ _ hn]

private lemma mul_div_mul_ten_pow (a b : ℝ) (m n : ℕ) :
    (a / (10 : ℝ) ^ (m + n)) * (b * (10 : ℝ) ^ n) = (a * b) / (10 : ℝ) ^ m := by
  calc (a / (10 : ℝ) ^ (m + n)) * (b * (10 : ℝ) ^ n)
      = (a * b) / (10 : ℝ) ^ (m + n) * (10 : ℝ) ^ n := by
        simp only [div_eq_mul_inv]
        ring
    _ = (a * b) / (10 : ℝ) ^ m := div_ten_pow_mul_ten_pow (a * b) m n

private lemma one_div_ten_pow_sq (n : ℕ) :
    ((1 : ℝ) / 10 ^ n) ^ 2 = 10 / 10 ^ (2 * n + 1) := by
  have h10 : (10 : ℝ) ≠ 0 := by norm_num
  calc ((1 : ℝ) / 10 ^ n) ^ 2
      = 1 / ((10 : ℝ) ^ n) ^ 2 := by rw [div_pow, one_pow]
    _ = 1 / (10 : ℝ) ^ (2 * n) := by rw [← pow_mul, mul_comm n 2]
    _ = (10 / 10) / (10 : ℝ) ^ (2 * n) := by rw [div_self h10]
    _ = 10 / ((10 : ℝ) ^ (2 * n) * 10) := by rw [div_div, mul_comm (10 : ℝ)]
    _ = 10 / (10 : ℝ) ^ (2 * n + 1) := by rw [pow_succ]

private lemma sqrt_le_sqrt_add {x a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : x ≤ a + b ^ 2) :
    Real.sqrt x ≤ Real.sqrt a + b := by
  rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg a) hb)]
  have hsq : (Real.sqrt a + b) ^ 2 = a + 2 * Real.sqrt a * b + b ^ 2 := by
    calc (Real.sqrt a + b) ^ 2
        = Real.sqrt a ^ 2 + 2 * Real.sqrt a * b + b ^ 2 := by ring
      _ = a + 2 * Real.sqrt a * b + b ^ 2 := by rw [Real.sq_sqrt ha]
  have hmul : 0 ≤ 2 * Real.sqrt a * b :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg a)) hb
  linarith

theorem root_of_weighted {ι : Type} (s : Finset ι) (W P Z A B h : ι → ℝ) (Y S L η : ℝ)
    (Y0 : 0 ≤ Y) (Y1 : Y ≤ 10 ^ 80) (W0 : ∀ i ∈ s, 0 ≤ W i) (sumW : ∑ i ∈ s, W i ≤ 101 / 100 * 10 ^ 64)
    (P0 : ∀ i ∈ s, 0 ≤ P i) (Z0 : ∀ i ∈ s, 0 ≤ Z i) (h0 : ∀ i ∈ s, 0 ≤ h i)
    (low : ∀ i ∈ s, (1 - 2 / 10 ^ 12) * (P i * Z i) ≤ A i * B i + 5 / 10 ^ 301 * Y ^ 2)
    (prod : ∀ i ∈ s, A i * B i ≤ h i + η) (η0 : 0 ≤ η) (η1 : η ≤ 1 / 10 ^ 300)
    (S0 : 0 ≤ S) (L0 : 0 ≤ L) (L1 : L ≤ 1 / 10 ^ 150)
    (sum : (1 - 2 / 10 ^ 10) * ∑ i ∈ s, W i * h i ≤ S + L) :
    Real.sqrt (∑ i ∈ s, W i * (P i * Z i)) ≤ Real.sqrt ((1 + 1 / 10 ^ 9) * S) + 1 / 10 ^ 38 := by
  have hpt : ∀ i ∈ s,
      (1 - 2 / 10 ^ 12) * (W i * (P i * Z i)) ≤
        W i * h i + (η + 5 / 10 ^ 301 * Y ^ 2) * W i := by
    intro i hi
    have h1 : (1 - 2 / 10 ^ 12) * (P i * Z i) ≤ h i + (η + 5 / 10 ^ 301 * Y ^ 2) :=
      calc (1 - 2 / 10 ^ 12) * (P i * Z i)
          ≤ A i * B i + 5 / 10 ^ 301 * Y ^ 2 := low i hi
        _ ≤ (h i + η) + 5 / 10 ^ 301 * Y ^ 2 := by linarith [prod i hi]
        _ = h i + (η + 5 / 10 ^ 301 * Y ^ 2) := add_assoc _ _ _
    calc (1 - 2 / 10 ^ 12) * (W i * (P i * Z i))
        = W i * ((1 - 2 / 10 ^ 12) * (P i * Z i)) := mul_left_comm _ _ _
      _ ≤ W i * (h i + (η + 5 / 10 ^ 301 * Y ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 (W0 i hi)
      _ = W i * h i + (η + 5 / 10 ^ 301 * Y ^ 2) * W i := by
          rw [mul_add, mul_comm (W i) (η + 5 / 10 ^ 301 * Y ^ 2)]
  have hsum1 : (1 - 2 / 10 ^ 12) * ∑ i ∈ s, W i * (P i * Z i) ≤
      (∑ i ∈ s, W i * h i) + (η + 5 / 10 ^ 301 * Y ^ 2) * ∑ i ∈ s, W i := by
    calc (1 - 2 / 10 ^ 12) * ∑ i ∈ s, W i * (P i * Z i)
        = ∑ i ∈ s, (1 - 2 / 10 ^ 12) * (W i * (P i * Z i)) := by rw [Finset.mul_sum]
      _ ≤ ∑ i ∈ s, (W i * h i + (η + 5 / 10 ^ 301 * Y ^ 2) * W i) := Finset.sum_le_sum hpt
      _ = (∑ i ∈ s, W i * h i) + (η + 5 / 10 ^ 301 * Y ^ 2) * ∑ i ∈ s, W i := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
  have hY2 : Y ^ 2 ≤ (10 : ℝ) ^ 160 := by
    calc Y ^ 2 = Y * Y := sq Y
      _ ≤ (10 : ℝ) ^ 80 * (10 : ℝ) ^ 80 := mul_le_mul Y1 Y1 Y0 (ten_pow_pos 80).le
      _ = (10 : ℝ) ^ 160 := by rw [← pow_add]
  have h5Y : 5 / (10 : ℝ) ^ 301 * Y ^ 2 ≤ 5 / (10 : ℝ) ^ 141 := by
    calc 5 / (10 : ℝ) ^ 301 * Y ^ 2
        ≤ 5 / (10 : ℝ) ^ 301 * (10 : ℝ) ^ 160 :=
          mul_le_mul_of_nonneg_left hY2 (div_nonneg (by norm_num) (ten_pow_pos 301).le)
      _ = 5 / (10 : ℝ) ^ 141 := div_ten_pow_mul_ten_pow 5 141 160
  have hη : η ≤ 1 / (10 : ℝ) ^ 141 :=
    le_trans η1 (one_div_ten_pow_le (by norm_num))
  have h15 : (1 : ℝ) + 5 = 6 := by norm_num
  have herr_coef : η + 5 / (10 : ℝ) ^ 301 * Y ^ 2 ≤ 6 / (10 : ℝ) ^ 141 := by
    calc η + 5 / (10 : ℝ) ^ 301 * Y ^ 2
        ≤ 1 / (10 : ℝ) ^ 141 + 5 / (10 : ℝ) ^ 141 := add_le_add hη h5Y
      _ = (1 + 5) / (10 : ℝ) ^ 141 := (add_div _ _ _).symm
      _ = 6 / (10 : ℝ) ^ 141 := by rw [h15]
  have hsumW0 : 0 ≤ ∑ i ∈ s, W i := Finset.sum_nonneg W0
  have herr_coef0 : 0 ≤ η + 5 / (10 : ℝ) ^ 301 * Y ^ 2 :=
    add_nonneg η0 (mul_nonneg (div_nonneg (by norm_num) (ten_pow_pos 301).le) (sq_nonneg Y))
  have herr : (η + 5 / (10 : ℝ) ^ 301 * Y ^ 2) * ∑ i ∈ s, W i ≤ 7 / (10 : ℝ) ^ 77 := by
    calc (η + 5 / (10 : ℝ) ^ 301 * Y ^ 2) * ∑ i ∈ s, W i
        ≤ (6 / (10 : ℝ) ^ 141) * (101 / 100 * (10 : ℝ) ^ 64) :=
          mul_le_mul herr_coef sumW hsumW0 (div_nonneg (by norm_num) (ten_pow_pos 141).le)
      _ = (6 * (101 / 100)) / (10 : ℝ) ^ 77 := mul_div_mul_ten_pow 6 (101 / 100) 77 64
      _ ≤ 7 / (10 : ℝ) ^ 77 :=
          div_le_div_of_nonneg_right (by norm_num) (ten_pow_pos 77).le
  have hc10_pos : (0 : ℝ) < 1 - 2 / 10 ^ 10 := by norm_num
  have hc10_le1 : (1 - 2 / 10 ^ 10 : ℝ) ≤ 1 := by norm_num
  have hc12_pos : (0 : ℝ) < 1 - 2 / 10 ^ 12 := by norm_num
  have hc_pos : (0 : ℝ) < (1 - 2 / 10 ^ 10) * (1 - 2 / 10 ^ 12) :=
    mul_pos hc10_pos hc12_pos
  have hL : L ≤ 1 / (10 : ℝ) ^ 77 :=
    le_trans L1 (one_div_ten_pow_le (by norm_num))
  have hc10_err : (1 - 2 / 10 ^ 10) * ((η + 5 / (10 : ℝ) ^ 301 * Y ^ 2) * ∑ i ∈ s, W i) ≤
      7 / (10 : ℝ) ^ 77 := by
    calc (1 - 2 / 10 ^ 10) * ((η + 5 / (10 : ℝ) ^ 301 * Y ^ 2) * ∑ i ∈ s, W i)
        ≤ 1 * (7 / (10 : ℝ) ^ 77) :=
          mul_le_mul hc10_le1 herr (mul_nonneg herr_coef0 hsumW0) (by norm_num)
      _ = 7 / (10 : ℝ) ^ 77 := one_mul _
  have h17 : (1 : ℝ) + 7 = 8 := by norm_num
  have hc_8 : (8 : ℝ) ≤ (1 - 2 / 10 ^ 10) * (1 - 2 / 10 ^ 12) * 10 := by norm_num
  have h_err_tot :
      L + (1 - 2 / 10 ^ 10) * ((η + 5 / (10 : ℝ) ^ 301 * Y ^ 2) * ∑ i ∈ s, W i) ≤
        (1 - 2 / 10 ^ 10) * (1 - 2 / 10 ^ 12) * (1 / (10 : ℝ) ^ 38) ^ 2 := by
    calc L + (1 - 2 / 10 ^ 10) * ((η + 5 / (10 : ℝ) ^ 301 * Y ^ 2) * ∑ i ∈ s, W i)
        ≤ 1 / (10 : ℝ) ^ 77 + 7 / (10 : ℝ) ^ 77 := add_le_add hL hc10_err
      _ = (1 + 7) / (10 : ℝ) ^ 77 := (add_div _ _ _).symm
      _ = 8 / (10 : ℝ) ^ 77 := by rw [h17]
      _ ≤ ((1 - 2 / 10 ^ 10) * (1 - 2 / 10 ^ 12) * 10) / (10 : ℝ) ^ 77 :=
          div_le_div_of_nonneg_right hc_8 (ten_pow_pos 77).le
      _ = (1 - 2 / 10 ^ 10) * (1 - 2 / 10 ^ 12) * (10 / (10 : ℝ) ^ 77) :=
          mul_div_assoc _ _ _
      _ = (1 - 2 / 10 ^ 10) * (1 - 2 / 10 ^ 12) * (1 / (10 : ℝ) ^ 38) ^ 2 := by
          rw [one_div_ten_pow_sq 38]
  have hc_S : (1 : ℝ) ≤ (1 - 2 / 10 ^ 10) * (1 - 2 / 10 ^ 12) * (1 + 1 / 10 ^ 9) := by
    norm_num
  have hS : S ≤ (1 - 2 / 10 ^ 10) * (1 - 2 / 10 ^ 12) * ((1 + 1 / 10 ^ 9) * S) := by
    calc S = 1 * S := (one_mul S).symm
      _ ≤ ((1 - 2 / 10 ^ 10) * (1 - 2 / 10 ^ 12) * (1 + 1 / 10 ^ 9)) * S :=
          mul_le_mul_of_nonneg_right hc_S S0
      _ = (1 - 2 / 10 ^ 10) * (1 - 2 / 10 ^ 12) * ((1 + 1 / 10 ^ 9) * S) := mul_assoc _ _ _
  have hT_mul :
      (1 - 2 / 10 ^ 10) * (1 - 2 / 10 ^ 12) * ∑ i ∈ s, W i * (P i * Z i) ≤
        (1 - 2 / 10 ^ 10) * (1 - 2 / 10 ^ 12) *
          ((1 + 1 / 10 ^ 9) * S + (1 / (10 : ℝ) ^ 38) ^ 2) := by
    calc (1 - 2 / 10 ^ 10) * (1 - 2 / 10 ^ 12) * ∑ i ∈ s, W i * (P i * Z i)
        = (1 - 2 / 10 ^ 10) * ((1 - 2 / 10 ^ 12) * ∑ i ∈ s, W i * (P i * Z i)) :=
          mul_assoc _ _ _
      _ ≤ (1 - 2 / 10 ^ 10) *
            ((∑ i ∈ s, W i * h i) + (η + 5 / (10 : ℝ) ^ 301 * Y ^ 2) * ∑ i ∈ s, W i) :=
          mul_le_mul_of_nonneg_left hsum1 hc10_pos.le
      _ = (1 - 2 / 10 ^ 10) * (∑ i ∈ s, W i * h i) +
            (1 - 2 / 10 ^ 10) * ((η + 5 / (10 : ℝ) ^ 301 * Y ^ 2) * ∑ i ∈ s, W i) :=
          mul_add _ _ _
      _ ≤ (S + L) +
            (1 - 2 / 10 ^ 10) * ((η + 5 / (10 : ℝ) ^ 301 * Y ^ 2) * ∑ i ∈ s, W i) :=
          by linarith [sum]
      _ = S + (L +
            (1 - 2 / 10 ^ 10) * ((η + 5 / (10 : ℝ) ^ 301 * Y ^ 2) * ∑ i ∈ s, W i)) :=
          add_assoc _ _ _
      _ ≤ (1 - 2 / 10 ^ 10) * (1 - 2 / 10 ^ 12) * ((1 + 1 / 10 ^ 9) * S) +
            (1 - 2 / 10 ^ 10) * (1 - 2 / 10 ^ 12) * (1 / (10 : ℝ) ^ 38) ^ 2 :=
          add_le_add hS h_err_tot
      _ = (1 - 2 / 10 ^ 10) * (1 - 2 / 10 ^ 12) *
            ((1 + 1 / 10 ^ 9) * S + (1 / (10 : ℝ) ^ 38) ^ 2) :=
          (mul_add _ _ _).symm
  have hT : ∑ i ∈ s, W i * (P i * Z i) ≤
      (1 + 1 / 10 ^ 9) * S + (1 / (10 : ℝ) ^ 38) ^ 2 :=
    le_of_mul_le_mul_left hT_mul hc_pos
  exact sqrt_le_sqrt_add
    (mul_nonneg (by norm_num) S0)
    (div_nonneg (by norm_num) (ten_pow_pos 38).le)
    hT

end adjoint.adjoint_defect.CellMath
