import Mathlib

/-!
The quadratic form of three error vectors with mode weights as large as `4/5 (mult/2)`, `4/5 (mult/2)`, `4 mult`: at
most `9 eta^2`. For the weights `1/(o^2 + 1/4)` in the columns ROUNDING of `cell_bounds`.
-/

namespace adjoint.adjoint_defect.CellMath

private lemma norm_comb_sq_le (a b : ℝ) (z w : ℂ) :
    ‖(a : ℂ) * z + (b : ℂ) * w‖ ^ 2 ≤ (|a| + |b|) * (|a| * ‖z‖ ^ 2 + |b| * ‖w‖ ^ 2) := by
  have htri : ‖(a : ℂ) * z + (b : ℂ) * w‖ ≤ |a| * ‖z‖ + |b| * ‖w‖ := by
    calc ‖(a : ℂ) * z + (b : ℂ) * w‖
        ≤ ‖(a : ℂ) * z‖ + ‖(b : ℂ) * w‖ := norm_add_le _ _
      _ = ‖(a : ℂ)‖ * ‖z‖ + ‖(b : ℂ)‖ * ‖w‖ := by rw [norm_mul, norm_mul]
      _ = |a| * ‖z‖ + |b| * ‖w‖ := by simp [Real.norm_eq_abs]
  have hsq : ‖(a : ℂ) * z + (b : ℂ) * w‖ ^ 2 ≤ (|a| * ‖z‖ + |b| * ‖w‖) ^ 2 := by
    nlinarith [htri, norm_nonneg ((a : ℂ) * z + (b : ℂ) * w)]
  have hdiff_nonneg : 0 ≤ |a| * |b| * (‖z‖ - ‖w‖) ^ 2 :=
    mul_nonneg (mul_nonneg (abs_nonneg a) (abs_nonneg b)) (sq_nonneg (‖z‖ - ‖w‖))
  have hdiff_eq :
      (|a| + |b|) * (|a| * ‖z‖ ^ 2 + |b| * ‖w‖ ^ 2) - (|a| * ‖z‖ + |b| * ‖w‖) ^ 2 =
      |a| * |b| * (‖z‖ - ‖w‖) ^ 2 := by
    ring
  linarith

private lemma weighted_comb_bound {ι : Type} [Fintype ι] (mult : ι → ℝ) (u v : ι → ℂ)
    (a b η : ℝ) (hmult : ∀ i, 0 ≤ mult i)
    (hu : ∑ i, mult i * ‖u i‖ ^ 2 ≤ η ^ 2)
    (hv : ∑ i, mult i * ‖v i‖ ^ 2 ≤ η ^ 2) :
    ∑ i, mult i * ‖(a : ℂ) * u i + (b : ℂ) * v i‖ ^ 2 ≤ (|a| + |b|) ^ 2 * η ^ 2 := by
  have hsum : ∑ i, mult i * ‖(a : ℂ) * u i + (b : ℂ) * v i‖ ^ 2 ≤
      ∑ i, mult i * ((|a| + |b|) * (|a| * ‖u i‖ ^ 2 + |b| * ‖v i‖ ^ 2)) :=
    Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (norm_comb_sq_le a b (u i) (v i)) (hmult i)
  have hrhs : ∑ i, mult i * ((|a| + |b|) * (|a| * ‖u i‖ ^ 2 + |b| * ‖v i‖ ^ 2)) =
      (|a| + |b|) * (|a| * (∑ i, mult i * ‖u i‖ ^ 2) + |b| * (∑ i, mult i * ‖v i‖ ^ 2)) := by
    calc ∑ i, mult i * ((|a| + |b|) * (|a| * ‖u i‖ ^ 2 + |b| * ‖v i‖ ^ 2))
        = ∑ i, ((|a| + |b|) * |a| * (mult i * ‖u i‖ ^ 2) +
            (|a| + |b|) * |b| * (mult i * ‖v i‖ ^ 2)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
      _ = (∑ i, (|a| + |b|) * |a| * (mult i * ‖u i‖ ^ 2)) +
            (∑ i, (|a| + |b|) * |b| * (mult i * ‖v i‖ ^ 2)) := Finset.sum_add_distrib
      _ = (|a| + |b|) * |a| * (∑ i, mult i * ‖u i‖ ^ 2) +
            (|a| + |b|) * |b| * (∑ i, mult i * ‖v i‖ ^ 2) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ = (|a| + |b|) * (|a| * (∑ i, mult i * ‖u i‖ ^ 2) +
            |b| * (∑ i, mult i * ‖v i‖ ^ 2)) := by
          ring
  have hbound :
      (|a| + |b|) * (|a| * (∑ i, mult i * ‖u i‖ ^ 2) + |b| * (∑ i, mult i * ‖v i‖ ^ 2)) ≤
      (|a| + |b|) ^ 2 * η ^ 2 := by
    have ha : 0 ≤ |a| := abs_nonneg a
    have hb : 0 ≤ |b| := abs_nonneg b
    have hab : 0 ≤ |a| + |b| := add_nonneg ha hb
    calc (|a| + |b|) * (|a| * (∑ i, mult i * ‖u i‖ ^ 2) + |b| * (∑ i, mult i * ‖v i‖ ^ 2))
        ≤ (|a| + |b|) * (|a| * η ^ 2 + |b| * η ^ 2) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)) hab
      _ = (|a| + |b|) ^ 2 * η ^ 2 := by ring
  linarith

private lemma complex_parallelogram_I (c z : ℂ) :
    ‖c + Complex.I * z‖ ^ 2 + ‖c - Complex.I * z‖ ^ 2 = 2 * ‖c‖ ^ 2 + 2 * ‖z‖ ^ 2 := by
  have hpar := parallelogram_law_with_norm ℂ c (Complex.I * z)
  have hIz : ‖Complex.I * z‖ = ‖z‖ := by rw [norm_mul, Complex.norm_I, one_mul]
  rw [hIz] at hpar
  linarith [sq ‖c + Complex.I * z‖, sq ‖c - Complex.I * z‖, sq ‖c‖, sq ‖z‖]

theorem form_le_large (ι : Type) [Fintype ι] (mult wp wm wz : ι → ℝ) (e1 e2 e3 : ι → ℂ) (x q η : ℝ)
    (hmult : ∀ i, 0 ≤ mult i)
    (hwp : ∀ i, 0 ≤ wp i ∧ wp i ≤ 4 / 5 * (mult i / 2))
    (hwm : ∀ i, 0 ≤ wm i ∧ wm i ≤ 4 / 5 * (mult i / 2))
    (hwz : ∀ i, 0 ≤ wz i ∧ wz i ≤ 4 * mult i)
    (hx : |x| ≤ 1) (hq : q = 1 - x ^ 2) (hη : 0 ≤ η)
    (h1 : ∑ i, mult i * ‖e1 i‖ ^ 2 ≤ η ^ 2) (h2 : ∑ i, mult i * ‖e2 i‖ ^ 2 ≤ η ^ 2)
    (h3 : ∑ i, mult i * ‖e3 i‖ ^ 2 ≤ η ^ 2) :
    ∑ i, (q * (wp i * ‖e1 i + (x : ℂ) * e2 i + Complex.I * e3 i‖ ^ 2 +
          wm i * ‖e1 i + (x : ℂ) * e2 i - Complex.I * e3 i‖ ^ 2) +
        wz i * ‖(x : ℂ) * e1 i - (q : ℂ) * e2 i‖ ^ 2) ≤ 9 * η ^ 2 := by
  have hq_abs : q = 1 - |x| ^ 2 := by
    rw [hq, sq_abs]
  have hq_nonneg : 0 ≤ q := by
    nlinarith [abs_nonneg x, hx, hq_abs]
  rw [Finset.sum_add_distrib]
  have hq_part :
      ∑ i, q * (wp i * ‖e1 i + (x : ℂ) * e2 i + Complex.I * e3 i‖ ^ 2 +
          wm i * ‖e1 i + (x : ℂ) * e2 i - Complex.I * e3 i‖ ^ 2) ≤ 2 * η ^ 2 := by
    have hterm : ∀ i,
        q * (wp i * ‖e1 i + (x : ℂ) * e2 i + Complex.I * e3 i‖ ^ 2 +
            wm i * ‖e1 i + (x : ℂ) * e2 i - Complex.I * e3 i‖ ^ 2) ≤
        (4 / 5 * q) * (mult i * ‖e1 i + (x : ℂ) * e2 i‖ ^ 2 + mult i * ‖e3 i‖ ^ 2) := by
      intro i
      have hpar := complex_parallelogram_I (e1 i + (x : ℂ) * e2 i) (e3 i)
      have hwp_le : wp i * ‖e1 i + (x : ℂ) * e2 i + Complex.I * e3 i‖ ^ 2 ≤
          (4 / 5 * (mult i / 2)) * ‖e1 i + (x : ℂ) * e2 i + Complex.I * e3 i‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (hwp i).2 (sq_nonneg _)
      have hwm_le : wm i * ‖e1 i + (x : ℂ) * e2 i - Complex.I * e3 i‖ ^ 2 ≤
          (4 / 5 * (mult i / 2)) * ‖e1 i + (x : ℂ) * e2 i - Complex.I * e3 i‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (hwm i).2 (sq_nonneg _)
      have hinner :
          wp i * ‖e1 i + (x : ℂ) * e2 i + Complex.I * e3 i‖ ^ 2 +
            wm i * ‖e1 i + (x : ℂ) * e2 i - Complex.I * e3 i‖ ^ 2 ≤
          4 / 5 * (mult i * ‖e1 i + (x : ℂ) * e2 i‖ ^ 2 + mult i * ‖e3 i‖ ^ 2) := by
        calc wp i * ‖e1 i + (x : ℂ) * e2 i + Complex.I * e3 i‖ ^ 2 +
              wm i * ‖e1 i + (x : ℂ) * e2 i - Complex.I * e3 i‖ ^ 2
            ≤ (4 / 5 * (mult i / 2)) * ‖e1 i + (x : ℂ) * e2 i + Complex.I * e3 i‖ ^ 2 +
                (4 / 5 * (mult i / 2)) * ‖e1 i + (x : ℂ) * e2 i - Complex.I * e3 i‖ ^ 2 :=
              add_le_add hwp_le hwm_le
          _ = (4 / 5 * (mult i / 2)) * (‖e1 i + (x : ℂ) * e2 i + Complex.I * e3 i‖ ^ 2 +
                ‖e1 i + (x : ℂ) * e2 i - Complex.I * e3 i‖ ^ 2) := by ring
          _ = (4 / 5 * (mult i / 2)) *
                (2 * ‖e1 i + (x : ℂ) * e2 i‖ ^ 2 + 2 * ‖e3 i‖ ^ 2) := by rw [hpar]
          _ = 4 / 5 * (mult i * ‖e1 i + (x : ℂ) * e2 i‖ ^ 2 + mult i * ‖e3 i‖ ^ 2) := by ring
      calc q * (wp i * ‖e1 i + (x : ℂ) * e2 i + Complex.I * e3 i‖ ^ 2 +
              wm i * ‖e1 i + (x : ℂ) * e2 i - Complex.I * e3 i‖ ^ 2)
          ≤ q * (4 / 5 * (mult i * ‖e1 i + (x : ℂ) * e2 i‖ ^ 2 + mult i * ‖e3 i‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hinner hq_nonneg
        _ = (4 / 5 * q) * (mult i * ‖e1 i + (x : ℂ) * e2 i‖ ^ 2 + mult i * ‖e3 i‖ ^ 2) := by ring
    have hc : ∑ i, mult i * ‖e1 i + (x : ℂ) * e2 i‖ ^ 2 ≤ (1 + |x|) ^ 2 * η ^ 2 := by
      have hcomb := weighted_comb_bound mult e1 e2 1 x η hmult h1 h2
      have heq : ∑ i, mult i * ‖e1 i + (x : ℂ) * e2 i‖ ^ 2 =
          ∑ i, mult i * ‖((1 : ℝ) : ℂ) * e1 i + (x : ℂ) * e2 i‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp
      rw [heq]
      rw [abs_one] at hcomb
      exact hcomb
    have hpoly : q * ((1 + |x|) ^ 2 + 1) ≤ 5 / 2 := by
      have hsq_nonneg : 0 ≤ (|x| ^ 2 + |x| - 1 / 2) ^ 2 + (|x| - 1 / 2) ^ 2 :=
        add_nonneg (sq_nonneg _) (sq_nonneg _)
      have hident : 5 / 2 - (1 - |x| ^ 2) * ((1 + |x|) ^ 2 + 1) =
          (|x| ^ 2 + |x| - 1 / 2) ^ 2 + (|x| - 1 / 2) ^ 2 := by
        ring
      rw [hq_abs]
      linarith
    have hq45 : 0 ≤ 4 / 5 * q := by linarith
    calc ∑ i, q * (wp i * ‖e1 i + (x : ℂ) * e2 i + Complex.I * e3 i‖ ^ 2 +
            wm i * ‖e1 i + (x : ℂ) * e2 i - Complex.I * e3 i‖ ^ 2)
        ≤ ∑ i, (4 / 5 * q) * (mult i * ‖e1 i + (x : ℂ) * e2 i‖ ^ 2 + mult i * ‖e3 i‖ ^ 2) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = (4 / 5 * q) *
            ((∑ i, mult i * ‖e1 i + (x : ℂ) * e2 i‖ ^ 2) + (∑ i, mult i * ‖e3 i‖ ^ 2)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ (4 / 5 * q) * ((1 + |x|) ^ 2 * η ^ 2 + η ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add hc h3) hq45
      _ = 4 / 5 * (q * ((1 + |x|) ^ 2 + 1)) * η ^ 2 := by ring
      _ ≤ 4 / 5 * (5 / 2) * η ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpoly (by norm_num)) (sq_nonneg η)
      _ = 2 * η ^ 2 := by ring
  have hz_part :
      ∑ i, wz i * ‖(x : ℂ) * e1 i - (q : ℂ) * e2 i‖ ^ 2 ≤ 25 / 4 * η ^ 2 := by
    have hcomb : ∑ i, mult i * ‖(x : ℂ) * e1 i - (q : ℂ) * e2 i‖ ^ 2 ≤
        (|x| + q) ^ 2 * η ^ 2 := by
      have hraw := weighted_comb_bound mult e1 e2 x (-q) η hmult h1 h2
      have hsub : ∀ i, (x : ℂ) * e1 i - (q : ℂ) * e2 i =
          (x : ℂ) * e1 i + ((-q : ℝ) : ℂ) * e2 i := by
        intro i
        rw [Complex.ofReal_neg]
        ring
      have heq : ∑ i, mult i * ‖(x : ℂ) * e1 i - (q : ℂ) * e2 i‖ ^ 2 =
          ∑ i, mult i * ‖(x : ℂ) * e1 i + ((-q : ℝ) : ℂ) * e2 i‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ => by rw [hsub i]
      rw [heq]
      rw [abs_neg, abs_of_nonneg hq_nonneg] at hraw
      exact hraw
    have hxq_le : |x| + q ≤ 5 / 4 := by
      have hsq_nonneg : 0 ≤ (|x| - 1 / 2) ^ 2 := sq_nonneg _
      have hident : 5 / 4 - (|x| + (1 - |x| ^ 2)) = (|x| - 1 / 2) ^ 2 := by ring
      rw [hq_abs]
      linarith
    have hxq_sq : (|x| + q) ^ 2 ≤ 25 / 16 := by
      have hxq_nonneg : 0 ≤ |x| + q := add_nonneg (abs_nonneg x) hq_nonneg
      nlinarith
    calc ∑ i, wz i * ‖(x : ℂ) * e1 i - (q : ℂ) * e2 i‖ ^ 2
        ≤ ∑ i, 4 * (mult i * ‖(x : ℂ) * e1 i - (q : ℂ) * e2 i‖ ^ 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hwz i).2 (sq_nonneg _)
      _ = 4 * ∑ i, mult i * ‖(x : ℂ) * e1 i - (q : ℂ) * e2 i‖ ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ 4 * ((|x| + q) ^ 2 * η ^ 2) :=
          mul_le_mul_of_nonneg_left hcomb (by norm_num)
      _ ≤ 4 * (25 / 16 * η ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hxq_sq (sq_nonneg η)) (by norm_num)
      _ = 25 / 4 * η ^ 2 := by ring
  linarith [sq_nonneg η]

end adjoint.adjoint_defect.CellMath
