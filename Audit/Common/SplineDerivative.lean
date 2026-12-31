import Audit.weights.functions
import Audit.Common.DoubleGap

/-!
# The derivative of the cut-off

`orbit/cell_grid.md`: `|t (1 - t) chi'(t)| <= d 2^53` (`SplineDerivative.spline_derivative_bound`, and
`spline_sum_derivative_bound` for the spline itself).
-/

open NSOrbit NSOrbit.KitFloat Common bounds.bernstein weights.functions DoubleGap

namespace SplineDerivative

/-! ## The derivative of the cut-off -/

/-- **`|t (1 - t) chi'(t)| <= d 2^53`** on every cell `[k mu, k (mu + 1)]`, for a spline of degree `d` whose knots are
doubles in `[0, 1]` and whose coefficients lie in `[0, 1]`. `chi` is here the polynomial of the cell. -/
theorem spline_derivative_bound {k : ℕ → ℝ} {d mu : ℕ} {c : ℕ → ℝ} (hd : d ≤ mu) (d1 : 1 ≤ d) (hk : Monotone k)
    (doubles : ∀ n, IsFloat64Unbounded (k n)) (k0 : 0 ≤ k 0) (lt : k mu < k (mu + 1)) (k1 : k (mu + 1) ≤ 1)
    (coef : ∀ n, 0 ≤ c n ∧ c n ≤ 1) {t : ℝ} (ht : t ∈ Set.Icc (k mu) (k (mu + 1))) :
    ‖((t * (1 - t) : ℝ) : ℂ) * deriv (Blossom.poly k d mu (fun n => (c n : ℂ))) t‖ ≤ d * 2 ^ 53 := by
  have u0 : 0 < u := by unfold u; positivity
  rw [(Blossom.hasDerivAt_poly (c := fun n => (c n : ℂ)) hd d1 hk lt t).deriv]
  unfold Blossom.poly Blossom.blossom
  have e1 : mu - 1 + 1 = mu := by omega
  obtain ⟨W, W0, W1, level⟩ := Blossom.blossomLevel_convex (k := fun n => k (n + 1)) (d := d - 1) (mu := mu - 1)
    (u := fun _ => t) (by omega) (fun a b h => hk (by omega)) (by
      show k (mu - 1 + 1) < k (mu - 1 + 1 + 1)
      rw [e1]; exact lt) (fun l _ => by
      show t ∈ Set.Icc (k (mu - 1 + 1)) (k (mu - 1 + 1 + 1))
      rw [e1]; exact ht) (d - 1) (d - 1) le_rfl le_rfl
  rw [level]
  have t0 : 0 ≤ t := le_trans k0 (le_trans (hk (Nat.zero_le _)) ht.1)
  have t1 : t ≤ 1 := ht.2.trans k1
  have each : ∀ r : Fin (d - 1 + 1),
      t * ‖Blossom.derivCoef k d (fun n => (c n : ℂ)) (mu - 1 - (d - 1) + r.val)‖ ≤ d * 2 ^ 53 := by
    intro r
    have r2 := r.2
    set m := mu - 1 - (d - 1) + r.val with hm
    have a_le : k (m + 1) ≤ k mu := hk (by omega)
    have b_ge : k (mu + 1) ≤ k (m + d + 1) := hk (by omega)
    have a0 : 0 ≤ k (m + 1) := le_trans k0 (hk (Nat.zero_le _))
    have ab : k (m + 1) < k (m + d + 1) := lt_of_le_of_lt a_le (lt_of_lt_of_le lt b_ge)
    have gap := double_gap (doubles (m + 1)) (doubles (m + d + 1)) a0 ab
    have b0 : 0 < k (m + d + 1) := lt_of_le_of_lt a0 ab
    have g0 : 0 < k (m + d + 1) - k (m + 1) := sub_pos.2 ab
    have dc : |c (m + 1) - c m| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [(coef m).1, (coef m).2, (coef (m + 1)).1, (coef (m + 1)).2]
    have nrm : ‖Blossom.derivCoef k d (fun n => (c n : ℂ)) m‖
        = d * (|c (m + 1) - c m| / (k (m + d + 1) - k (m + 1))) := by
      unfold Blossom.derivCoef Blossom.delta
      rw [norm_mul, norm_div, Complex.norm_natCast, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos g0]
    rw [nrm]
    have q : |c (m + 1) - c m| / (k (m + d + 1) - k (m + 1)) ≤ 1 / (u * k (m + d + 1)) :=
      div_le_div₀ zero_le_one dc (mul_pos u0 b0) gap
    have tb : t ≤ k (m + d + 1) := ht.2.trans b_ge
    have s : t * (1 / (u * k (m + d + 1))) ≤ 2 ^ 53 := by
      rw [mul_one_div, div_le_iff₀ (mul_pos u0 b0)]
      have e : (2 : ℝ) ^ 53 * (u * k (m + d + 1)) = k (m + d + 1) := by
        have : (2 : ℝ) ^ 53 * u = 1 := by unfold u; norm_num
        rw [← mul_assoc, this, one_mul]
      rw [e]; exact tb
    have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    calc t * (d * (|c (m + 1) - c m| / (k (m + d + 1) - k (m + 1))))
        = d * (t * (|c (m + 1) - c m| / (k (m + d + 1) - k (m + 1)))) := by ring
      _ ≤ d * (t * (1 / (u * k (m + d + 1)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left q t0) d0
      _ ≤ d * 2 ^ 53 := mul_le_mul_of_nonneg_left s d0
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg t0 (by linarith))]
  have sum : t * ‖∑ r : Fin (d - 1 + 1),
      (W r : ℂ) * Blossom.derivCoef k d (fun n => (c n : ℂ)) (mu - 1 - (d - 1) + r.val)‖ ≤ d * 2 ^ 53 := by
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) t0).trans ?_
    rw [Finset.mul_sum]
    have h : ∀ r ∈ Finset.univ, t * ‖(W r : ℂ) * Blossom.derivCoef k d (fun n => (c n : ℂ))
        (mu - 1 - (d - 1) + r.val)‖ ≤ W r * (d * 2 ^ 53) := by
      intro r _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (W0 r), ← mul_assoc, mul_comm t,
        mul_assoc]
      exact mul_le_mul_of_nonneg_left (each r) (W0 r)
    refine (Finset.sum_le_sum h).trans ?_
    rw [← Finset.sum_mul, W1, one_mul]
  have e : ∀ z : ℝ, t * (1 - t) * z = (1 - t) * (t * z) := fun z => by ring
  rw [e]
  exact (mul_le_of_le_one_left (mul_nonneg t0 (norm_nonneg _)) (by linarith)).trans sum

/-- The same for the spline itself, inside a cell. -/
theorem spline_sum_derivative_bound {k : ℕ → ℝ} {d mu N : ℕ} {c : ℕ → ℝ} (hd : d ≤ mu) (d1 : 1 ≤ d)
    (hk : Monotone k) (doubles : ∀ n, IsFloat64Unbounded (k n)) (k0 : 0 ≤ k 0) (k1 : k (mu + 1) ≤ 1)
    (coef : ∀ n, 0 ≤ c n ∧ c n ≤ 1) (hN : mu < N) {t : ℝ} (ht : t ∈ Set.Ioo (k mu) (k (mu + 1))) :
    ∃ D : ℂ, HasDerivAt (fun s => ∑ i ∈ Finset.range N, (c i : ℂ) * (Blossom.bspline k d i s : ℂ)) D t ∧
      ‖((t * (1 - t) : ℝ) : ℂ) * D‖ ≤ d * 2 ^ 53 := by
  have lt : k mu < k (mu + 1) := ht.1.trans ht.2
  have h := Blossom.hasDerivAt_poly (c := fun n => (c n : ℂ)) hd d1 hk lt t
  refine ⟨_, h.congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact Blossom.poly_eq_spline hd hk hN ⟨hs.1.le, hs.2⟩
  · have b := spline_derivative_bound hd d1 hk doubles k0 lt k1 coef ⟨ht.1.le, ht.2.le⟩
    rwa [h.deriv] at b

/-! ## The assumptions can hold together -/

/-- Degree 1, knots 0, 0, 1, 1, all coefficients 0, at the point 0. -/
example : ‖((0 * (1 - 0) : ℝ) : ℂ)
      * deriv (Blossom.poly (fun n => if n ≤ 1 then (0 : ℝ) else 1) 1 1 (fun _ => ((0 : ℝ) : ℂ))) 0‖
    ≤ ((1 : ℕ) : ℝ) * 2 ^ 53 := by
  refine spline_derivative_bound (k := fun n => if n ≤ 1 then (0 : ℝ) else 1) (d := 1) (mu := 1) (c := fun _ => 0)
    le_rfl le_rfl (fun a b h => ?_) (fun n => ?_) ?_ ?_ ?_ (fun _ => ⟨le_rfl, zero_le_one⟩) (t := 0) ?_
  · change (if a ≤ 1 then (0 : ℝ) else 1) ≤ (if b ≤ 1 then (0 : ℝ) else 1)
    split_ifs <;> first | exact le_rfl | exact zero_le_one | (exfalso; omega)
  · change IsFloat64Unbounded (if n ≤ 1 then (0 : ℝ) else 1)
    split_ifs
    · exact ⟨0, 0, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, 0, by norm_num, by norm_num, by norm_num⟩
  · norm_num
  · norm_num
  · norm_num
  · norm_num

end SplineDerivative

#print axioms SplineDerivative.spline_derivative_bound
#print axioms SplineDerivative.spline_sum_derivative_bound
