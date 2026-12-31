import Mathlib

/-!
# The loss `a0` of the projected defect

Page `defect/projected.md`, `projected_bound`, "Why", *Loss*, items 1-5, as arithmetic. Here `η = 2^-1074`, `w`
bounds the weights of the nodes and `τ` is the largest product `τ_|l| fac_K`. The sums are those of the page:
`S1` from the kept rows, `S2`, `S3`, `S4` from `fit_residual2`, `unfitted2`, `other_rows2`.

`ProjectedLoss.count`, `three_products`, `square_sum` (items 1, 2), `values_short` (end of item 2), `row_slack`,
`kept_sum` (item 3), `total`, `a0_le` (items 2-4), `binary_gap`, `ring_weight`, `last_ring_weight`, `node_weight_M`,
`node_weight_M'`, `a0_M`, `a0_M'` (item 5). The conditions (M), (M') and `τ` are facts of a run and enter as
hypotheses of item 5.

Not here: that a product loses at most `η/2` besides its relative error (the arithmetic model), and the majorant
errors `e/om` on the ellipses (`chebyshev_majorant`), which `ring_weight` and `last_ring_weight` take as given.
-/

open Real

namespace ProjectedLoss

/-- `η / 2`, what one product can lose. -/
noncomputable def h : ℝ := (2 : ℝ) ^ (-1075 : ℤ)

lemma h_pos : 0 < h := by unfold h; positivity

/-- Exponents above 256 are not evaluated by the tactics, so large powers are written as powers of powers. -/
lemma h_le : h ≤ 2.48 * (1e-162) ^ 2 := by
  have e : h = 1 / (2 : ℝ) ^ 1075 := by
    unfold h; rw [zpow_neg, one_div]; norm_cast
  rw [e, div_le_iff₀ (by positivity), show (2 : ℝ) ^ 1075 = (2 ^ 215) ^ 5 from pow_mul 2 215 5]
  norm_num

/-! ### Items 1 and 2: the sums `S2`, `S3`, `S4` -/

/-- **Item 1.** At most `136^2` nodes, `401^2` labels, 34,056 cells and 3 components. -/
theorem count : (136 ^ 2 * 401 ^ 2 * 34056 * 3 : ℝ) < 3.1e14 := by norm_num

/-- A term is a square, times a weight, times a factor: three rounded products, each of which may lose `η/2`. -/
theorem three_products {v W F u p1 p2 p3 : ℝ} (W0 : 0 ≤ W) (F0 : 0 ≤ F) (u0 : 0 ≤ u) (u1 : u ≤ 1)
    (s : v ^ 2 * (1 - u) - h ≤ p1) (t : p1 * W * (1 - u) - h ≤ p2) (f : p2 * F * (1 - u) - h ≤ p3) :
    v ^ 2 * W * F * (1 - u) ^ 3 ≤ p3 + h * (F * W + F + 1) := by
  have h0 := h_pos
  have a : 0 ≤ 1 - u := by linarith
  have b : 1 - u ≤ 1 := by linarith
  have t' : ((v ^ 2 * (1 - u) - h) * W * (1 - u) - h) * F * (1 - u) - h ≤ p3 := by
    refine le_trans ?_ f
    have : (v ^ 2 * (1 - u) - h) * W * (1 - u) - h ≤ p2 := by
      refine le_trans ?_ t
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right s W0) a
      linarith
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this F0) a
    linarith
  have c1 : h * W * F * (1 - u) ^ 2 ≤ h * W * F :=
    mul_le_of_le_one_right (by positivity) (pow_le_one₀ a b)
  have c2 : h * F * (1 - u) ≤ h * F := mul_le_of_le_one_right (by positivity) b
  have e : ((v ^ 2 * (1 - u) - h) * W * (1 - u) - h) * F * (1 - u) - h =
      v ^ 2 * W * F * (1 - u) ^ 3 - h * W * F * (1 - u) ^ 2 - h * F * (1 - u) - h := by ring
  have e' : h * (F * W + F + 1) = h * W * F + h * F + h := by ring
  linarith

lemma sqrt_add_le' {a b : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) : √(a + b) ≤ √a + √b := by
  rw [sqrt_le_left (by positivity)]
  have := mul_nonneg (sqrt_nonneg a) (sqrt_nonneg b)
  rw [add_sq, sq_sqrt a0, sq_sqrt b0]
  linarith

/-- **Item 2.** A squared sum of fewer than `3.1e14` terms, each short by at most `h (F W + F + 1)`, loses after
`4π` and the root less than `3e-154 √(w max(1,τ))`. -/
theorem square_sum {ι : Type*} [Fintype ι] (N : (Fintype.card ι : ℝ) ≤ 3.1e14) (E C W F : ι → ℝ) {w τ : ℝ}
    (w1 : 1 ≤ w) (τ0 : 0 ≤ τ) (C0 : ∀ i, 0 ≤ C i) (W0 : ∀ i, 0 ≤ W i) (Ww : ∀ i, W i ≤ w) (F0 : ∀ i, 0 ≤ F i)
    (Fτ : ∀ i, F i ≤ 2.01 * τ) (short : ∀ i, E i ≤ C i + h * (F i * W i + F i + 1)) :
    √(4 * π * ∑ i, E i) ≤ √(4 * π * ∑ i, C i) + 3e-154 * √(w * max 1 τ) := by
  set m := max 1 τ with hm
  have m1 : 1 ≤ m := le_max_left _ _
  have mτ : τ ≤ m := le_max_right _ _
  have h0 := h_pos
  have each : ∀ i, h * (F i * W i + F i + 1) ≤ h * (5.02 * (w * m)) := by
    intro i
    refine mul_le_mul_of_nonneg_left ?_ h0.le
    have Fm : F i ≤ 2.01 * m := (Fτ i).trans (by linarith)
    have a : F i * W i ≤ 2.01 * m * w := mul_le_mul Fm (Ww i) (W0 i) (by positivity)
    have b : 2.01 * m ≤ 2.01 * m * w := le_mul_of_one_le_right (by positivity) w1
    have c : 1 ≤ w * m := one_le_mul_of_one_le_of_one_le w1 m1
    linarith [show 2.01 * m * w = 2.01 * (w * m) by ring]
  have sumle : ∑ i, E i ≤ (∑ i, C i) + (3.9 * (1e-103) ^ 3) * (w * m) := by
    have s := Finset.sum_le_sum (s := Finset.univ) fun i _ => (short i).trans (add_le_add le_rfl (each i))
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at s
    refine s.trans (add_le_add le_rfl ?_)
    have wm : 0 ≤ w * m := by positivity
    have n : (Fintype.card ι : ℝ) * h ≤ 3.1e14 * (2.48 * (1e-162) ^ 2) :=
      mul_le_mul N h_le h0.le (by norm_num)
    have := mul_le_mul_of_nonneg_right n (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5.02) wm)
    refine le_trans (le_of_eq (by ring)) (this.trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) wm
  have p := pi_pos
  have S0 : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => C0 i
  have wm : 0 ≤ w * m := by positivity
  have main : 4 * π * ∑ i, E i ≤ 4 * π * (∑ i, C i) + (3e-154) ^ 2 * (w * m) := by
    refine (mul_le_mul_of_nonneg_left sumle (by positivity)).trans ?_
    rw [mul_add]
    refine add_le_add le_rfl ?_
    have c : 4 * π * (3.9 * (1e-103) ^ 3) ≤ (3e-154 : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right pi_lt_d2.le (by norm_num : (0 : ℝ) ≤ 4 * (3.9 * (1e-103) ^ 3))
      refine le_trans (le_of_eq (by ring)) (this.trans ?_)
      norm_num
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right c wm
  refine (sqrt_le_sqrt main).trans ((sqrt_add_le' (by positivity) (by positivity)).trans (le_of_eq ?_))
  rw [sqrt_mul (by positivity) (w * m), sqrt_sq (by norm_num)]

/-- The weighted root of a sum of squares obeys the triangle inequality. -/
lemma weighted_triangle {ι : Type*} [Fintype ι] (a b g : ι → ℝ) (g0 : ∀ i, 0 ≤ g i) :
    √(∑ i, (a i + b i) ^ 2 * g i) ≤ √(∑ i, a i ^ 2 * g i) + √(∑ i, b i ^ 2 * g i) := by
  have norm : ∀ f : ι → ℝ, ‖(WithLp.toLp 2 fun i => f i * √(g i) : EuclideanSpace ℝ ι)‖ = √(∑ i, f i ^ 2 * g i) := by
    intro f
    rw [EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [norm_eq_abs, sq_abs, mul_pow, sq_sqrt (g0 i)]
  rw [← norm, ← norm, ← norm]
  refine le_of_eq_of_le ?_ (norm_add_le _ _)
  congr 1
  rw [← WithLp.toLp_add]
  congr 1
  funext i
  simp only [Pi.add_apply]; ring

/-- **Item 2, last sentences.** The numbers under the square are themselves short by at most `3 * (1e-103) ^ 3`. -/
theorem values_short {ι : Type*} [Fintype ι] (N : (Fintype.card ι : ℝ) ≤ 3.1e14) (x v W F : ι → ℝ) {w τ : ℝ}
    (w1 : 1 ≤ w) (W0 : ∀ i, 0 ≤ W i) (Ww : ∀ i, W i ≤ w) (F0 : ∀ i, 0 ≤ F i) (Fτ : ∀ i, F i ≤ 2.01 * τ)
    (x0 : ∀ i, 0 ≤ x i) (short : ∀ i, x i ≤ v i + 3 * (1e-103) ^ 3) :
    √(4 * π * ∑ i, x i ^ 2 * (W i * F i)) ≤
      √(4 * π * ∑ i, v i ^ 2 * (W i * F i)) + (1e-150) ^ 2 * √(w * max 1 τ) := by
  set m := max 1 τ with hm
  have mτ : τ ≤ m := le_max_right _ _
  have m1 : 1 ≤ m := le_max_left _ _
  have p := pi_pos
  have g0 : ∀ i, 0 ≤ W i * F i := fun i => mul_nonneg (W0 i) (F0 i)
  have le : √(∑ i, x i ^ 2 * (W i * F i)) ≤ √(∑ i, (v i + 3 * (1e-103) ^ 3) ^ 2 * (W i * F i)) := by
    refine sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (x0 i) (short i) 2) (g0 i)
  have t := le.trans (weighted_triangle v (fun _ => 3 * (1e-103) ^ 3) _ g0)
  have wm : 0 ≤ w * m := by positivity
  have d : √(4 * π) * √(∑ i, (3 * (1e-103) ^ 3 : ℝ) ^ 2 * (W i * F i)) ≤ (1e-150) ^ 2 * √(w * m) := by
    rw [← sqrt_mul (by positivity)]
    have s : ∑ i, W i * F i ≤ 3.1e14 * (w * (2.01 * m)) := by
      have a := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
        mul_le_mul (Ww i) ((Fτ i).trans (by linarith : 2.01 * τ ≤ 2.01 * m)) (F0 i) (by linarith : (0 : ℝ) ≤ w)
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at a
      exact a.trans (mul_le_mul_of_nonneg_right N (by positivity))
    have main : 4 * π * ∑ i, (3 * (1e-103) ^ 3 : ℝ) ^ 2 * (W i * F i) ≤ ((1e-150) ^ 2) ^ 2 * (w * m) := by
      rw [← Finset.mul_sum]
      have c : (4 * π) * ((3 * (1e-103) ^ 3 : ℝ) ^ 2 * (3.1e14 * 2.01)) ≤ ((1e-150) ^ 2) ^ 2 := by
        have := mul_le_mul_of_nonneg_right pi_lt_d2.le
          (by norm_num : (0 : ℝ) ≤ 4 * ((3 * (1e-103) ^ 3) ^ 2 * (3.1e14 * 2.01)))
        refine le_trans (le_of_eq (by ring)) (this.trans ?_)
        norm_num
      have a := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left s (sq_nonneg (3 * (1e-103) ^ 3 : ℝ)))
        (by positivity : (0 : ℝ) ≤ 4 * π)
      refine a.trans ?_
      have b := mul_le_mul_of_nonneg_right c wm
      refine le_trans (le_of_eq (by ring)) b
    refine (sqrt_le_sqrt main).trans (le_of_eq ?_)
    rw [sqrt_mul (by positivity) (w * m), sqrt_sq (by norm_num)]
  have u := mul_le_mul_of_nonneg_left t (sqrt_nonneg (4 * π))
  rw [mul_add, ← sqrt_mul (by positivity), ← sqrt_mul (by positivity)] at u
  exact u.trans (add_le_add le_rfl d)

/-! ### Item 3: the sum `S1` -/

/-- **Item 3, one row.** At most 682 lost squares under a root, and moments uncertain by `1e-198` in each of 8 parts
times `size √length < 1.7e4`: together below `1e-159`. -/
theorem row_slack : √(682 * h) + 8 * 1e-198 * 1.7e4 < 1e-159 := by
  have a : √(682 * h) ≤ 5e-161 := by
    rw [sqrt_le_left (by norm_num)]
    refine (mul_le_mul_of_nonneg_left h_le (by norm_num)).trans ?_
    norm_num
  refine lt_of_le_of_lt (add_le_add a le_rfl) ?_
  norm_num

/-- **Item 3.** Fewer than `2^31` rows, each bound short by at most `1e-159`, each term by `h (3 W + 1)`. -/
theorem kept_sum {ι : Type*} [Fintype ι] (N : (Fintype.card ι : ℝ) ≤ 2 ^ 31) (x b C W : ι → ℝ) {τ : ℝ}
    (τ0 : 0 ≤ τ) (W0 : ∀ i, 0 ≤ W i) (Wτ : ∀ i, W i ≤ 2.01 * τ) (C0 : ∀ i, 0 ≤ C i) (x0 : ∀ i, 0 ≤ x i)
    (short : ∀ i, x i ≤ b i + 1e-159) (lost : ∀ i, b i ^ 2 * W i ≤ C i + h * (3 * W i + 1)) :
    √(4 * π * ∑ i, x i ^ 2 * W i) ≤ √(4 * π * ∑ i, C i) + 3e-154 * √(max 1 τ) := by
  set m := max 1 τ with hm
  have mτ : τ ≤ m := le_max_right _ _
  have m1 : 1 ≤ m := le_max_left _ _
  have p := pi_pos
  have h0 := h_pos
  have S0 : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => C0 i
  -- the slack of the bounds
  have first : √(∑ i, x i ^ 2 * W i) ≤ √(∑ i, b i ^ 2 * W i) + √(∑ i, (1e-159 : ℝ) ^ 2 * W i) := by
    have le : √(∑ i, x i ^ 2 * W i) ≤ √(∑ i, (b i + 1e-159) ^ 2 * W i) := by
      refine sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (x0 i) (short i) 2) (W0 i)
    exact le.trans (weighted_triangle b (fun _ => 1e-159) W W0)
  -- the lost products
  have second : ∑ i, b i ^ 2 * W i ≤ (∑ i, C i) + (3.8 * (1e-157) ^ 2) * m := by
    have s := Finset.sum_le_sum (s := Finset.univ) fun i _ => (lost i).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (show 3 * W i + 1 ≤ 7.03 * m by have := Wτ i; linarith) h0.le))
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at s
    refine s.trans (add_le_add le_rfl ?_)
    have m0 : 0 ≤ m := by linarith
    have n : (Fintype.card ι : ℝ) * h ≤ 2 ^ 31 * (2.48 * (1e-162) ^ 2) :=
      mul_le_mul N h_le h0.le (by norm_num)
    have := mul_le_mul_of_nonneg_right n (mul_nonneg (by norm_num : (0 : ℝ) ≤ 7.03) m0)
    refine le_trans (le_of_eq (by ring)) (this.trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) m0
  have m0 : 0 ≤ m := by linarith
  have a : √(4 * π) * √(∑ i, b i ^ 2 * W i) ≤ √(4 * π * ∑ i, C i) + 1e-156 * √m := by
    rw [← sqrt_mul (by positivity)]
    have main : 4 * π * ∑ i, b i ^ 2 * W i ≤ 4 * π * (∑ i, C i) + (1e-156) ^ 2 * m := by
      refine (mul_le_mul_of_nonneg_left second (by positivity)).trans ?_
      rw [mul_add]
      refine add_le_add le_rfl ?_
      have c : 4 * π * (3.8 * (1e-157) ^ 2) ≤ (1e-156 : ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_right pi_lt_d2.le (by norm_num : (0 : ℝ) ≤ 4 * (3.8 * (1e-157) ^ 2))
        refine le_trans (le_of_eq (by ring)) (this.trans ?_)
        norm_num
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right c m0
    refine (sqrt_le_sqrt main).trans ((sqrt_add_le' (by positivity) (by positivity)).trans (le_of_eq ?_))
    rw [sqrt_mul (by positivity) m, sqrt_sq (by norm_num)]
  have b' : √(4 * π) * √(∑ i, (1e-159 : ℝ) ^ 2 * W i) ≤ 2.5e-154 * √m := by
    rw [← sqrt_mul (by positivity)]
    have s : ∑ i, W i ≤ 2 ^ 31 * (2.01 * m) := by
      have a := Finset.sum_le_sum (s := Finset.univ) fun i _ => (Wτ i).trans (by linarith : 2.01 * τ ≤ 2.01 * m)
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at a
      exact a.trans (mul_le_mul_of_nonneg_right N (by positivity))
    have main : 4 * π * ∑ i, (1e-159 : ℝ) ^ 2 * W i ≤ (2.5e-154) ^ 2 * m := by
      rw [← Finset.mul_sum]
      have c : (4 * π) * ((1e-159 : ℝ) ^ 2 * (2 ^ 31 * 2.01)) ≤ (2.5e-154) ^ 2 := by
        have := mul_le_mul_of_nonneg_right pi_lt_d2.le
          (by norm_num : (0 : ℝ) ≤ 4 * ((1e-159) ^ 2 * (2 ^ 31 * 2.01)))
        refine le_trans (le_of_eq (by ring)) (this.trans ?_)
        norm_num
      have a := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left s (sq_nonneg (1e-159 : ℝ)))
        (by positivity : (0 : ℝ) ≤ 4 * π)
      refine a.trans ?_
      have b := mul_le_mul_of_nonneg_right c m0
      refine le_trans (le_of_eq (by ring)) b
    refine (sqrt_le_sqrt main).trans (le_of_eq ?_)
    rw [sqrt_mul (by positivity) m, sqrt_sq (by norm_num)]
  have u := mul_le_mul_of_nonneg_left first (sqrt_nonneg (4 * π))
  rw [mul_add, ← sqrt_mul (by positivity)] at u
  have v := u.trans (add_le_add a b')
  have w : (1e-156 : ℝ) * √m + 2.5e-154 * √m ≤ 3e-154 * √m := by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num) (sqrt_nonneg m)
  linarith

/-! ### Items 2 to 4: the four sums together -/

/-- `X = hypot (min (S1 + S2) S3) S4`: the losses add. `d_i` is what `S_i` is short by. -/
theorem total {T x1 x2 x3 x4 S1 S2 S3 S4 d1 d2 d3 d4 : ℝ} (x10 : 0 ≤ x1) (x20 : 0 ≤ x2) (x30 : 0 ≤ x3)
    (x40 : 0 ≤ x4) (S10 : 0 ≤ S1) (S20 : 0 ≤ S2) (S30 : 0 ≤ S3) (S40 : 0 ≤ S4) (d10 : 0 ≤ d1) (d20 : 0 ≤ d2)
    (d30 : 0 ≤ d3) (d40 : 0 ≤ d4) (l1 : x1 ≤ S1 + d1) (l2 : x2 ≤ S2 + d2) (l3 : x3 ≤ S3 + d3)
    (l4 : x4 ≤ S4 + d4) (exact : T ≤ √((min (x1 + x2) x3) ^ 2 + x4 ^ 2)) :
    T ≤ √((min (S1 + S2) S3) ^ 2 + S4 ^ 2) + (max (d1 + d2) d3 + d4) := by
  set D := max (d1 + d2) d3 with hD
  have D0 : 0 ≤ D := le_max_of_le_right d30
  set y := min (S1 + S2) S3 with hy
  have y0 : 0 ≤ y := le_min (by linarith) S30
  have m : min (x1 + x2) x3 ≤ y + D := by
    rw [hy, ← min_add_add_right]
    refine min_le_min ?_ (l3.trans (add_le_add le_rfl (le_max_right _ _)))
    have := le_max_left (d1 + d2) d3
    linarith
  have m0 : 0 ≤ min (x1 + x2) x3 := le_min (by linarith) x30
  refine exact.trans ?_
  rw [sqrt_le_left (by positivity)]
  have a := pow_le_pow_left₀ m0 m 2
  have b := pow_le_pow_left₀ x40 l4 2
  set r := √(y ^ 2 + S4 ^ 2) with hr
  have r2 : r ^ 2 = y ^ 2 + S4 ^ 2 := sq_sqrt (by positivity)
  have r0 : 0 ≤ r := sqrt_nonneg _
  have yr : y ≤ r := le_sqrt_of_sq_le (by nlinarith only [sq_nonneg S4])
  have Sr : S4 ≤ r := le_sqrt_of_sq_le (by nlinarith only [sq_nonneg y])
  have p1 := mul_le_mul_of_nonneg_right yr D0
  have p2 := mul_le_mul_of_nonneg_right Sr d40
  nlinarith only [a, b, r2, p1, p2, mul_nonneg D0 d40]

/-- **Item 4.** `a0 = max (d1 + d2) d3 + d4 <= 1e-152 sqrt (w max(1,tau))`. -/
theorem a0_le {w τ d1 d2 d3 d4 : ℝ} (w1 : 1 ≤ w) (l1 : d1 ≤ 3e-154 * √(max 1 τ))
    (l2 : d2 ≤ 3e-154 * √(w * max 1 τ) + (1e-150) ^ 2 * √(w * max 1 τ))
    (l3 : d3 ≤ 3e-154 * √(w * max 1 τ) + (1e-150) ^ 2 * √(w * max 1 τ))
    (l4 : d4 ≤ 3e-154 * √(w * max 1 τ) + (1e-150) ^ 2 * √(w * max 1 τ)) :
    max (d1 + d2) d3 + d4 ≤ 1e-152 * √(w * max 1 τ) := by
  set q := √(w * max 1 τ) with hq
  have q0 : 0 ≤ q := sqrt_nonneg _
  have m0 : (0 : ℝ) ≤ max 1 τ := le_trans zero_le_one (le_max_left _ _)
  have mq : √(max 1 τ) ≤ q := sqrt_le_sqrt (le_mul_of_one_le_left m0 w1)
  have a := l1.trans (mul_le_mul_of_nonneg_left mq (by norm_num : (0 : ℝ) ≤ 3e-154))
  have c : ((1e-150) ^ 2 : ℝ) * q ≤ 1e-160 * q := mul_le_mul_of_nonneg_right (by norm_num) q0
  have m : max (d1 + d2) d3 ≤ 3e-154 * q + (3e-154 * q + 1e-160 * q) :=
    max_le (by linarith) (by
      have : (0 : ℝ) ≤ 3e-154 * q := by positivity
      linarith)
  have e : (3e-154 : ℝ) * q + (3e-154 * q + 1e-160 * q) + (3e-154 * q + 1e-160 * q) =
      (9e-154 + 2e-160) * q := by ring
  have f : (9e-154 + 2e-160 : ℝ) * q ≤ 1e-152 * q := mul_le_mul_of_nonneg_right (by norm_num) q0
  linarith

/-! ### Item 5: the size of a weight -/

/-- Rings before the last: `L0 <= 100` (tested), `1 - t >= 1e-5`, `e/om <= 9e22`. -/
theorem ring_weight {L0 s q : ℝ} (L00 : 0 ≤ L0) (L : L0 ≤ 100) (s0 : 1e-5 ≤ s) (q0 : 0 ≤ q) (q1 : q ≤ 9e22) :
    L0 ^ 3 * (s ^ 4)⁻¹ * (1 + 2 * q) ≤ 2e49 := by
  have a : L0 ^ 3 ≤ 100 ^ 3 := pow_le_pow_left₀ L00 L 3
  have b : (s ^ 4)⁻¹ ≤ ((1e-5 : ℝ) ^ 4)⁻¹ := by
    apply inv_anti₀ (by positivity)
    exact pow_le_pow_left₀ (by norm_num) s0 4
  have c : 1 + 2 * q ≤ 1 + 2 * 9e22 := by linarith
  have sp : 0 < s := lt_of_lt_of_le (by norm_num) s0
  refine (mul_le_mul (mul_le_mul a b (by positivity) (by positivity)) c (by positivity) (by positivity)).trans ?_
  norm_num

/-- The last ring under (M): `1 - t >= 1e-5/273^2`, `e/om <= 3e29`. -/
theorem last_ring_weight {L0 s q : ℝ} (L00 : 0 ≤ L0) (L : L0 ≤ 100) (s0 : 1e-5 / 273 ^ 2 ≤ s) (q0 : 0 ≤ q)
    (q1 : q ≤ 3e29) : L0 ^ 3 * (s ^ 4)⁻¹ * (1 + 2 * q) ≤ 2e75 := by
  have a : L0 ^ 3 ≤ 100 ^ 3 := pow_le_pow_left₀ L00 L 3
  have b : (s ^ 4)⁻¹ ≤ ((1e-5 / 273 ^ 2 : ℝ) ^ 4)⁻¹ := by
    apply inv_anti₀ (by positivity)
    exact pow_le_pow_left₀ (by positivity) s0 4
  have c : 1 + 2 * q ≤ 1 + 2 * 3e29 := by linarith
  have sp : 0 < s := lt_of_lt_of_le (by positivity) s0
  refine (mul_le_mul (mul_le_mul a b (by positivity) (by positivity)) c (by positivity) (by positivity)).trans ?_
  norm_num

/-- *In x, `b < 1`.* The breaks `a = A 2^-64`, `b = B 2^-64` and `M < 2^53` are such that
`E = 1 - b - (b - a) (M - 2^52)^2 / (2^54 M)` is a whole number over `2^118 M`; so `E > 0` gives `E >= 2^-171`. -/
theorem binary_gap (A B M : ℤ) (M0 : 0 < M) (M1 : M < 2 ^ 53)
    (pos : 0 < 1 - (B : ℝ) / 2 ^ 64 - ((B : ℝ) / 2 ^ 64 - (A : ℝ) / 2 ^ 64) * ((M : ℝ) - 2 ^ 52) ^ 2 / (2 ^ 54 * M)) :
    (2 : ℝ) ^ (-171 : ℤ) ≤
      1 - (B : ℝ) / 2 ^ 64 - ((B : ℝ) / 2 ^ 64 - (A : ℝ) / 2 ^ 64) * ((M : ℝ) - 2 ^ 52) ^ 2 / (2 ^ 54 * M) := by
  set E : ℝ := 1 - (B : ℝ) / 2 ^ 64 - ((B : ℝ) / 2 ^ 64 - (A : ℝ) / 2 ^ 64) * ((M : ℝ) - 2 ^ 52) ^ 2 / (2 ^ 54 * M)
    with hE
  have Mr : (0 : ℝ) < M := by exact_mod_cast M0
  set n : ℤ := (2 ^ 64 - B) * (2 ^ 54 * M) - (B - A) * (M - 2 ^ 52) ^ 2 with hn
  have e : E * (2 ^ 118 * M) = (n : ℝ) := by
    rw [hE, hn]; push_cast
    field_simp
    ring
  have np : (0 : ℝ) < n := by rw [← e]; positivity
  have n1 : (1 : ℝ) ≤ n := by
    have : (0 : ℤ) < n := by exact_mod_cast np
    exact_mod_cast this
  have Mb : (M : ℝ) ≤ 2 ^ 53 := by exact_mod_cast M1.le
  have key : 1 ≤ E * 2 ^ 171 := by
    refine n1.trans (e ▸ ?_)
    refine mul_le_mul_of_nonneg_left ?_ pos.le
    refine (mul_le_mul_of_nonneg_left Mb (by positivity)).trans (le_of_eq ?_)
    rw [← pow_add]
  rw [zpow_neg, inv_le_iff_one_le_mul₀ (by positivity)]
  exact_mod_cast key

/-- **Item 5 under (M).** The radial weight of any ring is at most `2e75`, the angular one at most `4e104`. -/
theorem node_weight_M {radial angular w : ℝ} (a0 : 0 ≤ angular) (r : radial ≤ 2e75)
    (a : angular ≤ 4e104) (le : w ≤ radial * angular * (1 + 1e-10)) : w ≤ 1e180 := by
  refine le.trans ?_
  have m : radial * angular ≤ 2e75 * 4e104 := mul_le_mul r a a0 (by norm_num)
  refine (mul_le_mul_of_nonneg_right m (by norm_num)).trans ?_
  norm_num

/-- **Item 5 under (M').** No last ring, `radial <= 2e49`; `angular <= 4e3`. -/
theorem node_weight_M' {radial angular w : ℝ} (a0 : 0 ≤ angular) (r : radial ≤ 2e49)
    (a : angular ≤ 4e3) (le : w ≤ radial * angular * (1 + 1e-10)) : w ≤ 1e56 := by
  refine le.trans ?_
  have m : radial * angular ≤ 2e49 * 4e3 := mul_le_mul r a a0 (by norm_num)
  refine (mul_le_mul_of_nonneg_right m (by norm_num)).trans ?_
  norm_num

/-- `a0 <= 1e-62 sqrt (max(1,tau))` under (M). -/
theorem a0_M {a0 w τ : ℝ} (w1 : w ≤ 1e180) (le : a0 ≤ 1e-152 * √(w * max 1 τ)) :
    a0 ≤ 1e-62 * √(max 1 τ) := by
  have m0 : (0 : ℝ) ≤ max 1 τ := le_trans zero_le_one (le_max_left _ _)
  have s : √(w * max 1 τ) ≤ 1e90 * √(max 1 τ) := by
    refine (sqrt_le_sqrt (mul_le_mul_of_nonneg_right w1 m0)).trans (le_of_eq ?_)
    rw [show (1e180 : ℝ) = (1e90) ^ 2 by norm_num, sqrt_mul (sq_nonneg _), sqrt_sq (by norm_num)]
  refine le.trans ((mul_le_mul_of_nonneg_left s (by norm_num)).trans (le_of_eq ?_))
  rw [← mul_assoc]
  congr 1
  norm_num

/-- `a0 <= 1e-120 sqrt (max(1,tau))` under (M'). -/
theorem a0_M' {a0 w τ : ℝ} (w1 : w ≤ 1e56) (le : a0 ≤ 1e-152 * √(w * max 1 τ)) :
    a0 ≤ 1e-120 * √(max 1 τ) := by
  have m0 : (0 : ℝ) ≤ max 1 τ := le_trans zero_le_one (le_max_left _ _)
  have s : √(w * max 1 τ) ≤ 1e28 * √(max 1 τ) := by
    refine (sqrt_le_sqrt (mul_le_mul_of_nonneg_right w1 m0)).trans (le_of_eq ?_)
    rw [show (1e56 : ℝ) = (1e28) ^ 2 by norm_num, sqrt_mul (sq_nonneg _), sqrt_sq (by norm_num)]
  refine le.trans ((mul_le_mul_of_nonneg_left s (by norm_num)).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num) (sqrt_nonneg _)

end ProjectedLoss

#print axioms ProjectedLoss.count
#print axioms ProjectedLoss.three_products
#print axioms ProjectedLoss.square_sum
#print axioms ProjectedLoss.values_short
#print axioms ProjectedLoss.row_slack
#print axioms ProjectedLoss.kept_sum
#print axioms ProjectedLoss.total
#print axioms ProjectedLoss.a0_le
#print axioms ProjectedLoss.ring_weight
#print axioms ProjectedLoss.last_ring_weight
#print axioms ProjectedLoss.binary_gap
#print axioms ProjectedLoss.node_weight_M
#print axioms ProjectedLoss.node_weight_M'
#print axioms ProjectedLoss.a0_M
#print axioms ProjectedLoss.a0_M'
