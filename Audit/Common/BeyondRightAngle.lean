import Audit.Common.BernsteinMarkov

/-!
# A piece that reaches beyond the right angle: the width, the nodes, the growth

`models/cell_models.md`, `enclose`, "Why" item 6, the inequalities (a), (c) and (d); (e) and (f) are in
`BeyondRightAngleArc`. `u = 2^-53`.

* (a) `width_48`, `width_9`: `(J/2)(1 - cos(pi/(2 m))) <= 1.03e-13`, `m <= 3 n + 2`, bounds `J`.
* (c) `cheb_zeros_bound` (the theorem of M. Riesz on samples, N10 of `Assumptions.md`, here proved) and
  `nodes_to_interval`: values at nodes off by `108.1 u`.
* (d) `growth`: `|p x| <= (1 + 3e-10) Y` for `|x| <= cosh theta`; `series_tail`: the tail of the Chebyshev series there.

Not here: that the points lie in the box and which nodes are good (item 6 (a), (b), the geometry), and the model
degrees. They enter as hypotheses.
-/

open Real Polynomial
open Polynomial.Chebyshev (T U)

namespace BeyondRightAngle

/-! ## (a) The width -/

private lemma one_sub_cos_ge {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) : x ^ 2 / 2 - x ^ 4 * (5 / 96) ≤ 1 - cos x := by
  have h := cos_bound (x := x) (by rw [abs_of_nonneg x0]; exact x1)
  rw [abs_of_nonneg x0] at h
  have := (abs_le.1 h).2
  linarith

private lemma gap_mono {m m' : ℕ} (m0 : 0 < m) (le : m ≤ m') :
    1 - cos (π / (2 * m')) ≤ 1 - cos (π / (2 * m)) := by
  have p := pi_pos
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast m0
  have mm : (m : ℝ) ≤ m' := by exact_mod_cast le
  have a : π / (2 * m') ≤ π / (2 * m) := by gcongr
  have b : π / (2 * m) ≤ π := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have := cos_le_cos_of_nonneg_of_le_pi (by positivity) b a
  linarith

private lemma width {J g G : ℝ} (g0 : 0 < g) (gG : g ≤ G) (h : J / 2 * G ≤ 1.03e-13) (J0 : 0 ≤ J) :
    J ≤ 2 * 1.03e-13 / g := by
  rw [le_div_iff₀ g0]
  have := mul_le_mul_of_nonneg_left gG (by positivity : 0 ≤ J / 2)
  linarith

/-- `n_1 <= 48`, `m_1 <= 146`: `J <= 3.57e-9`. -/
theorem width_48 {J : ℝ} (J0 : 0 ≤ J) {m : ℕ} (m0 : 0 < m) (le : m ≤ 146)
    (h : J / 2 * (1 - cos (π / (2 * m))) ≤ 1.03e-13) : J ≤ 3.57e-9 := by
  have lo := pi_gt_d4
  have hi := pi_lt_d4
  have low : (5.78e-5 : ℝ) ≤ 1 - cos (π / 292) := by
    have x0 : (0.010758 : ℝ) ≤ π / 292 := by rw [le_div_iff₀ (by norm_num)]; linarith
    have x1 : π / 292 ≤ 0.010761 := by rw [div_le_iff₀ (by norm_num)]; linarith
    refine le_trans ?_ (one_sub_cos_ge (by positivity) (x1.trans (by norm_num)))
    have a := pow_le_pow_left₀ (by norm_num) x0 2
    have b := pow_le_pow_left₀ (by positivity) x1 4
    norm_num at a b ⊢
    linarith
  have mono := gap_mono m0 le
  rw [show (2 : ℝ) * ((146 : ℕ) : ℝ) = 292 by norm_num] at mono
  exact (width (by norm_num) (low.trans mono) h J0).trans (by norm_num)

/-- `n_1 <= 9`, `m_1 <= 29`: `J <= 1.41e-10`. -/
theorem width_9 {J : ℝ} (J0 : 0 ≤ J) {m : ℕ} (m0 : 0 < m) (le : m ≤ 29)
    (h : J / 2 * (1 - cos (π / (2 * m))) ≤ 1.03e-13) : J ≤ 1.41e-10 := by
  have lo := pi_gt_d4
  have hi := pi_lt_d4
  have low : (1.466e-3 : ℝ) ≤ 1 - cos (π / 58) := by
    have x0 : (0.054163 : ℝ) ≤ π / 58 := by rw [le_div_iff₀ (by norm_num)]; linarith
    have x1 : π / 58 ≤ 0.054168 := by rw [div_le_iff₀ (by norm_num)]; linarith
    refine le_trans ?_ (one_sub_cos_ge (by positivity) (x1.trans (by norm_num)))
    have a := pow_le_pow_left₀ (by norm_num) x0 2
    have b := pow_le_pow_left₀ (by positivity) x1 4
    norm_num at a b ⊢
    linarith
  have mono := gap_mono m0 le
  rw [show (2 : ℝ) * ((29 : ℕ) : ℝ) = 58 by norm_num] at mono
  exact (width (by norm_num) (low.trans mono) h J0).trans (by norm_num)

/-! ## (c) From the nodes to the interval -/

/-- **The theorem of M. Riesz on samples** (N10): a polynomial of degree `n < m` with `|p| <= W` at the `m` zeros of
`T_m` has `|p| cos(pi n/(2 m)) <= W` on `[-1, 1]`. -/
theorem cheb_zeros_bound (p : ℝ[X]) (n m : ℕ) (hp : p.natDegree ≤ n) (nm : n < m) (W : ℝ)
    (hW : ∀ k < m, |p.eval (cos ((2 * k + 1) * π / (2 * m)))| ≤ W) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |p.eval x| * cos (n * (π / (2 * m))) ≤ W := by
  have m0 : 0 < m := by omega
  have mr : (0 : ℝ) < m := by exact_mod_cast m0
  have pp := pi_pos
  obtain ⟨d, hd⟩ := NSOrbit.SamplingS1Cos.exists_trigSum_eq_eval_cos p n hp
  set δ : ℝ := π / (2 * m) with hδ
  let X : Set ℝ := {θ | ∃ q < 2 * m, θ = (2 * q + 1) * π / (2 * m)}
  have cov : NSOrbit.Covers X δ := by
    intro θ
    set z : ℤ := ⌊θ * m / π⌋ with hz
    have z1 : (z : ℝ) ≤ θ * m / π := Int.floor_le _
    have z2 : θ * m / π < z + 1 := Int.lt_floor_add_one _
    have M0 : (0 : ℤ) < 2 * m := by omega
    set q : ℤ := z % (2 * m) with hq
    set k : ℤ := z / (2 * m) with hk
    have q0 : 0 ≤ q := Int.emod_nonneg _ (by omega)
    have q1 : q < 2 * m := Int.emod_lt_of_pos _ M0
    have split : (q : ℝ) + 2 * m * k = z := by
      have := Int.emod_add_mul_ediv z (2 * m)
      exact_mod_cast this
    have qn : ((q.toNat : ℕ) : ℝ) = (q : ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg q0)
    refine ⟨(2 * (q.toNat : ℝ) + 1) * π / (2 * m), ⟨q.toNat, by omega, rfl⟩, k, ?_⟩
    rw [qn]
    have e : θ - (2 * (q : ℝ) + 1) * π / (2 * m) - 2 * π * k = (θ * m / π - z - 1 / 2) * (π / m) := by
      rw [← split]; field_simp; ring
    rw [e, abs_mul, abs_of_pos (div_pos pp mr)]
    have half : |θ * m / π - z - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    refine (mul_le_mul_of_nonneg_right half (div_pos pp mr).le).trans_eq ?_
    rw [hδ]; ring
  have bound : ∀ y ∈ X, ‖NSOrbit.trigSum n d y‖ ≤ W := by
    rintro y ⟨q, hq, rfl⟩
    rw [hd, Complex.norm_real, Real.norm_eq_abs]
    by_cases hqm : q < m
    · exact hW q hqm
    · have lt : 2 * m - 1 - q < m := by omega
      have cast : ((2 * m - 1 - q : ℕ) : ℝ) = 2 * (m : ℝ) - 1 - q := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      have e : cos ((2 * (q : ℝ) + 1) * π / (2 * m))
          = cos ((2 * ((2 * m - 1 - q : ℕ) : ℝ) + 1) * π / (2 * m)) := by
        have s : (2 * (q : ℝ) + 1) * π / (2 * m)
            = 2 * π - (2 * ((2 * m - 1 - q : ℕ) : ℝ) + 1) * π / (2 * m) := by
          rw [cast]; field_simp; ring
        rw [s, cos_two_pi_sub]
      rw [e]
      exact hW _ lt
  have nδ : (n : ℝ) * δ ≤ π / 2 := by
    have : (n : ℝ) ≤ m := by exact_mod_cast nm.le
    have := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ δ)
    refine this.trans_eq ?_
    rw [hδ]; field_simp
  have h := NSOrbit.trigCovering_ok ℂ n d X δ W (by positivity) nδ cov bound (arccos x)
  rwa [hd, cos_arccos hx.1 hx.2, Complex.norm_real, Real.norm_eq_abs] at h

/-- **Item 6 (c)**, and the same step in item 10: values at nodes that are off from the zeros by `δ`, with
`F n^2 δ <= 4e-11 / (1 + 4e-11)`. `F >= 1 / cos(pi n/(2 m))`. -/
theorem nodes_to_interval (p : ℝ[X]) (n m : ℕ) (hp : p.natDegree ≤ n) (nm : n < m) (W F δ : ℝ)
    (hF : 1 ≤ F * cos (n * (π / (2 * m)))) (F0 : 0 ≤ F) (y : ℕ → ℝ) (hy : ∀ k < m, y k ∈ Set.Icc (-1 : ℝ) 1)
    (near : ∀ k < m, |y k - cos ((2 * k + 1) * π / (2 * m))| ≤ δ)
    (hW : ∀ k < m, |p.eval (y k)| ≤ W) (small : F * ((n : ℝ) ^ 2 * δ) ≤ 3.9e-11) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) : |p.eval x| ≤ F * W * (1 + 4e-11) := by
  obtain ⟨xs, xmem, xmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 (by norm_num : (-1 : ℝ) ≤ 1))
    (p.continuous.abs.continuousOn)
  set M := |p.eval xs| with hM
  have Mmax : ∀ z ∈ Set.Icc (-1 : ℝ) 1, |p.eval z| ≤ M := fun z hz => xmax hz
  have M0 : 0 ≤ M := abs_nonneg _
  have zeros : ∀ k < m, |p.eval (cos ((2 * k + 1) * π / (2 * m)))| ≤ W + (n : ℝ) ^ 2 * M * δ := by
    intro k hk
    set ζ := cos ((2 * k + 1) * π / (2 * m)) with hζ
    have ζm : ζ ∈ Set.Icc (-1 : ℝ) 1 := cos_mem_Icc _
    have mv := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
      (f := fun z => p.eval z) (C := (n : ℝ) ^ 2 * M) (fun z _ => p.differentiableAt)
      (fun z hz => by
        rw [p.deriv, Real.norm_eq_abs]; exact BernsteinMarkov.markov p n hp M Mmax hz) (hy k hk) ζm
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm ζ] at mv
    have t := abs_add_le (p.eval ζ - p.eval (y k)) (p.eval (y k))
    rw [sub_add_cancel] at t
    have := mul_le_mul_of_nonneg_left (near k hk) (mul_nonneg (sq_nonneg (n : ℝ)) M0)
    linarith [hW k hk]
  have riesz := cheb_zeros_bound p n m hp nm _ zeros xmem
  rw [← hM] at riesz
  have MF : M ≤ F * (W + (n : ℝ) ^ 2 * M * δ) := by
    have a := mul_le_mul_of_nonneg_left hF M0
    have b := mul_le_mul_of_nonneg_left riesz F0
    have e : M * (F * cos (n * (π / (2 * m)))) = F * (M * cos (n * (π / (2 * m)))) := by ring
    rw [mul_one, e] at a
    exact a.trans b
  have FW : M ≤ F * W * (1 + 4e-11) := by
    have c := mul_le_mul_of_nonneg_left small M0
    have e : F * (W + (n : ℝ) ^ 2 * M * δ) = F * W + M * (F * ((n : ℝ) ^ 2 * δ)) := by ring
    rw [e] at MF
    have h : M * (1 - 3.9e-11) ≤ F * W := by linarith
    have FW0 : 0 ≤ F * W := le_trans (mul_nonneg M0 (by norm_num)) h
    have k : F * W ≤ (F * W * (1 + 4e-11)) * (1 - 3.9e-11) := by
      have : F * W * 1 ≤ F * W * ((1 + 4e-11) * (1 - 3.9e-11)) :=
        mul_le_mul_of_nonneg_left (by norm_num) FW0
      rw [mul_one] at this
      rwa [mul_assoc]
    exact le_of_mul_le_mul_right (h.trans k) (by norm_num)
  exact (Mmax x hx).trans FW

/-- The smallness condition of `nodes_to_interval` for `n <= 48`, `F <= 1.32`, `δ = 108.1 u`. -/
theorem small_108 {n : ℕ} (hn : n ≤ 48) {F : ℝ} (F0 : 0 ≤ F) (F1 : F ≤ 1.32) :
    F * ((n : ℝ) ^ 2 * (108.1 * (2 : ℝ) ^ (-53 : ℤ))) ≤ 3.9e-11 := by
  have n2 : (n : ℝ) ^ 2 ≤ 48 ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hn) 2
  have := mul_le_mul F1 (mul_le_mul_of_nonneg_right n2 (by positivity : (0 : ℝ) ≤ 108.1 * (2 : ℝ) ^ (-53 : ℤ)))
    (by positivity) (by norm_num)
  exact this.trans (by norm_num)

/-! ## (d) Just outside the interval -/

private lemma cosh_le {n : ℕ} (hn : n ≤ 48) {θ : ℝ} (θ0 : 0 ≤ θ) (θ1 : θ ≤ 4.9e-7) :
    cosh (n * θ) ≤ 1 + 3e-10 := by
  have y0 : 0 ≤ (n : ℝ) * θ := mul_nonneg (Nat.cast_nonneg _) θ0
  have y1 : (n : ℝ) * θ ≤ 2.352e-5 := by
    have : (n : ℝ) ≤ 48 := by exact_mod_cast hn
    exact (mul_le_mul this θ1 θ0 (by norm_num)).trans (by norm_num)
  have t1 : (n * θ) ^ 2 / 2 ≤ 2.77e-10 := by
    have := pow_le_pow_left₀ y0 y1 2
    norm_num at this ⊢
    linarith
  have t0 : (0 : ℝ) ≤ (n * θ) ^ 2 / 2 := by positivity
  refine (cosh_le_exp_half_sq _).trans ((exp_le_exp.2 t1).trans ?_)
  have h := abs_exp_sub_one_sub_id_le (x := 2.77e-10) (by rw [abs_of_nonneg] <;> norm_num)
  have := (abs_le.1 h).2
  norm_num at this ⊢
  linarith

private lemma exists_arg {y θ : ℝ} (θ0 : 0 ≤ θ) (y1 : 1 ≤ y) (yθ : y ≤ cosh θ) :
    ∃ φ, 0 ≤ φ ∧ φ ≤ θ ∧ cosh φ = y := by
  have h := intermediate_value_Icc θ0 continuous_cosh.continuousOn
  rw [cosh_zero] at h
  obtain ⟨φ, ⟨a, b⟩, e⟩ := h ⟨y1, yθ⟩
  exact ⟨φ, a, b, e⟩

/-- `|T_j x| <= cosh(j θ)` for `|x| <= cosh θ`. -/
theorem abs_T_le (j : ℕ) {x θ : ℝ} (θ0 : 0 ≤ θ) (hx : |x| ≤ cosh θ) :
    |(T ℝ (j : ℤ)).eval x| ≤ cosh (j * θ) := by
  rcases le_or_gt |x| 1 with h | h
  · exact (Polynomial.Chebyshev.abs_eval_T_real_le_one _ h).trans (one_le_cosh _)
  obtain ⟨φ, φ0, φθ, e⟩ := exists_arg θ0 h.le hx
  have at_abs : |(T ℝ (j : ℤ)).eval x| = |(T ℝ (j : ℤ)).eval (|x|)| := by
    rcases le_total 0 x with s | s
    · rw [abs_of_nonneg s]
    · rw [abs_of_nonpos s, Polynomial.Chebyshev.T_eval_neg, abs_mul]
      have : |(((j : ℤ).negOnePow : ℤ) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (j : ℤ).negOnePow with h | h <;> rw [h] <;> simp
      rw [this, one_mul]
  rw [at_abs, ← e, Polynomial.Chebyshev.T_real_cosh, abs_of_pos (cosh_pos _)]
  push_cast
  rw [cosh_le_cosh, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) φ0),
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) θ0)]
  exact mul_le_mul_of_nonneg_left φθ (Nat.cast_nonneg _)

/-- **Item 6 (d), the polynomial.** Degree `n <= 48`, `|p| <= Y` on `[-1, 1]`, `|x| <= cosh θ`, `θ <= 4.9e-7`. -/
theorem growth (p : ℝ[X]) (n : ℕ) (hp : p.natDegree ≤ n) (hn : n ≤ 48) (Y : ℝ)
    (hY : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x| ≤ Y) {x θ : ℝ} (θ0 : 0 ≤ θ) (θ1 : θ ≤ 4.9e-7)
    (hx : |x| ≤ cosh θ) : |p.eval x| ≤ (1 + 3e-10) * Y := by
  have Y0 : 0 ≤ Y := (abs_nonneg _).trans (hY 1 (by norm_num))
  rcases le_or_gt |x| 1 with h | h
  · refine (hY x (abs_le.1 h)).trans ?_
    exact le_mul_of_one_le_left Y0 (by norm_num)
  have out := BernsteinMarkov.abs_eval_le_mul_abs_T p n hp Y hY h.le
  have t := (abs_T_le n θ0 hx).trans (cosh_le hn θ0 θ1)
  rw [mul_comm]
  exact out.trans (mul_le_mul_of_nonneg_left t Y0)

/-- **Item 6 (d), the tail.** Chebyshev coefficients `|g_j| <= 2 M κ^(-j)` (the conclusion of `_truncation`), one of
its ellipses `κ >= 1.6`, `e >= 2 M κ^(-n)/(κ-1)`. Then the tail beyond the degree `n <= 48` at `|x| <= cosh θ` is at
most `(1 + 3e-5) e`. -/
theorem series_tail {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (g : ℕ → E)
    (M κ e : ℝ) (M0 : 0 ≤ M) (κ16 : 1.6 ≤ κ) (hg : ∀ j, ‖g j‖ ≤ 2 * M * (κ⁻¹) ^ j) (n : ℕ) (hn : n ≤ 48)
    (he : 2 * M * (κ⁻¹) ^ n / (κ - 1) ≤ e) {x θ : ℝ} (θ0 : 0 ≤ θ) (θ1 : θ ≤ 4.9e-7) (hx : |x| ≤ cosh θ) :
    ‖∑' j, (T ℝ ((j + (n + 1) : ℕ) : ℤ)).eval x • g (j + (n + 1))‖ ≤ (1 + 3e-5) * e := by
  have κ0 : 0 < κ := by linarith
  have κ1 : 0 < κ - 1 := by linarith
  have eθ : exp θ ≤ 1 + 4.91e-7 := by
    have h := abs_exp_sub_one_sub_id_le (x := θ) (by rw [abs_of_nonneg θ0]; exact θ1.trans (by norm_num))
    have a := (abs_le.1 h).2
    have b := pow_le_pow_left₀ θ0 θ1 2
    norm_num at a b ⊢
    linarith
  set r : ℝ := exp θ * κ⁻¹ with hr
  have r0 : 0 ≤ r := mul_nonneg (exp_pos _).le (inv_nonneg.2 κ0.le)
  have r1 : r < 1 := by
    rw [hr, ← div_eq_mul_inv, div_lt_one κ0]
    exact lt_of_le_of_lt eθ (lt_of_lt_of_le (by norm_num) κ16)
  have term : ∀ j, ‖(T ℝ ((j + (n + 1) : ℕ) : ℤ)).eval x • g (j + (n + 1))‖ ≤ 2 * M * r ^ (n + 1) * r ^ j := by
    intro j
    set k := j + (n + 1) with hk
    have t : |(T ℝ (k : ℤ)).eval x| ≤ exp θ ^ k := by
      refine (abs_T_le k θ0 hx).trans ?_
      rw [← exp_nat_mul, cosh_eq]
      have : exp (-((k : ℝ) * θ)) ≤ exp (k * θ) :=
        exp_le_exp.2 (by have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) θ0; linarith)
      linarith
    rw [norm_smul, Real.norm_eq_abs]
    refine (mul_le_mul t (hg k) (norm_nonneg _) (pow_nonneg (exp_pos _).le _)).trans_eq ?_
    have e' : r ^ (n + 1) * r ^ j = exp θ ^ k * κ⁻¹ ^ k := by
      rw [← pow_add, Nat.add_comm, ← hk, hr, mul_pow]
    rw [mul_assoc (2 * M), e']
    ring
  have sum : HasSum (fun j => 2 * M * r ^ (n + 1) * r ^ j) (2 * M * r ^ (n + 1) * (1 - r)⁻¹) :=
    (hasSum_geometric_of_lt_one r0 r1).mul_left _
  refine (tsum_of_norm_bounded sum term).trans ?_
  -- the number
  have en : exp θ ^ (n + 1) ≤ 1 + 2.402e-5 := by
    rw [← exp_nat_mul]
    have y1 : ((n + 1 : ℕ) : ℝ) * θ ≤ 2.401e-5 := by
      have : ((n + 1 : ℕ) : ℝ) ≤ 49 := by exact_mod_cast (show n + 1 ≤ 49 by omega)
      exact (mul_le_mul this θ1 θ0 (by norm_num)).trans (by norm_num)
    refine (exp_le_exp.2 y1).trans ?_
    have h := abs_exp_sub_one_sub_id_le (x := 2.401e-5) (by rw [abs_of_nonneg] <;> norm_num)
    have a := (abs_le.1 h).2
    norm_num at a ⊢
    linarith
  have gap : 0 < κ - exp θ := by
    have : (1 : ℝ) + 4.91e-7 < 1.6 := by norm_num
    linarith
  have eq : 2 * M * r ^ (n + 1) * (1 - r)⁻¹ = 2 * M * κ⁻¹ ^ n * exp θ ^ (n + 1) / (κ - exp θ) := by
    have one : 1 - r = (κ - exp θ) / κ := by rw [hr]; field_simp
    rw [one, hr, mul_pow, inv_div, pow_succ κ⁻¹]
    field_simp
  have base : 0 ≤ 2 * M * κ⁻¹ ^ n := mul_nonneg (by linarith) (pow_nonneg (inv_nonneg.2 κ0.le) _)
  have e0 : 0 ≤ e := le_trans (div_nonneg base κ1.le) he
  rw [eq, div_le_iff₀ gap]
  have he' := (div_le_iff₀ κ1).1 he
  refine (mul_le_mul he' en (pow_nonneg (exp_pos _).le _) (mul_nonneg e0 κ1.le)).trans ?_
  have key : (κ - 1) * (1 + 2.402e-5) ≤ (1 + 3e-5) * (κ - exp θ) := by
    have a : (1 + 3e-5) * (κ - (1 + 4.91e-7)) ≤ (1 + 3e-5) * (κ - exp θ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
    refine le_trans ?_ a
    norm_num
    linarith
  refine (le_of_eq (mul_assoc _ _ _)).trans ?_
  refine (mul_le_mul_of_nonneg_left key e0).trans_eq ?_
  ring

end BeyondRightAngle

#print axioms BeyondRightAngle.width_48
#print axioms BeyondRightAngle.width_9
#print axioms BeyondRightAngle.cheb_zeros_bound
#print axioms BeyondRightAngle.nodes_to_interval
#print axioms BeyondRightAngle.growth
#print axioms BeyondRightAngle.series_tail
