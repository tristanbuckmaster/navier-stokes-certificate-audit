import Mathlib


/-!
A statement on real and complex numbers for the pin term of `cell_bounds` (`AdjointCellPins.lean`): the ball of a
product of a real matrix with a vector of balls, computed in floating point.
-/

namespace adjoint.adjoint_defect.CellMath

private lemma complex_norm_le_of_abs_le (z : ℂ) {a b : ℝ}
    (ha : |z.re| ≤ a) (hb : |z.im| ≤ b) :
    ‖z‖ ≤ ‖(⟨a, b⟩ : ℂ)‖ := by
  rw [Complex.norm_def, Complex.norm_def]
  apply Real.sqrt_le_sqrt
  rw [Complex.normSq_apply, Complex.normSq_apply]
  dsimp only
  have h1 : z.re * z.re ≤ a * a := by
    rcases abs_le.mp ha with ⟨ha1, ha2⟩
    have hdiff : a * a - z.re * z.re = (a - z.re) * (a + z.re) := by ring
    have hnn : 0 ≤ (a - z.re) * (a + z.re) := mul_nonneg (by linarith) (by linarith)
    linarith
  have h2 : z.im * z.im ≤ b * b := by
    rcases abs_le.mp hb with ⟨hb1, hb2⟩
    have hdiff : b * b - z.im * z.im = (b - z.im) * (b + z.im) := by ring
    have hnn : 0 ≤ (b - z.im) * (b + z.im) := mul_nonneg (by linarith) (by linarith)
    linarith
  linarith

private lemma norm_mk_abs (p : ℂ) : ‖(⟨|p.re|, |p.im|⟩ : ℂ)‖ = ‖p‖ := by
  rw [Complex.norm_def, Complex.norm_def, Complex.normSq_apply, Complex.normSq_apply]
  dsimp only
  congr 1
  have h1 : |p.re| * |p.re| = p.re * p.re := by
    cases le_total 0 p.re with
    | inl h => rw [abs_of_nonneg h]
    | inr h => rw [abs_of_nonpos h]; ring
  have h2 : |p.im| * |p.im| = p.im * p.im := by
    cases le_total 0 p.im with
    | inl h => rw [abs_of_nonneg h]
    | inr h => rw [abs_of_nonpos h]; ring
  rw [h1, h2]

private lemma norm_mk_diag_le {a : ℝ} (ha : 0 ≤ a) : ‖(⟨a, a⟩ : ℂ)‖ ≤ 2 * a := by
  have h := Complex.norm_le_abs_re_add_abs_im (⟨a, a⟩ : ℂ)
  dsimp only at h
  rw [abs_of_nonneg ha] at h
  linarith

private lemma norm_ofReal_eq_abs (r : ℝ) : ‖(r : ℂ)‖ = |r| := by
  rw [Complex.norm_def, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im]
  have h : r * r + 0 * 0 = r ^ 2 := by ring
  rw [h, Real.sqrt_sq_eq_abs]

private lemma complex_re_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  induction s using Finset.cons_induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, Complex.zero_re]
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, Complex.add_re, ih]

private lemma complex_im_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  induction s using Finset.cons_induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, Complex.zero_im]
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, Complex.add_im, ih]

theorem combined_ball (u η : ℝ) (n : ℕ) (c c' ρ μ b : Fin n → ℝ) (z m : Fin n → ℂ) (X : ℂ) (g Y : ℝ)
    (u0 : 0 < u) (u1 : u ≤ 1 / 10 ^ 15) (η0 : 0 ≤ η) (hn : n ≤ 1000)
    (hc' : ∀ l, |c' l| ≤ 10 ^ 6) (hc : ∀ l, |c l - c' l| ≤ u * |c' l|)
    (hρ : ∀ l, 0 ≤ ρ l) (hz : ∀ l, ‖z l - m l‖ ≤ ρ l)
    (g0 : 0 ≤ g) (g1 : g ≤ (2 * (n : ℝ) + 1) * u)
    (hXre : |X.re - ∑ l, c l * (m l).re| ≤ g * (∑ l, |c l| * |(m l).re|) + 4000 * η)
    (hXim : |X.im - ∑ l, c l * (m l).im| ≤ g * (∑ l, |c l| * |(m l).im|) + 4000 * η)
    (hμ0 : ∀ l, 0 ≤ μ l) (hμ : ∀ l, (1 - 6 * u) * ‖m l‖ - 3 * η ≤ μ l)
    (hb0 : ∀ l, 0 ≤ b l) (hb : ∀ l, (1 - u) ^ 2 * (ρ l + (1 - u) * ((2 * (n : ℝ) + 12) * u * μ l)) - 3 * η ≤ b l)
    (hY : (1 + 8 / 10 ^ 10) * (∑ l, |c l| * b l) - 10 ^ 4 * η ≤ Y) :
    ‖(∑ l, (c' l : ℂ) * z l) - X‖ ≤ Y + 10 ^ 11 * η := by
  have hnR : (n : ℝ) ≤ 1000 := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hc'_le : ∀ l, |c' l| ≤ (1 + 2 * u) * |c l| := by
    intro l
    have htri : |c' l| ≤ |c l| + |c l - c' l| := by
      rw [abs_le]
      constructor <;>
        linarith [le_abs_self (c l), neg_le_abs (c l),
          le_abs_self (c l - c' l), neg_le_abs (c l - c' l)]
    have h1mu : (1 - u) * |c' l| ≤ |c l| := by linarith [hc l]
    have h1le : 1 ≤ (1 - u) * (1 + 2 * u) := by
      have h1 : (1 - u) * (1 + 2 * u) - 1 = u * (1 - 2 * u) := by ring
      have h2 : 0 ≤ u * (1 - 2 * u) := mul_nonneg (le_of_lt u0) (by linarith)
      linarith
    calc |c' l| = 1 * |c' l| := by ring
      _ ≤ (1 - u) * (1 + 2 * u) * |c' l| := mul_le_mul_of_nonneg_right h1le (abs_nonneg (c' l))
      _ = (1 + 2 * u) * ((1 - u) * |c' l|) := by ring
      _ ≤ (1 + 2 * u) * |c l| := mul_le_mul_of_nonneg_left h1mu (by linarith)
  have hc_le : ∀ l, |c l| ≤ 2 * 10 ^ 6 := by
    intro l
    have h1 : |c l| ≤ |c' l| + |c l - c' l| := by
      rw [abs_le]
      constructor <;>
        linarith [le_abs_self (c' l), neg_le_abs (c' l),
          le_abs_self (c l - c' l), neg_le_abs (c l - c' l)]
    have h2 : u * |c' l| ≤ 1 * |c' l| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg (c' l))
    linarith [hc' l, hc l]
  have hdecomp : (∑ l, (c' l : ℂ) * z l) - X =
      (∑ l, (c' l : ℂ) * (z l - m l)) +
      (∑ l, ((c' l - c l : ℝ) : ℂ) * m l) +
      ((∑ l, (c l : ℂ) * m l) - X) := by
    have hsum : (∑ l, (c' l : ℂ) * z l) =
        (∑ l, (c' l : ℂ) * (z l - m l)) +
        (∑ l, ((c' l - c l : ℝ) : ℂ) * m l) +
        (∑ l, (c l : ℂ) * m l) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro l _
      push_cast
      ring
    rw [hsum]
    ring
  have hpart1 : ‖∑ l, (c' l : ℂ) * (z l - m l)‖ ≤ ∑ l, |c' l| * ρ l := by
    calc ‖∑ l, (c' l : ℂ) * (z l - m l)‖
        ≤ ∑ l, ‖(c' l : ℂ) * (z l - m l)‖ := norm_sum_le _ _
      _ ≤ ∑ l, |c' l| * ρ l := by
          apply Finset.sum_le_sum
          intro l _
          rw [norm_mul, norm_ofReal_eq_abs]
          exact mul_le_mul_of_nonneg_left (hz l) (abs_nonneg (c' l))
  have hpart2 : ‖∑ l, ((c' l - c l : ℝ) : ℂ) * m l‖ ≤ ∑ l, u * |c' l| * ‖m l‖ := by
    calc ‖∑ l, ((c' l - c l : ℝ) : ℂ) * m l‖
        ≤ ∑ l, ‖((c' l - c l : ℝ) : ℂ) * m l‖ := norm_sum_le _ _
      _ ≤ ∑ l, u * |c' l| * ‖m l‖ := by
          apply Finset.sum_le_sum
          intro l _
          rw [norm_mul, norm_ofReal_eq_abs, abs_sub_comm]
          exact mul_le_mul_of_nonneg_right (hc l) (norm_nonneg (m l))
  have hpart3 : ‖(∑ l, (c l : ℂ) * m l) - X‖ ≤ g * (∑ l, |c l| * ‖m l‖) + 8000 * η := by
    have hDre : |((∑ l, (c l : ℂ) * m l) - X).re| ≤
        g * (∑ l, |c l| * |(m l).re|) + 4000 * η := by
      have h1 : ((∑ l, (c l : ℂ) * m l) - X).re = (∑ l, c l * (m l).re) - X.re := by
        rw [Complex.sub_re, complex_re_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro l _
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [h1, abs_sub_comm]
      exact hXre
    have hDim : |((∑ l, (c l : ℂ) * m l) - X).im| ≤
        g * (∑ l, |c l| * |(m l).im|) + 4000 * η := by
      have h1 : ((∑ l, (c l : ℂ) * m l) - X).im = (∑ l, c l * (m l).im) - X.im := by
        rw [Complex.sub_im, complex_im_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro l _
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [h1, abs_sub_comm]
      exact hXim
    have hle := complex_norm_le_of_abs_le ((∑ l, (c l : ℂ) * m l) - X) hDre hDim
    have hAsplit : (⟨g * (∑ l, |c l| * |(m l).re|) + 4000 * η,
        g * (∑ l, |c l| * |(m l).im|) + 4000 * η⟩ : ℂ) =
        (g : ℂ) * (∑ l, ((|c l| : ℝ) : ℂ) * (⟨|(m l).re|, |(m l).im|⟩ : ℂ)) +
        (⟨4000 * η, 4000 * η⟩ : ℂ) := by
      apply Complex.ext
      · rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, complex_re_sum]
        dsimp only
        congr 1
        congr 1
        apply Finset.sum_congr rfl
        intro l _
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        dsimp only
        ring
      · rw [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, add_zero, complex_im_sum]
        dsimp only
        congr 1
        congr 1
        apply Finset.sum_congr rfl
        intro l _
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
        dsimp only
        ring
    have hsum_norm : ‖∑ l, ((|c l| : ℝ) : ℂ) * (⟨|(m l).re|, |(m l).im|⟩ : ℂ)‖ ≤
        ∑ l, |c l| * ‖m l‖ := by
      calc ‖∑ l, ((|c l| : ℝ) : ℂ) * (⟨|(m l).re|, |(m l).im|⟩ : ℂ)‖
          ≤ ∑ l, ‖((|c l| : ℝ) : ℂ) * (⟨|(m l).re|, |(m l).im|⟩ : ℂ)‖ := norm_sum_le _ _
        _ = ∑ l, |c l| * ‖m l‖ := by
            apply Finset.sum_congr rfl
            intro l _
            rw [norm_mul, norm_ofReal_eq_abs, abs_of_nonneg (abs_nonneg (c l)), norm_mk_abs]
    have hdiag : ‖(⟨4000 * η, 4000 * η⟩ : ℂ)‖ ≤ 8000 * η := by
      have h := norm_mk_diag_le (show 0 ≤ 4000 * η by linarith)
      linarith
    calc ‖(∑ l, (c l : ℂ) * m l) - X‖
        ≤ ‖(⟨g * (∑ l, |c l| * |(m l).re|) + 4000 * η,
            g * (∑ l, |c l| * |(m l).im|) + 4000 * η⟩ : ℂ)‖ := hle
      _ = ‖(g : ℂ) * (∑ l, ((|c l| : ℝ) : ℂ) * (⟨|(m l).re|, |(m l).im|⟩ : ℂ)) +
            (⟨4000 * η, 4000 * η⟩ : ℂ)‖ := by rw [hAsplit]
      _ ≤ ‖(g : ℂ) * (∑ l, ((|c l| : ℝ) : ℂ) * (⟨|(m l).re|, |(m l).im|⟩ : ℂ))‖ +
            ‖(⟨4000 * η, 4000 * η⟩ : ℂ)‖ := norm_add_le _ _
      _ = g * ‖∑ l, ((|c l| : ℝ) : ℂ) * (⟨|(m l).re|, |(m l).im|⟩ : ℂ)‖ +
            ‖(⟨4000 * η, 4000 * η⟩ : ℂ)‖ := by
            rw [norm_mul, norm_ofReal_eq_abs, abs_of_nonneg g0]
      _ ≤ g * (∑ l, |c l| * ‖m l‖) + 8000 * η := by
            linarith [mul_le_mul_of_nonneg_left hsum_norm g0]
  have hupper : ‖(∑ l, (c' l : ℂ) * z l) - X‖ ≤
      (∑ l, |c l| * ((1 + 2 * u) * ρ l + (2 * (n : ℝ) + 3) * u * ‖m l‖)) + 8000 * η := by
    have htri : ‖(∑ l, (c' l : ℂ) * z l) - X‖ ≤
        ‖∑ l, (c' l : ℂ) * (z l - m l)‖ +
        ‖∑ l, ((c' l - c l : ℝ) : ℂ) * m l‖ +
        ‖(∑ l, (c l : ℂ) * m l) - X‖ := by
      calc ‖(∑ l, (c' l : ℂ) * z l) - X‖
          = ‖(∑ l, (c' l : ℂ) * (z l - m l)) +
              (∑ l, ((c' l - c l : ℝ) : ℂ) * m l) +
              ((∑ l, (c l : ℂ) * m l) - X)‖ := by rw [hdecomp]
        _ ≤ ‖(∑ l, (c' l : ℂ) * (z l - m l)) +
              (∑ l, ((c' l - c l : ℝ) : ℂ) * m l)‖ +
              ‖(∑ l, (c l : ℂ) * m l) - X‖ := norm_add_le _ _
        _ ≤ ‖∑ l, (c' l : ℂ) * (z l - m l)‖ +
              ‖∑ l, ((c' l - c l : ℝ) : ℂ) * m l‖ +
              ‖(∑ l, (c l : ℂ) * m l) - X‖ := by
            linarith [norm_add_le (∑ l, (c' l : ℂ) * (z l - m l))
              (∑ l, ((c' l - c l : ℝ) : ℂ) * m l)]
    have hsum_bound :
        (∑ l, |c' l| * ρ l) + (∑ l, u * |c' l| * ‖m l‖) + g * (∑ l, |c l| * ‖m l‖) ≤
        ∑ l, |c l| * ((1 + 2 * u) * ρ l + (2 * (n : ℝ) + 3) * u * ‖m l‖) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro l _
      have hρ_le : |c' l| * ρ l ≤ |c l| * ((1 + 2 * u) * ρ l) := by
        calc |c' l| * ρ l
            ≤ ((1 + 2 * u) * |c l|) * ρ l := mul_le_mul_of_nonneg_right (hc'_le l) (hρ l)
          _ = |c l| * ((1 + 2 * u) * ρ l) := by ring
      have hm1_le : u * |c' l| * ‖m l‖ ≤ u * ((1 + 2 * u) * |c l|) * ‖m l‖ := by
        have h1 : u * |c' l| ≤ u * ((1 + 2 * u) * |c l|) :=
          mul_le_mul_of_nonneg_left (hc'_le l) (le_of_lt u0)
        exact mul_le_mul_of_nonneg_right h1 (norm_nonneg (m l))
      have hm2_le : g * (|c l| * ‖m l‖) ≤ ((2 * (n : ℝ) + 1) * u) * (|c l| * ‖m l‖) :=
        mul_le_mul_of_nonneg_right g1 (mul_nonneg (abs_nonneg (c l)) (norm_nonneg (m l)))
      have hm_lhs : u * (1 + 2 * u) + (2 * (n : ℝ) + 1) * u ≤ (2 * (n : ℝ) + 3) * u := by
        have h1 : (2 * (n : ℝ) + 3) * u - (u * (1 + 2 * u) + (2 * (n : ℝ) + 1) * u) =
            u * (1 - 2 * u) := by ring
        have h2 : 0 ≤ u * (1 - 2 * u) := mul_nonneg (le_of_lt u0) (by linarith)
        linarith
      have hm_comb : u * ((1 + 2 * u) * |c l|) * ‖m l‖ +
          ((2 * (n : ℝ) + 1) * u) * (|c l| * ‖m l‖) ≤
          |c l| * ((2 * (n : ℝ) + 3) * u * ‖m l‖) := by
        calc u * ((1 + 2 * u) * |c l|) * ‖m l‖ + ((2 * (n : ℝ) + 1) * u) * (|c l| * ‖m l‖)
            = (u * (1 + 2 * u) + (2 * (n : ℝ) + 1) * u) * (|c l| * ‖m l‖) := by ring
          _ ≤ ((2 * (n : ℝ) + 3) * u) * (|c l| * ‖m l‖) :=
              mul_le_mul_of_nonneg_right hm_lhs (mul_nonneg (abs_nonneg (c l)) (norm_nonneg (m l)))
          _ = |c l| * ((2 * (n : ℝ) + 3) * u * ‖m l‖) := by ring
      have hdist : |c l| * ((1 + 2 * u) * ρ l) + |c l| * ((2 * (n : ℝ) + 3) * u * ‖m l‖) =
          |c l| * ((1 + 2 * u) * ρ l + (2 * (n : ℝ) + 3) * u * ‖m l‖) := by ring
      linarith
    linarith
  have h1mu_pos : 0 ≤ 1 - u := by linarith
  have hK_nonneg : 0 ≤ (1 - u) ^ 3 * ((2 * (n : ℝ) + 12) * u) :=
    mul_nonneg (pow_nonneg h1mu_pos 3) (mul_nonneg (by linarith) (le_of_lt u0))
  have hK_le_one : (1 - u) ^ 3 * ((2 * (n : ℝ) + 12) * u) ≤ 1 := by
    have h1mu3_le : (1 - u) ^ 3 ≤ 1 := by
      have h1 : 1 - (1 - u) ^ 3 = u * (3 - 3 * u + u ^ 2) := by ring
      have h2 : 0 ≤ u * (3 - 3 * u + u ^ 2) :=
        mul_nonneg (le_of_lt u0) (by linarith [sq_nonneg u])
      linarith
    have h2n12u_le : (2 * (n : ℝ) + 12) * u ≤ 1 := by
      have h1 : (2 * (n : ℝ) + 12) * u ≤ 2012 * u :=
        mul_le_mul_of_nonneg_right (by linarith) (le_of_lt u0)
      linarith
    calc (1 - u) ^ 3 * ((2 * (n : ℝ) + 12) * u)
        ≤ 1 * 1 := mul_le_mul h1mu3_le h2n12u_le
          (mul_nonneg (by linarith) (le_of_lt u0)) zero_le_one
      _ = 1 := one_mul 1
  have hρ_coeff : 1 + 2 * u ≤ (1 + 8 / 10 ^ 10) * (1 - u) ^ 2 := by
    have hsq : 1 - 2 * u ≤ (1 - u) ^ 2 := by
      have h1 : (1 - u) ^ 2 - (1 - 2 * u) = u ^ 2 := by ring
      have h2 : 0 ≤ u ^ 2 := sq_nonneg u
      linarith
    linarith
  have hm_coeff : (2 * (n : ℝ) + 3) * u ≤
      (1 + 8 / 10 ^ 10) * ((1 - u) ^ 3 * (1 - 6 * u) * (2 * (n : ℝ) + 12) * u) := by
    have hcube : 1 - 3 * u ≤ (1 - u) ^ 3 := by
      have h1 : (1 - u) ^ 3 - (1 - 3 * u) = u ^ 2 * (3 - u) := by ring
      have h2 : 0 ≤ u ^ 2 * (3 - u) := mul_nonneg (sq_nonneg u) (by linarith)
      linarith
    have hprod : 1 - 9 * u ≤ (1 - u) ^ 3 * (1 - 6 * u) := by
      have h1 : (1 - 3 * u) * (1 - 6 * u) ≤ (1 - u) ^ 3 * (1 - 6 * u) :=
        mul_le_mul_of_nonneg_right hcube (by linarith)
      have h2 : (1 - 3 * u) * (1 - 6 * u) - (1 - 9 * u) = 18 * u ^ 2 := by ring
      have h3 : 0 ≤ 18 * u ^ 2 := mul_nonneg (by linarith) (sq_nonneg u)
      linarith
    have h999 : (999 / 1000 : ℝ) ≤ (1 - u) ^ 3 * (1 - 6 * u) := by linarith
    have hstep1 : 2 * (n : ℝ) + 3 ≤ (999 / 1000) * (2 * (n : ℝ) + 12) := by linarith
    have hstep2 : (999 / 1000) * (2 * (n : ℝ) + 12) ≤
        (1 - u) ^ 3 * (1 - 6 * u) * (2 * (n : ℝ) + 12) :=
      mul_le_mul_of_nonneg_right h999 (by linarith)
    have hstep3 : (2 * (n : ℝ) + 3) * u ≤
        (1 - u) ^ 3 * (1 - 6 * u) * (2 * (n : ℝ) + 12) * u :=
      mul_le_mul_of_nonneg_right (le_trans hstep1 hstep2) (le_of_lt u0)
    have hnonneg : 0 ≤ (1 - u) ^ 3 * (1 - 6 * u) * (2 * (n : ℝ) + 12) * u :=
      mul_nonneg (le_trans (by linarith) (le_trans hstep1 hstep2)) (le_of_lt u0)
    linarith
  have hterm : ∀ l, (1 + 2 * u) * ρ l + (2 * (n : ℝ) + 3) * u * ‖m l‖ ≤
      (1 + 8 / 10 ^ 10) * b l + 12 * η := by
    intro l
    have hb_rew : (1 - u) ^ 2 * (ρ l + (1 - u) * ((2 * (n : ℝ) + 12) * u * μ l)) - 3 * η =
        (1 - u) ^ 2 * ρ l + ((1 - u) ^ 3 * ((2 * (n : ℝ) + 12) * u)) * μ l - 3 * η := by ring
    have hKμ : ((1 - u) ^ 3 * ((2 * (n : ℝ) + 12) * u)) * ((1 - 6 * u) * ‖m l‖ - 3 * η) ≤
        ((1 - u) ^ 3 * ((2 * (n : ℝ) + 12) * u)) * μ l :=
      mul_le_mul_of_nonneg_left (hμ l) hK_nonneg
    have hKμ_rew : ((1 - u) ^ 3 * ((2 * (n : ℝ) + 12) * u)) * ((1 - 6 * u) * ‖m l‖ - 3 * η) =
        ((1 - u) ^ 3 * (1 - 6 * u) * (2 * (n : ℝ) + 12) * u) * ‖m l‖ -
        3 * (((1 - u) ^ 3 * ((2 * (n : ℝ) + 12) * u)) * η) := by ring
    have hKη : ((1 - u) ^ 3 * ((2 * (n : ℝ) + 12) * u)) * η ≤ η := by
      have h1 := mul_le_mul_of_nonneg_right hK_le_one η0
      linarith
    have hb_lo : (1 - u) ^ 2 * ρ l +
        ((1 - u) ^ 3 * (1 - 6 * u) * (2 * (n : ℝ) + 12) * u) * ‖m l‖ - 6 * η ≤ b l := by
      linarith [hb l]
    have hρ_term : (1 + 2 * u) * ρ l ≤ (1 + 8 / 10 ^ 10) * ((1 - u) ^ 2 * ρ l) := by
      calc (1 + 2 * u) * ρ l
          ≤ ((1 + 8 / 10 ^ 10) * (1 - u) ^ 2) * ρ l :=
            mul_le_mul_of_nonneg_right hρ_coeff (hρ l)
        _ = (1 + 8 / 10 ^ 10) * ((1 - u) ^ 2 * ρ l) := by ring
    have hm_term : (2 * (n : ℝ) + 3) * u * ‖m l‖ ≤
        (1 + 8 / 10 ^ 10) * (((1 - u) ^ 3 * (1 - 6 * u) * (2 * (n : ℝ) + 12) * u) * ‖m l‖) := by
      calc (2 * (n : ℝ) + 3) * u * ‖m l‖
          ≤ ((1 + 8 / 10 ^ 10) * ((1 - u) ^ 3 * (1 - 6 * u) * (2 * (n : ℝ) + 12) * u)) * ‖m l‖ :=
            mul_le_mul_of_nonneg_right hm_coeff (norm_nonneg (m l))
        _ = (1 + 8 / 10 ^ 10) * (((1 - u) ^ 3 * (1 - 6 * u) * (2 * (n : ℝ) + 12) * u) * ‖m l‖) := by
            ring
    linarith
  have hsum_b :
      (∑ l, |c l| * ((1 + 2 * u) * ρ l + (2 * (n : ℝ) + 3) * u * ‖m l‖)) ≤
      (1 + 8 / 10 ^ 10) * (∑ l, |c l| * b l) + (n : ℝ) * (24 * 10 ^ 6 * η) := by
    calc (∑ l, |c l| * ((1 + 2 * u) * ρ l + (2 * (n : ℝ) + 3) * u * ‖m l‖))
        ≤ ∑ l, ((1 + 8 / 10 ^ 10) * (|c l| * b l) + 24 * 10 ^ 6 * η) := by
          apply Finset.sum_le_sum
          intro l _
          have h1 : |c l| * ((1 + 2 * u) * ρ l + (2 * (n : ℝ) + 3) * u * ‖m l‖) ≤
              |c l| * ((1 + 8 / 10 ^ 10) * b l + 12 * η) :=
            mul_le_mul_of_nonneg_left (hterm l) (abs_nonneg (c l))
          have h2 : |c l| * ((1 + 8 / 10 ^ 10) * b l + 12 * η) =
              (1 + 8 / 10 ^ 10) * (|c l| * b l) + 12 * (|c l| * η) := by ring
          have h3 : |c l| * η ≤ 2 * 10 ^ 6 * η :=
            mul_le_mul_of_nonneg_right (hc_le l) η0
          linarith
      _ = (∑ l, (1 + 8 / 10 ^ 10) * (|c l| * b l)) + (∑ _l : Fin n, (24 * 10 ^ 6 * η)) :=
          Finset.sum_add_distrib
      _ = (1 + 8 / 10 ^ 10) * (∑ l, |c l| * b l) + (n : ℝ) * (24 * 10 ^ 6 * η) := by
          rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
  have hnη : (n : ℝ) * (24 * 10 ^ 6 * η) ≤ 1000 * (24 * 10 ^ 6 * η) :=
    mul_le_mul_of_nonneg_right hnR (by linarith)
  linarith

end adjoint.adjoint_defect.CellMath
