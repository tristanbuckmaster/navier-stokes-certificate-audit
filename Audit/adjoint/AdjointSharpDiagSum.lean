import Audit.adjoint.AdjointSharpDiag

/-!
Neutral mathematics for `AdjointSharpLemmas.lean`, after `AdjointSharpDiag.lean`. `product_sum_error`: a rounded sum of
rounded products against the exact one; `numbers`: the constants are below `g_A - 66 u`.
-/

namespace DiagStep

open Finset

private lemma one_le_one_add_pow (k : ℕ) (u : ℝ) (u0 : 0 ≤ u) : 1 ≤ (1 + u) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    nlinarith

private lemma one_add_pow_le (k : ℕ) (hk : k ≤ 403) (u : ℝ) (u0 : 0 ≤ u) (u1 : u ≤ 1 / 10 ^ 15) :
    (1 + u) ^ k ≤ 1 + 1001 / 1000 * (k : ℝ) * u := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k ≤ 403 := by omega
    have hkr : (k : ℝ) ≤ 403 := by exact_mod_cast hk'
    have hih := ih hk'
    have hstep : (1 + u) ^ (k + 1) ≤ (1 + 1001 / 1000 * (k : ℝ) * u) * (1 + u) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right hih (by linarith)
    have hku0 : (k : ℝ) * u ≤ 403 * (1 / 10 ^ 15) :=
      mul_le_mul hkr u1 u0 (by norm_num)
    have hku_eq : 1001 / 1000 * (k : ℝ) * u = 1001 / 1000 * ((k : ℝ) * u) := by ring
    have hku : 1001 / 1000 * (k : ℝ) * u ≤ 1 / 1000 := by
      linarith [show (1001 / 1000 : ℝ) * (403 * (1 / 10 ^ 15)) ≤ 1 / 1000 by norm_num]
    have hku2 : 1001 / 1000 * (k : ℝ) * u * u ≤ 1 / 1000 * u :=
      mul_le_mul_of_nonneg_right hku u0
    have hexp : (1 + 1001 / 1000 * (k : ℝ) * u) * (1 + u) =
        1 + 1001 / 1000 * (k : ℝ) * u + u + 1001 / 1000 * (k : ℝ) * u * u := by ring
    have hrhs : 1 + 1001 / 1000 * ((k : ℝ) + 1) * u =
        1 + 1001 / 1000 * (k : ℝ) * u + 1001 / 1000 * u := by ring
    push_cast
    rw [hrhs]
    linarith

private lemma sum_abs_re_im_sq_le {ι : Type*} (s : Finset ι) (w : ι → ℂ) :
    (∑ n ∈ s, |(w n).re|) ^ 2 + (∑ n ∈ s, |(w n).im|) ^ 2 ≤ (∑ n ∈ s, ‖w n‖) ^ 2 := by
  have hsq_sum : ∀ f : ι → ℝ, (∑ n ∈ s, f n) ^ 2 = ∑ m ∈ s, ∑ n ∈ s, f m * f n := by
    intro f
    rw [sq, sum_mul]
    simp_rw [mul_sum]
  rw [hsq_sum, hsq_sum, hsq_sum, ← sum_add_distrib]
  refine sum_le_sum fun m _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun n _ => ?_
  have ha : ‖w m‖ ^ 2 = |(w m).re| ^ 2 + |(w m).im| ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq_abs, sq_abs]; ring
  have hb : ‖w n‖ ^ 2 = |(w n).re| ^ 2 + |(w n).im| ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq_abs, sq_abs]; ring
  have hid : (‖w m‖ * ‖w n‖) ^ 2 - (|(w m).re| * |(w n).re| + |(w m).im| * |(w n).im|) ^ 2 =
      (|(w m).re| * |(w n).im| - |(w m).im| * |(w n).re|) ^ 2 := by
    calc (‖w m‖ * ‖w n‖) ^ 2 - (|(w m).re| * |(w n).re| + |(w m).im| * |(w n).im|) ^ 2
        = ‖w m‖ ^ 2 * ‖w n‖ ^ 2 - (|(w m).re| * |(w n).re| + |(w m).im| * |(w n).im|) ^ 2 := by ring
      _ = (|(w m).re| ^ 2 + |(w m).im| ^ 2) * (|(w n).re| ^ 2 + |(w n).im| ^ 2) -
            (|(w m).re| * |(w n).re| + |(w m).im| * |(w n).im|) ^ 2 := by rw [ha, hb]
      _ = (|(w m).re| * |(w n).im| - |(w m).im| * |(w n).re|) ^ 2 := by ring
  have hsq : (|(w m).re| * |(w n).re| + |(w m).im| * |(w n).im|) ^ 2 ≤ (‖w m‖ * ‖w n‖) ^ 2 := by
    linarith [sq_nonneg (|(w m).re| * |(w n).im| - |(w m).im| * |(w n).re|)]
  exact le_of_sq_le_sq_nonneg
    (add_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hsq

private lemma avg_norm_le_rms (N : ℕ) (hN : 1 ≤ N) (A : Fin N → ℂ) :
    (N : ℝ)⁻¹ * ∑ n : Fin N, ‖A n‖ ≤ Real.sqrt ((N : ℝ)⁻¹ * ∑ n : Fin N, ‖A n‖ ^ 2) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hcs := cauchy_schwarz (univ : Finset (Fin N)) (fun _ => (1 : ℝ)) (fun n => ‖A n‖)
  have h1 : ∑ n : Fin N, (1 : ℝ) * ‖A n‖ = ∑ n : Fin N, ‖A n‖ := by simp
  have h2 : ∑ _n : Fin N, (1 : ℝ) ^ 2 = (N : ℝ) := by
    simp only [one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [h1, h2] at hcs
  apply Real.le_sqrt_of_sq_le
  calc ((N : ℝ)⁻¹ * ∑ n : Fin N, ‖A n‖) ^ 2
      = (N : ℝ)⁻¹ ^ 2 * (∑ n : Fin N, ‖A n‖) ^ 2 := by ring
    _ ≤ (N : ℝ)⁻¹ ^ 2 * ((N : ℝ) * ∑ n : Fin N, ‖A n‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = (N : ℝ)⁻¹ * ∑ n : Fin N, ‖A n‖ ^ 2 := by
        have := hN_pos.ne'
        field_simp

private lemma z_sub_sum_w_le (N : ℕ) (w : Fin N → ℂ) (z : ℂ) (γ : ℝ) (hγ : 0 ≤ γ)
    (hr : |z.re - ∑ n : Fin N, (w n).re| ≤ γ * ∑ n : Fin N, |(w n).re|)
    (hi : |z.im - ∑ n : Fin N, (w n).im| ≤ γ * ∑ n : Fin N, |(w n).im|) :
    ‖z - ∑ n : Fin N, w n‖ ≤ γ * ∑ n : Fin N, ‖w n‖ := by
  have hd : ‖z - ∑ n : Fin N, w n‖ ^ 2 ≤ (γ * ∑ n : Fin N, ‖w n‖) ^ 2 := by
    have hre : |(z - ∑ n : Fin N, w n).re| ≤ γ * ∑ n : Fin N, |(w n).re| := by
      simpa using hr
    have him : |(z - ∑ n : Fin N, w n).im| ≤ γ * ∑ n : Fin N, |(w n).im| := by
      simpa using hi
    have hre2 := sq_le_sq_of_abs_le hre
    have him2 := sq_le_sq_of_abs_le him
    have hsum := sum_abs_re_im_sq_le (univ : Finset (Fin N)) w
    have hnorm : ‖z - ∑ n : Fin N, w n‖ ^ 2 =
        (z - ∑ n : Fin N, w n).re ^ 2 + (z - ∑ n : Fin N, w n).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    calc ‖z - ∑ n : Fin N, w n‖ ^ 2
        = (z - ∑ n : Fin N, w n).re ^ 2 + (z - ∑ n : Fin N, w n).im ^ 2 := hnorm
      _ ≤ (γ * ∑ n : Fin N, |(w n).re|) ^ 2 + (γ * ∑ n : Fin N, |(w n).im|) ^ 2 :=
          add_le_add hre2 him2
      _ = γ ^ 2 * ((∑ n : Fin N, |(w n).re|) ^ 2 + (∑ n : Fin N, |(w n).im|) ^ 2) := by ring
      _ ≤ γ ^ 2 * (∑ n : Fin N, ‖w n‖) ^ 2 := mul_le_mul_of_nonneg_left hsum (sq_nonneg γ)
      _ = (γ * ∑ n : Fin N, ‖w n‖) ^ 2 := by ring
  exact le_of_sq_le_sq_nonneg (norm_nonneg _)
    (mul_nonneg hγ (sum_nonneg fun _ _ => norm_nonneg _)) hd

private lemma product_sum_w_bounds (N : ℕ) (hN : 1 ≤ N) (T R A w : Fin N → ℂ) (u t : ℝ)
    (u0 : 0 ≤ u) (u1 : u ≤ 1 / 10 ^ 15) (hR : ∀ n, ‖R n‖ = 1)
    (hT : ∀ n, ‖T n - R n / (N : ℂ)‖ ≤ 40001 / 10000 * u / N)
    (hw : ∀ n, ‖w n - T n * A n‖ ≤ 16 * u * (‖T n‖ * ‖A n‖) + t) :
    ‖∑ n : Fin N, w n - (N : ℂ)⁻¹ * ∑ n : Fin N, R n * A n‖ ≤
        2001 / 100 * u * Real.sqrt ((N : ℝ)⁻¹ * ∑ n : Fin N, ‖A n‖ ^ 2) + (N : ℝ) * t ∧
      ∑ n : Fin N, ‖w n‖ ≤
        1001 / 1000 * Real.sqrt ((N : ℝ)⁻¹ * ∑ n : Fin N, ‖A n‖ ^ 2) + (N : ℝ) * t := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by omega
    exact_mod_cast this
  let p : ℝ := Real.sqrt ((N : ℝ)⁻¹ * ∑ n : Fin N, ‖A n‖ ^ 2)
  have havg : (N : ℝ)⁻¹ * ∑ n : Fin N, ‖A n‖ ≤ p := avg_norm_le_rms N hN A
  have hT_norm : ∀ n : Fin N, ‖T n‖ ≤ 10001 / 10000 / (N : ℝ) := by
    intro n
    have hRN : ‖R n / (N : ℂ)‖ = 1 / (N : ℝ) := by
      rw [norm_div, hR n, norm_natCast_complex]
    have htri : ‖T n‖ ≤ ‖T n - R n / (N : ℂ)‖ + ‖R n / (N : ℂ)‖ := by
      have h := norm_add_le (T n - R n / (N : ℂ)) (R n / (N : ℂ))
      rwa [sub_add_cancel] at h
    have h1 : 40001 / 10000 * u ≤ 1 / 10000 := by
      linarith [show (40001 / 10000 : ℝ) * (1 / 10 ^ 15) ≤ 1 / 10000 by norm_num]
    have h2 : 40001 / 10000 * u / (N : ℝ) ≤ 1 / 10000 / (N : ℝ) :=
      div_le_div_of_nonneg_right h1 hN_pos.le
    have h3 : 1 / 10000 / (N : ℝ) + 1 / (N : ℝ) = 10001 / 10000 / (N : ℝ) := by ring
    linarith [hT n]
  have hwn_diff : ∀ n : Fin N, ‖w n - R n * A n / (N : ℂ)‖ ≤
      2001 / 100 * u * (N : ℝ)⁻¹ * ‖A n‖ + t := by
    intro n
    have hsplit : w n - R n * A n / (N : ℂ) =
        (w n - T n * A n) + (T n - R n / (N : ℂ)) * A n := by ring
    have h1 : ‖(T n - R n / (N : ℂ)) * A n‖ ≤ 40001 / 10000 * u / (N : ℝ) * ‖A n‖ := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hT n) (norm_nonneg _)
    have h2 : 16 * u * (‖T n‖ * ‖A n‖) ≤ 16 * u * (10001 / 10000 / (N : ℝ) * ‖A n‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hT_norm n) (norm_nonneg _)) (by linarith)
    have h3 : 16 * u * (10001 / 10000 / (N : ℝ) * ‖A n‖) +
        40001 / 10000 * u / (N : ℝ) * ‖A n‖ =
        200017 / 10000 * (u * (N : ℝ)⁻¹ * ‖A n‖) := by ring
    have h4 : 200017 / 10000 * (u * (N : ℝ)⁻¹ * ‖A n‖) ≤
        2001 / 100 * (u * (N : ℝ)⁻¹ * ‖A n‖) :=
      mul_le_mul_of_nonneg_right (by norm_num)
        (mul_nonneg (mul_nonneg u0 (inv_nonneg.mpr hN_pos.le)) (norm_nonneg _))
    have h5 : 2001 / 100 * (u * (N : ℝ)⁻¹ * ‖A n‖) =
        2001 / 100 * u * (N : ℝ)⁻¹ * ‖A n‖ := by ring
    calc ‖w n - R n * A n / (N : ℂ)‖
        = ‖(w n - T n * A n) + (T n - R n / (N : ℂ)) * A n‖ := by rw [hsplit]
      _ ≤ ‖w n - T n * A n‖ + ‖(T n - R n / (N : ℂ)) * A n‖ := norm_add_le _ _
      _ ≤ (16 * u * (‖T n‖ * ‖A n‖) + t) + 40001 / 10000 * u / (N : ℝ) * ‖A n‖ :=
          add_le_add (hw n) h1
      _ ≤ 2001 / 100 * u * (N : ℝ)⁻¹ * ‖A n‖ + t := by linarith
  have hwn_norm : ∀ n : Fin N, ‖w n‖ ≤ 1001 / 1000 * (N : ℝ)⁻¹ * ‖A n‖ + t := by
    intro n
    have hsplit : w n = (w n - T n * A n) + T n * A n := by ring
    have htri : ‖w n‖ ≤ ‖w n - T n * A n‖ + ‖T n‖ * ‖A n‖ := by
      calc ‖w n‖ = ‖(w n - T n * A n) + T n * A n‖ := by rw [← hsplit]
        _ ≤ ‖w n - T n * A n‖ + ‖T n * A n‖ := norm_add_le _ _
        _ = ‖w n - T n * A n‖ + ‖T n‖ * ‖A n‖ := by rw [norm_mul]
    have hexp : (1 + 16 * u) * (‖T n‖ * ‖A n‖) = ‖T n‖ * ‖A n‖ + 16 * u * (‖T n‖ * ‖A n‖) := by ring
    have h1 : ‖w n‖ ≤ (1 + 16 * u) * (‖T n‖ * ‖A n‖) + t := by linarith [hw n]
    have h2 : (1 + 16 * u) * (‖T n‖ * ‖A n‖) ≤
        (1 + 16 * u) * (10001 / 10000 / (N : ℝ) * ‖A n‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hT_norm n) (norm_nonneg _)) (by linarith)
    have h3 : (1 + 16 * u) * (10001 / 10000) ≤ 1001 / 1000 := by
      linarith [show (1 + 16 * (1 / 10 ^ 15 : ℝ)) * (10001 / 10000) ≤ 1001 / 1000 by norm_num]
    have h4 : (1 + 16 * u) * (10001 / 10000 / (N : ℝ) * ‖A n‖) =
        ((1 + 16 * u) * (10001 / 10000)) * ((N : ℝ)⁻¹ * ‖A n‖) := by ring
    have h5 : ((1 + 16 * u) * (10001 / 10000)) * ((N : ℝ)⁻¹ * ‖A n‖) ≤
        1001 / 1000 * ((N : ℝ)⁻¹ * ‖A n‖) :=
      mul_le_mul_of_nonneg_right h3 (mul_nonneg (inv_nonneg.mpr hN_pos.le) (norm_nonneg _))
    have h6 : 1001 / 1000 * ((N : ℝ)⁻¹ * ‖A n‖) = 1001 / 1000 * (N : ℝ)⁻¹ * ‖A n‖ := by ring
    linarith
  constructor
  · have heq : ∑ n : Fin N, w n - (N : ℂ)⁻¹ * ∑ n : Fin N, R n * A n =
        ∑ n : Fin N, (w n - R n * A n / (N : ℂ)) := by
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun n _ => ?_
      rw [div_eq_inv_mul]
    rw [heq]
    have hsum : ∑ n : Fin N, ‖w n - R n * A n / (N : ℂ)‖ ≤
        2001 / 100 * u * ((N : ℝ)⁻¹ * ∑ n : Fin N, ‖A n‖) + (N : ℝ) * t := by
      calc ∑ n : Fin N, ‖w n - R n * A n / (N : ℂ)‖
          ≤ ∑ n : Fin N, (2001 / 100 * u * (N : ℝ)⁻¹ * ‖A n‖ + t) :=
            sum_le_sum fun n _ => hwn_diff n
        _ = (∑ n : Fin N, 2001 / 100 * u * (N : ℝ)⁻¹ * ‖A n‖) + ∑ _n : Fin N, t :=
            sum_add_distrib
        _ = 2001 / 100 * u * ((N : ℝ)⁻¹ * ∑ n : Fin N, ‖A n‖) + (N : ℝ) * t := by
            rw [← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    have hmul : 2001 / 100 * u * ((N : ℝ)⁻¹ * ∑ n : Fin N, ‖A n‖) ≤ 2001 / 100 * u * p :=
      mul_le_mul_of_nonneg_left havg (by linarith)
    exact le_trans (norm_sum_le _ _) (by linarith)
  · have hsum : ∑ n : Fin N, ‖w n‖ ≤
        1001 / 1000 * ((N : ℝ)⁻¹ * ∑ n : Fin N, ‖A n‖) + (N : ℝ) * t := by
      calc ∑ n : Fin N, ‖w n‖
          ≤ ∑ n : Fin N, (1001 / 1000 * (N : ℝ)⁻¹ * ‖A n‖ + t) :=
            sum_le_sum fun n _ => hwn_norm n
        _ = (∑ n : Fin N, 1001 / 1000 * (N : ℝ)⁻¹ * ‖A n‖) + ∑ _n : Fin N, t :=
            sum_add_distrib
        _ = 1001 / 1000 * ((N : ℝ)⁻¹ * ∑ n : Fin N, ‖A n‖) + (N : ℝ) * t := by
            rw [← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    have hmul : 1001 / 1000 * ((N : ℝ)⁻¹ * ∑ n : Fin N, ‖A n‖) ≤ 1001 / 1000 * p :=
      mul_le_mul_of_nonneg_left havg (by norm_num)
    linarith

theorem product_sum_error (N : ℕ) (hN : 1 ≤ N) (hN4 : N ≤ 403) (T R A w : Fin N → ℂ) (z : ℂ) (u t : ℝ)
    (u0 : 0 ≤ u) (u1 : u ≤ 1 / 10 ^ 15) (t0 : 0 ≤ t) (hR : ∀ n, ‖R n‖ = 1)
    (hT : ∀ n, ‖T n - R n / (N : ℂ)‖ ≤ 40001 / 10000 * u / N)
    (hw : ∀ n, ‖w n - T n * A n‖ ≤ 16 * u * (‖T n‖ * ‖A n‖) + t)
    (hr : |z.re - ∑ n, (w n).re| ≤ ((1 + u) ^ (N - 1) - 1) * ∑ n, |(w n).re|)
    (hi : |z.im - ∑ n, (w n).im| ≤ ((1 + u) ^ (N - 1) - 1) * ∑ n, |(w n).im|) :
    ‖z - (N : ℂ)⁻¹ * ∑ n, R n * A n‖ ≤
      (3 / 2 * N + 20) * u * Real.sqrt ((N : ℝ)⁻¹ * ∑ n, ‖A n‖ ^ 2) + 2 * N * t := by
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_le : (N : ℝ) ≤ 403 := by exact_mod_cast hN4
  let p : ℝ := Real.sqrt ((N : ℝ)⁻¹ * ∑ n : Fin N, ‖A n‖ ^ 2)
  have hp0 : 0 ≤ p := Real.sqrt_nonneg _
  obtain ⟨hsum_diff, hsum_w⟩ := product_sum_w_bounds N hN T R A w u t u0 u1 hR hT hw
  let γ : ℝ := (1 + u) ^ (N - 1) - 1
  have hγ0 : 0 ≤ γ := by
    dsimp only [γ]
    linarith [one_le_one_add_pow (N - 1) u u0]
  have hγ_le : γ ≤ 1001 / 1000 * ((N : ℝ) - 1) * u := by
    have h1 := one_add_pow_le (N - 1) (by omega) u u0 u1
    have hsub : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub hN, Nat.cast_one]
    rw [hsub] at h1
    dsimp only [γ]
    linarith
  have hγ_le1 : γ ≤ 1 := by
    have h1 : ((N : ℝ) - 1) * u ≤ 402 * (1 / 10 ^ 15) :=
      mul_le_mul (by linarith) u1 u0 (by norm_num)
    have h2 : 1001 / 1000 * ((N : ℝ) - 1) * u = 1001 / 1000 * (((N : ℝ) - 1) * u) := by ring
    linarith [show (1001 / 1000 : ℝ) * (402 * (1 / 10 ^ 15)) ≤ 1 by norm_num]
  have hzw : ‖z - ∑ n : Fin N, w n‖ ≤ 11 / 10 * ((N : ℝ) - 1) * u * p + (N : ℝ) * t := by
    have h1 := z_sub_sum_w_le N w z γ hγ0 hr hi
    have h2 : γ * ∑ n : Fin N, ‖w n‖ ≤ γ * (1001 / 1000 * p + (N : ℝ) * t) :=
      mul_le_mul_of_nonneg_left hsum_w hγ0
    have h3 : γ * (1001 / 1000 * p) ≤ (1001 / 1000 * ((N : ℝ) - 1) * u) * (1001 / 1000 * p) :=
      mul_le_mul_of_nonneg_right hγ_le (mul_nonneg (by norm_num) hp0)
    have h4 : (1001 / 1000 * ((N : ℝ) - 1) * u) * (1001 / 1000 * p) =
        (1001 / 1000 * (1001 / 1000)) * (((N : ℝ) - 1) * u * p) := by ring
    have h5 : (1001 / 1000 * (1001 / 1000)) * (((N : ℝ) - 1) * u * p) ≤
        11 / 10 * (((N : ℝ) - 1) * u * p) :=
      mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg (mul_nonneg (by linarith) u0) hp0)
    have h6 : γ * ((N : ℝ) * t) ≤ 1 * ((N : ℝ) * t) :=
      mul_le_mul_of_nonneg_right hγ_le1 (mul_nonneg (by linarith) t0)
    have h7 : γ * (1001 / 1000 * p + (N : ℝ) * t) = γ * (1001 / 1000 * p) + γ * ((N : ℝ) * t) :=
      mul_add _ _ _
    have h8 : 11 / 10 * (((N : ℝ) - 1) * u * p) = 11 / 10 * ((N : ℝ) - 1) * u * p := by ring
    linarith
  have hmain_split : z - (N : ℂ)⁻¹ * ∑ n : Fin N, R n * A n =
      (z - ∑ n : Fin N, w n) + (∑ n : Fin N, w n - (N : ℂ)⁻¹ * ∑ n : Fin N, R n * A n) := by ring
  have hcoeff : (11 / 10 * ((N : ℝ) - 1) + 2001 / 100) * (u * p) ≤
      (3 / 2 * (N : ℝ) + 20) * (u * p) :=
    mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg u0 hp0)
  have hfinal_lhs : 11 / 10 * ((N : ℝ) - 1) * u * p + 2001 / 100 * u * p =
      (11 / 10 * ((N : ℝ) - 1) + 2001 / 100) * (u * p) := by ring
  have hfinal_rhs : (3 / 2 * (N : ℝ) + 20) * u * p = (3 / 2 * (N : ℝ) + 20) * (u * p) := by ring
  have ht2 : (N : ℝ) * t + (N : ℝ) * t = 2 * (N : ℝ) * t := by ring
  calc ‖z - (N : ℂ)⁻¹ * ∑ n : Fin N, R n * A n‖
      = ‖(z - ∑ n : Fin N, w n) + (∑ n : Fin N, w n - (N : ℂ)⁻¹ * ∑ n : Fin N, R n * A n)‖ := by
        rw [hmain_split]
    _ ≤ ‖z - ∑ n : Fin N, w n‖ + ‖∑ n : Fin N, w n - (N : ℂ)⁻¹ * ∑ n : Fin N, R n * A n‖ :=
        norm_add_le _ _
    _ ≤ (11 / 10 * ((N : ℝ) - 1) * u * p + (N : ℝ) * t) + (2001 / 100 * u * p + (N : ℝ) * t) :=
        add_le_add hzw hsum_diff
    _ ≤ (3 / 2 * (N : ℝ) + 20) * u * p + 2 * (N : ℝ) * t := by linarith

theorem numbers (N1 N2 J : ℕ) (h1 : 1 ≤ N1) (h2 : 1 ≤ N2) (N14 : N1 ≤ 403) (N24 : N2 ≤ 403)
    (hJ1 : 2 * J + 1 ≤ N1) (hJ2 : 2 * J + 1 ≤ N2) (u η t Y : ℝ) (u0 : 0 ≤ u) (u1 : u ≤ 1 / 10 ^ 15)
    (η0 : 0 ≤ η) (t0 : 0 ≤ t) (Y0 : 0 ≤ Y) :
    (3 / 2 * N1 + 20) * u * Y + Real.sqrt (2 * J + 1) *
        ((1 + (3 / 2 * N1 + 20) * u) * ((1002 / 1000 * N2 + 41 / 10) * u * Y + 4 * N2 * η) + 2 * N1 * t) ≤
      (11 / 10 * u * (((N2 : ℝ) + 8) * Real.sqrt N2 + (2 * (N1 : ℝ) + 8) * (2 * Real.sqrt N1) + 60) - 66 * u) * Y
        + 10 ^ 7 * η + 10 ^ 5 * t := by
  have hn1_ge : (1 : ℝ) ≤ (N1 : ℝ) := by exact_mod_cast h1
  have hn1_le : (N1 : ℝ) ≤ 403 := by exact_mod_cast N14
  have hn2_ge : (1 : ℝ) ≤ (N2 : ℝ) := by exact_mod_cast h2
  have hn2_le : (N2 : ℝ) ≤ 403 := by exact_mod_cast N24
  have hJ2r : 2 * (J : ℝ) + 1 ≤ (N2 : ℝ) := by exact_mod_cast hJ2
  let s1 : ℝ := Real.sqrt (N1 : ℝ)
  let s2 : ℝ := Real.sqrt (N2 : ℝ)
  let sj : ℝ := Real.sqrt (2 * (J : ℝ) + 1)
  have hs1_ge : 1 ≤ s1 :=
    Real.le_sqrt_of_sq_le (by linarith [show (1 : ℝ) ^ 2 = 1 by norm_num])
  have hs2_ge : 1 ≤ s2 :=
    Real.le_sqrt_of_sq_le (by linarith [show (1 : ℝ) ^ 2 = 1 by norm_num])
  have hs2_le : s2 ≤ 21 :=
    (Real.sqrt_le_left (by norm_num)).mpr (by linarith [show (403 : ℝ) ≤ 21 ^ 2 by norm_num])
  have hsj_le_s2 : sj ≤ s2 := Real.sqrt_le_sqrt hJ2r
  have hsj_le : sj ≤ 21 := le_trans hsj_le_s2 hs2_le
  have hαu : (3 / 2 * (N1 : ℝ) + 20) * u ≤ 1 / 1000 := by
    have hmul : (3 / 2 * (N1 : ℝ) + 20) * u ≤ 625 * (1 / 10 ^ 15) :=
      mul_le_mul (by linarith) u1 u0 (by norm_num)
    linarith [show (625 : ℝ) * (1 / 10 ^ 15) ≤ 1 / 1000 by norm_num]
  have h1_pos : 0 ≤ 1 + (3 / 2 * (N1 : ℝ) + 20) * u :=
    by linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 3 / 2 * (N1 : ℝ) + 20) u0]
  have hc_t : sj * (2 * (N1 : ℝ)) ≤ 10 ^ 5 := by
    have hmul : sj * (2 * (N1 : ℝ)) ≤ 21 * (2 * 403) :=
      mul_le_mul hsj_le (by linarith) (by linarith) (by norm_num)
    linarith [show (21 : ℝ) * (2 * 403) ≤ 10 ^ 5 by norm_num]
  have hc_η : sj * ((1 + (3 / 2 * (N1 : ℝ) + 20) * u) * (4 * (N2 : ℝ))) ≤ 10 ^ 7 := by
    have hinner : (1 + (3 / 2 * (N1 : ℝ) + 20) * u) * (4 * (N2 : ℝ)) ≤ 2 * (4 * 403) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
    have hmul : sj * ((1 + (3 / 2 * (N1 : ℝ) + 20) * u) * (4 * (N2 : ℝ))) ≤ 21 * (2 * (4 * 403)) :=
      mul_le_mul hsj_le hinner (mul_nonneg h1_pos (by linarith)) (by norm_num)
    linarith [show (21 : ℝ) * (2 * (4 * 403)) ≤ 10 ^ 7 by norm_num]
  have hc_Y1 : 3 / 2 * (N1 : ℝ) + 20 ≤ 11 / 10 * ((2 * (N1 : ℝ) + 8) * (2 * s1)) := by
    have hmul : (2 * (N1 : ℝ) + 8) * 2 ≤ (2 * (N1 : ℝ) + 8) * (2 * s1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have hc_Y2 : sj * ((1 + (3 / 2 * (N1 : ℝ) + 20) * u) * (1002 / 1000 * (N2 : ℝ) + 41 / 10)) ≤
      11 / 10 * (((N2 : ℝ) + 8) * s2) := by
    have h2_pos : 0 ≤ 1002 / 1000 * (N2 : ℝ) + 41 / 10 := by linarith
    have hinner : (1 + (3 / 2 * (N1 : ℝ) + 20) * u) * (1002 / 1000 * (N2 : ℝ) + 41 / 10) ≤
        1001 / 1000 * (1002 / 1000 * (N2 : ℝ) + 41 / 10) :=
      mul_le_mul_of_nonneg_right (by linarith) h2_pos
    have hinner2 : 1001 / 1000 * (1002 / 1000 * (N2 : ℝ) + 41 / 10) ≤ 11 / 10 * ((N2 : ℝ) + 8) := by
      linarith
    have hmul : sj * ((1 + (3 / 2 * (N1 : ℝ) + 20) * u) * (1002 / 1000 * (N2 : ℝ) + 41 / 10)) ≤
        s2 * (11 / 10 * ((N2 : ℝ) + 8)) :=
      mul_le_mul hsj_le_s2 (le_trans hinner hinner2) (mul_nonneg h1_pos h2_pos) (by linarith)
    have hcomm : s2 * (11 / 10 * ((N2 : ℝ) + 8)) = 11 / 10 * (((N2 : ℝ) + 8) * s2) := by ring
    linarith
  have hY_term : ((3 / 2 * (N1 : ℝ) + 20) +
      sj * ((1 + (3 / 2 * (N1 : ℝ) + 20) * u) * (1002 / 1000 * (N2 : ℝ) + 41 / 10))) * (u * Y) ≤
      (11 / 10 * (((N2 : ℝ) + 8) * s2) + 11 / 10 * ((2 * (N1 : ℝ) + 8) * (2 * s1))) * (u * Y) :=
    mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg u0 Y0)
  have hη_term : (sj * ((1 + (3 / 2 * (N1 : ℝ) + 20) * u) * (4 * (N2 : ℝ)))) * η ≤ 10 ^ 7 * η :=
    mul_le_mul_of_nonneg_right hc_η η0
  have ht_term : (sj * (2 * (N1 : ℝ))) * t ≤ 10 ^ 5 * t :=
    mul_le_mul_of_nonneg_right hc_t t0
  have hlhs : (3 / 2 * (N1 : ℝ) + 20) * u * Y + sj *
      ((1 + (3 / 2 * (N1 : ℝ) + 20) * u) * ((1002 / 1000 * (N2 : ℝ) + 41 / 10) * u * Y + 4 * (N2 : ℝ) * η) +
        2 * (N1 : ℝ) * t) =
      ((3 / 2 * (N1 : ℝ) + 20) +
        sj * ((1 + (3 / 2 * (N1 : ℝ) + 20) * u) * (1002 / 1000 * (N2 : ℝ) + 41 / 10))) * (u * Y) +
      (sj * ((1 + (3 / 2 * (N1 : ℝ) + 20) * u) * (4 * (N2 : ℝ)))) * η +
      (sj * (2 * (N1 : ℝ))) * t := by ring
  have hrhs : (11 / 10 * u * (((N2 : ℝ) + 8) * s2 + (2 * (N1 : ℝ) + 8) * (2 * s1) + 60) - 66 * u) * Y =
      (11 / 10 * (((N2 : ℝ) + 8) * s2) + 11 / 10 * ((2 * (N1 : ℝ) + 8) * (2 * s1))) * (u * Y) := by ring
  calc (3 / 2 * (N1 : ℝ) + 20) * u * Y + sj *
        ((1 + (3 / 2 * (N1 : ℝ) + 20) * u) * ((1002 / 1000 * (N2 : ℝ) + 41 / 10) * u * Y + 4 * (N2 : ℝ) * η) +
          2 * (N1 : ℝ) * t)
      = ((3 / 2 * (N1 : ℝ) + 20) +
          sj * ((1 + (3 / 2 * (N1 : ℝ) + 20) * u) * (1002 / 1000 * (N2 : ℝ) + 41 / 10))) * (u * Y) +
        (sj * ((1 + (3 / 2 * (N1 : ℝ) + 20) * u) * (4 * (N2 : ℝ)))) * η +
        (sj * (2 * (N1 : ℝ))) * t := hlhs
    _ ≤ (11 / 10 * (((N2 : ℝ) + 8) * s2) + 11 / 10 * ((2 * (N1 : ℝ) + 8) * (2 * s1))) * (u * Y) +
        10 ^ 7 * η + 10 ^ 5 * t := by linarith
    _ = (11 / 10 * u * (((N2 : ℝ) + 8) * s2 + (2 * (N1 : ℝ) + 8) * (2 * s1) + 60) - 66 * u) * Y +
        10 ^ 7 * η + 10 ^ 5 * t := by rw [hrhs]

end DiagStep
