import Mathlib

/-!
Neutral mathematics for `AdjointSharpLemmas.lean` (no rounding model, no names of the program).
`diagonal_error`: a two-step Fourier transform read at the keys `(d, -d)`; the sum of rounded products and the constants are in
`AdjointSharpDiagSum.lean`. The definitions `rt`, `part1`, `coeff`
are those of `AdjointCellTwoStepBase.lean`.
-/

namespace DiagStep

open Finset

noncomputable def rt (N : ℕ) (a : ℤ) : ℂ := Complex.exp (((2 * Real.pi * a / N : ℝ) : ℂ) * Complex.I)

noncomputable def part1 {N1 N2 : ℕ} (y : Fin N1 → Fin N2 → ℝ) (n1 : Fin N1) (k : ℤ) : ℂ :=
  (N2 : ℂ)⁻¹ * ∑ n2 : Fin N2, (y n1 n2 : ℂ) * rt N2 (-(k * ((n2 : ℕ) : ℤ)))

noncomputable def coeff {N1 N2 : ℕ} (y : Fin N1 → Fin N2 → ℝ) (h k : ℤ) : ℂ :=
  (N1 : ℂ)⁻¹ * ∑ n1 : Fin N1, rt N1 (-(h * ((n1 : ℕ) : ℤ))) * part1 y n1 k

lemma cauchy_schwarz {ι : Type*} (s : Finset ι) (x y : ι → ℝ) :
    (∑ i ∈ s, x i * y i) ^ 2 ≤ (∑ i ∈ s, x i ^ 2) * (∑ i ∈ s, y i ^ 2) := by
  have h0 : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (x i * y j - x j * y i) ^ 2 :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _
  have h1 : ∑ i ∈ s, ∑ j ∈ s, (x i * y j - x j * y i) ^ 2 =
      2 * ((∑ i ∈ s, x i ^ 2) * (∑ i ∈ s, y i ^ 2) - (∑ i ∈ s, x i * y i) ^ 2) := by
    have hexp : ∀ i j : ι, (x i * y j - x j * y i) ^ 2 =
        x i ^ 2 * y j ^ 2 + x j ^ 2 * y i ^ 2 - 2 * ((x i * y i) * (x j * y j)) :=
      fun i j => by ring
    simp_rw [hexp]
    simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]
    ring
  linarith

private lemma sqrt_sum_add_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    Real.sqrt (∑ i ∈ s, (a i + b i) ^ 2) ≤
      Real.sqrt (∑ i ∈ s, a i ^ 2) + Real.sqrt (∑ i ∈ s, b i ^ 2) := by
  have hA : 0 ≤ ∑ i ∈ s, a i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have hB : 0 ≤ ∑ i ∈ s, b i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have hcs : ∑ i ∈ s, a i * b i ≤ Real.sqrt (∑ i ∈ s, a i ^ 2) * Real.sqrt (∑ i ∈ s, b i ^ 2) := by
    rw [← Real.sqrt_mul hA]
    exact Real.le_sqrt_of_sq_le (cauchy_schwarz s a b)
  rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  have hexp : ∑ i ∈ s, (a i + b i) ^ 2 =
      (∑ i ∈ s, a i ^ 2) + 2 * (∑ i ∈ s, a i * b i) + (∑ i ∈ s, b i ^ 2) := by
    have h1 : ∀ i : ι, (a i + b i) ^ 2 = a i ^ 2 + 2 * (a i * b i) + b i ^ 2 := fun i => by ring
    simp_rw [h1]
    simp only [sum_add_distrib, ← mul_sum]
  have hsq : (Real.sqrt (∑ i ∈ s, a i ^ 2) + Real.sqrt (∑ i ∈ s, b i ^ 2)) ^ 2 =
      (∑ i ∈ s, a i ^ 2) + 2 * (Real.sqrt (∑ i ∈ s, a i ^ 2) * Real.sqrt (∑ i ∈ s, b i ^ 2)) +
        (∑ i ∈ s, b i ^ 2) := by
    rw [add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]
    ring
  rw [hexp, hsq]
  linarith

private lemma sqrt_sum_w_add_le {ι : Type*} (s : Finset ι) (w a b : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    Real.sqrt (∑ i ∈ s, w i * (a i + b i) ^ 2) ≤
      Real.sqrt (∑ i ∈ s, w i * a i ^ 2) + Real.sqrt (∑ i ∈ s, w i * b i ^ 2) := by
  have h1 : ∀ f : ι → ℝ, ∑ i ∈ s, w i * (f i) ^ 2 = ∑ i ∈ s, (Real.sqrt (w i) * f i) ^ 2 := by
    intro f
    refine sum_congr rfl fun i hi => ?_
    rw [mul_pow, Real.sq_sqrt (hw i hi)]
  have h2 : ∑ i ∈ s, w i * (a i + b i) ^ 2 =
      ∑ i ∈ s, (Real.sqrt (w i) * a i + Real.sqrt (w i) * b i) ^ 2 := by
    refine sum_congr rfl fun i hi => ?_
    rw [← mul_add, mul_pow, Real.sq_sqrt (hw i hi)]
  rw [h2, h1 a, h1 b]
  exact sqrt_sum_add_le s (fun i => Real.sqrt (w i) * a i) (fun i => Real.sqrt (w i) * b i)

lemma le_of_sq_le_sq_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) :
    a ≤ b := by
  nlinarith

lemma sq_le_sq_of_abs_le {a b : ℝ} (h : |a| ≤ b) : a ^ 2 ≤ b ^ 2 := by
  have h1 : |a| ^ 2 = a ^ 2 := sq_abs a
  have h2 : 0 ≤ |a| := abs_nonneg a
  nlinarith

private lemma sq_le_sq_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) : a ^ 2 ≤ b ^ 2 := by
  nlinarith

private lemma norm_ofReal_eq_abs (r : ℝ) : ‖(r : ℂ)‖ = |r| := by
  simp [Real.norm_eq_abs]

lemma norm_natCast_complex (n : ℕ) : ‖(n : ℂ)‖ = (n : ℝ) := by
  rw [← Complex.ofReal_natCast, norm_ofReal_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)]

private lemma norm_rt (N : ℕ) (a : ℤ) : ‖rt N a‖ = 1 := by
  unfold rt
  exact Complex.norm_exp_ofReal_mul_I _

private lemma conj_rt (N : ℕ) (a : ℤ) : starRingEnd ℂ (rt N a) = rt N (-a) := by
  unfold rt
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  have h : 2 * Real.pi * ((-a : ℤ) : ℝ) / (N : ℝ) = -(2 * Real.pi * (a : ℝ) / (N : ℝ)) := by
    push_cast
    ring
  rw [h, Complex.ofReal_neg]
  congr 1
  ring

private lemma part1_neg {N1 N2 : ℕ} (y : Fin N1 → Fin N2 → ℝ) (n1 : Fin N1) (k : ℤ) :
    part1 y n1 (-k) = starRingEnd ℂ (part1 y n1 k) := by
  unfold part1
  rw [map_mul, map_inv₀, map_natCast, map_sum]
  congr 1
  refine sum_congr rfl fun n2 _ => ?_
  rw [map_mul, Complex.conj_ofReal, conj_rt,
    show -(-k * ((n2 : ℕ) : ℤ)) = -(-(k * ((n2 : ℕ) : ℤ))) by ring]

private lemma norm_part1_neg {N1 N2 : ℕ} (y : Fin N1 → Fin N2 → ℝ) (n1 : Fin N1) (k : ℤ) :
    ‖part1 y n1 (-k)‖ = ‖part1 y n1 k‖ := by
  rw [part1_neg]
  simp

private lemma sum_range_mult (J : ℕ) :
    ∑ d ∈ range (J + 1), (if d = 0 then (1 : ℝ) else 2) = 2 * (J : ℝ) + 1 := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ, ih, if_neg (Nat.succ_ne_zero J)]
    push_cast
    ring

private lemma sum_range_mult_eq_sum_Icc (J : ℕ) (g : ℤ → ℝ)
    (hneg : ∀ d : ℕ, g (-(d : ℤ)) = g (d : ℤ)) :
    ∑ d ∈ range (J + 1), (if d = 0 then (1 : ℝ) else 2) * g (-(d : ℤ)) =
      ∑ h ∈ Icc (-(J : ℤ)) (J : ℤ), g h := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ, ih, if_neg (Nat.succ_ne_zero J)]
    have hset : Icc (-((J + 1 : ℕ) : ℤ)) ((J + 1 : ℕ) : ℤ) =
        insert (-((J + 1 : ℕ) : ℤ)) (insert ((J + 1 : ℕ) : ℤ) (Icc (-(J : ℤ)) (J : ℤ))) := by
      ext x
      simp only [mem_Icc, mem_insert]
      omega
    have hmem1 : (-((J + 1 : ℕ) : ℤ)) ∉
        insert ((J + 1 : ℕ) : ℤ) (Icc (-(J : ℤ)) (J : ℤ)) := by
      simp only [mem_insert, mem_Icc]
      omega
    have hmem2 : ((J + 1 : ℕ) : ℤ) ∉ Icc (-(J : ℤ)) (J : ℤ) := by
      simp only [mem_Icc]
      omega
    rw [hset, sum_insert hmem1, sum_insert hmem2, hneg (J + 1)]
    ring

private lemma diagonal_error_bessel_avg (N1 N2 J : ℕ) (hN1 : 2 * J + 1 ≤ N1) (hN2 : 2 * J + 1 ≤ N2)
    (y : Fin N1 → Fin N2 → ℝ) (Y : ℝ) (hy : ∀ n1 n2, |y n1 n2| ≤ Y)
    (bessel : ∀ f : Fin N2 → ℂ, ∑ h ∈ Icc (-(J : ℤ)) J,
      ‖(N2 : ℂ)⁻¹ * ∑ n : Fin N2, rt N2 (-(h * ((n : ℕ) : ℤ))) * f n‖ ^ 2 ≤
        (N2 : ℝ)⁻¹ * ∑ n : Fin N2, ‖f n‖ ^ 2) :
    ∑ d ∈ range (J + 1), (if d = 0 then (1 : ℝ) else 2) *
        ((N1 : ℝ)⁻¹ * ∑ n1 : Fin N1, ‖part1 y n1 (-(d : ℤ))‖ ^ 2) ≤ Y ^ 2 := by
  have hN1_pos : (0 : ℝ) < (N1 : ℝ) := by
    have : 0 < N1 := by omega
    exact_mod_cast this
  have hN2_pos : (0 : ℝ) < (N2 : ℝ) := by
    have : 0 < N2 := by omega
    exact_mod_cast this
  have hswap : ∑ d ∈ range (J + 1), (if d = 0 then (1 : ℝ) else 2) *
        ((N1 : ℝ)⁻¹ * ∑ n1 : Fin N1, ‖part1 y n1 (-(d : ℤ))‖ ^ 2) =
      (N1 : ℝ)⁻¹ * ∑ n1 : Fin N1, ∑ d ∈ range (J + 1),
        (if d = 0 then (1 : ℝ) else 2) * ‖part1 y n1 (-(d : ℤ))‖ ^ 2 := by
    trans ∑ d ∈ range (J + 1), (N1 : ℝ)⁻¹ *
        ∑ n1 : Fin N1, (if d = 0 then (1 : ℝ) else 2) * ‖part1 y n1 (-(d : ℤ))‖ ^ 2
    · refine sum_congr rfl fun d _ => ?_
      rw [mul_left_comm, mul_sum]
    · rw [← mul_sum, sum_comm]
  rw [hswap]
  have hrow : ∀ n1 : Fin N1, ∑ d ∈ range (J + 1),
      (if d = 0 then (1 : ℝ) else 2) * ‖part1 y n1 (-(d : ℤ))‖ ^ 2 ≤ Y ^ 2 := by
    intro n1
    rw [sum_range_mult_eq_sum_Icc J (fun h => ‖part1 y n1 h‖ ^ 2)
      (fun d => by rw [norm_part1_neg])]
    have hbes := bessel (fun n2 => (y n1 n2 : ℂ))
    have heq : ∑ h ∈ Icc (-(J : ℤ)) (J : ℤ), ‖part1 y n1 h‖ ^ 2 =
        ∑ h ∈ Icc (-(J : ℤ)) (J : ℤ),
          ‖(N2 : ℂ)⁻¹ * ∑ n : Fin N2, rt N2 (-(h * ((n : ℕ) : ℤ))) * (y n1 n : ℂ)‖ ^ 2 := by
      refine sum_congr rfl fun h _ => ?_
      have hsum_eq : ∑ n2 : Fin N2, (y n1 n2 : ℂ) * rt N2 (-(h * ((n2 : ℕ) : ℤ))) =
          ∑ n : Fin N2, rt N2 (-(h * ((n : ℕ) : ℤ))) * (y n1 n : ℂ) :=
        sum_congr rfl fun n2 _ => mul_comm _ _
      rw [part1, hsum_eq]
    rw [heq]
    have hy2 : (N2 : ℝ)⁻¹ * ∑ n2 : Fin N2, ‖(y n1 n2 : ℂ)‖ ^ 2 ≤ Y ^ 2 := by
      have hsum : ∑ n2 : Fin N2, ‖(y n1 n2 : ℂ)‖ ^ 2 ≤ ∑ _n2 : Fin N2, Y ^ 2 := by
        refine sum_le_sum fun n2 _ => ?_
        rw [norm_ofReal_eq_abs, sq_abs]
        exact sq_le_sq_of_abs_le (hy n1 n2)
      calc (N2 : ℝ)⁻¹ * ∑ n2 : Fin N2, ‖(y n1 n2 : ℂ)‖ ^ 2
          ≤ (N2 : ℝ)⁻¹ * ∑ _n2 : Fin N2, Y ^ 2 :=
            mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN2_pos.le)
        _ = (N2 : ℝ)⁻¹ * ((N2 : ℝ) * Y ^ 2) := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = Y ^ 2 := inv_mul_cancel_left₀ hN2_pos.ne' (Y ^ 2)
    exact le_trans hbes hy2
  calc (N1 : ℝ)⁻¹ * ∑ n1 : Fin N1, ∑ d ∈ range (J + 1),
        (if d = 0 then (1 : ℝ) else 2) * ‖part1 y n1 (-(d : ℤ))‖ ^ 2
      ≤ (N1 : ℝ)⁻¹ * ∑ _n1 : Fin N1, Y ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun n1 _ => hrow n1) (inv_nonneg.mpr hN1_pos.le)
    _ = (N1 : ℝ)⁻¹ * ((N1 : ℝ) * Y ^ 2) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = Y ^ 2 := inv_mul_cancel_left₀ hN1_pos.ne' (Y ^ 2)

private lemma diagonal_error_pointwise (N1 N2 J : ℕ) (hN1 : 2 * J + 1 ≤ N1)
    (y : Fin N1 → Fin N2 → ℝ) (b α τ : ℝ) (hb : 0 ≤ b) (hα : 0 ≤ α)
    (A : Fin N1 → ℕ → ℂ) (hA : ∀ n1, ∀ d, d ≤ J → ‖A n1 d - part1 y n1 (-(d : ℤ))‖ ≤ b)
    (G : ℕ → ℂ)
    (hG : ∀ d, d ≤ J → ‖G d - (N1 : ℂ)⁻¹ * ∑ n1 : Fin N1, rt N1 (-((d : ℤ) * ((n1 : ℕ) : ℤ))) * A n1 d‖ ≤
      α * Real.sqrt ((N1 : ℝ)⁻¹ * ∑ n1 : Fin N1, ‖A n1 d‖ ^ 2) + τ)
    (d : ℕ) (hd : d ≤ J) :
    ‖G d - coeff y (d : ℤ) (-(d : ℤ))‖ ≤
      α * Real.sqrt ((N1 : ℝ)⁻¹ * ∑ n1 : Fin N1, ‖part1 y n1 (-(d : ℤ))‖ ^ 2) + ((1 + α) * b + τ) := by
  have hN1_pos : (0 : ℝ) < (N1 : ℝ) := by
    have : 0 < N1 := by omega
    exact_mod_cast this
  have hsplit : G d - coeff y (d : ℤ) (-(d : ℤ)) =
      (G d - (N1 : ℂ)⁻¹ * ∑ n1 : Fin N1, rt N1 (-((d : ℤ) * ((n1 : ℕ) : ℤ))) * A n1 d) +
      (N1 : ℂ)⁻¹ * ∑ n1 : Fin N1,
        rt N1 (-((d : ℤ) * ((n1 : ℕ) : ℤ))) * (A n1 d - part1 y n1 (-(d : ℤ))) := by
    unfold coeff
    have hsub : ∑ n1 : Fin N1, rt N1 (-((d : ℤ) * ((n1 : ℕ) : ℤ))) * (A n1 d - part1 y n1 (-(d : ℤ))) =
        (∑ n1 : Fin N1, rt N1 (-((d : ℤ) * ((n1 : ℕ) : ℤ))) * A n1 d) -
        (∑ n1 : Fin N1, rt N1 (-((d : ℤ) * ((n1 : ℕ) : ℤ))) * part1 y n1 (-(d : ℤ))) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun n1 _ => mul_sub _ _ _
    rw [hsub]
    ring
  have hE1 : ‖(N1 : ℂ)⁻¹ * ∑ n1 : Fin N1,
      rt N1 (-((d : ℤ) * ((n1 : ℕ) : ℤ))) * (A n1 d - part1 y n1 (-(d : ℤ)))‖ ≤ b := by
    rw [norm_mul, norm_inv, norm_natCast_complex]
    have hsum : ‖∑ n1 : Fin N1,
        rt N1 (-((d : ℤ) * ((n1 : ℕ) : ℤ))) * (A n1 d - part1 y n1 (-(d : ℤ)))‖ ≤
        ∑ _n1 : Fin N1, b := by
      refine le_trans (norm_sum_le _ _) (sum_le_sum fun n1 _ => ?_)
      rw [norm_mul, norm_rt, one_mul]
      exact hA n1 d hd
    calc (N1 : ℝ)⁻¹ * ‖∑ n1 : Fin N1,
          rt N1 (-((d : ℤ) * ((n1 : ℕ) : ℤ))) * (A n1 d - part1 y n1 (-(d : ℤ)))‖
        ≤ (N1 : ℝ)⁻¹ * ∑ _n1 : Fin N1, b :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN1_pos.le)
      _ = (N1 : ℝ)⁻¹ * ((N1 : ℝ) * b) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = b := inv_mul_cancel_left₀ hN1_pos.ne' b
  have hA_l2 : Real.sqrt ((N1 : ℝ)⁻¹ * ∑ n1 : Fin N1, ‖A n1 d‖ ^ 2) ≤
      Real.sqrt ((N1 : ℝ)⁻¹ * ∑ n1 : Fin N1, ‖part1 y n1 (-(d : ℤ))‖ ^ 2) + b := by
    have hpt : ∀ n1 : Fin N1, ‖A n1 d‖ ^ 2 ≤ (‖part1 y n1 (-(d : ℤ))‖ + b) ^ 2 := by
      intro n1
      have htri : ‖A n1 d‖ ≤ ‖part1 y n1 (-(d : ℤ))‖ + b := by
        have h1 : A n1 d = part1 y n1 (-(d : ℤ)) + (A n1 d - part1 y n1 (-(d : ℤ))) := by ring
        calc ‖A n1 d‖
            = ‖part1 y n1 (-(d : ℤ)) + (A n1 d - part1 y n1 (-(d : ℤ)))‖ := by rw [← h1]
          _ ≤ ‖part1 y n1 (-(d : ℤ))‖ + ‖A n1 d - part1 y n1 (-(d : ℤ))‖ := norm_add_le _ _
          _ ≤ ‖part1 y n1 (-(d : ℤ))‖ + b := by linarith [hA n1 d hd]
      exact sq_le_sq_of_nonneg (norm_nonneg _) htri
    have hle : (N1 : ℝ)⁻¹ * ∑ n1 : Fin N1, ‖A n1 d‖ ^ 2 ≤
        ∑ n1 : Fin N1, (N1 : ℝ)⁻¹ * (‖part1 y n1 (-(d : ℤ))‖ + b) ^ 2 := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun n1 _ => hpt n1) (inv_nonneg.mpr hN1_pos.le)
    have hmink := sqrt_sum_w_add_le (univ : Finset (Fin N1)) (fun _ => (N1 : ℝ)⁻¹)
      (fun n1 => ‖part1 y n1 (-(d : ℤ))‖) (fun _ => b)
      (fun _ _ => inv_nonneg.mpr hN1_pos.le)
    have hb_eq : Real.sqrt (∑ _n1 : Fin N1, (N1 : ℝ)⁻¹ * b ^ 2) = b := by
      rw [← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        inv_mul_cancel_left₀ hN1_pos.ne', Real.sqrt_sq hb]
    have hp_eq : ∑ n1 : Fin N1, (N1 : ℝ)⁻¹ * ‖part1 y n1 (-(d : ℤ))‖ ^ 2 =
        (N1 : ℝ)⁻¹ * ∑ n1 : Fin N1, ‖part1 y n1 (-(d : ℤ))‖ ^ 2 := by
      rw [← mul_sum]
    calc Real.sqrt ((N1 : ℝ)⁻¹ * ∑ n1 : Fin N1, ‖A n1 d‖ ^ 2)
        ≤ Real.sqrt (∑ n1 : Fin N1, (N1 : ℝ)⁻¹ * (‖part1 y n1 (-(d : ℤ))‖ + b) ^ 2) :=
          Real.sqrt_le_sqrt hle
      _ ≤ Real.sqrt (∑ n1 : Fin N1, (N1 : ℝ)⁻¹ * ‖part1 y n1 (-(d : ℤ))‖ ^ 2) +
            Real.sqrt (∑ _n1 : Fin N1, (N1 : ℝ)⁻¹ * b ^ 2) := hmink
      _ = Real.sqrt ((N1 : ℝ)⁻¹ * ∑ n1 : Fin N1, ‖part1 y n1 (-(d : ℤ))‖ ^ 2) + b := by
          rw [hp_eq, hb_eq]
  have hE2 := hG d hd
  have hα_mul : α * Real.sqrt ((N1 : ℝ)⁻¹ * ∑ n1 : Fin N1, ‖A n1 d‖ ^ 2) ≤
      α * (Real.sqrt ((N1 : ℝ)⁻¹ * ∑ n1 : Fin N1, ‖part1 y n1 (-(d : ℤ))‖ ^ 2) + b) :=
    mul_le_mul_of_nonneg_left hA_l2 hα
  have hdist : α * (Real.sqrt ((N1 : ℝ)⁻¹ * ∑ n1 : Fin N1, ‖part1 y n1 (-(d : ℤ))‖ ^ 2) + b) + τ + b =
      α * Real.sqrt ((N1 : ℝ)⁻¹ * ∑ n1 : Fin N1, ‖part1 y n1 (-(d : ℤ))‖ ^ 2) + ((1 + α) * b + τ) := by
    ring
  calc ‖G d - coeff y (d : ℤ) (-(d : ℤ))‖
      ≤ ‖G d - (N1 : ℂ)⁻¹ * ∑ n1 : Fin N1, rt N1 (-((d : ℤ) * ((n1 : ℕ) : ℤ))) * A n1 d‖ +
        ‖(N1 : ℂ)⁻¹ * ∑ n1 : Fin N1,
          rt N1 (-((d : ℤ) * ((n1 : ℕ) : ℤ))) * (A n1 d - part1 y n1 (-(d : ℤ)))‖ := by
        rw [hsplit]; exact norm_add_le _ _
    _ ≤ (α * Real.sqrt ((N1 : ℝ)⁻¹ * ∑ n1 : Fin N1, ‖A n1 d‖ ^ 2) + τ) + b :=
        add_le_add hE2 hE1
    _ ≤ α * Real.sqrt ((N1 : ℝ)⁻¹ * ∑ n1 : Fin N1, ‖part1 y n1 (-(d : ℤ))‖ ^ 2) +
          ((1 + α) * b + τ) := by linarith

theorem diagonal_error (N1 N2 J : ℕ) (hN1 : 2 * J + 1 ≤ N1) (hN2 : 2 * J + 1 ≤ N2)
    (y : Fin N1 → Fin N2 → ℝ) (Y b α τ : ℝ) (hy : ∀ n1 n2, |y n1 n2| ≤ Y) (hY : 0 ≤ Y) (hb : 0 ≤ b) (hα : 0 ≤ α)
    (hτ : 0 ≤ τ)
    (bessel : ∀ f : Fin N2 → ℂ, ∑ h ∈ Icc (-(J : ℤ)) J,
      ‖(N2 : ℂ)⁻¹ * ∑ n : Fin N2, rt N2 (-(h * ((n : ℕ) : ℤ))) * f n‖ ^ 2 ≤ (N2 : ℝ)⁻¹ * ∑ n : Fin N2, ‖f n‖ ^ 2)
    (A : Fin N1 → ℕ → ℂ) (hA : ∀ n1, ∀ d, d ≤ J → ‖A n1 d - part1 y n1 (-(d : ℤ))‖ ≤ b)
    (G : ℕ → ℂ)
    (hG : ∀ d, d ≤ J → ‖G d - (N1 : ℂ)⁻¹ * ∑ n1 : Fin N1, rt N1 (-((d : ℤ) * ((n1 : ℕ) : ℤ))) * A n1 d‖ ≤
      α * Real.sqrt ((N1 : ℝ)⁻¹ * ∑ n1 : Fin N1, ‖A n1 d‖ ^ 2) + τ) :
    Real.sqrt (∑ d ∈ range (J + 1), (if d = 0 then (1 : ℝ) else 2) * ‖G d - coeff y (d : ℤ) (-(d : ℤ))‖ ^ 2) ≤
      α * Y + Real.sqrt (2 * J + 1) * ((1 + α) * b + τ) := by
  let w : ℕ → ℝ := fun d => if d = 0 then (1 : ℝ) else 2
  let p : ℕ → ℝ := fun d => Real.sqrt ((N1 : ℝ)⁻¹ * ∑ n1 : Fin N1, ‖part1 y n1 (-(d : ℤ))‖ ^ 2)
  let c : ℝ := (1 + α) * b + τ
  have hw0 : ∀ d ∈ range (J + 1), 0 ≤ w d := by
    intro d _
    dsimp only [w]
    split_ifs <;> norm_num
  have hc0 : 0 ≤ c := add_nonneg (mul_nonneg (by linarith) hb) hτ
  have hsum_le : ∑ d ∈ range (J + 1), w d * ‖G d - coeff y (d : ℤ) (-(d : ℤ))‖ ^ 2 ≤
      ∑ d ∈ range (J + 1), w d * (α * p d + c) ^ 2 := by
    refine sum_le_sum fun d hd => ?_
    have hdJ : d ≤ J := Nat.lt_succ_iff.mp (mem_range.mp hd)
    have hpt : ‖G d - coeff y (d : ℤ) (-(d : ℤ))‖ ≤ α * p d + c :=
      diagonal_error_pointwise N1 N2 J hN1 y b α τ hb hα A hA G hG d hdJ
    exact mul_le_mul_of_nonneg_left (sq_le_sq_of_nonneg (norm_nonneg _) hpt) (hw0 d hd)
  have hmink := sqrt_sum_w_add_le (range (J + 1)) w (fun d => α * p d) (fun _ => c) hw0
  have hp_sq : ∀ d : ℕ, p d ^ 2 = (N1 : ℝ)⁻¹ * ∑ n1 : Fin N1, ‖part1 y n1 (-(d : ℤ))‖ ^ 2 := by
    intro d
    exact Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N1))
      (sum_nonneg fun _ _ => sq_nonneg _))
  have hpart1 : Real.sqrt (∑ d ∈ range (J + 1), w d * (α * p d) ^ 2) ≤ α * Y := by
    have havg := diagonal_error_bessel_avg N1 N2 J hN1 hN2 y Y hy bessel
    have h1 : ∑ d ∈ range (J + 1), w d * (α * p d) ^ 2 =
        α ^ 2 * ∑ d ∈ range (J + 1), w d * ((N1 : ℝ)⁻¹ * ∑ n1 : Fin N1, ‖part1 y n1 (-(d : ℤ))‖ ^ 2) := by
      rw [mul_sum]
      refine sum_congr rfl fun d _ => ?_
      rw [mul_pow, hp_sq d]
      ring
    rw [h1, Real.sqrt_le_left (mul_nonneg hα hY)]
    calc α ^ 2 * ∑ d ∈ range (J + 1), w d * ((N1 : ℝ)⁻¹ * ∑ n1 : Fin N1, ‖part1 y n1 (-(d : ℤ))‖ ^ 2)
        ≤ α ^ 2 * Y ^ 2 := mul_le_mul_of_nonneg_left havg (sq_nonneg α)
      _ = (α * Y) ^ 2 := by ring
  have hpart2 : Real.sqrt (∑ d ∈ range (J + 1), w d * c ^ 2) = Real.sqrt (2 * (J : ℝ) + 1) * c := by
    have h2 : ∑ d ∈ range (J + 1), w d * c ^ 2 = (2 * (J : ℝ) + 1) * c ^ 2 := by
      rw [← sum_mul]
      exact congrArg (· * c ^ 2) (sum_range_mult J)
    rw [h2, Real.sqrt_mul (by positivity), Real.sqrt_sq hc0]
  calc Real.sqrt (∑ d ∈ range (J + 1), w d * ‖G d - coeff y (d : ℤ) (-(d : ℤ))‖ ^ 2)
      ≤ Real.sqrt (∑ d ∈ range (J + 1), w d * (α * p d + c) ^ 2) := Real.sqrt_le_sqrt hsum_le
    _ ≤ Real.sqrt (∑ d ∈ range (J + 1), w d * (α * p d) ^ 2) +
        Real.sqrt (∑ d ∈ range (J + 1), w d * c ^ 2) := hmink
    _ ≤ α * Y + Real.sqrt (2 * (J : ℝ) + 1) * c := add_le_add hpart1 hpart2.le

end DiagStep
