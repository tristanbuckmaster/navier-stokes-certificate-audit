import Mathlib

/-!
The finite Fourier transform in two steps with errors in both steps: the l2 error of the computed coefficients.
Used for the inner function `analysis` of `cell_bounds` (`AdjointCellAnalysis.lean`). Pure mathematics, no rounding model.
-/

namespace TwoStep

open Finset

noncomputable def rt (N : ℕ) (a : ℤ) : ℂ := Complex.exp (((2 * Real.pi * a / N : ℝ) : ℂ) * Complex.I)

noncomputable def part1 {N1 N2 : ℕ} (y : Fin N1 → Fin N2 → ℝ) (n1 : Fin N1) (k : ℤ) : ℂ :=
  (N2 : ℂ)⁻¹ * ∑ n2 : Fin N2, (y n1 n2 : ℂ) * rt N2 (-(k * ((n2 : ℕ) : ℤ)))

noncomputable def coeff {N1 N2 : ℕ} (y : Fin N1 → Fin N2 → ℝ) (h k : ℤ) : ℂ :=
  (N1 : ℂ)⁻¹ * ∑ n1 : Fin N1, rt N1 (-(h * ((n1 : ℕ) : ℤ))) * part1 y n1 k

lemma rt_zero (N : ℕ) : rt N 0 = 1 := by
  unfold rt
  simp

lemma rt_add (N : ℕ) (a b : ℤ) : rt N (a + b) = rt N a * rt N b := by
  unfold rt
  rw [← Complex.exp_add]
  congr 1
  rw [← add_mul, ← Complex.ofReal_add]
  congr 1
  push_cast
  ring

lemma rt_neg (N : ℕ) (a : ℤ) : rt N (-a) = starRingEnd ℂ (rt N a) := by
  unfold rt
  rw [← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, ← neg_mul, ← Complex.ofReal_neg]
  congr 1
  push_cast
  ring

lemma rt_mul_nat (N : ℕ) (a : ℤ) (n : ℕ) : rt N (a * (n : ℤ)) = (rt N a) ^ n := by
  induction n with
  | zero =>
    simp [rt_zero]
  | succ n ih =>
    rw [Nat.cast_succ, mul_add, mul_one, rt_add, ih, pow_succ]

lemma rt_eq_one_iff (N : ℕ) (hN : 0 < N) (a : ℤ) :
    rt N a = 1 ↔ (N : ℤ) ∣ a := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  constructor
  · intro h
    unfold rt at h
    rw [Complex.exp_eq_one_iff] at h
    rcases h with ⟨k, hk⟩
    have him := congr_arg Complex.im hk
    simp at him
    rw [div_eq_iff hN0] at him
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    have ha : (a : ℝ) = (((N : ℤ) * k : ℤ) : ℝ) := by
      apply mul_left_cancel₀ hpi
      rw [him]
      push_cast
      ring
    exact ⟨k, by exact_mod_cast ha⟩
  · rintro ⟨k, rfl⟩
    unfold rt
    rw [Complex.exp_eq_one_iff]
    refine ⟨k, ?_⟩
    have h1 : (2 * Real.pi * (((N : ℤ) * k : ℤ) : ℝ) / (N : ℝ)) = (k : ℝ) * (2 * Real.pi) := by
      rw [div_eq_iff hN0]
      push_cast
      ring
    rw [h1]
    push_cast
    ring

lemma sum_rt_eq (N : ℕ) (hN : 0 < N) (a : ℤ) :
    ∑ n : Fin N, rt N (a * ((n : ℕ) : ℤ)) = if (N : ℤ) ∣ a then (N : ℂ) else 0 := by
  have hsum : ∑ n : Fin N, rt N (a * ((n : ℕ) : ℤ)) = ∑ i ∈ range N, (rt N a) ^ i := by
    calc
      ∑ n : Fin N, rt N (a * ((n : ℕ) : ℤ))
          = ∑ n : Fin N, (rt N a) ^ (n : ℕ) :=
            Finset.sum_congr rfl fun n _ => rt_mul_nat N a n
      _ = ∑ i ∈ range N, (rt N a) ^ i := Fin.sum_univ_eq_sum_range (fun i => (rt N a) ^ i) N
  rw [hsum]
  split_ifs with hdiv
  · have h1 : rt N a = 1 := (rt_eq_one_iff N hN a).mpr hdiv
    simp [h1]
  · have hne : rt N a ≠ 1 := fun h => hdiv ((rt_eq_one_iff N hN a).mp h)
    rw [geom_sum_eq hne N]
    have hpow : (rt N a) ^ N = 1 := by
      rw [← rt_mul_nat N a N]
      exact (rt_eq_one_iff N hN (a * (N : ℤ))).mpr (dvd_mul_left (N : ℤ) a)
    rw [hpow, sub_self, zero_div]

lemma mul_conj_eq_norm_sq (z : ℂ) : z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  have him : (z * starRingEnd ℂ z).im = 0 := by
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have hre : 0 ≤ (z * starRingEnd ℂ z).re := by
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    nlinarith only [mul_self_nonneg z.re, mul_self_nonneg z.im]
  have heq : z * starRingEnd ℂ z = (((z * starRingEnd ℂ z).re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [him]
  have hnorm : ‖z‖ ^ 2 = (z * starRingEnd ℂ z).re := by
    calc
      ‖z‖ ^ 2 = ‖z‖ * ‖z‖ := sq ‖z‖
      _ = ‖z‖ * ‖star z‖ := by rw [norm_star]
      _ = ‖z * starRingEnd ℂ z‖ := by rw [starRingEnd_apply, norm_mul]
      _ = ‖(((z * starRingEnd ℂ z).re : ℝ) : ℂ)‖ := by rw [← heq]
      _ = |(z * starRingEnd ℂ z).re| := by rw [Complex.norm_real, Real.norm_eq_abs]
      _ = (z * starRingEnd ℂ z).re := abs_of_nonneg hre
  exact heq.trans (congr_arg Complex.ofReal hnorm.symm)

lemma bessel_sum (N : ℕ) (hN : 0 < N) (S : Finset ℤ)
    (hS : ∀ h1 ∈ S, ∀ h2 ∈ S, (N : ℤ) ∣ h1 - h2 → h1 = h2) (f : Fin N → ℂ) :
    ∑ h ∈ S, ‖(N : ℂ)⁻¹ * ∑ n : Fin N, rt N (-(h * ((n : ℕ) : ℤ))) * f n‖ ^ 2 ≤
      (N : ℝ)⁻¹ * ∑ n : Fin N, ‖f n‖ ^ 2 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  let c : ℤ → ℂ := fun h => (N : ℂ)⁻¹ * ∑ n : Fin N, rt N (-(h * ((n : ℕ) : ℤ))) * f n
  let g : Fin N → ℂ := fun n => ∑ h ∈ S, c h * rt N (h * ((n : ℕ) : ℤ))
  have hsum_f : ∀ h : ℤ, ∑ n : Fin N, rt N (-(h * ((n : ℕ) : ℤ))) * f n = (N : ℂ) * c h := by
    intro h
    dsimp [c]
    rw [mul_inv_cancel_left₀ hN_ne]
  have hsum_fc : ∀ h : ℤ,
      ∑ n : Fin N, rt N (h * ((n : ℕ) : ℤ)) * starRingEnd ℂ (f n) =
        (N : ℂ) * starRingEnd ℂ (c h) := by
    intro h
    have h1 := congr_arg (starRingEnd ℂ) (hsum_f h)
    rw [map_sum, map_mul, map_natCast] at h1
    refine Eq.trans ?_ h1
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_mul, ← rt_neg, neg_neg]
  have hfg : ∑ n : Fin N, f n * starRingEnd ℂ (g n) =
      (N : ℂ) * ∑ h ∈ S, c h * starRingEnd ℂ (c h) := by
    calc
      ∑ n : Fin N, f n * starRingEnd ℂ (g n)
          = ∑ n : Fin N, ∑ h ∈ S, starRingEnd ℂ (c h) * (rt N (-(h * ((n : ℕ) : ℤ))) * f n) := by
            refine Finset.sum_congr rfl fun n _ => ?_
            dsimp [g]
            rw [map_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun h _ => ?_
            rw [map_mul, ← rt_neg]
            ring
      _ = ∑ h ∈ S, starRingEnd ℂ (c h) * ∑ n : Fin N, rt N (-(h * ((n : ℕ) : ℤ))) * f n := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun h _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ h ∈ S, (N : ℂ) * (c h * starRingEnd ℂ (c h)) := by
            refine Finset.sum_congr rfl fun h _ => ?_
            rw [hsum_f h]
            ring
      _ = (N : ℂ) * ∑ h ∈ S, c h * starRingEnd ℂ (c h) := (Finset.mul_sum _ _ _).symm
  have hgf : ∑ n : Fin N, g n * starRingEnd ℂ (f n) =
      (N : ℂ) * ∑ h ∈ S, c h * starRingEnd ℂ (c h) := by
    calc
      ∑ n : Fin N, g n * starRingEnd ℂ (f n)
          = ∑ n : Fin N, ∑ h ∈ S, c h * (rt N (h * ((n : ℕ) : ℤ)) * starRingEnd ℂ (f n)) := by
            refine Finset.sum_congr rfl fun n _ => ?_
            dsimp [g]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun h _ => by ring
      _ = ∑ h ∈ S, c h * ∑ n : Fin N, rt N (h * ((n : ℕ) : ℤ)) * starRingEnd ℂ (f n) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun h _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ h ∈ S, (N : ℂ) * (c h * starRingEnd ℂ (c h)) := by
            refine Finset.sum_congr rfl fun h _ => ?_
            rw [hsum_fc h]
            ring
      _ = (N : ℂ) * ∑ h ∈ S, c h * starRingEnd ℂ (c h) := (Finset.mul_sum _ _ _).symm
  have hgg : ∑ n : Fin N, g n * starRingEnd ℂ (g n) =
      (N : ℂ) * ∑ h ∈ S, c h * starRingEnd ℂ (c h) := by
    calc
      ∑ n : Fin N, g n * starRingEnd ℂ (g n)
          = ∑ n : Fin N, ∑ h1 ∈ S, ∑ h2 ∈ S,
              (c h1 * starRingEnd ℂ (c h2)) * rt N ((h1 - h2) * ((n : ℕ) : ℤ)) := by
            refine Finset.sum_congr rfl fun n _ => ?_
            dsimp [g]
            rw [map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun h1 _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun h2 _ => ?_
            rw [map_mul, ← rt_neg, sub_mul, sub_eq_add_neg, rt_add]
            ring
      _ = ∑ h1 ∈ S, ∑ n : Fin N, ∑ h2 ∈ S,
            (c h1 * starRingEnd ℂ (c h2)) * rt N ((h1 - h2) * ((n : ℕ) : ℤ)) := Finset.sum_comm
      _ = ∑ h1 ∈ S, ∑ h2 ∈ S,
            (c h1 * starRingEnd ℂ (c h2)) * ∑ n : Fin N, rt N ((h1 - h2) * ((n : ℕ) : ℤ)) := by
            refine Finset.sum_congr rfl fun h1 _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun h2 _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ h1 ∈ S, ∑ h2 ∈ S,
            if h2 = h1 then (N : ℂ) * (c h1 * starRingEnd ℂ (c h2)) else 0 := by
            refine Finset.sum_congr rfl fun h1 hh1 => Finset.sum_congr rfl fun h2 hh2 => ?_
            rw [sum_rt_eq N hN (h1 - h2)]
            by_cases heq : h2 = h1
            · subst heq
              rw [sub_self, if_pos (dvd_zero (N : ℤ)), if_pos rfl]
              ring
            · have hndvd : ¬ (N : ℤ) ∣ h1 - h2 := fun hd => heq (hS h1 hh1 h2 hh2 hd).symm
              rw [if_neg hndvd, if_neg heq, mul_zero]
      _ = ∑ h1 ∈ S, (N : ℂ) * (c h1 * starRingEnd ℂ (c h1)) :=
            Finset.sum_congr rfl fun h1 hh1 => by simp [hh1]
      _ = (N : ℂ) * ∑ h1 ∈ S, c h1 * starRingEnd ℂ (c h1) := (Finset.mul_sum _ _ _).symm
  have hdiff : ∑ n : Fin N, (f n - g n) * starRingEnd ℂ (f n - g n) =
      (∑ n : Fin N, f n * starRingEnd ℂ (f n)) -
      (N : ℂ) * ∑ h ∈ S, c h * starRingEnd ℂ (c h) := by
    have hexp : ∀ n : Fin N, (f n - g n) * starRingEnd ℂ (f n - g n) =
        f n * starRingEnd ℂ (f n) - f n * starRingEnd ℂ (g n) -
        g n * starRingEnd ℂ (f n) + g n * starRingEnd ℂ (g n) := by
      intro n
      rw [map_sub]
      ring
    calc
      ∑ n : Fin N, (f n - g n) * starRingEnd ℂ (f n - g n)
          = ∑ n : Fin N, (f n * starRingEnd ℂ (f n) - f n * starRingEnd ℂ (g n) -
              g n * starRingEnd ℂ (f n) + g n * starRingEnd ℂ (g n)) :=
            Finset.sum_congr rfl fun n _ => hexp n
      _ = (∑ n : Fin N, f n * starRingEnd ℂ (f n)) -
            (∑ n : Fin N, f n * starRingEnd ℂ (g n)) -
            (∑ n : Fin N, g n * starRingEnd ℂ (f n)) +
            (∑ n : Fin N, g n * starRingEnd ℂ (g n)) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (∑ n : Fin N, f n * starRingEnd ℂ (f n)) -
            (N : ℂ) * ∑ h ∈ S, c h * starRingEnd ℂ (c h) := by
            rw [hfg, hgf, hgg]
            ring
  have hdiff_real : (∑ n : Fin N, ‖f n - g n‖ ^ 2 : ℝ) =
      (∑ n : Fin N, ‖f n‖ ^ 2) - (N : ℝ) * ∑ h ∈ S, ‖c h‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sub, Complex.ofReal_mul]
    simp only [Complex.ofReal_sum, ← mul_conj_eq_norm_sq]
    rw [show ((N : ℝ) : ℂ) = (N : ℂ) by push_cast; rfl]
    exact hdiff
  have hnn : 0 ≤ ∑ n : Fin N, ‖f n - g n‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hle : (N : ℝ) * ∑ h ∈ S, ‖c h‖ ^ 2 ≤ ∑ n : Fin N, ‖f n‖ ^ 2 := by linarith
  calc
    ∑ h ∈ S, ‖c h‖ ^ 2 = (N : ℝ)⁻¹ * ((N : ℝ) * ∑ h ∈ S, ‖c h‖ ^ 2) := by
      rw [inv_mul_cancel_left₀ (ne_of_gt hN_pos)]
    _ ≤ (N : ℝ)⁻¹ * ∑ n : Fin N, ‖f n‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hN_pos.le)

lemma icc_dvd_eq (N J : ℕ) (hN : 2 * J + 1 ≤ N)
    {h1 h2 : ℤ} (hh1 : h1 ∈ Icc (-(J : ℤ)) J) (hh2 : h2 ∈ Icc (-(J : ℤ)) J)
    (hdvd : (N : ℤ) ∣ h1 - h2) : h1 = h2 := by
  rw [mem_Icc] at hh1 hh2
  rcases hdvd with ⟨k, hk⟩
  have hlo : -(2 * (J : ℤ)) ≤ h1 - h2 := by omega
  have hhi : h1 - h2 ≤ 2 * (J : ℤ) := by omega
  have hN' : 2 * (J : ℤ) + 1 ≤ (N : ℤ) := by omega
  have hk_lt : k < 1 := by nlinarith
  have hk_gt : -1 < k := by nlinarith
  have hk0 : k = 0 := by omega
  rw [hk0, mul_zero] at hk
  exact sub_eq_zero.mp hk

lemma bessel_icc (N J : ℕ) (hN : 2 * J + 1 ≤ N) (f : Fin N → ℂ) :
    ∑ h ∈ Icc (-(J : ℤ)) J, ‖(N : ℂ)⁻¹ * ∑ n : Fin N, rt N (-(h * ((n : ℕ) : ℤ))) * f n‖ ^ 2 ≤
      (N : ℝ)⁻¹ * ∑ n : Fin N, ‖f n‖ ^ 2 :=
  bessel_sum N (by omega) (Icc (-(J : ℤ)) J)
    (fun _ hh1 _ hh2 hdvd => icc_dvd_eq N J hN hh1 hh2 hdvd) f

lemma weighted_l2_add_le {ι : Type} (s : Finset ι) (w a b : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    Real.sqrt (∑ i ∈ s, w i * (a i + b i) ^ 2) ≤
      Real.sqrt (∑ i ∈ s, w i * a i ^ 2) + Real.sqrt (∑ i ∈ s, w i * b i ^ 2) := by
  have hA : 0 ≤ ∑ i ∈ s, w i * a i ^ 2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have hB : 0 ≤ ∑ i ∈ s, w i * b i ^ 2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have hcross_nn : 0 ≤ ∑ i ∈ s, w i * a i * b i :=
    Finset.sum_nonneg fun i hi => mul_nonneg (mul_nonneg (hw i hi) (ha i hi)) (hb i hi)
  have hcs : (∑ i ∈ s, w i * a i * b i) ^ 2 ≤
      (∑ i ∈ s, w i * a i ^ 2) * (∑ i ∈ s, w i * b i ^ 2) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq s
      (fun i => Real.sqrt (w i) * a i) (fun i => Real.sqrt (w i) * b i)
    have heq1 : ∑ i ∈ s, (Real.sqrt (w i) * a i) * (Real.sqrt (w i) * b i) =
        ∑ i ∈ s, w i * a i * b i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      calc
        Real.sqrt (w i) * a i * (Real.sqrt (w i) * b i)
            = (Real.sqrt (w i) * Real.sqrt (w i)) * (a i * b i) := by ring
        _ = w i * a i * b i := by rw [Real.mul_self_sqrt (hw i hi)]; ring
    have heq2 : ∑ i ∈ s, (Real.sqrt (w i) * a i) ^ 2 = ∑ i ∈ s, w i * a i ^ 2 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [mul_pow, Real.sq_sqrt (hw i hi)]
    have heq3 : ∑ i ∈ s, (Real.sqrt (w i) * b i) ^ 2 = ∑ i ∈ s, w i * b i ^ 2 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [mul_pow, Real.sq_sqrt (hw i hi)]
    rw [heq1, heq2, heq3] at h1
    exact h1
  have hcross : ∑ i ∈ s, w i * a i * b i ≤
      Real.sqrt (∑ i ∈ s, w i * a i ^ 2) * Real.sqrt (∑ i ∈ s, w i * b i ^ 2) := by
    rw [← Real.sqrt_mul hA]
    calc
      ∑ i ∈ s, w i * a i * b i = Real.sqrt ((∑ i ∈ s, w i * a i * b i) ^ 2) :=
        (Real.sqrt_sq hcross_nn).symm
      _ ≤ Real.sqrt ((∑ i ∈ s, w i * a i ^ 2) * (∑ i ∈ s, w i * b i ^ 2)) :=
        Real.sqrt_le_sqrt hcs
  have hexp : ∑ i ∈ s, w i * (a i + b i) ^ 2 =
      (∑ i ∈ s, w i * a i ^ 2) + 2 * (∑ i ∈ s, w i * a i * b i) + (∑ i ∈ s, w i * b i ^ 2) := by
    calc
      ∑ i ∈ s, w i * (a i + b i) ^ 2
          = ∑ i ∈ s, (w i * a i ^ 2 + 2 * (w i * a i * b i) + w i * b i ^ 2) :=
            Finset.sum_congr rfl fun i _ => by ring
      _ = (∑ i ∈ s, w i * a i ^ 2) + 2 * (∑ i ∈ s, w i * a i * b i) +
            (∑ i ∈ s, w i * b i ^ 2) := by
            simp only [Finset.sum_add_distrib, Finset.mul_sum]
  have hsq_rhs :
      (Real.sqrt (∑ i ∈ s, w i * a i ^ 2) + Real.sqrt (∑ i ∈ s, w i * b i ^ 2)) ^ 2 =
      (∑ i ∈ s, w i * a i ^ 2) +
        2 * (Real.sqrt (∑ i ∈ s, w i * a i ^ 2) * Real.sqrt (∑ i ∈ s, w i * b i ^ 2)) +
        (∑ i ∈ s, w i * b i ^ 2) := by
    calc
      (Real.sqrt (∑ i ∈ s, w i * a i ^ 2) + Real.sqrt (∑ i ∈ s, w i * b i ^ 2)) ^ 2
          = (Real.sqrt (∑ i ∈ s, w i * a i ^ 2)) ^ 2 +
              2 * (Real.sqrt (∑ i ∈ s, w i * a i ^ 2) * Real.sqrt (∑ i ∈ s, w i * b i ^ 2)) +
              (Real.sqrt (∑ i ∈ s, w i * b i ^ 2)) ^ 2 := by ring
      _ = (∑ i ∈ s, w i * a i ^ 2) +
            2 * (Real.sqrt (∑ i ∈ s, w i * a i ^ 2) * Real.sqrt (∑ i ∈ s, w i * b i ^ 2)) +
            (∑ i ∈ s, w i * b i ^ 2) := by
            rw [Real.sq_sqrt hA, Real.sq_sqrt hB]
  have hrhs_nn : 0 ≤ Real.sqrt (∑ i ∈ s, w i * a i ^ 2) + Real.sqrt (∑ i ∈ s, w i * b i ^ 2) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  calc
    Real.sqrt (∑ i ∈ s, w i * (a i + b i) ^ 2)
        ≤ Real.sqrt ((Real.sqrt (∑ i ∈ s, w i * a i ^ 2) +
            Real.sqrt (∑ i ∈ s, w i * b i ^ 2)) ^ 2) := by
          apply Real.sqrt_le_sqrt
          linarith
    _ = Real.sqrt (∑ i ∈ s, w i * a i ^ 2) + Real.sqrt (∑ i ∈ s, w i * b i ^ 2) :=
          Real.sqrt_sq hrhs_nn

lemma double_weighted_l2_add_le {ι₁ ι₂ : Type} (s₁ : Finset ι₁) (s₂ : Finset ι₂)
    (w a b : ι₁ → ι₂ → ℝ)
    (hw : ∀ i ∈ s₁, ∀ j ∈ s₂, 0 ≤ w i j)
    (ha : ∀ i ∈ s₁, ∀ j ∈ s₂, 0 ≤ a i j)
    (hb : ∀ i ∈ s₁, ∀ j ∈ s₂, 0 ≤ b i j) :
    Real.sqrt (∑ i ∈ s₁, ∑ j ∈ s₂, w i j * (a i j + b i j) ^ 2) ≤
      Real.sqrt (∑ i ∈ s₁, ∑ j ∈ s₂, w i j * a i j ^ 2) +
      Real.sqrt (∑ i ∈ s₁, ∑ j ∈ s₂, w i j * b i j ^ 2) := by
  have h := weighted_l2_add_le (s₁ ×ˢ s₂)
    (fun p => w p.1 p.2) (fun p => a p.1 p.2) (fun p => b p.1 p.2)
    (fun p hp => hw p.1 (mem_product.mp hp).1 p.2 (mem_product.mp hp).2)
    (fun p hp => ha p.1 (mem_product.mp hp).1 p.2 (mem_product.mp hp).2)
    (fun p hp => hb p.1 (mem_product.mp hp).1 p.2 (mem_product.mp hp).2)
  rw [Finset.sum_product, Finset.sum_product, Finset.sum_product] at h
  exact h

lemma icc_neg_succ (J : ℕ) :
    Icc (-((J + 1 : ℕ) : ℤ)) ((J + 1 : ℕ) : ℤ) =
      insert (-((J + 1 : ℕ) : ℤ)) (insert ((J + 1 : ℕ) : ℤ) (Icc (-(J : ℤ)) (J : ℤ))) := by
  ext x
  simp only [mem_Icc, mem_insert]
  omega

lemma sum_icc_neg (J : ℕ) (f : ℤ → ℝ) :
    ∑ h ∈ Icc (-(J : ℤ)) (J : ℤ), f (-h) = ∑ h ∈ Icc (-(J : ℤ)) (J : ℤ), f h := by
  induction J with
  | zero => simp
  | succ J ih =>
    have h1 : ((J + 1 : ℕ) : ℤ) ∉ Icc (-(J : ℤ)) (J : ℤ) := by simp only [mem_Icc]; omega
    have h2 : -((J + 1 : ℕ) : ℤ) ∉ insert ((J + 1 : ℕ) : ℤ) (Icc (-(J : ℤ)) (J : ℤ)) := by
      simp only [mem_insert, mem_Icc]; omega
    rw [icc_neg_succ, Finset.sum_insert h2, Finset.sum_insert h1,
      Finset.sum_insert h2, Finset.sum_insert h1, neg_neg, ih]
    ring

lemma sum_weights (J : ℕ) :
    ∑ k ∈ range (J + 1), (if k = 0 then (1 : ℝ) else 2) = 2 * J + 1 := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, ih, if_neg (Nat.succ_ne_zero J)]
    push_cast
    ring

lemma sum_icc_even (J : ℕ) (g : ℤ → ℝ) (hg : ∀ k : ℤ, g (-k) = g k) :
    ∑ k ∈ Icc (-(J : ℤ)) (J : ℤ), g k =
      ∑ k ∈ range (J + 1), (if k = 0 then (1 : ℝ) else 2) * g (k : ℤ) := by
  induction J with
  | zero => simp
  | succ J ih =>
    have h1 : ((J + 1 : ℕ) : ℤ) ∉ Icc (-(J : ℤ)) (J : ℤ) := by simp only [mem_Icc]; omega
    have h2 : -((J + 1 : ℕ) : ℤ) ∉ insert ((J + 1 : ℕ) : ℤ) (Icc (-(J : ℤ)) (J : ℤ)) := by
      simp only [mem_insert, mem_Icc]; omega
    rw [icc_neg_succ, Finset.sum_insert h2, Finset.sum_insert h1, ih, hg ((J + 1 : ℕ) : ℤ),
      Finset.sum_range_succ (fun k : ℕ => (if k = 0 then (1 : ℝ) else 2) * g (k : ℤ)) (J + 1),
      if_neg (Nat.succ_ne_zero J)]
    ring

end TwoStep
