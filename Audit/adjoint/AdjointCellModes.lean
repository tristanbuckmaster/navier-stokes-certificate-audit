import Mathlib

/-!
`modes_le`: the Fourier coefficients of real samples bounded by `D`, over the keys of a half plane with multiplicity,
have a squared norm of at most `D^2`. `form_le`: the constant of the columns ROUNDING and SHARP_ROUNDING of
`cell_bounds` (the program has 12; here 9). Pure mathematics, no rounding model.
-/

namespace ModeBounds

open Finset

noncomputable def rt (N : ℕ) (a : ℤ) : ℂ := Complex.exp (((2 * Real.pi * a / N : ℝ) : ℂ) * Complex.I)

noncomputable def coeff {N1 N2 : ℕ} (y : Fin N1 → Fin N2 → ℝ) (h k : ℤ) : ℂ :=
  (N1 : ℂ)⁻¹ * ∑ n1 : Fin N1, rt N1 (-(h * ((n1 : ℕ) : ℤ))) *
    ((N2 : ℂ)⁻¹ * ∑ n2 : Fin N2, (y n1 n2 : ℂ) * rt N2 (-(k * ((n2 : ℕ) : ℤ))))

private lemma norm_sq_eq_normSq (z : ℂ) : ‖z‖ ^ 2 = Complex.normSq z := by
  have h := congrArg norm (Complex.mul_conj z)
  rw [norm_mul, starRingEnd_apply, norm_star, ← sq] at h
  simpa [Real.norm_eq_abs, abs_of_nonneg (Complex.normSq_nonneg z)] using h

private lemma norm_sq_eq_re_mul_conj (z : ℂ) : ‖z‖ ^ 2 = (z * starRingEnd ℂ z).re := by
  rw [norm_sq_eq_normSq, Complex.mul_conj, Complex.ofReal_re]

private lemma norm_sq_eq_re_sq_add_im_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [norm_sq_eq_normSq, Complex.normSq_apply]
  ring

private lemma re_sum {α : Type} (s : Finset α) (f : α → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma rt_zero (N : ℕ) : rt N 0 = 1 := by
  simp [rt]

private lemma rt_add (N : ℕ) (a b : ℤ) : rt N (a + b) = rt N a * rt N b := by
  simp only [rt, ← Complex.exp_add]
  congr 1
  push_cast
  simp only [div_eq_mul_inv]
  ring

private lemma conj_rt (N : ℕ) (a : ℤ) : starRingEnd ℂ (rt N a) = rt N (-a) := by
  simp only [rt, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  simp only [div_eq_mul_inv]
  ring

private lemma rt_mul_nat (N : ℕ) (a : ℤ) (n : ℕ) : rt N (a * (n : ℤ)) = (rt N a) ^ n := by
  induction n with
  | zero => simp [rt_zero]
  | succ k ih =>
    rw [Nat.cast_succ, mul_add, mul_one, rt_add, ih, pow_succ]

private lemma rt_eq_one_iff (N : ℕ) (hN : 0 < N) (a : ℤ) : rt N a = 1 ↔ (N : ℤ) ∣ a := by
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  rw [rt, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨m, hm⟩
    have him := congrArg Complex.im hm
    simp at him
    have hdiv : 2 * Real.pi * (a : ℝ) = (2 * Real.pi * (m : ℝ)) * (N : ℝ) := by
      rw [← div_eq_iff hNR, him]
      ring
    have hmul : (2 * Real.pi) * (a : ℝ) = (2 * Real.pi) * ((N : ℝ) * (m : ℝ)) := by
      rw [hdiv]
      ring
    have ha : (a : ℝ) = (N : ℝ) * (m : ℝ) :=
      mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) hmul
    refine ⟨m, ?_⟩
    apply Int.cast_injective (α := ℝ)
    push_cast
    exact ha
  · rintro ⟨m, rfl⟩
    refine ⟨m, ?_⟩
    push_cast
    have hcancel : 2 * (Real.pi : ℂ) * ((N : ℂ) * (m : ℂ)) / (N : ℂ) =
        2 * (Real.pi : ℂ) * (m : ℂ) := by
      rw [div_eq_iff hNC]
      ring
    rw [hcancel]
    ring

private lemma sum_rt (N : ℕ) (hN : 0 < N) (a : ℤ) :
    ∑ n : Fin N, rt N (a * ((n : ℕ) : ℤ)) = if (N : ℤ) ∣ a then (N : ℂ) else 0 := by
  have hsum : ∑ n : Fin N, rt N (a * ((n : ℕ) : ℤ)) = ∑ n ∈ Finset.range N, (rt N a) ^ n := by
    rw [Fin.sum_univ_eq_sum_range (fun n : ℕ => rt N (a * (n : ℤ))) N]
    exact Finset.sum_congr rfl fun n _ => rt_mul_nat N a n
  rw [hsum]
  by_cases hd : (N : ℤ) ∣ a
  · simp only [if_pos hd]
    have h1 : rt N a = 1 := (rt_eq_one_iff N hN a).2 hd
    simp [h1]
  · simp only [if_neg hd]
    have hne : rt N a ≠ 1 := fun h => hd ((rt_eq_one_iff N hN a).1 h)
    rw [geom_sum_eq hne]
    have hpow : (rt N a) ^ N = 1 := by
      rw [← rt_mul_nat]
      exact (rt_eq_one_iff N hN (a * (N : ℤ))).2 (dvd_mul_left (N : ℤ) a)
    rw [hpow, sub_self, zero_div]

private lemma bessel_1d (N : ℕ) (hN : 0 < N) (S : Finset ℤ)
    (hS : ∀ h ∈ S, ∀ k ∈ S, (N : ℤ) ∣ (h - k) → h = k)
    (f : Fin N → ℂ) :
    ∑ h ∈ S, ‖(N : ℂ)⁻¹ * ∑ n : Fin N, rt N (-(h * ((n : ℕ) : ℤ))) * f n‖ ^ 2 ≤
      (N : ℝ)⁻¹ * ∑ n : Fin N, ‖f n‖ ^ 2 := by
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let c : ℤ → ℂ := fun h => (N : ℂ)⁻¹ * ∑ n : Fin N, rt N (-(h * ((n : ℕ) : ℤ))) * f n
  let g : Fin N → ℂ := fun n => ∑ h ∈ S, c h * rt N (h * ((n : ℕ) : ℤ))
  have hterm2 : ∑ n : Fin N, f n * starRingEnd ℂ (g n) =
      (N : ℂ) * ∑ h ∈ S, c h * starRingEnd ℂ (c h) := by
    have hstep : ∀ n : Fin N, f n * starRingEnd ℂ (g n) =
        ∑ h ∈ S, starRingEnd ℂ (c h) * (rt N (-(h * ((n : ℕ) : ℤ))) * f n) := by
      intro n
      simp only [g, map_sum, map_mul, conj_rt, Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      ring
    calc ∑ n : Fin N, f n * starRingEnd ℂ (g n)
        = ∑ n : Fin N, ∑ h ∈ S, starRingEnd ℂ (c h) * (rt N (-(h * ((n : ℕ) : ℤ))) * f n) :=
          Finset.sum_congr rfl fun n _ => hstep n
      _ = ∑ h ∈ S, ∑ n : Fin N, starRingEnd ℂ (c h) * (rt N (-(h * ((n : ℕ) : ℤ))) * f n) :=
          Finset.sum_comm
      _ = ∑ h ∈ S, starRingEnd ℂ (c h) * ((N : ℂ) * c h) := by
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [← Finset.mul_sum]
          congr 1
          simp only [c, mul_inv_cancel_left₀ hNC]
      _ = (N : ℂ) * ∑ h ∈ S, c h * starRingEnd ℂ (c h) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun h _ => ?_
          ring
  have hterm3 : ∑ n : Fin N, g n * starRingEnd ℂ (f n) =
      (N : ℂ) * ∑ h ∈ S, c h * starRingEnd ℂ (c h) := by
    have hconj : ∑ n : Fin N, g n * starRingEnd ℂ (f n) =
        starRingEnd ℂ (∑ n : Fin N, f n * starRingEnd ℂ (g n)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [map_mul, starRingEnd_apply, star_star]
      rw [mul_comm]
    rw [hconj, hterm2, map_mul, map_natCast, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [map_mul, starRingEnd_apply, star_star]
    rw [mul_comm]
  have hterm4 : ∑ n : Fin N, g n * starRingEnd ℂ (g n) =
      (N : ℂ) * ∑ h ∈ S, c h * starRingEnd ℂ (c h) := by
    have hstep : ∀ n : Fin N, g n * starRingEnd ℂ (g n) =
        ∑ h ∈ S, ∑ k ∈ S, c h * starRingEnd ℂ (c k) * rt N ((h - k) * ((n : ℕ) : ℤ)) := by
      intro n
      simp only [g, map_sum, map_mul, conj_rt]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hrt : rt N (h * ((n : ℕ) : ℤ)) * rt N (-(k * ((n : ℕ) : ℤ))) =
          rt N ((h - k) * ((n : ℕ) : ℤ)) := by
        rw [← rt_add]
        congr 1
        ring
      calc c h * rt N (h * ((n : ℕ) : ℤ)) * (starRingEnd ℂ (c k) * rt N (-(k * ((n : ℕ) : ℤ))))
          = c h * starRingEnd ℂ (c k) *
              (rt N (h * ((n : ℕ) : ℤ)) * rt N (-(k * ((n : ℕ) : ℤ)))) := by ring
        _ = c h * starRingEnd ℂ (c k) * rt N ((h - k) * ((n : ℕ) : ℤ)) := by rw [hrt]
    calc ∑ n : Fin N, g n * starRingEnd ℂ (g n)
        = ∑ n : Fin N, ∑ h ∈ S, ∑ k ∈ S,
            c h * starRingEnd ℂ (c k) * rt N ((h - k) * ((n : ℕ) : ℤ)) :=
          Finset.sum_congr rfl fun n _ => hstep n
      _ = ∑ h ∈ S, ∑ n : Fin N, ∑ k ∈ S,
            c h * starRingEnd ℂ (c k) * rt N ((h - k) * ((n : ℕ) : ℤ)) := Finset.sum_comm
      _ = ∑ h ∈ S, ∑ k ∈ S, ∑ n : Fin N,
            c h * starRingEnd ℂ (c k) * rt N ((h - k) * ((n : ℕ) : ℤ)) :=
          Finset.sum_congr rfl fun h _ => Finset.sum_comm
      _ = ∑ h ∈ S, ∑ k ∈ S,
            c h * starRingEnd ℂ (c k) * (if (N : ℤ) ∣ (h - k) then (N : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.mul_sum, sum_rt N hN (h - k)]
      _ = ∑ h ∈ S, (N : ℂ) * (c h * starRingEnd ℂ (c h)) := by
          refine Finset.sum_congr rfl fun h hh => ?_
          have hinner : ∑ k ∈ S, c h * starRingEnd ℂ (c k) *
              (if (N : ℤ) ∣ (h - k) then (N : ℂ) else 0) =
              ∑ k ∈ S, if k = h then (N : ℂ) * (c h * starRingEnd ℂ (c h)) else 0 := by
            refine Finset.sum_congr rfl fun k hk => ?_
            by_cases hkh : k = h
            · subst hkh
              simp only [sub_self, dvd_zero, if_true]
              ring
            · have hnd : ¬ ((N : ℤ) ∣ (h - k)) := fun hd => hkh (hS h hh k hk hd).symm
              simp [hnd, hkh]
          rw [hinner]
          simp [hh]
      _ = (N : ℂ) * ∑ h ∈ S, c h * starRingEnd ℂ (c h) := by rw [← Finset.mul_sum]
  have hexp : ∑ n : Fin N, (f n - g n) * starRingEnd ℂ (f n - g n) =
      (∑ n : Fin N, f n * starRingEnd ℂ (f n)) -
      (N : ℂ) * ∑ h ∈ S, c h * starRingEnd ℂ (c h) := by
    have hsplit : ∑ n : Fin N, (f n - g n) * starRingEnd ℂ (f n - g n) =
        (∑ n : Fin N, f n * starRingEnd ℂ (f n)) -
        (∑ n : Fin N, f n * starRingEnd ℂ (g n)) -
        (∑ n : Fin N, g n * starRingEnd ℂ (f n)) +
        (∑ n : Fin N, g n * starRingEnd ℂ (g n)) := by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [map_sub]
      ring
    rw [hsplit, hterm2, hterm3, hterm4]
    ring
  have hre := congrArg Complex.re hexp
  have hlhs : (∑ n : Fin N, (f n - g n) * starRingEnd ℂ (f n - g n)).re =
      ∑ n : Fin N, ‖f n - g n‖ ^ 2 := by
    rw [re_sum]
    exact Finset.sum_congr rfl fun n _ => (norm_sq_eq_re_mul_conj _).symm
  have hrhs1 : (∑ n : Fin N, f n * starRingEnd ℂ (f n)).re = ∑ n : Fin N, ‖f n‖ ^ 2 := by
    rw [re_sum]
    exact Finset.sum_congr rfl fun n _ => (norm_sq_eq_re_mul_conj _).symm
  have hrhs2 : ((N : ℂ) * ∑ h ∈ S, c h * starRingEnd ℂ (c h)).re =
      (N : ℝ) * ∑ h ∈ S, ‖c h‖ ^ 2 := by
    simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, re_sum]
    congr 1
    exact Finset.sum_congr rfl fun h _ => (norm_sq_eq_re_mul_conj _).symm
  rw [hlhs, Complex.sub_re, hrhs1, hrhs2] at hre
  have hnn : 0 ≤ ∑ n : Fin N, ‖f n - g n‖ ^ 2 := Finset.sum_nonneg fun n _ => sq_nonneg _
  have hle : (N : ℝ) * ∑ h ∈ S, ‖c h‖ ^ 2 ≤ ∑ n : Fin N, ‖f n‖ ^ 2 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hNR.le)
  rw [inv_mul_cancel_left₀ (ne_of_gt hNR)] at hmul
  exact hmul

private lemma icc_incongruent (N J : ℕ) (hN : 2 * J + 1 ≤ N) :
    ∀ h ∈ Finset.Icc (-(J : ℤ)) (J : ℤ), ∀ k ∈ Finset.Icc (-(J : ℤ)) (J : ℤ),
      (N : ℤ) ∣ (h - k) → h = k := by
  intro h hh k hk hd
  rw [Finset.mem_Icc] at hh hk
  rcases hd with ⟨m, hm⟩
  have hN0 : (0 : ℤ) ≤ N := Nat.cast_nonneg N
  have hm0 : m = 0 := by
    by_cases hpos : 0 < m
    · have h1 : (1 : ℤ) ≤ m := by omega
      have h2 : (N : ℤ) ≤ (N : ℤ) * m := by nlinarith
      omega
    · by_cases hneg : m < 0
      · have h1 : m ≤ -1 := by omega
        have h2 : (N : ℤ) * m ≤ -(N : ℤ) := by nlinarith
        omega
      · omega
  subst hm0
  omega

private lemma box_bessel (N1 N2 J1 J2 : ℕ) (hN1 : 2 * J1 + 1 ≤ N1) (hN2 : 2 * J2 + 1 ≤ N2)
    (d : Fin N1 → Fin N2 → ℝ) (D : ℝ) (hD : ∀ n1 n2, |d n1 n2| ≤ D) :
    ∑ h ∈ Finset.Icc (-(J1 : ℤ)) (J1 : ℤ) ×ˢ Finset.Icc (-(J2 : ℤ)) (J2 : ℤ),
      ‖coeff d h.1 h.2‖ ^ 2 ≤ D ^ 2 := by
  have hN1_pos : 0 < N1 := by omega
  have hN2_pos : 0 < N2 := by omega
  have hN1R : (N1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN1_pos)
  have hN2R : (N2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN2_pos)
  let B1 : Finset ℤ := Finset.Icc (-(J1 : ℤ)) (J1 : ℤ)
  let B2 : Finset ℤ := Finset.Icc (-(J2 : ℤ)) (J2 : ℤ)
  let g : ℤ → Fin N1 → ℂ := fun k n1 =>
    (N2 : ℂ)⁻¹ * ∑ n2 : Fin N2, (d n1 n2 : ℂ) * rt N2 (-(k * ((n2 : ℕ) : ℤ)))
  have h1 : ∀ k ∈ B2, ∑ h ∈ B1, ‖coeff d h k‖ ^ 2 ≤
      (N1 : ℝ)⁻¹ * ∑ n1 : Fin N1, ‖g k n1‖ ^ 2 := fun k _ =>
    bessel_1d N1 hN1_pos B1 (icc_incongruent N1 J1 hN1) (g k)
  have h2 : ∀ n1 : Fin N1, ∑ k ∈ B2, ‖g k n1‖ ^ 2 ≤
      (N2 : ℝ)⁻¹ * ∑ n2 : Fin N2, ‖(d n1 n2 : ℂ)‖ ^ 2 := by
    intro n1
    have hcomm : ∀ k : ℤ, g k n1 =
        (N2 : ℂ)⁻¹ * ∑ n2 : Fin N2, rt N2 (-(k * ((n2 : ℕ) : ℤ))) * (d n1 n2 : ℂ) := by
      intro k
      dsimp only [g]
      congr 1
      exact Finset.sum_congr rfl fun n2 _ => mul_comm _ _
    calc ∑ k ∈ B2, ‖g k n1‖ ^ 2
        = ∑ k ∈ B2, ‖(N2 : ℂ)⁻¹ * ∑ n2 : Fin N2,
            rt N2 (-(k * ((n2 : ℕ) : ℤ))) * (d n1 n2 : ℂ)‖ ^ 2 :=
          Finset.sum_congr rfl fun k _ => by rw [hcomm k]
      _ ≤ (N2 : ℝ)⁻¹ * ∑ n2 : Fin N2, ‖(d n1 n2 : ℂ)‖ ^ 2 :=
          bessel_1d N2 hN2_pos B2 (icc_incongruent N2 J2 hN2) (fun n2 => (d n1 n2 : ℂ))
  have hd_sq : ∀ n1 n2, ‖(d n1 n2 : ℂ)‖ ^ 2 ≤ D ^ 2 := by
    intro n1 n2
    have hnorm : ‖(d n1 n2 : ℂ)‖ = |d n1 n2| := by simp [Real.norm_eq_abs]
    rw [hnorm, sq, sq]
    exact mul_le_mul (hD n1 n2) (hD n1 n2) (abs_nonneg _) (le_trans (abs_nonneg _) (hD n1 n2))
  have hinner : ∀ n1 : Fin N1, (N2 : ℝ)⁻¹ * ∑ n2 : Fin N2, ‖(d n1 n2 : ℂ)‖ ^ 2 ≤ D ^ 2 := by
    intro n1
    calc (N2 : ℝ)⁻¹ * ∑ n2 : Fin N2, ‖(d n1 n2 : ℂ)‖ ^ 2
        ≤ (N2 : ℝ)⁻¹ * ∑ _n2 : Fin N2, D ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n2 _ => hd_sq n1 n2)
            (inv_nonneg.mpr (Nat.cast_nonneg N2))
      _ = (N2 : ℝ)⁻¹ * ((N2 : ℝ) * D ^ 2) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = D ^ 2 := inv_mul_cancel_left₀ hN2R (D ^ 2)
  calc ∑ p ∈ B1 ×ˢ B2, ‖coeff d p.1 p.2‖ ^ 2
      = ∑ h ∈ B1, ∑ k ∈ B2, ‖coeff d h k‖ ^ 2 := by rw [Finset.sum_product]
    _ = ∑ k ∈ B2, ∑ h ∈ B1, ‖coeff d h k‖ ^ 2 := Finset.sum_comm
    _ ≤ ∑ k ∈ B2, (N1 : ℝ)⁻¹ * ∑ n1 : Fin N1, ‖g k n1‖ ^ 2 := Finset.sum_le_sum h1
    _ = (N1 : ℝ)⁻¹ * ∑ k ∈ B2, ∑ n1 : Fin N1, ‖g k n1‖ ^ 2 := by rw [← Finset.mul_sum]
    _ = (N1 : ℝ)⁻¹ * ∑ n1 : Fin N1, ∑ k ∈ B2, ‖g k n1‖ ^ 2 := by rw [Finset.sum_comm]
    _ ≤ (N1 : ℝ)⁻¹ * ∑ n1 : Fin N1, ((N2 : ℝ)⁻¹ * ∑ n2 : Fin N2, ‖(d n1 n2 : ℂ)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n1 _ => h2 n1)
          (inv_nonneg.mpr (Nat.cast_nonneg N1))
    _ ≤ (N1 : ℝ)⁻¹ * ∑ _n1 : Fin N1, D ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n1 _ => hinner n1)
          (inv_nonneg.mpr (Nat.cast_nonneg N1))
    _ = (N1 : ℝ)⁻¹ * ((N1 : ℝ) * D ^ 2) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ = D ^ 2 := inv_mul_cancel_left₀ hN1R (D ^ 2)

private lemma coeff_neg {N1 N2 : ℕ} (y : Fin N1 → Fin N2 → ℝ) (h k : ℤ) :
    coeff y (-h) (-k) = starRingEnd ℂ (coeff y h k) := by
  simp only [coeff, map_mul, map_inv₀, map_natCast, map_sum, Complex.conj_ofReal, conj_rt]
  congr 1
  refine Finset.sum_congr rfl fun n1 _ => ?_
  have h1 : -((-h) * ((n1 : ℕ) : ℤ)) = -(-(h * ((n1 : ℕ) : ℤ))) := by ring
  rw [h1]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun n2 _ => ?_
  have h2 : -((-k) * ((n2 : ℕ) : ℤ)) = -(-(k * ((n2 : ℕ) : ℤ))) := by ring
  rw [h2]

private lemma norm_coeff_neg {N1 N2 : ℕ} (y : Fin N1 → Fin N2 → ℝ) (h k : ℤ) :
    ‖coeff y (-h) (-k)‖ = ‖coeff y h k‖ := by
  rw [coeff_neg, starRingEnd_apply, norm_star]

theorem modes_le (N1 N2 J1 J2 : ℕ) (hN1 : 2 * J1 + 1 ≤ N1) (hN2 : 2 * J2 + 1 ≤ N2)
    (d : Fin N1 → Fin N2 → ℝ) (D : ℝ) (hD : ∀ n1 n2, |d n1 n2| ≤ D) (keys : Finset (ℤ × ℤ))
    (box : ∀ h ∈ keys, |h.1| ≤ (J1 : ℤ) ∧ |h.2| ≤ (J2 : ℤ))
    (half : ∀ h ∈ keys, 0 < h.1 + h.2 ∨ (h.1 + h.2 = 0 ∧ 0 ≤ h.1)) :
    ∑ h ∈ keys, (if h = 0 then (1 : ℝ) else 2) * ‖coeff d h.1 h.2‖ ^ 2 ≤ D ^ 2 := by
  let B1 : Finset ℤ := Finset.Icc (-(J1 : ℤ)) (J1 : ℤ)
  let B2 : Finset ℤ := Finset.Icc (-(J2 : ℤ)) (J2 : ℤ)
  let neg_keys₀ : Finset (ℤ × ℤ) := (keys.erase 0).image (fun h : ℤ × ℤ => -h)
  have hdisj : Disjoint keys neg_keys₀ := by
    refine Finset.disjoint_left.mpr fun p hp hpn => ?_
    rw [Finset.mem_image] at hpn
    rcases hpn with ⟨q, hq, rfl⟩
    have hq0 : q ≠ 0 := (Finset.mem_erase.mp hq).1
    have hqk : q ∈ keys := (Finset.mem_erase.mp hq).2
    have hp_half := half (-q) hp
    have hq_half := half q hqk
    simp only [Prod.fst_neg, Prod.snd_neg] at hp_half
    have hq1 : q.1 = 0 := by
      rcases hp_half with hp1 | ⟨hp1, hp2⟩ <;> rcases hq_half with hq1 | ⟨hq1, hq2⟩ <;> omega
    have hq2 : q.2 = 0 := by
      rcases hp_half with hp1 | ⟨hp1, hp2⟩ <;> rcases hq_half with hq1 | ⟨hq1, hq2⟩ <;> omega
    exact hq0 (Prod.ext hq1 hq2)
  have hsub : keys ∪ neg_keys₀ ⊆ B1 ×ˢ B2 := by
    intro p hp
    rw [Finset.mem_union] at hp
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    rcases hp with hp | hp
    · have hb := box p hp
      rw [abs_le, abs_le] at hb
      exact hb
    · rw [Finset.mem_image] at hp
      rcases hp with ⟨q, hq, rfl⟩
      have hb := box q (Finset.mem_erase.mp hq).2
      rw [abs_le, abs_le] at hb
      simp only [Prod.fst_neg, Prod.snd_neg]
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  have himg : ∑ h ∈ neg_keys₀, ‖coeff d h.1 h.2‖ ^ 2 =
      ∑ h ∈ keys.erase 0, ‖coeff d h.1 h.2‖ ^ 2 := by
    dsimp only [neg_keys₀]
    rw [Finset.sum_image (fun a _ b _ hab => neg_injective hab)]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Prod.fst_neg, Prod.snd_neg, norm_coeff_neg]
  have herase : ∑ h ∈ keys.erase 0, ‖coeff d h.1 h.2‖ ^ 2 =
      ∑ h ∈ keys, (if h = 0 then (0 : ℝ) else 1) * ‖coeff d h.1 h.2‖ ^ 2 := by
    calc ∑ h ∈ keys.erase 0, ‖coeff d h.1 h.2‖ ^ 2
        = ∑ h ∈ keys.erase 0, (if h = 0 then (0 : ℝ) else 1) * ‖coeff d h.1 h.2‖ ^ 2 := by
          refine Finset.sum_congr rfl fun h hh => ?_
          have hne : h ≠ 0 := (Finset.mem_erase.mp hh).1
          simp [hne]
      _ = ∑ h ∈ keys, (if h = 0 then (0 : ℝ) else 1) * ‖coeff d h.1 h.2‖ ^ 2 := by
          refine Finset.sum_subset (Finset.erase_subset 0 keys) fun h hh hne => ?_
          have h0 : h = 0 := by
            by_contra hne0
            exact hne (Finset.mem_erase.mpr ⟨hne0, hh⟩)
          simp [h0]
  have hsum_eq : ∑ h ∈ keys, (if h = 0 then (1 : ℝ) else 2) * ‖coeff d h.1 h.2‖ ^ 2 =
      ∑ h ∈ keys ∪ neg_keys₀, ‖coeff d h.1 h.2‖ ^ 2 := by
    rw [Finset.sum_union hdisj, himg, herase, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h _ => ?_
    split_ifs <;> ring
  calc ∑ h ∈ keys, (if h = 0 then (1 : ℝ) else 2) * ‖coeff d h.1 h.2‖ ^ 2
      = ∑ h ∈ keys ∪ neg_keys₀, ‖coeff d h.1 h.2‖ ^ 2 := hsum_eq
    _ ≤ ∑ h ∈ B1 ×ˢ B2, ‖coeff d h.1 h.2‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    _ ≤ D ^ 2 := box_bessel N1 N2 J1 J2 hN1 hN2 d D hD

private lemma parallelogram_I (a b : ℂ) :
    ‖a + Complex.I * b‖ ^ 2 + ‖a - Complex.I * b‖ ^ 2 = 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  simp only [norm_sq_eq_re_sq_add_im_sq, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

private lemma weighted_comb_le {ι : Type} [Fintype ι] (mult : ι → ℝ) (u v : ι → ℂ)
    (a b η : ℝ) (hmult : ∀ i, 0 ≤ mult i)
    (hu : ∑ i, mult i * ‖u i‖ ^ 2 ≤ η ^ 2) (hv : ∑ i, mult i * ‖v i‖ ^ 2 ≤ η ^ 2) :
    ∑ i, mult i * ‖(a : ℂ) * u i + (b : ℂ) * v i‖ ^ 2 ≤ (|a| + |b|) ^ 2 * η ^ 2 := by
  have hpoint : ∀ i, mult i * ‖(a : ℂ) * u i + (b : ℂ) * v i‖ ^ 2 ≤
      (|a| + |b|) * (|a| * (mult i * ‖u i‖ ^ 2) + |b| * (mult i * ‖v i‖ ^ 2)) := by
    intro i
    have htri : ‖(a : ℂ) * u i + (b : ℂ) * v i‖ ≤ |a| * ‖u i‖ + |b| * ‖v i‖ := by
      calc ‖(a : ℂ) * u i + (b : ℂ) * v i‖
          ≤ ‖(a : ℂ) * u i‖ + ‖(b : ℂ) * v i‖ := norm_add_le _ _
        _ = |a| * ‖u i‖ + |b| * ‖v i‖ := by simp [norm_mul, Real.norm_eq_abs]
    have hsq : ‖(a : ℂ) * u i + (b : ℂ) * v i‖ ^ 2 ≤ (|a| * ‖u i‖ + |b| * ‖v i‖) ^ 2 := by
      rw [sq, sq]
      exact mul_le_mul htri htri (norm_nonneg _)
        (add_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))
          (mul_nonneg (abs_nonneg _) (norm_nonneg _)))
    have halg : (|a| * ‖u i‖ + |b| * ‖v i‖) ^ 2 ≤
        (|a| + |b|) * (|a| * ‖u i‖ ^ 2 + |b| * ‖v i‖ ^ 2) := by
      have hdiff : (|a| + |b|) * (|a| * ‖u i‖ ^ 2 + |b| * ‖v i‖ ^ 2) -
          (|a| * ‖u i‖ + |b| * ‖v i‖) ^ 2 = |a| * |b| * (‖u i‖ - ‖v i‖) ^ 2 := by ring
      have hnn : 0 ≤ |a| * |b| * (‖u i‖ - ‖v i‖) ^ 2 :=
        mul_nonneg (mul_nonneg (abs_nonneg a) (abs_nonneg b)) (sq_nonneg _)
      linarith
    have hcomb : ‖(a : ℂ) * u i + (b : ℂ) * v i‖ ^ 2 ≤
        (|a| + |b|) * (|a| * ‖u i‖ ^ 2 + |b| * ‖v i‖ ^ 2) := le_trans hsq halg
    calc mult i * ‖(a : ℂ) * u i + (b : ℂ) * v i‖ ^ 2
        ≤ mult i * ((|a| + |b|) * (|a| * ‖u i‖ ^ 2 + |b| * ‖v i‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hcomb (hmult i)
      _ = (|a| + |b|) * (|a| * (mult i * ‖u i‖ ^ 2) + |b| * (mult i * ‖v i‖ ^ 2)) := by ring
  calc ∑ i, mult i * ‖(a : ℂ) * u i + (b : ℂ) * v i‖ ^ 2
      ≤ ∑ i, (|a| + |b|) * (|a| * (mult i * ‖u i‖ ^ 2) + |b| * (mult i * ‖v i‖ ^ 2)) :=
        Finset.sum_le_sum fun i _ => hpoint i
    _ = (|a| + |b|) * (|a| * ∑ i, mult i * ‖u i‖ ^ 2 + |b| * ∑ i, mult i * ‖v i‖ ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (|a| + |b|) * (|a| * η ^ 2 + |b| * η ^ 2) := by
        have hab : 0 ≤ |a| + |b| := add_nonneg (abs_nonneg a) (abs_nonneg b)
        have hsum : |a| * ∑ i, mult i * ‖u i‖ ^ 2 + |b| * ∑ i, mult i * ‖v i‖ ^ 2 ≤
            |a| * η ^ 2 + |b| * η ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hu (abs_nonneg a))
            (mul_le_mul_of_nonneg_left hv (abs_nonneg b))
        exact mul_le_mul_of_nonneg_left hsum hab
    _ = (|a| + |b|) ^ 2 * η ^ 2 := by ring

theorem form_le (ι : Type) [Fintype ι] (mult wp wm wz : ι → ℝ) (e1 e2 e3 : ι → ℂ) (x q η : ℝ)
    (hmult : ∀ i, 0 ≤ mult i)
    (hwp : ∀ i, 0 ≤ wp i ∧ wp i ≤ 4 / 9 * (mult i / 2))
    (hwm : ∀ i, 0 ≤ wm i ∧ wm i ≤ 4 / 9 * (mult i / 2))
    (hwz : ∀ i, 0 ≤ wz i ∧ wz i ≤ 4 * mult i)
    (hx : |x| ≤ 1) (hq : q = 1 - x ^ 2) (hη : 0 ≤ η)
    (h1 : ∑ i, mult i * ‖e1 i‖ ^ 2 ≤ η ^ 2) (h2 : ∑ i, mult i * ‖e2 i‖ ^ 2 ≤ η ^ 2)
    (h3 : ∑ i, mult i * ‖e3 i‖ ^ 2 ≤ η ^ 2) :
    ∑ i, (q * (wp i * ‖e1 i + (x : ℂ) * e2 i + Complex.I * e3 i‖ ^ 2 +
          wm i * ‖e1 i + (x : ℂ) * e2 i - Complex.I * e3 i‖ ^ 2) +
        wz i * ‖(x : ℂ) * e1 i - (q : ℂ) * e2 i‖ ^ 2) ≤ 9 * η ^ 2 := by
  have ht0 : 0 ≤ |x| := abs_nonneg x
  have hx2 : x ^ 2 ≤ 1 := by
    rw [← sq_abs x, sq]
    have hmul := mul_le_mul hx hx ht0 (by norm_num)
    linarith
  have hq0 : 0 ≤ q := by linarith
  have hq1 : q ≤ 1 := by linarith [sq_nonneg x]
  have h12 : ∑ i, mult i * ‖e1 i + (x : ℂ) * e2 i‖ ^ 2 ≤ (1 + |x|) ^ 2 * η ^ 2 := by
    have h := weighted_comb_le mult e1 e2 1 x η hmult h1 h2
    simpa [Complex.ofReal_one, one_mul, abs_one] using h
  have hxq : ∑ i, mult i * ‖(x : ℂ) * e1 i - (q : ℂ) * e2 i‖ ^ 2 ≤ (|x| + q) ^ 2 * η ^ 2 := by
    have h := weighted_comb_le mult e1 e2 x (-q) η hmult h1 h2
    simpa [sub_eq_add_neg, Complex.ofReal_neg, neg_mul, abs_neg, abs_of_nonneg hq0] using h
  have hpoint : ∀ i, q * (wp i * ‖e1 i + (x : ℂ) * e2 i + Complex.I * e3 i‖ ^ 2 +
        wm i * ‖e1 i + (x : ℂ) * e2 i - Complex.I * e3 i‖ ^ 2) +
      wz i * ‖(x : ℂ) * e1 i - (q : ℂ) * e2 i‖ ^ 2 ≤
      q * (4 / 9) * (mult i * ‖e1 i + (x : ℂ) * e2 i‖ ^ 2 + mult i * ‖e3 i‖ ^ 2) +
      4 * (mult i * ‖(x : ℂ) * e1 i - (q : ℂ) * e2 i‖ ^ 2) := by
    intro i
    have h1i : wp i * ‖e1 i + (x : ℂ) * e2 i + Complex.I * e3 i‖ ^ 2 ≤
        4 / 9 * (mult i / 2) * ‖e1 i + (x : ℂ) * e2 i + Complex.I * e3 i‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (hwp i).2 (sq_nonneg _)
    have h2i : wm i * ‖e1 i + (x : ℂ) * e2 i - Complex.I * e3 i‖ ^ 2 ≤
        4 / 9 * (mult i / 2) * ‖e1 i + (x : ℂ) * e2 i - Complex.I * e3 i‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (hwm i).2 (sq_nonneg _)
    have hsumi : wp i * ‖e1 i + (x : ℂ) * e2 i + Complex.I * e3 i‖ ^ 2 +
        wm i * ‖e1 i + (x : ℂ) * e2 i - Complex.I * e3 i‖ ^ 2 ≤
        4 / 9 * (mult i * ‖e1 i + (x : ℂ) * e2 i‖ ^ 2 + mult i * ‖e3 i‖ ^ 2) := by
      calc wp i * ‖e1 i + (x : ℂ) * e2 i + Complex.I * e3 i‖ ^ 2 +
            wm i * ‖e1 i + (x : ℂ) * e2 i - Complex.I * e3 i‖ ^ 2
          ≤ 4 / 9 * (mult i / 2) * (‖e1 i + (x : ℂ) * e2 i + Complex.I * e3 i‖ ^ 2 +
              ‖e1 i + (x : ℂ) * e2 i - Complex.I * e3 i‖ ^ 2) := by
            rw [mul_add]
            exact add_le_add h1i h2i
        _ = 4 / 9 * (mult i / 2) * (2 * ‖e1 i + (x : ℂ) * e2 i‖ ^ 2 + 2 * ‖e3 i‖ ^ 2) := by
            rw [parallelogram_I (e1 i + (x : ℂ) * e2 i) (e3 i)]
        _ = 4 / 9 * (mult i * ‖e1 i + (x : ℂ) * e2 i‖ ^ 2 + mult i * ‖e3 i‖ ^ 2) := by ring
    have hqi : q * (wp i * ‖e1 i + (x : ℂ) * e2 i + Complex.I * e3 i‖ ^ 2 +
        wm i * ‖e1 i + (x : ℂ) * e2 i - Complex.I * e3 i‖ ^ 2) ≤
        q * (4 / 9) * (mult i * ‖e1 i + (x : ℂ) * e2 i‖ ^ 2 + mult i * ‖e3 i‖ ^ 2) := by
      have h := mul_le_mul_of_nonneg_left hsumi hq0
      rwa [← mul_assoc] at h
    have hzi : wz i * ‖(x : ℂ) * e1 i - (q : ℂ) * e2 i‖ ^ 2 ≤
        4 * (mult i * ‖(x : ℂ) * e1 i - (q : ℂ) * e2 i‖ ^ 2) := by
      have h := mul_le_mul_of_nonneg_right (hwz i).2 (sq_nonneg ‖(x : ℂ) * e1 i - (q : ℂ) * e2 i‖)
      rwa [mul_assoc] at h
    exact add_le_add hqi hzi
  have h1t : (1 + |x|) ^ 2 + 1 ≤ 5 := by
    have hle2 : 1 + |x| ≤ 2 := by linarith
    have hsq2 : (1 + |x|) ^ 2 ≤ 4 := by
      rw [sq]
      have hmul := mul_le_mul hle2 hle2 (by linarith) (by norm_num)
      linarith
    linarith
  have hqterm : q * ((1 + |x|) ^ 2 + 1) ≤ 5 := by
    calc q * ((1 + |x|) ^ 2 + 1)
        ≤ 1 * 5 := mul_le_mul hq1 h1t (add_nonneg (sq_nonneg _) zero_le_one) (by norm_num)
      _ = 5 := by norm_num
  have htq0 : 0 ≤ |x| + q := add_nonneg ht0 hq0
  have htq : |x| + q ≤ 5 / 4 := by
    have hsq : 0 ≤ (|x| - 1 / 2) ^ 2 := sq_nonneg _
    have hxq_eq : |x| + q = 5 / 4 - (|x| - 1 / 2) ^ 2 := by
      rw [hq, ← sq_abs x]
      ring
    linarith
  have htq2 : (|x| + q) ^ 2 ≤ 25 / 16 := by
    calc (|x| + q) ^ 2 = (|x| + q) * (|x| + q) := sq _
      _ ≤ (5 / 4) * (5 / 4) := mul_le_mul htq htq htq0 (by norm_num)
      _ = 25 / 16 := by norm_num
  have hcoeff : 4 / 9 * (q * ((1 + |x|) ^ 2 + 1)) + 4 * (|x| + q) ^ 2 ≤ 9 := by linarith
  have _ := hη
  calc ∑ i, (q * (wp i * ‖e1 i + (x : ℂ) * e2 i + Complex.I * e3 i‖ ^ 2 +
          wm i * ‖e1 i + (x : ℂ) * e2 i - Complex.I * e3 i‖ ^ 2) +
        wz i * ‖(x : ℂ) * e1 i - (q : ℂ) * e2 i‖ ^ 2)
      ≤ ∑ i, (q * (4 / 9) * (mult i * ‖e1 i + (x : ℂ) * e2 i‖ ^ 2 + mult i * ‖e3 i‖ ^ 2) +
          4 * (mult i * ‖(x : ℂ) * e1 i - (q : ℂ) * e2 i‖ ^ 2)) :=
        Finset.sum_le_sum fun i _ => hpoint i
    _ = q * (4 / 9) * (∑ i, mult i * ‖e1 i + (x : ℂ) * e2 i‖ ^ 2 + ∑ i, mult i * ‖e3 i‖ ^ 2) +
          4 * ∑ i, mult i * ‖(x : ℂ) * e1 i - (q : ℂ) * e2 i‖ ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ q * (4 / 9) * ((1 + |x|) ^ 2 * η ^ 2 + η ^ 2) + 4 * ((|x| + q) ^ 2 * η ^ 2) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (add_le_add h12 h3) (mul_nonneg hq0 (by norm_num)))
          (mul_le_mul_of_nonneg_left hxq (by norm_num))
    _ = (4 / 9 * (q * ((1 + |x|) ^ 2 + 1)) + 4 * (|x| + q) ^ 2) * η ^ 2 := by ring
    _ ≤ 9 * η ^ 2 := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg η)

end ModeBounds
