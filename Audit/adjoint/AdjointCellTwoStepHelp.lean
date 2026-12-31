import Audit.adjoint.AdjointCellTwoStepBase

/-!
More lemmas for `AdjointCellTwoStep.lean`.
-/

namespace TwoStep

open Finset

lemma sum_m_le (N1 J1 : ℕ) (hN1 : 2 * J1 + 1 ≤ N1)
    (m : ℤ → ℕ → ℝ) (hm2 : ∀ h k, m h k ≤ 2)
    (hmneg : ∀ h : ℤ, h < 0 → m h 0 = 0) (hm00 : m 0 0 ≤ 1) (k : ℕ) :
    ∑ h ∈ Icc (-(J1 : ℤ)) J1, m h k ≤ (if k = 0 then (1 : ℝ) else 2) * (N1 : ℝ) := by
  have hcard : ∑ _h ∈ Icc (-(J1 : ℤ)) (J1 : ℤ), (1 : ℝ) = 2 * J1 + 1 := by
    rw [sum_icc_even J1 (fun _ => (1 : ℝ)) (fun _ => rfl)]
    simp only [mul_one]
    exact sum_weights J1
  have hN1' : (2 * J1 + 1 : ℝ) ≤ (N1 : ℝ) := by exact_mod_cast hN1
  by_cases hk : k = 0
  · subst hk
    rw [if_pos rfl, one_mul]
    have hpair : ∀ h : ℤ, m h 0 + m (-h) 0 ≤ 2 := by
      intro h
      rcases lt_trichotomy h 0 with hlt | rfl | hgt
      · rw [hmneg h hlt, zero_add]; exact hm2 (-h) 0
      · rw [neg_zero]; linarith [hm00]
      · have hneg : -h < 0 := neg_lt_zero.mpr hgt
        rw [hmneg (-h) hneg, add_zero]; exact hm2 h 0
    have h2 : 2 * ∑ h ∈ Icc (-(J1 : ℤ)) (J1 : ℤ), m h 0 ≤ 2 * (2 * J1 + 1 : ℝ) := by
      calc
        2 * ∑ h ∈ Icc (-(J1 : ℤ)) (J1 : ℤ), m h 0
            = (∑ h ∈ Icc (-(J1 : ℤ)) (J1 : ℤ), m h 0) +
                (∑ h ∈ Icc (-(J1 : ℤ)) (J1 : ℤ), m (-h) 0) := by
              rw [sum_icc_neg J1 (fun h => m h 0)]; ring
        _ = ∑ h ∈ Icc (-(J1 : ℤ)) (J1 : ℤ), (m h 0 + m (-h) 0) :=
              (Finset.sum_add_distrib).symm
        _ ≤ ∑ _h ∈ Icc (-(J1 : ℤ)) (J1 : ℤ), (2 : ℝ) :=
              Finset.sum_le_sum fun h _ => hpair h
        _ = 2 * ∑ _h ∈ Icc (-(J1 : ℤ)) (J1 : ℤ), (1 : ℝ) := by
              rw [Finset.mul_sum]; simp only [mul_one]
        _ = 2 * (2 * J1 + 1 : ℝ) := by rw [hcard]
    linarith
  · rw [if_neg hk]
    calc
      ∑ h ∈ Icc (-(J1 : ℤ)) (J1 : ℤ), m h k
          ≤ ∑ _h ∈ Icc (-(J1 : ℤ)) (J1 : ℤ), (2 : ℝ) :=
            Finset.sum_le_sum fun h _ => hm2 h k
      _ = 2 * ∑ _h ∈ Icc (-(J1 : ℤ)) (J1 : ℤ), (1 : ℝ) := by
            rw [Finset.mul_sum]; simp only [mul_one]
      _ = 2 * (2 * J1 + 1 : ℝ) := by rw [hcard]
      _ ≤ 2 * (N1 : ℝ) := by linarith

lemma inv_mul_sum_const_fin (N : ℕ) (hN : 0 < N) (x : ℝ) :
    (N : ℝ)⁻¹ * ∑ _n : Fin N, x = x := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [inv_mul_cancel_left₀ hN0]

lemma part1_neg {N1 N2 : ℕ} (y : Fin N1 → Fin N2 → ℝ) (n1 : Fin N1) (k : ℤ) :
    part1 y n1 (-k) = starRingEnd ℂ (part1 y n1 k) := by
  unfold part1
  rw [map_mul, map_inv₀, map_natCast, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun n2 _ => ?_
  rw [map_mul, Complex.conj_ofReal, ← rt_neg, neg_mul]

lemma norm_part1_neg {N1 N2 : ℕ} (y : Fin N1 → Fin N2 → ℝ) (n1 : Fin N1) (k : ℤ) :
    ‖part1 y n1 (-k)‖ ^ 2 = ‖part1 y n1 k‖ ^ 2 := by
  rw [part1_neg, starRingEnd_apply, norm_star]

lemma bound_E1 (N1 N2 J1 J2 : ℕ) (hN1 : 2 * J1 + 1 ≤ N1)
    (y : Fin N1 → Fin N2 → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (A : Fin N1 → ℕ → ℂ) (hA : ∀ n1, ∀ k, k ≤ J2 → ‖A n1 k - part1 y n1 (k : ℤ)‖ ≤ b)
    (m : ℤ → ℕ → ℝ) (hm2 : ∀ h k, m h k ≤ 2) :
    Real.sqrt (∑ k ∈ range (J2 + 1), ∑ h ∈ Icc (-(J1 : ℤ)) J1,
      m h k * ‖(N1 : ℂ)⁻¹ * ∑ n1 : Fin N1,
        rt N1 (-(h * ((n1 : ℕ) : ℤ))) * (A n1 k - part1 y n1 (k : ℤ))‖ ^ 2) ≤
    Real.sqrt (2 * J2 + 2) * b := by
  have hN1_pos : 0 < N1 := by omega
  have hsum_le : ∑ k ∈ range (J2 + 1), ∑ h ∈ Icc (-(J1 : ℤ)) J1,
      m h k * ‖(N1 : ℂ)⁻¹ * ∑ n1 : Fin N1,
        rt N1 (-(h * ((n1 : ℕ) : ℤ))) * (A n1 k - part1 y n1 (k : ℤ))‖ ^ 2 ≤
      (2 * J2 + 2 : ℝ) * b ^ 2 := by
    calc
      ∑ k ∈ range (J2 + 1), ∑ h ∈ Icc (-(J1 : ℤ)) J1,
          m h k * ‖(N1 : ℂ)⁻¹ * ∑ n1 : Fin N1,
            rt N1 (-(h * ((n1 : ℕ) : ℤ))) * (A n1 k - part1 y n1 (k : ℤ))‖ ^ 2
          ≤ ∑ _k ∈ range (J2 + 1), (2 * b ^ 2) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk' : k ≤ J2 := Nat.lt_succ_iff.mp (mem_range.mp hk)
            calc
              ∑ h ∈ Icc (-(J1 : ℤ)) J1,
                  m h k * ‖(N1 : ℂ)⁻¹ * ∑ n1 : Fin N1,
                    rt N1 (-(h * ((n1 : ℕ) : ℤ))) * (A n1 k - part1 y n1 (k : ℤ))‖ ^ 2
                  ≤ ∑ h ∈ Icc (-(J1 : ℤ)) J1,
                      2 * ‖(N1 : ℂ)⁻¹ * ∑ n1 : Fin N1,
                        rt N1 (-(h * ((n1 : ℕ) : ℤ))) * (A n1 k - part1 y n1 (k : ℤ))‖ ^ 2 :=
                    Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_right (hm2 h k) (sq_nonneg _)
              _ = 2 * ∑ h ∈ Icc (-(J1 : ℤ)) J1,
                    ‖(N1 : ℂ)⁻¹ * ∑ n1 : Fin N1,
                      rt N1 (-(h * ((n1 : ℕ) : ℤ))) * (A n1 k - part1 y n1 (k : ℤ))‖ ^ 2 :=
                    (Finset.mul_sum _ _ _).symm
              _ ≤ 2 * ((N1 : ℝ)⁻¹ * ∑ n1 : Fin N1, ‖A n1 k - part1 y n1 (k : ℤ)‖ ^ 2) :=
                    mul_le_mul_of_nonneg_left
                      (bessel_icc N1 J1 hN1 (fun n1 => A n1 k - part1 y n1 (k : ℤ)))
                      (by norm_num)
              _ ≤ 2 * ((N1 : ℝ)⁻¹ * ∑ _n1 : Fin N1, b ^ 2) := by
                    refine mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n1 _ => ?_)
                        (inv_nonneg.mpr (Nat.cast_nonneg N1)))
                      (by norm_num)
                    have hAn := hA n1 k hk'
                    have hnn := norm_nonneg (A n1 k - part1 y n1 (k : ℤ))
                    nlinarith
              _ = 2 * b ^ 2 := by rw [inv_mul_sum_const_fin N1 hN1_pos (b ^ 2)]
      _ = (2 * J2 + 2 : ℝ) * b ^ 2 := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            push_cast
            ring
  calc
    Real.sqrt (∑ k ∈ range (J2 + 1), ∑ h ∈ Icc (-(J1 : ℤ)) J1,
        m h k * ‖(N1 : ℂ)⁻¹ * ∑ n1 : Fin N1,
          rt N1 (-(h * ((n1 : ℕ) : ℤ))) * (A n1 k - part1 y n1 (k : ℤ))‖ ^ 2)
        ≤ Real.sqrt ((2 * J2 + 2 : ℝ) * b ^ 2) := Real.sqrt_le_sqrt hsum_le
    _ = Real.sqrt (2 * J2 + 2) * Real.sqrt (b ^ 2) :=
          Real.sqrt_mul (by positivity) (b ^ 2)
    _ = Real.sqrt (2 * J2 + 2) * b := by rw [Real.sqrt_sq hb]

lemma bound_p_le (N1 N2 J2 : ℕ) (hN1 : 0 < N1)
    (y : Fin N1 → Fin N2 → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (A : Fin N1 → ℕ → ℂ) (hA : ∀ n1, ∀ k, k ≤ J2 → ‖A n1 k - part1 y n1 (k : ℤ)‖ ≤ b)
    (k : ℕ) (hk : k ≤ J2) :
    Real.sqrt ((N1 : ℝ)⁻¹ * ∑ n1 : Fin N1, ‖A n1 k‖ ^ 2) ≤
      Real.sqrt ((N1 : ℝ)⁻¹ * ∑ n1 : Fin N1, ‖part1 y n1 (k : ℤ)‖ ^ 2) + b := by
  have hN1_inv : 0 ≤ (N1 : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N1)
  calc
    Real.sqrt ((N1 : ℝ)⁻¹ * ∑ n1 : Fin N1, ‖A n1 k‖ ^ 2)
        = Real.sqrt (∑ n1 : Fin N1, (N1 : ℝ)⁻¹ * ‖A n1 k‖ ^ 2) := by rw [Finset.mul_sum]
    _ ≤ Real.sqrt (∑ n1 : Fin N1, (N1 : ℝ)⁻¹ * (‖part1 y n1 (k : ℤ)‖ + b) ^ 2) := by
          apply Real.sqrt_le_sqrt
          refine Finset.sum_le_sum fun n1 _ => mul_le_mul_of_nonneg_left ?_ hN1_inv
          have htri : ‖A n1 k‖ ≤ ‖part1 y n1 (k : ℤ)‖ + b := by
            calc
              ‖A n1 k‖ = ‖part1 y n1 (k : ℤ) + (A n1 k - part1 y n1 (k : ℤ))‖ := by
                congr 1; ring
              _ ≤ ‖part1 y n1 (k : ℤ)‖ + ‖A n1 k - part1 y n1 (k : ℤ)‖ := norm_add_le _ _
              _ ≤ ‖part1 y n1 (k : ℤ)‖ + b := add_le_add le_rfl (hA n1 k hk)
          have hnn1 := norm_nonneg (A n1 k)
          have hnn2 := norm_nonneg (part1 y n1 (k : ℤ))
          nlinarith
    _ ≤ Real.sqrt (∑ n1 : Fin N1, (N1 : ℝ)⁻¹ * ‖part1 y n1 (k : ℤ)‖ ^ 2) +
          Real.sqrt (∑ n1 : Fin N1, (N1 : ℝ)⁻¹ * b ^ 2) :=
          weighted_l2_add_le Finset.univ (fun _ => (N1 : ℝ)⁻¹)
            (fun n1 => ‖part1 y n1 (k : ℤ)‖) (fun _ => b)
            (fun _ _ => hN1_inv) (fun n1 _ => norm_nonneg _) (fun _ _ => hb)
    _ = Real.sqrt ((N1 : ℝ)⁻¹ * ∑ n1 : Fin N1, ‖part1 y n1 (k : ℤ)‖ ^ 2) + b := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, inv_mul_sum_const_fin N1 hN1 (b ^ 2),
            Real.sqrt_sq hb]

lemma bound_q_sum (N1 N2 J2 : ℕ) (hN1 : 0 < N1) (hN2 : 2 * J2 + 1 ≤ N2)
    (y : Fin N1 → Fin N2 → ℝ) (Y : ℝ) (hy : ∀ n1 n2, |y n1 n2| ≤ Y) :
    ∑ k ∈ range (J2 + 1),
      (if k = 0 then (1 : ℝ) else 2) *
        (Real.sqrt ((N1 : ℝ)⁻¹ * ∑ n1 : Fin N1, ‖part1 y n1 (k : ℤ)‖ ^ 2)) ^ 2 ≤ Y ^ 2 := by
  have hN2_pos : 0 < N2 := by omega
  have hsq : ∀ k : ℕ,
      (Real.sqrt ((N1 : ℝ)⁻¹ * ∑ n1 : Fin N1, ‖part1 y n1 (k : ℤ)‖ ^ 2)) ^ 2 =
        (N1 : ℝ)⁻¹ * ∑ n1 : Fin N1, ‖part1 y n1 (k : ℤ)‖ ^ 2 := fun k =>
    Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N1))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hrow : ∀ n1 : Fin N1,
      ∑ k ∈ range (J2 + 1),
        (if k = 0 then (1 : ℝ) else 2) * ‖part1 y n1 (k : ℤ)‖ ^ 2 ≤ Y ^ 2 := by
    intro n1
    rw [← sum_icc_even J2 (fun k => ‖part1 y n1 k‖ ^ 2) (norm_part1_neg y n1)]
    have hpart1_eq : ∀ k : ℤ,
        part1 y n1 k =
          (N2 : ℂ)⁻¹ * ∑ n2 : Fin N2, rt N2 (-(k * ((n2 : ℕ) : ℤ))) * (y n1 n2 : ℂ) := by
      intro k
      unfold part1
      congr 1
      refine Finset.sum_congr rfl fun n2 _ => mul_comm _ _
    calc
      ∑ k ∈ Icc (-(J2 : ℤ)) J2, ‖part1 y n1 k‖ ^ 2
          = ∑ k ∈ Icc (-(J2 : ℤ)) J2,
              ‖(N2 : ℂ)⁻¹ * ∑ n2 : Fin N2, rt N2 (-(k * ((n2 : ℕ) : ℤ))) * (y n1 n2 : ℂ)‖ ^ 2 :=
            Finset.sum_congr rfl fun k _ => by rw [hpart1_eq k]
      _ ≤ (N2 : ℝ)⁻¹ * ∑ n2 : Fin N2, ‖(y n1 n2 : ℂ)‖ ^ 2 :=
            bessel_icc N2 J2 hN2 (fun n2 => (y n1 n2 : ℂ))
      _ ≤ (N2 : ℝ)⁻¹ * ∑ _n2 : Fin N2, Y ^ 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n2 _ => ?_)
              (inv_nonneg.mpr (Nat.cast_nonneg N2))
            rw [Complex.norm_real, Real.norm_eq_abs]
            have hyn := hy n1 n2
            have habs := abs_nonneg (y n1 n2)
            nlinarith
      _ = Y ^ 2 := inv_mul_sum_const_fin N2 hN2_pos (Y ^ 2)
  calc
    ∑ k ∈ range (J2 + 1),
        (if k = 0 then (1 : ℝ) else 2) *
          (Real.sqrt ((N1 : ℝ)⁻¹ * ∑ n1 : Fin N1, ‖part1 y n1 (k : ℤ)‖ ^ 2)) ^ 2
        = ∑ k ∈ range (J2 + 1), ∑ n1 : Fin N1,
            (N1 : ℝ)⁻¹ * ((if k = 0 then (1 : ℝ) else 2) * ‖part1 y n1 (k : ℤ)‖ ^ 2) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hsq k, ← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun n1 _ => by ring
    _ = ∑ n1 : Fin N1, ∑ k ∈ range (J2 + 1),
          (N1 : ℝ)⁻¹ * ((if k = 0 then (1 : ℝ) else 2) * ‖part1 y n1 (k : ℤ)‖ ^ 2) :=
          Finset.sum_comm
    _ = (N1 : ℝ)⁻¹ * ∑ n1 : Fin N1, ∑ k ∈ range (J2 + 1),
          (if k = 0 then (1 : ℝ) else 2) * ‖part1 y n1 (k : ℤ)‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n1 _ => (Finset.mul_sum _ _ _).symm
    _ ≤ (N1 : ℝ)⁻¹ * ∑ _n1 : Fin N1, Y ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n1 _ => hrow n1)
            (inv_nonneg.mpr (Nat.cast_nonneg N1))
    _ = Y ^ 2 := inv_mul_sum_const_fin N1 hN1 (Y ^ 2)

lemma bound_E2 (N1 N2 J1 J2 : ℕ) (hN1 : 2 * J1 + 1 ≤ N1) (hN2 : 2 * J2 + 1 ≤ N2)
    (y : Fin N1 → Fin N2 → ℝ) (Y b α : ℝ)
    (hy : ∀ n1 n2, |y n1 n2| ≤ Y) (hY : 0 ≤ Y) (hb : 0 ≤ b) (hα : 0 ≤ α)
    (A : Fin N1 → ℕ → ℂ) (hA : ∀ n1, ∀ k, k ≤ J2 → ‖A n1 k - part1 y n1 (k : ℤ)‖ ≤ b)
    (B : ℤ → ℕ → ℂ)
    (hB : ∀ h ∈ Icc (-(J1 : ℤ)) J1, ∀ k, k ≤ J2 →
      ‖B h k - (N1 : ℂ)⁻¹ * ∑ n1 : Fin N1, rt N1 (-(h * ((n1 : ℕ) : ℤ))) * A n1 k‖ ≤
        α * Real.sqrt ((N1 : ℝ)⁻¹ * ∑ n1 : Fin N1, ‖A n1 k‖ ^ 2))
    (m : ℤ → ℕ → ℝ) (hm0 : ∀ h k, 0 ≤ m h k) (hm2 : ∀ h k, m h k ≤ 2)
    (hmneg : ∀ h : ℤ, h < 0 → m h 0 = 0) (hm00 : m 0 0 ≤ 1) :
    Real.sqrt (∑ k ∈ range (J2 + 1), ∑ h ∈ Icc (-(J1 : ℤ)) J1,
      m h k * ‖B h k - (N1 : ℂ)⁻¹ * ∑ n1 : Fin N1, rt N1 (-(h * ((n1 : ℕ) : ℤ))) * A n1 k‖ ^ 2) ≤
    α * Real.sqrt N1 * (Y + Real.sqrt (2 * J2 + 1) * b) := by
  have hN1_pos : 0 < N1 := by omega
  let w : ℕ → ℝ := fun k => if k = 0 then (1 : ℝ) else 2
  let p : ℕ → ℝ := fun k => Real.sqrt ((N1 : ℝ)⁻¹ * ∑ n1 : Fin N1, ‖A n1 k‖ ^ 2)
  let q : ℕ → ℝ := fun k => Real.sqrt ((N1 : ℝ)⁻¹ * ∑ n1 : Fin N1, ‖part1 y n1 (k : ℤ)‖ ^ 2)
  have hw_nn : ∀ k : ℕ, 0 ≤ w k := fun k => by dsimp [w]; split_ifs <;> norm_num
  have hstep1 : ∑ k ∈ range (J2 + 1), ∑ h ∈ Icc (-(J1 : ℤ)) J1,
      m h k * ‖B h k - (N1 : ℂ)⁻¹ * ∑ n1 : Fin N1, rt N1 (-(h * ((n1 : ℕ) : ℤ))) * A n1 k‖ ^ 2 ≤
      (α ^ 2 * (N1 : ℝ)) * ∑ k ∈ range (J2 + 1), w k * p k ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk' : k ≤ J2 := Nat.lt_succ_iff.mp (mem_range.mp hk)
    calc
      ∑ h ∈ Icc (-(J1 : ℤ)) J1,
          m h k * ‖B h k - (N1 : ℂ)⁻¹ * ∑ n1 : Fin N1, rt N1 (-(h * ((n1 : ℕ) : ℤ))) * A n1 k‖ ^ 2
          ≤ ∑ h ∈ Icc (-(J1 : ℤ)) J1, m h k * (α * p k) ^ 2 := by
            refine Finset.sum_le_sum fun h hh => mul_le_mul_of_nonneg_left ?_ (hm0 h k)
            have hB' := hB h hh k hk'
            have hnn := norm_nonneg (B h k - (N1 : ℂ)⁻¹ * ∑ n1 : Fin N1,
              rt N1 (-(h * ((n1 : ℕ) : ℤ))) * A n1 k)
            have hrhs : 0 ≤ α * p k := mul_nonneg hα (Real.sqrt_nonneg _)
            nlinarith
      _ = (∑ h ∈ Icc (-(J1 : ℤ)) J1, m h k) * (α * p k) ^ 2 := (Finset.sum_mul _ _ _).symm
      _ ≤ (w k * (N1 : ℝ)) * (α * p k) ^ 2 :=
            mul_le_mul_of_nonneg_right (sum_m_le N1 J1 hN1 m hm2 hmneg hm00 k) (sq_nonneg _)
      _ = α ^ 2 * (N1 : ℝ) * (w k * p k ^ 2) := by ring
  have hstep2 : Real.sqrt (∑ k ∈ range (J2 + 1), w k * p k ^ 2) ≤
      Y + Real.sqrt (2 * J2 + 1) * b := by
    calc
      Real.sqrt (∑ k ∈ range (J2 + 1), w k * p k ^ 2)
          ≤ Real.sqrt (∑ k ∈ range (J2 + 1), w k * (q k + b) ^ 2) := by
            apply Real.sqrt_le_sqrt
            refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (hw_nn k)
            have hk' : k ≤ J2 := Nat.lt_succ_iff.mp (mem_range.mp hk)
            have hpq : p k ≤ q k + b := bound_p_le N1 N2 J2 hN1_pos y b hb A hA k hk'
            have hp_nn : 0 ≤ p k := Real.sqrt_nonneg _
            have hq_nn : 0 ≤ q k := Real.sqrt_nonneg _
            nlinarith
      _ ≤ Real.sqrt (∑ k ∈ range (J2 + 1), w k * q k ^ 2) +
            Real.sqrt (∑ k ∈ range (J2 + 1), w k * b ^ 2) :=
            weighted_l2_add_le (range (J2 + 1)) w q (fun _ => b)
              (fun k _ => hw_nn k) (fun k _ => Real.sqrt_nonneg _) (fun _ _ => hb)
      _ ≤ Y + Real.sqrt (2 * J2 + 1) * b := by
            have hqY : Real.sqrt (∑ k ∈ range (J2 + 1), w k * q k ^ 2) ≤ Y := by
              calc
                Real.sqrt (∑ k ∈ range (J2 + 1), w k * q k ^ 2) ≤ Real.sqrt (Y ^ 2) :=
                  Real.sqrt_le_sqrt (bound_q_sum N1 N2 J2 hN1_pos hN2 y Y hy)
                _ = Y := Real.sqrt_sq hY
            have hwb : Real.sqrt (∑ k ∈ range (J2 + 1), w k * b ^ 2) =
                Real.sqrt (2 * J2 + 1) * b := by
              rw [← Finset.sum_mul,
                show ∑ k ∈ range (J2 + 1), w k = 2 * J2 + 1 from sum_weights J2,
                Real.sqrt_mul (by positivity) (b ^ 2), Real.sqrt_sq hb]
            linarith
  calc
    Real.sqrt (∑ k ∈ range (J2 + 1), ∑ h ∈ Icc (-(J1 : ℤ)) J1,
        m h k * ‖B h k - (N1 : ℂ)⁻¹ * ∑ n1 : Fin N1, rt N1 (-(h * ((n1 : ℕ) : ℤ))) * A n1 k‖ ^ 2)
        ≤ Real.sqrt ((α ^ 2 * (N1 : ℝ)) * ∑ k ∈ range (J2 + 1), w k * p k ^ 2) :=
          Real.sqrt_le_sqrt hstep1
    _ = Real.sqrt (α ^ 2 * (N1 : ℝ)) * Real.sqrt (∑ k ∈ range (J2 + 1), w k * p k ^ 2) :=
          Real.sqrt_mul (mul_nonneg (sq_nonneg α) (Nat.cast_nonneg N1)) _
    _ = (α * Real.sqrt N1) * Real.sqrt (∑ k ∈ range (J2 + 1), w k * p k ^ 2) := by
          rw [Real.sqrt_mul (sq_nonneg α) (N1 : ℝ), Real.sqrt_sq hα]
    _ ≤ α * Real.sqrt N1 * (Y + Real.sqrt (2 * J2 + 1) * b) :=
          mul_le_mul_of_nonneg_left hstep2 (mul_nonneg hα (Real.sqrt_nonneg _))

end TwoStep
