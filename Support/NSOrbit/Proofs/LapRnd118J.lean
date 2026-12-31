import NSOrbit.Statements.Rnd2aB
import NSOrbit.Proofs.LapRnd118A
import NSOrbit.Proofs.LapRnd121Float

open scoped BigOperators Classical
open NSOrbit.Rnd2aDefs
open NSOrbit.LapRnd118A (tw)

namespace NSOrbit.LapRnd118J

theorem chain_run (R : ℕ) (hR : R ≤ 2 ^ 24) (H L : ℕ → ℕ → ℝ) (Z : ℕ → ℂ) (Q : ℕ → ℕ → Prop)
    (hHb : ∀ r ≤ R, ∀ c < 2, |H r c| ≤ omegaMax)
    (hLb : ∀ r ≤ R, ∀ c < 2, |L r c| ≤ omegaMax)
    (h0 : ∀ c < 2, |H 0 c| + |L 0 c| ≤ omegaMax)
    (hQ0 : ∀ c < 2, Q 0 c)
    (hstep : ∀ r < R, ∀ c < 2, Q r c → |H r c + L r c| ≤ omegaMax + tw 970 - tw 940 →
      (|L r c| ≤ tw 1000 ∨ |H r c| + |L r c| ≤ omegaMax + tw 970 - tw 940) →
      let z : ℝ := if c = 0 then (Z r).re else (Z r).im
      Q (r + 1) c ∧ |z| ≤ 1 ∧ (c = 0 → ‖Z r‖ ≤ 1) ∧
      |(H (r + 1) c + L (r + 1) c) - ((H r c + L r c) - z)| ≤
          (6 / 5 : ℝ) * u ^ 2 * |H (r + 1) c| +
            (2 : ℝ) ^ (-151 : ℤ) * ((201 / 100 : ℝ) * |z| + |H r c| + |L r c|) ∧
        |L (r + 1) c| ≤ u * |H (r + 1) c|) :
    ∀ r < R, ∀ c < 2,
      let z : ℝ := if c = 0 then (Z r).re else (Z r).im
      Q (r + 1) c ∧ |z| ≤ 1 ∧ (c = 0 → ‖Z r‖ ≤ 1) ∧
      |(H (r + 1) c + L (r + 1) c) - ((H r c + L r c) - z)| ≤
          (6 / 5 : ℝ) * u ^ 2 * |H (r + 1) c| +
            (2 : ℝ) ^ (-151 : ℤ) * ((201 / 100 : ℝ) * |z| + |H r c| + |L r c|) ∧
        |L (r + 1) c| ≤ u * |H (r + 1) c| := by
  have hOm : omegaMax ≤ tw 1024 := by
    have h := LapRnd118A.omega_split
    have := LapRnd118A.tw_pos 970
    linarith only [h, this]
  have h968 : (2 : ℝ) ^ 24 * tw 944 = tw 968 := by
    rw [show (968 : ℤ) = 24 + 944 by norm_num, LapRnd118A.tw_add]
    congr 1
  have h970 : tw 970 = 2 * (2 * tw 968) := by
    rw [show (970 : ℤ) = 968 + 1 + 1 by norm_num, LapRnd118A.tw_double, LapRnd118A.tw_double]
  have h940 : tw 940 ≤ tw 968 := LapRnd118A.tw_le (by norm_num)
  have hroom : ∀ r : ℕ, r ≤ R → (r : ℝ) * tw 944 ≤ tw 970 - tw 940 := by
    intro r hr
    have h1 : (r : ℝ) ≤ (2 : ℝ) ^ 24 := by exact_mod_cast hr.trans hR
    have h2 := mul_le_mul_of_nonneg_right h1 (LapRnd118A.tw_pos 944).le
    rw [h968] at h2
    have h3 := LapRnd118A.tw_pos 968
    linarith only [h2, h3, h940, h970]
  have inv : ∀ r ≤ R, ∀ c < 2, |H r c + L r c| ≤ omegaMax + (r : ℝ) * tw 944 ∧
      (|L r c| ≤ tw 1000 ∨ |H r c| + |L r c| ≤ omegaMax + tw 970 - tw 940) ∧ Q r c := by
    intro r
    induction r with
    | zero =>
      intro _ c hc
      have h1 := h0 c hc
      have h2 := hroom 0 (Nat.zero_le _)
      rw [Nat.cast_zero, zero_mul] at h2
      refine ⟨?_, Or.inr (by linarith only [h1, h2]), hQ0 c hc⟩
      rw [Nat.cast_zero, zero_mul, add_zero]
      exact (abs_add_le _ _).trans h1
    | succ r ih =>
      intro hr c hc
      have hr' : r < R := by omega
      have hI := ih hr'.le c hc
      have hroom' := hroom r hr'.le
      have hs0 := hstep r hr' c hc hI.2.2 (by linarith only [hI.1, hroom']) hI.2.1
      dsimp only at hs0
      obtain ⟨hQ', hz1, -, hs⟩ := hs0
      set z : ℝ := if c = 0 then (Z r).re else (Z r).im with hzdef
      have hH' : |H (r + 1) c| ≤ tw 1024 := (hHb _ hr c hc).trans hOm
      have hH : |H r c| ≤ tw 1024 := (hHb _ hr'.le c hc).trans hOm
      have hL : |L r c| ≤ tw 1024 := (hLb _ hr'.le c hc).trans hOm
      have hu0 := LapRnd121Float.u_pos
      have hL' : |L (r + 1) c| ≤ tw 1000 := by
        refine hs.2.trans ?_
        refine (mul_le_mul_of_nonneg_left hH' hu0.le).trans ?_
        rw [LapRnd118A.u_mul_tw]
        exact LapRnd118A.tw_le (by norm_num)
      have he1 : (6 / 5 : ℝ) * u ^ 2 * |H (r + 1) c| ≤ 2 * tw 918 := by
        have h1 : u * (u * |H (r + 1) c|) ≤ tw 918 := by
          have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hH' hu0.le) hu0.le
          rw [LapRnd118A.u_mul_tw, LapRnd118A.u_mul_tw] at h2
          exact h2.trans (le_of_eq (by norm_num))
        have h3 : 0 ≤ u * (u * |H (r + 1) c|) :=
          mul_nonneg hu0.le (mul_nonneg hu0.le (abs_nonneg _))
        have h4 : (6 / 5 : ℝ) * u ^ 2 * |H (r + 1) c| = (6 / 5 : ℝ) * (u * (u * |H (r + 1) c|)) := by
          ring
        rw [h4]; linarith only [h1, h3]
      have he2 : (2 : ℝ) ^ (-151 : ℤ) * ((201 / 100 : ℝ) * |z| + |H r c| + |L r c|) ≤ tw 875 := by
        have h1 : (3 : ℝ) ≤ tw 1024 := by
          have h2 : (2 : ℝ) ^ (2 : ℤ) ≤ tw 1024 := LapRnd118A.tw_le (by norm_num)
          norm_num only at h2
          linarith only [h2]
        have h3 : (201 / 100 : ℝ) * |z| + |H r c| + |L r c| ≤ tw 1026 := by
          have h4 : tw 1026 = 2 * (2 * tw 1024) := by
            rw [show (1026 : ℤ) = 1024 + 1 + 1 by norm_num, LapRnd118A.tw_double,
              LapRnd118A.tw_double]
          have h5 := LapRnd118A.tw_pos 1024
          linarith only [hz1, hH, hL, h1, h4, h5]
        have h6 : (2 : ℝ) ^ (-151 : ℤ) * tw 1026 = tw 875 := by
          rw [show (875 : ℤ) = -151 + 1026 by norm_num, LapRnd118A.tw_add]
          rfl
        rw [← h6]
        exact mul_le_mul_of_nonneg_left h3 (zpow_nonneg (by norm_num) _)
      have h920 : 2 * tw 918 + tw 875 ≤ tw 920 := by
        have h1 : tw 875 ≤ tw 918 := LapRnd118A.tw_le (by norm_num)
        have h2 : tw 920 = 2 * (2 * tw 918) := by
          rw [show (920 : ℤ) = 918 + 1 + 1 by norm_num, LapRnd118A.tw_double, LapRnd118A.tw_double]
        have h3 := LapRnd118A.tw_pos 918
        linarith only [h1, h2, h3]
      have h944 : 1 + tw 920 ≤ tw 944 := by
        have h1 : (2 : ℝ) ^ (0 : ℤ) ≤ tw 920 := LapRnd118A.tw_le (by norm_num)
        rw [zpow_zero] at h1
        have h2 : tw 921 ≤ tw 944 := LapRnd118A.tw_le (by norm_num)
        have h3 : tw 921 = 2 * tw 920 := by
          rw [show (921 : ℤ) = 920 + 1 by norm_num, LapRnd118A.tw_double]
        linarith only [h1, h2, h3]
      refine ⟨?_, Or.inl hL', hQ'⟩
      have htri : |H (r + 1) c + L (r + 1) c| ≤
          |(H (r + 1) c + L (r + 1) c) - ((H r c + L r c) - z)| + |H r c + L r c| + |z| := by
        have h1 := abs_add_le ((H (r + 1) c + L (r + 1) c) - ((H r c + L r c) - z))
          ((H r c + L r c) - z)
        rw [sub_add_cancel] at h1
        have h2 := abs_sub (H r c + L r c) z
        linarith only [h1, h2]
      push_cast
      linarith only [htri, hs.1, he1, he2, h920, h944, hI.1, hz1]
  intro r hr c hc
  have hI := inv r hr.le c hc
  have hroom' := hroom r hr.le
  exact hstep r hr c hc hI.2.2 (by linarith only [hI.1, hroom']) hI.2.1

end NSOrbit.LapRnd118J
