import NSOrbit.Statements.Rnd5aA
import NSOrbit.Proofs.Rnd400V2Main
import NSOrbit.Proofs.Rnd201Main
import NSOrbit.Proofs.Rnd01Main

open NSOrbit NSOrbit.Rnd3a NSOrbit.Rnd5a NSOrbit.Rnd5aA

namespace NSOrbit.Rnd401Main

private lemma margin_spec (M : ArithModel) (L : ArithLibsV5) :
    (margin M).IsFin ∧ (margin M).val = 1 + 90072 * u := by
  have h := (rnd_201 M L).2.2.2.2.2.2.1
  have h1_is : IsFloat64 (1 : ℝ) := by
    simpa using RoundingBallsAux.isFloat64_zpow 0 (by norm_num) (by norm_num)
  have hrn1 : toFloat M 1 = float64One := by
    have h01 := (rnd_01 M).1.2.2.1 1 h1_is.1
    unfold toFloat roundRNVal float64One
    rw [dif_pos (h01.symm ▸ h1_is.2)]
    congr 1
  have he11 : FloatExpr.eval M L (1e-11 : FloatExpr) = c11 M := by
    change FloatExpr.eval M L (FloatExpr.lit ((OfScientific.ofScientific 1 true 11 : ℚ) : ℝ)) = c11 M
    simp only [c11, FloatExpr.eval, toFloat]
    congr 1
    norm_num
  simpa [margin, FloatExpr.eval, FloatExpr.num, hrn1, he11] using h

private lemma hasCount_zero (x : ℝ) : HasCount 0 x x :=
  ⟨1, by simp, by simp, by ring⟩

private lemma u_pos : (0 : ℝ) < u := by unfold u; positivity

private lemma u_le_e15 : u ≤ 1 / 10 ^ 15 := by unfold u; norm_num

private lemma inv_margin_le :
    (1 + 90072 * u)⁻¹ ≤ 1 - 90072 * u + 90072 ^ 2 * u ^ 2 := by
  have hp : 0 < 1 + 90072 * u := by positivity [u_pos]
  rw [inv_le_iff_one_le_mul₀ hp]
  have h3 : 0 ≤ 90072 ^ 3 * u ^ 3 := by positivity [u_pos]
  have heq : (1 - 90072 * u + 90072 ^ 2 * u ^ 2) * (1 + 90072 * u) = 1 + 90072 ^ 3 * u ^ 3 := by
    ring
  linarith

private lemma part_b_coeff {k : ℕ} (hk : k ≤ 50000) :
    (1 + ((k : ℝ) + 1) * u + 2 * ((k : ℝ) + 1) ^ 2 * u ^ 2) *
      (1 - 90072 * u + 90072 ^ 2 * u ^ 2) ≤
    1 - (90060 - (k : ℝ)) * u := by
  set t : ℝ := (k : ℝ) + 1
  have ht_nn : 0 ≤ t := by positivity
  have ht_le : t ≤ 50001 := by
    have : (k : ℝ) ≤ 50000 := by exact_mod_cast hk
    linarith
  have hu_nn : 0 ≤ u := u_pos.le
  have h_inv_pos : 0 ≤ 1 - 90072 * u + 90072 ^ 2 * u ^ 2 := by
    have : 90072 * u ≤ 1 := by linarith [u_le_e15]
    nlinarith [sq_nonneg u]
  have h_fac1 : 1 + t * u + 2 * t ^ 2 * u ^ 2 ≤ 1 + (t + 1) * u := by
    have h2 : 2 * t ^ 2 * u ≤ 1 := by
      have ht2 : t ^ 2 ≤ 50001 ^ 2 := by nlinarith
      nlinarith [u_le_e15]
    have := mul_le_mul_of_nonneg_right h2 hu_nn
    linarith
  have h_fac2 : 1 - 90072 * u + 90072 ^ 2 * u ^ 2 ≤ 1 - 90071 * u := by
    have h2 : 90072 ^ 2 * u ≤ 1 := by nlinarith [u_le_e15]
    have := mul_le_mul_of_nonneg_right h2 hu_nn
    linarith
  have h_prod : (1 + t * u + 2 * t ^ 2 * u ^ 2) * (1 - 90072 * u + 90072 ^ 2 * u ^ 2) ≤
      (1 + (t + 1) * u) * (1 - 90071 * u) :=
    mul_le_mul h_fac1 h_fac2 h_inv_pos (by positivity)
  have h_final : (1 + (t + 1) * u) * (1 - 90071 * u) ≤ 1 - (90060 - (k : ℝ)) * u := by
    have hneg : 0 ≤ (t + 1) * 90071 * u ^ 2 := by positivity
    have heq : (1 + (t + 1) * u) * (1 - 90071 * u) =
        1 - (90069 - (k : ℝ)) * u - (t + 1) * 90071 * u ^ 2 := by
      dsimp only [t]; ring
    rw [heq]
    linarith [u_pos]
  exact le_trans h_prod h_final

end NSOrbit.Rnd401Main

namespace NSOrbit

theorem rnd_401 : RND_401 := by
  intro M L site k X X' hX hXfin hk hXc
  obtain ⟨hm_fin, hm_val⟩ := Rnd401Main.margin_spec M L
  have hm_pos : 0 < (margin M).val := by rw [hm_val]; positivity [Rnd401Main.u_pos]
  have hm_nn : 0 ≤ (margin M).val := hm_pos.le
  have hk_r : (k : ℝ) ≤ 50000 := by exact_mod_cast hk
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hk1_u : ((k + 1 : ℕ) : ℝ) * u ≤ 1 / 10 ^ 3 := by
    push_cast
    have := mul_le_mul_of_nonneg_right (show (k : ℝ) + 1 ≤ 50001 by linarith) Rnd401Main.u_pos.le
    linarith [Rnd401Main.u_le_e15]
  have h400 := rnd_400_v2
  refine ⟨?_, ?_, ?_⟩
  ·
    intro hrange
    have hcnt := (h400.1 M k 0 X (margin M).val X' (margin M) hX hm_nn hXfin hm_fin hXc
      (Rnd401Main.hasCount_zero _)).1 hrange
    rw [show k + 0 + 1 = k + 1 by omega] at hcnt
    rcases hcnt with ⟨r, hrlo, _, hreq⟩
    have hbern := (h400.2.2.2.2.2 (k + 1) hk1_u).1
    have hr_ge : 1 - ((k : ℝ) + 1) * u ≤ r :=
      le_trans (by push_cast at hbern; exact hbern) hrlo
    have hcoeff : 1 + (90070 - (k : ℝ)) * u ≤ (1 - ((k : ℝ) + 1) * u) * (1 + 90072 * u) := by
      have hu_le : ((k : ℝ) + 1) * 90072 * u ≤ 1 := by
        have := mul_le_mul_of_nonneg_right (show (k : ℝ) + 1 ≤ 50001 by linarith) Rnd401Main.u_pos.le
        nlinarith [Rnd401Main.u_le_e15]
      have := mul_le_mul_of_nonneg_right hu_le Rnd401Main.u_pos.le
      nlinarith
    have h1 : (1 + (90070 - (k : ℝ)) * u) * X ≤ (M.mul_rn X' (margin M)).val := by
      rw [hreq, hm_val]
      have hprod : 1 + (90070 - (k : ℝ)) * u ≤ r * (1 + 90072 * u) :=
        le_trans hcoeff (mul_le_mul_of_nonneg_right hr_ge (by positivity [Rnd401Main.u_pos]))
      calc (1 + (90070 - (k : ℝ)) * u) * X
          ≤ r * (1 + 90072 * u) * X := mul_le_mul_of_nonneg_right hprod hX
        _ = X * (1 + 90072 * u) * r := by ring
    have h2 : X ≤ (1 + (90070 - (k : ℝ)) * u) * X := by
      have h0 : 0 ≤ (90070 - (k : ℝ)) * u := mul_nonneg (by linarith) Rnd401Main.u_pos.le
      have h0X := mul_nonneg h0 hX
      linarith
    exact ⟨h1, le_trans h2 h1⟩
  ·
    intro hrange
    have hcnt := (h400.1 M k 0 X (margin M).val X' (margin M) hX hm_nn hXfin hm_fin hXc
      (Rnd401Main.hasCount_zero _)).2 hm_pos hrange
    rw [show k + 0 + 1 = k + 1 by omega] at hcnt
    rcases hcnt with ⟨r, _, hrhi, hreq⟩
    have hinv_bd := (h400.2.2.2.2.2 (k + 1) hk1_u).2
    have hr_le : r ≤ 1 + ((k : ℝ) + 1) * u + 2 * ((k : ℝ) + 1) ^ 2 * u ^ 2 :=
      le_trans hrhi (by push_cast at hinv_bd; exact hinv_bd)
    have h1 : (M.div_rn X' (margin M)).val ≤ (1 - (90060 - (k : ℝ)) * u) * X := by
      rw [hreq, hm_val]
      have hprod : r * (1 + 90072 * u)⁻¹ ≤ 1 - (90060 - (k : ℝ)) * u := by
        have hpos_r : 0 ≤ 1 + ((k : ℝ) + 1) * u + 2 * ((k : ℝ) + 1) ^ 2 * u ^ 2 := by
          positivity [Rnd401Main.u_pos]
        have hinv_nn : 0 ≤ (1 + 90072 * u)⁻¹ := by positivity [Rnd401Main.u_pos]
        calc r * (1 + 90072 * u)⁻¹
            ≤ (1 + ((k : ℝ) + 1) * u + 2 * ((k : ℝ) + 1) ^ 2 * u ^ 2) *
                (1 - 90072 * u + 90072 ^ 2 * u ^ 2) :=
                mul_le_mul hr_le Rnd401Main.inv_margin_le hinv_nn hpos_r
          _ ≤ 1 - (90060 - (k : ℝ)) * u := Rnd401Main.part_b_coeff hk
      calc X / (1 + 90072 * u) * r
          = r * (1 + 90072 * u)⁻¹ * X := by ring
        _ ≤ (1 - (90060 - (k : ℝ)) * u) * X := mul_le_mul_of_nonneg_right hprod hX
    have h2 : (1 - (90060 - (k : ℝ)) * u) * X ≤ X := by
      have h0 : 0 ≤ (90060 - (k : ℝ)) * u := mul_nonneg (by linarith) Rnd401Main.u_pos.le
      have h0X := mul_nonneg h0 hX
      linarith
    exact ⟨h1, le_trans h1 h2⟩
  ·
    intro hL
    have hcnt := hL.powInt_count site (margin M).val 2 hm_nn (Or.inl rfl)
    rcases hcnt with ⟨r, hrlo, _, hreq⟩
    have hbern := (h400.2.2.2.2.2 8 (by unfold u; norm_num)).1
    have hr_ge : 1 - 8 * u ≤ r := by push_cast at hbern; linarith
    change 1 + 180000 * u ≤ L.powIntHost site (margin M).val ((2 : ℕ) : ℤ)
    rw [hreq, hm_val]
    have h1 : (1 - 8 * u) * (1 + 90072 * u) ^ 2 ≤ r * (1 + 90072 * u) ^ 2 :=
      mul_le_mul_of_nonneg_right hr_ge (sq_nonneg _)
    have h2 : 1 + 180000 * u ≤ (1 - 8 * u) * (1 + 90072 * u) ^ 2 := by
      unfold u; norm_num
    linarith

end NSOrbit
