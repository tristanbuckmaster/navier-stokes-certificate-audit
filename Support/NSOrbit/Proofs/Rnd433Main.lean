import NSOrbit.Statements.Rnd5aC
import NSOrbit.Proofs.Rnd205Main

open NSOrbit.Rnd5a

namespace NSOrbit

theorem rnd_433 : RND_433 := by
  intro M n g t1 _ht1_fin ht1_nn ht1_lt hg fac f hcov hmul_fin
  refine ⟨hcov, fun j => ?_⟩
  have h1mt_pos : 0 < 1 - t1.val := by linarith
  have h1mt_le : 1 - t1.val ≤ 1 := by linarith
  have hf_ge_one : 1 ≤ f := by
    have hsq_pos : 0 < (1 - t1.val) ^ 2 := by positivity
    have hsq_le : (1 - t1.val) ^ 2 ≤ 1 := by nlinarith
    have hdiv_ge : 1 ≤ 1 / (1 - t1.val) ^ 2 := (one_le_div hsq_pos).mpr hsq_le
    linarith
  have h1mu_pos : (0 : ℝ) < 1 - (2 : ℝ) ^ (-53 : ℤ) := by norm_num
  have hfac_ge_one : 1 ≤ fac.val := by
    have hf_eq : f = fac.val * (1 - (2 : ℝ) ^ (-53 : ℤ)) := rfl
    have h1mu_lt : (1 : ℝ) - (2 : ℝ) ^ (-53 : ℤ) < 1 := by norm_num
    nlinarith
  have hfac_fin : fac.IsFin := by
    cases h : fac with
    | finite _ _ => trivial
    | posInf =>
      simp only [h, Float64Val.val] at hfac_ge_one
      linarith
    | negInf =>
      simp only [h, Float64Val.val] at hfac_ge_one
      linarith
    | nan =>
      simp only [h, Float64Val.val] at hfac_ge_one
      linarith
  rcases hg j with ⟨hgj_fin, hgj_nn, hgj_case⟩
  have hmul_val := Rnd205Main.mul_rn_val M hfac_fin hgj_fin (hmul_fin j)
  have hf_le : f * (g j).val ≤ (M.mul_rn fac (g j)).val := by
    rcases hgj_case with hzero | hge
    · rw [hmul_val, hzero, mul_zero, mul_zero]
      have h0 := M.rn_nearest 0 0 RoundingBallsAux.isFloat64_zero.1
      rw [sub_zero, sub_zero, abs_zero, abs_le] at h0
      linarith
    · have hprod_nn : 0 ≤ fac.val * (g j).val := mul_nonneg (by linarith) hgj_nn
      have hprod_ge : (2 : ℝ) ^ (-1022 : ℤ) ≤ fac.val * (g j).val := by
        have htiny : (2 : ℝ) ^ (-1022 : ℤ) ≤ tiny1000 := by
          unfold tiny1000
          exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)
        nlinarith
      have herr := Rnd205Main.rn_rel_err_of_ge M (by rwa [abs_of_nonneg hprod_nn])
      rw [abs_of_nonneg hprod_nn] at herr
      have hlo : (1 - u) * (fac.val * (g j).val) ≤ M.rn (fac.val * (g j).val) := by
        linarith [(abs_le.mp herr).1]
      rw [hmul_val]
      have hu_eq : u = (2 : ℝ) ^ (-53 : ℤ) := rfl
      have hf_eq : f = fac.val * (1 - (2 : ℝ) ^ (-53 : ℤ)) := rfl
      have hfeq : f * (g j).val = (1 - u) * (fac.val * (g j).val) := by
        rw [hu_eq, hf_eq]; ring
      linarith [hlo, hfeq]
  exact ⟨le_trans (mul_nonneg (by linarith) hgj_nn) hf_le, hf_le⟩

end NSOrbit
