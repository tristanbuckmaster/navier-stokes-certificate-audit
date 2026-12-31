import Mathlib
import NSOrbit.Statements.Rnd1bA
import NSOrbit.Proofs.Rnd01Main
import NSOrbit.Proofs.Rnd18Main

namespace NSOrbit

open NSOrbit.Rnd1b

theorem rnd_31 : RND_31 := by
  intro M L A prec v x hi lo rv hrv hup hflt hA hmem hhi hlo hrad
  rcases hi with ⟨h, hh⟩ | _ | _ | _
  · rcases lo with ⟨l, hl⟩ | _ | _ | _
    · have h01 := rnd_01 M
      obtain ⟨⟨hmono, _, hfix, _⟩, hgrid, _, hrel, hadd⟩ := h01
      have hu_eq : u = (2 : ℝ) ^ (-53 : ℤ) := rfl
      have heta_eq : etaMin = (2 : ℝ) ^ (-1074 : ℤ) := rfl
      have hu_pos : (0 : ℝ) < u := by rw [hu_eq]; positivity
      have heta_pos : (0 : ℝ) < etaMin := by rw [heta_eq]; positivity
      have h2u_pow : 4 * u * (2 : ℝ) ^ (-1022 : ℤ) = 2 * etaMin := by
        rw [hu_eq, heta_eq]
        have h1 : (4 : ℝ) * (2 : ℝ) ^ (-53 : ℤ) * (2 : ℝ) ^ (-1022 : ℤ) =
            (2 : ℝ) ^ (2 : ℤ) * (2 : ℝ) ^ (-53 : ℤ) * (2 : ℝ) ^ (-1022 : ℤ) := by norm_num
        rw [h1, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        have h2 : (2 : ℝ) * (2 : ℝ) ^ (-1074 : ℤ) =
            (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (-1074 : ℤ) := by norm_num
        rw [h2, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        norm_num
      have h1024_unb : IsFloat64Unbounded (1024 * etaMin) := by
        have hg := hgrid (-1074) 1024 (by norm_num) (by
          rw [abs_of_nonneg (by positivity)]
          have : (1024 : ℝ) ≤ (2 : ℝ) ^ (53 : ℤ) := by norm_num
          have hp : (0 : ℝ) < (2 : ℝ) ^ (-1074 : ℤ) := by positivity
          calc (1024 : ℝ) * (2 : ℝ) ^ (-1074 : ℤ)
              ≤ (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ (-1074 : ℤ) := mul_le_mul_of_nonneg_right this hp.le
            _ = (2 : ℝ) ^ ((-1074 : ℤ) + 53) := by
                rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring_nf)
        simpa [heta_eq] using hg
      have hsub1 : ArbMem (x - h) (A.subFloat prec v h) := hA.subFloat_mem prec v h x hmem
      have hsub2 : ArbMem (x - h - l) (A.subFloat prec (A.subFloat prec v h) l) :=
        hA.subFloat_mem prec (A.subFloat prec v h) l (x - h) hsub1
      have habs_mem : ArbMem |x - h - l| (A.absBall (A.subFloat prec (A.subFloat prec v h) l)) :=
        hA.absBall_mem _ (x - h - l) hsub2
      set b := A.absBall (A.subFloat prec (A.subFloat prec v h) l)
      set y : ℝ := L.arbUpper b
      have hy_ge : |x - h - l| ≤ y := hup b.1 b.2 (le_trans (abs_nonneg _) habs_mem) |x - h - l| habs_mem
      have hy_nn : 0 ≤ y := le_trans (abs_nonneg _) hy_ge
      have hrad' : M.add_rn (M.mul_rn (heldOfReal (L.arbFloat y)) float64OneAddPow2Neg50)
          (heldRat M (1 / 10 ^ 320)) = .finite rv hrv := hrad
      set fval := L.arbFloat y
      have h10_320_le : 1024 * etaMin ≤ (1 / 10 ^ 320 : ℝ) := by
        rw [heta_eq]
        have h5_40 : (5 : ℝ) ^ 40 ≤ (2 : ℝ) ^ 93 := by norm_num
        have h5_320 : (5 : ℝ) ^ 320 ≤ (2 : ℝ) ^ 744 := by
          calc (5 : ℝ) ^ 320 = ((5 : ℝ) ^ 40) ^ 8 := by rw [← pow_mul]
            _ ≤ ((2 : ℝ) ^ 93) ^ 8 := pow_le_pow_left₀ (by positivity) h5_40 8
            _ = (2 : ℝ) ^ 744 := by rw [← pow_mul]
        have hnum : (1024 : ℝ) * (10 : ℝ) ^ 320 ≤ (2 : ℝ) ^ (1074 : ℕ) := by
          calc (1024 : ℝ) * (10 : ℝ) ^ 320
              = (2 : ℝ) ^ 10 * ((2 : ℝ) ^ 320 * (5 : ℝ) ^ 320) := by
                rw [show (1024 : ℝ) = (2 : ℝ) ^ 10 by norm_num,
                    show (10 : ℝ) = 2 * 5 by norm_num, mul_pow]
            _ = (2 : ℝ) ^ 330 * (5 : ℝ) ^ 320 := by rw [← mul_assoc, ← pow_add]
            _ ≤ (2 : ℝ) ^ 330 * (2 : ℝ) ^ 744 := mul_le_mul_of_nonneg_left h5_320 (by positivity)
            _ = (2 : ℝ) ^ 1074 := by rw [← pow_add]
        rw [show (-1074 : ℤ) = -(1074 : ℕ) by norm_num, zpow_neg, zpow_natCast]
        rw [le_div_iff₀ (by positivity)]
        calc (1024 : ℝ) * ((2 : ℝ) ^ 1074)⁻¹ * (10 : ℝ) ^ 320
            = ((1024 : ℝ) * (10 : ℝ) ^ 320) / (2 : ℝ) ^ 1074 := by ring
          _ ≤ 1 := by rwa [div_le_one (by positivity)]
      have hq_mem : IsFloat64 (M.rn ((1 / 10 ^ 320 : ℚ) : ℝ)) := by
        have hle : M.rn ((1 / 10 ^ 320 : ℚ) : ℝ) ≤ omegaMax := by
          have h1 : ((1 / 10 ^ 320 : ℚ) : ℝ) ≤ 1 := by
            push_cast
            rw [one_div]
            exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10))
          have h2 : M.rn 1 = 1 := hfix 1 (by
            simpa using (RoundingBallsAux.isFloat64_zpow 0 (by norm_num) (by norm_num)).1)
          have h3 : M.rn ((1 / 10 ^ 320 : ℚ) : ℝ) ≤ 1 := by rw [← h2]; exact hmono h1
          have h4 : (1 : ℝ) ≤ omegaMax := by
            have h := (RoundingBallsAux.isFloat64_zpow 1 (by norm_num) (by norm_num)).2
            rw [zpow_one, abs_of_nonneg (by norm_num)] at h
            linarith
          linarith
        have hge : 0 ≤ M.rn ((1 / 10 ^ 320 : ℚ) : ℝ) := by
          have h0 : M.rn 0 = 0 := hfix 0 (by
            have hg := hgrid 0 0 (by norm_num) (by norm_num)
            simpa using hg)
          rw [← h0]; exact hmono (by norm_num)
        exact ⟨M.rn_mem _, by rw [abs_of_nonneg hge]; exact hle⟩
      have hcv : heldRat M (1 / 10 ^ 320) = .finite (M.rn ((1 / 10 ^ 320 : ℚ) : ℝ)) hq_mem := by
        unfold heldRat roundRNVal
        rw [dif_pos hq_mem.2]
      rw [hcv] at hrad'
      have hc_rn_ge : 1024 * etaMin ≤ M.rn ((1 / 10 ^ 320 : ℚ) : ℝ) := by
        have hq_cast : ((1 / 10 ^ 320 : ℚ) : ℝ) = 1 / (10 : ℝ) ^ 320 := by push_cast; ring
        calc 1024 * etaMin = M.rn (1024 * etaMin) := (hfix _ h1024_unb).symm
          _ ≤ M.rn ((1 / 10 ^ 320 : ℚ) : ℝ) := hmono (by rwa [hq_cast])
      have hc_rn_nn : 0 ≤ M.rn ((1 / 10 ^ 320 : ℚ) : ℝ) := by linarith
      unfold heldOfReal at hrad'
      split_ifs at hrad' with hf_fin hf_pos hf_neg
      · cases hw : M.mul_rn (.finite fval hf_fin) float64OneAddPow2Neg50 with
        | nan => rw [hw] at hrad'; simp [ArithModel.add_rn_eq, ieeeAdd] at hrad'
        | posInf => rw [hw] at hrad'; simp [ArithModel.add_rn_eq, ieeeAdd] at hrad'
        | negInf => rw [hw] at hrad'; simp [ArithModel.add_rn_eq, ieeeAdd] at hrad'
        | finite w hw_fin =>
          rw [hw] at hrad'
          rw [M.add_rn_eq] at hrad'
          simp only [ieeeAdd, roundRNVal] at hrad'
          split_ifs at hrad' with hrv_b hrv_pos
          · have hrv_eq : M.rn (w + M.rn ((1 / 10 ^ 320 : ℚ) : ℝ)) = rv := by injection hrad'
            rw [← hrv_eq]
            have h1f : IsFloat64 (1 + (2 : ℝ) ^ (-50 : ℤ)) := by
              refine ⟨?_, ?_⟩
              · have hg := hgrid (-50) (2 ^ 50 + 1) (by norm_num) (by
                  rw [abs_of_nonneg (by positivity)]
                  have h1 : ((2 ^ 50 + 1 : ℤ) : ℝ) ≤ (2 : ℝ) ^ (53 : ℤ) := by norm_num
                  have hp : (0 : ℝ) < (2 : ℝ) ^ (-50 : ℤ) := by positivity
                  calc ((2 ^ 50 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-50 : ℤ)
                      ≤ (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ (-50 : ℤ) := mul_le_mul_of_nonneg_right h1 hp.le
                    _ = (2 : ℝ) ^ ((-50 : ℤ) + 53) := by
                        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring_nf)
                have heq : ((2 ^ 50 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-50 : ℤ) = 1 + (2 : ℝ) ^ (-50 : ℤ) := by
                  norm_num
                rwa [heq] at hg
              · rw [abs_of_nonneg (by positivity)]
                have h := (RoundingBallsAux.isFloat64_zpow 1 (by norm_num) (by norm_num)).2
                rw [zpow_one, abs_of_nonneg (by norm_num)] at h
                have hneg : (2 : ℝ) ^ (-50 : ℤ) ≤ 1 := by norm_num
                linarith
            have hone_eq : float64OneAddPow2Neg50 = .finite (1 + (2 : ℝ) ^ (-50 : ℤ)) h1f := rfl
            by_cases hcase : (2 : ℝ) ^ (-1022 : ℤ) ≤ y
            ·
              have hfy : |fval - y| ≤ 2 * u * y := by
                have := (hflt y).1 (by rwa [abs_of_nonneg hy_nn])
                rwa [abs_of_nonneg hy_nn] at this
              have hf_ge : (1 - 2 * u) * y ≤ fval := by
                have := (abs_le.mp hfy).1; linarith
              have hf_nn : 0 ≤ fval := by
                have : 0 ≤ 1 - 2 * u := by rw [hu_eq]; norm_num
                exact le_trans (mul_nonneg this hy_nn) hf_ge
              rw [M.mul_rn_eq, hone_eq] at hw
              simp only [ieeeMul, roundRNVal] at hw
              split_ifs at hw with hwb hwpos
              · have hw_eq : M.rn (fval * (1 + (2 : ℝ) ^ (-50 : ℤ))) = w := by injection hw
                have h8u : (2 : ℝ) ^ (-50 : ℤ) = 8 * u := by rw [hu_eq]; norm_num
                have hprod_ge : (1 - 2 * u) * (1 + 8 * u) * y ≤ fval * (1 + (2 : ℝ) ^ (-50 : ℤ)) := by
                  rw [h8u]
                  have h18 : 0 ≤ 1 + 8 * u := by linarith
                  nlinarith
                have hnn : 0 ≤ fval * (1 + (2 : ℝ) ^ (-50 : ℤ)) := by
                  rw [h8u]; exact mul_nonneg hf_nn (by linarith)
                have hprod_ge_sub : (2 : ℝ) ^ (-1022 : ℤ) ≤ |fval * (1 + (2 : ℝ) ^ (-50 : ℤ))| := by
                  rw [abs_of_nonneg hnn]
                  have hcoeff : 1 ≤ (1 - 2 * u) * (1 + 8 * u) := by rw [hu_eq]; norm_num
                  nlinarith
                have hrel_w := (hrel (fval * (1 + (2 : ℝ) ^ (-50 : ℤ)))).1 (Or.inl hprod_ge_sub)
                rw [abs_of_nonneg hnn] at hrel_w
                have hw_ge_y : y + 2 * etaMin ≤ w := by
                  rw [← hw_eq]
                  have h1 : (1 - u) * (fval * (1 + (2 : ℝ) ^ (-50 : ℤ))) ≤
                      M.rn (fval * (1 + (2 : ℝ) ^ (-50 : ℤ))) := by
                    have := (abs_le.mp hrel_w).1; linarith
                  have h2 : (1 + 4 * u) ≤ (1 - u) * (1 - 2 * u) * (1 + 8 * u) := by
                    rw [hu_eq]; norm_num
                  have h1u : 0 ≤ 1 - u := by rw [hu_eq]; norm_num
                  have hstep : (1 + 4 * u) * y ≤ (1 - u) * (fval * (1 + (2 : ℝ) ^ (-50 : ℤ))) := by
                    calc (1 + 4 * u) * y
                        ≤ (1 - u) * (1 - 2 * u) * (1 + 8 * u) * y := mul_le_mul_of_nonneg_right h2 hy_nn
                      _ = (1 - u) * ((1 - 2 * u) * (1 + 8 * u) * y) := by ring
                      _ ≤ (1 - u) * (fval * (1 + (2 : ℝ) ^ (-50 : ℤ))) := mul_le_mul_of_nonneg_left hprod_ge h1u
                  have h4u : 4 * u * (2 : ℝ) ^ (-1022 : ℤ) ≤ 4 * u * y :=
                    mul_le_mul_of_nonneg_left hcase (by linarith)
                  linarith
                calc |x - h - l| + 2 * etaMin ≤ y + 2 * etaMin := by linarith
                  _ ≤ w := hw_ge_y
                  _ = M.rn w := (hfix w hw_fin.1).symm
                  _ ≤ M.rn (w + M.rn ((1 / 10 ^ 320 : ℚ) : ℝ)) := hmono (by linarith)
            ·
              push Not at hcase
              have hfy : |fval - y| ≤ etaMin := (hflt y).2 (by rwa [abs_of_nonneg hy_nn])
              have hf_ge : y - etaMin ≤ fval := by
                have := (abs_le.mp hfy).1; linarith
              have hf_le : fval ≤ y + etaMin := by
                have := (abs_le.mp hfy).2; linarith
              by_cases hfn : 0 ≤ fval
              · have hf_le_w : fval ≤ w :=
                  (rnd_18 M).2 fval (1 + (2 : ℝ) ^ (-50 : ℤ)) w hf_fin h1f hw_fin hfn
                    (by linarith [show (0 : ℝ) < (2 : ℝ) ^ (-50 : ℤ) by positivity])
                    (by rwa [hone_eq] at hw)
                have hw_upper : w ≤ (2 : ℝ) ^ (-1022 : ℤ) * 2 := by
                  rw [M.mul_rn_eq, hone_eq] at hw
                  simp only [ieeeMul, roundRNVal] at hw
                  split_ifs at hw with hwb hwpos
                  · have hw_eq : M.rn (fval * (1 + (2 : ℝ) ^ (-50 : ℤ))) = w := by injection hw
                    rw [← hw_eq]
                    have h8u : (2 : ℝ) ^ (-50 : ℤ) = 8 * u := by rw [hu_eq]; norm_num
                    have hprod_le : fval * (1 + (2 : ℝ) ^ (-50 : ℤ)) ≤ (2 : ℝ) ^ (-1022 : ℤ) * (3 / 2) := by
                      rw [h8u]
                      have heta_lt : etaMin ≤ (2 : ℝ) ^ (-1022 : ℤ) / 8 := by
                        rw [heta_eq]
                        have : (2 : ℝ) ^ (-1074 : ℤ) = (2 : ℝ) ^ (-1022 : ℤ) * (2 : ℝ) ^ (-52 : ℤ) := by
                          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
                        rw [this]
                        have : (2 : ℝ) ^ (-52 : ℤ) ≤ 1 / 8 := by norm_num
                        nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (-1022 : ℤ) by positivity]
                      have h18 : 1 + 8 * u ≤ 4 / 3 := by rw [hu_eq]; norm_num
                      nlinarith
                    have h2m_unb : IsFloat64Unbounded ((2 : ℝ) ^ (-1022 : ℤ) * 2) := by
                      have h := (RoundingBallsAux.isFloat64_zpow (-1021) (by norm_num) (by norm_num)).1
                      have heq : (2 : ℝ) ^ (-1022 : ℤ) * 2 = (2 : ℝ) ^ (-1021 : ℤ) := by
                        conv_lhs => arg 2; rw [← zpow_one (2 : ℝ)]
                        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
                        norm_num
                      rwa [heq]
                    calc M.rn (fval * (1 + (2 : ℝ) ^ (-50 : ℤ)))
                        ≤ M.rn ((2 : ℝ) ^ (-1022 : ℤ) * 2) :=
                          hmono (le_trans hprod_le (by linarith [show (0 : ℝ) < (2 : ℝ) ^ (-1022 : ℤ) by positivity]))
                      _ = (2 : ℝ) ^ (-1022 : ℤ) * 2 := hfix _ h2m_unb
                have hsum_exact : w + 1020 * etaMin ≤ M.rn (w + 1024 * etaMin) := by
                  by_cases hsm : |w + 1024 * etaMin| ≤ (2 : ℝ) ^ (-1021 : ℤ)
                  · have hzero := (hadd w (1024 * etaMin) hw_fin.1 h1024_unb).2.2.2.2 hsm
                    linarith
                  · push Not at hsm
                    have hpos : 0 ≤ w + 1024 * etaMin := by linarith
                    have hle : w + 1024 * etaMin ≤ (2 : ℝ) ^ (-1020 : ℤ) := by
                      have : (1024 : ℝ) * etaMin ≤ (2 : ℝ) ^ (-1022 : ℤ) := by
                        rw [heta_eq]
                        have : (1024 : ℝ) ≤ (2 : ℝ) ^ (52 : ℤ) := by norm_num
                        have hp : (0 : ℝ) < (2 : ℝ) ^ (-1074 : ℤ) := by positivity
                        calc (1024 : ℝ) * (2 : ℝ) ^ (-1074 : ℤ)
                            ≤ (2 : ℝ) ^ (52 : ℤ) * (2 : ℝ) ^ (-1074 : ℤ) :=
                              mul_le_mul_of_nonneg_right this hp.le
                          _ = (2 : ℝ) ^ (-1022 : ℤ) := by
                              rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
                      have h4 : (2 : ℝ) ^ (-1022 : ℤ) * 4 = (2 : ℝ) ^ (-1020 : ℤ) := by
                        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num,
                            ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
                        norm_num
                      linarith
                    have hrel_s := (hrel (w + 1024 * etaMin)).1 (Or.inl (by
                      rw [abs_of_nonneg hpos]
                      have : (2 : ℝ) ^ (-1022 : ℤ) ≤ (2 : ℝ) ^ (-1021 : ℤ) :=
                        zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)
                      rw [abs_of_nonneg hpos] at hsm
                      linarith))
                    rw [abs_of_nonneg hpos] at hrel_s
                    have herr : u * (w + 1024 * etaMin) ≤ 4 * etaMin := by
                      rw [hu_eq, heta_eq]
                      have h4 : (2 : ℝ) ^ (-53 : ℤ) * (2 : ℝ) ^ (-1020 : ℤ) = 2 * (2 : ℝ) ^ (-1074 : ℤ) := by
                        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
                        conv_rhs => arg 1; rw [← zpow_one (2 : ℝ)]
                        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
                        norm_num
                      nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (-53 : ℤ) by positivity]
                    have := (abs_le.mp hrel_s).1
                    linarith
                calc |x - h - l| + 2 * etaMin ≤ y + 2 * etaMin := by linarith
                  _ ≤ fval + 3 * etaMin := by linarith
                  _ ≤ w + 1020 * etaMin := by linarith
                  _ ≤ M.rn (w + 1024 * etaMin) := hsum_exact
                  _ ≤ M.rn (w + M.rn ((1 / 10 ^ 320 : ℚ) : ℝ)) := hmono (by linarith)
              · push Not at hfn
                rw [M.mul_rn_eq, hone_eq] at hw
                simp only [ieeeMul, roundRNVal] at hw
                split_ifs at hw with hwb hwpos
                · have hw_eq : M.rn (fval * (1 + (2 : ℝ) ^ (-50 : ℤ))) = w := by injection hw
                  have h8u : (2 : ℝ) ^ (-50 : ℤ) = 8 * u := by rw [hu_eq]; norm_num
                  have hprod_ge : -2 * etaMin ≤ fval * (1 + (2 : ℝ) ^ (-50 : ℤ)) := by
                    rw [h8u]
                    have : (1 + 8 * u : ℝ) ≤ 2 := by rw [hu_eq]; norm_num
                    nlinarith
                  have hw_ge : -2 * etaMin ≤ w := by
                    rw [← hw_eq]
                    calc -2 * etaMin = M.rn (-2 * etaMin) := (hfix _ (by
                            have hg := hgrid (-1074) (-2) (by norm_num) (by
                              have : (2 : ℝ) ≤ (2 : ℝ) ^ (53 : ℤ) := by norm_num
                              push_cast
                              rw [show |(-2 : ℝ) * (2 : ℝ) ^ (-1074 : ℤ)| = 2 * (2 : ℝ) ^ (-1074 : ℤ) by
                                rw [abs_of_neg (by linarith [show (0 : ℝ) < (2 : ℝ) ^ (-1074 : ℤ) by positivity])]; ring]
                              have hp : (0 : ℝ) < (2 : ℝ) ^ (-1074 : ℤ) := by positivity
                              calc (2 : ℝ) * (2 : ℝ) ^ (-1074 : ℤ)
                                  ≤ (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ (-1074 : ℤ) :=
                                    mul_le_mul_of_nonneg_right this hp.le
                                _ = (2 : ℝ) ^ ((-1074 : ℤ) + 53) := by
                                    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring_nf)
                            simpa [heta_eq] using hg)).symm
                      _ ≤ M.rn (fval * (1 + (2 : ℝ) ^ (-50 : ℤ))) := hmono hprod_ge
                  have hw_le : w ≤ 0 := by
                    rw [← hw_eq]
                    have h0 : M.rn 0 = 0 := hfix 0 (by
                      have hg := hgrid 0 0 (by norm_num) (by norm_num)
                      simpa using hg)
                    rw [← h0]
                    exact hmono (by nlinarith [show (0 : ℝ) < 1 + (2 : ℝ) ^ (-50 : ℤ) by positivity])
                  have hsum_exact : M.rn (w + 1024 * etaMin) = w + 1024 * etaMin := by
                    have hzero := (hadd w (1024 * etaMin) hw_fin.1 h1024_unb).2.2.2.2 (by
                      have hp : 1024 * etaMin ≤ (2 : ℝ) ^ (-1021 : ℤ) := by
                        rw [heta_eq]
                        have : (1024 : ℝ) ≤ (2 : ℝ) ^ (53 : ℤ) := by norm_num
                        have h2p : (0 : ℝ) < (2 : ℝ) ^ (-1074 : ℤ) := by positivity
                        calc (1024 : ℝ) * (2 : ℝ) ^ (-1074 : ℤ)
                            ≤ (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ (-1074 : ℤ) :=
                              mul_le_mul_of_nonneg_right this h2p.le
                          _ = (2 : ℝ) ^ (-1021 : ℤ) := by
                              rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
                      rw [abs_le]; constructor <;> linarith)
                    linarith
                  calc |x - h - l| + 2 * etaMin ≤ y + 2 * etaMin := by linarith
                    _ ≤ w + 1024 * etaMin := by linarith
                    _ = M.rn (w + 1024 * etaMin) := hsum_exact.symm
                    _ ≤ M.rn (w + M.rn ((1 / 10 ^ 320 : ℚ) : ℝ)) := hmono (by linarith)
      · have hp : (0 : ℝ) < 1 + (2 ^ 50 : ℝ)⁻¹ := by positivity
        simp [ArithModel.mul_rn_eq, ieeeMul, ArithModel.add_rn_eq, ieeeAdd, float64OneAddPow2Neg50, hp, hp.ne'] at hrad'
      · have hp : (0 : ℝ) < 1 + (2 ^ 50 : ℝ)⁻¹ := by positivity
        simp [ArithModel.mul_rn_eq, ieeeMul, ArithModel.add_rn_eq, ieeeAdd, float64OneAddPow2Neg50, hp, hp.ne'] at hrad'
      · simp [ArithModel.mul_rn_eq, ieeeMul, ArithModel.add_rn_eq, ieeeAdd] at hrad'
    · exact absurd hlo (by simp [Float64Val.IsFin])
    · exact absurd hlo (by simp [Float64Val.IsFin])
    · exact absurd hlo (by simp [Float64Val.IsFin])
  · exact absurd hhi (by simp [Float64Val.IsFin])
  · exact absurd hhi (by simp [Float64Val.IsFin])
  · exact absurd hhi (by simp [Float64Val.IsFin])

end NSOrbit
