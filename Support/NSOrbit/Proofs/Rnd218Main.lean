import NSOrbit.Statements.Rnd3aB
import NSOrbit.Proofs.Rnd217Main
import NSOrbit.Proofs.LapRnd219Main

open scoped BigOperators Classical
open NSOrbit.Rnd3a NSOrbit.LapRnd219Aux1 NSOrbit.LapRnd219Aux2 NSOrbit.LapRnd219Main

namespace NSOrbit

theorem rnd_218 : RND_218 := by
  intro M L x f low n hO hx hperp hf hfnn hlong bc hr1 hr2 hr3 He k9 go'
  have hH := rnd_217.1 M L (some n) x hO hx hlong
  have hHe := longHExact_nonneg M (some n) x hx
  obtain ⟨hH0, hH1, hH2, hH3, _⟩ := hH
  obtain ⟨hn0, hn1, hn2, hn3, _⟩ := hHe

  obtain ⟨hb1, hb2, hb3, hell, hLL⟩ := hf.positive
  have hb1' : 0 < f.beta1.val := val_of_flt_zero (hfnn f.beta1 (by simp)).1 hb1
  have hb2' : 0 < f.beta2.val := val_of_flt_zero (hfnn f.beta2 (by simp)).1 hb2
  have hb3' : 0 < f.beta3.val := val_of_flt_zero (hfnn f.beta3 (by simp)).1 hb3
  have hell' : 0 < f.ell.val := val_of_flt_zero (hfnn f.ell (by simp)).1 hell
  have hL' : 0 < f.L.val := val_of_flt_zero (hfnn f.L (by simp)).1 hLL
  have hup := (hfnn f.upsilon (by simp)).2
  have hgo_nn : 0 ≤ go' := by
    change 0 ≤ if low then f.gammaO.val else 0
    split_ifs
    · exact (hfnn f.gammaO (by simp)).2
    · exact le_rfl
  have htail := tail_nonneg M L hO x f hperp hfnn hb1' hb2' hb3'

  have heS := val_nonneg_of_admissible (hx.1 x.eS (by simp))
  have heG := val_nonneg_of_admissible (hx.1 x.eG (by simp))
  have heW := val_nonneg_of_admissible (hx.1 x.eW (by simp))
  have heO := val_nonneg_of_admissible (hx.1 x.eO (by simp))
  have hdW := sqInDomain_of_admissible (hx.1 x.eW (by simp))
  have hdO := sqInDomain_of_admissible (hx.1 x.eO (by simp))
  have hk := kappa9_props M L hO
  have hk9 : (0 : ℝ) ≤ 3 / Real.sqrt 8 := div_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hkl : HasLower 0 (3 / Real.sqrt 8) (kappa9.num M L) := by
    unfold HasLower; rw [pow_zero, one_mul]; exact hk.2
  have hl0 : HasLower 0 (Rnd3aB.longHExact (some n) x).1
      ((longHarmonicTerms (some n) x).h0.num M L) := by
    unfold HasLower; rw [pow_zero, one_mul]; exact hH0
  have hl1 : HasLower 0 (Rnd3aB.longHExact (some n) x).2.1
      ((longHarmonicTerms (some n) x).h1.num M L) := by
    unfold HasLower; rw [pow_zero, one_mul]; exact hH1
  have hl2 : HasLower 0 (Rnd3aB.longHExact (some n) x).2.2.1
      ((longHarmonicTerms (some n) x).h2.num M L) := by
    unfold HasLower; rw [pow_zero, one_mul]; exact hH2
  have hl3 : HasLower 0 (Rnd3aB.longHExact (some n) x).2.2.2.1
      ((longHarmonicTerms (some n) x).h3.num M L) := by
    unfold HasLower; rw [pow_zero, one_mul]; exact hH3
  have hzero : ∀ t : FloatExpr, 0 ≤ t.num M L → HasLower 0 0 (t.num M L) := by
    intro t ht; unfold HasLower; rw [mul_zero]; exact ht
  have nA : 0 ≤ 2 * f.upsilon.val * x.eW.val ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) hup) (sq_nonneg _)
  have nB : 0 ≤ 2 * f.upsilon.val * x.eO.val ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) hup) (sq_nonneg _)
  have nk : 0 ≤ 3 / Real.sqrt 8 * x.eG.val + (Rnd3aB.longHExact (some n) x).2.1 :=
    add_nonneg (mul_nonneg hk9 heG.2) hn1
  refine ⟨?_, ?_, ?_⟩
  ·
    have hX : (FloatExpr.held x.eS + 2 * FloatExpr.held f.upsilon * FloatExpr.sq (FloatExpr.held x.eW)
        + (tailPerp x f).1 + (longHarmonicTerms (some n) x).h0
        + (longHarmonicTerms (some n) x).h2).InRange M L := hr1.1.1
    have hX4 := hX.1
    have hX3 := hX4.1
    have hX2 := hX3.1
    have hT := htail.1 hX3.2.1
    have c1 := fe_two_sq M L hO hup heW.1 hdW hX2.2.1
    have c2 := fe_add M L heS.2 nA (fe_held M L x.eS) c1 hX2
    have c3 := fe_add M L (add_nonneg heS.2 nA) le_rfl c2 (hzero _ hT) hX3
    have c4 := fe_add M L (add_nonneg (add_nonneg heS.2 nA) le_rfl) hn0 c3 hl0 hX4
    have c5 := fe_add M L (add_nonneg (add_nonneg (add_nonneg heS.2 nA) le_rfl) hn0) hn2 c4 hl2 hX
    simp only [add_zero] at c5
    exact upward_ge_of_hasLower M L
      (add_nonneg (add_nonneg (add_nonneg heS.2 nA) hn0) hn2) (by omega) c5 hr1
  ·
    let gammaO : Float64Val := if low then f.gammaO else float64Zero
    have hgo_val : gammaO.val = go' := by
      change (if low then f.gammaO else float64Zero).val = if low then f.gammaO.val else 0
      split_ifs <;> rfl
    have hX : ((kappa9 * FloatExpr.held x.eG + (longHarmonicTerms (some n) x).h1) * FloatExpr.held f.L
        + FloatExpr.held gammaO + (tailPerp x f).2.1).InRange M L := hr2.1.1
    have hX3 := hX.1
    have hX2 := hX3.1
    have hX1 := hX2.1
    have hT := htail.2.1 hX.2.1
    have c1 := fe_mul M L hk9 heG.2 hkl (fe_held M L x.eG) hX1.1
    have c2 := fe_add M L (mul_nonneg hk9 heG.2) hn1 c1 hl1 hX1
    have c3 := fe_mul M L nk hL'.le c2 (fe_held M L f.L) hX2
    have hgl : HasLower 0 go' ((FloatExpr.held gammaO).num M L) := by
      rw [← hgo_val]; exact fe_held M L gammaO
    have c4 := fe_add M L (mul_nonneg nk hL'.le) hgo_nn c3 hgl hX3
    have c5 := fe_add M L (add_nonneg (mul_nonneg nk hL'.le) hgo_nn) le_rfl c4 (hzero _ hT) hX
    simp only [add_zero] at c5
    exact upward_ge_of_hasLower M L
      (add_nonneg (mul_nonneg nk hL'.le) hgo_nn) (by omega) c5 hr2
  ·
    have hX : ((kappa9 * FloatExpr.held x.eG + (longHarmonicTerms (some n) x).h1) / FloatExpr.held f.ell
        + 2 * FloatExpr.held f.upsilon * FloatExpr.sq (FloatExpr.held x.eO)
        + (tailPerp x f).2.2 + (longHarmonicTerms (some n) x).h3).InRange M L := hr3.1.1
    have hX4 := hX.1
    have hX3 := hX4.1
    have hX2 := hX3.1
    have hX1 := hX2.1
    have hT := htail.2.2 hX4.2.1
    have c1 := fe_mul M L hk9 heG.2 hkl (fe_held M L x.eG) hX1.1
    have c2 := fe_add M L (mul_nonneg hk9 heG.2) hn1 c1 hl1 hX1
    have c3 := fe_div M L nk hell' c2 hX2
    have c4 := fe_two_sq M L hO hup heO.1 hdO hX3.2.1
    have c5 := fe_add M L (div_nonneg nk hell'.le) nB c3 c4 hX3
    have c6 := fe_add M L (add_nonneg (div_nonneg nk hell'.le) nB) le_rfl c5 (hzero _ hT) hX4
    have c7 := fe_add M L (add_nonneg (add_nonneg (div_nonneg nk hell'.le) nB) le_rfl) hn3 c6 hl3 hX
    simp only [add_zero] at c7
    exact upward_ge_of_hasLower M L
      (add_nonneg (add_nonneg (div_nonneg nk hell'.le) nB) hn3) (by omega) c7 hr3

end NSOrbit
