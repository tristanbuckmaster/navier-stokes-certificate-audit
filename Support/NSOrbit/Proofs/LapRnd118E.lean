import NSOrbit.Statements.Rnd2aB
import NSOrbit.Proofs.Rnd115Main
import NSOrbit.Proofs.LapRnd121Float
import NSOrbit.Proofs.LapRnd147Aux1
import NSOrbit.Proofs.LapRnd147Aux3

open scoped BigOperators Classical
open NSOrbit.Rnd2aDefs
open NSOrbit.Rnd141Aux

namespace NSOrbit.LapRnd118E

lemma low_zero (h l : Float64Val) (hl : l.IsFin) (hb : |l.val| ≤ u * |h.val|)
    (hsmall : |h.val| < (2 : ℝ) ^ (-1022 : ℤ)) : l.val = 0 := by
  obtain ⟨m, e, hm, he, hv⟩ := (LapRnd147Aux1.val_float64 hl).1
  have hlt : |l.val| < (2 : ℝ) ^ (-1074 : ℤ) := by
    refine lt_of_le_of_lt hb ?_
    have h1 : u * |h.val| < u * (2 : ℝ) ^ (-1022 : ℤ) :=
      mul_lt_mul_of_pos_left hsmall (LapRnd121Float.u_pos)
    refine lt_of_lt_of_le h1 ?_
    have h2 : u * (2 : ℝ) ^ (-1022 : ℤ) = (2 : ℝ) ^ (-1075 : ℤ) := by
      unfold u; rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    rw [h2]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  by_contra hne
  have hm0 : m ≠ 0 := by
    intro h0; apply hne; rw [hv, h0]; simp
  have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by
    have : (1 : ℤ) ≤ |m| := Int.one_le_abs hm0
    exact_mod_cast this
  have h2 : (2 : ℝ) ^ (-1074 : ℤ) ≤ |l.val| := by
    rw [hv, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) e)]
    calc (2 : ℝ) ^ (-1074 : ℤ) ≤ (2 : ℝ) ^ e := zpow_le_zpow_right₀ (by norm_num) he
      _ = 1 * (2 : ℝ) ^ e := (one_mul _).symm
      _ ≤ |(m : ℝ)| * (2 : ℝ) ^ e :=
        mul_le_mul_of_nonneg_right h1 (zpow_nonneg (by norm_num) _)
  exact absurd (lt_of_le_of_lt h2 hlt) (lt_irrefl _)

lemma kept_words {ι : Type*} (s : Finset ι) (h l : ι → Float64Val) (R P : ℝ)
    (hl : ∀ i ∈ s, (l i).IsFin) (hb : ∀ i ∈ s, |(l i).val| ≤ u * |(h i).val|)
    (hsum : ∑ i ∈ s, |(h i).val| ≤ R) (hRP : R ≤ P)
    (hnormal : (2 : ℝ) ^ (-1022 : ℤ) ≤ R → R * (1 + u) ≤ P) :
    ∑ i ∈ s, |(h i).val + (l i).val| ≤ P := by
  by_cases hR : (2 : ℝ) ^ (-1022 : ℤ) ≤ R
  · refine le_trans ?_ (hnormal hR)
    have h1 : ∑ i ∈ s, |(h i).val + (l i).val| ≤ ∑ i ∈ s, |(h i).val| * (1 + u) := by
      refine Finset.sum_le_sum fun i hi => ?_
      refine (abs_add_le _ _).trans ?_
      have := hb i hi
      nlinarith only [this]
    rw [← Finset.sum_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hsum (by unfold u; positivity))
  · refine le_trans ?_ (hsum.trans hRP)
    refine Finset.sum_le_sum fun i hi => ?_
    have h1 : |(h i).val| < (2 : ℝ) ^ (-1022 : ℤ) :=
      lt_of_le_of_lt ((Finset.single_le_sum (fun j _ => abs_nonneg (h j).val) hi).trans hsum)
        (not_le.mp hR)
    rw [low_zero (h i) (l i) (hl i hi) (hb i hi) h1, add_zero]

lemma zero_unb : IsFloat64Unbounded 0 := ⟨0, 0, by norm_num, by norm_num, by simp⟩

lemma c51_float : IsFloat64 (1 + (2 : ℝ) ^ (-51 : ℤ)) := by
  have h1 := NSOrbit.Rnd2aDefs.isFloat64_dyadic (2 ^ 51 + 1) (-51) (by norm_num) (by norm_num)
    (by norm_num)
  have h2 : ((2 ^ 51 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-51 : ℤ) = 1 + (2 : ℝ) ^ (-51 : ℤ) := by
    rw [zpow_neg]; push_cast; norm_num
  rwa [h2] at h1

theorem factor_bound (M : ArithModel) (r m : Float64Val) (q n : ℕ) (hq1 : 1 ≤ q) (hq : q < 2 ^ 24)
    (hn1 : 1 ≤ n) (hn : n < 2 ^ 22) (hr : r.IsFin → 0 ≤ r.val) (hm : m.IsFin → 0 ≤ m.val)
    (out : Float64Val)
    (hout : out = M.mul_rn (M.add_rn (M.mul_rn r (f64 (1 + (2 : ℝ) ^ (-51 : ℤ))))
      (M.mul_rn (M.mul_rn (f64 ((2 : ℝ) ^ (-104 : ℤ))) (lit M (q : ℝ)))
        (M.add_rn m (lit M (((q + 1) * n : ℕ) : ℝ))))) sumFactor)
    (hfin : out.IsFin) :
    r.IsFin ∧ m.IsFin ∧ ∃ P : ℝ, r.val ≤ P ∧
      ((2 : ℝ) ^ (-1022 : ℤ) ≤ r.val → r.val * (1 + u) ≤ P) ∧
      P + 4 * u ^ 2 * (q : ℝ) * (m.val + ((q : ℝ) + 1) * (n : ℝ)) ≤ out.val := by
  have hq52 : q ≤ 2 ^ 52 := le_of_lt (lt_of_lt_of_le hq (by norm_num))
  have hL52 : (q + 1) * n ≤ 2 ^ 52 := by
    have h := Nat.mul_le_mul (show q + 1 ≤ 2 ^ 24 by omega) (le_of_lt hn)
    exact h.trans (by norm_num)
  have heta := LapRnd121Float.mul_pow_lit M hq52
  have hL := LapRnd121Float.lit_nat M hL52
  set eta := M.mul_rn (f64 ((2 : ℝ) ^ (-104 : ℤ))) (lit M (q : ℝ)) with heta_def
  set L := lit M (((q + 1) * n : ℕ) : ℝ) with hL_def
  set c := f64 (1 + (2 : ℝ) ^ (-51 : ℤ)) with hc_def
  set P := M.mul_rn r c with hP_def
  set A := M.add_rn m L with hA_def
  set B := M.mul_rn eta A with hB_def
  set C := M.add_rn P B with hC_def
  have hetaf : eta.IsFin := by rw [heta]; trivial
  have hetav : eta.val = (2 : ℝ) ^ (-104 : ℤ) * (q : ℝ) := by rw [heta]; rfl
  have hLf : L.IsFin := by rw [hL]; trivial
  have hLv : L.val = (((q + 1) * n : ℕ) : ℝ) := by rw [hL]; rfl
  have hc_eq : c = .finite (1 + (2 : ℝ) ^ (-51 : ℤ)) c51_float := by
    rw [hc_def, f64, dif_pos c51_float]
  have hcf : c.IsFin := by rw [hc_eq]; trivial
  have hcv : c.val = 1 + (2 : ℝ) ^ (-51 : ℤ) := by rw [hc_eq]; rfl

  have hCf := (LapRnd147Aux3.mul_fin M C sumFactor (hout ▸ hfin)).1
  obtain ⟨hPf, hBf, -⟩ := LapRnd147Aux1.add_fin M P B hCf
  have hAf := (LapRnd147Aux3.mul_fin M eta A hBf).2.1
  have hmf := (LapRnd147Aux1.add_fin M m L hAf).1
  have hrf := (LapRnd147Aux3.mul_fin M r c hPf).1
  have hr0 := hr hrf
  have hm0 := hm hmf
  refine ⟨hrf, hmf, P.val, ?_⟩
  obtain ⟨hmono, -, hfix, -⟩ := (rnd_01 M).1
  have hrn0 : M.rn 0 = 0 := hfix 0 zero_unb
  have hrF : IsFloat64 r.val := LapRnd147Aux1.val_float64 hrf
  have hPv : P.val = M.rn (r.val * (1 + (2 : ℝ) ^ (-51 : ℤ))) := by
    rw [hP_def, (LapRnd147Aux3.mul_fin M r c hPf).2.2, hcv]
  have h51 : (0 : ℝ) ≤ (2 : ℝ) ^ (-51 : ℤ) := zpow_nonneg (by norm_num) _
  have hrP : r.val ≤ P.val := by
    rw [hPv]
    have h := hmono (show r.val ≤ r.val * (1 + (2 : ℝ) ^ (-51 : ℤ)) by nlinarith only [hr0, h51])
    rwa [hfix _ hrF.1] at h
  have hP0 : 0 ≤ P.val := hr0.trans hrP
  have hnormal : (2 : ℝ) ^ (-1022 : ℤ) ≤ r.val → r.val * (1 + u) ≤ P.val := by
    intro hbig
    have h4 : (2 : ℝ) ^ (-51 : ℤ) = 4 * u := by
      unfold u
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num
    have hprod : (2 : ℝ) ^ (-1022 : ℤ) ≤ r.val * c.val := by
      rw [hcv]; exact hbig.trans (by nlinarith only [hr0, h51])
    have h := LapRnd121Float.mul_lo_normal M (nonNegOrInf_of_fin_nonneg hrf hr0)
      (nonNegOrInf_of_fin_nonneg hcf (by rw [hcv]; linarith only [h51])) hPf (Or.inr hprod)
    rw [← hP_def, hcv, h4] at h
    refine le_trans ?_ h
    have hu0 := LapRnd121Float.u_pos
    have hu1 := LapRnd121Float.u_le
    have key : (1 + u) ≤ (1 - u) * (1 + 4 * u) := by nlinarith only [hu0, hu1]
    have := mul_le_mul_of_nonneg_left key hr0
    linarith only [this]
  refine ⟨hrP, hnormal, ?_⟩

  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hq' : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hL1 : (1 : ℝ) ≤ L.val := by
    rw [hLv]; push_cast; nlinarith only [hn', hq']
  have h1F : IsFloat64Unbounded (1 : ℝ) := RoundingBallsAux.isFloat64_one.1
  have hsmall : IsFloat64 ((2 : ℝ) ^ (-104 : ℤ)) :=
    RoundingBallsAux.isFloat64_zpow (-104) (by norm_num) (by norm_num)
  have hAv : A.val = M.rn (m.val + L.val) := (LapRnd147Aux1.add_fin M m L hAf).2.2
  have hA1 : (1 : ℝ) ≤ A.val := by
    rw [hAv]
    have h := hmono (show (1 : ℝ) ≤ m.val + L.val by linarith only [hm0, hL1])
    rwa [hfix _ h1F] at h
  have hlow : (2 : ℝ) ^ (-1022 : ℤ) ≤ (2 : ℝ) ^ (-104 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h104 : (0 : ℝ) < (2 : ℝ) ^ (-104 : ℤ) := zpow_pos (by norm_num) _
  have hetaA : (2 : ℝ) ^ (-104 : ℤ) ≤ eta.val * A.val := by
    rw [hetav]
    have h1 : (2 : ℝ) ^ (-104 : ℤ) * 1 ≤ (2 : ℝ) ^ (-104 : ℤ) * (q : ℝ) :=
      mul_le_mul_of_nonneg_left hq' h104.le
    have h2 := mul_le_mul h1 hA1 zero_le_one (mul_nonneg h104.le (Nat.cast_nonneg q))
    simpa only [mul_one] using h2
  have hBv : B.val = M.rn (eta.val * A.val) := (LapRnd147Aux3.mul_fin M eta A hBf).2.2
  have hB1 : (2 : ℝ) ^ (-104 : ℤ) ≤ B.val := by
    rw [hBv]
    have h := hmono hetaA
    rwa [hfix _ hsmall.1] at h
  have hCv : C.val = M.rn (P.val + B.val) := (LapRnd147Aux1.add_fin M P B hCf).2.2
  have hC1 : (2 : ℝ) ^ (-104 : ℤ) ≤ C.val := by
    rw [hCv]
    have h := hmono (show (2 : ℝ) ^ (-104 : ℤ) ≤ P.val + B.val by linarith only [hP0, hB1])
    rwa [hfix _ hsmall.1] at h
  let e : PosExpr := .add (.leaf P) (.mul (.leaf eta) (.add (.leaf m) (.leaf L)))
  have hev : e.eval M = C := rfl
  have hreg : e.Regular M := by
    refine ⟨⟨hPf, hP0⟩, ⟨⟨hetaf, by rw [hetav]; exact mul_nonneg h104.le (Nat.cast_nonneg q)⟩,
      ⟨⟨hmf, hm0⟩, ⟨hLf, zero_le_one.trans hL1⟩, hAf, Or.inr ?_⟩, hBf, Or.inr (hlow.trans hB1)⟩,
      hCf, Or.inr (hlow.trans hC1)⟩
    exact (hlow.trans (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num))).trans hA1
  have h115 := rnd_115 M e (by simp only [e, PosExpr.ops]; norm_num) hreg
    (Or.inr (by rw [hev]; exact hlow.trans hC1)) (by rw [hev, ← hout]; exact hfin)
  rw [hev, ← hout] at h115
  have hex : e.exact = P.val + eta.val * (m.val + L.val) := rfl
  rw [hex] at h115
  have h4u : 4 * u ^ 2 = (2 : ℝ) ^ (-104 : ℤ) := by
    unfold u
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, ← zpow_natCast ((2 : ℝ) ^ (-53 : ℤ)) 2,
      ← zpow_mul, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  have heq : P.val + 4 * u ^ 2 * (q : ℝ) * (m.val + ((q : ℝ) + 1) * (n : ℝ)) =
      P.val + eta.val * (m.val + L.val) := by
    rw [hetav, hLv, h4u]; push_cast; ring
  rw [heq]
  refine le_trans ?_ h115
  have h31 : (0 : ℝ) ≤ (2 : ℝ) ^ (-31 : ℤ) := zpow_nonneg (by norm_num) _
  have hex0 : 0 ≤ P.val + eta.val * (m.val + L.val) := by
    rw [hetav]
    exact add_nonneg hP0 (mul_nonneg (mul_nonneg h104.le (Nat.cast_nonneg q))
      (add_nonneg hm0 (zero_le_one.trans hL1)))
  nlinarith only [h31, hex0]

end NSOrbit.LapRnd118E
