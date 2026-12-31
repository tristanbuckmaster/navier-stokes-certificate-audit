import Audit.Common.ExteriorForm.ProofSumOfCells
import Audit.Common.ExteriorForm.Tested

/-!
# `ExteriorForm.md`, step 3: a label that the test at points covers

`theorem Common.ExteriorForm.tested_labels : tested_labels_statement`.

The test for `−ι` is the test for `ι`: the five functions are equal for `ι` and `−ι` (E3), and `p₁`, `p₂` depend on
`|k|` only. So the reality of the field is not needed. At one point the labels give `|∇ω| ≥ p₁|ω|`, `|∇s| ≥ p₂|s|`,
`|ω|² ≤ 2|s|²`, `p₁|v| ≤ |s|`, and the rest is `tested_labels_pointwise`.
-/

namespace Common.ExteriorForm.TestedLabel

open MeasureTheory Set Matrix
open Common.CellForm Common.CellForm.Pars Common.ExteriorForm.SumCells
open scoped ComplexConjugate InnerProductSpace

noncomputable section

/-- The test at points for `−ι` is the test for `ι`. -/
lemma E6_of_neg {G : Globals} {H₀ : ℝ} {nc : ℕ} {cell : Fin nc → CellSpec} {D : Outer} (h3 : E3 G H₀ cell)
    {ι : Label} (h : E6 G H₀ D (-ι)) : E6 G H₀ D ι := by
  have hn : ∀ᵐ x ∂muA (outside H₀), G.w.h0 (-ι) x = G.w.h0 ι x ∧ G.w.e0 (-ι) x = G.w.e0 ι x ∧
      G.w.aω0 (-ι) x = G.w.aω0 ι x ∧ G.w.as0 (-ι) x = G.w.as0 ι x ∧ G.w.av0 (-ι) x = G.w.av0 ι x :=
    ae_mono (muA_mono (out_subset H₀)) (h3.neg ι)
  have hk : |(kOf G.m (-ι) : ℝ)| = |(kOf G.m ι : ℝ)| := by
    have e : kOf G.m (-ι) = -kOf G.m ι := by simp [kOf]
    rw [e, Int.cast_neg, abs_neg]
  unfold E6 at h ⊢
  filter_upwards [h, hn] with x hx e
  obtain ⟨e1, e2, e3, e4, e5⟩ := e
  have q1 : p1 G (-ι) x = p1 G ι x := by unfold p1; rw [hk]
  have q2 : p2 G (-ι) x = p2 G ι x := by unfold p2; rw [hk]
  have qA : calA G D (-ι) x = calA G D ι x := by unfold calA; rw [e1, e2, e3, e4, q1, q2]
  have qV : calV G D (-ι) x = calV G D ι x := by unfold calV; rw [e5]
  rwa [e1, e2, q1, qA, qV] at hx

/-- The integrand of `o_ι^Ω` is not negative, for a label that the test covers. -/
lemma outDens_nonneg {G : Globals} {H₀ : ℝ} {D : Outer} {U : Fld} (hU : Fld.Good G.m quadrant U) {ι : Label}
    (h : E6 G H₀ D ι) : ∀ᵐ x ∂muA (outside H₀), 0 ≤ outDens G D U ι x := by
  have hle := muA_mono (out_subset H₀)
  have hv : ∀ᵐ x ∂muA (outside H₀), x.1 • column (hat U.s ι x) 1 = Nvec (kOf G.m ι) (hat U.v ι x) :=
    ae_mono hle (hU.dtheta_v ι)
  have hs : ∀ᵐ x ∂muA (outside H₀), x.1 • hat U.st ι x = Nfam (kOf G.m ι) (hat U.s ι x) :=
    ae_mono hle (hU.dtheta_s ι)
  unfold E6 at h
  filter_upwards [h, hv, hs, ae_mem_out H₀] with x hx dv ds hm
  obtain ⟨hh, he, σ, hσ, hA, hV, hdisc⟩ := hx
  have hr : 0 < x.1 := hm.1
  set k := kOf G.m ι with hk
  set s := hat U.s ι x with hsdef
  set v := hat U.v ι x with hvdef
  set st := hat U.st ι x with hstdef
  have hp1 : 0 ≤ p1 G ι x := div_nonneg (le_max_right _ _) hr.le
  have hp2 : 0 ≤ p2 G ι x := div_nonneg (le_max_right _ _) hr.le
  have g0 : 0 ≤ gradSq U ι x := by unfold gradSq; positivity
  have g1 : 0 ≤ gradCurlSq U ι x := by unfold gradCurlSq; positivity
  -- `p₂|s| ≤ |∇s|`
  have hGs : p2 G ι x * ‖s‖ ≤ √(gradSq U ι x) := by
    have h1 : p2 G ι x * ‖s‖ ≤ ‖st‖ := by
      unfold p2
      rw [← hk, div_mul_eq_mul_div, div_le_iff₀ hr]
      have h2 := norm_Nfam_ge k s
      rw [← ds, norm_smul, Real.norm_of_nonneg hr.le] at h2
      exact h2.trans_eq (mul_comm _ _)
    have h3 : ‖st‖ ^ 2 ≤ gradSq U ι x := by
      unfold gradSq
      rw [← hstdef]
      linarith [sq_nonneg ‖hat U.sr ι x‖, sq_nonneg ‖hat U.sz ι x‖]
    exact h1.trans ((le_abs_self _).trans (Real.abs_le_sqrt h3))
  -- `p₁|ω| ≤ |∇ω|`
  have hGw : p1 G ι x * ‖curl s‖ ≤ √(gradCurlSq U ι x) := by
    have h1 : p1 G ι x * ‖curl s‖ ≤ ‖curl st‖ := by
      have ec : x.1 • curl st = Nvec k (curl s) := by
        rw [← Alg.curl_Nfam, ← ds, ← Complex.coe_smul x.1 st, ← Complex.coe_smul x.1 (curl st), map_smul]
      unfold p1
      rw [← hk, div_mul_eq_mul_div, div_le_iff₀ hr]
      have h2 := norm_Nvec_ge k (curl s)
      rw [← ec, norm_smul, Real.norm_of_nonneg hr.le] at h2
      rcases le_total (|(k : ℝ)| - 1) 0 with h0 | h0
      · rw [max_eq_right h0, zero_mul]
        exact mul_nonneg (norm_nonneg _) hr.le
      · rw [max_eq_left h0]
        exact h2.trans_eq (mul_comm _ _)
    have h3 : ‖curl st‖ ^ 2 ≤ gradCurlSq U ι x := by
      unfold gradCurlSq
      rw [← hstdef]
      linarith [sq_nonneg ‖curl (hat U.sr ι x)‖, sq_nonneg ‖curl (hat U.sz ι x)‖]
    exact h1.trans ((le_abs_self _).trans (Real.abs_le_sqrt h3))
  -- `p₁|v| ≤ |s|`
  have hVS : p1 G ι x * ‖v‖ ≤ ‖s‖ := by
    unfold p1
    rw [← hk, div_mul_eq_mul_div, div_le_iff₀ hr]
    have h2 := Alg.norm_le_of_dtheta dv
    rw [abs_of_pos hr] at h2
    rcases le_total (|(k : ℝ)| - 1) 0 with h0 | h0
    · rw [max_eq_right h0, zero_mul]
      exact mul_nonneg (norm_nonneg _) hr.le
    · rw [max_eq_left h0]
      exact h2.trans_eq (mul_comm _ _)
  have key := tested_labels_pointwise (h := G.w.h0 ι x) (e := G.w.e0 ι x) (aω := G.w.aω0 ι x)
    (as := G.w.as0 ι x) (av := G.w.av0 ι x) (lam := D.lamP x) (g0 := D.g0P x) (g1 := D.g1P x) (κ := κo)
    (ℓ := D.ℓ x) (p₁ := p1 G ι x) (p₂ := p2 G ι x) (σ := σ) (Gs := √(gradSq U ι x))
    (Gw := √(gradCurlSq U ι x)) (S := ‖s‖) (W := ‖curl s‖) (V := ‖v‖) hh he hσ hA hV hdisc hp1 hp2
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hGw hGs (norm_curl_sq_le s) hVS
  rw [Real.sq_sqrt g0, Real.sq_sqrt g1] at key
  unfold outDens offDens
  simp only [sub_zero]
  exact key

end

end Common.ExteriorForm.TestedLabel

namespace Common.ExteriorForm

open MeasureTheory
open Common.CellForm TestedLabel

/-- **Step 3.** A label that the test at points covers, itself or its negative: the integrand of `o_ι^Ω` is not
negative. -/
theorem tested_labels : tested_labels_statement := by
  intro G H₀ nc cell U P D _ hU _ h3 _ ι hE
  have h6 : E6 G H₀ D ι := hE.elim id (E6_of_neg h3)
  have h := outDens_nonneg hU h6
  exact ⟨h, integral_nonneg_of_ae h⟩

end Common.ExteriorForm

#print axioms Common.ExteriorForm.tested_labels
