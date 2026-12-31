import Audit.Common.ExteriorForm.ProofSumOfCells

/-!
# `ExteriorForm.md`, step 2: single labels (b)

`theorem Common.ExteriorForm.single_labels : single_labels_statement`.

At one point the potential is at least the mean part `s̄·𝓛_{G00} v` minus the three own terms `λ°|ω|²`,
`½κ°g₁°ℓ|s|²`, `½κ°g₁°|v|²/ℓ`. The mean `G00` joins no two labels: at almost every position Parseval over the angles
turns it into a sum over the labels, and each term is at least `−κ°g₀°|s_ι||v_ι|`. The other three terms become sums
over the labels by Parseval over the region.
-/

namespace Common.ExteriorForm.Single

open MeasureTheory Set Matrix Filter UnitAddTorus
open Common.CellForm Common.CellForm.Pars Common.ExteriorForm.SumCells
open scoped ComplexConjugate InnerProductSpace ENNReal Topology

noncomputable section

/-! ## The potential for a real `G` -/

lemma re_potDens (S : Mat) (G : Matrix (Fin 3) (Fin 3) ℝ) (s : Fam) (v : Vec) :
    (potDens S (ofRealMat G) s v s v).re
      = -(⟪curl s, Matrix.toEuclideanLin S (curl s)⟫_ℂ).re + (⟪s, Lpot (ofRealMat G) v⟫_ℂ).re := by
  have h : ∀ z : ℂ, ((1 / 2 : ℂ) * z).re = z.re / 2 := by
    intro z
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]
    ring
  unfold potDens
  rw [inner_LpotT, Complex.add_re, Complex.add_re, Complex.neg_re, h, h, Complex.conj_re]
  ring

/-! ## Small tools -/

lemma int_weight {A : Set Pos} {c : Pos → ℝ} (hc : BddFun A c) {X : Type*} [NormedAddCommGroup X]
    {F : Pos × Ang → X} (hF : MemLp F 2 (muT A)) : Integrable (fun p => c p.1 * ‖F p‖ ^ 2) (muT A) := by
  obtain ⟨hcm, B, hB⟩ := hc
  have hcm' : AEStronglyMeasurable (fun p : Pos × Ang => c p.1) ((muA A).prod angVol) := hcm.comp_fst
  have hB' : ∀ᵐ p ∂(muA A).prod angVol, ‖c p.1‖ ≤ B := Measure.quasiMeasurePreserving_fst.ae hB
  have h0 : Integrable (fun p => ‖F p‖ ^ 2) ((muA A).prod angVol) := integrable_normSq hF
  exact h0.bdd_mul hcm' hB'

/-! ## The mean of `G` -/

/-- `G00` has trace 0 at almost every position of the outside. -/
lemma ae_trace_G00 {H₀ : ℝ} {nc : ℕ} {cell : Fin nc → CellSpec} {P : Profile} {D : Outer}
    (h5 : E5 H₀ cell P D) {B : ℝ}
    (hB : ∀ᵐ p ∂muT (outside H₀), opNorm (P.cS p) ≤ B ∧ opNorm (P.cG p) ≤ B) :
    ∀ᵐ x ∂muA (outside H₀), (P.G00 x).trace = 0 := by
  have hle := muT_mono (out_subset H₀)
  have htr : ∀ᵐ p ∂(muA (outside H₀)).prod angVol, (P.G p).trace = 0 := by
    have h : ∀ᵐ p ∂muT (outside H₀), (P.S p).IsSymm ∧ (P.G p).trace = 0 := ae_mono hle h5.symm
    exact h.mono fun _ h => h.2
  have hbd : ∀ᵐ p ∂(muA (outside H₀)).prod angVol, ∀ i, |P.G p i i| ≤ B := by
    refine hB.mono fun p hp i => ?_
    have h := (Alg.norm_entry_le_opNorm (P.cG p) i i).trans hp.2
    rwa [show P.cG p i i = ((P.G p i i : ℝ) : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs] at h
  have hm : ∀ i, AEStronglyMeasurable (fun p => P.G p i i) ((muA (outside H₀)).prod angVol) := fun i => by
    have h : AEStronglyMeasurable P.G (muT (outside H₀)) := h5.meas.2.1.mono_measure hle
    exact (continuous_id.matrix_elem i i).comp_aestronglyMeasurable h
  have hms : ∀ᵐ x ∂muA (outside H₀), ∀ i, AEStronglyMeasurable (fun θ => P.G (x, θ) i i) angVol :=
    ae_all_iff.2 fun i => (hm i).prodMk_left
  filter_upwards [Measure.ae_ae_of_ae_prod htr, Measure.ae_ae_of_ae_prod hbd, hms] with x h1 h2 h3
  have hi : ∀ i, Integrable (fun θ => P.G (x, θ) i i) angVol := fun i =>
    Integrable.of_bound (h3 i) B (h2.mono fun θ h => by rw [Real.norm_eq_abs]; exact h i)
  show ∑ i, ∫ θ, P.G (x, θ) i i ∂angVol = 0
  rw [← integral_finsetSum _ fun i _ => hi i]
  exact integral_eq_zero_of_ae (h1.mono fun θ h => h)

/-- The entries of `G00`, as a measurable function of the position. -/
lemma meas_G00 {H₀ : ℝ} {nc : ℕ} {cell : Fin nc → CellSpec} {P : Profile} {D : Outer} (h5 : E5 H₀ cell P D) :
    AEStronglyMeasurable (fun x => ofRealMat (P.G00 x)) (muA (outside H₀)) := by
  have hle := muT_mono (out_subset H₀)
  have h : AEStronglyMeasurable P.G (muT (outside H₀)) := h5.meas.2.1.mono_measure hle
  have he : ∀ i j : Fin 3, AEStronglyMeasurable (fun x => ∫ θ, P.G (x, θ) i j ∂angVol) (muA (outside H₀)) := by
    intro i j
    have h1 : AEStronglyMeasurable (fun p => P.G p i j) ((muA (outside H₀)).prod angVol) :=
      (continuous_id.matrix_elem i j).comp_aestronglyMeasurable h
    exact h1.integral_prod_right'
  have hg : AEStronglyMeasurable (fun (x : Pos) (i j : Fin 3) => ∫ θ, P.G (x, θ) i j ∂angVol)
      (muA (outside H₀)) :=
    (aemeasurable_pi_lambda _ fun i => aemeasurable_pi_lambda _ fun j =>
      (he i j).aemeasurable).aestronglyMeasurable
  have hc : Continuous fun g : Fin 3 → Fin 3 → ℝ => ofRealMat (Matrix.of g) :=
    continuous_ofRealMat.comp continuous_id
  have h2 := hc.comp_aestronglyMeasurable hg
  exact h2

/-! ## The inequality -/

/-- What step 2 takes from one label. -/
def rest (D : Outer) (U : Fld) (ι : Label) (x : Pos) : ℝ :=
  D.lamP x * ‖curl (hat U.s ι x)‖ ^ 2 + κo * D.g1P x * D.ℓ x / 2 * ‖hat U.s ι x‖ ^ 2
    + κo * D.g1P x / D.ℓ x / 2 * ‖hat U.v ι x‖ ^ 2 + κo * D.g0P x * (‖hat U.s ι x‖ * ‖hat U.v ι x‖)

lemma outDens_eq (G : Globals) (D : Outer) (U : Fld) (ι : Label) (x : Pos) :
    outDens G D U ι x = ownDens G.w U ι x - rest D U ι x := by
  simp only [outDens, offDens, ownDens, rest]
  ring

/-- The integrals of `o_ι^Ω` exist and have a sum over all labels. -/
lemma intSum_outDens {G : Globals} {H₀ : ℝ} (hH : 0 < H₀) {nc : ℕ} {cell : Fin nc → CellSpec} {U : Fld}
    {P : Profile} {D : Outer} (hU : Fld.Good G.m quadrant U) (h3 : E3 G H₀ cell) (h5 : E5 H₀ cell P D) :
    IntSum (outside H₀) (outDens G D U) := by
  have hle := muT_mono (out_subset H₀)
  obtain ⟨B, hB, _⟩ := profile_out hH h5
  obtain ⟨m1, m2, m3, m4⟩ := h5.D_meas
  have hlam : BddFun (outside H₀) D.lamP := ⟨m1, B, hB.mono fun _ h => h.1⟩
  have hg0 : BddFun (outside H₀) D.g0P := ⟨m2, B, hB.mono fun _ h => h.2.1⟩
  have h1 : BddFun (outside H₀) fun x => D.g1P x * D.ℓ x := ⟨m3.mul m4, B, hB.mono fun _ h => h.2.2.2.1⟩
  have h2 : BddFun (outside H₀) fun x => D.g1P x / D.ℓ x :=
    ⟨(m3.aemeasurable.div m4.aemeasurable).aestronglyMeasurable, B, hB.mono fun _ h => h.2.2.2.2⟩
  have h0 : BddWeight (outside H₀) fun _ _ => (0 : ℝ) :=
    BddWeight.const (a := fun _ => (0 : ℝ)) ⟨0, fun _ => by simp⟩
  exact intSum_offDens (weights_out hH h3) hlam hg0 h1 h2 h0 h0 h0 (hU.v2.mono_measure hle)
    (hU.s2.mono_measure hle) (hU.sr2.mono_measure hle) (hU.st2.mono_measure hle) (hU.sz2.mono_measure hle)

/-- `𝒫_tr(U, U) + Σ_ι ∫ rest_ι ≥ 0` on the outside. -/
lemma pot_ge {G : Globals} {H₀ : ℝ} (hH : 0 < H₀) {nc : ℕ} {cell : Fin nc → CellSpec} {U : Fld}
    {P : Profile} {D : Outer} (hU : Fld.Good G.m quadrant U) (h5 : E5 H₀ cell P D) :
    0 ≤ Ptr P (outside H₀) U.pair U.pair + ∑' ι : Label, ∫ x, rest D U ι x ∂muA (outside H₀) := by
  have hle := muT_mono (out_subset H₀)
  have hs : MemLp U.s 2 (muT (outside H₀)) := hU.s2.mono_measure hle
  have hv : MemLp U.v 2 (muT (outside H₀)) := hU.v2.mono_measure hle
  obtain ⟨B, hB, hP⟩ := profile_out hH h5
  obtain ⟨m1, m2, m3, m4⟩ := h5.D_meas
  have hB0 : ∀ᵐ x ∂muA (outside H₀), 0 ≤ D.g0P x ∧ D.g0P x ≤ max B 0 ∧ 0 ≤ D.g1P x ∧ 0 < D.ℓ x := by
    filter_upwards [hB, h5.D_sign] with x h s
    exact ⟨s.1, ((le_abs_self _).trans h.2.1).trans (le_max_left _ _), s.2.1, s.2.2⟩
  -- the three own terms
  have hlam : BddFun (outside H₀) D.lamP := ⟨m1, B, hB.mono fun _ h => h.1⟩
  have h1 : BddFun (outside H₀) fun x => D.g1P x * D.ℓ x := ⟨m3.mul m4, B, hB.mono fun _ h => h.2.2.2.1⟩
  have h2 : BddFun (outside H₀) fun x => D.g1P x / D.ℓ x :=
    ⟨(m3.aemeasurable.div m4.aemeasurable).aestronglyMeasurable, B, hB.mono fun _ h => h.2.2.2.2⟩
  have c2 : BddFun (outside H₀) fun x => κo * D.g1P x * D.ℓ x / 2 :=
    ((BddFun.const (κo / 2)).mul h1).of_eq fun _ => by ring
  have c3 : BddFun (outside H₀) fun x => κo * D.g1P x / D.ℓ x / 2 :=
    ((BddFun.const (κo / 2)).mul h2).of_eq fun _ => by ring
  have c4 : BddFun (outside H₀) fun x => κo * D.g0P x :=
    (BddFun.const κo).mul ⟨m2, B, hB.mono fun _ h => h.2.1⟩
  have S1 := hasSum_weight_normSq hlam curl hs
  have S2 := hasSum_weight_normSq c2 (LinearMap.id : Fam →ₗ[ℂ] Fam) hs
  have S3 := hasSum_weight_normSq c3 (LinearMap.id : Vec →ₗ[ℂ] Vec) hv
  simp only [LinearMap.id_coe, id_eq] at S2 S3
  have I1 := intSum_weight_curlSq hlam.weight hs
  have I2 := intSum_weight_sq c2.weight hs
  have I3 := intSum_weight_sq c3.weight hv
  have I4 := intSum_weight_norm_mul c4.weight (LinearMap.id : Fam →ₗ[ℂ] Fam) (LinearMap.id : Vec →ₗ[ℂ] Vec) hs hv
  simp only [LinearMap.id_coe, id_eq] at I4
  set r4 : Label → Pos → ℝ := fun ι x => κo * D.g0P x * (‖hat U.s ι x‖ * ‖hat U.v ι x‖) with hr4
  have hrest : ∑' ι : Label, ∫ x, rest D U ι x ∂muA (outside H₀)
      = (∫ p, D.lamP p.1 * ‖curl (U.s p)‖ ^ 2 ∂muT (outside H₀))
        + (∫ p, κo * D.g1P p.1 * D.ℓ p.1 / 2 * ‖U.s p‖ ^ 2 ∂muT (outside H₀))
        + (∫ p, κo * D.g1P p.1 / D.ℓ p.1 / 2 * ‖U.v p‖ ^ 2 ∂muT (outside H₀))
        + ∑' ι : Label, ∫ x, r4 ι x ∂muA (outside H₀) := by
    have e : ∀ ι : Label, ∫ x, rest D U ι x ∂muA (outside H₀)
        = (∫ x, D.lamP x * ‖curl (hat U.s ι x)‖ ^ 2 ∂muA (outside H₀))
          + (∫ x, κo * D.g1P x * D.ℓ x / 2 * ‖hat U.s ι x‖ ^ 2 ∂muA (outside H₀))
          + (∫ x, κo * D.g1P x / D.ℓ x / 2 * ‖hat U.v ι x‖ ^ 2 ∂muA (outside H₀))
          + ∫ x, r4 ι x ∂muA (outside H₀) := by
      intro ι
      have j1 := I1.1 ι
      have j2 := I2.1 ι
      have j3 := I3.1 ι
      have j4 := I4.1 ι
      have j12 : Integrable (fun x => D.lamP x * ‖curl (hat U.s ι x)‖ ^ 2
          + κo * D.g1P x * D.ℓ x / 2 * ‖hat U.s ι x‖ ^ 2) (muA (outside H₀)) := j1.add j2
      have j123 : Integrable (fun x => D.lamP x * ‖curl (hat U.s ι x)‖ ^ 2
          + κo * D.g1P x * D.ℓ x / 2 * ‖hat U.s ι x‖ ^ 2
          + κo * D.g1P x / D.ℓ x / 2 * ‖hat U.v ι x‖ ^ 2) (muA (outside H₀)) := j12.add j3
      unfold rest
      rw [integral_add j123 j4, integral_add j12 j3, integral_add j1 j2]
    rw [tsum_congr e, ((I1.2.add I2.2).add I3.2).tsum_add I4.2, (I1.2.add I2.2).tsum_add I3.2,
      I1.2.tsum_add I2.2, S1.tsum_eq, S2.tsum_eq, S3.tsum_eq]
  -- the mean part
  set m : Pos × Ang → ℝ := fun p => (⟪U.s p, Lpot (ofRealMat (P.G00 p.1)) (U.v p)⟫_ℂ).re with hm
  have hmean : ∀ᵐ p ∂muT (outside H₀), opNorm (ofRealMat (P.G00 p.1)) ≤ D.g0P p.1 :=
    Measure.quasiMeasurePreserving_fst.ae h5.mean
  have hBp : ∀ᵐ p ∂muT (outside H₀), 0 ≤ D.g0P p.1 ∧ D.g0P p.1 ≤ max B 0 ∧ 0 ≤ D.g1P p.1 ∧ 0 < D.ℓ p.1 :=
    Measure.quasiMeasurePreserving_fst.ae hB0
  have hmm : AEStronglyMeasurable m (muT (outside H₀)) := by
    have h1 : AEStronglyMeasurable (fun p : Pos × Ang => ofRealMat (P.G00 p.1)) (muT (outside H₀)) :=
      (meas_G00 h5).comp_fst
    have h2 : AEStronglyMeasurable (fun p => Lpot (ofRealMat (P.G00 p.1)) (U.v p)) (muT (outside H₀)) := by
      have h := cont_Lpot.comp_aestronglyMeasurable (h1.prodMk hv.1)
      exact h
    have h3 := Complex.continuous_re.comp_aestronglyMeasurable (hs.1.inner (𝕜 := ℂ) h2)
    exact h3
  have hmi : Integrable m (muT (outside H₀)) := by
    refine ((integrable_norm_mul hs hv).const_mul (3 / √2 * max B 0)).mono' hmm ?_
    filter_upwards [hmean, hBp] with p a b
    have h1 : ‖Lpot (ofRealMat (P.G00 p.1)) (U.v p)‖ ≤ 3 / √2 * max B 0 * ‖U.v p‖ :=
      (norm_Lpot_le _ _).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (a.trans b.2.1) (by positivity)) (norm_nonneg _))
    rw [Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    exact (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans_eq (by ring)
  have j1 : Integrable (fun p => D.lamP p.1 * ‖curl (U.s p)‖ ^ 2) (muT (outside H₀)) :=
    int_weight hlam (memLp_lin curl hs)
  have j2 := int_weight c2 hs
  have j3 := int_weight c3 hv
  have stepA : (∫ p, m p ∂muT (outside H₀))
      - ((∫ p, D.lamP p.1 * ‖curl (U.s p)‖ ^ 2 ∂muT (outside H₀))
        + (∫ p, κo * D.g1P p.1 * D.ℓ p.1 / 2 * ‖U.s p‖ ^ 2 ∂muT (outside H₀))
        + (∫ p, κo * D.g1P p.1 / D.ℓ p.1 / 2 * ‖U.v p‖ ^ 2 ∂muT (outside H₀)))
      ≤ Ptr P (outside H₀) U.pair U.pair := by
    have j12 : Integrable (fun p => D.lamP p.1 * ‖curl (U.s p)‖ ^ 2
        + κo * D.g1P p.1 * D.ℓ p.1 / 2 * ‖U.s p‖ ^ 2) (muT (outside H₀)) := j1.add j2
    have j123 : Integrable (fun p => D.lamP p.1 * ‖curl (U.s p)‖ ^ 2
        + κo * D.g1P p.1 * D.ℓ p.1 / 2 * ‖U.s p‖ ^ 2
        + κo * D.g1P p.1 / D.ℓ p.1 / 2 * ‖U.v p‖ ^ 2) (muT (outside H₀)) := j12.add j3
    have jm : Integrable (fun p => m p - (D.lamP p.1 * ‖curl (U.s p)‖ ^ 2
        + κo * D.g1P p.1 * D.ℓ p.1 / 2 * ‖U.s p‖ ^ 2
        + κo * D.g1P p.1 / D.ℓ p.1 / 2 * ‖U.v p‖ ^ 2)) (muT (outside H₀)) := hmi.sub j123
    rw [← integral_add j1 j2, ← integral_add j12 j3, ← integral_sub hmi j123]
    have hpot : PInt P.cS P.cG (outside H₀) U.pair U.pair :=
      pInt_of_bounded hv hs (h5.meas.1.mono_measure hle) (h5.meas.2.1.mono_measure hle) hP
    refine integral_mono_ae jm (Integrable.re hpot) ?_
    have htr : ∀ᵐ p ∂muT (outside H₀), (P.G00 p.1).trace = 0 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_trace_G00 h5 hP)
    have htrG : ∀ᵐ p ∂muT (outside H₀), (P.S p).IsSymm ∧ (P.G p).trace = 0 := ae_mono hle h5.symm
    filter_upwards [h5.pointwise, htr, htrG, hBp] with p a t0 t1 b
    show m p - _ ≤ (potDens (P.cS p) (P.cG p) (U.s p) (U.v p) (U.s p) (U.v p)).re
    rw [show P.cG p = ofRealMat (P.G p) from rfl, re_potDens]
    have esplit : ofRealMat (P.G p) = ofRealMat (P.G p - P.G00 p.1) + ofRealMat (P.G00 p.1) := by
      ext i j
      simp [ofRealMat]
    have e2 : (⟪U.s p, Lpot (ofRealMat (P.G p)) (U.v p)⟫_ℂ).re
        = (⟪U.s p, Lpot (ofRealMat (P.G p - P.G00 p.1)) (U.v p)⟫_ℂ).re + m p := by
      rw [esplit, map_add, LinearMap.add_apply, inner_add_right, Complex.add_re]
    rw [e2]
    have hS : (⟪curl (U.s p), Matrix.toEuclideanLin (P.cS p) (curl (U.s p))⟫_ℂ).re
        ≤ D.lamP p.1 * ‖curl (U.s p)‖ ^ 2 := Alg.re_inner_ofRealMat_le a.1 _
    have htr' : (P.G p - P.G00 p.1).trace = 0 := by rw [Matrix.trace_sub, t1.2, t0, sub_zero]
    have hG' : |(⟪U.s p, Lpot (ofRealMat (P.G p - P.G00 p.1)) (U.v p)⟫_ℂ).re|
        ≤ κo * D.g1P p.1 * (‖U.s p‖ * ‖U.v p‖) := by
      refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
      have h1 : ‖Lpot (ofRealMat (P.G p - P.G00 p.1)) (U.v p)‖ ≤ κo * D.g1P p.1 * ‖U.v p‖ :=
        (norm_Lpot_le_real _ htr' _).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a.2 (Real.sqrt_nonneg _)) (norm_nonneg _))
      exact (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans_eq (by ring)
    have hsplit : κo * D.g1P p.1 * (‖U.s p‖ * ‖U.v p‖)
        ≤ κo * D.g1P p.1 * D.ℓ p.1 / 2 * ‖U.s p‖ ^ 2 + κo * D.g1P p.1 / D.ℓ p.1 / 2 * ‖U.v p‖ ^ 2 := by
      have hl : 0 < D.ℓ p.1 := b.2.2.2
      have hk : 0 ≤ κo * D.g1P p.1 := mul_nonneg (Real.sqrt_nonneg _) b.2.2.1
      have h1 : ‖U.s p‖ * ‖U.v p‖ ≤ (D.ℓ p.1 * ‖U.s p‖ ^ 2 + ‖U.v p‖ ^ 2 / D.ℓ p.1) / 2 := by
        have h2 : 0 ≤ (D.ℓ p.1 * ‖U.s p‖ - ‖U.v p‖) ^ 2 / D.ℓ p.1 := div_nonneg (sq_nonneg _) hl.le
        have h3 : (D.ℓ p.1 * ‖U.s p‖ - ‖U.v p‖) ^ 2 / D.ℓ p.1
            = D.ℓ p.1 * ‖U.s p‖ ^ 2 + ‖U.v p‖ ^ 2 / D.ℓ p.1 - 2 * (‖U.s p‖ * ‖U.v p‖) := by
          field_simp
          ring
        linarith
      refine (mul_le_mul_of_nonneg_left h1 hk).trans_eq ?_
      ring
    have := (abs_le.1 hG').1
    linarith
  -- the mean part, label by label
  have stepB : -(∑' ι : Label, ∫ x, r4 ι x ∂muA (outside H₀)) ≤ ∫ p, m p ∂muT (outside H₀) := by
    have hmi' : Integrable m ((muA (outside H₀)).prod angVol) := hmi
    have hr4nn : ∀ᵐ x ∂muA (outside H₀), ∀ ι : Label, 0 ≤ r4 ι x := by
      filter_upwards [hB0] with x h ι
      exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) h.1) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have hsumr : ∀ᵐ x ∂muA (outside H₀), Summable fun ι : Label => r4 ι x := by
      filter_upwards [ae_summable_norm_mul hs hv] with x h
      exact h.mul_left _
    have htsum : ∫ x, ∑' ι : Label, r4 ι x ∂muA (outside H₀)
        = ∑' ι : Label, ∫ x, r4 ι x ∂muA (outside H₀) := by
      refine (integral_tsum_of_summable_integral_norm I4.1 ?_).symm
      refine I4.2.congr fun ι => integral_congr_ae ?_
      filter_upwards [hr4nn] with x h
      exact (Real.norm_of_nonneg (h ι)).symm
    have hmeasT : AEStronglyMeasurable (fun x => ∑' ι : Label, r4 ι x) (muA (outside H₀)) := by
      refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset Label))
        (f := fun t x => ∑ ι ∈ t, r4 ι x)
        (fun t => Finset.aestronglyMeasurable_fun_sum t fun ι _ => (I4.1 ι).1) ?_
      filter_upwards [hsumr] with x h
      exact h.hasSum
    have hdom : Integrable (fun x => κo * max B 0 / 2
        * ((∫ θ, ‖U.s (x, θ)‖ ^ 2 ∂angVol) + ∫ θ, ‖U.v (x, θ)‖ ^ 2 ∂angVol)) (muA (outside H₀)) :=
      ((integrable_normSq_slice hs).add (integrable_normSq_slice hv)).const_mul _
    have hTi : Integrable (fun x => ∑' ι : Label, r4 ι x) (muA (outside H₀)) := by
      refine hdom.mono' hmeasT ?_
      filter_upwards [hB0, hr4nn, hsumr, ae_hasSum_normSq hs, ae_hasSum_normSq hv] with x h nn sm a b
      rw [Real.norm_of_nonneg (tsum_nonneg nn)]
      refine hasSum_le (fun ι => ?_) sm.hasSum ((a.add b).mul_left (κo * max B 0 / 2))
      have h1 : ‖hat U.s ι x‖ * ‖hat U.v ι x‖ ≤ (‖hat U.s ι x‖ ^ 2 + ‖hat U.v ι x‖ ^ 2) / 2 := by
        nlinarith [sq_nonneg (‖hat U.s ι x‖ - ‖hat U.v ι x‖)]
      have k0 : 0 ≤ κo := Real.sqrt_nonneg _
      refine (mul_le_mul (mul_le_mul_of_nonneg_left h.2.1 k0) h1
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg k0 (le_max_right _ _))).trans_eq ?_
      ring
    have hslice : ∀ᵐ x ∂muA (outside H₀), -(∑' ι : Label, r4 ι x) ≤ ∫ θ, m (x, θ) ∂angVol := by
      have htr := ae_trace_G00 h5 hP
      filter_upwards [hB0, hsumr, ae_memLp_slice hs, ae_memLp_slice hv, h5.mean, htr] with x h sm ms mv mn t0
      set M : Vec →ₗ[ℂ] Fam := Lpot (ofRealMat (P.G00 x)) with hM
      have mg : MemLp (fun θ => M (U.v (x, θ))) 2 angVol := memLp_lin M mv
      have hp := hasSum_inner_coeff ms mg
      have ec : ∀ ι : Label, mFourierCoeff (fun θ => M (U.v (x, θ))) (mode ι) = M (hat U.v ι x) := fun ι =>
        coeff_clm (LinearMap.toContinuousLinearMap M) (mv.integrable one_le_two) (mode ι)
      have es : ∀ ι : Label, mFourierCoeff (fun θ => U.s (x, θ)) (mode ι) = hat U.s ι x := fun _ => rfl
      simp only [ec, es] at hp
      have hre := Complex.reCLM.hasSum hp
      have ei : Complex.reCLM (∫ θ, ⟪U.s (x, θ), M (U.v (x, θ))⟫_ℂ ∂angVol) = ∫ θ, m (x, θ) ∂angVol := by
        rw [← Complex.reCLM.integral_comp_comm (integrable_inner' ms mg)]
        exact integral_congr_ae (ae_of_all _ fun θ => rfl)
      rw [ei] at hre
      refine hasSum_le (fun ι => ?_) sm.hasSum.neg hre
      have h1 : ‖M (hat U.v ι x)‖ ≤ κo * D.g0P x * ‖hat U.v ι x‖ :=
        (norm_Lpot_le_real _ t0 _).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left mn (Real.sqrt_nonneg _)) (norm_nonneg _))
      have h2 : |(⟪hat U.s ι x, M (hat U.v ι x)⟫_ℂ).re| ≤ r4 ι x := by
        refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
        exact (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans_eq (by rw [hr4]; ring)
      exact (abs_le.1 h2).1
    have hTn : Integrable (fun x => -(∑' ι : Label, r4 ι x)) (muA (outside H₀)) := hTi.neg
    have h := integral_mono_ae hTn hmi'.integral_prod_left hslice
    rw [integral_neg, htsum] at h
    refine h.trans_eq ?_
    exact (integral_prod m hmi').symm
  rw [hrest]
  linarith

end

end Common.ExteriorForm.Single

namespace Common.ExteriorForm

open MeasureTheory Set
open Common.CellForm Common.CellForm.Pars SumCells Single

/-- **Step 2, conclusion (b).** `𝓠_Ω(U) ≥ Σ_ι o_ι^Ω`, over all labels. -/
theorem single_labels : single_labels_statement := by
  intro G H₀ nc cell U P D hH hU h3 h5
  have hQ : QFinite G (outside H₀) U P := qFinite_out hH hU h3 h5
  have hO := intSum_outDens (G := G) hH hU h3 h5
  have hsum : Summable fun ι : Label => oOut G H₀ D U ι := hO.2
  refine ⟨hQ, hO.1, hsum, ?_⟩
  have hpot := pot_ge (G := G) hH hU h5
  have e : ∀ ι : Label, ∫ x, rest D U ι x ∂muA (outside H₀)
      = (∫ x, ownDens G.w U ι x ∂muA (outside H₀)) - oOut G H₀ D U ι := by
    intro ι
    unfold oOut
    rw [← integral_sub (hQ.own_int ι) (hO.1 ι)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show rest D U ι x = ownDens G.w U ι x - outDens G D U ι x
    rw [outDens_eq]
    ring
  rw [tsum_congr e, hQ.own_sum.tsum_sub hsum] at hpot
  unfold Qform
  linarith

end Common.ExteriorForm

#print axioms Common.ExteriorForm.single_labels
