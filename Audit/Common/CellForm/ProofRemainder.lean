import Audit.Common.CellForm.ProofSplitting

/-!
# Step 4: `remainder`
-/

namespace Common.CellForm

open MeasureTheory Set Matrix Finset UnitAddTorus
open scoped ComplexConjugate InnerProductSpace ENNReal

noncomputable section

namespace Remain

lemma bdd_min {A : Set Pos} (a : ℝ) {f : Pos → ℝ} (hf : AEStronglyMeasurable f (muA A)) {B : ℝ}
    (hB : ∀ᵐ x ∂muA A, |f x| ≤ B) : Pars.BddFun A fun x => min a (f x) := by
  refine ⟨(aemeasurable_const.min hf.aemeasurable).aestronglyMeasurable, max |a| B, ?_⟩
  filter_upwards [hB] with x hx
  rcases min_choice a (f x) with h | h
  · rw [h]
    exact le_max_left _ _
  · rw [h]
    exact hx.trans (le_max_right _ _)

lemma restDens_mono {lam lam' g0 g0' g1 g1' : Pos → ℝ} {κ κ' ℓ : ℝ} {F : Pair Pos} {x : Pos}
    (h1 : lam x ≤ lam' x) (h2 : g0 x ≤ g0' x) (h3 : g1 x ≤ g1' x) (h4 : κ ≤ κ') (n2 : 0 ≤ g0 x)
    (n3 : 0 ≤ g1 x) (n4 : 0 ≤ κ) (hℓ : 0 < ℓ) :
    restDens lam g0 g1 κ ℓ F x ≤ restDens lam' g0' g1' κ' ℓ F x := by
  have n4' : 0 ≤ κ' := n4.trans h4
  have n3' : 0 ≤ g1' x := n3.trans h3
  unfold restDens
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)) ?_) ?_
  · refine mul_le_mul_of_nonneg_right ?_ (add_nonneg (mul_nonneg hℓ.le (sq_nonneg _))
      (div_nonneg (sq_nonneg _) hℓ.le))
    exact div_le_div_of_nonneg_right (mul_le_mul h4 h3 n3 n4') (by norm_num)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul h4 h2 n2 n4') (norm_nonneg _)) (norm_nonneg _)

/-- A bounded weight times the square of the norm is integrable. -/
lemma int_weight {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X] [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] {c : α → ℝ} (hc : AEStronglyMeasurable c μ) {B : ℝ} (hB : ∀ᵐ p ∂μ, |c p| ≤ B)
    (L : X →ₗ[ℂ] Y) {F : α → X} (hF : MemLp F 2 μ) : Integrable (fun p => c p * ‖L (F p)‖ ^ 2) μ := by
  have h : MemLp (fun p => L (F p)) 2 μ :=
    (LinearMap.toContinuousLinearMap L).comp_memLp' hF
  have h' := (memLp_two_iff_integrable_sq_norm h.1).1 h
  exact h'.bdd_mul hc (hB.mono fun p hp => by rwa [Real.norm_eq_abs])

/-- `𝓛` of a matrix with real entries, entry by entry. -/
lemma Lpot_ofReal (A : Matrix (Fin 3) (Fin 3) ℝ) (v : Vec) :
    Lpot (ofRealMat A) v = ∑ i, ∑ j, (A i j : ℂ) • Lpot (Matrix.single i j 1) v := by
  have h : ofRealMat A = ∑ i, ∑ j, (A i j : ℂ) • Matrix.single i j (1 : ℂ) := by
    conv_lhs => rw [matrix_eq_sum_single (ofRealMat A)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rfl
  rw [h]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]

lemma memLp_Lpot_mean {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    {M : α → Matrix (Fin 3) (Fin 3) ℝ} {v : α → Vec} (hv : MemLp v 2 μ)
    (hM : ∀ i j, AEStronglyMeasurable (fun p => M p i j) μ) {B : ℝ}
    (hB : ∀ᵐ p ∂μ, ∀ i j, |M p i j| ≤ B) : MemLp (fun p => Lpot (ofRealMat (M p)) (v p)) 2 μ := by
  have e : (fun p => Lpot (ofRealMat (M p)) (v p))
      = fun p => ∑ i, ∑ j, (M p i j : ℂ) • Lpot (Matrix.single i j 1) (v p) :=
    funext fun p => Lpot_ofReal _ _
  rw [e]
  refine memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun j _ => ?_
  have h : MemLp (fun p => Lpot (Matrix.single i j 1) (v p)) 2 μ :=
    (LinearMap.toContinuousLinearMap (Lpot (Matrix.single i j 1))).comp_memLp' hv
  refine h.of_le_mul (c := B)
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable (hM i j)).smul h.1) ?_
  filter_upwards [hB] with p hp
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hp i j) (norm_nonneg _)

/-- The lower bound at one point: the mean of `G` stays as a pairing, the rest is split by `ℓ`. -/
lemma point {S G G0 : Matrix (Fin 3) (Fin 3) ℝ} {lam g1 ℓ : ℝ} (hℓ : 0 < ℓ)
    (hS : ∀ a : Fin 3 → ℝ, a ⬝ᵥ (S *ᵥ a) ≤ lam * (a ⬝ᵥ a)) (htr : (G - G0).trace = 0)
    (hg : opNorm (ofRealMat (G - G0)) ≤ g1) (s : Fam) (v : Vec) :
    -(lam * ‖curl s‖ ^ 2) + (⟪s, Lpot (ofRealMat G0) v⟫_ℂ).re
        - κo * g1 / 2 * (ℓ * ‖s‖ ^ 2 + ‖v‖ ^ 2 / ℓ)
      ≤ (potDens (ofRealMat S) (ofRealMat G) s v s v).re := by
  have hGr := Pot.realM_ofRealMat G
  have h1 := Alg.re_inner_ofRealMat_le hS (curl s)
  have h2 := Pot.re_inner_LpotT hGr s v
  have h3 : (potDens (ofRealMat S) (ofRealMat G) s v s v).re
      = -(⟪curl s, Matrix.toEuclideanLin (ofRealMat S) (curl s)⟫_ℂ).re
        + (⟪s, Lpot (ofRealMat G) v⟫_ℂ).re := by
    have half : ∀ z : ℂ, ((1 / 2 : ℂ) * z).re = 1 / 2 * z.re := fun z => by
      have e : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
      rw [e, Complex.re_ofReal_mul]
    unfold potDens
    rw [Complex.add_re, Complex.add_re, Complex.neg_re, half, half, h2]
    ring
  have e : ofRealMat G = ofRealMat G0 + ofRealMat (G - G0) := by
    ext i j
    simp [ofRealMat]
  have h4 : (⟪s, Lpot (ofRealMat G) v⟫_ℂ).re
      = (⟪s, Lpot (ofRealMat G0) v⟫_ℂ).re + (⟪s, Lpot (ofRealMat (G - G0)) v⟫_ℂ).re := by
    conv_lhs => rw [e, map_add, LinearMap.add_apply, inner_add_right, Complex.add_re]
  have h5 : -(κo * g1 * (‖s‖ * ‖v‖)) ≤ (⟪s, Lpot (ofRealMat (G - G0)) v⟫_ℂ).re := by
    have b1 : ‖Lpot (ofRealMat (G - G0)) v‖ ≤ κo * g1 * ‖v‖ := by
      refine (norm_Lpot_le_real _ htr v).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg (Real.sqrt_nonneg _))
        (norm_nonneg _)
    have b2 : ‖⟪s, Lpot (ofRealMat (G - G0)) v⟫_ℂ‖ ≤ κo * g1 * (‖s‖ * ‖v‖) := by
      refine (norm_inner_le_norm _ _).trans ?_
      refine (mul_le_mul_of_nonneg_left b1 (norm_nonneg _)).trans_eq ?_
      ring
    exact (neg_le_neg b2).trans (neg_le_of_abs_le (Complex.abs_re_le_norm _))
  have h6 : κo * g1 * (‖s‖ * ‖v‖) ≤ κo * g1 / 2 * (ℓ * ‖s‖ ^ 2 + ‖v‖ ^ 2 / ℓ) := by
    have hg0 : 0 ≤ g1 := (opNorm_nonneg _).trans hg
    have hk : 0 ≤ κo * g1 := mul_nonneg (Real.sqrt_nonneg _) hg0
    have am : 2 * (‖s‖ * ‖v‖) ≤ ℓ * ‖s‖ ^ 2 + ‖v‖ ^ 2 / ℓ := by
      have hq : 0 ≤ (ℓ * ‖s‖ - ‖v‖) ^ 2 / ℓ := div_nonneg (sq_nonneg _) hℓ.le
      have eq : (ℓ * ‖s‖ - ‖v‖) ^ 2 / ℓ = ℓ * ‖s‖ ^ 2 + ‖v‖ ^ 2 / ℓ - 2 * (‖s‖ * ‖v‖) := by
        field_simp
        ring
      linarith
    have := mul_le_mul_of_nonneg_left am hk
    linarith
  rw [h3, h4]
  linarith

/-- The mean of `G` over both angles: measurable, bounded and without trace. -/
lemma mean_G {K : Rect} {P : Profile} (hmeas : P.Meas K.set) (hbdd : P.Bounded K.set)
    (htr : ∀ᵐ p ∂muT K.set, (P.G p).trace = 0) :
    (∀ i j, AEStronglyMeasurable (fun x => P.G00 x i j) (muA K.set)) ∧
      ∃ B : ℝ, ∀ᵐ x ∂muA K.set, (∀ i j, |P.G00 x i j| ≤ B) ∧ (P.G00 x).trace = 0 := by
  obtain ⟨B, hB⟩ := hbdd
  have mGij : ∀ i j, AEStronglyMeasurable (fun p => P.G p i j) (muT K.set) := fun i j =>
    (continuous_id.matrix_elem i j).comp_aestronglyMeasurable hmeas.2.1
  have m00 : ∀ i j, AEStronglyMeasurable (fun x => P.G00 x i j) (muA K.set) := fun i j =>
    (mGij i j).integral_prod_right'
  refine ⟨m00, B, ?_⟩
  have both : ∀ᵐ p ∂(muA K.set).prod angVol, (∀ i j, |P.G p i j| ≤ B) ∧ (P.G p).trace = 0 := by
    have h : ∀ᵐ p ∂muT K.set, (∀ i j, |P.G p i j| ≤ B) ∧ (P.G p).trace = 0 := by
      filter_upwards [hB, htr] with p b1 b2
      exact ⟨fun i j => (b1.1 i j).2, b2⟩
    exact h
  have hslice := Measure.ae_ae_of_ae_prod both
  have mslice : ∀ᵐ x ∂muA K.set, ∀ i j, AEStronglyMeasurable (fun θ => P.G (x, θ) i j) angVol := by
    have h : ∀ q : Fin 3 × Fin 3, ∀ᵐ x ∂muA K.set,
        AEStronglyMeasurable (fun θ => P.G (x, θ) q.1 q.2) angVol := fun q =>
      (mGij q.1 q.2).prodMk_left
    exact (ae_all_iff.2 h).mono fun x hx i j => hx (i, j)
  filter_upwards [hslice, mslice] with x hx mx
  have hb : ∀ i j, ∀ᵐ θ ∂angVol, ‖P.G (x, θ) i j‖ ≤ B := fun i j => hx.mono fun θ h => by
    rw [Real.norm_eq_abs]
    exact h.1 i j
  have hint : ∀ i j, Integrable (fun θ => P.G (x, θ) i j) angVol := fun i j =>
    Integrable.of_bound (mx i j) B (hb i j)
  refine ⟨fun i j => ?_, ?_⟩
  · have := norm_integral_le_of_norm_le_const (hb i j)
    rw [probReal_univ, mul_one, Real.norm_eq_abs] at this
    exact this
  · have e : (P.G00 x).trace = ∫ θ, (P.G (x, θ)).trace ∂angVol := by
      unfold Matrix.trace
      simp only [Matrix.diag_apply]
      rw [integral_finsetSum _ fun i _ => hint i i]
      rfl
    rw [e]
    exact integral_eq_zero_of_ae (hx.mono fun θ h => h.2)

/-- One label: the four integrals lie above `-∫` of the density with the least bounds. -/
lemma each_label {A : Set Pos} {R : Pair (Pos × Ang)} (hR : R.Sq A) {lm m0 m1 : Pos → ℝ} {ℓ : ℝ}
    (blm : Pars.BddFun A lm) (bm1 : Pars.BddFun A m1) {H : Pos × Ang → Fam} (mH : MemLp H 2 (muT A))
    {G0 : Pos → Matrix (Fin 3) (Fin 3) ℝ} (ι : Label)
    (hm : Integrable (fun x => restDens lm m0 m1 κo ℓ (lab R ι) x) (muA A))
    (hatH : ∀ᵐ x ∂muA A, hat H ι x = Lpot (ofRealMat (G0 x)) (hat R.v ι x))
    (h0 : ∀ᵐ x ∂muA A, (G0 x).trace = 0 ∧ opNorm (ofRealMat (G0 x)) ≤ m0 x) :
    -(∫ x, restDens lm m0 m1 κo ℓ (lab R ι) x ∂muA A)
      ≤ (∫ x, ⟪hat R.s ι x, hat H ι x⟫_ℂ ∂muA A).re
        - (∫ x, lm x * ‖curl (hat R.s ι x)‖ ^ 2 ∂muA A)
        - (∫ x, κo * m1 x / 2 * ℓ * ‖hat R.s ι x‖ ^ 2 ∂muA A)
        - (∫ x, κo * m1 x / 2 * ℓ⁻¹ * ‖hat R.v ι x‖ ^ 2 ∂muA A) := by
  have κpos : (0 : ℝ) ≤ κo := Real.sqrt_nonneg _
  have bc1 : Pars.BddFun A fun x => κo * m1 x / 2 :=
    ((Pars.BddFun.const (κo / 2)).mul bm1).of_eq fun _ => by ring
  have bc2 : Pars.BddFun A fun x => κo * m1 x / 2 * ℓ := bc1.mul (Pars.BddFun.const _)
  have bc3 : Pars.BddFun A fun x => κo * m1 x / 2 * ℓ⁻¹ := bc1.mul (Pars.BddFun.const _)
  have hs : MemLp (hat R.s ι) 2 (muA A) := Pars.memLp_hat hR.1 ι
  have hv : MemLp (hat R.v ι) 2 (muA A) := Pars.memLp_hat hR.2 ι
  have hh : MemLp (hat H ι) 2 (muA A) := Pars.memLp_hat mH ι
  have u1 : Integrable (fun x => lm x * ‖curl (hat R.s ι x)‖ ^ 2) (muA A) := by
    obtain ⟨D, hD⟩ := blm.2
    exact int_weight blm.1 hD curl hs
  have u2 : Integrable (fun x => κo * m1 x / 2 * ℓ * ‖hat R.s ι x‖ ^ 2) (muA A) := by
    obtain ⟨D, hD⟩ := bc2.2
    exact int_weight bc2.1 hD (LinearMap.id : Fam →ₗ[ℂ] Fam) hs
  have u3 : Integrable (fun x => κo * m1 x / 2 * ℓ⁻¹ * ‖hat R.v ι x‖ ^ 2) (muA A) := by
    obtain ⟨D, hD⟩ := bc3.2
    exact int_weight bc3.1 hD (LinearMap.id : Vec →ₗ[ℂ] Vec) hv
  have u4c : Integrable (fun x => ⟪hat R.s ι x, hat H ι x⟫_ℂ) (muA A) := Pars.integrable_inner' hs hh
  have u4 : Integrable (fun x => (⟪hat R.s ι x, hat H ι x⟫_ℂ).re) (muA A) := u4c.re
  have u4re : (∫ x, ⟪hat R.s ι x, hat H ι x⟫_ℂ ∂muA A).re
      = ∫ x, (⟪hat R.s ι x, hat H ι x⟫_ℂ).re ∂muA A := (integral_re u4c).symm
  have k1 := u4.sub u1
  have k2 := k1.sub u2
  have k3 := k2.sub u3
  have e : (∫ x, ⟪hat R.s ι x, hat H ι x⟫_ℂ ∂muA A).re
        - (∫ x, lm x * ‖curl (hat R.s ι x)‖ ^ 2 ∂muA A)
        - (∫ x, κo * m1 x / 2 * ℓ * ‖hat R.s ι x‖ ^ 2 ∂muA A)
        - (∫ x, κo * m1 x / 2 * ℓ⁻¹ * ‖hat R.v ι x‖ ^ 2 ∂muA A)
      = ∫ x, ((⟪hat R.s ι x, hat H ι x⟫_ℂ).re - lm x * ‖curl (hat R.s ι x)‖ ^ 2
          - κo * m1 x / 2 * ℓ * ‖hat R.s ι x‖ ^ 2
          - κo * m1 x / 2 * ℓ⁻¹ * ‖hat R.v ι x‖ ^ 2) ∂muA A := by
    rw [u4re]
    refine Eq.symm ((integral_sub k2 u3).trans (congrArg (fun z => z - _) ?_))
    exact (integral_sub k1 u2).trans (congrArg (fun z => z - _) (integral_sub u4 u1))
  rw [e, ← integral_neg]
  refine integral_mono_ae hm.neg k3 ?_
  filter_upwards [hatH, h0] with x hx h0x
  have b1 : ‖Lpot (ofRealMat (G0 x)) (hat R.v ι x)‖ ≤ κo * m0 x * ‖hat R.v ι x‖ := by
    refine (norm_Lpot_le_real _ h0x.1 _).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h0x.2 κpos) (norm_nonneg _)
  have b2 : -(κo * m0 x * ‖hat R.s ι x‖ * ‖hat R.v ι x‖) ≤ (⟪hat R.s ι x, hat H ι x⟫_ℂ).re := by
    have b3 : ‖⟪hat R.s ι x, hat H ι x⟫_ℂ‖ ≤ κo * m0 x * ‖hat R.s ι x‖ * ‖hat R.v ι x‖ := by
      rw [hx]
      refine (norm_inner_le_norm _ _).trans ?_
      refine (mul_le_mul_of_nonneg_left b1 (norm_nonneg _)).trans_eq ?_
      ring
    exact (neg_le_neg b3).trans (neg_le_of_abs_le (Complex.abs_re_le_norm _))
  have e3 : restDens lm m0 m1 κo ℓ (lab R ι) x
      = lm x * ‖curl (hat R.s ι x)‖ ^ 2 + κo * m1 x / 2 * ℓ * ‖hat R.s ι x‖ ^ 2
        + κo * m1 x / 2 * ℓ⁻¹ * ‖hat R.v ι x‖ ^ 2
        + κo * m0 x * ‖hat R.s ι x‖ * ‖hat R.v ι x‖ := by
    simp only [restDens, lab, Pair.hat]
    ring
  show -(restDens lm m0 m1 κo ℓ (lab R ι) x) ≤ _
  rw [e3]
  linarith

/-- The same four integrals over `K × Ang` lie below `𝒫_tr`. -/
lemma total_low {K : Rect} {P : Profile} {R : Pair (Pos × Ang)} (hR : R.Sq K.set) {lm m1 : Pos → ℝ} {ℓ : ℝ}
    (hℓ : 0 < ℓ) (blm : Pars.BddFun K.set lm) (bm1 : Pars.BddFun K.set m1) {H : Pos × Ang → Fam}
    (mH : MemLp H 2 (muT K.set)) (hH : ∀ p, H p = Lpot (ofRealMat (P.G00 p.1)) (R.v p))
    (hP : PInt P.cS P.cG K.set R R)
    (pt : ∀ᵐ p ∂muT K.set, (∀ a : Fin 3 → ℝ, a ⬝ᵥ (P.S p *ᵥ a) ≤ lm p.1 * (a ⬝ᵥ a)) ∧
      (P.G p - P.G00 p.1).trace = 0 ∧ opNorm (ofRealMat (P.G p - P.G00 p.1)) ≤ m1 p.1) :
    (∫ p, ⟪R.s p, H p⟫_ℂ ∂muT K.set).re
        - (∫ p, lm p.1 * ‖curl (R.s p)‖ ^ 2 ∂muT K.set)
        - (∫ p, κo * m1 p.1 / 2 * ℓ * ‖R.s p‖ ^ 2 ∂muT K.set)
        - (∫ p, κo * m1 p.1 / 2 * ℓ⁻¹ * ‖R.v p‖ ^ 2 ∂muT K.set)
      ≤ Ptr P K.set R R := by
  have bc1 : Pars.BddFun K.set fun x => κo * m1 x / 2 :=
    ((Pars.BddFun.const (κo / 2)).mul bm1).of_eq fun _ => by ring
  have bc2 : Pars.BddFun K.set fun x => κo * m1 x / 2 * ℓ := bc1.mul (Pars.BddFun.const _)
  have bc3 : Pars.BddFun K.set fun x => κo * m1 x / 2 * ℓ⁻¹ := bc1.mul (Pars.BddFun.const _)
  have liftT : ∀ c : Pos → ℝ, Pars.BddFun K.set c →
      AEStronglyMeasurable (fun p : Pos × Ang => c p.1) (muT K.set) ∧
      ∃ D : ℝ, ∀ᵐ p ∂muT K.set, |c p.1| ≤ D := by
    intro c hcc
    obtain ⟨D, hD⟩ := hcc.2
    exact ⟨hcc.1.comp_fst, D, Measure.quasiMeasurePreserving_fst.ae hD⟩
  have t1 : Integrable (fun p => lm p.1 * ‖curl (R.s p)‖ ^ 2) (muT K.set) := by
    obtain ⟨m, D, hD⟩ := liftT _ blm
    exact int_weight m hD curl hR.1
  have t2 : Integrable (fun p => κo * m1 p.1 / 2 * ℓ * ‖R.s p‖ ^ 2) (muT K.set) := by
    obtain ⟨m, D, hD⟩ := liftT _ bc2
    exact int_weight m hD (LinearMap.id : Fam →ₗ[ℂ] Fam) hR.1
  have t3 : Integrable (fun p => κo * m1 p.1 / 2 * ℓ⁻¹ * ‖R.v p‖ ^ 2) (muT K.set) := by
    obtain ⟨m, D, hD⟩ := liftT _ bc3
    exact int_weight m hD (LinearMap.id : Vec →ₗ[ℂ] Vec) hR.2
  have t4c : Integrable (fun p => ⟪R.s p, H p⟫_ℂ) (muT K.set) := Pars.integrable_inner' hR.1 mH
  have t4 : Integrable (fun p => (⟪R.s p, H p⟫_ℂ).re) (muT K.set) := t4c.re
  have t4re : (∫ p, ⟪R.s p, H p⟫_ℂ ∂muT K.set).re = ∫ p, (⟪R.s p, H p⟫_ℂ).re ∂muT K.set :=
    (integral_re t4c).symm
  have tP : Integrable (fun p => (potDens (P.cS p) (P.cG p) (R.s p) (R.v p) (R.s p) (R.v p)).re)
      (muT K.set) := hP.re
  have j1 := t4.sub t1
  have j2 := j1.sub t2
  have j3 := j2.sub t3
  have e : (∫ p, (⟪R.s p, H p⟫_ℂ).re ∂muT K.set)
        - (∫ p, lm p.1 * ‖curl (R.s p)‖ ^ 2 ∂muT K.set)
        - (∫ p, κo * m1 p.1 / 2 * ℓ * ‖R.s p‖ ^ 2 ∂muT K.set)
        - (∫ p, κo * m1 p.1 / 2 * ℓ⁻¹ * ‖R.v p‖ ^ 2 ∂muT K.set)
      = ∫ p, ((⟪R.s p, H p⟫_ℂ).re - lm p.1 * ‖curl (R.s p)‖ ^ 2 - κo * m1 p.1 / 2 * ℓ * ‖R.s p‖ ^ 2
          - κo * m1 p.1 / 2 * ℓ⁻¹ * ‖R.v p‖ ^ 2) ∂muT K.set := by
    refine Eq.symm ((integral_sub j2 t3).trans (congrArg (fun z => z - _) ?_))
    exact (integral_sub j1 t2).trans (congrArg (fun z => z - _) (integral_sub t4 t1))
  rw [t4re, e]
  unfold Ptr Pform
  refine integral_mono_ae j3 tP ?_
  filter_upwards [pt] with p hpt
  have key := point (ℓ := ℓ) (lam := lm p.1) (g1 := m1 p.1) hℓ hpt.1 hpt.2.1 hpt.2.2 (R.s p) (R.v p)
  have e2 : (⟪R.s p, H p⟫_ℂ).re - lm p.1 * ‖curl (R.s p)‖ ^ 2 - κo * m1 p.1 / 2 * ℓ * ‖R.s p‖ ^ 2
        - κo * m1 p.1 / 2 * ℓ⁻¹ * ‖R.v p‖ ^ 2
      = -(lm p.1 * ‖curl (R.s p)‖ ^ 2) + (⟪R.s p, Lpot (ofRealMat (P.G00 p.1)) (R.v p)⟫_ℂ).re
        - κo * m1 p.1 / 2 * (ℓ * ‖R.s p‖ ^ 2 + ‖R.v p‖ ^ 2 / ℓ) := by
    rw [hH p]
    ring
  rw [e2]
  exact key

/-- The sum over all labels of the densities with the least bounds. -/
lemma all_labels {K : Rect} {P : Profile} {R : Pair (Pos × Ang)} (hR : R.Sq K.set) {lm m0 m1 : Pos → ℝ} {ℓ : ℝ}
    (hℓ : 0 < ℓ) (blm : Pars.BddFun K.set lm) (bm0 : Pars.BddFun K.set m0) (bm1 : Pars.BddFun K.set m1)
    (hmeas : P.Meas K.set) (hbdd : P.Bounded K.set) (hP : PInt P.cS P.cG K.set R R)
    (htr : ∀ᵐ p ∂muT K.set, (P.G p).trace = 0)
    (pt : ∀ᵐ p ∂muT K.set, (∀ a : Fin 3 → ℝ, a ⬝ᵥ (P.S p *ᵥ a) ≤ lm p.1 * (a ⬝ᵥ a)) ∧
      opNorm (ofRealMat (P.G p - P.G00 p.1)) ≤ m1 p.1)
    (mean : ∀ᵐ x ∂muA K.set, opNorm (ofRealMat (P.G00 x)) ≤ m0 x) :
    -(∑' ι : Label, ∫ x, restDens lm m0 m1 κo ℓ (lab R ι) x ∂muA K.set) ≤ Ptr P K.set R R := by
  have hm := Pars.intSum_restDens (A := K.set) blm bm0 bm1 κo ℓ hR
  obtain ⟨m00, B, h00⟩ := mean_G hmeas hbdd htr
  set H : Pos × Ang → Fam := fun p => Lpot (ofRealMat (P.G00 p.1)) (R.v p) with hHdef
  have mH : MemLp H 2 (muT K.set) := by
    have hb : ∀ᵐ x ∂muA K.set, ∀ i j, |P.G00 x i j| ≤ B := h00.mono fun x h => h.1
    have hb' : ∀ᵐ p ∂muT K.set, ∀ i j, |P.G00 p.1 i j| ≤ B := Measure.quasiMeasurePreserving_fst.ae hb
    have hm' : ∀ i j, AEStronglyMeasurable (fun p : Pos × Ang => P.G00 p.1 i j) (muT K.set) :=
      fun i j => (m00 i j).comp_fst
    exact memLp_Lpot_mean (M := fun p : Pos × Ang => P.G00 p.1) hR.2 hm' hb'
  have hatH : ∀ᵐ x ∂muA K.set, ∀ ι : Label, hat H ι x = Lpot (ofRealMat (P.G00 x)) (hat R.v ι x) := by
    filter_upwards [Pars.ae_memLp_slice hR.2] with x hx ι
    exact Pars.coeff_clm (LinearMap.toContinuousLinearMap (Lpot (ofRealMat (P.G00 x))))
      (hx.integrable one_le_two) (mode ι)
  have bc1 : Pars.BddFun K.set fun x => κo * m1 x / 2 :=
    ((Pars.BddFun.const (κo / 2)).mul bm1).of_eq fun _ => by ring
  have bc2 : Pars.BddFun K.set fun x => κo * m1 x / 2 * ℓ := bc1.mul (Pars.BddFun.const _)
  have bc3 : Pars.BddFun K.set fun x => κo * m1 x / 2 * ℓ⁻¹ := bc1.mul (Pars.BddFun.const _)
  have s1 := Pars.hasSum_weight_normSq (A := K.set) blm curl hR.1
  have s2 := Pars.hasSum_weight_normSq (A := K.set) bc2 (LinearMap.id : Fam →ₗ[ℂ] Fam) hR.1
  have s3 := Pars.hasSum_weight_normSq (A := K.set) bc3 (LinearMap.id : Vec →ₗ[ℂ] Vec) hR.2
  have s4 := Complex.reCLM.hasSum (Pars.hasSum_integral_inner_hat (A := K.set) hR.1 mH)
  simp only [LinearMap.id_coe, id_eq, Complex.reCLM_apply] at s2 s3 s4
  have stot := ((s4.sub s1).sub s2).sub s3
  have each := fun ι : Label => each_label (ℓ := ℓ) (m0 := m0) (G0 := P.G00) hR blm bm1 mH ι (hm.1 ι)
    (hatH.mono fun x h => h ι) (by
      filter_upwards [h00, mean] with x a b
      exact ⟨a.2, b⟩)
  have pt' : ∀ᵐ p ∂muT K.set, (∀ a : Fin 3 → ℝ, a ⬝ᵥ (P.S p *ᵥ a) ≤ lm p.1 * (a ⬝ᵥ a)) ∧
      (P.G p - P.G00 p.1).trace = 0 ∧ opNorm (ofRealMat (P.G p - P.G00 p.1)) ≤ m1 p.1 := by
    have tr0 : ∀ᵐ x ∂muA K.set, (P.G00 x).trace = 0 := h00.mono fun x h => h.2
    have tr0' : ∀ᵐ p ∂muT K.set, (P.G00 p.1).trace = 0 := Measure.quasiMeasurePreserving_fst.ae tr0
    filter_upwards [tr0', htr, pt] with p b1 b2 b3
    exact ⟨b3.1, by rw [Matrix.trace_sub, b2, b1, sub_zero], b3.2⟩
  have low := total_low hR hℓ blm bm1 mH (fun p => rfl) hP pt'
  exact le_trans (hasSum_le each hm.2.hasSum.neg stot) low

end Remain

/-- **Step 4.** -/
theorem remainder : remainder_statement := by
  intro G C N U P Mo st h3 h3p hℓ R hR
  have cS := Pot.matOk_cS st.meas st.bdd
  have cG := Pot.matOk_cG st.meas st.bdd
  have hP : PInt P.cS P.cG C.K.set R R := Split.pint cS cG hR hR
  obtain ⟨Bp, hBp⟩ := h3p.bounded
  have mlam : AEStronglyMeasurable N.lamP (muA C.K.set) := h3p.meas.1
  have mg0 : AEStronglyMeasurable N.g0P (muA C.K.set) := h3p.meas.2.1
  have mg1 : AEStronglyMeasurable N.g1P (muA C.K.set) := h3p.meas.2.2
  have blam : ∀ᵐ x ∂muA C.K.set, |N.lamP x| ≤ Bp := hBp.mono fun x h => h.1
  have bg0 : ∀ᵐ x ∂muA C.K.set, |N.g0P x| ≤ Bp := hBp.mono fun x h => h.2.1
  have bg1 : ∀ᵐ x ∂muA C.K.set, |N.g1P x| ≤ Bp := hBp.mono fun x h => h.2.2
  have hnn : ∀ᵐ x ∂muA C.K.set, 0 ≤ N.g0P x ∧ 0 ≤ N.g1P x := h3p.nonneg
  have hc := Pars.intSum_restDens (A := C.K.set) (Pars.BddFun.const N.lam) (Pars.BddFun.const N.g0)
    (Pars.BddFun.const N.g1) N.κ7 N.ℓ hR
  have hp := Pars.intSum_restDens (A := C.K.set) (lam := N.lamP) (g0 := N.g0P) (g1 := N.g1P)
    ⟨mlam, Bp, blam⟩ ⟨mg0, Bp, bg0⟩ ⟨mg1, Bp, bg1⟩ κo N.ℓ hR
  -- the least bounds
  set lm : Pos → ℝ := fun x => min N.lam (N.lamP x) with hlm
  set m0 : Pos → ℝ := fun x => min N.g0 (N.g0P x) with hm0
  set m1 : Pos → ℝ := fun x => min N.g1 (N.g1P x) with hm1
  have blm : Pars.BddFun C.K.set lm := Remain.bdd_min _ mlam blam
  have bm0 : Pars.BddFun C.K.set m0 := Remain.bdd_min _ mg0 bg0
  have bm1 : Pars.BddFun C.K.set m1 := Remain.bdd_min _ mg1 bg1
  have hm := Pars.intSum_restDens (A := C.K.set) blm bm0 bm1 κo N.ℓ hR
  have hoff : Summable fun ι : offSet G C Mo => restPoint N (lab R ι) :=
    hp.2.subtype (offSet G C Mo)
  refine ⟨hP, fun ι _ => hc.1 ι, fun ι _ => hp.1 ι, hoff, ?_⟩
  have κpos : (0 : ℝ) ≤ κo := Real.sqrt_nonneg _
  have mono_c : ∀ ι, ∫ x, restDens lm m0 m1 κo N.ℓ (lab R ι) x ∂muA C.K.set
      ≤ restCell N (lab R ι) := by
    intro ι
    refine integral_mono_ae (hm.1 ι) (hc.1 ι) ?_
    filter_upwards [hnn] with x hx
    exact Remain.restDens_mono (min_le_left _ _) (min_le_left _ _) (min_le_left _ _) h3.kappa
      (le_min h3.g0_nonneg hx.1) (le_min h3.g1_nonneg hx.2) κpos hℓ
  have mono_p : ∀ ι, ∫ x, restDens lm m0 m1 κo N.ℓ (lab R ι) x ∂muA C.K.set
      ≤ restPoint N (lab R ι) := by
    intro ι
    refine integral_mono_ae (hm.1 ι) (hp.1 ι) ?_
    filter_upwards [hnn] with x hx
    exact Remain.restDens_mono (min_le_right _ _) (min_le_right _ _) (min_le_right _ _) le_rfl
      (le_min h3.g0_nonneg hx.1) (le_min h3.g1_nonneg hx.2) κpos hℓ
  have main : -(∑' ι : Label, ∫ x, restDens lm m0 m1 κo N.ℓ (lab R ι) x ∂muA C.K.set)
      ≤ Ptr P C.K.set R R := by
    have htr : ∀ᵐ p ∂muT C.K.set, (P.G p).trace = 0 := h3.pointwise.mono fun p h => h.2.2.1
    have pt : ∀ᵐ p ∂muT C.K.set, (∀ a : Fin 3 → ℝ, a ⬝ᵥ (P.S p *ᵥ a) ≤ lm p.1 * (a ⬝ᵥ a)) ∧
        opNorm (ofRealMat (P.G p - P.G00 p.1)) ≤ m1 p.1 := by
      filter_upwards [h3.pointwise, h3p.pointwise] with p b2 b3
      refine ⟨fun a => ?_, le_min b2.2.2.2 b3.2⟩
      simp only [hlm]
      rcases min_choice N.lam (N.lamP p.1) with h | h <;> rw [h]
      · exact b2.2.1 a
      · exact b3.1 a
    have mean : ∀ᵐ x ∂muA C.K.set, opNorm (ofRealMat (P.G00 x)) ≤ m0 x := by
      have mean1 : ∀ᵐ x ∂muA C.K.set, opNorm (ofRealMat (P.G00 x)) ≤ N.g0 := h3.mean
      have mean2 : ∀ᵐ x ∂muA C.K.set, opNorm (ofRealMat (P.G00 x)) ≤ N.g0P x := h3p.mean
      filter_upwards [mean1, mean2] with x e1 e2
      exact le_min e1 e2
    exact Remain.all_labels hR hℓ blm bm0 bm1 st.meas st.bdd hP htr pt mean
  have hsplit := hm.2.sum_add_tsum_subtype_compl (res G C ∪ band G C Mo)
  have hdisj : Disjoint (res G C) (band G C Mo) :=
    Finset.disjoint_left.2 fun ι hι hb => (Finset.mem_filter.1 hb).2.1 hι
  have part1 : ∑ ι ∈ res G C ∪ band G C Mo,
        ∫ x, restDens lm m0 m1 κo N.ℓ (lab R ι) x ∂muA C.K.set
      ≤ (∑ ι ∈ res G C, restCell N (lab R ι)) + ∑ ι ∈ band G C Mo, restCell N (lab R ι) := by
    rw [← Finset.sum_union hdisj]
    exact Finset.sum_le_sum fun ι _ => mono_c ι
  have part2 : (∑' ι : offSet G C Mo, ∫ x, restDens lm m0 m1 κo N.ℓ (lab R ι) x ∂muA C.K.set)
      ≤ ∑' ι : offSet G C Mo, restPoint N (lab R ι) :=
    Summable.tsum_le_tsum (fun ι => mono_p ι) (hm.2.subtype (offSet G C Mo)) hoff
  have hsplit' : (∑ ι ∈ res G C ∪ band G C Mo,
        ∫ x, restDens lm m0 m1 κo N.ℓ (lab R ι) x ∂muA C.K.set)
      + (∑' ι : offSet G C Mo, ∫ x, restDens lm m0 m1 κo N.ℓ (lab R ι) x ∂muA C.K.set)
      = ∑' ι : Label, ∫ x, restDens lm m0 m1 κo N.ℓ (lab R ι) x ∂muA C.K.set := hsplit
  linarith

end

end Common.CellForm

#print axioms Common.CellForm.remainder
