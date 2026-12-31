import Audit.Common.CellForm.Statements

/-!
# Tests of the definitions, part 1 of 3: the rows, and tools for the example

`rows_single` is test 1: the single inequality of step 3 follows from the definitions. The rest are lemmas on the
measures of a cell, the waves, and the constants of the example of `Check.lean`.
-/

namespace Common.CellForm.Check

open MeasureTheory Set Matrix Polynomial UnitAddTorus
open scoped ComplexConjugate InnerProductSpace ComplexOrder

noncomputable section

/-! ## The measures of a cell -/

lemma rect_compact (K : Rect) : IsCompact K.set := isCompact_Icc.prod isCompact_Icc

lemma rect_meas (K : Rect) : MeasurableSet K.set := measurableSet_Icc.prod measurableSet_Icc

instance finite_muA (K : Rect) : IsFiniteMeasure (muA K.set) := by
  unfold muA
  refine isFiniteMeasure_withDensity_ofReal ?_
  exact (ContinuousOn.integrableOn_compact (rect_compact K) continuous_fst.continuousOn).hasFiniteIntegral

instance finite_mu (K : Rect) : IsFiniteMeasure K.mu := by unfold Rect.mu; infer_instance

instance finite_muT (K : Rect) : IsFiniteMeasure (muT K.set) := by unfold muT; infer_instance

lemma ae_mu_mem (K : Rect) : ∀ᵐ x ∂K.mu, x ∈ K.set :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem (rect_meas K))

lemma integrable_mu {E : Type*} [NormedAddCommGroup E] {K : Rect} {f : Pos → E} (hf : ContinuousOn f K.set) :
    Integrable f K.mu := by
  have h1 : AEStronglyMeasurable f K.mu :=
    (hf.aestronglyMeasurable_of_isCompact (rect_compact K) (rect_meas K)).mono_ac
      (withDensity_absolutelyContinuous _ _)
  obtain ⟨B, hB⟩ := (rect_compact K).exists_bound_of_continuousOn hf
  exact Integrable.of_bound h1 B ((ae_mu_mem K).mono hB)

/-! ## Test 1: the single inequality of the rows -/

/-- `u*Γu = ‖Σ_c u_c ψ_c‖²`. -/
lemma qf_gram {G : Globals} {C : CellSpec} (T : Tests G C) (ι : Label) (hι : ι ∈ res G C) (u : UVec C) :
    qf (gram C ι) (u ι) = phiSq C ι u := by
  have hint : ∀ c c', Integrable (fun x => ⟪C.ψ ι c x, C.ψ ι c' x⟫_ℂ) C.K.mu := fun c c' =>
    integrable_mu ((T.cont ι hι c).inner (T.cont ι hι c'))
  have h2 : ∀ x, ⟪phi C ι u x, phi C ι u x⟫_ℂ
      = ∑ c, ∑ c', conj (u ι c) * (u ι c' * ⟪C.ψ ι c x, C.ψ ι c' x⟫_ℂ) := by
    intro x
    rw [phi, sum_inner]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [inner_smul_left, inner_smul_right]
  have h1 : star (u ι) ⬝ᵥ gram C ι *ᵥ u ι = ∫ x, ⟪phi C ι u x, phi C ι u x⟫_ℂ ∂C.K.mu := by
    simp_rw [h2]
    rw [integral_finsetSum]
    · simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun c' _ => ?_
        rw [integral_const_mul, integral_const_mul]
        simp only [gram, of_apply, RCLike.star_def]
        ring
      · exact fun c' _ => ((hint c c').const_mul _).const_mul _
    · exact fun c _ => integrable_finsetSum _ fun c' _ => ((hint c c').const_mul _).const_mul _
  have h3 : (fun x => ⟪phi C ι u x, phi C ι u x⟫_ℂ) = fun x => ((‖phi C ι u x‖ ^ 2 : ℝ) : ℂ) := by
    funext x
    rw [inner_self_eq_norm_sq_to_K]
    norm_num
  unfold qf phiSq
  rw [h1, h3, integral_complex_ofReal, Complex.ofReal_re]

/-- `2 Re u*f − u*Γu/τ ≤ τ f*Γ⁻¹f`. -/
lemma row_single {n : Type*} [Fintype n] [DecidableEq n] {Γ : Matrix n n ℂ} (hΓ : Γ.PosDef) {τ : ℝ}
    (hτ : 0 < τ) (f u : n → ℂ) : 2 * (star u ⬝ᵥ f).re - 1 / τ * qf Γ u ≤ τ * qf Γ⁻¹ f := by
  set v := Γ⁻¹ *ᵥ f with hv
  have hΓv : Γ *ᵥ v = f := by
    rw [hv, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det Γ).mp hΓ.isUnit), one_mulVec]
  clear_value v
  have h1 : star v ⬝ᵥ Γ *ᵥ u = star f ⬝ᵥ u := by
    rw [dotProduct_mulVec]
    congr 1
    rw [← hΓv, star_mulVec, hΓ.isHermitian.eq]
  have h2 : ∀ a b : n → ℂ, (star a ⬝ᵥ b).re = (star b ⬝ᵥ a).re := by
    intro a b
    rw [star_dotProduct, Complex.star_def, Complex.conj_re]
  have h3 : star (u - (τ : ℂ) • v) ⬝ᵥ Γ *ᵥ (u - (τ : ℂ) • v)
      = star u ⬝ᵥ Γ *ᵥ u - (τ : ℂ) * (star u ⬝ᵥ f) - (τ : ℂ) * (star f ⬝ᵥ u)
        + ((τ ^ 2 : ℝ) : ℂ) * (star v ⬝ᵥ f) := by
    rw [star_sub, star_smul, mulVec_sub, mulVec_smul, hΓv, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, h1]
    simp only [Complex.star_def, Complex.conj_ofReal, smul_eq_mul, Complex.ofReal_pow]
    ring
  have hpos := hΓ.posSemidef.re_dotProduct_nonneg (u - (τ : ℂ) • v)
  rw [h3, RCLike.re_to_complex, Complex.add_re, Complex.sub_re, Complex.sub_re, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul, h2 f u, h2 v f] at hpos
  have key : 0 ≤ qf Γ u - 2 * τ * (star u ⬝ᵥ f).re + τ ^ 2 * qf Γ⁻¹ f := by
    have e : qf Γ⁻¹ f = (star f ⬝ᵥ v).re := by
      rw [hv]
      rfl
    rw [e]
    unfold qf
    linarith
  have e : τ * qf Γ⁻¹ f - (2 * (star u ⬝ᵥ f).re - 1 / τ * qf Γ u)
      = (qf Γ u - 2 * τ * (star u ⬝ᵥ f).re + τ ^ 2 * qf Γ⁻¹ f) / τ := by
    field_simp
    ring
  have := div_nonneg key hτ.le
  linarith

/-- **Test 1.** Step 3, the single inequality: the rows lie above their linear form in the multipliers. -/
theorem rows_single (G : Globals) (C : CellSpec) (U : Fld) (P : Profile) (T : Tests G C)
    (hτ : ∀ ι ∈ res G C, 0 < C.τ ι) (u : UVec C) :
    ∑ ι ∈ res G C, (2 * (star (u ι) ⬝ᵥ rowVec G C U P ι).re - 1 / C.τ ι * phiSq C ι u) ≤ Rows G C U P := by
  refine Finset.sum_le_sum fun ι hι => ?_
  rw [← qf_gram T ι hι u]
  exact row_single (T.posDef ι hι) (hτ ι hι) _ _

/-! ## Test 2: the hypotheses can hold together -/

/-! ### Waves -/

lemma integral_fourier_haar (n : ℤ) :
    ∫ t : AddCircle (1 : ℝ), fourier n t ∂AddCircle.haarAddCircle = if n = 0 then 1 else 0 := by
  have h := congrFun (fourierCoeff_fourier (T := 1) n) 0
  simp only [fourierCoeff, neg_zero, fourier_zero, one_smul, Pi.single_apply] at h
  simpa [eq_comm] using h

lemma integral_wave (ι : Label) : ∫ θ, wave ι θ ∂angVol = if ι = 0 then 1 else 0 := by
  have h : ∫ θ, wave ι θ ∂angVol = ∏ i : Fin 2, ∫ t, fourier (mode ι i) t ∂AddCircle.haarAddCircle :=
    integral_fintype_prod_eq_prod (fun i t => fourier (mode ι i) t)
  rw [h, Fin.prod_univ_two, integral_fourier_haar, integral_fourier_haar]
  obtain ⟨a, b⟩ := ι
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [mode, Prod.ext_iff, ha, hb]

lemma mode_neg (ι : Label) : mode (-ι) = -mode ι := by
  funext i
  fin_cases i <;> simp [mode]

lemma hat_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (F : Pos → E) (ι : Label)
    (x : Pos) : hat (fun p => F p.1) ι x = if ι = 0 then F x else 0 := by
  rw [hat_eq_integral]
  have h : (fun θ : Ang => mFourier (-mode ι) θ • F x) = fun θ => wave (-ι) θ • F x := by
    funext θ
    simp only [wave, mode_neg]
  rw [h, integral_smul_const, integral_wave]
  by_cases hι : ι = 0
  · simp [hι]
  · simp [hι, neg_eq_zero]

lemma hat_zero' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (ι : Label) (x : Pos) :
    hat (fun _ : Pos × Ang => (0 : E)) ι x = 0 := by
  have h := hat_const (fun _ : Pos => (0 : E)) ι x
  simpa using h

lemma wave_neg (a : Label) (θ : Ang) : wave (-a) θ = conj (wave a θ) := by
  simp only [wave, mode_neg, mFourier_neg]

lemma norm_wave (a : Label) (θ : Ang) : ‖wave a θ‖ = 1 := by
  simp only [wave, mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two, norm_mul, fourier_apply, Circle.norm_coe,
    mul_one]

lemma continuous_wave (a : Label) : Continuous (wave a) := map_continuous (mFourier (mode a))

/-! ### The harmonics -/

def harm : Finset Label := {(1, 0), -(1, 0), (0, 1), -(0, 1)}

lemma harm_neg : ∀ a ∈ harm, -a ∈ harm := by decide

lemma harm_neg_iff (a : Label) : -a ∈ harm ↔ a ∈ harm :=
  ⟨fun h => by simpa using harm_neg _ h, harm_neg a⟩

lemma harm_card : harm.card = 4 := by decide

lemma zero_not_harm : (0 : Label) ∉ harm := by decide

/-- `Σ_a e_a` over the four harmonics, a real function. -/
def phiR (θ : Ang) : ℝ := 2 * (wave (1, 0) θ).re + 2 * (wave (0, 1) θ).re

lemma sum_harm (θ : Ang) : ∑ a ∈ harm, wave a θ = (phiR θ : ℂ) := by
  unfold harm
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, wave_neg, wave_neg, ← add_assoc, Complex.add_conj, Complex.add_conj]
  unfold phiR
  push_cast
  ring

lemma norm_sum_wave (F : Finset Label) (hF : F ⊆ harm) (θ : Ang) : ‖∑ a ∈ F, wave a θ‖ ≤ 4 := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_wave, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast (Finset.card_le_card hF).trans harm_card.le

lemma abs_phiR (θ : Ang) : |phiR θ| ≤ 4 := by
  have h := norm_sum_wave harm subset_rfl θ
  rwa [sum_harm, Complex.norm_real, Real.norm_eq_abs] at h

lemma continuous_phiR : Continuous phiR := by
  unfold phiR
  have h1 := continuous_wave (1, 0)
  have h2 := continuous_wave (0, 1)
  fun_prop

lemma integral_phiR : ∫ θ, phiR θ ∂angVol = 0 := by
  have h : ∫ θ, ((phiR θ : ℝ) : ℂ) ∂angVol = 0 := by
    simp_rw [← sum_harm]
    rw [integral_finsetSum]
    · refine Finset.sum_eq_zero fun a ha => ?_
      rw [integral_wave, if_neg]
      rintro rfl
      exact zero_not_harm ha
    · exact fun a _ => (continuous_wave a).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

lemma part_sum {M : Type*} [AddCommGroup M] [Module ℂ M] (F : Finset Label) (hF : F ⊆ harm) (X : M) (θ : Ang) :
    ∑ a ∈ F, wave a θ • (if a ∈ harm then X else 0) = (∑ a ∈ F, wave a θ) • X := by
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun a ha => by rw [if_pos (hF ha)]

/-! ### The constants -/

def Dm : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, -1, 0]
def er : Fin 3 → ℝ := ![1, 0, 0]
def ez : Vec := toVec ![0, 0, 1]
def Eg : Fam := WithLp.toLp 2 fun p => if p = (2, 0) then 1 else 0

lemma norm_ez : ‖ez‖ = 1 := by
  simp [ez, toVec, EuclideanSpace.norm_eq, Fin.sum_univ_three]

lemma norm_er : ‖toVec er‖ = 1 := by
  simp [er, toVec, EuclideanSpace.norm_eq, Fin.sum_univ_three]

lemma ez_ne : ez ≠ 0 := by
  intro h
  have := congrArg norm h
  rw [norm_ez, norm_zero] at this
  exact one_ne_zero this

lemma ofReal_smul_mat (c : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) : ofRealMat (c • A) = (c : ℂ) • ofRealMat A := by
  ext i j
  simp [ofRealMat]

lemma toVec_smul (c : ℝ) (w : Fin 3 → ℝ) : toVec (c • w) = (c : ℂ) • toVec w := by
  ext i
  simp [toVec]

lemma opNorm_smul' (c : ℂ) (A : Mat) : opNorm (c • A) = ‖c‖ * opNorm A := by
  unfold opNorm
  rw [map_smul, norm_smul]

lemma opNorm_Dm : opNorm (ofRealMat Dm) ≤ 1 := by
  refine opNorm_ofRealMat_le Dm zero_le_one fun x => ?_
  simp [Dm, mulVec_diagonal, Fin.sum_univ_three]
  positivity

lemma opNorm_smul_Dm (c : ℂ) (h : ‖c‖ ≤ 1) : opNorm (c • ofRealMat Dm) ≤ 1 := by
  rw [opNorm_smul']
  exact (mul_le_mul h opNorm_Dm (opNorm_nonneg _) zero_le_one).trans_eq (one_mul 1)

lemma opNorm_zero' : opNorm 0 = 0 := by
  unfold opNorm
  rw [map_zero, norm_zero]

lemma ofRealMat_zero : ofRealMat 0 = 0 := by
  ext i j
  simp [ofRealMat]

end

end Common.CellForm.Check
