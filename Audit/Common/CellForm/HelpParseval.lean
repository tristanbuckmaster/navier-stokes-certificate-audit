import Audit.Common.CellForm.Formula

/-!
# Parseval over both angles: shared helpers of `CellForm.md` and `ExteriorForm.md`

All names are in `Common.CellForm.Pars`.

* Part 1, at one point: functions on the torus `Ang`. Parseval, Bessel, finite trigonometric families.
* Part 2, the same for a square-integrable function on `Pos × Ang`, at almost every point `x`, in the words `hat`,
  `trig`, `muA`, `muT`.
* Part 3, the integrals over a region (a cell, or the outside): each exists, their sum over all labels exists, and
  what it is.
* Part 4, the same for the own terms, `o_ι`, `Rest_ι`, `Q[c]` and the holds.

The region `A` is any set of positions. A bounded weight means: measurable, with one bound for all labels.
-/

namespace Common.CellForm.Pars

open MeasureTheory Set Matrix UnitAddTorus
open scoped ComplexConjugate InnerProductSpace ENNReal

noncomputable section

/-! ## 0. Waves -/

lemma continuous_wave (a : Label) : Continuous (wave a) := map_continuous (mFourier (mode a))

lemma norm_wave (a : Label) (θ : Ang) : ‖wave a θ‖ = 1 := by
  simp only [wave, mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two, norm_mul, fourier_apply, Circle.norm_coe,
    mul_one]

lemma integral_fourier_haar (n : ℤ) :
    ∫ t : AddCircle (1 : ℝ), fourier n t ∂AddCircle.haarAddCircle = if n = 0 then 1 else 0 := by
  have h := congrFun (fourierCoeff_fourier (T := 1) n) 0
  simp only [fourierCoeff, neg_zero, fourier_zero, one_smul, Pi.single_apply] at h
  simpa [eq_comm] using h

/-- The mean of a wave is 1 for the label 0 and 0 otherwise. -/
lemma integral_wave (ι : Label) : ∫ θ, wave ι θ ∂angVol = if ι = 0 then 1 else 0 := by
  have h : ∫ θ, wave ι θ ∂angVol = ∏ i : Fin 2, ∫ t, fourier (mode ι i) t ∂AddCircle.haarAddCircle :=
    integral_fintype_prod_eq_prod (fun i t => fourier (mode ι i) t)
  rw [h, Fin.prod_univ_two, integral_fourier_haar, integral_fourier_haar]
  obtain ⟨a, b⟩ := ι
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [mode, Prod.ext_iff, ha, hb]

lemma mode_sub (a ι : Label) : -mode (ι - a) = -mode ι + mode a := by
  funext i
  fin_cases i <;> simp [mode] <;> ring

lemma wave_mul (a ι : Label) (θ : Ang) : mFourier (-mode ι) θ * wave a θ = mFourier (-mode (ι - a)) θ := by
  rw [mode_sub, mFourier_add]
  rfl

/-- The labels as the multi-indices of the torus. -/
def modeEquiv : Label ≃ (Fin 2 → ℤ) := (finTwoArrowEquiv ℤ).symm

lemma modeEquiv_apply (ι : Label) : modeEquiv ι = mode ι := rfl

/-! ## 1. At one point: functions on the torus -/

section Point

variable {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] [NormedAddCommGroup F'] [NormedSpace ℂ F']

lemma integrable_wave_smul {f : Ang → E'} (hf : Integrable f angVol) (n : Fin 2 → ℤ) :
    Integrable (fun θ => mFourier n θ • f θ) angVol :=
  hf.bdd_smul (φ := fun θ => mFourier n θ) 1 (mFourier n).continuous.aestronglyMeasurable
    (ae_of_all _ fun θ => ((mFourier n).norm_coe_le_norm θ).trans_eq mFourier_norm)

/-- A constant linear map goes through the coefficient. -/
lemma coeff_clm [CompleteSpace E'] [CompleteSpace F'] (L : E' →L[ℂ] F') {f : Ang → E'} (hf : Integrable f angVol)
    (n : Fin 2 → ℤ) : mFourierCoeff (fun θ => L (f θ)) n = L (mFourierCoeff f n) := by
  show ∫ θ, mFourier (-n) θ • L (f θ) ∂angVol = L (∫ θ, mFourier (-n) θ • f θ ∂angVol)
  rw [← L.integral_comp_comm (integrable_wave_smul hf _)]
  simp only [map_smul]

/-- The coefficient of one wave times a constant. -/
lemma coeff_wave_smul [CompleteSpace E'] (a ι : Label) (v : E') :
    mFourierCoeff (fun θ => wave a θ • v) (mode ι) = if a = ι then v else 0 := by
  show ∫ θ, mFourier (-mode ι) θ • wave a θ • v ∂angVol = _
  have h : (fun θ : Ang => mFourier (-mode ι) θ • wave a θ • v) = fun θ => wave (a - ι) θ • v := by
    funext θ
    rw [smul_smul, wave_mul]
    congr 1
    simp only [wave]
    congr 2
    funext i
    fin_cases i <;> simp [mode]
  rw [h, integral_smul_const, integral_wave]
  by_cases hι : a = ι
  · simp [hι]
  · simp [hι, sub_eq_zero]

lemma integrable_norm_mul {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] {f : α → X} {g : α → Y} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => ‖f x‖ * ‖g x‖) μ :=
  hf.norm.integrable_mul hg.norm

lemma integrable_inner' {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] {f g : α → X} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => ⟪f x, g x⟫_ℂ) μ :=
  (integrable_norm_mul hf hg).mono' (hf.1.inner hg.1) (ae_of_all _ fun _ => norm_inner_le_norm _ _)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- **Parseval** for two square-integrable functions on the torus, the sum over all labels. -/
theorem hasSum_inner_coeff {f g : Ang → E} (hf : MemLp f 2 angVol) (hg : MemLp g 2 angVol) :
    HasSum (fun ι : Label => ⟪mFourierCoeff f (mode ι), mFourierCoeff g (mode ι)⟫_ℂ)
      (∫ θ, ⟪f θ, g θ⟫_ℂ ∂angVol) := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  set b := stdOrthonormalBasis ℂ E with hb
  have hfi : ∀ i, MemLp (fun θ => ⟪b i, f θ⟫_ℂ) 2 angVol := fun i => (innerSL ℂ (b i)).comp_memLp' hf
  have hgi : ∀ i, MemLp (fun θ => ⟪b i, g θ⟫_ℂ) 2 angVol := fun i => (innerSL ℂ (b i)).comp_memLp' hg
  have h1 : ∀ i, HasSum (fun n : Fin 2 → ℤ => ⟪mFourierCoeff f n, b i⟫_ℂ * ⟪b i, mFourierCoeff g n⟫_ℂ)
      (∫ θ, ⟪f θ, b i⟫_ℂ * ⟪b i, g θ⟫_ℂ ∂angVol) := by
    intro i
    have h := hasSum_prod_mFourierCoeff (d := Fin 2) ((hfi i).toLp _) ((hgi i).toLp _)
    have hc : ∀ (u : Ang → E) (hu : MemLp (fun θ => ⟪b i, u θ⟫_ℂ) 2 angVol), Integrable u angVol →
        ∀ n, mFourierCoeff (⇑(hu.toLp _)) n = ⟪b i, mFourierCoeff u n⟫_ℂ := by
      intro u hu hui n
      have e : mFourierCoeff (⇑(hu.toLp _)) n = mFourierCoeff (fun θ => innerSL ℂ (b i) (u θ)) n := by
        refine integral_congr_ae ?_
        filter_upwards [hu.coeFn_toLp] with θ hθ
        exact congrArg (fun z => mFourier (-n) θ • z) hθ
      rw [e, coeff_clm _ hui]
      rfl
    have e1 : (fun n : Fin 2 → ℤ => ⟪mFourierCoeff f n, b i⟫_ℂ * ⟪b i, mFourierCoeff g n⟫_ℂ)
        = fun n => conj (mFourierCoeff (⇑((hfi i).toLp _)) n) * mFourierCoeff (⇑((hgi i).toLp _)) n := by
      funext n
      rw [hc f (hfi i) (hf.integrable one_le_two), hc g (hgi i) (hg.integrable one_le_two), inner_conj_symm]
    have e2 : ∫ θ, ⟪f θ, b i⟫_ℂ * ⟪b i, g θ⟫_ℂ ∂angVol
        = ∫ θ, conj (((hfi i).toLp _) θ) * ((hgi i).toLp _) θ ∂angVol := by
      refine integral_congr_ae ?_
      filter_upwards [(hfi i).coeFn_toLp, (hgi i).coeFn_toLp] with θ h₁ h₂
      rw [h₁, h₂, inner_conj_symm]
    rw [e1, e2]
    exact h
  have h2 := hasSum_sum (s := Finset.univ) fun i _ => h1 i
  have h3 : ∑ i, ∫ θ, ⟪f θ, b i⟫_ℂ * ⟪b i, g θ⟫_ℂ ∂angVol = ∫ θ, ⟪f θ, g θ⟫_ℂ ∂angVol := by
    rw [← integral_finsetSum]
    · exact integral_congr_ae (ae_of_all _ fun θ => b.sum_inner_mul_inner (f θ) (g θ))
    · intro i _
      have hc : MemLp (fun θ => ⟪f θ, b i⟫_ℂ) 2 angVol :=
        hf.of_le (hf.1.inner aestronglyMeasurable_const) (ae_of_all _ fun θ => by
          refine (norm_inner_le_norm _ _).trans ?_
          rw [b.orthonormal.1 i, mul_one])
      exact hc.integrable_mul (hgi i)
  rw [h3] at h2
  simp only [b.sum_inner_mul_inner] at h2
  exact (modeEquiv.hasSum_iff.2 h2 :)

/-- **Parseval** for the norm. -/
theorem hasSum_normSq_coeff {f : Ang → E} (hf : MemLp f 2 angVol) :
    HasSum (fun ι : Label => ‖mFourierCoeff f (mode ι)‖ ^ 2) (∫ θ, ‖f θ‖ ^ 2 ∂angVol) := by
  have h := Complex.reCLM.hasSum (hasSum_inner_coeff hf hf)
  have e : ∀ v : E, (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := fun v => inner_self_eq_norm_sq (𝕜 := ℂ) v
  have e2 : Complex.reCLM (∫ θ, ⟪f θ, f θ⟫_ℂ ∂angVol) = ∫ θ, ‖f θ‖ ^ 2 ∂angVol := by
    rw [← Complex.reCLM.integral_comp_comm (integrable_inner' hf hf)]
    exact integral_congr_ae (ae_of_all _ fun θ => e (f θ))
  rw [e2] at h
  simpa only [Complex.reCLM_apply, e] using h

/-- **Bessel**: finitely many labels. -/
lemma sum_normSq_coeff_le {f : Ang → E} (hf : MemLp f 2 angVol) (s : Finset Label) :
    ∑ ι ∈ s, ‖mFourierCoeff f (mode ι)‖ ^ 2 ≤ ∫ θ, ‖f θ‖ ^ 2 ∂angVol :=
  sum_le_hasSum s (fun _ _ => sq_nonneg _) (hasSum_normSq_coeff hf)

lemma normSq_coeff_le {f : Ang → E} (hf : MemLp f 2 angVol) (ι : Label) :
    ‖mFourierCoeff f (mode ι)‖ ^ 2 ≤ ∫ θ, ‖f θ‖ ^ 2 ∂angVol :=
  le_hasSum (hasSum_normSq_coeff hf) ι fun _ _ => sq_nonneg _

/-- The products of the sizes of the coefficients of two functions have a sum. -/
lemma summable_norm_mul_coeff {E₂ : Type*} [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    [FiniteDimensional ℂ E₂] {f : Ang → E} {g : Ang → E₂} (hf : MemLp f 2 angVol) (hg : MemLp g 2 angVol) :
    Summable fun ι : Label => ‖mFourierCoeff f (mode ι)‖ * ‖mFourierCoeff g (mode ι)‖ :=
  Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun ι => by nlinarith [sq_nonneg (‖mFourierCoeff f (mode ι)‖ - ‖mFourierCoeff g (mode ι)‖)])
    (((hasSum_normSq_coeff hf).summable.add (hasSum_normSq_coeff hg).summable).div_const 2)

/-! ### Finite trigonometric families at one point -/

lemma continuous_trig_ang (s : Finset Label) (A : Label → Pos → E') (x : Pos) :
    Continuous fun θ => trig s A (x, θ) :=
  continuous_finsetSum _ fun j _ => (continuous_wave j).smul (continuous_const : Continuous fun _ : Ang => A j x)

lemma memLp_trig_ang (s : Finset Label) (A : Label → Pos → E') (x : Pos) :
    MemLp (fun θ => trig s A (x, θ)) 2 angVol :=
  (continuous_trig_ang s A x).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The coefficients of a finite family, at every point. -/
theorem hat_trig [CompleteSpace E'] (s : Finset Label) (A : Label → Pos → E') (ι : Label) (x : Pos) :
    hat (trig s A) ι x = if ι ∈ s then A ι x else 0 := by
  have h : hat (trig s A) ι x = ∑ j ∈ s, mFourierCoeff (fun θ => wave j θ • A j x) (mode ι) := by
    rw [hat_eq_integral]
    simp only [trig, Finset.smul_sum]
    exact integral_finsetSum _ fun j _ => integrable_wave_smul
      (((continuous_wave j).smul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) _
  rw [h]
  simp only [coeff_wave_smul]
  exact Finset.sum_ite_eq' s ι fun j => A j x

/-- A wave as a factor shifts the label. -/
lemma hat_wave_smul (a ι : Label) (F : Pos × Ang → E') (x : Pos) :
    hat (fun p => wave a p.2 • F p) ι x = hat F (ι - a) x := by
  rw [hat_eq_integral, hat_eq_integral]
  exact integral_congr_ae (ae_of_all _ fun θ => by
    show mFourier (-mode ι) θ • wave a θ • F (x, θ) = mFourier (-mode (ι - a)) θ • F (x, θ)
    rw [smul_smul, wave_mul])

lemma lin_trig (L : E' →ₗ[ℂ] F') (s : Finset Label) (A : Label → Pos → E') (p : Pos × Ang) :
    L (trig s A p) = trig s (fun j x => L (A j x)) p := by
  simp only [trig, map_sum, map_smul]

/-- The pairing of a finite family with a square-integrable function on the torus. -/
theorem integral_inner_trig_left (s : Finset Label) (A : Label → Pos → E) (x : Pos) {g : Ang → E}
    (hg : MemLp g 2 angVol) :
    ∫ θ, ⟪trig s A (x, θ), g θ⟫_ℂ ∂angVol = ∑ j ∈ s, ⟪A j x, mFourierCoeff g (mode j)⟫_ℂ := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  have h := hasSum_inner_coeff (memLp_trig_ang s A x) hg
  have e : ∀ ι, mFourierCoeff (fun θ => trig s A (x, θ)) (mode ι) = if ι ∈ s then A ι x else 0 :=
    fun ι => hat_trig s A ι x
  have h' : HasSum (fun ι : Label => ⟪mFourierCoeff (fun θ => trig s A (x, θ)) (mode ι),
      mFourierCoeff g (mode ι)⟫_ℂ) (∑ j ∈ s, ⟪A j x, mFourierCoeff g (mode j)⟫_ℂ) := by
    have h0 : ∑ j ∈ s, ⟪A j x, mFourierCoeff g (mode j)⟫_ℂ
        = ∑ j ∈ s, ⟪mFourierCoeff (fun θ => trig s A (x, θ)) (mode j), mFourierCoeff g (mode j)⟫_ℂ :=
      Finset.sum_congr rfl fun j hj => by rw [e, if_pos hj]
    rw [h0]
    exact hasSum_sum_of_ne_finset_zero fun ι hι => by rw [e, if_neg hι, inner_zero_left]
  exact h.unique h'

/-- The same with the family on the right. -/
theorem integral_inner_trig_right (s : Finset Label) (A : Label → Pos → E) (x : Pos) {g : Ang → E}
    (hg : MemLp g 2 angVol) :
    ∫ θ, ⟪g θ, trig s A (x, θ)⟫_ℂ ∂angVol = ∑ j ∈ s, ⟪mFourierCoeff g (mode j), A j x⟫_ℂ := by
  have h := congrArg (starRingEnd ℂ) (integral_inner_trig_left s A x hg)
  rw [← integral_conj, map_sum] at h
  simpa only [inner_conj_symm] using h

/-- Parseval for a finite family. -/
theorem integral_normSq_trig (s : Finset Label) (A : Label → Pos → E) (x : Pos) :
    ∫ θ, ‖trig s A (x, θ)‖ ^ 2 ∂angVol = ∑ j ∈ s, ‖A j x‖ ^ 2 := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  have h := hasSum_normSq_coeff (memLp_trig_ang s A x)
  have e : ∀ ι, mFourierCoeff (fun θ => trig s A (x, θ)) (mode ι) = if ι ∈ s then A ι x else 0 :=
    fun ι => hat_trig s A ι x
  have h' : HasSum (fun ι : Label => ‖mFourierCoeff (fun θ => trig s A (x, θ)) (mode ι)‖ ^ 2)
      (∑ j ∈ s, ‖A j x‖ ^ 2) := by
    have h0 : ∑ j ∈ s, ‖A j x‖ ^ 2 = ∑ j ∈ s, ‖mFourierCoeff (fun θ => trig s A (x, θ)) (mode j)‖ ^ 2 :=
      Finset.sum_congr rfl fun j hj => by rw [e, if_pos hj]
    rw [h0]
    exact hasSum_sum_of_ne_finset_zero fun ι hι => by rw [e, if_neg hι, norm_zero]; norm_num
  exact h.unique h'

end Point

/-! ## 2. A function on `Pos × Ang`, at almost every point `x` -/

instance sfinite_muA (A : Set Pos) : SFinite (muA A) := by unfold muA; infer_instance

instance sfinite_muT (A : Set Pos) : SFinite (muT A) := by unfold muT; infer_instance

lemma muA_mono {A B : Set Pos} (h : A ⊆ B) : muA A ≤ muA B := by
  unfold muA
  rw [← restrict_withDensity' A, ← restrict_withDensity' B]
  exact Measure.restrict_mono h le_rfl

lemma muT_mono {A B : Set Pos} (h : A ⊆ B) : muT A ≤ muT B := by
  unfold muT
  exact Measure.prod_mono (muA_mono h) le_rfl

section Slice

variable {A : Set Pos} {E' : Type*} [NormedAddCommGroup E']

lemma integrable_normSq {F : Pos × Ang → E'} (hF : MemLp F 2 (muT A)) :
    Integrable (fun p => ‖F p‖ ^ 2) (muT A) :=
  (memLp_two_iff_integrable_sq_norm hF.1).1 hF

/-- At almost every `x` the function of the angles is square-integrable. -/
lemma ae_memLp_slice {F : Pos × Ang → E'} (hF : MemLp F 2 (muT A)) :
    ∀ᵐ x ∂muA A, MemLp (fun θ => F (x, θ)) 2 angVol := by
  have h1 : AEStronglyMeasurable F ((muA A).prod angVol) := hF.1
  have h2 : Integrable (fun p => ‖F p‖ ^ 2) ((muA A).prod angVol) := integrable_normSq hF
  filter_upwards [h1.prodMk_left, h2.prod_right_ae] with x hm hi
  exact (memLp_two_iff_integrable_sq_norm hm).2 hi

lemma integrable_normSq_slice {F : Pos × Ang → E'} (hF : MemLp F 2 (muT A)) :
    Integrable (fun x => ∫ θ, ‖F (x, θ)‖ ^ 2 ∂angVol) (muA A) := by
  have h2 : Integrable (fun p => ‖F p‖ ^ 2) ((muA A).prod angVol) := integrable_normSq hF
  exact h2.integral_prod_left

lemma integral_normSq_muT {F : Pos × Ang → E'} (hF : MemLp F 2 (muT A)) :
    ∫ p, ‖F p‖ ^ 2 ∂muT A = ∫ x, ∫ θ, ‖F (x, θ)‖ ^ 2 ∂angVol ∂muA A := by
  have h2 : Integrable (fun p => ‖F p‖ ^ 2) ((muA A).prod angVol) := integrable_normSq hF
  exact integral_prod _ h2

lemma aestronglyMeasurable_hat [NormedSpace ℂ E'] {F : Pos × Ang → E'} (hF : AEStronglyMeasurable F (muT A))
    (ι : Label) : AEStronglyMeasurable (hat F ι) (muA A) := by
  have h : AEStronglyMeasurable (fun p : Pos × Ang => mFourier (-mode ι) p.2 • F p) ((muA A).prod angVol) :=
    (((mFourier (-mode ι)).continuous.comp continuous_snd).aestronglyMeasurable).smul hF
  exact h.integral_prod_right'

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- A constant linear map goes through `hat`, at almost every point, for all labels. -/
lemma ae_hat_lin {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F'] [CompleteSpace F'] (L : E →ₗ[ℂ] F')
    {F : Pos × Ang → E} (hF : MemLp F 2 (muT A)) :
    ∀ᵐ x ∂muA A, ∀ ι : Label, hat (fun p => L (F p)) ι x = L (hat F ι x) := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  filter_upwards [ae_memLp_slice hF] with x hx ι
  exact coeff_clm (LinearMap.toContinuousLinearMap L) (hx.integrable one_le_two) (mode ι)

lemma memLp_lin {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace ℂ F'] (L : E →ₗ[ℂ] F') {F : α → E} (hF : MemLp F 2 μ) : MemLp (fun p => L (F p)) 2 μ :=
  (LinearMap.toContinuousLinearMap L).comp_memLp' hF

/-- **Parseval at almost every point**, for two functions. -/
theorem ae_hasSum_inner {F H : Pos × Ang → E} (hF : MemLp F 2 (muT A)) (hH : MemLp H 2 (muT A)) :
    ∀ᵐ x ∂muA A, HasSum (fun ι : Label => ⟪hat F ι x, hat H ι x⟫_ℂ) (∫ θ, ⟪F (x, θ), H (x, θ)⟫_ℂ ∂angVol) := by
  filter_upwards [ae_memLp_slice hF, ae_memLp_slice hH] with x hf hg
  exact hasSum_inner_coeff hf hg

/-- **Parseval at almost every point**, for the norm. -/
theorem ae_hasSum_normSq {F : Pos × Ang → E} (hF : MemLp F 2 (muT A)) :
    ∀ᵐ x ∂muA A, HasSum (fun ι : Label => ‖hat F ι x‖ ^ 2) (∫ θ, ‖F (x, θ)‖ ^ 2 ∂angVol) := by
  filter_upwards [ae_memLp_slice hF] with x hf
  exact hasSum_normSq_coeff hf

lemma ae_summable_norm_mul {E₂ : Type*} [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [FiniteDimensional ℂ E₂]
    {F : Pos × Ang → E} {H : Pos × Ang → E₂} (hF : MemLp F 2 (muT A)) (hH : MemLp H 2 (muT A)) :
    ∀ᵐ x ∂muA A, Summable fun ι : Label => ‖hat F ι x‖ * ‖hat H ι x‖ := by
  filter_upwards [ae_memLp_slice hF, ae_memLp_slice hH] with x hf hg
  exact summable_norm_mul_coeff hf hg

/-- The pairing of a finite family with a function, at almost every point. -/
theorem ae_integral_inner_trig {H : Pos × Ang → E} (hH : MemLp H 2 (muT A)) :
    ∀ᵐ x ∂muA A, ∀ (s : Finset Label) (B : Label → Pos → E),
      ∫ θ, ⟪trig s B (x, θ), H (x, θ)⟫_ℂ ∂angVol = ∑ j ∈ s, ⟪B j x, hat H j x⟫_ℂ := by
  filter_upwards [ae_memLp_slice hH] with x hx s B
  exact integral_inner_trig_left s B x hx

/-! ## 3. The integrals over a region -/

lemma memLp_hat {F : Pos × Ang → E} (hF : MemLp F 2 (muT A)) (ι : Label) : MemLp (hat F ι) 2 (muA A) := by
  have hm := aestronglyMeasurable_hat hF.1 ι
  rw [memLp_two_iff_integrable_sq_norm hm]
  refine (integrable_normSq_slice hF).mono' (hm.norm.pow 2) ?_
  filter_upwards [ae_memLp_slice hF] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact normSq_coeff_le hx ι

lemma integrable_normSq_hat {F : Pos × Ang → E} (hF : MemLp F 2 (muT A)) (ι : Label) :
    Integrable (fun x => ‖hat F ι x‖ ^ 2) (muA A) :=
  (memLp_two_iff_integrable_sq_norm (memLp_hat hF ι).1).1 (memLp_hat hF ι)

/-- The integrals of `|F_ι|²` have a sum over all labels. -/
theorem summable_integral_normSq_hat {F : Pos × Ang → E} (hF : MemLp F 2 (muT A)) :
    Summable fun ι : Label => ∫ x, ‖hat F ι x‖ ^ 2 ∂muA A := by
  refine summable_of_sum_le (c := ∫ x, ∫ θ, ‖F (x, θ)‖ ^ 2 ∂angVol ∂muA A)
    (fun ι => integral_nonneg fun _ => sq_nonneg _) fun s => ?_
  rw [← integral_finsetSum s fun ι _ => integrable_normSq_hat hF ι]
  refine integral_mono_ae (integrable_finsetSum s fun ι _ => integrable_normSq_hat hF ι)
    (integrable_normSq_slice hF) ?_
  filter_upwards [ae_memLp_slice hF] with x hx
  exact sum_normSq_coeff_le hx s

theorem summable_integral_norm_mul_hat {E₂ : Type*} [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    [FiniteDimensional ℂ E₂] {F : Pos × Ang → E} {H : Pos × Ang → E₂} (hF : MemLp F 2 (muT A))
    (hH : MemLp H 2 (muT A)) : Summable fun ι : Label => ∫ x, ‖hat F ι x‖ * ‖hat H ι x‖ ∂muA A := by
  refine Summable.of_nonneg_of_le (fun ι => integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun ι => ?_) (((summable_integral_normSq_hat hF).add (summable_integral_normSq_hat hH)).div_const 2)
  rw [← integral_add (integrable_normSq_hat hF ι) (integrable_normSq_hat hH ι), ← integral_div]
  refine integral_mono (integrable_norm_mul (memLp_hat hF ι) (memLp_hat hH ι))
    (((integrable_normSq_hat hF ι).add (integrable_normSq_hat hH ι)).div_const 2) fun x => ?_
  show ‖hat F ι x‖ * ‖hat H ι x‖ ≤ (‖hat F ι x‖ ^ 2 + ‖hat H ι x‖ ^ 2) / 2
  nlinarith [sq_nonneg (‖hat F ι x‖ - ‖hat H ι x‖)]

/-- **Parseval over the region**: `Σ_ι ∫_A F̄_ι·H_ι = ∫_{A × Ang} F̄·H`. -/
theorem hasSum_integral_inner_hat {F H : Pos × Ang → E} (hF : MemLp F 2 (muT A)) (hH : MemLp H 2 (muT A)) :
    HasSum (fun ι : Label => ∫ x, ⟪hat F ι x, hat H ι x⟫_ℂ ∂muA A) (∫ p, ⟪F p, H p⟫_ℂ ∂muT A) := by
  have hi : ∀ ι, Integrable (fun x => ⟪hat F ι x, hat H ι x⟫_ℂ) (muA A) := fun ι =>
    integrable_inner' (memLp_hat hF ι) (memLp_hat hH ι)
  have h := hasSum_integral_of_summable_integral_norm (μ := muA A)
    (F := fun (ι : Label) x => ⟪hat F ι x, hat H ι x⟫_ℂ) hi
    (Summable.of_nonneg_of_le (fun ι => integral_nonneg fun _ => norm_nonneg _)
      (fun ι => integral_mono (hi ι).norm (integrable_norm_mul (memLp_hat hF ι) (memLp_hat hH ι))
        fun x => norm_inner_le_norm _ _)
      (summable_integral_norm_mul_hat hF hH))
  have h2 : Integrable (fun p => ⟪F p, H p⟫_ℂ) ((muA A).prod angVol) := integrable_inner' hF hH
  have e : ∫ x, ∑' ι : Label, ⟪hat F ι x, hat H ι x⟫_ℂ ∂muA A = ∫ p, ⟪F p, H p⟫_ℂ ∂muT A := by
    refine Eq.trans ?_ (integral_prod _ h2).symm
    refine integral_congr_ae ?_
    filter_upwards [ae_hasSum_inner hF hH] with x hx
    exact hx.tsum_eq
  rwa [e] at h

/-! ### With a bounded weight -/

/-- Measurable and bounded on `A`. -/
def BddFun (A : Set Pos) (f : Pos → ℝ) : Prop :=
  AEStronglyMeasurable f (muA A) ∧ ∃ B : ℝ, ∀ᵐ x ∂muA A, |f x| ≤ B

/-- Measurable and bounded on `A`, with one bound for all labels. -/
def BddWeight (A : Set Pos) (c : Label → Pos → ℝ) : Prop :=
  (∀ ι, AEStronglyMeasurable (c ι) (muA A)) ∧ ∃ B : ℝ, ∀ ι, ∀ᵐ x ∂muA A, |c ι x| ≤ B

lemma BddFun.weight {f : Pos → ℝ} (h : BddFun A f) : BddWeight A fun _ => f :=
  ⟨fun _ => h.1, h.2.imp fun _ hB _ => hB⟩

lemma BddFun.const (a : ℝ) : BddFun A fun _ => a :=
  ⟨aestronglyMeasurable_const, |a|, ae_of_all _ fun _ => le_rfl⟩

lemma BddFun.of_eq {f g : Pos → ℝ} (h : BddFun A f) (e : ∀ x, g x = f x) : BddFun A g := by
  rw [funext e]; exact h

lemma BddWeight.of_eq {c d : Label → Pos → ℝ} (h : BddWeight A c) (e : ∀ ι x, d ι x = c ι x) : BddWeight A d := by
  rw [show d = c from funext fun ι => funext (e ι)]; exact h

lemma BddFun.add {f g : Pos → ℝ} (hf : BddFun A f) (hg : BddFun A g) : BddFun A fun x => f x + g x := by
  obtain ⟨hfm, B, hB⟩ := hf
  obtain ⟨hgm, C, hC⟩ := hg
  refine ⟨hfm.add hgm, B + C, ?_⟩
  filter_upwards [hB, hC] with x h1 h2
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

lemma BddFun.mul {f g : Pos → ℝ} (hf : BddFun A f) (hg : BddFun A g) : BddFun A fun x => f x * g x := by
  obtain ⟨hfm, B, hB⟩ := hf
  obtain ⟨hgm, C, hC⟩ := hg
  refine ⟨hfm.mul hgm, B * C, ?_⟩
  filter_upwards [hB, hC] with x h1 h2
  rw [abs_mul]
  exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)

/-- One constant for each label, with one bound. -/
lemma BddWeight.const {a : Label → ℝ} (h : ∃ B, ∀ ι, |a ι| ≤ B) : BddWeight A fun ι _ => a ι :=
  ⟨fun _ => aestronglyMeasurable_const, h.imp fun _ hB ι => ae_of_all _ fun _ => hB ι⟩

/-- A label-dependent constant that takes values in a finite list. -/
lemma BddWeight.const_of_mem {a : Label → ℝ} (s : Finset ℝ) (h : ∀ ι, a ι ∈ s) : BddWeight A fun ι _ => a ι :=
  BddWeight.const ⟨∑ b ∈ s, |b|, fun ι => Finset.single_le_sum (f := fun b => |b|) (fun _ _ => abs_nonneg _) (h ι)⟩

lemma BddWeight.add {c d : Label → Pos → ℝ} (hc : BddWeight A c) (hd : BddWeight A d) :
    BddWeight A fun ι x => c ι x + d ι x := by
  obtain ⟨hcm, B, hB⟩ := hc
  obtain ⟨hdm, C, hC⟩ := hd
  refine ⟨fun ι => (hcm ι).add (hdm ι), B + C, fun ι => ?_⟩
  filter_upwards [hB ι, hC ι] with x h1 h2
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

lemma BddWeight.neg {c : Label → Pos → ℝ} (hc : BddWeight A c) : BddWeight A fun ι x => -c ι x :=
  ⟨fun ι => (hc.1 ι).neg, hc.2.imp fun _ hB ι => (hB ι).mono fun _ h => by rwa [abs_neg]⟩

lemma BddWeight.sub {c d : Label → Pos → ℝ} (hc : BddWeight A c) (hd : BddWeight A d) :
    BddWeight A fun ι x => c ι x - d ι x := by
  simpa only [sub_eq_add_neg] using hc.add hd.neg

/-- The integrals of the functions `f ι` over `A` exist and have a sum over all labels. -/
def IntSum (A : Set Pos) (f : Label → Pos → ℝ) : Prop :=
  (∀ ι, Integrable (f ι) (muA A)) ∧ Summable fun ι : Label => ∫ x, f ι x ∂muA A

lemma IntSum.add {f g : Label → Pos → ℝ} (hf : IntSum A f) (hg : IntSum A g) :
    IntSum A fun ι x => f ι x + g ι x :=
  ⟨fun ι => (hf.1 ι).add (hg.1 ι),
    (hf.2.add hg.2).congr fun ι => (integral_add (hf.1 ι) (hg.1 ι)).symm⟩

lemma IntSum.sub {f g : Label → Pos → ℝ} (hf : IntSum A f) (hg : IntSum A g) :
    IntSum A fun ι x => f ι x - g ι x :=
  ⟨fun ι => (hf.1 ι).sub (hg.1 ι),
    (hf.2.sub hg.2).congr fun ι => (integral_sub (hf.1 ι) (hg.1 ι)).symm⟩

lemma IntSum.const_mul {f : Label → Pos → ℝ} (hf : IntSum A f) (a : ℝ) : IntSum A fun ι x => a * f ι x :=
  ⟨fun ι => (hf.1 ι).const_mul a, (hf.2.mul_left a).congr fun ι => (integral_const_mul a (f ι)).symm⟩

lemma IntSum.congr {f g : Label → Pos → ℝ} (hf : IntSum A f) (h : ∀ ι, f ι =ᵐ[muA A] g ι) : IntSum A g :=
  ⟨fun ι => (hf.1 ι).congr (h ι), hf.2.congr fun ι => integral_congr_ae (h ι)⟩

lemma IntSum.sum {κ : Type*} (s : Finset κ) {f : κ → Label → Pos → ℝ} (h : ∀ k ∈ s, IntSum A (f k)) :
    IntSum A fun ι x => ∑ k ∈ s, f k ι x :=
  ⟨fun ι => integrable_finsetSum s fun k hk => (h k hk).1 ι,
    (summable_sum fun k hk => (h k hk).2).congr fun ι => (integral_finsetSum s fun k hk => (h k hk).1 ι).symm⟩

/-- A family that is 0 outside a finite set of labels. -/
lemma IntSum.of_finite {f : Label → Pos → ℝ} (hi : ∀ ι, Integrable (f ι) (muA A)) (s : Finset Label)
    (h0 : ∀ ι ∉ s, f ι =ᵐ[muA A] 0) : IntSum A f :=
  ⟨hi, summable_of_ne_finset_zero (s := s) fun ι hι => by rw [integral_congr_ae (h0 ι hι)]; simp⟩

/-- A weight times `‖L F_ι‖·‖M H_ι‖`, `L` and `M` constant linear maps. -/
theorem intSum_weight_norm_mul {E₂ X Y : Type*} [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    [FiniteDimensional ℂ E₂] [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {c : Label → Pos → ℝ} (hc : BddWeight A c) (L : E →ₗ[ℂ] X) (M : E₂ →ₗ[ℂ] Y) {F : Pos × Ang → E}
    {H : Pos × Ang → E₂} (hF : MemLp F 2 (muT A)) (hH : MemLp H 2 (muT A)) :
    IntSum A fun ι x => c ι x * (‖L (hat F ι x)‖ * ‖M (hat H ι x)‖) := by
  obtain ⟨hcm, B, hB⟩ := hc
  set L' := LinearMap.toContinuousLinearMap L with hL'
  set M' := LinearMap.toContinuousLinearMap M with hM'
  set K : ℝ := max B 0 * (‖L'‖ * ‖M'‖) with hK
  have hbd : ∀ ι, ∀ᵐ x ∂muA A, ‖c ι x * (‖L (hat F ι x)‖ * ‖M (hat H ι x)‖)‖
      ≤ K * (‖hat F ι x‖ * ‖hat H ι x‖) := by
    intro ι
    filter_upwards [hB ι] with x hx
    have h1 : ‖L (hat F ι x)‖ ≤ ‖L'‖ * ‖hat F ι x‖ := L'.le_opNorm _
    have h2 : ‖M (hat H ι x)‖ ≤ ‖M'‖ * ‖hat H ι x‖ := M'.le_opNorm _
    have h3 : ‖L (hat F ι x)‖ * ‖M (hat H ι x)‖ ≤ (‖L'‖ * ‖M'‖) * (‖hat F ι x‖ * ‖hat H ι x‖) := by
      refine (mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq ?_
      ring
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), hK,
      mul_assoc (max B 0)]
    exact mul_le_mul (hx.trans (le_max_left _ _)) h3 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (le_max_right _ _)
  have hm : ∀ ι, AEStronglyMeasurable (fun x => c ι x * (‖L (hat F ι x)‖ * ‖M (hat H ι x)‖)) (muA A) := by
    intro ι
    exact (hcm ι).mul ((L'.continuous.comp_aestronglyMeasurable (memLp_hat hF ι).1).norm.mul
      (M'.continuous.comp_aestronglyMeasurable (memLp_hat hH ι).1).norm)
  have hg : ∀ ι, Integrable (fun x => K * (‖hat F ι x‖ * ‖hat H ι x‖)) (muA A) := fun ι =>
    (integrable_norm_mul (memLp_hat hF ι) (memLp_hat hH ι)).const_mul K
  refine ⟨fun ι => (hg ι).mono' (hm ι) (hbd ι), ?_⟩
  refine Summable.of_norm_bounded ((summable_integral_norm_mul_hat hF hH).mul_left K) fun ι => ?_
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le (hg ι) (hbd ι)

/-- A weight times `‖L F_ι‖²`. -/
theorem intSum_weight_normSq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {c : Label → Pos → ℝ}
    (hc : BddWeight A c) (L : E →ₗ[ℂ] X) {F : Pos × Ang → E} (hF : MemLp F 2 (muT A)) :
    IntSum A fun ι x => c ι x * ‖L (hat F ι x)‖ ^ 2 := by
  simpa only [sq] using intSum_weight_norm_mul hc L L hF hF

/-- A weight times `Re ⟪F_ι, H_ι⟫`. -/
theorem intSum_weight_re_inner {c : Label → Pos → ℝ} (hc : BddWeight A c) {F H : Pos × Ang → E}
    (hF : MemLp F 2 (muT A)) (hH : MemLp H 2 (muT A)) :
    IntSum A fun ι x => c ι x * (⟪hat F ι x, hat H ι x⟫_ℂ).re := by
  obtain ⟨hcm, B, hB⟩ := hc
  have h1 := intSum_weight_norm_mul (A := A) (c := fun _ _ => max B 0)
    (BddWeight.const (a := fun _ => max B 0) ⟨|max B 0|, fun _ => le_rfl⟩) LinearMap.id LinearMap.id hF hH
  simp only [LinearMap.id_coe, id_eq] at h1
  have hbd : ∀ ι, ∀ᵐ x ∂muA A, ‖c ι x * (⟪hat F ι x, hat H ι x⟫_ℂ).re‖
      ≤ max B 0 * (‖hat F ι x‖ * ‖hat H ι x‖) := by
    intro ι
    filter_upwards [hB ι] with x hx
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul (hx.trans (le_max_left _ _)) ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _))
      (abs_nonneg _) (le_max_right _ _)
  have hm : ∀ ι, AEStronglyMeasurable (fun x => c ι x * (⟪hat F ι x, hat H ι x⟫_ℂ).re) (muA A) := fun ι =>
    (hcm ι).mul (Complex.continuous_re.comp_aestronglyMeasurable
      ((memLp_hat hF ι).1.inner (memLp_hat hH ι).1))
  refine ⟨fun ι => (h1.1 ι).mono' (hm ι) (hbd ι), ?_⟩
  exact Summable.of_norm_bounded h1.2 fun ι => norm_integral_le_of_norm_le (h1.1 ι) (hbd ι)

/- `Σ_ι ∫_A c |L F_ι|² = ∫ c |L F|²`, given Parseval for `L F` at each point. Used in `hasSum_weight_normSq`. -/
private theorem hasSum_integral_weight_normSq_aux {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {c : Pos → ℝ} (hc : BddFun A c) (L : E →ₗ[ℂ] X) {F : Pos × Ang → E} (hF : MemLp F 2 (muT A))
    (hX : ∀ x, MemLp (fun θ => L (F (x, θ))) 2 angVol →
      HasSum (fun ι : Label => ‖mFourierCoeff (fun θ => L (F (x, θ))) (mode ι)‖ ^ 2)
        (∫ θ, ‖L (F (x, θ))‖ ^ 2 ∂angVol)) :
    HasSum (fun ι : Label => ∫ x, c x * ‖L (hat F ι x)‖ ^ 2 ∂muA A) (∫ p, c p.1 * ‖L (F p)‖ ^ 2 ∂muT A) := by
  have hLF : MemLp (fun p => L (F p)) 2 (muT A) := memLp_lin L hF
  have hsum := intSum_weight_normSq (A := A) hc.weight L hF
  have habs : BddFun A fun x => |c x| :=
    ⟨by simpa only [Real.norm_eq_abs] using hc.1.norm, hc.2.imp fun B hB => hB.mono fun _ h => by rwa [abs_abs]⟩
  have hsa := intSum_weight_normSq (A := A) habs.weight L hF
  have h := hasSum_integral_of_summable_integral_norm (μ := muA A)
    (F := fun (ι : Label) x => c x * ‖L (hat F ι x)‖ ^ 2) hsum.1
    (hsa.2.congr fun ι => integral_congr_ae (ae_of_all _ fun x => by
      show |c x| * ‖L (hat F ι x)‖ ^ 2 = ‖c x * ‖L (hat F ι x)‖ ^ 2‖
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]))
  obtain ⟨hcm, B, hB⟩ := hc
  have hcm' : AEStronglyMeasurable (fun p : Pos × Ang => c p.1) ((muA A).prod angVol) := hcm.comp_fst
  have hB' : ∀ᵐ p ∂(muA A).prod angVol, ‖c p.1‖ ≤ B := Measure.quasiMeasurePreserving_fst.ae hB
  have h0 : Integrable (fun p => ‖L (F p)‖ ^ 2) ((muA A).prod angVol) := integrable_normSq hLF
  have h2 : Integrable (fun p => c p.1 * ‖L (F p)‖ ^ 2) ((muA A).prod angVol) := h0.bdd_mul hcm' hB'
  have e : ∫ x, ∑' ι : Label, c x * ‖L (hat F ι x)‖ ^ 2 ∂muA A = ∫ p, c p.1 * ‖L (F p)‖ ^ 2 ∂muT A := by
    refine Eq.trans ?_ (integral_prod _ h2).symm
    refine integral_congr_ae ?_
    filter_upwards [ae_hat_lin L hF, ae_memLp_slice hLF] with x hx hm
    show ∑' ι : Label, c x * ‖L (hat F ι x)‖ ^ 2 = ∫ θ, c x * ‖L (F (x, θ))‖ ^ 2 ∂angVol
    rw [tsum_mul_left, integral_const_mul]
    congr 1
    refine ((hX x hm).congr_fun fun ι => ?_).tsum_eq
    rw [← hx ι]
    rfl
  rwa [e] at h

end Slice

section Weighted

variable {A : Set Pos} {E E₂ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [FiniteDimensional ℂ E₂]

/-- `Σ_ι ∫_A c |L F_ι|² = ∫_{A × Ang} c |L F|²`, for `L` into a finite-dimensional space. -/
theorem hasSum_weight_normSq {c : Pos → ℝ} (hc : BddFun A c) (L : E →ₗ[ℂ] E₂) {F : Pos × Ang → E}
    (hF : MemLp F 2 (muT A)) :
    HasSum (fun ι : Label => ∫ x, c x * ‖L (hat F ι x)‖ ^ 2 ∂muA A) (∫ p, c p.1 * ‖L (F p)‖ ^ 2 ∂muT A) :=
  have : CompleteSpace E₂ := FiniteDimensional.complete ℂ E₂
  hasSum_integral_weight_normSq_aux hc L hF fun _ h => hasSum_normSq_coeff h

/-- `Σ_ι ∫_A |F_ι|² = ∫_{A × Ang} |F|²`. -/
theorem hasSum_integral_normSq_hat {F : Pos × Ang → E} (hF : MemLp F 2 (muT A)) :
    HasSum (fun ι : Label => ∫ x, ‖hat F ι x‖ ^ 2 ∂muA A) (∫ p, ‖F p‖ ^ 2 ∂muT A) := by
  simpa only [one_mul, LinearMap.id_coe, id_eq] using
    hasSum_weight_normSq (BddFun.const (A := A) 1) LinearMap.id hF

/-! ### Finite families over a region -/

lemma memLp_trig {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] (s : Finset Label) (B : Label → Pos → E')
    (hB : ∀ j ∈ s, MemLp (B j) 2 (muA A)) : MemLp (trig s B) 2 (muT A) := by
  have h : ∀ j ∈ s, MemLp (fun p : Pos × Ang => wave j p.2 • B j p.1) 2 ((muA A).prod angVol) := by
    intro j hj
    have h1 := (hB j hj).comp_fst angVol
    refine h1.of_le
      ((((continuous_wave j).comp continuous_snd).aestronglyMeasurable).smul h1.1) (ae_of_all _ fun p => ?_)
    rw [norm_smul, norm_wave, one_mul]
  exact memLp_finsetSum s h

/-- `∫_{A × Ang} ⟪trig B, H⟫ = Σ_j ∫_A ⟪B_j, H_j⟫`. -/
theorem integral_inner_trig (s : Finset Label) (B : Label → Pos → E) {H : Pos × Ang → E}
    (hB : ∀ j ∈ s, MemLp (B j) 2 (muA A)) (hH : MemLp H 2 (muT A)) :
    ∫ p, ⟪trig s B p, H p⟫_ℂ ∂muT A = ∑ j ∈ s, ∫ x, ⟪B j x, hat H j x⟫_ℂ ∂muA A := by
  have h2 : Integrable (fun p => ⟪trig s B p, H p⟫_ℂ) ((muA A).prod angVol) :=
    integrable_inner' (memLp_trig s B hB) hH
  refine (integral_prod _ h2).trans ?_
  rw [← integral_finsetSum s fun j hj => integrable_inner' (hB j hj) (memLp_hat hH j)]
  refine integral_congr_ae ?_
  filter_upwards [ae_integral_inner_trig hH] with x hx
  exact hx s B

/-- `∫_{A × Ang} c |trig B|² = Σ_j ∫_A c |B_j|²`. -/
theorem integral_weight_normSq_trig {c : Pos → ℝ} (hc : BddFun A c) (s : Finset Label) (B : Label → Pos → E)
    (hB : ∀ j ∈ s, MemLp (B j) 2 (muA A)) :
    ∫ p, c p.1 * ‖trig s B p‖ ^ 2 ∂muT A = ∑ j ∈ s, ∫ x, c x * ‖B j x‖ ^ 2 ∂muA A := by
  obtain ⟨hcm, C, hC⟩ := hc
  have hcm' : AEStronglyMeasurable (fun p : Pos × Ang => c p.1) ((muA A).prod angVol) := hcm.comp_fst
  have hC' : ∀ᵐ p ∂(muA A).prod angVol, ‖c p.1‖ ≤ C := Measure.quasiMeasurePreserving_fst.ae hC
  have h0 : Integrable (fun p => ‖trig s B p‖ ^ 2) ((muA A).prod angVol) :=
    integrable_normSq (memLp_trig s B hB)
  have h2 : Integrable (fun p => c p.1 * ‖trig s B p‖ ^ 2) ((muA A).prod angVol) := h0.bdd_mul hcm' hC'
  have h3 : ∀ j ∈ s, Integrable (fun x => c x * ‖B j x‖ ^ 2) (muA A) := fun j hj =>
    ((memLp_two_iff_integrable_sq_norm (hB j hj).1).1 (hB j hj)).bdd_mul hcm hC
  refine (integral_prod _ h2).trans ?_
  rw [← integral_finsetSum s h3]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show ∫ θ, c x * ‖trig s B (x, θ)‖ ^ 2 ∂angVol = ∑ j ∈ s, c x * ‖B j x‖ ^ 2
  rw [integral_const_mul, integral_normSq_trig, Finset.mul_sum]

end Weighted

/-! ## 4. The words of the two pages -/

section Words

variable {A : Set Pos}

/-- The five weights of (H2) are bounded weights. -/
lemma bddWeight_of_bounded {w : Weights} (hw : w.Bounded A) :
    BddWeight A w.h0 ∧ BddWeight A w.e0 ∧ BddWeight A w.aω0 ∧ BddWeight A w.as0 ∧ BddWeight A w.av0 := by
  obtain ⟨B, hB⟩ := hw
  refine ⟨⟨fun ι => (hB ι).1.1, B, fun ι => (hB ι).2.mono fun _ h => h.1⟩,
    ⟨fun ι => (hB ι).1.2.1, B, fun ι => (hB ι).2.mono fun _ h => h.2.1⟩,
    ⟨fun ι => (hB ι).1.2.2.1, B, fun ι => (hB ι).2.mono fun _ h => h.2.2.1⟩,
    ⟨fun ι => (hB ι).1.2.2.2.1, B, fun ι => (hB ι).2.mono fun _ h => h.2.2.2.1⟩,
    ⟨fun ι => (hB ι).1.2.2.2.2, B, fun ι => (hB ι).2.mono fun _ h => h.2.2.2.2⟩⟩

/-- `‖C s_ι‖²` with a weight. -/
lemma intSum_weight_curlSq {c : Label → Pos → ℝ} (hc : BddWeight A c) {F : Pos × Ang → Fam}
    (hF : MemLp F 2 (muT A)) : IntSum A fun ι x => c ι x * ‖curl (hat F ι x)‖ ^ 2 :=
  intSum_weight_normSq hc curl hF

lemma intSum_weight_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {c : Label → Pos → ℝ} (hc : BddWeight A c) {F : Pos × Ang → E} (hF : MemLp F 2 (muT A)) :
    IntSum A fun ι x => c ι x * ‖hat F ι x‖ ^ 2 :=
  intSum_weight_normSq hc LinearMap.id hF

/-- The own terms: the integrals exist and have a sum (`own_int`, `own_sum` of `QFinite`). -/
theorem intSum_ownDens {w : Weights} (hw : w.Bounded A) {U : Fld} (hv : MemLp U.v 2 (muT A))
    (hs : MemLp U.s 2 (muT A)) (hsr : MemLp U.sr 2 (muT A)) (hst : MemLp U.st 2 (muT A))
    (hsz : MemLp U.sz 2 (muT A)) : IntSum A (ownDens w U) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := bddWeight_of_bounded hw
  have hg := ((intSum_weight_sq h1 hsr).add (intSum_weight_sq h1 hst)).add (intSum_weight_sq h1 hsz)
  have hgc := ((intSum_weight_curlSq h2 hsr).add (intSum_weight_curlSq h2 hst)).add (intSum_weight_curlSq h2 hsz)
  have h := (((hg.add hgc).add (intSum_weight_curlSq h3 hs)).add (intSum_weight_sq h4 hs)).add
    (intSum_weight_sq h5 hv)
  refine h.congr fun ι => ae_of_all _ fun x => ?_
  simp only [ownDens, gradSq, gradCurlSq]
  ring

/-- The integrand of `o_ι`, with charges `c₀, c₁, c₂` that may depend on the label and are bounded. -/
theorem intSum_offDens {w : Weights} (hw : w.Bounded A) {lam g0 g1 ℓ : Pos → ℝ} {c₀ c₁ c₂ : Label → Pos → ℝ}
    (hlam : BddFun A lam) (hg0 : BddFun A g0) (h1 : BddFun A fun x => g1 x * ℓ x)
    (h2 : BddFun A fun x => g1 x / ℓ x) (hc0 : BddWeight A c₀) (hc1 : BddWeight A c₁) (hc2 : BddWeight A c₂)
    {U : Fld} (hv : MemLp U.v 2 (muT A)) (hs : MemLp U.s 2 (muT A)) (hsr : MemLp U.sr 2 (muT A))
    (hst : MemLp U.st 2 (muT A)) (hsz : MemLp U.sz 2 (muT A)) :
    IntSum A fun ι x => offDens w lam g0 g1 ℓ (c₀ ι x) (c₁ ι x) (c₂ ι x) U ι x := by
  obtain ⟨w1, w2, w3, w4, w5⟩ := bddWeight_of_bounded hw
  have k1 : BddWeight A fun ι x => w.aω0 ι x - lam x - c₀ ι x := (w3.sub hlam.weight).sub hc0
  have k2 : BddWeight A fun ι x => w.as0 ι x - κo * g1 x * ℓ x / 2 - c₁ ι x :=
    ((w4.sub ((BddFun.const (κo / 2)).mul h1).weight).sub hc1).of_eq fun _ _ => by ring
  have k3 : BddWeight A fun ι x => w.av0 ι x - κo * g1 x / ℓ x / 2 - c₂ ι x :=
    ((w5.sub ((BddFun.const (κo / 2)).mul h2).weight).sub hc2).of_eq fun _ _ => by ring
  have k4 : BddWeight A fun _ x => κo * g0 x := ((BddFun.const κo).mul hg0).weight
  have hg := ((intSum_weight_sq w1 hsr).add (intSum_weight_sq w1 hst)).add (intSum_weight_sq w1 hsz)
  have hgc := ((intSum_weight_curlSq w2 hsr).add (intSum_weight_curlSq w2 hst)).add (intSum_weight_curlSq w2 hsz)
  have hm := intSum_weight_norm_mul k4 (LinearMap.id : Fam →ₗ[ℂ] Fam) (LinearMap.id : Vec →ₗ[ℂ] Vec) hs hv
  have h := ((((hg.add hgc).add (intSum_weight_curlSq k1 hs)).add (intSum_weight_sq k2 hs)).add
    (intSum_weight_sq k3 hv)).sub hm
  refine h.congr fun ι => ae_of_all _ fun x => ?_
  simp only [offDens, gradSq, gradCurlSq, LinearMap.id_coe, id_eq]
  ring

/-- `Rest_ι` of a square-integrable pair: the integrals exist and have a sum over all labels. -/
theorem intSum_restDens {lam g0 g1 : Pos → ℝ} (hlam : BddFun A lam) (hg0 : BddFun A g0) (hg1 : BddFun A g1)
    (κ ℓ : ℝ) {F : Pair (Pos × Ang)} (hF : F.Sq A) :
    IntSum A fun ι x => restDens lam g0 g1 κ ℓ (lab F ι) x := by
  have k : BddFun A fun x => κ * g1 x / 2 := ((BddFun.const (κ / 2)).mul hg1).of_eq fun _ => by ring
  have h1 := intSum_weight_curlSq hlam.weight hF.1
  have h2 := intSum_weight_sq (k.mul (BddFun.const ℓ)).weight hF.1
  have h3 := intSum_weight_sq (k.mul (BddFun.const ℓ⁻¹)).weight hF.2
  have h4 := intSum_weight_norm_mul ((BddFun.const κ).mul hg0).weight (LinearMap.id : Fam →ₗ[ℂ] Fam)
    (LinearMap.id : Vec →ₗ[ℂ] Vec) hF.1 hF.2
  refine (((h1.add h2).add h3).add h4).congr fun ι => ae_of_all _ fun x => ?_
  simp only [restDens, lab, Pair.hat, LinearMap.id_coe, id_eq, div_eq_mul_inv]
  ring

/-! ### `Q[c]` -/

/-- The integrand of `Q[c]`. -/
lemma qc_self_integrand (c : ℝ × ℝ × ℝ) (F : Pair Pos) (x : Pos) :
    c.1 * (⟪curl (F.s x), curl (F.s x)⟫_ℂ).re + c.2.1 * (⟪F.s x, F.s x⟫_ℂ).re
      + c.2.2 * (⟪F.v x, F.v x⟫_ℂ).re
    = c.1 * ‖curl (F.s x)‖ ^ 2 + c.2.1 * ‖F.s x‖ ^ 2 + c.2.2 * ‖F.v x‖ ^ 2 := by
  have e1 : ∀ v : Vec, (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := fun v => inner_self_eq_norm_sq (𝕜 := ℂ) v
  have e2 : ∀ v : Fam, (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := fun v => inner_self_eq_norm_sq (𝕜 := ℂ) v
  rw [e1, e2, e1]

/-- `Q[c](F) = c_ω ∫|Cs|² + c_s ∫|s|² + c_v ∫|v|²`. -/
theorem Qc_eq (K : Rect) (c : ℝ × ℝ × ℝ) {F : Pair Pos} (hs : MemLp F.s 2 K.mu) (hv : MemLp F.v 2 K.mu) :
    Qc K c F = c.1 * (∫ x, ‖curl (F.s x)‖ ^ 2 ∂K.mu) + c.2.1 * (∫ x, ‖F.s x‖ ^ 2 ∂K.mu)
      + c.2.2 * (∫ x, ‖F.v x‖ ^ 2 ∂K.mu) := by
  have hc : MemLp (fun x => curl (F.s x)) 2 K.mu := memLp_lin curl hs
  have i1 : Integrable (fun x => c.1 * ‖curl (F.s x)‖ ^ 2) K.mu :=
    ((memLp_two_iff_integrable_sq_norm hc.1).1 hc).const_mul _
  have i2 : Integrable (fun x => c.2.1 * ‖F.s x‖ ^ 2) K.mu :=
    ((memLp_two_iff_integrable_sq_norm hs.1).1 hs).const_mul _
  have i3 : Integrable (fun x => c.2.2 * ‖F.v x‖ ^ 2) K.mu :=
    ((memLp_two_iff_integrable_sq_norm hv.1).1 hv).const_mul _
  unfold Qc qc
  simp only [qc_self_integrand]
  have i12 : Integrable (fun x => c.1 * ‖curl (F.s x)‖ ^ 2 + c.2.1 * ‖F.s x‖ ^ 2) K.mu := i1.add i2
  rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul, integral_const_mul]

/-- `Σ_ι Q[c_ι](F_ι)` exists, for bounded `c`. -/
theorem summable_Qc (K : Rect) {c : Label → ℝ × ℝ × ℝ}
    (hc : ∃ B : ℝ, ∀ ι, |(c ι).1| ≤ B ∧ |(c ι).2.1| ≤ B ∧ |(c ι).2.2| ≤ B) {F : Pair (Pos × Ang)}
    (hF : F.Sq K.set) : Summable fun ι : Label => Qc K (c ι) (lab F ι) := by
  obtain ⟨B, hB⟩ := hc
  have h1 := intSum_weight_curlSq (BddWeight.const (A := K.set) (a := fun ι => (c ι).1) ⟨B, fun ι => (hB ι).1⟩) hF.1
  have h2 := intSum_weight_sq (BddWeight.const (A := K.set) (a := fun ι => (c ι).2.1) ⟨B, fun ι => (hB ι).2.1⟩) hF.1
  have h3 := intSum_weight_sq (BddWeight.const (A := K.set) (a := fun ι => (c ι).2.2) ⟨B, fun ι => (hB ι).2.2⟩) hF.2
  refine ((h1.add h2).add h3).2.congr fun ι => ?_
  unfold Qc qc
  simp only [qc_self_integrand]
  rfl

/-- `Σ_ι Q[c](F_ι) = ∫_{K × Ang}`, for one `c`. -/
theorem hasSum_Qc (K : Rect) (c : ℝ × ℝ × ℝ) {F : Pair (Pos × Ang)} (hF : F.Sq K.set) :
    HasSum (fun ι : Label => Qc K c (lab F ι))
      (c.1 * (∫ p, ‖curl (F.s p)‖ ^ 2 ∂muT K.set) + c.2.1 * (∫ p, ‖F.s p‖ ^ 2 ∂muT K.set)
        + c.2.2 * (∫ p, ‖F.v p‖ ^ 2 ∂muT K.set)) := by
  have h1 := hasSum_weight_normSq (BddFun.const (A := K.set) 1) curl hF.1
  simp only [one_mul] at h1
  have h2 := hasSum_integral_normSq_hat hF.1
  have h3 := hasSum_integral_normSq_hat hF.2
  refine (((h1.mul_left c.1).add (h2.mul_left c.2.1)).add (h3.mul_left c.2.2)).congr_fun fun ι => ?_
  have m1 : MemLp (lab F ι).s 2 K.mu := memLp_hat hF.1 ι
  have m2 : MemLp (lab F ι).v 2 K.mu := memLp_hat hF.2 ι
  exact Qc_eq K c m1 m2

/-- A finite family: `∫_{K × Ang} (c_ω|ω|² + c_s|s|² + c_v|v|²) = Σ_j Q[c](F_j)`. -/
theorem integral_trigPair (K : Rect) (c : ℝ × ℝ × ℝ) (s : Finset Label) (F : Label → Pair Pos)
    (hF : ∀ j ∈ s, MemLp (F j).s 2 K.mu ∧ MemLp (F j).v 2 K.mu) :
    c.1 * (∫ p, ‖curl ((trigPair s F).s p)‖ ^ 2 ∂muT K.set)
      + c.2.1 * (∫ p, ‖(trigPair s F).s p‖ ^ 2 ∂muT K.set)
      + c.2.2 * (∫ p, ‖(trigPair s F).v p‖ ^ 2 ∂muT K.set)
    = ∑ j ∈ s, Qc K c (F j) := by
  have e1 : ∫ p, ‖curl ((trigPair s F).s p)‖ ^ 2 ∂muT K.set
      = ∑ j ∈ s, ∫ x, ‖curl ((F j).s x)‖ ^ 2 ∂K.mu := by
    have h := integral_weight_normSq_trig (BddFun.const (A := K.set) 1) s (fun j x => curl ((F j).s x))
      fun j hj => memLp_lin curl (hF j hj).1
    simp only [one_mul] at h
    refine Eq.trans ?_ h
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    show ‖curl (trig s (fun j => (F j).s) p)‖ ^ 2 = _
    rw [lin_trig]
  have e2 : ∫ p, ‖(trigPair s F).s p‖ ^ 2 ∂muT K.set = ∑ j ∈ s, ∫ x, ‖(F j).s x‖ ^ 2 ∂K.mu := by
    have h := integral_weight_normSq_trig (BddFun.const (A := K.set) 1) s (fun j => (F j).s)
      fun j hj => (hF j hj).1
    simp only [one_mul] at h
    exact h
  have e3 : ∫ p, ‖(trigPair s F).v p‖ ^ 2 ∂muT K.set = ∑ j ∈ s, ∫ x, ‖(F j).v x‖ ^ 2 ∂K.mu := by
    have h := integral_weight_normSq_trig (BddFun.const (A := K.set) 1) s (fun j => (F j).v)
      fun j hj => (hF j hj).2
    simp only [one_mul] at h
    exact h
  rw [e1, e2, e3, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j hj => (Qc_eq K c (hF j hj).1 (hF j hj).2).symm

lemma sq_trigPair (A : Set Pos) (s : Finset Label) (F : Label → Pair Pos)
    (hF : ∀ j ∈ s, MemLp (F j).s 2 (muA A) ∧ MemLp (F j).v 2 (muA A)) : (trigPair s F).Sq A :=
  ⟨memLp_trig s _ fun j hj => (hF j hj).1, memLp_trig s _ fun j hj => (hF j hj).2⟩

/-! ### The holds -/

/-- The sum and the integrals of `Holds` exist, if `Ξ_c` is square-integrable and lives on finitely many labels. -/
theorem holdFinite (G : Globals) (A : Set Pos) (U : Fld) (hs : MemLp U.s 2 (muT A))
    (hg : ∀ c, MemLp (G.g c) 2 (muT A)) (hΞ : ∀ c ι, MemLp (G.Ξ c ι) 2 (muA A)) (T : Finset Label)
    (h0 : ∀ c, ∀ ι ∉ T, ∀ᵐ x ∂muA A, G.Ξ c ι x = 0) : HoldFinite G A U := by
  have h1 : ∀ c, IntSum A fun ι x => G.κ c * (⟪hat U.s ι x, hat (G.g c) ι x⟫_ℂ).re := fun c =>
    intSum_weight_re_inner (BddFun.const (G.κ c)).weight hs (hg c)
  have h2 : ∀ c, IntSum A fun ι x => 2 * G.ζ c * (⟪hat U.s ι x, G.Ξ c ι x⟫_ℂ).re := by
    intro c
    refine IntSum.of_finite (fun ι => ?_) T fun ι hι => ?_
    · exact (Complex.reCLM.integrable_comp (integrable_inner' (memLp_hat hs ι) (hΞ c ι))).const_mul _
    · filter_upwards [h0 c ι hι] with x hx
      simp [hx]
  have h := (IntSum.sum Finset.univ fun c _ => h1 c).add (IntSum.sum Finset.univ fun c _ => h2 c)
  have h' : IntSum A (holdDens G U) := by
    refine h.congr fun ι => ae_of_all _ fun x => ?_
    have e : ∀ (a : ℝ) (z : ℂ), ((a : ℂ) * z).re = a * z.re := fun a z => Complex.re_ofReal_mul a z
    have e2 : ∀ (a : ℝ) (z : ℂ), (2 * (a : ℂ) * z).re = 2 * a * z.re := fun a z => by
      rw [show (2 * (a : ℂ)) = ((2 * a : ℝ) : ℂ) by push_cast; ring]
      exact Complex.re_ofReal_mul _ _
    simp only [holdDens, inner_sum, inner_add_right, inner_smul_right, Complex.re_sum, Complex.add_re, e, e2,
      Finset.sum_add_distrib]
  exact ⟨h'.1, h'.2⟩

/-- The same on a cell, with `XiOk`. -/
theorem holdFinite_cell (G : Globals) (C : CellSpec) (U : Fld) (hs : MemLp U.s 2 (muT C.K.set))
    (hg : ∀ c, MemLp (G.g c) 2 (muT C.K.set)) (hΞ : XiOk G C) : HoldFinite G C.K.set U :=
  holdFinite G C.K.set U hs hg (fun c ι => (hΞ c ι).1) (res G C) fun c ι hι => (hΞ c ι).2 hι

end Words

end

end Common.CellForm.Pars
