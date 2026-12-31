import Audit.Common.CellForm.ProofSplitting

/-!
# Step 3: `rows`, the helpers

The algebra of one row, the cross products, and the test fields `φ_i`.
-/

namespace Common.CellForm

open MeasureTheory Set Matrix Finset UnitAddTorus
open scoped ComplexConjugate InnerProductSpace ENNReal ComplexOrder

noncomputable section

namespace Rows3

/-! ## The square of one row -/

lemma star_dot {n : Type*} [Fintype n] (a b : n → ℂ) : conj (star a ⬝ᵥ b) = star b ⬝ᵥ a := by
  simp only [dotProduct, map_sum, map_mul, Pi.star_apply, RCLike.star_def, Complex.conj_conj]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- `τ f*Γ⁻¹f ≥ 2 Re u*f − u*Γu / τ`. -/
lemma square {n : Type*} [Fintype n] [DecidableEq n] {Γ : Matrix n n ℂ} (hΓ : Γ.PosDef) {τ : ℝ}
    (hτ : 0 < τ) (f u : n → ℂ) :
    2 * (star u ⬝ᵥ f).re - 1 / τ * qf Γ u ≤ τ * qf Γ⁻¹ f := by
  have hdet : IsUnit Γ.det := (Matrix.isUnit_iff_isUnit_det Γ).1 hΓ.isUnit
  set z : n → ℂ := (τ : ℂ) • f - Γ *ᵥ u with hz
  have h0 : 0 ≤ (star z ⬝ᵥ Γ⁻¹ *ᵥ z).re := hΓ.inv.posSemidef.re_dotProduct_nonneg z
  have h1 : Γ⁻¹ *ᵥ z = (τ : ℂ) • (Γ⁻¹ *ᵥ f) - u := by
    rw [hz, mulVec_sub, mulVec_smul, mulVec_mulVec, nonsing_inv_mul Γ hdet, one_mulVec]
  have h2 : star z = (τ : ℂ) • star f - star u ᵥ* Γ := by
    have hH : Γᴴ = Γ := hΓ.isHermitian.eq
    rw [hz, star_sub, star_smul, star_mulVec, hH, RCLike.star_def, Complex.conj_ofReal]
  have h3 : (star u ᵥ* Γ) ⬝ᵥ (Γ⁻¹ *ᵥ f) = star u ⬝ᵥ f := by
    rw [← dotProduct_mulVec, mulVec_mulVec, mul_nonsing_inv Γ hdet, one_mulVec]
  have h4 : (star u ᵥ* Γ) ⬝ᵥ u = star u ⬝ᵥ Γ *ᵥ u := (dotProduct_mulVec _ _ _).symm
  have h5 : (star f ⬝ᵥ u).re = (star u ⬝ᵥ f).re := by
    rw [← star_dot u f, Complex.conj_re]
  have h6 : (star z ⬝ᵥ Γ⁻¹ *ᵥ z).re
      = τ ^ 2 * qf Γ⁻¹ f - 2 * τ * (star u ⬝ᵥ f).re + qf Γ u := by
    have e : star z ⬝ᵥ Γ⁻¹ *ᵥ z = (τ : ℂ) * ((τ : ℂ) * (star f ⬝ᵥ Γ⁻¹ *ᵥ f))
        - (τ : ℂ) * (star f ⬝ᵥ u) - (τ : ℂ) * (star u ⬝ᵥ f) + star u ⬝ᵥ Γ *ᵥ u := by
      rw [h1, h2]
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, h3, h4]
      ring
    rw [e]
    unfold qf
    simp only [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul]
    rw [h5]
    ring
  rw [h6] at h0
  have h7 : τ * qf Γ⁻¹ f - (2 * (star u ⬝ᵥ f).re - 1 / τ * qf Γ u)
      = (τ ^ 2 * qf Γ⁻¹ f - 2 * τ * (star u ⬝ᵥ f).re + qf Γ u) / τ := by
    field_simp
    ring
  have h8 := div_nonneg h0 hτ.le
  linarith

/-! ## Square-integrability -/

/-- `a × b` as a continuous bilinear map. -/
def vB : Vec →L[ℂ] Vec →L[ℂ] Vec :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (Vec →ₗ[ℂ] Vec) ≃ₗ[ℂ] (Vec →L[ℂ] Vec)).toLinearMap ∘ₗ
      LinearMap.mk₂ ℂ vcross
        (fun a a' b => by
          unfold vcross
          rw [WithLp.ofLp_add, map_add, LinearMap.add_apply, WithLp.toLp_add])
        (fun c a b => by
          unfold vcross
          rw [WithLp.ofLp_smul, map_smul, LinearMap.smul_apply, WithLp.toLp_smul])
        (fun a b b' => by
          unfold vcross
          rw [WithLp.ofLp_add, map_add, WithLp.toLp_add])
        (fun c a b => by
          unfold vcross
          rw [WithLp.ofLp_smul, map_smul, WithLp.toLp_smul]))

lemma vB_apply (a b : Vec) : vB a b = vcross a b := rfl

lemma vcross_sum_right {ι : Type*} (s : Finset ι) (a : Vec) (c : ι → ℂ) (b : ι → Vec) :
    vcross a (∑ i ∈ s, c i • b i) = ∑ i ∈ s, c i • vcross a (b i) := by
  simp only [← vB_apply, map_sum, map_smul]

lemma vcross_sum_left {ι : Type*} (s : Finset ι) (b : Vec) (c : ι → ℂ) (a : ι → Vec) :
    vcross (∑ i ∈ s, c i • a i) b = ∑ i ∈ s, c i • vcross (a i) b := by
  simp only [← vB_apply, map_sum, map_smul, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    ContinuousLinearMap.coe_smul', Pi.smul_apply]

lemma continuous_vcross : Continuous fun q : Vec × Vec => vcross q.1 q.2 :=
  (vB.continuous.comp continuous_fst).clm_apply continuous_snd

lemma contOn_vcross {X : Type*} [TopologicalSpace X] {f g : X → Vec} {t : Set X} (hf : ContinuousOn f t)
    (hg : ContinuousOn g t) : ContinuousOn (fun x => vcross (f x) (g x)) t := by
  have h := continuous_vcross.comp_continuousOn (hf.prodMk hg)
  exact h

lemma aesm_vcross {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {f g : α → Vec}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun x => vcross (f x) (g x)) μ := by
  have h1 := hf.prodMk hg
  have h := continuous_vcross.comp_aestronglyMeasurable h1
  exact h

lemma memLp_curl {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {s : α → Fam} (hs : MemLp s 2 μ) :
    MemLp (fun x => curl (s x)) 2 μ :=
  (LinearMap.toContinuousLinearMap curl).comp_memLp' hs

lemma norm_vcross_le (a b : Vec) : ‖vcross a b‖ ≤ ‖vB‖ * ‖a‖ * ‖b‖ := by
  rw [← vB_apply]
  exact vB.le_opNorm₂ a b

section Gen

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {f g : α → Vec}

lemma memLp_vcross_right (hf : MemLp f 2 μ) (hg : AEStronglyMeasurable g μ) {M : ℝ}
    (hM : ∀ᵐ p ∂μ, ‖g p‖ ≤ M) : MemLp (fun p => vcross (f p) (g p)) 2 μ := by
  refine hf.of_le_mul (c := ‖vB‖ * M)
    (aesm_vcross hf.1 hg) ?_
  filter_upwards [hM] with p hp
  refine (norm_vcross_le _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq ?_
  ring

lemma memLp_vcross_left (hf : MemLp f 2 μ) (hg : AEStronglyMeasurable g μ) {M : ℝ}
    (hM : ∀ᵐ p ∂μ, ‖g p‖ ≤ M) : MemLp (fun p => vcross (g p) (f p)) 2 μ := by
  refine hf.of_le_mul (c := ‖vB‖ * M)
    (aesm_vcross hg hf.1) ?_
  filter_upwards [hM] with p hp
  refine (norm_vcross_le _ _).trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) (norm_nonneg _)

end Gen

lemma norm_toVec_le {w : Fin 3 → ℝ} {B : ℝ} (hB : ∀ i, |w i| ≤ B) : ‖toVec w‖ ≤ √(3 * B ^ 2) := by
  have h : ‖toVec w‖ ^ 2 ≤ 3 * B ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hi : ∀ i : Fin 3, ‖(toVec w).ofLp i‖ ^ 2 ≤ B ^ 2 := fun i => by
      have e : (toVec w).ofLp i = (w i : ℂ) := rfl
      rw [e, Complex.norm_real, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hB i) 2
    refine (Finset.sum_le_sum fun i _ => hi i).trans_eq ?_
    simp
  have h' := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_sq (norm_nonneg _)] at h'

lemma continuous_toVec : Continuous toVec :=
  (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i))

/-- The model `W`, `O` are measurable and bounded on the cell. -/
lemma model_WO {K : Rect} {Mo : Model} (hM : Mo.Good K.set) :
    AEStronglyMeasurable Mo.Wm (muT K.set) ∧ AEStronglyMeasurable Mo.Om (muT K.set) ∧
      ∃ B : ℝ, ∀ᵐ p ∂muT K.set, ‖Mo.Wm p‖ ≤ B ∧ ‖Mo.Om p‖ ≤ B := by
  have key : ∀ F : Label → Pos → Vec, (∀ a, ContinuousOn (F a) K.set) →
      AEStronglyMeasurable (fun p : Pos × Ang => ∑ a ∈ Mo.harm, wave a p.2 • F a p.1) (muT K.set) := by
    intro F hF
    refine Finset.aestronglyMeasurable_fun_sum _ fun a _ => ?_
    have h1 : AEStronglyMeasurable (fun p : Pos × Ang => wave a p.2) (muT K.set) :=
      ((Pars.continuous_wave a).comp continuous_snd).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun p : Pos × Ang => F a p.1) (muT K.set) :=
      (Pot.aesm_of_contOn (hF a)).comp_fst
    exact h1.smul h2
  obtain ⟨B, hB⟩ := Alg.model_bound hM
  refine ⟨key Mo.W fun a => (hM.cont a).2.2.1, key Mo.O fun a => (hM.cont a).2.2.2, B, ?_⟩
  filter_upwards [Alg.ae_fst_mem K] with p hp
  exact ⟨(hB p.1 hp p.2).2.2.1, (hB p.1 hp p.2).2.2.2⟩

/-- The true `W`, `O` are measurable and bounded. -/
lemma true_WO {A : Set Pos} {P : Profile} (hm : P.Meas A) (hb : P.Bounded A) :
    AEStronglyMeasurable P.cW (muT A) ∧ AEStronglyMeasurable P.cO (muT A) ∧
      ∃ B : ℝ, ∀ᵐ p ∂muT A, ‖P.cW p‖ ≤ B ∧ ‖P.cO p‖ ≤ B := by
  obtain ⟨B, hB⟩ := hb
  refine ⟨continuous_toVec.comp_aestronglyMeasurable hm.2.2.1,
    continuous_toVec.comp_aestronglyMeasurable hm.2.2.2, √(3 * B ^ 2), ?_⟩
  filter_upwards [hB] with p hp
  exact ⟨norm_toVec_le fun i => (hp.2 i).1, norm_toVec_le fun i => (hp.2 i).2⟩

/-- `ω × W + O × v` is square-integrable for bounded `W`, `O`. -/
lemma memLp_tr {A : Set Pos} {U : Fld} (hs : MemLp U.s 2 (muT A)) (hv : MemLp U.v 2 (muT A))
    {W O : Pos × Ang → Vec} (hW : AEStronglyMeasurable W (muT A)) (hO : AEStronglyMeasurable O (muT A))
    {B : ℝ} (hB : ∀ᵐ p ∂muT A, ‖W p‖ ≤ B ∧ ‖O p‖ ≤ B) :
    MemLp (fun p => vcross (curl (U.s p)) (W p) + vcross (O p) (U.v p)) 2 (muT A) :=
  (memLp_vcross_right (memLp_curl hs) hW (hB.mono fun _ h => h.1)).add
    (memLp_vcross_left hv hO (hB.mono fun _ h => h.2))

/-! ## `φ_i` and the rows -/

section Cell

variable {G : Globals} {C : CellSpec} {N : Num G C} {Mo : Model} {U : Fld} {P : Profile}

lemma continuousOn_phi (ht : Tests G C) {i : Label} (hi : i ∈ res G C) (u : UVec C) :
    ContinuousOn (phi C i u) C.K.set := by
  unfold phi
  exact continuousOn_finsetSum _ fun c _ => (ht.cont i hi c).const_smul (u i c)

lemma memLp_psi (ht : Tests G C) {i : Label} (hi : i ∈ res G C) (c : Fin (C.nt i)) :
    MemLp (C.ψ i c) 2 C.K.mu :=
  Proj.memLp_mu_of_continuousOn (ht.cont i hi c) 2

lemma memLp_phi (ht : Tests G C) {i : Label} (hi : i ∈ res G C) (u : UVec C) :
    MemLp (phi C i u) 2 C.K.mu :=
  Proj.memLp_mu_of_continuousOn (continuousOn_phi ht hi u) 2

/-- `Σ_c conj(u_c) ∫ ψ̄_c·g = ∫ φ̄·g`. -/
lemma dot_int (ht : Tests G C) {i : Label} (hi : i ∈ res G C) (u : UVec C) {g : Pos → Vec}
    (hg : MemLp g 2 C.K.mu) :
    (star (u i) ⬝ᵥ fun c => ∫ x, ⟪C.ψ i c x, g x⟫_ℂ ∂C.K.mu) = ∫ x, ⟪phi C i u x, g x⟫_ℂ ∂C.K.mu := by
  have hint : ∀ c, Integrable (fun x => conj (u i c) * ⟪C.ψ i c x, g x⟫_ℂ) C.K.mu := fun c =>
    (Pars.integrable_inner' (memLp_psi ht hi c) hg).const_mul _
  have e : ∀ x, ⟪phi C i u x, g x⟫_ℂ = ∑ c, conj (u i c) * ⟪C.ψ i c x, g x⟫_ℂ := fun x => by
    unfold phi
    rw [sum_inner]
    exact Finset.sum_congr rfl fun c _ => inner_smul_left _ _ _
  rw [integral_congr_ae (ae_of_all _ e), integral_finsetSum _ fun c _ => hint c]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [integral_const_mul]
  rfl

lemma gram_phiSq (ht : Tests G C) {i : Label} (hi : i ∈ res G C) (u : UVec C) :
    qf (gram C i) (u i) = phiSq C i u := by
  have h1 : gram C i *ᵥ u i = fun c => ∫ x, ⟪C.ψ i c x, phi C i u x⟫_ℂ ∂C.K.mu := by
    funext c
    show (∑ c', gram C i c c' * u i c') = _
    have hint : ∀ c', Integrable (fun x => ⟪C.ψ i c x, C.ψ i c' x⟫_ℂ * u i c') C.K.mu := fun c' =>
      (Pars.integrable_inner' (memLp_psi ht hi c) (memLp_psi ht hi c')).mul_const _
    have e : ∀ x, ⟪C.ψ i c x, phi C i u x⟫_ℂ = ∑ c', ⟪C.ψ i c x, C.ψ i c' x⟫_ℂ * u i c' := fun x => by
      unfold phi
      rw [inner_sum]
      refine Finset.sum_congr rfl fun c' _ => ?_
      rw [inner_smul_right, mul_comm]
    rw [integral_congr_ae (ae_of_all _ e), integral_finsetSum _ fun c' _ => hint c']
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [integral_mul_const]
    rfl
  unfold qf phiSq
  rw [h1, dot_int ht hi u (memLp_phi ht hi u)]
  have h2 := integral_re (Pars.integrable_inner' (memLp_phi ht hi u) (memLp_phi ht hi u))
  simp only [RCLike.re_to_complex] at h2
  rw [← h2]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [← RCLike.re_to_complex, inner_self_eq_norm_sq]

lemma memLp_fst_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {K : Rect} {f : Pos → E}
    (hf : MemLp f 2 K.mu) (a : Pos → ℝ) (ha : Continuous a) :
    MemLp (fun x => (a x : ℂ) • f x) 2 K.mu := by
  obtain ⟨M, hM⟩ := (Proj.isCompact_set K).exists_bound_of_continuousOn ha.continuousOn
  refine hf.of_le_mul (c := M)
    ((Complex.continuous_ofReal.comp ha).aestronglyMeasurable.smul hf.1) ?_
  filter_upwards [Proj.ae_mu_mem K] with x hx
  rw [norm_smul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (hM x hx) (norm_nonneg _)

lemma memLp_column {μ : Measure Pos} {s : Pos → Fam} (hs : MemLp s 2 μ) (j : Fin 3) :
    MemLp (fun x => column (s x) j) 2 μ := by
  refine hs.of_le_mul (c := 1) ?_ (ae_of_all _ fun x => ?_)
  · have hc : Continuous fun t : Fam => column t j :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => PiLp.continuous_apply 2 _ (i, j))
    exact hc.comp_aestronglyMeasurable hs.1
  · rw [one_mul]
    exact Alg.norm_column_le _ _

lemma memLp_linPart (hF : Fld.Good G.m C.K.set U) {gp : Pos → Vec} (hgp : MemLp gp 2 C.K.mu) (freq : ℝ)
    (ι : Label) : MemLp (linPart U gp freq ι) 2 C.K.mu := by
  have hv : MemLp (hat U.v ι) 2 C.K.mu := Pars.memLp_hat hF.v2 ι
  have h1 := memLp_column (Pars.memLp_hat hF.sr2 ι) 0
  have h2 := memLp_column (Pars.memLp_hat hF.st2 ι) 1
  have h3 := memLp_column (Pars.memLp_hat hF.sz2 ι) 2
  have h4 := memLp_fst_smul (memLp_column (Pars.memLp_hat hF.s2 ι) 0) (fun x => x.1) continuous_fst
  have h5 := memLp_fst_smul (memLp_column (Pars.memLp_hat hF.s2 ι) 2) (fun x => x.2) continuous_snd
  exact ((((((h1.add h2).add h3).neg.add (hv.const_smul (1 / 2 : ℂ))).add
    ((h4.add h5).const_smul (1 / 2 : ℂ))).add (hv.const_smul (Complex.I * freq))).add hgp)

lemma memLp_Wu (ht : Tests G C) (h0 : 0 ≤ C.K.r₁) (hM : Mo.Good C.K.set) {i : Label} (hi : i ∈ res G C)
    (s : Label) (u : UVec C) : MemLp (Wu C Mo i s u) 2 C.K.nu := by
  refine Proj.memLp_rhat_smul h0 (Proj.memLp_nu_of_continuousOn ?_ 2)
  have hv : Continuous (vconj : Vec → Vec) :=
    (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun k => Complex.continuous_conj.comp (PiLp.continuous_apply 2 _ k))
  exact contOn_vcross (hv.comp_continuousOn (hM.cont _).2.2.1) (continuousOn_phi ht hi u)

lemma memLp_Ou (ht : Tests G C) (h0 : 0 ≤ C.K.r₁) (hM : Mo.Good C.K.set) {i : Label} (hi : i ∈ res G C)
    (s : Label) (u : UVec C) : MemLp (Ou C Mo i s u) 2 C.K.nu := by
  refine Proj.memLp_rhat_smul h0 (Proj.memLp_nu_of_continuousOn ?_ 2)
  have hv : Continuous (vconj : Vec → Vec) :=
    (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun k => Complex.continuous_conj.comp (PiLp.continuous_apply 2 _ k))
  exact contOn_vcross (continuousOn_phi ht hi u) (hv.comp_continuousOn (hM.cont _).2.2.2)

end Cell

end Rows3

end

end Common.CellForm
