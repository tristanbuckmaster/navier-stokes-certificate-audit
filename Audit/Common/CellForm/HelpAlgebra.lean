import Audit.Common.CellForm.Formula

/-!
# Shared helpers: small algebra, the bounded true profile, `XiOk`

For `Common/CellForm.md`: `C N_k = N_k C`, the adjoint of `N_k⁻¹` and `𝒥`, `Re w*Sw` for complex `w`, and the
two lemmas that `leaves_below_form` needs: the true profile is bounded on `K` by (H4) and `Model.Good`, and
`XiOk` follows from (H5).
-/

namespace Common.CellForm.Alg

open MeasureTheory Set Matrix Finset
open scoped ComplexConjugate InnerProductSpace

noncomputable section

/-! ## `N_k` and the curl -/

/-- `C N_k = N_k C`. -/
theorem curl_Nfam (k : ℤ) (s : Fam) : curl (Nfam k s) = Nvec k (curl s) := by
  have h : ∀ i j : Fin 3, Nfam k s (i, j)
      = (Complex.I * k) * s (i, j) + (∑ a, Jmat i a * s (a, j)) + ∑ a, s (i, a) * Jmat j a := by
    intro i j
    rw [Nfam_apply, famMat_symm_apply]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
      famMat_apply]
  rw [Nvec_apply]
  ext i
  fin_cases i <;> simp [curl_apply, h, Jmat, Fin.sum_univ_three] <;> ring

/-- The adjoint of `N_k⁻¹` has the same bound as `N_k⁻¹`. -/
theorem norm_adjoint_NvecInv_le {k : ℤ} (hk : 2 ≤ |k|) (w : Vec) :
    ‖LinearMap.adjoint (NvecInv k) w‖ ≤ ‖w‖ / (|(k : ℝ)| - 1) := by
  have hk' : (2 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast hk
  have hk1 : 0 < |(k : ℝ)| - 1 := by linarith
  set u := LinearMap.adjoint (NvecInv k) w with hu
  have h1 : ‖u‖ ^ 2 ≤ ‖w‖ * (‖u‖ / (|(k : ℝ)| - 1)) := by
    have e : ⟪u, u⟫_ℂ = ⟪w, NvecInv k u⟫_ℂ := LinearMap.adjoint_inner_left (NvecInv k) u w
    have e2 : ‖⟪u, u⟫_ℂ‖ = ‖u‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]
    rw [← e2, e]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (norm_NvecInv_le hk u) (norm_nonneg _))
  rcases eq_or_lt_of_le (norm_nonneg u) with h0 | h0
  · rw [← h0]; exact div_nonneg (norm_nonneg _) hk1.le
  · refine le_of_mul_le_mul_right ?_ h0
    calc ‖u‖ * ‖u‖ = ‖u‖ ^ 2 := (sq _).symm
      _ ≤ ‖w‖ * (‖u‖ / (|(k : ℝ)| - 1)) := h1
      _ = ‖w‖ / (|(k : ℝ)| - 1) * ‖u‖ := by ring

lemma norm_colTheta (z : Vec) : ‖colTheta z‖ = ‖z‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  simp [colTheta, Fin.sum_univ_three]

lemma inner_colTheta (z : Vec) (s : Fam) : ⟪colTheta z, s⟫_ℂ = ⟪z, column s 1⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  simp [colTheta, column, Fin.sum_univ_three]

lemma norm_column_le (s : Fam) (j : Fin 3) : ‖column s j‖ ≤ ‖s‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine sum_le_sum fun i _ => ?_
  exact single_le_sum (f := fun j => ‖s (i, j)‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)

/-- `|𝒥z| ≤ |z|/(|k| − 1)`. -/
theorem norm_Jc_le {k : ℤ} (hk : 2 ≤ |k|) (z : Vec) : ‖Jc k z‖ ≤ ‖z‖ / (|(k : ℝ)| - 1) := by
  rw [Jc, norm_colTheta]
  exact norm_adjoint_NvecInv_le hk z

lemma inner_Jc (k : ℤ) (z : Vec) (s : Fam) : ⟪Jc k z, s⟫_ℂ = ⟪z, NvecInv k (column s 1)⟫_ℂ := by
  rw [Jc, inner_colTheta, LinearMap.adjoint_inner_left]

/-- `z̄·v = conj(r𝒥z)·s` if `r s_{·1} = N_k v`, as for a field (`Fld.Good.dtheta_v`). -/
theorem inner_eq_inner_Jc {k : ℤ} (hk : 2 ≤ |k|) {r : ℝ} {s : Fam} {v : Vec} (h : r • column s 1 = Nvec k v)
    (z : Vec) : ⟪z, v⟫_ℂ = ⟪(r : ℂ) • Jc k z, s⟫_ℂ := by
  have e : (r : ℂ) • column s 1 = Nvec k v := by rw [← h]; exact Complex.coe_smul r _
  rw [inner_smul_left, Complex.conj_ofReal, inner_Jc, ← inner_smul_right, ← map_smul, e, NvecInv_Nvec hk]

/-- `(|k| − 1)|v| ≤ |r||s|` if `r s_{·1} = N_k v`. -/
theorem norm_le_of_dtheta {k : ℤ} {r : ℝ} {s : Fam} {v : Vec} (h : r • column s 1 = Nvec k v) :
    (|(k : ℝ)| - 1) * ‖v‖ ≤ |r| * ‖s‖ := by
  refine (norm_Nvec_ge k v).trans ?_
  rw [← h, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_column_le s 1) (abs_nonneg _)

/-! ## `Re w*Sw` for complex `w` -/

lemma norm_sq_re_im (w : Vec) : ‖w‖ ^ 2 = (fun i => (w i).re) ⬝ᵥ (fun i => (w i).re)
    + (fun i => (w i).im) ⬝ᵥ (fun i => (w i).im) := by
  rw [EuclideanSpace.norm_sq_eq]
  unfold dotProduct
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]

/-- `Re w*Sw = a·Sa + b·Sb` for `w = a + ib` and a real matrix `S` (symmetric or not). -/
theorem re_inner_ofRealMat (S : Matrix (Fin 3) (Fin 3) ℝ) (w : Vec) :
    (⟪w, Matrix.toEuclideanLin (ofRealMat S) w⟫_ℂ).re
      = (fun i => (w i).re) ⬝ᵥ (S *ᵥ fun i => (w i).re)
        + (fun i => (w i).im) ⬝ᵥ (S *ᵥ fun i => (w i).im) := by
  have h : ∀ i, (Matrix.toEuclideanLin (ofRealMat S) w) i = ∑ j, (S i j : ℂ) * w j := fun i => rfl
  rw [PiLp.inner_apply]
  simp only [h, dotProduct, mulVec, RCLike.inner_apply, Fin.sum_univ_three, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- (C8): a bound of `x·Sx` on real vectors holds for `Re w*Sw`. -/
theorem re_inner_ofRealMat_le {S : Matrix (Fin 3) (Fin 3) ℝ} {lam : ℝ}
    (h : ∀ a : Fin 3 → ℝ, a ⬝ᵥ (S *ᵥ a) ≤ lam * (a ⬝ᵥ a)) (w : Vec) :
    (⟪w, Matrix.toEuclideanLin (ofRealMat S) w⟫_ℂ).re ≤ lam * ‖w‖ ^ 2 := by
  rw [re_inner_ofRealMat, norm_sq_re_im, mul_add]
  exact add_le_add (h _) (h _)

/-- For a real symmetric `S`: `a*Sb = conj(b*Sa)`. -/
theorem inner_ofRealMat_symm {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.IsSymm) (a b : Vec) :
    ⟪a, Matrix.toEuclideanLin (ofRealMat S) b⟫_ℂ = conj ⟪b, Matrix.toEuclideanLin (ofRealMat S) a⟫_ℂ := by
  have h : ∀ (w : Vec) i, (Matrix.toEuclideanLin (ofRealMat S) w) i = ∑ j, (S i j : ℂ) * w j := fun w i => rfl
  have h01 : S 1 0 = S 0 1 := hS.apply 0 1
  have h02 : S 2 0 = S 0 2 := hS.apply 0 2
  have h12 : S 2 1 = S 1 2 := hS.apply 1 2
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [h, RCLike.inner_apply, Fin.sum_univ_three, map_add, map_mul, Complex.conj_conj,
    Complex.conj_ofReal, h01, h02, h12]
  ring

/-! ## The bounded true profile -/

lemma ae_fst_mem (K : Rect) : ∀ᵐ p ∂muT K.set, p.1 ∈ K.set := by
  have h : ∀ᵐ x ∂muA K.set, x ∈ K.set :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc))
  have : SFinite (muA K.set) := by unfold muA; infer_instance
  exact Measure.quasiMeasurePreserving_fst.ae h

lemma norm_entry_le_opNorm (M : Mat) (i j : Fin 3) : ‖M i j‖ ≤ opNorm M := by
  have h := norm_mulVec_le M (EuclideanSpace.single j (1 : ℂ))
  rw [PiLp.norm_single, norm_one, mul_one] at h
  refine le_trans ?_ h
  have e : (Matrix.toEuclideanLin M (EuclideanSpace.single j (1 : ℂ))) i = M i j := by
    show (M *ᵥ Pi.single j 1) i = M i j
    rw [mulVec_single_one]
    rfl
  rw [← e]
  exact PiLp.norm_apply_le _ i

lemma opNorm_add_le (A B : Mat) : opNorm (A + B) ≤ opNorm A + opNorm B := by
  unfold opNorm
  rw [map_add]
  exact norm_add_le _ _

/-- One bound on `K` for a finite sum `Σ_a e_a F_a` with continuous parts. -/
lemma sum_wave_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {K : Rect} (s : Finset Label)
    (F : Label → Pos → E) (hF : ∀ a, ContinuousOn (F a) K.set) :
    ∃ B : ℝ, ∀ x ∈ K.set, ∀ θ : Ang, ‖∑ a ∈ s, wave a θ • F a x‖ ≤ B := by
  have h : ∀ a, ∃ B : ℝ, ∀ x ∈ K.set, ‖F a x‖ ≤ B := fun a =>
    (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (hF a)
  choose B hB using h
  refine ⟨∑ a ∈ s, B a, fun x hx θ => (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)⟩
  have hw : ‖wave a θ‖ = 1 := by
    simp only [wave, UnitAddTorus.mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two, norm_mul, fourier_apply,
      Circle.norm_coe, mul_one]
  rw [norm_smul, hw, one_mul]
  exact hB a x hx

lemma opNorm_sum_wave_bound {K : Rect} (s : Finset Label) (F : Label → Pos → Mat)
    (hF : ∀ a, ContinuousOn (F a) K.set) :
    ∃ B : ℝ, ∀ x ∈ K.set, ∀ θ : Ang, opNorm (∑ a ∈ s, wave a θ • F a x) ≤ B := by
  have h := sum_wave_bound (K := K) s (fun a x => Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) (F a x)) fun a =>
    (LinearMap.continuous_of_finiteDimensional
      (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ)).toAlgEquiv.toLinearMap).comp_continuousOn (hF a)
  obtain ⟨B, hB⟩ := h
  refine ⟨B, fun x hx θ => ?_⟩
  unfold opNorm
  rw [map_sum]
  simp only [map_smul]
  exact hB x hx θ

/-- The model is bounded on `K × Ang`. -/
theorem model_bound {Mo : Model} {K : Rect} (h : Mo.Good K.set) :
    ∃ B : ℝ, ∀ x ∈ K.set, ∀ θ : Ang,
      opNorm (Mo.Sm (x, θ)) ≤ B ∧ opNorm (Mo.Gm (x, θ)) ≤ B ∧ ‖Mo.Wm (x, θ)‖ ≤ B ∧ ‖Mo.Om (x, θ)‖ ≤ B := by
  obtain ⟨B1, h1⟩ := opNorm_sum_wave_bound (K := K) Mo.harm Mo.S fun a => (h.cont a).1
  obtain ⟨B2, h2⟩ := opNorm_sum_wave_bound (K := K) Mo.harm Mo.G fun a => (h.cont a).2.1
  obtain ⟨B3, h3⟩ := sum_wave_bound (K := K) Mo.harm Mo.W fun a => (h.cont a).2.2.1
  obtain ⟨B4, h4⟩ := sum_wave_bound (K := K) Mo.harm Mo.O fun a => (h.cont a).2.2.2
  refine ⟨max (max B1 B2) (max B3 B4), fun x hx θ => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact (h1 x hx θ).trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact (h2 x hx θ).trans ((le_max_right _ _).trans (le_max_left _ _))
  · exact (h3 x hx θ).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (h4 x hx θ).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- **The true profile is bounded on `K`**, by (H4) and the continuity of the model. -/
theorem bounded_of_H4 {G : Globals} {C : CellSpec} {N : Num G C} {P : Profile} {Mo : Model} (h4 : H4 N P Mo)
    (hM : Mo.Good C.K.set) : P.Bounded C.K.set := by
  obtain ⟨d1S, d2S, d1G, d2G, d1W, d2W, d1O, d2O, _, hsum, hbd, _⟩ := h4
  obtain ⟨B, hB⟩ := model_bound hM
  refine ⟨B + max (max (N.eS + N.eS') (N.eG + N.eG')) (max (N.eW + N.eW') (N.eO + N.eO')), ?_⟩
  filter_upwards [hsum, hbd, ae_fst_mem C.K] with p hp hb hx
  obtain ⟨eS, eG, eW, eO⟩ := hp
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := hb
  obtain ⟨m1, m2, m3, m4⟩ := hB p.1 hx p.2
  have cS : P.cS p = Mo.Sm p + (d1S p + d2S p) := by rw [← eS, dS]; abel
  have cG : P.cG p = Mo.Gm p + (d1G p + d2G p) := by rw [← eG, dG]; abel
  have cW : P.cW p = Mo.Wm p + (d1W p + d2W p) := by rw [← eW, dW]; abel
  have cO : P.cO p = Mo.Om p + (d1O p + d2O p) := by rw [← eO, dO]; abel
  have nS : opNorm (P.cS p) ≤ B + (N.eS + N.eS') := by
    rw [cS]
    exact (opNorm_add_le _ _).trans (add_le_add m1 ((opNorm_add_le _ _).trans (add_le_add b1 b5)))
  have nG : opNorm (P.cG p) ≤ B + (N.eG + N.eG') := by
    rw [cG]
    exact (opNorm_add_le _ _).trans (add_le_add m2 ((opNorm_add_le _ _).trans (add_le_add b2 b6)))
  have nW : ‖P.cW p‖ ≤ B + (N.eW + N.eW') := by
    rw [cW]
    exact (norm_add_le _ _).trans (add_le_add m3 ((norm_add_le _ _).trans (add_le_add b3 b7)))
  have nO : ‖P.cO p‖ ≤ B + (N.eO + N.eO') := by
    rw [cO]
    exact (norm_add_le _ _).trans (add_le_add m4 ((norm_add_le _ _).trans (add_le_add b4 b8)))
  have mat : ∀ (A : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3), |A i j| ≤ opNorm (ofRealMat A) := fun A i j => by
    have h := norm_entry_le_opNorm (ofRealMat A) i j
    rwa [ofRealMat, map_apply, Complex.norm_real, Real.norm_eq_abs] at h
  have vec : ∀ (w : Fin 3 → ℝ) (i : Fin 3), |w i| ≤ ‖toVec w‖ := fun w i => by
    have h := PiLp.norm_apply_le (toVec w) i
    have e : (toVec w) i = (w i : ℂ) := rfl
    rwa [e, Complex.norm_real, Real.norm_eq_abs] at h
  refine ⟨fun i j => ⟨?_, ?_⟩, fun i => ⟨?_, ?_⟩⟩
  · exact (mat (P.S p) i j).trans (nS.trans (add_le_add le_rfl ((le_max_left _ _).trans (le_max_left _ _))))
  · exact (mat (P.G p) i j).trans (nG.trans (add_le_add le_rfl ((le_max_right _ _).trans (le_max_left _ _))))
  · exact (vec (P.W p) i).trans (nW.trans (add_le_add le_rfl ((le_max_left _ _).trans (le_max_right _ _))))
  · exact (vec (P.O p) i).trans (nO.trans (add_le_add le_rfl ((le_max_right _ _).trans (le_max_right _ _))))

/-! ## What (H5) and `CellHyps` give -/

/-- `XiOk` follows from (H5). -/
theorem XiOk_of_H5 {G : Globals} {C : CellSpec} {N : Num G C} (h : H5 N) : XiOk G C := by
  intro c ι
  refine ⟨?_, fun hι => (h.stored c ι fun hc => hι hc.1).mono fun x hx => hx.2⟩
  have hK : IsCompact C.K.set := isCompact_Icc.prod isCompact_Icc
  have hm : MeasurableSet C.K.set := measurableSet_Icc.prod measurableSet_Icc
  have hcont := (h.cont c ι).2.2
  have : IsFiniteMeasure C.K.mu := by
    unfold Rect.mu muA
    exact isFiniteMeasure_withDensity_ofReal
      (continuous_fst.continuousOn.integrableOn_compact hK).hasFiniteIntegral
  have hac : C.K.mu ≪ volume.restrict C.K.set := withDensity_absolutelyContinuous _ _
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont
  exact MemLp.of_bound ((hcont.aestronglyMeasurable_of_isCompact hK hm).mono_ac hac) M
    (hac.ae_le ((ae_restrict_mem hm).mono hM))

/-- The common part of the steps, from the hypotheses of the theorem. -/
theorem standing_of_cellHyps {G : Globals} {C : CellSpec} {N : Num G C} {U : Fld} {P : Profile} {Mo : Model}
    {t : (j : Label) → Unk N j} (h : CellHyps N U P Mo t) : Standing N U P Mo :=
  ⟨h.box, h.field, h.meas, bounded_of_H4 h.h4 h.model, h.model, h.weights⟩

end

end Common.CellForm.Alg
