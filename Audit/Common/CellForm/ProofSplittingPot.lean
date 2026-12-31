import Audit.Common.CellForm.HelpAlgebra
import Audit.Common.CellForm.HelpParseval

/-!
# Facts about the potential density `potDens`

Used by `ProofSplitting.lean` and `ProofRemainder.lean`: continuity, a bound, integrability,
linearity in each argument, the symmetry for a real symmetric `S` and a real `G`, and the
measurability and boundedness of the true profile and of the model.
-/

namespace Common.CellForm.Pot

open MeasureTheory Set Matrix Finset UnitAddTorus TopologicalSpace
open scoped ComplexConjugate InnerProductSpace ENNReal

noncomputable section

/-! ## Linearity -/

lemma LpotT_add_left (G H : Mat) (s : Fam) : LpotT (G + H) s = LpotT G s + LpotT H s := by
  ext k
  simp [LpotT_apply, add_mul, Finset.sum_add_distrib]

lemma LpotT_smul_left (a : ℂ) (G : Mat) (s : Fam) : LpotT (a • G) s = a • LpotT G s := by
  ext k
  simp [LpotT_apply, Finset.mul_sum, mul_assoc]

lemma potDens_add_SG (S G S' G' : Mat) (sA : Fam) (vA : Vec) (sB : Fam) (vB : Vec) :
    potDens (S + S') (G + G') sA vA sB vB = potDens S G sA vA sB vB + potDens S' G' sA vA sB vB := by
  simp only [potDens, map_add, LinearMap.add_apply, LpotT_add_left, inner_add_right]
  ring

lemma potDens_smul_SG (c : ℂ) (S G : Mat) (sA : Fam) (vA : Vec) (sB : Fam) (vB : Vec) :
    potDens (c • S) (c • G) sA vA sB vB = c * potDens S G sA vA sB vB := by
  simp only [potDens, map_smul, LinearMap.smul_apply, LpotT_smul_left, inner_smul_right]
  ring

lemma potDens_add_right (S G : Mat) (sA : Fam) (vA : Vec) (sB sB' : Fam) (vB vB' : Vec) :
    potDens S G sA vA (sB + sB') (vB + vB') = potDens S G sA vA sB vB + potDens S G sA vA sB' vB' := by
  simp only [potDens, map_add, inner_add_right]
  ring

lemma potDens_add_left (S G : Mat) (sA sA' : Fam) (vA vA' : Vec) (sB : Fam) (vB : Vec) :
    potDens S G (sA + sA') (vA + vA') sB vB = potDens S G sA vA sB vB + potDens S G sA' vA' sB vB := by
  simp only [potDens, map_add, inner_add_left]
  ring

lemma potDens_smul_right (c : ℂ) (S G : Mat) (sA : Fam) (vA : Vec) (sB : Fam) (vB : Vec) :
    potDens S G sA vA (c • sB) (c • vB) = c * potDens S G sA vA sB vB := by
  simp only [potDens, map_smul, inner_smul_right]
  ring

lemma potDens_smul_left (c : ℂ) (S G : Mat) (sA : Fam) (vA : Vec) (sB : Fam) (vB : Vec) :
    potDens S G (c • sA) (c • vA) sB vB = conj c * potDens S G sA vA sB vB := by
  simp only [potDens, map_smul, inner_smul_left]
  ring

lemma potDens_zero_SG (sA : Fam) (vA : Vec) (sB : Fam) (vB : Vec) : potDens 0 0 sA vA sB vB = 0 := by
  have h := potDens_smul_SG 0 0 0 sA vA sB vB
  simpa using h

lemma potDens_zero_right (S G : Mat) (sA : Fam) (vA : Vec) : potDens S G sA vA 0 0 = 0 := by
  have h := potDens_smul_right 0 S G sA vA 0 0
  simpa using h

lemma potDens_zero_left (S G : Mat) (sB : Fam) (vB : Vec) : potDens S G 0 0 sB vB = 0 := by
  have h := potDens_smul_left 0 S G 0 0 sB vB
  simpa using h

lemma potDens_sum_SG {ι : Type*} (t : Finset ι) (S G : ι → Mat) (sA : Fam) (vA : Vec) (sB : Fam) (vB : Vec) :
    potDens (∑ a ∈ t, S a) (∑ a ∈ t, G a) sA vA sB vB = ∑ a ∈ t, potDens (S a) (G a) sA vA sB vB := by
  induction t using Finset.cons_induction with
  | empty => simp [potDens_zero_SG]
  | cons a t ha ih => simp only [Finset.sum_cons, potDens_add_SG, ih]

lemma potDens_sum_right {ι : Type*} (t : Finset ι) (S G : Mat) (sA : Fam) (vA : Vec) (sB : ι → Fam)
    (vB : ι → Vec) :
    potDens S G sA vA (∑ j ∈ t, sB j) (∑ j ∈ t, vB j) = ∑ j ∈ t, potDens S G sA vA (sB j) (vB j) := by
  induction t using Finset.cons_induction with
  | empty => simp [potDens_zero_right]
  | cons a t ha ih => simp only [Finset.sum_cons, potDens_add_right, ih]

lemma potDens_sum_left {ι : Type*} (t : Finset ι) (S G : Mat) (sA : ι → Fam) (vA : ι → Vec) (sB : Fam)
    (vB : Vec) :
    potDens S G (∑ j ∈ t, sA j) (∑ j ∈ t, vA j) sB vB = ∑ j ∈ t, potDens S G (sA j) (vA j) sB vB := by
  induction t using Finset.cons_induction with
  | empty => simp [potDens_zero_left]
  | cons a t ha ih => simp only [Finset.sum_cons, potDens_add_left, ih]

/-! ## Symmetry -/

/-- All entries are real. -/
def RealM (M : Mat) : Prop := ∀ i j, conj (M i j) = M i j

lemma realM_ofRealMat (A : Matrix (Fin 3) (Fin 3) ℝ) : RealM (ofRealMat A) := fun i j => by
  simp [ofRealMat]

lemma isSymm_ofRealMat {A : Matrix (Fin 3) (Fin 3) ℝ} (h : A.IsSymm) : (ofRealMat A).IsSymm :=
  h.map _

lemma RealM.sub {M N : Mat} (hM : RealM M) (hN : RealM N) : RealM (M - N) := fun i j => by
  simp only [Matrix.sub_apply, map_sub, hM i j, hN i j]

lemma RealM.eq_ofRealMat {M : Mat} (h : RealM M) : M = ofRealMat (M.map Complex.re) := by
  ext i j
  exact (Complex.conj_eq_iff_re.1 (h i j)).symm

/-- `conj (𝓛_G c) = 𝓛_G (conj c)` for a real `G`. -/
lemma vconj_Lpot {G : Mat} (hG : RealM G) (c : Vec) : vconj (Lpot G c) = Lpot G (vconj c) := by
  have h2 : conj (2⁻¹ : ℂ) = 2⁻¹ := by rw [map_inv₀, map_ofNat]
  ext ⟨i, j⟩
  show conj (Lpot G c (i, j)) = Lpot G (vconj c) (i, j)
  have e : ∀ d : Vec, Lpot G d (i, j) = potMat G d.ofLp i j := fun d => rfl
  have v : (vconj c).ofLp = fun k => conj (c.ofLp k) := rfl
  rw [e, e, v]
  fin_cases i <;> fin_cases j <;>
    simp [potMat, crossMat, mulVec, vecMul, dotProduct, Matrix.mul_apply, Fin.sum_univ_three, hG _ _, h2]

/-- `⟨s, 𝓛_G v⟩` and `⟨v, 𝓛_Gᵀ s⟩` are conjugate for a real `G`. -/
lemma conj_inner_Lpot {G : Mat} (hG : RealM G) (s : Fam) (v : Vec) :
    conj ⟪s, Lpot G v⟫_ℂ = ⟪v, LpotT G s⟫_ℂ := by
  have h1 : conj ⟪s, Lpot G v⟫_ℂ = ∑ p, s p * Lpot G (vconj v) p := by
    rw [← vconj_Lpot hG, PiLp.inner_apply, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    show conj (Lpot G v p * conj (s p)) = s p * conj (Lpot G v p)
    rw [map_mul, Complex.conj_conj, mul_comm]
  rw [h1, sum_mul_Lpot, PiLp.inner_apply]
  rfl

/-- The real part of `⟨v, 𝓛_Gᵀ s⟩` equals the real part of `⟨s, 𝓛_G v⟩`. -/
lemma re_inner_LpotT {G : Mat} (hG : RealM G) (s : Fam) (v : Vec) :
    (⟪v, LpotT G s⟫_ℂ).re = (⟪s, Lpot G v⟫_ℂ).re := by
  rw [← conj_inner_Lpot hG, Complex.conj_re]

lemma potDens_swap {S G : Mat} (hS : S.IsSymm) (hSr : RealM S) (hG : RealM G) (sA : Fam) (vA : Vec)
    (sB : Fam) (vB : Vec) : potDens S G sB vB sA vA = conj (potDens S G sA vA sB vB) := by
  have hR : (S.map Complex.re).IsSymm := hS.map _
  have h1 : ⟪curl sB, Matrix.toEuclideanLin S (curl sA)⟫_ℂ
      = conj ⟪curl sA, Matrix.toEuclideanLin S (curl sB)⟫_ℂ := by
    rw [hSr.eq_ofRealMat]
    exact Alg.inner_ofRealMat_symm hR _ _
  have h2 : ⟪sB, Lpot G vA⟫_ℂ = conj ⟪vA, LpotT G sB⟫_ℂ := by
    rw [← conj_inner_Lpot hG, Complex.conj_conj]
  have h3 : ⟪vB, LpotT G sA⟫_ℂ = conj ⟪sA, Lpot G vB⟫_ℂ := (conj_inner_Lpot hG sA vB).symm
  have h4 : conj (1 / 2 : ℂ) = 1 / 2 := by rw [map_div₀, map_one, map_ofNat]
  simp only [potDens, map_add, map_neg, map_mul, h1, h2, h3, h4]
  ring

/-! ## Continuity, a bound, integrability -/

lemma continuous_toEuc : Continuous fun q : Mat × Vec => Matrix.toEuclideanLin q.1 q.2 := by
  have e : (fun q : Mat × Vec => Matrix.toEuclideanLin q.1 q.2)
      = fun q => WithLp.toLp 2 (q.1 *ᵥ q.2.ofLp) := rfl
  rw [e]
  exact (PiLp.continuous_toLp 2 _).comp
    (Continuous.matrix_mulVec continuous_fst ((PiLp.continuous_ofLp 2 _).comp continuous_snd))

lemma continuous_Lpot : Continuous fun q : Mat × Vec => Lpot q.1 q.2 := by
  have e : (fun q : Mat × Vec => Lpot q.1 q.2)
      = fun q => ∑ k, q.2 k • Lpot.flip (EuclideanSpace.single k 1) q.1 := by
    funext q
    have hc : q.2 = ∑ k, q.2 k • EuclideanSpace.single k (1 : ℂ) := by
      have h := (EuclideanSpace.basisFun (Fin 3) ℂ).sum_repr q.2
      simpa using h.symm
    conv_lhs => rw [hc]
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, LinearMap.flip_apply]
  rw [e]
  refine continuous_finsetSum _ fun k _ => ?_
  exact ((PiLp.continuous_apply 2 _ k).comp continuous_snd).smul
    ((LinearMap.continuous_of_finiteDimensional (Lpot.flip (EuclideanSpace.single k 1))).comp continuous_fst)

lemma continuous_LpotT : Continuous fun q : Mat × Fam => LpotT q.1 q.2 := by
  have e : (fun q : Mat × Fam => LpotT q.1 q.2)
      = fun q => WithLp.toLp 2 fun k => ∑ p, Lpot q.1 (EuclideanSpace.single k 1) p * q.2 p := by
    funext q
    exact PiLp.ext fun k => LpotT_apply q.1 q.2 k
  rw [e]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => continuous_finsetSum _ fun p _ => ?_)
  refine Continuous.mul ?_ ((PiLp.continuous_apply 2 _ p).comp continuous_snd)
  have h : Continuous fun q : Mat × Fam => Lpot q.1 (EuclideanSpace.single k 1) :=
    (LinearMap.continuous_of_finiteDimensional (Lpot.flip (EuclideanSpace.single k 1))).comp continuous_fst
  exact (PiLp.continuous_apply 2 _ p).comp h

section Two

variable {X : Type*} [TopologicalSpace X] {f g : X → Mat} {v : X → Vec} {s : X → Fam} {t : Set X}

lemma continuous_toEuc₂ (hf : Continuous f) (hv : Continuous v) :
    Continuous fun x => Matrix.toEuclideanLin (f x) (v x) := by
  have h := continuous_toEuc.comp (hf.prodMk hv)
  exact h

lemma continuous_Lpot₂ (hf : Continuous f) (hv : Continuous v) : Continuous fun x => Lpot (f x) (v x) := by
  have h := continuous_Lpot.comp (hf.prodMk hv)
  exact h

lemma continuous_LpotT₂ (hf : Continuous f) (hs : Continuous s) : Continuous fun x => LpotT (f x) (s x) := by
  have h := continuous_LpotT.comp (hf.prodMk hs)
  exact h

lemma contOn_toEuc₂ (hf : ContinuousOn f t) (hv : ContinuousOn v t) :
    ContinuousOn (fun x => Matrix.toEuclideanLin (f x) (v x)) t := by
  have h := continuous_toEuc.comp_continuousOn (hf.prodMk hv)
  exact h

lemma contOn_Lpot₂ (hf : ContinuousOn f t) (hv : ContinuousOn v t) :
    ContinuousOn (fun x => Lpot (f x) (v x)) t := by
  have h := continuous_Lpot.comp_continuousOn (hf.prodMk hv)
  exact h

lemma contOn_LpotT₂ (hf : ContinuousOn f t) (hs : ContinuousOn s t) :
    ContinuousOn (fun x => LpotT (f x) (s x)) t := by
  have h := continuous_LpotT.comp_continuousOn (hf.prodMk hs)
  exact h

end Two

lemma continuous_potDens : Continuous fun q : (Mat × Mat) × (Fam × Vec) × (Fam × Vec) =>
    potDens q.1.1 q.1.2 q.2.1.1 q.2.1.2 q.2.2.1 q.2.2.2 := by
  have hc : Continuous curl := LinearMap.continuous_of_finiteDimensional curl
  have hS : Continuous fun q : (Mat × Mat) × (Fam × Vec) × (Fam × Vec) => q.1.1 :=
    continuous_fst.comp continuous_fst
  have hG : Continuous fun q : (Mat × Mat) × (Fam × Vec) × (Fam × Vec) => q.1.2 :=
    continuous_snd.comp continuous_fst
  have h1 : Continuous fun q : (Mat × Mat) × (Fam × Vec) × (Fam × Vec) => q.2.1.1 :=
    continuous_fst.comp (continuous_fst.comp continuous_snd)
  have h2 : Continuous fun q : (Mat × Mat) × (Fam × Vec) × (Fam × Vec) => q.2.1.2 :=
    continuous_snd.comp (continuous_fst.comp continuous_snd)
  have h3 : Continuous fun q : (Mat × Mat) × (Fam × Vec) × (Fam × Vec) => q.2.2.1 :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have h4 : Continuous fun q : (Mat × Mat) × (Fam × Vec) × (Fam × Vec) => q.2.2.2 :=
    continuous_snd.comp (continuous_snd.comp continuous_snd)
  have a : Continuous fun q : (Mat × Mat) × (Fam × Vec) × (Fam × Vec) =>
      ⟪curl q.2.1.1, Matrix.toEuclideanLin q.1.1 (curl q.2.2.1)⟫_ℂ :=
    (hc.comp h1).inner (continuous_toEuc₂ hS (hc.comp h3))
  have b : Continuous fun q : (Mat × Mat) × (Fam × Vec) × (Fam × Vec) =>
      ⟪q.2.1.1, Lpot q.1.2 q.2.2.2⟫_ℂ := h1.inner (continuous_Lpot₂ hG h4)
  have c : Continuous fun q : (Mat × Mat) × (Fam × Vec) × (Fam × Vec) =>
      ⟪q.2.1.2, LpotT q.1.2 q.2.2.1⟫_ℂ := h2.inner (continuous_LpotT₂ hG h3)
  exact (a.neg.add (continuous_const.mul b)).add (continuous_const.mul c)

lemma norm_potDens_le {S G : Mat} {M : ℝ} (hM : 0 ≤ M) (hS : opNorm S ≤ M) (hG : opNorm G ≤ M) (sA : Fam)
    (vA : Vec) (sB : Fam) (vB : Vec) :
    ‖potDens S G sA vA sB vB‖ ≤ 2 * M * ((‖sA‖ + ‖vA‖) * (‖sB‖ + ‖vB‖)) := by
  have hr : 3 / √2 ≤ (3 : ℝ) := by
    have h : (1 : ℝ) ≤ √2 := by
      rw [show (1 : ℝ) = √1 by simp]
      exact Real.sqrt_le_sqrt (by norm_num)
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hcurl : ∀ s : Fam, ‖curl s‖ ≤ √2 * ‖s‖ := fun s => by
    have h := Real.sqrt_le_sqrt (norm_curl_sq_le s)
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg _)] at h
  have h1 : ‖⟪curl sA, Matrix.toEuclideanLin S (curl sB)⟫_ℂ‖ ≤ 2 * M * (‖sA‖ * ‖sB‖) := by
    refine (norm_inner_le_norm _ _).trans ?_
    have hb : ‖Matrix.toEuclideanLin S (curl sB)‖ ≤ M * (√2 * ‖sB‖) :=
      (norm_mulVec_le S _).trans (mul_le_mul hS (hcurl sB) (norm_nonneg _) hM)
    refine (mul_le_mul (hcurl sA) hb (norm_nonneg _) (by positivity)).trans_eq ?_
    have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    linear_combination (M * ‖sA‖ * ‖sB‖) * h2
  have hK : ∀ x : ℝ, 0 ≤ x → 3 / √2 * opNorm G * x ≤ 3 * M * x := fun x hx =>
    mul_le_mul_of_nonneg_right (mul_le_mul hr hG (opNorm_nonneg _) (by norm_num)) hx
  have h2 : ‖⟪sA, Lpot G vB⟫_ℂ‖ ≤ 3 * M * (‖sA‖ * ‖vB‖) := by
    refine (norm_inner_le_norm _ _).trans ?_
    refine (mul_le_mul_of_nonneg_left ((norm_Lpot_le G vB).trans (hK _ (norm_nonneg _)))
      (norm_nonneg _)).trans_eq ?_
    ring
  have h3 : ‖⟪vA, LpotT G sB⟫_ℂ‖ ≤ 3 * M * (‖vA‖ * ‖sB‖) := by
    refine (norm_inner_le_norm _ _).trans ?_
    refine (mul_le_mul_of_nonneg_left ((norm_LpotT_le G sB).trans (hK _ (norm_nonneg _)))
      (norm_nonneg _)).trans_eq ?_
    ring
  have hh : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have h4 : ‖potDens S G sA vA sB vB‖ ≤ ‖⟪curl sA, Matrix.toEuclideanLin S (curl sB)⟫_ℂ‖
      + 1 / 2 * ‖⟪sA, Lpot G vB⟫_ℂ‖ + 1 / 2 * ‖⟪vA, LpotT G sB⟫_ℂ‖ := by
    unfold potDens
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [norm_neg]
    · rw [norm_mul, hh]
    · rw [norm_mul, hh]
  have p1 : 0 ≤ M * (‖sA‖ * ‖vB‖) := by positivity
  have p2 : 0 ≤ M * (‖vA‖ * ‖sB‖) := by positivity
  have p3 : 0 ≤ M * (‖vA‖ * ‖vB‖) := by positivity
  nlinarith [h4, h1, h2, h3, p1, p2, p3]

section Gen

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {S G : α → Mat} {sA sB : α → Fam}
  {vA vB : α → Vec}

lemma aesm_potDens (hS : AEStronglyMeasurable S μ) (hG : AEStronglyMeasurable G μ)
    (hsA : AEStronglyMeasurable sA μ) (hvA : AEStronglyMeasurable vA μ)
    (hsB : AEStronglyMeasurable sB μ) (hvB : AEStronglyMeasurable vB μ) :
    AEStronglyMeasurable (fun p => potDens (S p) (G p) (sA p) (vA p) (sB p) (vB p)) μ := by
  have h1 := (hS.prodMk hG).prodMk ((hsA.prodMk hvA).prodMk (hsB.prodMk hvB))
  have h := continuous_potDens.comp_aestronglyMeasurable h1
  exact h

/-- A matrix field is measurable and has a bounded operator norm. -/
def MatOk (μ : Measure α) (S : α → Mat) : Prop :=
  AEStronglyMeasurable S μ ∧ ∃ B : ℝ, ∀ᵐ p ∂μ, opNorm (S p) ≤ B

lemma integrable_potDens (hS : MatOk μ S) (hG : MatOk μ G) (hsA : MemLp sA 2 μ) (hvA : MemLp vA 2 μ)
    (hsB : MemLp sB 2 μ) (hvB : MemLp vB 2 μ) :
    Integrable (fun p => potDens (S p) (G p) (sA p) (vA p) (sB p) (vB p)) μ := by
  obtain ⟨B, hB⟩ := hS.2
  obtain ⟨B', hB'⟩ := hG.2
  have hI := (Pars.integrable_norm_mul (hsA.norm.add hvA.norm) (hsB.norm.add hvB.norm)).const_mul
    (2 * max (max B B') 0)
  refine hI.mono' (aesm_potDens hS.1 hG.1 hsA.1 hvA.1 hsB.1 hvB.1) ?_
  filter_upwards [hB, hB'] with p h1 h2
  have key := norm_potDens_le (le_max_right (max B B') 0)
    (h1.trans ((le_max_left B B').trans (le_max_left _ _)))
    (h2.trans ((le_max_right B B').trans (le_max_left _ _))) (sA p) (vA p) (sB p) (vB p)
  refine key.trans_eq ?_
  simp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
    Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]

lemma MatOk.sub {S T : α → Mat} (hS : MatOk μ S) (hT : MatOk μ T) : MatOk μ (fun p => S p - T p) := by
  obtain ⟨B, hB⟩ := hS.2
  obtain ⟨B', hB'⟩ := hT.2
  refine ⟨hS.1.sub hT.1, B + B', ?_⟩
  filter_upwards [hB, hB'] with p h1 h2
  have hn : opNorm (-T p) = opNorm (T p) := by
    unfold opNorm
    rw [map_neg, norm_neg]
  rw [sub_eq_add_neg]
  exact (Alg.opNorm_add_le _ _).trans (add_le_add h1 (hn ▸ h2))

end Gen

/-! ## The true profile and the model -/

lemma opNorm_le_sum (M : Mat) : opNorm M ≤ ∑ i, ∑ j, ‖M i j‖ * opNorm (Matrix.single i j 1) := by
  have h : Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) M
      = ∑ i, ∑ j, M i j • Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) (Matrix.single i j 1) := by
    conv_lhs => rw [matrix_eq_sum_single M]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  unfold opNorm
  rw [h]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul]

lemma continuous_ofRealMat : Continuous ofRealMat :=
  Continuous.matrix_map continuous_id Complex.continuous_ofReal

section Profile

variable {A : Set Pos} {P : Profile}

lemma matOk_ofReal {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    {F : α → Matrix (Fin 3) (Fin 3) ℝ} (hF : AEStronglyMeasurable F μ) (B : ℝ)
    (hB : ∀ᵐ p ∂μ, ∀ i j, |F p i j| ≤ B) : MatOk μ (fun p => ofRealMat (F p)) := by
  refine ⟨continuous_ofRealMat.comp_aestronglyMeasurable hF,
    ∑ i : Fin 3, ∑ j : Fin 3, B * opNorm (Matrix.single i j 1), ?_⟩
  filter_upwards [hB] with p hp
  refine (opNorm_le_sum _).trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_)
  refine mul_le_mul_of_nonneg_right ?_ (opNorm_nonneg _)
  have e : ofRealMat (F p) i j = (F p i j : ℂ) := rfl
  rw [e, Complex.norm_real, Real.norm_eq_abs]
  exact hp i j

lemma matOk_cS (hm : P.Meas A) (hb : P.Bounded A) : MatOk (muT A) P.cS := by
  obtain ⟨B, hB⟩ := hb
  exact matOk_ofReal hm.1 B (hB.mono fun p hp i j => (hp.1 i j).1)

lemma matOk_cG (hm : P.Meas A) (hb : P.Bounded A) : MatOk (muT A) P.cG := by
  obtain ⟨B, hB⟩ := hb
  exact matOk_ofReal hm.2.1 B (hB.mono fun p hp i j => (hp.1 i j).2)

end Profile

section Mod

variable {K : Rect} {Mo : Model}

lemma mu_ac (K : Rect) : muA K.set ≪ volume.restrict K.set := withDensity_absolutelyContinuous _ _

/-- A function continuous on the cell is measurable for `∫_K`. -/
lemma aesm_of_contOn {E : Type*} [TopologicalSpace E] [PseudoMetrizableSpace E] {f : Pos → E}
    (hf : ContinuousOn f K.set) : AEStronglyMeasurable f (muA K.set) :=
  (hf.aestronglyMeasurable_of_isCompact (isCompact_Icc.prod isCompact_Icc)
    (measurableSet_Icc.prod measurableSet_Icc)).mono_ac (mu_ac K)

lemma aesm_of_contOn_mat {f : Pos → Mat} (hf : ContinuousOn f K.set) :
    AEStronglyMeasurable f (muA K.set) := by
  have : PseudoMetrizableSpace Mat := inferInstanceAs (PseudoMetrizableSpace (Fin 3 → Fin 3 → ℂ))
  exact aesm_of_contOn hf

lemma aesm_sum_wave (s : Finset Label) (F : Label → Pos → Mat) (hF : ∀ a, ContinuousOn (F a) K.set) :
    AEStronglyMeasurable (fun p : Pos × Ang => ∑ a ∈ s, wave a p.2 • F a p.1) (muT K.set) := by
  refine Finset.aestronglyMeasurable_fun_sum s fun a _ => ?_
  have h1 : AEStronglyMeasurable (fun p : Pos × Ang => wave a p.2) (muT K.set) :=
    ((Pars.continuous_wave a).comp continuous_snd).aestronglyMeasurable
  have h2 : AEStronglyMeasurable (fun p : Pos × Ang => F a p.1) (muT K.set) :=
    (aesm_of_contOn_mat (hF a)).comp_fst
  exact h1.smul h2

lemma matOk_Sm (h : Mo.Good K.set) : MatOk (muT K.set) Mo.Sm := by
  obtain ⟨B, hB⟩ := Alg.model_bound h
  refine ⟨aesm_sum_wave Mo.harm Mo.S fun a => (h.cont a).1, B, ?_⟩
  filter_upwards [Alg.ae_fst_mem K] with p hp
  exact (hB p.1 hp p.2).1

lemma matOk_Gm (h : Mo.Good K.set) : MatOk (muT K.set) Mo.Gm := by
  obtain ⟨B, hB⟩ := Alg.model_bound h
  refine ⟨aesm_sum_wave Mo.harm Mo.G fun a => (h.cont a).2.1, B, ?_⟩
  filter_upwards [Alg.ae_fst_mem K] with p hp
  exact (hB p.1 hp p.2).2.1

/-- A sum over a set that is symmetric under `a ↦ −a`, of terms that are conjugate under it. -/
lemma conj_sum_neg (h : Mo.Good K.set) (f : Label → ℂ) (hf : ∀ a, conj (f a) = f (-a)) :
    conj (∑ a ∈ Mo.harm, f a) = ∑ a ∈ Mo.harm, f a := by
  rw [map_sum]
  refine Finset.sum_nbij' (fun a => -a) (fun a => -a) (fun a ha => h.neg_mem a ha)
    (fun a ha => h.neg_mem a ha) (fun a _ => neg_neg a) (fun a _ => neg_neg a) fun a _ => hf a

lemma conj_wave (a : Label) (θ : Ang) : conj (wave a θ) = wave (-a) θ := by
  have e : mode (-a) = -mode a := by
    funext i
    fin_cases i <;> rfl
  unfold wave
  rw [e, mFourier_neg]

lemma realM_sum_wave (h : Mo.Good K.set) (F : Label → Mat)
    (hF : ∀ a, F (-a) = (F a).map (starRingEnd ℂ)) (θ : Ang) :
    RealM (∑ a ∈ Mo.harm, wave a θ • F a) := by
  intro i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine conj_sum_neg h _ fun a => ?_
  rw [map_mul, conj_wave, hF a, Matrix.map_apply]

lemma realM_Sm (h : Mo.Good K.set) {x : Pos} (hx : x ∈ K.set) (θ : Ang) : RealM (Mo.Sm (x, θ)) :=
  realM_sum_wave h (fun a => Mo.S a x) (fun a => (h.conj_neg a x hx).1) θ

lemma realM_Gm (h : Mo.Good K.set) {x : Pos} (hx : x ∈ K.set) (θ : Ang) : RealM (Mo.Gm (x, θ)) :=
  realM_sum_wave h (fun a => Mo.G a x) (fun a => (h.conj_neg a x hx).2.1) θ

lemma isSymm_Sm (h : Mo.Good K.set) {x : Pos} (hx : x ∈ K.set) (θ : Ang) : (Mo.Sm (x, θ)).IsSymm := by
  show (Mo.Sm (x, θ))ᵀ = Mo.Sm (x, θ)
  unfold Model.Sm
  rw [Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.transpose_smul]
  exact congrArg _ (h.symm a x hx)

end Mod

end

end Common.CellForm.Pot
