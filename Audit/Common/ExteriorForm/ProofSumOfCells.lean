import Audit.Common.ExteriorForm.Statements
import Audit.Common.CellForm.HelpParseval
import Audit.Common.CellForm.HelpAlgebra

/-!
# `ExteriorForm.md`, step 1: the splitting (a)

`theorem Common.ExteriorForm.sum_of_cells : sum_of_cells_statement`.

The measure `r dr dz` on the quarter plane is the sum of the measures of the cells and of the outside. On each piece
the sum over the labels and the integrals exist, directly: the true profile is bounded there. The splitting (b) is not
used.

The first part (facts on the outside) is also used by the other proofs of the outside.
-/

namespace Common.ExteriorForm.SumCells

open MeasureTheory Set Matrix
open Common.CellForm Common.CellForm.Pars
open scoped ComplexConjugate InnerProductSpace ENNReal

noncomputable section

/-! ## Facts on the outside -/

lemma measurableSet_out (H : ℝ) : MeasurableSet (outside H) :=
  (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_const measurable_snd).inter
      ((measurableSet_lt measurable_const measurable_fst).union
        (measurableSet_lt measurable_const measurable_snd)))

lemma out_subset (H : ℝ) : outside H ⊆ quadrant := fun _ hx => ⟨hx.1, hx.2.1⟩

lemma ae_mem_out (H : ℝ) : ∀ᵐ x ∂muA (outside H), x ∈ outside H :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem (measurableSet_out H))

lemma bigR_sq (x : Pos) : bigR x ^ 2 = x.1 ^ 2 + x.2 ^ 2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

lemma le_bigR {H : ℝ} (hH : 0 < H) {x : Pos} (hx : x ∈ outside H) : H ≤ bigR x := by
  obtain ⟨h1, h2, h3⟩ := hx
  have h : H ^ 2 ≤ x.1 ^ 2 + x.2 ^ 2 := by
    rcases h3 with h3 | h3
    · have := pow_le_pow_left₀ hH.le h3.le 2
      nlinarith [sq_nonneg x.2]
    · have := pow_le_pow_left₀ hH.le h3.le 2
      nlinarith [sq_nonneg x.1]
  exact (le_abs_self H).trans (Real.abs_le_sqrt h)

/-- The five weights are bounded on the outside. -/
lemma weights_out {G : Globals} {H₀ : ℝ} (hH : 0 < H₀) {nc : ℕ} {cell : Fin nc → CellSpec} (h3 : E3 G H₀ cell) :
    G.w.Bounded (outside H₀) := by
  obtain ⟨B, hB⟩ := h3.outer
  refine ⟨max B (B / H₀ ^ 2), fun ι => ⟨?_, ?_⟩⟩
  · have hle := muA_mono (out_subset H₀)
    obtain ⟨m1, m2, m3, m4, m5⟩ := h3.meas ι
    exact ⟨m1.mono_measure hle, m2.mono_measure hle, m3.mono_measure hle, m4.mono_measure hle,
      m5.mono_measure hle⟩
  · filter_upwards [hB ι, ae_mem_out H₀] with x hx hm
    obtain ⟨b1, b2, b3, b4, b5⟩ := hx
    have hR : H₀ ^ 2 ≤ bigR x ^ 2 := pow_le_pow_left₀ hH.le (le_bigR hH hm) 2
    have h5 : |G.w.av0 ι x| ≤ B / H₀ ^ 2 := by
      rw [le_div_iff₀ (pow_pos hH 2)]
      calc |G.w.av0 ι x| * H₀ ^ 2 ≤ |G.w.av0 ι x| * bigR x ^ 2 := mul_le_mul_of_nonneg_left hR (abs_nonneg _)
        _ = bigR x ^ 2 * |G.w.av0 ι x| := mul_comm _ _
        _ ≤ B := b5
    exact ⟨b1.trans (le_max_left _ _), b2.trans (le_max_left _ _), b3.trans (le_max_left _ _),
      b4.trans (le_max_left _ _), h5.trans (le_max_right _ _)⟩

/-- `λ°`, `g₀°`, `g₁°`, `g₁°ℓ`, `g₁°/ℓ` are bounded on the outside, and so are `S` and `G`. -/
lemma profile_out {H₀ : ℝ} (hH : 0 < H₀) {nc : ℕ} {cell : Fin nc → CellSpec} {P : Profile} {D : Outer}
    (h5 : E5 H₀ cell P D) :
    ∃ B : ℝ, (∀ᵐ x ∂muA (outside H₀), |D.lamP x| ≤ B ∧ |D.g0P x| ≤ B ∧ |D.g1P x| ≤ B ∧
        |D.g1P x * D.ℓ x| ≤ B ∧ |D.g1P x / D.ℓ x| ≤ B) ∧
      ∀ᵐ p ∂muT (outside H₀), opNorm (P.cS p) ≤ B ∧ opNorm (P.cG p) ≤ B := by
  obtain ⟨B, hS, hB⟩ := h5.bounded
  set C : ℝ := |B| + |B| / H₀ + |B| / H₀ ^ 2 with hC
  have c0 : 0 ≤ |B| := abs_nonneg _
  have c1 : 0 ≤ |B| / H₀ := div_nonneg c0 hH.le
  have c2 : 0 ≤ |B| / H₀ ^ 2 := div_nonneg c0 (sq_nonneg _)
  have hx : ∀ᵐ x ∂muA (outside H₀), |D.lamP x| ≤ C ∧ |D.g0P x| ≤ C ∧ |D.g1P x| ≤ C ∧
      |D.g1P x * D.ℓ x| ≤ C ∧ |D.g1P x / D.ℓ x| ≤ C ∧ D.g0P x + D.g1P x ≤ 2 * C := by
    filter_upwards [hB, h5.D_sign, ae_mem_out H₀] with x hx hs hm
    obtain ⟨b1, b2, b3, b4, b5⟩ := hx
    obtain ⟨s0, s1, sl⟩ := hs
    have hR := le_bigR hH hm
    have g0 : D.g0P x ≤ |B| / H₀ := by
      rw [le_div_iff₀ hH, mul_comm]
      exact (mul_le_mul_of_nonneg_right hR s0).trans (b2.trans (le_abs_self _))
    have g1 : D.g1P x ≤ |B| / H₀ := by
      rw [le_div_iff₀ hH, mul_comm]
      exact (mul_le_mul_of_nonneg_right hR s1).trans (b3.trans (le_abs_self _))
    have q0 : 0 ≤ D.g1P x / D.ℓ x := div_nonneg s1 sl.le
    have q1 : D.g1P x / D.ℓ x ≤ |B| / H₀ ^ 2 := by
      rw [le_div_iff₀ (pow_pos hH 2), mul_comm]
      refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hH.le hR 2) q0).trans ?_
      rw [← mul_div_assoc]
      exact b5.trans (le_abs_self _)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact b1.trans ((le_abs_self _).trans (by linarith))
    · rw [abs_of_nonneg s0]; linarith
    · rw [abs_of_nonneg s1]; linarith
    · rw [abs_of_nonneg (mul_nonneg s1 sl.le)]
      exact b4.trans ((le_abs_self _).trans (by linarith))
    · rw [abs_of_nonneg q0]; linarith
    · linarith
  refine ⟨2 * C, ?_, ?_⟩
  · have hC0 : 0 ≤ C := by rw [hC]; linarith
    filter_upwards [hx] with x h
    obtain ⟨a1, a2, a3, a4, a5, _⟩ := h
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · have hxp : ∀ᵐ p ∂muT (outside H₀), D.g0P p.1 + D.g1P p.1 ≤ 2 * C :=
      Measure.quasiMeasurePreserving_fst.ae (hx.mono fun _ h => h.2.2.2.2.2)
    have hm : ∀ᵐ p ∂muT (outside H₀), opNorm (ofRealMat (P.G00 p.1)) ≤ D.g0P p.1 :=
      Measure.quasiMeasurePreserving_fst.ae h5.mean
    filter_upwards [hS, h5.pointwise, hm, hxp] with p a b c d
    have hC0 : 0 ≤ C := by rw [hC]; linarith
    refine ⟨?_, ?_⟩
    · have hBC : B ≤ 2 * C := (le_abs_self B).trans (by linarith)
      exact a.trans hBC
    · have e : P.cG p = ofRealMat (P.G p - P.G00 p.1) + ofRealMat (P.G00 p.1) := by
        ext i j
        simp [Profile.cG, ofRealMat]
      rw [e]
      refine (Alg.opNorm_add_le _ _).trans ?_
      linarith [b.2]

/-! ## The potential form exists for bounded `S`, `G` -/

/-- A bilinear map on finite-dimensional spaces is continuous. -/
lemma cont_app2 {α X Y Z : Type*} [TopologicalSpace α] [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℂ X] [T2Space X] [FiniteDimensional ℂ X] [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] [FiniteDimensional ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z] (B : X →ₗ[ℂ] Y →ₗ[ℂ] Z)
    {f : α → X} {g : α → Y} (hf : Continuous f) (hg : Continuous g) : Continuous fun a => B (f a) (g a) := by
  let B' : X →ₗ[ℂ] (Y →L[ℂ] Z) :=
    (LinearMap.toContinuousLinearMap : (Y →ₗ[ℂ] Z) ≃ₗ[ℂ] (Y →L[ℂ] Z)).toLinearMap ∘ₗ B
  have h : Continuous B' := B'.continuous_of_finiteDimensional
  exact (h.comp hf).clm_apply hg

lemma cont_Lpot : Continuous fun q : Mat × Vec => Lpot q.1 q.2 :=
  cont_app2 Lpot continuous_fst continuous_snd

lemma cont_app : Continuous fun q : Mat × Vec => Matrix.toEuclideanLin q.1 q.2 :=
  cont_app2 (Matrix.toEuclideanLin (𝕜 := ℂ) (m := Fin 3) (n := Fin 3)).toLinearMap continuous_fst continuous_snd

/-! ## The potential for a real `G` -/

/-- `𝓛_G e_k` is real for a real `G`. -/
lemma conj_Lpot_single (G : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3) (p : Fin 3 × Fin 3) :
    conj (Lpot (ofRealMat G) (EuclideanSpace.single k 1) p)
      = Lpot (ofRealMat G) (EuclideanSpace.single k 1) p := by
  set M := ofRealMat G with hM
  have hMc : M.map (starRingEnd ℂ) = M := by
    ext i j
    simp [hM, ofRealMat]
  set e : Fin 3 → ℂ := (EuclideanSpace.single k (1 : ℂ)).ofLp with he
  have hec : (starRingEnd ℂ) ∘ e = e := by
    funext i
    simp only [Function.comp, he, PiLp.single_apply]
    split_ifs <;> simp
  have hcross : ∀ q : Fin 3 → ℂ, (crossMat q).map (starRingEnd ℂ) = crossMat ((starRingEnd ℂ) ∘ q) := by
    intro q
    ext i j
    fin_cases i <;> fin_cases j <;> simp [crossMat]
  have hmv : (starRingEnd ℂ) ∘ (M *ᵥ e) = M *ᵥ e := by
    funext i
    rw [Function.comp, RingHom.map_mulVec, hMc, hec]
  have h1 : (crossMat (M *ᵥ e)).map (starRingEnd ℂ) = crossMat (M *ᵥ e) := by rw [hcross, hmv]
  have h2 : (crossMat e * Mᵀ).map (starRingEnd ℂ) = crossMat e * Mᵀ := by
    rw [Matrix.map_mul, hcross, hec, Matrix.transpose_map, hMc]
  have a1 := congrFun (congrFun h1 p.1) p.2
  have a2 := congrFun (congrFun h2 p.1) p.2
  rw [Matrix.map_apply] at a1 a2
  have e0 : Lpot M (EuclideanSpace.single k 1) p
      = crossMat (M *ᵥ e) p.1 p.2 - (1 / 2 : ℂ) * (crossMat e * Mᵀ) p.1 p.2 := rfl
  rw [e0, map_sub, map_mul, a1, a2]
  have h12 : conj (1 / 2 : ℂ) = 1 / 2 := by
    rw [map_div₀, map_one, map_ofNat]
  rw [h12]

/-- The second half of the potential is the conjugate of the first, for a real `G`. -/
lemma inner_LpotT (G : Matrix (Fin 3) (Fin 3) ℝ) (s : Fam) (v : Vec) :
    ⟪v, LpotT (ofRealMat G) s⟫_ℂ = conj ⟪s, Lpot (ofRealMat G) v⟫_ℂ := by
  set M := ofRealMat G with hM
  have hv : v = ∑ k, v k • EuclideanSpace.single k (1 : ℂ) := by
    have h := (EuclideanSpace.basisFun (Fin 3) ℂ).sum_repr v
    simpa using h.symm
  have hL : ∀ p, Lpot M v p = ∑ k, v k * Lpot M (EuclideanSpace.single k 1) p := by
    intro p
    conv_lhs => rw [hv]
    rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, PiLp.smul_apply, smul_eq_mul]
  have hr : conj ⟪s, Lpot M v⟫_ℂ = ∑ p, s p * ∑ k, conj (v k) * Lpot M (EuclideanSpace.single k 1) p := by
    rw [PiLp.inner_apply, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [RCLike.inner_apply, map_mul, Complex.conj_conj, mul_comm, hL p, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, hM, conj_Lpot_single]
  have hl : ⟪v, LpotT M s⟫_ℂ = ∑ k, (∑ p, Lpot M (EuclideanSpace.single k 1) p * s p) * conj (v k) := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [RCLike.inner_apply, LpotT_apply]
  rw [hl, hr]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun k _ => by ring

lemma continuous_ofRealMat : Continuous ofRealMat :=
  continuous_id.matrix_map Complex.continuous_ofReal

/-- The size of the integrand of `𝒫` at one point. -/
lemma norm_potDens_le {S G : Mat} {B : ℝ} (hS : opNorm S ≤ B) (hG : opNorm G ≤ B) (s : Fam) (v : Vec) :
    ‖potDens S G s v s v‖ ≤ 2 * B * ‖s‖ ^ 2 + 3 / √2 * B * (‖s‖ * ‖v‖) := by
  have hB : 0 ≤ B := (opNorm_nonneg S).trans hS
  have k : 0 ≤ 3 / √2 := by positivity
  have t1 : ‖⟪curl s, Matrix.toEuclideanLin S (curl s)⟫_ℂ‖ ≤ 2 * B * ‖s‖ ^ 2 := by
    refine (norm_inner_le_norm _ _).trans ?_
    have h1 : ‖Matrix.toEuclideanLin S (curl s)‖ ≤ B * ‖curl s‖ :=
      (norm_mulVec_le S _).trans (mul_le_mul_of_nonneg_right hS (norm_nonneg _))
    refine (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans ?_
    have h2 := mul_le_mul_of_nonneg_left (norm_curl_sq_le s) hB
    nlinarith
  have t2 : ‖⟪s, Lpot G v⟫_ℂ‖ ≤ 3 / √2 * B * (‖s‖ * ‖v‖) := by
    refine (norm_inner_le_norm _ _).trans ?_
    have h1 : ‖Lpot G v‖ ≤ 3 / √2 * B * ‖v‖ :=
      (norm_Lpot_le G v).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG k) (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans_eq (by ring)
  have t3 : ‖⟪v, LpotT G s⟫_ℂ‖ ≤ 3 / √2 * B * (‖s‖ * ‖v‖) := by
    refine (norm_inner_le_norm _ _).trans ?_
    have h1 : ‖LpotT G s‖ ≤ 3 / √2 * B * ‖s‖ :=
      (norm_LpotT_le G s).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG k) (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans_eq (by ring)
  have e : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  unfold potDens
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  rw [norm_neg, norm_mul, norm_mul, e]
  linarith

lemma meas_potDens {α : Type*} [MeasurableSpace α] {μ : Measure α} {S G : α → Mat} {s : α → Fam} {v : α → Vec}
    (mS : AEStronglyMeasurable S μ) (mG : AEStronglyMeasurable G μ) (ms : AEStronglyMeasurable s μ)
    (mv : AEStronglyMeasurable v μ)
    (e : ∀ a, ⟪v a, LpotT (G a) (s a)⟫_ℂ = conj ⟪s a, Lpot (G a) (v a)⟫_ℂ) :
    AEStronglyMeasurable (fun a => potDens (S a) (G a) (s a) (v a) (s a) (v a)) μ := by
  have mc : AEStronglyMeasurable (fun a => curl (s a)) μ :=
    curl.continuous_of_finiteDimensional.comp_aestronglyMeasurable ms
  have m3 : AEStronglyMeasurable (fun a => Matrix.toEuclideanLin (S a) (curl (s a))) μ := by
    have h := cont_app.comp_aestronglyMeasurable (mS.prodMk mc)
    exact h
  have m4 : AEStronglyMeasurable (fun a => Lpot (G a) (v a)) μ := by
    have h := cont_Lpot.comp_aestronglyMeasurable (mG.prodMk mv)
    exact h
  have mz : AEStronglyMeasurable (fun a => ⟪s a, Lpot (G a) (v a)⟫_ℂ) μ := ms.inner m4
  have m1 : AEStronglyMeasurable (fun a => -⟪curl (s a), Matrix.toEuclideanLin (S a) (curl (s a))⟫_ℂ) μ :=
    (mc.inner m3).neg
  have m2 : AEStronglyMeasurable (fun a => (1 / 2 : ℂ) * ⟪s a, Lpot (G a) (v a)⟫_ℂ) μ := mz.const_mul _
  have m5 : AEStronglyMeasurable (fun a => (1 / 2 : ℂ) * conj ⟪s a, Lpot (G a) (v a)⟫_ℂ) μ :=
    (Complex.continuous_conj.comp_aestronglyMeasurable mz).const_mul _
  refine ((m1.add m2).add m5).congr (ae_of_all _ fun a => ?_)
  show -⟪curl (s a), Matrix.toEuclideanLin (S a) (curl (s a))⟫_ℂ + (1 / 2 : ℂ) * ⟪s a, Lpot (G a) (v a)⟫_ℂ
      + (1 / 2 : ℂ) * conj ⟪s a, Lpot (G a) (v a)⟫_ℂ
    = -⟪curl (s a), Matrix.toEuclideanLin (S a) (curl (s a))⟫_ℂ + (1 / 2 : ℂ) * ⟪s a, Lpot (G a) (v a)⟫_ℂ
      + (1 / 2 : ℂ) * ⟪v a, LpotT (G a) (s a)⟫_ℂ
  rw [e a]

lemma meas_cR {α : Type*} [MeasurableSpace α] {μ : Measure α} {M : α → Matrix (Fin 3) (Fin 3) ℝ}
    (h : AEStronglyMeasurable M μ) : AEStronglyMeasurable (fun a => ofRealMat (M a)) μ :=
  continuous_ofRealMat.comp_aestronglyMeasurable h

lemma integrable_potDens {α : Type*} [MeasurableSpace α] {μ : Measure α} {S G : α → Matrix (Fin 3) (Fin 3) ℝ}
    {s : α → Fam} {v : α → Vec} (mS : AEStronglyMeasurable S μ) (mG : AEStronglyMeasurable G μ)
    (hs : MemLp s 2 μ) (hv : MemLp v 2 μ) {B : ℝ}
    (hB : ∀ᵐ a ∂μ, opNorm (ofRealMat (S a)) ≤ B ∧ opNorm (ofRealMat (G a)) ≤ B) :
    Integrable (fun a => potDens (ofRealMat (S a)) (ofRealMat (G a)) (s a) (v a) (s a) (v a)) μ := by
  have hm := meas_potDens (meas_cR mS) (meas_cR mG) hs.1 hv.1 fun a => inner_LpotT (G a) (s a) (v a)
  have h1 : Integrable (fun a => ‖s a‖ ^ 2) μ := (memLp_two_iff_integrable_sq_norm hs.1).1 hs
  have hi : Integrable (fun a => 2 * B * ‖s a‖ ^ 2 + 3 / √2 * B * (‖s a‖ * ‖v a‖)) μ :=
    (h1.const_mul _).add ((integrable_norm_mul hs hv).const_mul _)
  refine hi.mono' hm ?_
  filter_upwards [hB] with a ha
  exact norm_potDens_le ha.1 ha.2 _ _

lemma pInt_of_bounded {A : Set Pos} {U : Fld} {P : Profile} (hv : MemLp U.v 2 (muT A)) (hs : MemLp U.s 2 (muT A))
    (hSm : AEStronglyMeasurable P.S (muT A)) (hGm : AEStronglyMeasurable P.G (muT A)) {B : ℝ}
    (hB : ∀ᵐ p ∂muT A, opNorm (P.cS p) ≤ B ∧ opNorm (P.cG p) ≤ B) :
    PInt P.cS P.cG A U.pair U.pair :=
  integrable_potDens hSm hGm hs hv hB

/-- The sum over the labels and the integrals of `𝓠_A` exist. -/
lemma qFinite_of {G : Globals} {A : Set Pos} {U : Fld} {P : Profile} (hv : MemLp U.v 2 (muT A))
    (hs : MemLp U.s 2 (muT A)) (hsr : MemLp U.sr 2 (muT A)) (hst : MemLp U.st 2 (muT A))
    (hsz : MemLp U.sz 2 (muT A)) (hw : G.w.Bounded A) (hSm : AEStronglyMeasurable P.S (muT A))
    (hGm : AEStronglyMeasurable P.G (muT A)) {B : ℝ}
    (hB : ∀ᵐ p ∂muT A, opNorm (P.cS p) ≤ B ∧ opNorm (P.cG p) ≤ B) : QFinite G A U P := by
  have h := intSum_ownDens hw hv hs hsr hst hsz
  exact ⟨h.1, h.2, pInt_of_bounded hv hs hSm hGm hB⟩

/-- On the outside. -/
lemma qFinite_out {G : Globals} {H₀ : ℝ} (hH : 0 < H₀) {nc : ℕ} {cell : Fin nc → CellSpec} {U : Fld} {P : Profile}
    {D : Outer} (hU : Fld.Good G.m quadrant U) (h3 : E3 G H₀ cell) (h5 : E5 H₀ cell P D) :
    QFinite G (outside H₀) U P := by
  have hle := muT_mono (out_subset H₀)
  obtain ⟨B, _, hB⟩ := profile_out hH h5
  exact qFinite_of (hU.v2.mono_measure hle) (hU.s2.mono_measure hle) (hU.sr2.mono_measure hle)
    (hU.st2.mono_measure hle) (hU.sz2.mono_measure hle) (weights_out hH h3) (h5.meas.1.mono_measure hle)
    (h5.meas.2.1.mono_measure hle) hB

/-! ## The entries bound the operator norm -/

lemma opNorm_of_entries (B : ℝ) : ∃ C : ℝ, ∀ A : Matrix (Fin 3) (Fin 3) ℝ, (∀ i j, |A i j| ≤ B) →
    opNorm (ofRealMat A) ≤ C := by
  have hk : IsCompact (Set.pi univ fun _ : Fin 3 => Set.pi univ fun _ : Fin 3 => Icc (-B) B) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hc : Continuous fun A : Fin 3 → Fin 3 → ℝ =>
      Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) (ofRealMat (Matrix.of A)) :=
    (LinearMap.continuous_of_finiteDimensional
      (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ)).toAlgEquiv.toLinearMap).comp
        (continuous_ofRealMat.comp continuous_id)
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨C, fun A hA => hC (fun i j => A i j) ?_⟩
  exact fun i _ j _ => abs_le.1 (hA i j)

/-! ## The pieces -/

lemma muA_eq (A : Set Pos) : muA A = (volume.withDensity fun x : Pos => ENNReal.ofReal x.1).restrict A :=
  (restrict_withDensity' A _).symm

/-- `r dr dz` on the quarter plane is the sum over the cells and the outside. -/
lemma muA_split {H₀ : ℝ} {nc : ℕ} {cell : Fin nc → CellSpec} (h1 : E1 H₀ cell) :
    muA quadrant = Measure.sum (fun i => muA (cell i).K.set) + muA (outside H₀) := by
  have hH := h1.H₀_pos
  set ν : Measure Pos := volume.withDensity fun x : Pos => ENNReal.ofReal x.1 with hν
  have hac : ν ≪ volume := withDensity_absolutelyContinuous _ _
  have a1 : (volume : Measure Pos) {x : Pos | x.1 = 0} = 0 := by
    have e : {x : Pos | x.1 = 0} = ({0} : Set ℝ) ×ˢ (univ : Set ℝ) := by ext x; simp
    rw [e, Measure.volume_eq_prod, Measure.prod_prod]
    simp
  have a2 : (volume : Measure Pos) {x : Pos | x.2 = 0} = 0 := by
    have e : {x : Pos | x.2 = 0} = (univ : Set ℝ) ×ˢ ({0} : Set ℝ) := by ext x; simp
    rw [e, Measure.volume_eq_prod, Measure.prod_prod]
    simp
  have n1 : ∀ᵐ x : Pos ∂volume, x.1 ≠ 0 := by
    rw [ae_iff]; simpa only [ne_eq, not_not] using a1
  have n2 : ∀ᵐ x : Pos ∂volume, x.2 ≠ 0 := by
    rw [ae_iff]; simpa only [ne_eq, not_not] using a2
  set sq : Set Pos := Icc 0 H₀ ×ˢ Icc 0 H₀ with hsq
  have hq : (quadrant : Set Pos) =ᵐ[ν] (sq ∪ outside H₀ : Set Pos) := by
    refine hac.ae_le ?_
    filter_upwards [n1, n2] with x h1x h2x
    refine propext ⟨fun h => ?_, fun h => ?_⟩
    · have p1 : 0 < x.1 := h.1
      have p2 : 0 < x.2 := h.2
      by_cases hs : H₀ < x.1 ∨ H₀ < x.2
      · exact Or.inr ⟨p1, p2, hs⟩
      · push Not at hs
        exact Or.inl ⟨⟨p1.le, hs.1⟩, ⟨p2.le, hs.2⟩⟩
    · rcases h with h | h
      · exact ⟨lt_of_le_of_ne h.1.1 (Ne.symm h1x), lt_of_le_of_ne h.2.1 (Ne.symm h2x)⟩
      · exact ⟨h.1, h.2.1⟩
  have hd : Disjoint sq (outside H₀) := by
    rw [Set.disjoint_left]
    rintro x hx ⟨_, _, h | h⟩
    · exact absurd hx.1.2 (not_le.2 h)
    · exact absurd hx.2.2 (not_le.2 h)
  have hcells : ν.restrict sq = Measure.sum (fun i => ν.restrict (cell i).K.set) := by
    rw [hsq, ← h1.cover]
    refine Measure.restrict_iUnion_ae (fun i j hij => ?_) fun i => ?_
    · exact hac (h1.disjoint i j hij)
    · exact (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet
  simp only [muA_eq]
  rw [← hν, Measure.restrict_congr_set hq, Measure.restrict_union hd (measurableSet_out H₀), hcells]

lemma muT_split {H₀ : ℝ} {nc : ℕ} {cell : Fin nc → CellSpec} (h1 : E1 H₀ cell) :
    muT quadrant = Measure.sum (fun i => muT (cell i).K.set) + muT (outside H₀) := by
  unfold muT
  rw [muA_split h1, Measure.add_prod, Measure.prod_sum_left]

/-- Integrals over the quarter plane, piece by piece. -/
lemma split_integral {α F : Type*} {mα : MeasurableSpace α} [NormedAddCommGroup F] [NormedSpace ℝ F] {nc : ℕ}
    {μ : Fin nc → Measure α} {ν ρ : Measure α} (h : ρ = Measure.sum μ + ν) {f : α → F}
    (hc : ∀ i, Integrable f (μ i)) (ho : Integrable f ν) :
    Integrable f ρ ∧ ∫ x, f x ∂ρ = (∑ i, ∫ x, f x ∂μ i) + ∫ x, f x ∂ν := by
  rw [Measure.sum_fintype] at h
  subst h
  have hs : Integrable f (∑ i, μ i) := integrable_finsetSum_measure.2 fun i _ => hc i
  refine ⟨hs.add_measure ho, ?_⟩
  rw [integral_add_measure hs ho, integral_finsetSum_measure fun i _ => hc i]

/-- A sum over all labels of integrals over the quarter plane, piece by piece. -/
lemma split_intSum {H₀ : ℝ} {nc : ℕ} {cell : Fin nc → CellSpec} (h1 : E1 H₀ cell) {f : Label → Pos → ℝ}
    (hc : ∀ i, IntSum (cell i).K.set f) (ho : IntSum (outside H₀) f) :
    IntSum quadrant f ∧ ∑' ι : Label, ∫ x, f ι x ∂muA quadrant
      = (∑ i, ∑' ι : Label, ∫ x, f ι x ∂muA (cell i).K.set) + ∑' ι : Label, ∫ x, f ι x ∂muA (outside H₀) := by
  have h : ∀ ι, _ := fun ι => split_integral (muA_split h1) (fun i => (hc i).1 ι) (ho.1 ι)
  have hs : Summable fun ι : Label => ∑ i, ∫ x, f ι x ∂muA (cell i).K.set := summable_sum fun i _ => (hc i).2
  have e : (fun ι : Label => ∫ x, f ι x ∂muA quadrant)
      = fun ι => (∑ i, ∫ x, f ι x ∂muA (cell i).K.set) + ∫ x, f ι x ∂muA (outside H₀) :=
    funext fun ι => (h ι).2
  refine ⟨⟨fun ι => (h ι).1, ?_⟩, ?_⟩
  · rw [e]; exact hs.add ho.2
  · rw [e, hs.tsum_add ho.2, Summable.tsum_finsetSum fun i _ => (hc i).2]

/-! ## The holds vanish outside -/

lemma holdDens_out {G : Globals} {H₀ : ℝ} {nc : ℕ} {cell : Fin nc → CellSpec} (h4 : E4 G H₀ cell) (U : Fld)
    (ι : Label) : holdDens G U ι =ᵐ[muA (outside H₀)] 0 := by
  have hg : ∀ᵐ x ∂muA (outside H₀), ∀ c, hat (G.g c) ι x = 0 := by
    rw [ae_all_iff]
    intro c
    have h : ∀ᵐ p ∂(muA (outside H₀)).prod angVol, G.g c p = 0 := h4.g_out c
    filter_upwards [Measure.ae_ae_of_ae_prod h] with x hx
    rw [hat_eq_integral]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hx] with θ hθ
    simp [hθ]
  have hΞ : ∀ᵐ x ∂muA (outside H₀), ∀ c, G.Ξ c ι x = 0 := by
    rw [ae_all_iff]
    exact fun c => h4.Ξ_out c ι
  filter_upwards [hg, hΞ] with x a b
  simp [holdDens, a, b]

end

end Common.ExteriorForm.SumCells

namespace Common.ExteriorForm

open MeasureTheory Set
open Common.CellForm Common.CellForm.Pars SumCells

/-- **Step 1, conclusion (a).** `𝓕 = Σ_K J_K + 𝓠_Ω(U)`, with the sums and integrals of `𝓠` and
of the holds existing; the rows are the same on both sides. -/
theorem sum_of_cells : sum_of_cells_statement := by
  intro G H₀ nc cell U P D h1 hU _ h3 h4 h5 hsqr
  have hH := h1.H₀_pos
  -- the outside
  have hQo : QFinite G (outside H₀) U P := qFinite_out hH hU h3 h5
  have hz : ∀ ι : Label, ∫ x, holdDens G U ι x ∂muA (outside H₀) = 0 := fun ι =>
    integral_eq_zero_of_ae (holdDens_out h4 U ι)
  have hHo : HoldFinite G (outside H₀) U :=
    ⟨fun ι => (integrable_zero _ _ _).congr (holdDens_out h4 U ι).symm, by simp only [hz]; exact summable_zero⟩
  -- the cells
  have leA : ∀ i, muA (cell i).K.set ≤ muA quadrant := fun i => by
    rw [muA_split h1]
    exact Measure.le_add_right (Measure.le_sum (fun i => muA (cell i).K.set) i)
  have leT : ∀ i, muT (cell i).K.set ≤ muT quadrant := fun i => by
    rw [muT_split h1]
    exact Measure.le_add_right (Measure.le_sum (fun i => muT (cell i).K.set) i)
  have hQ : ∀ i, QFinite G (cell i).K.set U P := by
    intro i
    obtain ⟨B, hB⟩ := h5.inner i
    obtain ⟨C, hC⟩ := opNorm_of_entries B
    refine qFinite_of (hU.v2.mono_measure (leT i)) (hU.s2.mono_measure (leT i)) (hU.sr2.mono_measure (leT i))
      (hU.st2.mono_measure (leT i)) (hU.sz2.mono_measure (leT i)) (h3.inner i)
      (h5.meas.1.mono_measure (leT i)) (h5.meas.2.1.mono_measure (leT i)) (B := C) ?_
    filter_upwards [hB] with p hp
    exact ⟨hC _ fun a b => (hp.1 a b).1, hC _ fun a b => (hp.1 a b).2⟩
  have hHc : ∀ i, HoldFinite G (cell i).K.set U := fun i =>
    holdFinite_cell G (cell i) U (hU.s2.mono_measure (leT i)) (fun c => (hsqr i c).2) (h4.Ξ_cell i)
  -- the quarter plane
  have own := split_intSum h1 (f := ownDens G.w U) (fun i => ⟨(hQ i).own_int, (hQ i).own_sum⟩)
    ⟨hQo.own_int, hQo.own_sum⟩
  have hold := split_intSum h1 (f := holdDens G U) (fun i => ⟨(hHc i).int, (hHc i).sum⟩) ⟨hHo.int, hHo.sum⟩
  have pot := split_integral (muT_split h1) (fun i => (hQ i).pot_int) hQo.pot_int
  have potre := split_integral (muT_split h1) (fun i => ((hQ i).pot_int).re) (hQo.pot_int).re
  have hQq : QFinite G quadrant U P := ⟨own.1.1, own.1.2, pot.1⟩
  have hHq : HoldFinite G quadrant U := ⟨hold.1.1, hold.1.2⟩
  refine ⟨⟨hQq, hHq⟩, fun i => ⟨hQ i, hHc i⟩, hQo, ?_⟩
  have eQ : Qform G quadrant U P = (∑ i, Qform G (cell i).K.set U P) + Qform G (outside H₀) U P := by
    have p : Ptr P quadrant U.pair U.pair
        = (∑ i, Ptr P (cell i).K.set U.pair U.pair) + Ptr P (outside H₀) U.pair U.pair := potre.2
    unfold Qform
    rw [own.2, p, Finset.sum_add_distrib]
    ring
  have eH : Holds G quadrant U = ∑ i, Holds G (cell i).K.set U := by
    have e0 : ∑' ι : Label, ∫ x, holdDens G U ι x ∂muA (outside H₀) = 0 := by
      simp only [hz]; exact tsum_zero
    unfold Holds
    rw [hold.2, e0, add_zero]
  unfold bigF JK
  rw [eQ, eH, Finset.sum_add_distrib, Finset.sum_add_distrib]
  ring

end Common.ExteriorForm

#print axioms Common.ExteriorForm.sum_of_cells
