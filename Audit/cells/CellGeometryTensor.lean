import Audit.cells.CellGeometryBasis

/-!
# `CellGeometry._scalar_forms`: forms, Kronecker products and Bessel on the rectangle
-/

open NSOrbit NSOrbit.KitFloat Common arith.backends arith.kernels.balls
open Polynomial (C derivative)
open MeasureTheory
open scoped Matrix Polynomial ComplexConjugate ComplexOrder

namespace cells.cell_geometry

/-! ### Real matrices as complex ones -/

lemma cx_apply {m n : ℕ} (x : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) : cx x i j = (x i j : ℂ) := rfl

lemma cx_mul {m n p : ℕ} (x : Matrix (Fin m) (Fin n) ℝ) (y : Matrix (Fin n) (Fin p) ℝ) :
    cx (x * y) = cx x * cx y := by
  ext i j
  simp [cx, Matrix.mul_apply]

lemma cx_add {m n : ℕ} (x y : Matrix (Fin m) (Fin n) ℝ) : cx (x + y) = cx x + cx y := by
  ext i j
  simp [cx]

lemma cx_transpose {m n : ℕ} (x : Matrix (Fin m) (Fin n) ℝ) : cx xᵀ = (cx x)ᴴ := by
  ext i j
  simp [cx]

lemma cx_one (n : ℕ) : cx (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  unfold cx
  exact Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one

/-- A real matrix that is `>= 0` is `>= 0` as a complex one. -/
lemma cx_posSemidef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (h : A.PosSemidef) : (cx A).PosSemidef := by
  have herm : (cx A).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [← cx_transpose, ← Matrix.conjTranspose_eq_transpose_of_trivial, h.1.eq]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg herm fun x => ?_
  refine Complex.nonneg_iff.2 ⟨?_, (herm.im_star_dotProduct_mulVec_self x).symm⟩
  have re : (star x ⬝ᵥ (cx A *ᵥ x)).re =
      (fun i => (x i).re) ⬝ᵥ (A *ᵥ fun i => (x i).re) + (fun i => (x i).im) ⬝ᵥ (A *ᵥ fun i => (x i).im) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Complex.re_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [cx, Complex.mul_re, Complex.mul_im]
  change 0 ≤ (star x ⬝ᵥ (cx A *ᵥ x)).re
  rw [re]
  have a := h.dotProduct_mulVec_nonneg fun i => (x i).re
  have b := h.dotProduct_mulVec_nonneg fun i => (x i).im
  simp only [star_trivial] at a b
  exact add_nonneg a b

/-! ### Forms -/

lemma qf_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :
    Cells.qf (A + B) x = Cells.qf A x + Cells.qf B x := by
  simp [Cells.qf, Matrix.add_mulVec, dotProduct_add]

lemma qf_sum {n : ℕ} {ι : Type} (s : Finset ι) (A : ι → Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :
    Cells.qf (∑ i ∈ s, A i) x = ∑ i ∈ s, Cells.qf (A i) x := by
  simp [Cells.qf, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]

lemma qf_pull {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℂ) (W : Matrix (Fin m) (Fin m) ℂ) (x : Fin n → ℂ) :
    Cells.qf (Bᴴ * W * B) x = Cells.qf W (B *ᵥ x) := by
  unfold Cells.qf
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec]

lemma qf_neg_vec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) : Cells.qf A (-x) = Cells.qf A x := by
  unfold Cells.qf
  rw [Matrix.mulVec_neg, star_neg, neg_dotProduct_neg]

lemma re_star_swap {n : ℕ} (a v : Fin n → ℂ) : (star a ⬝ᵥ v).re = (star v ⬝ᵥ a).re := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Complex.mul_re]
  ring

/-! ### Kronecker products -/

lemma kronE_mul {m n o p q s : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin p) (Fin q) ℝ)
    (D : Matrix (Fin n) (Fin o) ℝ) (E : Matrix (Fin q) (Fin s) ℝ) :
    kronE A B * kronE D E = kronE (A * D) (B * E) := by
  ext I J
  simp only [Matrix.mul_apply, kronE]
  rw [sum_fpe, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Equiv.symm_apply_apply]
  ring

lemma kronE_one (m n : ℕ) : kronE (1 : Matrix (Fin m) (Fin m) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  ext I J
  unfold kronE
  by_cases h : I = J
  · subst h
    simp
  · rw [Matrix.one_apply_ne h]
    have : (finProdFinEquiv.symm I).1 ≠ (finProdFinEquiv.symm J).1 ∨
        (finProdFinEquiv.symm I).2 ≠ (finProdFinEquiv.symm J).2 := by
      by_contra c
      push_neg at c
      exact h (finProdFinEquiv.symm.injective (Prod.ext c.1 c.2))
    rcases this with t | t <;> simp [Matrix.one_apply_ne t]

lemma kronE_mulVec {m n p q : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin p) (Fin q) ℝ)
    (x : Fin (n * q) → ℂ) (i : Fin m) (l : Fin p) :
    (cx (kronE A B) *ᵥ x) (finProdFinEquiv (i, l)) =
      ∑ j, ∑ t, (A i j : ℂ) * (B l t : ℂ) * x (finProdFinEquiv (j, t)) := by
  unfold Matrix.mulVec dotProduct
  rw [sum_fpe]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => ?_
  change ((kronE A B (finProdFinEquiv (i, l)) (finProdFinEquiv (j, t)) : ℝ) : ℂ) * x (finProdFinEquiv (j, t)) = _
  simp only [kronE, Equiv.symm_apply_apply, Complex.ofReal_mul]

/-- `(A ⊗ 1) x` on the pair `(i, l)`. -/
lemma kronE_one_mulVec {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin (n * p) → ℂ) (i : Fin m)
    (l : Fin p) : (cx (kronE A (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ x) (finProdFinEquiv (i, l)) =
      ∑ j, (A i j : ℂ) * x (finProdFinEquiv (j, l)) := by
  rw [kronE_mulVec]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single l]
  · simp
  · intro t _ ht
    rw [Matrix.one_apply_ne (Ne.symm ht), Complex.ofReal_zero, mul_zero, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

lemma kronE_oneL_mulVec {m p q : ℕ} (B : Matrix (Fin p) (Fin q) ℝ) (x : Fin (m * q) → ℂ) (i : Fin m)
    (l : Fin p) : (cx (kronE (1 : Matrix (Fin m) (Fin m) ℝ) B) *ᵥ x) (finProdFinEquiv (i, l)) =
      ∑ t, (B l t : ℂ) * x (finProdFinEquiv (i, t)) := by
  rw [kronE_mulVec, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [Matrix.one_apply_ne (Ne.symm hj), Complex.ofReal_zero, zero_mul, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

/-! ### Bessel's inequality -/

/-- If `Gram a = v` with `v i = ∫ φ_i G`, then `Re a* v <= ∫ |G|^2`. -/
lemma bessel {α : Type*} [MeasurableSpace α] {μ : Measure α} {ι : Type*} [Fintype ι] (G : α → ℂ)
    (hG : MemLp G 2 μ) (φ : ι → α → ℝ) (hφ : ∀ i, MemLp (fun p => (φ i p : ℂ)) 2 μ) (a v : ι → ℂ)
    (hv : ∀ i, v i = ∫ p, (φ i p : ℂ) * G p ∂μ)
    (gr : ∀ i, ∑ j, ((∫ p, φ i p * φ j p ∂μ : ℝ) : ℂ) * a j = v i) :
    (∑ i, conj (a i) * v i).re ≤ ∫ p, ‖G p‖ ^ 2 ∂μ := by
  set h : α → ℂ := fun p => ∑ i, a i * (φ i p : ℂ) with hh
  set h' : α → ℂ := fun p => ∑ i, conj (a i) * (φ i p : ℂ) with hh'
  have conj_h : ∀ p, conj (h p) = h' p := fun p => by
    simp only [hh, hh', map_sum, map_mul, Complex.conj_ofReal]
  have mh : MemLp h 2 μ := memLp_finsetSum _ fun i _ => (hφ i).const_mul _
  have mh' : MemLp h' 2 μ := memLp_finsetSum _ fun i _ => (hφ i).const_mul _
  have iG : Integrable (fun p => ‖G p‖ ^ 2) μ := (memLp_two_iff_integrable_sq_norm hG.1).1 hG
  have ih : Integrable (fun p => ‖h p‖ ^ 2) μ := (memLp_two_iff_integrable_sq_norm mh.1).1 mh
  have ic : Integrable (fun p => h' p * G p) μ := mh'.integrable_mul hG
  have icc : Integrable (fun p => h' p * h p) μ := mh'.integrable_mul mh
  have iφG : ∀ i, Integrable (fun p => (φ i p : ℂ) * G p) μ := fun i => (hφ i).integrable_mul hG
  have iφφ : ∀ i j, Integrable (fun p => (φ i p : ℂ) * (φ j p : ℂ)) μ := fun i j =>
    (hφ i).integrable_mul (hφ j)
  -- `∫ h' G = a* v`
  have e1 : ∫ p, h' p * G p ∂μ = ∑ i, conj (a i) * v i := by
    have : ∀ p, h' p * G p = ∑ i, conj (a i) * ((φ i p : ℂ) * G p) := fun p => by
      simp only [hh', Finset.sum_mul, mul_assoc]
    simp_rw [this]
    rw [integral_finsetSum _ fun i _ => (iφG i).const_mul _]
    exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul, hv]
  -- `∫ h' h = a* v`
  have e2 : ∫ p, h' p * h p ∂μ = ∑ i, conj (a i) * v i := by
    have : ∀ p, h' p * h p = ∑ i, ∑ j, (conj (a i) * a j) * ((φ i p : ℂ) * (φ j p : ℂ)) := fun p => by
      simp only [hh, hh', Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp_rw [this]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (iφφ i j).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (iφφ i j).const_mul _, ← gr i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : ∫ p, (φ i p : ℂ) * (φ j p : ℂ) ∂μ = ((∫ p, φ i p * φ j p ∂μ : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      exact integral_congr_ae (ae_of_all _ fun p => (Complex.ofReal_mul _ _).symm)
    rw [integral_const_mul, e]
    ring
  have re1 : ∫ p, (h' p * G p).re ∂μ = (∑ i, conj (a i) * v i).re := by
    rw [← e1]
    exact integral_re ic
  have sqh : ∫ p, ‖h p‖ ^ 2 ∂μ = (∑ i, conj (a i) * v i).re := by
    rw [← e2]
    refine Eq.trans ?_ (integral_re icc)
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    show ‖h p‖ ^ 2 = (h' p * h p).re
    rw [← conj_h, Complex.conj_mul']
    norm_cast
  have pointwise : ∀ p, ‖G p - h p‖ ^ 2 = ‖G p‖ ^ 2 - 2 * (h' p * G p).re + ‖h p‖ ^ 2 := by
    intro p
    rw [← conj_h]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    ring
  have nn : 0 ≤ ∫ p, ‖G p - h p‖ ^ 2 ∂μ := integral_nonneg fun p => sq_nonneg _
  have ire : Integrable (fun p => 2 * (h' p * G p).re) μ := (ic.re).const_mul 2
  have i1 : Integrable (fun p => ‖G p‖ ^ 2 - 2 * (h' p * G p).re) μ := iG.sub ire
  simp_rw [pointwise] at nn
  rw [integral_add i1 ih, integral_sub iG ire, integral_const_mul, re1, sqh] at nn
  linarith

/-! ### The rectangle -/

/-- The measure of an interval. -/
noncomputable abbrev mu1 (a b : ℝ) : Measure ℝ := volume.restrict (Set.Icc a b)

/-- `dr dz` on the cell. -/
noncomputable abbrev mu2 (r1 r2 z1 z2 : ℝ) : Measure (ℝ × ℝ) := (mu1 r1 r2).prod (mu1 z1 z2)

lemma int_mu1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ} (h : a ≤ b) (f : ℝ → E) :
    ∫ x, f x ∂mu1 a b = ∫ x in a..b, f x := by
  rw [intervalIntegral.integral_of_le h, integral_Icc_eq_integral_Ioc]

lemma integrable_rect {E : Type*} [NormedAddCommGroup E] {r1 r2 z1 z2 : ℝ} {F : ℝ × ℝ → E}
    (hF : Continuous F) : Integrable F (mu2 r1 r2 z1 z2) := by
  unfold mu2 mu1
  rw [Measure.prod_restrict]
  exact hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

lemma memLp_rect {r1 r2 z1 z2 : ℝ} {F : ℝ × ℝ → ℂ} (hF : Continuous F) : MemLp F 2 (mu2 r1 r2 z1 z2) :=
  (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).2 (integrable_rect (hF.norm.pow 2))

lemma ae_rect (r1 r2 z1 z2 : ℝ) :
    ∀ᵐ p ∂mu2 r1 r2 z1 z2, p.1 ∈ Set.Icc r1 r2 ∧ p.2 ∈ Set.Icc z1 z2 := by
  unfold mu2 mu1
  rw [Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)

/-- Product test functions `α_i(r) γ_l(z)`: the Gram matrix is a Kronecker product. -/
lemma tensor_bessel {r1 r2 z1 z2 : ℝ} {m n : ℕ} (α : Fin m → ℝ → ℝ) (γ : Fin n → ℝ → ℝ)
    (cα : ∀ i, Continuous (α i)) (cγ : ∀ l, Continuous (γ l)) (G : ℝ × ℝ → ℂ)
    (hG : MemLp G 2 (mu2 r1 r2 z1 z2)) (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, A i j = ∫ x, α i x * α j x ∂mu1 r1 r2) (hB : ∀ i j, B i j = ∫ y, γ i y * γ j y ∂mu1 z1 z2)
    (a v : Fin (m * n) → ℂ)
    (hv : ∀ i l, v (finProdFinEquiv (i, l)) = ∫ p, ((α i p.1 * γ l p.2 : ℝ) : ℂ) * G p ∂mu2 r1 r2 z1 z2)
    (gr : cx (kronE A B) *ᵥ a = v) :
    (star a ⬝ᵥ v).re ≤ ∫ p, ‖G p‖ ^ 2 ∂mu2 r1 r2 z1 z2 := by
  set φ : Fin (m * n) → ℝ × ℝ → ℝ := fun k p =>
    α (finProdFinEquiv.symm k).1 p.1 * γ (finProdFinEquiv.symm k).2 p.2 with hφ
  have mφ : ∀ k, MemLp (fun p => (φ k p : ℂ)) 2 (mu2 r1 r2 z1 z2) := fun k => by
    refine memLp_rect (Complex.continuous_ofReal.comp ?_)
    exact ((cα _).comp continuous_fst).mul ((cγ _).comp continuous_snd)
  have entry : ∀ k k', ∫ p, φ k p * φ k' p ∂mu2 r1 r2 z1 z2 = kronE A B k k' := by
    intro k k'
    have e : ∫ p, φ k p * φ k' p ∂mu2 r1 r2 z1 z2 =
        (∫ x, α (finProdFinEquiv.symm k).1 x * α (finProdFinEquiv.symm k').1 x ∂mu1 r1 r2) *
        ∫ y, γ (finProdFinEquiv.symm k).2 y * γ (finProdFinEquiv.symm k').2 y ∂mu1 z1 z2 := by
      rw [← integral_prod_mul]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      simp only [hφ]
      ring
    rw [e, ← hA, ← hB]
    rfl
  refine bessel G hG φ mφ a v (fun k => ?_) fun k => ?_
  · have := hv (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
    rwa [Prod.mk.eta, Equiv.apply_symm_apply] at this
  · rw [← gr]
    unfold Matrix.mulVec dotProduct
    exact Finset.sum_congr rfl fun k' _ => by rw [entry]; rfl

/-! ### Moments -/

/-- `∫∫ P(r) Q(z) f(r, z) dr dz`. -/
noncomputable def mom (r1 r2 z1 z2 : ℝ) (P Q : ℝ[X]) (f : ℝ × ℝ → ℂ) : ℂ :=
  ∫ p, ((P.eval p.1 * Q.eval p.2 : ℝ) : ℂ) * f p ∂mu2 r1 r2 z1 z2

/-- `∫∫ w1(r) w2(z) |F|^2 dr dz`. -/
noncomputable def en (r1 r2 z1 z2 : ℝ) (w1 w2 : ℝ[X]) (F : ℝ × ℝ → ℂ) : ℝ :=
  ∫ p, w1.eval p.1 * w2.eval p.2 * ‖F p‖ ^ 2 ∂mu2 r1 r2 z1 z2

lemma cont_poly2 (P Q : ℝ[X]) : Continuous fun p : ℝ × ℝ => ((P.eval p.1 * Q.eval p.2 : ℝ) : ℂ) :=
  Complex.continuous_ofReal.comp
    ((P.continuous.comp continuous_fst).mul (Q.continuous.comp continuous_snd))

lemma mom_int {r1 r2 z1 z2 : ℝ} (P Q : ℝ[X]) {f : ℝ × ℝ → ℂ} (hf : MemLp f 2 (mu2 r1 r2 z1 z2)) :
    Integrable (fun p => ((P.eval p.1 * Q.eval p.2 : ℝ) : ℂ) * f p) (mu2 r1 r2 z1 z2) :=
  (memLp_rect (cont_poly2 P Q)).integrable_mul hf

lemma mom_sum_left {r1 r2 z1 z2 : ℝ} {ι : Type} (s : Finset ι) (c : ι → ℝ) (P : ι → ℝ[X]) (Q : ℝ[X])
    {f : ℝ × ℝ → ℂ} (hf : MemLp f 2 (mu2 r1 r2 z1 z2)) :
    mom r1 r2 z1 z2 (∑ i ∈ s, c i • P i) Q f = ∑ i ∈ s, (c i : ℂ) * mom r1 r2 z1 z2 (P i) Q f := by
  unfold mom
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ fun i _ => (mom_int (P i) Q hf).const_mul _]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul, Finset.sum_mul,
    Complex.ofReal_sum, Complex.ofReal_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma mom_sum_right {r1 r2 z1 z2 : ℝ} {ι : Type} (s : Finset ι) (c : ι → ℝ) (P : ℝ[X]) (Q : ι → ℝ[X])
    {f : ℝ × ℝ → ℂ} (hf : MemLp f 2 (mu2 r1 r2 z1 z2)) :
    mom r1 r2 z1 z2 P (∑ i ∈ s, c i • Q i) f = ∑ i ∈ s, (c i : ℂ) * mom r1 r2 z1 z2 P (Q i) f := by
  unfold mom
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ fun i _ => (mom_int P (Q i) hf).const_mul _]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul, Finset.mul_sum, Finset.sum_mul,
    Complex.ofReal_sum, Complex.ofReal_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma mom_neg_left {r1 r2 z1 z2 : ℝ} (P Q : ℝ[X]) (f : ℝ × ℝ → ℂ) :
    mom r1 r2 z1 z2 (-P) Q f = -mom r1 r2 z1 z2 P Q f := by
  unfold mom
  rw [← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [Polynomial.eval_neg, neg_mul, Complex.ofReal_neg]

lemma mom_neg_right {r1 r2 z1 z2 : ℝ} (P Q : ℝ[X]) (f : ℝ × ℝ → ℂ) :
    mom r1 r2 z1 z2 P (-Q) f = -mom r1 r2 z1 z2 P Q f := by
  unfold mom
  rw [← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [Polynomial.eval_neg, mul_neg, Complex.ofReal_neg, neg_mul]

/-- Integration by parts in `r`. -/
lemma mom_ibp_r {r1 r2 z1 z2 : ℝ} (hr : r1 ≤ r2) (P Q : ℝ[X]) {f fr : ℝ × ℝ → ℂ} (cf : Continuous f)
    (cfr : Continuous fr) (df : ∀ x y, HasDerivAt (fun s => f (s, y)) (fr (x, y)) x) :
    mom r1 r2 z1 z2 P Q fr =
      (∫ y, ((Q.eval y : ℝ) : ℂ) * (((P.eval r2 : ℝ) : ℂ) * f (r2, y) - ((P.eval r1 : ℝ) : ℂ) * f (r1, y))
        ∂mu1 z1 z2) - mom r1 r2 z1 z2 (derivative P) Q f := by
  have i1 : Integrable (fun p => ((P.eval p.1 * Q.eval p.2 : ℝ) : ℂ) * fr p) (mu2 r1 r2 z1 z2) :=
    integrable_rect ((cont_poly2 P Q).mul cfr)
  have i2 : Integrable (fun p => (((derivative P).eval p.1 * Q.eval p.2 : ℝ) : ℂ) * f p)
      (mu2 r1 r2 z1 z2) := integrable_rect ((cont_poly2 _ Q).mul cf)
  have cy : ∀ t : ℝ, Continuous fun y : ℝ => f (t, y) := fun t => cf.comp (continuous_const.prodMk continuous_id)
  have i3 : Integrable (fun y => ((Q.eval y : ℝ) : ℂ) * (((P.eval r2 : ℝ) : ℂ) * f (r2, y) -
      ((P.eval r1 : ℝ) : ℂ) * f (r1, y))) (mu1 z1 z2) :=
    Continuous.integrableOn_Icc ((Complex.continuous_ofReal.comp Q.continuous).mul
      ((continuous_const.mul (cy r2)).sub (continuous_const.mul (cy r1))))
  unfold mom
  rw [integral_prod_symm _ i1, integral_prod_symm _ i2, ← integral_sub i3 i2.integral_prod_right]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [int_mu1 hr, int_mu1 hr]
  have cx1 : Continuous fun x : ℝ => fr (x, y) := cfr.comp (continuous_id.prodMk continuous_const)
  have ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := r1) (b := r2)
    (u := fun x => ((P.eval x : ℝ) : ℂ)) (v := fun x => f (x, y))
    (u' := fun x => (((derivative P).eval x : ℝ) : ℂ)) (v' := fun x => fr (x, y))
    (fun x _ => (P.hasDerivAt x).ofReal_comp) (fun x _ => df x y)
    ((Complex.continuous_ofReal.comp (derivative P).continuous).intervalIntegrable _ _)
    (cx1.intervalIntegrable _ _)
  have e1 : (fun x => ((P.eval x * Q.eval y : ℝ) : ℂ) * fr (x, y)) =
      fun x => ((Q.eval y : ℝ) : ℂ) * (((P.eval x : ℝ) : ℂ) * fr (x, y)) := by
    funext x
    push_cast
    ring
  have e2 : (fun x => (((derivative P).eval x * Q.eval y : ℝ) : ℂ) * f (x, y)) =
      fun x => ((Q.eval y : ℝ) : ℂ) * ((((derivative P).eval x : ℝ) : ℂ) * f (x, y)) := by
    funext x
    push_cast
    ring
  rw [e1, e2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ibp]
  ring

/-- Integration by parts in `z`. -/
lemma mom_ibp_z {r1 r2 z1 z2 : ℝ} (hz : z1 ≤ z2) (P Q : ℝ[X]) {f fz : ℝ × ℝ → ℂ} (cf : Continuous f)
    (cfz : Continuous fz) (df : ∀ x y, HasDerivAt (fun s => f (x, s)) (fz (x, y)) y) :
    mom r1 r2 z1 z2 P Q fz =
      (∫ x, ((P.eval x : ℝ) : ℂ) * (((Q.eval z2 : ℝ) : ℂ) * f (x, z2) - ((Q.eval z1 : ℝ) : ℂ) * f (x, z1))
        ∂mu1 r1 r2) - mom r1 r2 z1 z2 P (derivative Q) f := by
  have i1 : Integrable (fun p => ((P.eval p.1 * Q.eval p.2 : ℝ) : ℂ) * fz p) (mu2 r1 r2 z1 z2) :=
    integrable_rect ((cont_poly2 P Q).mul cfz)
  have i2 : Integrable (fun p => ((P.eval p.1 * (derivative Q).eval p.2 : ℝ) : ℂ) * f p)
      (mu2 r1 r2 z1 z2) := integrable_rect ((cont_poly2 P _).mul cf)
  have cx' : ∀ t : ℝ, Continuous fun x : ℝ => f (x, t) := fun t => cf.comp (continuous_id.prodMk continuous_const)
  have i3 : Integrable (fun x => ((P.eval x : ℝ) : ℂ) * (((Q.eval z2 : ℝ) : ℂ) * f (x, z2) -
      ((Q.eval z1 : ℝ) : ℂ) * f (x, z1))) (mu1 r1 r2) :=
    Continuous.integrableOn_Icc ((Complex.continuous_ofReal.comp P.continuous).mul
      ((continuous_const.mul (cx' z2)).sub (continuous_const.mul (cx' z1))))
  unfold mom
  rw [integral_prod _ i1, integral_prod _ i2, ← integral_sub i3 i2.integral_prod_left]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [int_mu1 hz, int_mu1 hz]
  have cy1 : Continuous fun y : ℝ => fz (x, y) := cfz.comp (continuous_const.prodMk continuous_id)
  have ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := z1) (b := z2)
    (u := fun y => ((Q.eval y : ℝ) : ℂ)) (v := fun y => f (x, y))
    (u' := fun y => (((derivative Q).eval y : ℝ) : ℂ)) (v' := fun y => fz (x, y))
    (fun y _ => (Q.hasDerivAt y).ofReal_comp) (fun y _ => df x y)
    ((Complex.continuous_ofReal.comp (derivative Q).continuous).intervalIntegrable _ _)
    (cy1.intervalIntegrable _ _)
  have e1 : (fun y => ((P.eval x * Q.eval y : ℝ) : ℂ) * fz (x, y)) =
      fun y => ((P.eval x : ℝ) : ℂ) * (((Q.eval y : ℝ) : ℂ) * fz (x, y)) := by
    funext y
    push_cast
    ring
  have e2 : (fun y => ((P.eval x * (derivative Q).eval y : ℝ) : ℂ) * f (x, y)) =
      fun y => ((P.eval x : ℝ) : ℂ) * ((((derivative Q).eval y : ℝ) : ℂ) * f (x, y)) := by
    funext y
    push_cast
    ring
  rw [e1, e2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ibp]
  ring

/-- **Bessel's inequality with weights.** `v_il = ∫∫ w1 w2 P_i Q_l F`, and the Gram matrix is the Kronecker product of
those of the `P_i` for `w1` and of the `Q_l` for `w2`. -/
lemma tensor_weighted {r1 r2 z1 z2 : ℝ} (hr : r1 ≤ r2) (hz : z1 ≤ z2) (w1 w2 : ℝ[X])
    (n1 : ∀ x ∈ Set.Icc r1 r2, 0 ≤ w1.eval x) (n2 : ∀ y ∈ Set.Icc z1 z2, 0 ≤ w2.eval y) {m n : ℕ}
    (P : Fin m → ℝ[X]) (Q : Fin n → ℝ[X]) {F : ℝ × ℝ → ℂ} (hF : Continuous F) (a v : Fin (m * n) → ℂ)
    (hv : ∀ i l, v (finProdFinEquiv (i, l)) = mom r1 r2 z1 z2 (w1 * P i) (w2 * Q l) F)
    (gr : cx (kronE (gramI r1 r2 w1 P) (gramI z1 z2 w2 Q)) *ᵥ a = v) :
    (star a ⬝ᵥ v).re ≤ en r1 r2 z1 z2 w1 w2 F := by
  set α : Fin m → ℝ → ℝ := fun i x => Real.sqrt (w1.eval x) * (P i).eval x with hα
  set γ : Fin n → ℝ → ℝ := fun l y => Real.sqrt (w2.eval y) * (Q l).eval y with hγ
  set G : ℝ × ℝ → ℂ := fun p => ((Real.sqrt (w1.eval p.1) * Real.sqrt (w2.eval p.2) : ℝ) : ℂ) * F p with hG
  have cα : ∀ i, Continuous (α i) := fun i => (Real.continuous_sqrt.comp w1.continuous).mul (P i).continuous
  have cγ : ∀ l, Continuous (γ l) := fun l => (Real.continuous_sqrt.comp w2.continuous).mul (Q l).continuous
  have cG : Continuous G := by
    refine (Complex.continuous_ofReal.comp ?_).mul hF
    exact ((Real.continuous_sqrt.comp w1.continuous).comp continuous_fst).mul
      ((Real.continuous_sqrt.comp w2.continuous).comp continuous_snd)
  have gramOne : ∀ (s t : ℝ) (w : ℝ[X]), s ≤ t → (∀ x ∈ Set.Icc s t, 0 ≤ w.eval x) → ∀ R S : ℝ[X],
      ip s t w R S = ∫ x, (Real.sqrt (w.eval x) * R.eval x) * (Real.sqrt (w.eval x) * S.eval x) ∂mu1 s t := by
    intro s t w st nn R S
    refine Eq.trans (int_mu1 st _).symm (integral_congr_ae ?_)
    refine (ae_restrict_mem measurableSet_Icc).mono fun x hx => ?_
    have h := Real.mul_self_sqrt (nn x hx)
    simp only [Polynomial.eval_mul]
    linear_combination (-(R.eval x * S.eval x)) * h
  have energy : ∫ p, ‖G p‖ ^ 2 ∂mu2 r1 r2 z1 z2 = en r1 r2 z1 z2 w1 w2 F := by
    refine integral_congr_ae ((ae_rect r1 r2 z1 z2).mono fun p hp => ?_)
    have a1 := Real.sq_sqrt (n1 p.1 hp.1)
    have a2 := Real.sq_sqrt (n2 p.2 hp.2)
    simp only [hG]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, a1, a2]
  rw [← energy]
  refine tensor_bessel α γ cα cγ G (memLp_rect cG) _ _ (fun i j => ?_) (fun i j => ?_) a v (fun i l => ?_) gr
  · exact gramOne r1 r2 w1 hr n1 (P i) (P j)
  · exact gramOne z1 z2 w2 hz n2 (Q i) (Q j)
  · rw [hv]
    refine integral_congr_ae ((ae_rect r1 r2 z1 z2).mono fun p hp => ?_)
    have a1 := Real.mul_self_sqrt (n1 p.1 hp.1)
    have a2 := Real.mul_self_sqrt (n2 p.2 hp.2)
    have e : α i p.1 * γ l p.2 * (Real.sqrt (w1.eval p.1) * Real.sqrt (w2.eval p.2)) =
        (w1 * P i).eval p.1 * (w2 * Q l).eval p.2 := by
      simp only [hα, hγ, Polynomial.eval_mul]
      linear_combination ((P i).eval p.1 * (Q l).eval p.2 * Real.sqrt (w2.eval p.2) *
        Real.sqrt (w2.eval p.2)) * a1 + ((P i).eval p.1 * (Q l).eval p.2 * w1.eval p.1) * a2
    dsimp only
    rw [← e]
    simp only [hG]
    push_cast
    ring

/-- The same as a bound of a form: `K` is an inverse of the Gram matrix. -/
lemma tensor_qf {r1 r2 z1 z2 : ℝ} (hr : r1 ≤ r2) (hz : z1 ≤ z2) (w1 w2 : ℝ[X])
    (n1 : ∀ x ∈ Set.Icc r1 r2, 0 ≤ w1.eval x) (n2 : ∀ y ∈ Set.Icc z1 z2, 0 ≤ w2.eval y) {m n : ℕ}
    (P : Fin m → ℝ[X]) (Q : Fin n → ℝ[X]) {F : ℝ × ℝ → ℂ} (hF : Continuous F) (v : Fin (m * n) → ℂ)
    (hv : ∀ i l, v (finProdFinEquiv (i, l)) = mom r1 r2 z1 z2 (w1 * P i) (w2 * Q l) F)
    (K : Matrix (Fin (m * n)) (Fin (m * n)) ℝ)
    (inv : kronE (gramI r1 r2 w1 P) (gramI z1 z2 w2 Q) * K = 1) :
    Cells.qf (cx K) v ≤ en r1 r2 z1 z2 w1 w2 F := by
  have gr : cx (kronE (gramI r1 r2 w1 P) (gramI z1 z2 w2 Q)) *ᵥ (cx K *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, ← cx_mul, inv, cx_one, Matrix.one_mulVec]
  have h := tensor_weighted hr hz w1 w2 n1 n2 P Q hF _ v hv gr
  rw [re_star_swap] at h
  exact h

end cells.cell_geometry

#print axioms cells.cell_geometry.tensor_weighted
