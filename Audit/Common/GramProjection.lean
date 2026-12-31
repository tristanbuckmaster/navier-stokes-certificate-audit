import Mathlib

/-!
# The Gram step: `f* G^-1 f` is at most the square of the norm of a projection

`gram_le_projection` (`defect/projected_stage.md`), and the same step for integrals with a weight.
-/

open Polynomial Finset MeasureTheory Set
open scoped ComplexConjugate Matrix InnerProductSpace

namespace Common.GramProjection

/-! ## The Gram step on a Hilbert space -/

/-- **DF7.** `psi_c` in the closed subspace `U`, their Gram matrix `G` invertible, `f_c = <psi_c, H>`. Then
`f* G^-1 f` is real, `>= 0` and at most `|P H|^2`. -/
theorem gram_le_projection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (U : Submodule ℂ E) [U.HasOrthogonalProjection] (ψ : ι → E) (hψ : ∀ c, ψ c ∈ U) (H : E)
    (G : Matrix ι ι ℂ) (hG : ∀ c d, G c d = ⟪ψ c, ψ d⟫_ℂ) (inv : IsUnit G.det)
    (f : ι → ℂ) (hf : ∀ c, f c = ⟪ψ c, H⟫_ℂ) :
    (star f ⬝ᵥ (G⁻¹ *ᵥ f)).im = 0 ∧ 0 ≤ (star f ⬝ᵥ (G⁻¹ *ᵥ f)).re ∧
      (star f ⬝ᵥ (G⁻¹ *ᵥ f)).re ≤ ‖U.starProjection H‖ ^ 2 := by
  set a := G⁻¹ *ᵥ f with ha
  set v := ∑ c, a c • ψ c with hv
  have Ga : G *ᵥ a = f := by
    rw [ha, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G inv, Matrix.one_mulVec]
  have proj : ∀ c, ⟪ψ c, U.starProjection H⟫_ℂ = f c := fun c => by
    rw [← U.inner_starProjection_left_eq_right, U.starProjection_eq_self_iff.2 (hψ c), hf]
  have vP : ⟪v, U.starProjection H⟫_ℂ = star a ⬝ᵥ f := by
    simp only [hv, sum_inner, inner_smul_left, proj, dotProduct, Pi.star_apply, RCLike.star_def]
  have vv : ⟪v, v⟫_ℂ = star a ⬝ᵥ f := by
    rw [← Ga]
    simp only [hv, sum_inner, inner_sum, inner_smul_left, inner_smul_right, dotProduct, Matrix.mulVec,
      Pi.star_apply, RCLike.star_def, hG, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    ring
  have q : star a ⬝ᵥ f = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [← vv, inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have flip : star f ⬝ᵥ a = conj (star a ⬝ᵥ f) := by
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, map_sum, map_mul, Complex.conj_conj, mul_comm]
  rw [flip, q, Complex.conj_ofReal]
  refine ⟨Complex.ofReal_im _, ?_, ?_⟩
  · rw [Complex.ofReal_re]; positivity
  rw [Complex.ofReal_re]
  have cs := norm_inner_le_norm (𝕜 := ℂ) v (U.starProjection H)
  rw [vP, q, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at cs
  have le : ‖v‖ ≤ ‖U.starProjection H‖ := by
    rcases (norm_nonneg v).eq_or_lt with h | h
    · rw [← h]; exact norm_nonneg _
    · rw [pow_two] at cs; exact le_of_mul_le_mul_left cs h
  exact pow_le_pow_left₀ (norm_nonneg _) le 2

/-- The hypotheses of `gram_le_projection` can hold together: one vector 1 in `ℂ`. -/
example : (star (fun _ : Fin 1 => (1 : ℂ)) ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℂ)⁻¹ *ᵥ fun _ => 1)).re
    ≤ ‖(⊤ : Submodule ℂ ℂ).starProjection 1‖ ^ 2 :=
  (gram_le_projection ⊤ (fun _ : Fin 1 => (1 : ℂ)) (fun _ => trivial) 1 1
    (fun c d => by rw [Subsingleton.elim c d]; simp) (by simp) _ (fun _ => by simp)).2.2

/-! ## The same for integrals with a weight -/

section Weighted

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {ι : Type*} [Fintype ι] {ρ : α → ℝ} {τ : ι → α → ℂ}
  {g : α → ℂ}

/-- `∫ ρ |g - Σ c τ|² = ∫ ρ |g|² - 2 Re c* β + Re c* A c`. -/
lemma weighted_expand (c : ι → ℂ) (hg : Integrable (fun x => ρ x * ‖g x‖ ^ 2) μ)
    (hb : ∀ i, Integrable (fun x => (ρ x : ℂ) * (conj (τ i x) * g x)) μ)
    (hA : ∀ i j, Integrable (fun x => (ρ x : ℂ) * (conj (τ i x) * τ j x)) μ) :
    ∫ x, ρ x * ‖g x - ∑ i, c i * τ i x‖ ^ 2 ∂μ = (∫ x, ρ x * ‖g x‖ ^ 2 ∂μ)
      - 2 * (∑ i, conj (c i) * ∫ x, (ρ x : ℂ) * (conj (τ i x) * g x) ∂μ).re
      + (∑ i, ∑ j, conj (c i) * c j * ∫ x, (ρ x : ℂ) * (conj (τ i x) * τ j x) ∂μ).re := by
  set B : α → ℂ := fun x => ∑ i, conj (c i) * ((ρ x : ℂ) * (conj (τ i x) * g x)) with hBd
  set D : α → ℂ := fun x => ∑ i, ∑ j, conj (c i) * c j * ((ρ x : ℂ) * (conj (τ i x) * τ j x)) with hDd
  have iB : Integrable B μ := integrable_finsetSum _ fun i _ => (hb i).const_mul _
  have iD : Integrable D μ :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hA i j).const_mul _
  have eB : ∫ x, B x ∂μ = ∑ i, conj (c i) * ∫ x, (ρ x : ℂ) * (conj (τ i x) * g x) ∂μ := by
    rw [hBd, integral_finsetSum _ fun i _ => (hb i).const_mul _]
    exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  have eD : ∫ x, D x ∂μ = ∑ i, ∑ j, conj (c i) * c j * ∫ x, (ρ x : ℂ) * (conj (τ i x) * τ j x) ∂μ := by
    rw [hDd, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hA i j).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (hA i j).const_mul _]
    exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  have point : ∀ x, ρ x * ‖g x - ∑ i, c i * τ i x‖ ^ 2 = ρ x * ‖g x‖ ^ 2 - 2 * (B x).re + (D x).re := by
    intro x
    set v := ∑ i, c i * τ i x with hv
    have e1 : B x = (ρ x : ℂ) * (conj v * g x) := by
      simp only [hBd, hv, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have e2 : D x = (ρ x : ℂ) * (conj v * v) := by
      rw [hDd]
      dsimp only
      rw [hv, map_sum, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul]; ring
    rw [e1, e2, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    have n : ‖g x - v‖ ^ 2 = ‖g x‖ ^ 2 - 2 * (conj v * g x).re + (conj v * v).re := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.conj_re, Complex.conj_im]
      ring
    rw [n]; ring
  have rB : Integrable (fun x => (B x).re) μ := iB.re
  have rD : Integrable (fun x => (D x).re) μ := iD.re
  have rB2 : Integrable (fun x => 2 * (B x).re) μ := rB.const_mul 2
  rw [integral_congr_ae (Filter.Eventually.of_forall point),
    integral_add (by exact hg.sub rB2) rD, integral_sub hg rB2, integral_const_mul, ← eB, ← eD]
  have r : ∀ {F : α → ℂ}, Integrable F μ → ∫ x, (F x).re ∂μ = (∫ x, F x ∂μ).re := fun h => integral_re h
  rw [r iB, r iD]

variable (ρ0 : ∀ᵐ x ∂μ, 0 ≤ ρ x) (hg : Integrable (fun x => ρ x * ‖g x‖ ^ 2) μ)
  (hb : ∀ i, Integrable (fun x => (ρ x : ℂ) * (conj (τ i x) * g x)) μ)
  (hA : ∀ i j, Integrable (fun x => (ρ x : ℂ) * (conj (τ i x) * τ j x)) μ)
include ρ0 hg hb hA

/-- The "Tool" of `_scalar_forms`: `β* A⁻¹ β ≤ ∫ ρ |g|²`. -/
theorem weighted_gram [DecidableEq ι] (A : Matrix ι ι ℂ) (β : ι → ℂ)
    (hAe : ∀ i j, A i j = ∫ x, (ρ x : ℂ) * (conj (τ i x) * τ j x) ∂μ)
    (hβ : ∀ i, β i = ∫ x, (ρ x : ℂ) * (conj (τ i x) * g x) ∂μ) (inv : IsUnit A.det) :
    (star β ⬝ᵥ (A⁻¹ *ᵥ β)).re ≤ ∫ x, ρ x * ‖g x‖ ^ 2 ∂μ := by
  set c := A⁻¹ *ᵥ β with hc
  have Ac : A *ᵥ c = β := by
    rw [hc, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A inv, Matrix.one_mulVec]
  have nn : 0 ≤ ∫ x, ρ x * ‖g x - ∑ i, c i * τ i x‖ ^ 2 ∂μ :=
    integral_nonneg_of_ae (ρ0.mono fun x h => mul_nonneg h (sq_nonneg _))
  rw [weighted_expand c hg hb hA] at nn
  have e1 : ∑ i, conj (c i) * ∫ x, (ρ x : ℂ) * (conj (τ i x) * g x) ∂μ = star c ⬝ᵥ β :=
    Finset.sum_congr rfl fun i _ => by rw [← hβ]; rfl
  have e2 : ∑ i, ∑ j, conj (c i) * c j * ∫ x, (ρ x : ℂ) * (conj (τ i x) * τ j x) ∂μ = star c ⬝ᵥ β := by
    conv_rhs => rw [← Ac]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply, RCLike.star_def]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [← hAe]; ring
  rw [e1, e2] at nn
  have flip : star β ⬝ᵥ c = conj (star c ⬝ᵥ β) := by
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, map_sum, map_mul, Complex.conj_conj, mul_comm]
  rw [flip, Complex.conj_re]
  linarith

/-- Orthogonal test functions: `A = diag d`, `β_i = d_i c_i`. Then `Σ d |c|² ≤ ∫ ρ |g|²`. -/
theorem weighted_diag [DecidableEq ι] (d : ι → ℝ) (c : ι → ℂ)
    (hAe : ∀ i j, ∫ x, (ρ x : ℂ) * (conj (τ i x) * τ j x) ∂μ = if i = j then (d i : ℂ) else 0)
    (hβ : ∀ i, ∫ x, (ρ x : ℂ) * (conj (τ i x) * g x) ∂μ = (d i : ℂ) * c i) :
    ∑ i, d i * ‖c i‖ ^ 2 ≤ ∫ x, ρ x * ‖g x‖ ^ 2 ∂μ := by
  have nn : 0 ≤ ∫ x, ρ x * ‖g x - ∑ i, c i * τ i x‖ ^ 2 ∂μ :=
    integral_nonneg_of_ae (ρ0.mono fun x h => mul_nonneg h (sq_nonneg _))
  rw [weighted_expand c hg hb hA] at nn
  have term : ∀ i, conj (c i) * ((d i : ℂ) * c i) = ((d i * ‖c i‖ ^ 2 : ℝ) : ℂ) := fun i => by
    rw [mul_left_comm, Complex.conj_mul']; push_cast; ring
  have e1 : ∑ i, conj (c i) * ∫ x, (ρ x : ℂ) * (conj (τ i x) * g x) ∂μ = ((∑ i, d i * ‖c i‖ ^ 2 : ℝ) : ℂ) := by
    push_cast [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hβ, term]; push_cast; ring
  have e2 : ∑ i, ∑ j, conj (c i) * c j * ∫ x, (ρ x : ℂ) * (conj (τ i x) * τ j x) ∂μ
      = ((∑ i, d i * ‖c i‖ ^ 2 : ℝ) : ℂ) := by
    push_cast [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hAe, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have := term i
    push_cast at this
    rw [← this]; ring
  rw [e1, e2, Complex.ofReal_re] at nn
  linarith

end Weighted

end Common.GramProjection

#print axioms Common.GramProjection.gram_le_projection
#print axioms Common.GramProjection.weighted_gram
#print axioms Common.GramProjection.weighted_diag
