import Mathlib.Analysis.Complex.Order
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic

/-!
# Facts on complex matrices, without the program

`quadratic_completion`: for positive definite `W` the largest value of `2 Re(u^H f) - u^H W u` is `f^H W⁻¹ f`.
`inverse_bound_of_line_sum`: if `B M B^H` is close to 1, then `B^H B` is close to `M⁻¹`, with a bound.
Texts and proofs come from earlier Lean work for this audit, unchanged.
-/

open scoped ComplexOrder Matrix

namespace Common

theorem quadratic_completion :
  ∀ (N : ℕ) (W : Matrix (Fin N) (Fin N) ℂ) (lf : Fin N → ℂ),
    W.PosDef →
    (∀ u : Fin N → ℂ,
      2 * (star u ⬝ᵥ lf).re - (star u ⬝ᵥ W.mulVec u).re ≤ (star lf ⬝ᵥ W⁻¹.mulVec lf).re) ∧
    (2 * (star (W⁻¹.mulVec lf) ⬝ᵥ lf).re -
        (star (W⁻¹.mulVec lf) ⬝ᵥ W.mulVec (W⁻¹.mulVec lf)).re =
      (star lf ⬝ᵥ W⁻¹.mulVec lf).re) ∧
    (∀ u : Fin N → ℂ,
      2 * (star u ⬝ᵥ lf).re - (star u ⬝ᵥ W.mulVec u).re = (star lf ⬝ᵥ W⁻¹.mulVec lf).re →
      u = W⁻¹.mulVec lf) := by
  intro N W lf hW
  have hH : W.IsHermitian := hW.isHermitian
  have hdet : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).mp hW.isUnit
  have hmul : W * W⁻¹ = 1 := Matrix.mul_nonsing_inv W hdet
  have hH_inv : (W⁻¹).IsHermitian := hH.inv
  let u0 : Fin N → ℂ := W⁻¹.mulVec lf
  have hWu0 : W.mulVec u0 = lf := by
    change W.mulVec (W⁻¹.mulVec lf) = lf
    rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  have hpos_re : ∀ v : Fin N → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ W.mulVec v).re := by
    intro v hv
    have hp := Matrix.posDef_iff_dotProduct_mulVec.mp hW
    have hlt : 0 < star v ⬝ᵥ W.mulVec v := hp.2 hv
    exact (Complex.pos_iff.mp hlt).1
  have hsq : ∀ u : Fin N → ℂ,
      (star (u - u0) ⬝ᵥ W.mulVec (u - u0)).re =
        (star u ⬝ᵥ W.mulVec u).re - 2 * (star u ⬝ᵥ lf).re + (star lf ⬝ᵥ u0).re := by
    intro u
    have hexp :
        star (u - u0) ⬝ᵥ W.mulVec (u - u0) =
          star u ⬝ᵥ W.mulVec u - star u ⬝ᵥ lf - star u0 ⬝ᵥ W.mulVec u + star u0 ⬝ᵥ lf := by
      simp only [star_sub, Matrix.mulVec_sub, hWu0, sub_dotProduct, dotProduct_sub]
      ring
    have hsym : star u0 ⬝ᵥ W.mulVec u = star (star u ⬝ᵥ lf) := by
      calc
        star u0 ⬝ᵥ W.mulVec u
            = Matrix.vecMul (star u0) W ⬝ᵥ u := Matrix.dotProduct_mulVec (star u0) W u
        _ = star (W.conjTranspose.mulVec u0) ⬝ᵥ u := by
              conv_rhs => rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
        _ = star (W.mulVec u0) ⬝ᵥ u := by rw [hH.eq]
        _ = star lf ⬝ᵥ u := by rw [hWu0]
        _ = star (star u ⬝ᵥ lf) := by simp [dotProduct, mul_comm]
    have hsym2 : star u0 ⬝ᵥ lf = star lf ⬝ᵥ u0 := by
      have h1 : star u0 ⬝ᵥ lf = star (star lf ⬝ᵥ u0) := by
        simp [dotProduct, mul_comm]
      have hre_self : (star lf ⬝ᵥ u0) = star (star lf ⬝ᵥ u0) := by
        calc
          star lf ⬝ᵥ W⁻¹.mulVec lf
              = Matrix.vecMul (star lf) W⁻¹ ⬝ᵥ lf :=
                Matrix.dotProduct_mulVec (star lf) W⁻¹ lf
          _ = star ((W⁻¹).conjTranspose.mulVec lf) ⬝ᵥ lf := by
                rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
          _ = star (W⁻¹.mulVec lf) ⬝ᵥ lf := by rw [hH_inv.eq]
          _ = star (star lf ⬝ᵥ W⁻¹.mulVec lf) := by simp [dotProduct, mul_comm]
      exact h1.trans hre_self.symm
    rw [hexp, hsym, hsym2]
    simp only [Complex.add_re, Complex.sub_re, Complex.star_def, Complex.conj_re]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro u
    have hnn : 0 ≤ (star (u - u0) ⬝ᵥ W.mulVec (u - u0)).re := by
      by_cases h : u - u0 = 0
      · simp [h]
      · exact le_of_lt (hpos_re (u - u0) h)
    rw [hsq u] at hnn
    linarith
  · have h0 := hsq u0
    simp only [sub_self, Matrix.mulVec_zero, dotProduct_zero, Complex.zero_re] at h0
    linarith
  · intro u heq
    have h0 : (star (u - u0) ⬝ᵥ W.mulVec (u - u0)).re = 0 := by
      rw [hsq u]; linarith
    by_contra hne
    have hsub : u - u0 ≠ 0 := sub_ne_zero.mpr hne
    have hpos : 0 < (star (u - u0) ⬝ᵥ W.mulVec (u - u0)).re := hpos_re (u - u0) hsub
    linarith

/-- If every line sum of `B M B^H - 1` is at most `eps < 1` then `M` is positive definite and
`z^H M^-1 z ≤ |B z|^2 / (1 - eps)`. -/
theorem inverse_bound_of_line_sum :
  ∀ (n : ℕ) (M B : Matrix (Fin n) (Fin n) ℂ) (eps : ℝ),
    M.IsHermitian →
    (∀ i : Fin n, ∑ j : Fin n, ‖(B * M * B.conjTranspose - 1) i j‖ ≤ eps) →
    0 ≤ eps → eps < 1 →
    M.PosDef ∧
    ∀ z : Fin n → ℂ,
      (star z ⬝ᵥ M⁻¹.mulVec z).re ≤ (∑ i : Fin n, ‖B.mulVec z i‖ ^ 2) / (1 - eps) := by
  intro n M B eps hM hrow heps0 heps1
  have hpos_eps : 0 < 1 - eps := by linarith
  set H : Matrix (Fin n) (Fin n) ℂ := B * M * B.conjTranspose - 1 with hH_def
  have hH : H.IsHermitian := by
    rw [Matrix.IsHermitian, hH_def, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hM.eq, Matrix.mul_assoc]
  have hcol : ∀ j : Fin n, ∑ i : Fin n, ‖H i j‖ ≤ eps := by
    intro j
    calc
      ∑ i : Fin n, ‖H i j‖
          = ∑ i : Fin n, ‖star (H j i)‖ := by
              refine Finset.sum_congr rfl fun i _ => ?_
              have hij : H i j = star (H j i) := by
                have := congr_fun (congr_fun hH.eq i) j
                simpa [Matrix.conjTranspose_apply] using this.symm
              rw [hij]
      _ = ∑ i : Fin n, ‖H j i‖ := by simp
      _ ≤ eps := hrow j
  have hH_bound : ∀ x : Fin n → ℂ, ‖star x ⬝ᵥ H.mulVec x‖ ≤ eps * ∑ i : Fin n, ‖x i‖ ^ 2 := by
    intro x
    calc
      ‖star x ⬝ᵥ H.mulVec x‖
          = ‖∑ i : Fin n, ∑ j : Fin n, star (x i) * (H i j * x j)‖ := by
              simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
      _ ≤ ∑ i : Fin n, ‖∑ j : Fin n, star (x i) * (H i j * x j)‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, ‖star (x i) * (H i j * x j)‖ :=
            Finset.sum_le_sum fun i _ => norm_sum_le _ _
      _ = ∑ i : Fin n, ∑ j : Fin n, ‖H i j‖ * (‖x i‖ * ‖x j‖) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            simp only [norm_mul, norm_star]
            ring
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, ‖H i j‖ * ((‖x i‖ ^ 2 + ‖x j‖ ^ 2) / 2) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            nlinarith [sq_nonneg (‖x i‖ - ‖x j‖)]
      _ = (∑ i : Fin n, ‖x i‖ ^ 2 * ∑ j : Fin n, ‖H i j‖) / 2 +
            (∑ j : Fin n, ‖x j‖ ^ 2 * ∑ i : Fin n, ‖H i j‖) / 2 := by
            have h1 : ∑ i : Fin n, ∑ j : Fin n, ‖H i j‖ * ((‖x i‖ ^ 2 + ‖x j‖ ^ 2) / 2) =
                (∑ i : Fin n, ∑ j : Fin n, ‖H i j‖ * ‖x i‖ ^ 2) / 2 +
                (∑ i : Fin n, ∑ j : Fin n, ‖H i j‖ * ‖x j‖ ^ 2) / 2 := by
              rw [← add_div, ← Finset.sum_add_distrib, Finset.sum_div]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.sum_add_distrib, Finset.sum_div]
              refine Finset.sum_congr rfl fun j _ => by ring
            rw [h1]
            congr 1
            · congr 1
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
            · congr 1
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring
      _ ≤ (∑ i : Fin n, ‖x i‖ ^ 2 * eps) / 2 + (∑ j : Fin n, ‖x j‖ ^ 2 * eps) / 2 := by
            gcongr with i _ j _
            · exact hrow i
            · exact hcol j
      _ = eps * ∑ i : Fin n, ‖x i‖ ^ 2 := by
            rw [← Finset.sum_mul]
            ring
  have hdot_self_re : ∀ x : Fin n → ℂ, (star x ⬝ᵥ x).re = ∑ i : Fin n, ‖x i‖ ^ 2 := by
    intro x
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
  have hBMB_lb : ∀ x : Fin n → ℂ,
      (1 - eps) * ∑ i : Fin n, ‖x i‖ ^ 2 ≤
        (star x ⬝ᵥ (B * M * B.conjTranspose).mulVec x).re := by
    intro x
    have hsplit : B * M * B.conjTranspose = H + 1 := by
      simp [hH_def]
    rw [hsplit, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, Complex.add_re, hdot_self_re]
    have hre_lb : -(eps * ∑ i : Fin n, ‖x i‖ ^ 2) ≤ (star x ⬝ᵥ H.mulVec x).re := by
      have h1 : |(star x ⬝ᵥ H.mulVec x).re| ≤ ‖star x ⬝ᵥ H.mulVec x‖ :=
        Complex.abs_re_le_norm _
      have h2 := le_trans h1 (hH_bound x)
      linarith [(abs_le.mp h2).1]
    linarith
  have hBct_inj : Function.Injective B.conjTranspose.mulVec := by
    intro x y hxy
    have hzero : B.conjTranspose.mulVec (x - y) = 0 := by
      rw [Matrix.mulVec_sub, hxy, sub_self]
    have hlb := hBMB_lb (x - y)
    have hval : (star (x - y) ⬝ᵥ (B * M * B.conjTranspose).mulVec (x - y)).re = 0 := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hzero]
      simp
    rw [hval] at hlb
    have hsum0 : ∑ i : Fin n, ‖(x - y) i‖ ^ 2 = 0 := by
      have hnn : 0 ≤ ∑ i : Fin n, ‖(x - y) i‖ ^ 2 :=
        Finset.sum_nonneg fun i _ => sq_nonneg _
      nlinarith
    have hsub0 : x - y = 0 := by
      funext i
      have hi : ‖(x - y) i‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖(x - y) j‖)).mp hsum0 i
          (Finset.mem_univ i)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
    exact sub_eq_zero.mp hsub0
  have hBct_unit : IsUnit B.conjTranspose := by
    have hdet_unit : IsUnit B.conjTranspose.det := by
      rw [isUnit_iff_ne_zero]
      intro hdet
      obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
      have : v = 0 := hBct_inj (by simpa using hv0)
      exact hv_ne this
    exact (Matrix.isUnit_iff_isUnit_det _).mpr hdet_unit
  have hBct_det : IsUnit B.conjTranspose.det := (Matrix.isUnit_iff_isUnit_det _).mp hBct_unit
  have hBct_mul_inv : B.conjTranspose * (B.conjTranspose)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv B.conjTranspose hBct_det
  have hM_quad : ∀ y : Fin n → ℂ,
      star y ⬝ᵥ (B * M * B.conjTranspose).mulVec y =
        star (B.conjTranspose.mulVec y) ⬝ᵥ M.mulVec (B.conjTranspose.mulVec y) := by
    intro y
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [Matrix.dotProduct_mulVec, ← Matrix.conjTranspose_conjTranspose B]
    rw [← Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
  have hM_lb : ∀ u : Fin n → ℂ,
      (1 - eps) * ∑ i : Fin n, ‖(B.conjTranspose)⁻¹.mulVec u i‖ ^ 2 ≤
        (star u ⬝ᵥ M.mulVec u).re := by
    intro u
    set y : Fin n → ℂ := (B.conjTranspose)⁻¹.mulVec u
    have hy : B.conjTranspose.mulVec y = u := by
      change B.conjTranspose.mulVec ((B.conjTranspose)⁻¹.mulVec u) = u
      rw [Matrix.mulVec_mulVec, hBct_mul_inv, Matrix.one_mulVec]
    have hlb := hBMB_lb y
    rw [hM_quad y, hy] at hlb
    exact hlb
  have hM_posDef : M.PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hM, ?_⟩
    intro u hu
    set y : Fin n → ℂ := (B.conjTranspose)⁻¹.mulVec u
    have hy : B.conjTranspose.mulVec y = u := by
      change B.conjTranspose.mulVec ((B.conjTranspose)⁻¹.mulVec u) = u
      rw [Matrix.mulVec_mulVec, hBct_mul_inv, Matrix.one_mulVec]
    have hy_ne : y ≠ 0 := by
      intro h0
      apply hu
      rw [← hy, h0, Matrix.mulVec_zero]
    have hsum_pos : 0 < ∑ i : Fin n, ‖y i‖ ^ 2 := by
      obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by
        by_contra h
        push Not at h
        exact hy_ne (funext h)
      refine Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ i, ?_⟩
      positivity
    have hre_pos : 0 < (star u ⬝ᵥ M.mulVec u).re := by
      have hlb := hM_lb u
      have : 0 < (1 - eps) * ∑ i : Fin n, ‖y i‖ ^ 2 := mul_pos hpos_eps hsum_pos
      linarith
    have him_zero : (star u ⬝ᵥ M.mulVec u).im = 0 := by
      have hreal : star u ⬝ᵥ M.mulVec u = star (star u ⬝ᵥ M.mulVec u) := by
        calc
          star u ⬝ᵥ M.mulVec u
              = Matrix.vecMul (star u) M ⬝ᵥ u := Matrix.dotProduct_mulVec (star u) M u
          _ = star (M.conjTranspose.mulVec u) ⬝ᵥ u := by
                rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
          _ = star (M.mulVec u) ⬝ᵥ u := by rw [hM.eq]
          _ = star (star u ⬝ᵥ M.mulVec u) := by simp [dotProduct, mul_comm]
      have := congr_arg Complex.im hreal
      simp only [Complex.star_def, Complex.conj_im] at this
      linarith
    exact Complex.pos_iff.mpr ⟨hre_pos, him_zero.symm⟩
  refine ⟨hM_posDef, ?_⟩
  intro z
  have h23 := (quadratic_completion n M z hM_posDef).2.1
  set u : Fin n → ℂ := M⁻¹.mulVec z
  set y : Fin n → ℂ := (B.conjTranspose)⁻¹.mulVec u
  have hy : B.conjTranspose.mulVec y = u := by
    change B.conjTranspose.mulVec ((B.conjTranspose)⁻¹.mulVec u) = u
    rw [Matrix.mulVec_mulVec, hBct_mul_inv, Matrix.one_mulVec]
  have hlin : star u ⬝ᵥ z = star y ⬝ᵥ B.mulVec z := by
    rw [← hy, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec]
  set w : Fin n → ℂ := B.mulVec z
  have hsq_bound :
      2 * (star y ⬝ᵥ w).re - (1 - eps) * ∑ i : Fin n, ‖y i‖ ^ 2 ≤
        (∑ i : Fin n, ‖w i‖ ^ 2) / (1 - eps) := by
    have hsum_nn : 0 ≤ ∑ i : Fin n,
        ((1 - eps) * ‖y i - ((1 - eps)⁻¹ : ℝ) • w i‖ ^ 2) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt hpos_eps) (sq_nonneg _)
    have hterm : ∀ i : Fin n,
        (1 - eps) * ‖y i - ((1 - eps)⁻¹ : ℝ) • w i‖ ^ 2 =
          (1 - eps) * ‖y i‖ ^ 2 - 2 * (star (y i) * w i).re + ‖w i‖ ^ 2 / (1 - eps) := by
      intro i
      have hc : (1 - eps : ℝ) ≠ 0 := ne_of_gt hpos_eps
      have hnorm : ‖y i - ((1 - eps)⁻¹ : ℝ) • w i‖ ^ 2 =
          ‖y i‖ ^ 2 - 2 * (1 - eps)⁻¹ * (star (y i) * w i).re +
            ((1 - eps)⁻¹) ^ 2 * ‖w i‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.real_smul,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
          Complex.conj_re, Complex.conj_im]
        ring
      rw [hnorm]
      field_simp [hc]
    simp_rw [hterm] at hsum_nn
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.sum_div] at hsum_nn
    have hre_sum : ∑ i : Fin n, (star (y i) * w i).re = (star y ⬝ᵥ w).re := by
      simp [dotProduct]
    rw [hre_sum] at hsum_nn
    linarith
  have hlb := hM_lb u
  have hlin_re : (star u ⬝ᵥ z).re = (star y ⬝ᵥ w).re := congr_arg Complex.re hlin
  change (1 - eps) * ∑ i : Fin n, ‖y i‖ ^ 2 ≤ (star u ⬝ᵥ M.mulVec u).re at hlb
  linarith

end Common
