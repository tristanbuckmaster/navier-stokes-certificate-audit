import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic

/-!
# The algebra of `Common/CellForm.md`, section 1: `𝓛_G`, `N_k`, `C`

Vectors are in ℂ³ (indices 0, 1, 2 for the directions r, θ, z). The families `s` (gradient of a
vector field) are in ℂ⁹ = 3×3: `s (i, j)` is component `i`, column (direction) `j`. So the columns of
`s` are `∂_r v`, `N_k v / r`, `∂_z v`. Vectors and families have the Euclidean norm (`Vec`, `Fam` are
`EuclideanSpace`, their `‖·‖` is the page's `|·|`). For a matrix `G` the page's `|G|` is the operator
norm, here `opNorm G`.

These definitions are used by all later steps.
-/

namespace Common.CellForm

open Matrix

noncomputable section

/-- A vector with three complex components along r, θ, z. -/
abbrev Vec : Type := EuclideanSpace ℂ (Fin 3)

/-- A family in ℂ⁹ = 3×3 with the Euclidean norm of its nine components. -/
abbrev Fam : Type := EuclideanSpace ℂ (Fin 3 × Fin 3)

/-- A complex 3×3 matrix. -/
abbrev Mat : Type := Matrix (Fin 3) (Fin 3) ℂ

/-- A family read as a 3×3 matrix (and back). -/
def famMat : Fam ≃ₗ[ℂ] Mat where
  toFun s := Matrix.of fun i j => s (i, j)
  map_add' _ _ := by ext i j; rfl
  map_smul' _ _ := by ext i j; rfl
  invFun M := WithLp.toLp 2 fun p : Fin 3 × Fin 3 => M p.1 p.2
  left_inv s := by ext ⟨i, j⟩; rfl
  right_inv M := by ext i j; rfl

lemma famMat_apply (s : Fam) (i j : Fin 3) : famMat s i j = s (i, j) := rfl

lemma famMat_symm_apply (M : Mat) (i j : Fin 3) : famMat.symm M (i, j) = M i j := rfl

/-- The page's `|G|`: the operator norm of the matrix on ℂ³ with the Euclidean norm. -/
def opNorm (G : Mat) : ℝ := ‖Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) G‖

/-! ## The potential `𝓛_G` -/

/-- `[p]_×`, the matrix of `c ↦ p × c`. -/
def crossMat (p : Fin 3 → ℂ) : Mat := !![0, -p 2, p 1; p 2, 0, -p 0; -p 1, p 0, 0]

/-- `crossMat` is the matrix of `c ↦ p × c`. -/
lemma crossMat_mulVec (p c : Fin 3 → ℂ) : crossMat p *ᵥ c = crossProduct p c := by
  rw [cross_apply]
  ext i
  fin_cases i <;> simp [crossMat, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

lemma crossMat_add (p q : Fin 3 → ℂ) : crossMat (p + q) = crossMat p + crossMat q := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [crossMat] <;> ring

lemma crossMat_smul (a : ℂ) (p : Fin 3 → ℂ) : crossMat (a • p) = a • crossMat p := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [crossMat]

/-- `[Gc]_× − ½ [c]_× Gᵀ` as a matrix. -/
def potMat (G : Mat) (c : Fin 3 → ℂ) : Mat :=
  crossMat (G *ᵥ c) - (1 / 2 : ℂ) • (crossMat c * Gᵀ)

lemma potMat_add_left (G H : Mat) (c : Fin 3 → ℂ) :
    potMat (G + H) c = potMat G c + potMat H c := by
  simp only [potMat, add_mulVec, crossMat_add, transpose_add, mul_add, smul_add]
  abel

lemma potMat_smul_left (a : ℂ) (G : Mat) (c : Fin 3 → ℂ) :
    potMat (a • G) c = a • potMat G c := by
  simp only [potMat, smul_mulVec, crossMat_smul, transpose_smul, mul_smul_comm, smul_sub]
  rw [smul_comm (1 / 2 : ℂ) a]

lemma potMat_add_right (G : Mat) (c d : Fin 3 → ℂ) :
    potMat G (c + d) = potMat G c + potMat G d := by
  simp only [potMat, mulVec_add, crossMat_add, add_mul, smul_add]
  abel

lemma potMat_smul_right (a : ℂ) (G : Mat) (c : Fin 3 → ℂ) :
    potMat G (a • c) = a • potMat G c := by
  simp only [potMat, mulVec_smul, crossMat_smul, smul_mul_assoc, smul_sub]
  rw [smul_comm (1 / 2 : ℂ) a]

/-- The potential of a matrix, `𝓛_G c = [Gc]_× − ½[c]_× Gᵀ` (`L_G` of `cells/cell_form.py`),
linear in `G` and in `c`. -/
def Lpot : Mat →ₗ[ℂ] Vec →ₗ[ℂ] Fam :=
  LinearMap.mk₂ ℂ (fun G c => famMat.symm (potMat G c.ofLp))
    (fun G H c => by
      show famMat.symm (potMat (G + H) c.ofLp) = _
      rw [potMat_add_left, map_add])
    (fun a G c => by
      show famMat.symm (potMat (a • G) c.ofLp) = _
      rw [potMat_smul_left, map_smul])
    (fun G c d => by
      show famMat.symm (potMat G (c.ofLp + d.ofLp)) = _
      rw [potMat_add_right, map_add])
    (fun a G c => by
      show famMat.symm (potMat G (a • c.ofLp)) = _
      rw [potMat_smul_right, map_smul])

lemma Lpot_apply (G : Mat) (c : Vec) :
    Lpot G c = famMat.symm (crossMat (G *ᵥ c.ofLp) - (1 / 2 : ℂ) • (crossMat c.ofLp * Gᵀ)) := rfl

/-- The transpose `𝓛_Gᵀ` (no conjugate): `(𝓛_Gᵀ s)_k = Σ_p (𝓛_G e_k)_p s_p`. -/
def LpotT (G : Mat) : Fam →ₗ[ℂ] Vec where
  toFun s := WithLp.toLp 2 fun k => ∑ p, Lpot G (EuclideanSpace.single k 1) p * s p
  map_add' s t := by
    ext k
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' a s := by
    ext k
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring

lemma LpotT_apply (G : Mat) (s : Fam) (k : Fin 3) :
    LpotT G s k = ∑ p, Lpot G (EuclideanSpace.single k 1) p * s p := rfl

/-- `LpotT G` is the transpose of `Lpot G`. -/
lemma sum_mul_Lpot (G : Mat) (c : Vec) (s : Fam) :
    ∑ p, s p * Lpot G c p = ∑ k, LpotT G s k * c k := by
  have hc : c = ∑ k, c k • EuclideanSpace.single k (1 : ℂ) := by
    have h := (EuclideanSpace.basisFun (Fin 3) ℂ).sum_repr c
    simpa using h.symm
  have hL : ∀ p, Lpot G c p = ∑ k, c k * Lpot G (EuclideanSpace.single k 1) p := by
    intro p
    conv_lhs => rw [hc]
    rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, PiLp.smul_apply, smul_eq_mul]
  simp only [hL, LpotT_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p _ => by ring

/-! ## `N_k` -/

/-- `J`, with `J w = (−w₁, w₀, 0)`. -/
def Jmat : Mat := !![0, -1, 0; 1, 0, 0; 0, 0, 0]

/-- The matrix of `N_k` on vectors, `ik + J`. -/
def NvecMat (k : ℤ) : Mat := (Complex.I * k) • 1 + Jmat

/-- `N_k w = ikw + Jw` on vectors. -/
def Nvec (k : ℤ) : Vec →ₗ[ℂ] Vec := Matrix.toEuclideanLin (NvecMat k)

lemma Nvec_apply (k : ℤ) (w : Vec) :
    Nvec k w = (Complex.I * k) • w + WithLp.toLp 2 ![-w 1, w 0, 0] := by
  ext i
  show (NvecMat k *ᵥ w.ofLp) i = _
  fin_cases i <;> simp [NvecMat, Jmat, mulVec, dotProduct, Fin.sum_univ_three, one_apply]
  ring

/-- `N_k s = iks + Js + sJᵀ` on families. -/
def Nfam (k : ℤ) : Fam →ₗ[ℂ] Fam :=
  famMat.symm.toLinearMap ∘ₗ
    (((Complex.I * k) • LinearMap.id + LinearMap.mulLeft ℂ Jmat + LinearMap.mulRight ℂ Jmatᵀ) ∘ₗ
      famMat.toLinearMap)

lemma Nfam_apply (k : ℤ) (s : Fam) :
    Nfam k s = famMat.symm ((Complex.I * k) • famMat s + Jmat * famMat s + famMat s * Jmatᵀ) := rfl

/-- `N_k⁻¹` on vectors. It is the inverse for `2 ≤ |k|` (lemmas in `Constants.lean`); for
`k = 0, ±1` the matrix is singular and the value means nothing. -/
def NvecInv (k : ℤ) : Vec →ₗ[ℂ] Vec := Matrix.toEuclideanLin (NvecMat k)⁻¹

/-! ## The curl -/

/-- The constant 3×9 matrix `C` of the curl, `ω = Cs`:
`ω₀ = s₂₁ − s₁₂`, `ω₁ = s₀₂ − s₂₀`, `ω₂ = s₁₀ − s₀₁`. The page's `C*` is
`LinearMap.adjoint curl`. -/
def curl : Fam →ₗ[ℂ] Vec where
  toFun s := WithLp.toLp 2 ![s (2, 1) - s (1, 2), s (0, 2) - s (2, 0), s (1, 0) - s (0, 1)]
  map_add' s t := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' a s := by
    ext i
    fin_cases i <;> simp <;> ring

lemma curl_apply (s : Fam) :
    curl s = WithLp.toLp 2 ![s (2, 1) - s (1, 2), s (0, 2) - s (2, 0), s (1, 0) - s (0, 1)] := rfl

end

end Common.CellForm
