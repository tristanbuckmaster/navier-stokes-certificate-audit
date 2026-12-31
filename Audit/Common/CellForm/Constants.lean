import Audit.Common.CellForm.Algebra
import Audit.Common.CellForm.Legendre
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# `Common/CellForm.md`, step 1 (a) to (e): the constants

`Common.CellForm.constants` at the end puts them together. The named lemmas are for the later steps.
Part (e) is proved in `Legendre.lean`.

Two places are stronger than the page: (b) holds for every complex `G` with trace 0 (`G` need not
be real; this is `norm_Lpot_le_traceless`, the theorem `constants` states (b) as the page does), and the bounds of (d) for `N_k` hold for all integers `k`.
-/

namespace Common.CellForm

open Matrix Polynomial Finset MeasureTheory
open scoped ComplexConjugate InnerProductSpace Nat

noncomputable section

/-! ## Norms -/

lemma famMat_symm_apply' (M : Mat) (p : Fin 3 × Fin 3) : famMat.symm M p = M p.1 p.2 := rfl

lemma norm_famMat_symm_sq (M : Mat) : ‖famMat.symm M‖ ^ 2 = ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  rfl

lemma norm_famMat_transpose (M : Mat) : ‖famMat.symm Mᵀ‖ = ‖famMat.symm M‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_famMat_symm_sq, norm_famMat_symm_sq, sum_comm]
  rfl

lemma opNorm_nonneg (G : Mat) : 0 ≤ opNorm G := norm_nonneg _

lemma norm_mulVec_le (G : Mat) (c : Vec) : ‖Matrix.toEuclideanLin G c‖ ≤ opNorm G * ‖c‖ :=
  (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) G).le_opNorm c

lemma opNorm_le {G : Mat} {g : ℝ} (hg : 0 ≤ g)
    (h : ∀ c : Vec, ‖Matrix.toEuclideanLin G c‖ ≤ g * ‖c‖) : opNorm G ≤ g :=
  ContinuousLinearMap.opNorm_le_bound _ hg h

/-- Frobenius norm of a product: at most operator norm times Frobenius norm. -/
lemma norm_famMat_mul_le (G K : Mat) :
    ‖famMat.symm (G * K)‖ ≤ opNorm G * ‖famMat.symm K‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (opNorm_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, norm_famMat_symm_sq, norm_famMat_symm_sq, sum_comm,
    sum_comm (f := fun i j => ‖K i j‖ ^ 2), mul_sum]
  refine sum_le_sum fun j _ => ?_
  have h := pow_le_pow_left₀ (norm_nonneg _)
    (norm_mulVec_le G (WithLp.toLp 2 fun k => K k j)) 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h
  exact h

/-- The nine entries of `[p]_×` have the square sum `2|p|²`. -/
lemma norm_crossMat_sq (p : Vec) : ‖famMat.symm (crossMat p.ofLp)‖ ^ 2 = 2 * ‖p‖ ^ 2 := by
  rw [norm_famMat_symm_sq, EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, crossMat]
  ring

lemma norm_crossMat (p : Vec) : ‖famMat.symm (crossMat p.ofLp)‖ = √2 * ‖p‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (famMat.symm (crossMat p.ofLp))), norm_crossMat_sq,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg _)]

/-- `|[c]_× Gᵀ| ≤ √2 |c| |G|`. -/
lemma norm_cross_mul_transpose_le (G : Mat) (c : Vec) :
    ‖famMat.symm (crossMat c.ofLp * Gᵀ)‖ ≤ √2 * opNorm G * ‖c‖ := by
  have h : crossMat c.ofLp * Gᵀ = (G * (crossMat c.ofLp)ᵀ)ᵀ := by
    rw [transpose_mul, transpose_transpose]
  rw [h, norm_famMat_transpose]
  refine (norm_famMat_mul_le _ _).trans_eq ?_
  rw [norm_famMat_transpose, norm_crossMat]
  ring

/-! ## (a) the constant `3/√2` -/

lemma Lpot_eq_sub (G : Mat) (c : Vec) :
    Lpot G c = famMat.symm (crossMat (Matrix.toEuclideanLin G c).ofLp)
      - (1 / 2 : ℂ) • famMat.symm (crossMat c.ofLp * Gᵀ) := by
  rw [Lpot_apply, map_sub, map_smul]
  rfl

/-- Step 1(a): `|𝓛_G c| ≤ (3/√2)|G||c|` for complex `G`, `c`. -/
theorem norm_Lpot_le (G : Mat) (c : Vec) : ‖Lpot G c‖ ≤ 3 / √2 * opNorm G * ‖c‖ := by
  have h32 : 3 / √2 = √2 + 1 / 2 * √2 := by
    have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h0 : √2 ≠ 0 := by positivity
    field_simp
    linear_combination (-3 : ℝ) * h2
  have h1 : ‖famMat.symm (crossMat (Matrix.toEuclideanLin G c).ofLp)‖ ≤ √2 * (opNorm G * ‖c‖) := by
    rw [norm_crossMat]
    exact mul_le_mul_of_nonneg_left (norm_mulVec_le G c) (Real.sqrt_nonneg _)
  have h2 : ‖(1 / 2 : ℂ) • famMat.symm (crossMat c.ofLp * Gᵀ)‖ ≤ 1 / 2 * (√2 * opNorm G * ‖c‖) := by
    rw [norm_smul]
    have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [this]
    exact mul_le_mul_of_nonneg_left (norm_cross_mul_transpose_le G c) (by norm_num)
  rw [Lpot_eq_sub, h32]
  refine (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  ring

/-- Componentwise conjugate. -/
def vconj {ι : Type*} [Fintype ι] (x : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun i => conj (x i)

lemma norm_vconj {ι : Type*} [Fintype ι] (x : EuclideanSpace ℂ ι) : ‖vconj x‖ = ‖x‖ := by
  simp [EuclideanSpace.norm_eq, vconj]

/-- Cauchy–Schwarz for the bilinear sum (no conjugate). -/
lemma norm_sum_mul_le {ι : Type*} [Fintype ι] (s t : EuclideanSpace ℂ ι) :
    ‖∑ p, s p * t p‖ ≤ ‖s‖ * ‖t‖ := by
  have h : ⟪vconj s, t⟫_ℂ = ∑ p, s p * t p := by
    rw [PiLp.inner_apply]
    refine sum_congr rfl fun p _ => ?_
    simp [vconj, mul_comm]
  rw [← h, ← norm_vconj s]
  exact norm_inner_le_norm _ _

/-- A bound for `A` is a bound for its transpose `B`. -/
lemma norm_transpose_le (A : Vec →ₗ[ℂ] Fam) (B : Fam →ₗ[ℂ] Vec)
    (h : ∀ c s, ∑ p, s p * A c p = ∑ k, B s k * c k) {K : ℝ} (hK : 0 ≤ K)
    (hA : ∀ c, ‖A c‖ ≤ K * ‖c‖) (s : Fam) : ‖B s‖ ≤ K * ‖s‖ := by
  have h1 : ∑ k, B s k * vconj (B s) k = ((‖B s‖ ^ 2 : ℝ) : ℂ) := by
    rw [EuclideanSpace.norm_sq_eq]
    push_cast
    refine sum_congr rfl fun k _ => ?_
    exact Complex.mul_conj' _
  have h2 : ‖B s‖ ^ 2 ≤ ‖s‖ * (K * ‖B s‖) := by
    have h3 := norm_sum_mul_le s (A (vconj (B s)))
    rw [h, h1, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at h3
    refine h3.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact (hA _).trans_eq (by rw [norm_vconj])
  rcases eq_or_lt_of_le (norm_nonneg (B s)) with h0 | h0
  · rw [← h0]; exact mul_nonneg hK (norm_nonneg _)
  · exact le_of_mul_le_mul_right (by nlinarith) h0

/-- Step 1(a), the transpose: `|𝓛_Gᵀ s| ≤ (3/√2)|G||s|`. -/
theorem norm_LpotT_le (G : Mat) (s : Fam) : ‖LpotT G s‖ ≤ 3 / √2 * opNorm G * ‖s‖ :=
  norm_transpose_le (Lpot G) (LpotT G) (sum_mul_Lpot G)
    (mul_nonneg (by positivity) (opNorm_nonneg _)) (norm_Lpot_le G) s

/-! ## (b) the constant `√(7/2)` -/

/-- The cross term. `q = conj p`. -/
lemma inner_cross_cross (G : Mat) (p c : Fin 3 → ℂ) :
    ⟪famMat.symm (crossMat p), famMat.symm (crossMat c * Gᵀ)⟫_ℂ
      = G.trace * (∑ i, conj (p i) * c i) - ∑ j, c j * (G *ᵥ fun i => conj (p i)) j := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp [Fin.sum_univ_three, famMat_symm_apply', crossMat, Matrix.trace, mulVec, vecMul,
    dotProduct]
  ring

/-- Step 1(b): `|𝓛_G c| ≤ √(7/2)|G||c|` if `G` has trace 0. The page asks for a real `G`; the
proof does not need it. -/
theorem norm_Lpot_le_traceless (G : Mat) (hG : G.trace = 0) (c : Vec) :
    ‖Lpot G c‖ ≤ √(7 / 2) * opNorm G * ‖c‖ := by
  set g := opNorm G with hg
  have hg0 : 0 ≤ g := opNorm_nonneg _
  set p := Matrix.toEuclideanLin G c with hp
  have hpc : ‖p‖ ≤ g * ‖c‖ := norm_mulVec_le G c
  set x := famMat.symm (crossMat p.ofLp) with hx
  set y := famMat.symm (crossMat c.ofLp * Gᵀ) with hy
  have hx2 : ‖x‖ ^ 2 = 2 * ‖p‖ ^ 2 := norm_crossMat_sq p
  have hy2 : ‖y‖ ^ 2 ≤ 2 * (g * ‖c‖) ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_cross_mul_transpose_le G c) 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h
    calc ‖y‖ ^ 2 ≤ 2 * g ^ 2 * ‖c‖ ^ 2 := h
      _ = 2 * (g * ‖c‖) ^ 2 := by ring
  have hxy : -(⟪x, y⟫_ℂ).re ≤ (g * ‖c‖) ^ 2 := by
    have h : ⟪x, y⟫_ℂ = -∑ j, c j * (Matrix.toEuclideanLin G (vconj p)) j := by
      rw [hx, hy, inner_cross_cross, hG, zero_mul, zero_sub]
      rfl
    have h' : ‖∑ j, c j * (Matrix.toEuclideanLin G (vconj p)) j‖ ≤ (g * ‖c‖) ^ 2 := by
      refine (norm_sum_mul_le _ _).trans ?_
      have h1 : ‖Matrix.toEuclideanLin G (vconj p)‖ ≤ g * (g * ‖c‖) := by
        refine (norm_mulVec_le G _).trans (mul_le_mul_of_nonneg_left ?_ hg0)
        rw [norm_vconj]; exact hpc
      calc ‖c‖ * ‖Matrix.toEuclideanLin G (vconj p)‖ ≤ ‖c‖ * (g * (g * ‖c‖)) :=
            mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
        _ = (g * ‖c‖) ^ 2 := by ring
    rw [h, Complex.neg_re, neg_neg]
    exact (Complex.re_le_norm _).trans h'
  have hL : Lpot G c = x - (1 / 2 : ℂ) • y := Lpot_eq_sub G c
  have hsq : ‖Lpot G c‖ ^ 2 ≤ 7 / 2 * (g * ‖c‖) ^ 2 := by
    have h1 : (⟪x, (1 / 2 : ℂ) • y⟫_ℂ).re = 1 / 2 * (⟪x, y⟫_ℂ).re := by
      rw [inner_smul_right]
      simp [Complex.mul_re]
    have h2 : ‖(1 / 2 : ℂ) • y‖ ^ 2 = 1 / 4 * ‖y‖ ^ 2 := by
      rw [norm_smul, mul_pow]
      norm_num
    rw [hL, @norm_sub_sq ℂ, h2, RCLike.re_to_complex, h1, hx2]
    have h3 : ‖p‖ ^ 2 ≤ (g * ‖c‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hpc 2
    linarith
  refine (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hg0) (norm_nonneg _))).mp ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7 / 2)]
  calc ‖Lpot G c‖ ^ 2 ≤ 7 / 2 * (g * ‖c‖) ^ 2 := hsq
    _ = 7 / 2 * g ^ 2 * ‖c‖ ^ 2 := by ring

/-- A real matrix read as a complex one. -/
def ofRealMat (A : Matrix (Fin 3) (Fin 3) ℝ) : Mat := A.map Complex.ofReal

lemma trace_ofRealMat (A : Matrix (Fin 3) (Fin 3) ℝ) : (ofRealMat A).trace = (A.trace : ℂ) := by
  simp [ofRealMat, Matrix.trace]

/-- Step 1(b) as on the page: `G` real with trace 0, `c` complex. -/
theorem norm_Lpot_le_real (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.trace = 0) (c : Vec) :
    ‖Lpot (ofRealMat A) c‖ ≤ √(7 / 2) * opNorm (ofRealMat A) * ‖c‖ :=
  norm_Lpot_le_traceless _ (by rw [trace_ofRealMat, hA, Complex.ofReal_zero]) c

/-- For a real matrix a bound on real vectors bounds the operator norm on ℂ³. -/
lemma opNorm_ofRealMat_le (A : Matrix (Fin 3) (Fin 3) ℝ) {g : ℝ} (hg : 0 ≤ g)
    (h : ∀ x : Fin 3 → ℝ, ∑ i, (A *ᵥ x) i ^ 2 ≤ g ^ 2 * ∑ i, x i ^ 2) :
    opNorm (ofRealMat A) ≤ g := by
  refine opNorm_le hg fun c => ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hg (norm_nonneg _))).mp ?_
  have split : ∀ z : Vec, ‖z‖ ^ 2 = ∑ i, (z i).re ^ 2 + ∑ i, (z i).im ^ 2 := by
    intro z
    rw [EuclideanSpace.norm_sq_eq, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hre : ∀ i, ((Matrix.toEuclideanLin (ofRealMat A) c) i).re = (A *ᵥ fun k => (c k).re) i := by
    intro i
    show ((ofRealMat A *ᵥ c.ofLp) i).re = _
    simp [ofRealMat, mulVec, dotProduct, Complex.re_sum]
  have him : ∀ i, ((Matrix.toEuclideanLin (ofRealMat A) c) i).im = (A *ᵥ fun k => (c k).im) i := by
    intro i
    show ((ofRealMat A *ᵥ c.ofLp) i).im = _
    simp [ofRealMat, mulVec, dotProduct, Complex.im_sum]
  rw [mul_pow, split, split c, mul_add]
  simp only [hre, him]
  exact add_le_add (h _) (h _)

/-- The page's remark in step 1(b): mean and rest of a real traceless field are traceless. -/
lemma trace_mean_and_rest {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (A : α → Matrix (Fin 3) (Fin 3) ℝ) (hA : ∀ i, Integrable (fun x => A x i i) μ)
    (h : ∀ x, (A x).trace = 0) :
    (Matrix.of fun i j => ∫ x, A x i j ∂μ).trace = 0 ∧
      ∀ x, (A x - Matrix.of fun i j => ∫ x, A x i j ∂μ).trace = 0 := by
  have h0 : (Matrix.of fun i j => ∫ x, A x i j ∂μ).trace = 0 := by
    show ∑ i, ∫ x, A x i i ∂μ = 0
    rw [← integral_finsetSum _ fun i _ => hA i]
    have : (fun x => ∑ i, A x i i) = fun _ => (0 : ℝ) := funext fun x => h x
    rw [this, integral_zero]
  exact ⟨h0, fun x => by rw [trace_sub, h x, h0, sub_zero]⟩

/-- `√(7/2)` cannot be made smaller: `G` exchanges the three axes in a circle, `c = (1,1,1)`. -/
lemma sqrt_seven_halves_sharp :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (c : Vec), A.trace = 0 ∧ opNorm (ofRealMat A) = 1 ∧ c ≠ 0 ∧
      ‖Lpot (ofRealMat A) c‖ = √(7 / 2) * ‖c‖ := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 1, 0, 0; 0, 1, 0]
  let c : Vec := WithLp.toLp 2 ![1, 1, 1]
  have hc : ‖c‖ ^ 2 = 3 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [c, Fin.sum_univ_three]; norm_num
  have hc0 : c ≠ 0 := by
    intro h; rw [h, norm_zero] at hc; norm_num at hc
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
  have hGc : Matrix.toEuclideanLin (ofRealMat A) c = c := by
    ext i
    show (ofRealMat A *ᵥ c.ofLp) i = c i
    fin_cases i <;> simp [ofRealMat, A, c, mulVec, dotProduct, Fin.sum_univ_three]
  have hop : opNorm (ofRealMat A) = 1 := by
    refine le_antisymm (opNorm_ofRealMat_le A zero_le_one fun x => le_of_eq ?_) ?_
    · simp [A, mulVec, dotProduct, Fin.sum_univ_three]; ring
    · have := norm_mulVec_le (ofRealMat A) c
      rw [hGc] at this
      exact le_of_mul_le_mul_right (by rwa [one_mul]) hcpos
  refine ⟨A, c, by simp [A, Matrix.trace, Fin.sum_univ_three], hop, hc0, ?_⟩
  have hL : ‖Lpot (ofRealMat A) c‖ ^ 2 = 7 / 2 * ‖c‖ ^ 2 := by
    rw [hc, Lpot_apply, norm_famMat_symm_sq]
    simp [Fin.sum_univ_three, crossMat, ofRealMat, A, c, mulVec, vecMul, dotProduct]
    norm_num
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7 / 2), hL]

/-! ## (c) the curl -/

/-- `C* w = [w]_×`. -/
lemma adjoint_curl_apply (w : Vec) :
    LinearMap.adjoint curl w = famMat.symm (crossMat w.ofLp) := by
  refine ext_inner_right ℂ fun s => ?_
  rw [LinearMap.adjoint_inner_left]
  simp [PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_three, curl_apply, crossMat,
    famMat_symm_apply']
  ring

/-- `C C* = 2`. -/
theorem curl_comp_adjoint : curl ∘ₗ LinearMap.adjoint curl = (2 : ℂ) • LinearMap.id := by
  refine LinearMap.ext fun w => ?_
  rw [LinearMap.comp_apply, adjoint_curl_apply]
  ext i
  fin_cases i <;> simp [curl_apply, famMat_symm_apply', crossMat] <;> ring

lemma curl_adjoint_curl (w : Vec) : curl (LinearMap.adjoint curl w) = (2 : ℂ) • w :=
  LinearMap.congr_fun curl_comp_adjoint w

/-- `|C* w|² = 2|w|²`. -/
theorem norm_adjoint_curl_sq (w : Vec) : ‖LinearMap.adjoint curl w‖ ^ 2 = 2 * ‖w‖ ^ 2 := by
  rw [adjoint_curl_apply, norm_crossMat_sq]

/-- `|C s|² ≤ 2|s|²`. -/
theorem norm_curl_sq_le (s : Fam) : ‖curl s‖ ^ 2 ≤ 2 * ‖s‖ ^ 2 := by
  have h1 : ‖curl s‖ ^ 2 ≤ ‖LinearMap.adjoint curl (curl s)‖ * ‖s‖ := by
    have h : ⟪LinearMap.adjoint curl (curl s), s⟫_ℂ = ⟪curl s, curl s⟫_ℂ :=
      LinearMap.adjoint_inner_left _ _ _
    have h' := norm_inner_le_norm (𝕜 := ℂ) (LinearMap.adjoint curl (curl s)) s
    rw [h, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at h'
    exact h'
  have h2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
  rw [mul_pow, norm_adjoint_curl_sq] at h2
  rcases eq_or_lt_of_le (norm_nonneg (curl s)) with h0 | h0
  · rw [← h0, zero_pow two_ne_zero]; positivity
  · have h3 : 0 < ‖curl s‖ ^ 2 := by positivity
    exact le_of_mul_le_mul_right (by nlinarith) h3

/-- `|(α + β C*C) s|² ≤ max(α², (α+2β)²)|s|²` for real `α`, `β`. -/
theorem norm_alpha_beta_sq_le (α β : ℝ) (s : Fam) :
    ‖(α : ℂ) • s + (β : ℂ) • LinearMap.adjoint curl (curl s)‖ ^ 2
      ≤ max (α ^ 2) ((α + 2 * β) ^ 2) * ‖s‖ ^ 2 := by
  have h1 : ⟪s, LinearMap.adjoint curl (curl s)⟫_ℂ = ((‖curl s‖ ^ 2 : ℝ) : ℂ) := by
    rw [LinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    norm_cast
  have h2 : (⟪(α : ℂ) • s, (β : ℂ) • LinearMap.adjoint curl (curl s)⟫_ℂ).re
      = α * β * ‖curl s‖ ^ 2 := by
    rw [inner_smul_left, inner_smul_right, h1, Complex.conj_ofReal, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  have h3 : ‖(α : ℂ) • s + (β : ℂ) • LinearMap.adjoint curl (curl s)‖ ^ 2
      = α ^ 2 * ‖s‖ ^ 2 + (2 * α * β + 2 * β ^ 2) * ‖curl s‖ ^ 2 := by
    rw [@norm_add_sq ℂ, RCLike.re_to_complex, h2, norm_smul, norm_smul, mul_pow, mul_pow,
      norm_adjoint_curl_sq, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs]
    ring
  have h4 := norm_curl_sq_le s
  have h5 := sq_nonneg ‖curl s‖
  have h6 := le_max_left (α ^ 2) ((α + 2 * β) ^ 2)
  have h7 := le_max_right (α ^ 2) ((α + 2 * β) ^ 2)
  rw [h3]
  nlinarith [mul_le_mul_of_nonneg_right h6 (sub_nonneg.mpr h4),
    mul_le_mul_of_nonneg_right h7 h5]

/-- The eigenvalues of `C*C` are 0 and 2. -/
theorem hasEigenvalue_adjoint_curl_curl (μ : ℂ) :
    Module.End.HasEigenvalue (LinearMap.adjoint curl ∘ₗ curl) μ ↔ μ = 0 ∨ μ = 2 := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    have h1 : LinearMap.adjoint curl (curl v) = μ • v := hv.apply_eq_smul
    have h2 : (μ * μ) • v = (2 * μ) • v := by
      have h3 : LinearMap.adjoint curl (curl (LinearMap.adjoint curl (curl v)))
          = (2 * μ) • v := by
        rw [curl_adjoint_curl, map_smul, h1, smul_smul]
      have h3' : LinearMap.adjoint curl (curl (LinearMap.adjoint curl (curl v)))
          = (μ * μ) • v := by
        rw [h1, map_smul, map_smul, h1, smul_smul]
      exact h3'.symm.trans h3
    have h4 : μ * μ = 2 * μ := smul_left_injective ℂ hv.2 h2
    have h5 : μ * (μ - 2) = 0 := by linear_combination h4
    rcases mul_eq_zero.mp h5 with h6 | h6
    · exact Or.inl h6
    · exact Or.inr (sub_eq_zero.mp h6)
  · rintro (rfl | rfl)
    · refine Module.End.hasEigenvalue_of_hasEigenvector
        (x := famMat.symm (1 : Mat)) ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
      · have : curl (famMat.symm (1 : Mat)) = 0 := by
          ext i
          fin_cases i <;> simp [curl_apply, famMat_symm_apply', one_apply]
        rw [LinearMap.comp_apply, this, map_zero, zero_smul]
      · intro h
        have := congrArg (fun z : Fam => z (0, 0)) h
        simp [famMat_symm_apply'] at this
    · refine Module.End.hasEigenvalue_of_hasEigenvector
        (x := LinearMap.adjoint curl (EuclideanSpace.single 0 1))
        ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
      · rw [LinearMap.comp_apply, curl_adjoint_curl, map_smul]
      · intro h
        have := norm_adjoint_curl_sq (EuclideanSpace.single 0 1)
        rw [h] at this
        simp at this

/-! ## (d) `N_k` -/

lemma norm_Jmat_mulVec_le (w : Vec) : ‖Matrix.toEuclideanLin Jmat w‖ ≤ 1 * ‖w‖ := by
  rw [one_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have h : Matrix.toEuclideanLin Jmat w = WithLp.toLp 2 ![-w 1, w 0, 0] := by
    ext i
    show (Jmat *ᵥ w.ofLp) i = _
    fin_cases i <;> simp [Jmat, mulVec, dotProduct, Fin.sum_univ_three]
  rw [h, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three]
  linarith [sq_nonneg ‖w 2‖]

lemma opNorm_Jmat_le : opNorm Jmat ≤ 1 := opNorm_le zero_le_one norm_Jmat_mulVec_le

lemma norm_I_mul_intCast (k : ℤ) : ‖Complex.I * k‖ = |(k : ℝ)| := by
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]

/-- `|N_k w| ≥ (|k| − 1)|w|` on vectors, for every integer `k`. -/
theorem norm_Nvec_ge (k : ℤ) (w : Vec) : (|(k : ℝ)| - 1) * ‖w‖ ≤ ‖Nvec k w‖ := by
  have h : Nvec k w = (Complex.I * k) • w + Matrix.toEuclideanLin Jmat w := by
    ext i
    show (NvecMat k *ᵥ w.ofLp) i = (Complex.I * k) * w i + (Jmat *ᵥ w.ofLp) i
    rw [NvecMat, add_mulVec, smul_mulVec, one_mulVec]
    rfl
  have h1 := norm_le_add_norm_add ((Complex.I * k) • w) (Matrix.toEuclideanLin Jmat w)
  rw [← h, norm_smul, norm_I_mul_intCast] at h1
  have h2 := norm_Jmat_mulVec_le w
  linarith

/-- `|N_k s| ≥ (|k| − 2)₊|s|` on families, for every integer `k`. -/
theorem norm_Nfam_ge (k : ℤ) (s : Fam) : max (|(k : ℝ)| - 2) 0 * ‖s‖ ≤ ‖Nfam k s‖ := by
  have hJ : ∀ M : Mat, ‖famMat.symm (Jmat * M)‖ ≤ ‖famMat.symm M‖ := fun M =>
    (norm_famMat_mul_le _ _).trans
      ((mul_le_mul_of_nonneg_right opNorm_Jmat_le (norm_nonneg _)).trans_eq (one_mul _))
  have hs : famMat.symm (famMat s) = s := famMat.symm_apply_apply s
  have h1 : ‖famMat.symm (Jmat * famMat s)‖ ≤ ‖s‖ := (hJ _).trans_eq (by rw [hs])
  have h2 : ‖famMat.symm (famMat s * Jmatᵀ)‖ ≤ ‖s‖ := by
    have h : famMat s * Jmatᵀ = (Jmat * (famMat s)ᵀ)ᵀ := by
      rw [transpose_mul, transpose_transpose]
    rw [h, norm_famMat_transpose]
    exact (hJ _).trans_eq (by rw [norm_famMat_transpose, hs])
  have h3 : Nfam k s = (Complex.I * k) • s
      + (famMat.symm (Jmat * famMat s) + famMat.symm (famMat s * Jmatᵀ)) := by
    rw [Nfam_apply, map_add, map_add, map_smul, hs, add_assoc]
  have h4 := norm_le_add_norm_add ((Complex.I * k) • s)
    (famMat.symm (Jmat * famMat s) + famMat.symm (famMat s * Jmatᵀ))
  rw [← h3, norm_smul, norm_I_mul_intCast] at h4
  have h5 := norm_add_le (famMat.symm (Jmat * famMat s)) (famMat.symm (famMat s * Jmatᵀ))
  rcases le_total (|(k : ℝ)| - 2) 0 with h6 | h6
  · rw [max_eq_right h6, zero_mul]; exact norm_nonneg _
  · rw [max_eq_left h6]; linarith

lemma isUnit_det_NvecMat {k : ℤ} (hk : 2 ≤ |k|) : IsUnit (NvecMat k).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro a b hab
  have hk' : (2 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast hk
  have h0 : Nvec k (WithLp.toLp 2 (a - b)) = 0 := by
    ext i
    show (NvecMat k *ᵥ (a - b)) i = 0
    rw [mulVec_sub, hab, sub_self]
    rfl
  have h1 := norm_Nvec_ge k (WithLp.toLp 2 (a - b))
  rw [h0, norm_zero] at h1
  have h2 : ‖WithLp.toLp 2 (a - b)‖ = 0 :=
    le_antisymm (by nlinarith [norm_nonneg (WithLp.toLp 2 (a - b))]) (norm_nonneg _)
  have h3 := congrArg WithLp.ofLp (norm_eq_zero.mp h2)
  exact sub_eq_zero.mp h3

lemma NvecInv_Nvec {k : ℤ} (hk : 2 ≤ |k|) (w : Vec) : NvecInv k (Nvec k w) = w := by
  refine WithLp.ofLp_injective 2 ?_
  show (NvecMat k)⁻¹ *ᵥ (NvecMat k *ᵥ w.ofLp) = w.ofLp
  rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_det_NvecMat hk), one_mulVec]

lemma Nvec_NvecInv {k : ℤ} (hk : 2 ≤ |k|) (w : Vec) : Nvec k (NvecInv k w) = w := by
  refine WithLp.ofLp_injective 2 ?_
  show NvecMat k *ᵥ ((NvecMat k)⁻¹ *ᵥ w.ofLp) = w.ofLp
  rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_det_NvecMat hk), one_mulVec]

/-- `|N_k⁻¹| ≤ 1/(|k| − 1)` for `|k| ≥ 2`. -/
theorem norm_NvecInv_le {k : ℤ} (hk : 2 ≤ |k|) (w : Vec) :
    ‖NvecInv k w‖ ≤ ‖w‖ / (|(k : ℝ)| - 1) := by
  have hk' : (2 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast hk
  have h := norm_Nvec_ge k (NvecInv k w)
  rw [Nvec_NvecInv hk] at h
  rw [le_div_iff₀ (by linarith), mul_comm]
  exact h

/-- `N_k` is skew-Hermitian, so normal. -/
lemma conjTranspose_NvecMat (k : ℤ) : (NvecMat k)ᴴ = -NvecMat k := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [NvecMat, Jmat, conjTranspose_apply, one_apply]

/-- The eigenvalues `i(k+μ)`, `μ = 0, 1, −1`, on vectors, with their eigenvectors. -/
lemma Jmat_eigen :
    Jmat *ᵥ ![0, 0, 1] = (Complex.I * 0) • ![0, 0, 1] ∧
    Jmat *ᵥ ![1, -Complex.I, 0] = (Complex.I * 1) • ![1, -Complex.I, 0] ∧
    Jmat *ᵥ ![1, Complex.I, 0] = (Complex.I * -1) • ![1, Complex.I, 0] := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [Jmat, mulVec, dotProduct, Fin.sum_univ_three]

lemma Nvec_eigen (k : ℤ) {μ : ℂ} {a : Fin 3 → ℂ} (ha : Jmat *ᵥ a = (Complex.I * μ) • a) :
    Nvec k (WithLp.toLp 2 a) = (Complex.I * (k + μ)) • WithLp.toLp 2 a := by
  refine WithLp.ofLp_injective 2 ?_
  show NvecMat k *ᵥ a = (Complex.I * (k + μ)) • a
  rw [NvecMat, add_mulVec, smul_mulVec, one_mulVec, ha, ← add_smul, ← mul_add]

/-- On families the eigenvalues are `i(k+μ+ν)`, with the nine products of the eigenvectors. -/
lemma Nfam_eigen (k : ℤ) {μ ν : ℂ} {a b : Fin 3 → ℂ} (ha : Jmat *ᵥ a = (Complex.I * μ) • a)
    (hb : Jmat *ᵥ b = (Complex.I * ν) • b) :
    Nfam k (famMat.symm (vecMulVec a b))
      = (Complex.I * (k + μ + ν)) • famMat.symm (vecMulVec a b) := by
  rw [Nfam_apply, LinearEquiv.apply_symm_apply, ← map_smul]
  congr 1
  rw [mul_vecMulVec, vecMulVec_mul, vecMul_transpose, ha, hb, smul_vecMulVec, vecMulVec_smul,
    ← add_smul, ← add_smul, ← mul_add, ← mul_add]

/-! ## All of step 1 (a) to (e) -/

/-- `Common/CellForm.md`, step 1 (a) to (e). -/
theorem constants :
    -- (a)
    (∀ (G : Mat) (c : Vec), ‖Lpot G c‖ ≤ 3 / √2 * opNorm G * ‖c‖) ∧
    (∀ (G : Mat) (s : Fam), ‖LpotT G s‖ ≤ 3 / √2 * opNorm G * ‖s‖) ∧
    -- (b)
    (∀ A : Matrix (Fin 3) (Fin 3) ℝ, A.trace = 0 → ∀ c : Vec,
      ‖Lpot (ofRealMat A) c‖ ≤ √(7 / 2) * opNorm (ofRealMat A) * ‖c‖) ∧
    -- (c)
    curl ∘ₗ LinearMap.adjoint curl = (2 : ℂ) • LinearMap.id ∧
    (∀ s : Fam, ‖curl s‖ ^ 2 ≤ 2 * ‖s‖ ^ 2) ∧
    (∀ w : Vec, ‖LinearMap.adjoint curl w‖ ^ 2 = 2 * ‖w‖ ^ 2) ∧
    (∀ μ : ℂ, Module.End.HasEigenvalue (LinearMap.adjoint curl ∘ₗ curl) μ ↔ μ = 0 ∨ μ = 2) ∧
    (∀ (α β : ℝ) (s : Fam), ‖(α : ℂ) • s + (β : ℂ) • LinearMap.adjoint curl (curl s)‖ ^ 2
      ≤ max (α ^ 2) ((α + 2 * β) ^ 2) * ‖s‖ ^ 2) ∧
    -- (d)
    (∀ (k : ℤ) (w : Vec), (|(k : ℝ)| - 1) * ‖w‖ ≤ ‖Nvec k w‖) ∧
    (∀ (k : ℤ) (s : Fam), max (|(k : ℝ)| - 2) 0 * ‖s‖ ≤ ‖Nfam k s‖) ∧
    (∀ k : ℤ, 2 ≤ |k| → ∀ w : Vec, NvecInv k (Nvec k w) = w ∧ Nvec k (NvecInv k w) = w ∧
      ‖NvecInv k w‖ ≤ ‖w‖ / (|(k : ℝ)| - 1)) ∧
    -- (e)
    (∀ r₁ r₂ : ℝ, r₁ < r₂ →
      (∃ b, IsOrthonormalSystem r₁ r₂ b ∧ ∀ i, 0 < (b i).leadingCoeff) ∧
      ∀ b, IsOrthonormalSystem r₁ r₂ b → (∀ i, 0 < (b i).leadingCoeff) → ∀ i, 1 ≤ i →
        ip r₁ r₂ (X * b (i - 1)) (b i) = √(topCoef r₁ r₂ i) ∧
        (∀ j, i < j → ip r₁ r₂ (X * b (i - 1)) (b j) = 0) ∧
        X * b (i - 1) = ∑ j ∈ range (i + 1), C (ip r₁ r₂ (X * b (i - 1)) (b j)) * b j) := by
  refine ⟨norm_Lpot_le, norm_LpotT_le, norm_Lpot_le_real, curl_comp_adjoint, norm_curl_sq_le,
    norm_adjoint_curl_sq, hasEigenvalue_adjoint_curl_curl, norm_alpha_beta_sq_le, norm_Nvec_ge,
    norm_Nfam_ge, fun k hk w => ⟨NvecInv_Nvec hk w, Nvec_NvecInv hk w, norm_NvecInv_le hk w⟩,
    fun r₁ r₂ h => ⟨⟨legendre r₁ r₂, isOrthonormalSystem_legendre h, leadingCoeff_legendre_pos h⟩,
      fun b hb hpos i hi => ?_⟩⟩
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  exact ⟨ip_X_mul h hb hpos n, fun j hj => ip_X_mul_of_lt hb hj,
    system_expand hb (le_of_eq (natDegree_X_mul_system hb n))⟩

end

end Common.CellForm

#print axioms Common.CellForm.constants
