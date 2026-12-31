import Audit.Common.CellForm.Statements
import Audit.Common.CellForm.ProofBandLabelsCont
import Audit.Common.CellForm.HelpParseval

/-!
# Helpers for `off_labels`: one shift at one point

Sums of waves, the bounds at one angle, and the pairing of the real fields of one shift with finitely many labels.
-/

namespace Common.CellForm.OffP

open MeasureTheory Set Matrix Finset UnitAddTorus Common.CellForm.BandCont
open scoped ComplexConjugate InnerProductSpace ENNReal

noncomputable section

/-! ## Waves -/

lemma wave_add (a b : Label) (θ : Ang) : wave (a + b) θ = wave a θ * wave b θ := by
  have e : mode (a + b) = mode a + mode b := by
    funext i; fin_cases i <;> simp [mode]
  unfold wave
  rw [e, mFourier_add]

lemma integral_conj_wave_mul (ι k : Label) :
    ∫ θ, conj (wave ι θ) * wave k θ ∂angVol = if k = ι then 1 else 0 := by
  have h := Pars.coeff_wave_smul (E' := ℂ) k ι 1
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
  show conj (wave ι θ) * wave k θ = mFourier (-mode ι) θ • (wave k θ • (1 : ℂ))
  rw [mFourier_neg, smul_eq_mul, smul_eq_mul, mul_one]
  rfl

lemma integrable_ang {E : Type*} [NormedAddCommGroup E] {f : Ang → E} (hf : Continuous f) : Integrable f angVol :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- The mean of the product of two finite sums of waves. -/
lemma pair_waves {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {κ : Type*} (R : Finset Label)
    (u : Label → E) (s : Finset κ) (q : κ → Label) (v : κ → E) :
    ∫ θ, ⟪∑ ι ∈ R, wave ι θ • u ι, ∑ p ∈ s, wave (q p) θ • v p⟫_ℂ ∂angVol
      = ∑ p ∈ s, if q p ∈ R then ⟪u (q p), v p⟫_ℂ else 0 := by
  have e : ∀ θ : Ang, ⟪∑ ι ∈ R, wave ι θ • u ι, ∑ p ∈ s, wave (q p) θ • v p⟫_ℂ
      = ∑ p ∈ s, ∑ ι ∈ R, (conj (wave ι θ) * wave (q p) θ) * ⟪u ι, v p⟫_ℂ := by
    intro θ
    rw [inner_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_inner]
    refine sum_congr rfl fun ι _ => ?_
    rw [inner_smul_left, inner_smul_right]
    ring
  have hi : ∀ (p : κ) (ι : Label),
      Integrable (fun θ => (conj (wave ι θ) * wave (q p) θ) * ⟪u ι, v p⟫_ℂ) angVol := fun p ι =>
    integrable_ang (((Complex.continuous_conj.comp (Pars.continuous_wave ι)).mul
      (Pars.continuous_wave (q p))).mul continuous_const)
  simp only [e]
  rw [integral_finsetSum s fun p _ => integrable_finsetSum R fun ι _ => hi p ι]
  refine sum_congr rfl fun p _ => ?_
  rw [integral_finsetSum R fun ι _ => hi p ι]
  simp only [integral_mul_const, integral_conj_wave_mul, ite_mul, one_mul, zero_mul]
  exact sum_ite_eq R (q p) fun ι => ⟪u ι, v p⟫_ℂ

/-! ## Bounds at one angle -/

lemma amgm (t x y : ℝ) (ht : 0 < t) : 2 * x * y ≤ t * x ^ 2 + y ^ 2 / t := by
  have h : 0 ≤ (t * x - y) ^ 2 / t := div_nonneg (sq_nonneg _) ht.le
  have e : (t * x - y) ^ 2 / t = t * x ^ 2 + y ^ 2 / t - 2 * x * y := by
    field_simp
    ring
  linarith

/-- The density `c_ω|ω|² + c_s|s|² + c_v|v|²`. -/
def dens (c : ℝ × ℝ × ℝ) (s : Fam) (v : Vec) : ℝ := c.1 * ‖curl s‖ ^ 2 + c.2.1 * ‖s‖ ^ 2 + c.2.2 * ‖v‖ ^ 2

/-- The potential at one angle: what `X` costs with `β`, and the other side with `1/β`. -/
lemma pot_bound (S G : Mat) (sB sX : Fam) (vB vX : Vec) {Sd Gd κ β ℓ : ℝ} (hSd : 0 ≤ Sd) (hGd : 0 ≤ Gd)
    (hκ : 0 ≤ κ) (hβ : 0 < β) (hℓ : 0 < ℓ) (hS : opNorm S ≤ Sd) (hG : opNorm G ≤ Gd)
    (hk : 9 / 2 ≤ κ ^ 2 ∨ (7 / 2 ≤ κ ^ 2 ∧ G.trace = 0)) :
    -(dens (β * Sd, β * κ * Gd * ℓ / 2, β * κ * Gd / (2 * ℓ)) sX vX
        + dens (Sd / β, κ * Gd * ℓ / (2 * β), κ * Gd / (2 * β * ℓ)) sB vB)
      ≤ 2 * (⟪sB, -(LinearMap.adjoint curl (Matrix.toEuclideanLin S (curl sX))) + (1 / 2 : ℂ) • Lpot G vX⟫_ℂ
          + (1 / 2 : ℂ) * ⟪vB, LpotT G sX⟫_ℂ).re := by
  have hL : (∀ c : Vec, ‖Lpot G c‖ ≤ κ * Gd * ‖c‖) ∧ (∀ s : Fam, ‖LpotT G s‖ ≤ κ * Gd * ‖s‖) := by
    have hg := opNorm_nonneg G
    rcases hk with h | ⟨h, htr⟩
    · have h3 : 3 / √2 ≤ κ := by
        refine (sq_le_sq₀ (by positivity) hκ).mp ?_
        rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        linarith
      have hm : 3 / √2 * opNorm G ≤ κ * Gd := mul_le_mul h3 hG hg hκ
      exact ⟨fun c => (norm_Lpot_le G c).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _)),
        fun s => (norm_LpotT_le G s).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _))⟩
    · have h3 : √(7 / 2) ≤ κ := by
        rw [Real.sqrt_le_left hκ]; exact h
      have hm : √(7 / 2) * opNorm G ≤ κ * Gd := mul_le_mul h3 hG hg hκ
      refine ⟨fun c => (norm_Lpot_le_traceless G htr c).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _)),
        fun s => ?_⟩
      exact (norm_transpose_le (Lpot G) (LpotT G) (sum_mul_Lpot G) (mul_nonneg (Real.sqrt_nonneg _) hg)
        (norm_Lpot_le_traceless G htr) s).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _))
  have hκG : 0 ≤ κ * Gd := mul_nonneg hκ hGd
  have b1 : |(⟪sB, LinearMap.adjoint curl (Matrix.toEuclideanLin S (curl sX))⟫_ℂ).re|
      ≤ Sd * ‖curl sB‖ * ‖curl sX‖ := by
    rw [LinearMap.adjoint_inner_right]
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    have h := (norm_mulVec_le S (curl sX)).trans (mul_le_mul_of_nonneg_right hS (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq (by ring)
  have b2 : |(⟪sB, Lpot G vX⟫_ℂ).re| ≤ κ * Gd * ‖sB‖ * ‖vX‖ := by
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    exact (mul_le_mul_of_nonneg_left (hL.1 vX) (norm_nonneg _)).trans_eq (by ring)
  have b3 : |(⟪vB, LpotT G sX⟫_ℂ).re| ≤ κ * Gd * ‖vB‖ * ‖sX‖ := by
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    exact (mul_le_mul_of_nonneg_left (hL.2 sX) (norm_nonneg _)).trans_eq (by ring)
  have e : (⟪sB, -(LinearMap.adjoint curl (Matrix.toEuclideanLin S (curl sX))) + (1 / 2 : ℂ) • Lpot G vX⟫_ℂ
        + (1 / 2 : ℂ) * ⟪vB, LpotT G sX⟫_ℂ).re
      = -(⟪sB, LinearMap.adjoint curl (Matrix.toEuclideanLin S (curl sX))⟫_ℂ).re
        + 1 / 2 * (⟪sB, Lpot G vX⟫_ℂ).re + 1 / 2 * (⟪vB, LpotT G sX⟫_ℂ).re := by
    rw [inner_add_right, inner_neg_right, inner_smul_right, Complex.add_re, Complex.add_re, Complex.neg_re]
    have h2 : ∀ z : ℂ, ((1 / 2 : ℂ) * z).re = 1 / 2 * z.re := fun z => by
      simp [Complex.mul_re]
    rw [h2, h2]
  have m1 := mul_le_mul_of_nonneg_left (amgm β ‖curl sX‖ ‖curl sB‖ hβ) hSd
  have m2 := mul_le_mul_of_nonneg_left (amgm (β / ℓ) ‖vX‖ ‖sB‖ (div_pos hβ hℓ)) (div_nonneg hκG zero_le_two)
  have m3 := mul_le_mul_of_nonneg_left (amgm (β * ℓ) ‖sX‖ ‖vB‖ (mul_pos hβ hℓ)) (div_nonneg hκG zero_le_two)
  have f : dens (β * Sd, β * κ * Gd * ℓ / 2, β * κ * Gd / (2 * ℓ)) sX vX
        + dens (Sd / β, κ * Gd * ℓ / (2 * β), κ * Gd / (2 * β * ℓ)) sB vB
      = Sd * (β * ‖curl sX‖ ^ 2 + ‖curl sB‖ ^ 2 / β)
        + κ * Gd / 2 * (β / ℓ * ‖vX‖ ^ 2 + ‖sB‖ ^ 2 / (β / ℓ))
        + κ * Gd / 2 * (β * ℓ * ‖sX‖ ^ 2 + ‖vB‖ ^ 2 / (β * ℓ)) := by
    unfold dens
    simp only [div_div_eq_mul_div]
    ring
  rw [e, f]
  have c1 := (abs_le.1 b1).2
  have c2 := (abs_le.1 b2).1
  have c3 := (abs_le.1 b3).1
  linarith

/-- `‖a × b‖ ≤ ‖a‖‖b‖` for complex vectors. -/
lemma norm_vcross_le (a b : Vec) : ‖vcross a b‖ ≤ ‖a‖ * ‖b‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  have key : (‖a‖ * ‖b‖) ^ 2 = ‖vcross a b‖ ^ 2 + ‖∑ k, a k * conj (b k)‖ ^ 2 := by
    rw [mul_pow]
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Complex.sq_norm, Complex.normSq_apply]
    simp only [vcross, cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [key]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- `φ̄·(ω × W) = conj(W̄ × φ)·ω`. -/
lemma inner_vcross_W (W φ ω : Vec) : ⟪vcross (vconj W) φ, ω⟫_ℂ = ⟪φ, vcross ω W⟫_ℂ := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, vcross, vconj, cross_apply]
  ring

/-- `φ̄·(O × v) = conj(φ × Ō)·v`. -/
lemma inner_vcross_O (O φ v : Vec) : ⟪vcross φ (vconj O), v⟫_ℂ = ⟪φ, vcross O v⟫_ℂ := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, vcross, vconj, cross_apply]
  ring

/-- The rows at one angle. -/
lemma row_bound (φ ω v W O : Vec) {Wd Od Υ : ℝ} (hΥ : 0 < Υ) (hW : ‖W‖ ≤ Wd) (hO : ‖O‖ ≤ Od) :
    -(‖φ‖ ^ 2 / Υ + dens (2 * Υ * Wd ^ 2, 0, 2 * Υ * Od ^ 2) 0 0
        + (2 * Υ * Wd ^ 2 * ‖ω‖ ^ 2 + 2 * Υ * Od ^ 2 * ‖v‖ ^ 2))
      ≤ 2 * (⟪φ, vcross ω W + vcross O v⟫_ℂ).re := by
  have z : dens (2 * Υ * Wd ^ 2, 0, 2 * Υ * Od ^ 2) 0 0 = 0 := by simp [dens]
  have hn : ‖vcross ω W + vcross O v‖ ≤ Wd * ‖ω‖ + Od * ‖v‖ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_vcross_le _ _).trans
        ((mul_le_mul_of_nonneg_left hW (norm_nonneg _)).trans_eq (mul_comm _ _))
    · exact (norm_vcross_le _ _).trans (mul_le_mul_of_nonneg_right hO (norm_nonneg _))
  have h1 : |(⟪φ, vcross ω W + vcross O v⟫_ℂ).re| ≤ ‖φ‖ * (Wd * ‖ω‖ + Od * ‖v‖) :=
    (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left hn (norm_nonneg _)))
  have h2 := amgm (1 / Υ) ‖φ‖ (Wd * ‖ω‖ + Od * ‖v‖) (one_div_pos.2 hΥ)
  have e1 : 1 / Υ * ‖φ‖ ^ 2 = ‖φ‖ ^ 2 / Υ := by ring
  have e2 : (Wd * ‖ω‖ + Od * ‖v‖) ^ 2 / (1 / Υ) = Υ * (Wd * ‖ω‖ + Od * ‖v‖) ^ 2 := by
    rw [div_div_eq_mul_div, div_one, mul_comm]
  have h3 : Υ * (Wd * ‖ω‖ + Od * ‖v‖) ^ 2 ≤ 2 * Υ * Wd ^ 2 * ‖ω‖ ^ 2 + 2 * Υ * Od ^ 2 * ‖v‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left (add_sq_le (a := Wd * ‖ω‖) (b := Od * ‖v‖)) hΥ.le
    exact this.trans_eq (by ring)
  rw [e1, e2] at h2
  have c := (abs_le.1 h1).1
  rw [z]
  linarith

/-! ## Finite sums of waves -/

lemma toEuclideanLin_sum_wave (H J : Finset Label) (S : Label → Mat) (w : Label → Vec) (θ : Ang) :
    Matrix.toEuclideanLin (∑ a ∈ H, wave a θ • S a) (∑ j ∈ J, wave j θ • w j)
      = ∑ p ∈ H ×ˢ J, wave (p.2 + p.1) θ • Matrix.toEuclideanLin (S p.1) (w p.2) := by
  rw [sum_product, sum_comm, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul, map_sum, LinearMap.sum_apply, smul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [map_smul, LinearMap.smul_apply, smul_smul, ← wave_add]

lemma Lpot_sum_wave (H J : Finset Label) (G : Label → Mat) (w : Label → Vec) (θ : Ang) :
    Lpot (∑ a ∈ H, wave a θ • G a) (∑ j ∈ J, wave j θ • w j)
      = ∑ p ∈ H ×ˢ J, wave (p.2 + p.1) θ • Lpot (G p.1) (w p.2) := by
  rw [sum_product, sum_comm, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul, map_sum, LinearMap.sum_apply, smul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [map_smul, LinearMap.smul_apply, smul_smul, ← wave_add]

lemma LpotT_add_left (A B : Mat) (s : Fam) : LpotT (A + B) s = LpotT A s + LpotT B s := by
  ext k
  simp [LpotT_apply, add_mul, sum_add_distrib]

lemma LpotT_smul_left (c : ℂ) (A : Mat) (s : Fam) : LpotT (c • A) s = c • LpotT A s := by
  ext k
  simp [LpotT_apply, mul_sum, mul_assoc]

/-- `G ↦ 𝓛_Gᵀ s` as a linear map. -/
def LpotTL (s : Fam) : Mat →ₗ[ℂ] Vec where
  toFun A := LpotT A s
  map_add' A B := LpotT_add_left A B s
  map_smul' c A := LpotT_smul_left c A s

lemma LpotT_sum_wave (H J : Finset Label) (G : Label → Mat) (w : Label → Fam) (θ : Ang) :
    LpotT (∑ a ∈ H, wave a θ • G a) (∑ j ∈ J, wave j θ • w j)
      = ∑ p ∈ H ×ˢ J, wave (p.2 + p.1) θ • LpotT (G p.1) (w p.2) := by
  rw [map_sum, sum_product, sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul]
  have e : LpotT (∑ a ∈ H, wave a θ • G a) (w j) = ∑ a ∈ H, wave a θ • LpotT (G a) (w j) := by
    show LpotTL (w j) (∑ a ∈ H, wave a θ • G a) = _
    rw [map_sum]
    exact sum_congr rfl fun a _ => map_smul (LpotTL (w j)) _ _
  rw [e, smul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [smul_smul, wave_add]

/-- `a × b` as a bilinear map. -/
def vcrossL : Vec →ₗ[ℂ] Vec →ₗ[ℂ] Vec :=
  LinearMap.mk₂ ℂ vcross
    (fun a a' b => by ext k; fin_cases k <;> simp [vcross, cross_apply])
    (fun c a b => by ext k; fin_cases k <;> simp [vcross, cross_apply])
    (fun a b b' => by ext k; fin_cases k <;> simp [vcross, cross_apply] <;> ring)
    (fun c a b => by ext k; fin_cases k <;> simp [vcross, cross_apply])

lemma vcross_sum_wave (R H : Finset Label) (a b : Label → Vec) (θ : Ang) :
    vcross (∑ ι ∈ R, wave ι θ • a ι) (∑ h ∈ H, wave h θ • b h)
      = ∑ p ∈ R ×ˢ H, wave (p.1 + p.2) θ • vcross (a p.1) (b p.2) := by
  show vcrossL (∑ ι ∈ R, wave ι θ • a ι) (∑ h ∈ H, wave h θ • b h) = _
  rw [sum_product, sum_comm, map_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [map_smul, map_sum, LinearMap.sum_apply, smul_sum]
  refine sum_congr rfl fun ι _ => ?_
  rw [map_smul, LinearMap.smul_apply, smul_smul, wave_add, mul_comm (wave h θ)]
  rfl

lemma vcross_sum_wave' (R H : Finset Label) (a b : Label → Vec) (θ : Ang) :
    vcross (∑ h ∈ H, wave h θ • b h) (∑ ι ∈ R, wave ι θ • a ι)
      = ∑ p ∈ R ×ˢ H, wave (p.1 + p.2) θ • vcross (b p.2) (a p.1) := by
  show vcrossL (∑ h ∈ H, wave h θ • b h) (∑ ι ∈ R, wave ι θ • a ι) = _
  rw [sum_product, map_sum]
  refine sum_congr rfl fun ι _ => ?_
  rw [map_smul, map_sum, LinearMap.sum_apply, smul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [map_smul, LinearMap.smul_apply, smul_smul, ← wave_add]
  rfl

lemma integral_normSq_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (s : Finset Label) (A : Label → E) :
    ∫ θ, ‖∑ j ∈ s, wave j θ • A j‖ ^ 2 ∂angVol = ∑ j ∈ s, ‖A j‖ ^ 2 :=
  Pars.integral_normSq_trig s (fun j _ => A j) (0 : Pos)

lemma continuous_sum_wave {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (s : Finset Label) (A : Label → E) :
    Continuous fun θ => ∑ j ∈ s, wave j θ • A j :=
  continuous_finsetSum _ fun j _ => (Pars.continuous_wave j).smul continuous_const

lemma curl_sum_wave (s : Finset Label) (A : Label → Fam) (θ : Ang) :
    curl (∑ j ∈ s, wave j θ • A j) = ∑ j ∈ s, wave j θ • curl (A j) := by
  rw [map_sum]; simp only [map_smul]

lemma integral_dens_sum (c : ℝ × ℝ × ℝ) (s : Finset Label) (A : Label → Fam) (B : Label → Vec) :
    ∫ θ, dens c (∑ j ∈ s, wave j θ • A j) (∑ j ∈ s, wave j θ • B j) ∂angVol = ∑ j ∈ s, dens c (A j) (B j) := by
  have i1 : Integrable (fun θ => ‖∑ j ∈ s, wave j θ • curl (A j)‖ ^ 2) angVol :=
    integrable_ang ((continuous_sum_wave s _).norm.pow 2)
  have i2 : Integrable (fun θ => ‖∑ j ∈ s, wave j θ • A j‖ ^ 2) angVol :=
    integrable_ang ((continuous_sum_wave s _).norm.pow 2)
  have i3 : Integrable (fun θ => ‖∑ j ∈ s, wave j θ • B j‖ ^ 2) angVol :=
    integrable_ang ((continuous_sum_wave s _).norm.pow 2)
  have j1 : Integrable (fun θ => c.1 * ‖∑ j ∈ s, wave j θ • curl (A j)‖ ^ 2
      + c.2.1 * ‖∑ j ∈ s, wave j θ • A j‖ ^ 2) angVol := (i1.const_mul _).add (i2.const_mul _)
  unfold dens
  simp only [curl_sum_wave]
  rw [integral_add j1 (i3.const_mul _), integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul, integral_normSq_sum, integral_normSq_sum, integral_normSq_sum,
    sum_add_distrib, sum_add_distrib, mul_sum, mul_sum, mul_sum]

lemma integrable_dens_sum (c : ℝ × ℝ × ℝ) (s : Finset Label) (A : Label → Fam) (B : Label → Vec) :
    Integrable (fun θ => dens c (∑ j ∈ s, wave j θ • A j) (∑ j ∈ s, wave j θ • B j)) angVol := by
  refine integrable_ang ?_
  unfold dens
  exact ((continuous_const.mul (((LinearMap.continuous_of_finiteDimensional curl).comp
    (continuous_sum_wave s A)).norm.pow 2)).add
    (continuous_const.mul ((continuous_sum_wave s A).norm.pow 2))).add
    (continuous_const.mul ((continuous_sum_wave s B).norm.pow 2))

/-! ## One shift, at one point -/

/-- The matrix part and the targets `R`, at one point: the real fields of the harmonics `H`. -/
lemma point_pot (H J R : Finset Label) (S G : Label → Mat) (uS : Label → Fam) (uV : Label → Vec)
    (xS : Label → Fam) (xV : Label → Vec) {Sd Gd κ β ℓ : ℝ} (hSd : 0 ≤ Sd) (hGd : 0 ≤ Gd) (hκ : 0 ≤ κ)
    (hβ : 0 < β) (hℓ : 0 < ℓ) (hS : ∀ θ : Ang, opNorm (∑ a ∈ H, wave a θ • S a) ≤ Sd)
    (hG : ∀ θ : Ang, opNorm (∑ a ∈ H, wave a θ • G a) ≤ Gd)
    (hk : 9 / 2 ≤ κ ^ 2 ∨ (7 / 2 ≤ κ ^ 2 ∧ ∀ θ : Ang, (∑ a ∈ H, wave a θ • G a).trace = 0)) :
    -((∑ j ∈ J, dens (β * Sd, β * κ * Gd * ℓ / 2, β * κ * Gd / (2 * ℓ)) (xS j) (xV j))
        + ∑ ι ∈ R, dens (Sd / β, κ * Gd * ℓ / (2 * β), κ * Gd / (2 * β * ℓ)) (uS ι) (uV ι))
      ≤ 2 * (∑ j ∈ J, ∑ a ∈ H, if j + a ∈ R then
          ⟪uS (j + a), -(LinearMap.adjoint curl (Matrix.toEuclideanLin (S a) (curl (xS j))))
              + (1 / 2 : ℂ) • Lpot (G a) (xV j)⟫_ℂ
            + (1 / 2 : ℂ) * ⟪uV (j + a), LpotT (G a) (xS j)⟫_ℂ else 0).re := by
  set A1 : Ang → Fam := fun θ => -(LinearMap.adjoint curl (Matrix.toEuclideanLin (∑ a ∈ H, wave a θ • S a)
      (curl (∑ j ∈ J, wave j θ • xS j))))
    + (1 / 2 : ℂ) • Lpot (∑ a ∈ H, wave a θ • G a) (∑ j ∈ J, wave j θ • xV j) with hA1
  set D1 : Ang → Vec := fun θ => LpotT (∑ a ∈ H, wave a θ • G a) (∑ j ∈ J, wave j θ • xS j) with hD1
  set vA : Label × Label → Fam := fun p =>
    -(LinearMap.adjoint curl (Matrix.toEuclideanLin (S p.1) (curl (xS p.2))))
      + (1 / 2 : ℂ) • Lpot (G p.1) (xV p.2) with hvA
  have eA : ∀ θ, A1 θ = ∑ p ∈ H ×ˢ J, wave (p.2 + p.1) θ • vA p := by
    intro θ
    simp only [hA1, hvA, curl_sum_wave, toEuclideanLin_sum_wave, Lpot_sum_wave]
    rw [map_sum, smul_sum, ← sum_neg_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [map_smul, smul_add, smul_neg, smul_comm (1 / 2 : ℂ)]
  have eD : ∀ θ, D1 θ = ∑ p ∈ H ×ˢ J, wave (p.2 + p.1) θ • LpotT (G p.1) (xS p.2) := by
    intro θ
    simp only [hD1, LpotT_sum_wave]
  set Us : Ang → Fam := fun θ => ∑ ι ∈ R, wave ι θ • uS ι with hUs
  set Uv : Ang → Vec := fun θ => ∑ ι ∈ R, wave ι θ • uV ι with hUv
  have cA : Continuous A1 :=
    (continuous_finsetSum (H ×ˢ J) fun p _ => (Pars.continuous_wave (p.2 + p.1)).smul
      (continuous_const (y := vA p))).congr fun θ => (eA θ).symm
  have cD : Continuous D1 :=
    (continuous_finsetSum (H ×ˢ J) fun p _ => (Pars.continuous_wave (p.2 + p.1)).smul
      (continuous_const (y := LpotT (G p.1) (xS p.2)))).congr fun θ => (eD θ).symm
  have i1 : Integrable (fun θ => ⟪Us θ, A1 θ⟫_ℂ) angVol :=
    integrable_ang ((continuous_sum_wave R uS).inner cA)
  have i2 : Integrable (fun θ => ⟪Uv θ, D1 θ⟫_ℂ) angVol :=
    integrable_ang ((continuous_sum_wave R uV).inner cD)
  have p1 : ∫ θ, ⟪Us θ, A1 θ⟫_ℂ ∂angVol
      = ∑ p ∈ H ×ˢ J, if p.2 + p.1 ∈ R then ⟪uS (p.2 + p.1), vA p⟫_ℂ else 0 := by
    simp only [hUs, eA]
    exact pair_waves R uS (H ×ˢ J) (fun p => p.2 + p.1) vA
  have p2 : ∫ θ, ⟪Uv θ, D1 θ⟫_ℂ ∂angVol
      = ∑ p ∈ H ×ˢ J, if p.2 + p.1 ∈ R then ⟪uV (p.2 + p.1), LpotT (G p.1) (xS p.2)⟫_ℂ else 0 := by
    simp only [hUv, eD]
    exact pair_waves R uV (H ×ˢ J) (fun p => p.2 + p.1) fun p => LpotT (G p.1) (xS p.2)
  have i3 : Integrable (fun θ => ⟪Us θ, A1 θ⟫_ℂ + (1 / 2 : ℂ) * ⟪Uv θ, D1 θ⟫_ℂ) angVol :=
    i1.add (i2.const_mul _)
  have esum : (∑ j ∈ J, ∑ a ∈ H, if j + a ∈ R then
        ⟪uS (j + a), -(LinearMap.adjoint curl (Matrix.toEuclideanLin (S a) (curl (xS j))))
            + (1 / 2 : ℂ) • Lpot (G a) (xV j)⟫_ℂ
          + (1 / 2 : ℂ) * ⟪uV (j + a), LpotT (G a) (xS j)⟫_ℂ else 0)
      = ∫ θ, (⟪Us θ, A1 θ⟫_ℂ + (1 / 2 : ℂ) * ⟪Uv θ, D1 θ⟫_ℂ) ∂angVol := by
    rw [integral_add i1 (i2.const_mul _), integral_const_mul, p1, p2, sum_product, sum_product, sum_comm,
      mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    dsimp only
    split_ifs
    · rfl
    · simp
  have hre : (∫ θ, (⟪Us θ, A1 θ⟫_ℂ + (1 / 2 : ℂ) * ⟪Uv θ, D1 θ⟫_ℂ) ∂angVol).re
      = ∫ θ, (⟪Us θ, A1 θ⟫_ℂ + (1 / 2 : ℂ) * ⟪Uv θ, D1 θ⟫_ℂ).re ∂angVol := (integral_re i3).symm
  rw [esum, hre, ← integral_const_mul]
  set cX : ℝ × ℝ × ℝ := (β * Sd, β * κ * Gd * ℓ / 2, β * κ * Gd / (2 * ℓ)) with hcX
  set cP : ℝ × ℝ × ℝ := (Sd / β, κ * Gd * ℓ / (2 * β), κ * Gd / (2 * β * ℓ)) with hcP
  have k1 := integrable_dens_sum cX J xS xV
  have k2 := integrable_dens_sum cP R uS uV
  have k3 : Integrable (fun θ => -(dens cX (∑ j ∈ J, wave j θ • xS j) (∑ j ∈ J, wave j θ • xV j)
      + dens cP (Us θ) (Uv θ))) angVol := (k1.add k2).neg
  have k4 : Integrable (fun θ => 2 * (⟪Us θ, A1 θ⟫_ℂ + (1 / 2 : ℂ) * ⟪Uv θ, D1 θ⟫_ℂ).re) angVol :=
    i3.re.const_mul 2
  have hpt : ∀ θ, -(dens cX (∑ j ∈ J, wave j θ • xS j) (∑ j ∈ J, wave j θ • xV j) + dens cP (Us θ) (Uv θ))
      ≤ 2 * (⟪Us θ, A1 θ⟫_ℂ + (1 / 2 : ℂ) * ⟪Uv θ, D1 θ⟫_ℂ).re := fun θ =>
    pot_bound _ _ (Us θ) (∑ j ∈ J, wave j θ • xS j) (Uv θ) (∑ j ∈ J, wave j θ • xV j) hSd hGd hκ hβ hℓ
      (hS θ) (hG θ) (hk.imp id fun h => ⟨h.1, h.2 θ⟩)
  have h := integral_mono k3 k4 hpt
  have e1 : ∫ θ, -(dens cX (∑ j ∈ J, wave j θ • xS j) (∑ j ∈ J, wave j θ • xV j) + dens cP (Us θ) (Uv θ))
        ∂angVol = -((∑ j ∈ J, dens cX (xS j) (xV j)) + ∑ ι ∈ R, dens cP (uS ι) (uV ι)) := by
    rw [integral_neg, integral_add k1 k2, integral_dens_sum, integral_dens_sum]
  rw [e1] at h
  exact h

/-- The rows `I` and the targets `R`, at one point. -/
lemma point_row (H I R : Finset Label) (W O : Label → Vec) (φ : Label → Vec) (uS : Label → Fam)
    (uV : Label → Vec) {Wd Od Υ : ℝ} (hΥ : 0 < Υ) (hW : ∀ θ : Ang, ‖∑ a ∈ H, wave a θ • W a‖ ≤ Wd)
    (hO : ∀ θ : Ang, ‖∑ a ∈ H, wave a θ • O a‖ ≤ Od) :
    -((∑ i ∈ I, ‖φ i‖ ^ 2 / Υ) + ∑ ι ∈ R, dens (2 * Υ * Wd ^ 2, 0, 2 * Υ * Od ^ 2) (uS ι) (uV ι))
      ≤ 2 * (∑ i ∈ I, ∑ a ∈ H, if i - a ∈ R then
          ⟪φ i, vcross (curl (uS (i - a))) (W a) + vcross (O a) (uV (i - a))⟫_ℂ else 0).re := by
  set Φ : Ang → Vec := fun θ => ∑ i ∈ I, wave i θ • φ i with hΦ
  set ω : Ang → Vec := fun θ => ∑ ι ∈ R, wave ι θ • curl (uS ι) with hω
  set v : Ang → Vec := fun θ => ∑ ι ∈ R, wave ι θ • uV ι with hv
  set Z : Ang → Vec := fun θ => vcross (ω θ) (∑ a ∈ H, wave a θ • W a) + vcross (∑ a ∈ H, wave a θ • O a) (v θ)
    with hZ
  set z : Label × Label → Vec := fun p => vcross (curl (uS p.1)) (W p.2) + vcross (O p.2) (uV p.1) with hz
  have eZ : ∀ θ, Z θ = ∑ p ∈ R ×ˢ H, wave (p.1 + p.2) θ • z p := by
    intro θ
    simp only [hZ, hω, hv, hz]
    rw [vcross_sum_wave, vcross_sum_wave', ← sum_add_distrib]
    simp only [smul_add]
  have cZ : Continuous Z :=
    (continuous_finsetSum (R ×ˢ H) fun p _ => (Pars.continuous_wave (p.1 + p.2)).smul
      (continuous_const (y := z p))).congr fun θ => (eZ θ).symm
  have i1 : Integrable (fun θ => ⟪Φ θ, Z θ⟫_ℂ) angVol :=
    integrable_ang ((continuous_sum_wave I φ).inner cZ)
  have esum : (∑ i ∈ I, ∑ a ∈ H, if i - a ∈ R then
        ⟪φ i, vcross (curl (uS (i - a))) (W a) + vcross (O a) (uV (i - a))⟫_ℂ else 0)
      = ∫ θ, ⟪Φ θ, Z θ⟫_ℂ ∂angVol := by
    have p1 : ∫ θ, ⟪Φ θ, Z θ⟫_ℂ ∂angVol
        = ∑ p ∈ R ×ˢ H, if p.1 + p.2 ∈ I then ⟪φ (p.1 + p.2), z p⟫_ℂ else 0 := by
      simp only [hΦ, eZ]
      exact pair_waves I φ (R ×ˢ H) (fun p => p.1 + p.2) z
    rw [p1, sum_product]
    exact (reindex_shift R I H fun ι i a => ⟪φ i, z (ι, a)⟫_ℂ).symm
  have k1 : Integrable (fun θ => ‖Φ θ‖ ^ 2) angVol := integrable_ang ((continuous_sum_wave I φ).norm.pow 2)
  set cW : ℝ × ℝ × ℝ := (2 * Υ * Wd ^ 2, 0, 2 * Υ * Od ^ 2) with hcW
  have k2 := integrable_dens_sum cW R uS uV
  have k3 : Integrable (fun θ => -(‖Φ θ‖ ^ 2 / Υ
      + dens cW (∑ ι ∈ R, wave ι θ • uS ι) (∑ ι ∈ R, wave ι θ • uV ι))) angVol := ((k1.div_const Υ).add k2).neg
  have k4 : Integrable (fun θ => 2 * (⟪Φ θ, Z θ⟫_ℂ).re) angVol := i1.re.const_mul 2
  have hpt : ∀ θ, -(‖Φ θ‖ ^ 2 / Υ + dens cW (∑ ι ∈ R, wave ι θ • uS ι) (∑ ι ∈ R, wave ι θ • uV ι))
      ≤ 2 * (⟪Φ θ, Z θ⟫_ℂ).re := by
    intro θ
    have h := row_bound (Φ θ) (ω θ) (v θ) (∑ a ∈ H, wave a θ • W a) (∑ a ∈ H, wave a θ • O a) hΥ (hW θ) (hO θ)
    have e0 : dens cW 0 0 = 0 := by simp [dens]
    have e : dens cW (∑ ι ∈ R, wave ι θ • uS ι) (∑ ι ∈ R, wave ι θ • uV ι)
        = 2 * Υ * Wd ^ 2 * ‖ω θ‖ ^ 2 + 2 * Υ * Od ^ 2 * ‖v θ‖ ^ 2 := by
      simp only [dens, hcW, curl_sum_wave, hω, hv, zero_mul, add_zero]
    rw [← hcW, e0, add_zero] at h
    rw [e]
    exact h
  have h := integral_mono k3 k4 hpt
  have e1 : ∫ θ, -(‖Φ θ‖ ^ 2 / Υ + dens cW (∑ ι ∈ R, wave ι θ • uS ι) (∑ ι ∈ R, wave ι θ • uV ι)) ∂angVol
      = -((∑ i ∈ I, ‖φ i‖ ^ 2 / Υ) + ∑ ι ∈ R, dens cW (uS ι) (uV ι)) := by
    rw [integral_neg, integral_add (k1.div_const Υ) k2, integral_dens_sum, integral_div]
    simp only [hΦ]
    rw [integral_normSq_sum, sum_div]
  rw [e1, integral_const_mul] at h
  have hre : ∫ θ, (⟪Φ θ, Z θ⟫_ℂ).re ∂angVol = (∫ θ, ⟪Φ θ, Z θ⟫_ℂ ∂angVol).re := integral_re i1
  rw [hre, ← esum] at h
  exact h

end

end Common.CellForm.OffP
