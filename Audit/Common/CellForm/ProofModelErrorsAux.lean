import Audit.Common.CellForm.Statements
import Audit.Common.CellForm.HelpParseval
import Audit.Common.CellForm.HelpProjection
import Audit.Common.CellForm.HelpAlgebra

/-!
# Helpers for step 11 (`model_errors`)

1. Small facts: `a × b`, the transpose `𝓛_Gᵀ` as a linear map in `G`, adjoints.
2. A function whose entries have only harmonics `|a₁| > 2N`, times a finite family with `|j₁| ≤ N`, has no label
   with `|ι₁| ≤ N`.
3. The two inequalities by Parseval for the long part: `long_pair` (potential) and `restr_pair` (rows).
-/

namespace Common.CellForm.ModelErr

open MeasureTheory Set Matrix Finset UnitAddTorus
open scoped ComplexConjugate InnerProductSpace ENNReal

noncomputable section

/-! ## 1. Small facts -/

lemma inner_vec (a b : Vec) : ⟪a, b⟫_ℂ = b 0 * conj (a 0) + b 1 * conj (a 1) + b 2 * conj (a 2) := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply]

lemma vcross_0 (a b : Vec) : vcross a b 0 = a 1 * b 2 - a 2 * b 1 := rfl
lemma vcross_1 (a b : Vec) : vcross a b 1 = a 2 * b 0 - a 0 * b 2 := rfl
lemma vcross_2 (a b : Vec) : vcross a b 2 = a 0 * b 1 - a 1 * b 0 := rfl
lemma vconj_i (a : Vec) (i : Fin 3) : vconj a i = conj (a i) := rfl

lemma norm_vec_sq (a : Vec) : ((‖a‖ ^ 2 : ℝ) : ℂ) = a 0 * conj (a 0) + a 1 * conj (a 1) + a 2 * conj (a 2) := by
  have h : ⟪a, a⟫_ℂ = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [← h, inner_vec]

/-- `|a × b| ≤ |a||b|` for complex vectors. -/
lemma norm_vcross_le (a b : Vec) : ‖vcross a b‖ ≤ ‖a‖ * ‖b‖ := by
  have key : ‖vcross a b‖ ^ 2 + ‖⟪b, a⟫_ℂ‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
    have h : ((‖vcross a b‖ ^ 2 : ℝ) : ℂ) + ⟪b, a⟫_ℂ * conj ⟪b, a⟫_ℂ
        = ((‖a‖ ^ 2 : ℝ) : ℂ) * ((‖b‖ ^ 2 : ℝ) : ℂ) := by
      rw [norm_vec_sq, norm_vec_sq, norm_vec_sq, inner_vec, vcross_0, vcross_1, vcross_2]
      simp only [map_add, map_sub, map_mul, Complex.conj_conj]
      ring
    rw [Complex.mul_conj'] at h
    exact_mod_cast h
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).1 ?_
  rw [mul_pow]
  nlinarith [sq_nonneg ‖⟪b, a⟫_ℂ‖]

/-- `φ̄·(ω × W) = conj(conj W × φ)·ω`. -/
lemma inner_vcross_W (f w W : Vec) : ⟪f, vcross w W⟫_ℂ = ⟪vcross (vconj W) f, w⟫_ℂ := by
  simp only [inner_vec, vcross_0, vcross_1, vcross_2, vconj_i, map_sub, map_mul, Complex.conj_conj]
  ring

/-- `φ̄·(O × v) = conj(φ × conj O)·v`. -/
lemma inner_vcross_O (f O v : Vec) : ⟪f, vcross O v⟫_ℂ = ⟪vcross f (vconj O), v⟫_ℂ := by
  simp only [inner_vec, vcross_0, vcross_1, vcross_2, vconj_i, map_sub, map_mul, Complex.conj_conj]
  ring

lemma vcross_add_left (a b c : Vec) : vcross (a + b) c = vcross a c + vcross b c := by
  ext i; fin_cases i <;> simp [vcross_0, vcross_1, vcross_2] <;> ring

lemma vcross_add_right (a b c : Vec) : vcross a (b + c) = vcross a b + vcross a c := by
  ext i; fin_cases i <;> simp [vcross_0, vcross_1, vcross_2] <;> ring

lemma continuous_vcross : Continuous fun q : Vec × Vec => vcross q.1 q.2 := by
  have h : ∀ i : Fin 3, Continuous fun q : Vec × Vec => q.1 i := fun i =>
    (PiLp.continuous_apply 2 _ i).comp continuous_fst
  have h' : ∀ i : Fin 3, Continuous fun q : Vec × Vec => q.2 i := fun i =>
    (PiLp.continuous_apply 2 _ i).comp continuous_snd
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact ((h 1).mul (h' 2)).sub ((h 2).mul (h' 1))
  · exact ((h 2).mul (h' 0)).sub ((h 0).mul (h' 2))
  · exact ((h 0).mul (h' 1)).sub ((h 1).mul (h' 0))

/-- `Φ ↦ e × Φ`. -/
def crossL (e : Vec) : Vec →ₗ[ℂ] Vec where
  toFun f := vcross e f
  map_add' := vcross_add_right e
  map_smul' c f := by
    ext i; fin_cases i <;> simp [vcross_0, vcross_1, vcross_2] <;> ring

/-- `Φ ↦ Φ × e`. -/
def crossR (e : Vec) : Vec →ₗ[ℂ] Vec where
  toFun f := vcross f e
  map_add' f g := vcross_add_left f g e
  map_smul' c f := by
    ext i; fin_cases i <;> simp [vcross_0, vcross_1, vcross_2] <;> ring

lemma vcross_vconj_left (W f : Vec) :
    vcross (vconj W) f = ∑ k : Fin 3, conj (W k) • crossL (EuclideanSpace.single k 1) f := by
  ext i; fin_cases i <;> simp [Fin.sum_univ_three, crossL, vcross_0, vcross_1, vcross_2, vconj_i] <;> ring

lemma vcross_vconj_right (f O : Vec) :
    vcross f (vconj O) = ∑ k : Fin 3, conj (O k) • crossR (EuclideanSpace.single k 1) f := by
  ext i; fin_cases i <;> simp [Fin.sum_univ_three, crossR, vcross_0, vcross_1, vcross_2, vconj_i] <;> ring

/-- `G ↦ 𝓛_Gᵀ`, linear. -/
def LpotTL : Mat →ₗ[ℂ] Fam →ₗ[ℂ] Vec where
  toFun G := LpotT G
  map_add' G H := by
    refine LinearMap.ext fun s => ?_
    ext k
    simp [LpotT_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c G := by
    refine LinearMap.ext fun s => ?_
    ext k
    simp only [LinearMap.smul_apply, PiLp.smul_apply, LpotT_apply, map_smul, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring

/-- A bound of `T` is a bound of its adjoint. -/
lemma norm_adjoint_le {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] (T : V →ₗ[ℂ] W) {K : ℝ} (hK : 0 ≤ K)
    (hT : ∀ v, ‖T v‖ ≤ K * ‖v‖) (w : W) : ‖LinearMap.adjoint T w‖ ≤ K * ‖w‖ := by
  set u := LinearMap.adjoint T w with hu
  have h1 : ‖u‖ ^ 2 ≤ ‖w‖ * (K * ‖u‖) := by
    have e : ⟪u, u⟫_ℂ = ⟪w, T u⟫_ℂ := LinearMap.adjoint_inner_left T u w
    have e2 : ‖⟪u, u⟫_ℂ‖ = ‖u‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]
    rw [← e2, e]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hT u) (norm_nonneg _))
  rcases eq_or_lt_of_le (norm_nonneg u) with h0 | h0
  · rw [← h0]; exact mul_nonneg hK (norm_nonneg _)
  · refine le_of_mul_le_mul_right ?_ h0
    calc ‖u‖ * ‖u‖ = ‖u‖ ^ 2 := (sq _).symm
      _ ≤ ‖w‖ * (K * ‖u‖) := h1
      _ = K * ‖w‖ * ‖u‖ := by ring

section Adj

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

/-- `(L M)* w = Σ conj(M_ik) (L E_ik)* w`. -/
lemma adjoint_expand (L : Mat →ₗ[ℂ] V →ₗ[ℂ] W) (M : Mat) (w : W) :
    LinearMap.adjoint (L M) w
      = ∑ p : Fin 3 × Fin 3, conj (M p.1 p.2) • LinearMap.adjoint (L (Matrix.single p.1 p.2 1)) w := by
  have hM : M = ∑ p : Fin 3 × Fin 3, M p.1 p.2 • Matrix.single p.1 p.2 (1 : ℂ) := by
    conv_lhs => rw [matrix_eq_sum_single M]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  conv_lhs => rw [hM]
  rw [map_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, LinearEquiv.map_smulₛₗ, LinearMap.smul_apply]

lemma continuous_adjoint_apply (L : Mat →ₗ[ℂ] V →ₗ[ℂ] W) :
    Continuous fun q : Mat × W => LinearMap.adjoint (L q.1) q.2 := by
  have e : (fun q : Mat × W => LinearMap.adjoint (L q.1) q.2)
      = fun q => ∑ p : Fin 3 × Fin 3, conj (q.1 p.1 p.2) • LinearMap.adjoint (L (Matrix.single p.1 p.2 1)) q.2 :=
    funext fun q => adjoint_expand L q.1 q.2
  rw [e]
  refine continuous_finsetSum _ fun p _ => ?_
  have h1 : Continuous fun q : Mat × W => q.1 p.1 p.2 :=
    (continuous_apply_apply p.1 p.2).comp continuous_fst
  have : CompleteSpace W := FiniteDimensional.complete ℂ W
  have h2 : Continuous fun q : Mat × W => LinearMap.adjoint (L (Matrix.single p.1 p.2 1)) q.2 :=
    (LinearMap.continuous_of_finiteDimensional _).comp continuous_snd
  exact (Complex.continuous_conj.comp h1).smul h2

end Adj

/-! ## 2. The support of a product -/

/-- The coefficient of a conjugate. -/
lemma integral_wave_conj (κ : Label) (x : Pos) (f : Pos × Ang → ℂ) :
    ∫ θ, mFourier (-mode κ) θ * conj (f (x, θ)) ∂angVol = conj (hat f (-κ) x) := by
  have e : -mode (-κ) = mode κ := by
    funext i; fin_cases i <;> simp [mode]
  rw [hat_eq_integral, e, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  show mFourier (-mode κ) θ * conj (f (x, θ)) = conj (mFourier (mode κ) θ • f (x, θ))
  rw [smul_eq_mul, map_mul, mFourier_neg]

/-- If the `d i` have only harmonics `|a₁| > 2n` and the family has `|j₁| ≤ n`, then `Σ_i conj(d i)·V_i(family)` has
no label with `|ι₁| ≤ n`. -/
lemma hat_zero_of_far {A : Set Pos} [IsFiniteMeasure (muT A)] {I : Type*} [Fintype I] {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    (d : I → Pos × Ang → ℂ) (hd : ∀ i, MemLp (d i) 2 (muT A)) (n : ℕ)
    (h0 : ∀ a : Label, |a.1| ≤ 2 * (n : ℤ) → ∀ᵐ x ∂muA A, ∀ i, hat (d i) a x = 0)
    (L : I → V →ₗ[ℂ] W) (s : Finset Label) (hs : ∀ j ∈ s, |j.1| ≤ (n : ℤ)) (b : Label → Pos → V)
    (ι : Label) (hι : |ι.1| ≤ (n : ℤ)) :
    hat (fun p => ∑ i, conj (d i p) • L i (trig s b p)) ι =ᵐ[muA A] 0 := by
  have hz : ∀ᵐ x ∂muA A, ∀ j ∈ s, ∀ i, hat (d i) (-(ι - j)) x = 0 := by
    rw [Filter.eventually_all_finset]
    intro j hj
    refine h0 _ ?_
    have h1 := hs j hj
    have h2 : (-(ι - j)).1 = j.1 - ι.1 := by simp
    rw [h2]
    rw [abs_le] at h1 hι ⊢
    constructor <;> omega
  have hint : ∀ᵐ x ∂muA A, ∀ i, MemLp (fun θ => d i (x, θ)) 2 angVol :=
    ae_all_iff.2 fun i => Pars.ae_memLp_slice (hd i)
  filter_upwards [hz, hint] with x hx hm
  have key : ∀ j ∈ s, ∀ i, Integrable
      (fun θ => (mFourier (-mode (ι - j)) θ * conj (d i (x, θ))) • L i (b j x)) angVol := by
    intro j _ i
    refine Integrable.smul_const ?_ _
    have h1 : Integrable (fun θ => conj (d i (x, θ))) angVol :=
      Complex.conjLIE.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp ((hm i).integrable one_le_two)
    exact h1.bdd_mul (c := 1) (mFourier (-mode (ι - j))).continuous.aestronglyMeasurable
      (ae_of_all _ fun θ => ((mFourier (-mode (ι - j))).norm_coe_le_norm θ).trans_eq mFourier_norm)
  have e : (fun θ => mFourier (-mode ι) θ • ∑ i, conj (d i (x, θ)) • L i (trig s b (x, θ)))
      = fun θ => ∑ j ∈ s, ∑ i, (mFourier (-mode (ι - j)) θ * conj (d i (x, θ))) • L i (b j x) := by
    funext θ
    simp only [trig, map_sum, map_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [← Pars.wave_mul j ι θ]
    congr 1
    ring
  rw [hat_eq_integral]
  show ∫ θ, mFourier (-mode ι) θ • ∑ i, conj (d i (x, θ)) • L i (trig s b (x, θ)) ∂angVol = 0
  rw [e, integral_finsetSum s fun j hj => integrable_finsetSum _ fun i _ => key j hj i]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [integral_finsetSum _ fun i _ => key j hj i]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_smul_const, integral_wave_conj (ι - j) x (d i), hx j hj i, map_zero, zero_smul]

/-! ## 3. Two inequalities by Parseval -/

section Pair

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {A : Set Pos}

/-- `∫_A |F_ι|²`. -/
def qq (A : Set Pos) (F : Pos × Ang → E) (ι : Label) : ℝ := ∫ x, ‖hat F ι x‖ ^ 2 ∂muA A

omit [FiniteDimensional ℂ E] in
lemma qq_nonneg (F : Pos × Ang → E) (ι : Label) : 0 ≤ qq A F ι := integral_nonneg fun _ => sq_nonneg _

lemma hasSum_qq {F : Pos × Ang → E} (hF : MemLp F 2 (muT A)) : HasSum (qq A F) (∫ p, ‖F p‖ ^ 2 ∂muT A) :=
  Pars.hasSum_integral_normSq_hat hF

/-- One label: Young with the number `t`. -/
lemma norm_inner_hat_le {h r : Pos × Ang → E} (hh : MemLp h 2 (muT A)) (hr : MemLp r 2 (muT A)) (ι : Label)
    {t : ℝ} (ht : 0 < t) :
    ‖∫ x, ⟪hat h ι x, hat r ι x⟫_ℂ ∂muA A‖ ≤ t / 2 * qq A h ι + qq A r ι / (2 * t) := by
  have m1 := Pars.memLp_hat hh ι
  have m2 := Pars.memLp_hat hr ι
  have i1 : Integrable (fun x => t / 2 * ‖hat h ι x‖ ^ 2) (muA A) :=
    ((memLp_two_iff_integrable_sq_norm m1.1).1 m1).const_mul _
  have i2 : Integrable (fun x => ‖hat r ι x‖ ^ 2 / (2 * t)) (muA A) :=
    ((memLp_two_iff_integrable_sq_norm m2.1).1 m2).div_const _
  have e : ∫ x, (t / 2 * ‖hat h ι x‖ ^ 2 + ‖hat r ι x‖ ^ 2 / (2 * t)) ∂muA A
      = t / 2 * qq A h ι + qq A r ι / (2 * t) := by
    rw [integral_add i1 i2, integral_const_mul, integral_div]
    rfl
  rw [← e]
  have i12 : Integrable (fun x => t / 2 * ‖hat h ι x‖ ^ 2 + ‖hat r ι x‖ ^ 2 / (2 * t)) (muA A) := i1.add i2
  refine norm_integral_le_of_norm_le i12 (ae_of_all _ fun x => ?_)
  refine (norm_inner_le_norm _ _).trans ?_
  have h2 : 0 ≤ (t * ‖hat h ι x‖ - ‖hat r ι x‖) ^ 2 / (2 * t) := by positivity
  have h3 : (t * ‖hat h ι x‖ - ‖hat r ι x‖) ^ 2 / (2 * t)
      = t / 2 * ‖hat h ι x‖ ^ 2 + ‖hat r ι x‖ ^ 2 / (2 * t) - ‖hat h ι x‖ * ‖hat r ι x‖ := by
    field_simp
    ring
  linarith

omit [FiniteDimensional ℂ E] in
lemma inner_hat_eq_zero {h r : Pos × Ang → E} {ι : Label} (h0 : hat h ι =ᵐ[muA A] 0) :
    ∫ x, ⟪hat h ι x, hat r ι x⟫_ℂ ∂muA A = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [h0] with x hx
  rw [hx]
  simp

omit [FiniteDimensional ℂ E] in
/-- A function bounded by `0 · something` is 0. -/
lemma integral_inner_eq_zero {h r : Pos × Ang → E} (hh : MemLp h 2 (muT A)) (h0 : ∫ p, ‖h p‖ ^ 2 ∂muT A ≤ 0) :
    ∫ p, ⟪h p, r p⟫_ℂ ∂muT A = 0 := by
  have i : Integrable (fun p => ‖h p‖ ^ 2) (muT A) := Pars.integrable_normSq hh
  have z : (fun p => ‖h p‖ ^ 2) =ᵐ[muT A] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun p => sq_nonneg _) i).1
      (le_antisymm h0 (integral_nonneg fun p => sq_nonneg _))
  refine integral_eq_zero_of_ae (z.mono fun p hp => ?_)
  have : h p = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hp)
  simp [this]

/-- **The long part of the potential.** `h₁` comes from the labels `≤ n`, `h₂` from the labels `> n`. -/
lemma long_pair {h1 h2 r : Pos × Ang → E} (hh1 : MemLp h1 2 (muT A)) (hh2 : MemLp h2 2 (muT A))
    (hr : MemLp r 2 (muT A)) (n : ℕ) (h0 : ∀ ι : Label, |ι.1| ≤ (n : ℤ) → hat h1 ι =ᵐ[muA A] 0)
    {e β s a1 a2 : ℝ} (he : 0 ≤ e) (hβ0 : 0 ≤ β) (hβ : e ≠ 0 → 0 < β) (hs : e ≠ 0 → 0 < s)
    (n1 : ∫ p, ‖h1 p‖ ^ 2 ∂muT A ≤ e ^ 2 * a1) (n2 : ∫ p, ‖h2 p‖ ^ 2 ∂muT A ≤ e ^ 2 * a2)
    (fl : Label → ℝ) (hfl : ∀ ι, fl ι = if (n : ℤ) < |ι.1| then 1 + 1 / β else β) :
    |(∫ p, ⟪h1 p, r p⟫_ℂ ∂muT A).re + (∫ p, ⟪h2 p, r p⟫_ℂ ∂muT A).re|
      ≤ e / 2 * (s * (β * a1 + (1 + 1 / β) * a2) + 1 / s * ∑' ι, fl ι * qq A r ι) := by
  rcases eq_or_ne e 0 with e0 | e0
  · have z1 : ∫ p, ‖h1 p‖ ^ 2 ∂muT A ≤ 0 := by simpa [e0] using n1
    have z2 : ∫ p, ‖h2 p‖ ^ 2 ∂muT A ≤ 0 := by simpa [e0] using n2
    rw [integral_inner_eq_zero hh1 z1, integral_inner_eq_zero hh2 z2, e0]
    simp
  have ep : 0 < e := lt_of_le_of_ne he (Ne.symm e0)
  have βp := hβ e0
  have sp := hs e0
  have H1 := Pars.hasSum_integral_inner_hat hh1 hr
  have H2 := Pars.hasSum_integral_inner_hat hh2 hr
  have Q1 := hasSum_qq hh1
  have Q2 := hasSum_qq hh2
  have Qr := hasSum_qq hr
  have sfl : Summable fun ι => fl ι * qq A r ι := by
    refine Summable.of_nonneg_of_le (fun ι => mul_nonneg ?_ (qq_nonneg _ _)) (fun ι => ?_)
      (Qr.summable.mul_left (β + (1 + 1 / β)))
    · rw [hfl]; split <;> positivity
    · refine mul_le_mul_of_nonneg_right ?_ (qq_nonneg _ _)
      have : (0 : ℝ) ≤ 1 / β := by positivity
      rw [hfl]; split <;> linarith
  have G := ((Q1.mul_left (s * β / (2 * e))).add (Q2.mul_left (s * (1 + 1 / β) / (2 * e)))).add
    (sfl.hasSum.mul_left (e / (2 * s)))
  have S := Complex.reCLM.hasSum (H1.add H2)
  have bound : ∀ ι, ‖Complex.reCLM ((∫ x, ⟪hat h1 ι x, hat r ι x⟫_ℂ ∂muA A)
        + ∫ x, ⟪hat h2 ι x, hat r ι x⟫_ℂ ∂muA A)‖
      ≤ s * β / (2 * e) * qq A h1 ι + s * (1 + 1 / β) / (2 * e) * qq A h2 ι + e / (2 * s) * (fl ι * qq A r ι) := by
    intro ι
    rw [Complex.reCLM_apply, Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ?_
    have q1 := qq_nonneg (A := A) h1 ι
    have q2 := qq_nonneg (A := A) h2 ι
    have qr := qq_nonneg (A := A) r ι
    by_cases hι : (n : ℤ) < |ι.1|
    · rw [hfl, if_pos hι]
      have b1 := norm_inner_hat_le hh1 hr ι (t := s * β / e) (by positivity)
      have b2 := norm_inner_hat_le hh2 hr ι (t := s / e) (by positivity)
      refine (norm_add_le _ _).trans ((add_le_add b1 b2).trans ?_)
      have d : s * β / (2 * e) * qq A h1 ι + s * (1 + 1 / β) / (2 * e) * qq A h2 ι
            + e / (2 * s) * ((1 + 1 / β) * qq A r ι)
          - (s * β / e / 2 * qq A h1 ι + qq A r ι / (2 * (s * β / e))
            + (s / e / 2 * qq A h2 ι + qq A r ι / (2 * (s / e))))
          = s / (2 * e * β) * qq A h2 ι := by
        field_simp
        ring
      have : 0 ≤ s / (2 * e * β) * qq A h2 ι := mul_nonneg (by positivity) q2
      linarith
    · rw [hfl, if_neg hι]
      have z : ∫ x, ⟪hat h1 ι x, hat r ι x⟫_ℂ ∂muA A = 0 := inner_hat_eq_zero (h0 ι (not_lt.1 hι))
      rw [z, zero_add]
      have b2 := norm_inner_hat_le hh2 hr ι (t := s / (e * β)) (by positivity)
      refine b2.trans ?_
      have d : s * β / (2 * e) * qq A h1 ι + s * (1 + 1 / β) / (2 * e) * qq A h2 ι
            + e / (2 * s) * (β * qq A r ι)
          - (s / (e * β) / 2 * qq A h2 ι + qq A r ι / (2 * (s / (e * β))))
          = s * β / (2 * e) * qq A h1 ι + s / (2 * e) * qq A h2 ι := by
        field_simp
        ring
      have : 0 ≤ s * β / (2 * e) * qq A h1 ι + s / (2 * e) * qq A h2 ι :=
        add_nonneg (mul_nonneg (by positivity) q1) (mul_nonneg (by positivity) q2)
      linarith
  have key := tsum_of_norm_bounded G bound
  rw [S.tsum_eq, Complex.reCLM_apply, Real.norm_eq_abs, Complex.add_re] at key
  refine key.trans ?_
  have c1 : s * β / (2 * e) * (∫ p, ‖h1 p‖ ^ 2 ∂muT A) ≤ s * β / (2 * e) * (e ^ 2 * a1) :=
    mul_le_mul_of_nonneg_left n1 (by positivity)
  have c2 : s * (1 + 1 / β) / (2 * e) * (∫ p, ‖h2 p‖ ^ 2 ∂muT A)
      ≤ s * (1 + 1 / β) / (2 * e) * (e ^ 2 * a2) := mul_le_mul_of_nonneg_left n2 (by positivity)
  have d : e / 2 * (s * (β * a1 + (1 + 1 / β) * a2) + 1 / s * ∑' ι, fl ι * qq A r ι)
      = s * β / (2 * e) * (e ^ 2 * a1) + s * (1 + 1 / β) / (2 * e) * (e ^ 2 * a2)
        + e / (2 * s) * ∑' ι, fl ι * qq A r ι := by
    field_simp
  linarith

/-- **The long part of the rows.** `h` has only labels `> n`. -/
lemma restr_pair {h r : Pos × Ang → E} (hh : MemLp h 2 (muT A)) (hr : MemLp r 2 (muT A)) (n : ℕ)
    (h0 : ∀ ι : Label, |ι.1| ≤ (n : ℤ) → hat h ι =ᵐ[muA A] 0) {e t a : ℝ} (he : 0 ≤ e) (ht0 : 0 ≤ t)
    (ht : e ≠ 0 → 0 < t) (na : ∫ p, ‖h p‖ ^ 2 ∂muT A ≤ e ^ 2 * a) (ha : 0 ≤ a) :
    2 * |(∫ p, ⟪h p, r p⟫_ℂ ∂muT A).re|
      ≤ a / (2 * t) + 2 * t * e ^ 2 * ∑' ι : Label, (if (n : ℤ) < |ι.1| then qq A r ι else 0) := by
  have nn : ∀ ι : Label, 0 ≤ if (n : ℤ) < |ι.1| then qq A r ι else 0 := by
    intro ι; split
    · exact qq_nonneg _ _
    · exact le_rfl
  rcases eq_or_ne e 0 with e0 | e0
  · have z : ∫ p, ‖h p‖ ^ 2 ∂muT A ≤ 0 := by simpa [e0] using na
    rw [integral_inner_eq_zero hh z, e0]
    simp only [Complex.zero_re, abs_zero, mul_zero]
    have : (0 : ℝ) ≤ a / (2 * t) := div_nonneg ha (by positivity)
    simpa using this
  have ep : 0 < e := lt_of_le_of_ne he (Ne.symm e0)
  have tp := ht e0
  have H := Pars.hasSum_integral_inner_hat hh hr
  have Q := hasSum_qq hh
  have Qr := hasSum_qq hr
  have sr : Summable fun ι : Label => if (n : ℤ) < |ι.1| then qq A r ι else 0 := by
    refine Summable.of_nonneg_of_le nn (fun ι => ?_) Qr.summable
    split
    · exact le_rfl
    · exact qq_nonneg _ _
  have G := (Q.mul_left (1 / (4 * t * e ^ 2))).add (sr.hasSum.mul_left (t * e ^ 2))
  have S := Complex.reCLM.hasSum H
  have bound : ∀ ι, ‖Complex.reCLM (∫ x, ⟪hat h ι x, hat r ι x⟫_ℂ ∂muA A)‖
      ≤ 1 / (4 * t * e ^ 2) * qq A h ι + t * e ^ 2 * (if (n : ℤ) < |ι.1| then qq A r ι else 0) := by
    intro ι
    rw [Complex.reCLM_apply, Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ?_
    have q1 := qq_nonneg (A := A) h ι
    by_cases hι : (n : ℤ) < |ι.1|
    · rw [if_pos hι]
      have b := norm_inner_hat_le hh hr ι (t := 1 / (2 * t * e ^ 2)) (by positivity)
      refine b.trans (le_of_eq ?_)
      field_simp
      ring
    · rw [if_neg hι, mul_zero, add_zero]
      rw [inner_hat_eq_zero (h0 ι (not_lt.1 hι)), norm_zero]
      exact mul_nonneg (by positivity) q1
  have key := tsum_of_norm_bounded G bound
  rw [S.tsum_eq, Complex.reCLM_apply, Real.norm_eq_abs] at key
  have c : 1 / (4 * t * e ^ 2) * (∫ p, ‖h p‖ ^ 2 ∂muT A) ≤ 1 / (4 * t * e ^ 2) * (e ^ 2 * a) :=
    mul_le_mul_of_nonneg_left na (by positivity)
  have d : 1 / (4 * t * e ^ 2) * (e ^ 2 * a) = a / (2 * t) / 2 := by
    field_simp
    ring
  nlinarith

end Pair

end

end Common.CellForm.ModelErr
