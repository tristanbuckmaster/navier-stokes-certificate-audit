import Audit.defect.ProjectedGram
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# `projected_bound` of `defect/projected.py`: the exact part

Page: `projected.md`, `projected_bound`, *Why* (c). One pair (cell, label). The coefficients of a test field are
`φ s`, with `s` = (component, place). `Cx` is the matrix whose columns are `C_i^H` of the equation "divergence 0",
`G i` is the Gram matrix of component `i`. `projNorm μ` is the norm of the functional `φ ↦ <μ, φ>` on the fields with
`Adm`: it stands for the norm of the projection in the page. That the equation `Adm` is "divergence 0" is step (b) of
the page and is **not** proved here.
-/

open scoped ComplexConjugate

namespace defect.projected.Bound

/-! ### Norms -/

section Norms
variable {α : Type} [Fintype α]

noncomputable def n2 (x : α → ℂ) : ℝ := Real.sqrt (∑ a, ‖x a‖ ^ 2)

noncomputable def rn2 (x : α → ℝ) : ℝ := Real.sqrt (∑ a, x a ^ 2)

lemma n2_nonneg (x : α → ℂ) : 0 ≤ n2 x := Real.sqrt_nonneg _
lemma rn2_nonneg (x : α → ℝ) : 0 ≤ rn2 x := Real.sqrt_nonneg _

lemma n2_sq (x : α → ℂ) : n2 x ^ 2 = ∑ a, ‖x a‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma n2_eq (x : α → ℂ) : n2 x = ‖(WithLp.toLp 2 x : EuclideanSpace ℂ α)‖ := by
  rw [EuclideanSpace.norm_eq]; rfl

lemma rn2_eq (x : α → ℝ) : rn2 x = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ α)‖ := by
  rw [EuclideanSpace.norm_eq]
  unfold rn2
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  change x a ^ 2 = ‖x a‖ ^ 2
  rw [Real.norm_eq_abs, sq_abs]

lemma n2_add_le (x y : α → ℂ) : n2 (fun a => x a + y a) ≤ n2 x + n2 y := by
  rw [n2_eq, n2_eq, n2_eq]
  exact norm_add_le (WithLp.toLp 2 x : EuclideanSpace ℂ α) (WithLp.toLp 2 y)

lemma rn2_add_le (x y : α → ℝ) : rn2 (fun a => x a + y a) ≤ rn2 x + rn2 y := by
  rw [rn2_eq, rn2_eq, rn2_eq]
  exact norm_add_le (WithLp.toLp 2 x : EuclideanSpace ℝ α) (WithLp.toLp 2 y)

lemma n2_le_rn2 {x : α → ℂ} {y : α → ℝ} (h : ∀ a, ‖x a‖ ≤ y a) : n2 x ≤ rn2 y :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (h a) 2)

lemma rn2_mono {x y : α → ℝ} (h0 : ∀ a, 0 ≤ x a) (h : ∀ a, x a ≤ y a) : rn2 x ≤ rn2 y :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (h0 a) (h a) 2)

lemma rn2_smul {k : ℝ} (k0 : 0 ≤ k) (x : α → ℝ) : rn2 (fun a => k * x a) = k * rn2 x := by
  unfold rn2
  simp only [mul_pow]
  rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq k0]

lemma rn2_const {k : ℝ} (k0 : 0 ≤ k) : rn2 (fun _ : α => k) = Real.sqrt (Fintype.card α) * k := by
  unfold rn2
  rw [Finset.sum_const, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq k0, Finset.card_univ]

lemma rn2_norm (x : α → ℂ) : rn2 (fun a => ‖x a‖) = n2 x := rfl

lemma n2_sub_le (x y z : α → ℂ) : n2 (fun a => x a - z a) ≤ n2 (fun a => x a - y a) + n2 (fun a => y a - z a) := by
  have h := n2_add_le (fun a => x a - y a) (fun a => y a - z a)
  simpa only [sub_add_sub_cancel] using h

lemma norm_sum_mul_conj_le (x y : α → ℂ) : ‖∑ a, x a * conj (y a)‖ ≤ n2 x * n2 y := by
  refine (norm_sum_le _ _).trans ?_
  have e : ∀ a, ‖x a * conj (y a)‖ = ‖x a‖ * ‖y a‖ := fun a => by rw [norm_mul, RCLike.norm_conj]
  simp only [e]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

lemma sum_norm_mul_le (x y : α → ℂ) : ∑ a, ‖x a‖ * ‖y a‖ ≤ n2 x * n2 y :=
  Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- Weighted Minkowski inequality: `c` are the weights. -/
lemma weighted_le {c x y z : α → ℝ} (c0 : ∀ a, 0 ≤ c a) (x0 : ∀ a, 0 ≤ x a)
    (h : ∀ a, c a * x a ^ 2 ≤ c a * (y a + z a) ^ 2) :
    Real.sqrt (∑ a, c a * x a ^ 2) ≤ Real.sqrt (∑ a, c a * y a ^ 2) + Real.sqrt (∑ a, c a * z a ^ 2) := by
  have e : ∀ w : α → ℝ, Real.sqrt (∑ a, c a * w a ^ 2) = rn2 (fun a => Real.sqrt (c a) * w a) := by
    intro w
    unfold rn2
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_pow, Real.sq_sqrt (c0 a)]
  refine le_trans (Real.sqrt_le_sqrt (Finset.sum_le_sum fun a _ => h a)) ?_
  rw [e (fun a => y a + z a), e y, e z]
  have h2 := rn2_add_le (fun a => Real.sqrt (c a) * y a) (fun a => Real.sqrt (c a) * z a)
  simpa only [mul_add] using h2

end Norms

/-! ### The functional on the fields with `divergence = 0` -/

section Proj
variable {S : Fin 3 → Type} [∀ i, Fintype (S i)] {J : Type} [Fintype J]

def Adm (Cx : (Σ i, S i) → J → ℂ) (φ : (Σ i, S i) → ℂ) : Prop := ∀ j, ∑ s, conj (Cx s j) * φ s = 0

noncomputable def form (G : ∀ i, S i → S i → ℝ) (φ : (Σ i, S i) → ℂ) : ℝ :=
  ∑ i, ∑ s, ∑ t, G i s t * (φ ⟨i, s⟩ * conj (φ ⟨i, t⟩)).re

noncomputable def pairing (μ φ : (Σ i, S i) → ℂ) : ℂ := ∑ s, μ s * conj (φ s)

def Bounds (Cx : (Σ i, S i) → J → ℂ) (G : ∀ i, S i → S i → ℝ) (μ : (Σ i, S i) → ℂ) : Set ℝ :=
  {t | 0 ≤ t ∧ ∀ φ, Adm Cx φ → ‖pairing μ φ‖ ≤ t * Real.sqrt (form G φ)}

noncomputable def projNorm (Cx : (Σ i, S i) → J → ℂ) (G : ∀ i, S i → S i → ℝ) (μ : (Σ i, S i) → ℂ) : ℝ :=
  sInf (Bounds Cx G μ)

/-- A matrix for each component, applied to a vector. -/
noncomputable def app (Λ : ∀ i, S i → S i → ℝ) (x : (Σ i, S i) → ℂ) : (Σ i, S i) → ℂ :=
  fun s => ∑ t, (Λ s.1 s.2 t : ℂ) * x ⟨s.1, t⟩

/-- The mathematical fact that the Gram matrices are not small (page, *Loss* 3). -/
def GramLow (G : ∀ i, S i → S i → ℝ) : Prop :=
  ∀ i (v : S i → ℂ), (∑ s, ‖v s‖ ^ 2) / 441 ≤ ∑ s, ∑ t, G i s t * (v s * conj (v t)).re

lemma bddBelow_Bounds (Cx : (Σ i, S i) → J → ℂ) (G : ∀ i, S i → S i → ℝ) (μ : (Σ i, S i) → ℂ) :
    BddBelow (Bounds Cx G μ) := ⟨0, fun _ h => h.1⟩

lemma projNorm_nonneg (Cx : (Σ i, S i) → J → ℂ) (G : ∀ i, S i → S i → ℝ) (μ : (Σ i, S i) → ℂ) :
    0 ≤ projNorm Cx G μ := Real.sInf_nonneg fun _ h => h.1

lemma n2_le_form {G : ∀ i, S i → S i → ℝ} (low : GramLow G) (φ : (Σ i, S i) → ℂ) :
    n2 φ ≤ 21 * Real.sqrt (form G φ) := by
  have h : (∑ s, ‖φ s‖ ^ 2) / 441 ≤ form G φ := by
    rw [Fintype.sum_sigma, Finset.sum_div]
    exact Finset.sum_le_sum fun i _ => low i (fun s => φ ⟨i, s⟩)
  have h2 : ∑ s, ‖φ s‖ ^ 2 ≤ 21 ^ 2 * form G φ := by linarith
  refine (Real.sqrt_le_sqrt h2).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]

lemma mem_Bounds_of_low (Cx : (Σ i, S i) → J → ℂ) {G : ∀ i, S i → S i → ℝ} (low : GramLow G)
    (μ : (Σ i, S i) → ℂ) : 21 * n2 μ ∈ Bounds Cx G μ := by
  refine ⟨mul_nonneg (by norm_num) (n2_nonneg _), fun φ _ => ?_⟩
  refine (norm_sum_mul_conj_le μ φ).trans ?_
  refine (mul_le_mul_of_nonneg_left (n2_le_form low φ) (n2_nonneg _)).trans (le_of_eq ?_)
  ring

lemma projNorm_le_low (Cx : (Σ i, S i) → J → ℂ) {G : ∀ i, S i → S i → ℝ} (low : GramLow G)
    (μ : (Σ i, S i) → ℂ) : projNorm Cx G μ ≤ 21 * n2 μ :=
  csInf_le (bddBelow_Bounds _ _ _) (mem_Bounds_of_low Cx low μ)

lemma projNorm_add_le (Cx : (Σ i, S i) → J → ℂ) {G : ∀ i, S i → S i → ℝ} (low : GramLow G)
    (μ ν : (Σ i, S i) → ℂ) :
    projNorm Cx G (fun s => μ s + ν s) ≤ projNorm Cx G μ + projNorm Cx G ν := by
  refine le_of_forall_pos_le_add fun ε ε0 => ?_
  obtain ⟨a, ha, al⟩ := exists_lt_of_csInf_lt ⟨_, mem_Bounds_of_low Cx low μ⟩
    (show sInf (Bounds Cx G μ) < projNorm Cx G μ + ε / 2 by unfold projNorm; linarith)
  obtain ⟨b, hb, bl⟩ := exists_lt_of_csInf_lt ⟨_, mem_Bounds_of_low Cx low ν⟩
    (show sInf (Bounds Cx G ν) < projNorm Cx G ν + ε / 2 by unfold projNorm; linarith)
  have mem : a + b ∈ Bounds Cx G (fun s => μ s + ν s) := by
    refine ⟨add_nonneg ha.1 hb.1, fun φ hφ => ?_⟩
    have e : pairing (fun s => μ s + ν s) φ = pairing μ φ + pairing ν φ := by
      unfold pairing
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => add_mul _ _ _
    rw [e, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (ha.2 φ hφ) (hb.2 φ hφ))
  have := csInf_le (bddBelow_Bounds _ _ _) mem
  unfold projNorm at al bl ⊢
  linarith

lemma pairing_transpose {Λ : ∀ i, S i → S i → ℝ} {φ D : (Σ i, S i) → ℂ}
    (e : ∀ i s, φ ⟨i, s⟩ = ∑ t, (Λ i t s : ℂ) * D ⟨i, t⟩) (x : (Σ i, S i) → ℂ) :
    pairing x φ = pairing (app Λ x) D := by
  unfold pairing app
  rw [Fintype.sum_sigma, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [e, map_sum, map_mul, Complex.conj_ofReal, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => by ring

/-- *Why* (c): for every `y` the norm is at most `‖Λμ - Ay‖ / √(1-δ)`, with `A = Λ C^H`. -/
theorem projNorm_le (Cx : (Σ i, S i) → J → ℂ) (G Λ : ∀ i, S i → S i → ℝ) {δ : ℝ} (δ1 : δ < 1)
    (surj : ∀ i (v : S i → ℂ), ∃ d : S i → ℂ, ∀ s, v s = ∑ t, (Λ i t s : ℂ) * d t)
    (low : ∀ i (d : S i → ℂ), (1 - δ) * ∑ s, ‖d s‖ ^ 2 ≤
      ∑ s, ∑ t, G i s t * ((∑ a, (Λ i a s : ℂ) * d a) * conj (∑ a, (Λ i a t : ℂ) * d a)).re)
    (μ : (Σ i, S i) → ℂ) (y : J → ℂ) :
    projNorm Cx G μ ≤
      n2 (fun s => app Λ μ s - ∑ j, app Λ (fun t => Cx t j) s * y j) / Real.sqrt (1 - δ) := by
  have d1 : 0 < 1 - δ := by linarith
  have r0 : 0 < Real.sqrt (1 - δ) := Real.sqrt_pos.2 d1
  refine csInf_le (bddBelow_Bounds _ _ _) ⟨div_nonneg (n2_nonneg _) r0.le, fun φ hφ => ?_⟩
  choose d hd using fun i => surj i (fun s => φ ⟨i, s⟩)
  set D : (Σ i, S i) → ℂ := fun s => d s.1 s.2 with hD
  have e : ∀ i s, φ ⟨i, s⟩ = ∑ t, (Λ i t s : ℂ) * D ⟨i, t⟩ := fun i s => hd i s
  have zero : ∀ j, pairing (app Λ (fun t => Cx t j)) D = 0 := by
    intro j
    rw [← pairing_transpose e]
    have h := congrArg conj (hφ j)
    rw [map_sum, map_zero] at h
    rw [← h]
    unfold pairing
    exact Finset.sum_congr rfl fun s _ => by rw [map_mul, Complex.conj_conj]
  have eq : pairing μ φ = pairing (fun s => app Λ μ s - ∑ j, app Λ (fun t => Cx t j) s * y j) D := by
    rw [pairing_transpose e μ]
    have z : ∑ s, (∑ j, app Λ (fun t => Cx t j) s * y j) * conj (D s) = 0 := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      have e2 : ∑ s, app Λ (fun t => Cx t j) s * y j * conj (D s)
          = y j * pairing (app Λ (fun t => Cx t j)) D := by
        unfold pairing
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by ring
      rw [e2, zero, mul_zero]
    unfold pairing
    simp only [sub_mul]
    rw [Finset.sum_sub_distrib, z, sub_zero]
  have Dn : n2 D * Real.sqrt (1 - δ) ≤ Real.sqrt (form G φ) := by
    have h : (1 - δ) * ∑ s, ‖D s‖ ^ 2 ≤ form G φ := by
      rw [Fintype.sum_sigma, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      refine (low i (d i)).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
      rw [← hd i s, ← hd i t]
    refine le_trans (le_of_eq ?_) (Real.sqrt_le_sqrt h)
    rw [Real.sqrt_mul d1.le, mul_comm]; rfl
  rw [eq]
  refine (norm_sum_mul_conj_le _ D).trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ r0, mul_assoc]
  exact mul_le_mul_of_nonneg_left Dn (n2_nonneg _)

end Proj

/-! ### One component: the matrix `L ⊗ I` -/

section Kron

def kron {a b : ℕ} (L : Fin a → Fin a → ℝ) : Fin a × Fin b → Fin a × Fin b → ℝ :=
  fun s t => if s.2 = t.2 then L s.1 t.1 else 0

lemma sum_kron {a b : ℕ} (L : Fin a → Fin a → ℝ) (s : Fin a × Fin b) (x : Fin a × Fin b → ℂ) :
    ∑ t, (kron L s t : ℂ) * x t = ∑ c, (L s.1 c : ℂ) * x (c, s.2) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single s.2]
  · simp [kron]
  · intro d _ h
    simp [kron, Ne.symm h]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma sum_kron_t {a b : ℕ} (L : Fin a → Fin a → ℝ) (s : Fin a × Fin b) (x : Fin a × Fin b → ℂ) :
    ∑ t, (kron L t s : ℂ) * x t = ∑ c, (L c s.1 : ℂ) * x (c, s.2) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single s.2]
  · simp [kron]
  · intro d _ h
    simp [kron, h]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma kron_surj {a b : ℕ} (L : Fin a → Fin a → ℝ) (det : (Matrix.of L).det ≠ 0) (v : Fin a × Fin b → ℂ) :
    ∃ d : Fin a × Fin b → ℂ, ∀ s, v s = ∑ t, (kron L t s : ℂ) * d t := by
  set M : Matrix (Fin a) (Fin a) ℂ := (Matrix.of L).map Complex.ofRealHom with hM
  have dM : M.det ≠ 0 := by
    have h := RingHom.map_det Complex.ofRealHom (Matrix.of L)
    rw [RingHom.mapMatrix_apply] at h
    rw [hM, ← h]
    exact fun c => det (Complex.ofReal_eq_zero.1 c)
  have unit : IsUnit M.transpose.det := by
    rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.2 dM
  refine ⟨fun t => (M.transpose⁻¹.mulVec (fun c => v (c, t.2))) t.1, fun s => ?_⟩
  rw [sum_kron_t]
  have h : M.transpose.mulVec (M.transpose⁻¹.mulVec (fun c => v (c, s.2))) = fun c => v (c, s.2) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ unit, Matrix.one_mulVec]
  exact (congrFun h s.1).symm

/-- The form of the columns is not below `(1 - δ)` times the squares, if `‖I - L Γ L^T‖_F ≤ δ`. -/
lemma column_low {a : ℕ} (L Γ : Fin a → Fin a → ℝ) {δ : ℝ} (δ0 : 0 ≤ δ)
    (h : ∑ i, ∑ j, defectEntry L Γ i j ^ 2 ≤ δ ^ 2) (x : Fin a → ℂ) :
    (1 - δ) * ∑ i, ‖x i‖ ^ 2 ≤
      ∑ s, ∑ t, Γ s t * ((∑ i, (L i s : ℂ) * x i) * conj (∑ j, (L j t : ℂ) * x j)).re := by
  set P : Fin a → Fin a → ℝ := fun i j => (x i * conj (x j)).re with hP
  have expand : ∑ s, ∑ t, Γ s t * ((∑ i, (L i s : ℂ) * x i) * conj (∑ j, (L j t : ℂ) * x j)).re
      = ∑ i, ∑ j, (∑ s, ∑ t, L i s * Γ s t * L j t) * P i j := by
    have one : ∀ s t, ((∑ i, (L i s : ℂ) * x i) * conj (∑ j, (L j t : ℂ) * x j)).re
        = ∑ i, ∑ j, L i s * L j t * P i j := by
      intro s t
      rw [map_sum, Finset.sum_mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have e : (L i s : ℂ) * x i * conj ((L j t : ℂ) * x j)
          = ((L i s * L j t : ℝ) : ℂ) * (x i * conj (x j)) := by
        rw [map_mul, Complex.conj_ofReal]; push_cast; ring
      rw [e, Complex.re_ofReal_mul]
    rw [Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by rw [one s t]]
    simp only [Finset.mul_sum, Finset.sum_mul]
    calc ∑ s, ∑ t, ∑ i, ∑ j, Γ s t * (L i s * L j t * P i j)
        = ∑ s, ∑ i, ∑ t, ∑ j, Γ s t * (L i s * L j t * P i j) :=
          Finset.sum_congr rfl fun s _ => Finset.sum_comm
      _ = ∑ i, ∑ s, ∑ t, ∑ j, Γ s t * (L i s * L j t * P i j) := Finset.sum_comm
      _ = ∑ i, ∑ s, ∑ j, ∑ t, Γ s t * (L i s * L j t * P i j) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ s, ∑ t, Γ s t * (L i s * L j t * P i j) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring
  have sq : ∀ i, P i i = ‖x i‖ ^ 2 := by
    intro i
    simp only [hP, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have split : ∑ i, ∑ j, (∑ s, ∑ t, L i s * Γ s t * L j t) * P i j
      = ∑ i, ‖x i‖ ^ 2 - ∑ i, ∑ j, defectEntry L Γ i j * P i j := by
    have e : ∀ i j, (∑ s, ∑ t, L i s * Γ s t * L j t) * P i j
        = (if i = j then P i j else 0) - defectEntry L Γ i j * P i j := by
      intro i j
      unfold defectEntry
      split_ifs <;> ring
    simp only [e, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, sq]
  have bound : ∑ i, ∑ j, defectEntry L Γ i j * P i j ≤ δ * ∑ i, ‖x i‖ ^ 2 := by
    have c := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin a × Fin a))
      (fun p => defectEntry L Γ p.1 p.2) (fun p => P p.1 p.2)
    simp only [Fintype.sum_prod_type] at c
    refine c.trans (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) δ0)
    · exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq δ0)
    · have s0 : 0 ≤ ∑ i, ‖x i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      refine (Real.sqrt_le_left s0).2 ?_
      rw [pow_two (∑ i, ‖x i‖ ^ 2), Finset.sum_mul_sum]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      have h1 : |P i j| ≤ ‖x i‖ * ‖x j‖ := by
        refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
        rw [norm_mul, RCLike.norm_conj]
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rwa [sq_abs, mul_pow] at h2
  rw [expand, split]
  linarith

lemma kron_low {a b : ℕ} (L Γ : Fin a → Fin a → ℝ) {δ : ℝ} (δ0 : 0 ≤ δ)
    (h : ∑ i, ∑ j, defectEntry L Γ i j ^ 2 ≤ δ ^ 2) (d : Fin a × Fin b → ℂ) :
    (1 - δ) * ∑ s, ‖d s‖ ^ 2 ≤ ∑ s, ∑ t, kron Γ s t *
      ((∑ c, (kron L c s : ℂ) * d c) * conj (∑ c, (kron L c t : ℂ) * d c)).re := by
  have rhs : ∑ s : Fin a × Fin b, ∑ t, kron Γ s t *
        ((∑ c, (kron L c s : ℂ) * d c) * conj (∑ c, (kron L c t : ℂ) * d c)).re
      = ∑ e : Fin b, ∑ s : Fin a, ∑ t : Fin a, Γ s t *
        ((∑ i, (L i s : ℂ) * d (i, e)) * conj (∑ j, (L j t : ℂ) * d (j, e))).re := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun s _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_eq_single e]
    · rw [sum_kron_t, sum_kron_t]
      simp [kron]
    · intro f _ hf
      simp [kron, Ne.symm hf]
    · intro hf; exact absurd (Finset.mem_univ _) hf
  rw [rhs, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_le_sum fun e _ => column_low L Γ δ0 h (fun i => d (i, e))

/-- The spectral bound for real vectors gives it for complex ones. -/
lemma spectral_complex {a : ℕ} (L : Fin a → Fin a → ℝ) {σ : ℝ}
    (h : ∀ y : Fin a → ℝ, ∑ i, (∑ j, L i j * y j) ^ 2 ≤ σ ^ 2 * ∑ j, y j ^ 2) (x : Fin a → ℂ) :
    ∑ i, ‖∑ j, (L i j : ℂ) * x j‖ ^ 2 ≤ σ ^ 2 * ∑ j, ‖x j‖ ^ 2 := by
  have sq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    intro z
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have re : ∀ i, (∑ j, (L i j : ℂ) * x j).re = ∑ j, L i j * (x j).re := by
    intro i; rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun j _ => Complex.re_ofReal_mul _ _
  have im : ∀ i, (∑ j, (L i j : ℂ) * x j).im = ∑ j, L i j * (x j).im := by
    intro i; rw [Complex.im_sum]
    exact Finset.sum_congr rfl fun j _ => Complex.im_ofReal_mul _ _
  simp only [sq, re, im, Finset.sum_add_distrib, mul_add]
  exact add_le_add (h _) (h _)

lemma kron_spectral {a b : ℕ} (L : Fin a → Fin a → ℝ) {σ : ℝ}
    (h : ∀ y : Fin a → ℝ, ∑ i, (∑ j, L i j * y j) ^ 2 ≤ σ ^ 2 * ∑ j, y j ^ 2) (x : Fin a × Fin b → ℂ) :
    ∑ s, ‖∑ t, (kron L s t : ℂ) * x t‖ ^ 2 ≤ σ ^ 2 * ∑ t, ‖x t‖ ^ 2 := by
  simp only [sum_kron]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun e _ => spectral_complex L h (fun j => x (j, e))

/-- A row of a matrix with spectral norm `≤ σ` is at most `σ` long. -/
lemma row_sq_le {a : ℕ} (L : Fin a → Fin a → ℝ) {σ : ℝ}
    (h : ∀ y : Fin a → ℝ, ∑ i, (∑ j, L i j * y j) ^ 2 ≤ σ ^ 2 * ∑ j, y j ^ 2) (i : Fin a) :
    ∑ j, L i j ^ 2 ≤ σ ^ 2 := by
  set R := ∑ j, L i j ^ 2 with hR
  have R0 : 0 ≤ R := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : R ^ 2 ≤ σ ^ 2 * R := by
    have h2 := h (fun j => L i j)
    have h3 : (∑ j, L i j * L i j) ^ 2 ≤ ∑ k, (∑ j, L k j * L i j) ^ 2 :=
      Finset.single_le_sum (f := fun k => (∑ j, L k j * L i j) ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ i)
    have e : ∑ j, L i j * L i j = R := Finset.sum_congr rfl fun j _ => (sq _).symm
    rw [e] at h3
    exact h3.trans h2
  rcases R0.lt_or_eq with p | p
  · exact le_of_mul_le_mul_right (by rwa [sq R] at h1) p
  · rw [← p]; exact sq_nonneg _

lemma row_abs_le {a : ℕ} (a11 : a ≤ 11) (L : Fin a → Fin a → ℝ) {σ : ℝ} (σ0 : 0 ≤ σ)
    (h : ∀ y : Fin a → ℝ, ∑ i, (∑ j, L i j * y j) ^ 2 ≤ σ ^ 2 * ∑ j, y j ^ 2) (i : Fin a) :
    ∑ j, |L i j| ≤ 4 * σ := by
  have c := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => |L i j|)
  simp only [sq_abs, Finset.card_univ, Fintype.card_fin] at c
  have r := row_sq_le L h i
  have n : (a : ℝ) ≤ 11 := by exact_mod_cast a11
  have h2 : (∑ j, |L i j|) ^ 2 ≤ (4 * σ) ^ 2 := by
    refine c.trans ?_
    refine (mul_le_mul n r (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)).trans ?_
    have s2 := sq_nonneg σ
    linarith only [s2, show (4 * σ) ^ 2 = 16 * σ ^ 2 by ring]
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (by norm_num) σ0) h2

end Kron

end defect.projected.Bound
