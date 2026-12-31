import Audit.Common.CellForm.Formula

/-!
# Shared helpers: the projection on the polynomials, in the weight of the cell

For `Common/CellForm.md`: `own_terms`, `potential_tails`, `rows_and_blocks`, `band_labels`, `holds`.

`‖·‖² = nsq`, `(F, H) = ipK`, `‖Pf‖² = psq`, `‖P_⊥f‖² = qsq`, all for the measure `K.nu = (r/r̂) dr dz`.
The box and the bases enter through `CellBasis K B`, which `H1box` gives (`CellBasis.of_box`).

Contents: the measures `nu` and `mu` of a cell; orthonormality; Pythagoras and the pairing with a rest; Young and
the weighted sums (shares); constant linear maps; polynomials within the degrees; the top coefficient of `r·f`;
the field of (H1).
-/

namespace Common.CellForm.Proj

open MeasureTheory Set Matrix Finset
open scoped ComplexConjugate InnerProductSpace ENNReal Polynomial

noncomputable section

/-! ## The measures of a cell -/

lemma isCompact_set (K : Rect) : IsCompact K.set := isCompact_Icc.prod isCompact_Icc

lemma measurableSet_set (K : Rect) : MeasurableSet K.set := measurableSet_Icc.prod measurableSet_Icc

instance finite_muA (K : Rect) : IsFiniteMeasure (muA K.set) := by
  unfold muA
  exact isFiniteMeasure_withDensity_ofReal
    (continuous_fst.continuousOn.integrableOn_compact (isCompact_set K)).hasFiniteIntegral

instance finite_mu (K : Rect) : IsFiniteMeasure K.mu := by unfold Rect.mu; infer_instance

instance finite_nu (K : Rect) : IsFiniteMeasure K.nu := by
  unfold Rect.nu
  split
  · exact finite_muA K
  · exact isFiniteMeasure_restrict.2 (isCompact_set K).measure_lt_top.ne

lemma nu_ac (K : Rect) : K.nu ≪ volume.restrict K.set := by
  unfold Rect.nu
  split
  · exact withDensity_absolutelyContinuous _ _
  · exact Measure.AbsolutelyContinuous.refl _

lemma ae_nu_mem (K : Rect) : ∀ᵐ x ∂K.nu, x ∈ K.set :=
  (nu_ac K).ae_le (ae_restrict_mem (measurableSet_set K))

lemma ae_mu_mem (K : Rect) : ∀ᵐ x ∂K.mu, x ∈ K.set :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem (measurableSet_set K))

lemma measurable_rhat (K : Rect) : Measurable fun x : Pos => K.rhat x.1 := by
  by_cases h : K.r₁ = 0
  · simp only [Rect.rhat, if_pos h]; exact measurable_const
  · simp only [Rect.rhat, if_neg h]; exact measurable_fst

lemma rlow_pos {K : Rect} (h0 : 0 ≤ K.r₁) : 0 < K.rlow := by
  unfold Rect.rlow
  split
  · exact one_pos
  · exact lt_of_le_of_ne h0 (Ne.symm ‹_›)

lemma rhat_bounds {K : Rect} {x : Pos} (hx : x ∈ K.set) : K.rlow ≤ K.rhat x.1 ∧ K.rhat x.1 ≤ K.rup := by
  unfold Rect.rlow Rect.rhat Rect.rup
  split
  · exact ⟨le_rfl, le_rfl⟩
  · exact ⟨hx.1.1, hx.1.2⟩

/-- `dμ_K = r̂ dν_K`. -/
lemma mu_eq_withDensity (K : Rect) : K.mu = K.nu.withDensity fun x => ENNReal.ofReal (K.rhat x.1) := by
  unfold Rect.mu Rect.nu Rect.rhat
  by_cases h : K.r₁ = 0
  · simp only [if_pos h, ENNReal.ofReal_one]
    exact withDensity_one.symm
  · simp only [if_neg h]
    rfl

lemma integral_mu {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Rect} (h0 : 0 ≤ K.r₁) (f : Pos → E) :
    ∫ x, f x ∂K.mu = ∫ x, K.rhat x.1 • f x ∂K.nu := by
  rw [mu_eq_withDensity, integral_withDensity_eq_integral_toReal_smul (measurable_rhat K).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ((ae_nu_mem K).mono fun x hx => ?_)
  have := (rlow_pos h0).le.trans (rhat_bounds hx).1
  simp only [ENNReal.toReal_ofReal this]

lemma mu_le_smul_nu (K : Rect) : K.mu ≤ ENNReal.ofReal K.rup • K.nu := by
  rw [mu_eq_withDensity, ← withDensity_const]
  exact withDensity_mono ((ae_nu_mem K).mono fun x hx => ENNReal.ofReal_le_ofReal (rhat_bounds hx).2)

lemma nu_le_smul_mu {K : Rect} (h0 : 0 ≤ K.r₁) : K.nu ≤ ENNReal.ofReal K.rlow⁻¹ • K.mu := by
  rw [mu_eq_withDensity, ← withDensity_smul _ (measurable_rhat K).ennreal_ofReal]
  calc K.nu = K.nu.withDensity 1 := withDensity_one.symm
    _ ≤ _ := by
      refine withDensity_mono ((ae_nu_mem K).mono fun x hx => ?_)
      have h1 := rlow_pos h0
      simp only [Pi.one_apply, Pi.smul_apply, smul_eq_mul]
      rw [← ENNReal.ofReal_mul (inv_nonneg.2 h1.le), ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [le_inv_mul_iff₀ h1, mul_one]
      exact (rhat_bounds hx).1

lemma memLp_mu_of_nu {E : Type*} [NormedAddCommGroup E] {K : Rect} {f : Pos → E} {p : ℝ≥0∞} (hf : MemLp f p K.nu) :
    MemLp f p K.mu :=
  hf.of_measure_le_smul ENNReal.ofReal_ne_top (mu_le_smul_nu K)

lemma memLp_nu_of_mu {E : Type*} [NormedAddCommGroup E] {K : Rect} (h0 : 0 ≤ K.r₁) {f : Pos → E} {p : ℝ≥0∞}
    (hf : MemLp f p K.mu) : MemLp f p K.nu :=
  hf.of_measure_le_smul ENNReal.ofReal_ne_top (nu_le_smul_mu h0)

lemma memLp_nu_of_continuousOn {E : Type*} [NormedAddCommGroup E] {K : Rect} {f : Pos → E}
    (hf : ContinuousOn f K.set) (p : ℝ≥0∞) : MemLp f p K.nu := by
  have h1 : AEStronglyMeasurable f K.nu :=
    (hf.aestronglyMeasurable_of_isCompact (isCompact_set K) (measurableSet_set K)).mono_ac (nu_ac K)
  obtain ⟨M, hM⟩ := (isCompact_set K).exists_bound_of_continuousOn hf
  exact MemLp.of_bound h1 M ((ae_nu_mem K).mono hM)

lemma memLp_mu_of_continuousOn {E : Type*} [NormedAddCommGroup E] {K : Rect} {f : Pos → E}
    (hf : ContinuousOn f K.set) (p : ℝ≥0∞) : MemLp f p K.mu :=
  memLp_mu_of_nu (memLp_nu_of_continuousOn hf p)

lemma integrable_rhat_mul {K : Rect} (h0 : 0 ≤ K.r₁) {g : Pos → ℝ} (hg : Integrable g K.nu) :
    Integrable (fun x => K.rhat x.1 * g x) K.nu := by
  refine hg.bdd_mul (c := K.rup) (measurable_rhat K).aestronglyMeasurable ((ae_nu_mem K).mono fun x hx => ?_)
  rw [Real.norm_of_nonneg ((rlow_pos h0).le.trans (rhat_bounds hx).1)]
  exact (rhat_bounds hx).2

lemma memLp_rhat_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Rect} (h0 : 0 ≤ K.r₁)
    {f : Pos → E} (hf : MemLp f 2 K.nu) : MemLp (fun x => K.rhat x.1 • f x) 2 K.nu := by
  refine MemLp.of_le_mul (c := K.rup) hf ((measurable_rhat K).aestronglyMeasurable.smul hf.1)
    ((ae_nu_mem K).mono fun x hx => ?_)
  rw [norm_smul, Real.norm_of_nonneg ((rlow_pos h0).le.trans (rhat_bounds hx).1)]
  exact mul_le_mul_of_nonneg_right (rhat_bounds hx).2 (norm_nonneg _)

/-! ## The bases -/

/-- The box and the two orthonormal families: the part of `H1box` that the projection needs. -/
structure CellBasis (K : Rect) (B : Bas) : Prop where
  r_nonneg : 0 ≤ K.r₁
  r_lt : K.r₁ < K.r₂
  z_lt : K.z₁ < K.z₂
  rbasis : RBasis K B.r
  zbasis : IsOrthonormalSystem K.z₁ K.z₂ B.z

lemma CellBasis.of_box {G : Globals} {C : CellSpec} {N : Num G C} (h : H1box N) : CellBasis C.K N.bas :=
  ⟨h.r_nonneg, h.r_lt, h.z_lt, h.rbasis, h.zbasis⟩

/-- `b_i(r) c_k(z)`. -/
def eb (B : Bas) (q : ℕ × ℕ) (x : Pos) : ℝ := (B.r q.1).eval x.1 * (B.z q.2).eval x.2

lemma continuous_eb (B : Bas) (q : ℕ × ℕ) : Continuous (eb B q) :=
  ((B.r q.1).continuous.comp continuous_fst).mul ((B.z q.2).continuous.comp continuous_snd)

lemma integrable_eb_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Rect} {B : Bas} {f : Pos → E}
    (hf : MemLp f 2 K.nu) (q : ℕ × ℕ) : Integrable (fun x => eb B q x • f x) K.nu := by
  have hf1 : Integrable f K.nu := hf.integrable one_le_two
  obtain ⟨M, hM⟩ := (isCompact_set K).exists_bound_of_continuousOn (continuous_eb B q).continuousOn
  exact hf1.bdd_smul M (continuous_eb B q).aestronglyMeasurable ((ae_nu_mem K).mono hM)

lemma integral_eb_mul {K : Rect} {B : Bas} (h : CellBasis K B) (q q' : ℕ × ℕ) :
    ∫ x, eb B q x * eb B q' x ∂K.nu = if q = q' then 1 else 0 := by
  have hz : ∫ z in Icc K.z₁ K.z₂, (B.z q.2).eval z * (B.z q'.2).eval z = if q.2 = q'.2 then (1 : ℝ) else 0 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h.z_lt.le]
    exact h.zbasis.2 q.2 q'.2
  have hfin : (if q.1 = q'.1 then (1 : ℝ) else 0) * (if q.2 = q'.2 then 1 else 0) = if q = q' then 1 else 0 := by
    by_cases h1 : q.1 = q'.1 <;> by_cases h2 : q.2 = q'.2 <;> simp [h1, h2, Prod.ext_iff]
  rcases eq_or_ne K.r₁ 0 with h0 | h0
  · have hr : ∫ r in Icc K.r₁ K.r₂, r * ((B.r q.1).eval r * (B.r q'.1).eval r)
        = if q.1 = q'.1 then (1 : ℝ) else 0 := by
      rw [h0, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (h0 ▸ h.r_lt).le,
        ← (h.rbasis.2 h0).2 q.1 q'.1]
      unfold ip
      refine intervalIntegral.integral_congr fun r _ => ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_X]; ring
    have hnu : K.nu = (volume.restrict K.set).withDensity fun x => ENNReal.ofReal x.1 := by
      unfold Rect.nu; rw [if_pos h0]; rfl
    rw [hnu, integral_withDensity_eq_integral_toReal_smul measurable_fst.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have e : ∫ x in K.set, (ENNReal.ofReal x.1).toReal • (eb B q x * eb B q' x)
        = ∫ x in K.set, (x.1 * ((B.r q.1).eval x.1 * (B.r q'.1).eval x.1))
            * ((B.z q.2).eval x.2 * (B.z q'.2).eval x.2) := by
      refine integral_congr_ae ((ae_restrict_mem (measurableSet_set K)).mono fun x hx => ?_)
      have : 0 ≤ x.1 := h.r_nonneg.trans hx.1.1
      simp only [ENNReal.toReal_ofReal this, smul_eq_mul, eb]; ring
    rw [e, ← hfin, ← hr, ← hz]
    exact setIntegral_prod_mul (fun r => r * ((B.r q.1).eval r * (B.r q'.1).eval r))
      (fun z => (B.z q.2).eval z * (B.z q'.2).eval z) _ _
  · have hr : ∫ r in Icc K.r₁ K.r₂, (B.r q.1).eval r * (B.r q'.1).eval r = if q.1 = q'.1 then (1 : ℝ) else 0 := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h.r_lt.le]
      exact (h.rbasis.1 h0).2 q.1 q'.1
    have hnu : K.nu = volume.restrict K.set := by unfold Rect.nu; rw [if_neg h0]
    have e : (fun x => eb B q x * eb B q' x) = fun x : Pos => ((B.r q.1).eval x.1 * (B.r q'.1).eval x.1)
        * ((B.z q.2).eval x.2 * (B.z q'.2).eval x.2) := by
      funext x; simp only [eb]; ring
    rw [hnu, e, ← hfin, ← hr, ← hz]
    exact setIntegral_prod_mul (fun r => (B.r q.1).eval r * (B.r q'.1).eval r)
      (fun z => (B.z q.2).eval z * (B.z q'.2).eval z) _ _

/-! ## Polynomials -/

/-- The polynomial `Σ_p b_{i(p)}(r) c_{k(p)}(z) a_p`, with `(i(p), k(p)) = ix p`. `sT` and `vT` are of this form. -/
def poly {E : Type*} [AddCommMonoid E] [Module ℝ E] (B : Bas) {α : Type*} [Fintype α] (ix : α → ℕ × ℕ)
    (a : α → E) (x : Pos) : E :=
  ∑ p, eb B (ix p) x • a p

/-- The index map of `Fin n × Fin n`. -/
def ix2 (n : ℕ) (p : Fin n × Fin n) : ℕ × ℕ := (p.1.val, p.2.val)

lemma ix2_inj (n : ℕ) : Function.Injective (ix2 n) := fun p q h => by
  simp only [ix2, Prod.mk.injEq] at h
  exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)

lemma ix2_le (d : ℕ) (p : Fin (d + 1) × Fin (d + 1)) : (ix2 (d + 1) p).1 ≤ d ∧ (ix2 (d + 1) p).2 ≤ d :=
  ⟨Nat.le_of_lt_succ p.1.isLt, Nat.le_of_lt_succ p.2.isLt⟩

section Poly

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Rect} {B : Bas} {α : Type*} [Fintype α]

lemma continuous_poly (B : Bas) (ix : α → ℕ × ℕ) (a : α → E) : Continuous (poly B ix a) :=
  continuous_finsetSum _ fun _ _ => (continuous_eb B _).smul continuous_const

lemma memLp_poly_nu (K : Rect) (B : Bas) (ix : α → ℕ × ℕ) (a : α → E) (p : ℝ≥0∞) : MemLp (poly B ix a) p K.nu :=
  memLp_nu_of_continuousOn (continuous_poly B ix a).continuousOn p

lemma memLp_poly_mu (K : Rect) (B : Bas) (ix : α → ℕ × ℕ) (a : α → E) (p : ℝ≥0∞) : MemLp (poly B ix a) p K.mu :=
  memLp_mu_of_nu (memLp_poly_nu K B ix a p)

lemma map_poly {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] (L : E →L[ℝ] E') (ix : α → ℕ × ℕ)
    (a : α → E) (x : Pos) : L (poly B ix a x) = poly B ix (fun p => L (a p)) x := by
  simp only [poly, map_sum, map_smul]

lemma proj_eq_poly (K : Rect) (B : Bas) (d : ℕ) (f : Pos → E) :
    proj K B d f = poly B (ix2 (d + 1)) fun p => co K B f p.1 p.2 := by
  funext x
  unfold proj poly
  rw [Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range
    (fun i => ∑ k ∈ range (d + 1), ((B.r i).eval x.1 * (B.z k).eval x.2) • co K B f i k)]
  exact Finset.sum_congr rfl fun i _ => (Fin.sum_univ_eq_sum_range
    (fun k => ((B.r i).eval x.1 * (B.z k).eval x.2) • co K B f i k) (d + 1)).symm

/-- `proj_eq_poly` for the degrees `≤ m − 1`, in the form that `vT` has. -/
lemma proj_pred (K : Rect) (B : Bas) (m : ℕ) (hm : 1 ≤ m) (f : Pos → E) :
    proj K B (m - 1) f = poly B (ix2 m) fun p => co K B f p.1 p.2 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  exact proj_eq_poly K B n f

lemma memLp_proj (K : Rect) (B : Bas) (d : ℕ) (f : Pos → E) (p : ℝ≥0∞) : MemLp (proj K B d f) p K.nu := by
  rw [proj_eq_poly]; exact memLp_poly_nu _ _ _ _ _

lemma memLp_perp (B : Bas) (d : ℕ) {f : Pos → E} (hf : MemLp f 2 K.nu) : MemLp (perp K B d f) 2 K.nu :=
  hf.sub (memLp_proj K B d f 2)

lemma proj_add_perp (K : Rect) (B : Bas) (d : ℕ) (f : Pos → E) :
    (fun x => proj K B d f x + perp K B d f x) = f := by
  funext x; simp only [perp, add_sub_cancel]

/-! ### Linearity of the coefficients and of the projection -/

lemma co_sum {ι : Type*} (t : Finset ι) (F : ι → Pos → E) (hF : ∀ j ∈ t, MemLp (F j) 2 K.nu) (i k : ℕ) :
    co K B (fun x => ∑ j ∈ t, F j x) i k = ∑ j ∈ t, co K B (F j) i k := by
  unfold co
  simp only [Finset.smul_sum]
  exact integral_finsetSum _ fun j hj => integrable_eb_smul (hF j hj) (i, k)

lemma co_add {f g : Pos → E} (hf : MemLp f 2 K.nu) (hg : MemLp g 2 K.nu) (i k : ℕ) :
    co K B (fun x => f x + g x) i k = co K B f i k + co K B g i k := by
  unfold co
  simp only [smul_add]
  exact integral_add (integrable_eb_smul hf (i, k)) (integrable_eb_smul hg (i, k))

lemma co_zero (K : Rect) (B : Bas) (i k : ℕ) : co K B (fun _ => (0 : E)) i k = 0 := by
  simp [co]

lemma perp_zero (K : Rect) (B : Bas) (d : ℕ) : perp K B d (fun _ => (0 : E)) = fun _ => 0 := by
  funext x; simp [perp, proj, co_zero]

lemma perp_sum {ι : Type*} (d : ℕ) (t : Finset ι) (F : ι → Pos → E) (hF : ∀ j ∈ t, MemLp (F j) 2 K.nu) :
    perp K B d (fun x => ∑ j ∈ t, F j x) = fun x => ∑ j ∈ t, perp K B d (F j) x := by
  funext x
  unfold perp proj
  rw [Finset.sum_sub_distrib]
  congr 1
  simp only [co_sum t F hF, Finset.smul_sum]
  exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm

lemma perp_add (d : ℕ) {f g : Pos → E} (hf : MemLp f 2 K.nu) (hg : MemLp g 2 K.nu) :
    perp K B d (fun x => f x + g x) = fun x => perp K B d f x + perp K B d g x := by
  funext x
  unfold perp proj
  simp only [co_add hf hg, smul_add, Finset.sum_add_distrib]
  abel

/-! ### Constant linear maps -/

variable [CompleteSpace E] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']

lemma co_comp (L : E →L[ℝ] E') {f : Pos → E} (hf : MemLp f 2 K.nu) (i k : ℕ) :
    co K B (fun x => L (f x)) i k = L (co K B f i k) := by
  refine Eq.trans ?_ (L.integral_comp_comm (integrable_eb_smul hf (i, k)))
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => (map_smul L _ _).symm)

/-- `P_⊥` commutes with a constant linear map. -/
lemma perp_comp (L : E →L[ℝ] E') (d : ℕ) {f : Pos → E} (hf : MemLp f 2 K.nu) :
    perp K B d (fun x => L (f x)) = fun x => L (perp K B d f x) := by
  funext x
  simp only [perp, proj, map_sub, map_sum, map_smul, co_comp L hf]

/-! ### Polynomials within the degrees -/

lemma co_poly (h : CellBasis K B) (ix : α → ℕ × ℕ) (a : α → E) (i k : ℕ) :
    co K B (poly B ix a) i k = ∑ p, if ix p = (i, k) then a p else 0 := by
  unfold co poly
  have e1 : ∀ x : Pos, ((B.r i).eval x.1 * (B.z k).eval x.2) • ∑ p, eb B (ix p) x • a p
      = ∑ p, (eb B (i, k) x * eb B (ix p) x) • a p := fun x => by
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun p _ => smul_smul _ _ _
  simp only [e1]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_smul_const, integral_eb_mul h]
    by_cases hp : (i, k) = ix p
    · rw [if_pos hp, if_pos hp.symm, one_smul]
    · rw [if_neg hp, if_neg (Ne.symm hp), zero_smul]
  · intro p _
    have hc : MemLp (fun x => eb B (i, k) x * eb B (ix p) x) 1 K.nu :=
      memLp_nu_of_continuousOn ((continuous_eb B _).mul (continuous_eb B _)).continuousOn 1
    exact (memLp_one_iff_integrable.1 hc).smul_const _

lemma co_poly_self (h : CellBasis K B) (ix : α → ℕ × ℕ) (hix : Function.Injective ix) (a : α → E) (p : α) :
    co K B (poly B ix a) (ix p).1 (ix p).2 = a p := by
  rw [co_poly h, Finset.sum_eq_single p]
  · rw [if_pos rfl]
  · exact fun q _ hq => if_neg fun e => hq (hix e)
  · simp

/-- A polynomial within the degrees is its own projection. -/
lemma proj_poly (h : CellBasis K B) {d : ℕ} (ix : α → ℕ × ℕ) (a : α → E) (hd : ∀ p, (ix p).1 ≤ d ∧ (ix p).2 ≤ d) :
    proj K B d (poly B ix a) = poly B ix a := by
  funext x
  rw [proj_eq_poly]
  show ∑ q, eb B (ix2 (d + 1) q) x • co K B (poly B ix a) (ix2 (d + 1) q).1 (ix2 (d + 1) q).2
    = ∑ p, eb B (ix p) x • a p
  simp only [co_poly h, Prod.mk.eta, Finset.smul_sum, smul_ite, smul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h1 : (ix p).1 < d + 1 := Nat.lt_succ_of_le (hd p).1
  have h2 : (ix p).2 < d + 1 := Nat.lt_succ_of_le (hd p).2
  have hp : ix p = ix2 (d + 1) (⟨(ix p).1, h1⟩, ⟨(ix p).2, h2⟩) := rfl
  rw [Finset.sum_eq_single (⟨(ix p).1, h1⟩, ⟨(ix p).2, h2⟩)]
  · rw [if_pos hp, ← hp]
  · intro q _ hq
    rw [if_neg]
    exact fun e => hq (ix2_inj _ (e.symm.trans hp))
  · simp

lemma perp_poly (h : CellBasis K B) {d : ℕ} (ix : α → ℕ × ℕ) (a : α → E) (hd : ∀ p, (ix p).1 ≤ d ∧ (ix p).2 ≤ d) :
    perp K B d (poly B ix a) = fun _ => 0 := by
  funext x; simp only [perp, proj_poly h ix a hd, sub_self]

lemma co_perp (h : CellBasis K B) {d : ℕ} {f : Pos → E} (hf : MemLp f 2 K.nu) {i k : ℕ} (hi : i ≤ d) (hk : k ≤ d) :
    co K B (perp K B d f) i k = 0 := by
  have h1 : co K B (proj K B d f) i k = co K B f i k := by
    rw [proj_eq_poly]
    exact co_poly_self h (ix2 (d + 1)) (ix2_inj _) (fun p => co K B f p.1 p.2)
      (⟨i, Nat.lt_succ_of_le hi⟩, ⟨k, Nat.lt_succ_of_le hk⟩)
  have h2 := co_add (B := B) (memLp_proj K B d f 2) (memLp_perp B d hf) i k
  rw [proj_add_perp, h1] at h2
  exact left_eq_add.1 h2

lemma perp_perp (h : CellBasis K B) (d : ℕ) {f : Pos → E} (hf : MemLp f 2 K.nu) :
    perp K B d (perp K B d f) = perp K B d f := by
  funext x
  have e : proj K B d (perp K B d f) x = 0 := by
    unfold proj
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun k hk => ?_
    rw [co_perp h hf (Nat.le_of_lt_succ (mem_range.1 hi)) (Nat.le_of_lt_succ (mem_range.1 hk)), smul_zero]
  show perp K B d f x - proj K B d (perp K B d f) x = perp K B d f x
  rw [e, sub_zero]

end Poly

/-! ## Pythagoras and the pairing with a rest

`E` is `Vec` or `Fam`. -/

lemma integrable_inner {β : Type*} [MeasurableSpace β] {μ : Measure β} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {F H : β → E} (hF : MemLp F 2 μ) (hH : MemLp H 2 μ) :
    Integrable (fun x => ⟪F x, H x⟫_ℂ) μ := by
  have h1 := (memLp_two_iff_integrable_sq_norm hF.1).1 hF
  have h2 := (memLp_two_iff_integrable_sq_norm hH.1).1 hH
  refine ((h1.add h2).div_const 2).mono' (hF.1.inner (𝕜 := ℂ) hH.1) (Filter.Eventually.of_forall fun x => ?_)
  refine (norm_inner_le_norm _ _).trans ?_
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖F x‖ - ‖H x‖)]

lemma neg_le_two_re_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (u v : E) {a : ℝ}
    (ha : 0 < a) : -(a * ‖u‖ ^ 2 + ‖v‖ ^ 2 / a) ≤ 2 * (⟪u, v⟫_ℂ).re := by
  have h1 : |(⟪u, v⟫_ℂ).re| ≤ ‖u‖ * ‖v‖ := (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
  have h2 : 2 * (‖u‖ * ‖v‖) ≤ a * ‖u‖ ^ 2 + ‖v‖ ^ 2 / a := by
    have e : a * ‖u‖ ^ 2 + ‖v‖ ^ 2 / a - 2 * (‖u‖ * ‖v‖) = (a * ‖u‖ - ‖v‖) ^ 2 / a := by
      field_simp
      ring
    have h3 : 0 ≤ (a * ‖u‖ - ‖v‖) ^ 2 / a := by positivity
    linarith
  linarith [(abs_le.1 h1).1]

lemma ipK_conj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (K : Rect) (F H : Pos → E) :
    ipK K F H = conj (ipK K H F) := by
  unfold ipK
  rw [← integral_conj]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => (inner_conj_symm _ _).symm)

lemma ipK_re_comm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (K : Rect) (F H : Pos → E) :
    (ipK K F H).re = (ipK K H F).re := by
  rw [ipK_conj, Complex.conj_re]

lemma ipK_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (K : Rect) (f : Pos → E) :
    ipK K f f = (nsq K f : ℂ) := by
  unfold ipK nsq
  rw [← integral_complex_ofReal]
  congr 1; funext x
  rw [inner_self_eq_norm_sq_to_K]
  norm_num

lemma nsq_nonneg {E : Type*} [NormedAddCommGroup E] (K : Rect) (f : Pos → E) : 0 ≤ nsq K f :=
  integral_nonneg fun _ => sq_nonneg _

lemma psq_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : Rect) (B : Bas) (d : ℕ) (f : Pos → E) :
    0 ≤ psq K B d f :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- `2 Re (F, H) ≥ −(a‖F‖² + ‖H‖²/a)`. -/
lemma two_re_ipK_ge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {K : Rect} {F H : Pos → E}
    (hF : MemLp F 2 K.nu) (hH : MemLp H 2 K.nu) {a : ℝ} (ha : 0 < a) :
    -(a * nsq K F + nsq K H / a) ≤ 2 * (ipK K F H).re := by
  have hi := integrable_inner hF hH
  have h1 := (memLp_two_iff_integrable_sq_norm hF.1).1 hF
  have h2 := (memLp_two_iff_integrable_sq_norm hH.1).1 hH
  have e : (ipK K F H).re = ∫ x, (⟪F x, H x⟫_ℂ).re ∂K.nu := (integral_re hi).symm
  unfold nsq
  rw [e, ← integral_const_mul, ← integral_const_mul, ← integral_div,
    ← integral_add (h1.const_mul a) (h2.div_const a), ← integral_neg]
  exact integral_mono ((h1.const_mul a).add (h2.div_const a)).neg (hi.re.const_mul 2)
    fun x => neg_le_two_re_inner _ _ ha

lemma ipK_add_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {K : Rect} {F F' H : Pos → E}
    (hF : MemLp F 2 K.nu) (hF' : MemLp F' 2 K.nu) (hH : MemLp H 2 K.nu) :
    ipK K (fun x => F x + F' x) H = ipK K F H + ipK K F' H := by
  unfold ipK
  simp only [inner_add_left]
  exact integral_add (integrable_inner hF hH) (integrable_inner hF' hH)

lemma ipK_add_right {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {K : Rect} {F H H' : Pos → E}
    (hF : MemLp F 2 K.nu) (hH : MemLp H 2 K.nu) (hH' : MemLp H' 2 K.nu) :
    ipK K F (fun x => H x + H' x) = ipK K F H + ipK K F H' := by
  unfold ipK
  simp only [inner_add_right]
  exact integral_add (integrable_inner hF hH) (integrable_inner hF hH')

section Inner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

lemma rsmul (a : ℝ) (v : E) : a • v = (a : ℂ) • v := (algebraMap_smul ℂ a v).symm

lemma inner_rsmul_left (a : ℝ) (u v : E) : ⟪a • u, v⟫_ℂ = a * ⟪u, v⟫_ℂ := by
  rw [rsmul, inner_smul_left, Complex.conj_ofReal]

lemma inner_rsmul_right (a : ℝ) (u v : E) : ⟪u, a • v⟫_ℂ = a * ⟪u, v⟫_ℂ := by
  rw [rsmul, inner_smul_right]

/-- A real factor may stand on either side. -/
lemma ipK_rsmul (K : Rect) (c : Pos → ℝ) (F H : Pos → E) :
    ipK K (fun x => c x • F x) H = ipK K F (fun x => c x • H x) := by
  unfold ipK
  simp only [inner_rsmul_left, inner_rsmul_right]

/-- `∫_K F̄·H = (F, r̂H)`. -/
lemma integral_inner_mu {K : Rect} (h0 : 0 ≤ K.r₁) (F H : Pos → E) :
    ∫ x, ⟪F x, H x⟫_ℂ ∂K.mu = ipK K F (fun x => K.rhat x.1 • H x) := by
  rw [integral_mu h0]
  unfold ipK
  simp only [Complex.real_smul, inner_rsmul_right]

variable {K : Rect} {B : Bas} [CompleteSpace E] {α : Type*} [Fintype α]

lemma ipK_poly_left {f : Pos → E} (hf : MemLp f 2 K.nu) (ix : α → ℕ × ℕ) (a : α → E) :
    ipK K (poly B ix a) f = ∑ p, ⟪a p, co K B f (ix p).1 (ix p).2⟫_ℂ := by
  unfold ipK
  simp only [poly, sum_inner]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun p _ => ?_
    have e1 : ∀ x, ⟪eb B (ix p) x • a p, f x⟫_ℂ = ⟪a p, eb B (ix p) x • f x⟫_ℂ := fun x => by
      rw [inner_rsmul_left, inner_rsmul_right]
    simp only [e1]
    exact integral_inner (integrable_eb_smul hf _) _
  · intro p _
    exact integrable_inner (memLp_nu_of_continuousOn ((continuous_eb B _).smul continuous_const).continuousOn 2) hf

lemma nsq_poly (h : CellBasis K B) (ix : α → ℕ × ℕ) (hix : Function.Injective ix) (a : α → E) :
    nsq K (poly B ix a) = ∑ p, ‖a p‖ ^ 2 := by
  have h1 := ipK_poly_left (B := B) (memLp_poly_nu K B ix a 2) ix a
  simp only [co_poly_self h ix hix] at h1
  rw [ipK_self] at h1
  have h2 := congrArg Complex.re h1
  rw [Complex.ofReal_re, Complex.re_sum] at h2
  exact h2.trans (Finset.sum_congr rfl fun p _ => inner_self_eq_norm_sq (𝕜 := ℂ) (a p))

/-- `‖Pf‖²` of the data file is the norm of the projection. -/
lemma nsq_proj (h : CellBasis K B) (d : ℕ) (f : Pos → E) : nsq K (proj K B d f) = psq K B d f := by
  rw [proj_eq_poly, nsq_poly h _ (ix2_inj _), Fintype.sum_prod_type]
  unfold psq
  rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ k ∈ range (d + 1), ‖co K B f i k‖ ^ 2)]
  exact Finset.sum_congr rfl fun i _ => Fin.sum_univ_eq_sum_range (fun k => ‖co K B f i k‖ ^ 2) (d + 1)

/-- A polynomial within the degrees is orthogonal to every rest. -/
lemma ipK_poly_perp (h : CellBasis K B) {d : ℕ} {f : Pos → E} (hf : MemLp f 2 K.nu) (ix : α → ℕ × ℕ) (a : α → E)
    (hd : ∀ p, (ix p).1 ≤ d ∧ (ix p).2 ≤ d) : ipK K (poly B ix a) (perp K B d f) = 0 := by
  rw [ipK_poly_left (memLp_perp B d hf)]
  exact Finset.sum_eq_zero fun p _ => by rw [co_perp h hf (hd p).1 (hd p).2, inner_zero_right]

lemma ipK_proj_perp (h : CellBasis K B) (d : ℕ) (f : Pos → E) {g : Pos → E} (hg : MemLp g 2 K.nu) :
    ipK K (proj K B d f) (perp K B d g) = 0 := by
  rw [proj_eq_poly]
  exact ipK_poly_perp h hg _ _ (ix2_le d)

lemma ipK_perp_proj (h : CellBasis K B) (d : ℕ) {f : Pos → E} (hf : MemLp f 2 K.nu) (g : Pos → E) :
    ipK K (perp K B d f) (proj K B d g) = 0 := by
  rw [ipK_conj, ipK_proj_perp h d g hf, map_zero]

/-- The pairing with a rest sees only the rest of the other side. -/
lemma ipK_perp_left (h : CellBasis K B) (d : ℕ) {f g : Pos → E} (hf : MemLp f 2 K.nu) (hg : MemLp g 2 K.nu) :
    ipK K (perp K B d f) g = ipK K (perp K B d f) (perp K B d g) := by
  conv_lhs => rw [← proj_add_perp K B d g]
  rw [ipK_add_right (memLp_perp B d hf) (memLp_proj K B d g 2) (memLp_perp B d hg), ipK_perp_proj h d hf,
    zero_add]

lemma ipK_perp_right (h : CellBasis K B) (d : ℕ) {f g : Pos → E} (hf : MemLp f 2 K.nu) (hg : MemLp g 2 K.nu) :
    ipK K f (perp K B d g) = ipK K (perp K B d f) (perp K B d g) := by
  rw [ipK_conj, ipK_perp_left h d hg hf, ← ipK_conj]

/-- `(f, g) = (Pf, Pg) + (P_⊥f, P_⊥g)`. -/
lemma ipK_split (h : CellBasis K B) (d : ℕ) {f g : Pos → E} (hf : MemLp f 2 K.nu) (hg : MemLp g 2 K.nu) :
    ipK K f g = ipK K (proj K B d f) (proj K B d g) + ipK K (perp K B d f) (perp K B d g) := by
  conv_lhs => rw [← proj_add_perp K B d f]
  rw [ipK_add_left (memLp_proj K B d f 2) (memLp_perp B d hf) hg, ipK_perp_left h d hf hg]
  congr 1
  conv_lhs => rw [← proj_add_perp K B d g]
  rw [ipK_add_right (memLp_proj K B d f 2) (memLp_proj K B d g 2) (memLp_perp B d hg), ipK_proj_perp h d f hg,
    add_zero]

/-- `‖f‖² = ‖Pf‖² + ‖f − Pf‖²`. -/
lemma nsq_split (h : CellBasis K B) (d : ℕ) {f : Pos → E} (hf : MemLp f 2 K.nu) :
    nsq K f = psq K B d f + nsq K (perp K B d f) := by
  have h1 := ipK_split h d hf hf
  rw [ipK_self, ipK_self, ipK_self, nsq_proj h] at h1
  exact_mod_cast h1

lemma qsq_eq (h : CellBasis K B) (d : ℕ) {f : Pos → E} (hf : MemLp f 2 K.nu) :
    qsq K B d f = nsq K (perp K B d f) := by
  unfold qsq; rw [nsq_split h d hf]; ring

omit [InnerProductSpace ℂ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E] in
lemma nsq_eq_psq_add_qsq (K : Rect) (B : Bas) (d : ℕ) (f : Pos → E) : nsq K f = psq K B d f + qsq K B d f := by
  unfold qsq; ring

lemma qsq_nonneg (h : CellBasis K B) (d : ℕ) {f : Pos → E} (hf : MemLp f 2 K.nu) : 0 ≤ qsq K B d f := by
  rw [qsq_eq h d hf]; exact nsq_nonneg _ _

lemma psq_le_nsq (h : CellBasis K B) (d : ℕ) {f : Pos → E} (hf : MemLp f 2 K.nu) : psq K B d f ≤ nsq K f := by
  have := qsq_nonneg h d hf; unfold qsq at this; linarith

/-- (P2): `2 Re (P_⊥f, g) ≥ −β‖P_⊥f‖² − ‖P_⊥g‖²/β`. -/
lemma two_re_ipK_perp_ge (h : CellBasis K B) (d : ℕ) {f g : Pos → E} (hf : MemLp f 2 K.nu) (hg : MemLp g 2 K.nu)
    {β : ℝ} (hβ : 0 < β) : -(β * qsq K B d f + qsq K B d g / β) ≤ 2 * (ipK K (perp K B d f) g).re := by
  rw [ipK_perp_left h d hf hg, qsq_eq h d hf, qsq_eq h d hg]
  exact two_re_ipK_ge (memLp_perp B d hf) (memLp_perp B d hg) hβ

lemma two_re_ipK_proj_ge (h : CellBasis K B) (d : ℕ) (f g : Pos → E) {a : ℝ} (ha : 0 < a) :
    -(a * psq K B d f + psq K B d g / a) ≤ 2 * (ipK K (proj K B d f) (proj K B d g)).re := by
  rw [← nsq_proj h d f, ← nsq_proj h d g]
  exact two_re_ipK_ge (memLp_proj K B d f 2) (memLp_proj K B d g 2) ha

/-- A polynomial within the degrees and a rest: the squares add. -/
lemma nsq_poly_add_perp (h : CellBasis K B) {d : ℕ} {f : Pos → E} (hf : MemLp f 2 K.nu) (ix : α → ℕ × ℕ)
    (a : α → E) (hd : ∀ p, (ix p).1 ≤ d ∧ (ix p).2 ≤ d) :
    nsq K (fun x => poly B ix a x + perp K B d f x) = nsq K (poly B ix a) + nsq K (perp K B d f) := by
  have hP := memLp_poly_nu K B ix a 2
  have hQ := memLp_perp B d hf
  have e1 : perp K B d (fun x => poly B ix a x + perp K B d f x) = perp K B d f := by
    rw [perp_add d hP hQ, perp_poly h ix a hd, perp_perp h d hf]
    simp
  have e2 : proj K B d (fun x => poly B ix a x + perp K B d f x) = poly B ix a := by
    funext x
    set g : Pos → E := fun x => poly B ix a x + perp K B d f x with hg
    have h3 : g x - proj K B d g x = perp K B d f x := congrFun e1 x
    calc proj K B d g x = g x - (g x - proj K B d g x) := (sub_sub_cancel _ _).symm
      _ = (poly B ix a x + perp K B d f x) - perp K B d f x := by rw [h3]
      _ = poly B ix a x := add_sub_cancel_right _ _
  have hg : MemLp (fun x => poly B ix a x + perp K B d f x) 2 K.nu := hP.add hQ
  rw [nsq_split h d hg, ← nsq_proj h, e1, e2]

/-! ### Constant maps: the bound -/

omit [InnerProductSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E] in
lemma nsq_le_of_norm_le {E' : Type*} [NormedAddCommGroup E'] {f : Pos → E} {g : Pos → E'} {c : ℝ}
    (hf : MemLp f 2 K.nu) (hg : MemLp g 2 K.nu) (hle : ∀ x, ‖g x‖ ^ 2 ≤ c * ‖f x‖ ^ 2) : nsq K g ≤ c * nsq K f := by
  unfold nsq
  rw [← integral_const_mul]
  exact integral_mono ((memLp_two_iff_integrable_sq_norm hg.1).1 hg)
    (((memLp_two_iff_integrable_sq_norm hf.1).1 hf).const_mul c) hle

lemma qsq_le_of_norm_le {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [NormedSpace ℝ E']
    [IsScalarTower ℝ ℂ E'] [CompleteSpace E'] (h : CellBasis K B) (d : ℕ) (L : E →L[ℝ] E') {c : ℝ}
    (hL : ∀ v, ‖L v‖ ^ 2 ≤ c * ‖v‖ ^ 2) {f : Pos → E} (hf : MemLp f 2 K.nu) :
    qsq K B d (fun x => L (f x)) ≤ c * qsq K B d f := by
  have hg : MemLp (fun x => L (f x)) 2 K.nu := L.comp_memLp' hf
  rw [qsq_eq h d hg, qsq_eq h d hf, perp_comp L d hf]
  exact nsq_le_of_norm_le (memLp_perp B d hf) (L.comp_memLp' (memLp_perp B d hf)) fun x => hL _

lemma qsq_const_smul (h : CellBasis K B) (d : ℕ) (c : ℝ) {f : Pos → E} (hf : MemLp f 2 K.nu) :
    qsq K B d (fun x => c • f x) = c ^ 2 * qsq K B d f := by
  have e : perp K B d (fun x => c • f x) = fun x => c • perp K B d f x :=
    perp_comp (c • ContinuousLinearMap.id ℝ E) d hf
  have hg : MemLp (fun x => c • f x) 2 K.nu := hf.const_smul c
  rw [qsq_eq h d hg, qsq_eq h d hf, e]
  unfold nsq
  rw [← integral_const_mul]
  congr 1; funext x
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

end Inner

/-! ## Weighted sums: the shares -/

lemma norm_sum_sq_le {F : Type*} [SeminormedAddCommGroup F] {ι : Type*} (t : Finset ι) (v : ι → F) (w : ι → ℝ)
    (hw : ∀ i ∈ t, 0 ≤ w i) (hs : ∑ i ∈ t, w i ≤ 1) (h0 : ∀ i ∈ t, w i = 0 → ‖v i‖ = 0) :
    ‖∑ i ∈ t, v i‖ ^ 2 ≤ ∑ i ∈ t, ‖v i‖ ^ 2 / w i := by
  have h1 : ‖∑ i ∈ t, v i‖ ≤ ∑ i ∈ t, √(w i) * (‖v i‖ / √(w i)) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rcases eq_or_lt_of_le (hw i hi) with h | h
    · rw [h0 i hi h.symm, zero_div, mul_zero]
    · rw [mul_div_cancel₀ _ (Real.sqrt_pos.2 h).ne']
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq t (fun i => √(w i)) (fun i => ‖v i‖ / √(w i))
  have h3 : ∑ i ∈ t, √(w i) ^ 2 = ∑ i ∈ t, w i := Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hw i hi)
  have h4 : ∑ i ∈ t, (‖v i‖ / √(w i)) ^ 2 = ∑ i ∈ t, ‖v i‖ ^ 2 / w i :=
    Finset.sum_congr rfl fun i hi => by rw [div_pow, Real.sq_sqrt (hw i hi)]
  rw [h3, h4] at h2
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (h2.trans ?_)
  exact mul_le_of_le_one_left (Finset.sum_nonneg fun i hi => div_nonneg (sq_nonneg _) (hw i hi)) hs

/-- (P3) for `‖·‖²`. A weight may be 0 where the term is 0. -/
lemma nsq_sum_le {E : Type*} [NormedAddCommGroup E] {K : Rect} {ι : Type*} (t : Finset ι) (F : ι → Pos → E)
    (hF : ∀ i ∈ t, MemLp (F i) 2 K.nu) (w : ι → ℝ) (hw : ∀ i ∈ t, 0 ≤ w i) (hs : ∑ i ∈ t, w i ≤ 1)
    (h0 : ∀ i ∈ t, w i = 0 → ∀ x, F i x = 0) :
    nsq K (fun x => ∑ i ∈ t, F i x) ≤ ∑ i ∈ t, nsq K (F i) / w i := by
  have hi : ∀ i ∈ t, Integrable (fun x => ‖F i x‖ ^ 2 / w i) K.nu := fun i hi =>
    ((memLp_two_iff_integrable_sq_norm (hF i hi).1).1 (hF i hi)).div_const _
  have hsum : MemLp (fun x => ∑ i ∈ t, F i x) 2 K.nu := memLp_finsetSum t hF
  unfold nsq
  simp only [← integral_div]
  rw [← integral_finsetSum _ hi]
  exact integral_mono ((memLp_two_iff_integrable_sq_norm hsum.1).1 hsum) (integrable_finsetSum _ hi)
    fun x => norm_sum_sq_le t _ w hw hs fun i hi h => by rw [h0 i hi h x, norm_zero]

section Sums

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [CompleteSpace E] {K : Rect} {B : Bas} {ι : Type*}

/-- (P3) for `‖P_⊥·‖²`. -/
lemma qsq_sum_le (h : CellBasis K B) (d : ℕ) (t : Finset ι) (F : ι → Pos → E) (hF : ∀ i ∈ t, MemLp (F i) 2 K.nu)
    (w : ι → ℝ) (hw : ∀ i ∈ t, 0 ≤ w i) (hs : ∑ i ∈ t, w i ≤ 1) (h0 : ∀ i ∈ t, w i = 0 → ∀ x, F i x = 0) :
    qsq K B d (fun x => ∑ i ∈ t, F i x) ≤ ∑ i ∈ t, qsq K B d (F i) / w i := by
  rw [qsq_eq h d (memLp_finsetSum t hF : MemLp (fun x => ∑ i ∈ t, F i x) 2 K.nu), perp_sum d t F hF]
  refine (nsq_sum_le t (fun i => perp K B d (F i)) (fun i hi => memLp_perp B d (hF i hi)) w hw hs
    fun i hi hz x => ?_).trans_eq (Finset.sum_congr rfl fun i hi => by rw [qsq_eq h d (hF i hi)])
  have e : F i = fun _ => 0 := funext (h0 i hi hz)
  rw [e, perp_zero]

omit [InnerProductSpace ℂ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E] in
/-- (P3) for `‖P·‖²`. -/
lemma psq_sum_le (d : ℕ) (t : Finset ι) (F : ι → Pos → E) (hF : ∀ i ∈ t, MemLp (F i) 2 K.nu)
    (w : ι → ℝ) (hw : ∀ i ∈ t, 0 ≤ w i) (hs : ∑ i ∈ t, w i ≤ 1) (h0 : ∀ i ∈ t, w i = 0 → ∀ x, F i x = 0) :
    psq K B d (fun x => ∑ i ∈ t, F i x) ≤ ∑ i ∈ t, psq K B d (F i) / w i := by
  unfold psq
  simp only [co_sum t F hF]
  have e : ∀ j ∈ t, (∑ i ∈ range (d + 1), ∑ k ∈ range (d + 1), ‖co K B (F j) i k‖ ^ 2) / w j
      = ∑ i ∈ range (d + 1), ∑ k ∈ range (d + 1), ‖co K B (F j) i k‖ ^ 2 / w j := fun j _ => by
    simp only [Finset.sum_div]
  rw [Finset.sum_congr rfl e, Finset.sum_comm (s := t)]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_comm (s := t)]
  refine Finset.sum_le_sum fun k _ => norm_sum_sq_le t _ w hw hs fun j hj hz => ?_
  have e0 : F j = fun _ => 0 := funext (h0 j hj hz)
  rw [e0, co_zero, norm_zero]

/-- (P4). -/
lemma qsq_add_le (h : CellBasis K B) (d : ℕ) {f g : Pos → E} (hf : MemLp f 2 K.nu) (hg : MemLp g 2 K.nu) {θ : ℝ}
    (h0 : 0 < θ) (h1 : θ < 1) :
    qsq K B d (fun x => f x + g x) ≤ qsq K B d f / θ + qsq K B d g / (1 - θ) := by
  have h1' : 0 < 1 - θ := sub_pos.2 h1
  have := qsq_sum_le h d (Finset.univ : Finset (Fin 2)) ![f, g] (by simp [Fin.forall_fin_two, hf, hg]) ![θ, 1 - θ]
    (by simp [Fin.forall_fin_two, h0.le, h1'.le]) (by simp [Fin.sum_univ_two])
    (by simp [Fin.forall_fin_two, h0.ne', h1'.ne'])
  simpa [Fin.sum_univ_two] using this

/-- One term with the share `w0` and a family with the shares `w`. -/
lemma qsq_add_sum_le (h : CellBasis K B) (d : ℕ) {f : Pos → E} (hf : MemLp f 2 K.nu) (t : Finset ι)
    (F : ι → Pos → E) (hF : ∀ i ∈ t, MemLp (F i) 2 K.nu) (w0 : ℝ) (w : ι → ℝ) (h0 : 0 < w0)
    (hw : ∀ i ∈ t, 0 ≤ w i) (hs : w0 + ∑ i ∈ t, w i ≤ 1) (hz : ∀ i ∈ t, w i = 0 → ∀ x, F i x = 0) :
    qsq K B d (fun x => f x + ∑ i ∈ t, F i x) ≤ qsq K B d f / w0 + ∑ i ∈ t, qsq K B d (F i) / w i := by
  have := qsq_sum_le h d (Finset.insertNone t) (fun o => o.elim f F)
    (fun o ho => by
      cases o with
      | none => exact hf
      | some i => exact hF i (Finset.some_mem_insertNone.1 ho))
    (fun o => o.elim w0 w)
    (fun o ho => by
      cases o with
      | none => exact h0.le
      | some i => exact hw i (Finset.some_mem_insertNone.1 ho))
    (by rw [Finset.sum_insertNone]; exact hs)
    (fun o ho hzero => by
      cases o with
      | none => exact absurd hzero h0.ne'
      | some i => exact hz i (Finset.some_mem_insertNone.1 ho) hzero)
  simpa only [Finset.sum_insertNone, Option.elim_none, Option.elim_some] using this

end Sums

/-! ## Norms for `∫_K` -/

lemma integral_mul_norm_sq_mu_le {E : Type*} [NormedAddCommGroup E] {C : CellSpec} (h0 : 0 ≤ C.K.r₁) {f : Pos → E}
    (hf : MemLp f 2 C.K.nu) (c : ℝ) : ∫ x, c * ‖f x‖ ^ 2 ∂C.K.mu ≤ Mr C c * nsq C.K f := by
  have h2 := (memLp_two_iff_integrable_sq_norm hf.1).1 hf
  rw [integral_mu h0]
  unfold nsq
  rw [← integral_const_mul]
  refine integral_mono_ae (integrable_rhat_mul h0 (h2.const_mul c)) (h2.const_mul _)
    ((ae_nu_mem C.K).mono fun x hx => ?_)
  have hb := rhat_bounds hx
  have hc : C.K.rhat x.1 * c ≤ Mr C c := by
    unfold Mr
    rcases le_total 0 c with hc | hc
    · exact le_trans (mul_le_mul_of_nonneg_right hb.2 hc) (le_max_right _ _)
    · exact le_trans (mul_le_mul_of_nonpos_right hb.1 hc) (le_max_left _ _)
  simp only [smul_eq_mul]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)

lemma rlow_mul_nsq_le {E : Type*} [NormedAddCommGroup E] {K : Rect} (h0 : 0 ≤ K.r₁) {f : Pos → E}
    (hf : MemLp f 2 K.nu) : K.rlow * nsq K f ≤ ∫ x, ‖f x‖ ^ 2 ∂K.mu := by
  have h2 := (memLp_two_iff_integrable_sq_norm hf.1).1 hf
  rw [integral_mu h0]
  unfold nsq
  rw [← integral_const_mul]
  refine integral_mono_ae (h2.const_mul _) (integrable_rhat_mul h0 h2) ((ae_nu_mem K).mono fun x hx => ?_)
  exact mul_le_mul_of_nonneg_right (rhat_bounds hx).1 (sq_nonneg _)

lemma integral_norm_sq_mu_le {E : Type*} [NormedAddCommGroup E] {K : Rect} (h0 : 0 ≤ K.r₁) {f : Pos → E}
    (hf : MemLp f 2 K.nu) : ∫ x, ‖f x‖ ^ 2 ∂K.mu ≤ K.rup * nsq K f := by
  have h2 := (memLp_two_iff_integrable_sq_norm hf.1).1 hf
  rw [integral_mu h0]
  unfold nsq
  rw [← integral_const_mul]
  refine integral_mono_ae (integrable_rhat_mul h0 h2) (h2.const_mul _) ((ae_nu_mem K).mono fun x hx => ?_)
  exact mul_le_mul_of_nonneg_right (rhat_bounds hx).2 (sq_nonneg _)

/-! ## The curl and `C*C` as real linear maps -/

/-- `C`. -/
def curlR : Fam →L[ℝ] Vec := (LinearMap.toContinuousLinearMap curl).restrictScalars ℝ

/-- `C*`. -/
def adjR : Vec →L[ℝ] Fam := (LinearMap.toContinuousLinearMap (LinearMap.adjoint curl)).restrictScalars ℝ

/-- `α + β C*C`. -/
def abR (α β : ℝ) : Fam →L[ℝ] Fam := α • ContinuousLinearMap.id ℝ Fam + β • adjR.comp curlR

lemma curlR_apply (s : Fam) : curlR s = curl s := rfl

lemma adjR_apply (w : Vec) : adjR w = LinearMap.adjoint curl w := rfl

lemma abR_apply (α β : ℝ) (s : Fam) : abR α β s = (α : ℂ) • s + (β : ℂ) • LinearMap.adjoint curl (curl s) := by
  rw [← rsmul α s, ← rsmul β (LinearMap.adjoint curl (curl s))]
  rfl

lemma ipK_curl (K : Rect) (s : Pos → Fam) (W : Pos → Vec) :
    ipK K (fun x => curl (s x)) W = ipK K s (fun x => LinearMap.adjoint curl (W x)) := by
  unfold ipK
  simp only [LinearMap.adjoint_inner_right]

lemma memLp_curl {μ : Measure Pos} {s : Pos → Fam} (hs : MemLp s 2 μ) : MemLp (fun x => curl (s x)) 2 μ :=
  curlR.comp_memLp' hs

lemma perp_curl {K : Rect} {B : Bas} (d : ℕ) {s : Pos → Fam} (hs : MemLp s 2 K.nu) :
    perp K B d (fun x => curl (s x)) = fun x => curl (perp K B d s x) :=
  perp_comp curlR d hs

/-- `‖P_⊥ω‖² ≤ 2‖P_⊥s‖²`. -/
lemma qsq_curl_le {K : Rect} {B : Bas} (h : CellBasis K B) (d : ℕ) {s : Pos → Fam} (hs : MemLp s 2 K.nu) :
    qsq K B d (fun x => curl (s x)) ≤ 2 * qsq K B d s :=
  qsq_le_of_norm_le h d curlR norm_curl_sq_le hs

lemma nsq_curl_le {K : Rect} {s : Pos → Fam} (hs : MemLp s 2 K.nu) : nsq K (fun x => curl (s x)) ≤ 2 * nsq K s :=
  nsq_le_of_norm_le hs (memLp_curl hs) fun _ => norm_curl_sq_le _

/-! ## The top coefficient in `r` -/

section Top

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [CompleteSpace E] {K : Rect} {B : Bas}

/-- (C7): off the axis, `‖P_⊥(r f)‖² = c(n+1)‖f^{top}‖²` for `f` of degrees `≤ n`. -/
lemma qsq_r_mul_poly (h : CellBasis K B) (hr : K.r₁ ≠ 0) (n : ℕ) (a : Fin (n + 1) × Fin (n + 1) → E) :
    qsq K B n (fun x => x.1 • poly B (ix2 (n + 1)) a x)
      = topCoef K.r₁ K.r₂ (n + 1) * ∑ p : Fin (n + 1) × Fin (n + 1), if p.1.val = n then ‖a p‖ ^ 2 else 0 := by
  have hb := h.rbasis.1 hr
  set β := ip K.r₁ K.r₂ (Polynomial.X * B.r n) (B.r (n + 1)) with hβ
  have hexp : ∀ i : Fin (n + 1), ∃ γ : Fin (n + 1) → ℝ, ∀ r : ℝ, r * (B.r i).eval r
      = (∑ j : Fin (n + 1), γ j * (B.r j).eval r) + (if i.val = n then β else 0) * (B.r (n + 1)).eval r := by
    intro i
    have hi : (B.r i).natDegree ≤ n := by rw [hb.1]; exact Nat.le_of_lt_succ i.isLt
    have hp := natDegree_X_mul_outside hb (n := n) hi
    have hc : β * ip K.r₁ K.r₂ (B.r i) (B.r n) = if i.val = n then β else 0 := by
      rw [hb.2, mul_ite, mul_one, mul_zero]
    rw [← hβ, hc] at hp
    set p := Polynomial.X * B.r i - Polynomial.C (if i.val = n then β else 0) * B.r (n + 1) with hpdef
    refine ⟨fun j => ip K.r₁ K.r₂ p (B.r j), fun r => ?_⟩
    have h1 := congrArg (Polynomial.eval r) (system_expand hb hp)
    rw [Polynomial.eval_finsetSum] at h1
    simp only [Polynomial.eval_mul, Polynomial.eval_C] at h1
    rw [Fin.sum_univ_eq_sum_range (fun j => ip K.r₁ K.r₂ p (B.r j) * (B.r j).eval r), ← h1, hpdef]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    ring
  choose γ hγ using hexp
  set a' : Fin (n + 1) × Fin (n + 1) → E := fun q => ∑ i, γ i q.1 • a (i, q.2) with ha'
  set ix' : Fin (n + 1) → ℕ × ℕ := fun k => (n + 1, k.val) with hix'
  set T := poly B ix' (fun k => β • a (Fin.last n, k)) with hT
  have e : (fun x : Pos => x.1 • poly B (ix2 (n + 1)) a x) = fun x => poly B (ix2 (n + 1)) a' x + T x := by
    funext x
    have h1 : ∀ q : Fin (n + 1) × Fin (n + 1), x.1 • (eb B (ix2 (n + 1) q) x • a q)
        = (∑ j : Fin (n + 1), eb B (ix2 (n + 1) (j, q.2)) x • (γ q.1 j • a q))
          + (if q.1.val = n then β else 0) • (eb B (n + 1, q.2.val) x • a q) := by
      intro q
      have : x.1 * eb B (ix2 (n + 1) q) x = (∑ j : Fin (n + 1), eb B (ix2 (n + 1) (j, q.2)) x * γ q.1 j)
          + (if q.1.val = n then β else 0) * eb B (n + 1, q.2.val) x := by
        simp only [eb, ix2]
        rw [← mul_assoc, hγ q.1 x.1, add_mul, Finset.sum_mul]
        congr 1
        · exact Finset.sum_congr rfl fun j _ => by ring
        · ring
      simp only [smul_smul]
      rw [this, add_smul, Finset.sum_smul]
    show x.1 • (∑ q, eb B (ix2 (n + 1) q) x • a q) = poly B (ix2 (n + 1)) a' x + T x
    rw [Finset.smul_sum]
    simp only [h1]
    rw [Finset.sum_add_distrib]
    congr 1
    · unfold poly
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp only [ha', Finset.smul_sum]
      calc _ = ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
              eb B (ix2 (n + 1) (j, k)) x • (γ i j • a (i, k)) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ j : Fin (n + 1), ∑ i : Fin (n + 1), ∑ k : Fin (n + 1),
              eb B (ix2 (n + 1) (j, k)) x • (γ i j • a (i, k)) := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun j _ => Finset.sum_comm
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single (Fin.last n)]
      · rw [hT]
        unfold poly
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Fin.val_last, if_true]
        exact smul_comm _ _ _
      · intro i _ hi
        have : i.val ≠ n := fun hv => hi (Fin.ext (by simpa using hv))
        simp [this]
      · simp
  have hA := memLp_poly_nu K B (ix2 (n + 1)) a' 2
  have hTm : MemLp T 2 K.nu := memLp_poly_nu K B ix' _ 2
  have hpT : perp K B n T = T := by
    have h0 : proj K B n T = fun _ => 0 := by
      funext x
      unfold proj
      refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun k _ => ?_
      rw [hT, co_poly h, Finset.sum_eq_zero, smul_zero]
      intro p _
      refine if_neg fun hc => ?_
      have h1 : n + 1 = i := (Prod.ext_iff.1 hc).1
      exact (Finset.mem_range.1 hi).ne h1.symm
    funext x
    simp only [perp, h0, sub_zero]
  have hperp : perp K B n (fun x => x.1 • poly B (ix2 (n + 1)) a x) = T := by
    rw [e, perp_add n hA hTm, perp_poly h _ _ (ix2_le n), hpT]
    simp
  have hm : MemLp (fun x : Pos => x.1 • poly B (ix2 (n + 1)) a x) 2 K.nu := by rw [e]; exact hA.add hTm
  have hix : Function.Injective ix' := fun k l hkl => Fin.ext (Prod.ext_iff.1 hkl).2
  have e2 : (∑ p : Fin (n + 1) × Fin (n + 1), if p.1.val = n then ‖a p‖ ^ 2 else 0)
      = ∑ k, ‖a (Fin.last n, k)‖ ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (Fin.last n)]
    · simp
    · intro i _ hi
      have : i.val ≠ n := fun hv => hi (Fin.ext (by simpa using hv))
      simp [this]
    · simp
  rw [qsq_eq h n hm, hperp, hT, nsq_poly h ix' hix, e2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hβ, ip_X_mul_sq h.r_lt hb n]

/-- The same with `r̂`, also on an axis cell (both sides are 0 there). -/
lemma qsq_rhat_poly (h : CellBasis K B) (n : ℕ) (a : Fin (n + 1) × Fin (n + 1) → E) :
    qsq K B n (fun x => K.rhat x.1 • poly B (ix2 (n + 1)) a x)
      = (if K.r₁ = 0 then 0 else topCoef K.r₁ K.r₂ (n + 1))
        * ∑ p : Fin (n + 1) × Fin (n + 1), if p.1.val = n then ‖a p‖ ^ 2 else 0 := by
  by_cases hr : K.r₁ = 0
  · rw [if_pos hr, zero_mul]
    simp only [Rect.rhat, if_pos hr, one_smul]
    rw [qsq_eq h n (memLp_poly_nu K B _ a 2), perp_poly h _ _ (ix2_le n)]
    simp [nsq]
  · rw [if_neg hr]
    simp only [Rect.rhat, if_neg hr]
    exact qsq_r_mul_poly h hr n a

lemma qsq_rhat_poly_pred (h : CellBasis K B) (m : ℕ) (hm : 1 ≤ m) (a : Fin m × Fin m → E) :
    qsq K B (m - 1) (fun x => K.rhat x.1 • poly B (ix2 m) a x)
      = (if K.r₁ = 0 then 0 else topCoef K.r₁ K.r₂ m)
        * ∑ p : Fin m × Fin m, if p.1.val + 1 = m then ‖a p‖ ^ 2 else 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  simpa only [Nat.add_sub_cancel, Nat.add_right_cancel_iff] using qsq_rhat_poly h n a

end Top

/-! ## The polynomials of the unknowns and the field of (H1) -/

section Field

variable {G : Globals} {C : CellSpec} {N : Num G C}

lemma one_le_Q (h : H1box N) : 1 ≤ N.Q := by
  have := h.two_le_q
  have := h.q_add_two
  omega

lemma sT_eq_poly (j : Label) (T : Unk N j) : sT N j T = poly N.bas (ix2 (N.Q + 1)) (N.St j (toTilde N j T)) := rfl

lemma vT_eq_poly (j : Label) (T : Unk N j) : vT N j T = poly N.bas (ix2 N.Q) (N.Vt j (toTilde N j T)) := rfl

lemma continuous_sT (j : Label) (T : Unk N j) : Continuous (sT N j T) := by
  rw [sT_eq_poly]; exact continuous_poly _ _ _

lemma continuous_vT (j : Label) (T : Unk N j) : Continuous (vT N j T) := by
  rw [vT_eq_poly]; exact continuous_poly _ _ _

lemma memLp_sT (K : Rect) (j : Label) (T : Unk N j) : MemLp (sT N j T) 2 K.nu :=
  memLp_nu_of_continuousOn (continuous_sT j T).continuousOn 2

lemma memLp_vT (K : Rect) (j : Label) (T : Unk N j) : MemLp (vT N j T) 2 K.nu :=
  memLp_nu_of_continuousOn (continuous_vT j T).continuousOn 2

lemma toTilde_add (j : Label) (T T' : Unk N j) : toTilde N j (T + T') = toTilde N j T + toTilde N j T' := by
  have h1 : (T + T') ∘ Sum.inr = T ∘ Sum.inr + T' ∘ Sum.inr := rfl
  funext i
  cases i with
  | inl i =>
    simp only [toTilde, Sum.elim_inl, Pi.add_apply, Pi.sub_apply, h1, mulVec_add, Function.comp_apply]
    ring
  | inr i => simp [toTilde]

lemma unk_split (j : Label) (y : Fin (N.ny j) → ℂ) (w : Fin (N.nz j) → ℂ) :
    unk N j y w = unk N j y 0 + unk N j 0 w := by
  funext i
  cases i <;> simp [unk]

lemma sT_add (j : Label) (T T' : Unk N j) (x : Pos) : sT N j (T + T') x = sT N j T x + sT N j T' x := by
  simp only [sT, toTilde_add, map_add, Pi.add_apply, smul_add, Finset.sum_add_distrib]

lemma vT_add (j : Label) (T T' : Unk N j) (x : Pos) : vT N j (T + T') x = vT N j T x + vT N j T' x := by
  simp only [vT, toTilde_add, map_add, Pi.add_apply, smul_add, Finset.sum_add_distrib]

/-- `T_j = Y_j + X_j`. -/
lemma Tp_s_eq (y : YVec N) (w : WVec N) (j : Label) (x : Pos) :
    (Tp N y w j).s x = (Yp N y j).s x + (Xp N w j).s x := by
  show sT N j (unk N j (y j) (w j)) x = sT N j (unk N j (y j) 0) x + sT N j (unk N j 0 (w j)) x
  rw [← sT_add, ← unk_split]

lemma Tp_v_eq (y : YVec N) (w : WVec N) (j : Label) (x : Pos) :
    (Tp N y w j).v x = (Yp N y j).v x + (Xp N w j).v x := by
  show vT N j (unk N j (y j) (w j)) x = vT N j (unk N j (y j) 0) x + vT N j (unk N j 0 (w j)) x
  rw [← vT_add, ← unk_split]

/-- `P s_j = s(T_j)`. -/
lemma proj_hat_s {U : Fld} {t : (j : Label) → Unk N j} (h : RepCoeff N U t) {j : Label} (hj : j ∈ res G C) :
    proj C.K N.bas N.Q (hat U.s j) = (Tp N (yof N t) (wof N t) j).s := by
  funext x
  rw [proj_eq_poly]
  show _ = sT N j (unk N j (yof N t j) (wof N t j)) x
  unfold sT poly
  rw [toTilde_unk_of]
  exact Finset.sum_congr rfl fun p _ => congrArg _ (h.s j hj p)

/-- `P′ v_j = v(T_j)`. -/
lemma proj_hat_v (hQ : 1 ≤ N.Q) {U : Fld} {t : (j : Label) → Unk N j} (h : RepCoeff N U t) {j : Label}
    (hj : j ∈ res G C) : proj C.K N.bas (N.Q - 1) (hat U.v j) = (Tp N (yof N t) (wof N t) j).v := by
  funext x
  rw [proj_pred _ _ N.Q hQ]
  show _ = vT N j (unk N j (yof N t j) (wof N t j)) x
  unfold vT poly
  rw [toTilde_unk_of]
  exact Finset.sum_congr rfl fun p _ => congrArg _ (h.v j hj p)

/-- `s_j = s(T_j) + s_j^⊥`. -/
lemma hat_s_eq {U : Fld} {t : (j : Label) → Unk N j} (h : RepCoeff N U t) {j : Label} (hj : j ∈ res G C) (x : Pos) :
    hat U.s j x = (Tp N (yof N t) (wof N t) j).s x + (perpPair N U j).s x := by
  show _ = _ + (hat U.s j x - proj C.K N.bas N.Q (hat U.s j) x)
  rw [proj_hat_s h hj]; abel

lemma hat_v_eq (hQ : 1 ≤ N.Q) {U : Fld} {t : (j : Label) → Unk N j} (h : RepCoeff N U t) {j : Label}
    (hj : j ∈ res G C) (x : Pos) : hat U.v j x = (Tp N (yof N t) (wof N t) j).v x + (perpPair N U j).v x := by
  show _ = _ + (hat U.v j x - proj C.K N.bas (N.Q - 1) (hat U.v j) x)
  rw [proj_hat_v hQ h hj]; abel

/-- `‖P_⊥(r̂ s(T))‖² = c(Q+1)‖s^{top}‖²`. -/
lemma qsq_rhat_sT (h : CellBasis C.K N.bas) (j : Label) (T : Unk N j) :
    qsq C.K N.bas N.Q (fun x => C.K.rhat x.1 • sT N j T x) = topc C (N.Q + 1) * stopSq N j T :=
  qsq_rhat_poly h N.Q _

/-- `‖P′_⊥(r̂ v(T))‖² = c(Q)‖v^{top}‖²`. -/
lemma qsq_rhat_vT (h : CellBasis C.K N.bas) (hQ : 1 ≤ N.Q) (j : Label) (T : Unk N j) :
    qsq C.K N.bas (N.Q - 1) (fun x => C.K.rhat x.1 • vT N j T x) = topc C N.Q * vtopSq N j T :=
  qsq_rhat_poly_pred h N.Q hQ _

/-- The first term with 20 of amount 4: `‖P_⊥ r̂(α + βC*C)s‖² ≤ max(α², (α+2β)²) c(Q+1)‖s^{top}‖²`. With
`α = a_s`, `β = a_ω` the factor is `bigA`. -/
lemma qsq_rhat_alpha_beta_le (h : CellBasis C.K N.bas) (α β : ℝ) (j : Label) (T : Unk N j) :
    qsq C.K N.bas N.Q (fun x => C.K.rhat x.1 •
        ((α : ℂ) • sT N j T x + (β : ℂ) • LinearMap.adjoint curl (curl (sT N j T x))))
      ≤ max (α ^ 2) ((α + 2 * β) ^ 2) * (topc C (N.Q + 1) * stopSq N j T) := by
  have e : (fun x : Pos => C.K.rhat x.1 • ((α : ℂ) • sT N j T x
      + (β : ℂ) • LinearMap.adjoint curl (curl (sT N j T x))))
      = fun x => abR α β (C.K.rhat x.1 • sT N j T x) := by
    funext x
    rw [map_smul, abR_apply]
  rw [e, ← qsq_rhat_sT h j T]
  refine qsq_le_of_norm_le h N.Q (abR α β) (fun s => ?_) (memLp_rhat_smul h.r_nonneg (memLp_sT _ j T))
  rw [abR_apply]
  exact norm_alpha_beta_sq_le α β s

/-! ### The polynomial and the rest of the field -/

variable {U : Fld}

lemma memLp_perpPair_s {j : Label} (hs : MemLp (hat U.s j) 2 C.K.nu) : MemLp (perpPair N U j).s 2 C.K.nu :=
  memLp_perp N.bas N.Q hs

lemma memLp_perpPair_v {j : Label} (hv : MemLp (hat U.v j) 2 C.K.nu) : MemLp (perpPair N U j).v 2 C.K.nu :=
  memLp_perp N.bas (N.Q - 1) hv

lemma nsq_perpPair_s (h : CellBasis C.K N.bas) {j : Label} (hs : MemLp (hat U.s j) 2 C.K.nu) :
    nsq C.K (perpPair N U j).s = qsq C.K N.bas N.Q (hat U.s j) := (qsq_eq h N.Q hs).symm

lemma nsq_perpPair_v (h : CellBasis C.K N.bas) {j : Label} (hv : MemLp (hat U.v j) 2 C.K.nu) :
    nsq C.K (perpPair N U j).v = qsq C.K N.bas (N.Q - 1) (hat U.v j) := (qsq_eq h (N.Q - 1) hv).symm

lemma deg_v (p : Fin N.Q × Fin N.Q) : (ix2 N.Q p).1 ≤ N.Q - 1 ∧ (ix2 N.Q p).2 ≤ N.Q - 1 :=
  ⟨Nat.le_sub_one_of_lt p.1.isLt, Nat.le_sub_one_of_lt p.2.isLt⟩

lemma curl_sT_eq_poly (j : Label) (T : Unk N j) :
    (fun x => curl (sT N j T x))
      = poly N.bas (ix2 (N.Q + 1)) (fun p => curlR (N.St j (toTilde N j T) p)) :=
  funext fun x => map_poly curlR (ix2 (N.Q + 1)) (N.St j (toTilde N j T)) x

/-- `(s(T), s^⊥) = 0`. -/
lemma ipK_sT_perp (h : CellBasis C.K N.bas) {j k : Label} (hs : MemLp (hat U.s j) 2 C.K.nu) (T : Unk N k) :
    ipK C.K (sT N k T) (perpPair N U j).s = 0 := by
  rw [sT_eq_poly]
  exact ipK_poly_perp h hs _ _ (ix2_le N.Q)

lemma ipK_curl_sT_perp (h : CellBasis C.K N.bas) {j k : Label} (hs : MemLp (hat U.s j) 2 C.K.nu) (T : Unk N k) :
    ipK C.K (fun x => curl (sT N k T x)) (fun x => curl ((perpPair N U j).s x)) = 0 := by
  have e : (fun x => curl ((perpPair N U j).s x)) = perp C.K N.bas N.Q (fun x => curl (hat U.s j x)) :=
    (perp_curl N.Q hs).symm
  rw [e, curl_sT_eq_poly]
  exact ipK_poly_perp h (memLp_curl hs) _ _ (ix2_le N.Q)

lemma ipK_vT_perp (h : CellBasis C.K N.bas) {j k : Label} (hv : MemLp (hat U.v j) 2 C.K.nu) (T : Unk N k) :
    ipK C.K (vT N k T) (perpPair N U j).v = 0 := by
  rw [vT_eq_poly]
  exact ipK_poly_perp h hv _ _ deg_v

/-- `‖s(T) + s^⊥‖² = ‖s(T)‖² + ‖s^⊥‖²`. -/
lemma nsq_sT_add_perp (h : CellBasis C.K N.bas) {j k : Label} (hs : MemLp (hat U.s j) 2 C.K.nu) (T : Unk N k) :
    nsq C.K (fun x => sT N k T x + (perpPair N U j).s x) = nsq C.K (sT N k T) + nsq C.K (perpPair N U j).s := by
  rw [sT_eq_poly]
  exact nsq_poly_add_perp h hs _ _ (ix2_le N.Q)

lemma nsq_curl_sT_add_perp (h : CellBasis C.K N.bas) {j k : Label} (hs : MemLp (hat U.s j) 2 C.K.nu)
    (T : Unk N k) : nsq C.K (fun x => curl (sT N k T x) + curl ((perpPair N U j).s x))
      = nsq C.K (fun x => curl (sT N k T x)) + nsq C.K (fun x => curl ((perpPair N U j).s x)) := by
  have e : (fun x => curl ((perpPair N U j).s x)) = perp C.K N.bas N.Q (fun x => curl (hat U.s j x)) :=
    (perp_curl N.Q hs).symm
  have h1 := nsq_poly_add_perp h (memLp_curl hs) (ix2 (N.Q + 1))
    (fun p => curlR (N.St k (toTilde N k T) p)) (ix2_le N.Q)
  rw [← curl_sT_eq_poly, ← e] at h1
  exact h1

lemma nsq_vT_add_perp (h : CellBasis C.K N.bas) {j k : Label} (hv : MemLp (hat U.v j) 2 C.K.nu) (T : Unk N k) :
    nsq C.K (fun x => vT N k T x + (perpPair N U j).v x) = nsq C.K (vT N k T) + nsq C.K (perpPair N U j).v := by
  rw [vT_eq_poly]
  exact nsq_poly_add_perp h hv _ _ deg_v

end Field

end

end Common.CellForm.Proj
