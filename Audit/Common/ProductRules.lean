import Audit.Common.Fields
import Audit.orbit.tables

/-!
# Products of two one-dimensional rules

`orbit/cell_grid.md`, `CellGrid.weights`, conclusions 1 and 2: the product of two rules that bound integrals from
above, and of two signed rules (`upperRule_prod`, `signedRule_prod`). `signedRule_cells` applies the second to the
rules of the radial and angular tables of `orbit/tables.lean`. The rounding of `E` is not here.
-/

open MeasureTheory Common orbit.tables
open scoped ENNReal

namespace ProductRules

variable {P Q ι κ : Type} [MeasurableSpace P] [MeasurableSpace Q] [Fintype ι] [Fintype κ]

/-! ## Product rules -/

/-- The integrands of the product rule: measurable, almost every slice along the first axis admissible for the first
rule, and every slice at a node of the first axis admissible for the second. -/
def ProdAdm (A1 : (P → ℝ) → Prop) (A2 : (Q → ℝ) → Prop) (ν : Measure Q) (nt : ι → P) (G : P × Q → ℝ) : Prop :=
  Measurable G ∧ (∀ᵐ x ∂ν, A1 fun t => G (t, x)) ∧ ∀ i, A2 fun x => G (nt i, x)

/-- **The product of two upper rules is an upper rule.** -/
theorem upperRule_prod {W : ι → ℝ} {V : κ → ℝ} {nt : ι → P} {nx : κ → Q} {μ : Measure P} {ν : Measure Q}
    {A1 : (P → ℝ) → Prop} {A2 : (Q → ℝ) → Prop} [SFinite μ] [SFinite ν] (h1 : UpperRule W nt μ A1)
    (h2 : UpperRule V nx ν A2) :
    UpperRule (fun p : ι × κ => W p.1 * V p.2) (fun p => (nt p.1, nx p.2)) (μ.prod ν) (ProdAdm A1 A2 ν nt) := by
  refine ⟨fun p => mul_nonneg (h1.1 _) (h2.1 _), fun G ⟨meas, s1, s2⟩ G0 => ?_⟩
  have x_int : ∀ i, Integrable (fun x => G (nt i, x)) ν ∧ ∫ x, G (nt i, x) ∂ν ≤ ∑ j, V j * G (nt i, nx j) :=
    fun i => h2.2 _ (s2 i) fun x => G0 _
  have sum_int : Integrable (fun x => ∑ i, W i * G (nt i, x)) ν :=
    integrable_finsetSum _ fun i _ => (x_int i).1.const_mul _
  have slice : ∀ᵐ x ∂ν, Integrable (fun t => G (t, x)) μ ∧ ∫ t, G (t, x) ∂μ ≤ ∑ i, W i * G (nt i, x) := by
    filter_upwards [s1] with x hx
    exact h1.2 _ hx fun t => G0 _
  have sm : AEStronglyMeasurable G (μ.prod ν) := meas.aestronglyMeasurable
  have norm_eq : ∀ x : Q, (∫ t, ‖G (t, x)‖ ∂μ) = ∫ t, G (t, x) ∂μ := fun x =>
    integral_congr_ae (Filter.Eventually.of_forall fun t => Real.norm_of_nonneg (G0 _))
  have Gint : Integrable G (μ.prod ν) := by
    rw [integrable_prod_iff' sm]
    refine ⟨slice.mono fun x h => h.1, ?_⟩
    refine sum_int.mono' sm.norm.prod_swap.integral_prod_right' ?_
    filter_upwards [slice] with x hx
    rw [Real.norm_of_nonneg (integral_nonneg fun t => norm_nonneg _), norm_eq]
    exact hx.2
  refine ⟨Gint, ?_⟩
  rw [integral_prod_symm G Gint]
  have i1 : Integrable (fun x => ∫ t, G (t, x) ∂μ) ν := Gint.integral_prod_right
  refine (integral_mono_ae i1 sum_int (slice.mono fun x h => h.2)).trans ?_
  rw [integral_finsetSum _ fun i _ => (x_int i).1.const_mul _, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (x_int i).2 (h1.1 i)).trans (le_of_eq ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The complex integrands of the signed product rule. -/
def ProdAdmC (A1 : (P → ℂ) → Prop) (A2 : (Q → ℂ) → Prop) (μ : Measure P) (ν : Measure Q) (nt : ι → P)
    (G : P × Q → ℂ) : Prop :=
  Integrable G (μ.prod ν) ∧ (∀ᵐ x ∂ν, A1 fun t => G (t, x)) ∧ ∀ i, A2 fun x => G (nt i, x)

/-- The error function of a signed rule is measurable if one admissible function has no zeros. -/
private lemma measurable_error {μ : Measure P} {e : P → ℝ} {g : P → ℂ} (g0 : ∀ᵐ t ∂μ, g t ≠ 0)
    (i1 : Integrable g μ) (i2 : Integrable (fun p => g p * (1 + (e p : ℂ))) μ) :
    AEStronglyMeasurable (fun p => (e p : ℂ)) μ := by
  have h : AEMeasurable (fun p => (g p * (1 + (e p : ℂ)) - g p) / g p) μ :=
    (i2.aestronglyMeasurable.aemeasurable.sub i1.aestronglyMeasurable.aemeasurable).div
      i1.aestronglyMeasurable.aemeasurable
  refine (h.congr ?_).aestronglyMeasurable
  filter_upwards [g0] with t ht
  field_simp
  ring

/-- **The product of two signed rules is a signed rule** with `E = E1 + E2 + E1 E2` and the error
`(1 + e1 t)(1 + e2 x) - 1`. `full1`, `full2`: each family of integrands holds one function without zeros (almost
everywhere); the definition of `SignedRule` does not say that the error functions are measurable. -/
theorem signedRule_prod {W : ι → ℝ} {V : κ → ℝ} {nt : ι → P} {nx : κ → Q} {μ : Measure P} {ν : Measure Q}
    {A1 : (P → ℂ) → Prop} {A2 : (Q → ℂ) → Prop} {E1 E2 : ℝ} [SFinite μ] [SFinite ν]
    (h1 : SignedRule W nt μ A1 E1) (h2 : SignedRule V nx ν A2 E2)
    (full1 : ∃ g, A1 g ∧ ∀ᵐ t ∂μ, g t ≠ 0) (full2 : ∃ g, A2 g ∧ ∀ᵐ x ∂ν, g x ≠ 0) :
    SignedRule (fun p : ι × κ => W p.1 * V p.2) (fun p => (nt p.1, nx p.2)) (μ.prod ν)
      (ProdAdmC A1 A2 μ ν nt) (E1 + E2 + E1 * E2) := by
  obtain ⟨e1, b1, r1⟩ := h1
  obtain ⟨e2, b2, r2⟩ := h2
  refine ⟨fun p => (1 + e1 p.1) * (1 + e2 p.2) - 1, fun p => ?_, fun G ⟨Gint, s1, s2⟩ => ?_⟩
  · have a := b1 p.1
    have b := b2 p.2
    have E10 : 0 ≤ E1 := (abs_nonneg _).trans a
    have e : (1 + e1 p.1) * (1 + e2 p.2) - 1 = e1 p.1 + e2 p.2 + e1 p.1 * e2 p.2 := by ring
    change |(1 + e1 p.1) * (1 + e2 p.2) - 1| ≤ E1 + E2 + E1 * E2
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add a b)) ?_)
    rw [abs_mul]
    exact mul_le_mul a b (abs_nonneg _) E10
  obtain ⟨g1, a1, z1⟩ := full1
  obtain ⟨g2, a2, z2⟩ := full2
  have m1 := measurable_error z1 (r1 g1 a1).1 (r1 g1 a1).2.1
  have m2 := measurable_error z2 (r2 g2 a2).1 (r2 g2 a2).2.1
  have mf : AEStronglyMeasurable (fun p : P × Q => (1 + (e1 p.1 : ℂ)) * (1 + (e2 p.2 : ℂ))) (μ.prod ν) :=
    (aestronglyMeasurable_const.add m1.comp_fst).mul (aestronglyMeasurable_const.add m2.comp_snd)
  have bound : ∀ (B r : ℝ), |r| ≤ B → ‖1 + (r : ℂ)‖ ≤ 1 + B := fun B r h => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, Complex.norm_real, Real.norm_eq_abs]
    exact add_le_add le_rfl h
  have pt : ∀ p : P × Q, G p * (1 + (((1 + e1 p.1) * (1 + e2 p.2) - 1 : ℝ) : ℂ))
      = G p * ((1 + (e1 p.1 : ℂ)) * (1 + (e2 p.2 : ℂ))) := fun p => by
    push_cast; ring
  have Hint : Integrable (fun p : P × Q => G p * ((1 + (e1 p.1 : ℂ)) * (1 + (e2 p.2 : ℂ)))) (μ.prod ν) := by
    refine (Gint.norm.mul_const ((1 + E1) * (1 + E2))).mono' (Gint.aestronglyMeasurable.mul mf)
      (Filter.Eventually.of_forall fun p => ?_)
    have a := bound E1 _ (b1 p.1)
    have b := bound E2 _ (b2 p.2)
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul a b (norm_nonneg _) ((norm_nonneg _).trans a)) (norm_nonneg _)
  refine ⟨Gint, by simp only [pt]; exact Hint, ?_⟩
  simp only [pt]
  rw [integral_prod_symm _ Hint]
  -- along the first axis
  have inner : ∀ᵐ x ∂ν, (∫ t, G (t, x) * ((1 + (e1 t : ℂ)) * (1 + (e2 x : ℂ))) ∂μ)
      = (∑ i, (W i : ℂ) * G (nt i, x)) * (1 + (e2 x : ℂ)) := by
    filter_upwards [s1] with x hx
    have h := (r1 _ hx).2.2
    rw [h, ← integral_mul_const]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t => by ring)
  rw [integral_congr_ae inner]
  -- along the second
  have x_rule : ∀ i, Integrable (fun x => G (nt i, x) * (1 + (e2 x : ℂ))) ν ∧
      ∑ j, (V j : ℂ) * G (nt i, nx j) = ∫ x, G (nt i, x) * (1 + (e2 x : ℂ)) ∂ν := fun i =>
    ⟨(r2 _ (s2 i)).2.1, (r2 _ (s2 i)).2.2⟩
  have split : (fun x => (∑ i, (W i : ℂ) * G (nt i, x)) * (1 + (e2 x : ℂ)))
      = fun x => ∑ i, (W i : ℂ) * (G (nt i, x) * (1 + (e2 x : ℂ))) := by
    funext x
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [split, integral_finsetSum _ fun i _ => (x_rule i).1.const_mul _, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, ← (x_rule i).2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

/-- The family `AdmC` of a table rule holds `om / vol`, which has no zeros on the cell. -/
private lemma admC_full {a b : ℝ} {N d : ℕ} {vol om : ℝ → ℝ} (len : d ≤ 2 * N - 1)
    (vol0 : ∀ t ∈ Set.Ioo a b, vol t ≠ 0) (om0 : ∀ t ∈ Set.Ioo a b, om t ≠ 0) {μ : Measure ℝ}
    (ac : μ ≪ volume.restrict (Set.Ioo a b)) :
    ∃ g : ℝ → ℂ, AdmC a b N d vol om g ∧ ∀ᵐ t ∂μ, g t ≠ 0 := by
  refine ⟨fun t => (om t : ℂ) / (vol t : ℂ), ⟨1, by simpa using len, fun t ht => ?_⟩, ?_⟩
  · have v0 : (vol t : ℂ) ≠ 0 := by exact_mod_cast vol0 t ht
    rw [Polynomial.eval_one, one_mul, div_mul_cancel₀ _ v0]
  · refine ac.ae_le ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => ?_)
    exact div_ne_zero (by exact_mod_cast om0 t ht) (by exact_mod_cast vol0 t ht)

/-- **The signed rule of a cell**, from the signed rules that `radial_weights_on_cell.contract` and
`angular_weights_on_cell.contract` give. `dt`, `dx` are the degrees of the two interpolations; the lengths test of
`CellGrid.weights` gives `dt <= 2 N1 - 1`, `dx <= 2 N2 - 1`. -/
theorem signedRule_cells {a b z w : ℝ} (a0 : 0 ≤ a) (b1 : b ≤ 1) (z0 : 0 ≤ z) (w1 : w ≤ 1) {L0 rc : ℝ}
    (L0p : 0 < L0) (rcp : 0 < rc) (kt ks kd ky kv : ℕ) {N1 N2 dt dx : ℕ} (len1 : dt ≤ 2 * N1 - 1)
    (len2 : dx ≤ 2 * N2 - 1) {W : Fin N1 → ℝ} {V : Fin N2 → ℝ} {nt : Fin N1 → ℝ} {nx : Fin N2 → ℝ} {E1 E2 : ℝ}
    (radial : SignedRule W nt (cellMeasure a b (radialVol L0))
      (AdmC a b N1 dt (radialVol L0) (radialOm L0 rc kt ks kd)) E1)
    (angular : SignedRule V nx (volume.restrict (Set.Ioo z w)) (AdmC z w N2 dx (fun _ => 1) (angularOm ky kv)) E2) :
    SignedRule (fun p : Fin N1 × Fin N2 => W p.1 * V p.2) (fun p => (nt p.1, nx p.2))
      ((cellMeasure a b (radialVol L0)).prod (volume.restrict (Set.Ioo z w)))
      (ProdAdmC (AdmC a b N1 dt (radialVol L0) (radialOm L0 rc kt ks kd))
        (AdmC z w N2 dx (fun _ => 1) (angularOm ky kv)) (cellMeasure a b (radialVol L0))
        (volume.restrict (Set.Ioo z w)) nt) (E1 + E2 + E1 * E2) := by
  have : SFinite (cellMeasure a b (radialVol L0)) := by
    unfold cellMeasure; infer_instance
  have inside : ∀ t ∈ Set.Ioo a b, 0 < t ∧ 0 < 1 - t := fun t ht =>
    ⟨lt_of_le_of_lt a0 ht.1, sub_pos.2 (lt_of_lt_of_le ht.2 b1)⟩
  refine signedRule_prod radial angular (admC_full len1 (fun t ht => ?_) (fun t ht => ?_) ?_)
    (admC_full len2 (fun _ _ => one_ne_zero) (fun t ht => ?_) Measure.AbsolutelyContinuous.rfl)
  · obtain ⟨t0, t1⟩ := inside t ht
    unfold radialVol
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ L0p.ne') (pow_ne_zero _ t0.ne')) (pow_ne_zero _ t1.ne')
  · obtain ⟨t0, t1⟩ := inside t ht
    unfold radialOm radialDen
    have den : 0 < L0 ^ 2 * t ^ 2 + rc ^ 2 * (1 - t) ^ 2 :=
      add_pos (mul_pos (pow_pos L0p _) (pow_pos t0 _)) (mul_pos (pow_pos rcp _) (pow_pos t1 _))
    exact one_div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ t0.ne') (pow_ne_zero _ t1.ne'))
      (pow_ne_zero _ den.ne'))
  · unfold cellMeasure
    exact withDensity_absolutelyContinuous _ _
  · have x0 : 0 < t := lt_of_le_of_lt z0 ht.1
    have x1 : 0 < 1 - t := sub_pos.2 (lt_of_lt_of_le ht.2 w1)
    unfold angularOm
    exact one_div_ne_zero (mul_ne_zero (pow_ne_zero _ x1.ne') (pow_ne_zero _ (by positivity)))

end ProductRules

#print axioms ProductRules.upperRule_prod
#print axioms ProductRules.signedRule_prod
#print axioms ProductRules.signedRule_cells
