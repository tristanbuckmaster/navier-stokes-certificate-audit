import Audit.models.CellModelsEncloseKept

/-!
# `models/cell_models.py`, `enclose`: the hypotheses of the three node statements and their suppliers

`enclose.node_drop`, `node_kept` and `node_model` take three hypotheses. Here each is derived from the conclusion of
the theorem that supplies it, in the form in which that theorem states it.

* `near`, for the quantities W, O, G (`near_direct`) and S (`near_sym`, with `quantities.contract`). The input is the
  last conjunct of `amplitudes.contract` for every component: a finite allowance bounds the error twice over. That
  conjunct asks `lam ≤ 164e-13` (the position of the point against its stored `Q`). It is not supplied here.
* `model`: `l2_model`, from the sum of moduli of `_model_rounding.contract_sum` (its two cases, `m = 0` for kinds 0
  and 1). Its conditions on the point stay conditions.
* `angle`: `angle_of_radial_phase`, from `radial_phase.contract`. That theorem does not give `|phi| ≤ 400`: with
  `beta ≤ 40` and `r ≤ 1e7` the angle can reach about 553. It is a condition here (`small`).
-/

open NSOrbit NSOrbit.KitFloat Common

namespace models.cell_models

lemma l2_reindex {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (f : κ → ℂ) : l2 (fun i => f (e i)) = l2 f := by
  unfold l2
  rw [Equiv.sum_comp e fun k => ‖f k‖ ^ 2]

lemma l2_le_sum {ι : Type} [Fintype ι] (f : ι → ℂ) : l2 f ≤ ∑ i, ‖f i‖ := by
  unfold l2
  rw [Real.sqrt_le_iff]
  exact ⟨Finset.sum_nonneg fun _ _ => norm_nonneg _,
    Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _⟩

/-- **`near` for W, O, G**: the components are the amplitudes themselves. -/
theorem enclose.near_direct {n : ℕ} (X : Fin n → ComplexF) (allow : Fin n → Float64Val) (A : Fin n → ℂ)
    (amp : ∀ c, (allow c).IsFin → ‖(X c).val - A c‖ ≤ 2 * (allow c).val) :
    (∀ c, (allow c).IsFin) → (∀ c, (X c).IsFin) → l2 (fun c => (X c).val - A c)
      ≤ 2 * Real.sqrt (∑ c, (allow c).val ^ 2) + u * l2 (fun c => (X c).val) + 1 / 10 ^ 320 := by
  intro fa _
  have h1 : l2 (fun c => (X c).val - A c) ≤ 2 * Real.sqrt (∑ c, (allow c).val ^ 2) := by
    have e : ∑ c, (2 * (allow c).val) ^ 2 = 2 ^ 2 * ∑ c, (allow c).val ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
    have h2 : l2 (fun c => (X c).val - A c) ≤ Real.sqrt (∑ c, (2 * (allow c).val) ^ 2) :=
      Real.sqrt_le_sqrt (Finset.sum_le_sum fun c _ => pow_le_pow_left₀ (norm_nonneg _) (amp c (fa c)) 2)
    rwa [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq zero_le_two] at h2
  have h3 : 0 ≤ u * l2 (fun c => (X c).val) := mul_nonneg u_nonneg (Real.sqrt_nonneg _)
  have h4 : (0 : ℝ) ≤ 1 / 10 ^ 320 := by positivity
  linarith

/-- The 9 entries of `S`, row after row, as `enclose` takes them. -/
noncomputable def S_entries (M : ArithModel) (v : Fin 24 → ComplexF) (k : Fin (3 * 3)) : ComplexF :=
  (quantities M v).S (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

/-- Their allowances: those of the gradient (line 306 of the page of `amplitudes`). -/
def S_allow (al : Fin 24 → Float64Val) (k : Fin (3 * 3)) : Float64Val :=
  gradient al (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

/-- The exact `S`. -/
noncomputable def S_exact (v0 : Fin 24 → ℂ) (k : Fin (3 * 3)) : ℂ :=
  (gradient v0 (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
    + gradient v0 (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm k).1) / 2

/-- **`near` for S**, with `quantities.contract`. -/
theorem enclose.near_sym (M : ArithModel) (v : Fin 24 → ComplexF) (al : Fin 24 → Float64Val) (v0 : Fin 24 → ℂ)
    (amp : ∀ c, (al c).IsFin → ‖(v c).val - v0 c‖ ≤ 2 * (al c).val) :
    (∀ k, (S_allow al k).IsFin) → (∀ k, (S_entries M v k).IsFin) →
      l2 (fun k => (S_entries M v k).val - S_exact v0 k)
        ≤ 2 * Real.sqrt (∑ k, (S_allow al k).val ^ 2) + u * l2 (fun k => (S_entries M v k).val) + 1 / 10 ^ 320 := by
  intro fa fx
  classical
  set bd : Fin 24 → ℝ := fun c => if (al c).IsFin then 2 * (al c).val else ‖(v c).val - v0 c‖ with hbd
  have near : ∀ c, ‖(v c).val - v0 c‖ ≤ bd c := by
    intro c
    simp only [hbd]
    split_ifs with h
    · exact amp c h
    · exact le_rfl
  have fin : ∀ a b, ComplexF.IsFin ((quantities M v).S a b) := by
    intro a b
    have := fx (finProdFinEquiv (a, b))
    unfold S_entries at this
    rwa [Equiv.symm_apply_apply] at this
  have q := (quantities.contract M v).2.2.2.2 v0 bd near fin
  have g : ∀ p : Fin 3 × Fin 3, gradient bd p.1 p.2 = 2 * (gradient al p.1 p.2).val := by
    intro p
    have h : (gradient al p.1 p.2).IsFin := by
      have := fa (finProdFinEquiv p)
      unfold S_allow at this
      rwa [Equiv.symm_apply_apply] at this
    exact if_pos h
  have e1 : l2 (fun k => (S_entries M v k).val - S_exact v0 k)
      = l2 (fun p : Fin 3 × Fin 3 => ((quantities M v).S p.1 p.2).val
          - (gradient v0 p.1 p.2 + gradient v0 p.2 p.1) / 2) :=
    l2_reindex finProdFinEquiv.symm (fun p : Fin 3 × Fin 3 => ((quantities M v).S p.1 p.2).val
      - (gradient v0 p.1 p.2 + gradient v0 p.2 p.1) / 2)
  have e2 : l2 (fun k => (S_entries M v k).val)
      = l2 (fun p : Fin 3 × Fin 3 => ((quantities M v).S p.1 p.2).val) :=
    l2_reindex finProdFinEquiv.symm (fun p : Fin 3 × Fin 3 => ((quantities M v).S p.1 p.2).val)
  have e3 : Real.sqrt (∑ p : Fin 3 × Fin 3, gradient bd p.1 p.2 ^ 2)
      = 2 * Real.sqrt (∑ k, (S_allow al k).val ^ 2) := by
    have h : ∑ p : Fin 3 × Fin 3, gradient bd p.1 p.2 ^ 2 = 2 ^ 2 * ∑ k, (S_allow al k).val ^ 2 := by
      have h1 : ∑ k, (S_allow al k).val ^ 2 = ∑ p : Fin 3 × Fin 3, (gradient al p.1 p.2).val ^ 2 :=
        Equiv.sum_comp finProdFinEquiv.symm fun p : Fin 3 × Fin 3 => (gradient al p.1 p.2).val ^ 2
      rw [h1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by rw [g p]; ring
    rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq zero_le_two]
  rw [e1, e2, ← e3]
  exact q

/-- **`model`**, from the sum of moduli of `_model_rounding.contract_sum`. -/
theorem enclose.l2_model {n : ℕ} (V : Fin n → ComplexF) (r : Float64Val) (P : Fin n → ℂ) (m : ℝ)
    (sum : r.IsFin → (∀ c, ComplexF.IsFin (V c)) → ∑ c, ‖(V c).val + P c‖ ≤ 2 * r.val - m + 1 / 10 ^ 140) :
    r.IsFin → (∀ c, ComplexF.IsFin (V c)) → l2 (fun c => (V c).val + P c) ≤ 2 * r.val - m + 1 / 10 ^ 140 :=
  fun rf vf => (l2_le_sum _).trans (sum rf vf)

/-- **`angle`**, from `radial_phase.contract`. -/
theorem enclose.angle_of_radial_phase (M : ArithModel) {beta rc : Float64Val} (bf : beta.IsFin) (b0 : 0 < beta.val)
    (b1 : beta.val ≤ 40) (cf : rc.IsFin) (c0 : 10 ≤ rc.val) (c1 : rc.val ≤ 200) {ι : Type} (r' : ι → Float64Val)
    {out : ι → Float64Val} (call : out ∈ radial_phase M beta rc r') (p : ι) (rf : (r' p).IsFin) (r : ℝ)
    (r0 : 0 ≤ r) (r1 : r ≤ 10 ^ 7) (re : |(r' p).val - r| ≤ 24 * u * r)
    (small : beta.val / 2 * Real.log (1 + r ^ 2 / rc.val ^ 2) ≤ 399) :
    (out p).IsFin ∧ |(out p).val| ≤ 400 ∧
      |(out p).val - beta.val / 2 * Real.log (1 + r ^ 2 / rc.val ^ 2)| ≤ 4000 * u := by
  have h := radial_phase.contract M bf b0 b1 cf c0 c1 r' call p rf r r0 r1 re
  refine ⟨h.1, ?_, h.2.2⟩
  have l0 : 0 ≤ Real.log (1 + r ^ 2 / rc.val ^ 2) :=
    Real.log_nonneg (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (sq_nonneg _)))
  have y0 : 0 ≤ beta.val / 2 * Real.log (1 + r ^ 2 / rc.val ^ 2) := mul_nonneg (by linarith) l0
  have u1 : 4000 * u ≤ 1 := by
    have : u ≤ 1 / 10 ^ 15 := u_le
    linarith
  have d := abs_le.1 (h.2.2.trans u1)
  exact abs_le.2 ⟨by linarith [d.1], by linarith [d.2]⟩

/-- **A label that is not kept, quantity S**: from the amplitudes to the bound at the node. -/
theorem enclose.node_drop_S (M : ArithModel) (v : Fin 24 → ComplexF) (al : Fin 24 → Float64Val) (v0 : Fin 24 → ℂ)
    (aln : ∀ c, NonNegOrInf (al c)) (amp : ∀ c, (al c).IsFin → ‖(v c).val - v0 c‖ ≤ 2 * (al c).val) :
    ∀ out ∈ enclose_node_drop M (S_entries M v) (S_allow al),
      NonNegOrInf out.upper ∧ out.free = out.upper ∧
        (out.upper.IsFin → l2 (S_exact v0) ≤ (1 + 10 * u) * out.upper.val) :=
  enclose.node_drop_proof M (3 * 3) (S_entries M v) (S_allow al) (S_exact v0) le_rfl (fun _ => aln _)
    (enclose.near_sym M v al v0 amp)

/-- **A kept label, quantity S**: from the amplitudes, `_model_rounding` and `radial_phase` to the bound at the
node. `w` is the weight of the label, `P` the exact model. -/
theorem enclose.node_kept_S (M : ArithModel) (v : Fin 24 → ComplexF) (al : Fin 24 → Float64Val) (v0 : Fin 24 → ℂ)
    (aln : ∀ c, NonNegOrInf (al c)) (amp : ∀ c, (al c).IsFin → ‖(v c).val - v0 c‖ ≤ 2 * (al c).val)
    (V : Fin (3 * 3) → ComplexF) (P : Fin (3 * 3) → ℂ) (mr : Float64Val) (mrn : NonNegOrInf mr) (m : ℝ)
    (m0 : 0 ≤ m)
    (sum : mr.IsFin → (∀ c, ComplexF.IsFin (V c)) → ∑ c, ‖(V c).val + P c‖ ≤ 2 * mr.val - m + 1 / 10 ^ 140)
    (w : Float64Val) (wf : w.IsFin) (w2 : |w.val| ≤ 200)
    {beta rc : Float64Val} (bf : beta.IsFin) (b0 : 0 < beta.val) (b1 : beta.val ≤ 40) (cf : rc.IsFin)
    (c0 : 10 ≤ rc.val) (c1 : rc.val ≤ 200) {ι : Type} (r' : ι → Float64Val) {phi : ι → Float64Val}
    (call : phi ∈ radial_phase M beta rc r') (p : ι) (rf : (r' p).IsFin) (r : ℝ) (r0 : 0 ≤ r) (r1 : r ≤ 10 ^ 7)
    (re : |(r' p).val - r| ≤ 24 * u * r) (small : beta.val / 2 * Real.log (1 + r ^ 2 / rc.val ^ 2) ≤ 399) :
    ∀ out ∈ enclose_node_kept M (S_entries M v) V (S_allow al) w (phi p) mr,
      NonNegOrInf out.upper ∧ NonNegOrInf out.free ∧
      (out.upper.IsFin → l2 (fun c => S_exact v0 c * Complex.exp
          (((w.val * (beta.val / 2 * Real.log (1 + r ^ 2 / rc.val ^ 2)) : ℝ) : ℂ) * Complex.I) - P c)
        ≤ (1 + 10 * u) * out.upper.val - m) ∧
      (out.free.IsFin → l2 (S_exact v0) ≤ (1 + 10 * u) * out.free.val) := by
  have ang := enclose.angle_of_radial_phase M bf b0 b1 cf c0 c1 r' call p rf r r0 r1 re small
  exact enclose.node_kept_proof M (3 * 3) (S_entries M v) V (S_allow al) w (phi p) mr (S_exact v0) P _ m le_rfl
    (fun _ => aln _) mrn (enclose.near_sym M v al v0 amp) (enclose.l2_model V mr P m sum) m0 wf w2 ang.1 ang.2.1
    ang.2.2

/-- The hypotheses can hold together: zero amplitudes and models. -/
example : ∃ (v : Fin 24 → ComplexF) (al : Fin 24 → Float64Val) (v0 : Fin 24 → ℂ),
    (∀ c, NonNegOrInf (al c)) ∧ (∀ c, (al c).IsFin → ‖(v c).val - v0 c‖ ≤ 2 * (al c).val) ∧ ∀ c, (al c).IsFin := by
  refine ⟨fun _ => (float64Zero, float64Zero), fun _ => float64Zero, fun _ => 0,
    fun _ => nonNegOrInf_of_fin trivial (by rw [val_float64Zero]), fun _ _ => ?_, fun _ => trivial⟩
  have e : ComplexF.val (float64Zero, float64Zero) = 0 := by
    apply Complex.ext <;> simp [ComplexF.val, val_float64Zero]
  rw [e, val_float64Zero]
  simp

#print axioms enclose.node_kept_S
#print axioms enclose.node_drop_S
#print axioms enclose.near_direct

end models.cell_models
