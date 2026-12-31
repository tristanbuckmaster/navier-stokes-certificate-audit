import Audit.Common.ExteriorForm.ProofSingleLabels

/-!
# `ExteriorForm.md`, step 5: the labels with `n = 0`

`theorem Common.ExteriorForm.zero_labels : zero_labels_statement`.

For `n = 0` we have `k = 0`, so `|v₀|/r`, `|v₁|/r` are entries of `s`. The lemma of step 4 (`square_inequality`) on the
three components of `v_ι` gives `∫|s|² ≥ 2∫|v|²/R²`. The numbers of (E7) then give `o_ι^Ω ≥ 0`. The product
`|s||v|/R` is split at one point with the factor `√2/4`, so no inequality for integrals of products is needed. The
numbers for `(0, −l)` are those for `(0, l)` by (E3), so the reality of the field is not needed.
-/

namespace Common.ExteriorForm.ZeroL

open MeasureTheory Set Matrix
open Common.CellForm Common.CellForm.Pars Common.ExteriorForm.SumCells Common.ExteriorForm.Single
open scoped ComplexConjugate InnerProductSpace ENNReal NNReal

noncomputable section

/-! ## From `r dr dz` to `dr dz` -/

lemma muA_out_eq (H : ℝ) :
    muA (outside H) = (volume.restrict (outside H)).withDensity fun x : Pos => (x.1.toNNReal : ℝ≥0∞) := rfl

lemma integrable_muA_out (H : ℝ) (g : Pos → ℝ) :
    Integrable g (muA (outside H)) ↔ IntegrableOn (fun x : Pos => x.1 * g x) (outside H) := by
  have hm : Measurable fun x : Pos => x.1.toNNReal := measurable_fst.real_toNNReal
  rw [muA_out_eq, integrable_withDensity_iff_integrable_smul hm]
  refine integrable_congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_out H)] with x hx
  rw [NNReal.smul_def, Real.coe_toNNReal _ (le_of_lt hx.1), smul_eq_mul]

lemma integral_muA_out (H : ℝ) (g : Pos → ℝ) :
    ∫ x, g x ∂muA (outside H) = ∫ x in outside H, x.1 * g x := by
  have hm : Measurable fun x : Pos => x.1.toNNReal := measurable_fst.real_toNNReal
  rw [muA_out_eq, integral_withDensity_eq_integral_smul hm]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem (measurableSet_out H)] with x hx
  rw [NNReal.smul_def, Real.coe_toNNReal _ (le_of_lt hx.1), smul_eq_mul]

/-! ## The inequality for one component -/

/-- One component `f` of `v_ι`, equal to `w` almost everywhere, in the measure `r dr dz`. -/
lemma comp_ineq {H : ℝ} (hH : 0 < H) {f fr fz : ℝ → ℝ → ℂ} (hac : LineRegular H f fr fz) {w : Pos → ℂ}
    (he : ∀ᵐ x ∂muA (outside H), f x.1 x.2 = w x)
    (ir : Integrable (fun x : Pos => ‖fr x.1 x.2‖ ^ 2) (muA (outside H)))
    (iz : Integrable (fun x : Pos => ‖fz x.1 x.2‖ ^ 2) (muA (outside H)))
    (iR : Integrable (fun x : Pos => ‖w x‖ ^ 2 / (x.1 ^ 2 + x.2 ^ 2)) (muA (outside H))) :
    (ZeroOnPlane H f fz →
      2 * ∫ x, ‖w x‖ ^ 2 / (x.1 ^ 2 + x.2 ^ 2) ∂muA (outside H)
        ≤ ∫ x, (‖fr x.1 x.2‖ ^ 2 + ‖fz x.1 x.2‖ ^ 2) ∂muA (outside H)) ∧
    (∀ q : Pos → ℝ, Integrable q (muA (outside H)) →
      (∀ᵐ x ∂muA (outside H), ‖w x‖ ^ 2 / x.1 ^ 2 = q x) →
      2 * ∫ x, ‖w x‖ ^ 2 / (x.1 ^ 2 + x.2 ^ 2) ∂muA (outside H)
        ≤ ∫ x, (‖fr x.1 x.2‖ ^ 2 + ‖fz x.1 x.2‖ ^ 2 + q x) ∂muA (outside H)) := by
  have eR : (fun x : Pos => ‖f x.1 x.2‖ ^ 2 / (x.1 ^ 2 + x.2 ^ 2))
      =ᵐ[muA (outside H)] fun x => ‖w x‖ ^ 2 / (x.1 ^ 2 + x.2 ^ 2) := by
    filter_upwards [he] with x hx
    rw [hx]
  have iRf : Integrable (fun x : Pos => ‖f x.1 x.2‖ ^ 2 / (x.1 ^ 2 + x.2 ^ 2)) (muA (outside H)) :=
    iR.congr eR.symm
  have h := square_inequality hH hac ((integrable_muA_out H _).1 ir) ((integrable_muA_out H _).1 iz)
    ((integrable_muA_out H _).1 iRf)
  have left : ∫ p in outside H, p.1 * (‖f p.1 p.2‖ ^ 2 / (p.1 ^ 2 + p.2 ^ 2))
      = ∫ x, ‖w x‖ ^ 2 / (x.1 ^ 2 + x.2 ^ 2) ∂muA (outside H) :=
    (integral_muA_out H _).symm.trans (integral_congr_ae eR)
  refine ⟨fun h0 => ?_, fun q iq hq => ?_⟩
  · have h1 := h.1 h0
    rw [left, ← integral_muA_out H (fun p => ‖fr p.1 p.2‖ ^ 2 + ‖fz p.1 p.2‖ ^ 2)] at h1
    exact h1
  · have eq : (fun x : Pos => ‖f x.1 x.2‖ ^ 2 / x.1 ^ 2) =ᵐ[muA (outside H)] q := by
      filter_upwards [he, hq] with x hx hy
      rw [hx, hy]
    have h1 := h.2 ((integrable_muA_out H _).1 (iq.congr eq.symm))
    rw [left, ← integral_muA_out H
      (fun p => ‖fr p.1 p.2‖ ^ 2 + ‖fz p.1 p.2‖ ^ 2 + ‖f p.1 p.2‖ ^ 2 / p.1 ^ 2)] at h1
    refine h1.trans_eq (integral_congr_ae ?_)
    filter_upwards [eq] with x hx
    rw [hx]

/-! ## `∫|s|² ≥ 2∫|v|²/R²` -/

lemma sum_entries_le (s : Fam) :
    (‖s (0, 0)‖ ^ 2 + ‖s (0, 2)‖ ^ 2 + ‖s (1, 1)‖ ^ 2) + (‖s (1, 0)‖ ^ 2 + ‖s (1, 2)‖ ^ 2 + ‖s (0, 1)‖ ^ 2)
      + (‖s (2, 0)‖ ^ 2 + ‖s (2, 2)‖ ^ 2) ≤ ‖s‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three]
  linarith [sq_nonneg ‖s (2, 1)‖]

lemma norm_sq_vec (v : Vec) : ‖v‖ ^ 2 = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 + ‖v 2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]

lemma two_Y_le_X {G : Globals} {H₀ : ℝ} (hH : 0 < H₀) {U : Fld} (hU : Fld.Good G.m quadrant U) (hL : Lines H₀ U)
    (l : ℤ) (iY : ∀ j : Fin 3, Integrable (fun x : Pos => ‖hat U.v (0, l) x j‖ ^ 2 / (x.1 ^ 2 + x.2 ^ 2))
      (muA (outside H₀))) :
    2 * ∫ x, ‖hat U.v (0, l) x‖ ^ 2 / (x.1 ^ 2 + x.2 ^ 2) ∂muA (outside H₀)
      ≤ ∫ x, ‖hat U.s (0, l) x‖ ^ 2 ∂muA (outside H₀) := by
  have hs : MemLp U.s 2 (muT (outside H₀)) := hU.s2.mono_measure (muT_mono (out_subset H₀))
  have ms : MemLp (hat U.s (0, l)) 2 (muA (outside H₀)) := memLp_hat hs (0, l)
  have iX : Integrable (fun x => ‖hat U.s (0, l) x‖ ^ 2) (muA (outside H₀)) :=
    (memLp_two_iff_integrable_sq_norm ms.1).1 ms
  have ie : ∀ p : Fin 3 × Fin 3, Integrable (fun x => ‖hat U.s (0, l) x p‖ ^ 2) (muA (outside H₀)) := by
    intro p
    refine iX.mono' (((PiLp.continuous_apply 2 _ p).comp_aestronglyMeasurable ms.1).norm.pow 2)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le _ p) 2
  -- `n = 0`: `v₀/r` and `v₁/r` are entries of `s`
  have hd : ∀ᵐ x ∂muA (outside H₀),
      ‖hat U.v (0, l) x 0‖ ^ 2 / x.1 ^ 2 = ‖hat U.s (0, l) x (1, 1)‖ ^ 2 ∧
      ‖hat U.v (0, l) x 1‖ ^ 2 / x.1 ^ 2 = ‖hat U.s (0, l) x (0, 1)‖ ^ 2 := by
    have h : ∀ᵐ x ∂muA (outside H₀),
        x.1 • column (hat U.s (0, l) x) 1 = Nvec (kOf G.m (0, l)) (hat U.v (0, l) x) :=
      ae_mono (muA_mono (out_subset H₀)) (hU.dtheta_v (0, l))
    filter_upwards [h, ae_mem_out H₀] with x hx hm
    have hr : 0 < x.1 := hm.1
    have hk : kOf G.m (0, l) = 0 := by simp [kOf]
    rw [hk, Nvec_apply, Int.cast_zero, mul_zero, zero_smul, zero_add] at hx
    have a1 := congrArg (fun w : Vec => ‖w 1‖ ^ 2) hx
    have a0 := congrArg (fun w : Vec => ‖w 0‖ ^ 2) hx
    have c1 : (x.1 • column (hat U.s (0, l) x) 1) 1 = x.1 • hat U.s (0, l) x (1, 1) := rfl
    have c0 : (x.1 • column (hat U.s (0, l) x) 1) 0 = x.1 • hat U.s (0, l) x (0, 1) := rfl
    simp only [c1, norm_smul, mul_pow, Real.norm_of_nonneg hr.le, Matrix.cons_val_one, Matrix.cons_val_zero] at a1
    simp only [c0, norm_smul, mul_pow, Real.norm_of_nonneg hr.le, Matrix.cons_val_zero, norm_neg] at a0
    constructor
    · rw [← a1, mul_div_cancel_left₀ _ (pow_ne_zero 2 hr.ne')]
    · rw [← a0, mul_div_cancel_left₀ _ (pow_ne_zero 2 hr.ne')]
  -- the three components
  have comp : ∀ j : Fin 3, ∃ f : ℝ → ℝ → ℂ,
      (∀ᵐ x ∂muA (outside H₀), f x.1 x.2 = hat U.v (0, l) x j) ∧
      LineRegular H₀ f (fun r z => hat U.s (0, l) (r, z) (j, 0)) (fun r z => hat U.s (0, l) (r, z) (j, 2)) ∧
      (j = 2 → ZeroOnPlane H₀ f (fun r z => hat U.s (0, l) (r, z) (j, 2))) := fun j => hL l j
  have c0 : 2 * ∫ x, ‖hat U.v (0, l) x 0‖ ^ 2 / (x.1 ^ 2 + x.2 ^ 2) ∂muA (outside H₀)
      ≤ ∫ x, (‖hat U.s (0, l) x (0, 0)‖ ^ 2 + ‖hat U.s (0, l) x (0, 2)‖ ^ 2
        + ‖hat U.s (0, l) x (1, 1)‖ ^ 2) ∂muA (outside H₀) := by
    obtain ⟨f, he, hac, _⟩ := comp 0
    exact (comp_ineq hH hac (w := fun x => hat U.v (0, l) x 0) he (ie (0, 0)) (ie (0, 2)) (iY 0)).2
      (fun x => ‖hat U.s (0, l) x (1, 1)‖ ^ 2) (ie (1, 1)) (hd.mono fun x h => h.1)
  have c1 : 2 * ∫ x, ‖hat U.v (0, l) x 1‖ ^ 2 / (x.1 ^ 2 + x.2 ^ 2) ∂muA (outside H₀)
      ≤ ∫ x, (‖hat U.s (0, l) x (1, 0)‖ ^ 2 + ‖hat U.s (0, l) x (1, 2)‖ ^ 2
        + ‖hat U.s (0, l) x (0, 1)‖ ^ 2) ∂muA (outside H₀) := by
    obtain ⟨f, he, hac, _⟩ := comp 1
    exact (comp_ineq hH hac (w := fun x => hat U.v (0, l) x 1) he (ie (1, 0)) (ie (1, 2)) (iY 1)).2
      (fun x => ‖hat U.s (0, l) x (0, 1)‖ ^ 2) (ie (0, 1)) (hd.mono fun x h => h.2)
  have c2 : 2 * ∫ x, ‖hat U.v (0, l) x 2‖ ^ 2 / (x.1 ^ 2 + x.2 ^ 2) ∂muA (outside H₀)
      ≤ ∫ x, (‖hat U.s (0, l) x (2, 0)‖ ^ 2 + ‖hat U.s (0, l) x (2, 2)‖ ^ 2) ∂muA (outside H₀) := by
    obtain ⟨f, he, hac, h0⟩ := comp 2
    exact (comp_ineq hH hac (w := fun x => hat U.v (0, l) x 2) he (ie (2, 0)) (ie (2, 2)) (iY 2)).1 (h0 rfl)
  -- sum up
  have i01 : Integrable (fun x => ‖hat U.s (0, l) x (0, 0)‖ ^ 2 + ‖hat U.s (0, l) x (0, 2)‖ ^ 2
      + ‖hat U.s (0, l) x (1, 1)‖ ^ 2) (muA (outside H₀)) := ((ie (0, 0)).add (ie (0, 2))).add (ie (1, 1))
  have i11 : Integrable (fun x => ‖hat U.s (0, l) x (1, 0)‖ ^ 2 + ‖hat U.s (0, l) x (1, 2)‖ ^ 2
      + ‖hat U.s (0, l) x (0, 1)‖ ^ 2) (muA (outside H₀)) := ((ie (1, 0)).add (ie (1, 2))).add (ie (0, 1))
  have i21 : Integrable (fun x => ‖hat U.s (0, l) x (2, 0)‖ ^ 2 + ‖hat U.s (0, l) x (2, 2)‖ ^ 2)
      (muA (outside H₀)) := (ie (2, 0)).add (ie (2, 2))
  have eY : ∫ x, ‖hat U.v (0, l) x‖ ^ 2 / (x.1 ^ 2 + x.2 ^ 2) ∂muA (outside H₀)
      = (∫ x, ‖hat U.v (0, l) x 0‖ ^ 2 / (x.1 ^ 2 + x.2 ^ 2) ∂muA (outside H₀))
        + (∫ x, ‖hat U.v (0, l) x 1‖ ^ 2 / (x.1 ^ 2 + x.2 ^ 2) ∂muA (outside H₀))
        + ∫ x, ‖hat U.v (0, l) x 2‖ ^ 2 / (x.1 ^ 2 + x.2 ^ 2) ∂muA (outside H₀) := by
    have i2 : Integrable (fun x : Pos => ‖hat U.v (0, l) x 0‖ ^ 2 / (x.1 ^ 2 + x.2 ^ 2)
        + ‖hat U.v (0, l) x 1‖ ^ 2 / (x.1 ^ 2 + x.2 ^ 2)) (muA (outside H₀)) := (iY 0).add (iY 1)
    rw [← integral_add (iY 0) (iY 1), ← integral_add i2 (iY 2)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show ‖hat U.v (0, l) x‖ ^ 2 / (x.1 ^ 2 + x.2 ^ 2) = _
    rw [norm_sq_vec, add_div, add_div]
  have i012 : Integrable (fun x => (‖hat U.s (0, l) x (0, 0)‖ ^ 2 + ‖hat U.s (0, l) x (0, 2)‖ ^ 2
      + ‖hat U.s (0, l) x (1, 1)‖ ^ 2) + (‖hat U.s (0, l) x (1, 0)‖ ^ 2 + ‖hat U.s (0, l) x (1, 2)‖ ^ 2
      + ‖hat U.s (0, l) x (0, 1)‖ ^ 2)) (muA (outside H₀)) := i01.add i11
  have iall : Integrable (fun x => (‖hat U.s (0, l) x (0, 0)‖ ^ 2 + ‖hat U.s (0, l) x (0, 2)‖ ^ 2
      + ‖hat U.s (0, l) x (1, 1)‖ ^ 2) + (‖hat U.s (0, l) x (1, 0)‖ ^ 2 + ‖hat U.s (0, l) x (1, 2)‖ ^ 2
      + ‖hat U.s (0, l) x (0, 1)‖ ^ 2) + (‖hat U.s (0, l) x (2, 0)‖ ^ 2 + ‖hat U.s (0, l) x (2, 2)‖ ^ 2))
      (muA (outside H₀)) := i012.add i21
  have hle := integral_mono iall iX fun x => sum_entries_le (hat U.s (0, l) x)
  rw [integral_add i012 i21, integral_add i01 i11] at hle
  rw [eY]
  linarith

/-! ## The sign of `o_{(0,l)}^Ω` -/

/-- The numbers for `(0, −l)` are numbers for `(0, l)`. -/
lemma E7_of_neg {G : Globals} {H₀ : ℝ} {nc : ℕ} {cell : Fin nc → CellSpec} {D : Outer} (h3 : E3 G H₀ cell)
    {l : ℤ} (h : E7 G H₀ D (0, -l)) : E7 G H₀ D (0, l) := by
  have e : ((0, -l) : Label) = -(0, l) := by simp
  have hn : ∀ᵐ x ∂muA (outside H₀), G.w.h0 (-(0, l)) x = G.w.h0 (0, l) x ∧
      G.w.e0 (-(0, l)) x = G.w.e0 (0, l) x ∧ G.w.aω0 (-(0, l)) x = G.w.aω0 (0, l) x ∧
      G.w.as0 (-(0, l)) x = G.w.as0 (0, l) x ∧ G.w.av0 (-(0, l)) x = G.w.av0 (0, l) x :=
    ae_mono (muA_mono (out_subset H₀)) (h3.neg (0, l))
  rw [e] at h
  obtain ⟨a, b₀, c₀, ha, hb, hc, hnum, hae⟩ := h
  refine ⟨a, b₀, c₀, ha, hb, hc, hnum, ?_⟩
  filter_upwards [hae, hn] with x hx q
  obtain ⟨e1, e2, e3, e4, e5⟩ := q
  have qV : calV G D (-(0, l)) x = calV G D (0, l) x := by unfold calV; rw [e5]
  rwa [e1, e2, e3, e4, qV] at hx

lemma oOut_nonneg {G : Globals} {H₀ : ℝ} (hH : 0 < H₀) {U : Fld} {D : Outer} (hU : Fld.Good G.m quadrant U)
    (hL : Lines H₀ U) {l : ℤ} (hi : Integrable (outDens G D U (0, l)) (muA (outside H₀)))
    (h7 : E7 G H₀ D (0, l)) : 0 ≤ oOut G H₀ D U (0, l) := by
  obtain ⟨a, b₀, c₀, _, hb, hc, hnum, hae⟩ := h7
  have hle := muT_mono (out_subset H₀)
  have hs : MemLp U.s 2 (muT (outside H₀)) := hU.s2.mono_measure hle
  have hv : MemLp U.v 2 (muT (outside H₀)) := hU.v2.mono_measure hle
  have ms : MemLp (hat U.s (0, l)) 2 (muA (outside H₀)) := memLp_hat hs (0, l)
  have mv : MemLp (hat U.v (0, l)) 2 (muA (outside H₀)) := memLp_hat hv (0, l)
  have iX : Integrable (fun x => ‖hat U.s (0, l) x‖ ^ 2) (muA (outside H₀)) :=
    (memLp_two_iff_integrable_sq_norm ms.1).1 ms
  have iV : Integrable (fun x => ‖hat U.v (0, l) x‖ ^ 2) (muA (outside H₀)) :=
    (memLp_two_iff_integrable_sq_norm mv.1).1 mv
  -- `v/R` and its components are square-integrable
  have iR : ∀ g : Pos → ℂ, AEStronglyMeasurable g (muA (outside H₀)) → (∀ x, ‖g x‖ ≤ ‖hat U.v (0, l) x‖) →
      Integrable (fun x : Pos => ‖g x‖ ^ 2 / (x.1 ^ 2 + x.2 ^ 2)) (muA (outside H₀)) := by
    intro g hg hgv
    have hm : AEStronglyMeasurable (fun x : Pos => ‖g x‖ ^ 2 / (x.1 ^ 2 + x.2 ^ 2)) (muA (outside H₀)) := by
      have h1 : Measurable fun x : Pos => x.1 ^ 2 + x.2 ^ 2 := by fun_prop
      exact ((hg.norm.pow 2).aemeasurable.div h1.aemeasurable).aestronglyMeasurable
    refine (iV.const_mul (H₀ ^ 2)⁻¹).mono' hm ?_
    filter_upwards [ae_mem_out H₀] with x hx
    have hR : H₀ ^ 2 ≤ x.1 ^ 2 + x.2 ^ 2 := by
      rw [← bigR_sq]
      exact pow_le_pow_left₀ hH.le (le_bigR hH hx) 2
    have h0 : 0 < x.1 ^ 2 + x.2 ^ 2 := lt_of_lt_of_le (pow_pos hH 2) hR
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) h0.le), inv_mul_eq_div]
    exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) (hgv x) 2) (pow_pos hH 2) hR
  have iY : Integrable (fun x : Pos => ‖hat U.v (0, l) x‖ ^ 2 / (x.1 ^ 2 + x.2 ^ 2)) (muA (outside H₀)) := by
    have h := iR (fun x => ((‖hat U.v (0, l) x‖ : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp_aestronglyMeasurable mv.1.norm) (fun x => by
        rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)])
    refine h.congr (ae_of_all _ fun x => ?_)
    show ‖((‖hat U.v (0, l) x‖ : ℝ) : ℂ)‖ ^ 2 / (x.1 ^ 2 + x.2 ^ 2)
      = ‖hat U.v (0, l) x‖ ^ 2 / (x.1 ^ 2 + x.2 ^ 2)
    rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  have key := two_Y_le_X hH hU hL l fun j =>
    iR (fun x => hat U.v (0, l) x j) ((PiLp.continuous_apply 2 _ j).comp_aestronglyMeasurable mv.1)
      fun x => PiLp.norm_apply_le _ j
  set X : ℝ := ∫ x, ‖hat U.s (0, l) x‖ ^ 2 ∂muA (outside H₀) with hX
  set Y : ℝ := ∫ x, ‖hat U.v (0, l) x‖ ^ 2 / (x.1 ^ 2 + x.2 ^ 2) ∂muA (outside H₀) with hY
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h20 : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
  set α : ℝ := a - c₀ * √2 / 4 with hα
  set β : ℝ := b₀ + c₀ * √2 / 2 with hβ
  have hpt : ∀ᵐ x ∂muA (outside H₀),
      α * ‖hat U.s (0, l) x‖ ^ 2 - β * (‖hat U.v (0, l) x‖ ^ 2 / (x.1 ^ 2 + x.2 ^ 2))
        ≤ outDens G D U (0, l) x := by
    filter_upwards [hae, ae_mem_out H₀] with x hx hm
    obtain ⟨hh, he, k1, k2, k3⟩ := hx
    have hR : 0 < bigR x := lt_of_lt_of_le hH (le_bigR hH hm)
    set S := ‖hat U.s (0, l) x‖ with hS
    set V := ‖hat U.v (0, l) x‖ with hV
    set W := ‖curl (hat U.s (0, l) x)‖ with hW
    set T := V / bigR x with hT
    have hT0 : 0 ≤ T := div_nonneg (norm_nonneg _) hR.le
    have hS0 : 0 ≤ S := norm_nonneg _
    have eT : V ^ 2 / (x.1 ^ 2 + x.2 ^ 2) = T ^ 2 := by rw [hT, div_pow, bigR_sq]
    have eV : V = bigR x * T := by rw [hT, mul_div_cancel₀ _ hR.ne']
    have g0 : 0 ≤ gradSq U (0, l) x := by unfold gradSq; positivity
    have g1 : 0 ≤ gradCurlSq U (0, l) x := by unfold gradCurlSq; positivity
    have hWS : W ^ 2 ≤ 2 * S ^ 2 := norm_curl_sq_le _
    have t1 : 0 ≤ G.w.h0 (0, l) x * gradSq U (0, l) x := mul_nonneg hh g0
    have t2 : 0 ≤ G.w.e0 (0, l) x * gradCurlSq U (0, l) x := mul_nonneg he g1
    have t3 : 2 * min (G.w.aω0 (0, l) x - D.lamP x) 0 * S ^ 2 ≤ (G.w.aω0 (0, l) x - D.lamP x) * W ^ 2 := by
      have q1 : min (G.w.aω0 (0, l) x - D.lamP x) 0 * (2 * S ^ 2)
          ≤ min (G.w.aω0 (0, l) x - D.lamP x) 0 * W ^ 2 := mul_le_mul_of_nonpos_left hWS (min_le_right _ _)
      have q2 : min (G.w.aω0 (0, l) x - D.lamP x) 0 * W ^ 2 ≤ (G.w.aω0 (0, l) x - D.lamP x) * W ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
      linarith
    have t4 : a * S ^ 2 ≤ (G.w.as0 (0, l) x - κo * D.g1P x * D.ℓ x / 2
        + 2 * min (G.w.aω0 (0, l) x - D.lamP x) 0) * S ^ 2 := mul_le_mul_of_nonneg_right k1 (sq_nonneg _)
    have t5 : -b₀ * T ^ 2 ≤ calV G D (0, l) x * V ^ 2 := by
      have q := mul_le_mul_of_nonneg_right k2 (sq_nonneg T)
      refine q.trans_eq ?_
      rw [eV]
      ring
    have t6 : κo * D.g0P x * S * V ≤ c₀ * (S * T) := by
      have q := mul_le_mul_of_nonneg_right k3 (mul_nonneg hS0 hT0)
      refine le_trans (le_of_eq ?_) q
      rw [eV]
      ring
    have t7 : c₀ * (S * T) ≤ c₀ * (√2 / 4 * S ^ 2 + √2 / 2 * T ^ 2) := by
      refine mul_le_mul_of_nonneg_left ?_ hc
      have q : 0 ≤ √2 / 4 * (S - √2 * T) ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
      have e : √2 / 4 * (S - √2 * T) ^ 2
          = √2 / 4 * S ^ 2 - √2 ^ 2 / 2 * (S * T) + √2 ^ 2 * √2 / 4 * T ^ 2 := by ring
      rw [e, h2] at q
      linarith
    have eo : outDens G D U (0, l) x = G.w.h0 (0, l) x * gradSq U (0, l) x
        + G.w.e0 (0, l) x * gradCurlSq U (0, l) x + (G.w.aω0 (0, l) x - D.lamP x) * W ^ 2
        + (G.w.as0 (0, l) x - κo * D.g1P x * D.ℓ x / 2) * S ^ 2 + calV G D (0, l) x * V ^ 2
        - κo * D.g0P x * S * V := by
      unfold outDens offDens calV
      simp only [sub_zero, ← hS, ← hV, ← hW]
    rw [eo, eT, hα, hβ]
    linarith
  have iB : Integrable (fun x => α * ‖hat U.s (0, l) x‖ ^ 2
      - β * (‖hat U.v (0, l) x‖ ^ 2 / (x.1 ^ 2 + x.2 ^ 2))) (muA (outside H₀)) :=
    (iX.const_mul α).sub (iY.const_mul β)
  have hint := integral_mono_ae iB hi hpt
  rw [integral_sub (iX.const_mul α) (iY.const_mul β), integral_const_mul, integral_const_mul, ← hX, ← hY]
    at hint
  have hX0 : 0 ≤ X := integral_nonneg fun x => sq_nonneg _
  have hβ0 : 0 ≤ β := by
    rw [hβ]
    have := mul_nonneg hc h20.le
    linarith
  have e2 : c₀ / √2 = c₀ * √2 / 2 := by
    rw [div_eq_div_iff h20.ne' two_ne_zero, mul_assoc, ← sq, h2]
  have hfin : 0 ≤ (a - b₀ / 2 - c₀ * √2 / 2) * X := by
    refine mul_nonneg ?_ hX0
    rw [← e2]
    linarith
  have hY2 : β * Y ≤ β * (X / 2) := mul_le_mul_of_nonneg_left (by linarith) hβ0
  have efin : α * X - β * (X / 2) = (a - b₀ / 2 - c₀ * √2 / 2) * X := by
    rw [hα, hβ]
    ring
  unfold oOut
  linarith

end

end Common.ExteriorForm.ZeroL

namespace Common.ExteriorForm

open MeasureTheory
open Common.CellForm Common.CellForm.Pars Single ZeroL

/-- **Step 5.** The labels with `n = 0` that the numbers of (E7) cover: `o_{(0,l)}^Ω ≥ 0`. -/
theorem zero_labels : zero_labels_statement := by
  intro G H₀ nc cell U P D hH hU _ hL h3 h5 l hE
  have hi : Integrable (outDens G D U (0, l)) (muA (outside H₀)) := (intSum_outDens (G := G) hH hU h3 h5).1 (0, l)
  have h7 : E7 G H₀ D (0, l) := hE.elim id (E7_of_neg h3)
  exact ⟨hi, oOut_nonneg hH hU hL hi h7⟩

end Common.ExteriorForm

#print axioms Common.ExteriorForm.zero_labels
