import Audit.Common.Fields
import Audit.orbit.tables

/-!
# The integral over a cell and over the pieces that cover it

`holds/enclosures.md`, `_quadrature`, "Why" 1: the integral over a cell is at most the sum of the integrals over
`[-1,1]^2` of the pieces that cover it (`integral_pieces`, `dom_of_weights`). The cover is a hypothesis.
-/

open MeasureTheory Common orbit.tables
open scoped ENNReal

namespace PieceIntegrals

variable {P Q ι κ : Type} [MeasurableSpace P] [MeasurableSpace Q] [Fintype ι] [Fintype κ]

/-! ## The integral over the pieces of a cell -/

/-- A piece: the outer variable `v` in `[a, b]`, the inner one `w = lo v + (hi v - lo v) y` with `y` in `[c, d]`;
`swap`: the outer variable is `z` (kind 0, `(rho, z) = (w, v)`), else `rho` (kind 1, `(rho, z) = (v, w)`). -/
structure Piece where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  lo : ℝ → ℝ
  hi : ℝ → ℝ
  swap : Bool

namespace Piece

variable (p : Piece)

/-- `v(s1)`. -/
noncomputable def outer (s : ℝ) : ℝ := (p.a + p.b) / 2 + (p.b - p.a) / 2 * s

/-- `w(s1, s2)`. -/
noncomputable def inner (s y : ℝ) : ℝ :=
  p.lo (p.outer s) + (p.hi (p.outer s) - p.lo (p.outer s)) * ((p.c + p.d) / 2 + (p.d - p.c) / 2 * y)

/-- The map of the piece in the `(rho, z)` plane. -/
noncomputable def map (s : ℝ × ℝ) : ℝ × ℝ :=
  if p.swap then (p.inner s.1 s.2, p.outer s.1) else (p.outer s.1, p.inner s.1 s.2)

/-- The set of the piece in the `(outer, inner)` plane. -/
def flat : Set (ℝ × ℝ) :=
  {q | q.1 ∈ Set.Icc p.a p.b ∧ p.lo q.1 ≤ p.hi q.1 ∧
    q.2 ∈ Set.Icc (p.lo q.1 + (p.hi q.1 - p.lo q.1) * p.c) (p.lo q.1 + (p.hi q.1 - p.lo q.1) * p.d)}

/-- The set of the piece in the `(rho, z)` plane. -/
def set : Set (ℝ × ℝ) := if p.swap then Prod.swap ⁻¹' p.flat else p.flat

end Piece

/-- The affine change of variables from `[-1, 1]`. -/
private lemma lintegral_affine (m h : ℝ) (h0 : 0 ≤ h) (f : ℝ → ℝ≥0∞) :
    ∫⁻ w in Set.Icc (m - h) (m + h), f w = ENNReal.ofReal h * ∫⁻ s in Set.Icc (-1 : ℝ) 1, f (m + h * s) := by
  rcases h0.eq_or_lt with rfl | hp
  · rw [sub_zero, add_zero, Set.Icc_self, ENNReal.ofReal_zero, zero_mul]
    exact setLIntegral_measure_zero _ _ Real.volume_singleton
  have image : (fun s => m + h * s) '' Set.Icc (-1) 1 = Set.Icc (m - h) (m + h) := by
    ext w
    constructor
    · rintro ⟨s, ⟨s1, s2⟩, rfl⟩
      have a := mul_le_mul_of_nonneg_left s1 h0
      have b := mul_le_mul_of_nonneg_left s2 h0
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨w1, w2⟩
      refine ⟨(w - m) / h, ⟨?_, ?_⟩, ?_⟩
      · rw [le_div_iff₀ hp]; linarith
      · rw [div_le_iff₀ hp]; linarith
      · change m + h * ((w - m) / h) = w
        rw [mul_div_cancel₀ _ hp.ne']; ring
  have deriv : ∀ s ∈ Set.Icc (-1 : ℝ) 1, HasDerivWithinAt (fun s => m + h * s) h (Set.Icc (-1) 1) s := by
    intro s _
    have d : HasDerivAt (fun s => m + h * s) (h * 1) s := ((hasDerivAt_id s).const_mul h).const_add m
    rw [mul_one] at d
    exact d.hasDerivWithinAt
  have inj : Set.InjOn (fun s => m + h * s) (Set.Icc (-1 : ℝ) 1) := fun s _ t _ e =>
    mul_left_cancel₀ hp.ne' (add_left_cancel e)
  rw [← image, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Icc deriv inj,
    abs_of_nonneg h0, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- One piece, in the `(outer, inner)` plane, with the weight `R`. -/
private lemma lintegral_flat (p : Piece) (ab : p.a ≤ p.b) (cd : p.c ≤ p.d) (lom : Measurable p.lo)
    (him : Measurable p.hi) (R g J : ℝ → ℝ → ℝ) (Rm : Measurable fun q : ℝ × ℝ => R q.1 q.2)
    (gm : Measurable fun q : ℝ × ℝ => g q.1 q.2) (g0 : ∀ v w, 0 ≤ g v w)
    (dom : ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1, p.lo (p.outer s) ≤ p.hi (p.outer s) →
      (p.b - p.a) / 2 * ((p.hi (p.outer s) - p.lo (p.outer s)) * ((p.d - p.c) / 2)) * R (p.outer s) (p.inner s y)
        ≤ J s y) :
    ∫⁻ q in p.flat, ENNReal.ofReal (R q.1 q.2 * g q.1 q.2)
      ≤ ∫⁻ s in Set.Icc (-1 : ℝ) 1, ∫⁻ y in Set.Icc (-1 : ℝ) 1,
          ENNReal.ofReal (J s y * g (p.outer s) (p.inner s y)) := by
  set F : ℝ × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (R q.1 q.2 * g q.1 q.2) with hF
  have Fm : Measurable F := (Rm.mul gm).ennreal_ofReal
  set lower : ℝ → ℝ := fun v => p.lo v + (p.hi v - p.lo v) * p.c with hl
  set upper : ℝ → ℝ := fun v => p.lo v + (p.hi v - p.lo v) * p.d with hu
  have lm : Measurable lower := lom.add ((him.sub lom).mul_const _)
  have um : Measurable upper := lom.add ((him.sub lom).mul_const _)
  set good : Set ℝ := Set.Icc p.a p.b ∩ {v | p.lo v ≤ p.hi v} with hgood
  have goodm : MeasurableSet good := measurableSet_Icc.inter (measurableSet_le lom him)
  have setm : MeasurableSet p.flat := by
    have e : p.flat = Prod.fst ⁻¹' good ∩ ({q | lower q.1 ≤ q.2} ∩ {q | q.2 ≤ upper q.1}) := by
      ext q
      constructor
      · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h2⟩, h3, h4⟩
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨h1, h2, h3, h4⟩
    rw [e]
    exact (measurable_fst goodm).inter ((measurableSet_le (lm.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (um.comp measurable_fst)))
  have slices : ∫⁻ q in p.flat, F q = ∫⁻ v in good, ∫⁻ w in Set.Icc (lower v) (upper v), F (v, w) := by
    rw [← lintegral_indicator setm, Measure.volume_eq_prod, lintegral_prod _ (Fm.indicator setm).aemeasurable,
      ← lintegral_indicator goodm]
    refine lintegral_congr fun v => ?_
    by_cases hv : v ∈ good
    · rw [Set.indicator_of_mem hv, ← lintegral_indicator measurableSet_Icc]
      refine lintegral_congr fun w => ?_
      by_cases hw : w ∈ Set.Icc (lower v) (upper v)
      · rw [Set.indicator_of_mem hw, Set.indicator_of_mem (show (v, w) ∈ p.flat from ⟨hv.1, hv.2, hw⟩)]
      · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem (show (v, w) ∉ p.flat from fun h => hw h.2.2)]
    · rw [Set.indicator_of_notMem hv]
      refine (lintegral_congr fun w => ?_).trans lintegral_zero
      exact Set.indicator_of_notMem (show (v, w) ∉ p.flat from fun h => hv ⟨h.1, h.2.1⟩) _
  rw [slices]
  set half := (p.b - p.a) / 2 with hhalf
  have half0 : 0 ≤ half := by rw [hhalf]; linarith
  have ab' : Set.Icc p.a p.b = Set.Icc ((p.a + p.b) / 2 - half) ((p.a + p.b) / 2 + half) := by
    congr 1 <;> (rw [hhalf]; ring)
  have outer_step : ∀ f : ℝ → ℝ≥0∞, ∫⁻ v in good, f v
      ≤ ENNReal.ofReal half * ∫⁻ s in Set.Icc (-1 : ℝ) 1,
          Set.indicator {v | p.lo v ≤ p.hi v} f (p.outer s) := by
    intro f
    have e : ∫⁻ v in good, f v = ∫⁻ v in Set.Icc p.a p.b, Set.indicator {v | p.lo v ≤ p.hi v} f v := by
      rw [setLIntegral_indicator (measurableSet_le lom him), Set.inter_comm]
    rw [e, ab', lintegral_affine _ _ half0]
    exact le_rfl
  refine (outer_step _).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Icc fun s hs => ?_
  by_cases hv : p.outer s ∈ {v | p.lo v ≤ p.hi v}
  swap
  · rw [Set.indicator_of_notMem hv, mul_zero]; exact zero_le
  rw [Set.indicator_of_mem hv]
  set v := p.outer s with hvdef
  set mid := p.lo v + (p.hi v - p.lo v) * ((p.c + p.d) / 2) with hmid
  set h := (p.hi v - p.lo v) * ((p.d - p.c) / 2) with hh
  have h0 : 0 ≤ h := mul_nonneg (sub_nonneg.2 hv) (by linarith)
  have range : Set.Icc (lower v) (upper v) = Set.Icc (mid - h) (mid + h) := by
    congr 1
    · rw [hl, hmid, hh]; ring
    · rw [hu, hmid, hh]; ring
  rw [range, lintegral_affine _ _ h0, ← mul_assoc, ← ENNReal.ofReal_mul half0,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Icc fun y hy => ?_
  have w_eq : mid + h * y = p.inner s y := by
    unfold Piece.inner
    rw [← hvdef, hmid, hh]; ring
  rw [w_eq, hF, ← ENNReal.ofReal_mul (mul_nonneg half0 h0)]
  refine ENNReal.ofReal_le_ofReal ?_
  change half * h * (R v (p.inner s y) * g v (p.inner s y)) ≤ J s y * g v (p.inner s y)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (dom s hs y hy hv) (g0 _ _)

/-- **The integral over a cell is at most the sum over its pieces** (`_quadrature`, "Why" 1). `K` is the part of the
cell where the integral is taken; `cover` is the conclusion (a) of `pieces`. `g >= 0` is the integrand in the
`(rho, z)` plane; `J s1 y` is the factor of the rule, and `dom` says that it is at least `rho` times the Jacobian
where the piece is not empty. -/
theorem integral_pieces {n : ℕ} (pc : Fin n → Piece) (ab : ∀ i, (pc i).a ≤ (pc i).b) (cd : ∀ i, (pc i).c ≤ (pc i).d)
    (lom : ∀ i, Measurable (pc i).lo) (him : ∀ i, Measurable (pc i).hi) {K : Set (ℝ × ℝ)}
    (cover : K ⊆ ⋃ i, (pc i).set) (g : ℝ × ℝ → ℝ) (gm : Measurable g) (g0 : ∀ q, 0 ≤ g q)
    (J : Fin n → ℝ → ℝ → ℝ)
    (dom : ∀ i, ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      (pc i).lo ((pc i).outer s) ≤ (pc i).hi ((pc i).outer s) →
      ((pc i).b - (pc i).a) / 2 * (((pc i).hi ((pc i).outer s) - (pc i).lo ((pc i).outer s))
        * (((pc i).d - (pc i).c) / 2)) * ((pc i).map (s, y)).1 ≤ J i s y) :
    ∫⁻ q in K, ENNReal.ofReal (q.1 * g q)
      ≤ ∑ i, ∫⁻ s in Set.Icc (-1 : ℝ) 1, ∫⁻ y in Set.Icc (-1 : ℝ) 1,
          ENNReal.ofReal (J i s y * g ((pc i).map (s, y))) := by
  refine (lintegral_mono_set cover).trans ((lintegral_iUnion_le _ _).trans ?_)
  rw [tsum_fintype]
  refine Finset.sum_le_sum fun i _ => ?_
  set p := pc i with hp
  unfold Piece.set
  cases hs : p.swap
  · simp only [Bool.false_eq_true, if_false]
    have m : ∀ s y, p.map (s, y) = (p.outer s, p.inner s y) := fun s y => by
      unfold Piece.map; rw [hs]; rfl
    simp only [m]
    exact lintegral_flat p (ab i) (cd i) (lom i) (him i) (fun v _ => v) (fun v w => g (v, w)) (J i)
      measurable_fst gm (fun v w => g0 _) (fun s h1 y h2 h3 => by
        have h := dom i s h1 y h2 h3
        rw [← hp, m] at h
        exact h)
  · simp only [if_true]
    have m : ∀ s y, p.map (s, y) = (p.inner s y, p.outer s) := fun s y => by
      unfold Piece.map; rw [hs]; rfl
    simp only [m]
    have swapped : ∫⁻ q in Prod.swap ⁻¹' p.flat, ENNReal.ofReal (q.1 * g q)
        = ∫⁻ q in p.flat, ENNReal.ofReal (q.2 * g (q.2, q.1)) := by
      have mp : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume := by
        rw [Measure.volume_eq_prod]; exact Measure.measurePreserving_swap
      have h := mp.setLIntegral_comp_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding
        (fun q => ENNReal.ofReal (q.2 * g (q.2, q.1))) p.flat
      exact h
    rw [swapped]
    exact lintegral_flat p (ab i) (cd i) (lom i) (him i) (fun _ w => w) (fun v w => g (w, v)) (J i)
      measurable_snd (gm.comp (measurable_snd.prodMk measurable_fst)) (fun v w => g0 _) (fun s h1 y h2 h3 => by
        have h := dom i s h1 y h2 h3
        rw [← hp, m] at h
        exact h)

/-- The factor of the program gives `dom`: `A + B s >= max (hi - lo) 0` and `T >= w` (`weights_of_pieces`), with
`rho = v` if the outer variable is `rho`, and `rho = T` if it is `z`. -/
theorem dom_of_weights (p : Piece) (ab : p.a ≤ p.b) (cd : p.c ≤ p.d) (c0 : 0 ≤ p.c) (d1 : p.d ≤ 1)
    (a0 : p.swap = false → 0 ≤ p.a) (A B T : ℝ)
    (line : ∀ s ∈ Set.Icc (-1 : ℝ) 1, max (p.hi (p.outer s) - p.lo (p.outer s)) 0 ≤ A + B * s)
    (top : p.swap = true → ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∀ w,
      p.lo (p.outer s) ≤ w → w ≤ p.hi (p.outer s) → w ≤ T)
    (lo0 : p.swap = true → ∀ s ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ p.lo (p.outer s))
    (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1)
    (ne : p.lo (p.outer s) ≤ p.hi (p.outer s)) :
    (p.b - p.a) / 2 * ((p.hi (p.outer s) - p.lo (p.outer s)) * ((p.d - p.c) / 2)) * (p.map (s, y)).1
      ≤ (A + B * s) * (if p.swap then T else p.outer s) * ((p.b - p.a) / 2 * ((p.d - p.c) / 2)) := by
  set gap := p.hi (p.outer s) - p.lo (p.outer s) with hgap
  have gap0 : 0 ≤ gap := sub_nonneg.2 ne
  have l := line s hs
  have gl : gap ≤ A + B * s := (le_max_left _ _).trans l
  have l0 : 0 ≤ A + B * s := gap0.trans gl
  have h1 : 0 ≤ (p.b - p.a) / 2 := by linarith
  have h2 : 0 ≤ (p.d - p.c) / 2 := by linarith
  have fac : 0 ≤ (p.b - p.a) / 2 * ((p.d - p.c) / 2) := mul_nonneg h1 h2
  have e : ∀ R : ℝ, (p.b - p.a) / 2 * (gap * ((p.d - p.c) / 2)) * R
      = gap * R * ((p.b - p.a) / 2 * ((p.d - p.c) / 2)) := fun R => by ring
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ fac
  cases hsw : p.swap
  · have m : (p.map (s, y)).1 = p.outer s := by unfold Piece.map; rw [hsw]; rfl
    rw [m]
    have v0 : 0 ≤ p.outer s := by
      have a := a0 hsw
      have k := mul_le_mul_of_nonneg_left hs.1 h1
      unfold Piece.outer
      linarith
    simp only [Bool.false_eq_true, if_false]
    exact mul_le_mul_of_nonneg_right gl v0
  · have m : (p.map (s, y)).1 = p.inner s y := by unfold Piece.map; rw [hsw]; rfl
    rw [m]
    simp only [if_true]
    set t := (p.c + p.d) / 2 + (p.d - p.c) / 2 * y with ht
    have t01 : 0 ≤ t ∧ t ≤ 1 := by
      have a := mul_le_mul_of_nonneg_left hy.1 h2
      have b := mul_le_mul_of_nonneg_left hy.2 h2
      rw [ht]
      constructor <;> linarith
    have w_eq : p.inner s y = p.lo (p.outer s) + gap * t := rfl
    have wl : p.lo (p.outer s) ≤ p.inner s y := by
      rw [w_eq]; have := mul_nonneg gap0 t01.1; linarith
    have wh : p.inner s y ≤ p.hi (p.outer s) := by
      rw [w_eq]
      have := mul_le_of_le_one_right gap0 t01.2
      linarith [hgap]
    have wT := top hsw s hs _ wl wh
    have T0 : 0 ≤ T := (lo0 hsw s hs).trans (top hsw s hs _ le_rfl ne)
    exact (mul_le_mul_of_nonneg_left wT gap0).trans (mul_le_mul_of_nonneg_right gl T0)

/-- The hypotheses of `integral_pieces` can hold together: the unit square as one piece. -/
example : ∫⁻ q in (Piece.set ⟨0, 1, 0, 1, fun _ => 0, fun _ => 1, false⟩), ENNReal.ofReal (q.1 * 1)
    ≤ ∑ _i : Fin 1, ∫⁻ _s in Set.Icc (-1 : ℝ) 1, ∫⁻ _y in Set.Icc (-1 : ℝ) 1, ENNReal.ofReal (1 * 1) := by
  refine integral_pieces (n := 1) (fun _ => ⟨0, 1, 0, 1, fun _ => 0, fun _ => 1, false⟩) (fun _ => zero_le_one)
    (fun _ => zero_le_one) (fun _ => measurable_const) (fun _ => measurable_const)
    (Set.subset_iUnion (fun _ : Fin 1 => Piece.set ⟨0, 1, 0, 1, fun _ => 0, fun _ => 1, false⟩) 0)
    (fun _ => 1) measurable_const (fun _ => zero_le_one) (fun _ _ _ => 1) (fun _ s hs y _ _ => ?_)
  have h2 := hs.2
  change (1 - 0 : ℝ) / 2 * ((1 - 0) * ((1 - 0) / 2)) * ((0 + 1) / 2 + (1 - 0) / 2 * s) ≤ 1
  linarith

/-- The hypotheses of `signedRule_prod` can hold together: point masses with weight 1. -/
example : ∃ (W : Fin 1 → ℝ) (node : Fin 1 → Unit) (μ : Measure Unit) (A : (Unit → ℂ) → Prop),
    SFinite μ ∧ SignedRule W node μ A 0 ∧ ∃ g, A g ∧ ∀ᵐ t ∂μ, g t ≠ 0 := by
  refine ⟨fun _ => 1, fun _ => (), Measure.dirac (), fun _ => True, inferInstance,
    ⟨fun _ => 0, fun _ => by simp, fun G _ => ?_⟩, fun _ => 1, trivial, Filter.Eventually.of_forall fun _ => one_ne_zero⟩
  have i : Integrable G (Measure.dirac ()) := Integrable.of_finite
  refine ⟨i, by simpa using i, ?_⟩
  simp

end PieceIntegrals

#print axioms PieceIntegrals.integral_pieces
#print axioms PieceIntegrals.dom_of_weights
