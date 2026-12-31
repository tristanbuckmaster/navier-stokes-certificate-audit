import Mathlib

/-!
Integration by parts on a rectangle with the weight `x` (the first variable), for three fields `f_i` with
`f_0 + x ∂_x f_0 + k f_1 + x ∂_y f_2 = 0`, `conj k = -k`. Used for conclusion 5 of `CellGeometry._own_rows`
(`cell_geometry.md`, lines 746-798).
-/

open MeasureTheory
open scoped ComplexConjugate

namespace RectGreen

/-- `f` with continuous partial derivatives `fx`, `fy` everywhere. -/
structure Smooth (f fx fy : ℝ × ℝ → ℂ) : Prop where
  cf : Continuous f
  cx : Continuous fx
  cy : Continuous fy
  dx : ∀ x y, HasDerivAt (fun s => f (s, y)) (fx (x, y)) x
  dy : ∀ x y, HasDerivAt (fun s => f (x, s)) (fy (x, y)) y

private lemma vec3_zero {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 0 = a := rfl
private lemma vec3_one {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 1 = b := rfl
private lemma vec3_two {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl

private lemma continuous_conj_comp {α : Type*} [TopologicalSpace α] {f : α → ℂ}
    (hf : Continuous f) : Continuous (fun x => conj (f x)) := by
  simpa only [starRingEnd_apply] using hf.star

private lemma continuous_slice_x {F : ℝ × ℝ → ℂ} (hF : Continuous F) (y : ℝ) :
    Continuous (fun x => F (x, y)) := by
  continuity

private lemma continuous_slice_y {F : ℝ × ℝ → ℂ} (hF : Continuous F) (x : ℝ) :
    Continuous (fun y => F (x, y)) := by
  continuity

private lemma integrable_Icc {a b : ℝ} {F : ℝ → ℂ} (hF : Continuous F) :
    Integrable F (volume.restrict (Set.Icc a b)) :=
  hF.continuousOn.integrableOn_compact isCompact_Icc

private lemma integrable_rect {a b c d : ℝ} {F : ℝ × ℝ → ℂ} (hF : Continuous F) :
    Integrable F ((volume.restrict (Set.Icc a b)).prod (volume.restrict (Set.Icc c d))) := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  exact hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

private lemma hasDerivAt_conj {u : ℝ → ℂ} {u' : ℂ} {x : ℝ} (hu : HasDerivAt u u' x) :
    HasDerivAt (fun s => conj (u s)) (conj u') x := by
  simpa only [starRingEnd_apply] using hu.star

private lemma hasDerivAt_ofReal (x : ℝ) : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 x := by
  simpa using (hasDerivAt_id x).ofReal_comp

private lemma hasDerivAt_x_mul {u ux uy v vx vy : ℝ × ℝ → ℂ}
    (hu : Smooth u ux uy) (hv : Smooth v vx vy) (x y : ℝ) :
    HasDerivAt (fun s : ℝ => (s : ℂ) * conj (u (s, y)) * v (s, y))
      (conj (u (x, y)) * v (x, y) + (x : ℂ) * conj (ux (x, y)) * v (x, y) +
        (x : ℂ) * conj (u (x, y)) * vx (x, y)) x := by
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 x := hasDerivAt_ofReal x
  have h2 : HasDerivAt (fun s => conj (u (s, y))) (conj (ux (x, y))) x :=
    hasDerivAt_conj (hu.dx x y)
  have h3 : HasDerivAt (fun s => v (s, y)) (vx (x, y)) x := hv.dx x y
  refine ((h1.mul h2).mul h3).congr_deriv ?_
  simp only [Pi.mul_apply]
  ring

private lemma hasDerivAt_y_mul {u ux uy v vx vy : ℝ × ℝ → ℂ}
    (hu : Smooth u ux uy) (hv : Smooth v vx vy) (x y : ℝ) :
    HasDerivAt (fun s : ℝ => (x : ℂ) * conj (u (x, s)) * v (x, s))
      ((x : ℂ) * conj (uy (x, y)) * v (x, y) + (x : ℂ) * conj (u (x, y)) * vy (x, y)) y := by
  have h0 : HasDerivAt (fun _ : ℝ => (x : ℂ)) 0 y := hasDerivAt_const y (x : ℂ)
  have h1 : HasDerivAt (fun s => conj (u (x, s))) (conj (uy (x, y))) y :=
    hasDerivAt_conj (hu.dy x y)
  have h2 : HasDerivAt (fun s => v (x, s)) (vy (x, y)) y := hv.dy x y
  refine ((h0.mul h1).mul h2).congr_deriv ?_
  simp only [Pi.mul_apply]
  ring

private lemma integral_Icc_deriv {a b : ℝ} (hab : a ≤ b) {u u' : ℝ → ℂ}
    (hu' : Continuous u') (hderiv : ∀ x, HasDerivAt u (u' x) x) :
    ∫ x, u' x ∂(volume.restrict (Set.Icc a b)) = u b - u a := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hderiv x) (hu'.intervalIntegrable a b)

private lemma integral_rect_deriv_x {a b c d : ℝ} (hab : a ≤ b)
    {U Ux : ℝ × ℝ → ℂ} (hU : Continuous U) (hUx : Continuous Ux)
    (hdx : ∀ x y, HasDerivAt (fun s => U (s, y)) (Ux (x, y)) x) :
    ∫ p, Ux p ∂((volume.restrict (Set.Icc a b)).prod (volume.restrict (Set.Icc c d))) =
      (∫ y, U (b, y) ∂(volume.restrict (Set.Icc c d))) -
      (∫ y, U (a, y) ∂(volume.restrict (Set.Icc c d))) := by
  rw [MeasureTheory.integral_prod_symm Ux (integrable_rect hUx)]
  have h1 :
      (∫ y, ∫ x, Ux (x, y) ∂(volume.restrict (Set.Icc a b)) ∂(volume.restrict (Set.Icc c d))) =
      ∫ y, (U (b, y) - U (a, y)) ∂(volume.restrict (Set.Icc c d)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    exact integral_Icc_deriv hab (continuous_slice_x hUx y) (fun x => hdx x y)
  rw [h1]
  exact integral_sub (integrable_Icc (continuous_slice_y hU b))
    (integrable_Icc (continuous_slice_y hU a))

private lemma integral_rect_deriv_y {a b c d : ℝ} (hcd : c ≤ d)
    {U Uy : ℝ × ℝ → ℂ} (hU : Continuous U) (hUy : Continuous Uy)
    (hdy : ∀ x y, HasDerivAt (fun s => U (x, s)) (Uy (x, y)) y) :
    ∫ p, Uy p ∂((volume.restrict (Set.Icc a b)).prod (volume.restrict (Set.Icc c d))) =
      (∫ x, U (x, d) ∂(volume.restrict (Set.Icc a b))) -
      (∫ x, U (x, c) ∂(volume.restrict (Set.Icc a b))) := by
  rw [MeasureTheory.integral_prod Uy (integrable_rect hUy)]
  have h1 :
      (∫ x, ∫ y, Uy (x, y) ∂(volume.restrict (Set.Icc c d)) ∂(volume.restrict (Set.Icc a b))) =
      ∫ x, (U (x, d) - U (x, c)) ∂(volume.restrict (Set.Icc a b)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    exact integral_Icc_deriv hcd (continuous_slice_y hUy x) (fun y => hdy x y)
  rw [h1]
  exact integral_sub (integrable_Icc (continuous_slice_x hU d))
    (integrable_Icc (continuous_slice_x hU c))

private lemma integral_rect_mul_x {a b c d : ℝ} (hab : a ≤ b)
    {u ux uy v vx vy : ℝ × ℝ → ℂ} (hu : Smooth u ux uy) (hv : Smooth v vx vy) :
    ∫ p, (conj (u p) * v p + (p.1 : ℂ) * conj (ux p) * v p +
        (p.1 : ℂ) * conj (u p) * vx p)
        ∂((volume.restrict (Set.Icc a b)).prod (volume.restrict (Set.Icc c d))) =
      (∫ y, (b : ℂ) * conj (u (b, y)) * v (b, y) ∂(volume.restrict (Set.Icc c d))) -
      (∫ y, (a : ℂ) * conj (u (a, y)) * v (a, y) ∂(volume.restrict (Set.Icc c d))) := by
  have hx : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ)) :=
    Complex.continuous_ofReal.comp continuous_fst
  have hU : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) * conj (u p) * v p) :=
    (hx.mul (continuous_conj_comp hu.cf)).mul hv.cf
  have hUx : Continuous (fun p : ℝ × ℝ =>
      conj (u p) * v p + (p.1 : ℂ) * conj (ux p) * v p + (p.1 : ℂ) * conj (u p) * vx p) :=
    (((continuous_conj_comp hu.cf).mul hv.cf).add
      ((hx.mul (continuous_conj_comp hu.cx)).mul hv.cf)).add
      ((hx.mul (continuous_conj_comp hu.cf)).mul hv.cx)
  exact integral_rect_deriv_x hab hU hUx (hasDerivAt_x_mul hu hv)

private lemma integral_rect_mul_y {a b c d : ℝ} (hcd : c ≤ d)
    {u ux uy v vx vy : ℝ × ℝ → ℂ} (hu : Smooth u ux uy) (hv : Smooth v vx vy) :
    ∫ p, ((p.1 : ℂ) * conj (uy p) * v p + (p.1 : ℂ) * conj (u p) * vy p)
        ∂((volume.restrict (Set.Icc a b)).prod (volume.restrict (Set.Icc c d))) =
      (∫ x, (x : ℂ) * conj (u (x, d)) * v (x, d) ∂(volume.restrict (Set.Icc a b))) -
      (∫ x, (x : ℂ) * conj (u (x, c)) * v (x, c) ∂(volume.restrict (Set.Icc a b))) := by
  have hx : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ)) :=
    Complex.continuous_ofReal.comp continuous_fst
  have hU : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) * conj (u p) * v p) :=
    (hx.mul (continuous_conj_comp hu.cf)).mul hv.cf
  have hUy : Continuous (fun p : ℝ × ℝ =>
      (p.1 : ℂ) * conj (uy p) * v p + (p.1 : ℂ) * conj (u p) * vy p) :=
    ((hx.mul (continuous_conj_comp hu.cy)).mul hv.cf).add
      ((hx.mul (continuous_conj_comp hu.cf)).mul hv.cy)
  exact integral_rect_deriv_y hcd hU hUy (hasDerivAt_y_mul hu hv)

theorem sum_green (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) (k : ℂ) (hk : conj k = -k)
    (f fx fy : Fin 3 → ℝ × ℝ → ℂ) (hf : ∀ i, Smooth (f i) (fx i) (fy i))
    (hdiv : ∀ p : ℝ × ℝ, p.1 ∈ Set.Icc a b → p.2 ∈ Set.Icc c d →
      f 0 p + (p.1 : ℂ) * fx 0 p + k * f 1 p + (p.1 : ℂ) * fy 2 p = 0)
    (A Ax Ay C Cx Cy : Fin 3 → ℝ × ℝ → ℂ) (hA : ∀ i, Smooth (A i) (Ax i) (Ay i))
    (hC : ∀ i, Smooth (C i) (Cx i) (Cy i))
    (B : Fin 3 → ℝ × ℝ → ℂ) (hB : ∀ i, Continuous (B i))
    (g gx gy : ℝ × ℝ → ℂ) (hg : Smooth g gx gy) :
    (∫ p, ∑ i : Fin 3, conj (f i p) *
        (-(A i p + (p.1 : ℂ) * Ax i p)
          - (![k * B 0 p - B 1 p, k * B 1 p + B 0 p, k * B 2 p] i)
          - (p.1 : ℂ) * Cy i p
          + (![(p.1 : ℂ) * gx p, k * g p, (p.1 : ℂ) * gy p] i))
        ∂((volume.restrict (Set.Icc a b)).prod (volume.restrict (Set.Icc c d)))) =
    (∫ p, ∑ i : Fin 3,
        ((p.1 : ℂ) * conj (fx i p) * A i p
          + conj (![k * f 0 p - f 1 p, k * f 1 p + f 0 p, k * f 2 p] i) * B i p
          + (p.1 : ℂ) * conj (fy i p) * C i p)
        ∂((volume.restrict (Set.Icc a b)).prod (volume.restrict (Set.Icc c d))))
    - (∫ y, ∑ i : Fin 3, (b : ℂ) * conj (f i (b, y)) * A i (b, y) ∂(volume.restrict (Set.Icc c d)))
    + (∫ y, ∑ i : Fin 3, (a : ℂ) * conj (f i (a, y)) * A i (a, y) ∂(volume.restrict (Set.Icc c d)))
    - (∫ x, ∑ i : Fin 3, (x : ℂ) * conj (f i (x, d)) * C i (x, d) ∂(volume.restrict (Set.Icc a b)))
    + (∫ x, ∑ i : Fin 3, (x : ℂ) * conj (f i (x, c)) * C i (x, c) ∂(volume.restrict (Set.Icc a b)))
    + (∫ y, (b : ℂ) * conj (f 0 (b, y)) * g (b, y) ∂(volume.restrict (Set.Icc c d)))
    - (∫ y, (a : ℂ) * conj (f 0 (a, y)) * g (a, y) ∂(volume.restrict (Set.Icc c d)))
    + (∫ x, (x : ℂ) * conj (f 2 (x, d)) * g (x, d) ∂(volume.restrict (Set.Icc a b)))
    - (∫ x, (x : ℂ) * conj (f 2 (x, c)) * g (x, c) ∂(volume.restrict (Set.Icc a b))) := by
  let μx : Measure ℝ := volume.restrict (Set.Icc a b)
  let μy : Measure ℝ := volume.restrict (Set.Icc c d)
  let μ : Measure (ℝ × ℝ) := μx.prod μy
  let L : ℝ × ℝ → ℂ := fun p => ∑ i : Fin 3, conj (f i p) *
    (-(A i p + (p.1 : ℂ) * Ax i p)
      - (![k * B 0 p - B 1 p, k * B 1 p + B 0 p, k * B 2 p] i)
      - (p.1 : ℂ) * Cy i p
      + (![(p.1 : ℂ) * gx p, k * g p, (p.1 : ℂ) * gy p] i))
  let R : ℝ × ℝ → ℂ := fun p => ∑ i : Fin 3,
    ((p.1 : ℂ) * conj (fx i p) * A i p
      + conj (![k * f 0 p - f 1 p, k * f 1 p + f 0 p, k * f 2 p] i) * B i p
      + (p.1 : ℂ) * conj (fy i p) * C i p)
  let D1 : ℝ × ℝ → ℂ := fun p => ∑ i : Fin 3,
    (conj (f i p) * A i p + (p.1 : ℂ) * conj (fx i p) * A i p +
      (p.1 : ℂ) * conj (f i p) * Ax i p)
  let D2 : ℝ × ℝ → ℂ := fun p => ∑ i : Fin 3,
    ((p.1 : ℂ) * conj (fy i p) * C i p + (p.1 : ℂ) * conj (f i p) * Cy i p)
  let D3 : ℝ × ℝ → ℂ := fun p =>
    conj (f 0 p) * g p + (p.1 : ℂ) * conj (fx 0 p) * g p + (p.1 : ℂ) * conj (f 0 p) * gx p
  let D4 : ℝ × ℝ → ℂ := fun p =>
    (p.1 : ℂ) * conj (fy 2 p) * g p + (p.1 : ℂ) * conj (f 2 p) * gy p
  have hx_cont : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ)) :=
    Complex.continuous_ofReal.comp continuous_fst
  have hBvec : ∀ i : Fin 3,
      Continuous (fun p => ![k * f 0 p - f 1 p, k * f 1 p + f 0 p, k * f 2 p] i) := by
    intro i
    fin_cases i
    · change Continuous (fun p => k * f 0 p - f 1 p)
      exact (continuous_const.mul (hf 0).cf).sub (hf 1).cf
    · change Continuous (fun p => k * f 1 p + f 0 p)
      exact (continuous_const.mul (hf 1).cf).add (hf 0).cf
    · change Continuous (fun p => k * f 2 p)
      exact continuous_const.mul (hf 2).cf
  have hR_int : Integrable R μ := by
    refine integrable_rect (continuous_finset_sum Finset.univ fun i _ => ?_)
    exact (((hx_cont.mul (continuous_conj_comp (hf i).cx)).mul (hA i).cf).add
      ((continuous_conj_comp (hBvec i)).mul (hB i))).add
      ((hx_cont.mul (continuous_conj_comp (hf i).cy)).mul (hC i).cf)
  have hD1i_cont : ∀ i : Fin 3, Continuous (fun p =>
      conj (f i p) * A i p + (p.1 : ℂ) * conj (fx i p) * A i p +
      (p.1 : ℂ) * conj (f i p) * Ax i p) := fun i =>
    (((continuous_conj_comp (hf i).cf).mul (hA i).cf).add
      ((hx_cont.mul (continuous_conj_comp (hf i).cx)).mul (hA i).cf)).add
      ((hx_cont.mul (continuous_conj_comp (hf i).cf)).mul (hA i).cx)
  have hD2i_cont : ∀ i : Fin 3, Continuous (fun p =>
      (p.1 : ℂ) * conj (fy i p) * C i p + (p.1 : ℂ) * conj (f i p) * Cy i p) := fun i =>
    ((hx_cont.mul (continuous_conj_comp (hf i).cy)).mul (hC i).cf).add
      ((hx_cont.mul (continuous_conj_comp (hf i).cf)).mul (hC i).cy)
  have hD1_int : Integrable D1 μ :=
    integrable_rect (continuous_finset_sum Finset.univ fun i _ => hD1i_cont i)
  have hD2_int : Integrable D2 μ :=
    integrable_rect (continuous_finset_sum Finset.univ fun i _ => hD2i_cont i)
  have hD3_int : Integrable D3 μ :=
    integrable_rect ((((continuous_conj_comp (hf 0).cf).mul hg.cf).add
      ((hx_cont.mul (continuous_conj_comp (hf 0).cx)).mul hg.cf)).add
      ((hx_cont.mul (continuous_conj_comp (hf 0).cf)).mul hg.cx))
  have hD4_int : Integrable D4 μ :=
    integrable_rect (((hx_cont.mul (continuous_conj_comp (hf 2).cy)).mul hg.cf).add
      ((hx_cont.mul (continuous_conj_comp (hf 2).cf)).mul hg.cy))
  have hpt : ∀ p : ℝ × ℝ, p.1 ∈ Set.Icc a b → p.2 ∈ Set.Icc c d →
      L p = R p - D1 p - D2 p + D3 p + D4 p := by
    intro p hx hy
    have hdiv_conj : conj (f 0 p + (p.1 : ℂ) * fx 0 p + k * f 1 p + (p.1 : ℂ) * fy 2 p) = conj 0 :=
      congrArg (starRingEnd ℂ) (hdiv p hx hy)
    simp only [map_add, map_mul, map_zero, Complex.conj_ofReal, hk] at hdiv_conj
    simp only [L, R, D1, D2, D3, D4, Fin.sum_univ_three, vec3_zero, vec3_one, vec3_two,
      map_sub, map_add, map_mul, hk]
    linear_combination -g p * hdiv_conj
  have hae : L =ᵐ[μ] fun p => R p - D1 p - D2 p + D3 p + D4 p := by
    have hmem : ∀ᵐ p ∂μ, p ∈ Set.Icc a b ×ˢ Set.Icc c d := by
      dsimp only [μ, μx, μy]
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
    filter_upwards [hmem] with p hp
    exact hpt p hp.1 hp.2
  have h1_int : Integrable (fun p => R p - D1 p) μ := hR_int.sub hD1_int
  have h2_int : Integrable (fun p => R p - D1 p - D2 p) μ := h1_int.sub hD2_int
  have h3_int : Integrable (fun p => R p - D1 p - D2 p + D3 p) μ := h2_int.add hD3_int
  have hsplit :
      ∫ p, (R p - D1 p - D2 p + D3 p + D4 p) ∂μ =
        (∫ p, R p ∂μ) - (∫ p, D1 p ∂μ) - (∫ p, D2 p ∂μ) +
        (∫ p, D3 p ∂μ) + (∫ p, D4 p ∂μ) := by
    rw [integral_add h3_int hD4_int, integral_add h2_int hD3_int,
        integral_sub h1_int hD2_int, integral_sub hR_int hD1_int]
  have hU1 :
      ∫ p, D1 p ∂μ =
        (∫ y, ∑ i : Fin 3, (b : ℂ) * conj (f i (b, y)) * A i (b, y) ∂μy) -
        (∫ y, ∑ i : Fin 3, (a : ℂ) * conj (f i (a, y)) * A i (a, y) ∂μy) := by
    have hbi : ∀ i : Fin 3, Integrable (fun y =>
        (b : ℂ) * conj (f i (b, y)) * A i (b, y)) μy := fun i =>
      integrable_Icc ((continuous_const.mul
        (continuous_conj_comp (continuous_slice_y (hf i).cf b))).mul
        (continuous_slice_y (hA i).cf b))
    have hai : ∀ i : Fin 3, Integrable (fun y =>
        (a : ℂ) * conj (f i (a, y)) * A i (a, y)) μy := fun i =>
      integrable_Icc ((continuous_const.mul
        (continuous_conj_comp (continuous_slice_y (hf i).cf a))).mul
        (continuous_slice_y (hA i).cf a))
    dsimp only [D1]
    rw [integral_finset_sum Finset.univ (fun i _ => integrable_rect (hD1i_cont i)),
        integral_finset_sum Finset.univ (fun i _ => hbi i),
        integral_finset_sum Finset.univ (fun i _ => hai i),
        ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => integral_rect_mul_x hab (hf i) (hA i)
  have hU2 :
      ∫ p, D2 p ∂μ =
        (∫ x, ∑ i : Fin 3, (x : ℂ) * conj (f i (x, d)) * C i (x, d) ∂μx) -
        (∫ x, ∑ i : Fin 3, (x : ℂ) * conj (f i (x, c)) * C i (x, c) ∂μx) := by
    have hdi : ∀ i : Fin 3, Integrable (fun x : ℝ =>
        (x : ℂ) * conj (f i (x, d)) * C i (x, d)) μx := fun i =>
      integrable_Icc ((Complex.continuous_ofReal.mul
        (continuous_conj_comp (continuous_slice_x (hf i).cf d))).mul
        (continuous_slice_x (hC i).cf d))
    have hci : ∀ i : Fin 3, Integrable (fun x : ℝ =>
        (x : ℂ) * conj (f i (x, c)) * C i (x, c)) μx := fun i =>
      integrable_Icc ((Complex.continuous_ofReal.mul
        (continuous_conj_comp (continuous_slice_x (hf i).cf c))).mul
        (continuous_slice_x (hC i).cf c))
    dsimp only [D2]
    rw [integral_finset_sum Finset.univ (fun i _ => integrable_rect (hD2i_cont i)),
        integral_finset_sum Finset.univ (fun i _ => hdi i),
        integral_finset_sum Finset.univ (fun i _ => hci i),
        ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => integral_rect_mul_y hcd (hf i) (hC i)
  have hU3 :
      ∫ p, D3 p ∂μ =
        (∫ y, (b : ℂ) * conj (f 0 (b, y)) * g (b, y) ∂μy) -
        (∫ y, (a : ℂ) * conj (f 0 (a, y)) * g (a, y) ∂μy) :=
    integral_rect_mul_x hab (hf 0) hg
  have hU4 :
      ∫ p, D4 p ∂μ =
        (∫ x, (x : ℂ) * conj (f 2 (x, d)) * g (x, d) ∂μx) -
        (∫ x, (x : ℂ) * conj (f 2 (x, c)) * g (x, c) ∂μx) :=
    integral_rect_mul_y hcd (hf 2) hg
  change ∫ p, L p ∂μ =
    (∫ p, R p ∂μ)
    - (∫ y, ∑ i : Fin 3, (b : ℂ) * conj (f i (b, y)) * A i (b, y) ∂μy)
    + (∫ y, ∑ i : Fin 3, (a : ℂ) * conj (f i (a, y)) * A i (a, y) ∂μy)
    - (∫ x, ∑ i : Fin 3, (x : ℂ) * conj (f i (x, d)) * C i (x, d) ∂μx)
    + (∫ x, ∑ i : Fin 3, (x : ℂ) * conj (f i (x, c)) * C i (x, c) ∂μx)
    + (∫ y, (b : ℂ) * conj (f 0 (b, y)) * g (b, y) ∂μy)
    - (∫ y, (a : ℂ) * conj (f 0 (a, y)) * g (a, y) ∂μy)
    + (∫ x, (x : ℂ) * conj (f 2 (x, d)) * g (x, d) ∂μx)
    - (∫ x, (x : ℂ) * conj (f 2 (x, c)) * g (x, c) ∂μx)
  rw [integral_congr_ae hae, hsplit, hU1, hU2, hU3, hU4]
  ring

end RectGreen
