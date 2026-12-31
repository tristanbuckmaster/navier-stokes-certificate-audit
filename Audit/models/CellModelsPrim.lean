import Audit.models.CellModelsPrimMath

/-!
# `models/cell_models.py`, `_primitive_bounds`: the theorem

`_primitive_bounds.contract` proves `_primitive_bounds.Contract` (`CellModelsEncloseStmt.lean`): a row of 11
numbers is all `+∞`, or the 11 functions are analytic near the closed ellipse and within the numbers on it.

The steps: the tables cover the boundary, or all of the ellipse, with discs (`Covered`); the lower half follows by
complex conjugation; the maximum principle carries the bounds from the boundary inside. For a piece at the origin
with the first variable on the ellipse it is used twice, first in the second variable, then in the first.

`_primitive_bounds.exists_result`: a result exists. An example of the hypotheses of the statement (before the test
"no event") stands at the end of `CellModelsEnclose.lean`.
-/

open NSOrbit NSOrbit.KitFloat Common Complex
open holds.covers (pieces.Row)
open scoped ComplexConjugate Topology

namespace models.cell_models

namespace prim

/-! ### The maximum principle on the ellipse -/

lemma bernsteinA_pos {κ : ℝ} (h : 1 < κ) : 1 ≤ bernsteinA κ := by
  have h0 : 0 < κ := by linarith
  have h2 : 0 ≤ κ⁻¹ := (inv_pos.2 h0).le
  have e : κ⁻¹ * (κ - 1) ^ 2 = κ - 2 + κ⁻¹ := by
    field_simp
    try ring
  have := mul_nonneg h2 (sq_nonneg (κ - 1))
  unfold bernsteinA
  linarith

lemma bernsteinB_pos {κ : ℝ} (h : 1 < κ) : 0 < bernsteinB κ := by
  have h1 : κ⁻¹ < 1 := inv_lt_one_of_one_lt₀ h
  unfold bernsteinB
  linarith

/-- A real part that is bounded on the ellipse is bounded inside it. -/
lemma re_max {κ : ℝ} (hκ : 1 < κ) {g : ℂ → ℂ} {U : Set ℂ} (sub : bernsteinRegion κ ⊆ U)
    (hg : DifferentiableOn ℂ g U) {B : ℝ} (bd : ∀ σ ∈ bernsteinEllipse κ, (g σ).re ≤ B) :
    ∀ σ ∈ bernsteinRegion κ, (g σ).re ≤ B := by
  have a0 : 0 < bernsteinA κ := lt_of_lt_of_le one_pos (bernsteinA_pos hκ)
  have b0 := bernsteinB_pos hκ
  set a := bernsteinA κ with ha
  set b := bernsteinB κ with hb
  have cF : Continuous fun z : ℂ => (z.re / a) ^ 2 + (z.im / b) ^ 2 :=
    ((Complex.continuous_re.div_const a).pow 2).add ((Complex.continuous_im.div_const b).pow 2)
  have eR : bernsteinRegion κ = {z : ℂ | (z.re / a) ^ 2 + (z.im / b) ^ 2 ≤ 1} := rfl
  have conv : Convex ℝ (bernsteinRegion κ) := by
    rw [eR]
    intro x hx y hy s t hs ht hst
    have sqc : ∀ p q : ℝ, (s * p + t * q) ^ 2 ≤ s * p ^ 2 + t * q ^ 2 := by
      intro p q
      have e : s * p ^ 2 + t * q ^ 2 - (s * p + t * q) ^ 2 = s * t * (p - q) ^ 2 := by
        have : t = 1 - s := by linarith
        rw [this]; ring
      have := mul_nonneg (mul_nonneg hs ht) (sq_nonneg (p - q))
      linarith
    change (x.re / a) ^ 2 + (x.im / b) ^ 2 ≤ 1 at hx
    change (y.re / a) ^ 2 + (y.im / b) ^ 2 ≤ 1 at hy
    change ((s • x + t • y).re / a) ^ 2 + ((s • x + t • y).im / b) ^ 2 ≤ 1
    have er : (s • x + t • y).re / a = s * (x.re / a) + t * (y.re / a) := by
      rw [Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]; ring
    have ei : (s • x + t • y).im / b = s * (x.im / b) + t * (y.im / b) := by
      rw [Complex.add_im, Complex.smul_im, Complex.smul_im, smul_eq_mul, smul_eq_mul]; ring
    rw [er, ei]
    have h1 := sqc (x.re / a) (y.re / a)
    have h2 := sqc (x.im / b) (y.im / b)
    have h3 := mul_le_mul_of_nonneg_left hx hs
    have h4 := mul_le_mul_of_nonneg_left hy ht
    linarith
  have openpart : {z : ℂ | (z.re / a) ^ 2 + (z.im / b) ^ 2 < 1} ⊆ interior (bernsteinRegion κ) :=
    interior_maximal (fun z (hz : (z.re / a) ^ 2 + (z.im / b) ^ 2 < 1) =>
      (le_of_lt hz : (z.re / a) ^ 2 + (z.im / b) ^ 2 ≤ 1)) (isOpen_lt cF continuous_const)
  have ne : (interior (bernsteinRegion κ)).Nonempty :=
    ⟨0, openpart (show ((0 : ℂ).re / a) ^ 2 + ((0 : ℂ).im / b) ^ 2 < 1 by simp)⟩
  have closed : IsClosed (bernsteinRegion κ) := isClosed_le cF continuous_const
  have cl : closure (interior (bernsteinRegion κ)) = bernsteinRegion κ := by
    rw [conv.closure_interior_eq_closure_of_nonempty_interior ne, closed.closure_eq]
  have bdd : Bornology.IsBounded (interior (bernsteinRegion κ)) := by
    refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := a + b)).subset
      (interior_subset.trans fun z hz => ?_)
    change (z.re / a) ^ 2 + (z.im / b) ^ 2 ≤ 1 at hz
    have h1 : |z.re / a| ≤ 1 := by
      refine abs_le_of_sq_le_sq ?_ zero_le_one
      have := sq_nonneg (z.im / b)
      linarith
    have h2 : |z.im / b| ≤ 1 := by
      refine abs_le_of_sq_le_sq ?_ zero_le_one
      have := sq_nonneg (z.re / a)
      linarith
    rw [abs_div, abs_of_pos a0, div_le_one a0] at h1
    rw [abs_div, abs_of_pos b0, div_le_one b0] at h2
    rw [mem_closedBall_zero_iff]
    exact (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add h1 h2)
  have dc : DiffContOnCl ℂ (fun z => Complex.exp (g z)) (interior (bernsteinRegion κ)) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [cl]
    exact (hg.mono sub).cexp
  intro σ hσ
  have main := Complex.norm_le_of_forall_mem_frontier_norm_le bdd dc (C := Real.exp B) (fun z hz => by
    have h1 := frontier_interior_subset hz
    have h2 : (z.re / a) ^ 2 + (z.im / b) ^ 2 = 1 := frontier_le_subset_eq cF continuous_const h1
    rw [Complex.norm_exp, Real.exp_le_exp]
    exact bd z h2) (z := σ) (by rw [cl]; exact hσ)
  rwa [Complex.norm_exp, Real.exp_le_exp] at main

lemma exists_unit (z : ℂ) : ∃ c : ℂ, ‖c‖ ≤ 1 ∧ (c * z).re = ‖z‖ := by
  by_cases h : z = 0
  · exact ⟨0, by simp, by simp [h]⟩
  have n : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 h
  refine ⟨conj z / (‖z‖ : ℂ), ?_, ?_⟩
  · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self n]
  · have e : conj z / (‖z‖ : ℂ) * z = ((‖z‖ : ℝ) : ℂ) := by
      rw [div_mul_eq_mul_div, Complex.conj_mul', sq, mul_div_assoc, div_self (Complex.ofReal_ne_zero.2 n), mul_one]
    rw [e, Complex.ofReal_re]

lemma unit_le {c : ℂ} (h : ‖c‖ ≤ 1) (w : ℂ) : (c * w).re ≤ ‖w‖ := by
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) h

section

variable {κ : ℝ} {g : ℂ → ℂ} {U : Set ℂ}

lemma norm_max (hκ : 1 < κ) (sub : bernsteinRegion κ ⊆ U) (hg : DifferentiableOn ℂ g U) {N : ℝ}
    (bd : ∀ σ ∈ bernsteinEllipse κ, ‖g σ‖ ≤ N) : ∀ σ ∈ bernsteinRegion κ, ‖g σ‖ ≤ N := by
  intro σ0 h0
  obtain ⟨c, c1, e⟩ := exists_unit (g σ0)
  have := re_max hκ sub (hg.const_mul c) (B := N) (fun σ h => (unit_le c1 _).trans (bd σ h)) σ0 h0
  rwa [e] at this

lemma halfAxes_le_iff (x : ℂ) {N : ℝ} (N1 : 1 ≤ N) :
    halfAxes x ≤ N ↔ (‖x - 1‖ + ‖x + 1‖) / 2 ≤ (N + N⁻¹) / 2 := by
  unfold halfAxes
  set h := (‖x - 1‖ + ‖x + 1‖) / 2 with hh
  have h1 : 1 ≤ h := by
    have := norm_sub_le (x + 1) (x - 1)
    have e : x + 1 - (x - 1) = 2 := by ring
    rw [e] at this
    norm_num at this
    rw [hh]
    linarith
  have N0 : 0 < N := by linarith
  have NN : N * N⁻¹ = 1 := mul_inv_cancel₀ N0.ne'
  have Ni : N⁻¹ ≤ 1 := inv_le_one_of_one_le₀ N1
  have hsq : 0 ≤ h ^ 2 - 1 := by nlinarith
  have s0 := Real.sqrt_nonneg (h ^ 2 - 1)
  have s2 := Real.sq_sqrt hsq
  set s := Real.sqrt (h ^ 2 - 1) with hs
  constructor
  · intro H
    set q := h + s with hq
    have q1 : 1 ≤ q := by linarith
    have key : 2 * q * h = q ^ 2 + 1 := by
      rw [hq]; linear_combination (-1 : ℝ) * s2
    have p : 0 ≤ (N - q) * (N * q - 1) := by
      refine mul_nonneg (by linarith) ?_
      have := mul_le_mul N1 q1 zero_le_one N0.le
      linarith
    have m : h * (2 * N) * q ≤ (N ^ 2 + 1) * q := by
      have e : h * (2 * N) * q = N * (2 * q * h) := by ring
      rw [e, key]
      nlinarith
    have m' := le_of_mul_le_mul_right m (by linarith : (0 : ℝ) < q)
    have e : (N + N⁻¹) / 2 = (N ^ 2 + 1) / (2 * N) := by
      field_simp
      try ring
    rw [e, le_div_iff₀ (by linarith)]
    exact m'
  · intro H
    have d0 : 0 ≤ (N - N⁻¹) / 2 := by linarith
    have sle : s ≤ (N - N⁻¹) / 2 := by
      rw [hs, Real.sqrt_le_iff]
      refine ⟨d0, ?_⟩
      have h2 : h ^ 2 ≤ ((N + N⁻¹) / 2) ^ 2 := pow_le_pow_left₀ (by linarith) H 2
      have e : ((N + N⁻¹) / 2) ^ 2 - ((N - N⁻¹) / 2) ^ 2 = N * N⁻¹ := by ring
      rw [NN] at e
      linarith
    linarith

lemma halfAxes_max (hκ : 1 < κ) (sub : bernsteinRegion κ ⊆ U) (hg : DifferentiableOn ℂ g U) {N : ℝ} (N1 : 1 ≤ N)
    (bd : ∀ σ ∈ bernsteinEllipse κ, halfAxes (g σ) ≤ N) : ∀ σ ∈ bernsteinRegion κ, halfAxes (g σ) ≤ N := by
  intro σ0 h0
  rw [halfAxes_le_iff _ N1]
  obtain ⟨c1, n1, e1⟩ := exists_unit (g σ0 - 1)
  obtain ⟨c2, n2, e2⟩ := exists_unit (g σ0 + 1)
  have main := re_max hκ sub (g := fun σ => c1 * (g σ - 1) + c2 * (g σ + 1))
    (((hg.sub_const 1).const_mul c1).add ((hg.add_const 1).const_mul c2)) (B := N + N⁻¹) (fun σ h => by
      have := (halfAxes_le_iff _ N1).1 (bd σ h)
      rw [Complex.add_re]
      linarith [unit_le n1 (g σ - 1), unit_le n2 (g σ + 1)]) σ0 h0
  rw [Complex.add_re, e1, e2] at main
  linarith

lemma arg_max (hκ : 1 < κ) (sub : bernsteinRegion κ ⊆ U) (hg : DifferentiableOn ℂ g U)
    (pos : ∀ σ ∈ U, 0 < (g σ).re) {N : ℝ} (bd : ∀ σ ∈ bernsteinEllipse κ, |(g σ).arg| / 2 ≤ N) :
    ∀ σ ∈ bernsteinRegion κ, |(g σ).arg| / 2 ≤ N := by
  have lg : DifferentiableOn ℂ (fun σ => Complex.log (g σ)) U :=
    hg.clog fun σ h => Complex.mem_slitPlane_iff.2 (Or.inl (pos σ h))
  have e1 : ∀ z : ℂ, (-Complex.I * Complex.log z).re = z.arg := fun z => by
    simp [Complex.mul_re, Complex.log_im]
  have e2 : ∀ z : ℂ, (Complex.I * Complex.log z).re = -z.arg := fun z => by
    simp [Complex.mul_re, Complex.log_im]
  intro σ0 h0
  have up := re_max hκ sub (lg.const_mul (-Complex.I)) (B := 2 * N) (fun σ h => by
    rw [e1]
    have := (le_abs_self (g σ).arg)
    linarith [bd σ h]) σ0 h0
  have low := re_max hκ sub (lg.const_mul Complex.I) (B := 2 * N) (fun σ h => by
    rw [e2]
    have := (neg_le_abs (g σ).arg)
    linarith [bd σ h]) σ0 h0
  rw [e1] at up
  rw [e2] at low
  have : |(g σ0).arg| ≤ 2 * N := abs_le.2 ⟨by linarith, up⟩
  linarith

end

/-! ### Conjugation and the sets -/

lemma conj_region {κ : ℝ} : ∀ z ∈ bernsteinRegion κ, conj z ∈ bernsteinRegion κ := by
  intro z h
  change ((conj z).re / bernsteinA κ) ^ 2 + ((conj z).im / bernsteinB κ) ^ 2 ≤ 1
  rw [Complex.conj_re, Complex.conj_im, neg_div, neg_sq]
  exact h

lemma conj_ellipse {κ : ℝ} : ∀ z ∈ bernsteinEllipse κ, conj z ∈ bernsteinEllipse κ := by
  intro z h
  change ((conj z).re / bernsteinA κ) ^ 2 + ((conj z).im / bernsteinB κ) ^ 2 = 1
  rw [Complex.conj_re, Complex.conj_im, neg_div, neg_sq]
  exact h

lemma conj_segment : ∀ z ∈ segmentC, conj z ∈ segmentC := by
  intro z h
  rw [Complex.conj_eq_iff_im.2 h.1]
  exact h

lemma ellipse_region {κ : ℝ} : bernsteinEllipse κ ⊆ bernsteinRegion κ := fun _ h => le_of_eq h

lemma segment_region {κ : ℝ} (hκ : 1 < κ) : segmentC ⊆ bernsteinRegion κ := by
  intro z h
  have a1 := bernsteinA_pos hκ
  change (z.re / bernsteinA κ) ^ 2 + (z.im / bernsteinB κ) ^ 2 ≤ 1
  rw [h.1, zero_div, zero_pow two_ne_zero, add_zero, sq_le_one_iff_abs_le_one, abs_div,
    abs_of_pos (lt_of_lt_of_le one_pos a1), div_le_one (lt_of_lt_of_le one_pos a1)]
  exact h.2.trans a1

lemma halfAxes_conj (x : ℂ) : halfAxes (conj x) = halfAxes x := by
  have e1 : ‖conj x - 1‖ = ‖x - 1‖ := by rw [← Complex.norm_conj (x - 1), map_sub, map_one]
  have e2 : ‖conj x + 1‖ = ‖x + 1‖ := by rw [← Complex.norm_conj (x + 1), map_add, map_one]
  unfold halfAxes
  rw [e1, e2]

/-- A property that is stable under conjugation and holds on all table discs holds on the two sets. -/
lemma covered_all {a : Fin 2} {n : ℕ} {T : Fin n → TableEntry} {S O : Set ℂ} (cov : Covered a T S O)
    (cS : ∀ σ ∈ S, conj σ ∈ S) (cO : ∀ o ∈ O, conj o ∈ O) (P : ℂ → ℂ → Prop)
    (Pc : ∀ x y, P (conj x) (conj y) → P x y)
    (ent : ∀ k, ∀ x y : ℂ, ‖x - ComplexF.val (T k).c1‖ ≤ (T k).r1.val →
      ‖y - ComplexF.val (T k).c2‖ ≤ (T k).r2.val → P x y) :
    ∀ σ ∈ S, ∀ o ∈ O, P (at_var a σ o).1 (at_var a σ o).2 := by
  intro σ hσ o ho
  by_cases h : 0 ≤ σ.im
  · obtain ⟨k, h1, h2⟩ := cov σ hσ h o ho
    exact ent k _ _ h1 h2
  · obtain ⟨k, h1, h2⟩ := cov (conj σ) (cS σ hσ) (by rw [Complex.conj_im]; linarith) (conj o) (cO o ho)
    refine Pc _ _ ?_
    have e : at_var a (conj σ) (conj o) = (conj (at_var a σ o).1, conj (at_var a σ o).2) := by
      unfold at_var
      split_ifs <;> rfl
    rw [e] at h1 h2
    exact ent k _ _ h1 h2

lemma PBound_mono {f : Fin 11 → ℂ} {W : ℂ} {starts : Prop} {N N' : Fin 11 → Float64Val}
    (le : ∀ i, ¬(starts ∧ i = 7) → (N i).val ≤ (N' i).val) (h : PBound f W starts N) : PBound f W starts N' := by
  refine ⟨fun k hk => (h.1 k hk).trans (le k fun c => ?_), fun k k4 k10 k7 => (h.2.1 k k4 k10 k7).trans (le k k7),
    h.2.2.trans (le 10 fun c => absurd c.2 (by decide))⟩
  rw [c.2] at hk
  exact absurd hk (by decide)

lemma le_finite {x s : Float64Val} (nn : NonNegOrInf x) (sf : s.IsFin) (h : x.le s) : x.IsFin ∧ x.val ≤ s.val := by
  cases s with
  | finite v hv =>
    cases x with
    | finite w hw => exact ⟨trivial, h⟩
    | posInf => exact False.elim h
    | negInf => exact absurd rfl nn.1
    | nan => exact False.elim h
  | posInf => exact False.elim sf
  | negInf => exact False.elim sf
  | nan => exact False.elim sf

/-! ### The maximum principle for the 11 functions -/

section

variable {G : Mesh} {i : Fin G.nt} {j : Fin G.nx} {rc : ℝ} {box : Cells.Box} {row : pieces.Row}
  {u0 u1 : Float64Val} {starts : Prop}

lemma PCond_of_conj {x y : ℂ} (h : PCond rc G.L0 row u0 u1 starts (conj x) (conj y)) :
    PCond rc G.L0 row u0 u1 starts x y := by
  have := PCond_conj h
  rwa [Complex.conj_conj, Complex.conj_conj] at this

lemma PBound_of_conj {N : Fin 11 → Float64Val} {x y : ℂ} (h : PCond rc G.L0 row u0 u1 starts x y)
    (b : PBound (prim_exact G i j rc box row u0 u1 (conj x) (conj y)) (prim_W rc row u0 u1 (conj x) (conj y))
      starts N) :
    PBound (prim_exact G i j rc box row u0 u1 x y) (prim_W rc row u0 u1 x y) starts N := by
  refine ⟨fun k hk => ?_, fun k k4 k10 k7 => ?_, ?_⟩
  · have := b.1 k hk
    rwa [prim_exact_conj h, halfAxes_conj] at this
  · have := b.2.1 k k4 k10 k7
    rwa [prim_exact_conj h, Complex.norm_conj] at this
  · have := b.2.2
    have ne : (prim_W rc row u0 u1 x y).arg ≠ Real.pi := fun e => by
      have := (Complex.arg_eq_pi_iff.1 e).1
      have := h.2.2.2.2.2
      linarith
    rwa [prim_W_conj h, Complex.arg_conj, if_neg ne, abs_neg] at this

/-- Bounds on the ellipse in one variable give the bounds inside it. -/
lemma max_bounds (sizes : holds.covers.param_map.Sizes row u0 u1) (start2 : starts → row.kind = 2) {X Y : ℂ → ℂ}
    (hX : Differentiable ℂ X) (hY : Differentiable ℂ Y) {κ : ℝ} (hκ : 1 < κ) {N : Fin 11 → Float64Val}
    (N1 : ∀ k : Fin 11, k.val < 4 → 1 ≤ (N k).val)
    (cond : ∀ σ ∈ bernsteinRegion κ, PCond rc G.L0 row u0 u1 starts (X σ) (Y σ))
    (bd : ∀ σ ∈ bernsteinEllipse κ, PBound (prim_exact G i j rc box row u0 u1 (X σ) (Y σ))
      (prim_W rc row u0 u1 (X σ) (Y σ)) starts N) :
    ∀ σ ∈ bernsteinRegion κ, PBound (prim_exact G i j rc box row u0 u1 (X σ) (Y σ))
      (prim_W rc row u0 u1 (X σ) (Y σ)) starts N := by
  set U : Set ℂ := {τ | PCond rc G.L0 row u0 u1 starts (X τ) (Y τ)} with hU
  have sub : bernsteinRegion κ ⊆ U := cond
  have diff : ∀ k : Fin 11, ¬(starts ∧ k = 7) →
      DifferentiableOn ℂ (fun τ => prim_exact G i j rc box row u0 u1 (X τ) (Y τ) k) U := fun k k7 τ h =>
    (diff_exact sizes start2 (hX τ) (hY τ) h k k7).differentiableWithinAt
  have dW : DifferentiableOn ℂ (fun τ => prim_W rc row u0 u1 (X τ) (Y τ)) U := fun τ h =>
    (diff_W sizes (hX τ) (hY τ) h).differentiableWithinAt
  intro σ0 h0
  refine ⟨fun k hk => ?_, fun k k4 k10 k7 => ?_, ?_⟩
  · have k7 : ¬(starts ∧ k = 7) := fun h => by
      rw [h.2] at hk
      exact absurd hk (by decide)
    exact halfAxes_max hκ sub (diff k k7) (N1 k hk) (fun σ h => (bd σ h).1 k hk) σ0 h0
  · exact norm_max hκ sub (diff k k7) (fun σ h => (bd σ h).2.1 k k4 k10 k7) σ0 h0
  · exact arg_max hκ sub dW (fun σ h => h.2.2.2.2.2) (fun σ h => (bd σ h).2.2) σ0 h0

end

/-! ### One row -/

theorem row_spec (M : ArithModel) (G : Mesh) (p : Piece G) (F : G.CellFacts p.i p.j) (rc : ℝ) (box : Cells.Box)
    (c : PrimConsts) (C : ConstOk G p.i p.j rc box c) (sizes : holds.covers.param_map.Sizes p.row p.u0 p.u1)
    {a : Fin 2} {κ κP : ℝ} (hκ : 1 < κ) (hκP : 1 < κP) {n1 n0 : ℕ} (T1 : Fin n1 → TableEntry)
    (T0 : Fin n0 → TableEntry) (ok1 : ∀ k, (T1 k).Ok) (ok0 : ∀ k, (T0 k).Ok)
    (covS : p.starts ∧ a = 0 → Covered a T1 (bernsteinRegion κ) (bernsteinRegion κP) ∧
      Covered a T0 (bernsteinEllipse κ) (bernsteinEllipse κP))
    (covN : ¬(p.starts ∧ a = 0) → Covered a T1 (bernsteinRegion κ) segmentC ∧
      Covered a T0 (bernsteinEllipse κ) segmentC)
    {N : Fin 11 → Float64Val}
    (mem : (N, false) ∈ prim_row M c ((G.t_knots p.i.succ).val ≤ 1 / 2) p.row p.u0 p.u1 p.starts T1 T0) :
    PrimConclusion G rc box p a κ N := by
  have start2 : p.starts → p.row.kind = 2 := fun h => h.1
  simp only [prim_row, Prog.mem_bind, Prog.mem_pure] at mem
  obtain ⟨cov, hcov, bnd, hbnd, sup, hsup, eq⟩ := mem
  have eq' := Prod.ext_iff.1 eq
  have eN := eq'.1
  have ef := eq'.2.symm
  try dsimp only at eN
  try dsimp only at ef
  rw [decide_eq_false_iff_not, not_or, not_exists, not_exists] at ef
  have q1 : ∀ k, (cov k).2 = false := fun k => by simpa using ef.1 k
  have q0 : ∀ k, (bnd k).2 = false := fun k => by simpa using ef.2 k
  have mem1 : ∀ k, ((cov k).1, false) ∈ prim_entry M c ((G.t_knots p.i.succ).val ≤ 1 / 2) p.row p.u0 p.u1 (T1 k) := by
    intro k
    have e : ((cov k).1, false) = cov k := Prod.ext rfl (q1 k).symm
    rw [e]; exact hcov k
  have mem0 : ∀ k, ((bnd k).1, false) ∈ prim_entry M c ((G.t_knots p.i.succ).val ≤ 1 / 2) p.row p.u0 p.u1 (T0 k) := by
    intro k
    have e : ((bnd k).1, false) = bnd k := Prod.ext rfl (q0 k).symm
    rw [e]; exact hbnd k
  split_ifs at eN with fin
  swap
  · exact Or.inl fun k => by rw [eN]
  obtain ⟨fin1, finS⟩ := fin
  have es1 := fun k => entry_spec M G p.i p.j F rc box c C p.row p.u0 p.u1 sizes p.starts start2 (T1 k) (ok1 k)
    (mem1 k)
  have es0 := fun k => entry_spec M G p.i p.j F rc box c C p.row p.u0 p.u1 sizes p.starts start2 (T0 k) (ok0 k)
    (mem0 k)
  -- the largest values over the boundary table
  have nan : ∀ i : Fin 11, sup i ≠ .nan := fun i e => by
    have := finS i
    rw [e] at this
    exact this
  have mx0 : ∀ i : Fin 11, ¬(p.starts ∧ i = 7) →
      (∃ k, sup i = (bnd k).1 i) ∧ ∀ k, ((bnd k).1 i).le (sup i) := by
    intro i h
    obtain ⟨⟨k, e⟩, hh⟩ := hsup i
    refine ⟨⟨k, e.trans (if_neg h)⟩, fun k => ?_⟩
    have le := hh.resolve_left (nan i) k
    try dsimp only at le
    rwa [if_neg h] at le
  have mx7 : p.starts → sup 7 = float64Zero := by
    intro h
    obtain ⟨⟨k, e⟩, -⟩ := hsup 7
    exact e.trans (if_pos ⟨h, rfl⟩)
  have B : ∀ (k : Fin n0) (i : Fin 11), ¬(p.starts ∧ i = 7) →
      ((bnd k).1 i).IsFin ∧ ((bnd k).1 i).val ≤ (sup i).val := fun k i h =>
    le_finite ((es0 k).1.1 i) (finS i) ((mx0 i h).2 k)
  have pick : ∀ i : Fin 11, ¬(p.starts ∧ i = 7) → ∃ k, sup i = (bnd k).1 i := fun i h => (mx0 i h).1
  have s1 : ∀ i : Fin 11, i.val < 4 → 1 ≤ (sup i).val := by
    intro i hi
    have h : ¬(p.starts ∧ i = 7) := fun h => by
      rw [h.2] at hi
      exact absurd hi (by decide)
    obtain ⟨k, e⟩ := pick i h
    rw [e]
    exact (es0 k).1.2.1 i hi (B k i h).1
  -- what each table entry gives
  have P1 : ∀ k, ∀ x y : ℂ, ‖x - ComplexF.val (T1 k).c1‖ ≤ (T1 k).r1.val →
      ‖y - ComplexF.val (T1 k).c2‖ ≤ (T1 k).r2.val → PCond rc G.L0 p.row p.u0 p.u1 p.starts x y := by
    intro k x y hx hy
    refine ((es1 k).2 (fun i h => ?_) x y hx hy).1
    have := fin1 k i
    rwa [if_neg h] at this
  have P0 : ∀ k, ∀ x y : ℂ, ‖x - ComplexF.val (T0 k).c1‖ ≤ (T0 k).r1.val →
      ‖y - ComplexF.val (T0 k).c2‖ ≤ (T0 k).r2.val →
      PCond rc G.L0 p.row p.u0 p.u1 p.starts x y ∧
      PBound (prim_exact G p.i p.j rc box p.row p.u0 p.u1 x y) (prim_W rc p.row p.u0 p.u1 x y) p.starts sup := by
    intro k x y hx hy
    have h := (es0 k).2 (fun i h => (B k i h).1) x y hx hy
    exact ⟨h.1, PBound_mono (fun i hi => (B k i hi).2) h.2⟩
  have both : ∀ x y : ℂ, (PCond rc G.L0 p.row p.u0 p.u1 p.starts (conj x) (conj y) ∧
        PBound (prim_exact G p.i p.j rc box p.row p.u0 p.u1 (conj x) (conj y))
          (prim_W rc p.row p.u0 p.u1 (conj x) (conj y)) p.starts sup) →
      PCond rc G.L0 p.row p.u0 p.u1 p.starts x y ∧
      PBound (prim_exact G p.i p.j rc box p.row p.u0 p.u1 x y) (prim_W rc p.row p.u0 p.u1 x y) p.starts sup := by
    intro x y h
    have c' := PCond_of_conj h.1
    exact ⟨c', PBound_of_conj c' h.2⟩
  have dv : ∀ o : ℂ, Differentiable ℂ (fun σ => (at_var a σ o).1) ∧ Differentiable ℂ (fun σ => (at_var a σ o).2) := by
    intro o
    unfold at_var
    by_cases h : a = 0
    · simp only [if_pos h]
      exact ⟨differentiable_id, differentiable_const _⟩
    · simp only [if_neg h]
      exact ⟨differentiable_const _, differentiable_id⟩
  -- the whole ellipse
  have conc : ∀ o ∈ segmentC, ∀ σ ∈ bernsteinRegion κ,
      PCond rc G.L0 p.row p.u0 p.u1 p.starts (at_var a σ o).1 (at_var a σ o).2 ∧
      PBound (prim_exact G p.i p.j rc box p.row p.u0 p.u1 (at_var a σ o).1 (at_var a σ o).2)
        (prim_W rc p.row p.u0 p.u1 (at_var a σ o).1 (at_var a σ o).2) p.starts sup := by
    by_cases h : p.starts ∧ a = 0
    · obtain ⟨c1, c0⟩ := covS h
      have A1 := covered_all c1 conj_region conj_region (PCond rc G.L0 p.row p.u0 p.u1 p.starts)
        (fun x y => PCond_of_conj) P1
      have A0 := covered_all c0 conj_ellipse conj_ellipse (fun x y =>
        PCond rc G.L0 p.row p.u0 p.u1 p.starts x y ∧
        PBound (prim_exact G p.i p.j rc box p.row p.u0 p.u1 x y) (prim_W rc p.row p.u0 p.u1 x y) p.starts sup)
        both P0
      have av : ∀ σ o : ℂ, at_var a σ o = (σ, o) := fun _ _ => if_pos h.2
      simp only [av] at A1 A0 ⊢
      -- first in the second variable, over the ellipse of the origin
      have S2 : ∀ σ ∈ bernsteinEllipse κ, ∀ τ ∈ bernsteinRegion κP,
          PBound (prim_exact G p.i p.j rc box p.row p.u0 p.u1 σ τ) (prim_W rc p.row p.u0 p.u1 σ τ) p.starts sup :=
        fun σ hσ => max_bounds (X := fun _ => σ) (Y := fun τ => τ) sizes start2 (differentiable_const _)
          differentiable_id hκP s1 (fun τ hτ => A1 σ (ellipse_region hσ) τ hτ) (fun τ hτ => (A0 σ hσ τ hτ).2)
      -- then in the first variable
      intro o ho σ hσ
      have ho' := segment_region hκP ho
      exact ⟨A1 σ hσ o ho', max_bounds (X := fun σ => σ) (Y := fun _ => o) sizes start2 differentiable_id
        (differentiable_const _) hκ s1 (fun σ hσ => A1 σ hσ o ho') (fun σ hσ => S2 σ hσ o ho') σ hσ⟩
    · obtain ⟨c1, c0⟩ := covN h
      have A1 := covered_all c1 conj_region conj_segment (PCond rc G.L0 p.row p.u0 p.u1 p.starts)
        (fun x y => PCond_of_conj) P1
      have A0 := covered_all c0 conj_ellipse conj_segment (fun x y =>
        PCond rc G.L0 p.row p.u0 p.u1 p.starts x y ∧
        PBound (prim_exact G p.i p.j rc box p.row p.u0 p.u1 x y) (prim_W rc p.row p.u0 p.u1 x y) p.starts sup)
        both P0
      intro o ho σ hσ
      exact ⟨A1 σ hσ o ho, max_bounds (X := fun σ => (at_var a σ o).1) (Y := fun σ => (at_var a σ o).2) sizes
        start2 (dv o).1 (dv o).2 hκ s1 (fun σ hσ => A1 σ hσ o ho) (fun σ hσ => (A0 σ hσ o ho).2) σ hσ⟩
  subst eN
  refine Or.inr ⟨finS, ?_, ?_, s1, ?_, ?_, ?_⟩
  · intro o ho
    have op := open_PCond (G := G) (rc := rc) (starts := p.starts) sizes (dv o).1 (dv o).2
    refine ⟨_, op, fun σ hσ => (conc o ho σ hσ).1, fun k k7 => ?_⟩
    refine DifferentiableOn.analyticOnNhd (fun σ h => ?_) op
    exact (diff_exact sizes start2 ((dv o).1 σ) ((dv o).2 σ) h k k7).differentiableWithinAt
  · intro o ho σ hσ
    have h := conc o ho σ hσ
    exact ⟨h.2.1, h.2.2.1, h.1.2.2.2.2.2, h.2.2.2⟩
  · intro i i4 i10 h
    obtain ⟨k, e⟩ := pick i h
    rw [e]
    exact (es0 k).1.2.2 i i4 i10 (B k i h).1
  · exact mx7
  · obtain ⟨k, e⟩ := pick 10 (fun c => absurd c.2 (by decide))
    have f := finS 10
    rw [e] at f ⊢
    exact ((es0 k).1.1 10).2 f

/-! ### A result exists -/

lemma exists_prim_point (M : ArithModel) (c : PrimConsts) (low : Prop) (row : pieces.Row) (u0 u1 : Float64Val)
    (s1 s2 : Disc) : ∃ v, v ∈ prim_point M c low row u0 u1 s1 s2 := by
  have init := holds.covers.Disc.__init__.exists_result M
  have an : ∀ a o, ∃ p, p ∈ holds.covers.Disc.__add__.number M a o := fun a o => init _ _
  have sn : ∀ a o, ∃ p, p ∈ holds.covers.Disc.__sub__.number M a o := fun a o => init _ _
  have mn : ∀ a o, ∃ p, p ∈ holds.covers.Disc.__mul__.number M a o := fun a o =>
    Prog.exists_bind (p := holds.covers.torch.cmul_real _ _) ⟨(.posInf, .posInf), fun _ _ h => h.1.elim⟩ fun _ _ =>
      Prog.exists_bind (init _ _) fun _ _ => Prog.exists_pure _
  have mm : ∀ a b, ∃ p, p ∈ holds.covers.Disc.__mul__ M a b := fun a b =>
    Prog.exists_bind (p := holds.covers.torch.cmul _ _) ⟨(.posInf, .posInf), fun _ _ h => h.1.elim⟩ fun _ _ =>
      Prog.exists_bind (holds.covers.torch.exists_cabs _) fun _ _ =>
      Prog.exists_bind (holds.covers.torch.exists_cabs _) fun _ _ => init _ _
  have inv := holds.covers.Disc.inv.exists_result M
  have el := holds.covers.Disc.ellipse.exists_result M
  have up := holds.covers.Disc.upper.exists_result M
  have cab := holds.covers.torch.exists_cabs
  have ap : ∀ (ok : Prop) (y : ℝ), ∃ f, f ∈ Lib.approx ok (4000 * u) etaMin y := fun ok y =>
    Lib.exists_approx (by linarith [u_nonneg]) le_rfl
  unfold prim_point
  refine Prog.exists_bind (holds.covers.param_map.exists_result M row u0 u1 s1 s2) fun p _ => ?_
  repeat
    (try dsimp only)
    first
      | exact Prog.exists_pure _
      | refine Prog.exists_bind (mm _ _) fun _ _ => ?_
      | refine Prog.exists_bind (mn _ _) fun _ _ => ?_
      | refine Prog.exists_bind (inv _) fun _ _ => ?_
      | refine Prog.exists_bind (an _ _) fun _ _ => ?_
      | refine Prog.exists_bind (sn _ _) fun _ _ => ?_
      | refine Prog.exists_bind (el _) fun _ _ => ?_
      | refine Prog.exists_bind (up _) fun _ _ => ?_
      | refine Prog.exists_bind (cab _) fun _ _ => ?_
      | refine Prog.exists_bind (ap _ _) fun _ _ => ?_

lemma exists_prim_entry (M : ArithModel) (c : PrimConsts) (low : Prop) (row : pieces.Row) (u0 u1 : Float64Val)
    (T : TableEntry) : ∃ v, v ∈ prim_entry M c low row u0 u1 T := by
  unfold prim_entry
  exact Prog.exists_bind (holds.covers.Disc.__init__.exists_result M _ _) fun _ _ =>
    Prog.exists_bind (holds.covers.Disc.__init__.exists_result M _ _) fun _ _ =>
    Prog.exists_bind (exists_prim_point M c low row u0 u1 _ _) fun _ _ => Prog.exists_pure _

lemma exists_prim_row (M : ArithModel) (c : PrimConsts) (low : Prop) (row : pieces.Row) (u0 u1 : Float64Val)
    (starts : Prop) {n1 n0 : ℕ} (T1 : Fin n1 → TableEntry) (T0 : Fin n0 → TableEntry) (h : 0 < n0) :
    ∃ v, v ∈ prim_row M c low row u0 u1 starts T1 T0 := by
  unfold prim_row
  refine Prog.exists_bind (Prog.exists_each fun _ => exists_prim_entry M c low row u0 u1 _) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun _ => exists_prim_entry M c low row u0 u1 _) fun _ _ => ?_
  exact Prog.exists_bind (Prog.exists_each fun _ => Assume.torch.exists_max h _) fun _ _ => Prog.exists_pure _

lemma exists_prim_consts (M : ArithModel) (G : Mesh) (i : Fin G.nt) (j : Fin G.nx) (rc : Float64Val)
    (box : Cells.Box) : ∃ c, c ∈ prim_consts M G i j rc box := by
  unfold prim_consts
  refine Prog.exists_bind (Lib.exists_rel (by linarith [u_nonneg])) fun _ _ => ?_
  refine Prog.exists_bind (holds.fields.exists_torch_quotient M _ _) fun _ _ => ?_
  refine Prog.exists_bind (holds.fields.exists_torch_quotient M _ _) fun _ _ => ?_
  exact Prog.exists_bind (holds.fields.exists_torch_quotient M _ _) fun _ _ => Prog.exists_pure _

end prim

/-- **A result exists** (the boundary table of each variable and ellipse has an entry). -/
theorem _primitive_bounds.exists_result (M : ArithModel) (G : Mesh) (rc : Float64Val) (box : Cells.Box) {π : Type}
    (P : π → Piece G) (T1 T0 : Tables) (n0 : ∀ a e b, 0 < T0.n a e b) :
    ∃ out, out ∈ _primitive_bounds M G rc box P T1 T0 := by
  unfold _primitive_bounds
  exact Prog.exists_each fun a => Prog.exists_each fun e => Prog.exists_each fun p =>
    Prog.exists_bind (prim.exists_prim_consts M G _ _ rc box) fun c _ =>
      prim.exists_prim_row M c _ _ _ _ _ _ _ (n0 _ _ _)

/-- **`_primitive_bounds`** (lines 372-444). -/
theorem _primitive_bounds.contract : _primitive_bounds.Contract := by
  intro M G rc box π P T1 T0 κ κP rcf rc10 rc200 facts sr sz _ _ _ _ sizes hκ hκP _ tables out mem quiet a e p
  obtain ⟨ok1, ok0, -, cov1, cov0⟩ := tables
  unfold _primitive_bounds at mem
  have h := Prog.mem_each.1 (Prog.mem_each.1 (Prog.mem_each.1 mem a) e) p
  obtain ⟨c, hc, hrow⟩ := Prog.mem_bind.1 h
  have C := prim.consts_spec M G _ _ (facts p) rcf rc10 rc200 sr sz hc
  have hr : ((out a e p).1, false) ∈ prim_row M c ((G.t_knots (P p).i.succ).val ≤ 1 / 2) (P p).row (P p).u0
      (P p).u1 (P p).starts (T1.t a e (decide (P p).starts)) (T0.t a e (decide (P p).starts)) := by
    have e' : ((out a e p).1, false) = out a e p := Prod.ext rfl (quiet a e p).symm
    rw [e']; exact hrow
  refine prim.row_spec M G (P p) (facts p) rc.val box c C (sizes p) (hκ e).1 hκP _ _ (ok1 a e _) (ok0 a e _)
    ?_ ?_ hr
  · intro hs
    have d : decide (P p).starts = true ∧ a = 0 := ⟨decide_eq_true hs.1, hs.2⟩
    have c1 := cov1 a e (decide (P p).starts)
    have c0 := cov0 a e (decide (P p).starts)
    rw [if_pos d] at c1 c0
    exact ⟨c1, c0⟩
  · intro hs
    have d : ¬(decide (P p).starts = true ∧ a = 0) := fun h => hs ⟨of_decide_eq_true h.1, h.2⟩
    have c1 := cov1 a e (decide (P p).starts)
    have c0 := cov0 a e (decide (P p).starts)
    rw [if_neg d] at c1 c0
    exact ⟨c1, c0⟩

#print axioms _primitive_bounds.contract
#print axioms _primitive_bounds.exists_result

end models.cell_models
