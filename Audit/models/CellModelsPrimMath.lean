import Audit.models.CellModelsPrimEntry

/-!
# `models/cell_models.py`, `_primitive_bounds`: the exact functions

The mathematics of steps 2 and 3 of the page: the 11 functions commute with complex conjugation, are analytic where
`PCond` holds, and their bounds on the boundary of the ellipse hold inside it (maximum principle).
-/

open NSOrbit NSOrbit.KitFloat Common Complex
open holds.covers (pieces.Row)
open scoped ComplexConjugate Topology

namespace models.cell_models

namespace prim

open holds.covers.param_map (curveC vC yC wC rhoC zC RC Analytic)

/-! ### Conjugation -/

lemma csqrt_conj {z : ℂ} (h : 0 < z.re) :
    OutsideFactsV3.csqrtExact (conj z) = conj (OutsideFactsV3.csqrtExact z) := by
  have ha : z.arg ≠ Real.pi := fun e => by
    have := (arg_eq_pi_iff.1 e).1
    linarith
  unfold OutsideFactsV3.csqrtExact
  rw [conj_cpow _ _ ha]
  have e : conj ((1 : ℂ) / 2) = 1 / 2 := by
    rw [map_div₀, map_one, map_ofNat]
  rw [e]

lemma vC_conj (row : pieces.Row) (x : ℂ) : vC row (conj x) = conj (vC row x) := by
  unfold holds.covers.param_map.vC
  rw [map_add, map_mul, conj_ofReal, conj_ofReal]

lemma yC_conj (u0 u1 : Float64Val) (y : ℂ) : yC u0 u1 (conj y) = conj (yC u0 u1 y) := by
  unfold holds.covers.param_map.yC
  rw [map_add, map_mul, conj_ofReal, conj_ofReal]

lemma re_conj_sq (c : ℝ) (v : ℂ) : ((c : ℂ) ^ 2 - (conj v) ^ 2).re = ((c : ℂ) ^ 2 - v ^ 2).re := by
  have e : (c : ℂ) ^ 2 - (conj v) ^ 2 = conj ((c : ℂ) ^ 2 - v ^ 2) := by
    rw [map_sub, map_pow, map_pow, conj_ofReal]
  rw [e, conj_re]

lemma Analytic_conj {K : ℕ} {c : ℝ} {v : ℂ} (h : Analytic K c v) : Analytic K c (conj v) := by
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩
  · rw [re_conj_sq]; exact h.1 k
  · rw [cos_conj]
    exact fun e => h.2.1 k ((map_eq_zero _).1 e)
  · rw [sin_conj]
    exact fun e => h.2.2 k ((map_eq_zero _).1 e)

lemma curveC_conj {K : ℕ} {c : ℝ} {v : ℂ} (h : Analytic K c v) : curveC K c (conj v) = conj (curveC K c v) := by
  unfold holds.covers.param_map.curveC
  split_ifs with h0 h1 h2 h3
  · rw [conj_ofReal]
  · rw [map_mul, conj_ofReal]
  · have e : (c : ℂ) ^ 2 - (conj v) ^ 2 = conj ((c : ℂ) ^ 2 - v ^ 2) := by
      rw [map_sub, map_pow, map_pow, conj_ofReal]
    rw [e, csqrt_conj (h.1 h2)]
  · rw [map_mul, map_inv₀, cos_conj, conj_ofReal]
  · rw [map_mul, map_inv₀, sin_conj, conj_ofReal]

section

variable {row : pieces.Row} {u0 u1 : Float64Val} {x y : ℂ}

lemma wC_conj (hl : Analytic row.lo.1 row.lo.2.val (vC row x)) (hh : Analytic row.hi.1 row.hi.2.val (vC row x)) :
    wC row u0 u1 (conj x) (conj y) = conj (wC row u0 u1 x y) := by
  unfold holds.covers.param_map.wC
  rw [vC_conj, yC_conj, curveC_conj hl, curveC_conj hh, map_add, map_mul, map_sub]

lemma rhoC_conj (hl : Analytic row.lo.1 row.lo.2.val (vC row x)) (hh : Analytic row.hi.1 row.hi.2.val (vC row x)) :
    rhoC row u0 u1 (conj x) (conj y) = conj (rhoC row u0 u1 x y) := by
  unfold holds.covers.param_map.rhoC
  split_ifs
  · rw [wC_conj hl hh, vC_conj, cos_conj, map_mul]
  · exact wC_conj hl hh
  · exact vC_conj row x

lemma zC_conj (hl : Analytic row.lo.1 row.lo.2.val (vC row x)) (hh : Analytic row.hi.1 row.hi.2.val (vC row x)) :
    zC row u0 u1 (conj x) (conj y) = conj (zC row u0 u1 x y) := by
  unfold holds.covers.param_map.zC
  split_ifs
  · rw [wC_conj hl hh, vC_conj, sin_conj, map_mul]
  · exact vC_conj row x
  · exact wC_conj hl hh

lemma RC_conj (hl : Analytic row.lo.1 row.lo.2.val (vC row x)) (hh : Analytic row.hi.1 row.hi.2.val (vC row x))
    (re : row.kind ≠ 2 → 0 < (rhoC row u0 u1 x y ^ 2 + zC row u0 u1 x y ^ 2).re) :
    RC row u0 u1 (conj x) (conj y) = conj (RC row u0 u1 x y) := by
  unfold holds.covers.param_map.RC
  split_ifs with h
  · exact wC_conj hl hh
  · rw [rhoC_conj hl hh, zC_conj hl hh, ← map_pow, ← map_pow, ← map_add, csqrt_conj (re h)]

end

section

variable {G : Mesh} {i : Fin G.nt} {j : Fin G.nx} {rc : ℝ} {box : Cells.Box} {row : pieces.Row}
  {u0 u1 : Float64Val} {starts : Prop}

lemma prim_W_conj {x y : ℂ} (h : PCond rc G.L0 row u0 u1 starts x y) :
    prim_W rc row u0 u1 (conj x) (conj y) = conj (prim_W rc row u0 u1 x y) := by
  unfold prim_W
  rw [RC_conj h.1 h.2.1 h.2.2.1, map_add, map_mul, map_mul, map_inv₀, map_pow, conj_ofReal, map_one]

lemma PCond_conj {x y : ℂ} (h : PCond rc G.L0 row u0 u1 starts x y) :
    PCond rc G.L0 row u0 u1 starts (conj x) (conj y) := by
  have eR := RC_conj (y := y) h.1 h.2.1 h.2.2.1
  refine ⟨?_, ?_, fun k => ?_, ?_, fun ns => ?_, ?_⟩
  · rw [vC_conj]; exact Analytic_conj h.1
  · rw [vC_conj]; exact Analytic_conj h.2.1
  · rw [rhoC_conj h.1 h.2.1, zC_conj h.1 h.2.1, ← map_pow, ← map_pow, ← map_add, conj_re]
    exact h.2.2.1 k
  · rw [eR]
    intro e
    refine h.2.2.2.1 ((map_eq_zero (starRingEnd ℂ)).1 ?_)
    rw [map_add, conj_ofReal]
    exact e
  · rw [eR]
    exact fun e => h.2.2.2.2.1 ns ((map_eq_zero _).1 e)
  · rw [prim_W_conj h, conj_re]
    exact h.2.2.2.2.2

lemma prim_exact_conj {x y : ℂ} (h : PCond rc G.L0 row u0 u1 starts x y) (k : Fin 11) :
    prim_exact G i j rc box row u0 u1 (conj x) (conj y) k = conj (prim_exact G i j rc box row u0 u1 x y k) := by
  have eR := RC_conj (y := y) h.1 h.2.1 h.2.2.1
  have eρ := rhoC_conj (u0 := u0) (u1 := u1) (y := y) h.1 h.2.1
  have ez := zC_conj (u0 := u0) (u1 := u1) (y := y) h.1 h.2.1
  have eW := prim_W_conj h
  have ev := vC_conj row x
  have arg : (prim_W rc row u0 u1 x y).arg ≠ Real.pi := fun e => by
    have := (arg_eq_pi_iff.1 e).1
    have := h.2.2.2.2.2
    linarith
  unfold prim_exact
  simp only [eR, eρ, ez, eW, ev, sin_conj, cos_conj]
  fin_cases k
  · change (open Classical in if (G.t_knots i.succ).val ≤ 1 / 2 then _ else _)
      = conj (open Classical in if (G.t_knots i.succ).val ≤ 1 / 2 then _ else _)
    split_ifs <;>
      simp only [map_add, map_sub, map_mul, map_inv₀, map_neg, map_one, conj_ofReal]
  · change ((if row.kind = 2 then _ else _) - _) * _ - 1 = conj (((if row.kind = 2 then _ else _) - _) * _ - 1)
    split_ifs <;> simp only [map_sub, map_mul, map_inv₀, map_one, conj_ofReal]
  · change (conj (rhoC row u0 u1 x y) - (box.r1.val : ℂ)) * (2 / ((box.r2.val - box.r1.val : ℝ) : ℂ)) - 1
      = conj ((rhoC row u0 u1 x y - (box.r1.val : ℂ)) * (2 / ((box.r2.val - box.r1.val : ℝ) : ℂ)) - 1)
    simp only [map_sub, map_mul, map_div₀, map_ofNat, map_one, conj_ofReal]
  · change (conj (zC row u0 u1 x y) - (box.z1.val : ℂ)) * (2 / ((box.z2.val - box.z1.val : ℝ) : ℂ)) - 1
      = conj ((zC row u0 u1 x y - (box.z1.val : ℂ)) * (2 / ((box.z2.val - box.z1.val : ℝ) : ℂ)) - 1)
    simp only [map_sub, map_mul, map_div₀, map_ofNat, map_one, conj_ofReal]
  · change conj (RC row u0 u1 x y) * (conj (RC row u0 u1 x y) + (G.L0.val : ℂ))⁻¹
      = conj (RC row u0 u1 x y * (RC row u0 u1 x y + (G.L0.val : ℂ))⁻¹)
    simp only [map_mul, map_inv₀, map_add, conj_ofReal]
  · change (conj (RC row u0 u1 x y) + (G.L0.val : ℂ))⁻¹ * (G.L0.val : ℂ)
      = conj ((RC row u0 u1 x y + (G.L0.val : ℂ))⁻¹ * (G.L0.val : ℂ))
    simp only [map_mul, map_inv₀, map_add, conj_ofReal]
  · change (if row.kind = 2 then conj (Complex.cos (vC row x))
        else conj (rhoC row u0 u1 x y) * (conj (RC row u0 u1 x y))⁻¹)
      = conj (if row.kind = 2 then Complex.cos (vC row x) else rhoC row u0 u1 x y * (RC row u0 u1 x y)⁻¹)
    split_ifs <;> simp only [map_mul, map_inv₀]
  · change (conj (RC row u0 u1 x y))⁻¹ * (G.L0.val : ℂ) + 1
      = conj ((RC row u0 u1 x y)⁻¹ * (G.L0.val : ℂ) + 1)
    simp only [map_add, map_mul, map_inv₀, map_one, conj_ofReal]
  · change (conj (RC row u0 u1 x y) + (G.L0.val : ℂ)) * (G.L0.val : ℂ)⁻¹
      = conj ((RC row u0 u1 x y + (G.L0.val : ℂ)) * (G.L0.val : ℂ)⁻¹)
    simp only [map_mul, map_inv₀, map_add, conj_ofReal]
  · change (conj (prim_W rc row u0 u1 x y))⁻¹ * ((conj (RC row u0 u1 x y) + (G.L0.val : ℂ)) * (G.L0.val : ℂ)⁻¹)
          * ((conj (RC row u0 u1 x y) + (G.L0.val : ℂ)) * (G.L0.val : ℂ)⁻¹) * ((rc : ℂ) ^ 2)⁻¹
      = conj ((prim_W rc row u0 u1 x y)⁻¹ * ((RC row u0 u1 x y + (G.L0.val : ℂ)) * (G.L0.val : ℂ)⁻¹)
          * ((RC row u0 u1 x y + (G.L0.val : ℂ)) * (G.L0.val : ℂ)⁻¹) * ((rc : ℂ) ^ 2)⁻¹)
    simp only [map_mul, map_inv₀, map_add, map_pow, conj_ofReal]
  · change Complex.log (conj (prim_W rc row u0 u1 x y)) = conj (Complex.log (prim_W rc row u0 u1 x y))
    rw [Complex.log_conj _ arg]

/-! ### Analytic where `PCond` holds -/

/-- The kinds of a curve that `Sizes` allows. -/
def Kind5 (K : ℕ) : Prop := K = 0 ∨ K = 1 ∨ K = 2 ∨ K = 3 ∨ K = 4

lemma kinds (s : holds.covers.param_map.Sizes row u0 u1) : Kind5 row.lo.1 ∧ Kind5 row.hi.1 := by
  unfold Kind5
  rcases s.kind with h | h | h
  · have := s.lengths (by omega)
    omega
  · have := s.lengths (by omega)
    omega
  · obtain ⟨h1, h2, -, -⟩ := s.angles h
    omega

lemma diff_curve {K : ℕ} (hK : Kind5 K) {c : ℝ} {v : ℂ → ℂ} {t : ℂ} (hv : DifferentiableAt ℂ v t)
    (h : Analytic K c (v t)) : DifferentiableAt ℂ (fun τ => curveC K c (v τ)) t := by
  rcases hK with rfl | rfl | rfl | rfl | rfl
  · have e : (fun τ => curveC 0 c (v τ)) = fun _ => (c : ℂ) := by
      funext τ
      exact if_pos rfl
    rw [e]
    exact differentiableAt_const _
  · have e : (fun τ => curveC 1 c (v τ)) = fun τ => v τ * (c : ℂ) := by
      funext τ
      unfold holds.covers.param_map.curveC
      rw [if_neg (by decide), if_pos rfl]
    rw [e]
    exact hv.mul (differentiableAt_const _)
  · have e : (fun τ => curveC 2 c (v τ)) = fun τ => ((c : ℂ) ^ 2 - v τ ^ 2) ^ ((1 : ℂ) / 2) := by
      funext τ
      unfold holds.covers.param_map.curveC OutsideFactsV3.csqrtExact
      rw [if_neg (by decide), if_neg (by decide), if_pos rfl]
    rw [e]
    exact ((differentiableAt_const _).sub (hv.pow 2)).cpow (differentiableAt_const _)
      (Complex.mem_slitPlane_iff.2 (Or.inl (h.1 rfl)))
  · have e : (fun τ => curveC 3 c (v τ)) = fun τ => (Complex.cos (v τ))⁻¹ * (c : ℂ) := by
      funext τ
      unfold holds.covers.param_map.curveC
      rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
    rw [e]
    exact (hv.ccos.inv (h.2.1 rfl)).mul (differentiableAt_const _)
  · have e : (fun τ => curveC 4 c (v τ)) = fun τ => (Complex.sin (v τ))⁻¹ * (c : ℂ) := by
      funext τ
      unfold holds.covers.param_map.curveC
      rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
    rw [e]
    exact (hv.csin.inv (h.2.2 rfl)).mul (differentiableAt_const _)

variable {X Y : ℂ → ℂ} {t : ℂ}

lemma diff_v (hX : DifferentiableAt ℂ X t) : DifferentiableAt ℂ (fun τ => vC row (X τ)) t := by
  unfold holds.covers.param_map.vC
  exact (hX.mul (differentiableAt_const _)).add (differentiableAt_const _)

lemma diff_w (s : holds.covers.param_map.Sizes row u0 u1) (hX : DifferentiableAt ℂ X t) (hY : DifferentiableAt ℂ Y t)
    (hl : Analytic row.lo.1 row.lo.2.val (vC row (X t))) (hh : Analytic row.hi.1 row.hi.2.val (vC row (X t))) :
    DifferentiableAt ℂ (fun τ => wC row u0 u1 (X τ) (Y τ)) t := by
  have l := diff_curve (kinds s).1 (diff_v (row := row) hX) hl
  have h := diff_curve (kinds s).2 (diff_v (row := row) hX) hh
  have y : DifferentiableAt ℂ (fun τ => yC u0 u1 (Y τ)) t := by
    unfold holds.covers.param_map.yC
    exact (hY.mul (differentiableAt_const _)).add (differentiableAt_const _)
  unfold holds.covers.param_map.wC
  exact l.add ((h.sub l).mul y)

lemma diff_rho (s : holds.covers.param_map.Sizes row u0 u1) (hX : DifferentiableAt ℂ X t)
    (hY : DifferentiableAt ℂ Y t) (hl : Analytic row.lo.1 row.lo.2.val (vC row (X t)))
    (hh : Analytic row.hi.1 row.hi.2.val (vC row (X t))) :
    DifferentiableAt ℂ (fun τ => rhoC row u0 u1 (X τ) (Y τ)) t := by
  unfold holds.covers.param_map.rhoC
  split_ifs
  · exact (diff_w s hX hY hl hh).mul (diff_v (row := row) hX).ccos
  · exact diff_w s hX hY hl hh
  · exact diff_v (row := row) hX

lemma diff_z (s : holds.covers.param_map.Sizes row u0 u1) (hX : DifferentiableAt ℂ X t)
    (hY : DifferentiableAt ℂ Y t) (hl : Analytic row.lo.1 row.lo.2.val (vC row (X t)))
    (hh : Analytic row.hi.1 row.hi.2.val (vC row (X t))) :
    DifferentiableAt ℂ (fun τ => zC row u0 u1 (X τ) (Y τ)) t := by
  unfold holds.covers.param_map.zC
  split_ifs
  · exact (diff_w s hX hY hl hh).mul (diff_v (row := row) hX).csin
  · exact diff_v (row := row) hX
  · exact diff_w s hX hY hl hh

lemma diff_R (s : holds.covers.param_map.Sizes row u0 u1) (hX : DifferentiableAt ℂ X t) (hY : DifferentiableAt ℂ Y t)
    (h : PCond rc G.L0 row u0 u1 starts (X t) (Y t)) :
    DifferentiableAt ℂ (fun τ => RC row u0 u1 (X τ) (Y τ)) t := by
  unfold holds.covers.param_map.RC
  split_ifs with k
  · exact diff_w s hX hY h.1 h.2.1
  · unfold OutsideFactsV3.csqrtExact
    exact (((diff_rho s hX hY h.1 h.2.1).pow 2).add ((diff_z s hX hY h.1 h.2.1).pow 2)).cpow
      (differentiableAt_const _) (Complex.mem_slitPlane_iff.2 (Or.inl (h.2.2.1 k)))

lemma diff_W (s : holds.covers.param_map.Sizes row u0 u1) (hX : DifferentiableAt ℂ X t) (hY : DifferentiableAt ℂ Y t)
    (h : PCond rc G.L0 row u0 u1 starts (X t) (Y t)) :
    DifferentiableAt ℂ (fun τ => prim_W rc row u0 u1 (X τ) (Y τ)) t := by
  have R := diff_R s hX hY h
  unfold prim_W
  exact ((R.mul R).mul (differentiableAt_const _)).add (differentiableAt_const _)

/-- `PCond` is an open condition. -/
lemma open_PCond (s : holds.covers.param_map.Sizes row u0 u1) (hX : Differentiable ℂ X) (hY : Differentiable ℂ Y) :
    IsOpen {τ | PCond rc G.L0 row u0 u1 starts (X τ) (Y τ)} := by
  rw [isOpen_iff_eventually]
  intro t h
  have h' : PCond rc G.L0 row u0 u1 starts (X t) (Y t) := h
  have cv : ContinuousAt (fun τ => vC row (X τ)) t := (diff_v (row := row) (hX t)).continuousAt
  have pos : ∀ {f : ℂ → ℂ}, ContinuousAt f t → 0 < (f t).re → ∀ᶠ τ in 𝓝 t, 0 < (f τ).re := by
    intro f cf h0
    exact (Complex.continuous_re.continuousAt.comp cf).eventually (lt_mem_nhds h0)
  have an : ∀ (K : ℕ) (c : ℝ), Analytic K c (vC row (X t)) → ∀ᶠ τ in 𝓝 t, Analytic K c (vC row (X τ)) := by
    intro K c a
    have e1 : ∀ᶠ τ in 𝓝 t, K = 2 → 0 < ((c : ℂ) ^ 2 - (vC row (X τ)) ^ 2).re := by
      by_cases k : K = 2
      · exact (pos (continuousAt_const.sub (cv.pow 2)) (a.1 k)).mono fun _ x _ => x
      · exact Filter.Eventually.of_forall fun _ x => absurd x k
    have e2 : ∀ᶠ τ in 𝓝 t, K = 3 → Complex.cos (vC row (X τ)) ≠ 0 := by
      by_cases k : K = 3
      · exact ((Complex.continuous_cos.continuousAt.comp cv).eventually_ne (a.2.1 k)).mono fun _ x _ => x
      · exact Filter.Eventually.of_forall fun _ x => absurd x k
    have e3 : ∀ᶠ τ in 𝓝 t, K = 4 → Complex.sin (vC row (X τ)) ≠ 0 := by
      by_cases k : K = 4
      · exact ((Complex.continuous_sin.continuousAt.comp cv).eventually_ne (a.2.2 k)).mono fun _ x _ => x
      · exact Filter.Eventually.of_forall fun _ x => absurd x k
    exact (e1.and (e2.and e3)).mono fun _ x => ⟨x.1, x.2.1, x.2.2⟩
  have cρ := (diff_rho s (hX t) (hY t) h'.1 h'.2.1).continuousAt
  have cz := (diff_z s (hX t) (hY t) h'.1 h'.2.1).continuousAt
  have cR := (diff_R s (hX t) (hY t) h').continuousAt
  have cW := (diff_W s (hX t) (hY t) h').continuousAt
  have m : ∀ᶠ τ in 𝓝 t, row.kind ≠ 2 →
      0 < (rhoC row u0 u1 (X τ) (Y τ) ^ 2 + zC row u0 u1 (X τ) (Y τ) ^ 2).re := by
    by_cases k : row.kind ≠ 2
    · exact (pos ((cρ.pow 2).add (cz.pow 2)) (h'.2.2.1 k)).mono fun _ x _ => x
    · exact Filter.Eventually.of_forall fun _ x => absurd x k
  have L : ∀ᶠ τ in 𝓝 t, RC row u0 u1 (X τ) (Y τ) + (G.L0.val : ℂ) ≠ 0 :=
    (cR.add continuousAt_const).eventually_ne h'.2.2.2.1
  have N : ∀ᶠ τ in 𝓝 t, ¬starts → RC row u0 u1 (X τ) (Y τ) ≠ 0 := by
    by_cases ns : ¬starts
    · exact (cR.eventually_ne (h'.2.2.2.2.1 ns)).mono fun _ x _ => x
    · exact Filter.Eventually.of_forall fun _ x => absurd x ns
  filter_upwards [an _ _ h'.1, an _ _ h'.2.1, m, L, N, pos cW h'.2.2.2.2.2] with τ a b c d e f
  exact ⟨a, b, c, d, e, f⟩

/-- The components are differentiable where `PCond` holds; number 8 of the page is not asked at the origin. -/
lemma diff_exact (s : holds.covers.param_map.Sizes row u0 u1) (start2 : starts → row.kind = 2)
    (hX : DifferentiableAt ℂ X t) (hY : DifferentiableAt ℂ Y t)
    (h : PCond rc G.L0 row u0 u1 starts (X t) (Y t)) (k : Fin 11) (k7 : ¬(starts ∧ k = 7)) :
    DifferentiableAt ℂ (fun τ => prim_exact G i j rc box row u0 u1 (X τ) (Y τ) k) t := by
  have R := diff_R s hX hY h
  have ρ := diff_rho s hX hY h.1 h.2.1
  have z := diff_z s hX hY h.1 h.2.1
  have W := diff_W s hX hY h
  have v := diff_v (row := row) hX
  have Wne : prim_W rc row u0 u1 (X t) (Y t) ≠ 0 := by
    intro e
    have := h.2.2.2.2.2
    rw [e] at this
    simp at this
  have RL : DifferentiableAt ℂ (fun τ => RC row u0 u1 (X τ) (Y τ) + (G.L0.val : ℂ)) t :=
    R.add (differentiableAt_const _)
  have inv := RL.inv h.2.2.2.1
  have Rne : row.kind ≠ 2 → RC row u0 u1 (X t) (Y t) ≠ 0 := fun nk =>
    h.2.2.2.2.1 fun st => nk (start2 st)
  fin_cases k
  · change DifferentiableAt ℂ (fun τ => open Classical in if (G.t_knots i.succ).val ≤ 1 / 2 then
        (RC row u0 u1 (X τ) (Y τ) * (RC row u0 u1 (X τ) (Y τ) + (G.L0.val : ℂ))⁻¹
          - ((G.t_knots i.castSucc).val : ℂ)) * ((G.Ht i : ℝ) : ℂ)⁻¹ - 1
      else ((RC row u0 u1 (X τ) (Y τ) + (G.L0.val : ℂ))⁻¹ * (G.L0.val : ℂ)
          - (1 - ((G.t_knots i.succ).val : ℂ))) * (-((G.Ht i : ℝ) : ℂ)⁻¹) + 1) t
    split_ifs
    · exact (((R.mul inv).sub (differentiableAt_const _)).mul (differentiableAt_const _)).sub
        (differentiableAt_const _)
    · exact (((inv.mul (differentiableAt_const _)).sub (differentiableAt_const _)).mul
        (differentiableAt_const _)).add (differentiableAt_const _)
  · change DifferentiableAt ℂ (fun τ => ((if row.kind = 2 then Complex.sin (vC row (X τ))
        else zC row u0 u1 (X τ) (Y τ) * (RC row u0 u1 (X τ) (Y τ))⁻¹) - ((G.x_knots j.castSucc).val : ℂ))
        * ((G.Hx j : ℝ) : ℂ)⁻¹ - 1) t
    have hX' : DifferentiableAt ℂ (fun τ => if row.kind = 2 then Complex.sin (vC row (X τ))
        else zC row u0 u1 (X τ) (Y τ) * (RC row u0 u1 (X τ) (Y τ))⁻¹) t := by
      split_ifs with nk
      · exact v.csin
      · exact z.mul (R.inv (Rne nk))
    exact ((hX'.sub (differentiableAt_const _)).mul (differentiableAt_const _)).sub (differentiableAt_const _)
  · exact (((ρ.sub (differentiableAt_const _)).mul (differentiableAt_const _)).sub (differentiableAt_const _) :)
  · exact (((z.sub (differentiableAt_const _)).mul (differentiableAt_const _)).sub (differentiableAt_const _) :)
  · exact (R.mul inv :)
  · exact (inv.mul (differentiableAt_const _) :)
  · change DifferentiableAt ℂ (fun τ => if row.kind = 2 then Complex.cos (vC row (X τ))
        else rhoC row u0 u1 (X τ) (Y τ) * (RC row u0 u1 (X τ) (Y τ))⁻¹) t
    split_ifs with nk
    · exact v.ccos
    · exact ρ.mul (R.inv (Rne nk))
  · have ns : ¬starts := fun st => k7 ⟨st, rfl⟩
    exact (((R.inv (h.2.2.2.2.1 ns)).mul (differentiableAt_const _)).add (differentiableAt_const _) :)
  · exact (RL.mul (differentiableAt_const _) :)
  · exact (((((W.inv Wne).mul (RL.mul (differentiableAt_const _))).mul
      (RL.mul (differentiableAt_const _))).mul (differentiableAt_const _)) :)
  · exact (W.clog (Complex.mem_slitPlane_iff.2 (Or.inl h.2.2.2.2.2)) :)

end

end prim

end models.cell_models
