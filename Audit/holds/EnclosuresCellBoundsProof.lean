import Audit.holds.EnclosuresCellBoundsGrid

/-!
# `holds/enclosures.py`, `HoldErrors._bounds`: the proof

`HoldErrors._bounds.contract : HoldErrors._bounds.Contract`. The statement is in `EnclosuresCellBounds.lean`.

One pair of discs is `point_spec`. The pairs of the first pass cover the closed upper half of the filled ellipse, so
all functions are analytic there, and by conjugation on the lower half. The pairs of the second pass cover the upper
half of the boundary; the maximum principle (`EnclosuresCellBoundsMax.lean`) carries the bounds inside.
-/

open NSOrbit NSOrbit.KitFloat Common Assume Complex
open scoped ComplexConjugate

namespace holds.enclosures.boundsproof

open holds.covers (Hands)
open holds.covers.param_map (vC rhoC zC RC Analytic Given)
open models.cell_models
open models.cell_models.prim
open holds.enclosures.ellipsemax

/-! ## The exact functions: conjugation and differentiability -/

/-- The theorems of `CellModelsPrimMath.lean` take a mesh of `cell_models.py`, of which they read only `L0`. -/
def mg (A : BoundsArgs) : models.cell_models.Mesh :=
  ⟨0, 0, A.G.L0, fun _ => float64Zero, fun _ => float64Zero, fun _ => float64Zero, fun _ => float64Zero,
    fun _ => float64Zero⟩

lemma exactW_conj (A : BoundsArgs) {x y : ℂ} (h : Cond A x y) :
    exactW A (conj x) (conj y) = conj (exactW A x y) := by
  rw [← prim_W_eq, ← prim_W_eq]
  exact prim_W_conj (G := mg A) h

lemma exact_conj (A : BoundsArgs) {x y : ℂ} (h : Cond A x y) (k : Fin 11) :
    exact A (conj x) (conj y) k = conj (exact A x y k) := by
  have eR := RC_conj (u0 := A.u0) (u1 := A.u1) (row := A.row) (y := y) h.1 h.2.1 h.2.2.1
  have eρ := rhoC_conj (u0 := A.u0) (u1 := A.u1) (row := A.row) (y := y) h.1 h.2.1
  have ez := zC_conj (u0 := A.u0) (u1 := A.u1) (row := A.row) (y := y) h.1 h.2.1
  have eW : 1 + (conj (RC A.row A.u0 A.u1 x y)) ^ 2 / (A.G.r_c.val : ℂ) ^ 2
      = conj (1 + RC A.row A.u0 A.u1 x y ^ 2 / (A.G.r_c.val : ℂ) ^ 2) := by
    simp only [map_add, map_one, map_div₀, map_pow, conj_ofReal]
  unfold exact
  simp only [eR, eρ, ez, eW]
  fin_cases k <;> simp [map_sub, map_add, map_mul, map_div₀, map_one, conj_ofReal, map_ofNat]

lemma diff_exactW (A : BoundsArgs) (s : holds.covers.param_map.Sizes A.row A.u0 A.u1) {X Y : ℂ → ℂ} {t : ℂ}
    (hX : DifferentiableAt ℂ X t) (hY : DifferentiableAt ℂ Y t) (h : Cond A (X t) (Y t)) :
    DifferentiableAt ℂ (fun τ => exactW A (X τ) (Y τ)) t := by
  have W := diff_W (G := mg A) (rc := A.G.r_c.val) (starts := False) s hX hY h
  simp only [prim_W_eq] at W
  exact W

lemma diff_exact_at (A : BoundsArgs) (F : BoundsFacts A) {X Y : ℂ → ℂ} {t : ℂ}
    (hX : DifferentiableAt ℂ X t) (hY : DifferentiableAt ℂ Y t) (h : Cond A (X t) (Y t)) (k : Fin 11) :
    DifferentiableAt ℂ (fun τ => exact A (X τ) (Y τ) k) t := by
  have R := diff_R (G := mg A) (rc := A.G.r_c.val) (starts := False) F.sizes hX hY h
  have ρ := diff_rho F.sizes hX hY h.1 h.2.1
  have z := diff_z F.sizes hX hY h.1 h.2.1
  have W := diff_exactW A F.sizes hX hY h
  have RL : DifferentiableAt ℂ (fun τ => RC A.row A.u0 A.u1 (X τ) (Y τ) + (A.G.L0.val : ℂ)) t :=
    R.add (differentiableAt_const _)
  have RLne : RC A.row A.u0 A.u1 (X t) (Y t) + (A.G.L0.val : ℂ) ≠ 0 := h.2.2.2.1
  have Rne : RC A.row A.u0 A.u1 (X t) (Y t) ≠ 0 := h.2.2.2.2.1 not_false
  have Wne : exactW A (X t) (Y t) ≠ 0 := by
    intro e
    have w := h.2.2.2.2.2
    rw [prim_W_eq, e] at w
    simp at w
  have inv := RL.inv RLne
  have Ri := R.inv Rne
  have Wi := W.inv Wne
  unfold exactW at W Wi Wne
  fin_cases k
  · exact (((R.mul inv).sub (differentiableAt_const _)).mul (differentiableAt_const _)).sub
      (differentiableAt_const _)
  · exact (((z.mul Ri).sub (differentiableAt_const _)).mul (differentiableAt_const _)).sub
      (differentiableAt_const _)
  · exact (((ρ.sub (differentiableAt_const _)).mul (differentiableAt_const _)).sub (differentiableAt_const _) :)
  · exact (((z.sub (differentiableAt_const _)).mul (differentiableAt_const _)).sub (differentiableAt_const _) :)
  · exact (R.mul inv :)
  · exact ((differentiableAt_const _).mul inv :)
  · exact (z.mul Ri :)
  · exact (ρ.mul Ri :)
  · exact ((differentiableAt_const _).mul Ri :)
  · exact ((differentiableAt_const _).sub ((differentiableAt_const _).mul Wi) :)
  · exact ((differentiableAt_const _).mul Wi :)

/-! ## The maximum of the second pass -/

/-- The largest of numbers that are never below 0. -/
lemma top_spec {k : ℕ} {x : Fin k → Float64Val} {q : Float64Val} (hq : q ∈ torch.max x)
    (hx : ∀ i, NonNegOrInf (x i)) : NonNegOrInf q ∧ (q.IsFin → ∀ i, (x i).IsFin ∧ (x i).val ≤ q.val) := by
  obtain ⟨⟨i, rfl⟩, h⟩ := hq
  refine ⟨hx i, fun hf j => ?_⟩
  rcases h with h | h
  · rw [h] at hf; exact hf.elim
  · have h1 := h j
    have h2 := hx j
    revert h1 h2 hf
    rcases x i with ⟨a, ha⟩ | _ | _ | _ <;> rcases x j with ⟨b, hb⟩ | _ | _ | _ <;>
      simp +contextual [Float64Val.le, Float64Val.IsFin, Float64Val.val, NonNegOrInf]

/-! ## From the two covers to the conclusion -/

lemma add_inv_le {p q : ℝ} (hp : 1 ≤ p) (h : p ≤ q) : p + 1 / p ≤ q + 1 / q := by
  have p0 : 0 < p := by linarith
  have q0 : 0 < q := by linarith
  have e : q + 1 / q - (p + 1 / p) = (q - p) * (p * q - 1) / (p * q) := by
    field_simp
    ring
  have pq : 1 ≤ p * q := one_le_mul_of_one_le_of_one_le hp (hp.trans h)
  have : 0 ≤ (q - p) * (p * q - 1) / (p * q) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_pos p0 q0).le
  linarith

/-- The maximum principle: `X`, `Y` are the two parameters as functions of the variable of the axis. -/
lemma conclude (A : BoundsArgs) (F : BoundsFacts A) (rho : ℝ) (rho1 : 1 < rho) (X Y : ℂ → ℂ)
    (dX : Differentiable ℂ X) (dY : Differentiable ℂ Y) (cX : ∀ v, X (conj v) = conj (X v))
    (cY : ∀ v, Y (conj v) = conj (Y v)) (b : Fin 12 → ℝ)
    (probe : ∀ v : ℂ, foc v ≤ rho + 1 / rho → 0 ≤ v.im → Cond A (X v) (Y v))
    (bound : ∀ v : ℂ, foc v = rho + 1 / rho → 0 ≤ v.im →
      ∃ b' : Fin 12 → ℝ, (∀ q, b' q ≤ b q) ∧ BoundsAt A b' (X v) (Y v)) :
    ∃ U : Set ℂ, IsOpen U ∧ ellipseSet rho ⊆ U ∧ (∀ v ∈ U, ∃ b' : Fin 12 → ℝ, BoundsAt A b' (X v) (Y v)) ∧
      ∀ v ∈ ellipseSet rho, BoundsAt A b (X v) (Y v) := by
  set c := rho + 1 / rho with hc
  set U : Set ℂ := {τ | Cond A (X τ) (Y τ)} with hU
  have openU : IsOpen U := open_PCond (G := mg A) (rc := A.G.r_c.val) (starts := False) F.sizes dX dY
  have back : ∀ v : ℂ, Cond A (X (conj v)) (Y (conj v)) → Cond A (X v) (Y v) := by
    intro v h
    have w : Cond A (conj (X (conj v))) (conj (Y (conj v))) := PCond_conj (G := mg A) h
    rwa [← cX, ← cY, conj_conj] at w
  have sub : {z | foc z ≤ c} ⊆ U := by
    intro v hv
    change foc v ≤ c at hv
    rcases le_total 0 v.im with h | h
    · exact probe v hv h
    · exact back v (probe (conj v) (by rwa [foc_conj]) (by rw [conj_im]; linarith))
  have c2 : 2 ≤ c := by
    have r0 : 0 < rho := by linarith
    have e : rho + 1 / rho - 2 = (rho - 1) ^ 2 / rho := by field_simp; ring
    have : 0 ≤ (rho - 1) ^ 2 / rho := div_nonneg (sq_nonneg _) r0.le
    rw [hc]; linarith
  -- the whole boundary
  have edge : ∀ v : ℂ, foc v = c →
      (∀ i : Fin 11, i.val < 4 → 1 ≤ b i.castSucc ∧ foc (exact A (X v) (Y v) i) ≤ b i.castSucc + 1 / b i.castSucc) ∧
      (∀ i : Fin 11, 4 ≤ i.val → ‖exact A (X v) (Y v) i‖ ≤ b i.castSucc) ∧
      |(exactW A (X v) (Y v)).arg| ≤ 2 * b 11 := by
    have up : ∀ v : ℂ, foc v = c → 0 ≤ v.im →
        (∀ i : Fin 11, i.val < 4 →
          1 ≤ b i.castSucc ∧ foc (exact A (X v) (Y v) i) ≤ b i.castSucc + 1 / b i.castSucc) ∧
        (∀ i : Fin 11, 4 ≤ i.val → ‖exact A (X v) (Y v) i‖ ≤ b i.castSucc) ∧
        |(exactW A (X v) (Y v)).arg| ≤ 2 * b 11 := by
      intro v hv him
      obtain ⟨b', le, at'⟩ := bound v hv him
      obtain ⟨-, h1, h2, h3⟩ := (boundsAt_iff A F.no_polar b' _ _).1 at'
      refine ⟨fun i hi => ?_, fun i hi => (h2 i hi).trans (le _), ?_⟩
      · obtain ⟨one, f⟩ := h1 i hi
        exact ⟨one.trans (le _), f.trans (add_inv_le one (le _))⟩
      · have := le 11
        linarith
    intro v hv
    rcases le_total 0 v.im with h | h
    · exact up v hv h
    · have hv' : foc (conj v) = c := by rwa [foc_conj]
      have him : 0 ≤ (conj v).im := by rw [conj_im]; linarith
      have cond : Cond A (X (conj v)) (Y (conj v)) := sub (show foc (conj v) ≤ c from hv'.le)
      have e : ∀ k, exact A (X v) (Y v) k = conj (exact A (X (conj v)) (Y (conj v)) k) := fun k => by
        have w := exact_conj A cond k
        rwa [← cX, ← cY, conj_conj] at w
      have eW : exactW A (X v) (Y v) = conj (exactW A (X (conj v)) (Y (conj v))) := by
        have w := exactW_conj A cond
        rwa [← cX, ← cY, conj_conj] at w
      obtain ⟨h1, h2, h3⟩ := up (conj v) hv' him
      refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
      · rw [e, foc_conj]; exact h1 i hi
      · rw [e, Complex.norm_conj]; exact h2 i hi
      · have re : 0 < (exactW A (X (conj v)) (Y (conj v))).re := by
          have w := cond.2.2.2.2.2
          rwa [prim_W_eq] at w
        have ne : (exactW A (X (conj v)) (Y (conj v))).arg ≠ Real.pi := fun p => by
          have := (arg_eq_pi_iff.1 p).1
          linarith
        rw [eW, arg_conj, if_neg ne, abs_neg]; exact h3
  have some_edge : foc ((c / 2 : ℝ) : ℂ) = c := by
    unfold foc
    rw [show ((c / 2 : ℝ) : ℂ) - 1 = ((c / 2 - 1 : ℝ) : ℂ) by push_cast; ring,
      show ((c / 2 : ℝ) : ℂ) + 1 = ((c / 2 + 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by linarith),
      Real.norm_of_nonneg (by linarith)]
    ring
  refine ⟨U, openU, sub, fun v hv => ?_, fun v hv => ?_⟩
  · refine ⟨![foc (exact A (X v) (Y v) 0), foc (exact A (X v) (Y v) 1), foc (exact A (X v) (Y v) 2),
      foc (exact A (X v) (Y v) 3), ‖exact A (X v) (Y v) 4‖, ‖exact A (X v) (Y v) 5‖, ‖exact A (X v) (Y v) 6‖,
      ‖exact A (X v) (Y v) 7‖, ‖exact A (X v) (Y v) 8‖, ‖exact A (X v) (Y v) 9‖, ‖exact A (X v) (Y v) 10‖,
      |(exactW A (X v) (Y v)).arg|], ?_⟩
    have big : ∀ z : ℂ, EllipseAtMost z (foc z) := fun z => by
      have t := two_le_foc z
      refine ⟨by linarith, ?_⟩
      have : 0 ≤ 1 / foc z := div_nonneg zero_le_one (by linarith)
      change foc z ≤ foc z + 1 / foc z
      linarith
    rw [boundsAt_iff A F.no_polar]
    refine ⟨hv, fun i hi => ?_, fun i hi => ?_, ?_⟩
    · fin_cases i
      iterate 4 exact big _
      all_goals exact absurd hi (by decide)
    · fin_cases i
      iterate 4 exact absurd hi (by decide)
      all_goals exact le_rfl
    · change |(exactW A (X v) (Y v)).arg| / 2 ≤ |(exactW A (X v) (Y v)).arg|
      linarith [abs_nonneg (exactW A (X v) (Y v)).arg]
  · change foc v ≤ c at hv
    have dE : ∀ k, DifferentiableOn ℂ (fun τ => exact A (X τ) (Y τ) k) U := fun k t ht =>
      (diff_exact_at A F (dX t) (dY t) ht k).differentiableWithinAt
    have dW : DifferentiableOn ℂ (fun τ => exactW A (X τ) (Y τ)) U := fun t ht =>
      (diff_exactW A F.sizes (dX t) (dY t) ht).differentiableWithinAt
    rw [boundsAt_iff A F.no_polar]
    refine ⟨sub hv, fun i hi => ?_, fun i hi => ?_, ?_⟩
    · have one := ((edge _ some_edge).1 i hi).1
      refine ⟨one, ?_⟩
      exact foc_max (fun τ => exact A (X τ) (Y τ) i) c _ U openU sub (dE i)
        (fun z hz => ((edge z hz).1 i hi).2) v hv
    · exact max_of_level (fun τ => exact A (X τ) (Y τ) i) c _ U openU sub (dE i)
        (fun z hz => (edge z hz).2.1 i hi) v hv
    · have h := arg_max (fun τ => exactW A (X τ) (Y τ)) c (2 * b 11) U openU sub dW
        (fun z hz => by
          have w := hz.2.2.2.2.2
          rwa [prim_W_eq] at w)
        (fun z hz => (edge z hz).2.2) v hv
      linarith

end holds.enclosures.boundsproof

namespace holds.enclosures

open holds.enclosures.boundsproof holds.enclosures.ellipsemax
open holds.covers.param_map (Given)

theorem HoldErrors._bounds.contract : HoldErrors._bounds.Contract := by
  intro M A F axis rho hrho b mem
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  -- `rho` and the held number
  have range : 16 / 10 ≤ rho ∧ rho ≤ 14 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrho
    rcases hrho with rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;> norm_num
  have rho0 : 0 < rho := by linarith [range.1]
  have rho1 : 1 < rho := by linarith [range.1]
  have held : (lit M rho).IsFin ∧ (lit M rho).val = M.rn rho :=
    holds.covers.flit M (holds.covers.le_big (by rw [abs_of_pos rho0]; linarith [range.2]))
  have err : |(lit M rho).val - rho| ≤ u * rho := by
    rw [held.2]
    have h := rn_rel_err_pos M (x := rho)
      (le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1022 : ℤ) ≤ 0)) (by simpa using rho1.le))
    exact h
  have err' := abs_le.1 err
  have small : u * rho ≤ 1 / 10 ^ 15 * 14 := mul_le_mul hu1 range.2 rho0.le (by norm_num)
  have In_rho : In (lit M rho) (3 / 2) 15 :=
    ⟨held.1, by linarith [range.1, err'.1], by linarith [range.2, err'.2]⟩
  have near : |rho - (lit M rho).val| ≤ 2 * u * (lit M rho).val := by
    rw [abs_sub_comm]
    refine err.trans ?_
    have h1 : rho / 2 ≤ (lit M rho).val := by
      have : u * rho ≤ 1 / 2 * rho := mul_le_mul_of_nonneg_right (by linarith) rho0.le
      linarith [err'.1]
    have := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 * u by linarith)
    linarith
  -- the two passes
  simp only [HoldErrors._bounds, Prog.mem_bind, Prog.mem_pure] at mem
  obtain ⟨fill, hfill, arc, harc, probe, hprobe, bound, hbound, top, htop, out⟩ := mem
  obtain ⟨eb, eflag⟩ := Prod.ext_iff.1 out
  change b = _ at eb
  have flags := eflag.symm
  change decide _ = false at flags
  rw [decide_eq_false_iff_not, not_or] at flags
  have pf : ∀ p, (probe p).2 = false := fun p => Bool.eq_false_iff.2 fun h => flags.1 ⟨p, h⟩
  have bf : ∀ p, (bound p).2 = false := fun p => Bool.eq_false_iff.2 fun h => flags.2 ⟨p, h⟩
  have fs := fill_small M In_rho hfill
  have as := boundary_small M In_rho harc
  -- one pair
  have pair : ∀ (e s : Disc), Small e → Small s → ∀ (v : (Fin 12 → Float64Val) × Bool),
      v ∈ (do
        let e' ← holds.covers.Disc.__init__ M e.1 e.2
        let s' ← holds.covers.Disc.__init__ M s.1 s.2
        let v ← if axis = 0 then disc_values M A e'.1 s'.1 else disc_values M A s'.1 e'.1
        pure (v.1, e'.2 || s'.2 || v.2) : Prog _) → v.2 = false →
      (∀ k, NonNegOrInf (v.1 k)) ∧ ((∀ k, (v.1 k).IsFin) → ∀ z w : ℂ, MidRad.Encloses e z → MidRad.Encloses s w →
        BoundsAt A (fun k => (v.1 k).val) (if axis = 0 then z else w) (if axis = 0 then w else z)) := by
    intro e s se ss v hv flag
    have enc : ∀ d : Disc, Small d → MidRad.Encloses d (ComplexF.val d.1) := fun d sd => by
      refine ⟨nonNegOrInf_of_fin sd.2.1 sd.2.2.1, fun k => Kind.noConfusion k, fun _ => ⟨sd.1, ?_⟩⟩
      change ‖ComplexF.val d.1 - ComplexF.val d.1‖ ≤ d.2.val
      rw [sub_self, norm_zero]
      exact sd.2.2.1
    -- the two calls of `Disc` of line 453
    have init : ∀ (d : Disc), Small d → ∀ d' : Disc × Bool, d' ∈ holds.covers.Disc.__init__ M d.1 d.2 →
        d'.2 = false → Given d'.1 ∧ ∀ x : ℂ, MidRad.Encloses d x → MidRad.Encloses d'.1 x := by
      intro d sd d' hd f
      have q : (d'.1, false) = d' := Prod.ext rfl f.symm
      exact given_of_small M sd (by rw [q]; exact hd)
    have point : ∀ (s1 s2 : Disc) (w : (Fin 12 → Float64Val) × Bool), Given s1 → Given s2 →
        w ∈ disc_values M A s1 s2 → w.2 = false → ∀ x y : ℂ, MidRad.Encloses s1 x → MidRad.Encloses s2 y →
        (∀ k, NonNegOrInf (w.1 k)) ∧ ((∀ k, (w.1 k).IsFin) → BoundsAt A (fun k => (w.1 k).val) x y) := by
      intro s1 s2 w G1 G2 hw f x y ex ey
      have q : (w.1, false) = w := Prod.ext rfl f.symm
      exact point_spec M A F s1 s2 G1 G2 (by rw [q]; exact hw) x y ex ey
    have ax01 : axis = 0 ∨ axis = 1 := by omega
    rcases ax01 with ax | ax <;> subst ax
    · change v ∈ (do
        let e' ← holds.covers.Disc.__init__ M e.1 e.2
        let s' ← holds.covers.Disc.__init__ M s.1 s.2
        let w ← disc_values M A e'.1 s'.1
        pure (w.1, e'.2 || s'.2 || w.2) : Prog _) at hv
      simp only [Prog.mem_bind, Prog.mem_pure] at hv
      obtain ⟨e', he, s', hs, w, hw, rfl⟩ := hv
      simp only [Bool.or_eq_false_iff] at flag
      obtain ⟨⟨f1, f2⟩, f3⟩ := flag
      obtain ⟨Ge, Ee⟩ := init e se e' he f1
      obtain ⟨Gs, Es⟩ := init s ss s' hs f2
      simp only [if_true]
      exact ⟨(point _ _ w Ge Gs hw f3 _ _ (Ee _ (enc e se)) (Es _ (enc s ss))).1,
        fun fin z t hz ht => (point _ _ w Ge Gs hw f3 z t (Ee z hz) (Es t ht)).2 fin⟩
    · change v ∈ (do
        let e' ← holds.covers.Disc.__init__ M e.1 e.2
        let s' ← holds.covers.Disc.__init__ M s.1 s.2
        let w ← disc_values M A s'.1 e'.1
        pure (w.1, e'.2 || s'.2 || w.2) : Prog _) at hv
      simp only [Prog.mem_bind, Prog.mem_pure] at hv
      obtain ⟨e', he, s', hs, w, hw, rfl⟩ := hv
      simp only [Bool.or_eq_false_iff] at flag
      obtain ⟨⟨f1, f2⟩, f3⟩ := flag
      obtain ⟨Ge, Ee⟩ := init e se e' he f1
      obtain ⟨Gs, Es⟩ := init s ss s' hs f2
      have n10 : ¬((1 : Fin 2) = 0) := by decide
      simp only [if_neg n10]
      exact ⟨(point _ _ w Gs Ge hw f3 _ _ (Es _ (enc s ss)) (Ee _ (enc e se))).1,
        fun fin z t hz ht => (point _ _ w Gs Ge hw f3 t z (Es t ht) (Ee z hz)).2 fin⟩
  have seg4 := holds.covers.segment.contract M (n := 4) (Or.inl rfl)
  have seg8 := holds.covers.segment.contract M (n := 8) (Or.inr rfl)
  have P : ∀ p : Fin fill.length × Fin 4, _ := fun p =>
    pair (fill.get p.1) (holds.covers.segment M 4 p.2) (fs _ (List.get_mem _ _)) (segment_small M (Or.inl rfl) p.2)
      (probe p) (Prog.mem_each.1 hprobe p) (pf p)
  have B : ∀ p : Fin 28 × Fin 8, _ := fun p =>
    pair (arc p.1) (holds.covers.segment M 8 p.2) (as p.1) (segment_small M (Or.inr rfl) p.2)
      (bound p) (Prog.mem_each.1 hbound p) (bf p)
  have T : ∀ q, NonNegOrInf (top q) ∧ ((top q).IsFin → ∀ p : Fin 28 × Fin 8,
      ((bound p).1 q).IsFin ∧ ((bound p).1 q).val ≤ (top q).val) := by
    intro q
    have h := top_spec (Prog.mem_each.1 htop q) (fun k => (B (finProdFinEquiv.symm k)).1 q)
    refine ⟨h.1, fun f p => ?_⟩
    have w := h.2 f (finProdFinEquiv p)
    rwa [Equiv.symm_apply_apply] at w
  by_cases good : (∀ p q, ((probe p).1 q).IsFin) ∧ (∀ q, (top q).IsFin)
  swap
  · rw [if_neg good] at eb
    subst eb
    exact ⟨fun _ => ⟨(fun h => Float64Val.noConfusion h), fun h => h.elim⟩, fun ⟨_, h⟩ => h.elim⟩
  rw [if_pos good] at eb
  subst b
  refine ⟨fun q => (T q).1, fun _ => ⟨good.2, fun other o1 o2 => ?_⟩⟩
  -- the covers, with the variable of the axis
  have main : ∀ (X Y : ℂ → ℂ), (∀ v, (if axis = 0 then v else (other : ℂ)) = X v) →
      (∀ v, (if axis = 0 then (other : ℂ) else v) = Y v) → Differentiable ℂ X → Differentiable ℂ Y →
      (∀ v, X (conj v) = conj (X v)) → (∀ v, Y (conj v) = conj (Y v)) →
      ∃ U : Set ℂ, IsOpen U ∧ ellipseSet rho ⊆ U ∧ (∀ v ∈ U, ∃ b' : Fin 12 → ℝ, BoundsAt A b' (X v) (Y v)) ∧
        ∀ v ∈ ellipseSet rho, BoundsAt A (fun q => (top q).val) (X v) (Y v) := by
    intro X Y eX eY dX dY cX cY
    refine conclude A F rho rho1 X Y dX dY cX cY _ (fun v hv him => ?_) (fun v hv him => ?_)
    · have quad := inside_quad rho rho1 v hv
      obtain ⟨d, hd, enc, -⟩ := (holds.covers.ellipse_fill.contract M held.1 In_rho.2.1 In_rho.2.2 near
        (Or.inl rfl) (Or.inl rfl) hfill).2 v.re v.im him quad
      obtain ⟨n, hn⟩ := List.mem_iff_get.1 hd
      obtain ⟨k, kenc, -⟩ := seg4.2.2.2 other o1 o2
      have h := (P (n, k)).2 (good.1 (n, k)) v other (by rw [hn]; simpa using enc) kenc
      rw [eX, eY] at h
      exact ((boundsAt_iff A F.no_polar _ _ _).1 h).1
    · obtain ⟨θ, t0, t1, ev⟩ := level_param rho rho1 v hv him
      obtain ⟨n, enc⟩ := (holds.covers.ellipse_boundary.contract M held.1 In_rho.2.1 In_rho.2.2 near
        (Or.inr rfl) harc).2 θ t0 t1
      rw [← ev] at enc
      obtain ⟨k, kenc, -⟩ := seg8.2.2.2 other o1 o2
      have fin : ∀ q, ((bound (n, k)).1 q).IsFin := fun q => ((T q).2 (good.2 q) (n, k)).1
      have h := (B (n, k)).2 fin v other enc kenc
      rw [eX, eY] at h
      exact ⟨_, fun q => ((T q).2 (good.2 q) (n, k)).2, h⟩
  by_cases ax : axis = 0
  · simp only [ax, if_true]
    exact main (fun v => v) (fun _ => (other : ℂ)) (fun v => if_pos ax) (fun v => if_pos ax) differentiable_id
      (differentiable_const _) (fun _ => rfl) (fun _ => (conj_ofReal _).symm)
  · simp only [ax, if_false]
    exact main (fun _ => (other : ℂ)) (fun v => v) (fun v => if_neg ax) (fun v => if_neg ax)
      (differentiable_const _) differentiable_id (fun _ => (conj_ofReal _).symm) (fun _ => rfl)

end holds.enclosures

#print axioms holds.enclosures.HoldErrors._bounds.contract
