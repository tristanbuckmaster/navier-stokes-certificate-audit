import Audit.holds.covers
import Audit.Common.HoldCoverEnds
import Batteries.Tactic.OpenPrivate

/-!
# `holds/covers.py`, `pieces`: the origin cells

Page `holds/covers.md`, `pieces`, (a). `pieces.contract` has the cells that are not origin cells; `_origin_pieces` is
modelled in `Common/OriginPieces.lean` (marks and rows). Here the two are joined: every point of `B ∩ M_0j`, for a box
with the origin as corner, is in the image of a row of the result of `pieces`.
-/

open NSOrbit NSOrbit.KitFloat Common Assume
open private holds.covers.pieces.ranges holds.covers.pieces.radii from Audit.holds.covers

namespace holds.covers

private lemma lt_val {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) : Float64Val.lt a b ↔ a.val < b.val := by
  cases a <;> first | exact ha.elim | (cases b <;> first | exact hb.elim | rfl)

/-- The curve `hi` of a row of a polar piece (kinds 0, 3, 4 of a curve). -/
noncomputable def pieces.polarCurve (f : ℕ × Float64Val) (v : ℝ) : ℝ :=
  if f.1 = 0 then f.2.val else if f.1 = 3 then f.2.val / Real.cos v else f.2.val / Real.sin v

/-- The map `Φ` of a polar row whose curve `lo` is 0, with `u0 = 0`, `u1 = 1`. -/
noncomputable def pieces.polarMap (row : pieces.Row) (s1 s2 : ℝ) : ℝ × ℝ :=
  let v := (row.a.val + row.b.val) / 2 + s1 * (row.b.val - row.a.val) / 2
  let w := pieces.polarCurve row.hi v * ((1 + s2) / 2)
  (w * Real.cos v, w * Real.sin v)

/-- What the call `_origin_pieces(0, j, x_a, x_b, outer, r2, z2, out)` appends: there are marks of the model of
`OriginPieces.lean` for this `r2` and `outer`, the two ends hold the arc sines (`ends_cover`), every mark below the
last is at most `pi/2 - 10^-8` (page, "Why"), and each pair of marks has a row of the model (one choice of the held
values, the one of the program) that is a row of the result. -/
def pieces.OriginRows (r2 xa xb outer : ℝ) (j : ℕ) (rows : List pieces.Row) : Prop :=
  ∃ M : OriginPieces.Marks, M.r2 = r2 ∧ M.outer = outer ∧ M.lo ≤ Real.arcsin xa ∧ Real.arcsin xb ≤ M.hi ∧
    (∀ x ∈ M.marks, x < M.hi → x ≤ Real.pi / 2 - 1 / 10 ^ 8) ∧
    ∀ e ∈ M.marks.zip M.marks.tail, ∃ R : OriginPieces.Row M.r2 M.outer, R.a = e.1 ∧ R.b = e.2 ∧
      ∃ row ∈ rows, row.i = 0 ∧ row.j = j ∧ row.kind = 2 ∧
        row.a.val = R.a ∧ row.b.val = R.b ∧ row.lo.2.val = 0 ∧ row.hi.1 = R.kind ∧ row.hi.2.val = R.c

/-- **`pieces`, the origin cells.** A box `[0, r2] × [0, z2]` with `r2 = z2`; `origin` is the call of
`_origin_pieces`. -/
theorem pieces.contract_origin (M : ArithModel) {r1 r2 z1 z2 sqrt2 : Float64Val} {mesh : pieces.Mesh}
    {R : ℕ → ℝ} (g : pieces.Good mesh R r1 r2 z1 z2) {origin : ℕ → ℕ → Prog (List pieces.Row)}
    {coverInterval : pieces.CoverCall} {out : List pieces.Row}
    (mem : out ∈ holds.covers.pieces M mesh r1 r2 z1 z2 sqrt2 origin coverInterval)
    (r10 : r1.val = 0) (z10 : z1.val = 0) (square : r2.val = z2.val) {j : ℕ} (hj : j < mesh.nx) (one : 1 < mesh.nr)
    (orows : ∀ rows ∈ origin 0 j, pieces.OriginRows r2.val (mesh.xk j).val (mesh.xk (j + 1)).val
      (M.mul_rn (mesh.rk 1) (pieces.up M)).val j rows)
    {ρ z : ℝ} (ρ0 : 0 ≤ ρ) (ρ2 : ρ ≤ r2.val) (ζ0 : 0 ≤ z) (ζ2 : z ≤ z2.val)
    (R_hi : Real.sqrt (ρ ^ 2 + z ^ 2) ≤ R 1)
    (x_lo : (mesh.xk j).val * Real.sqrt (ρ ^ 2 + z ^ 2) ≤ z)
    (x_hi : z ≤ (mesh.xk (j + 1)).val * Real.sqrt (ρ ^ 2 + z ^ 2)) :
    ∃ row ∈ out, row.i = 0 ∧ row.j = j ∧ row.kind = 2 ∧ row.lo.2.val = 0 ∧ ∃ s1 s2 : ℝ,
      -1 ≤ s1 ∧ s1 ≤ 1 ∧ -1 ≤ s2 ∧ s2 ≤ 1 ∧ pieces.polarMap row s1 s2 = (ρ, z) := by
  classical
  have r20 : 0 < r2.val := r10 ▸ g.box_r.2
  have z20 : 0 < z2.val := z10 ▸ g.box_z.2
  unfold holds.covers.pieces at mem
  obtain ⟨h1, m1, mem⟩ := Prog.mem_bind.1 mem
  obtain ⟨h2, m2, mem⟩ := Prog.mem_bind.1 mem
  obtain ⟨h3, m3, mem⟩ := Prog.mem_bind.1 mem
  obtain ⟨h4, m4, mem⟩ := Prog.mem_bind.1 mem
  obtain ⟨_, _, mem⟩ := Prog.mem_bind.1 mem
  obtain ⟨_, outer_ok, mem⟩ := Prog.mem_bind.1 mem
  obtain ⟨cells, hcells, e⟩ := Prog.mem_bind.1 mem
  have eq := Prog.mem_pure.1 e
  -- the ranges of lines 81-82 at the point `(0, z2)`
  have rg := holds.covers.pieces.ranges M g m1 m2 m3 m4 (ρ := r1.val) (z := z2.val) le_rfl g.box_r.2.le
    g.box_z.2.le le_rfl
  have eR : Real.sqrt (r1.val ^ 2 + z2.val ^ 2) = z2.val := by
    rw [r10]; simp [Real.sqrt_sq z20.le]
  simp only [eR] at rg
  obtain ⟨lof, hif, xlf, xhf, r_lo, r_hi, xr⟩ := rg
  obtain ⟨_, x_hi'⟩ := xr z20
  set r_lo_ := M.mul_rn h1 (pieces.down M)
  set r_hi_ := M.mul_rn h2 (pieces.up M)
  set x_lo_ := M.mul_rn (M.div_rn z1 h3) (pieces.down M)
  set x_hi_ := M.mul_rn (M.div_rn z2 h4) (pieces.up M)
  have hu0 := u_nonneg
  have hus : u ≤ 1 / 10000 := le_trans u_le (by norm_num)
  -- the knots
  have rk0 : (mesh.rk 0).IsFin ∧ (mesh.rk 0).val = 0 := by
    have h := g.rk_fin 0 (by omega)
    refine ⟨h.1, ?_⟩
    have := h.2
    rw [g.R0] at this
    simpa using this
  have rk_nonneg : ∀ k < mesh.nr, 0 ≤ (mesh.rk k).val := fun k hk => rk0.2 ▸ g.rk_mono 0 k (Nat.zero_le k) hk
  have hr : 0 < r_hi_.val := by
    have : 0 < z2.val * (1 + 700 * u) := mul_pos z20 (by linarith)
    linarith
  have zlo : r_lo_.val ≤ 0 := by
    have h0 : Real.sqrt (r1.val ^ 2 + z1.val ^ 2) = 0 := by rw [r10, z10]; simp
    have rg0 := holds.covers.pieces.ranges M g m1 m2 m3 m4 (ρ := r1.val) (z := z1.val) le_rfl g.box_r.2.le
      le_rfl g.box_z.2.le
    simp only [h0, zero_mul] at rg0
    exact rg0.2.2.2.2.1
  have I0 : (0 : ℕ) ∈ Finset.Ico (searchsorted mesh.rk (mesh.nr + 1) r_lo_ - 1)
      (searchsorted mesh.rk (mesh.nr + 1) r_hi_) := by
    rw [Finset.mem_Ico]
    have low : searchsorted mesh.rk (mesh.nr + 1) r_lo_ ≤ 1 := by
      unfold searchsorted
      refine le_trans (Finset.card_le_card (t := {mesh.nr}) fun k hk => ?_) (by simp)
      rw [Finset.mem_filter, Finset.mem_range] at hk
      rw [Finset.mem_singleton]
      by_contra h
      have kn : k < mesh.nr := by omega
      have fk := (g.rk_fin k kn).1
      have lt : (mesh.rk k).val < r_lo_.val := (lt_val fk lof).1 hk.2
      have := rk_nonneg k kn
      linarith
    have high : 0 < searchsorted mesh.rk (mesh.nr + 1) r_hi_ := by
      unfold searchsorted
      refine Finset.card_pos.2 ⟨0, ?_⟩
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      exact (lt_val rk0.1 hif).2 (rk0.2 ▸ hr)
    omega
  have xk_nonneg : ∀ k ≤ mesh.nx, 0 ≤ (mesh.xk k).val := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, g.x0]
    · have := g.x_inc 0 k h hk; rw [g.x0] at this; exact this.le
  have xj1 : (mesh.xk j).val < 1 := g.x1 ▸ g.x_inc j mesh.nx hj le_rfl
  have J0 : j ∈ Finset.Ico (searchsorted mesh.xk (mesh.nx + 1) x_lo_ - 1)
      (min (searchsorted mesh.xk (mesh.nx + 1) x_hi_) mesh.nx) := by
    rw [Finset.mem_Ico]
    have xlo0 : x_lo_.val ≤ 0 := by
      have rg1 := holds.covers.pieces.ranges M g m1 m2 m3 m4 (ρ := r2.val) (z := z1.val) g.box_r.2.le le_rfl
        le_rfl g.box_z.2.le
      have e1 : Real.sqrt (r2.val ^ 2 + z1.val ^ 2) = r2.val := by
        rw [z10]; simp [Real.sqrt_sq r20.le]
      simp only [e1] at rg1
      have := (rg1.2.2.2.2.2.2 r20).1
      rwa [z10, zero_div] at this
    have low : searchsorted mesh.xk (mesh.nx + 1) x_lo_ = 0 := by
      unfold searchsorted
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro k hk lt
      have kn : k ≤ mesh.nx := by rw [Finset.mem_range] at hk; omega
      have h := (lt_val (g.xk_fin k kn) xlf).1 lt
      have := xk_nonneg k kn
      linarith
    refine ⟨by omega, lt_min ?_ hj⟩
    have big : 1 < x_hi_.val := by rwa [div_self z20.ne'] at x_hi'
    have sub : Finset.range (j + 1) ⊆
        (Finset.range (mesh.nx + 1)).filter fun k => Float64Val.lt (mesh.xk k) x_hi_ := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [Finset.mem_filter, Finset.mem_range]
      have kn : k ≤ mesh.nx := by omega
      refine ⟨by omega, (lt_val (g.xk_fin k kn) xhf).2 ?_⟩
      have le : (mesh.xk k).val ≤ (mesh.xk j).val := by
        rcases eq_or_lt_of_le (show k ≤ j by omega) with h | h
        · rw [h]
        · exact (g.x_inc k j h hj.le).le
      linarith
    have := Finset.card_le_card sub
    rw [Finset.card_range] at this
    exact this
  -- the call for the cell `(0, j)`
  have pm : ((0 : ℕ), j) ∈ Finset.Ico (searchsorted mesh.rk (mesh.nr + 1) r_lo_ - 1)
      (searchsorted mesh.rk (mesh.nr + 1) r_hi_) ×ˢ
      Finset.Ico (searchsorted mesh.xk (mesh.nx + 1) x_lo_ - 1)
        (min (searchsorted mesh.xk (mesh.nx + 1) x_hi_) mesh.nx) := Finset.mem_product.2 ⟨I0, J0⟩
  have call := Prog.mem_each.1 hcells ⟨(0, j), pm⟩
  unfold pieces.cell at call
  rw [if_pos ⟨rfl, r10, z10⟩] at call
  obtain ⟨O, Or2, Oouter, Olo, Ohi, Obelow, Orows⟩ := orows _ call
  -- `outer >= R 1`
  have ok0 := Prog.mem_each.1 outer_ok ⟨0, I0⟩
  rw [Prog.mem_require] at ok0
  have Rout : R 1 ≤ O.outer := by
    have ra := holds.covers.pieces.radii M g (i := 0) (by omega) ok0
    have h : R (0 + 1) ≤ (M.mul_rn (mesh.rk (0 + 1)) (pieces.up M)).val := by
      cases ra; assumption
    rw [Oouter]; exact h
  -- the point in polar coordinates
  set s := Real.sqrt (ρ ^ 2 + z ^ 2) with hs
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have ssq : s ^ 2 = ρ ^ 2 + z ^ 2 := Real.sq_sqrt (by positivity)
  have xa0 : 0 ≤ (mesh.xk j).val := xk_nonneg j hj.le
  have xb1 : (mesh.xk (j + 1)).val ≤ 1 := by
    rcases eq_or_lt_of_le (show j + 1 ≤ mesh.nx from hj) with h | h
    · rw [h, g.x1]
    · exact (g.x1 ▸ g.x_inc (j + 1) mesh.nx h le_rfl).le
  have ab : (mesh.xk j).val < (mesh.xk (j + 1)).val := g.x_inc j (j + 1) (by omega) hj
  obtain ⟨v, v1, v2, cv, sv⟩ : ∃ v, Real.arcsin (mesh.xk j).val ≤ v ∧ v ≤ Real.arcsin (mesh.xk (j + 1)).val ∧
      s * Real.cos v = ρ ∧ s * Real.sin v = z := by
    rcases eq_or_lt_of_le s0 with h | h
    · have h1 : ρ ^ 2 = 0 := le_antisymm (by rw [← h] at ssq; nlinarith [sq_nonneg z]) (sq_nonneg _)
      have h2 : z ^ 2 = 0 := le_antisymm (by rw [← h] at ssq; nlinarith [sq_nonneg ρ]) (sq_nonneg _)
      refine ⟨Real.arcsin (mesh.xk j).val, le_rfl, Real.monotone_arcsin ab.le, ?_, ?_⟩
      · rw [← h, zero_mul]; exact (pow_eq_zero_iff two_ne_zero |>.1 h1).symm
      · rw [← h, zero_mul]; exact (pow_eq_zero_iff two_ne_zero |>.1 h2).symm
    · have zs : z / s ≤ 1 := by
        rw [div_le_one h]; exact x_hi.trans (mul_le_of_le_one_left s0 xb1)
      have zs0 : 0 ≤ z / s := div_nonneg ζ0 s0
      have sinv : Real.sin (Real.arcsin (z / s)) = z / s := Real.sin_arcsin (by linarith) zs
      refine ⟨Real.arcsin (z / s), Real.monotone_arcsin ?_, Real.monotone_arcsin ?_, ?_, ?_⟩
      · rw [le_div_iff₀ h]; exact x_lo
      · rw [div_le_iff₀ h]; exact x_hi
      · rw [Real.cos_arcsin]
        have e : 1 - (z / s) ^ 2 = (ρ / s) ^ 2 := by
          rw [div_pow, div_pow, one_sub_div (pow_pos h 2).ne', ssq]
          ring
        rw [e, Real.sqrt_sq (div_nonneg ρ0 s0), mul_div_cancel₀ _ h.ne']
      · rw [sinv, mul_div_cancel₀ _ h.ne']
  obtain ⟨t, ht⟩ := O.first
  have last : (O.lo :: t).getLast (List.cons_ne_nil _ _) = O.hi := by
    have := O.last
    rw [ht, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at this
    exact Option.some.inj this
  obtain ⟨e', mem', e1, e2⟩ := OriginPieces.pairs_cover t O.lo O.hi v last O.lohi (Olo.trans v1) (v2.trans Ohi)
  have mem'' : e' ∈ O.marks.zip O.marks.tail := by rw [ht]; exact mem'
  obtain ⟨Rw, Ra, Rb, row, row_mem, ri, rj, rkind, ra, rb, rlo, rhk, rhc⟩ := Orows e' mem''
  have has : O.Has Rw := by
    unfold OriginPieces.Marks.Has
    rw [Ra, Rb]; exact mem''
  have av : Rw.a ≤ v := Ra ▸ e1
  have vb : v ≤ Rw.b := Rb ▸ e2
  have under : s ≤ Rw.hi v := OriginPieces.cover_row O Rw has Obelow v s av vb s0
    (R_hi.trans Rout) (by rw [cv, Or2]; exact ρ2) (by rw [sv, Or2, square]; exact ζ2)
  have lt : Rw.a < Rw.b := (OriginPieces.adj O Rw has).2.1
  refine ⟨row, ?_, ri, rj, rkind, rlo, ?_⟩
  · rw [eq]
    exact List.mem_flatMap.2 ⟨⟨(0, j), pm⟩, Finset.mem_toList.2 (Finset.mem_attach _ _), row_mem⟩
  have hv : pieces.polarCurve row.hi v = Rw.hi v := by
    unfold pieces.polarCurve OriginPieces.Row.hi
    rw [rhk, rhc]
  have h0 : 0 ≤ Rw.hi v := s0.trans under
  obtain ⟨y, y1, y2, ey⟩ : ∃ y, 0 ≤ y ∧ y ≤ 1 ∧ Rw.hi v * y = s := by
    rcases eq_or_lt_of_le h0 with h | h
    · exact ⟨0, le_rfl, zero_le_one, by rw [mul_zero]; exact le_antisymm s0 (h ▸ under)⟩
    · exact ⟨s / Rw.hi v, div_nonneg s0 h0, (div_le_one h).2 under, mul_div_cancel₀ _ h.ne'⟩
  have d : 0 < Rw.b - Rw.a := by linarith
  refine ⟨(2 * v - Rw.a - Rw.b) / (Rw.b - Rw.a), 2 * y - 1, ?_, ?_, by linarith, by linarith, ?_⟩
  · rw [le_div_iff₀ d]; linarith
  · rw [div_le_one d]; linarith
  have ev : (row.a.val + row.b.val) / 2 + (2 * v - Rw.a - Rw.b) / (Rw.b - Rw.a) * (row.b.val - row.a.val) / 2
      = v := by
    rw [ra, rb, div_mul_cancel₀ _ d.ne']; ring
  have ey2 : (1 + (2 * y - 1)) / 2 = y := by ring
  unfold pieces.polarMap
  simp only [ev, ey2, hv, ey, cv, sv]

/-- `OriginRows` can hold: `x_a = x_b = 0`, `r2 = outer = 1`, the marks `0` and `1/2`, one row. -/
example (half : Float64Val) (hh : half.val = 1 / 2) : pieces.OriginRows 1 0 0 1 0
    [{ i := 0, j := 0, kind := 2, a := float64Zero, b := half, lo := (0, float64Zero), hi := (0, float64One) }] := by
  have hu := u_nonneg
  have p3 := Real.pi_gt_three
  have c0 : 0 < Real.cos (1 / 4) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have s0 : 0 < Real.sin (1 / 4) := Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith)
  let M : OriginPieces.Marks :=
    { r2 := 1, outer := 1, lo := 0, hi := 1 / 2, th := Real.pi / 4, qh := 0, t1 := 0, t2 := 0, marks := [0, 1 / 2]
      r2pos := one_pos, outer0 := one_pos, lo1 := by norm_num, hi1 := by linarith, lohi := by norm_num
      hth := by rw [sub_self, abs_zero]; positivity
      hqh := fun h => absurd h (lt_irrefl _), ht1 := fun h => absurd h (lt_irrefl _)
      ht2 := fun h => absurd h (lt_irrefl _)
      sorted := by simp
      first := ⟨[1 / 2], rfl⟩
      last := rfl
      mem := fun x => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, lt_self_iff_false, false_and]
        constructor
        · rintro (rfl | rfl) <;> norm_num
        · rintro ⟨rfl | rfl | rfl, _, h⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · linarith }
  refine ⟨M, rfl, rfl, ?_, ?_, fun x hx h => ?_, fun e he => ?_⟩
  · simp [M]
  · simp [M]
  · rcases List.mem_cons.1 hx with rfl | hx
    · linarith
    · rw [List.mem_singleton.1 hx] at h; exact absurd h (lt_irrefl _)
  · have e0 : e = (0, 1 / 2) := by simpa [M] using he
    subst e0
    let Rw : OriginPieces.Row 1 1 :=
      { a := 0
        b := 1 / 2
        m := 1 / 4
        cm := Real.cos (1 / 4)
        sm := Real.sin (1 / 4)
        v3 := 1 / Real.cos (1 / 4)
        v4 := 1 / Real.sin (1 / 4)
        kind := 0
        c := 1
        hm := by rw [show (1 / 4 : ℝ) - (0 + 1 / 2) / 2 = 0 by norm_num, abs_zero]; exact hu
        hcm := by rw [sub_self, abs_zero]; positivity
        hsm := by rw [sub_self, abs_zero]; positivity
        h3 := by rw [sub_self, abs_zero]; positivity
        h4 := by rw [sub_self, abs_zero]; positivity
        choice := Or.inl ⟨rfl, (one_le_div c0).2 (Real.cos_le_one _), fun _ => (one_le_div s0).2 (Real.sin_le_one _)⟩
        hc := by
          rw [if_pos rfl]
          exact ⟨le_rfl, by linarith⟩ }
    refine ⟨Rw, rfl, rfl, _, List.mem_singleton_self _, rfl, rfl, rfl, ?_, ?_, ?_, rfl, ?_⟩
    all_goals dsimp only [Rw]
    · simp [float64Zero, Float64Val.val]
    · exact hh
    · simp [float64Zero, Float64Val.val]
    · simp [float64One, Float64Val.val]

end holds.covers

#print axioms holds.covers.pieces.contract_origin
