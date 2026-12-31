import Audit.defect.ProjectedPiecesEmpty

/-!
# `defect/projected.py`, `ring_pieces`, conclusion 3: the area of what is left out

Page: `projected.md`, `ring_pieces`, *Why*, steps 4 and 5.

* `step_area`: one pair of neighbouring marks, whatever the program does with it.
* `marks_area`: all pairs of neighbouring marks of one cell and one polar cell (the loop of lines 108-130).

Outside Lean: that the list of marks is the sorted set of lines 93-103. Here its properties are assumed (`MarkOk`
and sorted).
-/

open NSOrbit NSOrbit.KitFloat Common Real MeasureTheory

namespace defect.projected.Pieces

/-! ### One pair of neighbouring marks, and the loop over them -/

/-- `drop` is `≥ 0` or `+∞`. A smaller `drop` of an earlier call stays below. -/
lemma drop_le {a b : Float64Val} (ha : PosInfty a) (h : a.le b) (hb : b.IsFin) : a.IsFin ∧ a.val ≤ b.val := by
  rcases ha with ⟨af, -⟩ | rfl
  · exact ⟨af, (le_fin af hb).1 h⟩
  · exact absurd h (not_posInf_le hb)

lemma le_trans' {a b c : Float64Val} (h1 : a.le b) (h2 : b.le c) : a.le c := by
  cases a <;> cases b <;> cases c <;> simp [Float64Val.le] at h1 h2 ⊢
  exact h1.trans h2

lemma le_refl_pos {a : Float64Val} (h : PosInfty a) : a.le a := by
  rcases h with ⟨af, -⟩ | rfl
  · exact (le_fin af af).2 le_rfl
  · exact trivial

/-- The angle of a row. -/
noncomputable def rowArea (B : Box) (inner' : ℝ) (outer' : Option ℝ) (r : Row) : ℝ :=
  ∫ θ in r.t0.val..r.t1.val, len B inner' outer' θ

/-- What one pair of marks may leave out: a short interval, or an empty one. -/
noncomputable def leftOut (B : Box) (inner : Float64Val) (outer : Option Float64Val) (D : ℝ) : ℝ :=
  10001 / 10 ^ 18 * ellL B inner outer + 10224 / 10000 * D * ellH B inner outer

lemma ellL_nonneg {B inner outer} (ok : StepOk B inner outer) : 0 ≤ ellL B inner outer := by
  have d : 0 ≤ B.diag := Real.sqrt_nonneg _
  unfold ellL
  cases h : outer with
  | none => exact d
  | some o =>
    have g := ok.gap o h
    have i := ok.inner_ok.nonneg
    have o0 : 0 ≤ o.val := by linarith
    exact le_min (add_nonneg (by linarith) (mul_nonneg (mul_nonneg (by norm_num) u_nonneg) o0)) d

theorem step_area (M : ArithModel) {H} (hH : HostOk H) {B inner outer inner' outer'}
    (ok : StepOk B inner outer) (sh : Shift inner outer inner' outer')
    {t0 t1 drop : Float64Val} (m0 : MarkOk t0) (m1 : MarkOk t1) (t01 : t0.val ≤ t1.val) (hd : PosInfty drop)
    {r} (h : r ∈ interval_step M H B inner outer t0 t1 drop) :
    PosInfty r.2 ∧ drop.le r.2 ∧ (r.2.IsFin →
      (∫ θ in t0.val..t1.val, len B inner' outer' θ) ≤
        (r.1.toList.map (rowArea B inner' outer')).sum + leftOut B inner outer r.2.val) := by
  have hu := u_nonneg
  have hu1 := u_hi
  have hB := ok.box
  have L0 := ellL_nonneg ok
  have E0 := (ellH_pos hB ok.gap).le
  have t00 := m0.nonneg
  have out0 : ∀ D : ℝ, 0 ≤ D → 0 ≤ leftOut B inner outer D := fun D D0 =>
    add_nonneg (mul_nonneg (by positivity) L0) (mul_nonneg (mul_nonneg (by norm_num) D0) E0)
  have dv : ∀ d : Float64Val, PosInfty d → d.IsFin → 0 ≤ d.val := by
    intro d k f
    rcases k with ⟨-, k⟩ | k
    · exact k
    · rw [k] at f; exact f.elim
  have diff : |t1.val - t0.val| ≤ 10 ^ 300 := by
    refine (abs_sub _ _).trans ((add_le_add m1.abs4 m0.abs4).trans ?_)
    exact le_trans (by norm_num : (4 : ℝ) + 4 ≤ 10 ^ 1) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  by_cases w : (M.sub_rn t1 t0).lt (lit M (1 / 10 ^ 14))
  · have h' : _ ∧ _ := h
    have e := h'.1 w
    subst e
    refine ⟨hd, le_refl_pos hd, fun f => ?_⟩
    simp only [Option.toList_none, List.map_nil, List.sum_nil, zero_add]
    have d := litv M diff
    have thr := litv M (x := 1 / 10 ^ 14) (by
      rw [abs_of_nonneg (by positivity)]
      exact le_trans (by norm_num : (1 : ℝ) / 10 ^ 14 ≤ 1) (one_le_pow₀ (by norm_num)))
    have tr := rn_two M (x := 1 / 10 ^ 14) (by norm_num)
    rw [sub_lit M m1.fin m0.fin] at w
    have w' : (lit M (t1.val - t0.val)).val < (lit M (1 / 10 ^ 14)).val := by
      obtain ⟨x, hx, ex⟩ := exists_finite_of_isFin d.1
      obtain ⟨y, hy, ey⟩ := exists_finite_of_isFin thr.1
      rw [ex, ey] at w ⊢
      exact w
    rw [d.2, thr.2] at w'
    have short : t1.val - t0.val ≤ 10001 / 10 ^ 18 := by
      by_contra k
      have k := lt_of_not_ge k
      have k2 := rn_two M (x := t1.val - t0.val) (le_trans (by norm_num : (1 : ℝ) / 10 ^ 250 ≤ 10001 / 10 ^ 18) k.le)
      have a : (10001 : ℝ) / 10 ^ 18 * (1 - u) ≤ (t1.val - t0.val) * (1 - u) :=
        mul_le_mul_of_nonneg_right k.le (by linarith)
      have b : (1 : ℝ) / 10 ^ 14 * (1 + u) ≤ 10001 / 10 ^ 18 * (1 - u) := by
        have c : (10003 : ℝ) * (1112 / 10 ^ 19) ≤ 1 / 10000 := by norm_num
        linarith
      exact absurd w' (not_lt.2 (tr.2.trans (b.trans (a.trans k2.1))))
    have x := int_le_const hB inner' outer' (C := ellL B inner outer) t01
      (fun θ _ => len_le_ellL hB ok.inner_ok ok.gap sh θ)
    refine x.trans ?_
    unfold leftOut
    exact (mul_le_mul_of_nonneg_right short L0).trans
      (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) (dv _ hd f)) E0))
  have wid := width_of M m0.fin m1.fin m0.abs4 m1.abs4 w
  have h' : _ ∧ _ := h
  obtain ⟨lo, lo_in, hi, hi_in, c1, c2⟩ := h'.2 w
  by_cases c : (edge M H hi (middle M t0 t1).val).le (edge M H lo (middle M t0 t1).val)
  · obtain ⟨ends, tan0, e⟩ := c1 c
    subst e
    have a := empty_area M hH ok sh lo_in hi_in m0 m1 wid c ends tan0
    have p := pymax_drop hd a.1
    refine ⟨p.1, p.2.1, fun f => ?_⟩
    simp only [Option.toList_none, List.map_nil, List.sum_nil, zero_add]
    obtain ⟨cf, cle⟩ := p.2.2 f
    refine (a.2 cf).trans ?_
    unfold leftOut
    refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (by positivity) L0))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cle (by norm_num)) E0
  · obtain ⟨-, e⟩ := c2 c
    subst e
    refine ⟨hd, le_refl_pos hd, fun f => ?_⟩
    simp only [Option.toList_some, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact le_add_of_nonneg_right (out0 _ (dv _ hd f))

/-- Lines 108-130: all pairs of neighbouring marks, in order. The result is the list of new rows and `drop`. -/
noncomputable def pieces_loop (M : ArithModel) (H : Host) (B : Box) (inner : Float64Val)
    (outer : Option Float64Val) : List Float64Val → Float64Val → Prog (List Row × Float64Val)
  | a :: b :: rest, drop =>
    Prog.any fun s => ∃ r ∈ interval_step M H B inner outer a b drop,
      ∃ s' ∈ pieces_loop M H B inner outer (b :: rest) r.2, s = (r.1.toList ++ s'.1, s'.2)
  | _, drop => Prog.any fun s => s = ([], drop)

lemma sorted_le_last : ∀ (l : List Float64Val) (a : Float64Val),
    (a :: l).Pairwise (fun x y => x.val ≤ y.val) → a.val ≤ ((a :: l).getLast (by simp)).val
  | [], _, _ => by simp
  | b :: rest, a, h => by
    have h' := List.pairwise_cons.1 h
    rw [List.getLast_cons (by simp)]
    exact (h'.1 b (by simp)).trans (sorted_le_last rest b h'.2)

/-- **Conclusion 3, the angles between the first and the last mark.** -/
theorem marks_area (M : ArithModel) {H} (hH : HostOk H) {B inner outer inner' outer'}
    (ok : StepOk B inner outer) (sh : Shift inner outer inner' outer') :
    ∀ (l : List Float64Val) (a drop : Float64Val), (∀ t ∈ a :: l, MarkOk t) →
      (a :: l).Pairwise (fun x y => x.val ≤ y.val) → PosInfty drop →
      ∀ s ∈ pieces_loop M H B inner outer (a :: l) drop,
        PosInfty s.2 ∧ drop.le s.2 ∧ (s.2.IsFin →
          (∫ θ in a.val..((a :: l).getLast (by simp)).val, len B inner' outer' θ) ≤
            (s.1.map (rowArea B inner' outer')).sum + l.length * leftOut B inner outer s.2.val)
  | [], a, drop, _, _, hd, s, h => by
    have h : s = ([], drop) := h
    subst h
    refine ⟨hd, le_refl_pos hd, fun _ => ?_⟩
    simp
  | b :: rest, a, drop, mk, srt, hd, s, h => by
    obtain ⟨r, hr, s', hs', e⟩ := h
    have srt' := List.pairwise_cons.1 srt
    have ab : a.val ≤ b.val := srt'.1 b (by simp)
    have sa := step_area M hH ok sh (mk a (by simp)) (mk b (by simp)) ab hd hr
    have ih := marks_area M hH ok sh rest b r.2 (fun t ht => mk t (List.mem_cons_of_mem _ ht)) srt'.2 sa.1 s' hs'
    subst e
    refine ⟨ih.1, le_trans' sa.2.1 ih.2.1, fun f => ?_⟩
    have f' : s'.2.IsFin := f
    obtain ⟨rf, rle⟩ := drop_le sa.1 ih.2.1 f'
    have x := sa.2.2 rf
    have y := ih.2.2 f'
    have mono : leftOut B inner outer r.2.val ≤ leftOut B inner outer s'.2.val := by
      unfold leftOut
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left rle (by norm_num))
        (ellH_pos ok.box ok.gap).le)
    have last : (a :: b :: rest).getLast (by simp) = (b :: rest).getLast (by simp) :=
      List.getLast_cons (by simp)
    rw [last, ← intervalIntegral.integral_add_adjacent_intervals (len_int ok.box _ _ a.val b.val)
      (len_int ok.box _ _ b.val _)]
    simp only [List.map_append, List.sum_append, List.length_cons, Nat.cast_add, Nat.cast_one]
    have e : ((rest.length : ℝ) + 1) * leftOut B inner outer s'.2.val =
        rest.length * leftOut B inner outer s'.2.val + leftOut B inner outer s'.2.val := by ring
    rw [e]
    linarith

end defect.projected.Pieces

namespace defect.projected

open Pieces

/-- `ring_pieces` for one ring, one cell and one polar cell: the four comparisons of lines 86-87, then the loop of
lines 108-130 over the marks. The marks (lines 93-103) are an argument: how the program forms and sorts them is not
modelled. -/
noncomputable def ring_pieces (M : ArithModel) (H : Host) (B : Box) (inner : Float64Val) (outer : Option Float64Val)
    (lo_c hi_c : Float64Val) (marks : List Float64Val) (drop : Float64Val) : Prog (List Row × Float64Val) :=
  open Classical in
  if Hit M H B inner outer lo_c hi_c then pieces_loop M H B inner outer marks drop
  else Prog.any fun s => s = ([], drop)

end defect.projected
