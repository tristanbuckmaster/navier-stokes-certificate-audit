import Audit.defect.ProjectedPiecesOutside
import Audit.defect.ProjectedPiecesRules

/-!
# `defect/projected.py`, pieces: what the second reading added

Page: `projected.md`, `ring_pieces` (lines 76-131) and `piece_rules` (lines 228-271).

* `defect.projected.ring_pieces.left_out_short`: the last part of conclusion 3. With at most `s` intervals that the
  test of line 108 leaves out, the number `1.1141e-13` can be replaced by `s · 1e-14 (1+u) + 12.6u`. The page uses
  this for very thin rings (`projected_defect`, *Why*).
* `defect.projected.ring_pieces.left_out_none`: a cell that passed the test of lines 86-87 can have **no mark**
  (`start > stop`, line 103, by the margin `TOL`). Then there is no interval, and the other theorems, which speak of a
  list of marks that is not empty, say nothing. Here: what is left out has the angle at most `12.6u`.

`ProjectedPiecesReaderRuns.lean` has the examples: the two calls have a result.

As in `ProjectedPiecesContract.lean` the marks of lines 93-103 stay outside Lean.
-/

open NSOrbit NSOrbit.KitFloat Common Real MeasureTheory

namespace defect.projected

namespace Pieces

/-! ### The intervals that are too short -/

/-- The number of pairs of neighbouring marks that the test `th1 - th0 < 1e-14` of line 108 leaves out. -/
noncomputable def shortCount (M : ArithModel) : List Float64Val → ℕ
  | a :: b :: rest =>
    (open Classical in if (M.sub_rn b a).lt (lit M (1 / 10 ^ 14)) then 1 else 0) + shortCount M (b :: rest)
  | _ => 0

lemma lt_fin {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) : a.lt b ↔ a.val < b.val := by
  obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin ha
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin hb
  exact Iff.rfl

/-- An interval left out by line 108 has the exact width at most `1e-14 (1+u)`. -/
lemma short_width (M : ArithModel) {t0 t1 : Float64Val} (m0 : MarkOk t0) (m1 : MarkOk t1)
    (w : (M.sub_rn t1 t0).lt (lit M (1 / 10 ^ 14))) : t1.val - t0.val ≤ 1 / 10 ^ 14 * (1 + u) := by
  have d := litv M (x := t1.val - t0.val) (by
    refine (abs_sub _ _).trans ((add_le_add m1.abs4 m0.abs4).trans ?_)
    exact le_trans (by norm_num : (4 : ℝ) + 4 ≤ 10 ^ 1) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have thr := litv M (x := 1 / 10 ^ 14) (by
    rw [abs_of_nonneg (by positivity)]
    exact le_trans (by norm_num : (1 : ℝ) / 10 ^ 14 ≤ 1) (one_le_pow₀ (by norm_num)))
  have tr := rn_two M (x := 1 / 10 ^ 14) (by norm_num)
  rw [sub_lit M m1.fin m0.fin, lt_fin d.1 thr.1, d.2, thr.2] at w
  refine le_trans ?_ tr.2
  by_contra k
  have k2 := rn_mono M (le_of_lt (lt_of_not_ge k))
  rw [rn_of_unbounded M (M.rn_mem _)] at k2
  exact absurd w (not_lt.2 k2)

lemma step_area_short (M : ArithModel) {H} (hH : HostOk H) {B inner outer inner' outer'}
    (ok : StepOk B inner outer) (sh : Shift inner outer inner' outer')
    {t0 t1 drop : Float64Val} (m0 : MarkOk t0) (m1 : MarkOk t1) (t01 : t0.val ≤ t1.val) (hd : PosInfty drop)
    {r} (h : r ∈ interval_step M H B inner outer t0 t1 drop) (f : r.2.IsFin) :
    (∫ θ in t0.val..t1.val, len B inner' outer' θ) ≤
      (r.1.toList.map (rowArea B inner' outer')).sum + (shortCount M [t0, t1] : ℝ) *
        (1 / 10 ^ 14 * (1 + u) * ellL B inner outer) + 10224 / 10000 * r.2.val * ellH B inner outer := by
  have hB := ok.box
  have L0 := ellL_nonneg ok
  have E0 := (ellH_pos hB ok.gap).le
  have sa := step_area M hH ok sh m0 m1 t01 hd h
  have dv : 0 ≤ r.2.val := by
    rcases sa.1 with ⟨-, k⟩ | k
    · exact k
    · rw [k] at f; exact f.elim
  have D0 : 0 ≤ 10224 / 10000 * r.2.val * ellH B inner outer := mul_nonneg (mul_nonneg (by norm_num) dv) E0
  have C0 : 0 ≤ 1 / 10 ^ 14 * (1 + u) * ellL B inner outer :=
    mul_nonneg (mul_nonneg (by positivity) (by linarith [u_nonneg])) L0
  by_cases w : (M.sub_rn t1 t0).lt (lit M (1 / 10 ^ 14))
  · have c : shortCount M [t0, t1] = 1 := by simp only [shortCount, if_pos w, add_zero]
    have h' : _ ∧ _ := h
    have e := h'.1 w
    rw [c]
    rw [e] at D0 ⊢
    simp only [Option.toList_none, List.map_nil, List.sum_nil, zero_add, Nat.cast_one, one_mul]
    have x := int_le_const hB inner' outer' (C := ellL B inner outer) t01
      (fun θ _ => len_le_ellL hB ok.inner_ok ok.gap sh θ)
    have y := mul_le_mul_of_nonneg_right (short_width M m0 m1 w) L0
    linarith
  have c : shortCount M [t0, t1] = 0 := by simp only [shortCount, if_neg w, add_zero]
  rw [c, Nat.cast_zero, zero_mul, add_zero]
  have wid := width_of M m0.fin m1.fin m0.abs4 m1.abs4 w
  have h' : _ ∧ _ := h
  obtain ⟨lo, lo_in, hi, hi_in, c1, c2⟩ := h'.2 w
  by_cases cc : (edge M H hi (middle M t0 t1).val).le (edge M H lo (middle M t0 t1).val)
  · obtain ⟨ends, tan0, e⟩ := c1 cc
    subst e
    have a := empty_area M hH ok sh lo_in hi_in m0 m1 wid cc ends tan0
    obtain ⟨cf, cle⟩ := (pymax_drop hd a.1).2.2 f
    simp only [Option.toList_none, List.map_nil, List.sum_nil, zero_add]
    exact (a.2 cf).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cle (by norm_num)) E0)
  · obtain ⟨-, e⟩ := c2 cc
    subst e
    simp only [Option.toList_some, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact le_add_of_nonneg_right D0

lemma marks_area_short (M : ArithModel) {H} (hH : HostOk H) {B inner outer inner' outer'}
    (ok : StepOk B inner outer) (sh : Shift inner outer inner' outer') :
    ∀ (l : List Float64Val) (a drop : Float64Val), (∀ t ∈ a :: l, MarkOk t) →
      (a :: l).Pairwise (fun x y => x.val ≤ y.val) → PosInfty drop →
      ∀ s ∈ pieces_loop M H B inner outer (a :: l) drop, s.2.IsFin →
        (∫ θ in a.val..((a :: l).getLast (by simp)).val, len B inner' outer' θ) ≤
          (s.1.map (rowArea B inner' outer')).sum + (shortCount M (a :: l) : ℝ) *
            (1 / 10 ^ 14 * (1 + u) * ellL B inner outer) +
            l.length * (10224 / 10000 * s.2.val * ellH B inner outer)
  | [], a, drop, _, _, _, s, h, _ => by
    have h : s = ([], drop) := h
    subst h
    simp [shortCount]
  | b :: rest, a, drop, mk, srt, hd, s, h, f => by
    obtain ⟨r, hr, s', hs', e⟩ := h
    have srt' := List.pairwise_cons.1 srt
    have ab : a.val ≤ b.val := srt'.1 b (by simp)
    have sa := step_area M hH ok sh (mk a (by simp)) (mk b (by simp)) ab hd hr
    have mk' : ∀ t ∈ b :: rest, MarkOk t := fun t ht => mk t (List.mem_cons_of_mem _ ht)
    have whole := marks_area M hH ok sh rest b r.2 mk' srt'.2 sa.1 s' hs'
    subst e
    have f' : s'.2.IsFin := f
    obtain ⟨rf, rle⟩ := drop_le sa.1 whole.2.1 f'
    have x := step_area_short M hH ok sh (mk a (by simp)) (mk b (by simp)) ab hd hr rf
    have y := marks_area_short M hH ok sh rest b r.2 mk' srt'.2 sa.1 s' hs' f'
    have mono : 10224 / 10000 * r.2.val * ellH B inner outer ≤ 10224 / 10000 * s'.2.val * ellH B inner outer :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left rle (by norm_num)) (ellH_pos ok.box ok.gap).le
    have count : shortCount M (a :: b :: rest) = shortCount M [a, b] + shortCount M (b :: rest) := by
      simp [shortCount]
    have last : (a :: b :: rest).getLast (by simp) = (b :: rest).getLast (by simp) :=
      List.getLast_cons (by simp)
    rw [last, count, ← intervalIntegral.integral_add_adjacent_intervals (len_int ok.box _ _ a.val b.val)
      (len_int ok.box _ _ b.val _)]
    simp only [List.map_append, List.sum_append, List.length_cons, Nat.cast_add, Nat.cast_one]
    have e1 : ∀ p q D : ℝ, (p + q) * D = p * D + q * D := fun p q D => add_mul p q D
    rw [e1, e1, one_mul]
    linarith only [x, y, mono]

end Pieces

open Pieces

/-- **`ring_pieces`, conclusion 3, last part**: at most `s0` intervals shorter than `1e-14`. -/
theorem ring_pieces.left_out_short (M : ArithModel) {H : Host} (hH : HostOk H) {B : Box} (hB : BoxOk B)
    {inner : Float64Val} (hin : RadOk inner) {outer : Option Float64Val}
    (hout : ∀ o, outer = some o → RadOk o ∧ inner.val < o.val) {inner' : ℝ} {outer' : Option ℝ}
    (sh : Shift inner outer inner' outer') {lo_c hi_c : Float64Val} (hit : Hit M H B inner outer lo_c hi_c)
    (a : Float64Val) (l : List Float64Val) (marks : ∀ t ∈ a :: l, MarkOk t)
    (sorted : (a :: l).Pairwise (fun x y => x.val ≤ y.val)) (n11 : l.length ≤ 11)
    (start : a.val = max lo_c.val (H.atan2 B.r0.val B.z1.val).val)
    (stop : ((a :: l).getLast (by simp)).val = min hi_c.val (H.atan2 B.r1.val B.z0.val).val)
    (s0 : ℕ) (few : shortCount M (a :: l) ≤ s0) (drop : Float64Val) (hd : PosInfty drop) :
    ∀ s ∈ pieces_loop M H B inner outer (a :: l) drop, s.2.IsFin →
      ∀ p q : ℝ, |p - lo_c.val| ≤ 63 / 10 * u → |q - hi_c.val| ≤ 63 / 10 * u → 0 ≤ p → p ≤ q → q ≤ π / 2 →
        ((∫ θ in p..q, len B inner' outer' θ) -
            (s.1.map fun r => ∫ θ in r.t0.val..r.t1.val, (Set.Icc p q).indicator (len B inner' outer') θ).sum) +
          (s.1.map fun r => ∫ θ in r.t0.val..r.t1.val, (Set.Icc p q)ᶜ.indicator (len B inner' outer') θ).sum ≤
          (s0 * (1 / 10 ^ 14) * (1 + u) + 126 / 10 * u) * ellL B inner outer +
            1127 / 100 * s.2.val * ellH B inner outer := by
  intro s hs fin p q hp hq p0 pq qpi
  have hu := u_nonneg
  have ok : StepOk B inner outer :=
    ⟨hB, hin, fun o h => (hout o h).1, fun o h => (hout o h).2, inner_of_hit M hH hB hin hit⟩
  have rows := loop_rows M H B inner outer l a drop sorted s hs
  have m := marks_area_short M hH ok sh l a drop marks sorted hd s hs fin
  have dv : 0 ≤ s.2.val := by
    rcases (marks_area M hH ok sh l a drop marks sorted hd s hs).1 with ⟨-, h⟩ | h
    · exact h
    · rw [h] at fin; exact fin.elim
  have E0 := (ellH_pos hB ok.gap).le
  have L0 := ellL_nonneg ok
  set z : ℝ := ((a :: l).getLast (by simp)).val with hz
  have az : a.val ≤ z := sorted_le_last l a sorted
  have rowin : ∀ r ∈ s.1, a.val ≤ r.t0.val ∧ r.t0.val ≤ r.t1.val ∧ r.t1.val ≤ z := by
    intro r hr
    obtain ⟨x0, x1, x2, d, x, hx, ex⟩ := rows.2.2 r hr
    have y := row_of hx ex
    have k0 := marks _ x1
    have k1 := marks _ x2
    have w := width_of M k0.fin k1.fin k0.abs4 k1.abs4 y.2.2.2.2.1
    have : (0 : ℝ) ≤ 9995 / 10 ^ 18 := by positivity
    exact ⟨x0, by linarith, le_last l a sorted _ x2⟩
  have rowArea_eq : s.1.map (rowArea B inner' outer') =
      s.1.map fun r => ∫ θ in r.t0.val..r.t1.val, len B inner' outer' θ := rfl
  rw [rowArea_eq, add_assoc] at m
  have e := ends_bound M hH ok sh a.val z az start stop s.1 rows.2.1 rowin _ m p q hp hq p0 pq qpi
  have few' : (shortCount M (a :: l) : ℝ) ≤ s0 := by exact_mod_cast few
  have c1 : (shortCount M (a :: l) : ℝ) * (1 / 10 ^ 14 * (1 + u) * ellL B inner outer) ≤
      s0 * (1 / 10 ^ 14 * (1 + u) * ellL B inner outer) :=
    mul_le_mul_of_nonneg_right few' (mul_nonneg (mul_nonneg (by positivity) (by linarith)) L0)
  have c2 : (l.length : ℝ) * (10224 / 10000 * s.2.val * ellH B inner outer) ≤
      11 * (10224 / 10000 * s.2.val * ellH B inner outer) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast n11) (mul_nonneg (mul_nonneg (by norm_num) dv) E0)
  have dE : 0 ≤ s.2.val * ellH B inner outer := mul_nonneg dv E0
  generalize ellL B inner outer = L at *
  generalize ellH B inner outer = E at *
  generalize s.2.val = D at *
  linarith only [e, c1, c2, dE,
    show ((s0 : ℝ) * (1 / 10 ^ 14) * (1 + u) + 126 / 10 * u) * L =
      s0 * (1 / 10 ^ 14 * (1 + u) * L) + 126 / 10 * u * L by ring,
    show 11 * (10224 / 10000 * D * E) = 112464 / 10000 * (D * E) by ring,
    show 1127 / 100 * D * E = 1127 / 100 * (D * E) by ring]

/-- **A cell with no mark** (`start > stop`): the length of the cell over the polar cell is at most what lies in an
angle of `12.6u`. No hypothesis on the four tests is needed. -/
theorem ring_pieces.left_out_none (M : ArithModel) {H : Host} (hH : HostOk H) {B : Box} (hB : BoxOk B)
    {inner : Float64Val} (hin : RadOk inner) {outer : Option Float64Val}
    (hout : ∀ o, outer = some o → RadOk o ∧ inner.val < o.val) {inner' : ℝ} {outer' : Option ℝ}
    (sh : Shift inner outer inner' outer') {lo_c hi_c : Float64Val}
    (empty : min hi_c.val (H.atan2 B.r1.val B.z0.val).val < max lo_c.val (H.atan2 B.r0.val B.z1.val).val)
    (p q : ℝ) (hp : |p - lo_c.val| ≤ 63 / 10 * u) (hq : |q - hi_c.val| ≤ 63 / 10 * u) (p0 : 0 ≤ p) (pq : p ≤ q)
    (qpi : q ≤ π / 2) :
    (∫ θ in p..q, len B inner' outer' θ) ≤ 126 / 10 * u * ellL B inner outer := by
  have hu := u_nonneg
  have gap : ∀ o, outer = some o → inner.val < o.val := fun o h => (hout o h).2
  have fL : ∀ θ, len B inner' outer' θ ≤ ellL B inner outer := fun θ => len_le_ellL hB hin gap sh θ
  have L0 : 0 ≤ ellL B inner outer := (len_nonneg _ _ _ 0).trans (fL 0)
  have fi : ∀ x y : ℝ, IntervalIntegrable (len B inner' outer') volume x y := fun x y => len_int hB _ _ x y
  obtain ⟨α0, α1, -, -⟩ := angle_facts hB.r0.nonneg (le_trans (by norm_num) hB.z1_ge : (0 : ℝ) ≤ B.z1.val)
    (Or.inr (lt_of_lt_of_le (by norm_num) hB.z1_ge))
  obtain ⟨β0, β1, -, -⟩ := angle_facts (le_trans (by norm_num) hB.r1_ge : (0 : ℝ) ≤ B.r1.val) hB.z0.nonneg
    (Or.inl (lt_of_lt_of_le (by norm_num) hB.r1_ge))
  have nα := abs_le.1 (held_close hH _ _ α0 α1)
  have nβ := abs_le.1 (held_close hH _ _ β0 β1)
  set α : ℝ := angle B.r0.val B.z1.val with hα
  set β : ℝ := angle B.r1.val B.z0.val with hβ
  have hp' := abs_le.1 hp
  have hq' := abs_le.1 hq
  have zero : ∀ x y : ℝ, x ≤ y → p ≤ x → y ≤ q → (y ≤ α ∨ β ≤ x) → (∫ θ in x..y, len B inner' outer' θ) = 0 := by
    intro x y xy px yq o
    have k : ∀ θ ∈ Set.Ioo x y, len B inner' outer' θ ≤ 0 := by
      intro θ h
      have θ0 : 0 < θ := lt_of_le_of_lt (p0.trans px) h.1
      have θ1 : θ < π / 2 := lt_of_lt_of_le h.2 (yq.trans qpi)
      refine le_of_eq (len_zero_out hB _ _ θ0 θ1 ?_)
      rcases o with o | o
      · exact Or.inl (lt_of_lt_of_le h.2 o)
      · exact Or.inr (lt_of_le_of_lt o h.1)
    have x1 := int_le_const hB inner' outer' xy k
    rw [mul_zero] at x1
    exact le_antisymm x1 (intervalIntegral.integral_nonneg xy fun θ _ => len_nonneg _ _ _ θ)
  set c1 : ℝ := max p (min q α) with hc1
  set c2 : ℝ := max c1 (min q β) with hc2
  have pc1 : p ≤ c1 := le_max_left _ _
  have c12 : c1 ≤ c2 := le_max_left _ _
  have c1q : c1 ≤ q := max_le pq (min_le_left _ _)
  have c2q : c2 ≤ q := max_le c1q (min_le_left _ _)
  have first : (∫ θ in p..c1, len B inner' outer' θ) = 0 := by
    rcases pc1.lt_or_eq with c | c
    swap
    · rw [← c, intervalIntegral.integral_same]
    have k : p < min q α := by
      by_contra k
      have e : c1 = p := max_eq_left (le_of_not_gt k)
      linarith
    have e : c1 = min q α := max_eq_right k.le
    exact zero p c1 pc1 le_rfl c1q (Or.inl (e.le.trans (min_le_right _ _)))
  have last : (∫ θ in c2..q, len B inner' outer' θ) = 0 := by
    rcases c2q.lt_or_eq with c | c
    swap
    · rw [c, intervalIntegral.integral_same]
    have k : min q β ≤ c2 := le_max_right _ _
    have βc : β ≤ c2 := by
      rcases le_total q β with d | d
      · rw [min_eq_left d] at k
        linarith
      · rwa [min_eq_right d] at k
    exact zero c2 q c2q (pc1.trans c12) le_rfl (Or.inr βc)
  have width : c2 - c1 ≤ 126 / 10 * u := by
    by_cases c : min q β ≤ c1
    · have e : c2 = c1 := max_eq_left c
      rw [e, sub_self]
      exact mul_nonneg (by norm_num) hu
    have c := lt_of_not_ge c
    have e : c2 = min q β := max_eq_right c.le
    have αq : α ≤ q := by
      by_contra k
      have k := lt_of_not_ge k
      have e1 : c1 = q := by rw [hc1, min_eq_left k.le, max_eq_right pq]
      linarith [min_le_left q β]
    have big : max p α ≤ c1 := by
      rw [hc1, min_eq_right αq]
    have up : min q β ≤ min hi_c.val (H.atan2 B.r1.val B.z0.val).val + 63 / 10 * u := by
      rw [← min_add_add_right]
      exact min_le_min (by linarith [hq'.2]) (by linarith [nβ.1])
    have low : max lo_c.val (H.atan2 B.r0.val B.z1.val).val - 63 / 10 * u ≤ max p α := by
      rw [sub_le_iff_le_add]
      refine max_le ?_ ?_
      · have := le_max_left p α
        linarith [hp'.1]
      · have := le_max_right p α
        linarith [nα.2]
    linarith
  have split : (∫ θ in p..q, len B inner' outer' θ) = (∫ θ in p..c1, len B inner' outer' θ) +
      (∫ θ in c1..c2, len B inner' outer' θ) + ∫ θ in c2..q, len B inner' outer' θ := by
    rw [intervalIntegral.integral_add_adjacent_intervals (fi _ _) (fi _ _),
      intervalIntegral.integral_add_adjacent_intervals (fi _ _) (fi _ _)]
  rw [split, first, last, zero_add, add_zero]
  exact (int_le_const hB _ _ c12 fun θ _ => fL θ).trans (mul_le_mul_of_nonneg_right width L0)

end defect.projected
