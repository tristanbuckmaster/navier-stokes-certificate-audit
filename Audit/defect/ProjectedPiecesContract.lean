import Audit.defect.ProjectedPiecesArea

/-!
# `defect/projected.py`, `ring_pieces`: the contract for one cell and one polar cell

Page: `projected.md`, `ring_pieces`. `defect.projected.ring_pieces.contract` is conclusions 2, 3 and 4 for one ring,
one cell `K` and one polar cell. Conclusion 1 is `ring_pieces.touch_complete` (`ProjectedPiecesTouch.lean`).

* The program for the pair is `defect.projected.ring_pieces` (`ProjectedPiecesArea.lean`): the four comparisons of
  lines 86-87 (`Hit`) and then `pieces_loop`, the step of lines 108-130 (`interval_step`) on each pair of
  neighbouring marks.
* **Outside Lean:** the marks of lines 93-103 as a set and their sorting. Assumed of them: they are sorted, they lie
  in `[start, stop]`, `start = max(lo_c, first)` is the first and `stop = min(hi_c, last)` the last, there are at most
  12, each is a finite number in `{0} ∪ [1e-100, π/2 + 6.3u]`. The loops over cells and polar cells and `touch`.
* Constants, compared with the page: in conclusion 2 the page's `e` and `1.1e-12`; in conclusion 3 the page's
  `1.1141e-13` and `11.27`. The last part of conclusion 3 (at most `s` short intervals), the polar cells with no
  mark and a run which keeps a row are in `ProjectedPiecesReader.lean`. Conclusion 3 is stated here with `len` over `[p, q]` minus the whole rows, plus once the
  ends between `[p, q]` and the marks. The page's sum of the two areas is `ring_pieces.left_out`
  (`ProjectedPiecesOutside.lean`); use that one for the page.
-/

open NSOrbit NSOrbit.KitFloat Common Real MeasureTheory

namespace defect.projected

open Pieces

/-- The number `e` of conclusion 2. -/
noncomputable def ring_pieces.e (B : Box) : ℝ := B.far * ((1 / 10 ^ 12 + 16 * u) * (1001 / 1000))

namespace Pieces

/-- The rows of the loop: each comes from one pair of neighbouring marks, and their intervals follow each other. -/
lemma loop_rows (M : ArithModel) (H : Host) (B : Box) (inner : Float64Val) (outer : Option Float64Val) :
    ∀ (l : List Float64Val) (a drop : Float64Val), (a :: l).Pairwise (fun x y => x.val ≤ y.val) →
      ∀ s ∈ pieces_loop M H B inner outer (a :: l) drop,
        s.1.length ≤ l.length ∧ s.1.Pairwise (fun r r' => r.t1.val ≤ r'.t0.val) ∧
          ∀ row ∈ s.1, a.val ≤ row.t0.val ∧ row.t0 ∈ a :: l ∧ row.t1 ∈ a :: l ∧
            ∃ d r, r ∈ interval_step M H B inner outer row.t0 row.t1 d ∧ r.1 = some row
  | [], a, drop, _, s, h => by
    have h : s = ([], drop) := h
    subst h
    simp
  | b :: rest, a, drop, srt, s, h => by
    obtain ⟨r, hr, s', hs', e⟩ := h
    have srt' := List.pairwise_cons.1 srt
    have ab : a.val ≤ b.val := srt'.1 b (by simp)
    have ih := loop_rows M H B inner outer rest b r.2 srt'.2 s' hs'
    subst e
    have head : ∀ row ∈ r.1.toList, row.t0 = a ∧ row.t1 = b ∧ r.1 = some row := by
      intro row h
      have h' : r.1 = some row := Option.mem_toList.1 h
      have x := row_of hr h'
      exact ⟨x.1, x.2.1, h'⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [List.length_append, List.length_cons]
      have : r.1.toList.length ≤ 1 := by cases r.1 <;> simp
      have := ih.1
      omega
    · rw [List.pairwise_append]
      refine ⟨by cases r.1 <;> simp, ih.2.1, fun x hx y hy => ?_⟩
      rw [(head x hx).2.1]
      exact (ih.2.2 y hy).1
    · intro row h
      rcases List.mem_append.1 h with h | h
      · obtain ⟨e0, e1, e2⟩ := head row h
        refine ⟨by rw [e0], by rw [e0]; simp, by rw [e1]; simp, drop, r, ?_, e2⟩
        rw [e0, e1]
        exact hr
      · obtain ⟨x0, x1, x2, x3⟩ := ih.2.2 row h
        exact ⟨ab.trans x0, List.mem_cons_of_mem _ x1, List.mem_cons_of_mem _ x2, x3⟩

/-- A ray that leaves the angles of the four corners has no radius in the cell. -/
lemma len_zero_out {B} (hB : BoxOk B) (i : ℝ) (o : Option ℝ) {θ : ℝ} (θ0 : 0 < θ) (θ1 : θ < π / 2)
    (out : θ < angle B.r0.val B.z1.val ∨ angle B.r1.val B.z0.val < θ) : len B i o θ = 0 := by
  have pi0 := Real.pi_pos
  have rr := hB.r0.nonneg
  have zz := hB.z0.nonneg
  have r1p : 0 < B.r1.val := lt_of_lt_of_le (by norm_num) hB.r1_ge
  have z1p : 0 < B.z1.val := lt_of_lt_of_le (by norm_num) hB.z1_ge
  have sp : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi θ0 (by linarith)
  have cp : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, θ1⟩
  unfold len
  rw [if_pos ⟨θ0.le, θ1.le⟩]
  refine max_eq_right (sub_nonpos.2 ?_)
  have hr : B.r0.val / Real.sin θ ≤ LoX B i θ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hz : B.z0.val / Real.cos θ ≤ LoX B i θ := le_trans (le_max_right _ _) (le_max_right _ _)
  rcases out with out | out
  · obtain ⟨a0, a1, sn, cs⟩ := angle_facts rr z1p.le (Or.inr z1p)
    have d0 : 0 < Real.sqrt (B.r0.val ^ 2 + B.z1.val ^ 2) :=
      Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos z1p 2))
    have neg : Real.sin (θ - angle B.r0.val B.z1.val) < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
    rw [Real.sin_sub, sn, cs, mul_div_assoc', mul_div_assoc', ← sub_div, div_neg_iff] at neg
    have k : Real.sin θ * B.z1.val < Real.cos θ * B.r0.val := by
      rcases neg with ⟨-, h⟩ | ⟨h, -⟩
      · exact absurd h (not_lt.2 d0.le)
      · linarith
    refine le_trans (le_trans (HiX_le_side B o θ).2 ?_) hr
    rw [div_le_div_iff₀ cp sp]
    linarith [show Real.sin θ * B.z1.val = B.z1.val * Real.sin θ by ring,
      show Real.cos θ * B.r0.val = B.r0.val * Real.cos θ by ring]
  · obtain ⟨a0, a1, sn, cs⟩ := angle_facts r1p.le zz (Or.inl r1p)
    have d0 : 0 < Real.sqrt (B.r1.val ^ 2 + B.z0.val ^ 2) :=
      Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (pow_pos r1p 2) (sq_nonneg _))
    have neg : Real.sin (angle B.r1.val B.z0.val - θ) < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
    rw [Real.sin_sub, sn, cs, div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, div_neg_iff] at neg
    have k : B.r1.val * Real.cos θ < B.z0.val * Real.sin θ := by
      rcases neg with ⟨-, h⟩ | ⟨h, -⟩
      · exact absurd h (not_lt.2 d0.le)
      · linarith
    refine le_trans (le_trans (HiX_le_side B o θ).1 ?_) hz
    rw [div_le_div_iff₀ sp cp]
    linarith

end Pieces

/-- **`ring_pieces`, conclusions 2, 3 and 4**, for one cell and one polar cell. `a :: l` are the marks. -/
theorem ring_pieces.contract (M : ArithModel) {H : Host} (hH : HostOk H) {B : Box} (hB : BoxOk B)
    {inner : Float64Val} (hin : RadOk inner) {outer : Option Float64Val}
    (hout : ∀ o, outer = some o → RadOk o ∧ inner.val < o.val) {inner' : ℝ} {outer' : Option ℝ}
    (sh : Shift inner outer inner' outer') {lo_c hi_c : Float64Val} (hit : Hit M H B inner outer lo_c hi_c)
    (a : Float64Val) (l : List Float64Val) (marks : ∀ t ∈ a :: l, MarkOk t)
    (sorted : (a :: l).Pairwise (fun x y => x.val ≤ y.val)) (n11 : l.length ≤ 11)
    (first : ∀ t ∈ a :: l, (H.atan2 B.r0.val B.z1.val).val ≤ t.val)
    (lastm : ∀ t ∈ a :: l, t.val ≤ (H.atan2 B.r1.val B.z0.val).val)
    (start : a.val = max lo_c.val (H.atan2 B.r0.val B.z1.val).val)
    (stop : ((a :: l).getLast (by simp)).val = min hi_c.val (H.atan2 B.r1.val B.z0.val).val)
    (drop : Float64Val) (hd : PosInfty drop) :
    ∀ s ∈ ring_pieces M H B inner outer lo_c hi_c (a :: l) drop,
      -- conclusion 4
      (PosInfty s.2 ∧ drop.le s.2) ∧
      -- conclusion 2
      (s.1.length ≤ 11 ∧ s.1.Pairwise (fun r r' => r.t1.val ≤ r'.t0.val)) ∧
      (∀ r ∈ s.1, r.lo ∈ below B inner ∧ r.hi ∈ above B outer ∧ r.t0.val + 9995 / 10 ^ 18 ≤ r.t1.val ∧
        ¬ (M.sub_rn r.t1 r.t0).lt (lit M (1 / 10 ^ 14)) ∧
        (r.lo.kind ≠ .const → 0 < r.lo.v.val) ∧ (r.hi.kind ≠ .const → 0 < r.hi.v.val) ∧
        (r.t1.val < π / 2 → (r.lo.kind = .zed → Real.tan r.t1.val ≤ 4000) →
          ∀ θ, r.t0.val ≤ θ → θ ≤ r.t1.val → 0 < θ →
            |sv r.lo θ - LoX B inner' θ| ≤ ring_pieces.e B ∧ |sv r.hi θ - HiX B outer' θ| ≤ ring_pieces.e B ∧
              sv r.lo θ ≤ sv r.hi θ + ring_pieces.e B ∧ sv r.lo θ ≤ B.far * (1 + 11 / 10 ^ 13) ∧
              sv r.hi θ ≤ B.far * (1 + 11 / 10 ^ 13))) ∧
      -- conclusion 3
      (s.2.IsFin → ∀ p q : ℝ, |p - lo_c.val| ≤ 63 / 10 * u → |q - hi_c.val| ≤ 63 / 10 * u → 0 ≤ p → p ≤ q →
        q ≤ π / 2 →
        ((∫ θ in p..q, len B inner' outer' θ) - (s.1.map (rowArea B inner' outer')).sum) +
          (max (p - a.val) 0 + max (((a :: l).getLast (by simp)).val - q) 0) * ellL B inner outer ≤
          11141 / 10 ^ 17 * ellL B inner outer + 1127 / 100 * s.2.val * ellH B inner outer) := by
  intro s hs
  rw [ring_pieces, if_pos hit] at hs
  have hu := u_nonneg
  have hu1 := u_hi
  have ok : StepOk B inner outer :=
    ⟨hB, hin, fun o h => (hout o h).1, fun o h => (hout o h).2, inner_of_hit M hH hB hin hit⟩
  have F0 := far_nonneg B
  have rows := loop_rows M H B inner outer l a drop sorted s hs
  have area := marks_area M hH ok sh l a drop marks sorted hd s hs
  have rowfacts : ∀ r ∈ s.1, r.lo ∈ below B inner ∧ r.hi ∈ above B outer ∧
      r.t0.val + 9995 / 10 ^ 18 ≤ r.t1.val ∧ Extremal M H B inner outer r.lo r.hi r.t0.val r.t1.val ∧
      MarkOk r.t0 ∧ MarkOk r.t1 ∧ ¬ (M.sub_rn r.t1 r.t0).lt (lit M (1 / 10 ^ 14)) := by
    intro r hr
    obtain ⟨-, m0, m1, d, x, hx, ex⟩ := rows.2.2 r hr
    have y := row_of hx ex
    have k0 := marks _ m0
    have k1 := marks _ m1
    exact ⟨y.2.2.1, y.2.2.2.1, width_of M k0.fin k1.fin k0.abs4 k1.abs4 y.2.2.2.2.1, y.2.2.2.2.2.1, k0, k1,
      y.2.2.2.2.1⟩
  refine ⟨⟨area.1, area.2.1⟩, ⟨rows.1.trans n11, rows.2.1⟩, fun r hr => ?_, fun fin p q hp hq p0 pq qpi => ?_⟩
  · obtain ⟨lin, hin', wid, ext, k0, k1, rwid⟩ := rowfacts r hr
    obtain ⟨-, m0, m1, -⟩ := rows.2.2 r hr
    have lpos : r.lo.kind ≠ .const → 0 < r.lo.v.val := by
      intro k
      rcases mem_below.1 lin with h | ⟨h0, h⟩ | ⟨h0, h⟩
      · rw [h] at k; exact absurd rfl k
      · rw [h]; exact h0
      · rw [h]; exact h0
    have hpos : r.hi.kind ≠ .const → 0 < r.hi.v.val := by
      intro k
      rcases mem_above.1 hin' with ⟨o, -, h⟩ | h | h
      · rw [h] at k; exact absurd rfl k
      · rw [h]; exact lt_of_lt_of_le (by norm_num) hB.r1_ge
      · rw [h]; exact lt_of_lt_of_le (by norm_num) hB.z1_ge
    refine ⟨lin, hin', wid, rwid, lpos, hpos, fun t1pi tanT θ θ0 θ1 θp => ?_⟩
    have w0 : r.t0.val ≤ r.t1.val := by
      have : (0 : ℝ) ≤ 9995 / 10 ^ 18 := by positivity
      linarith
    have e0 : EndOk r.t0.val := ⟨k0.low, lt_of_le_of_lt w0 t1pi⟩
    have e1 : EndOk r.t1.val := ⟨k1.low, t1pi⟩
    obtain ⟨below_le, above_ge, lohi, lofar, hifar, lo0, hi0⟩ := kept M hH hB hin (fun o h => (hout o h).1)
      lin hin' e0 e1 w0 (first _ m0) (lastm _ m1) ok.inner_far tanT ext θ0 θ1
    have i0 := hin.nonneg
    have iF : inner.val ≤ B.far * (101 / 100) := by
      refine ok.inner_far.trans (mul_le_mul_of_nonneg_left ?_ F0)
      norm_num
    have iu : 31 / 10 * u * inner.val ≤ B.far * (32 / 10 * u) := by
      have x := mul_le_mul_of_nonneg_left iF (show 0 ≤ 31 / 10 * u from mul_nonneg (by norm_num) hu)
      have y : 0 ≤ u * B.far := mul_nonneg hu F0
      linarith [show 31 / 10 * u * (B.far * (101 / 100)) = 3131 / 1000 * (u * B.far) by ring,
        show B.far * (32 / 10 * u) = 32 / 10 * (u * B.far) by ring]
    have ee : B.far * (1 / 10 ^ 12 + 17 * u) + B.far * (32 / 10 * u) ≤ ring_pieces.e B := by
      unfold ring_pieces.e
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ F0
      have k : (5 : ℝ) * (1112 / 10 ^ 19) ≤ 1 / 10 ^ 15 := by norm_num
      linarith
    have uB : 0 ≤ B.far * (32 / 10 * u) := mul_nonneg F0 (mul_nonneg (by norm_num) hu)
    have E0 : 0 ≤ B.far * (1 / 10 ^ 12 + 17 * u) :=
      mul_nonneg F0 (add_nonneg (by positivity) (mul_nonneg (by norm_num) hu))
    have lo_up : sv r.lo θ - LoX B inner' θ ≤ B.far * (32 / 10 * u) := by
      have x := LoX_ge (B := B) hin sh.inner lin θ
      have y : (if r.lo.kind = .const then 31 / 10 * u * inner.val else 0) ≤ B.far * (32 / 10 * u) := by
        split_ifs
        exacts [iu, uB]
      linarith
    have lo_dn : LoX B inner' θ ≤ sv r.lo θ + (B.far * (1 / 10 ^ 12 + 17 * u) + B.far * (32 / 10 * u)) := by
      unfold LoX
      refine max_le ?_ (max_le ?_ ?_)
      · have x : inner.val ≤ sv r.lo θ + B.far * (1 / 10 ^ 12 + 17 * u) :=
          below_le ⟨.const, inner⟩ (mem_below.2 (Or.inl rfl))
        have y := (abs_le.1 sh.inner).2
        linarith
      · by_cases h : 0 < B.r0.val
        · have x : B.r0.val / Real.sin θ ≤ sv r.lo θ + B.far * (1 / 10 ^ 12 + 17 * u) :=
            below_le ⟨.rho, B.r0⟩ (mem_below.2 (Or.inr (Or.inl ⟨h, rfl⟩)))
          linarith
        · have z : B.r0.val = 0 := le_antisymm (le_of_not_gt h) hB.r0.nonneg
          rw [z, zero_div]
          linarith
      · by_cases h : 0 < B.z0.val
        · have x : B.z0.val / Real.cos θ ≤ sv r.lo θ + B.far * (1 / 10 ^ 12 + 17 * u) :=
            below_le ⟨.zed, B.z0⟩ (mem_below.2 (Or.inr (Or.inr ⟨h, rfl⟩)))
          linarith
        · have z : B.z0.val = 0 := le_antisymm (le_of_not_gt h) hB.z0.nonneg
          rw [z, zero_div]
          linarith
    have hc : r.hi.kind = .const → r.hi.v.val = sv r.hi θ := by
      intro k
      unfold sv
      simp only [k]
    have hi_up : HiX B outer' θ - sv r.hi θ ≤ B.far * (32 / 10 * u) := by
      have x := HiX_le (B := B) sh hin' θ
      have y : (if r.hi.kind = .const then 31 / 10 * u * r.hi.v.val else 0) ≤ B.far * (32 / 10 * u) := by
        split_ifs with k
        swap
        · exact uB
        rw [hc k]
        have z := mul_le_mul_of_nonneg_left hifar (show 0 ≤ 31 / 10 * u from mul_nonneg (by norm_num) hu)
        have w : 31 / 10 * u * (B.far * (1 + 11 / 10 ^ 13)) ≤ B.far * (32 / 10 * u) := by
          have k' : (31 : ℝ) / 10 * (1 + 11 / 10 ^ 13) ≤ 32 / 10 := by norm_num
          have := mul_le_mul_of_nonneg_left k' (mul_nonneg hu F0)
          linarith [show 31 / 10 * u * (B.far * (1 + 11 / 10 ^ 13)) =
              u * B.far * (31 / 10 * (1 + 11 / 10 ^ 13)) by ring,
            show B.far * (32 / 10 * u) = u * B.far * (32 / 10) by ring]
        exact z.trans w
      linarith
    have hi_dn : sv r.hi θ - (B.far * (1 / 10 ^ 12 + 17 * u) + B.far * (32 / 10 * u)) ≤ HiX B outer' θ := by
      have sides : sv r.hi θ - (B.far * (1 / 10 ^ 12 + 17 * u) + B.far * (32 / 10 * u)) ≤
          min (B.r1.val / Real.sin θ) (B.z1.val / Real.cos θ) := by
        refine le_min ?_ ?_
        · have x : sv r.hi θ ≤ B.r1.val / Real.sin θ + B.far * (1 / 10 ^ 12 + 17 * u) :=
            above_ge ⟨.rho, B.r1⟩ (mem_above.2 (Or.inr (Or.inl rfl))) (fun _ => θp)
          linarith
        · have x : sv r.hi θ ≤ B.z1.val / Real.cos θ + B.far * (1 / 10 ^ 12 + 17 * u) :=
            above_ge ⟨.zed, B.z1⟩ (mem_above.2 (Or.inr (Or.inr rfl))) (fun k => by cases k)
          linarith
      unfold HiX
      have so := sh.outer
      cases houter : outer with
      | none =>
        rw [houter] at so
        cases ho' : outer' with
        | none => exact sides
        | some o' => rw [ho'] at so; exact so.elim
      | some o =>
        rw [houter] at so
        cases ho' : outer' with
        | none => rw [ho'] at so; exact so.elim
        | some o' =>
          rw [ho'] at so
          refine le_min ?_ sides
          have x : sv r.hi θ ≤ o.val + B.far * (1 / 10 ^ 12 + 17 * u) :=
            above_ge ⟨.const, o⟩ (mem_above.2 (Or.inl ⟨o, houter, rfl⟩)) (fun k => by cases k)
          have y := (abs_le.1 so).1
          have o0 := (hout o houter).1.nonneg
          have uF : 0 ≤ u * B.far := mul_nonneg hu F0
          by_cases big : o.val ≤ B.far * (101 / 100)
          · have z := mul_le_mul_of_nonneg_left big (show 0 ≤ 31 / 10 * u from mul_nonneg (by norm_num) hu)
            linarith [show 31 / 10 * u * (B.far * (101 / 100)) = 3131 / 1000 * (u * B.far) by ring,
              show B.far * (32 / 10 * u) = 32 / 10 * (u * B.far) by ring]
          · have big := lt_of_not_ge big
            have k : 31 / 10 * u ≤ 1 / 1000 := by
              have := mul_le_mul_of_nonneg_left hu1 (by norm_num : (0 : ℝ) ≤ 31 / 10)
              exact this.trans (by norm_num)
            have z := mul_le_mul_of_nonneg_right k o0
            have w : B.far * (1 + 11 / 10 ^ 13) ≤ B.far * (101 / 100) * (1 - 1 / 1000) := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left (by norm_num) F0
            linarith
    refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩, by linarith, lofar, hifar⟩
  · have dv : 0 ≤ s.2.val := by
      rcases area.1 with ⟨-, h⟩ | h
      · exact h
      · rw [h] at fin; exact fin.elim
    have E0 := (ellH_pos hB ok.gap).le
    have L0 := ellL_nonneg ok
    have m := area.2.2 fin
    set z : ℝ := ((a :: l).getLast (by simp)).val with hz
    have az : a.val ≤ z := sorted_le_last l a sorted
    obtain ⟨α0, α1, -, -⟩ := angle_facts hB.r0.nonneg (le_trans (by norm_num) hB.z1_ge : (0 : ℝ) ≤ B.z1.val)
      (Or.inr (lt_of_lt_of_le (by norm_num) hB.z1_ge))
    obtain ⟨β0, β1, -, -⟩ := angle_facts (le_trans (by norm_num) hB.r1_ge : (0 : ℝ) ≤ B.r1.val) hB.z0.nonneg
      (Or.inl (lt_of_lt_of_le (by norm_num) hB.r1_ge))
    have nα := abs_le.1 (held_near hH _ _ α0 α1)
    have nβ := abs_le.1 (held_near hH _ _ β0 β1)
    set α : ℝ := angle B.r0.val B.z1.val with hα
    set β : ℝ := angle B.r1.val B.z0.val with hβ
    have hp' := abs_le.1 hp
    have hq' := abs_le.1 hq
    set P : ℝ := max p α with hP
    set Q : ℝ := min q β with hQ
    have ε0 : 0 ≤ 63 / 10 * u + etaMin := add_nonneg (mul_nonneg (by norm_num) hu) etaMin_nonneg
    have η0 := etaMin_nonneg
    have low : max (a.val - P) 0 + max (p - a.val) 0 ≤ 63 / 10 * u + etaMin := by
      have x : a.val - P ≤ 63 / 10 * u + etaMin := by
        rw [start, sub_le_iff_le_add]
        refine max_le ?_ ?_
        · have := le_max_left p α
          rw [← hP] at this
          linarith [hp'.1]
        · have := le_max_right p α
          rw [← hP] at this
          linarith [nα.2]
      have y : p - a.val ≤ 63 / 10 * u + etaMin := by
        have := le_max_left lo_c.val (H.atan2 B.r0.val B.z1.val).val
        rw [← start] at this
        linarith [hp'.2]
      rcases le_total p a.val with c | c
      · rw [max_eq_right (sub_nonpos.2 c), add_zero]
        exact max_le x ε0
      · have : a.val - P ≤ 0 := by
          have := le_max_left p α
          rw [← hP] at this
          linarith
        rw [max_eq_right this, zero_add]
        exact max_le y ε0
    have high : max (Q - z) 0 + max (z - q) 0 ≤ 63 / 10 * u + etaMin := by
      have x : Q - z ≤ 63 / 10 * u + etaMin := by
        rw [stop, sub_le_comm]
        refine le_min ?_ ?_
        · have := min_le_left q β
          rw [← hQ] at this
          linarith [hq'.2]
        · have := min_le_right q β
          rw [← hQ] at this
          linarith [nβ.1]
      have y : z - q ≤ 63 / 10 * u + etaMin := by
        have := min_le_left hi_c.val (H.atan2 B.r1.val B.z0.val).val
        rw [← stop] at this
        linarith [hq'.1]
      rcases le_total z q with c | c
      · rw [max_eq_right (sub_nonpos.2 c), add_zero]
        exact max_le x ε0
      · have : Q - z ≤ 0 := by
          have := min_le_left q β
          rw [← hQ] at this
          linarith
        rw [max_eq_right this, zero_add]
        exact max_le y ε0
    -- what of `E` lies outside `[a, z]`
    have out : (∫ θ in p..q, len B inner' outer' θ) ≤ (∫ θ in a.val..z, len B inner' outer' θ) +
        (max (a.val - P) 0 + max (Q - z) 0) * ellL B inner outer := by
      have I0 : 0 ≤ ∫ θ in a.val..z, len B inner' outer' θ :=
        intervalIntegral.integral_nonneg az (fun θ _ => len_nonneg _ _ _ θ)
      have R0 : 0 ≤ (max (a.val - P) 0 + max (Q - z) 0) * ellL B inner outer :=
        mul_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _)) L0
      have zero : ∀ x y : ℝ, x ≤ y → p ≤ x → y ≤ q → (y ≤ α ∨ β ≤ x) →
          (∫ θ in x..y, len B inner' outer' θ) = 0 := by
        intro x y xy px yq out
        have k : ∀ θ ∈ Set.Ioo x y, len B inner' outer' θ ≤ 0 := by
          intro θ h
          have θ0 : 0 < θ := lt_of_le_of_lt (p0.trans px) h.1
          have θ1 : θ < π / 2 := lt_of_lt_of_le h.2 (yq.trans qpi)
          refine le_of_eq (len_zero_out hB _ _ θ0 θ1 ?_)
          rcases out with o | o
          · exact Or.inl (lt_of_lt_of_le h.2 o)
          · exact Or.inr (lt_of_le_of_lt o h.1)
        have x1 := int_le_const hB inner' outer' xy k
        rw [mul_zero] at x1
        exact le_antisymm x1 (intervalIntegral.integral_nonneg xy (fun θ _ => len_nonneg _ _ _ θ))
      have pP : p ≤ P := le_max_left _ _
      have Qq : Q ≤ q := min_le_left _ _
      by_cases PQ : P ≤ Q
      swap
      · have PQ := lt_of_not_ge PQ
        have allz : (∫ θ in p..q, len B inner' outer' θ) = 0 := by
          have k : ∀ θ ∈ Set.Ioo p q, len B inner' outer' θ ≤ 0 := by
            intro θ h
            have θ0 : 0 < θ := lt_of_le_of_lt p0 h.1
            have θ1 : θ < π / 2 := lt_of_lt_of_le h.2 qpi
            refine le_of_eq (len_zero_out hB _ _ θ0 θ1 ?_)
            by_contra c
            rw [not_or, not_lt, not_lt] at c
            have x : P ≤ θ := max_le h.1.le c.1
            have y : θ ≤ Q := le_min h.2.le c.2
            exact absurd (x.trans y) (not_le.2 PQ)
          have x1 := int_le_const hB inner' outer' pq k
          rw [mul_zero] at x1
          exact le_antisymm x1 (intervalIntegral.integral_nonneg pq (fun θ _ => len_nonneg _ _ _ θ))
        rw [allz]
        exact add_nonneg I0 R0
      have pQ : p ≤ Q := pP.trans PQ
      have Pq : P ≤ q := PQ.trans Qq
      have e1 : (∫ θ in p..P, len B inner' outer' θ) = 0 := by
        rcases le_total α p with c | c
        · have : P = p := max_eq_left c
          rw [this, intervalIntegral.integral_same]
        · have : P = α := max_eq_right c
          exact zero p P pP le_rfl Pq (Or.inl this.le)
      have e2 : (∫ θ in Q..q, len B inner' outer' θ) = 0 := by
        rcases le_total q β with c | c
        · have : Q = q := min_eq_left c
          rw [this, intervalIntegral.integral_same]
        · have : Q = β := min_eq_right c
          exact zero Q q Qq pQ le_rfl (Or.inr this.ge)
      have split : (∫ θ in p..q, len B inner' outer' θ) = ∫ θ in P..Q, len B inner' outer' θ := by
        rw [← intervalIntegral.integral_add_adjacent_intervals (len_int hB _ _ p P) (len_int hB _ _ P q),
          ← intervalIntegral.integral_add_adjacent_intervals (len_int hB _ _ P Q) (len_int hB _ _ Q q),
          e1, e2, zero_add, add_zero]
      rw [split]
      have m1 : min P a.val ≤ P := min_le_left _ _
      have m2 : min P a.val ≤ a.val := min_le_right _ _
      have M1 : Q ≤ max Q z := le_max_left _ _
      have M2 : z ≤ max Q z := le_max_right _ _
      have wide : (∫ θ in P..Q, len B inner' outer' θ) ≤ ∫ θ in (min P a.val)..(max Q z), len B inner' outer' θ :=
        intervalIntegral.integral_mono_interval m1 PQ M1
          (Filter.Eventually.of_forall fun θ => len_nonneg _ _ _ θ) (len_int hB _ _ _ _)
      have left : (∫ θ in (min P a.val)..a.val, len B inner' outer' θ) ≤ max (a.val - P) 0 * ellL B inner outer := by
        refine (int_le_const hB _ _ m2 (fun θ _ => len_le_ellL hB hin ok.gap sh θ)).trans
          (mul_le_mul_of_nonneg_right (le_of_eq ?_) L0)
        rcases le_total P a.val with c | c
        · rw [min_eq_left c, max_eq_left (sub_nonneg.2 c)]
        · rw [min_eq_right c, max_eq_right (sub_nonpos.2 c), sub_self]
      have right : (∫ θ in z..(max Q z), len B inner' outer' θ) ≤ max (Q - z) 0 * ellL B inner outer := by
        refine (int_le_const hB _ _ M2 (fun θ _ => len_le_ellL hB hin ok.gap sh θ)).trans
          (mul_le_mul_of_nonneg_right (le_of_eq ?_) L0)
        rcases le_total z Q with c | c
        · rw [max_eq_left c, max_eq_left (sub_nonneg.2 c)]
        · rw [max_eq_right c, max_eq_right (sub_nonpos.2 c), sub_self]
      have three : (∫ θ in (min P a.val)..(max Q z), len B inner' outer' θ) =
          (∫ θ in (min P a.val)..a.val, len B inner' outer' θ) + (∫ θ in a.val..z, len B inner' outer' θ) +
            ∫ θ in z..(max Q z), len B inner' outer' θ := by
        rw [intervalIntegral.integral_add_adjacent_intervals (len_int hB _ _ _ _) (len_int hB _ _ _ _),
          intervalIntegral.integral_add_adjacent_intervals (len_int hB _ _ _ _) (len_int hB _ _ _ _)]
      linarith [show (max (a.val - P) 0 + max (Q - z) 0) * ellL B inner outer =
        max (a.val - P) 0 * ellL B inner outer + max (Q - z) 0 * ellL B inner outer by ring]
    have count : (l.length : ℝ) * leftOut B inner outer s.2.val ≤ 11 * leftOut B inner outer s.2.val := by
      refine mul_le_mul_of_nonneg_right (by exact_mod_cast n11) ?_
      exact add_nonneg (mul_nonneg (by positivity) L0) (mul_nonneg (mul_nonneg (by norm_num) dv) E0)
    have eps : (max (a.val - P) 0 + max (p - a.val) 0) + (max (Q - z) 0 + max (z - q) 0) ≤
        11141 / 10 ^ 17 - 11 * (10001 / 10 ^ 18) := by
      refine (add_le_add low high).trans ?_
      have k1 : u ≤ 11103 / 10 ^ 20 := by unfold u; norm_num
      have k2 : (1 : ℝ) / 10 ^ 250 ≤ 1 / 10 ^ 25 := by
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
      have k3 := eta_small.trans k2
      have k4 : (126 : ℝ) / 10 * (11103 / 10 ^ 20) + 2 * (1 / 10 ^ 25) ≤
          11141 / 10 ^ 17 - 11 * (10001 / 10 ^ 18) := by norm_num
      linarith
    have epsL := mul_le_mul_of_nonneg_right eps L0
    have dE : 0 ≤ s.2.val * ellH B inner outer := mul_nonneg dv E0
    unfold leftOut at m count
    generalize (s.1.map (rowArea B inner' outer')).sum = S at m ⊢
    generalize (∫ θ in a.val..z, len B inner' outer' θ) = I at m out
    generalize (∫ θ in p..q, len B inner' outer' θ) = J at out ⊢
    generalize ellL B inner outer = L at *
    generalize ellH B inner outer = E at *
    generalize s.2.val = D at *
    linarith [show (max (a.val - P) 0 + max (p - a.val) 0 + (max (Q - z) 0 + max (z - q) 0)) * L =
        (max (a.val - P) 0 + max (Q - z) 0) * L + (max (p - a.val) 0 + max (z - q) 0) * L by ring,
      show (11141 / 10 ^ 17 - 11 * (10001 / 10 ^ 18)) * L = 11141 / 10 ^ 17 * L - 11 * (10001 / 10 ^ 18 * L) by ring,
      show 11 * (10001 / 10 ^ 18 * L + 10224 / 10000 * D * E) =
        11 * (10001 / 10 ^ 18 * L) + 112464 / 10000 * (D * E) by ring,
      show 1127 / 100 * D * E = 1127 / 100 * (D * E) by ring]

/-! ### An example -/

open Pieces in
/-- The hypotheses can be met together: the cell `[0,2] × [0,2]`, the ring `[0, ∞)`, the polar cell `[0, 1/2]`. -/
example (M : ArithModel) :
    let H := Host.nearest M
    let B : Box := ⟨float64Zero, float64Two, float64Zero, float64Two⟩
    let h := lit M (1 / 2)
    HostOk H ∧ BoxOk B ∧ RadOk float64Zero ∧ Shift float64Zero none 0 none ∧ Hit M H B float64Zero none float64Zero h ∧
      (∀ t ∈ [float64Zero, h], MarkOk t) ∧ [float64Zero, h].Pairwise (fun x y => x.val ≤ y.val) ∧
      (∀ t ∈ [float64Zero, h], (H.atan2 B.r0.val B.z1.val).val ≤ t.val ∧ t.val ≤ (H.atan2 B.r1.val B.z0.val).val) ∧
      float64Zero.val = max float64Zero.val (H.atan2 B.r0.val B.z1.val).val ∧
      h.val = min h.val (H.atan2 B.r1.val B.z0.val).val ∧ PosInfty float64Zero := by
  intro H B h
  have z0 : float64Zero.val = 0 := val_float64Zero
  have two : float64Two.val = 2 := val_float64Two
  have rz : RadOk float64Zero :=
    ⟨isFin_float64Zero, Or.inl z0, by rw [z0]; positivity⟩
  have hh : h.IsFin ∧ h.val = 1 / 2 := by
    have l := litv M (x := 1 / 2) (by
      rw [abs_of_nonneg (by norm_num)]
      exact le_trans (by norm_num) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)))
    refine ⟨l.1, l.2.trans (rn_of_isFloat64 M ?_)⟩
    have e : (1 : ℝ) / 2 = ((1 : ℤ) : ℝ) * (2 : ℝ) ^ (-1 : ℤ) := by norm_num
    rw [e]
    exact ⟨⟨1, -1, by norm_num, by norm_num, rfl⟩, by
      refine le_trans ?_ (two_zpow_le_omegaMax (e := 0) (by norm_num))
      norm_num⟩
  have pi3 := Real.pi_gt_three
  have first : (H.atan2 B.r0.val B.z1.val).val = 0 := by
    show (lit M (angle float64Zero.val float64Two.val)).val = 0
    have a : angle 0 2 = 0 := by
      unfold angle
      exact Complex.arg_eq_zero_iff.2 ⟨by norm_num, rfl⟩
    rw [z0, two, a, (litv M (x := 0) (by simp)).2, rn_zero]
  have a2 : angle 2 0 = π / 2 := by
    unfold angle
    exact Complex.arg_eq_pi_div_two_iff.2 ⟨rfl, by norm_num⟩
  have lastv : 1 / 2 ≤ (H.atan2 B.r1.val B.z0.val).val := by
    show 1 / 2 ≤ (lit M (angle float64Two.val float64Zero.val)).val
    have l := litv M (x := π / 2) (by
      rw [abs_of_nonneg (by positivity)]
      have pi4 := Real.pi_lt_d2
      exact le_trans (by linarith : π / 2 ≤ 10 ^ 1) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    rw [z0, two, a2, l.2]
    have r := rn_two M (x := π / 2) (le_trans (div_le_self zero_le_one (one_le_pow₀ (by norm_num))) (by linarith))
    refine le_trans ?_ r.1
    have x : (3 : ℝ) / 2 * (1 / 2) ≤ π / 2 * (1 - u) :=
      mul_le_mul (by linarith) (by linarith [u_hi]) (by norm_num) (by positivity)
    linarith
  have box : BoxOk B :=
    ⟨rz, rz, isFin_float64Two, isFin_float64Two,
      by show float64Zero.val + 6 / 5 ≤ float64Two.val; rw [z0, two]; norm_num,
      by show float64Zero.val + 6 / 5 ≤ float64Two.val; rw [z0, two]; norm_num,
      by show float64Two.val ≤ 60000; rw [two]; norm_num, by show float64Two.val ≤ 60000; rw [two]; norm_num⟩
  have m0 : MarkOk float64Zero :=
    ⟨isFin_float64Zero, Or.inl z0, by rw [z0]; linarith [u_nonneg]⟩
  have m1 : MarkOk h := by
    refine ⟨hh.1, Or.inr ?_, ?_⟩
    · rw [hh.2]
      refine le_trans (div_le_div_of_nonneg_left zero_le_one two_pos ?_) le_rfl
      exact le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) (by norm_num : 1 ≤ 100))
    · rw [hh.2]
      linarith [u_nonneg]
  have hit : Hit M H B float64Zero none float64Zero h := by
    have hok := Host.nearest_ok M
    have t := tol_spec M
    have t2 : (lit M (1 / 10 ^ 12)).val ≤ 1 / 4 := by
      refine t.2.2.trans ?_
      have x : (1 : ℝ) / 10 ^ 12 * (1 + u) ≤ 1 / 10 ^ 12 * 2 :=
        mul_le_mul_of_nonneg_left (by linarith [u_hi]) (by positivity)
      exact x.trans (by norm_num)
    have t0 : 0 ≤ (lit M (1 / 10 ^ 12)).val :=
      le_trans (mul_nonneg (by positivity) (by linarith [u_hi])) t.2.1
    have small : ∀ y : ℝ, |y| ≤ 10 → (lit M y).IsFin ∧ (lit M y).val = M.rn y := fun y k =>
      litv M (k.trans (le_self_pow₀ (by norm_num) (by norm_num)))
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hy := (hok.hyp float64Zero.val float64Zero.val (by rw [z0]; simp) (by rw [z0]; simp)).1
      obtain ⟨x, hx, ex⟩ := exists_finite_of_isFin hy
      show Float64Val.le (H.hyp float64Zero.val float64Zero.val) .posInf
      rw [show H.hyp float64Zero.val float64Zero.val = .finite x hx from ex]
      trivial
    · have c := one_side M (x := 1 - (lit M (1 / 10 ^ 12)).val) (by
        rw [abs_le]; constructor <;> linarith)
      have ec : M.sub_rn float64One (lit M (1 / 10 ^ 12)) = lit M (1 - (lit M (1 / 10 ^ 12)).val) := by
        rw [sub_lit M isFin_float64One t.1, val_float64One]
      have e0 : M.mul_rn float64Zero (M.sub_rn float64One (lit M (1 / 10 ^ 12))) = lit M 0 := by
        rw [ec, mul_lit M isFin_float64Zero c.1, z0, zero_mul]
      have s0 := small 0 (by simp)
      have ff := (farH_spec hok box).1
      rw [e0]
      refine (le_fin s0.1 ff).2 ?_
      rw [s0.2, rn_zero]
      have fl := (farH_spec hok box).2.1
      refine le_trans (mul_nonneg (far_nonneg _) (by linarith [u_hi])) fl
    · have s1 := small (h.val + (lit M (1 / 10 ^ 12)).val) (by
        rw [hh.2, abs_le]; constructor <;> linarith)
      rw [add_lit M hh.1 t.1]
      refine (le_fin (hok.atan2 _ _).1 s1.1).2 ?_
      rw [first, s1.2]
      exact rn_nonneg M (by rw [hh.2]; linarith)
    · have s2 := small (float64Zero.val - (lit M (1 / 10 ^ 12)).val) (by
        rw [z0, abs_le]; constructor <;> linarith)
      rw [sub_lit M isFin_float64Zero t.1]
      refine (le_fin s2.1 (hok.atan2 _ _).1).2 ?_
      rw [s2.2]
      refine le_trans ?_ (le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2) lastv)
      have := rn_mono M (show float64Zero.val - (lit M (1 / 10 ^ 12)).val ≤ 0 by rw [z0]; linarith)
      rwa [rn_zero] at this
  refine ⟨Host.nearest_ok M, box, rz, ⟨by simp [z0], trivial⟩, hit, ?_, ?_, ?_, ?_, ?_,
    Or.inl ⟨isFin_float64Zero, z0.ge⟩⟩
  · intro t k
    rcases List.mem_cons.1 k with k | k
    · rw [k]; exact m0
    · rw [List.mem_singleton.1 k]; exact m1
  · refine List.pairwise_cons.2 ⟨fun y k => ?_, List.pairwise_singleton _ _⟩
    rw [List.mem_singleton.1 k, z0, hh.2]
    norm_num
  · intro t k
    rcases List.mem_cons.1 k with k | k
    · rw [k, first, z0]
      exact ⟨le_rfl, le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2) lastv⟩
    · rw [List.mem_singleton.1 k, first, hh.2]
      exact ⟨by norm_num, lastv⟩
  · rw [first, z0, max_self]
  · rw [hh.2, min_eq_left lastv]

end defect.projected
