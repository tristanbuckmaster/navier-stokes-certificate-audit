import Audit.defect.ProjectedPiecesCells
import Audit.defect.ProjectedPiecesOutside

/-!
# `defect/projected.py`, `cell_pieces`: the kept pieces cover the cell, up to a stated area

Page: `projected.md`, `cell_pieces`, conclusion 3.

One certificate cell `B` and one polar cell with the held angles `lo_c`, `hi_c`. A ring is cut into `n + 1` parts
(lines 141-145). Part `k` has the held limits `c k`, `o k`, the exact limits `cut k`, `partTop cut top n k`, the
marks `marks k` and gives the rows `rows k`; the number `drop` goes from `D k` to `D (k+1)` (line 146). The
hypothesis `run` is this loop, one call of `ring_pieces.contract`'s function for each part. `D 0` is any number
`≥ 0` or `+∞`, so the theorem holds at every place of the loops over rings and cells.

`p`, `q` are the exact limits of the polar cell. The conclusion: the area (in `dR dθ`) of the cell in the ring that is
in no row, plus the area of the rows outside `[p, q]`, is at most the sum of the bounds of the parts.
-/

open NSOrbit NSOrbit.KitFloat Common Real MeasureTheory

namespace defect.projected.cell_pieces

open Pieces

/-- What `ring_pieces.left_out` asks of the marks of a part that passes the test of lines 86-87 (lines 93-103). -/
structure MarkFacts (H : Host) (B : Box) (lo_c hi_c : Float64Val) (marks : List Float64Val) : Prop where
  ex : ∃ a l, marks = a :: l ∧ (∀ t ∈ a :: l, MarkOk t) ∧ (a :: l).Pairwise (fun x y => x.val ≤ y.val) ∧
    l.length ≤ 11 ∧ a.val = max lo_c.val (H.atan2 B.r0.val B.z1.val).val ∧
    ((a :: l).getLast (by simp)).val = min hi_c.val (H.atan2 B.r1.val B.z0.val).val

/-- A part that fails the test of lines 86-87 has no area of the cell in the polar cell. -/
lemma no_area (M : ArithModel) {H : Host} (hH : HostOk H) {B : Box} (hB : BoxOk B) {inner : Float64Val}
    (hin : RadOk inner) {outer : Option Float64Val} (hout : ∀ o, outer = some o → RadOk o ∧ 1 / 10 ^ 12 ≤ o.val)
    {inner' : ℝ} {outer' : Option ℝ} (sh : Shift inner outer inner' outer') {lo_c hi_c : Float64Val}
    (lf : lo_c.IsFin) (hf : hi_c.IsFin) (l0 : 0 ≤ lo_c.val) (l2 : lo_c.val ≤ 2) (g0 : 0 ≤ hi_c.val)
    (g2 : hi_c.val ≤ 2) (miss : ¬ Hit M H B inner outer lo_c hi_c) {p q : ℝ} (hp : |p - lo_c.val| ≤ 63 / 10 * u)
    (hq : |q - hi_c.val| ≤ 63 / 10 * u) (p0 : 0 ≤ p) (pq : p ≤ q) (qpi : q ≤ π / 2) :
    (∫ θ in p..q, len B inner' outer' θ) = 0 := by
  have zero : ∀ θ ∈ Set.Ioo p q, len B inner' outer' θ = 0 := by
    intro θ hθ
    by_contra ne
    have pos : 0 < len B inner' outer' θ := lt_of_le_of_ne (len_nonneg _ _ _ _) (Ne.symm ne)
    have θ0 : 0 < θ := lt_of_le_of_lt p0 hθ.1
    have θ1 : θ < π / 2 := lt_of_lt_of_le hθ.2 qpi
    have pi0 := Real.pi_pos
    have sp : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi θ0 (by linarith)
    have cp : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, θ1⟩
    have lt : LoX B inner' θ < HiX B outer' θ := by
      unfold len at pos
      rw [if_pos ⟨θ0.le, θ1.le⟩] at pos
      rcases lt_max_iff.1 pos with h | h
      · linarith
      · exact absurd h (lt_irrefl _)
    set R := LoX B inner' θ with hR
    have iR : inner' ≤ R := le_max_left _ _
    have rr : B.r0.val / Real.sin θ ≤ R := le_trans (le_max_left _ _) (le_max_right _ _)
    have zz : B.z0.val / Real.cos θ ≤ R := le_trans (le_max_right _ _) (le_max_right _ _)
    have R0 : 0 ≤ R := le_trans (div_nonneg hB.r0.nonneg sp.le) rr
    have hs := HiX_le_side B outer' θ
    have r1 : R * Real.sin θ ≤ B.r1.val := (le_div_iff₀ sp).1 (lt.le.trans hs.1)
    have z1 : R * Real.cos θ ≤ B.z1.val := (le_div_iff₀ cp).1 (lt.le.trans hs.2)
    have r0 : B.r0.val ≤ R * Real.sin θ := (div_le_iff₀ sp).1 rr
    have z0 : B.z0.val ≤ R * Real.cos θ := (div_le_iff₀ cp).1 zz
    have oR : ∀ o, outer = some o → R ≤ o.val * (1 + 31 / 10 * u) := by
      intro o ho
      have s := sh.outer
      rw [ho] at s
      cases e : outer' with
      | none => rw [e] at s; exact s.elim
      | some o' =>
        rw [e] at s lt
        have s' : |o' - o.val| ≤ 31 / 10 * u * o.val := s
        have le : HiX B (some o') θ ≤ o' := by
          unfold HiX
          exact min_le_left _ _
        have := (abs_le.1 s').2
        linarith [lt.le.trans le, show o.val * (1 + 31 / 10 * u) = o.val + 31 / 10 * u * o.val by ring]
    have al : lo_c.val - 63 / 10 * u ≤ θ := by
      have := (abs_le.1 hp).1
      linarith [hθ.1]
    have ah : θ ≤ hi_c.val + 63 / 10 * u := by
      have := (abs_le.1 hq).2
      linarith [hθ.2]
    exact miss (ring_pieces.touch_complete M hH hB hin hout lf hf l0 l2 g0 g2 θ0.le θ1.le R0 r0 r1 z0 z1 sh.inner
      iR oR al ah)
  have le := intervalIntegral.integral_mono_on_of_le_Ioo pq (len_int hB inner' outer' p q)
    (intervalIntegrable_const (c := (0 : ℝ))) fun θ h => (zero θ h).le
  rw [intervalIntegral.integral_zero] at le
  exact le_antisymm le (intervalIntegral.integral_nonneg pq fun θ _ => len_nonneg _ _ _ _)

/-- What one part leaves out of the polar cell, plus what its rows have outside it. -/
noncomputable def part_defect (B : Box) (inner' : ℝ) (outer' : Option ℝ) (rows : List Row) (p q : ℝ) : ℝ :=
  ((∫ θ in p..q, len B inner' outer' θ) -
      (rows.map fun r => ∫ θ in r.t0.val..r.t1.val, (Set.Icc p q).indicator (len B inner' outer') θ).sum) +
    (rows.map fun r => ∫ θ in r.t0.val..r.t1.val, (Set.Icc p q)ᶜ.indicator (len B inner' outer') θ).sum

/-- One part, with both outcomes of the test of lines 86-87. -/
theorem one_part (M : ArithModel) {H : Host} (hH : HostOk H) {B : Box} (hB : BoxOk B) {inner : Float64Val}
    (hin : RadOk inner) {outer : Option Float64Val}
    (hout : ∀ o, outer = some o → RadOk o ∧ inner.val < o.val ∧ 1 / 10 ^ 12 ≤ o.val)
    {inner' : ℝ} {outer' : Option ℝ} (sh : Shift inner outer inner' outer') {lo_c hi_c : Float64Val}
    (lf : lo_c.IsFin) (hf : hi_c.IsFin) (l0 : 0 ≤ lo_c.val) (l2 : lo_c.val ≤ 2) (g0 : 0 ≤ hi_c.val)
    (g2 : hi_c.val ≤ 2) (marks : List Float64Val)
    (facts : Hit M H B inner outer lo_c hi_c → MarkFacts H B lo_c hi_c marks)
    (drop : Float64Val) (hd : PosInfty drop) {s : List Row × Float64Val}
    (run : s ∈ ring_pieces M H B inner outer lo_c hi_c marks drop) {p q : ℝ} (hp : |p - lo_c.val| ≤ 63 / 10 * u)
    (hq : |q - hi_c.val| ≤ 63 / 10 * u) (p0 : 0 ≤ p) (pq : p ≤ q) (qpi : q ≤ π / 2) :
    PosInfty s.2 ∧ drop.le s.2 ∧ (s.2.IsFin → part_defect B inner' outer' s.1 p q ≤
      11141 / 10 ^ 17 * ellL B inner outer + 1127 / 100 * s.2.val * ellH B inner outer) := by
  have hu := u_nonneg
  have gap : ∀ o, outer = some o → inner.val < o.val := fun o h => (hout o h).2.1
  by_cases hit : Hit M H B inner outer lo_c hi_c
  · obtain ⟨a, l, e, mk, sorted, n11, start, stop⟩ := (facts hit).ex
    rw [ring_pieces, if_pos hit, e] at run
    have ok : StepOk B inner outer :=
      ⟨hB, hin, fun o h => (hout o h).1, gap, inner_of_hit M hH hB hin hit⟩
    have area := marks_area M hH ok sh l a drop mk sorted hd s run
    refine ⟨area.1, area.2.1, fun fin => ?_⟩
    exact ring_pieces.left_out M hH hB hin (fun o h => ⟨(hout o h).1, gap o h⟩) sh hit a l mk sorted n11 start stop
      drop hd s run fin p q hp hq p0 pq qpi
  · rw [ring_pieces, if_neg hit] at run
    have e : s = ([], drop) := run
    subst e
    refine ⟨hd, le_refl_pos hd, fun fin => ?_⟩
    have z := no_area M hH hB hin (fun o h => ⟨(hout o h).1, (hout o h).2.2⟩) sh lf hf l0 l2 g0 g2 hit hp hq p0 pq qpi
    have D0 : 0 ≤ drop.val := by
      rcases hd with ⟨-, h⟩ | h
      · exact h
      · rw [show drop = .posInf from h] at fin
        exact fin.elim
    have L0 : 0 ≤ ellL B inner outer := by
      have d : 0 ≤ B.diag := Real.sqrt_nonneg _
      unfold ellL
      cases h : outer with
      | none => exact d
      | some o =>
        have := gap o h
        have := hin.nonneg
        have o0 : 0 ≤ o.val := by linarith
        exact le_min (add_nonneg (by linarith) (mul_nonneg (mul_nonneg (by norm_num) u_nonneg) o0)) d
    have E0 := (ellH_pos hB gap).le
    unfold part_defect
    simp only [List.map_nil, List.sum_nil, sub_zero, add_zero]
    rw [z]
    exact add_nonneg (mul_nonneg (by norm_num) L0) (mul_nonneg (mul_nonneg (by norm_num) D0) E0)

/-- **`cell_pieces`, conclusion 3, for the area**, one ring, one cell and one polar cell. -/
theorem contract (M : ArithModel) {H : Host} (hH : HostOk H) {B : Box} (hB : BoxOk B)
    (n : ℕ) (c : ℕ → Float64Val) (o : ℕ → Option Float64Val) (cut : ℕ → ℝ) (top : Option ℝ)
    (hin : ∀ k < n + 1, RadOk (c k))
    (hout : ∀ k < n + 1, ∀ w, o k = some w → RadOk w ∧ (c k).val < w.val ∧ 1 / 10 ^ 12 ≤ w.val)
    (sh : ∀ k < n + 1, Shift (c k) (o k) (cut k) (partTop cut top n k))
    (up : ∀ k < n, cut k ≤ cut (k + 1)) (last : ∀ t, top = some t → cut n ≤ t)
    {lo_c hi_c : Float64Val} (lf : lo_c.IsFin) (hf : hi_c.IsFin) (l0 : 0 ≤ lo_c.val) (l2 : lo_c.val ≤ 2)
    (g0 : 0 ≤ hi_c.val) (g2 : hi_c.val ≤ 2)
    (marks : ℕ → List Float64Val)
    (facts : ∀ k < n + 1, Hit M H B (c k) (o k) lo_c hi_c → MarkFacts H B lo_c hi_c (marks k))
    (rows : ℕ → List Row) (D : ℕ → Float64Val) (D0 : PosInfty (D 0))
    (run : ∀ k < n + 1, (rows k, D (k + 1)) ∈ ring_pieces M H B (c k) (o k) lo_c hi_c (marks k) (D k))
    (fin : (D (n + 1)).IsFin) {p q : ℝ} (hp : |p - lo_c.val| ≤ 63 / 10 * u)
    (hq : |q - hi_c.val| ≤ 63 / 10 * u) (p0 : 0 ≤ p) (pq : p ≤ q) (qpi : q ≤ π / 2) :
    (∫ θ in p..q, len B (cut 0) top θ) =
      ∑ k ∈ Finset.range (n + 1), ∫ θ in p..q, len B (cut k) (partTop cut top n k) θ ∧
    (∑ k ∈ Finset.range (n + 1), part_defect B (cut k) (partTop cut top n k) (rows k) p q) ≤
      ∑ k ∈ Finset.range (n + 1), (11141 / 10 ^ 17 * ellL B (c k) (o k) +
        1127 / 100 * (D (n + 1)).val * ellH B (c k) (o k)) := by
  have split : (∫ θ in p..q, len B (cut 0) top θ) =
      ∑ k ∈ Finset.range (n + 1), ∫ θ in p..q, len B (cut k) (partTop cut top n k) θ := by
    rw [← intervalIntegral.integral_finsetSum fun k _ => len_int hB _ _ _ _]
    exact intervalIntegral.integral_congr fun θ _ => parts B cut top n up last θ
  refine ⟨split, Finset.sum_le_sum fun k hk => ?_⟩
  have kn := Finset.mem_range.1 hk
  have part := fun j (jn : j < n + 1) (hd : PosInfty (D j)) =>
    one_part M hH hB (hin j jn) (hout j jn) (sh j jn) lf hf l0 l2 g0 g2 (marks j) (facts j jn) (D j) hd (run j jn)
      hp hq p0 pq qpi
  have pos : ∀ j ≤ n + 1, PosInfty (D j) := by
    intro j
    induction j with
    | zero => exact fun _ => D0
    | succ j ih => exact fun h => (part j (by omega) (ih (by omega))).1
  have mono : ∀ j ≤ n + 1, (D j).le (D (n + 1)) := by
    intro j hj
    induction hj using Nat.decreasingInduction with
    | self => exact le_refl_pos (pos _ le_rfl)
    | of_succ j jn ih => exact le_trans' (part j jn (pos j jn.le)).2.1 ih
  have here := drop_le (pos (k + 1) (by omega)) (mono (k + 1) (by omega)) fin
  refine ((part k kn (pos k kn.le)).2.2 here.1).trans (add_le_add le_rfl ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left here.2 (by norm_num))
    (ellH_pos hB fun w h => (hout k kn w h).2.1).le

/-- The sum of `contract` in the form of the page: parts that are not extremely thin, each of width at most `ℓ`. -/
theorem contract_thick {B : Box} (n : ℕ) (c : ℕ → Float64Val) (o : ℕ → Option Float64Val) (Dfin ℓ : ℝ)
    (D0 : 0 ≤ Dfin) (hin : ∀ k < n + 1, RadOk (c k)) (gap : ∀ k < n + 1, ∀ w, o k = some w → (c k).val < w.val)
    (thick : ∀ k < n + 1, ∀ w, o k = some w → 1 / 10 ^ 7 * (c k).val ≤ w.val - (c k).val)
    (El : ∀ k < n + 1, ellH B (c k) (o k) ≤ ℓ) (E0 : ∀ k < n + 1, 0 ≤ ellH B (c k) (o k)) :
    (∑ k ∈ Finset.range (n + 1), (11141 / 10 ^ 17 * ellL B (c k) (o k) + 1127 / 100 * Dfin * ellH B (c k) (o k))) ≤
      (n + 1) * (ℓ * (115 / 10 ^ 15 + 1127 / 100 * Dfin)) := by
  have one : ∀ k ∈ Finset.range (n + 1), 11141 / 10 ^ 17 * ellL B (c k) (o k) +
      1127 / 100 * Dfin * ellH B (c k) (o k) ≤ ℓ * (115 / 10 ^ 15 + 1127 / 100 * Dfin) := by
    intro k hk
    have kn := Finset.mem_range.1 hk
    have e0 := E0 k kn
    have a : 11141 / 10 ^ 17 * ellL B (c k) (o k) ≤ 115 / 10 ^ 15 * ellH B (c k) (o k) := by
      refine (mul_le_mul_of_nonneg_left (ellL_le_ellH (hin k kn) (gap k kn) (thick k kn)) (by norm_num)).trans ?_
      rw [show (11141 : ℝ) / 10 ^ 17 * (ellH B (c k) (o k) * (1 + 7 / 10 ^ 9)) =
        11141 / 10 ^ 17 * (1 + 7 / 10 ^ 9) * ellH B (c k) (o k) by ring]
      exact mul_le_mul_of_nonneg_right (by norm_num) e0
    have b := mul_le_mul_of_nonneg_left (El k kn)
      (add_nonneg (by norm_num : (0 : ℝ) ≤ 115 / 10 ^ 15) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1127 / 100) D0))
    linarith [show (115 / 10 ^ 15 + 1127 / 100 * Dfin) * ellH B (c k) (o k) =
        115 / 10 ^ 15 * ellH B (c k) (o k) + 1127 / 100 * Dfin * ellH B (c k) (o k) by ring,
      show ℓ * (115 / 10 ^ 15 + 1127 / 100 * Dfin) = (115 / 10 ^ 15 + 1127 / 100 * Dfin) * ℓ by ring]
  refine (Finset.sum_le_sum one).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

end defect.projected.cell_pieces

#print axioms defect.projected.cell_pieces.contract
#print axioms defect.projected.cell_pieces.contract_thick
