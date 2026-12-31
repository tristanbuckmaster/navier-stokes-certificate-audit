import Audit.defect.ProjectedPiecesContract

/-!
# `defect/projected.py`, `ring_pieces`, conclusion 3 as the page states it

Page: `projected.md`, `ring_pieces`, conclusion 3 and step 4 of *Why*. `defect.projected.ring_pieces.left_out`
bounds the sum of the two areas of the page:

* the part of `E` over angles that belong to no row: the integral of the length over `[p, q]` minus what the rows
  cover of it;
* the part of `Z` over angles outside `[p, q]`: the lengths of the rows outside `[p, q]`.

`Pieces.ends_bound` is the part about the two ends; `ProjectedPiecesReader.lean` uses it again.

Here `[p, q]` is the exact polar cell. The length at `θ` is `len`, so both sets have the length `len` at each angle.
The constants are those of the page (`1.1141e-13`, `11.27`); the factor of the first one is `ellL`, which is not
larger than the page's `ℓ' + 6.2u·outer`. Hypotheses as in `ring_pieces.contract`.
-/

open NSOrbit NSOrbit.KitFloat Common Real MeasureTheory

namespace defect.projected

namespace Pieces

lemma ind_int {f : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s) {x y : ℝ} (h : IntervalIntegrable f volume x y) :
    IntervalIntegrable (s.indicator f) volume x y :=
  ⟨h.1.indicator hs, h.2.indicator hs⟩

/-- Disjoint rows in order inside `[x, z]` have together at most the integral over `[x, z]`. -/
lemma rows_le {f : ℝ → ℝ} (f0 : ∀ θ, 0 ≤ f θ) (fi : ∀ x y, IntervalIntegrable f volume x y) (z : ℝ) :
    ∀ (rs : List Row) (x : ℝ), x ≤ z → rs.Pairwise (fun r r' => r.t1.val ≤ r'.t0.val) →
      (∀ r ∈ rs, x ≤ r.t0.val ∧ r.t0.val ≤ r.t1.val ∧ r.t1.val ≤ z) →
      (rs.map fun r => ∫ θ in r.t0.val..r.t1.val, f θ).sum ≤ ∫ θ in x..z, f θ
  | [], x, xz, _, _ => by
    simp only [List.map_nil, List.sum_nil]
    exact intervalIntegral.integral_nonneg xz fun θ _ => f0 θ
  | r :: rs, x, _, srt, h => by
    have srt' := List.pairwise_cons.1 srt
    obtain ⟨h0, h1, h2⟩ := h r (by simp)
    have ih := rows_le f0 fi z rs r.t1.val h2 srt'.2 fun r' hr' =>
      ⟨srt'.1 r' hr', (h r' (List.mem_cons_of_mem _ hr')).2⟩
    have head : (∫ θ in r.t0.val..r.t1.val, f θ) ≤ ∫ θ in x..r.t1.val, f θ :=
      intervalIntegral.integral_mono_interval h0 h1 le_rfl (Filter.Eventually.of_forall f0) (fi _ _)
    rw [List.map_cons, List.sum_cons, ← intervalIntegral.integral_add_adjacent_intervals (fi x r.t1.val)
      (fi r.t1.val z)]
    exact add_le_add head ih

lemma le_last : ∀ (l : List Float64Val) (a : Float64Val), (a :: l).Pairwise (fun x y => x.val ≤ y.val) →
    ∀ t ∈ a :: l, t.val ≤ ((a :: l).getLast (by simp)).val
  | [], a, _, t, h => by
    rw [List.mem_singleton.1 h]
    simp
  | b :: rest, a, srt, t, h => by
    have srt' := List.pairwise_cons.1 srt
    rw [List.getLast_cons (by simp)]
    rcases List.mem_cons.1 h with h | h
    · rw [h]
      exact (srt'.1 b (by simp)).trans (le_last rest b srt'.2 b (by simp))
    · exact le_last rest b srt'.2 t h

/-- The part of `[x, y]` outside `[u₀, v₀]`: a function which is 0 inside has at most the two ends. -/
lemma outer_ends {f k : ℝ → ℝ} (ki : ∀ a b, IntervalIntegrable k volume a b)
    (fi : ∀ a b, IntervalIntegrable f volume a b) (kf : ∀ θ, k θ ≤ f θ) {x c d y : ℝ} (xc : x ≤ c) (dy : d ≤ y)
    (mid : (∫ θ in c..d, k θ) = 0) :
    (∫ θ in x..y, k θ) ≤ (∫ θ in x..c, f θ) + ∫ θ in d..y, f θ := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (ki x d) (ki d y),
    ← intervalIntegral.integral_add_adjacent_intervals (ki x c) (ki c d), mid, add_zero]
  exact add_le_add (intervalIntegral.integral_mono_on xc (ki _ _) (fi _ _) fun θ _ => kf θ)
    (intervalIntegral.integral_mono_on dy (ki _ _) (fi _ _) fun θ _ => kf θ)

/-- The held angle of a corner is within `6.3u` of the exact angle. -/
lemma held_close {H} (hH : HostOk H) (a b : ℝ) (h0 : 0 ≤ angle a b) (h1 : angle a b ≤ π / 2) :
    |(H.atan2 a b).val - angle a b| ≤ 63 / 10 * u := by
  have e := (hH.atan2 a b).2
  rw [abs_of_nonneg h0] at e
  have k : angle a b * (4 * u) ≤ 15708 / 10000 * (4 * u) :=
    mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_d4]) (by linarith [u_nonneg])
  have t : etaMin ≤ u * (168 / 10000) := by
    have k' : (1 : ℝ) / 10 ^ 250 ≤ (1110 / 10 ^ 19) * (168 / 10000) := by norm_num
    exact eta_small.trans (k'.trans (mul_le_mul_of_nonneg_right u_lo (by norm_num)))
  linarith

/-- **The two ends.** `a` and `z` are the first and the last mark, `rs` the rows, and the length over `[a, z]` is at
most what the rows cover plus `K`. Then what of the polar cell `[p, q]` is in no row, plus what of the rows lies
outside `[p, q]`, is at most `12.6u · ellL + K`. -/
lemma ends_bound (M : ArithModel) {H : Host} (hH : HostOk H) {B : Box} {inner : Float64Val}
    {outer : Option Float64Val} (ok : StepOk B inner outer) {inner' : ℝ} {outer' : Option ℝ}
    (sh : Shift inner outer inner' outer') {lo_c hi_c : Float64Val} (a z : ℝ) (az : a ≤ z)
    (start : a = max lo_c.val (H.atan2 B.r0.val B.z1.val).val)
    (stop : z = min hi_c.val (H.atan2 B.r1.val B.z0.val).val)
    (rs : List Row) (srt : rs.Pairwise (fun r r' => r.t1.val ≤ r'.t0.val))
    (rowin : ∀ r ∈ rs, a ≤ r.t0.val ∧ r.t0.val ≤ r.t1.val ∧ r.t1.val ≤ z) (K : ℝ)
    (m : (∫ θ in a..z, len B inner' outer' θ) ≤
      (rs.map fun r => ∫ θ in r.t0.val..r.t1.val, len B inner' outer' θ).sum + K)
    (p q : ℝ) (hp : |p - lo_c.val| ≤ 63 / 10 * u) (hq : |q - hi_c.val| ≤ 63 / 10 * u) (p0 : 0 ≤ p) (pq : p ≤ q)
    (qpi : q ≤ π / 2) :
    ((∫ θ in p..q, len B inner' outer' θ) -
        (rs.map fun r => ∫ θ in r.t0.val..r.t1.val, (Set.Icc p q).indicator (len B inner' outer') θ).sum) +
      (rs.map fun r => ∫ θ in r.t0.val..r.t1.val, (Set.Icc p q)ᶜ.indicator (len B inner' outer') θ).sum ≤
      126 / 10 * u * ellL B inner outer + K := by
  have hu := u_nonneg
  have hB := ok.box
  have hin := ok.inner_ok
  have L0 := ellL_nonneg ok
  have fL : ∀ θ, len B inner' outer' θ ≤ ellL B inner outer := fun θ => len_le_ellL hB hin ok.gap sh θ
  have fi : ∀ x y : ℝ, IntervalIntegrable (len B inner' outer') volume x y := fun x y => len_int hB _ _ x y
  have f0 : ∀ θ, 0 ≤ len B inner' outer' θ := fun θ => len_nonneg _ _ _ θ
  set f : ℝ → ℝ := len B inner' outer' with hf
  set I : Set ℝ := Set.Icc p q with hI
  have Im : MeasurableSet I := measurableSet_Icc
  set h : ℝ → ℝ := I.indicator f with hh
  set g : ℝ → ℝ := Iᶜ.indicator f with hg
  have hi' : ∀ x y : ℝ, IntervalIntegrable h volume x y := fun x y => ind_int Im (fi x y)
  have gi : ∀ x y : ℝ, IntervalIntegrable g volume x y := fun x y => ind_int Im.compl (fi x y)
  have h0 : ∀ θ, 0 ≤ h θ := fun θ => Set.indicator_nonneg (fun _ _ => f0 _) θ
  have g0 : ∀ θ, 0 ≤ g θ := fun θ => Set.indicator_nonneg (fun _ _ => f0 _) θ
  have gf : ∀ θ, g θ ≤ f θ := fun θ => Set.indicator_le_self' (fun _ _ => f0 _) θ
  have add : ∀ x y : ℝ, (∫ θ in x..y, f θ) = (∫ θ in x..y, h θ) + ∫ θ in x..y, g θ := by
    intro x y
    rw [← intervalIntegral.integral_add (hi' x y) (gi x y)]
    exact intervalIntegral.integral_congr fun θ _ => (Set.indicator_self_add_compl_apply I f θ).symm
  have sums : ∀ rs' : List Row, (rs'.map fun r => ∫ θ in r.t0.val..r.t1.val, f θ).sum =
      (rs'.map fun r => ∫ θ in r.t0.val..r.t1.val, h θ).sum +
        (rs'.map fun r => ∫ θ in r.t0.val..r.t1.val, g θ).sum := by
    intro rs'
    induction rs' with
    | nil => simp
    | cons r rs' ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih, add r.t0.val r.t1.val]
      ring
  have out := rows_le g0 gi z rs a az srt rowin
  -- the angles of the four corners, held and exact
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
  set P : ℝ := max p α with hP
  set Q : ℝ := min q β with hQ
  have ε0 : 0 ≤ 63 / 10 * u := mul_nonneg (by norm_num) hu
  have low : max (a - P) 0 + max (p - a) 0 ≤ 63 / 10 * u := by
    have x : a - P ≤ 63 / 10 * u := by
      rw [start, sub_le_iff_le_add]
      refine max_le ?_ ?_
      · have := le_max_left p α
        rw [← hP] at this
        linarith [hp'.1]
      · have := le_max_right p α
        rw [← hP] at this
        linarith [nα.2]
    have y : p - a ≤ 63 / 10 * u := by
      have := le_max_left lo_c.val (H.atan2 B.r0.val B.z1.val).val
      rw [← start] at this
      linarith [hp'.2]
    rcases le_total p a with c | c
    · rw [max_eq_right (sub_nonpos.2 c), add_zero]
      exact max_le x ε0
    · have : a - P ≤ 0 := by
        have := le_max_left p α
        rw [← hP] at this
        linarith
      rw [max_eq_right this, zero_add]
      exact max_le y ε0
  have high : max (Q - z) 0 + max (z - q) 0 ≤ 63 / 10 * u := by
    have x : Q - z ≤ 63 / 10 * u := by
      rw [stop, sub_le_comm]
      refine le_min ?_ ?_
      · have := min_le_left q β
        rw [← hQ] at this
        linarith [hq'.2]
      · have := min_le_right q β
        rw [← hQ] at this
        linarith [nβ.1]
    have y : z - q ≤ 63 / 10 * u := by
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
  have zero : ∀ x y : ℝ, x ≤ y → p ≤ x → y ≤ q → (y ≤ α ∨ β ≤ x) → (∫ θ in x..y, f θ) = 0 := by
    intro x y xy px yq o
    have k : ∀ θ ∈ Set.Ioo x y, f θ ≤ 0 := by
      intro θ h
      have θ0 : 0 < θ := lt_of_le_of_lt (p0.trans px) h.1
      have θ1 : θ < π / 2 := lt_of_lt_of_le h.2 (yq.trans qpi)
      refine le_of_eq (len_zero_out hB _ _ θ0 θ1 ?_)
      rcases o with o | o
      · exact Or.inl (lt_of_lt_of_le h.2 o)
      · exact Or.inr (lt_of_le_of_lt o h.1)
    have x1 := int_le_const hB inner' outer' xy k
    rw [mul_zero] at x1
    exact le_antisymm x1 (intervalIntegral.integral_nonneg xy fun θ _ => f0 θ)
  -- the polar cell cut at `a` and `z`
  have T1 : (∫ θ in p..q, f θ) - (∫ θ in a..z, h θ) ≤
      (max (a - P) 0 + max (Q - z) 0) * ellL B inner outer := by
    set c1 : ℝ := max p (min q a) with hc1
    set c2 : ℝ := max p (min q z) with hc2
    have pc1 : p ≤ c1 := le_max_left _ _
    have c12 : c1 ≤ c2 := max_le_max le_rfl (min_le_min le_rfl az)
    have c2q : c2 ≤ q := max_le pq (min_le_left _ _)
    have c1q : c1 ≤ q := c12.trans c2q
    have pc2 : p ≤ c2 := pc1.trans c12
    have mid : (∫ θ in c1..c2, f θ) ≤ ∫ θ in a..z, h θ := by
      rcases c12.lt_or_eq with c | c
      swap
      · rw [c, intervalIntegral.integral_same]
        exact intervalIntegral.integral_nonneg az fun θ _ => h0 θ
      have aq : a ≤ q := by
        by_contra k
        have k := lt_of_not_ge k
        have e : c1 = q := by rw [hc1, min_eq_left k.le, max_eq_right pq]
        linarith
      have pz : p ≤ z := by
        by_contra k
        have k := lt_of_not_ge k
        have e : c2 = p := max_eq_left ((min_le_right _ _).trans k.le)
        linarith
      have ac : a ≤ c1 := by
        rw [hc1, min_eq_right aq]
        exact le_max_right _ _
      have cz : c2 ≤ z := max_le pz (min_le_right _ _)
      have e : (∫ θ in c1..c2, f θ) = ∫ θ in c1..c2, h θ := by
        refine intervalIntegral.integral_congr fun θ k => ?_
        rw [Set.uIcc_of_le c12] at k
        exact (Set.indicator_of_mem (show θ ∈ I from ⟨pc1.trans k.1, k.2.trans c2q⟩) f).symm
      rw [e]
      exact intervalIntegral.integral_mono_interval ac c12 cz (Filter.Eventually.of_forall h0) (hi' _ _)
    have left : (∫ θ in p..c1, f θ) ≤ max (a - P) 0 * ellL B inner outer := by
      set m1 : ℝ := max p (min c1 α) with hm1
      have pm : p ≤ m1 := le_max_left _ _
      have mc : m1 ≤ c1 := max_le pc1 (min_le_left _ _)
      have first : (∫ θ in p..m1, f θ) = 0 := by
        rcases pm.lt_or_eq with c | c
        swap
        · rw [← c, intervalIntegral.integral_same]
        have mα : m1 ≤ α := by
          have k : p < min c1 α := by
            by_contra k
            have e : m1 = p := max_eq_left (le_of_not_gt k)
            linarith
          rw [hm1, max_eq_right k.le]
          exact min_le_right _ _
        exact zero p m1 pm le_rfl (mc.trans c1q) (Or.inl mα)
      have len1 : c1 - m1 ≤ max (a - P) 0 := by
        by_cases c : c1 ≤ α
        · have e : m1 = c1 := by rw [hm1, min_eq_left c, max_eq_right pc1]
          rw [e, sub_self]
          exact le_max_right _ _
        have c := lt_of_not_ge c
        have e : m1 = P := by rw [hm1, min_eq_right c.le]
        rw [e]
        by_cases d : c1 ≤ p
        · have : p ≤ P := le_max_left _ _
          exact le_trans (by linarith) (le_max_right _ _)
        have d := lt_of_not_ge d
        have k : c1 ≤ a := by
          have k' : p < min q a := by
            by_contra k'
            have e' : c1 = p := max_eq_left (le_of_not_gt k')
            linarith
          rw [hc1, max_eq_right k'.le]
          exact min_le_right _ _
        exact le_trans (by linarith) (le_max_left _ _)
      rw [← intervalIntegral.integral_add_adjacent_intervals (fi p m1) (fi m1 c1), first, zero_add]
      exact (int_le_const hB _ _ mc fun θ _ => fL θ).trans (mul_le_mul_of_nonneg_right len1 L0)
    have right : (∫ θ in c2..q, f θ) ≤ max (Q - z) 0 * ellL B inner outer := by
      set m2 : ℝ := min q (max c2 β) with hm2
      have mq : m2 ≤ q := min_le_left _ _
      have cm : c2 ≤ m2 := le_min c2q (le_max_left _ _)
      have last : (∫ θ in m2..q, f θ) = 0 := by
        rcases mq.lt_or_eq with c | c
        swap
        · rw [c, intervalIntegral.integral_same]
        have βm : β ≤ m2 := by
          have k : max c2 β < q := by
            by_contra k
            have e : m2 = q := min_eq_left (le_of_not_gt k)
            linarith
          rw [hm2, min_eq_right k.le]
          exact le_max_right _ _
        exact zero m2 q mq (pc2.trans cm) le_rfl (Or.inr βm)
      have len2 : m2 - c2 ≤ max (Q - z) 0 := by
        by_cases c : β ≤ c2
        · have e : m2 = c2 := by rw [hm2, max_eq_left c, min_eq_right c2q]
          rw [e, sub_self]
          exact le_max_right _ _
        have c := lt_of_not_ge c
        have e : m2 = Q := by rw [hm2, max_eq_right c.le]
        rw [e]
        have k : min q z ≤ c2 := le_max_right _ _
        by_cases d : z ≤ q
        · rw [min_eq_right d] at k
          exact le_trans (by linarith) (le_max_left _ _)
        have d := lt_of_not_ge d
        rw [min_eq_left d.le] at k
        have : Q ≤ q := min_le_left _ _
        exact le_trans (by linarith) (le_max_right _ _)
      rw [← intervalIntegral.integral_add_adjacent_intervals (fi c2 m2) (fi m2 q), last, add_zero]
      exact (int_le_const hB _ _ cm fun θ _ => fL θ).trans (mul_le_mul_of_nonneg_right len2 L0)
    have split : (∫ θ in p..q, f θ) = (∫ θ in p..c1, f θ) + (∫ θ in c1..c2, f θ) + ∫ θ in c2..q, f θ := by
      rw [intervalIntegral.integral_add_adjacent_intervals (fi _ _) (fi _ _),
        intervalIntegral.integral_add_adjacent_intervals (fi _ _) (fi _ _)]
    rw [split, add_mul]
    linarith only [mid, left, right]
  -- `[a, z]` outside the polar cell
  have T2 : (∫ θ in a..z, g θ) ≤ (max (p - a) 0 + max (z - q) 0) * ellL B inner outer := by
    set d1 : ℝ := max a (min z p) with hd1
    set d2 : ℝ := max a (min z q) with hd2
    have ad : a ≤ d1 := le_max_left _ _
    have d12 : d1 ≤ d2 := max_le_max le_rfl (min_le_min le_rfl pq)
    have d2z : d2 ≤ z := max_le az (min_le_left _ _)
    have mid : (∫ θ in d1..d2, g θ) = 0 := by
      rcases d12.lt_or_eq with c | c
      swap
      · rw [c, intervalIntegral.integral_same]
      have pz : p ≤ z := by
        by_contra k
        have k := lt_of_not_ge k
        have e : d1 = z := by rw [hd1, min_eq_left k.le, max_eq_right az]
        linarith
      have aq : a ≤ q := by
        by_contra k
        have k := lt_of_not_ge k
        have e : d2 = a := max_eq_left ((min_le_right _ _).trans k.le)
        linarith
      have pd : p ≤ d1 := by
        rw [hd1, min_eq_right pz]
        exact le_max_right _ _
      have dq : d2 ≤ q := max_le aq (min_le_right _ _)
      have e : (∫ θ in d1..d2, g θ) = ∫ _ in d1..d2, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun θ k => ?_
        rw [Set.uIcc_of_le d12] at k
        exact Set.indicator_of_notMem (show θ ∉ Iᶜ from fun n => n ⟨pd.trans k.1, k.2.trans dq⟩) f
      rw [e, intervalIntegral.integral_zero]
    have x := outer_ends gi fi gf ad d2z mid
    have l1 : d1 - a ≤ max (p - a) 0 := by
      rcases le_total (min z p) a with c | c
      · rw [hd1, max_eq_left c, sub_self]
        exact le_max_right _ _
      · rw [hd1, max_eq_right c]
        exact le_trans (by linarith [min_le_right z p]) (le_max_left _ _)
    have l2 : z - d2 ≤ max (z - q) 0 := by
      have k : min z q ≤ d2 := le_max_right _ _
      rcases le_total z q with c | c
      · rw [min_eq_left c] at k
        exact le_trans (by linarith) (le_max_right _ _)
      · rw [min_eq_right c] at k
        exact le_trans (by linarith) (le_max_left _ _)
    rw [add_mul]
    refine x.trans (add_le_add ?_ ?_)
    · exact (int_le_const hB _ _ ad fun θ _ => fL θ).trans (mul_le_mul_of_nonneg_right l1 L0)
    · exact (int_le_const hB _ _ d2z fun θ _ => fL θ).trans (mul_le_mul_of_nonneg_right l2 L0)
  have eps : (max (a - P) 0 + max (p - a) 0) + (max (Q - z) 0 + max (z - q) 0) ≤ 126 / 10 * u := by
    refine (add_le_add low high).trans (le_of_eq ?_)
    ring
  have epsL := mul_le_mul_of_nonneg_right eps L0
  have s1 := sums rs
  have a1 := add a z
  generalize (rs.map fun r => ∫ θ in r.t0.val..r.t1.val, f θ).sum = S at m s1
  generalize (rs.map fun r => ∫ θ in r.t0.val..r.t1.val, h θ).sum = Sh at s1 ⊢
  generalize (rs.map fun r => ∫ θ in r.t0.val..r.t1.val, g θ).sum = Sg at s1 out ⊢
  generalize (∫ θ in a..z, f θ) = Iaz at m a1
  generalize (∫ θ in a..z, h θ) = Ih at a1 T1
  generalize (∫ θ in a..z, g θ) = Ig at a1 T2 out
  generalize (∫ θ in p..q, f θ) = J at T1 ⊢
  generalize ellL B inner outer = L at *
  have key : J - Sh + Sg ≤ (max (a - P) 0 + max (Q - z) 0) * L + (max (p - a) 0 + max (z - q) 0) * L + K := by
    linarith only [m, s1, a1, T1, T2, out]
  linarith only [key, epsL,
    show (max (a - P) 0 + max (p - a) 0 + (max (Q - z) 0 + max (z - q) 0)) * L =
      (max (a - P) 0 + max (Q - z) 0) * L + (max (p - a) 0 + max (z - q) 0) * L by ring]

end Pieces

open Pieces

/-- **`ring_pieces`, conclusion 3**, for one cell and one polar cell: what of `E` is in no row, plus what of the rows
lies outside the polar cell `[p, q]`. -/
theorem ring_pieces.left_out (M : ArithModel) {H : Host} (hH : HostOk H) {B : Box} (hB : BoxOk B)
    {inner : Float64Val} (hin : RadOk inner) {outer : Option Float64Val}
    (hout : ∀ o, outer = some o → RadOk o ∧ inner.val < o.val) {inner' : ℝ} {outer' : Option ℝ}
    (sh : Shift inner outer inner' outer') {lo_c hi_c : Float64Val} (hit : Hit M H B inner outer lo_c hi_c)
    (a : Float64Val) (l : List Float64Val) (marks : ∀ t ∈ a :: l, MarkOk t)
    (sorted : (a :: l).Pairwise (fun x y => x.val ≤ y.val)) (n11 : l.length ≤ 11)
    (start : a.val = max lo_c.val (H.atan2 B.r0.val B.z1.val).val)
    (stop : ((a :: l).getLast (by simp)).val = min hi_c.val (H.atan2 B.r1.val B.z0.val).val)
    (drop : Float64Val) (hd : PosInfty drop) :
    ∀ s ∈ pieces_loop M H B inner outer (a :: l) drop, s.2.IsFin →
      ∀ p q : ℝ, |p - lo_c.val| ≤ 63 / 10 * u → |q - hi_c.val| ≤ 63 / 10 * u → 0 ≤ p → p ≤ q → q ≤ π / 2 →
        ((∫ θ in p..q, len B inner' outer' θ) -
            (s.1.map fun r => ∫ θ in r.t0.val..r.t1.val, (Set.Icc p q).indicator (len B inner' outer') θ).sum) +
          (s.1.map fun r => ∫ θ in r.t0.val..r.t1.val, (Set.Icc p q)ᶜ.indicator (len B inner' outer') θ).sum ≤
          11141 / 10 ^ 17 * ellL B inner outer + 1127 / 100 * s.2.val * ellH B inner outer := by
  intro s hs fin p q hp hq p0 pq qpi
  have hu := u_nonneg
  have hu1 := u_hi
  have ok : StepOk B inner outer :=
    ⟨hB, hin, fun o h => (hout o h).1, fun o h => (hout o h).2, inner_of_hit M hH hB hin hit⟩
  have rows := loop_rows M H B inner outer l a drop sorted s hs
  have area := marks_area M hH ok sh l a drop marks sorted hd s hs
  have m := area.2.2 fin
  have dv : 0 ≤ s.2.val := by
    rcases area.1 with ⟨-, h⟩ | h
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
  unfold leftOut at m
  have count : (l.length : ℝ) * (10001 / 10 ^ 18 * ellL B inner outer + 10224 / 10000 * s.2.val * ellH B inner outer)
      ≤ 11 * (10001 / 10 ^ 18 * ellL B inner outer + 10224 / 10000 * s.2.val * ellH B inner outer) := by
    refine mul_le_mul_of_nonneg_right (by exact_mod_cast n11) ?_
    exact add_nonneg (mul_nonneg (by positivity) L0) (mul_nonneg (mul_nonneg (by norm_num) dv) E0)
  have e := ends_bound M hH ok sh a.val z az start stop s.1 rows.2.1 rowin _ m p q hp hq p0 pq qpi
  have k : 126 / 10 * u ≤ 11141 / 10 ^ 17 - 11 * (10001 / 10 ^ 18) := by
    have k1 : u ≤ 11103 / 10 ^ 20 := by unfold u; norm_num
    have k4 : (126 : ℝ) / 10 * (11103 / 10 ^ 20) ≤ 11141 / 10 ^ 17 - 11 * (10001 / 10 ^ 18) := by norm_num
    linarith only [k1, k4]
  have kL := mul_le_mul_of_nonneg_right k L0
  have dE : 0 ≤ s.2.val * ellH B inner outer := mul_nonneg dv E0
  generalize ellL B inner outer = L at *
  generalize ellH B inner outer = E at *
  generalize s.2.val = D at *
  linarith only [e, count, kL, dE,
    show (11141 / 10 ^ 17 - 11 * (10001 / 10 ^ 18)) * L = 11141 / 10 ^ 17 * L - 11 * (10001 / 10 ^ 18 * L) by ring,
    show 11 * (10001 / 10 ^ 18 * L + 10224 / 10000 * D * E) =
      11 * (10001 / 10 ^ 18 * L) + 112464 / 10000 * (D * E) by ring,
    show 1127 / 100 * D * E = 1127 / 100 * (D * E) by ring]

/-! ### An example for conclusion 1 -/

open Pieces in
/-- The hypotheses of `ring_pieces.touch_complete` can be met together: the cell `[0,2] × [0,2]`, the ring `[0, ∞)`,
the polar cell `[0, 1]`, the point `θ = 0`, `R = 1`. (For `left_out` see the example of `ring_pieces.contract`.) -/
example (M : ArithModel) :
    let H := Host.nearest M
    let B : Box := ⟨float64Zero, float64Two, float64Zero, float64Two⟩
    HostOk H ∧ BoxOk B ∧ RadOk float64Zero ∧ float64Zero.IsFin ∧ float64One.IsFin ∧ 0 ≤ float64Zero.val ∧
      float64Zero.val ≤ 2 ∧ 0 ≤ float64One.val ∧ float64One.val ≤ 2 ∧ (0 : ℝ) ≤ π / 2 ∧
      B.r0.val ≤ 1 * Real.sin 0 ∧ 1 * Real.sin 0 ≤ B.r1.val ∧ B.z0.val ≤ 1 * Real.cos 0 ∧
      1 * Real.cos 0 ≤ B.z1.val ∧ |0 - float64Zero.val| ≤ 31 / 10 * u * float64Zero.val ∧
      float64Zero.val - 63 / 10 * u ≤ 0 ∧ 0 ≤ float64One.val + 63 / 10 * u := by
  intro H B
  have z0 : float64Zero.val = 0 := val_float64Zero
  have one : float64One.val = 1 := val_float64One
  have two : float64Two.val = 2 := val_float64Two
  have hu := u_nonneg
  have rz : RadOk float64Zero := ⟨isFin_float64Zero, Or.inl z0, by rw [z0]; positivity⟩
  have box : BoxOk B :=
    ⟨rz, rz, isFin_float64Two, isFin_float64Two,
      by show float64Zero.val + 6 / 5 ≤ float64Two.val; rw [z0, two]; norm_num,
      by show float64Zero.val + 6 / 5 ≤ float64Two.val; rw [z0, two]; norm_num,
      by show float64Two.val ≤ 60000; rw [two]; norm_num, by show float64Two.val ≤ 60000; rw [two]; norm_num⟩
  refine ⟨Host.nearest_ok M, box, rz, isFin_float64Zero, isFin_float64One, z0.ge, by rw [z0]; norm_num,
    by rw [one]; norm_num, by rw [one]; norm_num, by positivity, ?_, ?_, ?_, ?_, by simp [z0],
    by rw [z0]; linarith, by rw [one]; linarith⟩
  · show float64Zero.val ≤ 1 * Real.sin 0
    simp [z0]
  · show 1 * Real.sin 0 ≤ float64Two.val
    simp [two]
  · show float64Zero.val ≤ 1 * Real.cos 0
    simp [z0]
  · show 1 * Real.cos 0 ≤ float64Two.val
    simp [two]

end defect.projected
