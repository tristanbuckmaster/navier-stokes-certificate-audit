import Audit.Common.OriginPieces

/-!
# `holds/covers.py`, `_origin_pieces`: size, and next to the axis

Page `holds/covers.md`, on the model of `OriginPieces.lean`: `size` (upper bounds), `axis_curve`, `axis_mark`. That
every mark below the last is at most `π/2 - 10^-8` is a hypothesis.
-/

open NSOrbit NSOrbit.KitFloat Complex

namespace holds.covers.OriginPieces

/-- Kind 0: the ratio `q = r2/outer` is at least `0.7`. -/
lemma kind0_ratio (M : Marks) (R : Row M.r2 M.outer) (h : M.Has R) (below : R.a ≤ Real.pi / 2 - 1 / 10 ^ 8)
    (o3 : M.outer * Real.cos R.m ≤ (1 + 102 * u) * M.r2)
    (o4 : 0 < R.m → M.outer * Real.sin R.m ≤ (1 + 102 * u) * M.r2) : 7 / 10 ≤ M.r2 / M.outer := by
  obtain ⟨hu, us⟩ := small_u
  have p3 := Real.pi_gt_three
  have p4 := Real.pi_lt_four
  obtain ⟨al, ab, bh, side⟩ := adj M R h
  have lo1 := M.lo1
  have hi1 := M.hi1
  have th := abs_le.1 M.hth
  have mid := abs_le.1 R.hm
  have split := side M.th (Or.inl rfl)
  have mlt : R.m < Real.pi / 2 := by linarith
  have cp : 0 < Real.cos R.m := Real.cos_pos_of_mem_Ioo ⟨by linarith, mlt⟩
  rw [le_div_iff₀ M.outer0]
  have o3' := o3
  rcases le_or_gt R.m 0 with m0 | m0
  · have : -(1 / 10 ^ 12) ≤ R.m := by linarith
    have c9 : 99 / 100 ≤ Real.cos R.m := by
      have a : 1 - R.m ^ 2 / 2 ≤ Real.cos R.m := Real.one_sub_sq_div_two_le_cos
      have b : R.m ^ 2 ≤ 1 / 10 ^ 4 := by
        have := pow_le_pow_left₀ (abs_nonneg R.m) (abs_le.2 ⟨by linarith, by linarith⟩ : |R.m| ≤ 1 / 100) 2
        rw [sq_abs] at this; linarith
      linarith
    have e := mul_le_mul_of_nonneg_left c9 M.outer0.le
    have f := mul_le_mul_of_nonneg_right (show 1 + 102 * u ≤ 101 / 100 by linarith) M.r2pos.le
    have o0 := M.outer0
    linarith
  · have o4' := o4 m0
    have sp : 0 ≤ Real.sin R.m := (Real.sin_pos_of_pos_of_lt_pi m0 (by linarith)).le
    have one := Real.sin_sq_add_cos_sq R.m
    have a := pow_le_pow_left₀ (mul_nonneg M.outer0.le cp.le) o3' 2
    have b := pow_le_pow_left₀ (mul_nonneg M.outer0.le sp) o4' 2
    have sum : M.outer ^ 2 ≤ 2 * ((1 + 102 * u) * M.r2) ^ 2 := by
      have e : M.outer ^ 2 = (M.outer * Real.sin R.m) ^ 2 + (M.outer * Real.cos R.m) ^ 2 := by
        rw [mul_pow, mul_pow, ← mul_add, one, mul_one]
      linarith
    have k : M.outer ≤ 10 / 7 * M.r2 := by
      refine (sq_le_sq₀ M.outer0.le (by have := M.r2pos; positivity)).1 (sum.trans ?_)
      have f := pow_le_pow_left₀ (show 0 ≤ 1 + 102 * u by linarith)
        (show 1 + 102 * u ≤ 10001 / 10000 by linarith) 2
      have g := mul_le_mul_of_nonneg_right f (sq_nonneg M.r2)
      have := sq_nonneg M.r2
      linarith
    linarith

/-- The mark `acos q`: its cosine is `q` within `133 u q`, and it lies in `[0, 1]`. -/
lemma acos_mark (M : Marks) (lt : M.r2 < M.outer) (q70 : 7 / 10 ≤ M.r2 / M.outer) :
    |Real.cos M.t1 - M.r2 / M.outer| ≤ 133 * u * (M.r2 / M.outer) ∧ 0 ≤ M.t1 ∧ M.t1 ≤ 1 := by
  obtain ⟨hu, us⟩ := small_u
  have p3 := Real.pi_gt_three
  set q := M.r2 / M.outer with hq
  have q1 : q < 1 := by rw [hq, div_lt_one M.outer0]; exact lt
  obtain ⟨hqh, qh1⟩ := M.hqh lt
  rw [← hq] at hqh
  have qq := abs_le.1 hqh
  have uq := mul_le_mul_of_nonneg_right (show u ≤ 1 / 10 ^ 12 by linarith) (show 0 ≤ q by linarith)
  have qhl : 69 / 100 ≤ M.qh := by linarith
  set t0 := Real.arccos M.qh with ht0
  have t00 : 0 ≤ t0 := Real.arccos_nonneg _
  have ct0 : Real.cos t0 = M.qh := Real.cos_arccos (by linarith) qh1.le
  have t08 : t0 ≤ 9 / 10 := by
    have a : Real.cos (9 / 10) ≤ 69 / 100 := by
      have := Real.cos_bound (x := 9 / 10) (by rw [abs_of_nonneg] <;> norm_num)
      have := (abs_le.1 this).2
      rw [abs_of_nonneg (show (0 : ℝ) ≤ 9 / 10 by norm_num)] at this
      linarith
    by_contra c
    rw [not_le] at c
    have pi0 : t0 ≤ Real.pi := Real.arccos_le_pi _
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (show (0 : ℝ) ≤ 9 / 10 by norm_num) pi0 c
    linarith
  have e1 : |M.t1 - t0| ≤ 90 * u :=
    (M.ht1 lt).trans (by have := mul_le_mul_of_nonneg_left t08 (show 0 ≤ 100 * u by linarith); linarith)
  have ct : |Real.cos M.t1 - M.qh| ≤ 91 * u := by
    have a := (held_angle (t := M.t1) (t0 := t0) (show 0 ≤ 90 * u by linarith) e1).1
    rw [ct0] at a
    refine a.trans ?_
    have b := mul_le_mul_of_nonneg_right (Real.abs_sin_le_one t0) (show 0 ≤ 90 * u by linarith)
    have c := mul_le_mul_of_nonneg_left (show 8100 * u ≤ 2 by linarith) hu
    linarith
  have ctq : |Real.cos M.t1 - q| ≤ 133 * u * q := by
    have a := abs_sub_le (Real.cos M.t1) M.qh q
    have b := mul_le_mul_of_nonneg_left q70 (show 0 ≤ 132 * u by linarith)
    linarith
  have ctq' := abs_le.1 ctq
  have t10 : 0 ≤ M.t1 := by
    have a := abs_le.1 (M.ht1 lt)
    rw [← ht0] at a
    have b := mul_le_mul_of_nonneg_right (show 100 * u ≤ 1 by linarith) t00
    linarith [a.1]
  have t1p : M.t1 ≤ 1 := by
    have := (abs_le.1 e1).2; linarith
  exact ⟨ctq, t10, t1p⟩

/-- Kind 0: the cosine stays below `q (1 + 590 u)` (the mark `acos q`). -/
lemma kind0_cos (M : Marks) (R : Row M.r2 M.outer) (h : M.Has R) (below : R.a ≤ Real.pi / 2 - 1 / 10 ^ 8)
    (v : ℝ) (va : R.a ≤ v) (vb : v ≤ R.b) (lt : M.r2 < M.outer) (q70 : 7 / 10 ≤ M.r2 / M.outer)
    (o3 : M.outer * Real.cos R.m ≤ (1 + 102 * u) * M.r2) :
    Real.cos v ≤ (1 + 590 * u) * (M.r2 / M.outer) := by
  obtain ⟨hu, us⟩ := small_u
  have p3 := Real.pi_gt_three
  have p4 := Real.pi_lt_four
  obtain ⟨al, ab, bh, side⟩ := adj M R h
  have lo1 := M.lo1
  have hi1 := M.hi1
  have th := abs_le.1 M.hth
  have mid := abs_le.1 R.hm
  have split := side M.th (Or.inl rfl)
  have mlt : R.m < Real.pi / 2 := by linarith
  have cp : 0 < Real.cos R.m := Real.cos_pos_of_mem_Ioo ⟨by linarith, mlt⟩
  set q := M.r2 / M.outer with hq
  obtain ⟨ctq, t10, t1p⟩ := acos_mark M lt q70
  rw [← hq] at ctq
  have ctq' := abs_le.1 ctq
  have v0' : -(1 / 10 ^ 12) ≤ v := by linarith
  rcases side M.t1 (Or.inr (Or.inl ⟨lt, rfl⟩)) with s' | s'
  · have a : Real.cos v ≤ Real.cos M.t1 :=
      Real.cos_le_cos_of_nonneg_of_le_pi t10 (by linarith) (s'.trans va)
    have b := mul_nonneg hu (show 0 ≤ q by linarith)
    linarith [ctq'.2]
  · have bt : R.b ≤ 1 := s'.trans t1p
    have cb : Real.cos M.t1 - 1 / 10 ^ 20 ≤ Real.cos R.b := by
      rcases le_or_gt 0 R.b with b0 | b0
      · have := Real.cos_le_cos_of_nonneg_of_le_pi b0 (show M.t1 ≤ Real.pi by linarith) s'
        linarith
      · have a : 1 - R.b ^ 2 / 2 ≤ Real.cos R.b := Real.one_sub_sq_div_two_le_cos
        have b : R.b ^ 2 ≤ 1 / 10 ^ 22 := by
          have := pow_le_pow_left₀ (abs_nonneg R.b)
            (abs_le.2 ⟨by linarith, by linarith⟩ : |R.b| ≤ 1 / 10 ^ 11) 2
          rw [sq_abs] at this; linarith
        have := Real.cos_le_one M.t1
        linarith
    have am : Real.cos R.a + Real.cos R.b ≤ 2 * Real.cos ((R.a + R.b) / 2) := by
      have e : Real.cos R.a + Real.cos R.b = 2 * Real.cos ((R.a + R.b) / 2) * Real.cos ((R.a - R.b) / 2) :=
        Real.cos_add_cos _ _
      have p : 0 ≤ Real.cos ((R.a + R.b) / 2) :=
        (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).le
      rw [e]
      exact mul_le_of_le_one_right (by linarith) (Real.cos_le_one _)
    have cm : Real.cos R.m ≤ (1 + 102 * u) * q := by
      rw [hq, ← mul_div_assoc, le_div_iff₀ M.outer0]
      linarith
    have mm : |Real.cos ((R.a + R.b) / 2) - Real.cos R.m| ≤ 2 * u := by
      have a := (held_angle (t := (R.a + R.b) / 2) (t0 := R.m) hu
        (by rw [abs_sub_comm]; exact R.hm)).1
      refine a.trans ?_
      have b := mul_le_mul_of_nonneg_right (Real.abs_sin_le_one R.m) hu
      have c := mul_le_mul_of_nonneg_left (show u ≤ 1 by linarith) hu
      linarith
    have av : Real.cos v ≤ Real.cos R.a + 1 / 10 ^ 20 := by
      rcases le_or_gt 0 R.a with a0 | a0
      · have := Real.cos_le_cos_of_nonneg_of_le_pi a0 (show v ≤ Real.pi by linarith) va
        linarith
      · have a : 1 - R.a ^ 2 / 2 ≤ Real.cos R.a := Real.one_sub_sq_div_two_le_cos
        have b : R.a ^ 2 ≤ 1 / 10 ^ 22 := by
          have := pow_le_pow_left₀ (abs_nonneg R.a)
            (abs_le.2 ⟨by linarith, by linarith⟩ : |R.a| ≤ 1 / 10 ^ 11) 2
          rw [sq_abs] at this; linarith
        have := Real.cos_le_one v
        linarith
    have q0 : 0 ≤ q := by linarith
    have uq7 := mul_le_mul_of_nonneg_left q70 hu
    have tiny : (1 : ℝ) / 10 ^ 20 ≤ u * q := by
      have : (1 : ℝ) / 10 ^ 18 ≤ u := by unfold u; norm_num
      linarith
    have mm2 := (abs_le.1 mm).2
    linarith [ctq'.1]

/-- The mark `asin q`: its sine is `q` within `103 u q`; where it lies; it is large when `q` is near `1`; and when
it is at or above `pi/2`, `q (1 + 590 u) >= 1`. -/
lemma asin_mark (M : Marks) (lt : M.r2 < M.outer) (q70 : 7 / 10 ≤ M.r2 / M.outer) :
    |Real.sin M.t2 - M.r2 / M.outer| ≤ 103 * u * (M.r2 / M.outer) ∧ 1 / 2 ≤ M.t2 ∧
      M.t2 ≤ Real.pi / 2 + 1 / 10 ^ 12 ∧ (98 / 100 ≤ M.r2 / M.outer → 11 / 10 ≤ M.t2) ∧
      (Real.pi / 2 ≤ M.t2 → 1 ≤ (1 + 590 * u) * (M.r2 / M.outer)) := by
  obtain ⟨hu, us⟩ := small_u
  have p3 := Real.pi_gt_three
  have p4 := Real.pi_lt_four
  set q := M.r2 / M.outer with hq
  have q1 : q < 1 := by rw [hq, div_lt_one M.outer0]; exact lt
  obtain ⟨hqh, qh1⟩ := M.hqh lt
  rw [← hq] at hqh
  have qq := abs_le.1 hqh
  have uq := mul_le_mul_of_nonneg_right (show u ≤ 1 / 10 ^ 12 by linarith) (show 0 ≤ q by linarith)
  have qhl : 69 / 100 ≤ M.qh := by linarith
  set t0 := Real.arcsin M.qh with ht0
  have t00 : 0 ≤ t0 := Real.arcsin_nonneg.2 (by linarith)
  have st0 : Real.sin t0 = M.qh := Real.sin_arcsin (by linarith) qh1.le
  have t0p : t0 ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have t07 : 69 / 100 ≤ t0 := by
    have := Real.sin_le t00
    linarith
  have ct0 : |Real.cos t0| * t0 ≤ M.qh := by
    have c0 : 0 ≤ Real.cos t0 := Real.cos_nonneg_of_mem_Icc ⟨by linarith, t0p⟩
    rw [abs_of_nonneg c0]
    rcases eq_or_lt_of_le t0p with e | e
    · rw [e, Real.cos_pi_div_two, zero_mul]; linarith
    have cp' : 0 < Real.cos t0 := Real.cos_pos_of_mem_Ioo ⟨by linarith, e⟩
    have := Real.le_tan t00 e
    rw [Real.tan_eq_sin_div_cos, le_div_iff₀ cp', st0] at this
    linarith
  have e1 : |M.t2 - t0| ≤ 100 * u * t0 := M.ht2 lt
  have st : |Real.sin M.t2 - M.qh| ≤ 101 * u * M.qh := by
    have a := (held_angle (t := M.t2) (t0 := t0) (show 0 ≤ 100 * u * t0 by positivity) e1).2
    rw [st0] at a
    refine a.trans ?_
    have b := mul_le_mul_of_nonneg_left ct0 (show 0 ≤ 100 * u by linarith)
    have c : (100 * u * t0) ^ 2 / 2 ≤ u * M.qh := by
      have t2 : t0 ≤ 2 := by linarith
      have d := pow_le_pow_left₀ t00 t2 2
      have e := mul_le_mul_of_nonneg_left d (show 0 ≤ (100 * u) ^ 2 / 2 by positivity)
      have f := mul_le_mul_of_nonneg_left (show 20000 * u ≤ 69 / 100 by linarith) hu
      have g := mul_le_mul_of_nonneg_left qhl hu
      linarith
    linarith
  have stq : |Real.sin M.t2 - q| ≤ 103 * u * q := by
    have a := abs_sub_le (Real.sin M.t2) M.qh q
    have b := mul_le_mul_of_nonneg_left (show M.qh ≤ (1 + u) * q by linarith [qq.2]) (show 0 ≤ 101 * u by linarith)
    have c := mul_le_mul_of_nonneg_right
      (show u + 101 * u * (1 + u) ≤ 103 * u by
        have := mul_le_mul_of_nonneg_left (show u ≤ 1 / 101 by linarith) hu
        linarith) (show 0 ≤ q by linarith)
    linarith
  have stq' := abs_le.1 stq
  have t2l : 1 / 2 ≤ M.t2 := by
    have a := (abs_le.1 e1).1
    have b := mul_le_mul_of_nonneg_right (show 100 * u ≤ 1 / 100 by linarith) t00
    linarith
  have t2u : M.t2 ≤ Real.pi / 2 + 1 / 10 ^ 12 := by
    have a := (abs_le.1 e1).2
    have b := mul_le_mul (show 100 * u ≤ 1 / 10 ^ 13 by linarith) (show t0 ≤ 2 by linarith) t00 (by norm_num)
    linarith
  refine ⟨stq, t2l, t2u, fun r9 => ?_, fun d => ?_⟩
  · have t12 : 12 / 10 ≤ t0 := by
      have a : Real.sin (12 / 10) ≤ 95 / 100 := by
        have e : Real.sin (12 / 10) = Real.cos (Real.pi / 2 - 12 / 10) := (Real.cos_pi_div_two_sub _).symm
        have y1 : 37 / 100 ≤ Real.pi / 2 - 12 / 10 := by have := Real.pi_gt_d2; linarith
        have c1 : Real.cos (Real.pi / 2 - 12 / 10) ≤ Real.cos (37 / 100) :=
          Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith) y1
        have c2 := Real.cos_bound (x := 37 / 100) (by rw [abs_of_nonneg] <;> norm_num)
        have c3 := (abs_le.1 c2).2
        rw [abs_of_nonneg (show (0 : ℝ) ≤ 37 / 100 by norm_num)] at c3
        rw [e]; linarith
      by_contra c'
      rw [not_le] at c'
      have := Real.sin_le_sin_of_le_of_le_pi_div_two (show -(Real.pi / 2) ≤ t0 by linarith)
        (show (12 / 10 : ℝ) ≤ Real.pi / 2 by have := Real.pi_gt_d2; linarith) c'.le
      linarith [qq.1]
    have t21 : 11 / 10 ≤ M.t2 := by
      have a := (abs_le.1 e1).1
      have b := mul_le_mul (show 100 * u ≤ 1 / 100 by linarith) (show t0 ≤ 2 by linarith) t00 (by norm_num)
      linarith
    exact t21
  · have f : |t0 - Real.pi / 2| ≤ 100 * u * t0 := by
      rw [abs_le]
      constructor
      · have := (abs_le.1 e1).2; linarith
      · have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 100) hu) t00; linarith
    have g := (held_angle (t := t0) (t0 := Real.pi / 2) (show 0 ≤ 100 * u * t0 by positivity) f).2
    rw [st0, Real.sin_pi_div_two, Real.cos_pi_div_two, abs_zero, zero_mul, zero_add] at g
    have h1 : (100 * u * t0) ^ 2 / 2 ≤ u := by
      have d2 := pow_le_pow_left₀ t00 (show t0 ≤ 2 by linarith) 2
      have e2 := mul_le_mul_of_nonneg_left d2 (show 0 ≤ (100 * u) ^ 2 / 2 by positivity)
      have f2 := mul_le_mul_of_nonneg_left (show 20000 * u ≤ 1 by linarith) hu
      linarith
    have h2 := (abs_le.1 (g.trans h1)).1
    have h3 := mul_le_mul_of_nonneg_left q70 hu
    have h4 := mul_le_mul_of_nonneg_left (show q ≤ 1 by linarith) hu
    linarith [qq.2]

/-- Kind 0: the sine stays below `q (1 + 590 u)` (the mark `asin q`). -/
lemma kind0_sin (M : Marks) (R : Row M.r2 M.outer) (h : M.Has R) (below : R.a ≤ Real.pi / 2 - 1 / 10 ^ 8)
    (v : ℝ) (va : R.a ≤ v) (vb : v ≤ R.b) (lt : M.r2 < M.outer) (q70 : 7 / 10 ≤ M.r2 / M.outer)
    (o3 : M.outer * Real.cos R.m ≤ (1 + 102 * u) * M.r2)
    (o4 : 0 < R.m → M.outer * Real.sin R.m ≤ (1 + 102 * u) * M.r2) :
    Real.sin v ≤ (1 + 590 * u) * (M.r2 / M.outer) := by
  obtain ⟨hu, us⟩ := small_u
  have p3 := Real.pi_gt_three
  have p4 := Real.pi_lt_four
  obtain ⟨al, ab, bh, side⟩ := adj M R h
  have lo1 := M.lo1
  have hi1 := M.hi1
  have th := abs_le.1 M.hth
  have mid := abs_le.1 R.hm
  have split := side M.th (Or.inl rfl)
  have mlt : R.m < Real.pi / 2 := by linarith
  have cp : 0 < Real.cos R.m := Real.cos_pos_of_mem_Ioo ⟨by linarith, mlt⟩
  set q := M.r2 / M.outer with hq
  have q1 : q < 1 := by rw [hq, div_lt_one M.outer0]; exact lt
  obtain ⟨stq, t2l, t2u, near1, past⟩ := asin_mark M lt q70
  rw [← hq] at stq near1 past
  have stq' := abs_le.1 stq
  rcases le_or_gt R.m 0 with c | sm
  · -- a row next to the axis: `v` is tiny
    have bt : v ≤ 1 / 10 ^ 12 := by linarith [mid.1]
    have st : Real.sin v ≤ 1 / 10 ^ 12 := by
      rcases le_or_gt 0 v with v0 | v0
      · exact (Real.sin_le v0).trans bt
      · exact (Real.sin_nonpos_of_nonpos_of_neg_pi_le v0.le (by linarith)).trans (by positivity)
    linarith [mul_nonneg hu (show 0 ≤ q by linarith)]
  have o4' := o4 sm
  have sm' : Real.sin R.m ≤ (1 + 102 * u) * q := by
    rw [hq, ← mul_div_assoc, le_div_iff₀ M.outer0]
    linarith
  have v0' : -(1 / 10 ^ 12) ≤ v := by linarith
  rcases side M.t2 (Or.inr (Or.inr ⟨lt, rfl⟩)) with s' | s'
  swap
  · set tm := min M.t2 (Real.pi / 2) with htm
    have vt : v ≤ M.t2 := vb.trans s'
    have b := mul_nonneg hu (show 0 ≤ q by linarith)
    rcases le_or_gt v (Real.pi / 2) with c | c
    · have a : Real.sin v ≤ Real.sin tm :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (min_le_right _ _) (le_min vt c)
      rcases le_total M.t2 (Real.pi / 2) with d | d
      · rw [htm, min_eq_left d] at a
        linarith [stq'.2]
      · rw [htm, min_eq_right d, Real.sin_pi_div_two] at a
        have e := past d
        linarith
    · have e := past (by linarith)
      exact (Real.sin_le_one _).trans e
  · have a0 : 1 / 2 ≤ R.a := t2l.trans s'
    have bb : R.b ≤ Real.pi / 2 + 1 / 10 ^ 12 := by linarith
    have sa : Real.sin M.t2 - 1 / 10 ^ 20 ≤ Real.sin R.a := by
      rcases le_or_gt M.t2 (Real.pi / 2) with c | c
      · have := Real.sin_le_sin_of_le_of_le_pi_div_two (show -(Real.pi / 2) ≤ M.t2 by linarith)
          (show R.a ≤ Real.pi / 2 by linarith) s'
        linarith
      · linarith
    have am : Real.sin R.a + Real.sin R.b ≤ 2 * Real.sin ((R.a + R.b) / 2) := by
      have e : Real.sin R.a + Real.sin R.b = 2 * Real.sin ((R.a + R.b) / 2) * Real.cos ((R.a - R.b) / 2) := by
        rw [Real.sin_add_sin]
      have p : 0 ≤ Real.sin ((R.a + R.b) / 2) :=
        (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le
      rw [e]
      exact mul_le_of_le_one_right (by linarith) (Real.cos_le_one _)
    have mm : |Real.sin ((R.a + R.b) / 2) - Real.sin R.m| ≤ 2 * u := by
      have a := (held_angle (t := (R.a + R.b) / 2) (t0 := R.m) hu
        (by rw [abs_sub_comm]; exact R.hm)).2
      refine a.trans ?_
      have b := mul_le_mul_of_nonneg_right (Real.abs_cos_le_one R.m) hu
      have c := mul_le_mul_of_nonneg_left (show u ≤ 1 by linarith) hu
      linarith
    have vle : Real.sin v ≤ Real.sin R.b + 1 / 10 ^ 20 := by
      rcases le_or_gt R.b (Real.pi / 2) with c | c
      · have := Real.sin_le_sin_of_le_of_le_pi_div_two (show -(Real.pi / 2) ≤ v by linarith) c vb
        linarith
      · have a : 1 - (R.b - Real.pi / 2) ^ 2 / 2 ≤ Real.cos (R.b - Real.pi / 2) :=
          Real.one_sub_sq_div_two_le_cos
        rw [Real.cos_sub_pi_div_two] at a
        have b : (R.b - Real.pi / 2) ^ 2 ≤ 1 / 10 ^ 22 := by
          have := pow_le_pow_left₀ (show (0 : ℝ) ≤ R.b - Real.pi / 2 by linarith)
            (show R.b - Real.pi / 2 ≤ 1 / 10 ^ 11 by linarith) 2
          linarith
        have := Real.sin_le_one v
        linarith
    have q0 : 0 ≤ q := by linarith
    have uq7 := mul_le_mul_of_nonneg_left q70 hu
    have tiny : (1 : ℝ) / 10 ^ 20 ≤ u * q := by
      have : (1 : ℝ) / 10 ^ 18 ≤ u := by unfold u; norm_num
      linarith
    have mm2 := (abs_le.1 mm).2
    linarith [stq'.1]

/-- **Size.** Every point `(s cos v, s sin v)` of the image of a new row has both coordinates `<= r2 (1 + 1500 u)`. -/
theorem size (M : Marks) (R : Row M.r2 M.outer) (h : M.Has R) (below : R.a ≤ Real.pi / 2 - 1 / 10 ^ 8)
    (v s : ℝ) (va : R.a ≤ v) (vb : v ≤ R.b) (s0 : 0 ≤ s) (sh : s ≤ R.hi v) :
    s * Real.cos v ≤ (1 + 1500 * u) * M.r2 ∧ s * Real.sin v ≤ (1 + 1500 * u) * M.r2 := by
  obtain ⟨hu, us⟩ := small_u
  have p3 := Real.pi_gt_three
  have p4 := Real.pi_lt_four
  have df := defined M R h below v va vb
  obtain ⟨al, ab, bh, side⟩ := adj M R h
  have lo1 := M.lo1
  have hi1 := M.hi1
  have th := abs_le.1 M.hth
  have mid := abs_le.1 R.hm
  have split := side M.th (Or.inl rfl)
  have mlt : R.m < Real.pi / 2 := by linarith
  have cp : 0 < Real.cos R.m := Real.cos_pos_of_mem_Ioo ⟨by linarith, mlt⟩
  have c2 := R.hc.2
  have ch := R.choice
  unfold Chosen at ch
  unfold Row.hi at sh
  rcases ch with ⟨k0, le3, le4⟩ | ⟨k3, _, le⟩ | ⟨k4, m0, _, le⟩
  · -- the outer circle
    rw [if_pos k0] at sh c2
    have o3 := outer_vs M.r2pos cp R.hcm R.h3 le3
    have o4 : 0 < R.m → M.outer * Real.sin R.m ≤ (1 + 102 * u) * M.r2 := fun m0 =>
      outer_vs M.r2pos (Real.sin_pos_of_pos_of_lt_pi m0 (by linarith)) R.hsm R.h4 (le4 m0)
    -- the ratio `q` is at least `0.7`
    have q7 : M.r2 < M.outer → 7 / 10 ≤ M.r2 / M.outer := fun _ => kind0_ratio M R h below o3 o4
    exact ⟨size_outer M.outer0 s0 sh c2 (Real.cos_le_one _)
        (fun lt => kind0_cos M R h below v va vb lt (q7 lt) o3) M.r2pos,
      size_outer M.outer0 s0 sh c2 (Real.sin_le_one _)
        (fun lt => kind0_sin M R h below v va vb lt (q7 lt) o3 o4) M.r2pos⟩
  · -- `r2 / cos`
    have n0 : ¬R.kind = 0 := by omega
    rw [if_neg n0, if_pos k3] at sh
    rw [if_neg n0] at c2
    have cv : 0 < Real.cos v := lt_of_lt_of_le (by norm_num) (df.1 k3)
    have mup : R.m ≤ Real.pi / 4 + 103 * u := by
      rcases le_or_gt R.m 0 with m0 | m0
      · linarith
      have sp : 0 < Real.sin R.m := Real.sin_pos_of_pos_of_lt_pi m0 (by linarith)
      exact mid_bound mlt.le (quotient_le M.r2pos cp sp R.hcm R.hsm R.h3 R.h4 (le m0))
    have bup : v ≤ Real.pi / 4 + 290 * u := by
      rcases split with s' | s'
      · linarith
      · linarith
    have t : Real.sin v ≤ (1 + 597 * u) * Real.cos v := by
      rcases le_or_gt 0 v with v0 | v0
      · exact tan_near v0 bup
      · have a := Real.sin_nonpos_of_nonpos_of_neg_pi_le v0.le (by linarith)
        exact a.trans (mul_nonneg (by linarith) cv.le)
    exact size_corner M.r2pos s0 cv sh c2 t
  · -- `r2 / sin`
    have n0 : ¬R.kind = 0 := by omega
    have n3 : ¬R.kind = 3 := by omega
    rw [if_neg n0, if_neg n3] at sh
    rw [if_neg n0] at c2
    have sv : 0 < Real.sin v := lt_of_lt_of_le (by norm_num) (df.2 k4)
    have sp : 0 < Real.sin R.m := Real.sin_pos_of_pos_of_lt_pi m0 (by linarith)
    have q := quotient_le M.r2pos sp cp R.hsm R.hcm R.h4 R.h3 le
    have mlow : Real.pi / 4 - 103 * u ≤ R.m := by
      have := mid_bound (m := Real.pi / 2 - R.m) (by linarith) (by
        rwa [Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub])
      linarith
    have alow : Real.pi / 4 - 290 * u ≤ v := by
      rcases split with s' | s'
      · linarith
      · linarith
    have t : Real.cos v ≤ (1 + 597 * u) * Real.sin v := by
      rcases le_or_gt v (Real.pi / 2) with c | c
      · have := tan_near (v := Real.pi / 2 - v) (by linarith) (by linarith)
        rwa [Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub] at this
      · have a : Real.cos v ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le c.le (by linarith)
        exact a.trans (mul_nonneg (by linarith) sv.le)
    exact (size_corner M.r2pos s0 sv sh c2 t).symm

/-- **Next to the axis (ii).** `mu` is the held arc sine of the held `z2/outer`, `z2 < outer`: for
`mu <= v <= pi/2 + 2.1 10^-13`, `z2 / sin v <= outer (1 + 6 u)`. -/
theorem axis_curve {z2 outer qh mu v : ℝ} (z0 : 0 < z2) (lt : z2 < outer) (hq : |qh - z2 / outer| ≤ u * (z2 / outer))
    (q1 : qh ≤ 1) (hmu : (1 - 4 * u) * Real.arcsin qh ≤ mu) (mup : mu ≤ Real.pi / 2) (mv : mu ≤ v)
    (vup : v ≤ Real.pi / 2 + 3 / 10 ^ 13) : 0 < Real.sin v ∧ z2 / Real.sin v ≤ (1 + 6 * u) * outer := by
  obtain ⟨hu, us⟩ := small_u
  have p3 := Real.pi_gt_three
  have o0 : 0 < outer := z0.trans lt
  set q := z2 / outer with hqq
  have q0 : 0 < q := div_pos z0 o0
  have q11 : q < 1 := by rw [hqq, div_lt_one o0]; exact lt
  have qq := abs_le.1 hq
  have uq := mul_le_mul_of_nonneg_right (show u ≤ 1 / 10 ^ 12 by linarith) q0.le
  have qh0 : 0 ≤ qh := by linarith
  set t0 := Real.arcsin qh with ht0
  have t00 : 0 ≤ t0 := Real.arcsin_nonneg.2 qh0
  have t0p : t0 ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have st0 : Real.sin t0 = qh := Real.sin_arcsin (by linarith) q1
  set k := 1 - 4 * u with hk
  have k0 : 0 ≤ k := by rw [hk]; linarith
  have k1 : k ≤ 1 := by rw [hk]; linarith
  have conc : k * qh ≤ Real.sin (k * t0) := by
    have c := strictConcaveOn_sin_Icc.concaveOn.2 (show (0 : ℝ) ∈ Set.Icc 0 Real.pi from
      ⟨le_rfl, by linarith⟩) (show t0 ∈ Set.Icc 0 Real.pi from ⟨t00, by linarith⟩)
      (show 0 ≤ 1 - k by linarith) k0 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.sin_zero, st0] at c
    exact c
  have mu0 : 0 ≤ mu := le_trans (mul_nonneg k0 t00) hmu
  have smu : k * qh ≤ Real.sin mu :=
    conc.trans (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [mul_nonneg k0 t00]) mup hmu)
  have low : (1 - 55 / 10 * u) * q ≤ Real.sin v := by
    rcases le_or_gt v (Real.pi / 2) with c | c
    · have a := smu.trans (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) c mv)
      refine le_trans ?_ a
      have b := mul_le_mul_of_nonneg_left (show (1 - u) * q ≤ qh by linarith [qq.1]) k0
      have d : (1 - 55 / 10 * u) * q ≤ k * ((1 - u) * q) := by
        have e := mul_nonneg (mul_nonneg hu hu) q0.le
        have f := mul_nonneg hu q0.le
        rw [hk]; linarith
      linarith
    · have a : 1 - (v - Real.pi / 2) ^ 2 / 2 ≤ Real.cos (v - Real.pi / 2) := Real.one_sub_sq_div_two_le_cos
      rw [Real.cos_sub_pi_div_two] at a
      have b : (v - Real.pi / 2) ^ 2 ≤ 1 / 10 ^ 24 := by
        have := pow_le_pow_left₀ (show (0 : ℝ) ≤ v - Real.pi / 2 by linarith)
          (show v - Real.pi / 2 ≤ 3 / 10 ^ 13 by linarith) 2
        linarith
      have tiny : (1 : ℝ) / 10 ^ 18 ≤ u := by unfold u; norm_num
      have d := mul_le_mul_of_nonneg_left q11.le (show 0 ≤ 1 - 55 / 10 * u by linarith)
      linarith
  have sp : 0 < Real.sin v := lt_of_lt_of_le (mul_pos (by linarith) q0) low
  refine ⟨sp, ?_⟩
  rw [div_le_iff₀ sp]
  have a := mul_le_mul_of_nonneg_left low (show 0 ≤ (1 + 6 * u) * outer from mul_nonneg (by linarith) o0.le)
  have e : outer * q = z2 := by rw [hqq]; field_simp
  have b : z2 ≤ (1 + 6 * u) * outer * ((1 - 55 / 10 * u) * q) := by
    have f : 1 ≤ (1 + 6 * u) * (1 - 55 / 10 * u) := by
      have := mul_le_mul_of_nonneg_left (show 33 * u ≤ 1 / 2 by linarith) hu
      linarith
    have g := mul_le_mul_of_nonneg_right f z0.le
    have h : (1 + 6 * u) * outer * ((1 - 55 / 10 * u) * q) = (1 + 6 * u) * (1 - 55 / 10 * u) * (outer * q) := by ring
    rw [h, e]; linarith
  linarith

/-- **Next to the axis (i)**, the arc cosine: `q >= (1 - 4u)/400` gives a held angle `<= pi/2 - 1/400`. -/
theorem axis_mark {qh t1 : ℝ} (q0 : (1 - 4 * u) / 400 ≤ qh) (q1 : qh ≤ 1)
    (ht : |t1 - Real.arccos qh| ≤ 100 * u * Real.arccos qh) : t1 ≤ Real.pi / 2 - 1 / 400 := by
  obtain ⟨hu, us⟩ := small_u
  have p3 := Real.pi_gt_three
  have p4 := Real.pi_lt_four
  have q24 : 24 / 10000 ≤ qh := by linarith
  set th := Real.arcsin qh with hth
  have th0 : 0 ≤ th := Real.arcsin_nonneg.2 (by linarith)
  have sth : Real.sin th = qh := Real.sin_arcsin (by linarith) q1
  have qth : qh ≤ th := by rw [← sth]; exact Real.sin_le th0
  have key : (1 - 4 * u) / 400 + 1 / 10 ^ 10 ≤ th := by
    rcases le_or_gt (1 / 100) th with c | c
    · linarith
    have s := Real.sin_bound (x := th) (by rw [abs_of_nonneg th0]; linarith)
    have s' := (abs_le.1 s).2
    rw [abs_of_nonneg th0, sth] at s'
    have t3 : (24 / 10000 : ℝ) ^ 3 ≤ th ^ 3 := pow_le_pow_left₀ (by norm_num) (q24.trans qth) 3
    have t4 : th ^ 4 ≤ th ^ 3 / 100 := by
      have := mul_le_mul_of_nonneg_left c.le (pow_nonneg th0 3)
      have e : th ^ 4 = th ^ 3 * th := by ring
      linarith
    have : (24 / 10000 : ℝ) ^ 3 = 13824 / 10 ^ 12 := by norm_num
    have t5 : th ^ 5 ≤ th ^ 3 / 10000 := by
      have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ th0 c.le 2) (pow_nonneg th0 3)
      have e : th ^ 5 = th ^ 3 * th ^ 2 := by ring
      linarith
    linarith
  have ac : Real.arccos qh = Real.pi / 2 - th := by rw [hth, Real.arccos_eq_pi_div_two_sub_arcsin]
  have ac0 := Real.arccos_nonneg qh
  have ac2 : Real.arccos qh ≤ 2 := by rw [ac]; linarith
  have a := (abs_le.1 ht).2
  have b := mul_le_mul_of_nonneg_left ac2 (show 0 ≤ 100 * u by linarith)
  rw [ac] at a b
  linarith

end holds.covers.OriginPieces

#print axioms holds.covers.OriginPieces.kind0_ratio
#print axioms holds.covers.OriginPieces.acos_mark
#print axioms holds.covers.OriginPieces.kind0_cos
#print axioms holds.covers.OriginPieces.asin_mark
#print axioms holds.covers.OriginPieces.kind0_sin
#print axioms holds.covers.OriginPieces.size
#print axioms holds.covers.OriginPieces.axis_curve
#print axioms holds.covers.OriginPieces.axis_mark
