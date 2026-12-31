import Audit.Common.OriginPiecesSize

/-!
# `holds/covers.py`, `_origin_pieces`: the two ends, the lower bound of "Size", the curve `hi` next to the axis

Page: `holds/covers.md`, section `_origin_pieces`. The model is the one of `OriginPieces.lean` (`Marks`, `Row`).

* `ends_cover`: the fields `lo1`, `hi1`, `lohi` of `Marks` from the held arc sine, error at most `9 * 10^-14`;
  `lo <= asin x_a` and `asin x_b <= hi`.
* `ends_size`: with the relative error `100 u`: `-1.3 * 10^-13 <= lo` and `hi <= pi/2 + 1.3 * 10^-13`.
* `size_below`: **"Size", the lower bound**: `-2 * 10^-13 r2 <= s cos v`, `s sin v` on a new row.
* `axis_hi`: **next to the axis**: a row with `a >= mu` whose `hi` has kind 0 or 4 has
  `hi <= outer (1 + 10^-13) (1 + 8u)`.
-/

open NSOrbit NSOrbit.KitFloat

namespace holds.covers.OriginPieces

/-- `lo = fl (asin x_a - 10^-13)`, `hi = fl (asin x_b + 10^-13)`; `de` is the held `10^-13`, `ha`, `hb` the held arc
sines. -/
theorem ends_cover {xa xb ha hb de lo hi : ℝ} (xa0 : 0 ≤ xa) (ab : xa < xb) (xb1 : xb ≤ 1)
    (hde : |de - 1 / 10 ^ 13| ≤ u * (1 / 10 ^ 13))
    (hha : |ha - Real.arcsin xa| ≤ 9 / 10 ^ 14) (hhb : |hb - Real.arcsin xb| ≤ 9 / 10 ^ 14)
    (hlo : |lo - (ha - de)| ≤ u * |ha - de|) (hhi : |hi - (hb + de)| ≤ u * |hb + de|) :
    -(3 / 10 ^ 13) ≤ lo ∧ lo ≤ Real.arcsin xa ∧ Real.arcsin xb ≤ hi ∧ hi ≤ Real.pi / 2 + 3 / 10 ^ 13 ∧ lo < hi := by
  have hu := u_nonneg
  have us : u ≤ 1 / 10 ^ 15 := by unfold u; norm_num
  have p3 := Real.pi_gt_three
  have p4 := Real.pi_lt_four
  have A0 : 0 ≤ Real.arcsin xa := Real.arcsin_nonneg.2 xa0
  have B1 : Real.arcsin xb ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have AB : Real.arcsin xa < Real.arcsin xb :=
    Real.strictMonoOn_arcsin ⟨by linarith, by linarith⟩ ⟨by linarith, xb1⟩ ab
  have de' := abs_le.1 (hde.trans (mul_le_mul_of_nonneg_right us (by norm_num)))
  have a' := abs_le.1 hha
  have b' := abs_le.1 hhb
  have m1 : |ha - de| ≤ 3 := by rw [abs_le]; constructor <;> linarith [de'.1, de'.2, a'.1, a'.2]
  have m2 : |hb + de| ≤ 3 := by rw [abs_le]; constructor <;> linarith [de'.1, de'.2, b'.1, b'.2]
  have l' := abs_le.1 (hlo.trans (mul_le_mul us m1 (abs_nonneg _) (by norm_num)))
  have h' := abs_le.1 (hhi.trans (mul_le_mul us m2 (abs_nonneg _) (by norm_num)))
  have c1 : lo ≤ Real.arcsin xa := by linarith [de'.1, a'.2, l'.2]
  have c2 : Real.arcsin xb ≤ hi := by linarith [de'.1, b'.1, h'.1]
  exact ⟨by linarith [de'.2, a'.1, l'.1], c1, c2, by linarith [de'.2, b'.2, h'.2], by linarith⟩

/-- With the relative error `100 u` of the arc sine (`Assumptions.md`, section 8, L10) the ends pass `0` and `pi/2` by
at most `1.3 * 10^-13`. -/
theorem ends_size {xa xb ha hb de lo hi : ℝ} (xa0 : 0 ≤ xa) (xb0 : 0 ≤ xb)
    (hde : |de - 1 / 10 ^ 13| ≤ u * (1 / 10 ^ 13))
    (hha : |ha - Real.arcsin xa| ≤ 100 * u * Real.arcsin xa) (hhb : |hb - Real.arcsin xb| ≤ 100 * u * Real.arcsin xb)
    (hlo : |lo - (ha - de)| ≤ u * |ha - de|) (hhi : |hi - (hb + de)| ≤ u * |hb + de|) :
    -(13 / 10 ^ 14) ≤ lo ∧ hi ≤ Real.pi / 2 + 13 / 10 ^ 14 := by
  have hu := u_nonneg
  have us : u ≤ 12 / 10 ^ 17 := by unfold u; norm_num
  have p4 := Real.pi_lt_four
  have A0 : 0 ≤ Real.arcsin xa := Real.arcsin_nonneg.2 xa0
  have A1 : Real.arcsin xa ≤ 2 := by linarith [Real.arcsin_le_pi_div_two xa]
  have B0 : 0 ≤ Real.arcsin xb := Real.arcsin_nonneg.2 xb0
  have B1 : Real.arcsin xb ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have de' := abs_le.1 (hde.trans (mul_le_mul_of_nonneg_right us (by norm_num)))
  have a' := abs_le.1 (hha.trans (mul_le_mul (show 100 * u ≤ 12 / 10 ^ 15 by linarith) A1 A0 (by norm_num)))
  have b' := abs_le.1 (hhb.trans (mul_le_mul (show 100 * u ≤ 12 / 10 ^ 15 by linarith)
    (show Real.arcsin xb ≤ 2 by linarith) B0 (by norm_num)))
  have ha0 : 0 ≤ ha := by
    have h1 := (abs_le.1 hha).1
    have := mul_le_mul_of_nonneg_right (show 100 * u ≤ 1 by linarith) A0
    linarith
  have m1 : |ha - de| ≤ 3 := by rw [abs_le]; constructor <;> linarith [de'.1, de'.2, a'.2]
  have m2 : |hb + de| ≤ 3 := by rw [abs_le]; constructor <;> linarith [de'.1, de'.2, b'.1, b'.2]
  have l' := abs_le.1 (hlo.trans (mul_le_mul us m1 (abs_nonneg _) (by norm_num)))
  have h' := abs_le.1 (hhi.trans (mul_le_mul us m2 (abs_nonneg _) (by norm_num)))
  exact ⟨by linarith [de'.2, l'.1], by linarith [de'.2, b'.2, h'.2]⟩

/-- **"Size", the lower bound.** `lo0`, `hi0` are `ends_size`. -/
theorem size_below (M : Marks) (R : Row M.r2 M.outer) (h : M.Has R) (below : R.a ≤ Real.pi / 2 - 1 / 10 ^ 8)
    (lo0 : -(13 / 10 ^ 14) ≤ M.lo) (hi0 : M.hi ≤ Real.pi / 2 + 13 / 10 ^ 14)
    (v s : ℝ) (va : R.a ≤ v) (vb : v ≤ R.b) (s0 : 0 ≤ s) (sh : s ≤ R.hi v) :
    -(2 / 10 ^ 13) * M.r2 ≤ s * Real.cos v ∧ -(2 / 10 ^ 13) * M.r2 ≤ s * Real.sin v := by
  have hu := u_nonneg
  have us : u ≤ 1 / 10 ^ 15 := by unfold u; norm_num
  have p3 := Real.pi_gt_three
  have p4 := Real.pi_lt_four
  have r0 := M.r2pos
  obtain ⟨al, _, bh, _⟩ := adj M R h
  obtain ⟨S1, S2⟩ := size M R h below v s va vb s0 sh
  have v0 : -(13 / 10 ^ 14) ≤ v := by linarith
  have v1 : v ≤ Real.pi / 2 + 13 / 10 ^ 14 := by linarith
  have big : (1 + 1500 * u) * M.r2 ≤ 1001 / 1000 * M.r2 := mul_le_mul_of_nonneg_right (by linarith) r0.le
  have neg : -(2 / 10 ^ 13) * M.r2 ≤ 0 := by
    have := r0.le; linarith
  -- one coordinate is at least `-1.3 10^-13`, the other at least `0.999`
  have key : ∀ small one : ℝ, -(13 / 10 ^ 14) ≤ small → 999 / 1000 ≤ one → s * one ≤ (1 + 1500 * u) * M.r2 →
      -(2 / 10 ^ 13) * M.r2 ≤ s * small := by
    intro sm one h1 h2 h3
    have h4 := (mul_le_mul_of_nonneg_left h2 s0).trans (h3.trans big)
    have h5 : s ≤ 1003 / 1000 * M.r2 := by linarith
    have h6 := mul_le_mul_of_nonneg_left h1 s0
    linarith
  constructor
  · rcases le_or_gt v (Real.pi / 2) with c | c
    · rcases le_or_gt 0 v with c0 | c0
      · exact neg.trans (mul_nonneg s0 (Real.cos_nonneg_of_mem_Icc ⟨by linarith, c⟩))
      · exact neg.trans (mul_nonneg s0 (Real.cos_nonneg_of_mem_Icc ⟨by linarith, c⟩))
    · set e := v - Real.pi / 2 with he
      have e0 : 0 ≤ e := by rw [he]; linarith
      have e1 : e ≤ 13 / 10 ^ 14 := by rw [he]; linarith
      have ev : v = e + Real.pi / 2 := by rw [he]; ring
      have cv : Real.cos v = -Real.sin e := by rw [ev, Real.cos_add_pi_div_two]
      have sv : Real.sin v = Real.cos e := by rw [ev, Real.sin_add_pi_div_two]
      refine key (Real.cos v) (Real.sin v) ?_ ?_ S2
      · rw [cv]; linarith [Real.sin_le e0]
      · rw [sv]
        have h1 := Real.one_sub_sq_div_two_le_cos (x := e)
        have h2 : e ^ 2 ≤ (13 / 10 ^ 14) ^ 2 := pow_le_pow_left₀ e0 e1 2
        nlinarith only [h1, h2]
  · rcases le_or_gt 0 v with c | c
    · exact neg.trans (mul_nonneg s0 (Real.sin_nonneg_of_nonneg_of_le_pi c (by linarith)))
    · refine key (Real.sin v) (Real.cos v) ?_ ?_ S1
      · have h1 := Real.sin_le (show 0 ≤ -v by linarith)
        rw [Real.sin_neg] at h1
        have h2 : v ≤ Real.sin v := by
          rcases le_or_gt v (-1) with k | k
          · linarith
          have h3 := Real.sin_le (show 0 ≤ -v by linarith)
          rw [Real.sin_neg] at h3
          linarith
        linarith
      · have h1 := Real.one_sub_sq_div_two_le_cos (x := v)
        have h2 : v ^ 2 ≤ (13 / 10 ^ 14) ^ 2 := sq_le_sq' (by linarith) (by linarith)
        nlinarith only [h1, h2]

/-- **Next to the axis**, the curve: a row with `a >= mu` whose `hi` has kind 0 or 4 has
`hi <= outer (1 + 10^-13) (1 + 8u)` on `[a, b]`. `mu` is the held arc sine of the held `z2 / outer`, `z2 = r2`. -/
theorem axis_hi (M : Marks) (R : Row M.r2 M.outer) (h : M.Has R) (lt : M.r2 < M.outer) {qh mu v : ℝ}
    (hq : |qh - M.r2 / M.outer| ≤ u * (M.r2 / M.outer)) (q1 : qh ≤ 1)
    (hmu : (1 - 4 * u) * Real.arcsin qh ≤ mu) (mup : mu ≤ Real.pi / 2) (above : mu ≤ R.a)
    (va : R.a ≤ v) (vb : v ≤ R.b) (kind : R.kind = 0 ∨ R.kind = 4) :
    R.hi v ≤ (1 + 1 / 10 ^ 13) * (1 + 8 * u) * M.outer := by
  have hu := u_nonneg
  have us : u ≤ 1 / 10 ^ 15 := by unfold u; norm_num
  have o0 := M.outer0
  have c2 := R.hc.2
  have one : (1 : ℝ) + 902 * u ≤ (1 + 1 / 10 ^ 13) * (1 + 8 * u) := by
    have h1 : 894 * u ≤ 1 / 10 ^ 13 := by unfold u; norm_num
    have h2 : (0 : ℝ) ≤ 1 / 10 ^ 13 * (8 * u) := by positivity
    linarith
  have two : (1 + 902 * u) * (1 + 6 * u) ≤ (1 + 1 / 10 ^ 13) * (1 + 8 * u) := by
    unfold u; norm_num
  unfold Row.hi
  rcases kind with k | k
  · rw [if_pos k]
    rw [if_pos k] at c2
    exact c2.trans (mul_le_mul_of_nonneg_right one o0.le)
  · have n0 : ¬R.kind = 0 := by omega
    have n3 : ¬R.kind = 3 := by omega
    rw [if_neg n0, if_neg n3]
    rw [if_neg n0] at c2
    obtain ⟨_, _, bh, _⟩ := adj M R h
    have vup : v ≤ Real.pi / 2 + 3 / 10 ^ 13 := (vb.trans bh).trans M.hi1
    obtain ⟨sp, a⟩ := axis_curve M.r2pos lt hq q1 hmu mup (above.trans va) vup
    have c3 : R.c / Real.sin v ≤ (1 + 902 * u) * (M.r2 / Real.sin v) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right c2 sp.le
    refine c3.trans ((mul_le_mul_of_nonneg_left a (by linarith)).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right two o0.le

end holds.covers.OriginPieces

/-- The hypotheses of `ends_cover` can hold: `x_a = 0`, `x_b = 1`, exact library values and no rounding. -/
example : ∃ xa xb ha hb de lo hi : ℝ, 0 ≤ xa ∧ xa < xb ∧ xb ≤ 1 ∧ |de - 1 / 10 ^ 13| ≤ u * (1 / 10 ^ 13) ∧
    |ha - Real.arcsin xa| ≤ 9 / 10 ^ 14 ∧ |hb - Real.arcsin xb| ≤ 9 / 10 ^ 14 ∧
    |lo - (ha - de)| ≤ u * |ha - de| ∧ |hi - (hb + de)| ≤ u * |hb + de| := by
  have hu := u_nonneg
  refine ⟨0, 1, Real.arcsin 0, Real.arcsin 1, 1 / 10 ^ 13, Real.arcsin 0 - 1 / 10 ^ 13,
    Real.arcsin 1 + 1 / 10 ^ 13, le_rfl, one_pos, le_rfl, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [sub_self, abs_zero]
  all_goals first
    | exact mul_nonneg hu (abs_nonneg _)
    | exact mul_nonneg hu (by norm_num)
    | norm_num

#print axioms holds.covers.OriginPieces.ends_cover
#print axioms holds.covers.OriginPieces.ends_size
#print axioms holds.covers.OriginPieces.size_below
#print axioms holds.covers.OriginPieces.axis_hi
