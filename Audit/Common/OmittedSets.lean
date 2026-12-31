import Audit.Common.DoubleGap

/-!
# The omitted sets of `projected_defect`

`defect/projected.md`, `projected_defect`, "Why" (ii), (iii) and "Very thin rings": `omitted_paid`, `thin_a`,
`thin_b`, `thin_c`, `drop_large`, `thin_ring_width`, `thin_marks`, `thin_window`, `angle_sums`, `term_counts`.
That the program computes these quantities is not here.
-/

open NSOrbit NSOrbit.KitFloat DoubleGap

namespace OmittedSets

/-! ## `projected_defect`: the omitted sets (DF6) -/

/-- "Why" (iii). -/
theorem omitted_paid {d : ℝ} (d0 : 0 ≤ d) :
    122 / 100 * (115 / 10 ^ 15 + 1127 / 100 * d) ≤ 141 / 10 ^ 15 + 1375 / 100 * d := by
  linarith

/-- `X` of "Very thin rings": `1.22 t_max sigma (1 + 6.2 u outer / y)`. -/
noncomputable def thinX (t σ O y : ℝ) : ℝ := 122 / 100 * t * σ * (1 + 62 / 10 * u * O / y)

private lemma thinX_le {t σ O y T S k : ℝ} (t0 : 0 ≤ t) (tT : t ≤ T) (s0 : 0 ≤ σ) (sS : σ ≤ S) (O0 : 0 < O)
    (k0 : 0 < k) (hy : k * u * O ≤ y) : thinX t σ O y ≤ 122 / 100 * T * S * (1 + 62 / 10 / k) := by
  have u0 : 0 < u := by unfold u; positivity
  have y0 : 0 < y := lt_of_lt_of_le (mul_pos (mul_pos k0 u0) O0) hy
  have q : 62 / 10 * u * O / y ≤ 62 / 10 / k := by
    rw [div_le_div_iff₀ y0 k0]
    have := mul_le_mul_of_nonneg_left hy (show (0 : ℝ) ≤ 62 / 10 by norm_num)
    exact le_trans (le_of_eq (by ring)) this
  have q0 : 0 ≤ 62 / 10 * u * O / y := div_nonneg (mul_nonneg (mul_nonneg (by norm_num) u0.le) O0.le) y0.le
  unfold thinX
  have T0 : 0 ≤ T := t0.trans tT
  have S0 : 0 ≤ S := s0.trans sS
  have a : 122 / 100 * t * σ ≤ 122 / 100 * T * S :=
    mul_le_mul (mul_le_mul_of_nonneg_left tT (by norm_num)) sS s0 (mul_nonneg (by norm_num) T0)
  exact mul_le_mul a (by linarith) (by linarith) (mul_nonneg (mul_nonneg (by norm_num) T0) S0)

/-- Case (a): `y >= 2.4 u outer`. -/
theorem thin_a {t σ O y d : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (s0 : 0 ≤ σ) (s1 : σ ≤ 11141 / 10 ^ 17) (O0 : 0 < O)
    (hy : 24 / 10 * u * O ≤ y) (d0 : 0 ≤ d) : thinX t σ O y + 1375 / 100 * d ≤ 5 / 10 ^ 13 + 17 * d := by
  have h := thinX_le t0 t1 s0 s1 O0 (by norm_num) hy
  have n : (122 : ℝ) / 100 * 1 * (11141 / 10 ^ 17) * (1 + 62 / 10 / (24 / 10)) ≤ 5 / 10 ^ 13 := by norm_num
  linarith

/-- Case (b): `y >= u outer` and `drop >= 2.6e-13`. -/
theorem thin_b {t σ O y d : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (s0 : 0 ≤ σ) (s1 : σ ≤ 11141 / 10 ^ 17) (O0 : 0 < O)
    (hy : u * O ≤ y) (d0 : 26 / 10 ^ 14 ≤ d) : thinX t σ O y + 1375 / 100 * d ≤ 5 / 10 ^ 13 + 17 * d := by
  have h := thinX_le t0 t1 s0 s1 O0 one_pos (show 1 * u * O ≤ y by rwa [one_mul])
  have n : (122 : ℝ) / 100 * 1 * (11141 / 10 ^ 17) * (1 + 62 / 10 / 1) ≤ 5 / 10 ^ 13 + 325 / 100 * (26 / 10 ^ 14) := by
    norm_num
  linarith

/-- Case (c): at most 7 intervals, and `t <= 0.78` with `y >= u outer`, or `y >= 1.7 u outer`. -/
theorem thin_c {t σ O y d : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (s0 : 0 ≤ σ) (s1 : σ ≤ 714 / 10 ^ 16) (O0 : 0 < O)
    (h : t ≤ 78 / 100 ∧ u * O ≤ y ∨ 17 / 10 * u * O ≤ y) (d0 : 0 ≤ d) :
    thinX t σ O y + 1375 / 100 * d ≤ 5 / 10 ^ 13 + 17 * d := by
  rcases h with ⟨t78, hy⟩ | hy
  · have h := thinX_le t0 t78 s0 s1 O0 one_pos (show 1 * u * O ≤ y by rwa [one_mul])
    have n : (122 : ℝ) / 100 * (78 / 100) * (714 / 10 ^ 16) * (1 + 62 / 10 / 1) ≤ 5 / 10 ^ 13 := by norm_num
    linarith
  · have h := thinX_le t0 t1 s0 s1 O0 (by norm_num) hy
    have n : (122 : ℝ) / 100 * 1 * (714 / 10 ^ 16) * (1 + 62 / 10 / (17 / 10)) ≤ 5 / 10 ^ 13 := by norm_num
    linarith

/-- Case (b), `drop >= 2.6e-13`: line 122 of `ring_pieces` for an interval that is held empty and not skipped: its width
`w` is at least the double `1e-14`, so `w >= (1 - u) 1e-14`.
`g >= 0` is the gap, `T >= 1` the factor `tilt`, `span <= y`, `far >= (1 - 1e-12) inner` (line 86), `inner = O - y`;
`d` is the held value, at most ten roundings below the exact one. -/
theorem drop_large {g far T w span y O d : ℝ} (g0 : 0 ≤ g) (T1 : 1 ≤ T) (w1 : (1 - u) / 10 ^ 14 ≤ w) (span0 : 0 < span)
    (spany : span ≤ y) (O0 : 0 < O) (yO : y ≤ 24 / 10 * u * O) (hfar : (1 - 1 / 10 ^ 12) * (O - y) ≤ far)
    (hd : (1 - 10 * u) * ((g + 64 * u * far * T) * w / span) ≤ d) : 26 / 10 ^ 14 ≤ d := by
  have u0 : 0 < u := by unfold u; positivity
  have c1 : 0 ≤ 1 - 24 / 10 * u := by unfold u; norm_num
  have c2 : 0 ≤ 1 - 10 * u := by unfold u; norm_num
  have far1 : (1 - 1 / 10 ^ 12) * ((1 - 24 / 10 * u) * O) ≤ far := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hfar
    have e : (1 - 24 / 10 * u) * O = O - 24 / 10 * u * O := by ring
    linarith
  have far0 : 0 ≤ far := le_trans (mul_nonneg (by norm_num) (mul_nonneg c1 O0.le)) far1
  have um := one_sub_u_nonneg
  have W0 : (0 : ℝ) ≤ (1 - u) / 10 ^ 14 := div_nonneg um (by norm_num)
  have num : 64 * u * far * ((1 - u) / 10 ^ 14) ≤ (g + 64 * u * far * T) * w := by
    have a : 64 * u * far ≤ g + 64 * u * far * T := by
      have : 64 * u * far * 1 ≤ 64 * u * far * T :=
        mul_le_mul_of_nonneg_left T1 (mul_nonneg (mul_nonneg (by norm_num) u0.le) far0)
      linarith
    exact mul_le_mul a w1 W0 (le_trans (mul_nonneg (mul_nonneg (by norm_num) u0.le) far0) a)
  have q : 64 * u * far * ((1 - u) / 10 ^ 14) / (24 / 10 * u * O) ≤ (g + 64 * u * far * T) * w / span :=
    div_le_div₀ (le_trans (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) u0.le) far0) W0) num) num
      span0 (spany.trans yO)
  have low : 64 / (24 / 10) * ((1 - u) / 10 ^ 14) * ((1 - 1 / 10 ^ 12) * (1 - 24 / 10 * u))
      ≤ 64 * u * far * ((1 - u) / 10 ^ 14) / (24 / 10 * u * O) := by
    rw [le_div_iff₀ (mul_pos (mul_pos (by norm_num) u0) O0)]
    have := mul_le_mul_of_nonneg_left far1
      (show (0 : ℝ) ≤ 64 * u * ((1 - u) / 10 ^ 14) from mul_nonneg (mul_nonneg (by norm_num) u0.le) W0)
    refine le_trans (le_of_eq ?_) (le_trans this (le_of_eq (by ring)))
    ring
  have n : (26 : ℝ) / 10 ^ 14
      ≤ (1 - 10 * u) * (64 / (24 / 10) * ((1 - u) / 10 ^ 14) * ((1 - 1 / 10 ^ 12) * (1 - 24 / 10 * u))) := by
    unfold u; norm_num
  exact n.trans (le_trans (mul_le_mul_of_nonneg_left (low.trans q) c2) hd)

/-- The held radius of a break `t < 1`: `L0 * t / (1 - t)` in Python floats. -/
noncomputable def radius (M : ArithModel) (L0 t : ℝ) : ℝ := M.rn (M.rn (L0 * t) / M.rn (1 - t))

private lemma half_multiple {t : ℝ} (ht : IsFloat64Unbounded t) (half : 1 / 2 ≤ t) :
    ∃ n : ℤ, t = (n : ℝ) * (2 : ℝ) ^ (-53 : ℤ) := by
  obtain ⟨m, e, hm, he, r⟩ := ht
  have e53 : -53 ≤ e := by
    by_contra h
    have h1 : (2 : ℝ) ^ e ≤ 2 ^ (-54 : ℤ) := zpow_le_zpow_right₀ one_le_two (by omega)
    have h2 : (m : ℝ) ≤ 2 ^ 53 - 1 := by
      have : m ≤ 2 ^ 53 - 1 := le_trans (le_abs_self _) hm
      exact_mod_cast this
    have h3 : t ≤ (2 ^ 53 - 1) * 2 ^ (-54 : ℤ) := by
      rw [r]; exact mul_le_mul h2 h1 (zpow_pos two_pos _).le (by norm_num)
    have h4 : ((2 : ℝ) ^ 53 - 1) * 2 ^ (-54 : ℤ) < 1 / 2 := by norm_num
    exact lt_irrefl _ (lt_of_le_of_lt (le_trans half h3) h4)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, e = -53 + n := ⟨(e + 53).toNat, by omega⟩
  refine ⟨m * 2 ^ n, ?_⟩
  rw [r, hn, zpow_add₀ two_ne_zero, zpow_natCast]
  push_cast
  ring

private lemma one_sub_double {t : ℝ} (ht : IsFloat64Unbounded t) (half : 1 / 2 ≤ t) (t1 : t ≤ 1) :
    IsFloat64Unbounded (1 - t) := by
  obtain ⟨n, hn⟩ := half_multiple ht half
  have e : 1 - t = ((2 ^ 53 - n : ℤ) : ℝ) * (2 : ℝ) ^ (-53 : ℤ) := by
    have one : (1 : ℝ) = 2 ^ 53 * 2 ^ (-53 : ℤ) := by norm_num
    conv_lhs => rw [hn, one]
    push_cast
    ring
  rw [e]
  refine isFloat64Unbounded_of_mul_zpow (by norm_num) ?_
  rw [← e, abs_of_nonneg (by linarith)]
  norm_num
  linarith

/-- "Very thin rings", `y >= 1.7 u outer` for a ring whose outer break is above `0.78`: the two held radii of the
breaks `t0 < t1 < 1` differ by at least `1.7 u` times the outer one. -/
theorem thin_ring_width (M : ArithModel) {L0 t0 t1 : ℝ} (L10 : 10 ≤ L0) (h0 : IsFloat64Unbounded t0)
    (h1 : IsFloat64Unbounded t1) (z : 0 ≤ t0) (lt : t0 < t1) (big : 78 / 100 < t1) (below : t1 < 1) :
    17 / 10 * u * radius M L0 t1 ≤ radius M L0 t1 - radius M L0 t0 := by
  have u0 : 0 < u := by unfold u; positivity
  have um := one_sub_u_nonneg
  have n1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ one_le_two (by norm_num)
  have L00 : 0 ≤ L0 := by linarith
  have one_d : IsFloat64Unbounded (1 : ℝ) := isFloat64Unbounded_one
  have d1 : u ≤ 1 - t1 := by
    have := double_gap h1 one_d (by linarith) below
    rwa [mul_one] at this
  -- a break from `1/2` on has a radius with two roundings
  have two : ∀ t, IsFloat64Unbounded t → 1 / 2 ≤ t → t < 1 →
      (1 - u) ^ 2 * (L0 * t / (1 - t)) ≤ radius M L0 t ∧ radius M L0 t ≤ (1 + u) ^ 2 * (L0 * t / (1 - t)) := by
    intro t ht half t1'
    have s : M.rn (1 - t) = 1 - t := rn_of_unbounded M (one_sub_double ht half t1'.le)
    have d0 : 0 < 1 - t := by linarith
    have x1 : 1 ≤ L0 * t := by
      have := mul_le_mul L10 half (by norm_num) L00
      linarith
    have a := rn_ge_of_normal M (n1.trans x1)
    have b := rn_le_of_normal M (n1.trans x1)
    have um' : 1 / 2 ≤ 1 - u := by unfold u; norm_num
    have p1 : 1 / 2 ≤ M.rn (L0 * t) := by
      have := mul_le_mul um' x1 zero_le_one um
      linarith
    have q1 : 1 / 2 ≤ M.rn (L0 * t) / (1 - t) := by
      rw [le_div_iff₀ d0]; linarith
    have q2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ M.rn (L0 * t) / (1 - t) :=
      le_trans (le_trans (zpow_le_zpow_right₀ one_le_two (show (-1022 : ℤ) ≤ -1 by norm_num)) (by norm_num)) q1
    unfold radius
    rw [s]
    have c := rn_ge_of_normal M q2
    have d := rn_le_of_normal M q2
    constructor
    · refine le_trans ?_ c
      have := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right a d0.le) um
      exact le_trans (le_of_eq (by ring)) this
    · refine d.trans ?_
      have := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right b d0.le) one_add_u_pos.le
      exact this.trans (le_of_eq (by ring))
  have R1 := two t1 h1 (by linarith) below
  have d10 : 0 < 1 - t1 := by linarith
  have T1 : 0 ≤ L0 * t1 / (1 - t1) := div_nonneg (mul_nonneg L00 (by linarith)) d10.le
  suffices h : radius M L0 t0 ≤ (1 - 17 / 10 * u) * radius M L0 t1 by
    have e : (1 - 17 / 10 * u) * radius M L0 t1 = radius M L0 t1 - 17 / 10 * u * radius M L0 t1 := by ring
    linarith
  have k17 : 0 ≤ 1 - 17 / 10 * u := by unfold u; norm_num
  refine le_trans ?_ (mul_le_mul_of_nonneg_left R1.1 k17)
  rcases le_or_gt (1 / 2) t0 with half | half
  · have t01 : t0 < 1 := lt.trans below
    have R0 := two t0 h0 half t01
    have d00 : 0 < 1 - t0 := by linarith
    have delta : u ≤ t1 - t0 := by
      obtain ⟨a, ha⟩ := half_multiple h0 half
      obtain ⟨b, hb⟩ := half_multiple h1 (show (1 : ℝ) / 2 ≤ t1 by linarith)
      have p : (0 : ℝ) < 2 ^ (-53 : ℤ) := zpow_pos two_pos _
      have ab : a < b := by
        have : (a : ℝ) * 2 ^ (-53 : ℤ) < (b : ℝ) * 2 ^ (-53 : ℤ) := by rw [← ha, ← hb]; exact lt
        exact_mod_cast lt_of_mul_lt_mul_right this p.le
      have one : (1 : ℝ) ≤ (b : ℝ) - a := by
        have : (1 : ℤ) ≤ b - a := by omega
        exact_mod_cast this
      have e : t1 - t0 = ((b : ℝ) - a) * 2 ^ (-53 : ℤ) := by rw [ha, hb]; ring
      rw [e, u_eq]
      exact le_of_eq_of_le (one_mul _).symm (mul_le_mul_of_nonneg_right one p.le)
    have prod : t1 * (1 - t1) ≤ 1716 / 10000 := by
      have h := mul_nonneg (show 0 ≤ t1 - 78 / 100 by linarith) (show 0 ≤ t1 - 22 / 100 by linarith)
      have e : (t1 - 78 / 100) * (t1 - 22 / 100) = 1716 / 10000 - t1 * (1 - t1) := by ring
      linarith
    have rel : 58 / 10 * u * (t1 * (1 - t0)) ≤ t1 - t0 := by
      have e : t1 * (1 - t0) = t1 * (1 - t1) + t1 * (t1 - t0) := by ring
      have a : t1 * (t1 - t0) ≤ t1 - t0 := mul_le_of_le_one_left (by linarith) below.le
      have b : 58 / 10 * u * (t1 * (1 - t0)) ≤ 58 / 10 * u * (1716 / 10000 + (t1 - t0)) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by norm_num) u0.le)
      have c : 58 / 10 * u * (1716 / 10000) ≤ (1 - 58 / 10 * u) * u := by
        unfold u; norm_num
      have d : (1 - 58 / 10 * u) * u ≤ (1 - 58 / 10 * u) * (t1 - t0) :=
        mul_le_mul_of_nonneg_left delta (by unfold u; norm_num)
      have e1 : 58 / 10 * u * (1716 / 10000 + (t1 - t0))
          = 58 / 10 * u * (1716 / 10000) + 58 / 10 * u * (t1 - t0) := by ring
      have e2 : (1 - 58 / 10 * u) * (t1 - t0) = (t1 - t0) - 58 / 10 * u * (t1 - t0) := by ring
      linarith
    have ratio : L0 * t0 / (1 - t0) ≤ (1 - 58 / 10 * u) * (L0 * t1 / (1 - t1)) := by
      have e : (1 - 58 / 10 * u) * (L0 * t1 / (1 - t1)) = (1 - 58 / 10 * u) * (L0 * t1) / (1 - t1) := by ring
      rw [e, div_le_div_iff₀ d00 d10]
      have key : t0 * (1 - t1) ≤ (1 - 58 / 10 * u) * t1 * (1 - t0) := by
        have e1 : (1 - 58 / 10 * u) * t1 * (1 - t0) = t1 * (1 - t0) - 58 / 10 * u * (t1 * (1 - t0)) := by ring
        have e2 : t0 * (1 - t1) = t1 * (1 - t0) - (t1 - t0) := by ring
        linarith
      have := mul_le_mul_of_nonneg_left key L00
      exact le_trans (le_of_eq (by ring)) (this.trans (le_of_eq (by ring)))
    refine R0.2.trans ?_
    have num : (1 + u) ^ 2 * (1 - 58 / 10 * u) ≤ (1 - 17 / 10 * u) * (1 - u) ^ 2 := by
      unfold u; norm_num
    have a := mul_le_mul_of_nonneg_left ratio (sq_nonneg (1 + u))
    have b := mul_le_mul_of_nonneg_right num T1
    exact a.trans (le_trans (le_of_eq (by ring)) (b.trans (le_of_eq (by ring))))
  · have low : L0 * (35 / 10) ≤ L0 * t1 / (1 - t1) := by
      rw [le_div_iff₀ d10]
      have : 35 / 10 * (1 - t1) ≤ t1 := by linarith
      exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left this L00)
    have s : M.rn (1 / 2 : ℝ) = 1 / 2 := by
      refine rn_of_unbounded M ?_
      have e : (1 / 2 : ℝ) = 2 ^ (-1 : ℤ) := by norm_num
      rw [e]; exact isFloat64Unbounded_zpow (by norm_num)
    have den : 1 / 2 ≤ M.rn (1 - t0) := by
      rw [← s]; exact rn_mono M (by linarith)
    have num0 : M.rn (L0 * t0) ≤ M.rn (L0 / 2) := by
      refine rn_mono M ?_
      have := mul_le_mul_of_nonneg_left half.le L00
      linarith
    have half_big : (2 : ℝ) ^ (-1022 : ℤ) ≤ L0 / 2 := n1.trans (by linarith)
    have num1 := rn_le_of_normal M half_big
    have q : M.rn (L0 * t0) / M.rn (1 - t0) ≤ (1 + u) * L0 := by
      rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) den)]
      refine (num0.trans num1).trans ?_
      have := mul_le_mul_of_nonneg_left den (mul_nonneg one_add_u_pos.le L00)
      exact le_trans (le_of_eq (by ring)) this
    have big1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ (1 + u) * L0 := by
      refine n1.trans ?_
      have := mul_le_mul one_le_one_add_u (show (1 : ℝ) ≤ L0 by linarith) zero_le_one one_add_u_pos.le
      linarith
    have R0 : radius M L0 t0 ≤ (1 + u) * ((1 + u) * L0) := (rn_mono M q).trans (rn_le_of_normal M big1)
    refine R0.trans ?_
    have c : (1 + u) * (1 + u) ≤ (1 - 17 / 10 * u) * ((1 - u) ^ 2 * (35 / 10)) := by
      unfold u; norm_num
    have a := mul_le_mul_of_nonneg_right c L00
    have b := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left low (sq_nonneg (1 - u))) k17
    exact le_trans (le_of_eq (by ring)) (a.trans (le_trans (le_of_eq (by ring)) b))

private lemma sin_points {r r' a b : ℝ} : |r * Real.sin a - r' * Real.sin b| ≤ |r - r'| + |r'| * |a - b| := by
  have e : r * Real.sin a - r' * Real.sin b = (r - r') * Real.sin a + r' * (Real.sin a - Real.sin b) := by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one a)
  · rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have := Real.lipschitzWith_sin.dist_le_mul a b
    simpa [Real.dist_eq] using this

private lemma cos_points {r r' a b : ℝ} : |r * Real.cos a - r' * Real.cos b| ≤ |r - r'| + |r'| * |a - b| := by
  have e : r * Real.cos a - r' * Real.cos b = (r - r') * Real.cos a + r' * (Real.cos a - Real.cos b) := by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one a)
  · rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have := Real.lipschitzWith_cos.dist_le_mul a b
    simpa [Real.dist_eq] using this

/-- At most one of the two sides: the marks of one kind that occur all belong to one side. -/
private lemma one_side {O start stop c : ℝ} (α : Fin 2 → Fin 2 → ℝ) (A : Finset (Fin 2 × Fin 2))
    (rad side : Fin 2 → ℝ) (f : ℝ → ℝ) (err : ℝ) (O1 : O ≤ 10 ^ 5) (rad0 : ∀ r, 0 ≤ rad r ∧ rad r ≤ O)
    (close : ∀ r r', |rad r - rad r'| ≤ c) (c1 : c ≤ 1 / 10 ^ 9) (window : stop - start ≤ 12 / 10 ^ 14)
    (inside : ∀ p ∈ A, α p.1 p.2 ∈ Set.Icc start stop) (err1 : err ≤ 1 / 10 ^ 9)
    (point : ∀ p ∈ A, |rad p.2 * f (α p.1 p.2) - side p.1| ≤ err)
    (lip : ∀ r r' a b : ℝ, |r * f a - r' * f b| ≤ |r - r'| + |r'| * |a - b|) (apart : 5 / 4 ≤ side 1 - side 0) :
    A.card ≤ 2 := by
  have same : ∀ p ∈ A, ∀ q ∈ A, p.1 = q.1 := by
    intro p hp q hq
    have a := inside p hp
    have b := inside q hq
    have ang : |α p.1 p.2 - α q.1 q.2| ≤ 12 / 10 ^ 14 := by
      rw [abs_le]
      constructor <;> linarith [a.1, a.2, b.1, b.2]
    have r' : |rad q.2| ≤ 10 ^ 5 := by
      rw [abs_of_nonneg (rad0 q.2).1]; exact (rad0 q.2).2.trans O1
    have mid : |rad p.2 * f (α p.1 p.2) - rad q.2 * f (α q.1 q.2)| ≤ 1 / 10 ^ 9 + 10 ^ 5 * (12 / 10 ^ 14) :=
      (lip _ _ _ _).trans (add_le_add ((close _ _).trans c1) (mul_le_mul r' ang (abs_nonneg _) (by norm_num)))
    have total : |side p.1 - side q.1| < 5 / 4 := by
      have h1 := abs_le.1 ((point p hp).trans err1)
      have h2 := abs_le.1 ((point q hq).trans err1)
      have h3 := abs_le.1 mid
      have n : (1 : ℝ) / 10 ^ 9 + (1 / 10 ^ 9 + 10 ^ 5 * (12 / 10 ^ 14)) + 1 / 10 ^ 9 < 5 / 4 := by norm_num
      rw [abs_lt]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
    have two : ∀ i j : Fin 2, |side i - side j| < 5 / 4 → i = j := by
      intro i j h
      have h' := abs_lt.1 h
      fin_cases i <;> fin_cases j
      · rfl
      · simp at h'; linarith [h'.1]
      · simp at h'; linarith [h'.2]
      · rfl
    exact two _ _ total
  have inj : Set.InjOn Prod.snd (A : Set (Fin 2 × Fin 2)) := fun p hp q hq e => Prod.ext (same p hp q hq) e
  have := Finset.card_le_card_of_injOn Prod.snd (fun a _ => Finset.mem_univ a.2) inj
  simpa using this

/-- **"At most 8 marks"** in a very thin ring. `α a r` is the mark `asin(rho_a / rad_r)`, present for the pairs in `A`;
`β a r` the mark `acos(z_a / rad_r)`, present for `B`. The other marks are `start`, `stop` and the two corners `c0`,
`c1`. All of the present marks lie in `[start, stop]`, shorter than `1.2e-13`; the points of the marks lie on their
sides up to `5.1 u rho` and `7.3 u rad`; the sides are at least `1.25` apart; `outer - inner <= 2.4 u outer`. -/
theorem thin_marks {O start stop c0 c1 : ℝ} (α β : Fin 2 → Fin 2 → ℝ) (A B : Finset (Fin 2 × Fin 2))
    (rad rho z : Fin 2 → ℝ) (O0 : 0 ≤ O) (O1 : O ≤ 10 ^ 5) (rad0 : ∀ r, 0 ≤ rad r ∧ rad r ≤ O)
    (thin : ∀ r, O - 24 / 10 * u * O ≤ rad r) (rho0 : ∀ a, rho a ≤ 10 ^ 5)
    (window : stop - start ≤ 12 / 10 ^ 14) (insideA : ∀ p ∈ A, α p.1 p.2 ∈ Set.Icc start stop)
    (insideB : ∀ p ∈ B, β p.1 p.2 ∈ Set.Icc start stop)
    (pointA : ∀ p ∈ A, |rad p.2 * Real.sin (α p.1 p.2) - rho p.1| ≤ 51 / 10 * u * rho p.1)
    (pointB : ∀ p ∈ B, |rad p.2 * Real.cos (β p.1 p.2) - z p.1| ≤ 73 / 10 * u * rad p.2)
    (apart_rho : 5 / 4 ≤ rho 1 - rho 0) (apart_z : 5 / 4 ≤ z 1 - z 0) :
    (({start, stop, c0, c1} ∪ A.image fun p => α p.1 p.2) ∪ B.image fun p => β p.1 p.2).card ≤ 8 := by
  have u0 : 0 < u := by unfold u; positivity
  have nA : 51 / 10 * u * 10 ^ 5 ≤ 1 / 10 ^ 9 := by unfold u; norm_num
  have nB : 73 / 10 * u * 10 ^ 5 ≤ 1 / 10 ^ 9 := by unfold u; norm_num
  have nC : 24 / 10 * u * 10 ^ 5 ≤ 1 / 10 ^ 9 := by unfold u; norm_num
  have close : ∀ r r', |rad r - rad r'| ≤ 24 / 10 * u * O := by
    intro r r'
    rw [abs_le]
    constructor <;> linarith [(rad0 r).2, (rad0 r').2, thin r, thin r']
  have cO : 24 / 10 * u * O ≤ 1 / 10 ^ 9 :=
    (mul_le_mul_of_nonneg_left O1 (mul_nonneg (by norm_num) u0.le)).trans nC
  have a2 : A.card ≤ 2 := by
    refine one_side (O := O) (start := start) (stop := stop) (c := 24 / 10 * u * O) α A rad rho Real.sin
      (1 / 10 ^ 9) O1 rad0 close cO window insideA le_rfl (fun p hp => ?_) (fun _ _ _ _ => sin_points) apart_rho
    exact (pointA p hp).trans
      ((mul_le_mul_of_nonneg_left (rho0 _) (mul_nonneg (by norm_num) u0.le)).trans nA)
  have b2 : B.card ≤ 2 := by
    refine one_side (O := O) (start := start) (stop := stop) (c := 24 / 10 * u * O) β B rad z Real.cos
      (1 / 10 ^ 9) O1 rad0 close cO window insideB le_rfl (fun p hp => ?_) (fun _ _ _ _ => cos_points) apart_z
    exact (pointB p hp).trans
      ((mul_le_mul_of_nonneg_left ((rad0 _).2.trans O1) (mul_nonneg (by norm_num) u0.le)).trans nB)
  have four : ({start, stop, c0, c1} : Finset ℝ).card ≤ 4 := by
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    exact le_of_eq (Finset.card_singleton _)
  refine (Finset.card_union_le _ _).trans ?_
  have h1 := Finset.card_union_le ({start, stop, c0, c1} : Finset ℝ) (A.image fun p => α p.1 p.2)
  have h2 := Finset.card_image_le (s := A) (f := fun p => α p.1 p.2)
  have h3 := Finset.card_image_le (s := B) (f := fun p => β p.1 p.2)
  omega

/-- All intervals shorter than `1e-14`: at most 11 of them span less than `1.2e-13`. -/
theorem thin_window (mark : ℕ → ℝ) (n : ℕ) (n11 : n ≤ 11)
    (short : ∀ i < n, mark (i + 1) - mark i ≤ (1 + u) / 10 ^ 14) : mark n - mark 0 ≤ 12 / 10 ^ 14 := by
  rw [← Finset.sum_range_sub mark n]
  have h := Finset.sum_le_card_nsmul (Finset.range n) (fun i => mark (i + 1) - mark i) ((1 + u) / 10 ^ 14)
    (fun i hi => short i (Finset.mem_range.1 hi))
  rw [Finset.card_range, nsmul_eq_mul] at h
  have k : (n : ℝ) ≤ 11 := by exact_mod_cast n11
  have p : 0 ≤ (1 + u) / 10 ^ 14 := div_nonneg one_add_u_pos.le (by norm_num)
  have m := mul_le_mul_of_nonneg_right k p
  have num : 11 * ((1 + u) / 10 ^ 14) ≤ 12 / 10 ^ 14 := by unfold u; norm_num
  linarith

/-- `sigma`: `s` intervals and `12.6 u`; for 7 and for 11 intervals. -/
theorem angle_sums : 7 * ((1 + u) / 10 ^ 14) + 126 / 10 * u ≤ 714 / 10 ^ 16 ∧
    11 * ((1 + u) / 10 ^ 14) + 126 / 10 * u ≤ 11141 / 10 ^ 17 := by
  constructor <;> (unfold u; norm_num)

/-- "Why" (ii): the term counts. `nt`, `nx` cells of the mesh in `t` and `x` after refinement (at most `299 + 45` and
`99`, data checks), 2300 pieces on a cell (test, line 415). -/
theorem term_counts : (∀ nt nx : ℕ, nt ≤ 299 + 45 → nx ≤ 99 → nt * nx ≤ 34056 ∧ 2300 + nt * nx < 40000) ∧
    2300 * u * (1001 / 1000) * (62 / 100) ≤ 16 / 10 ^ 14 ∧
    62 / 100 * (1 + 2300 * u) / 10 ^ 13 ≤ 63 / 10 ^ 15 ∧
    25 / 10 ^ 13 ≤ 276 / 10 ^ 14 - 16 / 10 ^ 14 - (63 : ℝ) / 10 ^ 15 ∧
    1 - 45 / 10 ^ 13 ≤ (1 - u) ^ 40000 ∧ (45 : ℝ) / 10 ^ 13 < 9 / 10 ^ 10 - 1 / 10 ^ 10 := by
  refine ⟨fun nt nx ht hx => ?_, by unfold u; norm_num, by unfold u; norm_num, by norm_num, ?_, by norm_num⟩
  · have := Nat.mul_le_mul ht hx
    omega
  · have n : (40000 : ℝ) * u ≤ 45 / 10 ^ 13 := by unfold u; norm_num
    have h := one_add_mul_le_pow (a := -u) (by have := u_lt_one; linarith) 40000
    rw [← sub_eq_add_neg] at h
    refine le_trans ?_ h
    -- `linarith` must not see `h`: it would multiply out the power
    clear h
    push_cast
    linarith

end OmittedSets

#print axioms OmittedSets.omitted_paid
#print axioms OmittedSets.thin_a
#print axioms OmittedSets.thin_b
#print axioms OmittedSets.thin_c
#print axioms OmittedSets.drop_large
#print axioms OmittedSets.thin_ring_width
#print axioms OmittedSets.thin_marks
#print axioms OmittedSets.thin_window
#print axioms OmittedSets.angle_sums
#print axioms OmittedSets.term_counts
