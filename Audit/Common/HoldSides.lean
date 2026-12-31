import Audit.Common.HoldNodes

/-!
# `holds/enclosures.py`, `cell_errors`: the sides of a piece, to first order

Page: `holds/enclosures.md`, section `cell_errors`, "Why", "Where S and S' come from", steps 4 and 5:
`NodeFacts.radius_first` (`31.9`). `NodeFacts` is one node of a piece, in units of
the exact inner radius of its ring. Its fields are the facts of (D4), of `covers.pieces` and of the test of line 707.
-/

open NSOrbit NSOrbit.KitFloat

namespace holds.enclosures.HoldQuotients

/-! ## Steps 4 and 5: the sides -/

/-- The three kinds of a side: constant, line through the origin, arc about the origin. -/
inductive Kind
  | const | line | arc

/-- The slope `lo'(v)` of a side of value `l` at `v`. -/
noncomputable def slope : Kind → ℝ → ℝ → ℝ
  | .const, _, _ => 0
  | .line, v, l => l / v
  | .arc, v, l => -(v / l)

/-- The size `e` of a side in the rounding of `w` (`arc_value`, `line_value`; a constant has no error). -/
noncomputable def esize : Kind → ℝ → ℝ → ℝ
  | .const, _, _ => 0
  | .line, _, l => l
  | .arc, v, l => 2 * l + v ^ 2 / l

/-- `1/l` for an arc, else 0: the weight of the side in `M`. -/
noncomputable def mval : Kind → ℝ → ℝ
  | .arc, l => 1 / l
  | _, _ => 0

/-- One node of one piece, in units of the exact inner radius of its ring. `v` the outer variable, `k` the inner one,
`l`, `h` the two sides at `v`, `a`, `b` the ends of the interval of `v`, `g = d' - c'`, `K = R_{i+1}/R_i`, `cl`, `ch`
the radii of the sides if they are arcs. -/
structure NodeFacts (lo hi : Kind) (v w k l h a b g r K cl ch : ℝ) : Prop where
  v0 : 0 ≤ v
  k0 : 0 ≤ k
  k1 : k ≤ 1
  blend : w = (1 - k) * l + k * h
  r2 : v ^ 2 + w ^ 2 = r ^ 2
  rlo : 1 - 51 / 10 ^ 8 ≤ r
  rhi : r ≤ K * (1 + 52 / 10 ^ 8)
  K1 : 1 ≤ K
  K2 : K ≤ 2000001 / 1000000
  vr : v ≤ 8701 / 10000 * r
  w0 : 0 ≤ w
  a0 : 0 ≤ a
  av : a ≤ v
  vb : v ≤ b
  inner : 34 / 10000 * b ≤ v
  b2 : b ≤ 17464 / 10000
  l0 : 0 ≤ l
  h0 : 0 ≤ h
  lK : l ≤ K * (1 + 1 / 10 ^ 8)
  hK : h ≤ K * (1 + 1 / 10 ^ 8)
  l2 : l ≤ 200001 / 100000
  h2 : h ≤ 200001 / 100000
  /-- an arc: `v^2 + l^2 = cl^2` and `l >= 0.4899 cl` ((D4)); the lower arc has the radius 1, the upper one `K` -/
  arclo : lo = .arc → v ^ 2 + l ^ 2 = cl ^ 2 ∧ 4899 / 10000 * cl ≤ l ∧ |cl - 1| ≤ 1 / 10 ^ 11 ∧ b ≤ 8702 / 10000 * cl
  archi : hi = .arc → v ^ 2 + h ^ 2 = ch ^ 2 ∧ 4899 / 10000 * ch ≤ h ∧ |ch - K| ≤ K / 10 ^ 11 ∧ b ≤ 8702 / 10000 * ch
  linelo : lo = .line → 0 < a ∧ b ≤ 205 / 100 * a
  linehi : hi = .line → 0 < a ∧ b ≤ 205 / 100 * a
  /-- the inner circle is inside the outer one (`covers.pieces`) -/
  order : lo = .arc → hi = .arc → cl ≤ ch
  g0 : 0 ≤ g
  /-- (iii) the `w` of the 20 nodes with this `v` fill `[l1, h1]`, of length `s0 g |h-l|`, inside the ring -/
  span : ∃ l1 h1, l1 ≤ w ∧ w ≤ h1 ∧ h1 - l1 = 9931286 / 10000000 * (g * |h - l|) ∧
    999998 / 1000000 ≤ v ^ 2 + l1 ^ 2 ∧ v ^ 2 + h1 ^ 2 ≤ 4000003 / 1000000 ∧ 5664 / 10000 * v ≤ l1

namespace NodeFacts

variable {lo hi : Kind} {v w k l h a b g r K cl ch : ℝ}

/-- `A`, the bound of `|dv| / u` (`outer_node`). -/
noncomputable def A (v a b : ℝ) : ℝ := 1051 / 100 * b - 950 / 100 * a + v

/-- `d`, the bound of the error of `w` at the held `v`, over `u` (`blend_value`). -/
noncomputable def dsize (lo hi : Kind) (v w k l h g : ℝ) : ℝ :=
  (1 - k) * esize lo v l + k * esize hi v h + 901 / 100 * (g * |h - l|) + 3 * k * |h - l| + w

/-- `W`, the slope of `w` in `v`. -/
noncomputable def W (lo hi : Kind) (v k l h : ℝ) : ℝ := (1 - k) * slope lo v l + k * slope hi v h

noncomputable def M (lo hi : Kind) (k l h : ℝ) : ℝ := (1 - k) * mval lo l + k * mval hi h

lemma r_pos (N : NodeFacts lo hi v w k l h a b g r K cl ch) : 0 < r := lt_of_lt_of_le (by norm_num) N.rlo

lemma wr (N : NodeFacts lo hi v w k l h a b g r K cl ch) : 4928 / 10000 * r ≤ w ∧ 5664 / 10000 * v ≤ w :=
  where_w N.v0 N.w0 N.r_pos.le N.r2 N.vr

lemma rr (N : NodeFacts lo hi v w k l h a b g r K cl ch) : 999998 / 1000000 ≤ r ^ 2 := by
  have h1 := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 - 51 / 10 ^ 8 by norm_num) N.rlo 2
  have h2 : (999998 / 1000000 : ℝ) ≤ (1 - 51 / 10 ^ 8) ^ 2 := by norm_num
  linarith

/-- An arc side is at least `0.4898999`, and `v/l <= 1.7796`. -/
lemma arc_facts {v l c cmin : ℝ} (v0 : 0 ≤ v) (l0 : 0 ≤ l) (h1 : v ^ 2 + l ^ 2 = c ^ 2) (h2 : 4899 / 10000 * c ≤ l)
    (c1 : cmin ≤ c) (cm : 99999 / 100000 ≤ cmin) : 48989 / 100000 ≤ l ∧ v ≤ 17796 / 10000 * l := by
  have c0 : 0 ≤ c := by linarith
  have a : 48989 / 100000 ≤ l := by linarith
  have h3 := pow_le_pow_left₀ (show 0 ≤ 4899 / 10000 * c by positivity) h2 2
  have h4 : v ^ 2 ≤ (17796 / 10000 * l) ^ 2 := by
    have := sq_nonneg c
    have := sq_nonneg l
    nlinarith only [h1, h3, sq_nonneg c, sq_nonneg l]
  exact ⟨a, (sq_le_sq₀ v0 (by positivity)).1 h4⟩

lemma lofacts (N : NodeFacts lo hi v w k l h a b g r K cl ch) (e : lo = .arc) :
    48989 / 100000 ≤ l ∧ v ≤ 17796 / 10000 * l := by
  obtain ⟨h1, h2, h3, _⟩ := N.arclo e
  exact arc_facts N.v0 N.l0 h1 h2 (cmin := 99999 / 100000)
    (by have := (abs_le.1 h3).1; linarith) le_rfl

lemma ch_lb (N : NodeFacts lo hi v w k l h a b g r K cl ch) (e : hi = .arc) : (99999 / 100000) * K ≤ ch := by
  obtain ⟨_, _, h3, _⟩ := N.archi e
  have := (abs_le.1 h3).1
  have := N.K1
  linarith

lemma hifacts (N : NodeFacts lo hi v w k l h a b g r K cl ch) (e : hi = .arc) :
    48989 / 100000 ≤ h ∧ v ≤ 17796 / 10000 * h := by
  obtain ⟨h1, h2, _, _⟩ := N.archi e
  exact arc_facts N.v0 N.h0 h1 h2 (cmin := 99999 / 100000)
    (by have := N.ch_lb e; have := N.K1; linarith) le_rfl

/-- `0 <= w M <= 1.583`. -/
lemma wM (N : NodeFacts lo hi v w k l h a b g r K cl ch) :
    0 ≤ w * M lo hi k l h ∧ w * M lo hi k l h ≤ 1583 / 1000 := by
  have k0 := N.k0
  have k1' : 0 ≤ 1 - k := by have := N.k1; linarith
  have ml : 0 ≤ mval lo l := by
    cases e : lo <;> simp [mval, N.l0]
  have mh : 0 ≤ mval hi h := by
    cases e : hi <;> simp [mval, N.h0]
  have M0 : 0 ≤ M lo hi k l h := add_nonneg (mul_nonneg k1' ml) (mul_nonneg k0 mh)
  refine ⟨mul_nonneg N.w0 M0, ?_⟩
  -- the three cases with an arc
  have onlylo : lo = .arc → w * ((1 - k) * (1 / l)) ≤ (1 - k) * (1 + (4083 / 1000 - 1) * k) := by
    intro e
    have lb := (N.lofacts e).1
    have lp : 0 < l := by linarith
    have : w ≤ (1 + (4083 / 1000 - 1) * k) * l := by
      have h1 : h ≤ 4083 / 1000 * l := by have := N.h2; linarith
      have h2 := mul_le_mul_of_nonneg_left h1 k0
      rw [N.blend]; linear_combination h2
    have h3 : w * (1 / l) ≤ 1 + (4083 / 1000 - 1) * k := by
      rw [mul_one_div, div_le_iff₀ lp]; exact this
    have := mul_le_mul_of_nonneg_left h3 k1'
    linear_combination this
  have onlyhi : hi = .arc → w * (k * (1 / h)) ≤ 1001 / 1000 := by
    intro e
    have hb := (N.hifacts e).1
    have hp : 0 < h := by linarith
    have q : l ≤ 20414 / 10000 * h := by
      have h1 := (N.archi e).2.1
      have h2 := N.ch_lb e
      have h3 := N.lK
      have := N.K1
      linarith
    have : w ≤ ((1 - k) * (20414 / 10000) + k) * h := by
      have := mul_le_mul_of_nonneg_left q k1'
      rw [N.blend]; linear_combination this
    have h3 : w * (1 / h) ≤ (1 - k) * (20414 / 10000) + k := by
      rw [mul_one_div, div_le_iff₀ hp]; exact this
    have := mul_le_mul_of_nonneg_left h3 k0
    have s := sq_nonneg (10414 / 10000 * k - 10207 / 10000)
    nlinarith only [this, s]
  have both : lo = .arc → hi = .arc → w * ((1 - k) * (1 / l) + k * (1 / h)) ≤ 1583 / 1000 := by
    intro e1 e2
    have lb := (N.lofacts e1).1
    have hb := (N.hifacts e2).1
    have lp : 0 < l := by linarith
    have hp : 0 < h := by linarith
    have q1 : h ≤ 4083 / 1000 * l := by have := N.h2; linarith
    have q2 : l ≤ 4083 / 1000 * h := by have := N.l2; linarith
    have e : w * ((1 - k) * (1 / l) + k * (1 / h)) = 1 + k * (1 - k) * ((h - l) ^ 2 / (l * h)) := by
      rw [N.blend]; field_simp; ring
    have q : (h - l) ^ 2 / (l * h) ≤ 2329 / 1000 := by
      rw [div_le_iff₀ (mul_pos lp hp)]
      have := mul_nonneg (sub_nonneg.2 q1) (sub_nonneg.2 q2)
      have := mul_pos lp hp
      nlinarith only [this, q1, q2, lp, hp]
    have kk : k * (1 - k) ≤ 1 / 4 := by nlinarith only [sq_nonneg (k - 1 / 2)]
    have := mul_le_mul kk q (div_nonneg (sq_nonneg _) (mul_nonneg lp.le hp.le)) (by norm_num)
    rw [e]; linarith
  have lo1 : lo = .arc → w * ((1 - k) * (1 / l)) ≤ 1583 / 1000 := by
    intro e
    refine (onlylo e).trans ?_
    nlinarith only [sq_nonneg (3083 / 1000 * k - 10415 / 10000)]
  unfold M
  rcases hlo : lo <;> rcases hhi : hi <;> simp only [mval, mul_zero, add_zero, zero_add]
  · norm_num
  · norm_num
  · exact (onlyhi hhi).trans (by norm_num)
  · norm_num
  · norm_num
  · exact (onlyhi hhi).trans (by norm_num)
  · exact lo1 hlo
  · exact lo1 hlo
  · exact both hlo hhi

/-- Part `d`: `(1-k) e_lo + k e_hi <= 2 w + v^2 M`. -/
lemma esum (N : NodeFacts lo hi v w k l h a b g r K cl ch) :
    (1 - k) * esize lo v l + k * esize hi v h ≤ 2 * w + v ^ 2 * M lo hi k l h := by
  have one : ∀ (s : Kind) (x : ℝ), 0 ≤ x → esize s v x ≤ 2 * x + v ^ 2 * mval s x := by
    intro s x x0
    cases s <;> simp only [esize, mval]
    · linarith
    · linarith
    · rw [mul_one_div]
  have h1 := mul_le_mul_of_nonneg_left (one lo l N.l0) (show 0 ≤ 1 - k by have := N.k1; linarith)
  have h2 := mul_le_mul_of_nonneg_left (one hi h N.h0) N.k0
  refine (add_le_add h1 h2).trans (le_of_eq ?_)
  rw [N.blend]; unfold M; ring

/-- `k |h - l| = |w - l|`. -/
lemma kdiff (N : NodeFacts lo hi v w k l h a b g r K cl ch) : k * |h - l| = |w - l| := by
  have e : w - l = k * (h - l) := by rw [N.blend]; ring
  rw [e, abs_mul, abs_of_nonneg N.k0]

/-- (iii): `w g |h - l| <= 1.008 r^2`. -/
lemma wG (N : NodeFacts lo hi v w k l h a b g r K cl ch) : w * (g * |h - l|) ≤ 1008 / 1000 * r ^ 2 := by
  obtain ⟨l1, h1, lw, wh, len, low, high, third⟩ := N.span
  have w0 := N.w0
  have v0 := N.v0
  have l10 : 0 ≤ l1 := (mul_nonneg (by norm_num) v0).trans third
  have l1p : 0 < l1 := by
    rcases eq_or_lt_of_le l10 with h | h
    · rw [← h] at third low
      have : v = 0 := by linarith
      rw [this] at low; norm_num at low
    · exact h
  have wp : 0 < w := lt_of_lt_of_le l1p lw
  have key : w * (h1 - l1) ≤ 100002 / 100000 * r ^ 2 := by
    rw [← N.r2]
    rcases le_or_gt v l1 with c | c
    · -- `l1 >= v`
      have x : h1 * l1 ≤ 100001 / 100000 * (2 * l1 ^ 2 + v ^ 2) := by
        have a1 : (h1 * l1) ^ 2 ≤ (4000003 / 1000000) * l1 ^ 2 := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg v]) (sq_nonneg _)
        have a2 : 4 * (999998 / 1000000) * l1 ^ 2 ≤ (2 * l1 ^ 2 + v ^ 2) ^ 2 := by
          have := mul_le_mul_of_nonneg_left low (show 0 ≤ 4 * l1 ^ 2 by positivity)
          nlinarith only [this, sq_nonneg (v ^ 2)]
        have a3 : (h1 * l1) ^ 2 ≤ (100001 / 100000 * (2 * l1 ^ 2 + v ^ 2)) ^ 2 := by
          have := sq_nonneg l1
          nlinarith only [a1, a2, this]
        have h10 : 0 ≤ h1 := l10.trans (lw.trans wh)
        exact (sq_le_sq₀ (mul_nonneg h10 l10) (by positivity)).1 a3
      have y : (h1 - l1) * l1 ≤ 100002 / 100000 * (l1 ^ 2 + v ^ 2) := by
        have := sq_nonneg l1
        have := sq_nonneg v
        linarith
      have vl : v ^ 2 ≤ w * l1 := by
        rw [sq]; exact mul_le_mul (c.trans lw) c v0 w0
      have z : w * (l1 ^ 2 + v ^ 2) ≤ l1 * (w ^ 2 + v ^ 2) := by
        have := mul_nonneg (sub_nonneg.2 lw) (sub_nonneg.2 vl)
        linear_combination this
      refine le_of_mul_le_mul_right ?_ l1p
      have m1 := mul_le_mul_of_nonneg_left y w0
      have m2 := mul_le_mul_of_nonneg_left z (show (0 : ℝ) ≤ 100002 / 100000 by norm_num)
      linear_combination m1 + m2
    · -- `l1 < v`
      have v2 : 499 / 1000 ≤ v ^ 2 := by
        have := pow_le_pow_left₀ l10 c.le 2
        linarith
      have vp : 0 < v := by
        rcases eq_or_lt_of_le v0 with h | h
        · rw [← h] at v2; norm_num at v2
        · exact h
      have x : h1 ≤ l1 + 2 * v := by
        have h10 : 0 ≤ h1 := l10.trans (lw.trans wh)
        refine (sq_le_sq₀ h10 (by linarith)).1 ?_
        rcases le_or_gt (528 / 1000) (v ^ 2) with d | d
        · have a1 := mul_le_mul_of_nonneg_left third (show 0 ≤ 4 * v by linarith)
          have a2 := pow_le_pow_left₀ (mul_nonneg (by norm_num) v0) third 2
          nlinarith only [high, a1, a2, d]
        · have a1 : 68 / 100 ≤ l1 := (sq_le_sq₀ (by norm_num) l10).1 (by
            have : (68 / 100 : ℝ) ^ 2 ≤ 4699 / 10000 := by norm_num
            linarith)
          have a2 : 706 / 1000 ≤ v := (sq_le_sq₀ (by norm_num) v0).1 (by
            have : (706 / 1000 : ℝ) ^ 2 ≤ 499 / 1000 := by norm_num
            linarith)
          have a3 := pow_le_pow_left₀ (show (0 : ℝ) ≤ 2092 / 1000 by norm_num)
            (show (2092 / 1000 : ℝ) ≤ l1 + 2 * v by linarith) 2
          have : (4000003 / 1000000 : ℝ) ≤ (2092 / 1000) ^ 2 := by norm_num
          linarith [sq_nonneg v]
      have y : w * (2 * v) ≤ w ^ 2 + v ^ 2 := by nlinarith only [sq_nonneg (w - v)]
      have z := mul_le_mul_of_nonneg_left (show h1 - l1 ≤ 2 * v by linarith) w0
      have := sq_nonneg w
      have := sq_nonneg v
      linarith
  have e : w * (h1 - l1) = 9931286 / 10000000 * (w * (g * |h - l|)) := by rw [len]; ring
  rw [e] at key
  have := sq_nonneg r
  linarith

/-- **Step 4**, the radius to first order: `|N| A + w d <= 31.9 r^2` with `N = v + w W`. -/
theorem radius_first (N : NodeFacts lo hi v w k l h a b g r K cl ch) :
    |v + w * W lo hi v k l h| * A v a b + w * dsize lo hi v w k l h g ≤ 319 / 10 * r ^ 2 := by
  have v0 := N.v0
  have w0 := N.w0
  have k0 := N.k0
  have k1' : 0 ≤ 1 - k := by have := N.k1; linarith
  have rp := N.r_pos
  have rr := N.rr
  have wm := N.wM
  have vw : w ≤ r := (sq_le_sq₀ w0 rp.le).1 (by have := sq_nonneg v; have := N.r2; linarith)
  have A0 : 0 ≤ A v a b := by
    unfold A
    have := N.av; have := N.vb; have := N.a0
    linarith
  -- the first product
  have P1 : |v + w * W lo hi v k l h| * A v a b ≤ 168 / 10 * r ^ 2 := by
    by_cases line : lo = .line ∨ hi = .line
    swap
    · rw [not_or] at line
      have one : ∀ (s : Kind) (x : ℝ), s ≠ .line → slope s v x = -(v * mval s x) := by
        intro s x hs
        cases s
        · simp [slope, mval]
        · exact absurd rfl hs
        · simp only [slope, mval]; rw [mul_one_div]
      have e : v + w * W lo hi v k l h = v * (1 - w * M lo hi k l h) := by
        unfold W M; rw [one lo l line.1, one hi h line.2]; ring
      have nb : |v + w * W lo hi v k l h| ≤ v := by
        rw [e, abs_mul, abs_of_nonneg v0]
        refine mul_le_of_le_one_right v0 (abs_le.2 ⟨by linarith [wm.2], by linarith [wm.1]⟩)
      have Ab : A v a b ≤ 1051 / 100 * b + v := by unfold A; have := N.a0; linarith
      refine (mul_le_mul nb Ab A0 v0).trans ?_
      have h1 := mul_le_mul N.vr N.b2 (le_trans v0 N.vb) (by positivity)
      have h2 := pow_le_pow_left₀ v0 N.vr 2
      have h3 : r ≤ 100001 / 100000 * r ^ 2 := by
        have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 100001 / 100000 * r by linarith [N.rlo]) rp.le
        linear_combination this
      have := sq_nonneg r
      linarith
    · have la : 0 < a ∧ b ≤ 205 / 100 * a := line.elim N.linelo N.linehi
      have vp : 0 < v := lt_of_lt_of_le la.1 N.av
      have one : ∀ (s : Kind) (x : ℝ), 0 ≤ x → -(v * (v * mval s x)) ≤ v * slope s v x ∧ v * slope s v x ≤ x := by
        intro s x x0
        cases s
        · simp [slope, mval, x0]
        · simp only [slope, mval, mul_zero, neg_zero]
          rw [mul_div_cancel₀ x vp.ne']
          exact ⟨x0, le_rfl⟩
        · simp only [slope, mval]
          have e : v * -(v / x) = -(v * (v * (1 / x))) := by ring
          rw [e]
          refine ⟨le_rfl, le_trans (neg_nonpos.2 ?_) x0⟩
          exact mul_nonneg v0 (mul_nonneg v0 (one_div_nonneg.2 x0))
      have o1 := one lo l N.l0
      have o2 := one hi h N.h0
      have lower : -(v ^ 2 * M lo hi k l h) ≤ v * W lo hi v k l h := by
        have h1 := mul_le_mul_of_nonneg_left o1.1 k1'
        have h2 := mul_le_mul_of_nonneg_left o2.1 k0
        unfold W M; linear_combination h1 + h2
      have upper : v * W lo hi v k l h ≤ w := by
        have h1 := mul_le_mul_of_nonneg_left o1.2 k1'
        have h2 := mul_le_mul_of_nonneg_left o2.2 k0
        rw [N.blend]; unfold W; linear_combination h1 + h2
      have vN : |v * (v + w * W lo hi v k l h)| ≤ r ^ 2 := by
        rw [← N.r2, abs_le]
        have h1 := mul_le_mul_of_nonneg_left lower w0
        have h2 := mul_le_mul_of_nonneg_left upper w0
        have h3 := mul_le_mul_of_nonneg_right wm.2 (sq_nonneg v)
        have := sq_nonneg w
        have := sq_nonneg v
        have := sq_nonneg w
        have := sq_nonneg v
        constructor
        · linarith
        · linarith
      have Av : A v a b ≤ 131 / 10 * v := by
        unfold A
        have := la.2; have := N.av; have := la.1
        linarith
      refine (mul_le_mul_of_nonneg_left Av (abs_nonneg _)).trans ?_
      have e : |v + w * W lo hi v k l h| * (131 / 10 * v) = 131 / 10 * |v * (v + w * W lo hi v k l h)| := by
        rw [abs_mul, abs_of_nonneg v0]; ring
      rw [e]
      have := sq_nonneg r
      linarith
  -- the second product
  have P2 : w * dsize lo hi v w k l h g ≤ 151 / 10 * r ^ 2 := by
    have i : w * ((1 - k) * esize lo v l + k * esize hi v h) ≤ 2 * r ^ 2 := by
      refine (mul_le_mul_of_nonneg_left N.esum w0).trans ?_
      have h3 := mul_le_mul_of_nonneg_right wm.2 (sq_nonneg v)
      have := sq_nonneg v
      linear_combination h3 + 2 * N.r2 + (417 / 1000) * this
    have ii : w * (3 * k * |h - l| + w) ≤ 4001 / 1000 * r ^ 2 := by
      rw [mul_assoc, N.kdiff]
      have wr2 := pow_le_pow_left₀ w0 vw 2
      rcases le_total l w with c | c
      · rw [abs_of_nonneg (sub_nonneg.2 c)]
        have := mul_nonneg w0 N.l0
        have := sq_nonneg r
        linarith
      · rw [abs_of_nonpos (sub_nonpos.2 c)]
        have h1 := mul_le_mul_of_nonneg_left (show l - w ≤ 200001 / 100000 - w by linarith [N.l2]) w0
        have := sq_nonneg (w - 1000005 / 1000000)
        nlinarith only [h1, this, wr2, rr]
    have iii := N.wG
    have e : w * dsize lo hi v w k l h g = w * ((1 - k) * esize lo v l + k * esize hi v h)
        + 901 / 100 * (w * (g * |h - l|)) + w * (3 * k * |h - l| + w) := by unfold dsize; ring
    rw [e]
    have := sq_nonneg r
    linarith
  linarith

end NodeFacts

end holds.enclosures.HoldQuotients

#print axioms holds.enclosures.HoldQuotients.NodeFacts.radius_first
