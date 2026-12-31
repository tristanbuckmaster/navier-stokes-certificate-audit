import Audit.Common.HoldSides

/-!
# `holds/enclosures.py`, `cell_errors`: the angle of a node, to first order

Page: `holds/enclosures.md`, section `cell_errors`, "Why", "Where S and S' come from", steps 4 and 5:
`NodeFacts.angle_first` (`38.2`), for the facts of `HoldSides.lean`.
-/

open NSOrbit NSOrbit.KitFloat

namespace holds.enclosures.HoldQuotients

namespace NodeFacts

variable {lo hi : Kind} {v w k l h a b g r K cl ch : ℝ}

/-- `S_g = w - v W` lies between 0 and the sum of what the sides give. -/
lemma Sg_bounds (N : NodeFacts lo hi v w k l h a b g r K cl ch) :
    0 ≤ w - v * W lo hi v k l h ∧ w - v * W lo hi v k l h ≤ w + v ^ 2 * M lo hi k l h ∧
      (hi = .arc → lo ≠ .arc → w - v * W lo hi v k l h ≤ w + k * (v ^ 2 * (1 / h))) ∧
      (lo ≠ .arc → hi ≠ .arc → w - v * W lo hi v k l h ≤ w) := by
  have v0 := N.v0
  have w0 := N.w0
  have k0 := N.k0
  have k1' : 0 ≤ 1 - k := by have := N.k1; linarith
  have rp := N.r_pos
  have rr := N.rr
  -- what each side gives to `S_g`
  have vslope : ∀ (s : Kind) (x : ℝ), 0 ≤ x → (s = .line → 0 < v) →
      x - v * slope s v x = (match s with | .const => x | .line => 0 | .arc => x + v ^ 2 / x) := by
    intro s x _ hs
    cases s
    · simp [slope]
    · have vp := hs rfl
      simp only [slope]; rw [mul_div_cancel₀ x vp.ne', sub_self]
    · simp only [slope]; ring
  have vl : lo = .line → 0 < v := fun e => lt_of_lt_of_le (N.linelo e).1 N.av
  have vh : hi = .line → 0 < v := fun e => lt_of_lt_of_le (N.linehi e).1 N.av
  set Sg := w - v * W lo hi v k l h with hSg
  have Sge : Sg = (1 - k) * (l - v * slope lo v l) + k * (h - v * slope hi v h) := by
    rw [hSg, N.blend]; unfold W; ring
  have part : ∀ (s : Kind) (x : ℝ), 0 ≤ x → (s = .line → 0 < v) →
      0 ≤ x - v * slope s v x ∧ x - v * slope s v x ≤ x + v ^ 2 * mval s x := by
    intro s x x0 hs
    rw [vslope s x x0 hs]
    cases s <;> simp only [mval, mul_zero, add_zero, mul_one_div]
    · exact ⟨x0, le_rfl⟩
    · exact ⟨le_rfl, x0⟩
    · exact ⟨add_nonneg x0 (div_nonneg (sq_nonneg _) x0), le_rfl⟩
  have p1 := part lo l N.l0 vl
  have p2 := part hi h N.h0 vh
  have Sg0 : 0 ≤ Sg := by
    rw [Sge]; exact add_nonneg (mul_nonneg k1' p1.1) (mul_nonneg k0 p2.1)
  have upper : Sg ≤ w + v ^ 2 * M lo hi k l h := by
    have h1 := mul_le_mul_of_nonneg_left p1.2 k1'
    have h2 := mul_le_mul_of_nonneg_left p2.2 k0
    have e : (1 - k) * (l + v ^ 2 * mval lo l) + k * (h + v ^ 2 * mval hi h) = w + v ^ 2 * M lo hi k l h := by
      rw [N.blend]; unfold M; ring
    rw [Sge]; linarith
  have mzero : ∀ (s : Kind) (x : ℝ), s ≠ .arc → mval s x = 0 := by
    intro s x hs
    cases s
    · rfl
    · rfl
    · exact absurd rfl hs
  refine ⟨Sg0, upper, fun e1 e2 => ?_, fun e1 e2 => ?_⟩
  · refine upper.trans (le_of_eq ?_)
    have m2 : mval hi h = 1 / h := by rw [e1]; rfl
    unfold M; rw [mzero lo l e2, m2]; ring
  · refine upper.trans (le_of_eq ?_)
    unfold M; rw [mzero lo l e1, mzero hi h e2]; ring

/-- Part `d` of step 5: `v d <= 17.14 r^2`, and `14.70 r^2` if `l <= w (1 + 2 10^-5)`. -/
lemma vd (N : NodeFacts lo hi v w k l h a b g r K cl ch) :
    v * dsize lo hi v w k l h g ≤ 1714 / 100 * r ^ 2 ∧
      (l ≤ w * (1 + 2 / 10 ^ 5) → v * dsize lo hi v w k l h g ≤ 1470 / 100 * r ^ 2) := by
  have v0 := N.v0
  have w0 := N.w0
  have k0 := N.k0
  have k1' : 0 ≤ 1 - k := by have := N.k1; linarith
  have rp := N.r_pos
  have rr := N.rr
  -- part `d`
  have vr := N.vr
  have vw : v * (2 * w + v ^ 2 * M lo hi k l h) ≤ 223 / 100 * r ^ 2 := by
    have one : ∀ (s : Kind) (x : ℝ), 0 ≤ x → (s = .arc → 48989 / 100000 ≤ x ∧ v ≤ 17796 / 10000 * x) →
        v * mval s x ≤ 17796 / 10000 := by
      intro s x _ hs
      cases s
      · norm_num [mval]
      · norm_num [mval]
      · have f := hs rfl
        simp only [mval, mul_one_div]
        rw [div_le_iff₀ (by linarith [f.1])]; exact f.2
    have o1 := mul_le_mul_of_nonneg_left (one lo l N.l0 N.lofacts) k1'
    have o2 := mul_le_mul_of_nonneg_left (one hi h N.h0 N.hifacts) k0
    have vM : v * M lo hi k l h ≤ 17796 / 10000 := by unfold M; linear_combination o1 + o2
    have h1 := mul_le_mul_of_nonneg_left vM (sq_nonneg v)
    have q : 2 * v * w + 17796 / 10000 * v ^ 2 ≤ 223 / 100 * (v ^ 2 + w ^ 2) := by
      nlinarith only [sq_nonneg (4504 * v - 10000 * w), sq_nonneg w]
    rw [N.r2] at q
    linarith
  have kw : 0 ≤ v * w := mul_nonneg v0 w0
  have vw2 : v * w ≤ r ^ 2 / 2 := by
    have := sq_nonneg (v - w)
    have := N.r2
    nlinarith only [this, ‹0 ≤ (v - w) ^ 2›]
  have d2 : v * (3 * k * |h - l| + w) ≤ 444 / 100 * r ^ 2 ∧
      (l ≤ w * (1 + 2 / 10 ^ 5) → v * (3 * k * |h - l| + w) ≤ 2 * r ^ 2) := by
    rw [mul_assoc, N.kdiff]
    rcases le_total l w with c | c
    · rw [abs_of_nonneg (sub_nonneg.2 c)]
      have h1 := mul_nonneg v0 N.l0
      have h2 : v * (3 * (w - l) + w) ≤ 2 * r ^ 2 := by linarith
      have := sq_nonneg r
      exact ⟨by linarith, fun _ => h2⟩
    · rw [abs_of_nonpos (sub_nonpos.2 c)]
      constructor
      · have h1 := mul_le_mul_of_nonneg_left (show l - w ≤ 200001 / 100000 - w by linarith [N.l2]) v0
        have h2 := N.wr.1
        have h3 : 200001 / 100000 - w ≤ (200002 / 100000 - 4928 / 10000) * r := by linarith [N.rlo]
        have h4 := mul_le_mul vr h3 (by linarith [N.l2]) (by positivity)
        have h5 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 3 by norm_num)
        have := sq_nonneg r
        linarith
      · intro d
        have h1 := mul_le_mul_of_nonneg_left (show l - w ≤ w * (2 / 10 ^ 5) by linarith) v0
        have := sq_nonneg r
        linarith
  have d3 : v * (g * |h - l|) ≤ 1148 / 1000 * r ^ 2 := by
    obtain ⟨l1, h1, lw, wh, len, low, high, third⟩ := N.span
    have l10 : 0 ≤ l1 := (mul_nonneg (by norm_num) v0).trans third
    have h10 : 0 ≤ h1 := l10.trans (lw.trans wh)
    have key : v * (h1 - l1) ≤ 114 / 100 * r ^ 2 := by
      rcases le_or_gt v (8701 / 10000) with c | c
      · have r1 : 114 / 100 * (999998 / 1000000) ≤ 114 / 100 * r ^ 2 := by linarith
        refine le_trans ?_ r1
        rcases eq_or_lt_of_le v0 with z | vp
        · rw [← z]; norm_num
        set L := 4928 / 10000 with hL
        have Lb : (4928 / 10000 : ℝ) ≤ l1 := by
          have v2 := pow_le_pow_left₀ v0 c 2
          exact (sq_le_sq₀ (by norm_num) l10).1 (by
            have : (4928 / 10000 : ℝ) ^ 2 + (8701 / 10000) ^ 2 ≤ 999998 / 1000000 := by norm_num
            linarith)
        -- `h1 <= l1 + 1.1385 / v`
        have hx : h1 * v ≤ l1 * v + 11385 / 10000 := by
          refine (sq_le_sq₀ (mul_nonneg h10 v0) (add_nonneg (mul_nonneg l10 v0) (by norm_num))).1 ?_
          have v2 := pow_le_pow_left₀ v0 c 2
          have a1 := mul_le_mul_of_nonneg_left (show h1 ^ 2 ≤ 4000003 / 1000000 - v ^ 2 by linarith) (sq_nonneg v)
          have a2 := mul_le_mul_of_nonneg_left (show 999998 / 1000000 - v ^ 2 ≤ l1 ^ 2 by linarith) (sq_nonneg v)
          have a3 : 3000005 / 1000000 * v ^ 2 ≤ 2 * (11385 / 10000) * (4928 / 10000) * v + (11385 / 10000) ^ 2 := by
            nlinarith only [c, vp, v2]
          have a4 := mul_le_mul_of_nonneg_right Lb
            (show 0 ≤ 2 * (11385 / 10000) * v by linarith)
          linarith
        have : (11385 / 10000 : ℝ) ≤ 114 / 100 * (999998 / 1000000) := by norm_num
        linarith
      · have x : h1 ≤ 207211 / 100000 * v := by
          refine (sq_le_sq₀ h10 (by positivity)).1 ?_
          have v2 := pow_le_pow_left₀ (show (0 : ℝ) ≤ 8701 / 10000 by norm_num) c.le 2
          nlinarith only [high, v2]
        have s : 132080 / 100000 * v ^ 2 ≤ r ^ 2 := by
          have a1 := pow_le_pow_left₀ (mul_nonneg (by norm_num) v0) (third.trans lw) 2
          have := sq_nonneg v
          nlinarith only [a1, N.r2, this]
        have y := mul_le_mul_of_nonneg_left (show h1 - l1 ≤ (207211 / 100000 - 5664 / 10000) * v by linarith) v0
        have := sq_nonneg v
        linarith
    have e : v * (h1 - l1) = 9931286 / 10000000 * (v * (g * |h - l|)) := by rw [len]; ring
    rw [e] at key
    have := sq_nonneg r
    linarith
  have dsum : v * dsize lo hi v w k l h g ≤ v * (2 * w + v ^ 2 * M lo hi k l h)
      + 901 / 100 * (v * (g * |h - l|)) + v * (3 * k * |h - l| + w) := by
    have h1 := mul_le_mul_of_nonneg_left N.esum v0
    unfold dsize; linear_combination h1
  have := sq_nonneg r
  refine ⟨by linarith [d2.1], fun c => ?_⟩
  linarith [d2.2 c]

/-- (i) the lower side is an arc: `P <= 35.19`. -/
lemma case_lo (N : NodeFacts lo hi v w k l h a b g r K cl ch) (lo_arc : lo = .arc) :
    (w - v * W lo hi v k l h) * A v a b + v * dsize lo hi v w k l h g ≤ 382 / 10 * r ^ 2 := by
  have v0 := N.v0
  have w0 := N.w0
  have k0 := N.k0
  have k1' : 0 ≤ 1 - k := by have := N.k1; linarith
  have rp := N.r_pos
  have rr := N.rr
  have A0 : 0 ≤ A v a b := by
    unfold A
    have := N.av; have := N.vb; have := N.a0
    linarith
  have Sb := N.Sg_bounds
  set Sg := w - v * W lo hi v k l h with hSg
  have Sg0 : 0 ≤ Sg := Sb.1
  have vr := N.vr
  have vw2 : v * w ≤ r ^ 2 / 2 := by
    have := sq_nonneg (v - w)
    have := N.r2
    nlinarith only [this, ‹0 ≤ (v - w) ^ 2›]
  obtain ⟨q1, q2, q3, q4⟩ := N.arclo lo_arc
  have f := N.lofacts lo_arc
  have lp : 0 < l := by linarith [f.1]
  have wl : (1 - 1 / 10 ^ 5) * l ≤ w := by
    refine (sq_le_sq₀ (by have := N.l0; positivity) w0).1 ?_
    have c1 : cl ≤ 1 + 1 / 10 ^ 11 := by have := (abs_le.1 q3).2; linarith
    have c0 : 0 ≤ cl := by have := (abs_le.1 q3).1; linarith
    have c2 := pow_le_pow_left₀ c0 c1 2
    have r1 := N.rlo
    have r2' := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 - 51 / 10 ^ 8 by norm_num) r1 2
    have l2' := pow_le_pow_left₀ (show (0 : ℝ) ≤ 48989 / 100000 by norm_num) f.1 2
    have := N.r2
    nlinarith only [q1, c2, r2', l2', this]
  have Sgl : Sg * l ≤ 100002 / 100000 * r ^ 2 := by
    have hM : v ^ 2 * M lo hi k l h ≤ v ^ 2 * (1 / l) := by
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have m1 : mval lo l = 1 / l := by rw [lo_arc]; rfl
      have m2 : mval hi h ≤ 1 / l := by
        cases e : hi
        · simp [mval, lp.le]
        · simp [mval, lp.le]
        · have hl : l ≤ h := by
            obtain ⟨p1', _, p3, _⟩ := N.archi e
            have c1 : cl ≤ ch := N.order lo_arc e
            have c0 : 0 ≤ cl := by have := (abs_le.1 q3).1; linarith
            have := pow_le_pow_left₀ c0 c1 2
            exact (sq_le_sq₀ N.l0 N.h0).1 (by linarith)
          simp only [mval]
          exact one_div_le_one_div_of_le lp hl
      unfold M
      rw [m1]
      have := mul_le_mul_of_nonneg_left m2 k0
      linarith
    have m := mul_le_mul_of_nonneg_right (show Sg ≤ w + v ^ 2 * (1 / l) by linarith [Sb.2.1]) N.l0
    have e : (w + v ^ 2 * (1 / l)) * l = w * l + v ^ 2 := by field_simp
    rw [e] at m
    have : w * l ≤ 100002 / 100000 * w ^ 2 := by
      have h1 : l ≤ 100002 / 100000 * w := by
        have := N.l0
        linarith
      have := mul_le_mul_of_nonneg_left h1 w0
      linarith
    have := sq_nonneg v
    have := N.r2
    linarith
  have Ab : A v a b ≤ 10035 / 1000 := by
    have b1 : b ≤ 87181 / 100000 := by
      have := (abs_le.1 q3).2
      linarith
    unfold A
    have := N.vb; have := N.a0
    linarith
  have SgA : Sg * A v a b ≤ 2049 / 100 * r ^ 2 := by
    have S2 : Sg ≤ 20414 / 10000 * r ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left f.1 Sg0
      have := sq_nonneg r
      linarith
    refine (mul_le_mul S2 Ab A0 (by positivity)).trans ?_
    have := sq_nonneg r
    linarith
  have dd := N.vd.2 (by
    have := N.l0
    linarith)
  have := sq_nonneg r
  linarith

/-- (ii) only the upper side is an arc: `P <= 38.20`. -/
lemma case_hi (N : NodeFacts lo hi v w k l h a b g r K cl ch) (lo_arc : lo ≠ .arc) (hi_arc : hi = .arc) :
    (w - v * W lo hi v k l h) * A v a b + v * dsize lo hi v w k l h g ≤ 382 / 10 * r ^ 2 := by
  have v0 := N.v0
  have w0 := N.w0
  have k0 := N.k0
  have k1' : 0 ≤ 1 - k := by have := N.k1; linarith
  have rp := N.r_pos
  have rr := N.rr
  have A0 : 0 ≤ A v a b := by
    unfold A
    have := N.av; have := N.vb; have := N.a0
    linarith
  have Sb := N.Sg_bounds
  set Sg := w - v * W lo hi v k l h with hSg
  have Sg0 : 0 ≤ Sg := Sb.1
  have vr := N.vr
  have vw2 : v * w ≤ r ^ 2 / 2 := by
    have := sq_nonneg (v - w)
    have := N.r2
    nlinarith only [this, ‹0 ≤ (v - w) ^ 2›]
  obtain ⟨q1, q2, q3, q4⟩ := N.archi hi_arc
  have f := N.hifacts hi_arc
  have hp : 0 < h := by linarith [f.1]
  have K1 := N.K1
  have c1 := (abs_le.1 q3).1
  have c2 := (abs_le.1 q3).2
  have ch0 : 0 < ch := by linarith
  have mlo : mval lo l = 0 := by
    cases e : lo
    · rfl
    · rfl
    · exact absurd e lo_arc
  have Sh : Sg * h ^ 2 ≤ w * ch ^ 2 := by
    have S1 : Sg ≤ w + k * (v ^ 2 * (1 / h)) := Sb.2.2.1 hi_arc lo_arc
    have kh : k * h ≤ w := by
      have := mul_nonneg k1' N.l0
      rw [N.blend]; linarith
    have m := mul_le_mul_of_nonneg_right S1 (sq_nonneg h)
    have e : (w + k * (v ^ 2 * (1 / h))) * h ^ 2 = w * h ^ 2 + (k * h) * v ^ 2 := by field_simp
    rw [e] at m
    have := mul_le_mul_of_nonneg_right kh (sq_nonneg v)
    rw [← q1]; linarith
  have Ab : A v a b ≤ 91626 / 10000 * ch + v := by
    unfold A
    have := N.vb; have := N.a0
    linarith
  have big : Sg * A v a b ≤ 2106 / 100 * r ^ 2 := by
    have m := mul_le_mul Sh Ab A0 (mul_nonneg w0 (sq_nonneg ch))
    have goal : w * ch ^ 2 * (91626 / 10000 * ch + v) ≤ 2106 / 100 * r ^ 2 * h ^ 2 := by
      have h2e : h ^ 2 = ch ^ 2 - v ^ 2 := by linarith
      have vch : v ≤ 8718 / 10000 * ch := by
        refine (sq_le_sq₀ v0 (by positivity)).1 ?_
        have := pow_le_pow_left₀ (show 0 ≤ 4899 / 10000 * ch by positivity) q2 2
        have := sq_nonneg ch
        nlinarith only [this, q1, ‹(4899 / 10000 * ch) ^ 2 ≤ h ^ 2›]
      have chK : ch ≤ 2000002 / 1000000 := by have := N.K2; linarith
      have rch : r ≤ ch * (1 + 53 / 10 ^ 8) := by
        have := N.rhi
        linarith
      rcases le_or_gt h v with hv | hv
      · -- `h <= v`
        have wh : w ≤ h * (1 + 1 / 10 ^ 5) := by
          refine (sq_le_sq₀ w0 (by positivity)).1 ?_
          have r3 := pow_le_pow_left₀ N.r_pos.le rch 2
          have h3 := pow_le_pow_left₀ (show 0 ≤ 4899 / 10000 * ch by positivity) q2 2
          have := N.r2
          have := sq_nonneg ch
          nlinarith only [r3, h3, q1, ‹v ^ 2 + w ^ 2 = r ^ 2›, ‹0 ≤ ch ^ 2›]
        have grow : w * ch ^ 2 ≤ 10001 / 10000 * (h * r ^ 2) := by
          rw [← N.r2, ← q1]
          rcases le_or_gt w h with c | c
          · have x : w * h ≤ v ^ 2 := by
              rw [sq]; exact mul_le_mul (c.trans hv) hv N.h0 v0
            have := mul_nonneg (sub_nonneg.2 c) (sub_nonneg.2 x)
            have : 0 ≤ h * (v ^ 2 + w ^ 2) := mul_nonneg N.h0 (add_nonneg (sq_nonneg _) (sq_nonneg _))
            nlinarith only [‹0 ≤ (h - w) * (v ^ 2 - w * h)›, this]
          · have a1 := mul_le_mul_of_nonneg_right wh (add_nonneg (sq_nonneg v) (sq_nonneg h))
            have a2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ N.h0 c.le 2) N.h0
            have a3 : 0 ≤ h * (v ^ 2 + h ^ 2) := mul_nonneg N.h0 (add_nonneg (sq_nonneg _) (sq_nonneg _))
            linear_combination a1 + (10001 / 10000) * a2 + (1 / 10000 - 1 / 10 ^ 5) * a3
        have vch' : 91626 / 10000 * ch + v ≤ 100344 / 10000 * ch := by linarith
        have m1 := mul_le_mul grow vch' (by positivity) (by
          have := N.h0; positivity)
        have m2 : ch ≤ 20414 / 10000 * (1 + 2 / 10 ^ 5) * h := by linarith
        have m3 := mul_le_mul_of_nonneg_left m2 (show 0 ≤ h * r ^ 2 from mul_nonneg N.h0 (sq_nonneg _))
        have m4 : 0 ≤ h ^ 2 * r ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
        refine m1.trans ?_
        linear_combination (10001 / 10000 * (100344 / 10000)) * m3
          + (2106 / 100 - 10001 / 10000 * (100344 / 10000) * (20414 / 10000 * (1 + 2 / 10 ^ 5))) * m4
      · -- `h > v`
        have v2 : 2 * v ^ 2 ≤ ch ^ 2 := by
          have := pow_le_pow_left₀ v0 hv.le 2
          linarith
        rcases le_or_gt v (ch / 4) with yq | yq
        · have h3 : 9375 / 10000 * ch ^ 2 ≤ h ^ 2 := by
            have := pow_le_pow_left₀ v0 yq 2
            rw [h2e]; linear_combination this
          have wr : w ≤ 100001 / 100000 * r ^ 2 := by
            have a1 : w ≤ r := (sq_le_sq₀ w0 N.r_pos.le).1 (by have := sq_nonneg v; have := N.r2; linarith)
            have a2 := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 100001 / 100000 * r by linarith [N.rlo])
              N.r_pos.le
            linear_combination a1 + a2
          have b1 : 91626 / 10000 * ch + v ≤ 94126 / 10000 * ch := by linarith
          have m1 := mul_le_mul_of_nonneg_left b1 (mul_nonneg w0 (sq_nonneg ch))
          have m2 := mul_le_mul_of_nonneg_right wr (show 0 ≤ 94126 / 10000 * ch ^ 3 by positivity)
          have m3 := mul_le_mul_of_nonneg_left chK (show 0 ≤ ch ^ 2 * r ^ 2 from
            mul_nonneg (sq_nonneg _) (sq_nonneg _))
          have m4 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 2106 / 100 * r ^ 2 by positivity)
          have m5 : 0 ≤ ch ^ 2 * r ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
          linear_combination m1 + m2 + (100001 / 100000 * (94126 / 10000)) * m3 + m4
            + (2106 / 100 * (9375 / 10000) - 100001 / 100000 * (94126 / 10000) * (2000002 / 1000000)) * m5
        · have vw3 : w * (2 * v) ≤ r ^ 2 := by
            have := sq_nonneg (v - w)
            have := N.r2
            nlinarith only [‹0 ≤ (v - w) ^ 2›, this]
          have conc : (91626 / 10000 * ch + v) * ch ^ 2 ≤ 2106 / 100 * (2 * v) * (ch ^ 2 - v ^ 2) := by
            have v3 : v ≤ 7072 / 10000 * ch := by
              refine (sq_le_sq₀ v0 (by positivity)).1 ?_
              have := sq_nonneg ch
              linear_combination (1 / 2) * v2 + (7072 / 10000 * (7072 / 10000) - 1 / 2) * this
            have p1' : 0 ≤ (v - ch / 4) * (7072 / 10000 * ch - v) :=
              mul_nonneg (by linarith) (by linarith)
            have p2' := mul_nonneg p1' (show 0 ≤ v + (7072 / 10000 + 1 / 4) * ch by positivity)
            have ch3 : 0 ≤ ch ^ 3 := by positivity
            nlinarith only [p2', ch3, yq, v3, ch0]
          have m1 := mul_le_mul_of_nonneg_left conc w0
          have m2 := mul_le_mul_of_nonneg_left vw3 (show (0 : ℝ) ≤ 2106 / 100 * h ^ 2 by positivity)
          rw [← h2e] at m1
          linear_combination m1 + m2
    have hh : 0 < h ^ 2 := pow_pos hp 2
    refine le_of_mul_le_mul_right ?_ hh
    have e : Sg * A v a b * h ^ 2 = Sg * h ^ 2 * A v a b := by ring
    rw [e]; exact m.trans goal
  have := N.vd.1
  linarith

/-- (iii) no arc: `P <= 36`. -/
lemma case_no (N : NodeFacts lo hi v w k l h a b g r K cl ch) (lo_arc : lo ≠ .arc) (hi_arc : hi ≠ .arc) :
    (w - v * W lo hi v k l h) * A v a b + v * dsize lo hi v w k l h g ≤ 382 / 10 * r ^ 2 := by
  have v0 := N.v0
  have w0 := N.w0
  have k0 := N.k0
  have k1' : 0 ≤ 1 - k := by have := N.k1; linarith
  have rp := N.r_pos
  have rr := N.rr
  have A0 : 0 ≤ A v a b := by
    unfold A
    have := N.av; have := N.vb; have := N.a0
    linarith
  have Sb := N.Sg_bounds
  set Sg := w - v * W lo hi v k l h with hSg
  have Sg0 : 0 ≤ Sg := Sb.1
  have vr := N.vr
  have vw2 : v * w ≤ r ^ 2 / 2 := by
    have := sq_nonneg (v - w)
    have := N.r2
    nlinarith only [this, ‹0 ≤ (v - w) ^ 2›]
  have S1 : Sg ≤ w := Sb.2.2.2 lo_arc hi_arc
  have Ab : A v a b ≤ 1051 / 100 * b + v := by unfold A; have := N.a0; linarith
  have big : Sg * A v a b ≤ 1886 / 100 * r ^ 2 := by
    refine (mul_le_mul S1 Ab A0 w0).trans ?_
    have wr : w ≤ 100001 / 100000 * r ^ 2 := by
      have a1 : w ≤ r := (sq_le_sq₀ w0 N.r_pos.le).1 (by have := sq_nonneg v; have := N.r2; linarith)
      have a2 := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 100001 / 100000 * r by linarith [N.rlo])
        N.r_pos.le
      linarith
    have m1 := mul_le_mul N.b2 wr w0 (by norm_num : (0 : ℝ) ≤ 17464 / 10000)
    have := sq_nonneg r
    linarith
  have := N.vd.1
  linarith

/-- **Step 5**, the angle to first order: `S_g = w - v W >= 0` and `S_g A + v d <= 38.2 r^2`. -/
theorem angle_first (N : NodeFacts lo hi v w k l h a b g r K cl ch) :
    0 ≤ w - v * W lo hi v k l h ∧
      (w - v * W lo hi v k l h) * A v a b + v * dsize lo hi v w k l h g ≤ 382 / 10 * r ^ 2 := by
  refine ⟨N.Sg_bounds.1, ?_⟩
  by_cases lo_arc : lo = .arc
  · exact N.case_lo lo_arc
  · by_cases hi_arc : hi = .arc
    · exact N.case_hi lo_arc hi_arc
    · exact N.case_no lo_arc hi_arc

end NodeFacts

end holds.enclosures.HoldQuotients

#print axioms holds.enclosures.HoldQuotients.NodeFacts.angle_first
