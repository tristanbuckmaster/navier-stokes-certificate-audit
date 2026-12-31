import Audit.Common.Float
import NSOrbit.Proofs.Rnd39Aux1
import NSOrbit.Statements.RoundingBalls

/-!
# Balls: numbers stored with a bound of their error

A real ball is three stored numbers `(hi, lo, rad)`: high word, low word, radius. A complex ball has a high
and a low word for each part and one radius.

`Encloses a x` says:
* the radius is `≥ 0`, or `+∞`, or not a number, but never `-∞`;
* if the radius and the high word are finite, then so is the low word, `|x - (hi + lo)| ≤ rad`, and the low
  word is *small*: `|lo| ≤ u |hi|`, or slightly more if the radius pays for it (never more than `2 u |hi|`).

"The radius pays" has two forms (`WideSizeCond`). Let `hi` and `lo` be whole multiples of a power of two `w ≥ 2^-1074`,
with `u |hi| > w / 2` and `|lo| < u |hi| + w`. Then the radius is at least `2^74 w`, or it exceeds the distance of `x`
from the midpoint by at least `2 w`. The second form is for balls made outside the kernels. The tests of the program
compare their `|lo|` with the *rounded* product `u |hi|`. This alone does not give the second form: the radius must also
exceed the distance by at least `2^-1073` (`Encloses.of_rounded_test`), and whoever makes the ball must show that.

A radius that is `+∞` or not a number claims nothing about `x`. The radius `-∞` is excluded, because it would
claim nothing and yet pass a test `rad < c`. If the radius and the low word are finite and the high word is `+∞`, the
ball claims only `x ≥ -rad`; if it is `-∞`, only `x ≤ rad`. In all other cases with a high word that is not finite it
claims nothing. So a caller that reads the high word must know that it is finite.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd1b
open NSOrbit.Rnd39Aux1 (wideSizeCond_part_a wideSizeCond_complex_norm_ge_half wideSizeCond_part_b wideSizeCond_lo_le_two_u
  isFloat64Unbounded_int_mul_eta rn_half_eta_eq_zero)

/-- The real ball `a` encloses the real number `x`. -/
def Encloses (a : RealBall) (x : ℝ) : Prop := NonNegOrInf a.rad ∧ WideValidReal a x

/-- The complex ball `a` encloses the complex number `z`. -/
def EnclosesC (a : ComplexBall) (z : ℂ) : Prop := NonNegOrInf a.rad ∧ WideValidComplex a z

/-- The low word `l` is small against the high word `h`: if `h` is finite, then so is `l`, and `|l| ≤ 2 u |h|`. -/
def SmallLow (h l : Float64Val) : Prop := h.IsFin → l.IsFin ∧ |l.val| ≤ 2 * u * |h.val|

/-- The part of a low word `l` above `u |h|`. -/
noncomputable def excess (h l : ℝ) : ℝ := max (|l| - u * |h|) 0

/-- The excess of a small low word, `dl` being radius minus distance. -/
private lemma excess_le_of_wide {h l r dl : ℝ} (s : WideSizeCond h l r dl) (dl0 : 0 ≤ dl) :
    excess h l ≤ 2 ^ (-74 : ℤ) * r + dl / 2 := by
  have r0 : 0 ≤ (2 : ℝ) ^ (-74 : ℤ) * r := mul_nonneg (by positivity) s.2.2.2.1
  have b := wideSizeCond_part_b s
  generalize (2 : ℝ) ^ (-74 : ℤ) = p at *
  refine max_le (b.trans (max_le ?_ ?_)) ?_ <;> linarith

/-- What `Encloses` says when radius and high word are finite. -/
theorem Encloses.finite {a : RealBall} {x : ℝ} (h : Encloses a x) (hr : a.rad.IsFin) (hh : a.hi.IsFin) :
    a.lo.IsFin ∧ |a.lo.val| ≤ 2 * u * |a.hi.val| ∧ |x - (a.hi.val + a.lo.val)| ≤ a.rad.val := by
  obtain ⟨hi, lo, rad⟩ := a
  obtain ⟨r, hr', rfl⟩ := exists_finite_of_isFin hr
  obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin hh
  have h2 := h.2
  rcases lo with ⟨l, hl⟩ | _ | _ | _
  · simp only [WideValidReal] at h2
    exact ⟨trivial, wideSizeCond_lo_le_two_u h2.2.1, h2.2.2⟩
  all_goals simp [WideValidReal] at h2

/-- A ball with finite radius has a small low word. -/
theorem Encloses.smallLow {a : RealBall} {x : ℝ} (h : Encloses a x) (hr : a.rad.IsFin) : SmallLow a.hi a.lo :=
  fun hh => ⟨(h.finite hr hh).1, (h.finite hr hh).2.1⟩

/-- A finite ball with a small low word encloses every number within its radius. -/
theorem Encloses.of_finite {a : RealBall} {x : ℝ} (hh : a.hi.IsFin) (hl : a.lo.IsFin) (hr : a.rad.IsFin)
    (low : |a.lo.val| ≤ u * |a.hi.val|) (error : |x - (a.hi.val + a.lo.val)| ≤ a.rad.val) : Encloses a x := by
  obtain ⟨hi, lo, rad⟩ := a
  obtain ⟨r, hr', rfl⟩ := exists_finite_of_isFin hr
  obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin hh
  obtain ⟨l, hl', rfl⟩ := exists_finite_of_isFin hl
  have h0 : 0 ≤ r := le_trans (abs_nonneg _) error
  exact ⟨nonNegOrInf_of_fin trivial h0, h0, ⟨hv, hl', hr', h0, Or.inl low⟩, error⟩

/-- What the tests of the program give (`Ball.from_data`, `ball_on_card`): the low word is at most the *rounded* product
`u |hi|`. If the radius exceeds the distance by `2^-1073`, twice the smallest double, this is enough. -/
theorem Encloses.of_rounded_test (M : ArithModel) {a : RealBall} {x : ℝ} (hh : a.hi.IsFin) (hl : a.lo.IsFin)
    (hr : a.rad.IsFin) (test : |a.lo.val| ≤ M.rn (u * |a.hi.val|))
    (error : |x - (a.hi.val + a.lo.val)| + 2 * etaMin ≤ a.rad.val) : Encloses a x := by
  by_cases low : |a.lo.val| ≤ u * |a.hi.val|
  · exact .of_finite hh hl hr low (by linarith [etaMin_nonneg])
  obtain ⟨hi, lo, rad⟩ := a
  obtain ⟨r, hr', rfl⟩ := exists_finite_of_isFin hr
  obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin hh
  obtain ⟨l, hl', rfl⟩ := exists_finite_of_isFin hl
  dsimp only [Float64Val.val] at *
  have h0 : 0 ≤ r := le_trans (by have := etaMin_nonneg; positivity) error
  refine ⟨nonNegOrInf_of_fin trivial h0, h0, ⟨hv, hl', hr', h0, Or.inr ?_⟩, by linarith [etaMin_nonneg]⟩
  have e0 := etaMin_pos
  obtain ⟨N', hN⟩ := isFloat64Unbounded_int_mul_eta hv.1
  obtain ⟨m', hm⟩ := isFloat64Unbounded_int_mul_eta hl'.1
  have eN : |v| = ((|N'| : ℤ) : ℝ) * etaMin := by rw [hN, abs_mul, abs_of_pos e0]; simp
  have em : |l| = ((|m'| : ℤ) : ℝ) * etaMin := by rw [hm, abs_mul, abs_of_pos e0]; simp
  generalize |N'| = N at eN
  generalize |m'| = m at em
  -- the test: `m` is at most `u N`, rounded, so `m ≤ u N + 1/2`, and `m > u N`
  have t1 : |M.rn (u * |v|) - (u * |v|)| ≤ etaMin / 2 := by
    rcases le_or_gt ((2 : ℝ) ^ (-1022 : ℤ)) (u * |v|) with big | small
    · -- then there is no rounding at all
      exfalso
      refine low (test.trans (le_of_eq ?_))
      refine rn_of_unbounded M ?_
      obtain ⟨n, e, hn, he, hx⟩ := hv.1
      have pow : ∀ j : ℤ, (0 : ℝ) < 2 ^ j := fun j => zpow_pos two_pos j
      refine ⟨|n|, e - 53, by rwa [abs_abs], ?_, ?_⟩
      · by_contra hlt
        have h1 : |(n : ℝ)| < 2 ^ (53 : ℤ) := by
          have : (|n| : ℤ) < 2 ^ 53 := by omega
          exact_mod_cast this
        have h2 : (2 : ℝ) ^ (e - 53) ≤ 2 ^ (-1075 : ℤ) := zpow_le_zpow_right₀ one_le_two (by omega)
        have h3 : u * |v| = |(n : ℝ)| * 2 ^ (e - 53) := by
          rw [hx, abs_mul, abs_of_pos (pow e), u_eq, sub_eq_add_neg, zpow_add₀ two_ne_zero]; ring
        have h4 : |(n : ℝ)| * 2 ^ (e - 53) < 2 ^ (53 : ℤ) * 2 ^ (-1075 : ℤ) :=
          mul_lt_mul_of_lt_of_le_of_nonneg_of_pos h1 h2 (abs_nonneg _) (pow _)
        rw [← zpow_add₀ two_ne_zero, ← h3] at h4
        exact absurd (lt_of_le_of_lt big h4) (by norm_num)
      · rw [hx, abs_mul, abs_of_pos (pow e), u_eq, sub_eq_add_neg, zpow_add₀ two_ne_zero]; push_cast; ring
    · refine le_trans ((NSOrbit.KitFloat.Facts.facts M).2.2.2.1 _).2 (max_le ?_ le_rfl)
      rw [etaMin_half_eq_u_mul, abs_of_nonneg (mul_nonneg u_nonneg (abs_nonneg _))]
      exact mul_le_mul_of_nonneg_left small.le u_nonneg
  have t2 := (abs_le.1 t1).2
  rw [em] at low test
  rw [eN] at low test t2
  have u53 : u * 2 ^ 53 = 1 := by rw [u_eq]; norm_num
  have a1 : u * (N : ℝ) < m := by
    by_contra h
    exact low (by have := mul_le_mul_of_nonneg_right (not_lt.1 h) e0.le; linarith)
  have a2 : (m : ℝ) ≤ u * N + 1 / 2 := by
    by_contra h
    have := mul_lt_mul_of_pos_right (not_le.1 h) e0
    linarith
  have a3 : (N : ℝ) < m * 2 ^ 53 := by
    have := mul_lt_mul_of_pos_right a1 (show (0 : ℝ) < 2 ^ 53 by norm_num)
    rwa [mul_right_comm, u53, one_mul] at this
  have a4 : (2 * m - 1) * 2 ^ 52 ≤ (N : ℝ) := by
    have := mul_le_mul_of_nonneg_right a2 (show (0 : ℝ) ≤ 2 ^ 53 by norm_num)
    rw [add_mul, mul_right_comm, u53, one_mul] at this
    linarith
  have N0 : 0 ≤ N := by
    have h1 := abs_nonneg v
    rw [eN] at h1
    exact_mod_cast nonneg_of_mul_nonneg_left h1 e0
  have b1 : N < m * 2 ^ 53 := by exact_mod_cast a3
  have b2 : (2 * m - 1) * 2 ^ 52 ≤ N := by exact_mod_cast a4
  have b3 : 1 ≤ m := by omega
  refine ⟨0, m, N, le_rfl, b3, by rw [eN, zpow_zero, mul_one], by rw [em, zpow_zero, mul_one], ?_, Or.inr ?_⟩
  swap
  · rw [zero_add, zpow_one]; linarith
  rcases eq_or_lt_of_le b3 with h1 | h1
  · -- `m = 1`: here `u |v| = 2^-1075` would be rounded to 0
    subst h1
    have ne : N ≠ 2 ^ 52 := by
      intro h
      have e : u * ((N : ℝ) * etaMin) = etaMin / 2 := by
        have : u * ((2 ^ 52 : ℤ) : ℝ) = 1 / 2 := by rw [u_eq]; norm_num
        rw [h, ← mul_assoc, this]; ring
      rw [e, rn_half_eta_eq_zero M] at test
      push_cast at test
      linarith
    norm_num at b2 ⊢
    omega
  · rw [max_eq_left (by omega)]; omega

/-- A radius that is `+∞` or not a number: the ball encloses everything. -/
theorem Encloses.of_not_isFin {a : RealBall} (x : ℝ) (h0 : NonNegOrInf a.rad) (h : ¬ a.rad.IsFin) : Encloses a x := by
  refine ⟨h0, ?_⟩
  obtain ⟨hi, lo, rad⟩ := a
  rcases rad with _ | _ | _ | _
  · exact absurd trivial h
  all_goals trivial

/-- The same for a complex ball. -/
theorem EnclosesC.of_not_isFin {a : ComplexBall} (z : ℂ) (h0 : NonNegOrInf a.rad) (h : ¬ a.rad.IsFin) :
    EnclosesC a z := by
  refine ⟨h0, ?_⟩
  obtain ⟨h1, l1, h2, l2, rad⟩ := a
  rcases rad with _ | _ | _ | _
  · exact absurd trivial h
  all_goals trivial

/-- A stored number as a ball with low word 0 and radius 0 encloses its value. -/
theorem encloses_point {h : Float64Val} (hh : h.IsFin) : Encloses ⟨h, float64Zero, float64Zero⟩ h.val :=
  .of_finite hh trivial trivial (by simpa [float64Zero, Float64Val.val] using mul_nonneg u_nonneg (abs_nonneg h.val))
    (by simp [float64Zero, Float64Val.val])

private lemma EnclosesC.words {a : ComplexBall} {z : ℂ} (h : EnclosesC a z) (hr : a.rad.IsFin) (hh : a.hi.IsFin)
    (hi : a.ihi.IsFin) : let D := ‖z - ⟨a.hi.val + a.lo.val, a.ihi.val + a.ilo.val⟩‖
      (a.lo.IsFin ∧ a.ilo.IsFin) ∧ D ≤ a.rad.val ∧
      WideSizeCond a.hi.val a.lo.val a.rad.val (a.rad.val - D) ∧
      WideSizeCond a.ihi.val a.ilo.val a.rad.val (a.rad.val - D) := by
  obtain ⟨h1, l1, h2, l2, rad⟩ := a
  obtain ⟨r, hr', rfl⟩ := exists_finite_of_isFin hr
  obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin hh
  obtain ⟨w, hw, rfl⟩ := exists_finite_of_isFin hi
  obtain ⟨-, h0, dist, p1, p2⟩ := h
  rcases l1 with ⟨l, hl⟩ | _ | _ | _
  · rcases l2 with ⟨m, hm⟩ | _ | _ | _
    · have e : √((z.re - v - l) ^ 2 + (z.im - w - m) ^ 2) = ‖z - ⟨v + l, w + m⟩‖ := by
        rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.sub_re, Complex.sub_im, sub_sub, sub_sub]
      simp only [partErrSq, WidePart, e] at dist p1 p2
      exact ⟨⟨trivial, trivial⟩, dist, p1, p2⟩
    all_goals simp [WidePart] at p2
  all_goals simp [WidePart] at p1

/-- What `EnclosesC` says when the radius and both high words are finite. -/
theorem EnclosesC.finite {a : ComplexBall} {z : ℂ} (h : EnclosesC a z) (hr : a.rad.IsFin) (hh : a.hi.IsFin)
    (hi : a.ihi.IsFin) : a.lo.IsFin ∧ a.ilo.IsFin ∧ |a.lo.val| ≤ 2 * u * |a.hi.val| ∧
      |a.ilo.val| ≤ 2 * u * |a.ihi.val| ∧ ‖z - ⟨a.hi.val + a.lo.val, a.ihi.val + a.ilo.val⟩‖ ≤ a.rad.val := by
  obtain ⟨⟨f1, f2⟩, d, s1, s2⟩ := h.words hr hh hi
  exact ⟨f1, f2, wideSizeCond_lo_le_two_u s1, wideSizeCond_lo_le_two_u s2, d⟩

/-- The size of the midpoint against the sum of the sizes of the high words. -/
theorem EnclosesC.norm_mid {a : ComplexBall} {z : ℂ} (h : EnclosesC a z) (hr : a.rad.IsFin) (hh : a.hi.IsFin)
    (hi : a.ihi.IsFin) : let m := |a.hi.val| + |a.ihi.val|
      ‖(⟨a.hi.val + a.lo.val, a.ihi.val + a.ilo.val⟩ : ℂ)‖ ≤ (1 + 2 * u - u ^ 2) * m ∧
      m ≤ 2 * ‖(⟨a.hi.val + a.lo.val, a.ihi.val + a.ilo.val⟩ : ℂ)‖ := by
  obtain ⟨-, -, s1, s2⟩ := h.words hr hh hi
  have n1 := Complex.norm_le_abs_re_add_abs_im (⟨a.hi.val + a.lo.val, a.ihi.val + a.ilo.val⟩ : ℂ)
  dsimp only at n1 ⊢
  have n2 := abs_add_le a.hi.val a.lo.val
  have n3 := abs_add_le a.ihi.val a.ilo.val
  have p1 := wideSizeCond_part_a s1
  have p2 := wideSizeCond_part_a s2
  have := wideSizeCond_complex_norm_ge_half s1 s2
  exact ⟨by linarith, by linarith⟩

/-- How much the low words of both parts may exceed `u` times the high words: `2^-73` times the radius, and what the
radius leaves beyond the distance. -/
theorem EnclosesC.excess_le {a : ComplexBall} {z : ℂ} (h : EnclosesC a z) (hr : a.rad.IsFin) (hh : a.hi.IsFin)
    (hi : a.ihi.IsFin) : excess a.hi.val a.lo.val + excess a.ihi.val a.ilo.val ≤
      2 ^ (-73 : ℤ) * a.rad.val + (a.rad.val - ‖z - ⟨a.hi.val + a.lo.val, a.ihi.val + a.ilo.val⟩‖) := by
  obtain ⟨-, d, s1, s2⟩ := h.words hr hh hi
  have e1 := excess_le_of_wide s1 (sub_nonneg.2 d)
  have e2 := excess_le_of_wide s2 (sub_nonneg.2 d)
  have : (2 : ℝ) ^ (-73 : ℤ) = 2 ^ (-74 : ℤ) + 2 ^ (-74 : ℤ) := by
    rw [← two_mul, ← zpow_one_add₀ two_ne_zero]; norm_num
  rw [this]
  generalize (2 : ℝ) ^ (-74 : ℤ) = p at *
  linarith

/-- The high word of a part with finite radius is finite, and then the low word is small; or it is not finite. -/
theorem EnclosesC.smallLow {a : ComplexBall} {z : ℂ} (h : EnclosesC a z) (hr : a.rad.IsFin) :
    SmallLow a.hi a.lo ∧ SmallLow a.ihi a.ilo := by
  obtain ⟨h1, l1, h2, l2, rad⟩ := a
  obtain ⟨r, hr', rfl⟩ := exists_finite_of_isFin hr
  obtain ⟨-, h0, dist, p1, p2⟩ := h
  have part : ∀ {h l : Float64Val} {d x : ℝ}, WidePart h l r d x → SmallLow h l := by
    intro h l d x p f
    obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin f
    rcases l with ⟨l, hl⟩ | _ | _ | _
    · exact ⟨trivial, wideSizeCond_lo_le_two_u p⟩
    all_goals exact p.elim
  exact ⟨part p1, part p2⟩
