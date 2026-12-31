import Audit.Common.Library
import Audit.Common.Float
import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# `defect/defect.py`

Page: `defect.md`. In Lean: `upper_decimal`, `midpoint_and_radius`, `_quadratic_factory`, `defect_bounds`.

Arb computations are sets of results: every ball that contains the exact values (`Assumptions.md`, section 8, L3).

`upper_decimal` and `midpoint_and_radius` are proved here directly.
-/

open NSOrbit NSOrbit.KitFloat Common
open scoped Classical

namespace defect.defect

/-! ### Library steps -/

/-- `float(a.upper())`, first part: the upper end of the ball, rounded upwards at the working precision of 300 bits. -/
def upper_end (a : Arb) : Prog ℝ :=
  Prog.any fun y => a.mid + a.rad ≤ y ∧ y ≤ a.mid + a.rad + (2 : ℝ) ^ (-299 : ℤ) * |a.mid + a.rad|

/-- `float` of an exact number `y` of FLINT (`Assumptions.md`, section 8, L3): the nearest double. Claimed only for a
finite result (a number that is too large gives infinity): relative error `2 u`, or `η` near 0, and the sign of a number
`≥ 0` is kept. -/
def float_of (y : ℝ) : Prog Float64Val :=
  Prog.any fun f => f.IsFin → |f.val - y| ≤ max (2 * u * |y|) etaMin ∧ (0 ≤ y → 0 ≤ f.val)

/-- `"%.17e" % v` (`Assumptions.md`, section 8, N7): the value of the written decimal. `none`: the text `inf` or
`nan`, which the readers refuse. -/
def format17e (v : Float64Val) : Prog (Option ℚ) :=
  Prog.any fun t => (v.IsFin → ∃ D : ℚ, t = some D ∧ |(D : ℝ) - v.val| ≤ 5 / 10 ^ 18 * |v.val|) ∧
    (¬ v.IsFin → t = none)

theorem float_of.exists_result (y : ℝ) : ∃ f, f ∈ float_of y := by
  obtain ⟨M⟩ := arith_exists
  refine ⟨lit M y, fun hf => ?_⟩
  have hv : (lit M y).val = M.rn y := roundRNVal_val M hf
  rw [hv]
  refine ⟨?_, fun h => rn_nonneg M h⟩
  have h1 := abs_rn_sub_le M y
  have hu : 0 ≤ u * |y| := mul_nonneg u_nonneg (abs_nonneg _)
  have h2 := le_max_left (2 * u * |y|) etaMin
  have h3 := le_max_right (2 * u * |y|) etaMin
  linarith

theorem format17e.exists_result (v : Float64Val) : ∃ t, t ∈ format17e v := by
  by_cases h : v.IsFin
  · obtain ⟨D, hD⟩ : ∃ D : ℚ, |(D : ℝ) - v.val| ≤ 5 / 10 ^ 18 * |v.val| := by
      by_cases h0 : v.val = 0
      · exact ⟨0, by simp [h0]⟩
      have hp : 0 < 5 / 10 ^ 18 * |v.val| := mul_pos (by norm_num) (abs_pos.2 h0)
      obtain ⟨D, h1, h2⟩ := exists_rat_btwn (show v.val - 5 / 10 ^ 18 * |v.val| < v.val + 5 / 10 ^ 18 * |v.val| by linarith)
      exact ⟨D, abs_le.2 ⟨by linarith, by linarith⟩⟩
    exact ⟨some D, fun _ => ⟨D, rfl, hD⟩, fun c => absurd h c⟩
  · exact ⟨none, fun c => absurd c h, fun _ => rfl⟩

/-! ### `upper_decimal` -/

/-- `upper_decimal`, lines 57-62. The result is the value of the written text; `none` for `inf` or `nan`. -/
noncomputable def upper_decimal (M : ArithModel) (a : Arb) : Prog (Option ℚ) := do
  Prog.require (¬ a.mid + a.rad < 0)
  if a.mid = 0 ∧ a.rad = 0 then pure (some 0)
  else
    let y ← upper_end a
    let f ← float_of y
    format17e (M.add_rn (M.mul_rn f (M.add_rn (lit M 1) (lit M (1 / 10 ^ 14)))) (lit M (1 / 10 ^ 300)))

theorem upper_decimal.exists_result (M : ArithModel) (a : Arb) (h : 0 ≤ a.mid + a.rad) :
    ∃ r, r ∈ upper_decimal M a := by
  refine Prog.exists_bind (Prog.exists_require (not_lt.2 h)) fun _ _ => ?_
  split_ifs
  · exact Prog.exists_pure _
  have hy : ∃ y, y ∈ upper_end a :=
    ⟨a.mid + a.rad, le_rfl, le_add_of_nonneg_right (mul_nonneg (zpow_nonneg zero_le_two _) (abs_nonneg _))⟩
  exact Prog.exists_bind hy fun y _ => Prog.exists_bind (float_of.exists_result y) fun f _ => format17e.exists_result _

private lemma tiny : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 10 ^ 301 := by
  rw [show (2 : ℝ) ^ (-1022 : ℤ) = 1 / 2 ^ 1022 by norm_num]
  refine one_div_le_one_div_of_le (by positivity) ?_
  calc (10 : ℝ) ^ 301 ≤ 10 ^ 303 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    _ = (10 ^ 3) ^ 101 := by rw [← pow_mul]
    _ ≤ (2 ^ 10) ^ 101 := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = 2 ^ 1010 := by rw [← pow_mul]
    _ ≤ 2 ^ 1022 := pow_le_pow_right₀ (by norm_num) (by norm_num)

private lemma le_big {x : ℝ} (h0 : 0 ≤ x) (h : x ≤ 2) : |x| ≤ omegaMax := by
  rw [abs_of_nonneg h0]; exact h.trans two_le_omegaMax

/-- The factor `1 + 1e-14` of the text is `1 + 90 u` up to a quarter of `u`. -/
private lemma factor_bounds (M : ArithModel) :
    (M.add_rn (lit M 1) (lit M (1 / 10 ^ 14))).IsFin →
      1 + 89 * u ≤ (M.add_rn (lit M 1) (lit M (1 / 10 ^ 14))).val ∧
      (M.add_rn (lit M 1) (lit M (1 / 10 ^ 14))).val ≤ 1 + 902 / 10 * u := by
  intro h
  obtain ⟨h1f, h1v⟩ := lit_val M (x := 1) (le_big zero_le_one (by norm_num))
  obtain ⟨hcf, hcv⟩ := lit_val M (x := 1 / 10 ^ 14) (le_big (by norm_num) (by norm_num))
  rw [add_rn_val M h, h1v, hcv, rn_one]
  have hn : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 10 ^ 14 :=
    tiny.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have c1 := rn_ge_of_normal M hn
  have c2 := rn_le_of_normal M hn
  set c := M.rn (1 / 10 ^ 14)
  have d1 : 90 * u ≤ c := le_trans (by unfold u; norm_num) c1
  have d2 : c ≤ 901 / 10 * u := le_trans c2 (by unfold u; norm_num)
  have hg : IsFloat64Unbounded (1 + 90 * u) := by
    have e : (1 : ℝ) + 90 * u = ((2 ^ 52 + 45 : ℤ) : ℝ) * (2 : ℝ) ^ (-52 : ℤ) := by unfold u; norm_num
    rw [e]; exact isFloat64Unbounded_dyadic (by norm_num) (by norm_num)
  have hn2 := M.rn_nearest (1 + c) _ hg
  have e : |1 + 90 * u - (1 + c)| = c - 90 * u := by
    rw [show 1 + 90 * u - (1 + c) = -(c - 90 * u) by ring, abs_neg, abs_of_nonneg (by linarith)]
  rw [e, abs_le] at hn2
  have := u_pos
  exact ⟨by linarith [hn2.1], by linarith [hn2.2]⟩

/-- `upper_decimal`. The call ends only if the ball is not certainly negative. A written number `D` is `≥ 0`, not below
the upper end `X` of the ball and so not below any number of it; it is 0 for the ball `{0}` and at least `0.9e-300` for
any other ball; and it is at most `(1 + 95 u) X + 1.1e-300`. `none` claims nothing. -/
theorem upper_decimal.contract (M : ArithModel) (a : Arb) (r : Option ℚ) (out : r ∈ upper_decimal M a) :
    0 ≤ a.mid + a.rad ∧
    ∀ D, r = some D →
      0 ≤ D ∧ a.mid + a.rad ≤ (D : ℝ) ∧ (∀ x, a.Contains x → x ≤ (D : ℝ)) ∧
      (a.mid = 0 ∧ a.rad = 0 → D = 0) ∧ (¬ (a.mid = 0 ∧ a.rad = 0) → 9 / 10 / 10 ^ 300 ≤ (D : ℝ)) ∧
      (D : ℝ) ≤ (1 + 95 * u) * (a.mid + a.rad) + 11 / 10 / 10 ^ 300 := by
  obtain ⟨_, htest, out⟩ := Prog.mem_bind.1 out
  have hX : 0 ≤ a.mid + a.rad := not_lt.1 htest
  refine ⟨hX, fun D hD => ?_⟩
  subst hD
  have main : 0 ≤ D ∧ a.mid + a.rad ≤ (D : ℝ) ∧ (a.mid = 0 ∧ a.rad = 0 → D = 0) ∧
      (¬ (a.mid = 0 ∧ a.rad = 0) → 9 / 10 / 10 ^ 300 ≤ (D : ℝ)) ∧
      (D : ℝ) ≤ (1 + 95 * u) * (a.mid + a.rad) + 11 / 10 / 10 ^ 300 := by
    split_ifs at out with h0
    · obtain rfl : D = 0 := Option.some.inj (Prog.mem_pure.1 out)
      refine ⟨le_rfl, by simp [h0.1, h0.2], fun _ => rfl, fun c => absurd h0 c, ?_⟩
      rw [h0.1, h0.2, add_zero, mul_zero, zero_add, Rat.cast_zero]; positivity
    obtain ⟨y, hy, out⟩ := Prog.mem_bind.1 out
    obtain ⟨f, hf, out⟩ := Prog.mem_bind.1 out
    set F := M.add_rn (lit M 1) (lit M (1 / 10 ^ 14)) with hFdef
    set c := lit M (1 / 10 ^ 300) with hcdef
    set p := M.mul_rn f F with hpdef
    set s := M.add_rn p c with hsdef
    have hs : s.IsFin := by
      by_contra h
      cases out.2 h
    obtain ⟨D', hD', herr⟩ := out.1 hs
    obtain rfl : D = D' := Option.some.inj hD'
    obtain ⟨hp, hc⟩ := add_rn_isFin_args M hs
    obtain ⟨hff, hF⟩ := mul_rn_isFin_args M hp
    obtain ⟨F1, F2⟩ := factor_bounds M hF
    rw [← hFdef] at F1 F2
    have hcn : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 10 ^ 300 :=
      tiny.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    have hcv : c.val = M.rn (1 / 10 ^ 300) :=
      (lit_val M (le_big (by positivity)
        (((div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))).trans (by norm_num)))).2
    have c1 : (1 - u) * (1 / 10 ^ 300) ≤ c.val := hcv ▸ rn_ge_of_normal M hcn
    have c2 : c.val ≤ (1 + u) * (1 / 10 ^ 300) := hcv ▸ rn_le_of_normal M hcn
    have c0 : 0 ≤ c.val := hcv ▸ rn_nonneg M (by positivity)
    set X := a.mid + a.rad with hXdef
    have hyX : X ≤ y := hy.1
    have hy0 : 0 ≤ y := hX.trans hyX
    have hyu : y ≤ (1 + u / 100) * X := by
      have h2 := hy.2
      rw [abs_of_nonneg hX] at h2
      have h4 : (2 : ℝ) ^ (-299 : ℤ) ≤ u / 100 :=
        (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-299 : ℤ) ≤ -60)).trans
          (by unfold u; norm_num)
      have h3 : (2 : ℝ) ^ (-299 : ℤ) * X ≤ u / 100 * X := mul_le_mul_of_nonneg_right h4 hX
      linarith
    obtain ⟨ferr, fsign⟩ := hf hff
    have f0 : 0 ≤ f.val := fsign hy0
    rw [abs_of_nonneg hy0] at ferr
    have hu := u_pos
    have hu' := u_le
    have F0 : 0 ≤ F.val := le_trans (by linarith) F1
    have fF0 : 0 ≤ f.val * F.val := mul_nonneg f0 F0
    have pv : p.val = M.rn (f.val * F.val) := mul_rn_val M hp
    have p0 : 0 ≤ p.val := pv ▸ rn_nonneg M fF0
    have sv : s.val = M.rn (p.val + c.val) := add_rn_val M hs
    have s0 : 0 ≤ s.val := sv ▸ rn_nonneg M (add_nonneg p0 c0)
    have sc : c.val ≤ s.val := by
      rw [sv]
      exact le_rn_of_le M (isFloat64Unbounded_val hc) (le_add_of_nonneg_left p0)
    have sge : (1 - u) * (p.val + c.val) ≤ s.val :=
      sv ▸ rn_add_ge M (isFloat64Unbounded_val hp) (isFloat64Unbounded_val hc) (add_nonneg p0 c0)
    have sle : s.val ≤ (1 + u) * (p.val + c.val) :=
      sv ▸ rn_add_le M (isFloat64Unbounded_val hp) (isFloat64Unbounded_val hc) (add_nonneg p0 c0)
    rw [abs_of_nonneg s0] at herr
    obtain ⟨e1, e2⟩ := abs_le.1 herr
    have Dlow : (1 - 5 / 10 ^ 18) * s.val ≤ (D : ℝ) := by linarith
    have Dc : 9 / 10 / 10 ^ 300 ≤ (D : ℝ) := by
      refine le_trans ?_ Dlow
      have h1 : (1 - u) * (1 / 10 ^ 300) ≤ s.val := c1.trans sc
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by norm_num))
      have k : (9 : ℝ) / 10 ≤ (1 - 5 / 10 ^ 18) * (1 - u) := by unfold u; norm_num
      rw [← mul_assoc, div_eq_mul_one_div (9 / 10 : ℝ)]
      exact mul_le_mul_of_nonneg_right k (by positivity)
    have D0 : 0 ≤ D := by exact_mod_cast le_trans (by positivity : (0 : ℝ) ≤ 9 / 10 / 10 ^ 300) Dc
    refine ⟨D0, ?_, fun h => absurd h h0, fun _ => Dc, ?_⟩
    · by_cases hbig : (2 : ℝ) ^ (-1022 : ℤ) ≤ X
      · have hyn : (2 : ℝ) ^ (-1022 : ℤ) ≤ y := hbig.trans hyX
        have hm : max (2 * u * y) etaMin = 2 * u * y := by
          refine max_eq_left ?_
          have h1 : etaMin = 2 * u * (2 : ℝ) ^ (-1022 : ℤ) := by
            have h2 : (2 : ℝ) * (2 : ℝ) ^ (-53 : ℤ) = (2 : ℝ) ^ (-52 : ℤ) := by norm_num
            unfold etaMin u
            rw [h2, ← zpow_add₀ (two_ne_zero' ℝ)]
            rfl
          rw [h1]; exact mul_le_mul_of_nonneg_left hyn (by linarith)
        rw [hm] at ferr
        have fl : (1 - 2 * u) * y ≤ f.val := by linarith [(abs_le.1 ferr).1]
        have fFl : (1 - 2 * u) * (1 + 89 * u) * y ≤ f.val * F.val := by
          have := mul_le_mul fl F1 (by linarith) f0
          linarith
        have k1 : (1 : ℝ) ≤ (1 - 2 * u) * (1 + 89 * u) := by unfold u; norm_num
        have fFn : (2 : ℝ) ^ (-1022 : ℤ) ≤ f.val * F.val :=
          le_trans hyn (le_trans (le_mul_of_one_le_left hy0 k1) fFl)
        have pl : (1 - u) * (f.val * F.val) ≤ p.val := pv ▸ rn_ge_of_normal M fFn
        have k2 : (1 : ℝ) ≤ (1 - 5 / 10 ^ 18) * (1 - u) * (1 - u) * ((1 - 2 * u) * (1 + 89 * u)) := by
          unfold u; norm_num
        have s1 : (1 - u) * ((1 - u) * ((1 - 2 * u) * (1 + 89 * u) * y)) ≤ s.val := by
          refine le_trans ?_ sge
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          exact le_trans (mul_le_mul_of_nonneg_left fFl (by linarith)) (le_trans pl (le_add_of_nonneg_right c0))
        calc X ≤ y := hyX
          _ ≤ (1 - 5 / 10 ^ 18) * (1 - u) * (1 - u) * ((1 - 2 * u) * (1 + 89 * u)) * y :=
            le_mul_of_one_le_left hy0 k2
          _ = (1 - 5 / 10 ^ 18) * ((1 - u) * ((1 - u) * ((1 - 2 * u) * (1 + 89 * u) * y))) := by ring
          _ ≤ (1 - 5 / 10 ^ 18) * s.val := mul_le_mul_of_nonneg_left s1 (by norm_num)
          _ ≤ (D : ℝ) := Dlow
      · have h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 9 / 10 / 10 ^ 300 := tiny.trans (by
          rw [pow_succ (10 : ℝ) 300]
          have a0 : (0 : ℝ) < 10 ^ 300 := by positivity
          generalize (10 : ℝ) ^ 300 = a at a0 ⊢
          rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
          linarith)
        linarith [not_le.1 hbig]
    · have eta : etaMin ≤ 1 / 10 ^ 301 / 10 ^ 10 := by
        rw [etaMin_eq, show (2 : ℝ) ^ (-1074 : ℤ) = (2 : ℝ) ^ (-1022 : ℤ) * (2 : ℝ) ^ (-52 : ℤ) by
          rw [← zpow_add₀ two_ne_zero]; norm_num, div_eq_mul_one_div (1 / (10 : ℝ) ^ 301)]
        exact mul_le_mul tiny (by norm_num) (by positivity) (by positivity)
      have eta0 := etaMin_nonneg
      have fu : f.val ≤ (1 + 2 * u) * y + etaMin := by
        have h1 : max (2 * u * y) etaMin ≤ 2 * u * y + etaMin :=
          max_le_add_of_nonneg (mul_nonneg (by linarith) hy0) eta0
        linarith [(abs_le.1 ferr).2]
      have pu : p.val ≤ (1 + u) * (((1 + 2 * u) * y + etaMin) * (1 + 902 / 10 * u)) + etaMin / 2 := by
        rw [pv]
        refine (rn_le M fF0).trans ?_
        have := mul_le_mul fu F2 F0 (add_nonneg (mul_nonneg (by linarith) hy0) eta0)
        have := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ 1 + u by linarith)
        linarith
      have Dup : (D : ℝ) ≤ (1 + 5 / 10 ^ 18) * s.val := by linarith
      have su : s.val ≤ (1 + u) * (((1 + u) * (((1 + 2 * u) * ((1 + u / 100) * X) + etaMin) * (1 + 902 / 10 * u))
          + etaMin / 2) + (1 + u) * (1 / 10 ^ 300)) := by
        refine sle.trans (mul_le_mul_of_nonneg_left (add_le_add (pu.trans ?_) c2) (by linarith))
        gcongr
      refine Dup.trans ((mul_le_mul_of_nonneg_left su (by norm_num)).trans ?_)
      have k1 : (1 + 5 / 10 ^ 18) * (1 + u) * (1 + u) * (1 + 902 / 10 * u) * (1 + 2 * u) * (1 + u / 100) ≤ 1 + 95 * u := by
        unfold u; norm_num
      have k2 : (1 + 5 / 10 ^ 18) * (1 + u) *
          ((1 + u) * (etaMin * (1 + 902 / 10 * u)) + etaMin / 2 + (1 + u) * (1 / 10 ^ 300)) ≤ 11 / 10 / 10 ^ 300 := by
        have h1 : etaMin ≤ 1 / 10 ^ 300 / 10 ^ 11 := eta.trans (le_of_eq (by
          rw [show (10 : ℝ) ^ 301 = 10 ^ 300 * 10 by rw [pow_succ], show (10 : ℝ) ^ 11 = 10 * 10 ^ 10 by
            rw [pow_succ']]
          field_simp))
        have h2 : (1 + 5 / 10 ^ 18) * (1 + u) *
            ((1 + u) * (1 / 10 ^ 11 * (1 + 902 / 10 * u)) + 1 / 10 ^ 11 / 2 + (1 + u)) ≤ 11 / 10 := by
          unfold u; norm_num
        set t : ℝ := 1 / 10 ^ 300 with ht
        have t0 : 0 ≤ t := by rw [ht]; positivity
        have e : (11 : ℝ) / 10 / 10 ^ 300 = 11 / 10 * t := by rw [ht]; ring
        rw [e]
        refine le_trans (mul_le_mul_of_nonneg_left (show
          (1 + u) * (etaMin * (1 + 902 / 10 * u)) + etaMin / 2 + (1 + u) * t ≤
            ((1 + u) * (1 / 10 ^ 11 * (1 + 902 / 10 * u)) + 1 / 10 ^ 11 / 2 + (1 + u)) * t from ?_)
          (mul_nonneg (by norm_num) (by linarith))) ?_
        · have h3 : etaMin ≤ 1 / 10 ^ 11 * t := h1.trans (le_of_eq (by ring))
          have h4 : (1 + u) * (etaMin * (1 + 902 / 10 * u)) ≤
              (1 + u) * (1 / 10 ^ 11 * t * (1 + 902 / 10 * u)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 (by linarith)) (by linarith)
          linarith
        · rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right h2 t0
      have := mul_le_mul_of_nonneg_right k1 hX
      linarith
  obtain ⟨m1, m2, m3, m4, m5⟩ := main
  exact ⟨m1, m2, fun x hx => (Arb.Contains.le_upper hx).trans m2, m3, m4, m5⟩

/-! ### `midpoint_and_radius` -/

/-- `midpoint_and_radius`, lines 65-68. `m` is the decimal written with 30 digits: nothing is assumed about it. `w` is
the Arb ball `extra + |value - arb(m)|`. -/
noncomputable def midpoint_and_radius (M : ArithModel) (value extra : Arb) : Prog (ℚ × Option ℚ) := do
  let m ← (Prog.any fun _ => True : Prog ℚ)
  let w ← (Prog.any fun w : Arb => ∀ y e, value.Contains y → extra.Contains e → w.Contains (e + |y - m|) : Prog Arb)
  let D ← upper_decimal M w
  pure (m, D)

theorem midpoint_and_radius.exists_result (M : ArithModel) (value extra : Arb) (h : 0 ≤ extra.mid + extra.rad) :
    ∃ r, r ∈ midpoint_and_radius M value extra := by
  have hv := value.rad_nonneg
  have he := extra.rad_nonneg
  let w : Arb := ⟨extra.mid + |value.mid - (0 : ℚ)|, extra.rad + value.rad, add_nonneg he hv⟩
  have hw : ∀ y e, value.Contains y → extra.Contains e → w.Contains (e + |y - (0 : ℚ)|) := by
    intro y e hy hee
    change |e + |y - (0 : ℚ)| - (extra.mid + |value.mid - (0 : ℚ)|)| ≤ extra.rad + value.rad
    have h1 : |(|y - (0 : ℚ)| - |value.mid - (0 : ℚ)|)| ≤ value.rad := by
      refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
      rw [sub_sub_sub_cancel_right]; exact hy
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add hee h1)
  have h0 : 0 ≤ w.mid + w.rad := by
    have := abs_nonneg (value.mid - (0 : ℚ))
    change 0 ≤ extra.mid + |value.mid - (0 : ℚ)| + (extra.rad + value.rad)
    linarith
  obtain ⟨D, hD⟩ := upper_decimal.exists_result M w h0
  exact ⟨(0, D), 0, trivial, w, hw, D, hD, rfl⟩

/-- `midpoint_and_radius`. `value` contains `y`, `extra` contains `e`, and `|x - y| ≤ e` (so `e ≥ 0`): then
`|x - m| ≤ D` for the written numbers `m` and `D`. -/
theorem midpoint_and_radius.contract (M : ArithModel) (value extra : Arb) (m D : ℚ)
    (out : (m, some D) ∈ midpoint_and_radius M value extra) :
    ∀ x y e : ℝ, value.Contains y → extra.Contains e → |x - y| ≤ e → |x - (m : ℝ)| ≤ (D : ℝ) := by
  obtain ⟨m', -, w, hw, D', hD, out⟩ := out
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Prog.mem_pure.1 out)
  intro x y e hy he hxy
  have h1 := ((upper_decimal.contract M w _ hD).2 D rfl).2.2.1 _ (hw y e hy he)
  have h2 := abs_sub_le x y (m : ℝ)
  linarith

/-- The assumptions of `midpoint_and_radius.contract` can hold. -/
example : ∃ (value extra : Arb) (x y e : ℝ), value.Contains y ∧ extra.Contains e ∧ |x - y| ≤ e :=
  ⟨⟨0, 0, le_rfl⟩, ⟨0, 0, le_rfl⟩, 0, 0, 0, by simp [Arb.Contains], by simp [Arb.Contains], by simp⟩

/-! ### `_quadratic_factory` -/

/-- Lines 102-105: the sum of the matrices of the rings, one rounding for each ring. -/
noncomputable def ring_total {ι : Type} {k : ℕ} (M : ArithModel) (B : ι → Fin k → Fin k → Float64Val)
    (zone : List ι) (i l : Fin k) : Float64Val :=
  (zone.map fun n => B n i l).foldl M.add_rn float64Zero

/-- Line 106: `total * (1 + 1e-8) + 1e-280`. -/
noncomputable def padded (M : ArithModel) (S : Float64Val) : Float64Val :=
  M.add_rn (M.mul_rn S (M.add_rn (lit M 1) (lit M (1 / 10 ^ 8)))) (lit M (1 / 10 ^ 280))

/-- `_quadratic_factory` and its `quadratic(i, l, zone)`, lines 93-110. `by_ring n = none`: no matrix on ring `n`.
`none` as result: the Arb value is not finite (a sum overflowed). The cache of the matrices is not modelled: the sum is
the same each time. -/
noncomputable def _quadratic_factory {ι : Type} {k : ℕ} (M : ArithModel)
    (by_ring : ι → Option (Fin k → Fin k → Float64Val)) (four_pi : Arb) (i l : Fin k) (zone : List ι) :
    Prog (Option Arb) := do
  Prog.require (∀ n ∈ zone, (by_ring n).isSome)
  let B : ι → Fin k → Fin k → Float64Val := fun n => (by_ring n).getD fun _ _ => float64Zero
  let P : Fin k → Fin k → Float64Val := fun i l => padded M (ring_total M B zone i l)
  if (P i l).IsFin ∧ (i < l → (P l i).IsFin) then
    let q ← (Prog.any fun q : Arb => ∀ c, four_pi.Contains c →
      q.Contains (Real.sqrt (c * (P i l).val) + if i < l then Real.sqrt (c * (P l i).val) else 0) : Prog Arb)
    pure (some q)
  else pure none

theorem _quadratic_factory.exists_result {ι : Type} {k : ℕ} (M : ArithModel)
    (by_ring : ι → Option (Fin k → Fin k → Float64Val)) (four_pi : Arb) (i l : Fin k) (zone : List ι)
    (h : ∀ n ∈ zone, (by_ring n).isSome) : ∃ r, r ∈ _quadratic_factory M by_ring four_pi i l zone := by
  refine Prog.exists_bind (Prog.exists_require h) fun _ _ => ?_
  dsimp only
  by_cases fin : (padded M (ring_total M (fun n => (by_ring n).getD fun _ _ => float64Zero) zone i l)).IsFin ∧
      (i < l → (padded M (ring_total M (fun n => (by_ring n).getD fun _ _ => float64Zero) zone l i)).IsFin)
  swap
  · rw [if_neg fin]; exact Prog.exists_pure _
  · rw [if_pos fin]
    refine Prog.exists_bind ?_ fun _ _ => Prog.exists_pure _
    have key : ∀ (c d x : ℝ), |c - four_pi.mid| ≤ four_pi.rad →
        |Real.sqrt (c * x) - 0| ≤ Real.sqrt ((|four_pi.mid| + four_pi.rad) * |x|) := by
      intro c d x hc
      rw [sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)]
      refine Real.sqrt_le_sqrt ((le_abs_self _).trans ?_)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have := abs_sub_abs_le_abs_sub c four_pi.mid
      linarith
    set P := padded M (ring_total M (fun n => (by_ring n).getD fun _ _ => float64Zero) zone i l)
    set Q := padded M (ring_total M (fun n => (by_ring n).getD fun _ _ => float64Zero) zone l i)
    refine ⟨⟨0, Real.sqrt ((|four_pi.mid| + four_pi.rad) * |P.val|) + Real.sqrt ((|four_pi.mid| + four_pi.rad) * |Q.val|),
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)⟩, fun c hc => ?_⟩
    refine (show |_ - (0 : ℝ)| ≤ _ from ?_)
    rw [sub_zero]
    refine (abs_add_le _ _).trans (add_le_add (by simpa using key c 0 P.val hc) ?_)
    split_ifs
    · simpa using key c 0 Q.val hc
    · rw [abs_zero]; exact Real.sqrt_nonneg _

/-- One entry: a finite padded sum is not below the sum of the exact numbers. -/
private lemma padded_ge {ι : Type} (M : ArithModel) (f : ι → Float64Val) (I : ι → ℝ) (zone : List ι)
    (few : zone.length < 400000) (nonneg : ∀ n ∈ zone, (f n).IsFin ∧ 0 ≤ (f n).val)
    (covers : ∀ n ∈ zone, (1 - 7 * 10 ^ 7 * u) * I n - 1 / 10 ^ 290 ≤ (f n).val)
    (fin : (padded M ((zone.map f).foldl M.add_rn float64Zero)).IsFin) :
    (zone.map I).sum ≤ (padded M ((zone.map f).foldl M.add_rn float64Zero)).val := by
  set S := (zone.map f).foldl M.add_rn float64Zero with hSdef
  set F := M.add_rn (lit M 1) (lit M (1 / 10 ^ 8)) with hFdef
  set c := lit M (1 / 10 ^ 280) with hcdef
  unfold padded at fin ⊢
  rw [← hFdef, ← hcdef] at fin ⊢
  set p := M.mul_rn S F with hpdef
  obtain ⟨hp, hc⟩ := add_rn_isFin_args M fin
  obtain ⟨hS, hF⟩ := mul_rn_isFin_args M hp
  have hu := u_pos
  have hu' := u_le
  have terms : ∀ x ∈ zone.map f, x.IsFin ∧ 0 ≤ x.val := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hx
    exact nonneg n hn
  have bounds := (foldl_add_rn_bounds M (zone.map f) id float64Zero hS
    (by rw [val_float64Zero]) fun x hx => (terms x hx).2).1
  simp only [id] at bounds
  rw [val_float64Zero, zero_add, List.length_map, ← hSdef] at bounds
  have Sv : (1 - 400000 * u) * ((zone.map f).map Float64Val.val).sum ≤ S.val := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ ?_) bounds
    · have h1 := bernoulli_one_sub_u zone.length
      have h2 : (zone.length : ℝ) * u ≤ 400000 * u :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast few.le) hu.le
      linarith
    · refine List.sum_nonneg fun x hx => ?_
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      exact (terms a ha).2
  have S0 : 0 ≤ S.val := by
    refine le_trans (mul_nonneg (one_sub_u_pow_nonneg _) ?_) bounds
    refine List.sum_nonneg fun x hx => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact (terms a ha).2
  have Iv : (1 - 7 * 10 ^ 7 * u) * (zone.map I).sum - zone.length * (1 / 10 ^ 290) ≤
      ((zone.map f).map Float64Val.val).sum := by
    clear bounds Sv few hSdef S0 hS fin hp terms hpdef p S
    induction zone with
    | nil => simp
    | cons a t ih =>
      have h1 := covers a List.mem_cons_self
      have h2 := ih (fun n hn => nonneg n (List.mem_cons_of_mem _ hn)) (fun n hn => covers n (List.mem_cons_of_mem _ hn))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith
  have big : ∀ {x : ℝ}, (1 : ℝ) / 10 ^ 300 ≤ x → (2 : ℝ) ^ (-1022 : ℤ) ≤ x := fun h =>
    le_trans (tiny.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))) h
  obtain ⟨h1f, h1v⟩ := lit_val M (x := 1) (le_big zero_le_one (by norm_num))
  obtain ⟨h8f, h8v⟩ := lit_val M (x := 1 / 10 ^ 8) (le_big (by norm_num) (by norm_num))
  have c8 : (1 - u) * (1 / 10 ^ 8) ≤ (lit M (1 / 10 ^ 8)).val :=
    h8v ▸ rn_ge_of_normal M (big (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))))
  have c80 : 0 ≤ (lit M (1 / 10 ^ 8)).val := h8v ▸ rn_nonneg M (by norm_num)
  have Fv : (1 - u) * (1 + (1 - u) * (1 / 10 ^ 8)) ≤ F.val := by
    have h1 : F.val = M.rn (1 + (lit M (1 / 10 ^ 8)).val) := by
      rw [hFdef, add_rn_val M hF, h1v, rn_one]
    have h2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 + (lit M (1 / 10 ^ 8)).val :=
      big (le_trans ((div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))) (le_add_of_nonneg_right c80))
    rw [h1]
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) (rn_ge_of_normal M h2)
  have F0 : 0 ≤ F.val := le_trans (by unfold u; norm_num) Fv
  have cv : c.val = M.rn (1 / 10 ^ 280) :=
    (lit_val M (le_big (by positivity)
      (((div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))).trans (by norm_num)))).2
  have c1 : (1 - u) * (1 / 10 ^ 280) ≤ c.val :=
    cv ▸ rn_ge_of_normal M (big (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))))
  have c0 : 0 ≤ c.val := cv ▸ rn_nonneg M (by positivity)
  have pv : p.val = M.rn (S.val * F.val) := mul_rn_val M hp
  have SF0 : 0 ≤ S.val * F.val := mul_nonneg S0 F0
  have p0 : 0 ≤ p.val := pv ▸ rn_nonneg M SF0
  have pl : (1 - u) * (S.val * F.val) - etaMin / 2 ≤ p.val := pv ▸ rn_ge M SF0
  have rl : (1 - u) * (p.val + c.val) ≤ (M.add_rn p c).val := by
    rw [add_rn_val M fin]
    exact rn_add_ge M (isFloat64Unbounded_val hp) (isFloat64Unbounded_val hc) (add_nonneg p0 c0)
  refine le_trans ?_ rl
  set T := (zone.map I).sum
  set V := ((zone.map f).map Float64Val.val).sum
  set e : ℝ := 1 / 10 ^ 290 with he
  have e0 : 0 ≤ e := by rw [he]; positivity
  have c280 : (1 : ℝ) / 10 ^ 280 = 10 ^ 10 * e := by
    rw [he, show (10 : ℝ) ^ 290 = 10 ^ 280 * 10 ^ 10 by rw [← pow_add]]
    field_simp
  have len : (zone.length : ℝ) * e ≤ 400000 * e := mul_le_mul_of_nonneg_right (by exact_mod_cast few.le) e0
  have eta : etaMin ≤ e := by
    rw [etaMin_eq, show (2 : ℝ) ^ (-1074 : ℤ) = (2 : ℝ) ^ (-1022 : ℤ) * (2 : ℝ) ^ (-52 : ℤ) by
      rw [← zpow_add₀ two_ne_zero]; norm_num]
    refine le_trans (mul_le_mul tiny (by norm_num : (2 : ℝ) ^ (-52 : ℤ) ≤ 1) (by positivity) (by positivity)) ?_
    rw [mul_one, he]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  set g : ℝ := (1 - u) * (1 - u) * ((1 - u) * (1 + (1 - u) * (1 / 10 ^ 8))) * (1 - 400000 * u) with hg
  have g1 : 1 ≤ g * (1 - 7 * 10 ^ 7 * u) := by rw [hg]; unfold u; norm_num
  have g2 : g ≤ 2 := by rw [hg]; unfold u; norm_num
  have g0 : 0 ≤ g := by rw [hg]; unfold u; norm_num
  by_cases hT : T ≤ 0
  · have : 0 ≤ (1 - u) * (p.val + c.val) := mul_nonneg (by linarith) (add_nonneg p0 c0)
    linarith
  have main : g * V ≤ (1 - u) * ((1 - u) * (S.val * F.val)) := by
    have h1 : (1 - 400000 * u) * V * ((1 - u) * (1 + (1 - u) * (1 / 10 ^ 8))) ≤ S.val * F.val :=
      mul_le_mul Sv Fv (by unfold u; norm_num) S0
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (show (0 : ℝ) ≤ 1 - u by linarith) (show (0 : ℝ) ≤ 1 - u by linarith))
    rw [hg]; linarith
  have h3 : g * ((1 - 7 * 10 ^ 7 * u) * T - zone.length * e) ≤ g * V := mul_le_mul_of_nonneg_left Iv g0
  have h4 : T ≤ g * (1 - 7 * 10 ^ 7 * u) * T := le_mul_of_one_le_left (not_le.1 hT).le g1
  have h5 : g * (zone.length * e) ≤ 2 * (400000 * e) :=
    mul_le_mul g2 len (mul_nonneg (Nat.cast_nonneg _) e0) (by norm_num)
  have k1 : (1 - u) * ((1 - u) * (S.val * F.val) - etaMin / 2 + (1 - u) * (1 / 10 ^ 280)) ≤
      (1 - u) * (p.val + c.val) :=
    mul_le_mul_of_nonneg_left (add_le_add pl c1) (by linarith)
  have k2 : (1 - u) * (etaMin / 2) ≤ e := by
    have := mul_le_mul_of_nonneg_right (show 1 - u ≤ 1 by linarith) (show 0 ≤ etaMin / 2 by linarith [etaMin_nonneg])
    linarith [etaMin_nonneg]
  have k3 : 10 ^ 9 * e ≤ (1 - u) * (1 - u) * (1 / 10 ^ 280) := by
    rw [c280]
    refine le_trans (mul_le_mul_of_nonneg_right (show (10 : ℝ) ^ 9 ≤ (1 - u) * (1 - u) * 10 ^ 10 by
      unfold u; norm_num) e0) (le_of_eq (by ring))
  linarith

/-- The bound of line 110 before the root: `sqrt(4 π ΣI_il)`, plus `sqrt(4 π ΣI_li)` for `i < l`. -/
noncomputable def quadratic_bound {ι : Type} {k : ℕ} (I : ι → Fin k → Fin k → ℝ) (zone : List ι) (i l : Fin k) : ℝ :=
  Real.sqrt (4 * Real.pi * (zone.map fun n => I n i l).sum) +
    if i < l then Real.sqrt (4 * Real.pi * (zone.map fun n => I n l i).sum) else 0

/-- `_quadratic_factory`. `I n i l` is the exact number `I_n[i,l] = (1/4π) ∫∫_{ring n} |ω_i|² |W_l|²` for one fixed `κ`,
`zone` the list of rings. `matrices`: the entries of pass Q are finite and `≥ 0` (test `orbit/box.py:1179`). `covers`:
`B_n ≥ (1 - 7e7 u) I_n - 1e-290` (`merge`, conclusion 2, from `_sweep_part`). `few`: data checks of the page. `four_pi`
contains `4π` (lines 138, 186).

A finite result `q` has an upper end not below `sqrt(4π ΣI_il) + [i<l] sqrt(4π ΣI_li)` (the callers use `i ≤ l`; for
`i > l` the field below is `ω_i × W_l` alone). So for any normed space of
fields on the zone and fields `c i l` (that is `ω_i × W_l`) with `‖c i l‖² ≤ 4π ΣI_il`, the field `A_il` has a norm
not above that upper end (Minkowski). -/
theorem _quadratic_factory.contract {ι : Type} {k : ℕ} (M : ArithModel)
    (by_ring : ι → Option (Fin k → Fin k → Float64Val)) (four_pi : Arb) (fp : four_pi.Contains (4 * Real.pi))
    (I : ι → Fin k → Fin k → ℝ) (zone : List ι) (few : zone.length < 400000)
    (matrices : ∀ n ∈ zone, ∀ B, by_ring n = some B → ∀ i l, (B i l).IsFin ∧ 0 ≤ (B i l).val)
    (covers : ∀ n ∈ zone, ∀ B, by_ring n = some B → ∀ i l,
      (1 - 7 * 10 ^ 7 * u) * I n i l - 1 / 10 ^ 290 ≤ (B i l).val)
    (i l : Fin k) (r : Option Arb) (out : r ∈ _quadratic_factory M by_ring four_pi i l zone) :
    ∀ q, r = some q →
      quadratic_bound I zone i l ≤ q.mid + q.rad ∧
      ∀ (E : Type) [SeminormedAddCommGroup E] (c : Fin k → Fin k → E),
        (∀ a b, ‖c a b‖ ≤ Real.sqrt (4 * Real.pi * (zone.map fun n => I n a b).sum)) →
        ‖if i < l then c i l + c l i else c i l‖ ≤ q.mid + q.rad := by
  obtain ⟨_, rings, out⟩ := Prog.mem_bind.1 out
  intro q hq
  subst hq
  set B : ι → Fin k → Fin k → Float64Val := fun n => (by_ring n).getD fun _ _ => float64Zero with hB
  have some_B : ∀ n ∈ zone, by_ring n = some (B n) := by
    intro n hn
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (rings n hn)
    change by_ring n = some ((by_ring n).getD _)
    rw [hb]; rfl
  dsimp only at out
  by_cases fin : (padded M (ring_total M B zone i l)).IsFin ∧ (i < l → (padded M (ring_total M B zone l i)).IsFin)
  swap
  · rw [if_neg fin] at out
    cases Prog.mem_pure.1 out
  rw [if_pos fin] at out
  obtain ⟨q', hq', out⟩ := Prog.mem_bind.1 out
  obtain rfl : q = q' := Option.some.inj (Prog.mem_pure.1 out)
  have entry : ∀ a b : Fin k, (padded M (ring_total M B zone a b)).IsFin →
      (zone.map fun n => I n a b).sum ≤ (padded M (ring_total M B zone a b)).val := fun a b h =>
    padded_ge M (fun n => B n a b) (fun n => I n a b) zone few
      (fun n hn => matrices n hn _ (some_B n hn) a b) (fun n hn => covers n hn _ (some_B n hn) a b) h
  have pi0 : 0 ≤ 4 * Real.pi := mul_nonneg (by norm_num) Real.pi_pos.le
  have root : ∀ a b : Fin k, (padded M (ring_total M B zone a b)).IsFin →
      Real.sqrt (4 * Real.pi * (zone.map fun n => I n a b).sum) ≤
        Real.sqrt (4 * Real.pi * (padded M (ring_total M B zone a b)).val) := fun a b h =>
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (entry a b h) pi0)
  have bound : quadratic_bound I zone i l ≤ q.mid + q.rad := by
    refine le_trans ?_ (Arb.Contains.le_upper (hq' _ fp))
    refine add_le_add (root i l fin.1) ?_
    split_ifs with h
    · exact root l i (fin.2 h)
    · exact le_rfl
  refine ⟨bound, fun E _ c hc => le_trans ?_ bound⟩
  unfold quadratic_bound
  split_ifs
  · exact (norm_add_le _ _).trans (add_le_add (hc i l) (hc l i))
  · simpa using hc i l

/-- The assumptions of `_quadratic_factory.contract` can hold: one ring, all numbers 0. -/
example : ∃ (by_ring : Fin 1 → Option (Fin 1 → Fin 1 → Float64Val)) (four_pi : Arb) (I : Fin 1 → Fin 1 → Fin 1 → ℝ)
    (zone : List (Fin 1)), four_pi.Contains (4 * Real.pi) ∧ zone.length < 400000 ∧
    (∀ n ∈ zone, ∀ B, by_ring n = some B → ∀ i l, (B i l).IsFin ∧ 0 ≤ (B i l).val) ∧
    ∀ n ∈ zone, ∀ B, by_ring n = some B → ∀ i l, (1 - 7 * 10 ^ 7 * u) * I n i l - 1 / 10 ^ 290 ≤ (B i l).val := by
  refine ⟨fun _ => some fun _ _ => float64Zero, ⟨4 * Real.pi, 0, le_rfl⟩, fun _ _ _ => 0, [0],
    by simp [Arb.Contains], by simp, fun _ _ B h i l => ?_, fun _ _ B h i l => ?_⟩
  · obtain rfl := Option.some.inj h
    exact ⟨isFin_float64Zero, by rw [val_float64Zero]⟩
  · obtain rfl := Option.some.inj h
    rw [val_float64Zero, mul_zero, zero_sub]
    exact neg_nonpos.2 (by positivity)

/-! ### `defect_bounds` -/

/-- What `defect_bounds` reads, as exact numbers. `ρ` numbers the rings, `k` the tangents. The sums `s…` are the numbers
`M + R` that `zone_norm` (`orbit/box.py`) adds over the rings of a zone; `gram n i l = (M, R)` is the Gram matrix of ring
`n`, `(0, 0)` if it has none; `by_ring` are the matrices of pass Q.

`kappa_orders` are the lengths `a` of the orders `(-1)*a` of pass C, `0` and `1` among them; `tangent_orders` are the
pairs `(a, i)` of the orders `(-1)*a + (i,)` of pass T. `higher` takes only the orders of length above 1: `1 < a`, and
`0 < a` in pass T (lines 154-156). -/
structure DefectData (k : ℕ) (ρ : Type) where
  radius : Fin k → ℚ
  d_beta : Fin k → ℚ
  kappa_run : ℚ
  inner : Finset ρ
  far : Finset ρ
  inside_pi : Finset ρ
  kappa_orders : Finset ℕ
  tangent_orders : Finset (ℕ × Fin k)
  sC0 : ρ → ℚ
  sC : ℕ → ρ → ℚ
  sT0 : Fin k → ρ → ℚ
  sT : ℕ × Fin k → ρ → ℚ
  gram : ρ → Fin k → Fin k → ℚ × ℚ
  by_ring : ρ → Option (Fin k → Fin k → Float64Val)
  four_pi : Arb

/-- The dictionary that `defect_bounds` returns; `terms` are the four groups. -/
structure Bounds (k : ℕ) where
  x_star : Option ℚ
  x_centre : Option ℚ
  x_inner : Option ℚ
  x_far : Option ℚ
  x_star_pi : Option ℚ
  x_star_box : Option ℚ
  x_star_box_pi : Option ℚ
  terms_all : Fin 4 → Option ℚ
  terms_pi : Fin 4 → Option ℚ
  kappa_bound : Option ℚ
  F_tangent : Fin k → Option ℚ

variable {k : ℕ} {ρ : Type} [Fintype ρ]

/-- `K_exact`, line 117. -/
def K_exact (D : DefectData k ρ) : ℚ := ∑ i, |D.d_beta i| * D.radius i

/-- `norm_from_square` (`orbit/torus.py`) of the sum over a zone: the exact value of the Arb expression. -/
noncomputable def norm_value (s : ρ → ℚ) (Z : Finset ρ) : ℝ :=
  Real.sqrt (4 * Real.pi * max (∑ n ∈ Z, (s n : ℝ)) 0)

noncomputable def norm_on (s : ρ → ℚ) (Z : Finset ρ) : Prog Arb := Arb.of (norm_value s Z)

/-- The number `square` of line 149. -/
def square (D : DefectData k ρ) (Z : Finset ρ) : ℚ :=
  ∑ i, ∑ l, D.radius i * D.radius l * (|∑ n ∈ Z, (D.gram n i l).1| + ∑ n ∈ Z, (D.gram n i l).2)

/-- `linear(zone)`, lines 140-151: the smaller of two upper ends. -/
noncomputable def linear (D : DefectData k ρ) (Z : Finset ρ) : Prog Arb := do
  let by_tangents ← (Prog.any fun w : Arb => ∀ x : Fin k → ℝ, (∀ N : Fin k → ℝ, (∀ i, N i = norm_value (D.sT0 i) Z) →
    x = N) → w.Contains (∑ i, (D.radius i : ℝ) * x i) : Prog Arb)
  let gram_norm ← Arb.of (Real.sqrt (4 * Real.pi * max (square D Z : ℝ) 0))
  (Prog.any fun w : Arb => ∃ y1 y2, by_tangents.mid + by_tangents.rad ≤ y1 ∧ gram_norm.mid + gram_norm.rad ≤ y2 ∧
    w.Contains (min y1 y2) : Prog Arb)

/-- The exact value of `higher`, lines 154-156. -/
noncomputable def higher_value (D : DefectData k ρ) (Z : Finset ρ) : ℝ :=
  (∑ a ∈ D.kappa_orders.filter (1 < ·), (K_exact D : ℝ) ^ a * norm_value (D.sC a) Z) +
    ∑ t ∈ D.tangent_orders.filter (0 < ·.1), (D.radius t.2 : ℝ) * (K_exact D : ℝ) ^ t.1 * norm_value (D.sT t) Z

/-- `quadratic_term`, line 157: all quadratic values must be finite, or `upper_decimal` refuses the sums. -/
noncomputable def quadratic_term (M : ArithModel) (D : DefectData k ρ) (Z : Finset ρ) : Prog Arb := do
  let q ← Prog.each fun i : Fin k => Prog.each fun l : Fin k =>
    _quadratic_factory M D.by_ring D.four_pi i l Z.toList
  Prog.require (∀ l i, i ≤ l → (q i l).isSome)
  (Prog.any fun w : Arb => ∀ x : Fin k → Fin k → ℝ, (∀ i l a, q i l = some a → a.Contains (x i l)) →
    w.Contains (∑ l, ∑ i ∈ Finset.Iic l, (D.radius i : ℝ) * (D.radius l : ℝ) * x i l) : Prog Arb)

/-- `terms(zone)`, lines 153-158. -/
noncomputable def terms (M : ArithModel) (D : DefectData k ρ) (Z : Finset ρ) : Prog (Fin 4 → Arb) := do
  let t0 ← norm_on D.sC0 Z
  let t1 ← linear D Z
  let t2 ← Arb.of (higher_value D Z)
  let t3 ← quadratic_term M D Z
  pure ![t0, t1, t2, t3]

/-- `sum(t, zero)` of some balls. -/
def ball_sum {ι : Type} [Fintype ι] (t : ι → Arb) : Prog Arb :=
  Prog.any fun w => ∀ x : ι → ℝ, (∀ j, (t j).Contains (x j)) → w.Contains (∑ j, x j)

/-- `_root_sum_of_squares`, lines 71-74. -/
noncomputable def _root_sum_of_squares {ι : Type} (v : ι → Arb) (Z : Finset ι) : Prog Arb :=
  Prog.any fun w => ∃ y : ι → ℝ, (∀ n ∈ Z, (v n).mid + (v n).rad ≤ y n) ∧
    ∃ U, ∑ n ∈ Z, y n ^ 2 ≤ U ∧ w.Contains (Real.sqrt U)

/-- `defect_bounds`, lines 113-175. `rechecked` is the test of lines 119-120. The tests of the shapes of the keys
(135-137) and of the Gram matrices (145-147) are part of the types of `DefectData`. -/
noncomputable def defect_bounds (M : ArithModel) (D : DefectData k ρ) (rechecked : Prop) : Prog (Bounds k) := do
  Prog.require (K_exact D ≤ D.kappa_run)
  Prog.require rechecked
  let t ← Prog.each fun n : ρ => terms M D {n}
  let ring ← Prog.each fun n => ball_sum (t n)
  let without_F0 ← Prog.each fun n => ball_sum fun j : Fin 3 => t n j.succ
  let top := fun (v : ρ → Arb) (Z : Finset ρ) => _root_sum_of_squares v Z >>= upper_decimal M
  let x_star ← top ring Finset.univ
  let x_centre ← norm_on D.sC0 Finset.univ >>= upper_decimal M
  let x_inner ← top ring D.inner
  let x_far ← top ring D.far
  let x_star_pi ← top ring D.inside_pi
  let x_star_box ← top without_F0 D.inner
  let x_star_box_pi ← top without_F0 D.inside_pi
  let ta ← terms M D Finset.univ
  let terms_all ← Prog.each fun j => upper_decimal M (ta j)
  let tp ← terms M D D.inside_pi
  let terms_pi ← Prog.each fun j => upper_decimal M (tp j)
  let kappa_bound ← Arb.of (K_exact D : ℝ) >>= upper_decimal M
  let F_tangent ← Prog.each fun i => norm_on (D.sT0 i) Finset.univ >>= upper_decimal M
  pure ⟨x_star, x_centre, x_inner, x_far, x_star_pi, x_star_box, x_star_box_pi, terms_all, terms_pi, kappa_bound,
    F_tangent⟩

/-- A result exists if the two tests of lines 118-120 pass, every ring has a matrix of pass Q and no sum of these
matrices overflows. (`r0`, `fp` and `matrices` make the balls that `upper_decimal` tests not negative.) -/
theorem defect_bounds.exists_result (M : ArithModel) (D : DefectData k ρ) (rechecked : Prop) (passed : rechecked)
    (small : K_exact D ≤ D.kappa_run) (r0 : ∀ i, 0 ≤ D.radius i) (fp : D.four_pi.Contains (4 * Real.pi))
    (few : Fintype.card ρ < 400000) (rings : ∀ n, (D.by_ring n).isSome)
    (matrices : ∀ n B, D.by_ring n = some B → ∀ i l, (B i l).IsFin ∧ 0 ≤ (B i l).val)
    (no_overflow : ∀ (Z : Finset ρ) (i l : Fin k),
      (padded M (ring_total M (fun n => (D.by_ring n).getD fun _ _ => float64Zero) Z.toList i l)).IsFin) :
    ∃ B, B ∈ defect_bounds M D rechecked := by
  have r0' : ∀ i, (0 : ℝ) ≤ D.radius i := fun i => by exact_mod_cast r0 i
  have K0 : (0 : ℝ) ≤ K_exact D := by
    have : 0 ≤ K_exact D := Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (r0 i)
    exact_mod_cast this
  have pt : ∀ v : ℝ, (⟨v, 0, le_rfl⟩ : Arb).Contains v := fun v => by simp [Arb.Contains]
  have eq_of : ∀ v x : ℝ, (⟨v, 0, le_rfl⟩ : Arb).Contains x → x = v := fun v x h =>
    sub_eq_zero.1 (abs_nonpos_iff.1 h)
  have nv : ∀ (s : ρ → ℚ) Z, 0 ≤ norm_value s Z := fun _ _ => Real.sqrt_nonneg _
  have add : ∀ {ι : Type} [Fintype ι] (t : ι → Arb) (c : ι → ℝ), (∀ j, 0 ≤ c j) →
      (∀ j, 0 ≤ (t j).mid + (t j).rad) → ∃ w : Arb, (∀ x : ι → ℝ, (∀ j, (t j).Contains (x j)) →
        w.Contains (∑ j, c j * x j)) ∧ 0 ≤ w.mid + w.rad := by
    intro ι _ t c c0 t0
    refine ⟨⟨∑ j, c j * (t j).mid, ∑ j, c j * (t j).rad,
      Finset.sum_nonneg fun j _ => mul_nonneg (c0 j) (t j).rad_nonneg⟩, fun x hx => ?_, ?_⟩
    · change |∑ j, c j * x j - ∑ j, c j * (t j).mid| ≤ ∑ j, c j * (t j).rad
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [← mul_sub, abs_mul, abs_of_nonneg (c0 j)]
      exact mul_le_mul_of_nonneg_left (hx j) (c0 j)
    · change 0 ≤ ∑ j, c j * (t j).mid + ∑ j, c j * (t j).rad
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_nonneg fun j _ => by rw [← mul_add]; exact mul_nonneg (c0 j) (t0 j)
  have term : ∀ Z : Finset ρ, ∃ t, t ∈ terms M D Z ∧ ∀ j, 0 ≤ (t j).mid + (t j).rad := by
    intro Z
    let bt : Arb := ⟨∑ i, (D.radius i : ℝ) * norm_value (D.sT0 i) Z, 0, le_rfl⟩
    let gn : Arb := ⟨Real.sqrt (4 * Real.pi * max (square D Z : ℝ) 0), 0, le_rfl⟩
    let lw : Arb := ⟨min (bt.mid + bt.rad) (gn.mid + gn.rad), 0, le_rfl⟩
    have lin : lw ∈ linear D Z := by
      refine ⟨bt, fun x hx => ?_, gn, pt _, bt.mid + bt.rad, gn.mid + gn.rad, le_rfl, le_rfl, pt _⟩
      rw [hx (fun i => norm_value (D.sT0 i) Z) fun _ => rfl]
      exact pt _
    have lw0 : 0 ≤ lw.mid + lw.rad := by
      change 0 ≤ min (∑ i, (D.radius i : ℝ) * norm_value (D.sT0 i) Z + 0) (Real.sqrt _ + 0) + 0
      rw [add_zero, add_zero, add_zero]
      exact le_min (Finset.sum_nonneg fun i _ => mul_nonneg (r0' i) (nv _ _)) (Real.sqrt_nonneg _)
    have len : Z.toList.length < 400000 := by
      rw [Finset.length_toList]; exact lt_of_le_of_lt (Finset.card_le_univ Z) few
    have quad1 : ∀ i l, ∃ q : Arb, some q ∈ _quadratic_factory M D.by_ring D.four_pi i l Z.toList ∧
        0 ≤ q.mid + q.rad := by
      intro i l
      obtain ⟨r, hr⟩ := _quadratic_factory.exists_result M D.by_ring D.four_pi i l Z.toList fun n _ => rings n
      have some_r : ∃ q, r = some q := by
        obtain ⟨_, _, h⟩ := Prog.mem_bind.1 hr
        dsimp only at h
        rw [if_pos ⟨no_overflow Z i l, fun _ => no_overflow Z l i⟩] at h
        obtain ⟨q, _, h⟩ := Prog.mem_bind.1 h
        exact ⟨q, Prog.mem_pure.1 h⟩
      obtain ⟨q, rfl⟩ := some_r
      refine ⟨q, hr, le_trans ?_ (_quadratic_factory.contract M D.by_ring D.four_pi fp (fun _ _ _ => 0) Z.toList len
        (fun n _ => matrices n) (fun n _ B h i l => ?_) i l _ hr q rfl).1⟩
      · unfold quadratic_bound
        refine add_nonneg (Real.sqrt_nonneg _) ?_
        split_ifs
        · exact Real.sqrt_nonneg _
        · exact le_rfl
      · have := (matrices n B h i l).2
        have h0 : (0 : ℝ) ≤ 1 / 10 ^ 290 := by positivity
        rw [mul_zero]; linarith
    choose q hq q0 using quad1
    obtain ⟨w, hw, w0⟩ := add (fun p : (_ : Fin k) × Fin k => if p.2 ≤ p.1 then q p.2 p.1 else ⟨0, 0, le_rfl⟩)
      (fun p => if p.2 ≤ p.1 then (D.radius p.2 : ℝ) * (D.radius p.1 : ℝ) else 0)
      (fun p => by split_ifs; exacts [mul_nonneg (r0' _) (r0' _), le_rfl])
      (fun p => by split_ifs; exacts [q0 _ _, by simp])
    have qt : w ∈ quadratic_term M D Z := by
      refine ⟨fun i l => some (q i l), fun i l => hq i l, (), fun _ _ _ => rfl, fun x hx => ?_⟩
      have h := hw (fun p => if p.2 ≤ p.1 then x p.2 p.1 else 0) fun p => by
        by_cases h : p.2 ≤ p.1
        · rw [if_pos h, if_pos h]; exact hx _ _ _ rfl
        · rw [if_neg h, if_neg h]; exact pt 0
      convert h using 1
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun l _ => ?_
      have e : Finset.Iic l = Finset.univ.filter (· ≤ l) := by ext; simp
      rw [e, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    have h0 : 0 ≤ higher_value D Z :=
      add_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (pow_nonneg K0 _) (nv _ _))
        (Finset.sum_nonneg fun t _ => mul_nonneg (mul_nonneg (r0' _) (pow_nonneg K0 _)) (nv _ _))
    refine ⟨![⟨norm_value D.sC0 Z, 0, le_rfl⟩, lw, ⟨higher_value D Z, 0, le_rfl⟩, w],
      ⟨_, pt _, _, lin, _, pt _, w, qt, rfl⟩, fun j => ?_⟩
    fin_cases j
    exacts [by simpa using nv D.sC0 Z, lw0, by simpa using h0, w0]
  have up : ∀ a : Arb, 0 ≤ a.mid + a.rad → ∃ r, r ∈ upper_decimal M a := upper_decimal.exists_result M
  have pos : ∀ v : ℝ, 0 ≤ v → ∃ r, r ∈ (Arb.of v >>= upper_decimal M) := by
    intro v hv
    obtain ⟨r, hr⟩ := up ⟨v, 0, le_rfl⟩ (by simpa using hv)
    exact ⟨r, _, pt v, hr⟩
  choose t ht t0 using fun n : ρ => term {n}
  have rsum : ∀ n, ∃ w, w ∈ ball_sum (t n) ∧ 0 ≤ w.mid + w.rad := by
    intro n
    obtain ⟨w, hw, w0⟩ := add (t n) (fun _ => 1) (fun _ => zero_le_one) (t0 n)
    exact ⟨w, fun x hx => by simpa using hw x hx, w0⟩
  have rsum' : ∀ n, ∃ w, w ∈ ball_sum (fun j : Fin 3 => t n j.succ) ∧ 0 ≤ w.mid + w.rad := by
    intro n
    obtain ⟨w, hw, w0⟩ := add (fun j : Fin 3 => t n j.succ) (fun _ => 1) (fun _ => zero_le_one) (fun j => t0 n _)
    exact ⟨w, fun x hx => by simpa using hw x hx, w0⟩
  choose ring hring _ using rsum
  choose wo hwo _ using rsum'
  have top : ∀ (v : ρ → Arb) (Z : Finset ρ), ∃ r, r ∈ (_root_sum_of_squares v Z >>= upper_decimal M) := by
    intro v Z
    obtain ⟨r, hr⟩ := up ⟨Real.sqrt (∑ n ∈ Z, ((v n).mid + (v n).rad) ^ 2), 0, le_rfl⟩
      (by simp [Real.sqrt_nonneg])
    exact ⟨r, _, ⟨fun n => (v n).mid + (v n).rad, fun _ _ => le_rfl, _, le_rfl, pt _⟩, hr⟩
  obtain ⟨xs, hxs⟩ := top ring Finset.univ
  obtain ⟨xc, hxc⟩ := pos _ (nv D.sC0 Finset.univ)
  obtain ⟨xi, hxi⟩ := top ring D.inner
  obtain ⟨xf, hxf⟩ := top ring D.far
  obtain ⟨xp, hxp⟩ := top ring D.inside_pi
  obtain ⟨xb, hxb⟩ := top wo D.inner
  obtain ⟨xbp, hxbp⟩ := top wo D.inside_pi
  obtain ⟨ta, hta, ta0⟩ := term Finset.univ
  choose tsa htsa using fun j => up (ta j) (ta0 j)
  obtain ⟨tp, htp, tp0⟩ := term D.inside_pi
  choose tsp htsp using fun j => up (tp j) (tp0 j)
  obtain ⟨kb, hkb⟩ := pos _ K0
  choose Ft hFt using fun i => pos _ (nv (D.sT0 i) Finset.univ)
  exact ⟨_, (), small, (), passed, t, ht, ring, hring, wo, hwo, xs, hxs, xc, hxc, xi, hxi, xf, hxf, xp, hxp, xb, hxb,
    xbp, hxbp, ta, hta, tsa, htsa, tp, htp, tsp, htsp, kb, hkb, Ft, hFt, rfl⟩

/-! #### Norms over a zone -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The restrictions of a field to the rings of `Z`, as one element of the `ℓ²` sum. -/
noncomputable def zone_vector (Z : Finset ρ) (F : ρ → E) : PiLp 2 (fun _ : Z => E) := WithLp.toLp 2 fun n => F n.1

/-- `N_Z(F)`, the norm over a set `Z` of rings; `F n` is the part of the field on ring `n`. -/
noncomputable def zone_norm_of (Z : Finset ρ) (F : ρ → E) : ℝ := ‖zone_vector Z F‖

omit [Fintype ρ] [NormedSpace ℝ E] in
lemma zone_norm_of_sq (Z : Finset ρ) (F : ρ → E) : zone_norm_of Z F ^ 2 = ∑ n ∈ Z, ‖F n‖ ^ 2 := by
  unfold zone_norm_of zone_vector
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_coe_sort Z (fun n => ‖F n‖ ^ 2)

omit [Fintype ρ] [NormedSpace ℝ E] in
lemma zone_norm_of_le (Z : Finset ρ) (F : ρ → E) (b : ℝ) (hb : 0 ≤ b) (h : ∑ n ∈ Z, ‖F n‖ ^ 2 ≤ b ^ 2) :
    zone_norm_of Z F ≤ b :=
  (sq_le_sq₀ (norm_nonneg (zone_vector Z F)) hb).1 ((zone_norm_of_sq Z F).trans_le h)

omit [Fintype ρ] [NormedSpace ℝ E] in
/-- Parts with `‖F n‖² ≤ 4π s n` give `N_Z(F) ≤ sqrt(4π Σ_Z s)`. -/
lemma zone_norm_of_le_value (Z : Finset ρ) (F : ρ → E) (s : ρ → ℚ) (h : ∀ n, ‖F n‖ ^ 2 ≤ 4 * Real.pi * (s n : ℝ)) :
    zone_norm_of Z F ≤ norm_value s Z := by
  have pi0 : 0 ≤ 4 * Real.pi := mul_nonneg (by norm_num) Real.pi_pos.le
  refine zone_norm_of_le Z F _ (Real.sqrt_nonneg _) ?_
  unfold norm_value
  rw [Real.sq_sqrt (mul_nonneg pi0 (le_max_right _ _))]
  refine le_trans (Finset.sum_le_sum fun n _ => h n) ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) pi0

/-- The fields of `D^q` on the rings, for every `q` and `κ`. -/
structure Fields (E : Type) (k : ℕ) (ρ : Type) where
  F0 : ρ → E
  A0 : ℕ → ρ → E
  F : Fin k → ρ → E
  A : ℕ × Fin k → ρ → E
  cross : ℝ → Fin k → Fin k → ρ → E

/-- `A_il = ω_i × W_l + ω_l × W_i` for `i < l`, `A_ii = ω_i × W_i`. -/
def quad (X : Fields E k ρ) (κ : ℝ) (i l : Fin k) (n : ρ) : E :=
  if i < l then X.cross κ i l n + X.cross κ l i n else X.cross κ i l n

/-- The four groups of the defect. -/
noncomputable def group (D : DefectData k ρ) (X : Fields E k ρ) (q : Fin k → ℝ) (κ : ℝ) : Fin 4 → ρ → E :=
  ![X.F0, fun n => ∑ i, q i • X.F i n,
    fun n => (∑ a ∈ D.kappa_orders.filter (1 < ·), κ ^ a • X.A0 a n) +
      ∑ t ∈ D.tangent_orders.filter (0 < ·.1), (q t.2 * κ ^ t.1) • X.A t n,
    fun n => ∑ l, ∑ i ∈ Finset.Iic l, (q i * q l) • quad X κ i l n]

/-- `D^q`, the expansion of the page. -/
noncomputable def defect_field (D : DefectData k ρ) (X : Fields E k ρ) (q : Fin k → ℝ) (κ : ℝ) (n : ρ) : E :=
  ∑ j, group D X q κ j n

/-- What `defect_bounds` needs of the fields (suppliers: `_sweep_part`, conclusions 1 to 3, joined by `merge`; the
expansion of `D^q` is mathematics of the equation). `I κ n i l` is the number `I_n[i,l]` of `_quadratic_factory`. -/
structure Sound (D : DefectData k ρ) (X : Fields E k ρ) (I : ℝ → ρ → Fin k → Fin k → ℝ) : Prop where
  F0 : ∀ n, ‖X.F0 n‖ ^ 2 ≤ 4 * Real.pi * (D.sC0 n : ℝ)
  A0 : ∀ a ∈ D.kappa_orders, 1 < a → ∀ n, ‖X.A0 a n‖ ^ 2 ≤ 4 * Real.pi * (D.sC a n : ℝ)
  F : ∀ i n, ‖X.F i n‖ ^ 2 ≤ 4 * Real.pi * (D.sT0 i n : ℝ)
  A : ∀ t ∈ D.tangent_orders, 0 < t.1 → ∀ n, ‖X.A t n‖ ^ 2 ≤ 4 * Real.pi * (D.sT t n : ℝ)
  /-- Conclusion 3 of `_sweep_part`: a true Gram matrix `G` of the ring. Each entry is within `R` of `M` (rings without a
  matrix: `(0, 0)` and `G = 0`), or it has the loss of very small numbers: then `add_pairing` (`orbit/box.py:540-557`,
  page `orbit/box.md`) leaves at least `3 u R` of the radius unused and loses at most `10⁻⁴⁶` (hand estimate of
  `defect.md`, `defect_bounds`, Why, "Very small numbers": below `10⁻⁴⁸`; NOT proved in Lean; it uses the size test
  `defect/ranges.py:151-158`), and `R ≥ 10⁻³⁰ (1 − 9u)` (test `defect/ranges.py:96-106`, key `("gram", n)`:
  `defect.ranges.smallest_accumulated_radius.contract`). The proof of the contract pays the loss. -/
  gram : ∃ G : ρ → Fin k → Fin k → ℝ,
    (∀ n i l, |G n i l - ((D.gram n i l).1 : ℝ)| ≤ ((D.gram n i l).2 : ℝ) ∨
      (|G n i l - ((D.gram n i l).1 : ℝ)| ≤ (1 - 3 * u) * ((D.gram n i l).2 : ℝ) + 1 / 10 ^ 46 ∧
        1 / 10 ^ 30 * (1 - 9 * u) ≤ ((D.gram n i l).2 : ℝ))) ∧
    ∀ n, ∀ q : Fin k → ℝ, (∀ i, |q i| ≤ (D.radius i : ℝ)) →
      ‖∑ i, q i • X.F i n‖ ^ 2 ≤ 4 * Real.pi * ∑ i, ∑ l, q i * q l * G n i l
  /-- `|ω_i × W_l| ≤ |ω_i| |W_l|`, for each `κ` of the box. -/
  cross : ∀ κ : ℝ, |κ| ≤ (K_exact D : ℝ) → ∀ n i l, ‖X.cross κ i l n‖ ^ 2 ≤ 4 * Real.pi * I κ n i l
  /-- The matrices of pass Q: finite and `≥ 0` (test `orbit/box.py:1179`). -/
  matrices : ∀ n B, D.by_ring n = some B → ∀ i l, (B i l).IsFin ∧ 0 ≤ (B i l).val
  /-- `_sweep_part`, conclusion 2. -/
  covers : ∀ κ : ℝ, |κ| ≤ (K_exact D : ℝ) → ∀ n B, D.by_ring n = some B → ∀ i l,
    (1 - 7 * 10 ^ 7 * u) * I κ n i l - 1 / 10 ^ 290 ≤ (B i l).val

/-- A ball of `terms` holds a number that bounds the norm of its group over the zone. -/
private lemma terms_bound (M : ArithModel) (D : DefectData k ρ) (X : Fields E k ρ) (I : ℝ → ρ → Fin k → Fin k → ℝ)
    (S : Sound D X I) (fp : D.four_pi.Contains (4 * Real.pi)) (few : Fintype.card ρ < 400000)
    (r0 : ∀ i, 0 ≤ D.radius i) (q : Fin k → ℝ) (hq : ∀ i, |q i| ≤ (D.radius i : ℝ)) (κ : ℝ)
    (hκ : |κ| ≤ (K_exact D : ℝ)) (Z : Finset ρ) (t : Fin 4 → Arb) (ht : t ∈ terms M D Z) :
    ∃ v : Fin 4 → ℝ, (∀ j, (t j).Contains (v j)) ∧ ∀ j, zone_norm_of Z (group D X q κ j) ≤ v j := by
  obtain ⟨t0, ht0, t1, ht1, t2, ht2, t3, ht3, ht⟩ := ht
  obtain rfl := Prog.mem_pure.1 ht
  have pi0 : 0 ≤ 4 * Real.pi := mul_nonneg (by norm_num) Real.pi_pos.le
  have r0' : ∀ i, (0 : ℝ) ≤ D.radius i := fun i => by exact_mod_cast r0 i
  -- group 1
  obtain ⟨bt, hbt, gn, hgn, y1, y2, hy1, hy2, hmin⟩ := ht1
  have vt : ∀ Y : ρ → E, zone_norm_of Z Y = ‖zone_vector Z Y‖ := fun _ => rfl
  have b1 : zone_norm_of Z (group D X q κ 1) ≤ ∑ i, (D.radius i : ℝ) * norm_value (D.sT0 i) Z := by
    have e : zone_vector Z (group D X q κ 1) = ∑ i, q i • zone_vector Z (X.F i) := by
      ext n; simp [zone_vector, group]
    rw [vt, e]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hq i) (zone_norm_of_le_value Z (X.F i) (D.sT0 i) (S.F i)) (norm_nonneg _) (r0' i)
  have b2 : zone_norm_of Z (group D X q κ 1) ≤ Real.sqrt (4 * Real.pi * max (square D Z : ℝ) 0) := by
    obtain ⟨G, G0, G2⟩ := S.gram
    -- the loss of very small numbers is paid by the unused part of the radius
    have G1 : ∀ n i l, |G n i l - ((D.gram n i l).1 : ℝ)| ≤ ((D.gram n i l).2 : ℝ) := by
      intro n i l
      rcases G0 n i l with h | ⟨h, big⟩
      · exact h
      have paid : (1 : ℝ) / 10 ^ 46 ≤ 3 * u * (1 / 10 ^ 30 * (1 - 9 * u)) := by unfold u; norm_num
      have := mul_le_mul_of_nonneg_left big (show (0 : ℝ) ≤ 3 * u by have := u_nonneg; linarith)
      linarith
    refine zone_norm_of_le Z _ _ (Real.sqrt_nonneg _) ?_
    rw [Real.sq_sqrt (mul_nonneg pi0 (le_max_right _ _))]
    refine le_trans (Finset.sum_le_sum fun n _ => G2 n q hq) ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_max_left _ _)) pi0
    have e : ∑ n ∈ Z, ∑ i, ∑ l, q i * q l * G n i l = ∑ i, ∑ l, q i * q l * ∑ n ∈ Z, G n i l := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => (Finset.mul_sum _ _ _).symm
    rw [e]
    unfold square
    push_cast
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ => ?_
    have h1 : |∑ n ∈ Z, G n i l| ≤ |∑ n ∈ Z, ((D.gram n i l).1 : ℝ)| + ∑ n ∈ Z, ((D.gram n i l).2 : ℝ) := by
      have h2 : |∑ n ∈ Z, G n i l - ∑ n ∈ Z, ((D.gram n i l).1 : ℝ)| ≤ ∑ n ∈ Z, ((D.gram n i l).2 : ℝ) := by
        rw [← Finset.sum_sub_distrib]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => G1 n i l)
      have h3 := abs_sub_abs_le_abs_sub (∑ n ∈ Z, G n i l) (∑ n ∈ Z, ((D.gram n i l).1 : ℝ))
      linarith
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (hq i) (hq l) (abs_nonneg _) (r0' i)) h1 (abs_nonneg _)
      (mul_nonneg (r0' i) (r0' l))
  have c1 : zone_norm_of Z (group D X q κ 1) ≤ min y1 y2 := by
    refine le_min (b1.trans (le_trans ?_ hy1)) (b2.trans (le_trans (Arb.Contains.le_upper hgn) hy2))
    exact Arb.Contains.le_upper (hbt _ fun N hN => (funext fun i => (hN i).symm))
  -- group 2
  have b3 : zone_norm_of Z (group D X q κ 2) ≤ higher_value D Z := by
    have e : zone_vector Z (group D X q κ 2) =
        (∑ a ∈ D.kappa_orders.filter (1 < ·), κ ^ a • zone_vector Z (X.A0 a)) +
        ∑ t ∈ D.tangent_orders.filter (0 < ·.1), (q t.2 * κ ^ t.1) • zone_vector Z (X.A t) := by
      ext n; simp [zone_vector, group]
    rw [vt, e]
    unfold higher_value
    refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_))
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun t ht => ?_)))
    · rw [norm_smul, Real.norm_eq_abs, abs_pow]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hκ a)
        (zone_norm_of_le_value Z _ _ (S.A0 a (Finset.mem_filter.1 ha).1 (Finset.mem_filter.1 ha).2)) (norm_nonneg _) (pow_nonneg ((abs_nonneg _).trans hκ) _)
    · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_mul (mul_le_mul (hq _) (pow_le_pow_left₀ (abs_nonneg _) hκ _) (pow_nonneg (abs_nonneg _) _) (r0' _))
        (zone_norm_of_le_value Z _ _ (S.A t (Finset.mem_filter.1 ht).1 (Finset.mem_filter.1 ht).2)) (norm_nonneg _)
        (mul_nonneg (r0' _) (pow_nonneg ((abs_nonneg _).trans hκ) _))
  -- group 3
  obtain ⟨qa, hqa, _, some_q, ht3⟩ := ht3
  have len : Z.toList.length < 400000 := by
    rw [Finset.length_toList]; exact lt_of_le_of_lt (Finset.card_le_univ Z) few
  have sumI : ∀ i l, (Z.toList.map fun n => I κ n i l).sum = ∑ n ∈ Z, I κ n i l := fun i l =>
    Finset.sum_map_toList Z _
  have cr : ∀ i l, zone_norm_of Z (X.cross κ i l) ≤ Real.sqrt (4 * Real.pi * (Z.toList.map fun n => I κ n i l).sum) := by
    intro i l
    have h0 : 0 ≤ 4 * Real.pi * ∑ n ∈ Z, I κ n i l := by
      rw [Finset.mul_sum]
      exact Finset.sum_nonneg fun n _ => (sq_nonneg _).trans (S.cross κ hκ n i l)
    rw [sumI]
    refine zone_norm_of_le Z _ _ (Real.sqrt_nonneg _) ?_
    rw [Real.sq_sqrt h0, Finset.mul_sum]
    exact Finset.sum_le_sum fun n _ => S.cross κ hκ n i l
  have one : ∀ l i, i ≤ l → ∀ a, qa i l = some a → zone_norm_of Z (quad X κ i l) ≤ a.mid + a.rad := by
    intro l i il a ha
    have c := (_quadratic_factory.contract M D.by_ring D.four_pi fp (I κ) Z.toList len
      (fun n _ => S.matrices n) (fun n _ => S.covers κ hκ n) i l _ (hqa i l) a ha).2
      (PiLp 2 (fun _ : Z => E)) (fun i l => zone_vector Z (X.cross κ i l)) cr
    have e : zone_vector Z (quad X κ i l) = if i < l then
        zone_vector Z (X.cross κ i l) + zone_vector Z (X.cross κ l i) else zone_vector Z (X.cross κ i l) := by
      ext n
      split_ifs with h <;> simp [zone_vector, quad, h]
    rw [vt, e]; exact c
  set x : Fin k → Fin k → ℝ := fun i l => (qa i l).elim 0 fun a => a.mid + a.rad with hx
  have hx3 : t3.Contains (∑ l, ∑ i ∈ Finset.Iic l, (D.radius i : ℝ) * (D.radius l : ℝ) * x i l) := by
    refine ht3 x fun i l a ha => ?_
    rw [hx]
    simp only [ha, Option.elim_some]
    change |a.mid + a.rad - a.mid| ≤ a.rad
    rw [add_sub_cancel_left, abs_of_nonneg a.rad_nonneg]
  have b4 : zone_norm_of Z (group D X q κ 3) ≤
      ∑ l, ∑ i ∈ Finset.Iic l, (D.radius i : ℝ) * (D.radius l : ℝ) * x i l := by
    have e : zone_vector Z (group D X q κ 3) = ∑ l, ∑ i ∈ Finset.Iic l, (q i * q l) • zone_vector Z (quad X κ i l) := by
      ext n; simp [zone_vector, group]
    rw [vt, e]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_))
    have il := Finset.mem_Iic.1 hi
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (some_q l i il)
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    refine mul_le_mul (mul_le_mul (hq i) (hq l) (abs_nonneg _) (r0' i)) ?_ (norm_nonneg _)
      (mul_nonneg (r0' i) (r0' l))
    have := one l i il a ha
    simpa [hx, ha, vt] using this
  refine ⟨![norm_value D.sC0 Z, min y1 y2, higher_value D Z,
    ∑ l, ∑ i ∈ Finset.Iic l, (D.radius i : ℝ) * (D.radius l : ℝ) * x i l], fun j => ?_, fun j => ?_⟩
  · fin_cases j
    exacts [ht0, hmin, ht2, hx3]
  · fin_cases j
    exacts [zone_norm_of_le_value Z X.F0 D.sC0 S.F0, c1, b3, b4]

/-- `defect_bounds`. `S`: what the joined passes say about the fields (for `S.gram` see there). `fp`: `four_pi` contains `4π` (line 124). `few`:
fewer than `4e5` rings (data checks of the page). `r0`: the radii are not negative (`adjoint/adjoint_stage.py:47`,
`defect/ranges.py:256`, `checks/side_conditions.py:606-608`). The test `K ≤ kappa_run` is a conclusion.

For every `q` with `|q_i| ≤ r_i`, `κ = Σ dβ_i q_i`: `|κ| ≤ K`, and each written number is not below the norm that the
page names. `N_Z` is `zone_norm_of`; `group` are the four terms. -/
theorem defect_bounds.contract (M : ArithModel) (D : DefectData k ρ) (rechecked : Prop) (B : Bounds k)
    (out : B ∈ defect_bounds M D rechecked) (X : Fields E k ρ) (I : ℝ → ρ → Fin k → Fin k → ℝ) (S : Sound D X I)
    (fp : D.four_pi.Contains (4 * Real.pi)) (few : Fintype.card ρ < 400000) (r0 : ∀ i, 0 ≤ D.radius i) :
    K_exact D ≤ D.kappa_run ∧
    (∀ x, B.kappa_bound = some x → (K_exact D : ℝ) ≤ x) ∧
    (∀ x, B.x_centre = some x → zone_norm_of Finset.univ X.F0 ≤ x) ∧
    (∀ i x, B.F_tangent i = some x → zone_norm_of Finset.univ (X.F i) ≤ x) ∧
    ∀ q : Fin k → ℝ, (∀ i, |q i| ≤ (D.radius i : ℝ)) →
      let κ := ∑ i, (D.d_beta i : ℝ) * q i
      let Dq := defect_field D X q κ
      |κ| ≤ (K_exact D : ℝ) ∧
      (∀ x, B.x_star = some x → zone_norm_of Finset.univ Dq ≤ x) ∧
      (∀ x, B.x_inner = some x → zone_norm_of D.inner Dq ≤ x) ∧
      (∀ x, B.x_far = some x → zone_norm_of D.far Dq ≤ x) ∧
      (∀ x, B.x_star_pi = some x → zone_norm_of D.inside_pi Dq ≤ x) ∧
      (∀ x, B.x_star_box = some x → zone_norm_of D.inner (fun n => Dq n - X.F0 n) ≤ x) ∧
      (∀ x, B.x_star_box_pi = some x → zone_norm_of D.inside_pi (fun n => Dq n - X.F0 n) ≤ x) ∧
      (∀ j x, B.terms_all j = some x → zone_norm_of Finset.univ (group D X q κ j) ≤ x) ∧
      (∀ j x, B.terms_pi j = some x → zone_norm_of D.inside_pi (group D X q κ j) ≤ x) := by
  obtain ⟨_, htest, _, _, t, ht, ring, hring, wo, hwo, xs, hxs, xc, hxc, xi, hxi, xf, hxf, xp, hxp, xb, hxb,
    xbp, hxbp, ta, hta, tsa, htsa, tp, htp, tsp, htsp, kb, hkb, Ft, hFt, hB⟩ := out
  obtain rfl := Prog.mem_pure.1 hB
  have dec : ∀ (a : Arb) (r : Option ℚ), r ∈ upper_decimal M a → ∀ x : ℚ, r = some x →
      ∀ y, a.Contains y → y ≤ (x : ℝ) := fun a r h x hx => ((upper_decimal.contract M a r h).2 x hx).2.2.1
  have of_norm : ∀ (s : ρ → ℚ) (r : Option ℚ), r ∈ (norm_on s Finset.univ >>= upper_decimal M) →
      ∀ (Y : ρ → E), (∀ n, ‖Y n‖ ^ 2 ≤ 4 * Real.pi * (s n : ℝ)) → ∀ x : ℚ, r = some x →
      zone_norm_of Finset.univ Y ≤ x := by
    intro s r hr Y hY x hx
    obtain ⟨a, ha, hr⟩ := Prog.mem_bind.1 hr
    exact (zone_norm_of_le_value _ Y s hY).trans (dec a r hr x hx _ ha)
  refine ⟨htest, fun x hx => ?_, fun x hx => of_norm _ _ hxc _ S.F0 x hx,
    fun i x hx => of_norm _ _ (hFt i) _ (S.F i) x hx, fun q hq => ?_⟩
  · obtain ⟨a, ha, hr⟩ := Prog.mem_bind.1 hkb
    exact dec a _ hr x hx _ ha
  intro κ Dq
  have r0' : ∀ i, (0 : ℝ) ≤ D.radius i := fun i => by exact_mod_cast r0 i
  have hκ : |κ| ≤ (K_exact D : ℝ) := by
    unfold K_exact
    push_cast
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hq i) (abs_nonneg _)
  have bound := terms_bound M D X I S fp few r0 q hq κ hκ
  -- one ring
  have single : ∀ n (Y : ρ → E), zone_norm_of {n} Y = ‖Y n‖ := by
    intro n Y
    refine (sq_eq_sq₀ (norm_nonneg (zone_vector {n} Y)) (norm_nonneg _)).1 ?_
    exact (zone_norm_of_sq {n} Y).trans (Finset.sum_singleton _ _)
  have rings : ∀ n, ‖Dq n‖ ≤ (ring n).mid + (ring n).rad ∧ ‖Dq n - X.F0 n‖ ≤ (wo n).mid + (wo n).rad := by
    intro n
    obtain ⟨v, hv, hn⟩ := bound {n} (t n) (ht n)
    have hn' : ∀ j, ‖group D X q κ j n‖ ≤ v j := fun j => (single n _).symm.trans_le (hn j)
    refine ⟨?_, ?_⟩
    · refine le_trans ?_ (Arb.Contains.le_upper (hring n v hv))
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hn' j)
    · refine le_trans ?_ (Arb.Contains.le_upper (hwo n (fun j => v j.succ) fun j => hv j.succ))
      have e : Dq n - X.F0 n = ∑ j : Fin 3, group D X q κ j.succ n := by
        change (∑ j : Fin 4, group D X q κ j n) - X.F0 n = _
        rw [Fin.sum_univ_succ]
        exact add_sub_cancel_left _ _
      rw [e]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hn' j.succ)
  have top : ∀ (v : ρ → Arb) (Z : Finset ρ) (r : Option ℚ), r ∈ (_root_sum_of_squares v Z >>= upper_decimal M) →
      ∀ (Y : ρ → E), (∀ n, ‖Y n‖ ≤ (v n).mid + (v n).rad) → ∀ x : ℚ, r = some x → zone_norm_of Z Y ≤ x := by
    intro v Z r hr Y hY x hx
    obtain ⟨a, ⟨y, hy, U, hU, ha⟩, hr⟩ := Prog.mem_bind.1 hr
    refine le_trans ?_ (dec a r hr x hx _ ha)
    have h1 : ∑ n ∈ Z, ‖Y n‖ ^ 2 ≤ U :=
      le_trans (Finset.sum_le_sum fun n hn => pow_le_pow_left₀ (norm_nonneg _) ((hY n).trans (hy n hn)) 2) hU
    have U0 : 0 ≤ U := le_trans (Finset.sum_nonneg fun n _ => sq_nonneg _) h1
    refine zone_norm_of_le Z Y _ (Real.sqrt_nonneg _) ?_
    rwa [Real.sq_sqrt U0]
  have term : ∀ (Z : Finset ρ) (ta : Fin 4 → Arb), ta ∈ terms M D Z → ∀ (ts : Fin 4 → Option ℚ),
      (∀ j, ts j ∈ upper_decimal M (ta j)) → ∀ j x, ts j = some x → zone_norm_of Z (group D X q κ j) ≤ x := by
    intro Z ta hta ts hts j x hx
    obtain ⟨v, hv, hn⟩ := bound Z ta hta
    exact (hn j).trans (dec _ _ (hts j) x hx _ (hv j))
  exact ⟨hκ, fun x hx => top _ _ _ hxs _ (fun n => (rings n).1) x hx,
    fun x hx => top _ _ _ hxi _ (fun n => (rings n).1) x hx,
    fun x hx => top _ _ _ hxf _ (fun n => (rings n).1) x hx,
    fun x hx => top _ _ _ hxp _ (fun n => (rings n).1) x hx,
    fun x hx => top _ _ _ hxb _ (fun n => (rings n).2) x hx,
    fun x hx => top _ _ _ hxbp _ (fun n => (rings n).2) x hx,
    term _ _ hta _ htsa, term _ _ htp _ htsp⟩

/-- The assumptions of `defect_bounds.contract` can hold: one ring, one tangent, all fields 0. -/
example : ∃ (D : DefectData 1 (Fin 1)) (X : Fields ℝ 1 (Fin 1)) (I : ℝ → Fin 1 → Fin 1 → Fin 1 → ℝ),
    Sound D X I ∧ D.four_pi.Contains (4 * Real.pi) ∧ Fintype.card (Fin 1) < 400000 ∧ (∀ i, 0 ≤ D.radius i) ∧
      K_exact D ≤ D.kappa_run := by
  refine ⟨⟨fun _ => 0, fun _ => 0, 0, ∅, ∅, ∅, ∅, ∅, fun _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0,
    fun _ _ _ => (0, 0), fun _ => some fun _ _ => float64Zero, ⟨4 * Real.pi, 0, le_rfl⟩⟩,
    ⟨fun _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ _ _ => 0⟩, fun _ _ _ _ => 0, ?_, ?_, by simp,
    fun _ => le_rfl, by simp [K_exact]⟩
  · constructor
    · simp
    · simp
    · simp
    · simp
    · exact ⟨fun _ _ _ => 0, by simp, by simp⟩
    · simp
    · intro n B h i l
      obtain rfl := Option.some.inj h
      exact ⟨isFin_float64Zero, by rw [val_float64Zero]⟩
    · intro κ _ n B h i l
      obtain rfl := Option.some.inj h
      rw [val_float64Zero, mul_zero, zero_sub]
      exact neg_nonpos.2 (by positivity)
  · change |4 * Real.pi - 4 * Real.pi| ≤ (0 : ℝ)
    simp

end defect.defect

#print axioms defect.defect.upper_decimal.contract
#print axioms defect.defect.midpoint_and_radius.contract
#print axioms defect.defect._quadratic_factory.contract
#print axioms defect.defect.defect_bounds.contract
