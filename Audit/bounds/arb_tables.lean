import Audit.Common.Library
import Audit.Common.Fields
import NSOrbit.Proofs.Rnd31Main
import NSOrbit.Proofs.LapRnd32Main

/-!
# `bounds/arb_tables.py`

Page: `arb_tables.md`. `ball_pair` and `band_table`; also the two formulas that other files repeat: the radius of a
pair made from an Arb ball (`pair_radius`, also `orbit/tables.py:72`) and the common error `eta` of a band table
(`band_eta`, also `orbit/cell_grid.py:192-193`).

Supporting theorems: `rnd_31` (the radius of a converted pair), `rnd_32` part (a) (size of a low word that passed the test).
The old `rnd_31` speaks of an abstract library `ArithLibsV5` and abstract Arb operations `ArbOps`. Here they are
filled in with exact operations, so nothing about them is left to assume.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd1b Common

namespace bounds.arb_tables

/-! ### Two facts on rounding -/

/-- Below `2^-1021` the doubles are all multiples of `etaMin`: rounding to nearest is wrong by at most `etaMin / 2`. -/
theorem rn_small_err (M : ArithModel) {x : ℝ} (hx : |x| < (2 : ℝ) ^ (-1021 : ℤ)) : |M.rn x - x| ≤ etaMin / 2 := by
  have η0 : 0 < etaMin := etaMin_pos
  have top : (2 : ℝ) ^ (-1021 : ℤ) = (2 : ℝ) ^ 53 * etaMin := by
    unfold etaMin
    rw [← zpow_natCast, ← zpow_add₀ (two_ne_zero' ℝ)]; norm_num
  set k : ℤ := round (x / etaMin) with hk
  have near : |x / etaMin - k| ≤ 1 / 2 := abs_sub_round _
  have close : |(k : ℝ) * etaMin - x| ≤ etaMin / 2 := by
    have e : (k : ℝ) * etaMin - x = -((x / etaMin - k) * etaMin) := by field_simp; ring
    rw [e, abs_neg, abs_mul, abs_of_pos η0]
    calc _ ≤ 1 / 2 * etaMin := mul_le_mul_of_nonneg_right near η0.le
      _ = _ := by ring
  have small : |x / etaMin| < (2 : ℝ) ^ 53 := by
    rw [abs_div, abs_of_pos η0, div_lt_iff₀ η0, ← top]; exact hx
  have kle : |k| ≤ 2 ^ 53 := by
    have h1 : |(k : ℝ)| < (2 : ℝ) ^ 53 + 1 := by
      have := abs_sub_abs_le_abs_sub (k : ℝ) (x / etaMin)
      rw [abs_sub_comm] at this
      linarith
    have h2 : |k| < 2 ^ 53 + 1 := by exact_mod_cast h1
    omega
  have dbl : IsFloat64Unbounded ((k : ℝ) * etaMin) := by
    rcases lt_or_eq_of_le kle with h | h
    · exact isFloat64Unbounded_dyadic (e := -1074) (by omega) le_rfl
    · have b : IsFloat64Unbounded ((2 : ℝ) ^ (-1021 : ℤ)) := isFloat64Unbounded_zpow (by norm_num)
      rcases (abs_eq (show (0 : ℤ) ≤ 2 ^ 53 by positivity)).1 h with h | h <;> rw [h] <;> push_cast <;>
        rw [show ((2 : ℝ) ^ 53 : ℝ) = 9007199254740992 by norm_num] at top
      · rw [← top]; exact b
      · rw [neg_mul, ← top]; exact isFloat64Unbounded_neg b
  exact (M.rn_nearest x _ dbl).trans close

lemma etaMin_le : etaMin ≤ 1 / 10 ^ 30 := by
  have h1 : etaMin ≤ (2 : ℝ) ^ (-100 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h2 : (2 : ℝ) ^ (-100 : ℤ) ≤ 1 / 10 ^ 30 := by norm_num
  exact h1.trans h2

lemma mul_rn_fin (M : ArithModel) {x y : ℝ} (hx : IsFloat64 x) (hy : IsFloat64 y) :
    M.mul_rn (.finite x hx) (.finite y hy) = lit M (x * y) := by rw [M.mul_rn_eq]; rfl

lemma sub_rn_fin (M : ArithModel) {x y : ℝ} (hx : IsFloat64 x) (hy : IsFloat64 y) :
    M.sub_rn (.finite x hx) (.finite y hy) = lit M (x - y) := by
  rw [M.sub_rn_eq, sub_eq_add_neg]; rfl

/-! ### The radius of a pair made from an Arb ball -/

/-- `float(y)` of a number `y ≥ 0` held by Arb, as the page of `ball_pair` assumes it (`Assumptions.md`, section 8,
L3): the double is not below 0, and if it is finite it is within `2 u y` of `y`, or within `etaMin` near 0. -/
def float_nonneg (y : ℝ) : Prog Float64Val := Prog.any fun f =>
  NonNegOrInf f ∧ (f.IsFin → |f.val - y| ≤ max (2 * u * y) etaMin)

/-- There is such a double: the nearest one. -/
theorem lit_mem_float_nonneg (M : ArithModel) {y : ℝ} (hy : 0 ≤ y) : lit M y ∈ float_nonneg y := by
  refine ⟨?_, fun hf => ?_⟩
  · unfold lit roundRNVal
    split_ifs with h1 h2
    · exact ⟨by simp, fun _ => rn_nonneg M hy⟩
    · exact ⟨by simp, fun h => h.elim⟩
    · have h0 : y = 0 := le_antisymm (le_of_not_gt h2) hy
      rw [h0, rn_zero, abs_zero] at h1
      exact absurd omegaMax_nonneg h1
  · have e : (lit M y).val = M.rn y := roundRNVal_val M hf
    rw [e]
    have h := abs_rn_sub_le M y
    rw [abs_of_nonneg hy] at h
    have η0 : 0 < etaMin := etaMin_pos
    rcases le_total (etaMin / 2) (u * y) with c | c
    · exact le_max_of_le_left (by linarith)
    · exact le_max_of_le_right (by linarith)

/-- `float(residual.upper()) * (1 + 2.0**-50) + 1e-320`, two rounded operations; `f` is the converted number. The
constant `1e-320` of the source is rounded when the program is read. -/
noncomputable def pair_radius (M : ArithModel) (f : Float64Val) : Float64Val :=
  M.add_rn (M.mul_rn f (lit M (1 + 2 ^ (-50 : ℤ)))) (lit M (1 / 10 ^ 320))

private lemma abs_le_omega_of_le_two {x : ℝ} (hx : |x| ≤ 2) : |x| ≤ omegaMax := hx.trans two_le_omegaMax

private lemma one_add_8u_float : IsFloat64 (1 + (2 : ℝ) ^ (-50 : ℤ)) :=
  RoundingProductsAux.isFloat64_one_add_pow2_neg50

private lemma lit_one_add_8u (M : ArithModel) :
    lit M (1 + 2 ^ (-50 : ℤ)) = .finite (1 + 2 ^ (-50 : ℤ)) one_add_8u_float :=
  roundRNVal_eq_self M one_add_8u_float

/-- The constant of the source is the double `2024 etaMin`. -/
theorem rn_tiny (M : ArithModel) : M.rn (1 / 10 ^ 320) = 2024 * etaMin := by
  have η0 : 0 < etaMin := etaMin_pos
  -- the powers are split: Lean does not evaluate an exponent above 256 by itself
  have p10 : (10 : ℝ) ^ 320 = (10 ^ 64) ^ 5 := by rw [← pow_mul]
  have p2 : (2 : ℝ) ^ 1074 = (2 ^ 179) ^ 6 := by rw [← pow_mul]
  have n1 : (2024 : ℝ) * 10 ^ 320 ≤ 2 ^ 1074 := by rw [p10, p2]; norm_num
  have n2 : (2 : ℝ) ^ 1074 ≤ (2024 + 1 / 4) * 10 ^ 320 := by rw [p10, p2]; norm_num
  have e2 : etaMin = 1 / 2 ^ 1074 := by
    unfold etaMin
    rw [show (-1074 : ℤ) = -((1074 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, one_div]
  have d10 : (0 : ℝ) < 10 ^ 320 := pow_pos (by norm_num) _
  have d2 : (0 : ℝ) < 2 ^ 1074 := pow_pos (by norm_num) _
  have lo : (2024 : ℝ) * etaMin ≤ 1 / 10 ^ 320 := by
    rw [e2, mul_one_div, div_le_div_iff₀ d2 d10, one_mul]; exact n1
  have hi : (1 : ℝ) / 10 ^ 320 ≤ (2024 + 1 / 4) * etaMin := by
    rw [e2, mul_one_div, div_le_div_iff₀ d10 d2, one_mul]; exact n2
  have dbl : IsFloat64Unbounded (((2024 : ℤ) : ℝ) * (2 : ℝ) ^ (-1074 : ℤ)) :=
    isFloat64Unbounded_dyadic (by norm_num) le_rfl
  have near : |M.rn (1 / 10 ^ 320) - 1 / 10 ^ 320| ≤ etaMin / 4 := by
    refine (M.rn_nearest _ _ dbl).trans ?_
    have e : ((2024 : ℤ) : ℝ) * (2 : ℝ) ^ (-1074 : ℤ) = 2024 * etaMin := by unfold etaMin; norm_num
    rw [e, abs_le]; constructor <;> linarith
  obtain ⟨k, hk⟩ := exists_int_mul_etaMin (M.rn_mem (1 / 10 ^ 320))
  rw [hk] at near ⊢
  have b := abs_le.1 near
  have h1 : (2023 : ℝ) < k := by
    by_contra c
    have := mul_le_mul_of_nonneg_right (not_lt.1 c) η0.le
    linarith [b.1]
  have h2 : (k : ℝ) < 2025 := by
    by_contra c
    have := mul_le_mul_of_nonneg_right (not_lt.1 c) η0.le
    linarith [b.2]
  have h3 : (2023 : ℤ) < k := by exact_mod_cast h1
  have h4 : k < 2025 := by exact_mod_cast h2
  rw [show k = 2024 by omega]; norm_num

/-- Some library of the supporting statements: only the fields that a proof sets are used. -/
noncomputable def someLibs : NSOrbit.ArithLibsV5 := by
  constructor <;> intros <;> first
    | exact (0 : ℝ) | exact Float64Val.nan | exact (Float64Val.nan, Float64Val.nan) | exact (0 : ℂ)

/-- The radius is never below 0. -/
theorem pair_radius_nonneg (M : ArithModel) {f : Float64Val} (hf : NonNegOrInf f) :
    NonNegOrInf (pair_radius M f) := by
  have h1 : ∀ x : ℝ, 0 ≤ x → NonNegOrInf (lit M x) := fun x hx => by
    unfold lit roundRNVal
    split_ifs with h1 h2
    · exact ⟨by simp, fun _ => rn_nonneg M hx⟩
    · exact ⟨by simp, fun h => h.elim⟩
    · have h0 : x = 0 := le_antisymm (le_of_not_gt h2) hx
      rw [h0, rn_zero, abs_zero] at h1
      exact absurd omegaMax_nonneg h1
  exact nonNegOrInf_add_rn M (nonNegOrInf_mul_rn M hf (h1 _ (by positivity))) (h1 _ (by positivity))

/-- What the radius pays for. `m` and `w` are midpoint and radius of the ball, `h` and `l` the two words, `y` a number
that is not below `|x - h - l|` for any `x` of the ball, `f` the double made from `y`. -/
theorem pair_radius_covers (M : ArithModel) {x m w y : ℝ} {h l f : Float64Val} (hx : |x - m| ≤ w)
    (hh : h.IsFin) (hl : l.IsFin) (upper : ∀ t : ℝ, |t - m| ≤ w → |t - h.val - l.val| ≤ y)
    (hf : f ∈ float_nonneg y) (fin : (pair_radius M f).IsFin) :
    |x - h.val - l.val| + 2 * etaMin ≤ (pair_radius M f).val ∧ 2024 * etaMin ≤ (pair_radius M f).val ∧
      (1 + 4 * u) * |x - h.val - l.val| ≤ (pair_radius M f).val := by
  have η0 : 0 < etaMin := etaMin_pos
  have u0 : 0 ≤ u := u_nonneg
  have w0 : 0 ≤ w := le_trans (abs_nonneg _) hx
  -- `y` is not below `|m - h - l| + w`
  have ymid : |m - h.val - l.val| + w ≤ y := by
    have a := upper (m + w) (by rw [add_sub_cancel_left, abs_of_nonneg w0])
    have b := upper (m - w) (by rw [show m - w - m = -w by ring, abs_neg, abs_of_nonneg w0])
    have a' := abs_le.1 a
    have b' := abs_le.1 b
    have : |m - h.val - l.val| ≤ y - w := abs_le.2 ⟨by linarith [b'.1, a'.1], by linarith [a'.2, b'.2]⟩
    linarith
  have dy : |x - h.val - l.val| ≤ y := upper x hx
  have y0 : 0 ≤ y := le_trans (abs_nonneg _) dy
  -- the operations are finite
  have mfin : (M.mul_rn f (lit M (1 + 2 ^ (-50 : ℤ)))).IsFin := (add_rn_isFin_args M fin).1
  have tfin : (lit M (1 / 10 ^ 320)).IsFin := (add_rn_isFin_args M fin).2
  have ffin : f.IsFin := (mul_rn_isFin_args M mfin).1
  have tval : (lit M (1 / 10 ^ 320)).val = 2024 * etaMin := by
    rw [← rn_tiny M]; exact roundRNVal_val M tfin
  have f0 : 0 ≤ f.val := hf.1.2 ffin
  have mval : (M.mul_rn f (lit M (1 + 2 ^ (-50 : ℤ)))).val = M.rn (f.val * (1 + 2 ^ (-50 : ℤ))) := by
    rw [mul_rn_val M mfin, lit_one_add_8u]; rfl
  have m0 : 0 ≤ (M.mul_rn f (lit M (1 + 2 ^ (-50 : ℤ)))).val := by
    rw [mval]; exact rn_nonneg M (mul_nonneg f0 (by positivity))
  have rval : (pair_radius M f).val =
      M.rn ((M.mul_rn f (lit M (1 + 2 ^ (-50 : ℤ)))).val + 2024 * etaMin) := by
    unfold pair_radius at fin ⊢
    rw [add_rn_val M fin, tval]
  -- at least `2024 etaMin`
  have tiny_dbl : IsFloat64Unbounded (2024 * etaMin) := by
    have e : ((2024 : ℤ) : ℝ) * (2 : ℝ) ^ (-1074 : ℤ) = 2024 * etaMin := by unfold etaMin; norm_num
    rw [← e]; exact isFloat64Unbounded_dyadic (by norm_num) le_rfl
  have big : 2024 * etaMin ≤ (pair_radius M f).val := by
    rw [rval]; exact le_rn_of_le M tiny_dbl (by linarith)
  -- the supporting theorem
  have two : |x - h.val - l.val| + 2 * etaMin ≤ (pair_radius M f).val := by
    classical
    obtain ⟨r, hr, req⟩ := exists_finite_of_isFin fin
    rcases h with ⟨hv, hv'⟩ | _ | _ | _
    case posInf | negInf | nan => exact hh.elim
    rcases l with ⟨lv, lv'⟩ | _ | _ | _
    case posInf | negInf | nan => exact hl.elim
    let L : ArithLibsV5 := { someLibs with
      arbUpper := fun p => if p = (|m - hv - lv|, w) then y else p.1 + p.2
      arbFloat := fun z => if z = y then f.val else z }
    let A : ArbOps :=
      { subFloat := fun _ v k => (v.1 - k, v.2)
        absBall := fun v => (|v.1|, v.2)
        div := fun _ v z => (v.1 / z.1, (v.2 + |v.1|) / (|z.1| - z.2))
        cosPi := fun _ _ => (0, 1)
        sinPi := fun _ _ => (0, 1) }
    have contain : ArbOpsContain A := by
      refine ⟨fun _ v k t ht => ?_, fun v t ht => ?_, fun _ v z a b hz ha hb => ?_, fun _ v t _ => ?_,
        fun _ v t _ => ?_⟩
      · change |t - k - (v.1 - k)| ≤ v.2
        rw [show t - k - (v.1 - k) = t - v.1 by ring]; exact ht
      · exact (abs_abs_sub_abs_le_abs_sub _ _).trans ht
      · change |a / b - v.1 / z.1| ≤ (v.2 + |v.1|) / (|z.1| - z.2)
        have hz' : z.2 < |z.1| := by
          have := not_le.1 hz; rwa [zero_sub, abs_neg] at this
        change |a - v.1| ≤ v.2 at ha
        change |b - z.1| ≤ z.2 at hb
        have z2 : 0 ≤ z.2 := le_trans (abs_nonneg _) hb
        have v2 : 0 ≤ v.2 := le_trans (abs_nonneg _) ha
        have z0 : z.1 ≠ 0 := fun c => by rw [c, abs_zero] at hz'; linarith
        have z1 : 0 < |z.1| := abs_pos.2 z0
        have blow : |z.1| - z.2 ≤ |b| := by
          have := abs_sub_abs_le_abs_sub z.1 b
          rw [abs_sub_comm] at this
          linarith
        have d0 : 0 < |z.1| - z.2 := by linarith
        have b0 : b ≠ 0 := fun c => by rw [c, abs_zero] at blow; linarith
        have e : a / b - v.1 / z.1 = ((a - v.1) * z.1 + v.1 * (z.1 - b)) / z.1 / b := by
          field_simp; ring
        rw [e, abs_div, abs_div]
        have num : |(a - v.1) * z.1 + v.1 * (z.1 - b)| / |z.1| ≤ v.2 + |v.1| := by
          rw [div_le_iff₀ z1]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_sub_comm z.1 b, add_mul]
          exact add_le_add (mul_le_mul_of_nonneg_right ha z1.le)
            (mul_le_mul_of_nonneg_left (hb.trans hz'.le) (abs_nonneg _))
        exact div_le_div₀ (add_nonneg v2 (abs_nonneg _)) num d0 blow
      · change |Real.cos (Real.pi * t) - 0| ≤ 1
        rw [sub_zero]; exact Real.abs_cos_le_one _
      · change |Real.sin (Real.pi * t) - 0| ≤ 1
        rw [sub_zero]; exact Real.abs_sin_le_one _
    have up : ∀ mid rad : ℝ, 0 ≤ rad → ∀ t : ℝ, |t - mid| ≤ rad → t ≤ L.arbUpper (mid, rad) := by
      intro mid rad _ t ht
      change t ≤ if (mid, rad) = (|m - hv - lv|, w) then y else mid + rad
      have t' := (abs_le.1 ht).2
      split_ifs with c
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj c
        change |m - hv - lv| + rad ≤ y at ymid
        linarith
      · linarith
    have flt : ∀ z : ℝ, ((2 : ℝ) ^ (-1022 : ℤ) ≤ |z| → |L.arbFloat z - z| ≤ 2 * u * |z|) ∧
        (|z| < (2 : ℝ) ^ (-1022 : ℤ) → |L.arbFloat z - z| ≤ etaMin) := by
      intro z
      change (_ → |(if z = y then f.val else z) - z| ≤ _) ∧ (_ → |(if z = y then f.val else z) - z| ≤ _)
      split_ifs with c
      swap
      · rw [sub_self, abs_zero]
        exact ⟨fun _ => mul_nonneg (mul_nonneg zero_le_two u0) (abs_nonneg _), fun _ => η0.le⟩
      subst c
      have b := hf.2 ffin
      have eta_u : 2 * u * (2 : ℝ) ^ (-1022 : ℤ) = etaMin := by
        have := etaMin_half_eq_u_mul; linarith
      rw [abs_of_nonneg y0]
      refine ⟨fun c => b.trans (max_le le_rfl ?_), fun c => b.trans (max_le ?_ le_rfl)⟩
      · rw [← eta_u]; exact mul_le_mul_of_nonneg_left c (by linarith)
      · rw [← eta_u]; exact mul_le_mul_of_nonneg_left c.le (by linarith)
    have rad : arbPairRad M L A 0 (m, w) (.finite hv hv') (.finite lv lv') = .finite r hr := by
      have e1 : L.arbUpper (A.absBall (A.subFloat 0 (A.subFloat 0 (m, w) hv) lv)) = y := by
        change (if (|m - hv - lv|, w) = (|m - hv - lv|, w) then y else _) = y
        rw [if_pos rfl]
      have e2 : L.arbFloat y = f.val := by
        change (if y = y then f.val else y) = f.val
        rw [if_pos rfl]
      have e3 : heldOfReal f.val = f := by
        obtain ⟨fv, hfv, rfl⟩ := exists_finite_of_isFin ffin
        exact dif_pos hfv
      have e4 : float64OneAddPow2Neg50 = lit M (1 + 2 ^ (-50 : ℤ)) := (lit_one_add_8u M).symm
      have e5 : heldRat M (1 / 10 ^ 320) = lit M (1 / 10 ^ 320) := by
        unfold heldRat lit; push_cast; rfl
      change M.add_rn (M.mul_rn (heldOfReal (L.arbFloat (L.arbUpper _))) float64OneAddPow2Neg50)
        (heldRat M (1 / 10 ^ 320)) = _
      rw [e1, e2, e3, e4, e5]
      exact req
    have old := rnd_31 M L A 0 (m, w) x (.finite hv hv') (.finite lv lv') r hr up flt contain hx trivial trivial rad
    rw [req]
    exact old
  refine ⟨two, big, ?_⟩
  -- the factor `1 + 4u`
  rcases le_or_gt |x - h.val - l.val| ((2 : ℝ) ^ (-1022 : ℤ)) with c | c
  · have : 4 * u * |x - h.val - l.val| ≤ 2 * etaMin := by
      have e : 4 * u * (2 : ℝ) ^ (-1022 : ℤ) = 2 * etaMin := by
        have := etaMin_half_eq_u_mul; linarith
      rw [← e]; exact mul_le_mul_of_nonneg_left c (by linarith)
    linarith
  have ylarge : (2 : ℝ) ^ (-1022 : ℤ) ≤ y := c.le.trans dy
  have eta_u : 2 * u * (2 : ℝ) ^ (-1022 : ℤ) = etaMin := by
    have := etaMin_half_eq_u_mul; linarith
  have flow : (1 - 2 * u) * y ≤ f.val := by
    have b := hf.2 ffin
    rw [max_eq_left (by rw [← eta_u]; exact mul_le_mul_of_nonneg_left ylarge (by linarith))] at b
    have := (abs_le.1 b).1
    linarith
  have usmall : u ≤ 1 / 1000000 := by
    rw [show u = (2 : ℝ) ^ (-53 : ℤ) from rfl]; norm_num
  have e8 : (1 : ℝ) + 2 ^ (-50 : ℤ) = 1 + 8 * u := by
    rw [show u = (2 : ℝ) ^ (-53 : ℤ) from rfl]; norm_num
  have k1 : y ≤ f.val * (1 + 8 * u) := by
    have : y ≤ (1 - 2 * u) * y * (1 + 8 * u) := by
      have : (1 : ℝ) ≤ (1 - 2 * u) * (1 + 8 * u) := by nlinarith
      nlinarith
    exact this.trans (mul_le_mul_of_nonneg_right flow (by linarith))
  have mlow : (1 - u) * ((1 - 2 * u) * y * (1 + 8 * u)) ≤ (M.mul_rn f (lit M (1 + 2 ^ (-50 : ℤ)))).val := by
    rw [mval, e8]
    refine le_trans ?_ (rn_ge_of_normal M (ylarge.trans k1))
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right flow (by linarith)) (by linarith)
  have mr : (M.mul_rn f (lit M (1 + 2 ^ (-50 : ℤ)))).val ≤ (pair_radius M f).val := by
    rw [rval]
    exact le_rn_of_le M (by rw [mval]; exact M.rn_mem _) (by linarith)
  have fac : (1 + 4 * u) ≤ (1 - u) * ((1 - 2 * u) * (1 + 8 * u)) := by
    nlinarith [mul_le_mul_of_nonneg_left usmall u0, pow_nonneg u0 3]
  calc (1 + 4 * u) * |x - h.val - l.val| ≤ (1 + 4 * u) * y := mul_le_mul_of_nonneg_left dy (by linarith)
    _ ≤ (1 - u) * ((1 - 2 * u) * (1 + 8 * u)) * y := mul_le_mul_of_nonneg_right fac y0
    _ = (1 - u) * ((1 - 2 * u) * y * (1 + 8 * u)) := by ring
    _ ≤ _ := mlow.trans mr

/-! ### `ball_pair` -/

/-- `bounds.arb_tables.ball_pair`, lines 16-21. `v` is the Arb ball. `h` and `l` are the doubles made from the midpoints of
`v` and of `v - h`: nothing is assumed about them. `y` is the upper end of `|v - h - l|` computed by Arb (a bound of
`|x - h - l|` for all `x` of `v`), `f` the double made from `y`. If `h` or `l` is infinite or "not a number", so is the
upper end that Arb computes, and `f` is not finite: this is a fact of FLINT arithmetic with infinities, named under
Assumes on the page (`arb_tables.md`, `ball_pair`; also `orbit/tables.md`, `arb_to_ball`). It is part of this model of
the library calls; only the conclusion "a finite radius implies finite words" uses it. -/
noncomputable irreducible_def ball_pair (M : ArithModel) (v : Arb) : Prog RealBall := do
  let h ← (Prog.any fun _ => True : Prog Float64Val)
  let l ← (Prog.any fun _ => True : Prog Float64Val)
  let y ← (Prog.any fun y => ∀ x, v.Contains x → |x - h.val - l.val| ≤ y : Prog ℝ)
  let f ← (Prog.any fun f => f ∈ float_nonneg y ∧ (¬ (h.IsFin ∧ l.IsFin) → ¬ f.IsFin) : Prog Float64Val)
  pure ⟨h, l, pair_radius M f⟩

/-- For any two words there is a result with these words. -/
theorem ball_pair.exists_words (M : ArithModel) (v : Arb) (h l : Float64Val) :
    ∃ r, r ∈ ball_pair M v ∧ r.hi = h ∧ r.lo = l := by
  set y := |v.mid - h.val - l.val| + v.rad with hy
  have bound : ∀ x, v.Contains x → |x - h.val - l.val| ≤ y := fun x hx => by
    have e : x - h.val - l.val = (v.mid - h.val - l.val) + (x - v.mid) := by ring
    rw [e]; exact (abs_add_le _ _).trans (add_le_add le_rfl hx)
  have y0 : 0 ≤ y := add_nonneg (abs_nonneg _) v.rad_nonneg
  obtain ⟨f, hf⟩ : ∃ f, f ∈ float_nonneg y ∧ (¬ (h.IsFin ∧ l.IsFin) → ¬ f.IsFin) := by
    by_cases fin : h.IsFin ∧ l.IsFin
    · exact ⟨lit M y, lit_mem_float_nonneg M y0, fun c => (c fin).elim⟩
    · exact ⟨.posInf, ⟨⟨by simp, fun c => c.elim⟩, fun c => c.elim⟩, fun _ c => c⟩
  refine ⟨⟨h, l, pair_radius M f⟩, ?_, rfl, rfl⟩
  rw [ball_pair_def]
  exact ⟨h, trivial, l, trivial, y, bound, f, hf, rfl⟩

theorem ball_pair.exists_result (M : ArithModel) (v : Arb) : ∃ r, r ∈ ball_pair M v :=
  let ⟨r, hr, _⟩ := ball_pair.exists_words M v float64Zero float64Zero
  ⟨r, hr⟩

/-- `ball_pair`.
1. The radius is not negative and not `-∞`; if it is finite, it is at least `2024 etaMin`, and `h`, `l` are finite.
2. If the three numbers are finite, the radius exceeds the distance by at least `2 etaMin`, for every `x` of the ball;
   it is also at least `(1 + 4u)` times the distance. Nothing is claimed about the size of `l`. -/
theorem ball_pair.contract (M : ArithModel) (v : Arb) (r : RealBall) (out : r ∈ ball_pair M v) :
    (NonNegOrInf r.rad ∧ (r.rad.IsFin → 2024 * etaMin ≤ r.rad.val) ∧ (r.rad.IsFin → r.hi.IsFin ∧ r.lo.IsFin)) ∧
    (r.hi.IsFin → r.lo.IsFin → r.rad.IsFin → ∀ x, v.Contains x →
      |x - (r.hi.val + r.lo.val)| + 2 * etaMin ≤ r.rad.val ∧
      (1 + 4 * u) * |x - r.hi.val - r.lo.val| ≤ r.rad.val) := by
  rw [ball_pair_def] at out
  obtain ⟨h, -, l, -, y, bound, f, ⟨hf, words⟩, rfl⟩ := out
  have mid : v.Contains v.mid := by
    change |v.mid - v.mid| ≤ v.rad
    rw [sub_self, abs_zero]; exact v.rad_nonneg
  refine ⟨⟨pair_radius_nonneg M hf.1, fun fin => ?_, fun fin => ?_⟩, fun hh hl fin x hx => ?_⟩
  · have η0 : 0 < etaMin := etaMin_pos
    have mfin : (M.mul_rn f (lit M (1 + 2 ^ (-50 : ℤ)))).IsFin := (add_rn_isFin_args M fin).1
    have tfin : (lit M (1 / 10 ^ 320)).IsFin := (add_rn_isFin_args M fin).2
    have m0 := (nonNegOrInf_mul_rn M hf.1 (show NonNegOrInf (lit M (1 + 2 ^ (-50 : ℤ))) by
      rw [lit_one_add_8u]; exact ⟨by simp, fun _ => by change (0 : ℝ) ≤ 1 + 2 ^ (-50 : ℤ); positivity⟩)).2 mfin
    have tval : (lit M (1 / 10 ^ 320)).val = 2024 * etaMin := by
      rw [← rn_tiny M]; exact roundRNVal_val M tfin
    have tiny_dbl : IsFloat64Unbounded (2024 * etaMin) := by
      rw [← tval]
      obtain ⟨tv, htv, e⟩ := exists_finite_of_isFin tfin
      rw [e]; exact htv.1
    unfold pair_radius at fin ⊢
    rw [add_rn_val M fin, tval]
    exact le_rn_of_le M tiny_dbl (by linarith)
  · have ffin : f.IsFin := (mul_rn_isFin_args M (add_rn_isFin_args M fin).1).1
    by_contra c
    exact words c ffin
  · have c := pair_radius_covers M (m := v.mid) (w := v.rad) (x := x) hx hh hl bound hf fin
    refine ⟨?_, c.2.2⟩
    rw [sub_add_eq_sub_sub]; exact c.1

/-! ### The common error of a band table -/

/-- `TABLE_KAPPA` (line 13), also `TABLE_REL_ERR` of `orbit/polynomials.py:24`: the double `2^-104`. -/
noncomputable def table_kappa (M : ArithModel) : Float64Val := lit M (2 ^ (-104 : ℤ))

/-- Lines 39-40, and `orbit/cell_grid.py:192-193`: `h` the high words and `rad` the radii of all entries.
`y = RN(RN(κ |h|) (1 - 8u))`, `z` the largest of all `RN(rad - y)` and 0, `eta = RN(z (1 + 8u))`. The maximum of
NumPy is read as `torch.max` of `Common/Assumptions.lean`: it hands on "not a number", and without entries there is no
result. -/
noncomputable irreducible_def band_eta (M : ArithModel) {ι : Type} [Fintype ι] (h rad : ι → Float64Val) :
    Prog Float64Val := do
  let c ← Prog.each fun i => Assume.torch.maximum
    (M.sub_rn (rad i) (M.mul_rn (M.mul_rn (table_kappa M) (h i).abs) (lit M (1 - 2 ^ (-50 : ℤ))))) float64Zero
  let z ← Assume.torch.max fun k => c ((Fintype.equivFin ι).symm k)
  pure (M.mul_rn z (lit M (1 + 2 ^ (-50 : ℤ))))

theorem band_eta.exists_result (M : ArithModel) {ι : Type} [Fintype ι] [Nonempty ι] (h rad : ι → Float64Val) :
    ∃ e, e ∈ band_eta M h rad := by
  rw [band_eta_def]
  refine Prog.exists_bind (Prog.exists_each fun i => Assume.torch.exists_maximum _ _) fun c _ => ?_
  refine Prog.exists_bind (Assume.torch.exists_max Fintype.card_pos _) fun z _ => ?_
  exact Prog.exists_pure _

private lemma le_nan_false (a : Float64Val) : ¬ Float64Val.le .nan a := by cases a <;> exact id

private lemma max_two {a b r : Float64Val} (h : r ∈ Assume.torch.maximum a b) :
    (r = a ∨ r = b) ∧ (r = .nan ∨ a.le r ∧ b.le r) := by
  obtain ⟨⟨i, hi⟩, c⟩ := h
  refine ⟨?_, c.imp id fun c => ⟨c 0, c 1⟩⟩
  fin_cases i <;> simp [hi]

open Classical in
/-- What the pages `band_table` (conclusion 3) and `CellGrid.table` (conclusion 2) say of `eta`: with `e* = 0` if
`|lo| ≤ u |h|` for all entries and `e* = etaMin/2` otherwise, `RN(eta (1 + 8u)) ≥ (1 + 2u) η₀ + e*` for an `η₀ ≥ 0`
with `|T - (h + lo)| ≤ 2^-104 |h| + η₀` (so also for the smallest such number). `BandTable.Of` is weaker: it has no
`e*`. -/
def EtaReserve (M : ArithModel) {ι : Type} (h lo : ι → Float64Val) (T : ι → ℝ) (eta : Float64Val) : Prop :=
  ∃ η₀ : ℝ, 0 ≤ η₀ ∧ (∀ i, |T i - (h i).val - (lo i).val| ≤ 2 ^ (-104 : ℤ) * |(h i).val| + η₀) ∧
    (1 + 2 * u) * η₀ + (if ∀ i, |(lo i).val| ≤ u * |(h i).val| then 0 else etaMin / 2) ≤
      M.rn (eta.val * (1 + 2 ^ (-50 : ℤ)))

/-- It stays true for a part of the entries (conclusion 4 of both pages). -/
theorem EtaReserve.part {M : ArithModel} {ι J : Type} {h lo : ι → Float64Val} {T : ι → ℝ} {eta : Float64Val}
    (r : EtaReserve M h lo T eta) (pick : J → ι) :
    EtaReserve M (fun j => h (pick j)) (fun j => lo (pick j)) (fun j => T (pick j)) eta := by
  classical
  obtain ⟨η₀, η00, all, top⟩ := r
  refine ⟨η₀, η00, fun j => all (pick j), le_trans (add_le_add le_rfl ?_) top⟩
  split_ifs with p q q
  · exact le_rfl
  · exact div_nonneg etaMin_nonneg zero_le_two
  · exact absurd (fun j => q (pick j)) p
  · exact le_rfl

theorem etaReserve_of (M : ArithModel) {ι : Type} {h lo : ι → Float64Val} {T : ι → ℝ} {eta : Float64Val}
    {η₀ e : ℝ} (η00 : 0 ≤ η₀) (e01 : e = 0 ∨ e = etaMin / 2)
    (ez : (∀ i, |(lo i).val| ≤ u * |(h i).val|) → e = 0)
    (top : (1 + 2 * u) * η₀ + e ≤ M.rn (eta.val * (1 + 2 ^ (-50 : ℤ))))
    (parts : ∀ i, |(lo i).val| ≤ u * |(h i).val| + e ∧
      |T i - (h i).val - (lo i).val| ≤ 2 ^ (-104 : ℤ) * |(h i).val| + η₀) : EtaReserve M h lo T eta := by
  classical
  refine ⟨η₀, η00, fun i => (parts i).2, ?_⟩
  split_ifs with all
  · rwa [ez all] at top
  rcases e01 with z | z
  · exact absurd (fun i => by have := (parts i).1; rwa [z, add_zero] at this) all
  · rwa [z] at top

/-- What the common error `eta` covers. `T` are the exact numbers. The hypotheses on the entries are what the tests of
the program and the radii of the pairs give: `h` finite and `|l| ≤ RN(u |h|)` (`arith/balls.py:278-283`,
`orbit/cell_grid.py:32-42`), radius not negative, and a finite radius exceeds `|T - h - l|` by `2 etaMin` and is at least
`2024 etaMin` (`ball_pair`, `arb_to_ball`). -/
theorem band_eta.contract (M : ArithModel) {ι : Type} [Fintype ι] (h lo rad : ι → Float64Val) (T : ι → ℝ)
    (eta : Float64Val) (h_fin : ∀ i, (h i).IsFin) (low : ∀ i, NormalisedTest M (h i) (lo i))
    (rad0 : ∀ i, NonNegOrInf (rad i))
    (reserve : ∀ i, (rad i).IsFin →
      |T i - (h i).val - (lo i).val| + 2 * etaMin ≤ (rad i).val ∧ 2024 * etaMin ≤ (rad i).val)
    (out : eta ∈ band_eta M h rad) (eta_fin : eta.IsFin) :
    0 ≤ eta.val ∧
    (∀ i, |T i - (h i).val - (lo i).val| ≤ 2 ^ (-104 : ℤ) * |(h i).val| + eta.val) ∧
    ∃ η₀ e : ℝ, 0 ≤ η₀ ∧ (e = 0 ∨ e = etaMin / 2) ∧ ((∀ i, |(lo i).val| ≤ u * |(h i).val|) → e = 0) ∧
      (1 + 2 * u) * η₀ + e ≤ M.rn (eta.val * (1 + 2 ^ (-50 : ℤ))) ∧
      (∀ η' : ℝ, 0 ≤ η' → (∀ i, |T i - (h i).val - (lo i).val| ≤ 2 ^ (-104 : ℤ) * |(h i).val| + η') → η₀ ≤ η') ∧
      ∀ i, (lo i).IsFin ∧ |(lo i).val| ≤ 2 * u * |(h i).val| ∧ |(lo i).val| ≤ u * |(h i).val| + e ∧
        |T i - (h i).val - (lo i).val| ≤ 2 ^ (-104 : ℤ) * |(h i).val| + η₀ := by
  classical
  have η0 : 0 < etaMin := etaMin_pos
  have u0 : 0 ≤ u := u_nonneg
  have uv : u = (2 : ℝ) ^ (-53 : ℤ) := rfl
  have usmall : u ≤ 1 / 1000000 := by rw [uv]; norm_num
  have e8 : (1 : ℝ) + 2 ^ (-50 : ℤ) = 1 + 8 * u := by rw [uv]; norm_num
  have eta_u : 2 * u * (2 : ℝ) ^ (-1022 : ℤ) = etaMin := by
    have := etaMin_half_eq_u_mul; linarith
  have κdbl : IsFloat64 ((2 : ℝ) ^ (-104 : ℤ)) := isFloat64_zpow (by norm_num) (by norm_num)
  have κeq : table_kappa M = .finite _ κdbl := roundRNVal_eq_self M κdbl
  have one_le : (1 : ℝ) ≤ omegaMax := le_trans (by norm_num) two_le_omegaMax
  have m8dbl : IsFloat64 (1 - (2 : ℝ) ^ (-50 : ℤ)) := RoundingProductsAux.isFloat64_one_sub_pow2_neg50
  have m8eq : lit M (1 - 2 ^ (-50 : ℤ)) = .finite _ m8dbl := roundRNVal_eq_self M m8dbl
  have p8dbl : IsFloat64 (1 + (2 : ℝ) ^ (-50 : ℤ)) := RoundingProductsAux.isFloat64_one_add_pow2_neg50
  have p8eq : lit M (1 + 2 ^ (-50 : ℤ)) = .finite _ p8dbl := roundRNVal_eq_self M p8dbl
  -- growth by the factor `1 + 8u`
  have grow : ∀ a : ℝ, IsFloat64Unbounded a → 0 ≤ a → a ≤ M.rn (a * (1 + 2 ^ (-50 : ℤ))) := fun a ha a0 =>
    le_rn_of_le M ha (le_mul_of_one_le_right a0 (by rw [e8]; linarith))
  have grow4 : ∀ a : ℝ, (2 : ℝ) ^ (-1022 : ℤ) ≤ a → (1 + 4 * u) * a ≤ M.rn (a * (1 + 2 ^ (-50 : ℤ))) := by
    intro a ha
    have a0 : 0 ≤ a := le_trans (by positivity) ha
    have h1 : a ≤ a * (1 + 2 ^ (-50 : ℤ)) := le_mul_of_one_le_right a0 (by rw [e8]; linarith)
    refine le_trans ?_ (rn_ge_of_normal M (ha.trans h1))
    rw [e8, show (1 - u) * (a * (1 + 8 * u)) = ((1 - u) * (1 + 8 * u)) * a by ring]
    exact mul_le_mul_of_nonneg_right (by nlinarith) a0
  rw [band_eta_def] at out
  obtain ⟨c, hc, z, hz, rfl⟩ := out
  have zfin : z.IsFin := (mul_rn_isFin_args M eta_fin).1
  have zmax : ∀ i, (c i).le z := by
    intro i
    rcases hz.2 with h | h
    · rw [h] at zfin; exact zfin.elim
    · simpa using h (Fintype.equivFin ι i)
  have z0 : 0 ≤ z.val := by
    obtain ⟨k, hk⟩ := hz.1
    have m := max_two (hc ((Fintype.equivFin ι).symm k))
    change z = c ((Fintype.equivFin ι).symm k) at hk
    rw [← hk] at m
    rcases m.2 with h | h
    · rw [h] at zfin; exact zfin.elim
    · obtain ⟨zv, hzv, rfl⟩ := exists_finite_of_isFin zfin
      exact h.2
  set eta := M.mul_rn z (lit M (1 + 2 ^ (-50 : ℤ))) with heta
  have etaval : eta.val = M.rn (z.val * (1 + 2 ^ (-50 : ℤ))) := by
    rw [heta, mul_rn_val M eta_fin, p8eq]; rfl
  have zdbl : IsFloat64Unbounded z.val := isFloat64Unbounded_val zfin
  have z_eta : z.val ≤ eta.val := by rw [etaval]; exact grow _ zdbl z0
  have eta0 : 0 ≤ eta.val := z0.trans z_eta
  have etadbl : IsFloat64Unbounded eta.val := isFloat64Unbounded_val eta_fin
  set top := M.rn (eta.val * (1 + 2 ^ (-50 : ℤ))) with htop
  have eta_top : eta.val ≤ top := grow _ etadbl eta0
  -- one entry
  have entry : ∀ i, (rad i).IsFin ∧
      ∀ X : ℝ, X = (rad i).val - M.rn (M.rn (2 ^ (-104 : ℤ) * |(h i).val|) * (1 - 2 ^ (-50 : ℤ))) →
        0 < X → X ≤ eta.val ∧ ((2 : ℝ) ^ (-1022 : ℤ) ≤ X → (1 + 2 * u) * X ≤ top) := by
    intro i
    obtain ⟨hv, hhv, he⟩ := exists_finite_of_isFin (h_fin i)
    have κh : 0 ≤ (2 : ℝ) ^ (-104 : ℤ) * |hv| := mul_nonneg (by positivity) (abs_nonneg _)
    have κh_le : (2 : ℝ) ^ (-104 : ℤ) * |hv| ≤ omegaMax := by
      refine le_trans ?_ hhv.2
      exact mul_le_of_le_one_left (abs_nonneg _) (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num))
    have a1 := lit_val M (x := 2 ^ (-104 : ℤ) * |hv|) (by rwa [abs_of_nonneg κh])
    have habs : (h i).abs = .finite |hv| (isFloat64_abs hhv) := by rw [he]; rfl
    have s1 : M.mul_rn (table_kappa M) (h i).abs = lit M (2 ^ (-104 : ℤ) * |hv|) := by
      rw [κeq, habs, mul_rn_fin]
    obtain ⟨a, ha, ae⟩ := exists_finite_of_isFin a1.1
    have aval : a = M.rn (2 ^ (-104 : ℤ) * |hv|) := by
      have := a1.2; rw [ae] at this; exact this
    have a0 : 0 ≤ a := by rw [aval]; exact rn_nonneg M κh
    have am0 : 0 ≤ a * (1 - 2 ^ (-50 : ℤ)) := mul_nonneg a0 (by norm_num)
    have am_le : a * (1 - 2 ^ (-50 : ℤ)) ≤ a := mul_le_of_le_one_right a0 (sub_le_self _ (by positivity))
    have b1 := lit_val M (x := a * (1 - 2 ^ (-50 : ℤ)))
      (by rw [abs_of_nonneg am0]; exact am_le.trans (le_trans (le_abs_self a) ha.2))
    have s2 : M.mul_rn (M.mul_rn (table_kappa M) (h i).abs) (lit M (1 - 2 ^ (-50 : ℤ))) =
        lit M (a * (1 - 2 ^ (-50 : ℤ))) := by
      rw [s1, ae, m8eq, mul_rn_fin]
    obtain ⟨y, hy, ye⟩ := exists_finite_of_isFin b1.1
    have yval : y = M.rn (a * (1 - 2 ^ (-50 : ℤ))) := by
      have := b1.2; rw [ye] at this; exact this
    have y0 : 0 ≤ y := by rw [yval]; exact rn_nonneg M am0
    have ya : y ≤ a := by rw [yval]; exact rn_le_of_le M ha.1 am_le
    have m := max_two (hc i)
    rw [s2, ye] at m
    -- the radius is finite
    have cfin : (c i).IsFin ∧ (rad i).IsFin := by
      have le_z := zmax i
      obtain ⟨zv, hzv, ze⟩ := exists_finite_of_isFin zfin
      rw [ze] at le_z
      rcases m.2 with hn | ⟨h1, h2⟩
      · rw [hn] at le_z; exact (le_nan_false _ le_z).elim
      have cfin : (c i).IsFin := by
        rcases hci : c i with ⟨v, hv⟩ | _ | _ | _
        · trivial
        · rw [hci] at le_z; exact le_z.elim
        · rw [hci] at h2; exact h2.elim
        · rw [hci] at le_z; exact le_z.elim
      refine ⟨cfin, ?_⟩
      obtain ⟨cv, hcv, ce⟩ := exists_finite_of_isFin cfin
      rw [ce] at h1
      rcases hr : rad i with ⟨rv, hrv⟩ | _ | _ | _
      · trivial
      · rw [hr, M.sub_rn_eq] at h1; exact h1.elim
      · exact ((rad0 i).1 hr).elim
      · rw [hr, M.sub_rn_eq] at h1; exact h1.elim
    refine ⟨cfin.2, fun X hX X0 => ?_⟩
    obtain ⟨rv, hrv, re⟩ := exists_finite_of_isFin cfin.2
    have r0 : 0 ≤ rv := by have := (rad0 i).2 cfin.2; rwa [re] at this
    have hval : (h i).val = hv := by rw [he]; rfl
    have rval : (rad i).val = rv := by rw [re]; rfl
    have X_eq : X = rv - y := by rw [hX, hval, ← aval, ← yval, rval]
    have diff : |rv - y| ≤ omegaMax := by
      have h1 : y ≤ omegaMax := le_trans (le_abs_self y) hy.2
      have h2 : rv ≤ omegaMax := le_trans (le_abs_self rv) hrv.2
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have d := lit_val M diff
    have s3 : M.sub_rn (rad i) (.finite y hy) = lit M (rv - y) := by rw [re, sub_rn_fin]
    rw [s3] at m
    have xc : M.rn X ≤ (c i).val := by
      rcases m.2 with hn | ⟨h1, -⟩
      · have := cfin.1; rw [hn] at this; exact this.elim
      obtain ⟨cv, hcv, ce⟩ := exists_finite_of_isFin cfin.1
      obtain ⟨dv, hdv, de⟩ := exists_finite_of_isFin d.1
      have e : dv = M.rn (rv - y) := by have := d.2; rw [de] at this; exact this
      rw [ce, de] at h1
      rw [ce, X_eq, ← e]; exact h1
    have cz : (c i).val ≤ z.val := by
      have le_z := zmax i
      obtain ⟨cv, hcv, ce⟩ := exists_finite_of_isFin cfin.1
      obtain ⟨zv, hzv, ze⟩ := exists_finite_of_isFin zfin
      rw [ce, ze] at le_z
      rw [ce, ze]; exact le_z
    have Xz : M.rn X ≤ z.val := xc.trans cz
    rcases lt_or_ge X ((2 : ℝ) ^ (-1022 : ℤ)) with small | large
    · have exact_diff : IsFloat64Unbounded (rv + -y) :=
        isFloat64Unbounded_add_of_small hrv.1 (isFloat64Unbounded_neg hy.1)
          (by rw [← sub_eq_add_neg, ← X_eq, abs_of_pos X0]; exact small)
      have rx : M.rn X = X := by
        rw [X_eq, sub_eq_add_neg]; exact rn_of_unbounded M exact_diff
      exact ⟨(rx ▸ Xz).trans z_eta, fun c => absurd c (not_le.2 small)⟩
    have rxn : (2 : ℝ) ^ (-1022 : ℤ) ≤ M.rn X := le_rn_of_le M (isFloat64Unbounded_zpow (by norm_num)) large
    have rxl : (1 - u) * X ≤ M.rn X := rn_ge_of_normal M large
    have zn : (2 : ℝ) ^ (-1022 : ℤ) ≤ z.val := rxn.trans Xz
    have g := grow4 z.val zn
    rw [← etaval] at g
    have Xeta : X ≤ eta.val := by
      have h1 : X ≤ (1 + 4 * u) * ((1 - u) * X) := by
        have : (1 : ℝ) ≤ (1 + 4 * u) * (1 - u) := by nlinarith
        nlinarith
      exact h1.trans ((mul_le_mul_of_nonneg_left (rxl.trans Xz) (by linarith)).trans g)
    refine ⟨Xeta, fun _ => ?_⟩
    have g2 := grow4 eta.val (zn.trans z_eta)
    rw [← htop] at g2
    exact le_trans (mul_le_mul (by linarith) Xeta X0.le (by linarith)) g2
  -- the excess of one entry above the part that `κ` pays
  have pay : ∀ i, 0 < |T i - (h i).val - (lo i).val| - 2 ^ (-104 : ℤ) * |(h i).val| →
      |T i - (h i).val - (lo i).val| - 2 ^ (-104 : ℤ) * |(h i).val| ≤ eta.val ∧
      (1 + 2 * u) * (|T i - (h i).val - (lo i).val| - 2 ^ (-104 : ℤ) * |(h i).val|) + etaMin / 2 ≤ top := by
    intro i Dpos
    obtain ⟨rfin, H⟩ := entry i
    have res := (reserve i rfin).1
    -- `y ≤ κ |h| + etaMin / 2`
    have hdbl : IsFloat64 (h i).val := by
      obtain ⟨hv, hhv, he⟩ := exists_finite_of_isFin (h_fin i)
      rw [he]; exact hhv
    have κh : 0 ≤ (2 : ℝ) ^ (-104 : ℤ) * |(h i).val| := mul_nonneg (by positivity) (abs_nonneg _)
    have aerr : M.rn (2 ^ (-104 : ℤ) * |(h i).val|) ≤ 2 ^ (-104 : ℤ) * |(h i).val| + etaMin / 2 := by
      rcases lt_or_ge (2 ^ (-104 : ℤ) * |(h i).val|) ((2 : ℝ) ^ (-1021 : ℤ)) with c | c
      · have := (abs_le.1 (rn_small_err M (by rwa [abs_of_nonneg κh]))).2
        linarith
      have ex : IsFloat64Unbounded (2 ^ (-104 : ℤ) * |(h i).val|) := by
        obtain ⟨n, e, hn, he, heq⟩ := hdbl.1
        have big : (2 : ℝ) ^ (-917 : ℤ) ≤ |(h i).val| := by
          have h1 : (2 : ℝ) ^ (-1021 : ℤ) = 2 ^ (-104 : ℤ) * 2 ^ (-917 : ℤ) := by
            rw [← zpow_add₀ (two_ne_zero' ℝ)]; norm_num
          rw [h1] at c
          exact le_of_mul_le_mul_left c (by positivity)
        have nb : |(n : ℝ)| < (2 : ℝ) ^ (53 : ℤ) := by
          have : |n| < 2 ^ 53 := by omega
          exact_mod_cast this
        have eb : -970 < e := by
          have h1 : |(h i).val| < (2 : ℝ) ^ (53 + e) := by
            rw [heq, abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ e by positivity), zpow_add₀ (two_ne_zero' ℝ)]
            exact mul_lt_mul_of_pos_right nb (by positivity)
          have h2 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (lt_of_le_of_lt big h1)
          omega
        refine ⟨|n|, e - 104, by rwa [abs_abs], by omega, ?_⟩
        rw [heq, abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ e by positivity), Int.cast_abs, sub_eq_add_neg,
          zpow_add₀ (two_ne_zero' ℝ)]
        ring
      rw [rn_of_unbounded M ex]; linarith
    set a := M.rn (2 ^ (-104 : ℤ) * |(h i).val|) with ha
    have a0 : 0 ≤ a := rn_nonneg M κh
    have yle : M.rn (a * (1 - 2 ^ (-50 : ℤ))) ≤ a :=
      rn_le_of_le M (M.rn_mem _) (mul_le_of_le_one_right a0 (sub_le_self _ (by positivity)))
    set y := M.rn (a * (1 - 2 ^ (-50 : ℤ))) with hy
    set D := |T i - (h i).val - (lo i).val| - 2 ^ (-104 : ℤ) * |(h i).val| with hD
    set X := (rad i).val - y with hX
    have DX : D + 3 / 2 * etaMin ≤ X := by
      have h1 := yle.trans aerr
      rw [hX, hD]; linarith
    have X0 : 0 < X := by linarith
    obtain ⟨Xeta, Xtop⟩ := H X rfl X0
    refine ⟨by linarith, ?_⟩
    rcases lt_or_ge X ((2 : ℝ) ^ (-1022 : ℤ)) with small | large
    · have : 2 * u * D ≤ etaMin := by
        rw [← eta_u]; exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    · have h1 : (1 + 2 * u) * (D + 3 / 2 * etaMin) ≤ (1 + 2 * u) * X := mul_le_mul_of_nonneg_left DX (by linarith)
      have h2 := Xtop large
      nlinarith
  have conc2 : ∀ i, |T i - (h i).val - (lo i).val| ≤ 2 ^ (-104 : ℤ) * |(h i).val| + eta.val := by
    intro i
    by_cases c : 0 < |T i - (h i).val - (lo i).val| - 2 ^ (-104 : ℤ) * |(h i).val|
    · linarith [(pay i c).1]
    · linarith
  -- the low words
  have part : ∀ i, (lo i).IsFin ∧ (|(lo i).val| ≤ u * |(h i).val| ∨
      (|(h i).val| < (2 : ℝ) ^ (-969 : ℤ) ∧ |(lo i).val| ≤ u * |(h i).val| + etaMin / 2)) :=
    fun i => rnd_32.1 M (h i) (lo i) (h_fin i) (low i)
  have two_u : ∀ i, |(lo i).val| ≤ 2 * u * |(h i).val| := by
    intro i
    obtain ⟨hv, hhv, he⟩ := exists_finite_of_isFin (h_fin i)
    have t0 : 0 ≤ u * |hv| := mul_nonneg u0 (abs_nonneg _)
    have tl : u * |hv| ≤ omegaMax := by
      refine le_trans (mul_le_of_le_one_left (abs_nonneg _) (by linarith)) hhv.2
    have a1 := lit_val M (x := u * |hv|) (by rwa [abs_of_nonneg t0])
    have rle : M.rn (u * |hv|) ≤ 2 * (u * |hv|) := by
      have := M.rn_nearest (u * |hv|) 0 isFloat64Unbounded_zero
      rw [zero_sub, abs_neg, abs_of_nonneg t0] at this
      linarith [(abs_le.1 this).2]
    have test := low i
    have s : M.mul_rn float64Pow2Neg53 (h i).abs = lit M (u * |hv|) := by
      rw [he]; exact mul_rn_fin M _ _
    unfold NormalisedTest at test
    rw [s] at test
    obtain ⟨a, ha, ae⟩ := exists_finite_of_isFin a1.1
    have aval : a = M.rn (u * |hv|) := by have := a1.2; rw [ae] at this; exact this
    obtain ⟨lv, hlv, le⟩ := exists_finite_of_isFin (part i).1
    rw [ae, le] at test
    change |lv| ≤ a at test
    rw [le, he]
    change |lv| ≤ 2 * u * |hv|
    linarith
  refine ⟨eta0, conc2, ?_⟩
  -- the smallest `η₀`
  let D : ι → ℝ := fun i => |T i - (h i).val - (lo i).val| - 2 ^ (-104 : ℤ) * |(h i).val|
  set e : ℝ := if ∀ i, |(lo i).val| ≤ u * |(h i).val| then 0 else etaMin / 2 with he
  have e01 : e = 0 ∨ e = etaMin / 2 := by rw [he]; split_ifs <;> simp
  have ele : e ≤ etaMin / 2 := by rcases e01 with h | h <;> rw [h] <;> linarith
  have S : (Finset.univ.image (fun i => max (D i) 0) ∪ {0}).Nonempty :=
    ⟨0, Finset.mem_union_right _ (Finset.mem_singleton_self 0)⟩
  set η₀ := (Finset.univ.image (fun i => max (D i) 0) ∪ {0}).max' S with hη
  have η0le : ∀ i, D i ≤ η₀ := by
    intro i
    have m : max (D i) 0 ∈ Finset.univ.image (fun i => max (D i) 0) ∪ {0} :=
      Finset.mem_union_left _ (Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩)
    exact (le_max_left _ 0).trans (Finset.le_max' _ _ m)
  have η00 : 0 ≤ η₀ := Finset.le_max' _ _ (Finset.mem_union_right _ (Finset.mem_singleton_self 0))
  have attained : η₀ = 0 ∨ ∃ i, η₀ = D i ∧ 0 < D i := by
    rcases Finset.mem_union.1 (Finset.max'_mem _ S) with m | m
    · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 m
      rcases le_or_gt (D i) 0 with c | c
      · exact Or.inl (by rw [hη, ← hi, max_eq_right c])
      · exact Or.inr ⟨i, by rw [hη, ← hi, max_eq_left c.le], c⟩
    · exact Or.inl (Finset.mem_singleton.1 m)
  refine ⟨η₀, e, η00, e01, fun all => by rw [he, if_pos all], ?_, fun η' η'0 H => ?_, fun i => ?_⟩
  · rcases attained with z | ⟨i, hi, c⟩
    swap
    · have := (pay i c).2
      rw [hi]
      exact le_trans (add_le_add le_rfl ele) this
    rw [z, mul_zero, zero_add, he]
    split_ifs with all
    · exact eta0.trans eta_top
    obtain ⟨i, hi⟩ := not_forall.1 all
    obtain ⟨hsmall, -⟩ := (part i).2.resolve_left hi
    obtain ⟨rfin, H⟩ := entry i
    have big := (reserve i rfin).2
    have κh : 0 ≤ (2 : ℝ) ^ (-104 : ℤ) * |(h i).val| := mul_nonneg (by positivity) (abs_nonneg _)
    have κs : (2 : ℝ) ^ (-104 : ℤ) * |(h i).val| ≤ 2 * etaMin := by
      have e2 : (2 : ℝ) ^ (-104 : ℤ) * 2 ^ (-969 : ℤ) = 2 * etaMin := by
        unfold etaMin
        rw [← zpow_add₀ (two_ne_zero' ℝ), show (2 : ℝ) * 2 ^ (-1074 : ℤ) = 2 ^ (-1073 : ℤ) by
          rw [show (-1073 : ℤ) = 1 + -1074 by norm_num, zpow_add₀ (two_ne_zero' ℝ), zpow_one]]
        norm_num
      rw [← e2]; exact mul_le_mul_of_nonneg_left hsmall.le (by positivity)
    have small_two : (2 : ℝ) * etaMin < (2 : ℝ) ^ (-1021 : ℤ) := by
      unfold etaMin
      rw [show (2 : ℝ) * 2 ^ (-1074 : ℤ) = 2 ^ (-1073 : ℤ) by
        rw [show (-1073 : ℤ) = 1 + -1074 by norm_num, zpow_add₀ (two_ne_zero' ℝ), zpow_one]]
      exact zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
    have aerr := (abs_le.1 (rn_small_err M (x := 2 ^ (-104 : ℤ) * |(h i).val|)
      (by rw [abs_of_nonneg κh]; exact lt_of_le_of_lt κs small_two))).2
    set a := M.rn (2 ^ (-104 : ℤ) * |(h i).val|) with ha
    have a0 : 0 ≤ a := rn_nonneg M κh
    have yle : M.rn (a * (1 - 2 ^ (-50 : ℤ))) ≤ a :=
      rn_le_of_le M (M.rn_mem _) (mul_le_of_le_one_right a0 (sub_le_self _ (by positivity)))
    set y := M.rn (a * (1 - 2 ^ (-50 : ℤ))) with hy
    have ya : y ≤ 5 / 2 * etaMin :=
      calc y ≤ a := yle
        _ ≤ (2 : ℝ) ^ (-104 : ℤ) * |(h i).val| + etaMin / 2 := sub_le_iff_le_add'.1 aerr
        _ ≤ 2 * etaMin + etaMin / 2 := add_le_add κs le_rfl
        _ = 5 / 2 * etaMin := by ring
    have X0 : 0 < (rad i).val - y := by linarith only [ya, big, η0]
    have X1 := (H _ rfl X0).1
    linarith only [X1, ya, big, η0, eta_top]
  · rcases attained with z | ⟨i, hi, c⟩
    · rw [z]; exact η'0
    · rw [hi]; have := H i; simp only [D]; linarith
  · refine ⟨(part i).1, two_u i, ?_, by have := η0le i; simp only [D] at this; linarith⟩
    rw [he]
    split_ifs with all
    · rw [add_zero]; exact all i
    · rcases (part i).2 with c | c
      · linarith
      · exact c.2

/-! ### `band_table` -/

/-- `bounds.arb_tables.band_table`, lines 30-40: `ball_pair` for every entry, then `eta`. `rows t k i` is the Arb
interval of function `t`, band place `k` and node `i` (the order of the axes of line 35). The tests of
`BandTable.__init__` are a different function (`arith/balls.py:736-741` and `:278-283`); they stand as hypotheses of
the contract. -/
noncomputable irreducible_def band_table (M : ArithModel) {n_tab depth n_nodes : ℕ}
    (rows : Fin n_tab → Fin depth → Fin n_nodes → Arb) (starts : Fin n_nodes → ℕ) :
    Prog (BandTable n_tab depth n_nodes) := do
  let t ← Prog.each fun e : Fin n_tab × Fin depth × Fin n_nodes => ball_pair M (rows e.1 e.2.1 e.2.2)
  let eta ← band_eta M (fun e => (t e).hi) (fun e => (t e).rad)
  pure ⟨fun a k i => (t (a, k, i)).hi, fun a k i => (t (a, k, i)).lo, starts, table_kappa M, eta⟩

theorem band_table.exists_result (M : ArithModel) {n_tab depth n_nodes : ℕ} (nt : 0 < n_tab) (nd : 0 < depth)
    (nn : 0 < n_nodes) (rows : Fin n_tab → Fin depth → Fin n_nodes → Arb) (starts : Fin n_nodes → ℕ) :
    ∃ B, B ∈ band_table M rows starts := by
  have : Nonempty (Fin n_tab × Fin depth × Fin n_nodes) := ⟨(⟨0, nt⟩, ⟨0, nd⟩, ⟨0, nn⟩)⟩
  rw [band_table_def]
  refine Prog.exists_bind (Prog.exists_each fun _ => ball_pair.exists_result M _) fun t _ => ?_
  exact Prog.exists_bind (band_eta.exists_result M _ _) fun _ _ => Prog.exists_pure _

/-- `band_table`. `T` are the numbers that the Arb intervals contain (`bounds/traced_modes.py:340` supplies them).
`tests` are the tests of `BandTable.__init__` and `Ball.from_data` (`arith/balls.py:278-283` and `:739-741`): high words
finite, `|l| ≤ RN(u |h|)`, `eta` finite (and below `10^100`, not needed here). The radius test `rad ≥ 0` is not needed:
`ball_pair` gives it.
1. and 2. of the page: `|T - (h + l)| ≤ κ |h| + eta`.
3.: `RN(eta (1 + 8u)) ≥ (1 + 2u) η₀ + e*`: this is `BandTable.Of`.
4.: the same for a part of the table. -/
theorem band_table.contract (M : ArithModel) {n_tab depth n_nodes : ℕ}
    (rows : Fin n_tab → Fin depth → Fin n_nodes → Arb) (starts : Fin n_nodes → ℕ)
    (T : Fin n_tab → Fin depth → Fin n_nodes → ℝ) (contains : ∀ t k i, (rows t k i).Contains (T t k i))
    (B : BandTable n_tab depth n_nodes) (out : B ∈ band_table M rows starts)
    (tests : (∀ t k i, (B.hi t k i).IsFin ∧ NormalisedTest M (B.hi t k i) (B.lo t k i)) ∧ B.eta.IsFin) :
    B.start = starts ∧ B.kappa.val = 2 ^ (-104 : ℤ) ∧ 0 ≤ B.eta.val ∧
    (∀ t k i, |T t k i - ((B.hi t k i).val + (B.lo t k i).val)| ≤ 2 ^ (-104 : ℤ) * |(B.hi t k i).val| + B.eta.val) ∧
    B.Of M T ∧
    (∀ {J : Type} (pick : J → Fin n_tab × Fin depth × Fin n_nodes),
      EtaReserve M (fun j => B.hi (pick j).1 (pick j).2.1 (pick j).2.2)
        (fun j => B.lo (pick j).1 (pick j).2.1 (pick j).2.2) (fun j => T (pick j).1 (pick j).2.1 (pick j).2.2) B.eta) ∧
    ∀ {m : ℕ} (f : Fin m → Fin n_nodes),
      (⟨fun t k i => B.hi t k (f i), fun t k i => B.lo t k (f i), fun i => B.start (f i), B.kappa, B.eta⟩ :
        BandTable n_tab depth m).Of M fun t k i => T t k (f i) := by
  rw [band_table_def] at out
  obtain ⟨t, ht, eta, heta, rfl⟩ := out
  have κdbl : IsFloat64 ((2 : ℝ) ^ (-104 : ℤ)) := isFloat64_zpow (by norm_num) (by norm_num)
  have κeq : table_kappa M = .finite _ κdbl := roundRNVal_eq_self M κdbl
  have ball := fun e => ball_pair.contract M _ (t e) (ht e)
  have core := band_eta.contract M (fun e => (t e).hi) (fun e => (t e).lo) (fun e => (t e).rad)
    (fun e : Fin n_tab × Fin depth × Fin n_nodes => T e.1 e.2.1 e.2.2) eta
    (fun e => (tests.1 e.1 e.2.1 e.2.2).1) (fun e => (tests.1 e.1 e.2.1 e.2.2).2) (fun e => (ball e).1.1)
    (fun e fin => by
      have hl : (t e).lo.IsFin :=
        (rnd_32.1 M _ _ (tests.1 e.1 e.2.1 e.2.2).1 (tests.1 e.1 e.2.1 e.2.2).2).1
      refine ⟨?_, (ball e).1.2.1 fin⟩
      have := ((ball e).2 (tests.1 e.1 e.2.1 e.2.2).1 hl fin _ (contains _ _ _)).1
      rwa [sub_add_eq_sub_sub] at this) heta tests.2
  obtain ⟨eta0, c2, η₀, e, η00, e01, ez, c3, -, parts⟩ := core
  have full : EtaReserve M (fun e => (t e).hi) (fun e => (t e).lo)
      (fun e : Fin n_tab × Fin depth × Fin n_nodes => T e.1 e.2.1 e.2.2) eta :=
    etaReserve_of M η00 e01 ez c3 fun i => ⟨(parts i).2.2.1, (parts i).2.2.2⟩
  have κval : (table_kappa M).val = 2 ^ (-104 : ℤ) := by rw [κeq]; rfl
  have of : ∀ {m : ℕ} (f : Fin m → Fin n_nodes),
      (⟨fun a k i => (t (a, k, f i)).hi, fun a k i => (t (a, k, f i)).lo, fun i => starts (f i), table_kappa M, eta⟩ :
        BandTable n_tab depth m).Of M fun a k i => T a k (f i) := by
    intro m f
    refine ⟨⟨by rw [κeq]; trivial, by change 0 ≤ (table_kappa M).val; rw [κval]; positivity, ?_⟩,
      ⟨tests.2, eta0⟩, η₀, e, η00, ?_, c3, fun a k i => ?_⟩
    · change (table_kappa M).val < _
      rw [κval]; exact zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
    · rcases e01 with h | h <;> rw [h]
      exact div_nonneg etaMin_nonneg zero_le_two
    · have p := parts (a, k, f i)
      refine ⟨(tests.1 a k (f i)).1, p.1, p.2.1, p.2.2.1, ?_⟩
      change _ ≤ (table_kappa M).val * _ + _
      rw [κval]; exact p.2.2.2
  refine ⟨rfl, κval, eta0, fun a k i => ?_, of id, fun pick => full.part pick, fun f => of f⟩
  have := c2 (a, k, i)
  rwa [sub_add_eq_sub_sub]

/-! ### The assumptions can all hold -/

/-- Words 0 and the radius that `ball_pair` makes for the number 0: the tests pass and `eta` is finite. -/
private lemma zeros_pass (M : ArithModel) {ι : Type} [Fintype ι] [Nonempty ι] :
    ∃ e, e ∈ band_eta M (ι := ι) (fun _ => float64Zero) (fun _ => pair_radius M float64Zero) ∧ e.IsFin := by
  have η0 : 0 < etaMin := etaMin_pos
  have z0 : IsFloat64 (0 : ℝ) := isFloat64_zero
  have p8 : IsFloat64 (1 + (2 : ℝ) ^ (-50 : ℤ)) := one_add_8u_float
  have m8 : IsFloat64 (1 - (2 : ℝ) ^ (-50 : ℤ)) := RoundingProductsAux.isFloat64_one_sub_pow2_neg50
  have κd : IsFloat64 ((2 : ℝ) ^ (-104 : ℤ)) := isFloat64_zpow (by norm_num) (by norm_num)
  have td : IsFloat64 (2024 * etaMin) := by
    have e : ((2024 : ℤ) : ℝ) * (2 : ℝ) ^ (-1074 : ℤ) = 2024 * etaMin := by unfold etaMin; norm_num
    refine ⟨by rw [← e]; exact isFloat64Unbounded_dyadic (by norm_num) le_rfl, ?_⟩
    rw [abs_of_pos (by positivity)]
    refine le_trans ?_ two_le_omegaMax
    have := etaMin_le
    linarith
  have lit0 : lit M 0 = .finite 0 z0 := roundRNVal_eq_self M z0
  have tiny : lit M (1 / 10 ^ 320) = .finite _ td := by
    refine roundRNVal_eq_finite_of_rn_eq M td (rn_tiny M)
  have r : pair_radius M float64Zero = .finite _ td := by
    have s1 : M.mul_rn float64Zero (lit M (1 + 2 ^ (-50 : ℤ))) = .finite 0 z0 := by
      rw [show float64Zero = .finite 0 z0 from rfl, lit_one_add_8u, mul_rn_fin, zero_mul, lit0]
    unfold pair_radius
    rw [s1, tiny, M.add_rn_eq]
    change lit M (0 + 2024 * etaMin) = _
    rw [zero_add]; exact roundRNVal_eq_self M td
  have y : M.mul_rn (M.mul_rn (table_kappa M) (float64Zero).abs) (lit M (1 - 2 ^ (-50 : ℤ))) = .finite 0 z0 := by
    have a : (float64Zero).abs = .finite 0 z0 := by
      change Float64Val.finite |(0 : ℝ)| _ = _
      simp only [abs_zero]
    have k : table_kappa M = .finite _ κd := roundRNVal_eq_self M κd
    have m : lit M (1 - 2 ^ (-50 : ℤ)) = .finite _ m8 := roundRNVal_eq_self M m8
    rw [a, k, mul_rn_fin, mul_zero, lit0, m, mul_rn_fin, zero_mul, lit0]
  have x : M.sub_rn (pair_radius M float64Zero)
      (M.mul_rn (M.mul_rn (table_kappa M) (float64Zero).abs) (lit M (1 - 2 ^ (-50 : ℤ)))) = .finite _ td := by
    rw [y, r, sub_rn_fin, sub_zero]; exact roundRNVal_eq_self M td
  have le_self : (Float64Val.finite _ td).le (.finite _ td) := le_refl (2024 * etaMin)
  have zle : float64Zero.le (.finite _ td) := by
    change (0 : ℝ) ≤ 2024 * etaMin
    positivity
  have fin : (M.mul_rn (.finite _ td) (lit M (1 + 2 ^ (-50 : ℤ)))).IsFin := by
    rw [lit_one_add_8u, mul_rn_fin]
    refine (lit_val M ?_).1
    rw [abs_of_nonneg (mul_nonneg (by positivity) (by positivity))]
    refine le_trans ?_ two_le_omegaMax
    have h1 : 2024 * etaMin ≤ 1 / 2 := by linarith [etaMin_le]
    have h2 : (1 : ℝ) + 2 ^ (-50 : ℤ) ≤ 2 := by norm_num
    refine (mul_le_mul h1 h2 (by positivity) (by positivity)).trans (by norm_num)
  refine ⟨_, ?_, fin⟩
  rw [band_eta_def]
  refine ⟨fun _ => .finite _ td, fun _ => ?_, .finite _ td, ⟨⟨⟨0, Fintype.card_pos⟩, rfl⟩, Or.inr fun _ => le_self⟩, rfl⟩
  rw [x]
  refine ⟨⟨0, rfl⟩, Or.inr fun i => ?_⟩
  fin_cases i
  · exact le_self
  · exact zle

/-- The word 0 passes the test of the low words. -/
private lemma normalised_zero (M : ArithModel) : NormalisedTest M float64Zero float64Zero := by
  have z0 : IsFloat64 (0 : ℝ) := isFloat64_zero
  have u53 : IsFloat64 ((2 : ℝ) ^ (-53 : ℤ)) := isFloat64_zpow (by norm_num) (by norm_num)
  have a : (float64Zero).abs = .finite 0 z0 := by
    change Float64Val.finite |(0 : ℝ)| _ = _
    simp only [abs_zero]
  have p : float64Pow2Neg53 = .finite _ u53 := rfl
  unfold NormalisedTest
  rw [a, p, mul_rn_fin, mul_zero, show lit M 0 = .finite 0 z0 from roundRNVal_eq_self M z0]
  exact le_refl (0 : ℝ)

/-- `band_eta.contract`: words 0, exact numbers 0. -/
example (M : ArithModel) :
    ∃ (h lo rad : Fin 1 → Float64Val) (T : Fin 1 → ℝ) (eta : Float64Val), (∀ i, (h i).IsFin) ∧
      (∀ i, NormalisedTest M (h i) (lo i)) ∧ (∀ i, NonNegOrInf (rad i)) ∧
      (∀ i, (rad i).IsFin → |T i - (h i).val - (lo i).val| + 2 * etaMin ≤ (rad i).val ∧ 2024 * etaMin ≤ (rad i).val) ∧
      eta ∈ band_eta M h rad ∧ eta.IsFin := by
  obtain ⟨e, he, fin⟩ := zeros_pass M (ι := Fin 1)
  have z0 : IsFloat64 (0 : ℝ) := isFloat64_zero
  have p : float64Zero ∈ float_nonneg 0 := by
    have := lit_mem_float_nonneg M (le_refl (0 : ℝ))
    rwa [show lit M 0 = float64Zero from roundRNVal_eq_self M z0] at this
  have r0 : NonNegOrInf (pair_radius M float64Zero) := pair_radius_nonneg M p.1
  refine ⟨fun _ => float64Zero, fun _ => float64Zero, fun _ => pair_radius M float64Zero, fun _ => 0, e,
    fun _ => trivial, fun _ => normalised_zero M, fun _ => r0, fun _ fin => ?_, he, fin⟩
  have c := pair_radius_covers M (x := 0) (m := 0) (w := 0) (y := 0) (h := float64Zero) (l := float64Zero)
    (f := float64Zero) (by simp) trivial trivial
    (fun t ht => by
      have : t = 0 := by simpa using ht
      subst this; simp [float64Zero, Float64Val.val]) p fin
  exact ⟨c.1, c.2.1⟩

/-- `band_table.contract`: one entry, the interval `[0, 0]`. -/
example (M : ArithModel) :
    ∃ (rows : Fin 1 → Fin 1 → Fin 1 → Arb) (T : Fin 1 → Fin 1 → Fin 1 → ℝ) (B : BandTable 1 1 1),
      (∀ t k i, (rows t k i).Contains (T t k i)) ∧ B ∈ band_table M rows (fun _ => 0) ∧
      (∀ t k i, (B.hi t k i).IsFin ∧ NormalisedTest M (B.hi t k i) (B.lo t k i)) ∧ B.eta.IsFin := by
  obtain ⟨e, he, fin⟩ := zeros_pass M (ι := Fin 1 × Fin 1 × Fin 1)
  have z0 : IsFloat64 (0 : ℝ) := isFloat64_zero
  have p : float64Zero ∈ float_nonneg 0 := by
    have := lit_mem_float_nonneg M (le_refl (0 : ℝ))
    rwa [show lit M 0 = float64Zero from roundRNVal_eq_self M z0] at this
  refine ⟨fun _ _ _ => ⟨0, 0, le_rfl⟩, fun _ _ _ => 0,
    ⟨fun _ _ _ => float64Zero, fun _ _ _ => float64Zero, fun _ => 0, table_kappa M, e⟩,
    fun _ _ _ => by change |(0 : ℝ) - 0| ≤ 0; simp,
    ?_, fun _ _ _ => ⟨trivial, normalised_zero M⟩, fin⟩
  rw [band_table_def]
  refine ⟨fun _ => ⟨float64Zero, float64Zero, pair_radius M float64Zero⟩, fun _ => ?_, e, he, rfl⟩
  rw [ball_pair_def]
  refine ⟨float64Zero, trivial, float64Zero, trivial, 0, fun t ht => ?_, float64Zero,
    ⟨p, fun c => (c ⟨trivial, trivial⟩).elim⟩, rfl⟩
  have : t = 0 := by
    change |t - 0| ≤ 0 at ht
    simpa using ht
  subst this; simp [float64Zero, Float64Val.val]

end bounds.arb_tables

#print axioms bounds.arb_tables.ball_pair.contract
#print axioms bounds.arb_tables.band_eta.contract
#print axioms bounds.arb_tables.band_table.contract
