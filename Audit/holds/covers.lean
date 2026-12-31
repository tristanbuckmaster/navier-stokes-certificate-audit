import Audit.Common.Float
import Audit.Common.Assumptions
import Audit.Common.Fields
import Audit.Common.Library
import NSOrbit.Proofs.Rnd361Main
import NSOrbit.Proofs.Rnd363Main
import Batteries.Tactic.OpenPrivate

/-!
# `holds/covers.py`: discs, ellipse covers, curve values

Page: `covers.md`. This file: `boundary_value`, `segment`, `ellipse_boundary`, `ellipse_fill`, `Disc.__init__`,
`Disc.upper`, `Disc.ellipse`, `Disc.inv`, `Disc.sqrt`, and the one step of `pieces` that `LEAN_SCOPE.md` names
(at the end of the file).

`M` is the rounded arithmetic. `Disc` is the pair (centre, radius) of `Audit/Common/Fields.lean`; "with reserve" is
`MidRad.Reserve` there.

**What the old files give here.** `segment` and the perturbation bound of the root use old private lemmas. The old
theorems for the discs and the ellipses (`rnd_361`, `rnd_362`, `rnd_363`) assume a modulus of PyTorch and cosines
and sines of NumPy that are more accurate than the page assumes. So those contracts are proved here anew.
-/

open NSOrbit NSOrbit.KitFloat Common Assume
open private part_c_363 piDouble_err_363 isFloat64_piDouble_363 from NSOrbit.Proofs.Rnd363Main
open private csqrt_perturbation_bound csqrtExact_sq_and_re inv_pert_bound from NSOrbit.Proofs.Rnd361Main

namespace holds.covers

/-! ### to be replaced by Audit/Common: rounded operations with a finite result -/

lemma two_pow_le_omega {x : ℝ} (h : x ≤ (2 : ℝ) ^ (1000 : ℤ)) : x ≤ omegaMax :=
  h.trans (two_zpow_le_omegaMax (by norm_num))

lemma flit (M : ArithModel) {x : ℝ} (h : |x| ≤ (2 : ℝ) ^ (1000 : ℤ)) :
    (lit M x).IsFin ∧ (lit M x).val = M.rn x := lit_val M (two_pow_le_omega h)

lemma fadd (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin)
    (h : |a.val + b.val| ≤ (2 : ℝ) ^ (1000 : ℤ)) :
    (M.add_rn a b).IsFin ∧ (M.add_rn a b).val = M.rn (a.val + b.val) := by
  rw [add_rn_finite M ha hb]; exact flit M h

lemma fsub (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin)
    (h : |a.val - b.val| ≤ (2 : ℝ) ^ (1000 : ℤ)) :
    (M.sub_rn a b).IsFin ∧ (M.sub_rn a b).val = M.rn (a.val - b.val) := by
  rw [sub_rn_finite M ha hb]; exact flit M h

lemma fmul (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin)
    (h : |a.val * b.val| ≤ (2 : ℝ) ^ (1000 : ℤ)) :
    (M.mul_rn a b).IsFin ∧ (M.mul_rn a b).val = M.rn (a.val * b.val) := by
  rw [mul_rn_finite M ha hb]; exact flit M h

lemma fdiv (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) (hb0 : b.val ≠ 0)
    (h : |a.val / b.val| ≤ (2 : ℝ) ^ (1000 : ℤ)) :
    (M.div_rn a b).IsFin ∧ (M.div_rn a b).val = M.rn (a.val / b.val) := by
  rw [div_rn_finite M ha hb hb0]; exact flit M h

lemma fsqrt (M : ArithModel) {a : Float64Val} (ha : a.IsFin) (h0 : 0 ≤ a.val)
    (h : Real.sqrt a.val ≤ (2 : ℝ) ^ (1000 : ℤ)) :
    (M.sqrt_rn a).IsFin ∧ (M.sqrt_rn a).val = M.rn (Real.sqrt a.val) := by
  rw [sqrt_rn_finite M ha h0]
  exact flit M (by rwa [abs_of_nonneg (Real.sqrt_nonneg _)])

lemma u_small : u < 1 / 10 ^ 15 := by unfold u; norm_num

lemma le_big {x : ℝ} (h : x ≤ 10 ^ 6) : x ≤ (2 : ℝ) ^ (1000 : ℤ) :=
  h.trans (le_trans (by norm_num) (zpow_le_zpow_right₀ one_le_two (by norm_num : (20 : ℤ) ≤ 1000)))

lemma normal_of {x : ℝ} (h : (2 : ℝ) ^ (-1000 : ℤ) ≤ x) : (2 : ℝ) ^ (-1022 : ℤ) ≤ x :=
  (zpow_le_zpow_right₀ one_le_two (by norm_num)).trans h

lemma two_neg {e : ℤ} (he : -1000 ≤ e) : (2 : ℝ) ^ (-1000 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ one_le_two he

lemma u_big : (11 : ℝ) / 10 ^ 17 < u := by unfold u; norm_num

lemma eta_le (e : ℤ) (he : -1021 ≤ e) : etaMin ≤ u * (2 : ℝ) ^ e := by
  unfold etaMin u
  rw [← zpow_add₀ two_ne_zero]
  exact zpow_le_zpow_right₀ one_le_two (by omega)

lemma eta_small {c : ℝ} (hc : 1 / 1000 ≤ c) : etaMin ≤ u * c :=
  (eta_le (-10) (by norm_num)).trans
    (mul_le_mul_of_nonneg_left (le_trans (by norm_num [zpow_neg]) hc) u_pos.le)

/-- A rounded value within a relative `u`, for a number that is 0 or not too small. -/
lemma rn_pm (M : ArithModel) {x : ℝ} (hx : (2 : ℝ) ^ (-1022 : ℤ) ≤ x) :
    (1 - u) * x ≤ M.rn x ∧ M.rn x ≤ (1 + u) * x := by
  have h0 : 0 ≤ x := le_trans (zpow_nonneg zero_le_two _) hx
  have h := abs_le.1 (rn_rel_err_of_ge M (x := x) (by rwa [abs_of_nonneg h0]))
  rw [abs_of_nonneg h0] at h
  constructor <;> nlinarith [h.1, h.2]

/-! ### to be replaced by Audit/Common: rounded operations on normal numbers -/

lemma lit_pm (M : ArithModel) {x : ℝ} (lo : (2 : ℝ) ^ (-1000 : ℤ) ≤ x) (hi : x ≤ 10 ^ 6) :
    (lit M x).IsFin ∧ (1 - u) * x ≤ (lit M x).val ∧ (lit M x).val ≤ (1 + u) * x := by
  have x0 : 0 ≤ x := le_trans (zpow_nonneg zero_le_two _) lo
  obtain ⟨f, v⟩ := flit M (x := x) (by rw [abs_of_nonneg x0]; exact le_big hi)
  rw [v]; exact ⟨f, rn_pm M (normal_of lo)⟩

lemma add_pm (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) (h0 : 0 ≤ a.val + b.val)
    (hi : a.val + b.val ≤ (2 : ℝ) ^ (1000 : ℤ)) :
    (M.add_rn a b).IsFin ∧ (1 - u) * (a.val + b.val) ≤ (M.add_rn a b).val ∧
      (M.add_rn a b).val ≤ (1 + u) * (a.val + b.val) := by
  obtain ⟨f, v⟩ := fadd M ha hb (by rwa [abs_of_nonneg h0])
  refine ⟨f, ?_⟩
  have h := rn_add_err M (a := a.val) (b := b.val) (isFloat64Unbounded_val ha) (isFloat64Unbounded_val hb)
  rw [← v, abs_of_nonneg h0, abs_le] at h
  constructor <;> linarith [h.1, h.2]

lemma sub_pm (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) (h0 : 0 ≤ a.val - b.val)
    (hi : a.val - b.val ≤ (2 : ℝ) ^ (1000 : ℤ)) :
    (M.sub_rn a b).IsFin ∧ (1 - u) * (a.val - b.val) ≤ (M.sub_rn a b).val ∧
      (M.sub_rn a b).val ≤ (1 + u) * (a.val - b.val) := by
  obtain ⟨f, v⟩ := fsub M ha hb (by rwa [abs_of_nonneg h0])
  refine ⟨f, ?_⟩
  have h := rn_add_err M (a := a.val) (b := -b.val) (isFloat64Unbounded_val ha)
    (isFloat64Unbounded_neg (isFloat64Unbounded_val hb))
  rw [← sub_eq_add_neg, ← v, abs_of_nonneg h0, abs_le] at h
  constructor <;> linarith [h.1, h.2]

lemma mul_pm (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin)
    (lo : (2 : ℝ) ^ (-1000 : ℤ) ≤ a.val * b.val) (hi : a.val * b.val ≤ (2 : ℝ) ^ (1000 : ℤ)) :
    (M.mul_rn a b).IsFin ∧ (1 - u) * (a.val * b.val) ≤ (M.mul_rn a b).val ∧
      (M.mul_rn a b).val ≤ (1 + u) * (a.val * b.val) := by
  have x0 : 0 ≤ a.val * b.val := le_trans (zpow_nonneg zero_le_two _) lo
  obtain ⟨f, v⟩ := fmul M ha hb (by rwa [abs_of_nonneg x0])
  rw [v]; exact ⟨f, rn_pm M (normal_of lo)⟩

lemma div_pm (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) (hb0 : b.val ≠ 0)
    (lo : (2 : ℝ) ^ (-1000 : ℤ) ≤ a.val / b.val) (hi : a.val / b.val ≤ (2 : ℝ) ^ (1000 : ℤ)) :
    (M.div_rn a b).IsFin ∧ (1 - u) * (a.val / b.val) ≤ (M.div_rn a b).val ∧
      (M.div_rn a b).val ≤ (1 + u) * (a.val / b.val) := by
  have x0 : 0 ≤ a.val / b.val := le_trans (zpow_nonneg zero_le_two _) lo
  obtain ⟨f, v⟩ := fdiv M ha hb hb0 (by rwa [abs_of_nonneg x0])
  rw [v]; exact ⟨f, rn_pm M (normal_of lo)⟩

/-- The root of a double is 0 or a normal number. -/
lemma sqrt_normal {x : ℝ} (hx : IsFloat64Unbounded x) (x0 : 0 ≤ x) :
    Real.sqrt x = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |Real.sqrt x| := by
  rcases x0.eq_or_lt with h | h
  · left; rw [← h, Real.sqrt_zero]
  · right
    obtain ⟨n, hn⟩ := exists_int_mul_etaMin hx
    have η0 : (0 : ℝ) < etaMin := etaMin_pos
    have n1 : (1 : ℤ) ≤ n := by
      have h2 : (0 : ℝ) < (n : ℝ) * etaMin := hn ▸ h
      have h3 : (0 : ℝ) < n := pos_of_mul_pos_left h2 η0.le
      exact_mod_cast h3
    have h4 : etaMin ≤ x := by
      rw [hn]; exact le_mul_of_one_le_left η0.le (by exact_mod_cast n1)
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    refine le_trans ?_ (Real.sqrt_le_sqrt h4)
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq, ← zpow_add₀ two_ne_zero]
    exact zpow_le_zpow_right₀ one_le_two (by norm_num)

/-! ## `boundary_value` -/

open Classical in
/-- `boundary_value`, lines 26-31: the held value of a curve at `v`. `math.sqrt` is the rounded root. -/
noncomputable def boundary_value (M : ArithModel) (kind : ℕ) (c v : Float64Val) : Float64Val :=
  if kind = 0 then c
  else if kind = 1 then M.mul_rn c v
  else if NSOrbit.Rnd3a.flt v c then M.sqrt_rn (M.sub_rn (M.mul_rn c c) (M.mul_rn v v))
  else .negInf

/-- The held root of `c² - v²` (kind 2, `v < c`): the page's two error bounds.
`c` not below `2^-500`: supplied by `pieces` (the radii of its circles are at least `9·10^-13`, lines 78, 86). Without
it the square underflows and the bound is false. -/
private lemma boundary_value_circle (M : ArithModel) {c v : Float64Val} (hc : c.IsFin) (hv : v.IsFin)
    (v0 : 0 ≤ v.val) (vc : v.val < c.val) (c_lo : (2 : ℝ) ^ (-500 : ℤ) ≤ c.val)
    (c_hi : c.val ≤ (2 : ℝ) ^ (500 : ℤ)) :
    let r := M.sqrt_rn (M.sub_rn (M.mul_rn c c) (M.mul_rn v v))
    r.IsFin ∧ 0 ≤ r.val ∧ |r.val ^ 2 - (c.val ^ 2 - v.val ^ 2)| ≤ 401 / 100 * u * c.val ^ 2 ∧
      (v.val ≤ 8718 / 10000 * c.val →
        |r.val - Real.sqrt (c.val ^ 2 - v.val ^ 2)| ≤
          (1005 / 1000 * c.val ^ 2 / Real.sqrt (c.val ^ 2 - v.val ^ 2) + Real.sqrt (c.val ^ 2 - v.val ^ 2)) * u ∧
        |r.val - Real.sqrt (c.val ^ 2 - v.val ^ 2)| ≤
          52 / 10 * u * Real.sqrt (c.val ^ 2 - v.val ^ 2)) := by
  intro r
  have hu0 := u_pos
  have hu := u_small
  have c0 : 0 < c.val := lt_of_lt_of_le (zpow_pos zero_lt_two _) c_lo
  have cc_lo : (2 : ℝ) ^ (-1000 : ℤ) ≤ c.val ^ 2 := by
    have := pow_le_pow_left₀ (zpow_nonneg zero_le_two _) c_lo 2
    rwa [show ((2 : ℝ) ^ (-500 : ℤ)) ^ 2 = 2 ^ (-1000 : ℤ) by
      rw [sq, ← zpow_add₀ two_ne_zero]; norm_num] at this
  have cc_hi : c.val ^ 2 ≤ (2 : ℝ) ^ (1000 : ℤ) := by
    have := pow_le_pow_left₀ c0.le c_hi 2
    rwa [show ((2 : ℝ) ^ (500 : ℤ)) ^ 2 = 2 ^ (1000 : ℤ) by
      rw [sq, ← zpow_add₀ two_ne_zero]; norm_num] at this
  have vv_le : v.val ^ 2 ≤ c.val ^ 2 := pow_le_pow_left₀ v0 vc.le 2
  have vv0 : 0 ≤ v.val ^ 2 := sq_nonneg _
  have hcc : c.val * c.val = c.val ^ 2 := (sq _).symm
  have hvv : v.val * v.val = v.val ^ 2 := (sq _).symm
  obtain ⟨af, av⟩ := fmul M hc hc (by rw [hcc, abs_of_nonneg (sq_nonneg _)]; exact cc_hi)
  obtain ⟨bf, bv⟩ := fmul M hv hv (by rw [hvv, abs_of_nonneg vv0]; exact vv_le.trans cc_hi)
  rw [hcc] at av; rw [hvv] at bv
  set a := M.mul_rn c c with ha
  set b := M.mul_rn v v with hb
  have eta : etaMin / 2 ≤ u * c.val ^ 2 / 1000 := by
    have h1 : etaMin / 2 ≤ u * (2 : ℝ) ^ (-1000 : ℤ) / 1000 := by
      have h2 := eta_le (-1010) (by norm_num)
      have h3 : (2 : ℝ) ^ (-1010 : ℤ) = 2 ^ (-1000 : ℤ) * 2 ^ (-10 : ℤ) := by
        rw [← zpow_add₀ two_ne_zero]; norm_num
      have h4 : (2 : ℝ) ^ (-10 : ℤ) = 1 / 1024 := by norm_num [zpow_neg]
      rw [h3, h4] at h2
      have h5 : 0 ≤ u * (2 : ℝ) ^ (-1000 : ℤ) := mul_nonneg u_pos.le (zpow_nonneg zero_le_two _)
      linarith
    exact h1.trans (by gcongr)
  have ea : |a.val - c.val ^ 2| ≤ u * c.val ^ 2 := by
    rw [av]
    have h := rn_rel_err_of_ge M (x := c.val ^ 2) (by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num)) cc_lo)
    rwa [abs_of_nonneg (sq_nonneg c.val)] at h
  have eb : |b.val - v.val ^ 2| ≤ u * v.val ^ 2 + etaMin / 2 := by
    rw [bv]; exact abs_rn_sub_le_of_nonneg M vv0
  have ba : b.val ≤ a.val := by rw [av, bv]; exact rn_mono M vv_le
  have b0 : 0 ≤ b.val := by rw [bv]; exact rn_nonneg M vv0
  have a_le : a.val ≤ 2 * c.val ^ 2 := by
    have := (abs_le.1 ea).2; nlinarith
  have big2 : (2 : ℝ) * (2 : ℝ) ^ (1000 : ℤ) ≤ omegaMax := by
    rw [show (2 : ℝ) * 2 ^ (1000 : ℤ) = 2 ^ (1001 : ℤ) by
      rw [show (1001 : ℤ) = 1 + 1000 by norm_num, zpow_add₀ two_ne_zero, zpow_one]]
    exact two_zpow_le_omegaMax (by norm_num)
  have dval : (M.sub_rn a b).IsFin ∧ (M.sub_rn a b).val = M.rn (a.val - b.val) := by
    rw [sub_rn_finite M af bf]
    exact lit_val M (by
      rw [abs_of_nonneg (by linarith)]
      exact le_trans (by linarith : a.val - b.val ≤ 2 * (2 : ℝ) ^ (1000 : ℤ)) big2)
  obtain ⟨df, dv⟩ := dval
  set d := M.sub_rn a b with hd
  have d0 : 0 ≤ d.val := by rw [dv]; exact rn_nonneg M (by linarith)
  have ed : |d.val - (a.val - b.val)| ≤ u * (a.val - b.val) := by
    have h := rn_add_err M (a := a.val) (b := -b.val) (isFloat64Unbounded_val af)
      (isFloat64Unbounded_neg (isFloat64Unbounded_val bf))
    rw [← sub_eq_add_neg, abs_of_nonneg (show 0 ≤ a.val - b.val by linarith)] at h
    rw [dv]; exact h
  -- the number under the root against `c² - v²`
  set X := c.val ^ 2 - v.val ^ 2 with hX
  have X0 : 0 < X := by
    have : v.val ^ 2 < c.val ^ 2 := pow_lt_pow_left₀ vc v0 two_ne_zero
    linarith
  have Xc : X ≤ c.val ^ 2 := by linarith
  have uc0 : 0 ≤ u * c.val ^ 2 := mul_nonneg hu0.le (sq_nonneg _)
  have uv : u * v.val ^ 2 ≤ u * c.val ^ 2 := mul_le_mul_of_nonneg_left vv_le hu0.le
  have eab : |(a.val - b.val) - X| ≤ u * c.val ^ 2 + u * v.val ^ 2 + etaMin / 2 := by
    have h1 := abs_le.1 ea
    have h2 := abs_le.1 eb
    rw [abs_le]; constructor <;> (rw [hX]; linarith [h1.1, h1.2, h2.1, h2.2])
  have ab_le : a.val - b.val ≤ X + 3 * (u * c.val ^ 2) := by
    have := (abs_le.1 eab).2; linarith
  have uX : u * X ≤ u * c.val ^ 2 := mul_le_mul_of_nonneg_left Xc hu0.le
  have uuc : u * (u * c.val ^ 2) ≤ u * c.val ^ 2 / 1000 := by
    have : u ≤ 1 / 1000 := hu.le.trans (by norm_num)
    have := mul_le_mul_of_nonneg_right this uc0; linarith
  have δ : |d.val - X| ≤ u * c.val ^ 2 + u * v.val ^ 2 + u * X + u * c.val ^ 2 / 200 := by
    have h1 : |d.val - X| ≤ |d.val - (a.val - b.val)| + |(a.val - b.val) - X| := abs_sub_le _ _ _
    have h2 : u * (a.val - b.val) ≤ u * (X + 3 * (u * c.val ^ 2)) := mul_le_mul_of_nonneg_left ab_le hu0.le
    have h3 : u * (X + 3 * (u * c.val ^ 2)) = u * X + 3 * (u * (u * c.val ^ 2)) := by ring
    linarith [ed, eab]
  have δ2 : |d.val - X| ≤ 2005 / 1000 * (u * c.val ^ 2) := by
    refine δ.trans ?_
    have : u * v.val ^ 2 + u * X = u * c.val ^ 2 := by rw [hX]; ring
    linarith
  -- the root
  have sd_le : Real.sqrt d.val ≤ (2 : ℝ) ^ (1000 : ℤ) := by
    rw [Real.sqrt_le_iff]
    refine ⟨zpow_nonneg zero_le_two _, ?_⟩
    have h1 : d.val ≤ 4 * (2 : ℝ) ^ (1000 : ℤ) := by
      have h2 := (abs_le.1 δ2).2
      have h3 : u * c.val ^ 2 ≤ c.val ^ 2 := by
        have := mul_le_mul_of_nonneg_right (hu.le.trans (by norm_num : (1 : ℝ) / 10 ^ 15 ≤ 1)) (sq_nonneg c.val)
        linarith
      clear cc_lo
      generalize (2 : ℝ) ^ (1000 : ℤ) = T at cc_hi ⊢
      linarith
    refine h1.trans ?_
    rw [sq]
    refine mul_le_mul_of_nonneg_right ?_ (zpow_nonneg zero_le_two _)
    calc (4 : ℝ) = 2 ^ (2 : ℤ) := by norm_num
      _ ≤ 2 ^ (1000 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
  obtain ⟨rf, rv⟩ := fsqrt M df d0 sd_le
  have er : |r.val - Real.sqrt d.val| ≤ u * Real.sqrt d.val := by
    change |(M.sqrt_rn d).val - _| ≤ _
    rw [rv]
    have h := rn_rel_err M (sqrt_normal (isFloat64Unbounded_val df) d0)
    rwa [abs_of_nonneg (Real.sqrt_nonneg _)] at h
  have r0 : 0 ≤ r.val := by
    change 0 ≤ (M.sqrt_rn d).val
    rw [rv]; exact rn_nonneg M (Real.sqrt_nonneg _)
  set s := Real.sqrt d.val with hs
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have ss : s ^ 2 = d.val := Real.sq_sqrt d0
  refine ⟨rf, r0, ?_, fun vsmall => ?_⟩
  · have h1 : |r.val ^ 2 - d.val| ≤ u * s * (2 * s + u * s) := by
      rw [← ss, sq_sub_sq, abs_mul, mul_comm]
      refine mul_le_mul er ?_ (abs_nonneg _) (mul_nonneg hu0.le s0)
      have h := abs_le.1 er
      rw [abs_of_nonneg (by linarith)]; linarith [h.2]
    have h2 : u * s * (2 * s + u * s) = (2 * u + u ^ 2) * d.val := by rw [← ss]; ring
    have h3 : d.val ≤ X + 3 * (u * c.val ^ 2) := by
      have := (abs_le.1 δ2).2; linarith
    have h4 : (2 * u + u ^ 2) * d.val ≤ 2 * (u * X) + u * c.val ^ 2 / 200 := by
      have h5 : (2 * u + u ^ 2) * d.val ≤ (2 * u + u ^ 2) * (X + 3 * (u * c.val ^ 2)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      have h6 : (2 * u + u ^ 2) * (X + 3 * (u * c.val ^ 2))
          = 2 * (u * X) + u * (u * X) + (6 + 3 * u) * (u * (u * c.val ^ 2)) := by ring
      have h7 : u * (u * X) ≤ u * (u * c.val ^ 2) := mul_le_mul_of_nonneg_left uX hu0.le
      have h8 : (6 + 3 * u) * (u * (u * c.val ^ 2)) ≤ 7 * (u * (u * c.val ^ 2)) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hu0.le uc0)
      have h9 : u * (u * c.val ^ 2) ≤ u * c.val ^ 2 / 10 ^ 4 := by
        have : u ≤ 1 / 10 ^ 4 := hu.le.trans (by norm_num)
        have := mul_le_mul_of_nonneg_right this uc0; linarith
      linarith
    have h5 : |r.val ^ 2 - X| ≤ |r.val ^ 2 - d.val| + |d.val - X| := abs_sub_le _ _ _
    linarith [δ2]
  · set l := Real.sqrt X with hl
    have l0 : 0 < l := Real.sqrt_pos.2 X0
    have ll : l ^ 2 = X := Real.sq_sqrt X0.le
    have X_lo : 2399 / 10000 * c.val ^ 2 ≤ X := by
      have h := pow_le_pow_left₀ v0 vsmall 2
      rw [mul_pow] at h
      have : (8718 / 10000 : ℝ) ^ 2 ≤ 7601 / 10000 := by norm_num
      have := mul_le_mul_of_nonneg_right this (sq_nonneg c.val)
      rw [hX]; linarith
    have δX : |d.val - X| ≤ 9 * u * X := by
      refine δ2.trans ?_
      have := mul_le_mul_of_nonneg_left X_lo hu0.le
      linarith
    have sl : (1 - 9 * u) * l ≤ s := by
      have h1 : ((1 - 9 * u) * l) ^ 2 ≤ d.val := by
        have h2 := (abs_le.1 δX).1
        have h3 : (1 - 9 * u) ^ 2 ≤ 1 - 9 * u := by
          have : 0 ≤ 1 - 9 * u := by linarith
          have := mul_le_mul_of_nonneg_left (show 1 - 9 * u ≤ 1 by linarith) this
          rw [sq]; linarith
        have h4 := mul_le_mul_of_nonneg_right h3 X0.le
        rw [mul_pow, ll]; linarith
      exact Real.le_sqrt_of_sq_le h1
    have e1 : |s - l| ≤ 1003 / 1000 * u * c.val ^ 2 / l := by
      have h1 : |s - l| * (s + l) = |d.val - X| := by
        rw [← ss, ← ll, sq_sub_sq, abs_mul, abs_of_nonneg (by linarith : 0 ≤ s + l), mul_comm]
      have h2 : (2 - 9 * u) * l ≤ s + l := by linarith
      have h3 : |s - l| * ((2 - 9 * u) * l) ≤ 2005 / 1000 * (u * c.val ^ 2) :=
        (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans (h1 ▸ δ2)
      rw [le_div_iff₀ l0]
      have h4 : 0 ≤ |s - l| * l := mul_nonneg (abs_nonneg _) l0.le
      have h5 : (19999 / 10000 : ℝ) ≤ 2 - 9 * u := by linarith
      have h6 := mul_le_mul_of_nonneg_right h5 h4
      have h7 : |s - l| * ((2 - 9 * u) * l) = (2 - 9 * u) * (|s - l| * l) := by ring
      linarith
    have cl0 : 0 ≤ c.val ^ 2 / l := div_nonneg (sq_nonneg _) l0.le
    have e1' : |s - l| ≤ 1003 / 1000 * u * (c.val ^ 2 / l) := by
      rw [mul_div_assoc'] ; exact e1
    have ucl : 0 ≤ u * (c.val ^ 2 / l) := mul_nonneg hu0.le cl0
    have main : |r.val - l| ≤ (1005 / 1000 * (c.val ^ 2 / l) + l) * u := by
      have h1 : |r.val - l| ≤ |r.val - s| + |s - l| := abs_sub_le _ _ _
      have h2 : s ≤ l + 1003 / 1000 * u * (c.val ^ 2 / l) := by
        have := (abs_le.1 e1').2; linarith
      have h3 : u * s ≤ u * (l + 1003 / 1000 * u * (c.val ^ 2 / l)) := mul_le_mul_of_nonneg_left h2 hu0.le
      have h4 : u * (u * (c.val ^ 2 / l)) ≤ 1 / 1000 * (u * (c.val ^ 2 / l)) :=
        mul_le_mul_of_nonneg_right (hu.le.trans (by norm_num)) ucl
      have h5 : u * (l + 1003 / 1000 * u * (c.val ^ 2 / l))
          = u * l + 1003 / 1000 * (u * (u * (c.val ^ 2 / l))) := by ring
      linarith [er, e1']
    refine ⟨by rw [mul_div_assoc]; exact main, main.trans ?_⟩
    have h1 : c.val ^ 2 / l ≤ 4169 / 1000 * l := by
      rw [div_le_iff₀ l0]
      have : 4169 / 1000 * l * l = 4169 / 1000 * X := by rw [← ll]; ring
      linarith
    have h2 : 1005 / 1000 * (c.val ^ 2 / l) + l ≤ 52 / 10 * l := by linarith
    have h3 := mul_le_mul_of_nonneg_right h2 hu0.le
    linarith

/-- **`boundary_value`** (lines 26-31). Kind 0: the constant. Kind 1: one rounded product. Kind 2: `-∞` if not `v < c`;
otherwise the held root, with the page's bounds.
`v >= 0` and no overflow: `pieces`, which concludes `0 <= a <= b` and numbers below `10^15` on its rows.
`2^-500 <= c <= 2^500` in kind 2: `pieces` (circles have radius at least `9·10^-13`); `covers.md`, Assumes. -/
theorem boundary_value.contract (M : ArithModel) (c v : Float64Val) :
    boundary_value M 0 c v = c ∧
    (boundary_value M 1 c v = M.mul_rn c v ∧
      (c.IsFin → v.IsFin → |c.val * v.val| ≤ (2 : ℝ) ^ (1000 : ℤ) →
        (boundary_value M 1 c v).IsFin ∧ (boundary_value M 1 c v).val = M.rn (c.val * v.val))) ∧
    (¬ Float64Val.lt v c → boundary_value M 2 c v = .negInf) ∧
    (c.IsFin → v.IsFin → 0 ≤ v.val → v.val < c.val → (2 : ℝ) ^ (-500 : ℤ) ≤ c.val →
      c.val ≤ (2 : ℝ) ^ (500 : ℤ) →
      (boundary_value M 2 c v).IsFin ∧ 0 ≤ (boundary_value M 2 c v).val ∧
      |(boundary_value M 2 c v).val ^ 2 - (c.val ^ 2 - v.val ^ 2)| ≤ 401 / 100 * u * c.val ^ 2 ∧
      (v.val ≤ 8718 / 10000 * c.val →
        |(boundary_value M 2 c v).val - Real.sqrt (c.val ^ 2 - v.val ^ 2)| ≤
          (1005 / 1000 * c.val ^ 2 / Real.sqrt (c.val ^ 2 - v.val ^ 2) + Real.sqrt (c.val ^ 2 - v.val ^ 2)) * u ∧
        |(boundary_value M 2 c v).val - Real.sqrt (c.val ^ 2 - v.val ^ 2)| ≤
          52 / 10 * u * Real.sqrt (c.val ^ 2 - v.val ^ 2))) := by
  have flt_eq : NSOrbit.Rnd3a.flt v c ↔ Float64Val.lt v c := by
    cases v <;> cases c <;> exact Iff.rfl
  refine ⟨by simp [boundary_value], ⟨by simp [boundary_value], fun hc hv h => ?_⟩, fun h => ?_,
    fun hc hv v0 vc lo hi => ?_⟩
  · have e : boundary_value M 1 c v = M.mul_rn c v := by simp [boundary_value]
    rw [e]; exact fmul M hc hv h
  · simp [boundary_value, flt_eq, h]
  · have h : NSOrbit.Rnd3a.flt v c := by
      obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin hc
      obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin hv
      exact vc
    have e : boundary_value M 2 c v = M.sqrt_rn (M.sub_rn (M.mul_rn c c) (M.mul_rn v v)) := by
      simp [boundary_value, h]
    rw [e]; exact boundary_value_circle M hc hv v0 vc lo hi

/-! ## `segment` -/

/-- `segment(n)`, line 310: entry `k`. The added `0j` of the program changes neither part. -/
noncomputable def segment (M : ArithModel) (n : ℕ) (k : Fin n) : Disc :=
  ((M.sub_rn (M.div_rn (M.mul_rn (M.add_rn (lit M (k.val : ℝ)) (lit M (1 / 2))) float64Two) (lit M (n : ℝ)))
      float64One, float64Zero),
   M.div_rn (M.add_rn float64One (lit M (1 / 10 ^ 12))) (lit M (n : ℝ)))

/-- **`segment`** (lines 308-310). For `n` = 4 or 8 (`grids`, :329): the centres have imaginary part 0, all radii are
equal and finite, and the discs cover `[-1, 1]`. -/
theorem segment.contract (M : ArithModel) {n : ℕ} (hn : n = 4 ∨ n = 8) :
    (∀ k : Fin n, (segment M n k).1.2 = float64Zero) ∧ (∀ k l : Fin n, (segment M n k).2 = (segment M n l).2) ∧
    (∀ k : Fin n, (segment M n k).2.IsFin ∧ NonNegOrInf (segment M n k).2) ∧
    (∀ x : ℝ, -1 ≤ x → x ≤ 1 → ∃ k : Fin n, MidRad.Encloses (segment M n k) x ∧ (segment M n k).2.IsFin) := by
  have cover : ∀ x : ℝ, -1 ≤ x → x ≤ 1 → ∃ k : Fin n, ComplexF.IsFin (segment M n k).1 ∧ (segment M n k).2.IsFin ∧
      ‖(x : ℂ) - ComplexF.val (segment M n k).1‖ ≤ (segment M n k).2.val := by
    intro x h1 h2
    exact part_c_363 M n hn x h1 h2
  obtain ⟨k0, -, fin0, le0⟩ := cover 0 (by norm_num) zero_le_one
  have radius : ∀ k : Fin n, (segment M n k).2.IsFin ∧ NonNegOrInf (segment M n k).2 := fun k =>
    ⟨fin0, nonNegOrInf_of_fin fin0 (le_trans (norm_nonneg _) le0)⟩
  refine ⟨fun _ => rfl, fun _ _ => rfl, radius, fun x h1 h2 => ?_⟩
  obtain ⟨k, hc, hr, hle⟩ := cover x h1 h2
  exact ⟨k, ⟨(radius k).2, fun e => Kind.noConfusion e, fun _ => ⟨hc, hle⟩⟩, hr⟩

/-! ## The half axes of the ellipse (lines 292, 298) -/

noncomputable def halfAxisA (M : ArithModel) (rho : Float64Val) : Float64Val :=
  M.div_rn (M.add_rn rho (M.div_rn float64One rho)) float64Two

noncomputable def halfAxisB (M : ArithModel) (rho : Float64Val) : Float64Val :=
  M.div_rn (M.sub_rn rho (M.div_rn float64One rho)) float64Two

/-- The held half axes against the exact ones of the held parameter. -/
private lemma half_held_axes (M : ArithModel) {rho : Float64Val} (hf : rho.IsFin) (lo : 3 / 2 ≤ rho.val)
    (hi : rho.val ≤ 15) :
    (halfAxisA M rho).IsFin ∧ (halfAxisB M rho).IsFin ∧
    |(halfAxisA M rho).val - (rho.val + 1 / rho.val) / 2| ≤ 4 * u * ((rho.val + 1 / rho.val) / 2) ∧
    |(halfAxisB M rho).val - (rho.val - 1 / rho.val) / 2| ≤ 4 * u * ((rho.val - 1 / rho.val) / 2) ∧
    rho.val / 2 ≤ (rho.val + 1 / rho.val) / 2 ∧ 3 / 4 ≤ (rho.val + 1 / rho.val) / 2 ∧
    277 / 1000 * rho.val ≤ (rho.val - 1 / rho.val) / 2 ∧ 41 / 100 ≤ (rho.val - 1 / rho.val) / 2 := by
  have hu0 := u_pos
  have hu := u_small
  set h := rho.val with hh
  have h0 : 0 < h := by linarith
  have qlo : 1 / 15 ≤ 1 / h := one_div_le_one_div_of_le h0 hi
  have qhi : 1 / h ≤ 2 / 3 := by
    rw [div_le_iff₀ h0]; linarith
  have q0 : 0 < 1 / h := by positivity
  have small : ∀ x : ℝ, 1 / 16 ≤ x → (2 : ℝ) ^ (-1022 : ℤ) ≤ x := fun x hx =>
    le_trans (le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1022 : ℤ) ≤ -4)) (by norm_num)) hx
  have one : float64One.IsFin := trivial
  obtain ⟨qf, qv⟩ := fdiv M one hf h0.ne' (by
    rw [val_float64One, ← hh, abs_of_pos q0]; exact le_big (by linarith))
  rw [val_float64One, ← hh] at qv
  set q := M.div_rn float64One rho with hq
  have eq := rn_pm M (small (1 / h) (le_trans (by norm_num) qlo))
  rw [← qv] at eq
  have qpos : 0 < q.val := lt_of_lt_of_le (mul_pos (by linarith) q0) eq.1
  have qle : q.val ≤ 67 / 100 := by
    refine eq.2.trans ?_
    have := mul_le_mul_of_nonneg_left qhi (show (0 : ℝ) ≤ 1 + u by linarith)
    linarith
  -- sum and difference
  obtain ⟨sf, sv⟩ := fadd M hf qf (by rw [← hh, abs_of_pos (by linarith)]; exact le_big (by linarith))
  obtain ⟨tf, tv⟩ := fsub M hf qf (by rw [← hh, abs_of_nonneg (by linarith)]; exact le_big (by linarith))
  rw [← hh] at sv tv
  set s := M.add_rn rho q with hs
  set t := M.sub_rn rho q with ht
  have es := rn_pm M (small (h + q.val) (by linarith))
  rw [← sv] at es
  have et := rn_pm M (small (h - q.val) (by linarith))
  rw [← tv] at et
  have two : float64Two.IsFin := trivial
  have s0 : 0 < s.val := lt_of_lt_of_le (mul_pos (by linarith) (by linarith)) es.1
  have s_lo : 14 / 10 ≤ s.val := by
    refine le_trans ?_ es.1
    have h1 : (3 / 2 : ℝ) ≤ h + q.val := by linarith
    have := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 - u by linarith)
    linarith
  have s_hi : s.val ≤ 16 := by
    refine es.2.trans ?_
    have h1 : h + q.val ≤ 157 / 10 := by linarith
    have := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 + u by linarith)
    linarith
  have t_lo : 82 / 100 ≤ t.val := by
    refine le_trans ?_ et.1
    have h1 : (83 / 100 : ℝ) ≤ h - q.val := by linarith
    have := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 - u by linarith)
    linarith
  have t_hi : t.val ≤ 16 := by
    refine et.2.trans ?_
    have h1 : h - q.val ≤ 15 := by linarith
    have := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 + u by linarith)
    linarith
  obtain ⟨af, av⟩ := fdiv M sf two (by rw [val_float64Two]; norm_num) (by
    rw [val_float64Two, abs_of_pos (by linarith)]; exact le_big (by linarith))
  obtain ⟨bf, bv⟩ := fdiv M tf two (by rw [val_float64Two]; norm_num) (by
    rw [val_float64Two, abs_of_nonneg (by linarith)]; exact le_big (by linarith))
  rw [val_float64Two] at av bv
  have ea := rn_pm M (small (s.val / 2) (by linarith))
  rw [← av] at ea
  have eb := rn_pm M (small (t.val / 2) (by linarith))
  rw [← bv] at eb
  -- exact axes of the held parameter
  set Ah := (h + 1 / h) / 2 with hAh
  set Bh := (h - 1 / h) / 2 with hBh
  have Ah0 : h / 2 ≤ Ah := by rw [hAh]; linarith
  have Ah1 : 3 / 4 ≤ Ah := by linarith
  have h_inv : 1 / h ≤ 4 / 9 * h := by
    rw [div_le_iff₀ h0]
    have := mul_le_mul lo lo (by norm_num) h0.le
    linarith
  have Bh0 : 277 / 1000 * h ≤ Bh := by rw [hBh]; linarith
  have Bh1 : 41 / 100 ≤ Bh := by linarith
  have qh : 1 / (2 * h) ≤ 8 / 10 * Bh := by
    have h1 : 1 / (2 * h) = (1 / h) / 2 := by ring
    rw [h1]; linarith
  have sA : |s.val / 2 - Ah| ≤ 22 / 10 * u * Ah := by
    have h1 := (abs_le.1 (rn_rel_err_of_ge M (x := 1 / h) (by
      rw [abs_of_pos q0]; exact small _ (le_trans (by norm_num) qlo))))
    rw [abs_of_pos q0, ← qv] at h1
    have u1 : u * (1 / h) ≤ u * h := mul_le_mul_of_nonneg_left (by linarith) hu0.le
    have u2 : u * q.val ≤ u * h := mul_le_mul_of_nonneg_left (by linarith) hu0.le
    have u3 : u * q.val ≤ u * (1 / h) * (1 + u) := by
      have := mul_le_mul_of_nonneg_left eq.2 hu0.le
      linarith
    have uu : u * (u * (1 / h)) ≤ u * (1 / h) / 100 := by
      have := mul_le_mul_of_nonneg_right (hu.le.trans (by norm_num : (1 : ℝ) / 10 ^ 15 ≤ 1 / 100))
        (mul_nonneg hu0.le q0.le)
      linarith
    have e : u * (1 / h) * (1 + u) = u * (1 / h) + u * (u * (1 / h)) := by ring
    have target : u * Ah = u * h / 2 + u * (1 / h) / 2 := by rw [hAh]; ring
    have uh0 : 0 ≤ u * h := mul_nonneg hu0.le h0.le
    have uq0 : 0 ≤ u * (1 / h) := mul_nonneg hu0.le q0.le
    rw [abs_le]; rw [hAh] at *
    constructor <;> linarith [es.1, es.2, h1.1, h1.2]
  have tB : |t.val / 2 - Bh| ≤ 22 / 10 * u * Bh := by
    have h1 := (abs_le.1 (rn_rel_err_of_ge M (x := 1 / h) (by
      rw [abs_of_pos q0]; exact small _ (le_trans (by norm_num) qlo))))
    rw [abs_of_pos q0, ← qv] at h1
    have h2 := (abs_le.1 (show |t.val - (h - q.val)| ≤ u * (h - q.val) by
      rw [abs_le]; constructor <;> linarith [et.1, et.2]))
    have u2 : u * (h - q.val) ≤ u * (2 * Bh) + u * (u * (1 / h)) := by
      have : h - q.val ≤ 2 * Bh + u * (1 / h) := by rw [hBh]; linarith [h1.1]
      have := mul_le_mul_of_nonneg_left this hu0.le
      linarith
    have uu : u * (u * (1 / h)) ≤ u * (1 / h) / 100 := by
      have := mul_le_mul_of_nonneg_right (hu.le.trans (by norm_num : (1 : ℝ) / 10 ^ 15 ≤ 1 / 100))
        (mul_nonneg hu0.le q0.le)
      linarith
    have uqB : u * (1 / h) ≤ u * (16 / 10 * Bh) := by
      have : 1 / h ≤ 16 / 10 * Bh := by
        have e : 1 / (2 * h) = (1 / h) / 2 := by ring
        linarith [e ▸ qh]
      exact mul_le_mul_of_nonneg_left this hu0.le
    have uB0 : 0 ≤ u * Bh := mul_nonneg hu0.le (by linarith)
    rw [abs_le]; rw [hBh] at *
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have aA : |(M.div_rn s float64Two).val - Ah| ≤ 4 * u * Ah := by
    have h1 := abs_le.1 sA
    have h2 : u * (s.val / 2) ≤ u * (Ah * (1 + 1 / 100)) := by
      refine mul_le_mul_of_nonneg_left ?_ hu0.le
      have : 22 / 10 * u * Ah ≤ 1 / 100 * Ah := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith [h1.2]
    have uA : 0 ≤ u * Ah := mul_nonneg hu0.le (by linarith)
    rw [abs_le]; constructor <;> linarith [ea.1, ea.2, h1.1, h1.2]
  have bB : |(M.div_rn t float64Two).val - Bh| ≤ 4 * u * Bh := by
    have h1 := abs_le.1 tB
    have h2 : u * (t.val / 2) ≤ u * (Bh * (1 + 1 / 100)) := by
      refine mul_le_mul_of_nonneg_left ?_ hu0.le
      have : 22 / 10 * u * Bh ≤ 1 / 100 * Bh := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith [h1.2]
    have uB : 0 ≤ u * Bh := mul_nonneg hu0.le (by linarith)
    rw [abs_le]; constructor <;> linarith [eb.1, eb.2, h1.1, h1.2]
  exact ⟨af, bf, aA, bB, Ah0, Ah1, Bh0, Bh1⟩

/-- The held half axes against the exact ones of any parameter `ρ` within `2 u` of the held one (so both the fraction
`8/5` and the double 1.6). -/
private lemma half_axes (M : ArithModel) {rho : Float64Val} (hf : rho.IsFin) (lo : 3 / 2 ≤ rho.val)
    (hi : rho.val ≤ 15) {ρ : ℝ} (near : |ρ - rho.val| ≤ 2 * u * rho.val) :
    ((halfAxisA M rho).IsFin ∧ |(halfAxisA M rho).val - (ρ + 1 / ρ) / 2| ≤ 20 * u * ((ρ + 1 / ρ) / 2)) ∧
    ((halfAxisB M rho).IsFin ∧ |(halfAxisB M rho).val - (ρ - 1 / ρ) / 2| ≤ 20 * u * ((ρ - 1 / ρ) / 2)) ∧
    7 / 10 ≤ (ρ + 1 / ρ) / 2 ∧ 2 / 5 ≤ (ρ - 1 / ρ) / 2 ∧ (ρ - 1 / ρ) / 2 ≤ (ρ + 1 / ρ) / 2 ∧
    (ρ + 1 / ρ) / 2 ≤ 8 := by
  have hu0 := u_pos
  have hu := u_small
  obtain ⟨af, bf, aA, bB, Ah0, Ah1, Bh0, Bh1⟩ := half_held_axes M hf lo hi
  set h := rho.val with hh
  have h0 : 0 < h := by linarith
  set Ah := (h + 1 / h) / 2 with hAh
  set Bh := (h - 1 / h) / 2 with hBh
  -- the exact axes of `ρ`
  have dρ := abs_le.1 near
  have uh : u * h ≤ h / 100 := by
    have := mul_le_mul_of_nonneg_right (hu.le.trans (by norm_num : (1 : ℝ) / 10 ^ 15 ≤ 1 / 100)) h0.le
    linarith
  have ρ_lo : 147 / 100 ≤ ρ := by linarith [dρ.1]
  have ρ0 : 0 < ρ := by linarith
  have ρ_hi : ρ ≤ 1501 / 100 := by
    have : u * h ≤ 1 / 1000 := by
      have := mul_le_mul_of_nonneg_left hi hu0.le; linarith
    linarith [dρ.2]
  have hρ : 2 ≤ h * ρ := by
    have := mul_le_mul lo ρ_lo (by norm_num) h0.le
    linarith
  have inv_hρ : 1 / (h * ρ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hρ
  have inv0 : 0 ≤ 1 / (h * ρ) := by positivity
  set A := (ρ + 1 / ρ) / 2 with hA
  set B := (ρ - 1 / ρ) / 2 with hB
  have dA : |Ah - A| ≤ u * h := by
    have e : Ah - A = (h - ρ) * (1 - 1 / (h * ρ)) / 2 := by
      rw [hAh, hA]; field_simp; ring
    rw [e, abs_div, abs_mul, abs_two, abs_of_nonneg (show 0 ≤ 1 - 1 / (h * ρ) by linarith), abs_sub_comm]
    have := mul_le_mul near (show 1 - 1 / (h * ρ) ≤ 1 by linarith) (by linarith) (by positivity)
    linarith
  have dB : |Bh - B| ≤ 3 / 2 * u * h := by
    have e : Bh - B = (h - ρ) * (1 + 1 / (h * ρ)) / 2 := by
      rw [hBh, hB]; field_simp; ring
    rw [e, abs_div, abs_mul, abs_two, abs_of_nonneg (show 0 ≤ 1 + 1 / (h * ρ) by linarith), abs_sub_comm]
    have := mul_le_mul near (show 1 + 1 / (h * ρ) ≤ 3 / 2 by linarith) (by linarith) (by positivity)
    linarith
  have ρinv : 1 / ρ ≤ 681 / 1000 := by
    rw [div_le_iff₀ ρ0]; linarith
  have ρinv0 : 0 ≤ 1 / ρ := by positivity
  have A_lo : 7 / 10 ≤ A := by rw [hA]; linarith
  have B_lo : 2 / 5 ≤ B := by
    have : 1 / ρ ≤ 100 / 147 := one_div_le_one_div_of_le (by norm_num) ρ_lo |>.trans (by norm_num)
    have ρ_lo' : 149 / 100 ≤ ρ := by
      have : u * h ≤ h / 1000 := by
        have := mul_le_mul_of_nonneg_right (hu.le.trans (by norm_num : (1 : ℝ) / 10 ^ 15 ≤ 1 / 1000)) h0.le
        linarith
      linarith [dρ.1]
    have : 1 / ρ ≤ 100 / 149 := (one_div_le_one_div_of_le (by norm_num) ρ_lo').trans (by norm_num)
    rw [hB]; linarith
  have BA : B ≤ A := by rw [hA, hB]; linarith
  have A_hi : A ≤ 8 := by rw [hA]; linarith
  have AhA : h / 2 ≤ A + u * h := by have := (abs_le.1 dA).2; linarith
  have uh' : u * h ≤ u * (21 / 10 * A) := mul_le_mul_of_nonneg_left (by linarith) hu0.le
  have BhB : 277 / 1000 * h ≤ B + 3 / 2 * u * h := by have := (abs_le.1 dB).2; linarith
  have uh'' : u * h ≤ u * (4 * B) := mul_le_mul_of_nonneg_left (by linarith) hu0.le
  have uA0 : 0 ≤ u * A := mul_nonneg hu0.le (by linarith)
  have uB0 : 0 ≤ u * B := mul_nonneg hu0.le (by linarith)
  refine ⟨⟨af, ?_⟩, ⟨bf, ?_⟩, A_lo, B_lo, BA, A_hi⟩
  · change |(halfAxisA M rho).val - A| ≤ 20 * u * A
    have h1 : 4 * u * Ah ≤ 4 * u * (A * (1 + 1 / 10)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      have := (abs_le.1 dA).2
      linarith [u_small]
    have h2 : |(halfAxisA M rho).val - A| ≤ |(halfAxisA M rho).val - Ah| + |Ah - A| := abs_sub_le _ _ _
    linarith
  · change |(halfAxisB M rho).val - B| ≤ 20 * u * B
    have h1 : 4 * u * Bh ≤ 4 * u * (B * (1 + 1 / 10)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      have h3 := (abs_le.1 dB).2
      have h4 : u * h ≤ B / 100 := by
        have := mul_le_mul_of_nonneg_left hi hu0.le
        linarith [u_small]
      linarith
    have h2 : |(halfAxisB M rho).val - B| ≤ |(halfAxisB M rho).val - Bh| + |Bh - B| := abs_sub_le _ _ _
    linarith

/-! ### to be replaced by Audit/Common: functions of NumPy and Python -/

/-- `np.cos` of a double in `[0, π]`: absolute error `4·10^-6` (`Assumptions.md`, section 8, L7; the page's
assumption). A relative `u` is allowed on top. -/
def np.cos (x : Float64Val) : Prog Float64Val :=
  Lib.approx (x.IsFin ∧ 0 ≤ x.val ∧ x.val ≤ Real.pi) u (4 / 10 ^ 6) (Real.cos x.val)

def np.sin (x : Float64Val) : Prog Float64Val :=
  Lib.approx (x.IsFin ∧ 0 ≤ x.val ∧ x.val ≤ Real.pi) u (4 / 10 ^ 6) (Real.sin x.val)

theorem np.exists_cos (x : Float64Val) : ∃ f, f ∈ np.cos x :=
  Lib.exists_approx le_rfl ((eta_le 0 (by norm_num)).trans (by unfold u; norm_num))

theorem np.exists_sin (x : Float64Val) : ∃ f, f ∈ np.sin x :=
  Lib.exists_approx le_rfl ((eta_le 0 (by norm_num)).trans (by unfold u; norm_num))

/-- `math.hypot`: below one unit in the last place (`Assumptions.md`, section 8, L10), so a relative error `2 u`. -/
def math.hypot (x y : Float64Val) : Prog Float64Val :=
  Lib.rel (x.IsFin ∧ y.IsFin) (2 * u) (Real.sqrt (x.val ^ 2 + y.val ^ 2))

theorem math.exists_hypot (x y : Float64Val) : ∃ f, f ∈ math.hypot x y :=
  Lib.exists_rel (by linarith [u_pos])

/-! ## `ellipse_boundary` -/

/-- Line 291: the angle of entry `k`. -/
noncomputable def ellipse_boundary.theta (M : ArithModel) (n k : ℕ) : Float64Val :=
  M.div_rn (M.mul_rn (M.add_rn (lit M (k : ℝ)) (lit M (1 / 2))) (lit M NSOrbit.Rnd4c.piDouble)) (lit M (n : ℝ))

/-- Line 293: the radius, the same for all entries. -/
noncomputable def ellipse_boundary.radius (M : ArithModel) (rho : Float64Val) (n : ℕ) : Float64Val :=
  M.mul_rn (M.div_rn (M.div_rn (M.mul_rn (halfAxisA M rho) (lit M NSOrbit.Rnd4c.piDouble)) (lit M (n : ℝ)))
    float64Two) (M.add_rn float64One (lit M (1 / 10 ^ 12)))

/-- `ellipse_boundary(rho, n)`, lines 289-293. -/
noncomputable def ellipse_boundary (M : ArithModel) (rho : Float64Val) (n : ℕ) : Prog (Fin n → Disc) :=
  Prog.each fun k => do
    let c ← np.cos (ellipse_boundary.theta M n k.val)
    let s ← np.sin (ellipse_boundary.theta M n k.val)
    pure ((M.mul_rn (halfAxisA M rho) c, M.mul_rn (halfAxisB M rho) s), ellipse_boundary.radius M rho n)

theorem ellipse_boundary.exists_result (M : ArithModel) (rho : Float64Val) (n : ℕ) :
    ∃ r, r ∈ ellipse_boundary M rho n :=
  Prog.exists_each fun _ => Prog.exists_bind (np.exists_cos _) fun _ _ =>
    Prog.exists_bind (np.exists_sin _) fun _ _ => Prog.exists_pure _

private lemma nat_held (M : ArithModel) (n : ℕ) (hn : n ≤ 1000) :
    (lit M (n : ℝ)).IsFin ∧ (lit M (n : ℝ)).val = n := by
  have h1 : (n : ℝ) ≤ 1000 := by exact_mod_cast hn
  have h := flit M (x := (n : ℝ)) (by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact le_big (by linarith))
  exact ⟨h.1, h.2.trans (rn_of_isFloat64 M (isFloat64_natCast (by omega)))⟩

private lemma half_held (M : ArithModel) : (lit M (1 / 2 : ℝ)).IsFin ∧ (lit M (1 / 2 : ℝ)).val = 1 / 2 := by
  have h := flit M (x := (1 / 2 : ℝ)) (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; exact le_big (by norm_num))
  exact ⟨h.1, h.2.trans (rn_of_isFloat64 M isFloat64_half)⟩

private lemma pi_between : 314 / 100 ≤ NSOrbit.Rnd4c.piDouble ∧ NSOrbit.Rnd4c.piDouble ≤ 31416 / 10000 := by
  unfold NSOrbit.Rnd4c.piDouble; constructor <;> norm_num

private lemma pi_held (M : ArithModel) : (lit M NSOrbit.Rnd4c.piDouble).IsFin ∧
    (lit M NSOrbit.Rnd4c.piDouble).val = NSOrbit.Rnd4c.piDouble := by
  have h := flit M (x := NSOrbit.Rnd4c.piDouble) (by
    rw [abs_of_nonneg (le_trans (by norm_num) pi_between.1)]
    exact le_big (le_trans pi_between.2 (by norm_num)))
  exact ⟨h.1, h.2.trans (rn_of_isFloat64 M isFloat64_piDouble_363)⟩

private lemma small3 (x : ℝ) (hx : 1 / 1000 ≤ x) : (2 : ℝ) ^ (-1022 : ℤ) ≤ x :=
  le_trans (le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1022 : ℤ) ≤ -10))
    (by norm_num [zpow_neg])) hx

/-- The angle of entry `k`: line 291. -/
private lemma eb_theta (M : ArithModel) {n : ℕ} (hn : n = 24 ∨ n = 28) (k : Fin n) :
    (ellipse_boundary.theta M n k.val).IsFin ∧
      0 ≤ (ellipse_boundary.theta M n k.val).val ∧ (ellipse_boundary.theta M n k.val).val ≤ Real.pi ∧
      |(ellipse_boundary.theta M n k.val).val - ((k.val : ℝ) + 1 / 2) * Real.pi / n| ≤ 20 * u := by
  have hu0 := u_pos
  have hu := u_small
  have big : ∀ x : ℝ, |x| ≤ 1000 → |x| ≤ (2 : ℝ) ^ (1000 : ℤ) := fun x h => le_big (h.trans (by norm_num))
  have n_lo : (24 : ℝ) ≤ n := by rcases hn with rfl | rfl <;> norm_num
  have n_hi : (n : ℝ) ≤ 28 := by rcases hn with rfl | rfl <;> norm_num
  have n0 : (0 : ℝ) < n := by linarith
  have nn : n ≤ 28 := by rcases hn with rfl | rfl <;> norm_num
  have pf := pi_held M
  have p_lo : 314 / 100 ≤ NSOrbit.Rnd4c.piDouble := pi_between.1
  have p_hi : NSOrbit.Rnd4c.piDouble ≤ 315 / 100 := le_trans pi_between.2 (by norm_num)
  have p_hi' : NSOrbit.Rnd4c.piDouble ≤ 31416 / 10000 := pi_between.2
  have p_err : |NSOrbit.Rnd4c.piDouble - Real.pi| ≤ 2 * u := piDouble_err_363
  set p := NSOrbit.Rnd4c.piDouble with hp
  have nf := nat_held M n (by omega)
  have small := small3
  have kn : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
  have k0 : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
  have kf : (lit M (k.val : ℝ)).IsFin ∧ (lit M (k.val : ℝ)).val = k.val := by
    exact nat_held M k.val (by have := k.isLt; omega)
  have hf := half_held M
  have sumf : IsFloat64 ((k.val : ℝ) + 1 / 2) := by
    have h := isFloat64_dyadic (m := 2 * (k.val : ℤ) + 1) (e := -1) (by
      have := k.isLt; rw [abs_of_nonneg (by positivity)]; omega) (by norm_num) (by norm_num)
    convert h using 1; push_cast; rw [zpow_neg_one]; ring
  obtain ⟨s1f, s1v⟩ := fadd M kf.1 hf.1 (big _ (by
    rw [kf.2, hf.2, abs_of_nonneg (by positivity)]; linarith))
  rw [kf.2, hf.2, rn_of_isFloat64 M sumf] at s1v
  set s1 := M.add_rn (lit M (k.val : ℝ)) (lit M (1 / 2)) with hs1
  set w := (k.val : ℝ) + 1 / 2 with hw
  have w_lo : 1 / 2 ≤ w := by linarith
  have w_hi : w ≤ n - 1 / 2 := by linarith
  have w0 : 0 < w := by linarith
  have wp0 : 0 < w * p := mul_pos w0 (by linarith)
  have wp_lo : 1 ≤ w * p := by
    have := mul_le_mul w_lo p_lo (by norm_num) w0.le; linarith
  have wp_hi : w * p ≤ 100 := by
    have := mul_le_mul (show w ≤ 28 by linarith) p_hi (by linarith) (by norm_num); linarith
  obtain ⟨mf, mv⟩ := fmul M s1f pf.1 (big _ (by rw [s1v, pf.2, abs_of_pos wp0]; linarith))
  rw [s1v, pf.2] at mv
  set m := M.mul_rn s1 (lit M p) with hm
  have em := rn_pm M (small (w * p) (by linarith))
  rw [← mv] at em
  have m_lo : 9 / 10 ≤ m.val := by
    refine le_trans ?_ em.1
    have := mul_le_mul_of_nonneg_left wp_lo (show (0 : ℝ) ≤ 1 - u by linarith); linarith
  have m_hi : m.val ≤ 101 := by
    refine em.2.trans ?_
    have := mul_le_mul_of_nonneg_left wp_hi (show (0 : ℝ) ≤ 1 + u by linarith); linarith
  have qlo : 9 / 280 ≤ m.val / n := by
    rw [le_div_iff₀ n0]; linarith
  have qhi : m.val / n ≤ 101 := by
    rw [div_le_iff₀ n0]; linarith
  obtain ⟨tf, tv⟩ := fdiv M mf nf.1 (by rw [nf.2]; exact n0.ne') (big _ (by
    rw [nf.2, abs_of_nonneg (by positivity)]; linarith))
  rw [nf.2] at tv
  have et := rn_pm M (small (m.val / n) (by linarith))
  rw [← tv] at et
  have key : |(M.div_rn m (lit M (n : ℝ))).val - w * p / n| ≤ 3 * u * (w * p / n) := by
    have h1 : (1 - u) * (w * p / n) ≤ m.val / n := by
      rw [mul_div_assoc']; exact div_le_div_of_nonneg_right em.1 n0.le
    have h2 : m.val / n ≤ (1 + u) * (w * p / n) := by
      rw [mul_div_assoc']; exact div_le_div_of_nonneg_right em.2 n0.le
    have X0 : 0 ≤ w * p / n := div_nonneg wp0.le n0.le
    have h3 : (1 - u) * ((1 - u) * (w * p / n)) ≤ (1 - u) * (m.val / n) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    have h4 : (1 + u) * (m.val / n) ≤ (1 + u) * ((1 + u) * (w * p / n)) :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    have uX : 0 ≤ u * (w * p / n) := mul_nonneg hu0.le X0
    have uuX : u * (u * (w * p / n)) ≤ u * (w * p / n) := by
      have := mul_le_mul_of_nonneg_right (show u ≤ 1 by linarith) uX; linarith
    rw [abs_le]; constructor <;> nlinarith [et.1, et.2]
  have X_hi : w * p / n ≤ (n - 1 / 2) * p / n :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right w_hi (by linarith)) n0.le
  have X4 : w * p / n ≤ 315 / 100 := by
    refine X_hi.trans ?_
    rw [div_le_iff₀ n0]
    have := mul_le_mul (show (n : ℝ) - 1 / 2 ≤ n by linarith) p_hi (by linarith) n0.le
    linarith
  have X0 : 0 ≤ w * p / n := div_nonneg wp0.le n0.le
  refine ⟨tf, ?_, ?_, ?_⟩
  · change 0 ≤ (M.div_rn m (lit M (n : ℝ))).val
    rw [tv]; exact rn_nonneg M (le_trans (by norm_num) qlo)
  · change (M.div_rn m (lit M (n : ℝ))).val ≤ Real.pi
    have h1 : (M.div_rn m (lit M (n : ℝ))).val ≤ (1 + 3 * u) * (w * p / n) := by
      have := (abs_le.1 key).2; linarith
    have h2 : (n - 1 / 2) * p / n ≤ 3095 / 1000 := by
      rw [div_le_iff₀ n0]
      have : (n - 1 / 2) * p ≤ (n - 1 / 2) * (31416 / 10000) := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        rw [hp]; unfold NSOrbit.Rnd4c.piDouble; norm_num
      linarith
    have h3 : (1 + 3 * u) * (w * p / n) ≤ (1 + 3 * u) * (3095 / 1000) :=
      mul_le_mul_of_nonneg_left (X_hi.trans h2) (by linarith)
    have := Real.pi_gt_d2
    linarith
  · change |(M.div_rn m (lit M (n : ℝ))).val - w * Real.pi / n| ≤ 20 * u
    have h1 : |w * p / n - w * Real.pi / n| ≤ 2 * u := by
      have e : w * p / n - w * Real.pi / n = w / n * (p - Real.pi) := by ring
      have wn : w / n ≤ 1 := by rw [div_le_one n0]; linarith
      rw [e, abs_mul, abs_of_nonneg (div_nonneg w0.le n0.le)]
      have := mul_le_mul wn p_err (abs_nonneg _) zero_le_one
      linarith
    have h2 : 3 * u * (w * p / n) ≤ 3 * u * (315 / 100) := mul_le_mul_of_nonneg_left X4 (by linarith)
    have h3 := abs_sub_le (M.div_rn m (lit M (n : ℝ))).val (w * p / n) (w * Real.pi / n)
    linarith

/-- A half axis times a cosine or sine of NumPy. -/
private lemma eb_mul (M : ArithModel) (X : ℝ) (x f : Float64Val) (y y' : ℝ) (X0 : 0 < X) (X8 : X ≤ 8)
    (xf : x.IsFin) (ff : f.IsFin) (X3 : 1 / 1000 ≤ X) (ex : |x.val - X| ≤ 20 * u * X) (y1 : |y| ≤ 1)
    (ef : |f.val - y| ≤ 401 / 10 ^ 8) (ey : |y - y'| ≤ 20 * u) :
    (M.mul_rn x f).IsFin ∧ |(M.mul_rn x f).val - X * y'| ≤ 402 / 10 ^ 8 * X := by
  have hu0 := u_pos
  have hu := u_small
  have big : ∀ x : ℝ, |x| ≤ 1000 → |x| ≤ (2 : ℝ) ^ (1000 : ℤ) := fun x h => le_big (h.trans (by norm_num))
  have xX : x.val ≤ X * (1001 / 1000) := by
    have h1 := mul_le_mul_of_nonneg_right (show 20 * u ≤ 1 / 1000 by linarith) X0.le
    have := (abs_le.1 ex).2; linarith
  have x0 : 0 ≤ x.val := by
    have h1 := mul_le_mul_of_nonneg_right (show 20 * u ≤ 1 / 1000 by linarith) X0.le
    have := (abs_le.1 ex).1; linarith
  have f1 : |f.val| ≤ 1001 / 1000 := by
    have := abs_sub_abs_le_abs_sub f.val y; linarith
  have xf1 : |x.val * f.val| ≤ 9 := by
    rw [abs_mul, abs_of_nonneg x0]
    have := mul_le_mul (show x.val ≤ 801 / 100 by linarith) f1 (abs_nonneg _) (by norm_num)
    linarith
  obtain ⟨mf, mv⟩ := fmul M xf ff (big _ (by linarith))
  refine ⟨mf, ?_⟩
  have e1 : |(M.mul_rn x f).val - x.val * f.val| ≤ u * (X * (1003 / 1000)) + etaMin / 2 := by
    rw [mv]
    refine (abs_rn_sub_le M _).trans (add_le_add (mul_le_mul_of_nonneg_left ?_ hu0.le) le_rfl)
    rw [abs_mul, abs_of_nonneg x0]
    have := mul_le_mul xX f1 (abs_nonneg _) (by positivity); linarith
  have e2 : |x.val * f.val - X * f.val| ≤ 20 * u * X * (1001 / 1000) := by
    rw [← sub_mul, abs_mul]
    exact mul_le_mul ex f1 (abs_nonneg _) (by positivity)
  have e3 : |X * f.val - X * y'| ≤ X * (401 / 10 ^ 8 + 20 * u) := by
    rw [← mul_sub, abs_mul, abs_of_pos X0]
    refine mul_le_mul_of_nonneg_left ?_ X0.le
    have := abs_sub_le f.val y y'; linarith
  have eta : etaMin / 2 ≤ u * X := by
    have h1 : etaMin / 2 ≤ u * (1 / 1000) := by linarith [eta_small (c := 1 / 1000) le_rfl, etaMin_pos]
    exact h1.trans (mul_le_mul_of_nonneg_left X3 hu0.le)
  have uX : u * X ≤ X / 10 ^ 12 := by
    have := mul_le_mul_of_nonneg_right (show u ≤ 1 / 10 ^ 12 by linarith) X0.le; linarith
  have h1 := abs_sub_le (M.mul_rn x f).val (x.val * f.val) (X * y')
  have h2 := abs_sub_le (x.val * f.val) (X * f.val) (X * y')
  linarith

/-- The radius of line 293 is at least `A·π/(2n)`. -/
private lemma eb_radius (M : ArithModel) {rho : Float64Val} {n : ℕ} (hn : n = 24 ∨ n = 28) {A : ℝ}
    (af : (halfAxisA M rho).IsFin) (aA : |(halfAxisA M rho).val - A| ≤ 20 * u * A) (A_lo : 7 / 10 ≤ A)
    (A_hi : A ≤ 8) :
    (ellipse_boundary.radius M rho n).IsFin ∧
      A * (Real.pi / (2 * n)) ≤ (ellipse_boundary.radius M rho n).val := by
  have hu0 := u_pos
  have hu := u_small
  have big : ∀ x : ℝ, |x| ≤ 1000 → |x| ≤ (2 : ℝ) ^ (1000 : ℤ) := fun x h => le_big (h.trans (by norm_num))
  have n_lo : (24 : ℝ) ≤ n := by rcases hn with rfl | rfl <;> norm_num
  have n_hi : (n : ℝ) ≤ 28 := by rcases hn with rfl | rfl <;> norm_num
  have n0 : (0 : ℝ) < n := by linarith
  have nn : n ≤ 28 := by rcases hn with rfl | rfl <;> norm_num
  have pf := pi_held M
  have p_lo : 314 / 100 ≤ NSOrbit.Rnd4c.piDouble := pi_between.1
  have p_hi : NSOrbit.Rnd4c.piDouble ≤ 315 / 100 := le_trans pi_between.2 (by norm_num)
  have p_err : |NSOrbit.Rnd4c.piDouble - Real.pi| ≤ 2 * u := piDouble_err_363
  set p := NSOrbit.Rnd4c.piDouble with hp
  have nf := nat_held M n (by omega)
  have small := small3
  set a := halfAxisA M rho with ha
  have A0 : 0 < A := by linarith
  have uA : 20 * u * A ≤ A / 1000 := by
    have := mul_le_mul_of_nonneg_right (show 20 * u ≤ 1 / 1000 by linarith) A0.le; linarith
  have a_lo : A * (999 / 1000) ≤ a.val := by have := (abs_le.1 aA).1; linarith
  have a_hi : a.val ≤ A * (1001 / 1000) := by have := (abs_le.1 aA).2; linarith
  set h := Real.pi / (2 * n) with hh
  have pi_lo : 314 / 100 ≤ Real.pi := by have := Real.pi_gt_d2; linarith
  have h0 : 0 < h := div_pos Real.pi_pos (by linarith)
  have ap_lo : 2 ≤ a.val * p := by
    have h1 : 69 / 100 ≤ a.val := by linarith
    have := mul_le_mul h1 p_lo (by norm_num) (le_trans (by norm_num) h1); linarith
  have ap_hi : a.val * p ≤ 26 := by
    have h1 : a.val ≤ 801 / 100 := by linarith
    have := mul_le_mul h1 p_hi (by linarith) (by norm_num); linarith
  have ap0 : 0 < a.val * p := by linarith
  obtain ⟨m1f, m1v⟩ := fmul M af pf.1 (big _ (by rw [pf.2, abs_of_pos ap0]; linarith))
  rw [pf.2] at m1v
  set m1 := M.mul_rn a (lit M p) with hm1
  have e1 := rn_pm M (small (a.val * p) (by linarith))
  rw [← m1v] at e1
  have m1_lo : 19 / 10 ≤ m1.val := by
    refine le_trans ?_ e1.1
    have := mul_le_mul_of_nonneg_left ap_lo (show (0 : ℝ) ≤ 1 - u by linarith); linarith
  have m1_hi : m1.val ≤ 27 := by
    refine e1.2.trans ?_
    have := mul_le_mul_of_nonneg_left ap_hi (show (0 : ℝ) ≤ 1 + u by linarith); linarith
  have q1lo : 1 / 20 ≤ m1.val / n := by rw [le_div_iff₀ n0]; linarith
  have q1hi : m1.val / n ≤ 2 := by rw [div_le_iff₀ n0]; linarith
  obtain ⟨m2f, m2v⟩ := fdiv M m1f nf.1 (by rw [nf.2]; exact n0.ne') (big _ (by
    rw [nf.2, abs_of_nonneg (by linarith)]; linarith))
  rw [nf.2] at m2v
  set m2 := M.div_rn m1 (lit M (n : ℝ)) with hm2
  have e2 := rn_pm M (small (m1.val / n) (by linarith))
  rw [← m2v] at e2
  have m2_lo : 4 / 100 ≤ m2.val := by
    refine le_trans ?_ e2.1
    have := mul_le_mul_of_nonneg_left q1lo (show (0 : ℝ) ≤ 1 - u by linarith); linarith
  have m2_hi : m2.val ≤ 3 := by
    refine e2.2.trans ?_
    have := mul_le_mul_of_nonneg_left q1hi (show (0 : ℝ) ≤ 1 + u by linarith); linarith
  have two : float64Two.IsFin := trivial
  obtain ⟨m3f, m3v⟩ := fdiv M m2f two (by rw [val_float64Two]; norm_num) (big _ (by
    rw [val_float64Two, abs_of_nonneg (by linarith)]; linarith))
  rw [val_float64Two] at m3v
  set m3 := M.div_rn m2 float64Two with hm3
  have e3 := rn_pm M (small (m2.val / 2) (by linarith))
  rw [← m3v] at e3
  have m3_lo : 19 / 1000 ≤ m3.val := by
    refine le_trans ?_ e3.1
    have := mul_le_mul_of_nonneg_left (show 2 / 100 ≤ m2.val / 2 by linarith)
      (show (0 : ℝ) ≤ 1 - u by linarith)
    linarith
  have m3_hi : m3.val ≤ 2 := by
    refine e3.2.trans ?_
    have := mul_le_mul_of_nonneg_left (show m2.val / 2 ≤ 3 / 2 by linarith) (show (0 : ℝ) ≤ 1 + u by linarith)
    linarith
  -- the factor
  have cf : (lit M (1 / 10 ^ 12 : ℝ)).IsFin ∧ (lit M (1 / 10 ^ 12 : ℝ)).val = M.rn (1 / 10 ^ 12) :=
    flit M (big _ (by rw [abs_of_pos] <;> norm_num))
  have ec := rn_pm M (small (1 / 10 ^ 12 * 1000000000) (by norm_num))
  have ec' := rn_rel_err_of_ge M (x := 1 / 10 ^ 12) (by
    rw [abs_of_pos (by norm_num)]
    exact le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1022 : ℤ) ≤ -50)) (by norm_num))
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10 ^ 12), ← cf.2, abs_le] at ec'
  have c_lo : 9 / 10 ^ 13 ≤ (lit M (1 / 10 ^ 12 : ℝ)).val := by linarith [ec'.1]
  have c_hi : (lit M (1 / 10 ^ 12 : ℝ)).val ≤ 2 / 10 ^ 12 := by linarith [ec'.2]
  have one : float64One.IsFin := trivial
  obtain ⟨wf, wv⟩ := fadd M one cf.1 (big _ (by
    rw [val_float64One, abs_of_nonneg (by linarith)]; linarith))
  rw [val_float64One] at wv
  set w := M.add_rn float64One (lit M (1 / 10 ^ 12)) with hw
  have ew := rn_pm M (small (1 + (lit M (1 / 10 ^ 12 : ℝ)).val) (by linarith))
  rw [← wv] at ew
  have w_lo : 1 + 8 / 10 ^ 13 ≤ w.val := by
    refine le_trans ?_ ew.1
    have h1 : 1 + 9 / 10 ^ 13 ≤ 1 + (lit M (1 / 10 ^ 12 : ℝ)).val := by linarith
    have := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 - u by linarith)
    linarith
  have w_hi : w.val ≤ 101 / 100 := by
    refine ew.2.trans ?_
    have h1 : 1 + (lit M (1 / 10 ^ 12 : ℝ)).val ≤ 1001 / 1000 := by linarith
    have := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 + u by linarith)
    linarith
  have mw0 : 0 ≤ m3.val * w.val := mul_nonneg (by linarith) (by linarith)
  obtain ⟨rf, rv⟩ := fmul M m3f wf (big _ (by
    rw [abs_of_nonneg mw0]
    have := mul_le_mul m3_hi w_hi (by linarith) (by norm_num); linarith))
  refine ⟨rf, ?_⟩
  change A * h ≤ (M.mul_rn m3 w).val
  have e4 := rn_pm M (small (m3.val * w.val) (by
    have := mul_le_mul m3_lo (show (1 : ℝ) ≤ w.val by linarith) zero_le_one (by linarith)
    linarith))
  rw [← rv] at e4
  refine le_trans ?_ e4.1
  -- `m3 >= (1 - u)^3 a p / (2 n)`
  have X1 : (1 - u) * (a.val * p) / n ≤ m1.val / n := div_le_div_of_nonneg_right e1.1 n0.le
  have X2 : (1 - u) * ((1 - u) * (a.val * p) / n) ≤ m2.val :=
    (mul_le_mul_of_nonneg_left X1 (by linarith)).trans e2.1
  have X3 : (1 - u) * ((1 - u) * ((1 - u) * (a.val * p) / n) / 2) ≤ m3.val :=
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right X2 zero_le_two) (by linarith)).trans e3.1
  set X := a.val * p / (2 * n) with hXdef
  have X0 : 0 ≤ X := div_nonneg ap0.le (by linarith)
  have X3' : (1 - u) ^ 3 * X ≤ m3.val := by
    refine le_of_eq_of_le ?_ X3
    rw [hXdef]; ring
  have Ah : (1 - 30 * u) * (A * h) ≤ X := by
    have h1 : A * (1 - 20 * u) ≤ a.val := by have := (abs_le.1 aA).1; linarith
    have h2 : Real.pi * (1 - u) ≤ p := by
      have := (abs_le.1 p_err).1
      have h3 := mul_le_mul_of_nonneg_right pi_lo hu0.le
      linarith
    have h4 : A * (1 - 20 * u) * (Real.pi * (1 - u)) ≤ a.val * p :=
      mul_le_mul h1 h2 (mul_nonneg (by linarith) (by linarith)) (le_trans (by positivity) a_lo)
    have h5 : (1 - 30 * u) * (A * Real.pi) ≤ a.val * p := by
      refine le_trans ?_ h4
      have e : A * (1 - 20 * u) * (Real.pi * (1 - u)) = (1 - 21 * u + 20 * u ^ 2) * (A * Real.pi) := by ring
      rw [e]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg A0.le Real.pi_pos.le)
      have := sq_nonneg u; linarith
    have e : (1 - 30 * u) * (A * h) = (1 - 30 * u) * (A * Real.pi) / (2 * n) := by rw [hh]; ring
    rw [e, hXdef]; exact div_le_div_of_nonneg_right h5 (by linarith)
  have Ah0 : 0 ≤ A * h := mul_nonneg A0.le h0.le
  have m3w : (1 - u) ^ 3 * X * (1 + 8 / 10 ^ 13) ≤ m3.val * w.val :=
    mul_le_mul X3' w_lo (by norm_num) (by linarith)
  have fin : A * h ≤ (1 - u) * ((1 - u) ^ 3 * ((1 - 30 * u) * (A * h)) * (1 + 8 / 10 ^ 13)) := by
    have e : (1 - u) * ((1 - u) ^ 3 * ((1 - 30 * u) * (A * h)) * (1 + 8 / 10 ^ 13))
        = ((1 - u) ^ 4 * (1 - 30 * u) * (1 + 8 / 10 ^ 13)) * (A * h) := by ring
    rw [e]
    refine le_mul_of_one_le_left Ah0 ?_
    unfold u; norm_num
  refine fin.trans (mul_le_mul_of_nonneg_left (le_trans ?_ m3w) (by linarith))
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Ah ?_) (by norm_num)
  exact pow_nonneg (by linarith) 3

/-- The arc between an angle and a centre angle at most `h` away. -/
private lemma eb_arc {A B h θ t' : ℝ} (A0 : 0 < A) (B0 : 0 < B) (BA : B ≤ A) (h0 : 0 < h) (h_hi : h ≤ 66 / 1000)
    (dist : |θ - t'| ≤ h) :
    ‖(⟨A * Real.cos θ, B * Real.sin θ⟩ : ℂ) - ⟨A * Real.cos t', B * Real.sin t'⟩‖ ≤ A * (h - h ^ 3 / 25) := by
  set d := (θ - t') / 2 with hd
  set m := (θ + t') / 2 with hm
  have θm : θ = m + d := by rw [hm, hd]; ring
  have tm : t' = m - d := by rw [hm, hd]; ring
  have dc : Real.cos θ - Real.cos t' = -(2 * Real.sin m * Real.sin d) := by
    rw [θm, tm, Real.cos_add, Real.cos_sub]; ring
  have ds : Real.sin θ - Real.sin t' = 2 * Real.cos m * Real.sin d := by
    rw [θm, tm, Real.sin_add, Real.sin_sub]; ring
  have d_le : |d| ≤ h / 2 := by
    rw [hd, abs_div, abs_two]; linarith
  have sd : |Real.sin d| ≤ Real.sin (h / 2) := by
    have pi3 := Real.pi_gt_three
    have h1 : |Real.sin d| = Real.sin |d| := by
      rcases le_total 0 d with s | s
      · rw [abs_of_nonneg s, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi s (by
          rw [abs_of_nonneg s] at d_le; linarith))]
      · rw [abs_of_nonpos s, Real.sin_neg, abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le s (by
          rw [abs_of_nonpos s] at d_le; linarith))]
    rw [h1]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [abs_nonneg d]) (by linarith) d_le
  have sh : 2 * Real.sin (h / 2) ≤ h - h ^ 3 / 25 := by
    have x0 : 0 ≤ h / 2 := by linarith
    have x1 : |h / 2| ≤ 1 := by rw [abs_of_nonneg x0]; linarith
    have h1 := (abs_le.1 (Real.sin_bound x1)).2
    rw [abs_of_nonneg x0] at h1
    have h2 : (h / 2) ^ 5 ≤ (h / 2) ^ 3 * (1 / 100) := by
      rw [show (h / 2) ^ 5 = (h / 2) ^ 3 * (h / 2) ^ 2 by ring]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg x0 3)
      have := pow_le_pow_left₀ x0 (show h / 2 ≤ 1 / 10 by linarith) 2
      linarith
    have h3 : (h / 2) ^ 3 = h ^ 3 / 8 := by ring
    have h4 : 0 ≤ h ^ 3 := pow_nonneg h0.le 3
    linarith
  have sh0 : 0 ≤ Real.sin (h / 2) := le_trans (abs_nonneg _) sd
  have e1 : (⟨A * Real.cos θ, B * Real.sin θ⟩ : ℂ) - ⟨A * Real.cos t', B * Real.sin t'⟩
      = ⟨A * (Real.cos θ - Real.cos t'), B * (Real.sin θ - Real.sin t')⟩ := by
    apply Complex.ext <;> simp <;> ring
  rw [e1, dc, ds, Complex.norm_def, Complex.normSq_apply]
  have h3 : 0 ≤ h - h ^ 3 / 25 := le_trans (by positivity) sh
  rw [Real.sqrt_le_left (mul_nonneg A0.le h3)]
  have h1 : (Real.sin d) ^ 2 ≤ Real.sin (h / 2) ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) sd 2; rwa [sq_abs] at this
  have h2 : (2 * A * Real.sin (h / 2)) ^ 2 ≤ (A * (h - h ^ 3 / 25)) ^ 2 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    have := mul_le_mul_of_nonneg_left sh A0.le; linarith
  have BA2 : B ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ B0.le BA 2
  have m1 := Real.sin_sq_add_cos_sq m
  have h4 : B ^ 2 * (Real.cos m * Real.sin d) ^ 2 ≤ A ^ 2 * (Real.cos m * Real.sin d) ^ 2 :=
    mul_le_mul_of_nonneg_right BA2 (sq_nonneg _)
  have h5 : A ^ 2 * Real.sin d ^ 2 ≤ A ^ 2 * Real.sin (h / 2) ^ 2 :=
    mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
  have e2 : A ^ 2 * (Real.sin m * Real.sin d) ^ 2 + A ^ 2 * (Real.cos m * Real.sin d) ^ 2
      = A ^ 2 * Real.sin d ^ 2 := by
    linear_combination (A ^ 2 * Real.sin d ^ 2) * m1
  linear_combination 4 * h4 + 4 * h5 + h2 + 4 * e2

/-- **`ellipse_boundary`** (lines 289-293). The `n` discs, with equal finite radius, cover the closed upper arc of
`E_ρ`. `n` = 28 or 24 (`grids`, :328; `ellipse_full`, :315). `rho` is one of the doubles of line 274 or line 279;
`ρ` is the exact parameter, at most `2 u` from it. -/
theorem ellipse_boundary.contract (M : ArithModel) {rho : Float64Val} {n : ℕ} (rho_fin : rho.IsFin)
    (rho_lo : 3 / 2 ≤ rho.val) (rho_hi : rho.val ≤ 15) {ρ : ℝ} (near : |ρ - rho.val| ≤ 2 * u * rho.val)
    (hn : n = 24 ∨ n = 28) {out : Fin n → Disc} (mem : out ∈ ellipse_boundary M rho n) :
    (∀ k, (out k).2 = ellipse_boundary.radius M rho n ∧ (out k).2.IsFin ∧ NonNegOrInf (out k).2 ∧
      ComplexF.IsFin (out k).1) ∧
    ∀ θ : ℝ, 0 ≤ θ → θ ≤ Real.pi → ∃ k,
      MidRad.Encloses (out k) ⟨(ρ + 1 / ρ) / 2 * Real.cos θ, (ρ - 1 / ρ) / 2 * Real.sin θ⟩ := by
  have hu0 := u_pos
  have hu := u_small
  have n_lo : (24 : ℝ) ≤ n := by rcases hn with rfl | rfl <;> norm_num
  have n0 : (0 : ℝ) < n := by linarith
  obtain ⟨⟨af, aA⟩, ⟨bf, bB⟩, A_lo, B_lo, BA, A_hi⟩ := half_axes M rho_fin rho_lo rho_hi near
  set A := (ρ + 1 / ρ) / 2 with hA
  set B := (ρ - 1 / ρ) / 2 with hB
  have A0 : 0 < A := by linarith
  have B0 : 0 < B := by linarith
  have radius := eb_radius M (n := n) hn af aA A_lo A_hi
  have theta := eb_theta M hn
  set a := halfAxisA M rho with ha
  set b := halfAxisB M rho with hb
  set h := Real.pi / (2 * n) with hh
  have pi_hi : Real.pi ≤ 315 / 100 := by have := Real.pi_lt_d2; linarith
  have h_lo : 56 / 1000 ≤ h := by
    have pi_lo : 314 / 100 ≤ Real.pi := by have := Real.pi_gt_d2; linarith
    have n_hi : (n : ℝ) ≤ 28 := by rcases hn with rfl | rfl <;> norm_num
    rw [hh, le_div_iff₀ (by linarith)]; linarith
  have h_hi : h ≤ 66 / 1000 := by
    rw [hh, div_le_iff₀ (by linarith)]; linarith
  have h0 : 0 < h := div_pos Real.pi_pos (by linarith)
  -- the entries
  have entry : ∀ k : Fin n, (out k).2 = ellipse_boundary.radius M rho n ∧ ComplexF.IsFin (out k).1 ∧
      ‖(⟨A * Real.cos (((k.val : ℝ) + 1 / 2) * Real.pi / n), B * Real.sin (((k.val : ℝ) + 1 / 2) * Real.pi / n)⟩ : ℂ)
        - ComplexF.val (out k).1‖ ≤ 58 / 10 ^ 7 * A := by
    intro k
    obtain ⟨c, hc, s, hs, e⟩ : ∃ c, c ∈ np.cos (ellipse_boundary.theta M n k.val) ∧
        ∃ s, s ∈ np.sin (ellipse_boundary.theta M n k.val) ∧
          out k = ((M.mul_rn a c, M.mul_rn b s), ellipse_boundary.radius M rho n) := by
      obtain ⟨c, hc, h2⟩ := Prog.mem_bind.1 (mem k)
      obtain ⟨s, hs, h3⟩ := Prog.mem_bind.1 h2
      exact ⟨c, hc, s, hs, Prog.mem_pure.1 h3⟩
    obtain ⟨tf, t0, tpi, tnear⟩ := theta k
    have lib : ∀ (f : Float64Val) (y : ℝ), |y| ≤ 1 → (((ellipse_boundary.theta M n k.val).IsFin ∧
          0 ≤ (ellipse_boundary.theta M n k.val).val ∧ (ellipse_boundary.theta M n k.val).val ≤ Real.pi) →
          |y| ≤ omegaMax / 2 → f.IsFin ∧ |f.val - y| ≤ u * |y| + 4 / 10 ^ 6) →
        f.IsFin ∧ |f.val - y| ≤ 401 / 10 ^ 8 := by
      intro f y y1 h
      have two : (2 : ℝ) ≤ omegaMax := by
        have := two_zpow_le_omegaMax (e := 1) (by norm_num)
        simpa using this
      obtain ⟨ff, e⟩ := h ⟨tf, t0, tpi⟩ (by linarith)
      refine ⟨ff, e.trans ?_⟩
      have h1 : u * |y| ≤ u * 1 := mul_le_mul_of_nonneg_left y1 hu0.le
      linarith
    obtain ⟨cf, ce⟩ := lib c _ (Real.abs_cos_le_one _) hc
    obtain ⟨sf, se⟩ := lib s _ (Real.abs_sin_le_one _) hs
    set t := (ellipse_boundary.theta M n k.val).val with ht
    set t' := ((k.val : ℝ) + 1 / 2) * Real.pi / n with ht'
    have tc : |Real.cos t - Real.cos t'| ≤ 20 * u := by
      have h1 := Real.lipschitzWith_cos.dist_le_mul t t'
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at h1
      exact h1.trans tnear
    have ts : |Real.sin t - Real.sin t'| ≤ 20 * u := by
      have h1 := Real.lipschitzWith_sin.dist_le_mul t t'
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at h1
      exact h1.trans tnear
    obtain ⟨xf, xe⟩ := eb_mul M A a c (Real.cos t) (Real.cos t') A0 A_hi af cf (by linarith) aA (Real.abs_cos_le_one _) ce tc
    obtain ⟨yf, ye⟩ := eb_mul M B b s (Real.sin t) (Real.sin t') B0 (BA.trans A_hi) bf sf (by linarith) bB (Real.abs_sin_le_one _) se ts
    have r1 : (out k).1 = (M.mul_rn a c, M.mul_rn b s) := by rw [e]
    have r2 : (out k).2 = ellipse_boundary.radius M rho n := by rw [e]
    refine ⟨r2, by rw [r1]; exact ⟨xf, yf⟩, ?_⟩
    rw [r1]
    have ye' : |(M.mul_rn b s).val - B * Real.sin t'| ≤ 402 / 10 ^ 8 * A :=
      ye.trans (mul_le_mul_of_nonneg_left BA (by norm_num))
    rw [Complex.norm_def, Complex.normSq_apply]
    rw [Real.sqrt_le_left (by positivity)]
    have r3 : ComplexF.val (M.mul_rn a c, M.mul_rn b s) = ⟨(M.mul_rn a c).val, (M.mul_rn b s).val⟩ := rfl
    rw [r3]
    simp only [Complex.sub_re, Complex.sub_im]
    have h1 := pow_le_pow_left₀ (abs_nonneg _) xe 2
    have h2 := pow_le_pow_left₀ (abs_nonneg _) ye' 2
    rw [sq_abs] at h1 h2
    have h3 : (402 / 10 ^ 8 * A) ^ 2 + (402 / 10 ^ 8 * A) ^ 2 ≤ (58 / 10 ^ 7 * A) ^ 2 := by
      have e1 : (402 / 10 ^ 8 * A) ^ 2 + (402 / 10 ^ 8 * A) ^ 2 = (2 * (402 / 10 ^ 8) ^ 2) * A ^ 2 := by ring
      have e2 : (58 / 10 ^ 7 * A) ^ 2 = (58 / 10 ^ 7) ^ 2 * A ^ 2 := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
    linear_combination h1 + h2 + h3
  have rad0 : 0 ≤ (ellipse_boundary.radius M rho n).val := le_trans (mul_nonneg A0.le h0.le) radius.2
  refine ⟨fun k => ?_, fun θ θ0 θpi => ?_⟩
  · obtain ⟨e, cf, -⟩ := entry k
    rw [e]; exact ⟨rfl, radius.1, nonNegOrInf_of_fin radius.1 rad0, cf⟩
  -- the index of the angle
  · have pin : 0 < Real.pi / n := div_pos Real.pi_pos n0
    set q := θ / (Real.pi / n) with hq
    have q0 : 0 ≤ q := div_nonneg θ0 pin.le
    have qn : q ≤ n := by
      rw [hq, div_le_iff₀ pin]
      have : (n : ℝ) * (Real.pi / n) = Real.pi := by field_simp
      linarith
    set k := min ⌊q⌋₊ (n - 1) with hk
    have n1 : 1 ≤ n := by rcases hn with rfl | rfl <;> norm_num
    have kn : k < n := lt_of_le_of_lt (min_le_right _ _) (by omega)
    have k_le : (k : ℝ) ≤ q := le_trans (by exact_mod_cast min_le_left _ _) (Nat.floor_le q0)
    have q_le : q ≤ (k : ℝ) + 1 := by
      rcases le_total ⌊q⌋₊ (n - 1) with h1 | h1
      · rw [hk, min_eq_left h1]; exact (Nat.lt_floor_add_one q).le
      · rw [hk, min_eq_right h1, Nat.cast_sub n1]; simpa using qn
    have dist : |θ - ((k : ℝ) + 1 / 2) * Real.pi / n| ≤ h := by
      have e1 : θ = q * (Real.pi / n) := by rw [hq]; field_simp
      have e2 : ((k : ℝ) + 1 / 2) * Real.pi / n = ((k : ℝ) + 1 / 2) * (Real.pi / n) := by ring
      have e3 : h = 1 / 2 * (Real.pi / n) := by rw [hh]; ring
      rw [e1, e2, e3, ← sub_mul, abs_mul, abs_of_pos pin]
      refine mul_le_mul_of_nonneg_right ?_ pin.le
      rw [abs_le]; constructor <;> linarith
    obtain ⟨e, cf, near'⟩ := entry ⟨k, kn⟩
    refine ⟨⟨k, kn⟩, by rw [e]; exact nonNegOrInf_of_fin radius.1 rad0, fun h => Kind.noConfusion h,
      fun _ => ⟨cf, ?_⟩⟩
    set t' := ((k : ℝ) + 1 / 2) * Real.pi / n with ht'
    change ‖(⟨A * Real.cos θ, B * Real.sin θ⟩ : ℂ) - ComplexF.val (out ⟨k, kn⟩).1‖ ≤ (out ⟨k, kn⟩).2.val
    change ‖(⟨A * Real.cos t', B * Real.sin t'⟩ : ℂ) - ComplexF.val (out ⟨k, kn⟩).1‖ ≤ 58 / 10 ^ 7 * A at near'
    have arc : ‖(⟨A * Real.cos θ, B * Real.sin θ⟩ : ℂ) - ⟨A * Real.cos t', B * Real.sin t'⟩‖
        ≤ A * (h - h ^ 3 / 25) := eb_arc A0 B0 BA h0 h_hi dist
    have h25 : 58 / 10 ^ 7 ≤ h ^ 3 / 25 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 56 / 1000) h_lo 3
      have e : (56 / 1000 : ℝ) ^ 3 / 25 ≥ 58 / 10 ^ 7 := by norm_num
      linarith
    have h6 : 58 / 10 ^ 7 * A ≤ A * (h ^ 3 / 25) := by
      have := mul_le_mul_of_nonneg_left h25 A0.le; linarith
    have tri := norm_sub_le_norm_sub_add_norm_sub (⟨A * Real.cos θ, B * Real.sin θ⟩ : ℂ)
      ⟨A * Real.cos t', B * Real.sin t'⟩ (ComplexF.val (out ⟨k, kn⟩).1)
    rw [e]
    refine tri.trans (le_trans ?_ radius.2)
    linarith

/-! ## `ellipse_fill` -/

/-- `max(x, 0)` of NumPy and `clamp(min=0)` of PyTorch: a number that is not a number stays. -/
noncomputable def clampMin0 (x : Float64Val) : Float64Val :=
  open Classical in if Float64Val.lt x float64Zero then float64Zero else x

/-- `half_x` (line 299). -/
noncomputable def ellipse_fill.half_x (M : ArithModel) (rho : Float64Val) (nx : ℕ) : Float64Val :=
  M.div_rn (halfAxisA M rho) (lit M (nx : ℝ))

/-- `half_y` (line 299). -/
noncomputable def ellipse_fill.half_y (M : ArithModel) (rho : Float64Val) (ny : ℕ) : Float64Val :=
  M.div_rn (M.div_rn (halfAxisB M rho) (lit M (ny : ℝ))) float64Two

/-- The centre in column `i` and row `j` (lines 300-301). -/
noncomputable def ellipse_fill.centre (M : ArithModel) (rho : Float64Val) (nx ny i j : ℕ) : ComplexF :=
  (M.sub_rn (M.div_rn (M.mul_rn (M.mul_rn (M.add_rn (lit M (i : ℝ)) (lit M (1 / 2))) float64Two) (halfAxisA M rho))
      (lit M (nx : ℝ))) (halfAxisA M rho),
   M.div_rn (M.mul_rn (M.add_rn (lit M (j : ℝ)) (lit M (1 / 2))) (halfAxisB M rho)) (lit M (ny : ℝ)))

/-- The test of line 304: the nearest point of the rectangle lies in the ellipse. -/
def ellipse_fill.keep (M : ArithModel) (rho : Float64Val) (nx ny i j : ℕ) : Prop :=
  let c := ellipse_fill.centre M rho nx ny i j
  let p := M.div_rn (clampMin0 (M.sub_rn c.1.abs (ellipse_fill.half_x M rho nx))) (halfAxisA M rho)
  let q := M.div_rn (clampMin0 (M.sub_rn c.2 (ellipse_fill.half_y M rho ny))) (halfAxisB M rho)
  Float64Val.le (M.add_rn (M.mul_rn p p) (M.mul_rn q q)) float64One

/-- `ellipse_fill(rho, nx, ny)`, lines 296-305: the discs of the rectangles that pass the test, in the order of the
program (rows of the imaginary part outside). -/
noncomputable def ellipse_fill (M : ArithModel) (rho : Float64Val) (nx ny : ℕ) : Prog (List Disc) := by
  classical
  exact do
  let h ← math.hypot (ellipse_fill.half_x M rho nx) (ellipse_fill.half_y M rho ny)
  let radius := M.mul_rn h (M.add_rn float64One (lit M (1 / 10 ^ 12)))
  pure ((List.range ny).flatMap fun j => (List.range nx).filterMap fun i =>
    if ellipse_fill.keep M rho nx ny i j then some ((ellipse_fill.centre M rho nx ny i j, radius) : Disc) else none)

theorem ellipse_fill.exists_result (M : ArithModel) (rho : Float64Val) (nx ny : ℕ) :
    ∃ r, r ∈ ellipse_fill M rho nx ny :=
  Prog.exists_bind (math.exists_hypot _ _) fun _ _ => Prog.exists_pure _

private lemma tiny6 (x : ℝ) (h : 1 / 10 ^ 6 ≤ x) : (2 : ℝ) ^ (-1000 : ℤ) ≤ x :=
  le_trans (le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1000 : ℤ) ≤ -30)) (by norm_num [zpow_neg])) h

/-- The two half widths of line 299. -/
private lemma ef_half (M : ArithModel) {rho : Float64Val} {nx ny : ℕ}
    (hnx : nx = 10 ∨ nx = 6) (hny : ny = 5 ∨ ny = 3) {A B : ℝ}
    (af : (halfAxisA M rho).IsFin) (aA : |(halfAxisA M rho).val - A| ≤ 20 * u * A)
    (bf : (halfAxisB M rho).IsFin) (bB : |(halfAxisB M rho).val - B| ≤ 20 * u * B)
    (A_lo : 7 / 10 ≤ A) (B_lo : 2 / 5 ≤ B) (BA : B ≤ A) (A_hi : A ≤ 8) :
    ((ellipse_fill.half_x M rho nx).IsFin ∧
      |(ellipse_fill.half_x M rho nx).val - A / nx| ≤ 22 * u * (A / nx)) ∧
    ((ellipse_fill.half_y M rho ny).IsFin ∧
      |(ellipse_fill.half_y M rho ny).val - B / ny / 2| ≤ 24 * u * (B / ny / 2)) := by
  have hu0 := u_pos
  have hu := u_small
  set a := halfAxisA M rho with ha
  set b := halfAxisB M rho with hb
  have A0 : 0 < A := by linarith
  have B0 : 0 < B := by linarith
  have uA0 : 0 ≤ u * A := mul_nonneg hu0.le A0.le
  have uB0 : 0 ≤ u * B := mul_nonneg hu0.le B0.le
  have uA : u * A ≤ A / 10 ^ 12 := by
    have := mul_le_mul_of_nonneg_right (show u ≤ 1 / 10 ^ 12 by linarith) A0.le; linarith
  have uB : u * B ≤ B / 10 ^ 12 := by
    have := mul_le_mul_of_nonneg_right (show u ≤ 1 / 10 ^ 12 by linarith) B0.le; linarith
  have a_lo : A * (999 / 1000) ≤ a.val := by have := (abs_le.1 aA).1; linarith
  have a_hi : a.val ≤ A * (1001 / 1000) := by have := (abs_le.1 aA).2; linarith
  have b_lo : B * (999 / 1000) ≤ b.val := by have := (abs_le.1 bB).1; linarith
  have b_hi : b.val ≤ B * (1001 / 1000) := by have := (abs_le.1 bB).2; linarith
  have a0 : 0 < a.val := by linarith
  have b0 : 0 < b.val := by linarith
  have nx1 : 1 ≤ nx := by rcases hnx with rfl | rfl <;> norm_num
  have ny1 : 1 ≤ ny := by rcases hny with rfl | rfl <;> norm_num
  have nx10 : nx ≤ 10 := by rcases hnx with rfl | rfl <;> norm_num
  have ny5 : ny ≤ 5 := by rcases hny with rfl | rfl <;> norm_num
  have mR : (1 : ℝ) ≤ nx := by exact_mod_cast nx1
  have mR' : (nx : ℝ) ≤ 10 := by exact_mod_cast nx10
  have kR : (1 : ℝ) ≤ ny := by exact_mod_cast ny1
  have kR' : (ny : ℝ) ≤ 5 := by exact_mod_cast ny5
  have m0 : (0 : ℝ) < nx := by linarith
  have k0 : (0 : ℝ) < ny := by linarith
  have nat : ∀ n : ℕ, n ≤ 1000 → (lit M (n : ℝ)).IsFin ∧ (lit M (n : ℝ)).val = n := nat_held M
  have nxf := nat nx (by omega)
  have nyf := nat ny (by omega)
  have two : float64Two.IsFin := trivial
  have tiny : ∀ x : ℝ, 1 / 10 ^ 6 ≤ x → (2 : ℝ) ^ (-1000 : ℤ) ≤ x := tiny6
  -- half widths
  have hxv : (ellipse_fill.half_x M rho nx).IsFin ∧ |(ellipse_fill.half_x M rho nx).val - A / nx| ≤ 22 * u * (A / nx) := by
    have q_lo : 6 / 100 ≤ a.val / nx := by rw [le_div_iff₀ m0]; linarith
    have q_hi : a.val / nx ≤ 9 := by rw [div_le_iff₀ m0]; linarith
    obtain ⟨f, lo, hi⟩ := div_pm M af nxf.1 (by rw [nxf.2]; exact m0.ne')
      (by rw [nxf.2]; exact tiny _ (le_trans (by norm_num) q_lo)) (by rw [nxf.2]; exact le_big (by linarith))
    rw [nxf.2] at lo hi
    refine ⟨f, ?_⟩
    change |(M.div_rn a (lit M (nx : ℝ))).val - A / nx| ≤ 22 * u * (A / nx)
    have e1 : |a.val / nx - A / nx| ≤ 20 * u * (A / nx) := by
      rw [← sub_div, abs_div, abs_of_pos m0, mul_div_assoc']
      exact div_le_div_of_nonneg_right aA m0.le
    have X0 : 0 ≤ A / nx := div_nonneg A0.le m0.le
    have e2 : u * (a.val / nx) ≤ u * (A / nx * (1001 / 1000)) := by
      refine mul_le_mul_of_nonneg_left ?_ hu0.le
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right a_hi m0.le
    have uX : 0 ≤ u * (A / nx) := mul_nonneg hu0.le X0
    have e3 := abs_le.1 e1
    rw [abs_le]; constructor <;> linarith [e3.1, e3.2]
  have hyv : (ellipse_fill.half_y M rho ny).IsFin ∧
      |(ellipse_fill.half_y M rho ny).val - B / ny / 2| ≤ 24 * u * (B / ny / 2) := by
    have q_lo : 7 / 100 ≤ b.val / ny := by rw [le_div_iff₀ k0]; linarith
    have q_hi : b.val / ny ≤ 9 := by rw [div_le_iff₀ k0]; linarith
    obtain ⟨f, lo, hi⟩ := div_pm M bf nyf.1 (by rw [nyf.2]; exact k0.ne')
      (by rw [nyf.2]; exact tiny _ (le_trans (by norm_num) q_lo)) (by rw [nyf.2]; exact le_big (by linarith))
    rw [nyf.2] at lo hi
    set q := M.div_rn b (lit M (ny : ℝ)) with hq
    have qv_lo : 6 / 100 ≤ q.val := by
      refine le_trans ?_ lo
      have := mul_le_mul_of_nonneg_left q_lo (show (0 : ℝ) ≤ 1 - u by linarith); linarith
    have qv_hi : q.val ≤ 10 := by
      refine hi.trans ?_
      have := mul_le_mul_of_nonneg_left q_hi (show (0 : ℝ) ≤ 1 + u by linarith); linarith
    obtain ⟨g, lo2, hi2⟩ := div_pm M f two (by rw [val_float64Two]; norm_num)
      (by rw [val_float64Two]; exact tiny _ (by linarith)) (by rw [val_float64Two]; exact le_big (by linarith))
    rw [val_float64Two] at lo2 hi2
    refine ⟨g, ?_⟩
    change |(M.div_rn q float64Two).val - B / ny / 2| ≤ 24 * u * (B / ny / 2)
    have X0 : 0 ≤ B / ny / 2 := div_nonneg (div_nonneg B0.le k0.le) zero_le_two
    have e1 : |b.val / ny - B / ny| ≤ 20 * u * (B / ny) := by
      rw [← sub_div, abs_div, abs_of_pos k0, mul_div_assoc']
      exact div_le_div_of_nonneg_right bB k0.le
    have e2 : u * (b.val / ny) ≤ u * (B / ny * (1001 / 1000)) := by
      refine mul_le_mul_of_nonneg_left ?_ hu0.le
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right b_hi k0.le
    have uY : 0 ≤ u * (B / ny) := mul_nonneg hu0.le (div_nonneg B0.le k0.le)
    have e3 := abs_le.1 e1
    have q1 : |q.val - B / ny| ≤ 2202 / 100 * u * (B / ny) := by
      rw [abs_le]; constructor <;> linarith [e3.1, e3.2]
    have q2 := abs_le.1 q1
    have e4 : u * q.val ≤ u * (B / ny * (1001 / 1000)) := by
      refine mul_le_mul_of_nonneg_left ?_ hu0.le
      have : 2202 / 100 * u * (B / ny) ≤ 1 / 1000 * (B / ny) :=
        mul_le_mul_of_nonneg_right (by linarith) (div_nonneg B0.le k0.le)
      linarith [q2.2]
    rw [abs_le]; constructor <;> linarith [q2.1, q2.2]
  exact ⟨hxv, hyv⟩

/-- The radius of the discs (line 303): at least `(1 + 7·10^-13)` times the half diagonal of a rectangle. -/
private lemma ef_radius (M : ArithModel) {hx hy h : Float64Val} {X Y : ℝ} (hxf : hx.IsFin) (hyf : hy.IsFin)
    (X_lo : 7 / 100 ≤ X) (X_hi : X ≤ 8) (Y0 : 0 < Y) (Y_hi : Y ≤ 4) (xa : |hx.val - X| ≤ 24 * u * X)
    (ya : |hy.val - Y| ≤ 24 * u * Y) (mem : h ∈ math.hypot hx hy) :
    (M.mul_rn h (M.add_rn float64One (lit M (1 / 10 ^ 12)))).IsFin ∧
      (1 + 7 / 10 ^ 13) * Real.sqrt (X ^ 2 + Y ^ 2) ≤
        (M.mul_rn h (M.add_rn float64One (lit M (1 / 10 ^ 12)))).val := by
  have hu0 := u_pos
  have hu := u_small
  have tiny : ∀ x : ℝ, 1 / 10 ^ 6 ≤ x → (2 : ℝ) ^ (-1000 : ℤ) ≤ x := tiny6
  have X0 : 0 < X := by linarith
  have uX : u * X ≤ X / 10 ^ 12 := by
    have := mul_le_mul_of_nonneg_right (show u ≤ 1 / 10 ^ 12 by linarith) X0.le; linarith
  have uY : u * Y ≤ Y / 10 ^ 12 := by
    have := mul_le_mul_of_nonneg_right (show u ≤ 1 / 10 ^ 12 by linarith) Y0.le; linarith
  have uX0 : 0 ≤ u * X := mul_nonneg hu0.le X0.le
  have uY0 : 0 ≤ u * Y := mul_nonneg hu0.le Y0.le
  have hx_b := abs_le.1 xa
  have hy_b := abs_le.1 ya
  have hx_lo : X * (999 / 1000) ≤ hx.val := by linarith [hx_b.1]
  have hx_hi : hx.val ≤ X * (1001 / 1000) := by linarith [hx_b.2]
  have hy_lo : Y * (999 / 1000) ≤ hy.val := by linarith [hy_b.1]
  have hy_hi : hy.val ≤ Y * (1001 / 1000) := by linarith [hy_b.2]
  have hx0 : 0 < hx.val := by linarith
  have hy0 : 0 < hy.val := by linarith
  set S := Real.sqrt (X ^ 2 + Y ^ 2) with hS
  have S2 : S ^ 2 = X ^ 2 + Y ^ 2 := Real.sq_sqrt (by positivity)
  have S_lo : X ≤ S := by
    rw [hS]; exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have S0 : 0 < S := lt_of_lt_of_le X0 S_lo
  have S_hi : S ≤ 12 := by
    rw [hS, Real.sqrt_le_left (by norm_num)]
    have h1 := pow_le_pow_left₀ X0.le (show X ≤ 8 by linarith) 2
    have h2 := pow_le_pow_left₀ Y0.le (show Y ≤ 4 by linarith) 2
    linarith
  set T := Real.sqrt (hx.val ^ 2 + hy.val ^ 2) with hT
  have T_lo : (1 - 24 * u) * S ≤ T := by
    have c0 : 0 ≤ 1 - 24 * u := by linarith
    rw [hT]
    refine Real.le_sqrt_of_sq_le ?_
    have h1 : (1 - 24 * u) * X ≤ hx.val := by linarith [hx_b.1]
    have h2 : (1 - 24 * u) * Y ≤ hy.val := by linarith [hy_b.1]
    have h3 := pow_le_pow_left₀ (mul_nonneg c0 X0.le) h1 2
    have h4 := pow_le_pow_left₀ (mul_nonneg c0 Y0.le) h2 2
    rw [mul_pow] at h3 h4 ⊢
    rw [S2]; linarith
  have T_hi : T ≤ 13 := by
    rw [hT, Real.sqrt_le_left (by norm_num)]
    have h1 := pow_le_pow_left₀ hx0.le (show hx.val ≤ 81 / 10 by linarith) 2
    have h2 := pow_le_pow_left₀ hy0.le (show hy.val ≤ 41 / 10 by linarith) 2
    linarith
  have T0 : 5 / 100 ≤ T := by
    refine le_trans ?_ T_lo
    have h1 : 7 / 100 ≤ S := le_trans (by linarith) S_lo
    have := mul_le_mul_of_nonneg_right (show 9 / 10 ≤ 1 - 24 * u by linarith) S0.le
    linarith
  have hh := mem
  have two_le : (13 : ℝ) ≤ omegaMax / 2 := by
    have := two_zpow_le_omegaMax (e := 10) (by norm_num)
    norm_num [zpow_ofNat] at this; linarith
  obtain ⟨hf, he⟩ := hh ⟨hxf, hyf⟩ (Or.inr (by
      rw [← hT, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1022 : ℤ) ≤ -10))
        (le_trans (by norm_num) T0))) (by rw [← hT, abs_of_nonneg (Real.sqrt_nonneg _)]; linarith)
  rw [← hT, abs_of_nonneg (show 0 ≤ T from Real.sqrt_nonneg _)] at he
  have he' := abs_le.1 he
  have uT : u * T ≤ T / 10 ^ 12 := by
    have := mul_le_mul_of_nonneg_right (show u ≤ 1 / 10 ^ 12 by linarith) (Real.sqrt_nonneg (hx.val ^ 2 + hy.val ^ 2))
    rw [← hT] at this; linarith
  have h_lo : 4 / 100 ≤ h.val := by linarith [he'.1]
  have h_hi : h.val ≤ 14 := by linarith [he'.2]
  have cf : (lit M (1 / 10 ^ 12 : ℝ)).IsFin ∧ (1 - u) * (1 / 10 ^ 12) ≤ (lit M (1 / 10 ^ 12 : ℝ)).val ∧
      (lit M (1 / 10 ^ 12 : ℝ)).val ≤ (1 + u) * (1 / 10 ^ 12) :=
    lit_pm M (le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1000 : ℤ) ≤ -50)) (by norm_num))
      (by norm_num)
  have c_lo : 9 / 10 ^ 13 ≤ (lit M (1 / 10 ^ 12 : ℝ)).val := le_trans (by unfold u; norm_num) cf.2.1
  have c_hi : (lit M (1 / 10 ^ 12 : ℝ)).val ≤ 2 / 10 ^ 12 := cf.2.2.trans (by unfold u; norm_num)
  have one : float64One.IsFin := trivial
  obtain ⟨wf, w_lo, w_hi⟩ := add_pm M one cf.1 (by rw [val_float64One]; linarith)
    (by rw [val_float64One]; exact le_big (by linarith))
  rw [val_float64One] at w_lo w_hi
  set w := M.add_rn float64One (lit M (1 / 10 ^ 12)) with hw
  have w_lo' : 1 + 8 / 10 ^ 13 ≤ w.val := by
    refine le_trans ?_ w_lo
    have h1 : 1 + 9 / 10 ^ 13 ≤ 1 + (lit M (1 / 10 ^ 12 : ℝ)).val := by linarith
    have := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 - u by linarith)
    refine le_trans ?_ this
    unfold u; norm_num
  have w_hi' : w.val ≤ 101 / 100 := by
    refine w_hi.trans ?_
    have h1 : 1 + (lit M (1 / 10 ^ 12 : ℝ)).val ≤ 1001 / 1000 := by linarith
    have := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 + u by linarith)
    linarith
  have hw_lo : 4 / 100 ≤ h.val * w.val := by
    have := mul_le_mul h_lo (show (1 : ℝ) ≤ w.val by linarith) zero_le_one (by linarith); linarith
  have hw_hi : h.val * w.val ≤ 15 := by
    have := mul_le_mul h_hi w_hi' (by linarith) (by norm_num); linarith
  obtain ⟨rf, r_lo, -⟩ := mul_pm M hf wf (tiny _ (le_trans (by norm_num) hw_lo)) (le_big (by linarith))
  set radius := M.mul_rn h w with hrad
  have rad_lo : (1 + 7 / 10 ^ 13) * S ≤ radius.val := by
    refine le_trans ?_ r_lo
    have h1 : (1 - 26 * u) * S ≤ h.val := by
      have h2 : (1 - 2 * u) * T ≤ h.val := by linarith [he'.1]
      have h3 := mul_le_mul_of_nonneg_left T_lo (show (0 : ℝ) ≤ 1 - 2 * u by linarith)
      have h4 : (1 - 26 * u) * S ≤ (1 - 2 * u) * ((1 - 24 * u) * S) := by
        have e : (1 - 2 * u) * ((1 - 24 * u) * S) = (1 - 26 * u + 48 * u ^ 2) * S := by ring
        rw [e]
        refine mul_le_mul_of_nonneg_right ?_ S0.le
        have := sq_nonneg u; linarith
      linarith
    have h5 : (1 - 26 * u) * S * (1 + 8 / 10 ^ 13) ≤ h.val * w.val :=
      mul_le_mul h1 w_lo' (by norm_num) (by linarith)
    have h6 := mul_le_mul_of_nonneg_left h5 (show (0 : ℝ) ≤ 1 - u by linarith)
    refine le_trans ?_ h6
    have e : (1 - u) * ((1 - 26 * u) * S * (1 + 8 / 10 ^ 13))
        = ((1 - u) * (1 - 26 * u) * (1 + 8 / 10 ^ 13)) * S := by ring
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ S0.le
    unfold u; norm_num
  have rad0 : 0 ≤ radius.val := le_trans (mul_nonneg (by norm_num) S0.le) rad_lo
  exact ⟨rf, rad_lo⟩

/-- The real part of the centre (line 300). -/
private lemma ef_centre_re (M : ArithModel) {rho : Float64Val} {nx ny : ℕ}
    (hnx : nx = 10 ∨ nx = 6) (hny : ny = 5 ∨ ny = 3) {A B : ℝ}
    (af : (halfAxisA M rho).IsFin) (aA : |(halfAxisA M rho).val - A| ≤ 20 * u * A)
    (bf : (halfAxisB M rho).IsFin) (bB : |(halfAxisB M rho).val - B| ≤ 20 * u * B)
    (A_lo : 7 / 10 ≤ A) (B_lo : 2 / 5 ≤ B) (BA : B ≤ A) (A_hi : A ≤ 8)
    (i j : ℕ) (hi : i < nx) (hj : j < ny) :
    (ellipse_fill.centre M rho nx ny i j).1.IsFin ∧
      |(ellipse_fill.centre M rho nx ny i j).1.val - ((2 * (i : ℝ) + 1) * (A / nx) - A)| ≤ 70 * u * A := by
  have hu0 := u_pos
  have hu := u_small
  set a := halfAxisA M rho with ha
  set b := halfAxisB M rho with hb
  have A0 : 0 < A := by linarith
  have B0 : 0 < B := by linarith
  have uA0 : 0 ≤ u * A := mul_nonneg hu0.le A0.le
  have uB0 : 0 ≤ u * B := mul_nonneg hu0.le B0.le
  have uA : u * A ≤ A / 10 ^ 12 := by
    have := mul_le_mul_of_nonneg_right (show u ≤ 1 / 10 ^ 12 by linarith) A0.le; linarith
  have uB : u * B ≤ B / 10 ^ 12 := by
    have := mul_le_mul_of_nonneg_right (show u ≤ 1 / 10 ^ 12 by linarith) B0.le; linarith
  have a_lo : A * (999 / 1000) ≤ a.val := by have := (abs_le.1 aA).1; linarith
  have a_hi : a.val ≤ A * (1001 / 1000) := by have := (abs_le.1 aA).2; linarith
  have b_lo : B * (999 / 1000) ≤ b.val := by have := (abs_le.1 bB).1; linarith
  have b_hi : b.val ≤ B * (1001 / 1000) := by have := (abs_le.1 bB).2; linarith
  have a0 : 0 < a.val := by linarith
  have b0 : 0 < b.val := by linarith
  have nx1 : 1 ≤ nx := by rcases hnx with rfl | rfl <;> norm_num
  have ny1 : 1 ≤ ny := by rcases hny with rfl | rfl <;> norm_num
  have nx10 : nx ≤ 10 := by rcases hnx with rfl | rfl <;> norm_num
  have ny5 : ny ≤ 5 := by rcases hny with rfl | rfl <;> norm_num
  have mR : (1 : ℝ) ≤ nx := by exact_mod_cast nx1
  have mR' : (nx : ℝ) ≤ 10 := by exact_mod_cast nx10
  have kR : (1 : ℝ) ≤ ny := by exact_mod_cast ny1
  have kR' : (ny : ℝ) ≤ 5 := by exact_mod_cast ny5
  have m0 : (0 : ℝ) < nx := by linarith
  have k0 : (0 : ℝ) < ny := by linarith
  have nat : ∀ n : ℕ, n ≤ 1000 → (lit M (n : ℝ)).IsFin ∧ (lit M (n : ℝ)).val = n := nat_held M
  have nxf := nat nx (by omega)
  have nyf := nat ny (by omega)
  have two : float64Two.IsFin := trivial
  have tiny : ∀ x : ℝ, 1 / 10 ^ 6 ≤ x → (2 : ℝ) ^ (-1000 : ℤ) ≤ x := tiny6
  set X := A / nx with hXd
  set Y := B / ny / 2 with hYd
  have X0 : 0 < X := div_pos A0 m0
  have Y0 : 0 < Y := div_pos (div_pos B0 k0) two_pos
  have ii : (i : ℝ) + 1 ≤ nx := by exact_mod_cast hi
  have jj : (j : ℝ) + 1 ≤ ny := by exact_mod_cast hj
  have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have half : (lit M (1 / 2 : ℝ)).IsFin ∧ (lit M (1 / 2 : ℝ)).val = 1 / 2 := by
    have h := flit M (x := (1 / 2 : ℝ)) (by rw [abs_of_pos] <;> [exact le_big (by norm_num); norm_num])
    exact ⟨h.1, h.2.trans (rn_of_isFloat64 M isFloat64_half)⟩
  have sumh : ∀ n : ℕ, n < 100 → (M.add_rn (lit M (n : ℝ)) (lit M (1 / 2))).IsFin ∧
      (M.add_rn (lit M (n : ℝ)) (lit M (1 / 2))).val = (n : ℝ) + 1 / 2 := by
    intro n hn
    have nf := nat n (by omega)
    have n1 : (n : ℝ) ≤ 100 := by exact_mod_cast hn.le
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    obtain ⟨f, v⟩ := fadd M nf.1 half.1 (by
      rw [nf.2, half.2, abs_of_nonneg (by linarith)]; exact le_big (by linarith))
    rw [nf.2, half.2] at v
    refine ⟨f, v.trans (rn_of_isFloat64 M ?_)⟩
    have h := isFloat64_dyadic (m := 2 * (n : ℤ) + 1) (e := -1) (by
      rw [abs_of_nonneg (by positivity)]; omega) (by norm_num) (by norm_num)
    convert h using 1; push_cast; rw [zpow_neg_one]; ring
  obtain ⟨s1f, s1v⟩ := sumh i (by omega)
  obtain ⟨t1f, t1v⟩ := sumh j (by omega)
  have odd : ∀ n : ℕ, n < 100 → IsFloat64 (2 * (n : ℝ) + 1) := by
    intro n hn
    have h := isFloat64_natCast (n := 2 * n + 1) (by omega)
    push_cast at h; exact h
  set s1 := M.add_rn (lit M (i : ℝ)) (lit M (1 / 2)) with hs1
  have s2v : (M.mul_rn s1 float64Two).IsFin ∧ (M.mul_rn s1 float64Two).val = 2 * (i : ℝ) + 1 := by
    obtain ⟨f, v⟩ := fmul M s1f two (by
      rw [s1v, val_float64Two, abs_of_nonneg (by positivity)]; exact le_big (by linarith))
    refine ⟨f, ?_⟩
    rw [v, s1v, val_float64Two, show ((i : ℝ) + 1 / 2) * 2 = 2 * (i : ℝ) + 1 by ring]
    exact rn_of_isFloat64 M (odd i (by omega))
  set s2 := M.mul_rn s1 float64Two with hs2
  set n := 2 * (i : ℝ) + 1 with hn
  have n1 : 1 ≤ n := by linarith
  have n20 : n ≤ 20 := by linarith
  have nm : n ≤ 2 * nx - 1 := by linarith
  -- n a
  have na_lo : 69 / 100 ≤ n * a.val := by
    have := mul_le_mul n1 (show 69 / 100 ≤ a.val by linarith) (by norm_num) (by linarith); linarith
  have na_hi : n * a.val ≤ 170 := by
    have := mul_le_mul n20 (show a.val ≤ 81 / 10 by linarith) a0.le (by norm_num); linarith
  obtain ⟨m3f, m3lo, m3hi⟩ := mul_pm M s2v.1 af (by rw [s2v.2]; exact tiny _ (le_trans (by norm_num) na_lo))
    (by rw [s2v.2]; exact le_big (by linarith))
  rw [s2v.2] at m3lo m3hi
  set m3 := M.mul_rn s2 a with hm3
  have m3b : 68 / 100 ≤ m3.val ∧ m3.val ≤ 171 := by
    constructor
    · refine le_trans ?_ m3lo
      have := mul_le_mul_of_nonneg_left na_lo (show (0 : ℝ) ≤ 1 - u by linarith); linarith
    · refine m3hi.trans ?_
      have := mul_le_mul_of_nonneg_left na_hi (show (0 : ℝ) ≤ 1 + u by linarith); linarith
  have q_lo : 6 / 100 ≤ m3.val / nx := by rw [le_div_iff₀ m0]; linarith [m3b.1]
  have q_hi : m3.val / nx ≤ 171 := by rw [div_le_iff₀ m0]; linarith [m3b.2]
  obtain ⟨qf, qlo, qhi⟩ := div_pm M m3f nxf.1 (by rw [nxf.2]; exact m0.ne')
    (by rw [nxf.2]; exact tiny _ (le_trans (by norm_num) q_lo)) (by rw [nxf.2]; exact le_big (by linarith))
  rw [nxf.2] at qlo qhi
  set q := M.div_rn m3 (lit M (nx : ℝ)) with hq
  have nX : n * X ≤ 2 * A := by
    have h1 := mul_le_mul_of_nonneg_right nm X0.le
    have h2 : (2 * (nx : ℝ) - 1) * X = 2 * A - X := by rw [hXd]; field_simp
    linarith
  have nX0 : 0 ≤ n * X := mul_nonneg (by linarith) X0.le
  have q_err : |q.val - n * X| ≤ 47 * u * A := by
    have e1 : |n * a.val / nx - n * X| ≤ 20 * u * (n * X) := by
      have e : n * a.val / nx - n * X = n / nx * (a.val - A) := by rw [hXd]; ring
      have e' : 20 * u * (n * X) = n / nx * (20 * u * A) := by rw [hXd]; ring
      rw [e, e', abs_mul, abs_of_nonneg (div_nonneg (by linarith) m0.le)]
      exact mul_le_mul_of_nonneg_left aA (div_nonneg (by linarith) m0.le)
    have e1' := abs_le.1 e1
    have u20 : 20 * u * (n * X) ≤ n * X / 1000 := by
      have := mul_le_mul_of_nonneg_right (show 20 * u ≤ 1 / 1000 by linarith) nX0; linarith
    set t := n * a.val / nx with ht
    have t_hi : t ≤ n * X * (1001 / 1000) := by linarith [e1'.2]
    have h1 : (1 - u) * ((1 - u) * t) ≤ q.val := by
      refine le_trans ?_ qlo
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      rw [ht, mul_div_assoc']; exact div_le_div_of_nonneg_right m3lo m0.le
    have h2 : q.val ≤ (1 + u) * ((1 + u) * t) := by
      refine qhi.trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      rw [ht, mul_div_assoc']; exact div_le_div_of_nonneg_right m3hi m0.le
    have t0 : 0 ≤ t := div_nonneg (mul_nonneg (by linarith) a0.le) m0.le
    have ut : u * t ≤ u * (n * X * (1001 / 1000)) := mul_le_mul_of_nonneg_left t_hi hu0.le
    have uut : u * (u * t) ≤ u * t / 1000 := by
      have := mul_le_mul_of_nonneg_right (show u ≤ 1 / 1000 by linarith) (mul_nonneg hu0.le t0); linarith
    have unX : u * (n * X) ≤ u * (2 * A) := mul_le_mul_of_nonneg_left nX hu0.le
    have unX0 : 0 ≤ u * (n * X) := mul_nonneg hu0.le nX0
    have eA : (1 + u) * ((1 + u) * t) = t + 2 * (u * t) + u * (u * t) := by ring
    have eB : (1 - u) * ((1 - u) * t) = t - 2 * (u * t) + u * (u * t) := by ring
    have uut0 : 0 ≤ u * (u * t) := mul_nonneg hu0.le (mul_nonneg hu0.le t0)
    have ut0 : 0 ≤ u * t := mul_nonneg hu0.le t0
    rw [abs_le]; constructor <;> linarith [e1'.1, e1'.2]
  have q_err' := abs_le.1 q_err
  have q_a : |q.val - a.val| ≤ 9 := by
    have h1 : 47 * u * A ≤ A / 1000 := by
      have := mul_le_mul_of_nonneg_right (show 47 * u ≤ 1 / 1000 by linarith) A0.le; linarith
    rw [abs_le]; constructor <;> linarith [q_err'.1, q_err'.2]
  obtain ⟨ref, rev⟩ := fsub M qf af (le_big (by linarith))
  refine ⟨ref, ?_⟩
  change |(M.sub_rn q a).val - (n * X - A)| ≤ 70 * u * A
  rw [rev]
  have r1 := abs_rn_sub_le M (q.val - a.val)
  have r2 : u * |q.val - a.val| ≤ u * (A * (15 / 10)) := by
    refine mul_le_mul_of_nonneg_left ?_ hu0.le
    have h1 : 47 * u * A ≤ A / 1000 := by
      have := mul_le_mul_of_nonneg_right (show 47 * u ≤ 1 / 1000 by linarith) A0.le; linarith
    have h2 : 20 * u * A ≤ A / 1000 := by
      have := mul_le_mul_of_nonneg_right (show 20 * u ≤ 1 / 1000 by linarith) A0.le; linarith
    have aa := abs_le.1 aA
    rw [abs_le]; constructor <;> linarith [q_err'.1, q_err'.2, aa.1, aa.2]
  have eta : etaMin / 2 ≤ u * A := by
    have h1 : etaMin / 2 ≤ u * (7 / 10) := by linarith [eta_small (c := 7 / 10) (by norm_num), etaMin_pos]
    exact h1.trans (mul_le_mul_of_nonneg_left A_lo hu0.le)
  have r3 : |(q.val - a.val) - (n * X - A)| ≤ 67 * u * A := by
    have aa := abs_le.1 aA
    rw [abs_le]; constructor <;> linarith [q_err'.1, q_err'.2, aa.1, aa.2]
  have r4 := abs_sub_le (M.rn (q.val - a.val)) (q.val - a.val) (n * X - A)
  linarith

/-- The imaginary part of the centre (line 301). -/
private lemma ef_centre_im (M : ArithModel) {rho : Float64Val} {nx ny : ℕ}
    (hnx : nx = 10 ∨ nx = 6) (hny : ny = 5 ∨ ny = 3) {A B : ℝ}
    (af : (halfAxisA M rho).IsFin) (aA : |(halfAxisA M rho).val - A| ≤ 20 * u * A)
    (bf : (halfAxisB M rho).IsFin) (bB : |(halfAxisB M rho).val - B| ≤ 20 * u * B)
    (A_lo : 7 / 10 ≤ A) (B_lo : 2 / 5 ≤ B) (BA : B ≤ A) (A_hi : A ≤ 8)
    (i j : ℕ) (hi : i < nx) (hj : j < ny) :
    (ellipse_fill.centre M rho nx ny i j).2.IsFin ∧
      |(ellipse_fill.centre M rho nx ny i j).2.val - (2 * (j : ℝ) + 1) * (B / ny / 2)|
        ≤ 24 * u * ((2 * (j : ℝ) + 1) * (B / ny / 2)) := by
  have hu0 := u_pos
  have hu := u_small
  set a := halfAxisA M rho with ha
  set b := halfAxisB M rho with hb
  have A0 : 0 < A := by linarith
  have B0 : 0 < B := by linarith
  have uA0 : 0 ≤ u * A := mul_nonneg hu0.le A0.le
  have uB0 : 0 ≤ u * B := mul_nonneg hu0.le B0.le
  have uA : u * A ≤ A / 10 ^ 12 := by
    have := mul_le_mul_of_nonneg_right (show u ≤ 1 / 10 ^ 12 by linarith) A0.le; linarith
  have uB : u * B ≤ B / 10 ^ 12 := by
    have := mul_le_mul_of_nonneg_right (show u ≤ 1 / 10 ^ 12 by linarith) B0.le; linarith
  have a_lo : A * (999 / 1000) ≤ a.val := by have := (abs_le.1 aA).1; linarith
  have a_hi : a.val ≤ A * (1001 / 1000) := by have := (abs_le.1 aA).2; linarith
  have b_lo : B * (999 / 1000) ≤ b.val := by have := (abs_le.1 bB).1; linarith
  have b_hi : b.val ≤ B * (1001 / 1000) := by have := (abs_le.1 bB).2; linarith
  have a0 : 0 < a.val := by linarith
  have b0 : 0 < b.val := by linarith
  have nx1 : 1 ≤ nx := by rcases hnx with rfl | rfl <;> norm_num
  have ny1 : 1 ≤ ny := by rcases hny with rfl | rfl <;> norm_num
  have nx10 : nx ≤ 10 := by rcases hnx with rfl | rfl <;> norm_num
  have ny5 : ny ≤ 5 := by rcases hny with rfl | rfl <;> norm_num
  have mR : (1 : ℝ) ≤ nx := by exact_mod_cast nx1
  have mR' : (nx : ℝ) ≤ 10 := by exact_mod_cast nx10
  have kR : (1 : ℝ) ≤ ny := by exact_mod_cast ny1
  have kR' : (ny : ℝ) ≤ 5 := by exact_mod_cast ny5
  have m0 : (0 : ℝ) < nx := by linarith
  have k0 : (0 : ℝ) < ny := by linarith
  have nat : ∀ n : ℕ, n ≤ 1000 → (lit M (n : ℝ)).IsFin ∧ (lit M (n : ℝ)).val = n := nat_held M
  have nxf := nat nx (by omega)
  have nyf := nat ny (by omega)
  have two : float64Two.IsFin := trivial
  have tiny : ∀ x : ℝ, 1 / 10 ^ 6 ≤ x → (2 : ℝ) ^ (-1000 : ℤ) ≤ x := tiny6
  set X := A / nx with hXd
  set Y := B / ny / 2 with hYd
  have X0 : 0 < X := div_pos A0 m0
  have Y0 : 0 < Y := div_pos (div_pos B0 k0) two_pos
  have ii : (i : ℝ) + 1 ≤ nx := by exact_mod_cast hi
  have jj : (j : ℝ) + 1 ≤ ny := by exact_mod_cast hj
  have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have half : (lit M (1 / 2 : ℝ)).IsFin ∧ (lit M (1 / 2 : ℝ)).val = 1 / 2 := by
    have h := flit M (x := (1 / 2 : ℝ)) (by rw [abs_of_pos] <;> [exact le_big (by norm_num); norm_num])
    exact ⟨h.1, h.2.trans (rn_of_isFloat64 M isFloat64_half)⟩
  have sumh : ∀ n : ℕ, n < 100 → (M.add_rn (lit M (n : ℝ)) (lit M (1 / 2))).IsFin ∧
      (M.add_rn (lit M (n : ℝ)) (lit M (1 / 2))).val = (n : ℝ) + 1 / 2 := by
    intro n hn
    have nf := nat n (by omega)
    have n1 : (n : ℝ) ≤ 100 := by exact_mod_cast hn.le
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    obtain ⟨f, v⟩ := fadd M nf.1 half.1 (by
      rw [nf.2, half.2, abs_of_nonneg (by linarith)]; exact le_big (by linarith))
    rw [nf.2, half.2] at v
    refine ⟨f, v.trans (rn_of_isFloat64 M ?_)⟩
    have h := isFloat64_dyadic (m := 2 * (n : ℤ) + 1) (e := -1) (by
      rw [abs_of_nonneg (by positivity)]; omega) (by norm_num) (by norm_num)
    convert h using 1; push_cast; rw [zpow_neg_one]; ring
  obtain ⟨s1f, s1v⟩ := sumh i (by omega)
  obtain ⟨t1f, t1v⟩ := sumh j (by omega)
  have odd : ∀ n : ℕ, n < 100 → IsFloat64 (2 * (n : ℝ) + 1) := by
    intro n hn
    have h := isFloat64_natCast (n := 2 * n + 1) (by omega)
    push_cast at h; exact h
  have imv : (M.mul_rn (M.add_rn (lit M (j : ℝ)) (lit M (1 / 2))) b).IsFin ∧
      (1 - u) * (((j : ℝ) + 1 / 2) * b.val) ≤ (M.mul_rn (M.add_rn (lit M (j : ℝ)) (lit M (1 / 2))) b).val ∧
      (M.mul_rn (M.add_rn (lit M (j : ℝ)) (lit M (1 / 2))) b).val ≤ (1 + u) * (((j : ℝ) + 1 / 2) * b.val) := by
    have lo' : 19 / 100 ≤ ((j : ℝ) + 1 / 2) * b.val := by
      have := mul_le_mul (show (1 : ℝ) / 2 ≤ j + 1 / 2 by linarith) (show 39 / 100 ≤ b.val by linarith)
        (by norm_num) (by linarith)
      linarith
    have hi' : ((j : ℝ) + 1 / 2) * b.val ≤ 50 := by
      have := mul_le_mul (show (j : ℝ) + 1 / 2 ≤ 5 by linarith) (show b.val ≤ 81 / 10 by linarith)
        b0.le (by norm_num)
      linarith
    obtain ⟨f, lo, hi⟩ := mul_pm M t1f bf (by rw [t1v]; exact tiny _ (le_trans (by norm_num) lo'))
      (by rw [t1v]; exact le_big (by linarith))
    rw [t1v] at lo hi
    exact ⟨f, lo, hi⟩
  set p := M.mul_rn (M.add_rn (lit M (j : ℝ)) (lit M (1 / 2))) b with hp
  have p0 : 0 ≤ p.val := le_trans (mul_nonneg (by linarith) (mul_nonneg (by linarith) b0.le)) imv.2.1
  have p_hi : p.val ≤ 51 := by
    refine imv.2.2.trans ?_
    have : ((j : ℝ) + 1 / 2) * b.val ≤ 50 := by
      have := mul_le_mul (show (j : ℝ) + 1 / 2 ≤ 5 by linarith) (show b.val ≤ 81 / 10 by linarith)
        b0.le (by norm_num)
      linarith
    have := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ 1 + u by linarith); linarith
  have p_lo : 18 / 100 ≤ p.val := by
    refine le_trans ?_ imv.2.1
    have h1 : 19 / 100 ≤ ((j : ℝ) + 1 / 2) * b.val := by
      have := mul_le_mul (show (1 : ℝ) / 2 ≤ j + 1 / 2 by linarith) (show 39 / 100 ≤ b.val by linarith)
        (by norm_num) (by linarith)
      linarith
    have := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 - u by linarith); linarith
  have d_lo : 3 / 100 ≤ p.val / ny := by rw [le_div_iff₀ k0]; linarith
  have d_hi : p.val / ny ≤ 51 := by rw [div_le_iff₀ k0]; linarith
  obtain ⟨imf, imlo, imhi⟩ := div_pm M imv.1 nyf.1 (by rw [nyf.2]; exact k0.ne')
    (by rw [nyf.2]; exact tiny _ (le_trans (by norm_num) d_lo)) (by rw [nyf.2]; exact le_big (by linarith))
  rw [nyf.2] at imlo imhi
  refine ⟨imf, ?_⟩
  change |(M.div_rn p (lit M (ny : ℝ))).val - (2 * (j : ℝ) + 1) * Y| ≤ 24 * u * ((2 * (j : ℝ) + 1) * Y)
  set c := (j : ℝ) + 1 / 2 with hc
  have c0 : 0 < c := by linarith
  have eY : (2 * (j : ℝ) + 1) * Y = c * B / ny := by rw [hYd, hc]; ring
  rw [eY]
  set t := c * b.val / ny with ht
  set T0 := c * B / ny with hT0
  have T00 : 0 ≤ T0 := div_nonneg (mul_nonneg c0.le B0.le) k0.le
  have e1 : |t - T0| ≤ 20 * u * T0 := by
    have e : t - T0 = c / ny * (b.val - B) := by rw [ht, hT0]; ring
    have e' : 20 * u * T0 = c / ny * (20 * u * B) := by rw [hT0]; ring
    rw [e, e', abs_mul, abs_of_nonneg (div_nonneg c0.le k0.le)]
    exact mul_le_mul_of_nonneg_left bB (div_nonneg c0.le k0.le)
  have e1' := abs_le.1 e1
  have h1 : (1 - u) * ((1 - u) * t) ≤ (M.div_rn p (lit M (ny : ℝ))).val := by
    refine le_trans ?_ imlo
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [ht, mul_div_assoc']; exact div_le_div_of_nonneg_right imv.2.1 k0.le
  have h2 : (M.div_rn p (lit M (ny : ℝ))).val ≤ (1 + u) * ((1 + u) * t) := by
    refine imhi.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [ht, mul_div_assoc']; exact div_le_div_of_nonneg_right imv.2.2 k0.le
  have t0 : 0 ≤ t := div_nonneg (mul_nonneg c0.le b0.le) k0.le
  have u20 : 20 * u * T0 ≤ T0 / 1000 := by
    have := mul_le_mul_of_nonneg_right (show 20 * u ≤ 1 / 1000 by linarith) T00; linarith
  have ut : u * t ≤ u * (T0 * (1001 / 1000)) := mul_le_mul_of_nonneg_left (by linarith [e1'.2]) hu0.le
  have uut : u * (u * t) ≤ u * t / 1000 := by
    have := mul_le_mul_of_nonneg_right (show u ≤ 1 / 1000 by linarith) (mul_nonneg hu0.le t0); linarith
  have eA : (1 + u) * ((1 + u) * t) = t + 2 * (u * t) + u * (u * t) := by ring
  have eB : (1 - u) * ((1 - u) * t) = t - 2 * (u * t) + u * (u * t) := by ring
  have uut0 : 0 ≤ u * (u * t) := mul_nonneg hu0.le (mul_nonneg hu0.le t0)
  have ut0 : 0 ≤ u * t := mul_nonneg hu0.le t0
  have uT0 : 0 ≤ u * T0 := mul_nonneg hu0.le T00
  rw [abs_le]; constructor <;> linarith [e1'.1, e1'.2]

/-- The centres of lines 300-301. -/
private lemma ef_centre (M : ArithModel) {rho : Float64Val} {nx ny : ℕ}
    (hnx : nx = 10 ∨ nx = 6) (hny : ny = 5 ∨ ny = 3) {A B : ℝ}
    (af : (halfAxisA M rho).IsFin) (aA : |(halfAxisA M rho).val - A| ≤ 20 * u * A)
    (bf : (halfAxisB M rho).IsFin) (bB : |(halfAxisB M rho).val - B| ≤ 20 * u * B)
    (A_lo : 7 / 10 ≤ A) (B_lo : 2 / 5 ≤ B) (BA : B ≤ A) (A_hi : A ≤ 8)
    (i j : ℕ) (hi : i < nx) (hj : j < ny) :
    ComplexF.IsFin (ellipse_fill.centre M rho nx ny i j) ∧
      |(ellipse_fill.centre M rho nx ny i j).1.val - ((2 * (i : ℝ) + 1) * (A / nx) - A)| ≤ 70 * u * A ∧
      |(ellipse_fill.centre M rho nx ny i j).2.val - (2 * (j : ℝ) + 1) * (B / ny / 2)|
        ≤ 24 * u * ((2 * (j : ℝ) + 1) * (B / ny / 2)) := by
  have re := ef_centre_re M hnx hny af aA bf bB A_lo B_lo BA A_hi i j hi hj
  have im := ef_centre_im M hnx hny af aA bf bB A_lo B_lo BA A_hi i j hi hj
  exact ⟨⟨re.1, im.1⟩, re.2, im.2⟩

/-- One coordinate of the test of line 304: the distance to the nearest point of a rectangle, over the half axis. -/
private lemma ef_side (M : ArithModel) (w hw ax : Float64Val) (E t : ℝ) (wf : w.IsFin) (hwf : hw.IsFin)
    (axf : ax.IsFin) (E_lo : 7 / 20 ≤ E) (E_hi : E ≤ 8) (t0 : 0 ≤ t) (tE : t ≤ E)
    (ax_lo : E * (1 - 20 * u) ≤ ax.val) (w_le : |w.val| ≤ 3 * E) (hw0 : 0 ≤ hw.val) (hw_le : hw.val ≤ 2 * E)
    (diff : w.val - hw.val ≤ (1 - 300 * u) * t + 92 * u * E) :
    (M.div_rn (clampMin0 (M.sub_rn w hw)) ax).IsFin ∧ 0 ≤ (M.div_rn (clampMin0 (M.sub_rn w hw)) ax).val ∧
      (M.div_rn (clampMin0 (M.sub_rn w hw)) ax).val ≤ (1 - 276 * u) * (t / E) + 94 * u := by
  have hu0 := u_pos
  have hu := u_small
  set σ := 1 - 300 * u with hσ
  have σ0 : 0 ≤ σ := by linarith
  have σ1 : σ ≤ 1 := by linarith
  have E0 : 0 < E := by linarith
  have uE : u * E ≤ E / 10 ^ 12 := by
    have := mul_le_mul_of_nonneg_right (show u ≤ 1 / 10 ^ 12 by linarith) E0.le; linarith
  have ax0 : 0 < ax.val := by linarith
  have w_le' := abs_le.1 w_le
  have d_le : |w.val - hw.val| ≤ 40 := by rw [abs_le]; constructor <;> linarith [w_le'.1, w_le'.2]
  obtain ⟨mf, mv⟩ := fsub M wf hwf (le_big (by linarith))
  set m := M.sub_rn w hw with hm
  have cl : (clampMin0 m).IsFin ∧ (clampMin0 m).val = max m.val 0 := by
    obtain ⟨v, hv, e⟩ := exists_finite_of_isFin mf
    have flt0 : Float64Val.lt m float64Zero ↔ m.val < 0 := by rw [e]; exact Iff.rfl
    unfold clampMin0
    split_ifs with h
    · exact ⟨trivial, (max_eq_right (flt0.1 h).le).symm⟩
    · exact ⟨mf, (max_eq_left (le_of_not_gt fun h' => h (flt0.2 h'))).symm⟩
  set D := σ * t + 92 * u * E with hD
  have D0 : 0 ≤ D := add_nonneg (mul_nonneg σ0 t0) (mul_nonneg (by linarith) E0.le)
  have cl_hi : (clampMin0 m).val ≤ (1 + u) * D := by
    rw [cl.2]
    refine max_le ?_ (mul_nonneg (by linarith) D0)
    rcases le_total (w.val - hw.val) 0 with h | h
    · rw [mv]; exact (rn_nonpos M h).trans (mul_nonneg (by linarith) D0)
    · have h1 := rn_add_err M (a := w.val) (b := -hw.val) (isFloat64Unbounded_val wf)
        (isFloat64Unbounded_neg (isFloat64Unbounded_val hwf))
      rw [← sub_eq_add_neg, abs_of_nonneg h, ← mv, abs_le] at h1
      have h2 := mul_le_mul_of_nonneg_left diff (show (0 : ℝ) ≤ 1 + u by linarith)
      linarith [h1.2]
  have cl0 : 0 ≤ (clampMin0 m).val := by rw [cl.2]; exact le_max_right _ _
  have D_hi : D ≤ 2 * E := by
    have h1 : σ * t ≤ E := (mul_le_of_le_one_left t0 σ1).trans tE
    have h2 : 92 * u * E ≤ E := by
      have := mul_le_mul_of_nonneg_right (show 92 * u ≤ 1 by linarith) E0.le; linarith
    linarith
  have q_hi : (clampMin0 m).val / ax.val ≤ 3 := by
    rw [div_le_iff₀ ax0]
    have h1 : (1 + u) * D ≤ (1 + u) * (2 * E) := mul_le_mul_of_nonneg_left D_hi (by linarith)
    have h2 : u * E ≤ E / 10 := by linarith
    linarith
  have q0 : 0 ≤ (clampMin0 m).val / ax.val := div_nonneg cl0 ax0.le
  obtain ⟨pf, pv⟩ := fdiv M cl.1 axf ax0.ne' (by rw [abs_of_nonneg q0]; exact le_big (by linarith))
  refine ⟨pf, by rw [pv]; exact rn_nonneg M q0, ?_⟩
  rw [pv]
  have r := (abs_le.1 (abs_rn_sub_le_of_nonneg M q0)).2
  have eta : etaMin / 2 ≤ u / 10 := by
      have := eta_small (c := 1 / 10) (by norm_num); linarith [etaMin_pos]
  set τ := t / E with hτ
  have τ0 : 0 ≤ τ := div_nonneg t0 E0.le
  have τ1 : τ ≤ 1 := by rw [hτ, div_le_one E0]; exact tE
  have Dτ : D = E * (σ * τ + 92 * u) := by rw [hD, hτ]; field_simp
  have q_le : (clampMin0 m).val / ax.val ≤ (1 + 22 * u) * (σ * τ + 92 * u) := by
    rw [div_le_iff₀ ax0]
    have στ : 0 ≤ σ * τ + 92 * u := add_nonneg (mul_nonneg σ0 τ0) (by linarith)
    have h1 : (1 + u) ≤ (1 + 22 * u) * (1 - 20 * u) := by
      have h2 : (1 + 22 * u) * (1 - 20 * u) = 1 + 2 * u - 440 * u ^ 2 := by ring
      have h3 : u ^ 2 ≤ u / 10 ^ 12 := by
        rw [sq]
        have := mul_le_mul_of_nonneg_right (show u ≤ 1 / 10 ^ 12 by linarith) hu0.le; linarith
      linarith
    have h4 := mul_le_mul_of_nonneg_right h1 (mul_nonneg E0.le στ)
    have h5 := mul_le_mul_of_nonneg_left ax_lo (mul_nonneg (show (0 : ℝ) ≤ 1 + 22 * u by linarith) στ)
    rw [Dτ] at cl_hi
    refine cl_hi.trans (h4.trans ?_)
    refine le_of_eq_of_le ?_ h5
    ring
  have u2 : u * u ≤ u / 10 ^ 12 := by
    have := mul_le_mul_of_nonneg_right (show u ≤ 1 / 10 ^ 12 by linarith) hu0.le; linarith
  have s1 : (1 + u) * ((1 + 22 * u) * (σ * τ + 92 * u))
      = ((1 + u) * (1 + 22 * u) * σ) * τ + (1 + u) * (1 + 22 * u) * (92 * u) := by ring
  have s2 : (1 + u) * (1 + 22 * u) * σ ≤ 1 - 276 * u := by
    have e : (1 + u) * (1 + 22 * u) * σ = 1 - 277 * u - 6878 * u ^ 2 - 6600 * u ^ 3 := by rw [hσ]; ring
    have := sq_nonneg u
    have := pow_nonneg hu0.le 3
    linarith
  have s3 : (1 + u) * (1 + 22 * u) * (92 * u) ≤ 93 * u := by
    have e : (1 + u) * (1 + 22 * u) * (92 * u) = 92 * u + 2116 * (u * u) + 2024 * (u * u) * u := by ring
    have h1 : (u * u) * u ≤ u * u := mul_le_of_le_one_right (mul_nonneg hu0.le hu0.le) (by linarith)
    linarith
  have s4 := mul_le_mul_of_nonneg_right s2 τ0
  have s5 := mul_le_mul_of_nonneg_left q_le (show (0 : ℝ) ≤ 1 + u by linarith)
  linarith

/-- The sum of line 304 is at most 1, from the two bounds of `ef_side` and `t² + s² ≤ 1`. -/
private lemma ef_sum (M : ArithModel) {p q : Float64Val} {t s : ℝ} (t0 : 0 ≤ t) (s0 : 0 ≤ s) (t1 : t ≤ 1)
    (s1 : s ≤ 1) (ts : t ^ 2 + s ^ 2 ≤ 1) (P : p.IsFin ∧ 0 ≤ p.val ∧ p.val ≤ (1 - 276 * u) * t + 94 * u)
    (Q : q.IsFin ∧ 0 ≤ q.val ∧ q.val ≤ (1 - 276 * u) * s + 94 * u) :
    Float64Val.le (M.add_rn (M.mul_rn p p) (M.mul_rn q q)) float64One := by
  have hu0 := u_pos
  have hu := u_small
  obtain ⟨pf, p0, ple⟩ := P
  obtain ⟨qf, q0, qle⟩ := Q
  have p2 : p.val ≤ 2 := by
    have h1 : (1 - 276 * u) * t ≤ 1 := by
      have := mul_le_mul (show 1 - 276 * u ≤ 1 by linarith) t1 t0 zero_le_one
      linarith
    linarith
  have q2 : q.val ≤ 2 := by
    have h1 : (1 - 276 * u) * s ≤ 1 := by
      have := mul_le_mul (show 1 - 276 * u ≤ 1 by linarith) s1 s0 zero_le_one
      linarith
    linarith
  have sq_le : ∀ v : Float64Val, v.IsFin → 0 ≤ v.val → v.val ≤ 2 →
      (M.mul_rn v v).IsFin ∧ (M.mul_rn v v).val ≤ (1 + u) * v.val ^ 2 + etaMin / 2 ∧ 0 ≤ (M.mul_rn v v).val := by
    intro v vf v0 v2
    have h0 : 0 ≤ v.val * v.val := mul_nonneg v0 v0
    obtain ⟨f, e⟩ := fmul M vf vf (by
      rw [abs_of_nonneg h0]; exact le_big (by
        have := mul_le_mul v2 v2 v0 zero_le_two; linarith))
    refine ⟨f, ?_, by rw [e]; exact rn_nonneg M h0⟩
    rw [e]
    have r := (abs_le.1 (abs_rn_sub_le_of_nonneg M h0)).2
    rw [sq]; linarith
  obtain ⟨aaf, aale, aa0⟩ := sq_le p pf p0 p2
  obtain ⟨bbf, bble, bb0⟩ := sq_le q qf q0 q2
  have total : (M.mul_rn p p).val + (M.mul_rn q q).val ≤ 1 := by
    set α := 1 - 276 * u with hα
    set β := 94 * u with hβ
    have α0 : 0 ≤ α := by linarith
    have β0 : 0 ≤ β := by linarith
    have P2 : p.val ^ 2 ≤ (α * t + β) ^ 2 := pow_le_pow_left₀ p0 ple 2
    have Q2 : q.val ^ 2 ≤ (α * s + β) ^ 2 := pow_le_pow_left₀ q0 qle 2
    have sum : t + s ≤ 3 / 2 := by
      have h1 : (t + s) ^ 2 ≤ (3 / 2) ^ 2 := by
        have := sq_nonneg (t - s)
        nlinarith
      have := abs_le_abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) (le_refl _)
      exact (pow_le_pow_iff_left₀ (add_nonneg t0 s0) (by norm_num) two_ne_zero).1 h1
    have e : (α * t + β) ^ 2 + (α * s + β) ^ 2 = α ^ 2 * (t ^ 2 + s ^ 2) + 2 * α * β * (t + s) + 2 * β ^ 2 := by
      ring
    have h1 : α ^ 2 * (t ^ 2 + s ^ 2) ≤ α ^ 2 := mul_le_of_le_one_right (sq_nonneg _) ts
    have h2 : 2 * α * β * (t + s) ≤ 2 * α * β * (3 / 2) :=
      mul_le_mul_of_nonneg_left sum (mul_nonneg (mul_nonneg zero_le_two α0) β0)
    have h3 : α ^ 2 + 2 * α * β * (3 / 2) + 2 * β ^ 2 ≤ 1 - 260 * u := by
      have e2 : α ^ 2 + 2 * α * β * (3 / 2) + 2 * β ^ 2 = 1 - 270 * u + 76176 * u ^ 2 - 77832 * u ^ 2
          + 17672 * u ^ 2 := by rw [hα, hβ]; ring
      have h4 : u ^ 2 ≤ u / 10 ^ 12 := by
        rw [sq]
        have := mul_le_mul_of_nonneg_right (show u ≤ 1 / 10 ^ 12 by linarith) hu0.le; linarith
      linarith
    have h5 : p.val ^ 2 + q.val ^ 2 ≤ 1 - 260 * u := by linarith
    have h6 := mul_le_mul_of_nonneg_left h5 (show (0 : ℝ) ≤ 1 + u by linarith)
    have h7 : (1 + u) * (1 - 260 * u) ≤ 1 - 250 * u := by
      have e3 : (1 + u) * (1 - 260 * u) = 1 - 259 * u - 260 * u ^ 2 := by ring
      have := sq_nonneg u
      linarith
    have eta : etaMin ≤ u := by simpa using eta_small (c := 1) (by norm_num)
    linarith
  obtain ⟨sf, sv⟩ := fadd M aaf bbf (by
    rw [abs_of_nonneg (add_nonneg aa0 bb0)]; exact le_big (by linarith))
  obtain ⟨v, hv, e1⟩ := exists_finite_of_isFin sf
  have le1 : (M.add_rn (M.mul_rn p p) (M.mul_rn q q)).val ≤ 1 := by
    rw [sv]; exact rn_le_of_le M isFloat64Unbounded_one total
  rw [e1] at le1 ⊢
  exact le1

/-- The real coordinate of the test of line 304. -/
private lemma ef_test_re (M : ArithModel) (a c1 hx : Float64Val) {A X x : ℝ} {i : ℕ} (af : a.IsFin) (cf : c1.IsFin)
    (hxf : hx.IsFin) (A_lo : 7 / 10 ≤ A) (A_hi : A ≤ 8) (X0 : 0 < X) (X_hi : X ≤ A) (aA : |a.val - A| ≤ 20 * u * A)
    (xa : |hx.val - X| ≤ 22 * u * X) (re_err : |c1.val - ((2 * (i : ℝ) + 1) * X - A)| ≤ 70 * u * A)
    (xA : |x| ≤ A) (xr : |(1 - 300 * u) * x - ((2 * (i : ℝ) + 1) * X - A)| ≤ X) :
    (M.div_rn (clampMin0 (M.sub_rn c1.abs hx)) a).IsFin ∧ 0 ≤ (M.div_rn (clampMin0 (M.sub_rn c1.abs hx)) a).val ∧
      (M.div_rn (clampMin0 (M.sub_rn c1.abs hx)) a).val ≤ (1 - 276 * u) * (|x| / A) + 94 * u := by
  have hu0 := u_pos
  have hu := u_small
  have A0 : 0 < A := by linarith
  have abs_c : c1.abs.IsFin ∧ c1.abs.val = |c1.val| := by
    obtain ⟨v, hv, e⟩ := exists_finite_of_isFin cf
    rw [e]; exact ⟨trivial, rfl⟩
  have x'abs : |(1 - 300 * u) * x| = (1 - 300 * u) * |x| := by
    rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 1 - 300 * u by linarith)]
  have x'A : |(1 - 300 * u) * x| ≤ A := by
    rw [x'abs]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans xA
  have c1_le : |c1.val| ≤ |(1 - 300 * u) * x| + X + 70 * u * A := by
    have h1 := abs_sub_abs_le_abs_sub c1.val ((2 * (i : ℝ) + 1) * X - A)
    have h2 := abs_sub_abs_le_abs_sub ((2 * (i : ℝ) + 1) * X - A) ((1 - 300 * u) * x)
    rw [abs_sub_comm ((2 * (i : ℝ) + 1) * X - A) ((1 - 300 * u) * x)] at h2
    linarith
  have uX : u * X ≤ u * A := mul_le_mul_of_nonneg_left X_hi hu0.le
  have uX1 : 22 * u * X ≤ X / 1000 :=
    (mul_le_mul_of_nonneg_right (show 22 * u ≤ 1 / 1000 by linarith) X0.le).trans (le_of_eq (by ring))
  have uA1 : 92 * u * A ≤ A / 1000 :=
    (mul_le_mul_of_nonneg_right (show 92 * u ≤ 1 / 1000 by linarith) A0.le).trans (le_of_eq (by ring))
  have uA0 : 0 ≤ u * A := mul_nonneg hu0.le A0.le
  have xb := abs_le.1 xa
  refine ef_side M c1.abs hx a A |x| abs_c.1 hxf af (by linarith) A_hi (abs_nonneg _) xA
    (by have := (abs_le.1 aA).1; linarith) ?_ (by linarith [xb.1]) (by linarith [xb.2]) ?_
  · rw [abs_c.2, abs_abs]; linarith
  · rw [abs_c.2, ← x'abs]; linarith [xb.1]

/-- The imaginary coordinate of the test of line 304. -/
private lemma ef_test_im (M : ArithModel) (b c2 hy : Float64Val) {B Y y : ℝ} {j : ℕ} (bf : b.IsFin) (cf : c2.IsFin)
    (hyf : hy.IsFin) (B_lo : 2 / 5 ≤ B) (B_hi : B ≤ 8) (Y0 : 0 < Y) (Y_hi : Y ≤ B / 2)
    (bB : |b.val - B| ≤ 20 * u * B) (ya : |hy.val - Y| ≤ 24 * u * Y) (cyB : (2 * (j : ℝ) + 1) * Y ≤ B)
    (im_err : |c2.val - (2 * (j : ℝ) + 1) * Y| ≤ 24 * u * ((2 * (j : ℝ) + 1) * Y))
    (y0 : 0 ≤ y) (yB : y ≤ B) (yr : |(1 - 300 * u) * y - (2 * (j : ℝ) + 1) * Y| ≤ Y) :
    (M.div_rn (clampMin0 (M.sub_rn c2 hy)) b).IsFin ∧ 0 ≤ (M.div_rn (clampMin0 (M.sub_rn c2 hy)) b).val ∧
      (M.div_rn (clampMin0 (M.sub_rn c2 hy)) b).val ≤ (1 - 276 * u) * (y / B) + 94 * u := by
  have hu0 := u_pos
  have hu := u_small
  have B0 : 0 < B := by linarith
  have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have cy0 : 0 ≤ (2 * (j : ℝ) + 1) * Y := mul_nonneg (by linarith) Y0.le
  set cy := (2 * (j : ℝ) + 1) * Y with hcy
  have ucy : u * cy ≤ u * B := mul_le_mul_of_nonneg_left cyB hu0.le
  have uY : u * Y ≤ u * B := mul_le_mul_of_nonneg_left (by linarith) hu0.le
  have uY1 : 24 * u * Y ≤ Y / 1000 :=
    (mul_le_mul_of_nonneg_right (show 24 * u ≤ 1 / 1000 by linarith) Y0.le).trans (le_of_eq (by ring))
  have ucy1 : 24 * u * cy ≤ cy / 1000 :=
    (mul_le_mul_of_nonneg_right (show 24 * u ≤ 1 / 1000 by linarith) cy0).trans (le_of_eq (by ring))
  have uB0 : 0 ≤ u * B := mul_nonneg hu0.le B0.le
  have ie := abs_le.1 im_err
  have yb := abs_le.1 ya
  have yr' := abs_le.1 yr
  have c2_lo : 0 ≤ c2.val := by linarith [ie.1]
  refine ef_side M c2 hy b B y cf hyf bf (by linarith) B_hi y0 yB
    (by have := (abs_le.1 bB).1; linarith) ?_ (by linarith [yb.1]) (by linarith [yb.2]) ?_
  · rw [abs_of_nonneg c2_lo]; linarith [ie.2]
  · linarith [yb.1, ie.2, yr'.1]

/-- The rectangle next to the point passes the test of line 304. -/
private lemma ef_keep (M : ArithModel) {rho : Float64Val} {nx ny : ℕ} (rho_fin : rho.IsFin)
    (rho_lo : 3 / 2 ≤ rho.val) (rho_hi : rho.val ≤ 15) {ρ : ℝ} (near : |ρ - rho.val| ≤ 2 * u * rho.val)
    (hnx : nx = 10 ∨ nx = 6) (hny : ny = 5 ∨ ny = 3)
    (x y : ℝ) (y0 : 0 ≤ y) (inside : (x / ((ρ + 1 / ρ) / 2)) ^ 2 + (y / ((ρ - 1 / ρ) / 2)) ^ 2 ≤ 1)
    (i j : ℕ) (inx : i < nx) (jny : j < ny)
    (xr : |(1 - 300 * u) * x - ((2 * (i : ℝ) + 1) * ((ρ + 1 / ρ) / 2 / nx) - (ρ + 1 / ρ) / 2)|
      ≤ (ρ + 1 / ρ) / 2 / nx)
    (yr : |(1 - 300 * u) * y - (2 * (j : ℝ) + 1) * ((ρ - 1 / ρ) / 2 / ny / 2)|
      ≤ (ρ - 1 / ρ) / 2 / ny / 2) :
    ellipse_fill.keep M rho nx ny i j := by
  have hu0 := u_pos
  have hu := u_small
  obtain ⟨⟨af, aA⟩, ⟨bf, bB⟩, A_lo, B_lo, BA, A_hi⟩ := half_axes M rho_fin rho_lo rho_hi near
  set A := (ρ + 1 / ρ) / 2 with hA
  set B := (ρ - 1 / ρ) / 2 with hB
  obtain ⟨hxv, hyv⟩ := ef_half M hnx hny af aA bf bB A_lo B_lo BA A_hi
  obtain ⟨cfin, re_err, im_err⟩ := ef_centre M hnx hny af aA bf bB A_lo B_lo BA A_hi i j inx jny
  have A0 : 0 < A := by linarith
  have B0 : 0 < B := by linarith
  have mR : (1 : ℝ) ≤ nx := by rcases hnx with rfl | rfl <;> norm_num
  have kR : (1 : ℝ) ≤ ny := by rcases hny with rfl | rfl <;> norm_num
  have m0 : (0 : ℝ) < nx := by linarith
  have k0 : (0 : ℝ) < ny := by linarith
  have jj : (j : ℝ) + 1 ≤ ny := by exact_mod_cast jny
  have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  set X := A / nx with hXd
  set Y := B / ny / 2 with hYd
  have X0 : 0 < X := div_pos A0 m0
  have Y0 : 0 < Y := div_pos (div_pos B0 k0) two_pos
  have X_hi : X ≤ A := div_le_self A0.le mR
  have Y_hi : Y ≤ B / 2 := div_le_div_of_nonneg_right (div_le_self B0.le kR) zero_le_two
  have cyB : (2 * (j : ℝ) + 1) * Y ≤ B := by
    have h1 := mul_le_mul_of_nonneg_right (show 2 * (j : ℝ) + 1 ≤ 2 * ny - 1 by linarith) Y0.le
    have h2 : (2 * (ny : ℝ) - 1) * Y = B - Y := by rw [hYd]; field_simp
    linarith
  have xA : |x| ≤ A := by
    have h1 : (x / A) ^ 2 ≤ 1 := by have := sq_nonneg (y / B); linarith
    have h2 : |x / A| ≤ 1 := abs_le_of_sq_le_sq (h1.trans_eq (one_pow 2).symm) zero_le_one
    rwa [abs_div, abs_of_pos A0, div_le_one A0] at h2
  have yB : y ≤ B := by
    have h1 : (y / B) ^ 2 ≤ 1 := by have := sq_nonneg (x / A); linarith
    have h2 : |y / B| ≤ 1 := abs_le_of_sq_le_sq (h1.trans_eq (one_pow 2).symm) zero_le_one
    rw [abs_div, abs_of_pos B0, div_le_one B0] at h2
    exact (le_abs_self y).trans h2
  have P := ef_test_re M _ _ _ af cfin.1 hxv.1 A_lo A_hi X0 X_hi aA hxv.2 re_err xA xr
  have Q := ef_test_im M _ _ _ bf cfin.2 hyv.1 B_lo (BA.trans A_hi) Y0 Y_hi bB hyv.2 cyB im_err y0 yB yr
  have ts : (|x| / A) ^ 2 + (y / B) ^ 2 ≤ 1 := by
    have : (|x| / A) ^ 2 = (x / A) ^ 2 := by rw [div_pow, sq_abs, ← div_pow]
    rw [this]; exact inside
  exact ef_sum M (div_nonneg (abs_nonneg _) A0.le) (div_nonneg y0 B0.le) ((div_le_one A0).2 xA)
    ((div_le_one B0).2 yB) ts P Q

/-- The point lies in the disc of that rectangle. -/
private lemma ef_dist (M : ArithModel) {rho : Float64Val} {nx ny : ℕ} (rho_fin : rho.IsFin)
    (rho_lo : 3 / 2 ≤ rho.val) (rho_hi : rho.val ≤ 15) {ρ : ℝ} (near : |ρ - rho.val| ≤ 2 * u * rho.val)
    (hnx : nx = 10 ∨ nx = 6) (hny : ny = 5 ∨ ny = 3) {radius : Float64Val}
    (rad_lo : (1 + 7 / 10 ^ 13) *
      Real.sqrt (((ρ + 1 / ρ) / 2 / nx) ^ 2 + ((ρ - 1 / ρ) / 2 / ny / 2) ^ 2) ≤ radius.val)
    (x y : ℝ) (y0 : 0 ≤ y) (inside : (x / ((ρ + 1 / ρ) / 2)) ^ 2 + (y / ((ρ - 1 / ρ) / 2)) ^ 2 ≤ 1)
    (i j : ℕ) (inx : i < nx) (jny : j < ny)
    (xr : |(1 - 300 * u) * x - ((2 * (i : ℝ) + 1) * ((ρ + 1 / ρ) / 2 / nx) - (ρ + 1 / ρ) / 2)|
      ≤ (ρ + 1 / ρ) / 2 / nx)
    (yr : |(1 - 300 * u) * y - (2 * (j : ℝ) + 1) * ((ρ - 1 / ρ) / 2 / ny / 2)|
      ≤ (ρ - 1 / ρ) / 2 / ny / 2) :
    ComplexF.IsFin (ellipse_fill.centre M rho nx ny i j) ∧
      ‖(⟨x, y⟩ : ℂ) - ComplexF.val (ellipse_fill.centre M rho nx ny i j)‖ ≤ radius.val := by
  have hu0 := u_pos
  have hu := u_small
  obtain ⟨⟨af, aA⟩, ⟨bf, bB⟩, A_lo, B_lo, BA, A_hi⟩ := half_axes M rho_fin rho_lo rho_hi near
  set A := (ρ + 1 / ρ) / 2 with hA
  set B := (ρ - 1 / ρ) / 2 with hB
  obtain ⟨hxv, hyv⟩ := ef_half M hnx hny af aA bf bB A_lo B_lo BA A_hi
  have cen := ef_centre M hnx hny af aA bf bB A_lo B_lo BA A_hi
  set a := halfAxisA M rho with ha
  set b := halfAxisB M rho with hb
  have A0 : 0 < A := by linarith
  have B0 : 0 < B := by linarith
  have uA0 : 0 ≤ u * A := mul_nonneg hu0.le A0.le
  have uB0 : 0 ≤ u * B := mul_nonneg hu0.le B0.le
  have uA : u * A ≤ A / 10 ^ 12 := by
    have := mul_le_mul_of_nonneg_right (show u ≤ 1 / 10 ^ 12 by linarith) A0.le; linarith
  have uB : u * B ≤ B / 10 ^ 12 := by
    have := mul_le_mul_of_nonneg_right (show u ≤ 1 / 10 ^ 12 by linarith) B0.le; linarith
  have a_lo : A * (999 / 1000) ≤ a.val := by have := (abs_le.1 aA).1; linarith
  have a_hi : a.val ≤ A * (1001 / 1000) := by have := (abs_le.1 aA).2; linarith
  have b_lo : B * (999 / 1000) ≤ b.val := by have := (abs_le.1 bB).1; linarith
  have b_hi : b.val ≤ B * (1001 / 1000) := by have := (abs_le.1 bB).2; linarith
  have a0 : 0 < a.val := by linarith
  have b0 : 0 < b.val := by linarith
  have nx1 : 1 ≤ nx := by rcases hnx with rfl | rfl <;> norm_num
  have ny1 : 1 ≤ ny := by rcases hny with rfl | rfl <;> norm_num
  have nx10 : nx ≤ 10 := by rcases hnx with rfl | rfl <;> norm_num
  have ny5 : ny ≤ 5 := by rcases hny with rfl | rfl <;> norm_num
  have mR : (1 : ℝ) ≤ nx := by exact_mod_cast nx1
  have mR' : (nx : ℝ) ≤ 10 := by exact_mod_cast nx10
  have kR : (1 : ℝ) ≤ ny := by exact_mod_cast ny1
  have kR' : (ny : ℝ) ≤ 5 := by exact_mod_cast ny5
  have m0 : (0 : ℝ) < nx := by linarith
  have k0 : (0 : ℝ) < ny := by linarith
  set hx := ellipse_fill.half_x M rho nx with hhx
  set hy := ellipse_fill.half_y M rho ny with hhy
  set X := A / nx with hXd
  set Y := B / ny / 2 with hYd
  have X_lo : A / 10 ≤ X := by
    rw [hXd, le_div_iff₀ m0]
    have := mul_le_mul_of_nonneg_left mR' A0.le; linarith
  have X_hi : X ≤ A := by
    rw [hXd, div_le_iff₀ m0]
    have := mul_le_mul_of_nonneg_left mR A0.le; linarith
  have Y_lo : B / 10 ≤ Y := by
    have : B / 5 ≤ B / ny := by
      rw [le_div_iff₀ k0]
      have := mul_le_mul_of_nonneg_left kR' B0.le; linarith
    rw [hYd]; linarith
  have Y_hi : Y ≤ B / 2 := by
    have : B / ny ≤ B := by
      rw [div_le_iff₀ k0]
      have := mul_le_mul_of_nonneg_left kR B0.le; linarith
    rw [hYd]; linarith
  have X0 : 0 < X := by linarith
  have Y0 : 0 < Y := by linarith
  set S := Real.sqrt (X ^ 2 + Y ^ 2) with hS
  have S2 : S ^ 2 = X ^ 2 + Y ^ 2 := Real.sq_sqrt (by positivity)
  have S_lo : X ≤ S := by
    rw [hS]; exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have S0 : 0 < S := lt_of_lt_of_le X0 S_lo
  have rad0 : 0 ≤ radius.val := le_trans (mul_nonneg (by norm_num) S0.le) rad_lo
  -- the point moved a little towards 0
  have xA : |x| ≤ A := by
    have h1 : (x / A) ^ 2 ≤ 1 := by have := sq_nonneg (y / B); linarith
    have h2 : |x / A| ≤ 1 := abs_le_of_sq_le_sq (h1.trans_eq (one_pow 2).symm) zero_le_one
    rwa [abs_div, abs_of_pos A0, div_le_one A0] at h2
  have yB : y ≤ B := by
    have h1 : (y / B) ^ 2 ≤ 1 := by have := sq_nonneg (x / A); linarith
    have h2 : |y / B| ≤ 1 := abs_le_of_sq_le_sq (h1.trans_eq (one_pow 2).symm) zero_le_one
    rw [abs_div, abs_of_pos B0, div_le_one B0] at h2
    exact (le_abs_self y).trans h2
  set σ := 1 - 300 * u with hσ
  have σ0 : 0 ≤ σ := by linarith
  have σ1 : σ ≤ 1 := by linarith
  set x' := σ * x with hx'
  set y' := σ * y with hy'
  have x'A : |x'| ≤ A := by
    rw [hx', abs_mul, abs_of_nonneg σ0]
    exact (mul_le_of_le_one_left (abs_nonneg _) σ1).trans xA
  obtain ⟨cfin, re_err, im_err⟩ := cen i j inx jny
  set c := ellipse_fill.centre M rho nx ny i j with hc
  have re_err' := abs_le.1 re_err
  have jj : (j : ℝ) + 1 ≤ ny := by exact_mod_cast jny
  have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  set cy := (2 * (j : ℝ) + 1) * Y with hcy
  have cy0 : 0 ≤ cy := mul_nonneg (by linarith) Y0.le
  have cyB : cy ≤ B := by
    have h1 := mul_le_mul_of_nonneg_right (show 2 * (j : ℝ) + 1 ≤ 2 * ny - 1 by linarith) Y0.le
    have h2 : (2 * (ny : ℝ) - 1) * Y = B - Y := by rw [hYd]; field_simp
    linarith
  have ucy : u * cy ≤ u * B := mul_le_mul_of_nonneg_left cyB hu0.le
  have im_err' := abs_le.1 im_err
  refine ⟨cfin, ?_⟩
  change ‖(⟨x, y⟩ : ℂ) - ComplexF.val c‖ ≤ radius.val
  have uxA : u * |x| ≤ u * A := mul_le_mul_of_nonneg_left xA hu0.le
  have uyB : u * y ≤ u * B := mul_le_mul_of_nonneg_left yB hu0.le
  have uxX : u * A ≤ u * (10 * X) := mul_le_mul_of_nonneg_left (by linarith) hu0.le
  have uyY : u * B ≤ u * (10 * Y) := mul_le_mul_of_nonneg_left (by linarith) hu0.le
  have dx : |x - c.1.val| ≤ (1 + 3700 * u) * X := by
    have h1 : |x - x'| ≤ 300 * u * A := by
      have e : x - x' = (300 * u) * x := by rw [hx', hσ]; ring
      rw [e, abs_mul, abs_of_nonneg (show 0 ≤ 300 * u by linarith)]
      exact mul_le_mul_of_nonneg_left xA (by linarith)
    have h2 := abs_sub_le x x' c.1.val
    have h3 := abs_sub_le x' ((2 * (i : ℝ) + 1) * X - A) c.1.val
    rw [abs_sub_comm ((2 * (i : ℝ) + 1) * X - A)] at h3
    linarith
  have dy : |y - c.2.val| ≤ (1 + 3700 * u) * Y := by
    have h1 : |y - y'| ≤ 300 * u * B := by
      have e : y - y' = (300 * u) * y := by rw [hy', hσ]; ring
      rw [e, abs_mul, abs_of_nonneg (show 0 ≤ 300 * u by linarith), abs_of_nonneg y0]
      exact mul_le_mul_of_nonneg_left yB (by linarith)
    have h2 := abs_sub_le y y' c.2.val
    have h3 := abs_sub_le y' cy c.2.val
    rw [abs_sub_comm cy] at h3
    linarith
  have k0' : 0 ≤ 1 + 3700 * u := by linarith
  have norm_le : ‖(⟨x, y⟩ : ℂ) - ComplexF.val c‖ ≤ (1 + 3700 * u) * S := by
    have r3 : (⟨x, y⟩ : ℂ) - ComplexF.val c = ⟨x - c.1.val, y - c.2.val⟩ := rfl
    rw [r3, Complex.norm_def, Complex.normSq_apply,
      Real.sqrt_le_left (mul_nonneg k0' S0.le)]
    have h1 := pow_le_pow_left₀ (abs_nonneg _) dx 2
    have h2 := pow_le_pow_left₀ (abs_nonneg _) dy 2
    rw [sq_abs] at h1 h2
    change (x - c.1.val) * (x - c.1.val) + (y - c.2.val) * (y - c.2.val) ≤ _
    rw [mul_pow, S2]
    rw [mul_pow] at h1 h2
    linarith
  refine norm_le.trans (le_trans (mul_le_mul_of_nonneg_right ?_ S0.le) rad_lo)
  unfold u; norm_num

/-- Every point of the upper half of the ellipse lies in the disc of a rectangle that is kept (lines 300-304). -/
private lemma ef_cover (M : ArithModel) {rho : Float64Val} {nx ny : ℕ} (rho_fin : rho.IsFin)
    (rho_lo : 3 / 2 ≤ rho.val) (rho_hi : rho.val ≤ 15) {ρ : ℝ} (near : |ρ - rho.val| ≤ 2 * u * rho.val)
    (hnx : nx = 10 ∨ nx = 6) (hny : ny = 5 ∨ ny = 3) {radius : Float64Val}
    (rad_lo : (1 + 7 / 10 ^ 13) *
      Real.sqrt (((ρ + 1 / ρ) / 2 / nx) ^ 2 + ((ρ - 1 / ρ) / 2 / ny / 2) ^ 2) ≤ radius.val)
    (x y : ℝ) (y0 : 0 ≤ y) (inside : (x / ((ρ + 1 / ρ) / 2)) ^ 2 + (y / ((ρ - 1 / ρ) / 2)) ^ 2 ≤ 1) :
    ∃ i j, i < nx ∧ j < ny ∧ ellipse_fill.keep M rho nx ny i j ∧
      ComplexF.IsFin (ellipse_fill.centre M rho nx ny i j) ∧
      ‖(⟨x, y⟩ : ℂ) - ComplexF.val (ellipse_fill.centre M rho nx ny i j)‖ ≤ radius.val := by
  have hu0 := u_pos
  have hu := u_small
  obtain ⟨⟨af, aA⟩, ⟨bf, bB⟩, A_lo, B_lo, BA, A_hi⟩ := half_axes M rho_fin rho_lo rho_hi near
  set A := (ρ + 1 / ρ) / 2 with hA
  set B := (ρ - 1 / ρ) / 2 with hB
  obtain ⟨hxv, hyv⟩ := ef_half M hnx hny af aA bf bB A_lo B_lo BA A_hi
  have cen := ef_centre M hnx hny af aA bf bB A_lo B_lo BA A_hi
  set a := halfAxisA M rho with ha
  set b := halfAxisB M rho with hb
  have A0 : 0 < A := by linarith
  have B0 : 0 < B := by linarith
  have uA0 : 0 ≤ u * A := mul_nonneg hu0.le A0.le
  have uB0 : 0 ≤ u * B := mul_nonneg hu0.le B0.le
  have uA : u * A ≤ A / 10 ^ 12 := by
    have := mul_le_mul_of_nonneg_right (show u ≤ 1 / 10 ^ 12 by linarith) A0.le; linarith
  have uB : u * B ≤ B / 10 ^ 12 := by
    have := mul_le_mul_of_nonneg_right (show u ≤ 1 / 10 ^ 12 by linarith) B0.le; linarith
  have a_lo : A * (999 / 1000) ≤ a.val := by have := (abs_le.1 aA).1; linarith
  have a_hi : a.val ≤ A * (1001 / 1000) := by have := (abs_le.1 aA).2; linarith
  have b_lo : B * (999 / 1000) ≤ b.val := by have := (abs_le.1 bB).1; linarith
  have b_hi : b.val ≤ B * (1001 / 1000) := by have := (abs_le.1 bB).2; linarith
  have a0 : 0 < a.val := by linarith
  have b0 : 0 < b.val := by linarith
  have nx1 : 1 ≤ nx := by rcases hnx with rfl | rfl <;> norm_num
  have ny1 : 1 ≤ ny := by rcases hny with rfl | rfl <;> norm_num
  have nx10 : nx ≤ 10 := by rcases hnx with rfl | rfl <;> norm_num
  have ny5 : ny ≤ 5 := by rcases hny with rfl | rfl <;> norm_num
  have mR : (1 : ℝ) ≤ nx := by exact_mod_cast nx1
  have mR' : (nx : ℝ) ≤ 10 := by exact_mod_cast nx10
  have kR : (1 : ℝ) ≤ ny := by exact_mod_cast ny1
  have kR' : (ny : ℝ) ≤ 5 := by exact_mod_cast ny5
  have m0 : (0 : ℝ) < nx := by linarith
  have k0 : (0 : ℝ) < ny := by linarith
  set hx := ellipse_fill.half_x M rho nx with hhx
  set hy := ellipse_fill.half_y M rho ny with hhy
  set X := A / nx with hXd
  set Y := B / ny / 2 with hYd
  have X_lo : A / 10 ≤ X := by
    rw [hXd, le_div_iff₀ m0]
    have := mul_le_mul_of_nonneg_left mR' A0.le; linarith
  have X_hi : X ≤ A := by
    rw [hXd, div_le_iff₀ m0]
    have := mul_le_mul_of_nonneg_left mR A0.le; linarith
  have Y_lo : B / 10 ≤ Y := by
    have : B / 5 ≤ B / ny := by
      rw [le_div_iff₀ k0]
      have := mul_le_mul_of_nonneg_left kR' B0.le; linarith
    rw [hYd]; linarith
  have Y_hi : Y ≤ B / 2 := by
    have : B / ny ≤ B := by
      rw [div_le_iff₀ k0]
      have := mul_le_mul_of_nonneg_left kR B0.le; linarith
    rw [hYd]; linarith
  have X0 : 0 < X := by linarith
  have Y0 : 0 < Y := by linarith
  set S := Real.sqrt (X ^ 2 + Y ^ 2) with hS
  have S2 : S ^ 2 = X ^ 2 + Y ^ 2 := Real.sq_sqrt (by positivity)
  have S_lo : X ≤ S := by
    rw [hS]; exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have S0 : 0 < S := lt_of_lt_of_le X0 S_lo
  have rad0 : 0 ≤ radius.val := le_trans (mul_nonneg (by norm_num) S0.le) rad_lo
  -- the point moved a little towards 0
  have xA : |x| ≤ A := by
    have h1 : (x / A) ^ 2 ≤ 1 := by have := sq_nonneg (y / B); linarith
    have h2 : |x / A| ≤ 1 := abs_le_of_sq_le_sq (h1.trans_eq (one_pow 2).symm) zero_le_one
    rwa [abs_div, abs_of_pos A0, div_le_one A0] at h2
  have yB : y ≤ B := by
    have h1 : (y / B) ^ 2 ≤ 1 := by have := sq_nonneg (x / A); linarith
    have h2 : |y / B| ≤ 1 := abs_le_of_sq_le_sq (h1.trans_eq (one_pow 2).symm) zero_le_one
    rw [abs_div, abs_of_pos B0, div_le_one B0] at h2
    exact (le_abs_self y).trans h2
  set σ := 1 - 300 * u with hσ
  have σ0 : 0 ≤ σ := by linarith
  have σ1 : σ ≤ 1 := by linarith
  set x' := σ * x with hx'
  set y' := σ * y with hy'
  have x'A : |x'| ≤ A := by
    rw [hx', abs_mul, abs_of_nonneg σ0]
    exact (mul_le_of_le_one_left (abs_nonneg _) σ1).trans xA
  have y'0 : 0 ≤ y' := mul_nonneg σ0 y0
  have y'B : y' ≤ B := (mul_le_of_le_one_left y0 σ1).trans yB
  have x'x := abs_le.1 x'A
  set i := min ⌊(x' + A) / (2 * X)⌋₊ (nx - 1) with hi
  set j := min ⌊y' / (2 * Y)⌋₊ (ny - 1) with hj
  have inx : i < nx := lt_of_le_of_lt (min_le_right _ _) (by omega)
  have jny : j < ny := lt_of_le_of_lt (min_le_right _ _) (by omega)
  have pick : ∀ (t : ℝ) (n : ℕ), 1 ≤ n → 0 ≤ t → t ≤ n →
      (min ⌊t⌋₊ (n - 1) : ℕ) ≤ t ∧ t ≤ (min ⌊t⌋₊ (n - 1) : ℕ) + 1 := by
    intro t n n1 t0 tn
    refine ⟨le_trans (by exact_mod_cast min_le_left _ _) (Nat.floor_le t0), ?_⟩
    rcases le_total ⌊t⌋₊ (n - 1) with h1 | h1
    · rw [min_eq_left h1]; exact (Nat.lt_floor_add_one t).le
    · rw [min_eq_right h1, Nat.cast_sub n1]; simpa using tn
  have xr : |x' - ((2 * (i : ℝ) + 1) * X - A)| ≤ X := by
    have t0 : 0 ≤ (x' + A) / (2 * X) := div_nonneg (by linarith [x'x.1]) (by linarith)
    have tn : (x' + A) / (2 * X) ≤ nx := by
      rw [div_le_iff₀ (by linarith)]
      have : (nx : ℝ) * (2 * X) = 2 * A := by rw [hXd]; field_simp
      linarith [x'x.2]
    obtain ⟨p1, p2⟩ := pick _ nx nx1 t0 tn
    rw [← hi] at p1 p2
    rw [le_div_iff₀ (by linarith)] at p1
    rw [div_le_iff₀ (by linarith)] at p2
    rw [abs_le]; constructor <;> linarith
  have yr : |y' - (2 * (j : ℝ) + 1) * Y| ≤ Y := by
    have t0 : 0 ≤ y' / (2 * Y) := div_nonneg y'0 (by linarith)
    have tn : y' / (2 * Y) ≤ ny := by
      rw [div_le_iff₀ (by linarith)]
      have : (ny : ℝ) * (2 * Y) = B := by rw [hYd]; field_simp
      linarith
    obtain ⟨p1, p2⟩ := pick _ ny ny1 t0 tn
    rw [← hj] at p1 p2
    rw [le_div_iff₀ (by linarith)] at p1
    rw [div_le_iff₀ (by linarith)] at p2
    rw [abs_le]; constructor <;> linarith
  have d := ef_dist M rho_fin rho_lo rho_hi near hnx hny rad_lo x y y0 inside i j inx jny xr yr
  exact ⟨i, j, inx, jny, ef_keep M rho_fin rho_lo rho_hi near hnx hny x y y0 inside i j inx jny xr yr, d.1, d.2⟩

/-- **`ellipse_fill`** (lines 296-305). The discs cover the closed upper half of the filled ellipse `E_ρ`; all radii
are equal and finite. `(nx, ny)` = (10, 5) or (6, 3) (`grids`, `CHECK_FILL`, `POLAR_CHECK_FILL`). The accuracy of
`math.hypot` is inside `ellipse_fill` (`covers.md`, Assumes). -/
theorem ellipse_fill.contract (M : ArithModel) {rho : Float64Val} {nx ny : ℕ} (rho_fin : rho.IsFin)
    (rho_lo : 3 / 2 ≤ rho.val) (rho_hi : rho.val ≤ 15) {ρ : ℝ} (near : |ρ - rho.val| ≤ 2 * u * rho.val)
    (hnx : nx = 10 ∨ nx = 6) (hny : ny = 5 ∨ ny = 3) {out : List Disc} (mem : out ∈ ellipse_fill M rho nx ny) :
    (∃ radius : Float64Val, radius.IsFin ∧ ∀ d ∈ out, d.2 = radius ∧ ComplexF.IsFin d.1) ∧
    ∀ x y : ℝ, 0 ≤ y → (x / ((ρ + 1 / ρ) / 2)) ^ 2 + (y / ((ρ - 1 / ρ) / 2)) ^ 2 ≤ 1 →
      ∃ d ∈ out, MidRad.Encloses d ⟨x, y⟩ ∧ d.2.IsFin := by
  have hu0 := u_pos
  have hu := u_small
  obtain ⟨⟨af, aA⟩, ⟨bf, bB⟩, A_lo, B_lo, BA, A_hi⟩ := half_axes M rho_fin rho_lo rho_hi near
  set A := (ρ + 1 / ρ) / 2 with hA
  set B := (ρ - 1 / ρ) / 2 with hB
  obtain ⟨hxv, hyv⟩ := ef_half M hnx hny af aA bf bB A_lo B_lo BA A_hi
  have cen := ef_centre M hnx hny af aA bf bB A_lo B_lo BA A_hi
  set a := halfAxisA M rho with ha
  set b := halfAxisB M rho with hb
  have A0 : 0 < A := by linarith
  have B0 : 0 < B := by linarith
  have uA0 : 0 ≤ u * A := mul_nonneg hu0.le A0.le
  have uB0 : 0 ≤ u * B := mul_nonneg hu0.le B0.le
  have uA : u * A ≤ A / 10 ^ 12 := by
    have := mul_le_mul_of_nonneg_right (show u ≤ 1 / 10 ^ 12 by linarith) A0.le; linarith
  have uB : u * B ≤ B / 10 ^ 12 := by
    have := mul_le_mul_of_nonneg_right (show u ≤ 1 / 10 ^ 12 by linarith) B0.le; linarith
  have a_lo : A * (999 / 1000) ≤ a.val := by have := (abs_le.1 aA).1; linarith
  have a_hi : a.val ≤ A * (1001 / 1000) := by have := (abs_le.1 aA).2; linarith
  have b_lo : B * (999 / 1000) ≤ b.val := by have := (abs_le.1 bB).1; linarith
  have b_hi : b.val ≤ B * (1001 / 1000) := by have := (abs_le.1 bB).2; linarith
  have a0 : 0 < a.val := by linarith
  have b0 : 0 < b.val := by linarith
  have nx1 : 1 ≤ nx := by rcases hnx with rfl | rfl <;> norm_num
  have ny1 : 1 ≤ ny := by rcases hny with rfl | rfl <;> norm_num
  have nx10 : nx ≤ 10 := by rcases hnx with rfl | rfl <;> norm_num
  have ny5 : ny ≤ 5 := by rcases hny with rfl | rfl <;> norm_num
  have mR : (1 : ℝ) ≤ nx := by exact_mod_cast nx1
  have mR' : (nx : ℝ) ≤ 10 := by exact_mod_cast nx10
  have kR : (1 : ℝ) ≤ ny := by exact_mod_cast ny1
  have kR' : (ny : ℝ) ≤ 5 := by exact_mod_cast ny5
  have m0 : (0 : ℝ) < nx := by linarith
  have k0 : (0 : ℝ) < ny := by linarith
  set hx := ellipse_fill.half_x M rho nx with hhx
  set hy := ellipse_fill.half_y M rho ny with hhy
  set X := A / nx with hXd
  set Y := B / ny / 2 with hYd
  have X_lo : A / 10 ≤ X := by
    rw [hXd, le_div_iff₀ m0]
    have := mul_le_mul_of_nonneg_left mR' A0.le; linarith
  have X_hi : X ≤ A := by
    rw [hXd, div_le_iff₀ m0]
    have := mul_le_mul_of_nonneg_left mR A0.le; linarith
  have Y_lo : B / 10 ≤ Y := by
    have : B / 5 ≤ B / ny := by
      rw [le_div_iff₀ k0]
      have := mul_le_mul_of_nonneg_left kR' B0.le; linarith
    rw [hYd]; linarith
  have Y_hi : Y ≤ B / 2 := by
    have : B / ny ≤ B := by
      rw [div_le_iff₀ k0]
      have := mul_le_mul_of_nonneg_left kR B0.le; linarith
    rw [hYd]; linarith
  have X0 : 0 < X := by linarith
  have Y0 : 0 < Y := by linarith
  obtain ⟨h, hh, e⟩ := Prog.mem_bind.1 mem
  have eout := Prog.mem_pure.1 e
  have rr := ef_radius M (X := X) (Y := Y) hxv.1 hyv.1 (by linarith) (by linarith) Y0 (by linarith)
    (hxv.2.trans (mul_le_mul_of_nonneg_right (by linarith) X0.le))
    hyv.2 hh
  set radius := M.mul_rn h (M.add_rn float64One (lit M (1 / 10 ^ 12))) with hrad
  obtain ⟨rf, rad_lo⟩ := rr
  have rad0 : 0 ≤ radius.val := le_trans (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) rad_lo
  -- the discs of the list
  have mem_out : ∀ d : Disc, d ∈ out ↔ ∃ i j, i < nx ∧ j < ny ∧ ellipse_fill.keep M rho nx ny i j ∧
      d = (ellipse_fill.centre M rho nx ny i j, radius) := by
    intro d
    rw [eout]
    simp only [List.mem_flatMap, List.mem_filterMap, List.mem_range]
    constructor
    · rintro ⟨j, hj, i, hi, e⟩
      split_ifs at e with k
      exact ⟨i, j, hi, hj, k, (Option.some.inj e).symm⟩
    · rintro ⟨i, j, hi, hj, k, rfl⟩
      exact ⟨j, hj, i, hi, if_pos k⟩
  refine ⟨⟨radius, rf, fun d hd => ?_⟩, fun x y y0 inside => ?_⟩
  · obtain ⟨i, j, hi, hj, -, rfl⟩ := (mem_out d).1 hd
    exact ⟨rfl, (cen i j hi hj).1⟩
  obtain ⟨i, j, inx, jny, keep, cfin, dist⟩ :=
    ef_cover M rho_fin rho_lo rho_hi near hnx hny (radius := radius) rad_lo x y y0 inside
  exact ⟨(ellipse_fill.centre M rho nx ny i j, radius), (mem_out _).2 ⟨i, j, inx, jny, keep, rfl⟩,
    ⟨nonNegOrInf_of_fin rf rad0, fun h => Kind.noConfusion h, fun _ => ⟨cfin, dist⟩⟩, rf⟩

/-! ## `class Disc` -/

/-- PyTorch's modulus of a complex number, as the page assumes it (L1: 5u in the normal range, 0 gives 0). That a
number with `0 < |c| < 2^-301` does not give 0 goes beyond L1 for `|c|` of a few `etaMin` (absolute error
`<= 3 * 2^-1074` there); it is an assumption of this page. -/
def torch.cabs (c : ComplexF) : Prog Float64Val := Prog.any fun s =>
  NonNegOrInf s ∧ (ComplexF.IsFin c → ‖ComplexF.val c‖ ≤ (2 : ℝ) ^ (1000 : ℤ) → s.IsFin) ∧
  (s.IsFin → ComplexF.IsFin c ∧ (ComplexF.val c = 0 → s.val = 0) ∧
    ((2 : ℝ) ^ (-301 : ℤ) ≤ ‖ComplexF.val c‖ → |s.val - ‖ComplexF.val c‖| ≤ 51 / 10 * u * ‖ComplexF.val c‖) ∧
    (ComplexF.val c ≠ 0 → ‖ComplexF.val c‖ < (2 : ℝ) ^ (-301 : ℤ) → s.val ≠ 0 ∧ s.val < (2 : ℝ) ^ (-300 : ℤ)))

/-- A complex number of doubles near a number of moderate size. -/
private lemma near_complex (M : ArithModel) {z : ℂ} (hi : ‖z‖ ≤ (2 : ℝ) ^ (999 : ℤ))
    (lo : (2 : ℝ) ^ (-900 : ℤ) ≤ ‖z‖) :
    ∃ w : ComplexF, ComplexF.IsFin w ∧ ‖ComplexF.val w - z‖ ≤ 16 * u * ‖z‖ := by
  have mono : (2 : ℝ) ^ (999 : ℤ) ≤ 2 ^ (1000 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
  have re := flit M (x := z.re) ((Complex.abs_re_le_norm z).trans (hi.trans mono))
  have im := flit M (x := z.im) ((Complex.abs_im_le_norm z).trans (hi.trans mono))
  refine ⟨(lit M z.re, lit M z.im), ⟨re.1, im.1⟩, ?_⟩
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have e1 : (ComplexF.val (lit M z.re, lit M z.im) - z).re = M.rn z.re - z.re := by
    change (lit M z.re).val - z.re = _; rw [re.2]
  have e2 : (ComplexF.val (lit M z.re, lit M z.im) - z).im = M.rn z.im - z.im := by
    change (lit M z.im).val - z.im = _; rw [im.2]
  rw [e1, e2]
  have h1 := abs_rn_sub_le M z.re
  have h2 := abs_rn_sub_le M z.im
  have h3 : u * |z.re| ≤ u * ‖z‖ := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm z) u_nonneg
  have h4 : u * |z.im| ≤ u * ‖z‖ := mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm z) u_nonneg
  have h5 : etaMin ≤ u * (2 : ℝ) ^ (-900 : ℤ) := eta_le (-900) (by norm_num)
  have h6 := mul_le_mul_of_nonneg_left lo u_nonneg
  have h7 : 0 ≤ u * ‖z‖ := mul_nonneg u_nonneg (norm_nonneg _)
  linarith

theorem torch.exists_cabs (c : ComplexF) : ∃ s, s ∈ torch.cabs c := by
  obtain ⟨M⟩ := arith_exists
  have notFin : (ComplexF.IsFin c → ¬‖ComplexF.val c‖ ≤ (2 : ℝ) ^ (1000 : ℤ)) → Float64Val.posInf ∈ torch.cabs c := by
    intro h
    exact ⟨⟨by simp, fun h => h.elim⟩, fun a b => absurd b (h a), fun h => h.elim⟩
  by_cases hc : ComplexF.IsFin c ∧ ‖ComplexF.val c‖ ≤ (2 : ℝ) ^ (1000 : ℤ)
  swap
  · exact ⟨_, notFin fun a b => hc ⟨a, b⟩⟩
  obtain ⟨cf, big⟩ := hc
  obtain ⟨sf, sv⟩ := flit M (x := ‖ComplexF.val c‖) (by rw [abs_of_nonneg (norm_nonneg _)]; exact big)
  have s0 : 0 ≤ (lit M ‖ComplexF.val c‖).val := by rw [sv]; exact rn_nonneg M (norm_nonneg _)
  refine ⟨lit M ‖ComplexF.val c‖, nonNegOrInf_of_fin sf s0, fun _ _ => sf,
    fun _ => ⟨cf, fun h => ?_, fun h => ?_, fun h1 h2 => ?_⟩⟩
  · rw [sv, h, norm_zero, rn_zero]
  · rw [sv]
    have r := rn_rel_err_of_ge M (x := ‖ComplexF.val c‖) (by
      rw [abs_of_nonneg (norm_nonneg _)]
      exact le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1022 : ℤ) ≤ -301)) h)
    rw [abs_of_nonneg (norm_nonneg _)] at r
    exact r.trans (mul_le_mul_of_nonneg_right (by linarith [u_pos]) (norm_nonneg _))
  · have eta : IsFloat64Unbounded etaMin := by
      have h := isFloat64Unbounded_zpow (e := -1074) le_rfl
      simpa [etaMin] using h
    have ge : etaMin ≤ ‖ComplexF.val c‖ := by
      have part : ∀ x : Float64Val, x.IsFin → x.val ≠ 0 → etaMin ≤ |x.val| := by
        intro x hx h0
        obtain ⟨n, hn⟩ := exists_int_mul_etaMin (isFloat64Unbounded_val hx)
        have n0 : n ≠ 0 := by rintro rfl; exact h0 (by simp [hn])
        have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs n0
        rw [hn, abs_mul, abs_of_pos etaMin_pos]
        exact le_mul_of_one_le_left etaMin_pos.le this
      by_cases hr : c.1.val = 0
      · have hi : c.2.val ≠ 0 := fun hi => h1 (Complex.ext hr hi)
        exact (part c.2 cf.2 hi).trans (Complex.abs_im_le_norm (ComplexF.val c))
      · exact (part c.1 cf.1 hr).trans (Complex.abs_re_le_norm (ComplexF.val c))
    have lo : etaMin ≤ M.rn ‖ComplexF.val c‖ := le_rn_of_le M eta ge
    have hi : M.rn ‖ComplexF.val c‖ ≤ (2 : ℝ) ^ (-301 : ℤ) :=
      rn_le_of_le M (isFloat64Unbounded_zpow (by norm_num)) h2.le
    rw [sv]
    exact ⟨(lt_of_lt_of_le etaMin_pos lo).ne', lt_of_le_of_lt hi (zpow_lt_zpow_right₀ one_lt_two (by norm_num))⟩

private lemma pow140 : (2 : ℝ) ^ (-500 : ℤ) ≤ 1 / 10 ^ 140 := by
  have h : (10 : ℝ) ^ 140 ≤ 2 ^ 500 := by
    calc (10 : ℝ) ^ 140 ≤ 10 ^ 141 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ = (10 ^ 3) ^ 47 := by rw [← pow_mul]
      _ ≤ (2 ^ 10) ^ 47 := pow_le_pow_left₀ (by positivity) (by norm_num) _
      _ = 2 ^ 470 := by rw [← pow_mul]
      _ ≤ 2 ^ 500 := pow_le_pow_right₀ one_le_two (by norm_num)
  rw [zpow_neg, one_div]
  exact inv_anti₀ (by positivity) (by exact_mod_cast h)

private lemma floor_big : (2 : ℝ) ^ (-600 : ℤ) ≤ 1 / 10 ^ 140 * (1 - u) := by
  have h1 : (2 : ℝ) ^ (-600 : ℤ) = 2 ^ (-500 : ℤ) * 2 ^ (-100 : ℤ) := by
    rw [← zpow_add₀ two_ne_zero]; norm_num
  have h2 : (2 : ℝ) ^ (-100 : ℤ) ≤ 1 - u := by unfold u; norm_num [zpow_neg]
  rw [h1]
  exact mul_le_mul pow140 h2 (zpow_nonneg zero_le_two _) (by norm_num)

private lemma floor466 : (2 : ℝ) ^ (-466 : ℤ) ≤ 1 / 10 ^ 140 * (1 - u) := by
  have h : (10 : ℝ) ^ 140 * (1001 / 1000) ≤ 2 ^ 466 := by
    have h1 : (10 : ℝ) ^ 59 ≤ 2 ^ 196 := by norm_num
    have h2 : (10 : ℝ) ^ 22 * (1001 / 1000) ≤ 2 ^ 74 := by norm_num
    have h3 := pow_le_pow_left₀ (by positivity) h1 2
    have h4 := mul_le_mul h3 h2 (by positivity) (by positivity)
    have e1 : ((10 : ℝ) ^ 59) ^ 2 * (10 ^ 22 * (1001 / 1000)) = 10 ^ 140 * (1001 / 1000) := by ring
    have e2 : ((2 : ℝ) ^ 196) ^ 2 * 2 ^ 74 = 2 ^ 466 := by rw [← pow_mul, ← pow_add]
    rw [e1, e2] at h4
    exact h4
  have e : (2 : ℝ) ^ (-466 : ℤ) = 1 / 2 ^ 466 := by
    rw [zpow_neg, one_div]; rfl
  have c : (1 : ℝ) ≤ 1001 / 1000 * (1 - u) := by unfold u; norm_num
  rw [e, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc (10 : ℝ) ^ 140 = 10 ^ 140 * 1 := (mul_one _).symm
    _ ≤ 10 ^ 140 * (1001 / 1000 * (1 - u)) := mul_le_mul_of_nonneg_left c (by positivity)
    _ = 10 ^ 140 * (1001 / 1000) * (1 - u) := by ring
    _ ≤ 2 ^ 466 * (1 - u) := mul_le_mul_of_nonneg_right h (by unfold u; norm_num)
    _ = (1 - u) * 2 ^ 466 := by ring

private lemma half_301 : (2 : ℝ) ^ (-301 : ℤ) ≤ 2 ^ (-300 : ℤ) * (1 - 6 * u) := by
  have e : (2 : ℝ) ^ (-301 : ℤ) = 2 ^ (-300 : ℤ) * (1 / 2) := by
    rw [show (-301 : ℤ) = -300 + -1 by norm_num, zpow_add₀ two_ne_zero, zpow_neg_one]; norm_num
  rw [e]
  exact mul_le_mul_of_nonneg_left (by unfold u; norm_num) (zpow_nonneg zero_le_two _)

/-- The event of the monitor `disc`: an entry below `2^-300` that is not 0. -/
noncomputable def disc_event (s : Float64Val) : Bool :=
  open Classical in decide (s.IsFin ∧ s.val ≠ 0 ∧ |s.val| < (2 : ℝ) ^ (-300 : ℤ))

/-- The event of the monitor `disc` called with its second argument: a finite entry above `2^200`. -/
noncomputable def disc_event_div (s : Float64Val) : Bool :=
  open Classical in decide (s.IsFin ∧ (2 : ℝ) ^ (200 : ℤ) < s.val)

/-- What `Disc.__init__` leaves behind when it counts no event: if the radius is finite, the centre is finite, the
radius is not below `10^-140 (1-u)`, and the centre is 0 or not below `2^-300 (1-6u)`. -/
def Made (d : Disc) : Prop :=
  d.2.IsFin → ComplexF.IsFin d.1 ∧ 1 / 10 ^ 140 * (1 - u) ≤ d.2.val ∧
    (ComplexF.val d.1 = 0 ∨ (2 : ℝ) ^ (-300 : ℤ) * (1 - 6 * u) ≤ ‖ComplexF.val d.1‖)

/-! ### `Disc.__init__` -/

/-- `Disc.__init__` (lines 171-175): the disc and whether the monitor counted an event. -/
noncomputable def Disc.__init__ (M : ArithModel) (c : ComplexF) (r : Float64Val) : Prog (Disc × Bool) := do
  let s ← torch.cabs c
  pure ((c, M.add_rn (M.mul_rn (M.add_rn r (M.mul_rn (lit M (4 / 10 ^ 15)) s))
    (M.add_rn float64One (lit M (4 / 10 ^ 15)))) (lit M (1 / 10 ^ 140))), disc_event s)

theorem Disc.__init__.exists_result (M : ArithModel) (c : ComplexF) (r : Float64Val) :
    ∃ p, p ∈ Disc.__init__ M c r :=
  Prog.exists_bind (torch.exists_cabs c) fun _ _ => Prog.exists_pure _

private lemma q15 (M : ArithModel) : (lit M (4 / 10 ^ 15 : ℝ)).IsFin ∧
    3602 / 100 * u ≤ (lit M (4 / 10 ^ 15 : ℝ)).val ∧ (lit M (4 / 10 ^ 15 : ℝ)).val ≤ 37 * u := by
  have h := lit_pm M (x := 4 / 10 ^ 15)
    (le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1000 : ℤ) ≤ -60)) (by norm_num)) (by norm_num)
  exact ⟨h.1, le_trans (by unfold u; norm_num) h.2.1, h.2.2.trans (by unfold u; norm_num)⟩

private lemma floor140 (M : ArithModel) : (lit M (1 / 10 ^ 140 : ℝ)).IsFin ∧
    1 / 10 ^ 140 * (1 - u) ≤ (lit M (1 / 10 ^ 140 : ℝ)).val := by
  have h := lit_pm M (x := 1 / 10 ^ 140)
    (le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1000 : ℤ) ≤ -500)) pow140)
    (by norm_num)
  exact ⟨h.1, le_of_eq_of_le (mul_comm _ _) h.2.1⟩

/-- **`Disc.__init__`** (lines 171-175), no event counted. The page's three bullets, and `Made`, which the other
functions of the class use. `r >= 0` or not a number: the caller. -/
theorem Disc.__init__.contract (M : ArithModel) {c : ComplexF} {r : Float64Val} (r_nn : NonNegOrInf r) {d : Disc}
    (mem : (d, false) ∈ Disc.__init__ M c r) :
    d.1 = c ∧ NonNegOrInf d.2 ∧
    (d.2.IsFin → ComplexF.IsFin c ∧ r.IsFin ∧
      (ComplexF.val c = 0 ∨ (2 : ℝ) ^ (-300 : ℤ) * (1 - 6 * u) ≤ ‖ComplexF.val c‖)) ∧
    (d.2.IsFin → r.val * (1 + 32 * u) + 35 * u * ‖ComplexF.val c‖ ≤ d.2.val ∧ 1 / 10 ^ 140 * (1 - u) ≤ d.2.val) ∧
    (∀ c0 z : ℂ, (d.2.IsFin → ‖ComplexF.val c - c0‖ ≤ 20 * u * ‖ComplexF.val c‖ + 2 ^ (-1000 : ℤ)) →
      (d.2.IsFin → ‖z - c0‖ ≤ r.val * (1 + 30 * u)) → MidRad.Reserve d z) ∧
    Made d := by
  have hu0 := u_pos
  have hu := u_small
  obtain ⟨s, ⟨s_nn, -, s_spec⟩, e⟩ := Prog.mem_bind.1 mem
  have e' := Prod.ext_iff.1 (Prog.mem_pure.1 e)
  obtain ⟨ed, ev⟩ := e'
  replace ed : d = _ := ed
  have quiet : ¬(s.IsFin ∧ s.val ≠ 0 ∧ |s.val| < (2 : ℝ) ^ (-300 : ℤ)) := by
    have h : disc_event s = false := ev.symm
    simp only [disc_event, decide_eq_false_iff_not] at h
    exact h
  obtain ⟨qf, q_lo, q_hi⟩ := q15 M
  obtain ⟨Ff, F_lo⟩ := floor140 M
  set q := lit M (4 / 10 ^ 15 : ℝ) with hq
  set F := lit M (1 / 10 ^ 140 : ℝ) with hF
  have q0 : 0 ≤ q.val := le_trans (by positivity) q_lo
  have F_big : (2 : ℝ) ^ (-600 : ℤ) ≤ F.val := by
    exact floor_big.trans F_lo
  have F0 : 0 < F.val := lt_of_lt_of_le (zpow_pos two_pos _) F_big
  have one : float64One.IsFin := trivial
  have dnn : NonNegOrInf d.2 := by
    rw [ed]
    exact nonNegOrInf_add_rn M (nonNegOrInf_mul_rn M (nonNegOrInf_add_rn M r_nn (nonNegOrInf_mul_rn M
      (nonNegOrInf_of_fin qf q0) s_nn)) (nonNegOrInf_add_rn M nonNegOrInf_one (nonNegOrInf_of_fin qf q0)))
      (nonNegOrInf_of_fin Ff F0.le)
  have d1 : d.1 = c := by rw [ed]
  have main : d.2.IsFin → ComplexF.IsFin c ∧ r.IsFin ∧
      (ComplexF.val c = 0 ∨ (2 : ℝ) ^ (-300 : ℤ) * (1 - 6 * u) ≤ ‖ComplexF.val c‖) ∧
      r.val * (1 + 32 * u) + 36 * u * ‖ComplexF.val c‖ + F.val / 4 ≤ d.2.val ∧
      1 / 10 ^ 140 * (1 - u) ≤ d.2.val := by
    intro fin
    have ed2 : d.2 = M.add_rn (M.mul_rn (M.add_rn r (M.mul_rn q s)) (M.add_rn float64One q)) F := by rw [ed]
    rw [ed2] at fin ⊢
    set t := M.mul_rn q s with ht
    set w := M.add_rn r t with hw
    set k := M.add_rn float64One q with hk
    set m := M.mul_rn w k with hm
    have mF := add_rn_isFin_args M fin
    have wk := mul_rn_isFin_args M mF.1
    have rt := add_rn_isFin_args M wk.1
    have qs := mul_rn_isFin_args M rt.2
    have tv : t.val = M.rn (q.val * s.val) := mul_rn_val M rt.2
    have wv : w.val = M.rn (r.val + t.val) := add_rn_val M wk.1
    have kv : k.val = M.rn (1 + q.val) := by
      have := add_rn_val M wk.2
      rwa [val_float64One] at this
    have mv : m.val = M.rn (w.val * k.val) := mul_rn_val M mF.1
    have dv := add_rn_val M fin
    have r0 : 0 ≤ r.val := r_nn.2 rt.1
    have s0 : 0 ≤ s.val := s_nn.2 qs.2
    obtain ⟨cf, c0, crel, csmall⟩ := s_spec qs.2
    have size : ComplexF.val c = 0 ∨ ((2 : ℝ) ^ (-301 : ℤ) ≤ ‖ComplexF.val c‖ ∧ (2 : ℝ) ^ (-300 : ℤ) ≤ s.val) := by
      by_cases h0 : ComplexF.val c = 0
      · exact Or.inl h0
      right
      have big : (2 : ℝ) ^ (-301 : ℤ) ≤ ‖ComplexF.val c‖ := by
        by_contra h
        obtain ⟨a, b⟩ := csmall h0 (lt_of_not_ge h)
        exact quiet ⟨qs.2, a, by rwa [abs_of_nonneg s0]⟩
      refine ⟨big, ?_⟩
      have rel := abs_le.1 (crel big)
      have n0 : 0 < ‖ComplexF.val c‖ := norm_pos_iff.2 h0
      have : 0 < s.val := by
        have := mul_le_mul_of_nonneg_right (show 51 / 10 * u ≤ 1 / 2 by linarith) n0.le
        linarith [rel.1]
      refine le_of_not_gt fun h => quiet ⟨qs.2, this.ne', by rwa [abs_of_nonneg s0]⟩
    have n0 : 0 ≤ ‖ComplexF.val c‖ := norm_nonneg _
    have low : ComplexF.val c = 0 ∨ (2 : ℝ) ^ (-300 : ℤ) * (1 - 6 * u) ≤ ‖ComplexF.val c‖ := by
      rcases size with h | ⟨big, sbig⟩
      · exact Or.inl h
      right
      have rel := (abs_le.1 (crel big)).2
      have h1 : (2 : ℝ) ^ (-300 : ℤ) ≤ ‖ComplexF.val c‖ * (1 + 51 / 10 * u) := by linarith
      have h2 : (1 + 51 / 10 * u) * (1 - 6 * u) ≤ 1 := by
        have e : (1 + 51 / 10 * u) * (1 - 6 * u) = 1 - 9 / 10 * u - 306 / 10 * u ^ 2 := by ring
        have := sq_nonneg u
        linarith
      have h3 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 1 - 6 * u by linarith)
      refine h3.trans ?_
      rw [mul_assoc]
      exact mul_le_of_le_one_right n0 h2
    have t0 : 0 ≤ t.val := by rw [tv]; exact rn_nonneg M (mul_nonneg q0 s0)
    have t_lo : 36 * u * ‖ComplexF.val c‖ ≤ t.val := by
      rcases size with h | ⟨big, sbig⟩
      · rw [h, norm_zero, mul_zero]; exact t0
      have rel := (abs_le.1 (crel big)).1
      have q_big : (2 : ℝ) ^ (-100 : ℤ) ≤ q.val := by
        refine le_trans ?_ q_lo
        unfold u; norm_num [zpow_neg]
      have qs_big : (2 : ℝ) ^ (-1022 : ℤ) ≤ q.val * s.val := by
        have h1 := mul_le_mul q_big sbig (zpow_nonneg zero_le_two _) q0
        rw [← zpow_add₀ two_ne_zero] at h1
        exact le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num)) h1
      have h1 := (rn_pm M qs_big).1
      rw [← tv] at h1
      refine le_trans ?_ h1
      have s_lo : (1 - 51 / 10 * u) * ‖ComplexF.val c‖ ≤ s.val := by linarith
      have c1 : 0 ≤ 1 - 51 / 10 * u := by linarith
      have h2 : 3602 / 100 * u * ((1 - 51 / 10 * u) * ‖ComplexF.val c‖) ≤ q.val * s.val :=
        mul_le_mul q_lo s_lo (mul_nonneg c1 n0) q0
      have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 1 - u by linarith)
      refine le_trans ?_ h3
      have e : (1 - u) * (3602 / 100 * u * ((1 - 51 / 10 * u) * ‖ComplexF.val c‖))
          = ((1 - u) * (1 - 51 / 10 * u) * (3602 / 100)) * (u * ‖ComplexF.val c‖) := by ring
      rw [e, show 36 * u * ‖ComplexF.val c‖ = 36 * (u * ‖ComplexF.val c‖) by ring]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hu0.le n0)
      unfold u; norm_num
    have rt0 : 0 ≤ r.val + t.val := add_nonneg r0 t0
    have w_lo : (1 - u) * (r.val + t.val) ≤ w.val := by
      have h := rn_add_err M (a := r.val) (b := t.val) (isFloat64Unbounded_val rt.1)
        (isFloat64Unbounded_val rt.2)
      rw [← wv, abs_of_nonneg rt0, abs_le] at h
      linarith [h.1]
    have w0 : 0 ≤ w.val := le_trans (mul_nonneg (by linarith) rt0) w_lo
    have k_lo : 1 + 3501 / 100 * u ≤ k.val := by
      have h := (rn_pm M (x := 1 + q.val) (le_trans (zpow_le_one_of_nonpos₀ one_le_two (by norm_num))
        (by linarith))).1
      rw [← kv] at h
      refine le_trans ?_ h
      have h2 := mul_le_mul_of_nonneg_left (show 1 + 3602 / 100 * u ≤ 1 + q.val by linarith)
        (show (0 : ℝ) ≤ 1 - u by linarith)
      refine le_trans ?_ h2
      unfold u; norm_num
    have k0 : 0 ≤ k.val := le_trans (by positivity) k_lo
    have wk0 : 0 ≤ w.val * k.val := mul_nonneg w0 k0
    have m_lo : (1 - u) * (w.val * k.val) - etaMin / 2 ≤ m.val := by
      have h := (abs_le.1 (abs_rn_sub_le_of_nonneg M wk0)).1
      rw [← mv] at h
      linarith
    have m0 : 0 ≤ m.val := by rw [mv]; exact rn_nonneg M wk0
    have d_ge_F : F.val ≤ (M.add_rn m F).val := by
      rw [dv]
      exact le_rn_of_le M (isFloat64Unbounded_val Ff) (le_add_of_nonneg_left m0)
    have d_lo : (1 - u) * (m.val + F.val) ≤ (M.add_rn m F).val := by
      have h := rn_add_err M (a := m.val) (b := F.val) (isFloat64Unbounded_val mF.1) (isFloat64Unbounded_val Ff)
      rw [← dv, abs_of_nonneg (add_nonneg m0 F0.le), abs_le] at h
      linarith [h.1]
    have d_ge : (1 - u) ^ 3 * k.val * (r.val + t.val) + F.val / 4 ≤ (M.add_rn m F).val := by
      have eta : etaMin ≤ F.val :=
        le_trans (by unfold etaMin; exact zpow_le_zpow_right₀ one_le_two (by norm_num)) F_big
      have η0 : 0 ≤ etaMin := etaMin_pos.le
      have h1 : (1 - u) * ((1 - u) * (w.val * k.val)) + F.val / 4 ≤ (1 - u) * (m.val + F.val) := by
        have h2 := mul_le_mul_of_nonneg_left (show (1 - u) * (w.val * k.val) + F.val / 2 ≤ m.val + F.val by
          linarith) (show (0 : ℝ) ≤ 1 - u by linarith)
        have h3 : F.val / 4 ≤ (1 - u) * (F.val / 2) := by
          have := mul_le_mul_of_nonneg_right (show 1 / 2 ≤ 1 - u by linarith)
            (show 0 ≤ F.val / 2 by linarith)
          linarith
        have h4 : (1 - u) * ((1 - u) * (w.val * k.val) + F.val / 2)
            = (1 - u) * ((1 - u) * (w.val * k.val)) + (1 - u) * (F.val / 2) := by ring
        linarith
      have h5 : (1 - u) ^ 3 * k.val * (r.val + t.val) ≤ (1 - u) * ((1 - u) * (w.val * k.val)) := by
        have h6 := mul_le_mul_of_nonneg_right w_lo k0
        have h7 := mul_le_mul_of_nonneg_left h6 (sq_nonneg (1 - u))
        have e1 : (1 - u) ^ 3 * k.val * (r.val + t.val) = (1 - u) ^ 2 * ((1 - u) * (r.val + t.val) * k.val) := by
          ring
        have e2 : (1 - u) * ((1 - u) * (w.val * k.val)) = (1 - u) ^ 2 * (w.val * k.val) := by ring
        rw [e1, e2]; exact h7
      linarith
    have K : 1 + 32 * u ≤ (1 - u) ^ 3 * k.val := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left k_lo (pow_nonneg (by linarith) 3))
      unfold u; norm_num
    refine ⟨cf, rt.1, low, ?_, le_trans (le_of_eq_of_le (by ring) F_lo) d_ge_F⟩
    have h1 := mul_le_mul_of_nonneg_right K rt0
    have h2 : t.val ≤ (1 + 32 * u) * t.val := le_mul_of_one_le_left t0 (by linarith)
    have e : (1 + 32 * u) * (r.val + t.val) = r.val * (1 + 32 * u) + (1 + 32 * u) * t.val := by ring
    linarith
  have reserve : ∀ c0 z : ℂ, (d.2.IsFin → ‖ComplexF.val c - c0‖ ≤ 20 * u * ‖ComplexF.val c‖ + 2 ^ (-1000 : ℤ)) →
      (d.2.IsFin → ‖z - c0‖ ≤ r.val * (1 + 30 * u)) → MidRad.Reserve d z := by
    intro c0 z hc hz
    refine ⟨dnn, fun h => Kind.noConfusion h, fun fin => ?_⟩
    obtain ⟨cf, rf, -, dlo, -⟩ := main fin
    rw [d1]
    refine ⟨cf, ?_⟩
    change ‖z - ComplexF.val c‖ ≤ d.2.val - 10 * u * ‖ComplexF.val c‖
    have r0 := r_nn.2 rf
    have h1 := norm_sub_le_norm_sub_add_norm_sub z c0 (ComplexF.val c)
    rw [norm_sub_rev c0] at h1
    have h2 := hc fin
    have h3 := hz fin
    have n0 : 0 ≤ u * ‖ComplexF.val c‖ := mul_nonneg hu0.le (norm_nonneg _)
    have ur : 0 ≤ u * r.val := mul_nonneg hu0.le r0
    have tiny : (2 : ℝ) ^ (-1000 : ℤ) ≤ F.val / 4 := by
      have h4 : (2 : ℝ) ^ (-1000 : ℤ) ≤ 2 ^ (-600 : ℤ) / 4 := by
        have e2 : (2 : ℝ) ^ (-2 : ℤ) = 1 / 4 := by norm_num [zpow_neg]
        have e : (2 : ℝ) ^ (-602 : ℤ) = 2 ^ (-600 : ℤ) / 4 := by
          rw [show (-602 : ℤ) = -600 + -2 by norm_num, zpow_add₀ two_ne_zero, e2]; ring
        rw [← e]; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
      linarith
    linarith
  refine ⟨d1, dnn, fun fin => ⟨(main fin).1, (main fin).2.1, (main fin).2.2.1⟩, fun fin => ?_, reserve, fun fin => ?_⟩
  · obtain ⟨-, -, -, a, b⟩ := main fin
    have n0 : 0 ≤ u * ‖ComplexF.val c‖ := mul_nonneg hu0.le (norm_nonneg _)
    exact ⟨by linarith, b⟩
  · obtain ⟨cf, -, low, -, b⟩ := main fin
    rw [d1]; exact ⟨cf, b, low⟩

/-- A made disc with finite radius: the held modulus of its centre, if finite. -/
private lemma made_modulus {d : Disc} (made : Made d) (fin : d.2.IsFin) {s : Float64Val}
    (hs : s ∈ torch.cabs d.1) (sf : s.IsFin) :
    (1 - 51 / 10 * u) * ‖ComplexF.val d.1‖ ≤ s.val ∧ s.val ≤ (1 + 51 / 10 * u) * ‖ComplexF.val d.1‖ := by
  obtain ⟨-, -, low⟩ := made fin
  obtain ⟨-, -, spec⟩ := hs
  obtain ⟨-, zero, rel, -⟩ := spec sf
  rcases low with h | h
  · rw [zero h, h, norm_zero, mul_zero, mul_zero]; exact ⟨le_rfl, le_rfl⟩
  have big : (2 : ℝ) ^ (-301 : ℤ) ≤ ‖ComplexF.val d.1‖ := by
    refine le_trans ?_ h
    have e : (2 : ℝ) ^ (-301 : ℤ) = 2 ^ (-300 : ℤ) * (1 / 2) := by
      rw [show (-301 : ℤ) = -300 + -1 by norm_num, zpow_add₀ two_ne_zero, zpow_neg_one]; norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_left (by unfold u; norm_num) (zpow_nonneg zero_le_two _)
  have := abs_le.1 (rel big)
  constructor <;> linarith [this.1, this.2]

/-! ### `Disc.upper` -/

/-- `Disc.upper` (lines 213-215). -/
noncomputable def Disc.upper (M : ArithModel) (d : Disc) : Prog Float64Val := do
  let s ← torch.cabs d.1
  pure (M.mul_rn (M.add_rn s d.2) (M.add_rn float64One (lit M (1 / 10 ^ 14))))

theorem Disc.upper.exists_result (M : ArithModel) (d : Disc) : ∃ q, q ∈ Disc.upper M d :=
  Prog.exists_bind (torch.exists_cabs _) fun _ _ => Prog.exists_pure _

private lemma c14 (M : ArithModel) : (lit M (1 / 10 ^ 14 : ℝ)).IsFin ∧
    (1 - u) * (1 / 10 ^ 14) ≤ (lit M (1 / 10 ^ 14 : ℝ)).val ∧ (lit M (1 / 10 ^ 14 : ℝ)).val ≤ 1 / 10 ^ 13 := by
  have h := lit_pm M (x := 1 / 10 ^ 14)
    (le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1000 : ℤ) ≤ -60)) (by norm_num)) (by norm_num)
  exact ⟨h.1, h.2.1, h.2.2.trans (by unfold u; norm_num)⟩

/-- **`Disc.upper`** (lines 213-215). The disc was made by `Disc.__init__` (`Made`, its contract) and encloses `x`.
The result is not negative; if it is finite, centre and radius are finite and it is at least `|x|`. -/
theorem Disc.upper.contract (M : ArithModel) {d : Disc} {x : ℂ} (made : Made d) (enc : MidRad.Encloses d x)
    {q : Float64Val} (mem : q ∈ Disc.upper M d) :
    NonNegOrInf q ∧ (q.IsFin → d.2.IsFin ∧ ComplexF.IsFin d.1 ∧ ‖x‖ ≤ q.val) := by
  have hu0 := u_pos
  have hu := u_small
  obtain ⟨s, hs, e⟩ := Prog.mem_bind.1 mem
  have eq := Prog.mem_pure.1 e
  obtain ⟨kf, k_lo, k_hi⟩ := c14 M
  set k0 := lit M (1 / 10 ^ 14 : ℝ) with hk0
  have k00 : 0 ≤ k0.val := le_trans (mul_nonneg (by linarith) (by norm_num)) k_lo
  have one : float64One.IsFin := trivial
  have nn : NonNegOrInf q := by
    rw [eq]
    exact nonNegOrInf_mul_rn M (nonNegOrInf_add_rn M hs.1 enc.1)
      (nonNegOrInf_add_rn M nonNegOrInf_one (nonNegOrInf_of_fin kf k00))
  refine ⟨nn, fun fin => ?_⟩
  rw [eq] at fin ⊢
  set w := M.add_rn s d.2 with hw
  set k := M.add_rn float64One k0 with hk
  have wk := mul_rn_isFin_args M fin
  have sr := add_rn_isFin_args M wk.1
  obtain ⟨cf, rlo, -⟩ := made sr.2
  have xc : ‖x - ComplexF.val d.1‖ ≤ d.2.val := (enc.2.2 sr.2).2
  obtain ⟨s_lo, -⟩ := made_modulus made sr.2 hs sr.1
  refine ⟨sr.2, cf, ?_⟩
  set n := ‖ComplexF.val d.1‖ with hn
  have n0 : 0 ≤ n := norm_nonneg _
  have r0 : 0 ≤ d.2.val := enc.1.2 sr.2
  have s0 : 0 ≤ s.val := hs.1.2 sr.1
  have r_big : (2 : ℝ) ^ (-600 : ℤ) ≤ d.2.val := by
    exact floor_big.trans rlo
  have wv : w.val = M.rn (s.val + d.2.val) := add_rn_val M wk.1
  have w_lo : (1 - u) * (s.val + d.2.val) ≤ w.val := by
    have h := rn_add_err M (a := s.val) (b := d.2.val) (isFloat64Unbounded_val sr.1) (isFloat64Unbounded_val sr.2)
    rw [← wv, abs_of_nonneg (add_nonneg s0 r0), abs_le] at h
    linarith [h.1]
  have kv : k.val = M.rn (1 + k0.val) := by
    have := add_rn_val M wk.2
    rwa [val_float64One] at this
  have k_lo' : (1 - u) * (1 + (1 - u) * (1 / 10 ^ 14)) ≤ k.val := by
    have h := (rn_pm M (x := 1 + k0.val) (le_trans (zpow_le_one_of_nonpos₀ one_le_two (by norm_num))
      (by linarith))).1
    rw [← kv] at h
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) h
  have k1 : 1 ≤ k.val := by
    refine le_trans ?_ k_lo'
    unfold u; norm_num
  have w_big : (2 : ℝ) ^ (-601 : ℤ) ≤ w.val := by
    refine le_trans ?_ w_lo
    have h1 := mul_le_mul (show (1 : ℝ) / 2 ≤ 1 - u by linarith)
      (show (2 : ℝ) ^ (-600 : ℤ) ≤ s.val + d.2.val by linarith) (zpow_nonneg zero_le_two _) (by linarith)
    refine le_trans ?_ h1
    rw [show (-601 : ℤ) = -1 + -600 by norm_num, zpow_add₀ two_ne_zero]
    norm_num
  have w0 : 0 ≤ w.val := le_trans (zpow_nonneg zero_le_two _) w_big
  have wk_big : (2 : ℝ) ^ (-1022 : ℤ) ≤ w.val * k.val := by
    refine le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1022 : ℤ) ≤ -601)) (w_big.trans ?_)
    exact le_mul_of_one_le_right w0 k1
  have qv := mul_rn_val M fin
  have q_lo := (rn_pm M wk_big).1
  rw [← qv] at q_lo
  have xn : ‖x‖ ≤ n + d.2.val := by
    have := norm_le_norm_add_norm_sub' x (ComplexF.val d.1)
    linarith
  refine xn.trans (le_trans ?_ q_lo)
  have h1 : (1 - 51 / 10 * u) * (n + d.2.val) ≤ s.val + d.2.val := by
    have : 0 ≤ 51 / 10 * u * d.2.val := mul_nonneg (by linarith) r0
    linarith
  have c1 : 0 ≤ 1 - 51 / 10 * u := by linarith
  have h2 : (1 - u) * ((1 - 51 / 10 * u) * (n + d.2.val)) ≤ w.val :=
    (mul_le_mul_of_nonneg_left h1 (by linarith)).trans w_lo
  have h3 : (1 - u) * ((1 - 51 / 10 * u) * (n + d.2.val)) * ((1 - u) * (1 + (1 - u) * (1 / 10 ^ 14)))
      ≤ w.val * k.val :=
    mul_le_mul h2 k_lo' (mul_nonneg (by linarith) (add_nonneg zero_le_one
      (mul_nonneg (by linarith) (by norm_num)))) w0
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 1 - u by linarith))
  have e : (1 - u) * ((1 - u) * ((1 - 51 / 10 * u) * (n + d.2.val)) * ((1 - u) * (1 + (1 - u) * (1 / 10 ^ 14))))
      = ((1 - u) ^ 3 * (1 - 51 / 10 * u) * (1 + (1 - u) * (1 / 10 ^ 14))) * (n + d.2.val) := by ring
  rw [e]
  refine le_mul_of_one_le_left (add_nonneg n0 r0) ?_
  unfold u; norm_num

/-! ### `Disc.ellipse` -/

/-- `Disc.ellipse` (lines 217-220). `centre - 1` and `centre + 1` change the real part only. -/
noncomputable def Disc.ellipse (M : ArithModel) (d : Disc) : Prog Float64Val := do
  let s1 ← torch.cabs (M.sub_rn d.1.1 float64One, d.1.2)
  let s2 ← torch.cabs (M.add_rn d.1.1 float64One, d.1.2)
  let S := M.mul_rn (M.add_rn (M.div_rn (M.add_rn s1 s2) float64Two) d.2)
    (M.add_rn float64One (lit M (1 / 10 ^ 14)))
  pure (M.add_rn S (M.sqrt_rn (clampMin0 (M.sub_rn (M.mul_rn S S) float64One))))

theorem Disc.ellipse.exists_result (M : ArithModel) (d : Disc) : ∃ q, q ∈ Disc.ellipse M d :=
  Prog.exists_bind (torch.exists_cabs _) fun _ _ => Prog.exists_bind (torch.exists_cabs _) fun _ _ =>
    Prog.exists_pure _

private lemma sqrt_rn_nni (M : ArithModel) (x : Float64Val) : NonNegOrInf (M.sqrt_rn x) := by
  rw [M.sqrt_rn_eq]
  cases x with
  | finite v hv =>
    change NonNegOrInf (if 0 ≤ v then roundRNVal M.rn M.rn_mem (Real.sqrt v) else .nan)
    split_ifs with h
    · have h0 : 0 ≤ M.rn (Real.sqrt v) := rn_nonneg M (Real.sqrt_nonneg _)
      unfold roundRNVal
      split_ifs with a b
      · exact nonNegOrInf_of_fin trivial h0
      · exact ⟨by simp, fun h => h.elim⟩
      · exfalso
        have : 0 ≤ omegaMax := omegaMax_nonneg
        exact a (by rw [abs_of_nonneg h0]; exact (rn_nonpos M (le_of_not_gt b)).trans omegaMax_nonneg)
    · exact ⟨by simp, fun h => h.elim⟩
  | posInf => exact ⟨by simp, fun h => h.elim⟩
  | negInf => exact ⟨by simp, fun h => h.elim⟩
  | nan => exact ⟨by simp, fun h => h.elim⟩

/-- `p - 1` of a number `p >= 0` is not `-∞`. -/
private lemma sub_one_ne_negInf (M : ArithModel) {p : Float64Val} (hp : NonNegOrInf p) :
    M.sub_rn p float64One ≠ .negInf := by
  cases p with
  | finite v hv =>
    have v0 : 0 ≤ v := hp.2 trivial
    have pf : (Float64Val.finite v hv).IsFin := trivial
    have one : float64One.IsFin := trivial
    have hv' : |v| ≤ omegaMax := hv.2
    have om : (1 : ℝ) ≤ omegaMax := by
      have := two_zpow_le_omegaMax (e := 0) (by norm_num)
      simpa using this
    have h : |v - 1| ≤ omegaMax := by
      rw [abs_of_nonneg v0] at hv'
      rw [abs_le]; constructor <;> linarith
    have fin : (M.sub_rn (.finite v hv) float64One).IsFin := by
      rw [sub_rn_isFin_iff]
      exact ⟨pf, one, abs_rn_le_omegaMax M h⟩
    intro e; rw [e] at fin; exact fin
  | posInf =>
    rw [M.sub_rn_eq]
    simp [ieeeAdd, Float64Val.neg, float64One]
  | negInf => exact absurd rfl hp.1
  | nan =>
    rw [M.sub_rn_eq]
    simp [ieeeAdd]

/-- **`Disc.ellipse`** (lines 217-220). `E(x) = s + √(s² - 1)` with `s = (|x-1| + |x+1|)/2`. The disc was made by
`Disc.__init__` and encloses `x`. The result is not negative; if it is finite, centre and radius are finite, and it is
at least `E(x)` and at least 1. -/
theorem Disc.ellipse.contract (M : ArithModel) {d : Disc} {x : ℂ} (made : Made d) (enc : MidRad.Encloses d x)
    {q : Float64Val} (mem : q ∈ Disc.ellipse M d) :
    NonNegOrInf q ∧ (q.IsFin → d.2.IsFin ∧ ComplexF.IsFin d.1 ∧
      (‖x - 1‖ + ‖x + 1‖) / 2 + Real.sqrt (((‖x - 1‖ + ‖x + 1‖) / 2) ^ 2 - 1) ≤ q.val ∧ 1 ≤ q.val) := by
  have hu0 := u_pos
  have hu := u_small
  obtain ⟨s1, hs1, e1⟩ := Prog.mem_bind.1 mem
  obtain ⟨s2, hs2, e2⟩ := Prog.mem_bind.1 e1
  have eq := Prog.mem_pure.1 e2
  obtain ⟨kf, k_lo, k_hi⟩ := c14 M
  set k0 := lit M (1 / 10 ^ 14 : ℝ) with hk0
  have k00 : 0 ≤ k0.val := le_trans (mul_nonneg (by linarith) (by norm_num)) k_lo
  have one : float64One.IsFin := trivial
  have two : float64Two.IsFin := trivial
  set t := M.add_rn s1 s2 with ht
  set h := M.div_rn t float64Two with hh
  set a := M.add_rn h d.2 with ha
  set k := M.add_rn float64One k0 with hk
  set S := M.mul_rn a k with hS
  set P := M.mul_rn S S with hP
  set D := M.sub_rn P float64One with hD
  set Q := M.sqrt_rn (clampMin0 D) with hQ
  have Snn : NonNegOrInf S := by
    have tnn : NonNegOrInf t := nonNegOrInf_add_rn M hs1.1 hs2.1
    have hnn : NonNegOrInf h := by
      rw [hh]
      have two0 : NonNegOrInf float64Two := nonNegOrInf_of_fin trivial (by rw [val_float64Two]; norm_num)
      cases t' : t with
      | finite v hv =>
        have v0 : 0 ≤ v := by have := tnn.2 (by rw [t']; trivial); rwa [t'] at this
        have q0 : 0 ≤ M.rn (v / 2) := rn_nonneg M (by positivity)
        rw [show float64Two = Float64Val.finite 2 (isFloat64_int (by norm_num)) from
          eq_of_isFin_val trivial trivial val_float64Two]
        rw [M.div_rn_fin _ _ _ _ two_ne_zero]
        unfold roundRNVal
        split_ifs with a b
        · exact nonNegOrInf_of_fin trivial q0
        · exact ⟨by simp, fun h => h.elim⟩
        · exfalso
          have : 0 ≤ omegaMax := omegaMax_nonneg
          exact a (by rw [abs_of_nonneg q0]; exact (rn_nonpos M (le_of_not_gt b)).trans omegaMax_nonneg)
      | posInf =>
        rw [show float64Two = Float64Val.finite 2 (isFloat64_int (by norm_num)) from
          eq_of_isFin_val trivial trivial val_float64Two, M.div_rn_posInf_fin_ne _ _ two_ne_zero, if_pos two_pos]
        exact ⟨by simp, fun h => h.elim⟩
      | negInf => exact absurd t' tnn.1
      | nan => rw [M.div_rn_nan_left]; exact ⟨by simp, fun h => h.elim⟩
    exact nonNegOrInf_mul_rn M (nonNegOrInf_add_rn M hnn enc.1)
      (nonNegOrInf_add_rn M nonNegOrInf_one (nonNegOrInf_of_fin kf k00))
  have nn : NonNegOrInf q := by rw [eq]; exact nonNegOrInf_add_rn M Snn (sqrt_rn_nni M _)
  refine ⟨nn, fun fin => ?_⟩
  rw [eq] at fin ⊢
  have SQ := add_rn_isFin_args M fin
  have clf := (sqrt_rn_isFin_args M SQ.2)
  have Pnn : NonNegOrInf P := nonNegOrInf_mul_rn M Snn Snn
  have Df : D.IsFin := by
    have h1 := clf.1
    unfold clampMin0 at h1
    split_ifs at h1 with c
    · cases D' : D with
      | finite v hv => trivial
      | negInf => exact absurd D' (sub_one_ne_negInf M Pnn)
      | posInf => rw [D'] at c; exact c.elim
      | nan => rw [D'] at c; exact c.elim
    · exact h1
  have Pf := (sub_rn_isFin_args M Df).1
  have ak := mul_rn_isFin_args M SQ.1
  have hr := add_rn_isFin_args M ak.1
  have tf : t.IsFin := div_rn_isFin_left M hr.1
  have ss := add_rn_isFin_args M tf
  obtain ⟨cf, -, -⟩ := made hr.2
  have xc : ‖x - ComplexF.val d.1‖ ≤ d.2.val := (enc.2.2 hr.2).2
  have r0 : 0 ≤ d.2.val := enc.1.2 hr.2
  -- the two moduli
  have mod : ∀ (w : ComplexF) (s : Float64Val) (z : ℂ), s ∈ torch.cabs w → s.IsFin → ‖ComplexF.val w - z‖ ≤ u * ‖z‖ →
      (1 - 7 * u) * ‖z‖ - (2 : ℝ) ^ (-300 : ℤ) ≤ s.val := by
    intro w s z hs sf near
    obtain ⟨-, zero, rel, -⟩ := hs.2.2 sf
    have s0 : 0 ≤ s.val := hs.1.2 sf
    have z0 : 0 ≤ ‖z‖ := norm_nonneg _
    have w_lo : (1 - u) * ‖z‖ ≤ ‖ComplexF.val w‖ := by
      have := norm_le_norm_add_norm_sub' z (ComplexF.val w)
      rw [norm_sub_rev] at this
      linarith
    have key : (1 - 51 / 10 * u) * ‖ComplexF.val w‖ - (2 : ℝ) ^ (-300 : ℤ) ≤ s.val := by
      rcases le_or_gt ((2 : ℝ) ^ (-301 : ℤ)) ‖ComplexF.val w‖ with h | h
      · have h1 := (abs_le.1 (rel h)).1
        have h2 : (0 : ℝ) ≤ 2 ^ (-300 : ℤ) := zpow_nonneg zero_le_two _
        linarith
      · have h1 : (2 : ℝ) ^ (-301 : ℤ) ≤ 2 ^ (-300 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
        have h2 := mul_le_of_le_one_left (norm_nonneg (ComplexF.val w))
          (show 1 - 51 / 10 * u ≤ 1 by linarith)
        linarith
    refine le_trans (sub_le_sub_right ?_ _) key
    have h1 := mul_le_mul_of_nonneg_left w_lo (show (0 : ℝ) ≤ 1 - 51 / 10 * u by linarith)
    refine le_trans ?_ h1
    have e : (1 - 51 / 10 * u) * ((1 - u) * ‖z‖) = ((1 - 51 / 10 * u) * (1 - u)) * ‖z‖ := by ring
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ z0
    unfold u; norm_num
  have cfin : ComplexF.IsFin d.1 := cf
  have shift : ∀ (op : Float64Val) (δ : ℝ), op.IsFin → op.val = M.rn (d.1.1.val + δ) → |δ| = 1 →
      IsFloat64Unbounded δ → ‖ComplexF.val (op, d.1.2) - (ComplexF.val d.1 + (δ : ℂ))‖
        ≤ u * ‖ComplexF.val d.1 + (δ : ℂ)‖ := by
    intro op δ _ hv _ hδ
    have e : ComplexF.val (op, d.1.2) - (ComplexF.val d.1 + (δ : ℂ)) = ((op.val - (d.1.1.val + δ) : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [ComplexF.val]
    rw [e, Complex.norm_real, Real.norm_eq_abs, hv]
    have h1 := rn_add_err M (a := d.1.1.val) (b := δ) (isFloat64Unbounded_val cfin.1) hδ
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hu0.le)
    have h2 : (ComplexF.val d.1 + (δ : ℂ)).re = d.1.1.val + δ := by simp [ComplexF.val]
    rw [← h2]; exact Complex.abs_re_le_norm _
  set c := ComplexF.val d.1 with hc
  have sf1 : (M.sub_rn d.1.1 float64One).IsFin := by
    have h1 := (hs1.2.2 ss.1).1.1
    exact h1
  have af1 : (M.add_rn d.1.1 float64One).IsFin := (hs2.2.2 ss.2).1.1
  have n1 := shift (M.sub_rn d.1.1 float64One) (-1) sf1
    (by rw [sub_rn_val M sf1, val_float64One, sub_eq_add_neg]) (by norm_num)
    (isFloat64Unbounded_neg isFloat64Unbounded_one)
  have n2 := shift (M.add_rn d.1.1 float64One) 1 af1
    (by rw [add_rn_val M af1, val_float64One]) (by norm_num) isFloat64Unbounded_one
  have c1 : ((-1 : ℝ) : ℂ) = -1 := by push_cast; rfl
  rw [c1, ← sub_eq_add_neg] at n1
  rw [Complex.ofReal_one] at n2
  have l1 := mod _ s1 (c - 1) hs1 ss.1 n1
  have l2 := mod _ s2 (c + 1) hs2 ss.2 n2
  set N := ‖c - 1‖ + ‖c + 1‖ with hN
  have N2 : 2 ≤ N := by
    have h1 := norm_sub_le (c + 1) (c - 1)
    rw [show (c + 1) - (c - 1) = 2 by ring, Complex.norm_two] at h1
    rw [hN]; linarith
  have tv : t.val = M.rn (s1.val + s2.val) := add_rn_val M tf
  have s10 : 0 ≤ s1.val := hs1.1.2 ss.1
  have s20 : 0 ≤ s2.val := hs2.1.2 ss.2
  have t_lo : (1 - 9 * u) * N ≤ t.val := by
    have h1 := rn_add_err M (a := s1.val) (b := s2.val) (isFloat64Unbounded_val ss.1) (isFloat64Unbounded_val ss.2)
    rw [← tv, abs_of_nonneg (add_nonneg s10 s20), abs_le] at h1
    have h2 : (1 - 8 * u) * N ≤ s1.val + s2.val := by
      have h3 : 2 * (2 : ℝ) ^ (-300 : ℤ) ≤ u * 2 := by
        have : (2 : ℝ) ^ (-300 : ℤ) ≤ u := by unfold u; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
        linarith
      have h4 := mul_le_mul_of_nonneg_left N2 hu0.le
      have e : (1 - 7 * u) * N = (1 - 7 * u) * ‖c - 1‖ + (1 - 7 * u) * ‖c + 1‖ := by rw [hN]; ring
      linarith
    have h5 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 1 - u by linarith)
    have h6 : (1 - 9 * u) * N ≤ (1 - u) * ((1 - 8 * u) * N) := by
      have e : (1 - u) * ((1 - 8 * u) * N) = (1 - 9 * u + 8 * u ^ 2) * N := by ring
      rw [e]
      refine mul_le_mul_of_nonneg_right ?_ (by linarith)
      have := sq_nonneg u; linarith
    linarith [h1.1]
  have t1 : 19 / 10 ≤ t.val := by
    refine le_trans ?_ t_lo
    have h1 := mul_le_mul (show 99 / 100 ≤ 1 - 9 * u by linarith) N2 zero_le_two (by linarith)
    linarith
  have hv : h.val = M.rn (t.val / 2) := by
    have := div_rn_val M tf two hr.1
    rwa [val_float64Two] at this
  have h_lo : (1 - u) * (t.val / 2) ≤ h.val := by
    rw [hv]
    exact (rn_pm M (le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1022 : ℤ) ≤ -1))
      (by rw [zpow_neg_one]; linarith))).1
  have h0 : 0 ≤ h.val := le_trans (mul_nonneg (by linarith) (by linarith)) h_lo
  have av : a.val = M.rn (h.val + d.2.val) := add_rn_val M ak.1
  have a_lo : (1 - u) * (h.val + d.2.val) ≤ a.val := by
    have h1 := rn_add_err M (a := h.val) (b := d.2.val) (isFloat64Unbounded_val hr.1) (isFloat64Unbounded_val hr.2)
    rw [← av, abs_of_nonneg (add_nonneg h0 r0), abs_le] at h1
    linarith [h1.1]
  have kv : k.val = M.rn (1 + k0.val) := by
    have := add_rn_val M ak.2
    rwa [val_float64One] at this
  have k_lo' : (1 - u) * (1 + (1 - u) * (1 / 10 ^ 14)) ≤ k.val := by
    have h1 := (rn_pm M (x := 1 + k0.val) (le_trans (zpow_le_one_of_nonpos₀ one_le_two (by norm_num))
      (by linarith))).1
    rw [← kv] at h1
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) h1
  have k1 : 1 ≤ k.val := by
    refine le_trans ?_ k_lo'
    unfold u; norm_num
  set σ := N / 2 + d.2.val with hσ
  have σ1 : 1 ≤ σ := by linarith
  have a_lo' : (1 - u) * ((1 - u) * ((1 - 9 * u) * σ)) ≤ a.val := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by linarith)) a_lo
    have h1 : (1 - u) * ((1 - 9 * u) * N / 2) ≤ h.val :=
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right t_lo zero_le_two) (by linarith)).trans h_lo
    have h2 : (1 - u) * ((1 - 9 * u) * d.2.val) ≤ d.2.val := by
      have h3 : (1 - 9 * u) * d.2.val ≤ d.2.val := mul_le_of_le_one_left r0 (by linarith)
      have h4 : (1 - u) * ((1 - 9 * u) * d.2.val) ≤ (1 - 9 * u) * d.2.val :=
        mul_le_of_le_one_left (mul_nonneg (by linarith) r0) (by linarith)
      linarith
    have e : (1 - u) * ((1 - 9 * u) * σ) = (1 - u) * ((1 - 9 * u) * N / 2) + (1 - u) * ((1 - 9 * u) * d.2.val) := by
      rw [hσ]; ring
    linarith
  have a1 : 99 / 100 ≤ a.val := by
    refine le_trans ?_ a_lo'
    have h1 : 999 / 1000 * 1 ≤ (1 - 9 * u) * σ := mul_le_mul (by linarith) σ1 zero_le_one (by linarith)
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 - u by linarith)
    have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 1 - u by linarith)
    refine le_trans ?_ h3
    unfold u; norm_num
  have a0 : 0 ≤ a.val := le_trans (by norm_num) a1
  have ak_big : 99 / 100 ≤ a.val * k.val := a1.trans (le_mul_of_one_le_right a0 k1)
  have Sv : S.val = M.rn (a.val * k.val) := mul_rn_val M SQ.1
  have S_lo : (1 + 70 * u) * σ ≤ S.val := by
    have h1 := (rn_pm M (x := a.val * k.val) (le_trans (zpow_le_zpow_right₀ one_le_two
      (by norm_num : (-1022 : ℤ) ≤ -1)) (by rw [zpow_neg_one]; linarith))).1
    rw [← Sv] at h1
    refine le_trans ?_ h1
    have h2 := mul_le_mul a_lo' k_lo' (mul_nonneg (by linarith) (add_nonneg zero_le_one
      (mul_nonneg (by linarith) (by norm_num)))) a0
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 1 - u by linarith))
    have e : (1 - u) * ((1 - u) * ((1 - u) * ((1 - 9 * u) * σ)) * ((1 - u) * (1 + (1 - u) * (1 / 10 ^ 14))))
        = ((1 - u) ^ 4 * (1 - 9 * u) * (1 + (1 - u) * (1 / 10 ^ 14))) * σ := by ring
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    unfold u; norm_num
  have S1 : 1 ≤ S.val := le_trans (one_le_mul_of_one_le_of_one_le (by linarith) σ1) S_lo
  have S0 : 0 ≤ S.val := le_trans zero_le_one S1
  have SS1 : 1 ≤ S.val * S.val := one_le_mul_of_one_le_of_one_le S1 S1
  have Pv : P.val = M.rn (S.val * S.val) := mul_rn_val M Pf
  have P_lo := (rn_pm M (x := S.val * S.val) (le_trans (zpow_le_one_of_nonpos₀ one_le_two (by norm_num)) SS1)).1
  rw [← Pv] at P_lo
  have P1 : 1 ≤ P.val := by
    rw [Pv]; exact le_rn_of_le M isFloat64Unbounded_one SS1
  have P_lo' : (1 + 138 * u) * σ ^ 2 ≤ P.val := by
    refine le_trans ?_ P_lo
    have h1 := mul_le_mul S_lo S_lo (mul_nonneg (by linarith) (by linarith)) S0
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 - u by linarith))
    have e : (1 - u) * ((1 + 70 * u) * σ * ((1 + 70 * u) * σ)) = ((1 - u) * (1 + 70 * u) ^ 2) * σ ^ 2 := by ring
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    unfold u; norm_num
  have Dv : D.val = M.rn (P.val - 1) := by
    have := sub_rn_val M Df
    rwa [val_float64One] at this
  have D_lo : σ ^ 2 - 1 ≤ D.val := by
    have h1 := rn_add_err M (a := P.val) (b := -1) (isFloat64Unbounded_val Pf)
      (isFloat64Unbounded_neg isFloat64Unbounded_one)
    rw [← sub_eq_add_neg, ← Dv, abs_of_nonneg (show 0 ≤ P.val - 1 by linarith), abs_le] at h1
    have h2 := mul_le_mul_of_nonneg_left (sub_le_sub_right P_lo' 1) (show (0 : ℝ) ≤ 1 - u by linarith)
    have σ2 : 1 ≤ σ ^ 2 := one_le_pow₀ σ1
    have h3 : σ ^ 2 - 1 ≤ (1 - u) * ((1 + 138 * u) * σ ^ 2 - 1) := by
      have e : (1 - u) * ((1 + 138 * u) * σ ^ 2 - 1) = σ ^ 2 - 1 + (137 * u - 138 * u ^ 2) * σ ^ 2 + u := by ring
      have h4 : 0 ≤ (137 * u - 138 * u ^ 2) * σ ^ 2 := by
        refine mul_nonneg ?_ (sq_nonneg _)
        have : u * u ≤ u * (1 / 2) := mul_le_mul_of_nonneg_left (by linarith) hu0.le
        rw [sq]; linarith
      linarith
    linarith [h1.1]
  have σ2 : 0 ≤ σ ^ 2 - 1 := by have := one_le_pow₀ (n := 2) σ1; linarith
  have D0 : 0 ≤ D.val := σ2.trans D_lo
  have cl : clampMin0 D = D := by
    unfold clampMin0
    rw [if_neg]
    intro lt
    obtain ⟨v, hv, e⟩ := exists_finite_of_isFin Df
    have : D.val < 0 := by rw [e] at lt ⊢; exact lt
    linarith
  have Qv : Q.val = M.rn (Real.sqrt D.val) := by
    have h1 := SQ.2
    rw [hQ, cl] at h1 ⊢
    exact sqrt_rn_val M h1
  have Q_lo : (1 - u) * Real.sqrt (σ ^ 2 - 1) ≤ Q.val := by
    have h1 := rn_rel_err M (sqrt_normal (isFloat64Unbounded_val Df) D0)
    rw [← Qv, abs_of_nonneg (Real.sqrt_nonneg _), abs_le] at h1
    have h2 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt D_lo) (show (0 : ℝ) ≤ 1 - u by linarith)
    linarith [h1.1]
  have Q0 : 0 ≤ Q.val := le_trans (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) Q_lo
  have qv := add_rn_val M fin
  have q_lo : (1 - u) * (S.val + Q.val) ≤ (M.add_rn S Q).val := by
    have h1 := rn_add_err M (a := S.val) (b := Q.val) (isFloat64Unbounded_val SQ.1) (isFloat64Unbounded_val SQ.2)
    rw [← qv, abs_of_nonneg (add_nonneg S0 Q0), abs_le] at h1
    linarith [h1.1]
  set sx := (‖x - 1‖ + ‖x + 1‖) / 2 with hsx
  have sx_le : sx ≤ σ := by
    have h1 := norm_le_norm_add_norm_sub' (x - 1) (c - 1)
    have h2 := norm_le_norm_add_norm_sub' (x + 1) (c + 1)
    rw [show x - 1 - (c - 1) = x - c by ring] at h1
    rw [show x + 1 - (c + 1) = x - c by ring] at h2
    rw [hsx, hσ, hN]; linarith
  have sx1 : 1 ≤ sx := by
    have h1 := norm_sub_le (x + 1) (x - 1)
    rw [show (x + 1) - (x - 1) = 2 by ring, Complex.norm_two] at h1
    rw [hsx]; linarith
  set w := Real.sqrt (σ ^ 2 - 1) with hw
  have w0 : 0 ≤ w := Real.sqrt_nonneg _
  have wσ : w ≤ σ := by
    rw [hw, Real.sqrt_le_left (by linarith)]; linarith
  have main : σ + w ≤ (M.add_rn S Q).val := by
    refine le_trans ?_ q_lo
    have h1 := mul_le_mul_of_nonneg_left (add_le_add S_lo Q_lo) (show (0 : ℝ) ≤ 1 - u by linarith)
    refine le_trans ?_ h1
    have e : (1 - u) * ((1 + 70 * u) * σ + (1 - u) * w)
        = σ + w + ((69 * u - 70 * u ^ 2) * σ - (2 * u - u ^ 2) * w) := by ring
    have c2 : 0 ≤ 2 * u - u ^ 2 := by
      have : u * u ≤ u * 1 := mul_le_mul_of_nonneg_left (by linarith) hu0.le
      rw [sq]; linarith
    have h3 : (2 * u - u ^ 2) * w ≤ (2 * u - u ^ 2) * σ := mul_le_mul_of_nonneg_left wσ c2
    have h4 : (2 * u - u ^ 2) * σ ≤ (69 * u - 70 * u ^ 2) * σ := by
      refine mul_le_mul_of_nonneg_right ?_ (by linarith)
      have : u * u ≤ u * (1 / 2) := mul_le_mul_of_nonneg_left (by linarith) hu0.le
      rw [sq]; linarith
    linarith
  have E_le : sx + Real.sqrt (sx ^ 2 - 1) ≤ σ + w := by
    refine add_le_add sx_le (Real.sqrt_le_sqrt ?_)
    have := pow_le_pow_left₀ (le_trans zero_le_one sx1) sx_le 2
    linarith
  refine ⟨hr.2, cfin, E_le.trans main, ?_⟩
  linarith

/-! ### `Disc.inv` -/

/-- PyTorch's quotient `1 / c` of complex numbers, as this page assumes it (L1). -/
def torch.reciprocal (c : ComplexF) : Prog ComplexF := Prog.any fun w =>
  ComplexF.IsFin c → (2 : ℝ) ^ (-301 : ℤ) ≤ ‖ComplexF.val c‖ → ‖ComplexF.val c‖ ≤ 2 ^ (201 : ℤ) →
    ComplexF.IsFin w ∧ ‖ComplexF.val w - (ComplexF.val c)⁻¹‖ ≤ 16 * u * ‖(ComplexF.val c)⁻¹‖

theorem torch.exists_reciprocal (c : ComplexF) : ∃ w, w ∈ torch.reciprocal c := by
  obtain ⟨M⟩ := arith_exists
  by_cases h : (2 : ℝ) ^ (-301 : ℤ) ≤ ‖ComplexF.val c‖ ∧ ‖ComplexF.val c‖ ≤ 2 ^ (201 : ℤ)
  swap
  · exact ⟨(float64Zero, float64Zero), fun _ a b => absurd ⟨a, b⟩ h⟩
  have p : (0 : ℝ) < ‖ComplexF.val c‖ := lt_of_lt_of_le (zpow_pos two_pos _) h.1
  obtain ⟨w, wf, near⟩ := near_complex M (z := (ComplexF.val c)⁻¹) (by
      rw [norm_inv]
      refine (inv_anti₀ (zpow_pos two_pos _) h.1).trans ?_
      rw [← zpow_neg]; exact zpow_le_zpow_right₀ one_le_two (by norm_num)) (by
      rw [norm_inv]
      refine le_trans ?_ (inv_anti₀ p h.2)
      rw [← zpow_neg]; exact zpow_le_zpow_right₀ one_le_two (by norm_num))
  exact ⟨w, fun _ _ _ => ⟨wf, near⟩⟩

open Classical in
/-- The radius that lines 197-198 pass to the new disc; `n` is the number of line 195. -/
noncomputable def Disc.inv.radius (M : ArithModel) (d : Disc) (n : Float64Val) : Float64Val :=
  if Float64Val.lt (M.mul_rn d.2 (M.add_rn float64One (lit M (1 / 10 ^ 9)))) n then
    M.mul_rn (M.div_rn d.2 (M.mul_rn n (M.sub_rn n d.2))) (M.add_rn float64One (lit M (1 / 10 ^ 13)))
  else .posInf

/-- `Disc.inv` (lines 194-198): the disc and whether the monitor counted an event, here or in `__init__`. -/
noncomputable def Disc.inv (M : ArithModel) (d : Disc) : Prog (Disc × Bool) := do
  let s ← torch.cabs d.1
  let n := M.mul_rn s (M.sub_rn float64One (lit M (2 / 10 ^ 15)))
  let w ← torch.reciprocal d.1
  let p ← Disc.__init__ M w (Disc.inv.radius M d n)
  pure (p.1, disc_event_div n || p.2)

theorem Disc.inv.exists_result (M : ArithModel) (d : Disc) : ∃ p, p ∈ Disc.inv M d :=
  Prog.exists_bind (torch.exists_cabs _) fun _ _ => Prog.exists_bind (torch.exists_reciprocal _) fun _ _ =>
    Prog.exists_bind (Disc.__init__.exists_result M _ _) fun _ _ => Prog.exists_pure _

private lemma one_plus (M : ArithModel) {x : ℝ} (lo : 1 / 10 ^ 16 ≤ x) (hi : x ≤ 1 / 10 ^ 8) :
    (M.add_rn float64One (lit M x)).IsFin ∧
      (1 - u) * (1 + (1 - u) * x) ≤ (M.add_rn float64One (lit M x)).val ∧
      (M.add_rn float64One (lit M x)).val ≤ 11 / 10 := by
  have hu0 := u_pos
  have hu := u_small
  have x0 : 0 ≤ x := le_trans (by norm_num) lo
  have h := lit_pm M (x := x)
    (le_trans (le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1000 : ℤ) ≤ -60)) (by norm_num)) lo)
    (hi.trans (by norm_num))
  have one : float64One.IsFin := trivial
  have c0 : 0 ≤ (lit M x).val := le_trans (mul_nonneg (by linarith) x0) h.2.1
  have c1 : (lit M x).val ≤ 2 / 10 ^ 8 := by
    refine h.2.2.trans ?_
    have := mul_le_mul (show 1 + u ≤ 2 by linarith) hi x0 zero_le_two
    linarith
  obtain ⟨f, a, b⟩ := add_pm M one h.1 (by rw [val_float64One]; linarith)
    (by rw [val_float64One]; exact le_big (by linarith))
  rw [val_float64One] at a b
  refine ⟨f, le_trans (mul_le_mul_of_nonneg_left (by linarith [h.2.1]) (by linarith)) a, b.trans ?_⟩
  have := mul_le_mul (show 1 + u ≤ 101 / 100 by linarith) (show 1 + (lit M x).val ≤ 101 / 100 by linarith)
    (by linarith) (by norm_num)
  linarith

/-- The radius of lines 197-198 is at least `r/(n(n-r))`, with `n` the number of line 195. -/
private lemma inv_radius (M : ArithModel) {n r : Float64Val} (nf : n.IsFin) (rf : r.IsFin)
    (n302 : (2 : ℝ) ^ (-302 : ℤ) ≤ n.val) (n_200 : n.val ≤ (2 : ℝ) ^ (200 : ℤ))
    (r_big : (2 : ℝ) ^ (-466 : ℤ) ≤ r.val) (rn_lt : r.val < n.val)
    (gap : 8 / 10 ^ 10 * n.val ≤ n.val - r.val) :
    (M.mul_rn (M.div_rn r (M.mul_rn n (M.sub_rn n r))) (M.add_rn float64One (lit M (1 / 10 ^ 13)))).IsFin ∧
      0 ≤ (M.mul_rn (M.div_rn r (M.mul_rn n (M.sub_rn n r)))
        (M.add_rn float64One (lit M (1 / 10 ^ 13)))).val ∧
      r.val / (n.val * (n.val - r.val)) ≤
        (M.mul_rn (M.div_rn r (M.mul_rn n (M.sub_rn n r))) (M.add_rn float64One (lit M (1 / 10 ^ 13)))).val := by
  have hu0 := u_pos
  have hu := u_small
  have n0 : 0 < n.val := lt_of_lt_of_le (zpow_pos two_pos _) n302
  have r0 : 0 ≤ r.val := le_trans (zpow_nonneg zero_le_two _) r_big
  -- n - r, the product, the quotient
  have n200' : n.val - r.val ≤ (2 : ℝ) ^ (200 : ℤ) := by linarith
  obtain ⟨gf, g_lo, g_hi⟩ := sub_pm M nf rf (by linarith) (n200'.trans (zpow_le_zpow_right₀ one_le_two (by norm_num)))
  set g := M.sub_rn n r with hg
  have g_lo' : (2 : ℝ) ^ (-334 : ℤ) ≤ g.val := by
    refine le_trans ?_ g_lo
    have h1 : 8 / 10 ^ 10 * (2 : ℝ) ^ (-302 : ℤ) ≤ n.val - r.val :=
      (mul_le_mul_of_nonneg_left n302 (by norm_num)).trans gap
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 - u by linarith)
    refine le_trans ?_ h2
    have e : (2 : ℝ) ^ (-334 : ℤ) = 2 ^ (-32 : ℤ) * 2 ^ (-302 : ℤ) := by
      rw [← zpow_add₀ two_ne_zero]; norm_num
    have c : (2 : ℝ) ^ (-32 : ℤ) ≤ (1 - u) * (8 / 10 ^ 10) := by unfold u; norm_num [zpow_neg]
    rw [e, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right c (zpow_nonneg zero_le_two _)
  have g0 : 0 < g.val := lt_of_lt_of_le (zpow_pos two_pos _) g_lo'
  have g_hi' : g.val ≤ (2 : ℝ) ^ (201 : ℤ) := by
    refine g_hi.trans ?_
    have h1 := mul_le_mul (show 1 + u ≤ 2 by linarith) n200' (by linarith) zero_le_two
    rw [show (201 : ℤ) = 1 + 200 by norm_num, zpow_add₀ two_ne_zero, zpow_one]
    exact h1
  have ng_lo : (2 : ℝ) ^ (-636 : ℤ) ≤ n.val * g.val := by
    have h1 := mul_le_mul n302 g_lo' (zpow_nonneg zero_le_two _) n0.le
    rwa [← zpow_add₀ two_ne_zero, show (-302 : ℤ) + -334 = -636 by norm_num] at h1
  have ng_hi : n.val * g.val ≤ (2 : ℝ) ^ (401 : ℤ) := by
    have h1 := mul_le_mul n_200 g_hi' g0.le (zpow_nonneg zero_le_two _)
    rwa [← zpow_add₀ two_ne_zero, show (200 : ℤ) + 201 = 401 by norm_num] at h1
  obtain ⟨pf, p_lo, p_hi⟩ := mul_pm M nf gf (le_trans (two_neg (by norm_num)) ng_lo)
    (ng_hi.trans (zpow_le_zpow_right₀ one_le_two (by norm_num)))
  set pr := M.mul_rn n g with hpr
  have pr_lo : (2 : ℝ) ^ (-637 : ℤ) ≤ pr.val := by
    refine le_trans ?_ p_lo
    have h1 := mul_le_mul (show 1 / 2 ≤ 1 - u by linarith) ng_lo (zpow_nonneg zero_le_two _) (by linarith)
    refine le_trans ?_ h1
    rw [show (-637 : ℤ) = -1 + -636 by norm_num, zpow_add₀ two_ne_zero]
    norm_num
  have pr0 : 0 < pr.val := lt_of_lt_of_le (zpow_pos two_pos _) pr_lo
  have pr_hi : pr.val ≤ (2 : ℝ) ^ (402 : ℤ) := by
    refine p_hi.trans ?_
    have h1 := mul_le_mul (show 1 + u ≤ 2 by linarith) ng_hi (le_trans (zpow_nonneg zero_le_two _) ng_lo)
      zero_le_two
    rw [show (402 : ℤ) = 1 + 401 by norm_num, zpow_add₀ two_ne_zero, zpow_one]
    exact h1
  have rp_lo : (2 : ℝ) ^ (-868 : ℤ) ≤ r.val / pr.val := by
    rw [le_div_iff₀ pr0]
    refine le_trans ?_ r_big
    have h1 := mul_le_mul_of_nonneg_left pr_hi (show (0 : ℝ) ≤ 2 ^ (-868 : ℤ) from zpow_nonneg zero_le_two _)
    rwa [← zpow_add₀ two_ne_zero, show (-868 : ℤ) + 402 = -466 by norm_num] at h1
  have rp_hi : r.val / pr.val ≤ (2 : ℝ) ^ (900 : ℤ) := by
    rw [div_le_iff₀ pr0]
    have h1 := mul_le_mul_of_nonneg_left pr_lo (show (0 : ℝ) ≤ 2 ^ (900 : ℤ) from zpow_nonneg zero_le_two _)
    rw [← zpow_add₀ two_ne_zero, show (900 : ℤ) + -637 = 263 by norm_num] at h1
    refine le_trans ?_ h1
    exact (rn_lt.le.trans n_200).trans (zpow_le_zpow_right₀ one_le_two (by norm_num))
  obtain ⟨vf, v_lo, v_hi⟩ := div_pm M rf pf pr0.ne' (le_trans (two_neg (by norm_num)) rp_lo)
    (rp_hi.trans (zpow_le_zpow_right₀ one_le_two (by norm_num)))
  set v := M.div_rn r pr with hv
  have v_b : (2 : ℝ) ^ (-869 : ℤ) ≤ v.val ∧ v.val ≤ (2 : ℝ) ^ (901 : ℤ) := by
    constructor
    · refine le_trans ?_ v_lo
      have h1 := mul_le_mul (show 1 / 2 ≤ 1 - u by linarith) rp_lo (zpow_nonneg zero_le_two _) (by linarith)
      refine le_trans ?_ h1
      rw [show (-869 : ℤ) = -1 + -868 by norm_num, zpow_add₀ two_ne_zero]
      norm_num
    · refine v_hi.trans ?_
      have h1 := mul_le_mul (show 1 + u ≤ 2 by linarith) rp_hi (div_nonneg r0 pr0.le) zero_le_two
      rw [show (901 : ℤ) = 1 + 900 by norm_num, zpow_add₀ two_ne_zero, zpow_one]
      exact h1
  have v0 : 0 < v.val := lt_of_lt_of_le (zpow_pos two_pos _) v_b.1
  obtain ⟨k3f, k3_lo, k3_hi⟩ := one_plus M (x := 1 / 10 ^ 13) (by norm_num) (by norm_num)
  set k3 := M.add_rn float64One (lit M (1 / 10 ^ 13)) with hk3
  have k3b : 1 ≤ k3.val := by
    refine le_trans ?_ k3_lo
    unfold u; norm_num
  have vk_lo : (2 : ℝ) ^ (-869 : ℤ) ≤ v.val * k3.val := v_b.1.trans (le_mul_of_one_le_right v0.le k3b)
  have vk_hi : v.val * k3.val ≤ (2 : ℝ) ^ (1000 : ℤ) := by
    have h1 := mul_le_mul v_b.2 (show k3.val ≤ 2 by linarith) (by linarith) (zpow_nonneg zero_le_two _)
    refine h1.trans ?_
    rw [show (2 : ℝ) ^ (901 : ℤ) * 2 = 2 ^ (902 : ℤ) by
      rw [show (902 : ℤ) = 901 + 1 by norm_num, zpow_add₀ two_ne_zero 901, zpow_one]]
    exact zpow_le_zpow_right₀ one_le_two (by norm_num)
  obtain ⟨Rf, R_lo, -⟩ := mul_pm M vf k3f (le_trans (two_neg (by norm_num)) vk_lo) vk_hi
  set R := M.mul_rn v k3 with hR
  have R0 : 0 ≤ R.val := le_trans (mul_nonneg (by linarith) (le_trans (zpow_nonneg zero_le_two _) vk_lo)) R_lo
  -- the radius is large enough
  set y := r.val / (n.val * (n.val - r.val)) with hy
  have den0 : 0 < n.val * (n.val - r.val) := mul_pos n0 (by linarith)
  have y0 : 0 ≤ y := div_nonneg r0 den0.le
  have R_ge : y ≤ R.val := by
    have pr_le : pr.val ≤ (1 + u) ^ 2 * (n.val * (n.val - r.val)) := by
      refine p_hi.trans ?_
      have h1 := mul_le_mul_of_nonneg_left g_hi n0.le
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 + u by linarith)
      refine h2.trans (le_of_eq (by ring))
    have rp : y / (1 + u) ^ 2 ≤ r.val / pr.val := by
      rw [hy, div_div, mul_comm (n.val * (n.val - r.val))]
      exact div_le_div_of_nonneg_left r0 pr0 pr_le
    have h1 : (1 - u) * (y / (1 + u) ^ 2) ≤ v.val :=
      (mul_le_mul_of_nonneg_left rp (by linarith)).trans v_lo
    have h2 := mul_le_mul h1 k3_lo (mul_nonneg (by linarith) (add_nonneg zero_le_one
      (mul_nonneg (by linarith) (by norm_num)))) v0.le
    have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 1 - u by linarith)
    refine le_trans ?_ (h3.trans R_lo)
    have e : (1 - u) * ((1 - u) * (y / (1 + u) ^ 2) * ((1 - u) * (1 + (1 - u) * (1 / 10 ^ 13))))
        = ((1 - u) ^ 3 * (1 + (1 - u) * (1 / 10 ^ 13)) / (1 + u) ^ 2) * y := by ring
    rw [e]
    refine le_mul_of_one_le_left y0 ?_
    unfold u; norm_num
  exact ⟨Rf, R0, R_ge⟩

/-- The number `n` of line 195 is at most the modulus `nc` of the centre, and near it. -/
private lemma inv_modulus {s n k2 : ℝ} {f nc : ℝ} (s0 : 0 ≤ s) (nc0 : 0 ≤ nc)
    (s_lo : (1 - 51 / 10 * u) * nc ≤ s) (s_hi : s ≤ (1 + 51 / 10 * u) * nc)
    (h15 : (1 - u) * (2 / 10 ^ 15) ≤ f) (f_small : f ≤ 1 / 10 ^ 14) (k2_1 : 99 / 100 ≤ k2)
    (k2_lo : (1 - u) * (1 - f) ≤ k2) (k2_hi : k2 ≤ (1 + u) * (1 - f))
    (n_lo0 : (1 - u) * (s * k2) ≤ n) (n_hi0 : n ≤ (1 + u) * (s * k2)) :
    (1 - 100 * u) * nc ≤ n ∧ n ≤ nc := by
  have hu0 := u_pos
  have hu := u_small
  have k2n_lo : (1 - u) * (1 - 1 / 10 ^ 14) ≤ k2 :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) k2_lo
  have n_lo : (1 - 100 * u) * nc ≤ n := by
    refine le_trans ?_ n_lo0
    have h1 := mul_le_mul s_lo k2n_lo (mul_nonneg (by linarith) (by norm_num)) s0
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 - u by linarith))
    have e : (1 - u) * ((1 - 51 / 10 * u) * nc * ((1 - u) * (1 - 1 / 10 ^ 14)))
        = ((1 - u) ^ 2 * (1 - 51 / 10 * u) * (1 - 1 / 10 ^ 14)) * nc := by ring
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ nc0
    unfold u; norm_num
  refine ⟨n_lo, n_hi0.trans ?_⟩
  have h0 : k2 ≤ (1 + u) * (1 - (1 - u) * (2 / 10 ^ 15)) :=
    k2_hi.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  have h1 := mul_le_mul s_hi h0 (by linarith) (mul_nonneg (by linarith) nc0)
  refine (mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 + u by linarith)).trans ?_
  have e : (1 + u) * ((1 + 51 / 10 * u) * nc * ((1 + u) * (1 - (1 - u) * (2 / 10 ^ 15))))
      = ((1 + u) ^ 2 * (1 + 51 / 10 * u) * (1 - (1 - u) * (2 / 10 ^ 15))) * nc := by ring
  rw [e]
  refine mul_le_of_le_one_left nc0 ?_
  unfold u; norm_num

/-- **`Disc.inv`** (lines 194-198), no event counted. The disc was made by `Disc.__init__` and encloses `x`.
`big`: the centre is far from overflow (`covers.md`, `Disc.inv`, Assumes). NOT supplied by any contract: the page
takes `|c| <= 2^200 (1+25u)` from "no event", and that step needs a finite held modulus. -/
theorem Disc.inv.contract (M : ArithModel) {d : Disc} {x : ℂ} (made : Made d) (enc : MidRad.Encloses d x)
    (big : d.2.IsFin → ‖ComplexF.val d.1‖ ≤ (2 : ℝ) ^ (1000 : ℤ)) {out : Disc}
    (mem : (out, false) ∈ Disc.inv M d) :
    NonNegOrInf out.2 ∧ Made out ∧ (out.2.IsFin → d.2.IsFin ∧ ComplexF.IsFin d.1 ∧
      d.2.val * (1 + 9 / 10 ^ 10) ≤ ‖ComplexF.val d.1‖ ∧ d.2.val < ‖ComplexF.val d.1‖ ∧ x ≠ 0 ∧
      MidRad.Reserve out x⁻¹) := by
  have hu0 := u_pos
  have hu := u_small
  obtain ⟨s, hs, e1⟩ := Prog.mem_bind.1 mem
  obtain ⟨w, hw, e2⟩ := Prog.mem_bind.1 e1
  obtain ⟨p, hp, e3⟩ := Prog.mem_bind.1 e2
  have eq := Prod.ext_iff.1 (Prog.mem_pure.1 e3)
  obtain ⟨eout, eev⟩ := eq
  have ev := Bool.or_eq_false_iff.1 eev.symm
  have hp0 : p = (out, false) := Prod.ext eout.symm ev.2
  rw [hp0] at hp
  set n := M.mul_rn s (M.sub_rn float64One (lit M (2 / 10 ^ 15))) with hn
  obtain ⟨k1f, k1_lo, k1_hi⟩ := one_plus M (x := 1 / 10 ^ 9) (by norm_num) (by norm_num)
  set k1 := M.add_rn float64One (lit M (1 / 10 ^ 9)) with hk1
  have k10 : 0 ≤ k1.val := le_trans (mul_nonneg (by linarith) (add_nonneg zero_le_one
    (mul_nonneg (by linarith) (by norm_num)))) k1_lo
  set m := M.mul_rn d.2 k1 with hm
  have mnn : NonNegOrInf m := nonNegOrInf_mul_rn M enc.1 (nonNegOrInf_of_fin k1f k10)
  have hp' : (out, false) ∈ Disc.__init__ M w (Disc.inv.radius M d n) := hp
  clear hp
  by_cases apart : Float64Val.lt m n
  swap
  · rw [Disc.inv.radius, ← hk1, ← hm, if_neg apart] at hp'
    obtain ⟨-, nn, fin, -, -, md⟩ := Disc.__init__.contract M (r := .posInf) ⟨by simp, fun h => h.elim⟩ hp'
    exact ⟨nn, md, fun h => ((fin h).2.1).elim⟩
  rw [Disc.inv.radius, ← hk1, ← hm, if_pos apart] at hp'
  have mf : m.IsFin := by
    cases m' : m with
    | finite v hv => trivial
    | posInf =>
      rw [m'] at apart
      cases n' : n <;> rw [n'] at apart <;> exact apart.elim
    | negInf => exact absurd m' mnn.1
    | nan => rw [m'] at apart; cases n' : n <;> rw [n'] at apart <;> exact apart.elim
  have rf : d.2.IsFin := (mul_rn_isFin_args M mf).1
  obtain ⟨cf, rlo, low⟩ := made rf
  have r0 : 0 ≤ d.2.val := enc.1.2 rf
  have xc : ‖x - ComplexF.val d.1‖ ≤ d.2.val := (enc.2.2 rf).2
  have sf : s.IsFin := hs.2.1 cf (big rf)
  obtain ⟨s_lo, s_hi⟩ := made_modulus made rf hs sf
  set c := ComplexF.val d.1 with hc
  set nc := ‖c‖ with hnc
  have nc0 : 0 ≤ nc := norm_nonneg _
  have nc_big : nc ≤ (2 : ℝ) ^ (1000 : ℤ) := big rf
  have r_big : (2 : ℝ) ^ (-466 : ℤ) ≤ d.2.val := floor466.trans rlo
  have s0 : 0 ≤ s.val := hs.1.2 sf
  -- n
  have two15 := lit_pm M (x := 2 / 10 ^ 15)
    (le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1000 : ℤ) ≤ -60)) (by norm_num)) (by norm_num)
  set f := lit M (2 / 10 ^ 15) with hf
  have f_small : f.val ≤ 1 / 10 ^ 14 := two15.2.2.trans (by unfold u; norm_num)
  have f0 : 0 ≤ f.val := le_trans (mul_nonneg (by linarith) (by norm_num)) two15.2.1
  have one : float64One.IsFin := trivial
  obtain ⟨k2f, k2_lo, k2_hi⟩ := sub_pm M one two15.1 (by rw [val_float64One]; linarith)
    (by rw [val_float64One]; exact le_big (by linarith))
  rw [val_float64One] at k2_lo k2_hi
  set k2 := M.sub_rn float64One f with hk2
  have k2_b : 99 / 100 ≤ k2.val ∧ k2.val ≤ 101 / 100 := by
    constructor
    · refine le_trans ?_ k2_lo
      have := mul_le_mul (show 999 / 1000 ≤ 1 - u by linarith) (show 999 / 1000 ≤ 1 - f.val by linarith)
        (by norm_num) (by linarith)
      linarith
    · refine k2_hi.trans ?_
      have := mul_le_mul (show 1 + u ≤ 1001 / 1000 by linarith) (show 1 - f.val ≤ 1 by linarith)
        (by linarith) (by norm_num)
      linarith
  have c_ne : c ≠ 0 := by
    intro h
    have h1 : nc = 0 := by rw [hnc, h, norm_zero]
    have s00 : s.val = 0 := by rw [h1] at s_lo s_hi; linarith
    have nf : n.IsFin ∧ n.val = 0 := by
      obtain ⟨g, v⟩ := fmul M sf k2f (by rw [s00, zero_mul, abs_zero]; exact zpow_nonneg zero_le_two _)
      exact ⟨g, by rw [v, s00, zero_mul, rn_zero]⟩
    have m0 : 0 ≤ m.val := mnn.2 mf
    obtain ⟨v1, h1', e1'⟩ := exists_finite_of_isFin mf
    obtain ⟨v2, h2', e2'⟩ := exists_finite_of_isFin nf.1
    have : m.val < n.val := by rw [e1', e2'] at apart ⊢; exact apart
    rw [nf.2] at this; linarith
  have nc_lo : (2 : ℝ) ^ (-301 : ℤ) ≤ nc := by
    rcases low with h | h
    · exact absurd h c_ne
    · exact half_301.trans h
  have s_pos : (2 : ℝ) ^ (-302 : ℤ) ≤ s.val := by
    refine le_trans ?_ s_lo
    have h1 := mul_le_mul (show 1 / 2 ≤ 1 - 51 / 10 * u by linarith) nc_lo (zpow_nonneg zero_le_two _)
      (by linarith)
    refine le_trans ?_ h1
    rw [show (-302 : ℤ) = -1 + -301 by norm_num, zpow_add₀ two_ne_zero]
    norm_num
  have sk_lo : (2 : ℝ) ^ (-303 : ℤ) ≤ s.val * k2.val := by
    have h1 := mul_le_mul s_pos (show 1 / 2 ≤ k2.val by linarith [k2_b.1]) (by norm_num) s0
    refine le_trans ?_ h1
    rw [show (-303 : ℤ) = -302 + -1 by norm_num, zpow_add₀ two_ne_zero]
    norm_num
  have s_le : s.val ≤ 2 * nc := by
    refine s_hi.trans (mul_le_mul_of_nonneg_right (by linarith) nc0)
  have sk_hi : s.val * k2.val ≤ (2 : ℝ) ^ (1003 : ℤ) := by
    have h1 := mul_le_mul s_le (show k2.val ≤ 2 by linarith [k2_b.2]) (by linarith [k2_b.1]) (by linarith)
    have h2 : (2 : ℝ) ^ (1003 : ℤ) = 8 * 2 ^ (1000 : ℤ) := by
      rw [show (1003 : ℤ) = 3 + 1000 by norm_num, zpow_add₀ two_ne_zero]; norm_num
    have h3 : (0 : ℝ) ≤ 2 ^ (1000 : ℤ) := zpow_nonneg zero_le_two _
    rw [h2]
    generalize (2 : ℝ) ^ (1000 : ℤ) = T at nc_big h3 ⊢
    linarith
  have nfin : n.IsFin ∧ (1 - u) * (s.val * k2.val) ≤ n.val ∧ n.val ≤ (1 + u) * (s.val * k2.val) := by
    have h0 : 0 ≤ s.val * k2.val := le_trans (zpow_nonneg zero_le_two _) sk_lo
    have om : |M.rn (s.val * k2.val)| ≤ omegaMax :=
      abs_rn_le_of_abs_le M isFloat64Unbounded_omegaMax (by
        rw [abs_of_nonneg h0]; exact sk_hi.trans (two_zpow_le_omegaMax (by norm_num)))
    have g : n.IsFin := by
      rw [hn]; exact (mul_rn_isFin_iff M).2 ⟨sf, k2f, om⟩
    have v : n.val = M.rn (s.val * k2.val) := mul_rn_val M g
    rw [v]
    exact ⟨g, rn_pm M (le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1022 : ℤ) ≤ -303)) sk_lo)⟩
  obtain ⟨nf, n_lo0, n_hi0⟩ := nfin
  obtain ⟨n_lo, n_hi⟩ := inv_modulus s0 nc0 s_lo s_hi two15.2.1 f_small k2_b.1 k2_lo k2_hi n_lo0 n_hi0
  have n_200 : n.val ≤ (2 : ℝ) ^ (200 : ℤ) := by
    have h := ev.1
    simp only [disc_event_div, decide_eq_false_iff_not] at h
    exact le_of_not_gt fun g => h ⟨nf, g⟩
  have nc_201 : nc ≤ (2 : ℝ) ^ (201 : ℤ) := by
    have h1 : 1 / 2 * nc ≤ (1 - 100 * u) * nc := mul_le_mul_of_nonneg_right (by linarith) nc0
    have h2 : (2 : ℝ) ^ (201 : ℤ) = 2 * 2 ^ (200 : ℤ) := by
      rw [show (201 : ℤ) = 1 + 200 by norm_num, zpow_add₀ two_ne_zero, zpow_one]
    linarith
  have n302 : (2 : ℝ) ^ (-302 : ℤ) ≤ n.val := by
    refine le_trans ?_ n_lo
    have h1 := mul_le_mul (show 1 / 2 ≤ 1 - 100 * u by linarith) nc_lo (zpow_nonneg zero_le_two _)
      (by linarith)
    refine le_trans ?_ h1
    rw [show (-302 : ℤ) = -1 + -301 by norm_num, zpow_add₀ two_ne_zero]
    norm_num
  have n0 : 0 < n.val := lt_of_lt_of_le (zpow_pos two_pos _) n302
  -- r (1 + 9e-10) <= m < n
  have mn : m.val < n.val := by
    obtain ⟨v1, h1', e1'⟩ := exists_finite_of_isFin mf
    obtain ⟨v2, h2', e2'⟩ := exists_finite_of_isFin nf
    rw [e1', e2'] at apart ⊢; exact apart
  have k1b : 1 ≤ k1.val := by
    refine le_trans ?_ k1_lo
    unfold u; norm_num
  have m_lo : d.2.val * (1 + 9 / 10 ^ 10) ≤ m.val := by
    have rk : (2 : ℝ) ^ (-466 : ℤ) ≤ d.2.val * k1.val := r_big.trans (le_mul_of_one_le_right r0 k1b)
    have h1 := (rn_pm M (x := d.2.val * k1.val) (le_trans (zpow_le_zpow_right₀ one_le_two
      (by norm_num : (-1022 : ℤ) ≤ -466)) rk)).1
    rw [← mul_rn_val M mf] at h1
    refine le_trans ?_ h1
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k1_lo r0) (show (0 : ℝ) ≤ 1 - u by linarith)
    refine le_trans ?_ h2
    have e : (1 - u) * (d.2.val * ((1 - u) * (1 + (1 - u) * (1 / 10 ^ 9))))
        = d.2.val * ((1 - u) ^ 2 * (1 + (1 - u) * (1 / 10 ^ 9))) := by ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ r0
    unfold u; norm_num
  have rn_gap : d.2.val * (1 + 9 / 10 ^ 10) < n.val := lt_of_le_of_lt m_lo mn
  have rn_lt : d.2.val < n.val := by
    have : 0 ≤ d.2.val * (9 / 10 ^ 10) := mul_nonneg r0 (by norm_num)
    linarith
  have gap : 8 / 10 ^ 10 * n.val ≤ n.val - d.2.val := by
    have h1 := mul_le_mul_of_nonneg_left rn_gap.le (show (0 : ℝ) ≤ 8 / 10 ^ 10 by norm_num)
    have h2 := mul_le_mul_of_nonneg_left rn_lt.le (show (0 : ℝ) ≤ 9 / 10 ^ 10 by norm_num)
    have h3 : d.2.val * (9 / 10 ^ 10) ≤ n.val - d.2.val := by linarith
    have h4 : 0 ≤ n.val - d.2.val := by linarith
    nlinarith
  have rc : d.2.val < nc := lt_of_lt_of_le rn_lt n_hi
  have rr := inv_radius M nf rf n302 n_200 r_big rn_lt gap
  set R := M.mul_rn (M.div_rn d.2 (M.mul_rn n (M.sub_rn n d.2)))
    (M.add_rn float64One (lit M (1 / 10 ^ 13))) with hR
  obtain ⟨Rf, R0, R_ge⟩ := rr
  set y := d.2.val / (n.val * (n.val - d.2.val)) with hy
  have den0 : 0 < n.val * (n.val - d.2.val) := mul_pos n0 (by linarith)
  -- the quotient and the new disc
  obtain ⟨wf, w_near⟩ := hw cf nc_lo nc_201
  obtain ⟨d1, nn, -, -, reserve, md⟩ := Disc.__init__.contract M (r := R) (nonNegOrInf_of_fin Rf R0) hp'
  refine ⟨nn, md, fun _ => ?_⟩
  have rc' : d.2.val * (1 + 9 / 10 ^ 10) ≤ nc := rn_gap.le.trans n_hi
  have x_ne : x ≠ 0 := by
    intro h
    rw [h, zero_sub, norm_neg] at xc
    linarith
  refine ⟨rf, cf, rc', rc, x_ne, reserve c⁻¹ x⁻¹ (fun _ => ?_) (fun _ => ?_)⟩
  · have h1 : ‖c⁻¹‖ ≤ ‖ComplexF.val w‖ + 16 * u * ‖c⁻¹‖ := by
      have := norm_le_norm_add_norm_sub' c⁻¹ (ComplexF.val w)
      rw [norm_sub_rev] at this
      linarith
    have h2 : 16 * u * ‖c⁻¹‖ ≤ 20 * u * ‖ComplexF.val w‖ := by
      have i0 : 0 ≤ ‖c⁻¹‖ := norm_nonneg _
      have h3 : 16 / 20 * ‖c⁻¹‖ ≤ ‖ComplexF.val w‖ := by
        have h4 : 16 * u * ‖c⁻¹‖ ≤ 1 / 10 * ‖c⁻¹‖ := mul_le_mul_of_nonneg_right (by linarith) i0
        linarith
      have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 20 * u by linarith)
      linarith
    have h6 : (0 : ℝ) ≤ 2 ^ (-1000 : ℤ) := zpow_nonneg zero_le_two _
    linarith
  · have h1 := inv_pert_bound (c := c) (z := x) (r := d.2.val) c_ne x_ne r0 rc xc
    have h2 : d.2.val / (nc * (nc - d.2.val)) ≤ y := by
      refine div_le_div_of_nonneg_left r0 den0 ?_
      exact mul_le_mul n_hi (by linarith) (by linarith) nc0
    refine h1.trans (h2.trans (R_ge.trans ?_))
    exact le_mul_of_one_le_right R0 (by linarith)

/-- The centre of an inverse disc with a finite radius is not large: a sum or a product of such discs still has a
centre below the `2^1000` that `Disc.inv.contract` and `Disc.sqrt.contract` assume. -/
theorem Disc.inv.centre (M : ArithModel) {d : Disc} {x : ℂ} (made : Made d) (enc : MidRad.Encloses d x)
    (big : d.2.IsFin → ‖ComplexF.val d.1‖ ≤ (2 : ℝ) ^ (1000 : ℤ)) {out : Disc}
    (mem : (out, false) ∈ Disc.inv M d) (fin_out : out.2.IsFin) : ‖ComplexF.val out.1‖ ≤ (2 : ℝ) ^ (302 : ℤ) := by
  have hu0 := u_pos
  have hu := u_small
  obtain ⟨df, cf, -, r_lt, -, -⟩ := (Disc.inv.contract M made enc big mem).2.2 fin_out
  obtain ⟨-, -, low⟩ := made df
  have r0 : 0 ≤ d.2.val := enc.1.2 df
  set c := ComplexF.val d.1 with hc
  set nc := ‖c‖ with hnc
  have nc0 : 0 ≤ nc := norm_nonneg _
  have nc_big : nc ≤ (2 : ℝ) ^ (1000 : ℤ) := big df
  have c_ne : c ≠ 0 := fun h => by
    have : nc = 0 := by rw [hnc, h, norm_zero]
    linarith
  have nc_lo : (2 : ℝ) ^ (-301 : ℤ) ≤ nc := by
    rcases low with h | h
    · exact absurd h c_ne
    · exact half_301.trans h
  obtain ⟨s, hs, e1⟩ := Prog.mem_bind.1 mem
  obtain ⟨w, hw, e2⟩ := Prog.mem_bind.1 e1
  obtain ⟨p, hp, e3⟩ := Prog.mem_bind.1 e2
  obtain ⟨eout, eev⟩ := Prod.ext_iff.1 (Prog.mem_pure.1 e3)
  change out = p.1 at eout
  have ev := Bool.or_eq_false_iff.1 eev.symm
  have sf : s.IsFin := hs.2.1 cf (big df)
  obtain ⟨s_lo, s_hi⟩ := made_modulus made df hs sf
  have s0 : 0 ≤ s.val := hs.1.2 sf
  set n := M.mul_rn s (M.sub_rn float64One (lit M (2 / 10 ^ 15))) with hn
  have two15 := lit_pm M (x := 2 / 10 ^ 15)
    (le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1000 : ℤ) ≤ -60)) (by norm_num)) (by norm_num)
  set f := lit M (2 / 10 ^ 15) with hf
  have f_small : f.val ≤ 1 / 10 ^ 14 := two15.2.2.trans (by unfold u; norm_num)
  have f0 : 0 ≤ f.val := le_trans (mul_nonneg (by linarith) (by norm_num)) two15.2.1
  have one : float64One.IsFin := trivial
  obtain ⟨k2f, k2_lo, k2_hi⟩ := sub_pm M one two15.1 (by rw [val_float64One]; linarith)
    (by rw [val_float64One]; exact le_big (by linarith))
  rw [val_float64One] at k2_lo k2_hi
  set k2 := M.sub_rn float64One f with hk2
  have k2_b : 99 / 100 ≤ k2.val ∧ k2.val ≤ 101 / 100 := by
    constructor
    · refine le_trans ?_ k2_lo
      have := mul_le_mul (show 999 / 1000 ≤ 1 - u by linarith) (show 999 / 1000 ≤ 1 - f.val by linarith)
        (by norm_num) (by linarith)
      linarith
    · refine k2_hi.trans ?_
      have := mul_le_mul (show 1 + u ≤ 1001 / 1000 by linarith) (show 1 - f.val ≤ 1 by linarith)
        (by linarith) (by norm_num)
      linarith
  have s_pos : (2 : ℝ) ^ (-302 : ℤ) ≤ s.val := by
    refine le_trans ?_ s_lo
    have h1 := mul_le_mul (show 1 / 2 ≤ 1 - 51 / 10 * u by linarith) nc_lo (zpow_nonneg zero_le_two _)
      (by linarith)
    refine le_trans ?_ h1
    rw [show (-302 : ℤ) = -1 + -301 by norm_num, zpow_add₀ two_ne_zero]
    norm_num
  have sk_lo : (2 : ℝ) ^ (-303 : ℤ) ≤ s.val * k2.val := by
    have h1 := mul_le_mul s_pos (show 1 / 2 ≤ k2.val by linarith [k2_b.1]) (by norm_num) s0
    refine le_trans ?_ h1
    rw [show (-303 : ℤ) = -302 + -1 by norm_num, zpow_add₀ two_ne_zero]
    norm_num
  have s_le : s.val ≤ 2 * nc := by
    refine s_hi.trans (mul_le_mul_of_nonneg_right (by linarith) nc0)
  have sk_hi : s.val * k2.val ≤ (2 : ℝ) ^ (1003 : ℤ) := by
    have h1 := mul_le_mul s_le (show k2.val ≤ 2 by linarith [k2_b.2]) (by linarith [k2_b.1]) (by linarith)
    have h2 : (2 : ℝ) ^ (1003 : ℤ) = 8 * 2 ^ (1000 : ℤ) := by
      rw [show (1003 : ℤ) = 3 + 1000 by norm_num, zpow_add₀ two_ne_zero]; norm_num
    have h3 : (0 : ℝ) ≤ 2 ^ (1000 : ℤ) := zpow_nonneg zero_le_two _
    rw [h2]
    generalize (2 : ℝ) ^ (1000 : ℤ) = T at nc_big h3 ⊢
    linarith
  have nfin : n.IsFin ∧ (1 - u) * (s.val * k2.val) ≤ n.val ∧ n.val ≤ (1 + u) * (s.val * k2.val) := by
    have h0 : 0 ≤ s.val * k2.val := le_trans (zpow_nonneg zero_le_two _) sk_lo
    have om : |M.rn (s.val * k2.val)| ≤ omegaMax :=
      abs_rn_le_of_abs_le M isFloat64Unbounded_omegaMax (by
        rw [abs_of_nonneg h0]; exact sk_hi.trans (two_zpow_le_omegaMax (by norm_num)))
    have g : n.IsFin := by
      rw [hn]; exact (mul_rn_isFin_iff M).2 ⟨sf, k2f, om⟩
    have v : n.val = M.rn (s.val * k2.val) := mul_rn_val M g
    rw [v]
    exact ⟨g, rn_pm M (le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1022 : ℤ) ≤ -303)) sk_lo)⟩
  obtain ⟨nf, n_lo0, n_hi0⟩ := nfin
  obtain ⟨n_lo, -⟩ := inv_modulus s0 nc0 s_lo s_hi two15.2.1 f_small k2_b.1 k2_lo k2_hi n_lo0 n_hi0
  have n_200 : n.val ≤ (2 : ℝ) ^ (200 : ℤ) := by
    have h := ev.1
    simp only [disc_event_div, decide_eq_false_iff_not] at h
    exact le_of_not_gt fun g => h ⟨nf, g⟩
  have nc_201 : nc ≤ (2 : ℝ) ^ (201 : ℤ) := by
    have h1 : 1 / 2 * nc ≤ (1 - 100 * u) * nc := mul_le_mul_of_nonneg_right (by linarith) nc0
    have h2 : (2 : ℝ) ^ (201 : ℤ) = 2 * 2 ^ (200 : ℤ) := by
      rw [show (201 : ℤ) = 1 + 200 by norm_num, zpow_add₀ two_ne_zero, zpow_one]
    linarith
  obtain ⟨-, near⟩ := hw cf nc_lo nc_201
  have pc : p.1.1 = w := by
    unfold Disc.__init__ at hp
    obtain ⟨t, -, h⟩ := Prog.mem_bind.1 hp
    rw [Prog.mem_pure] at h
    rw [h]
  have eo : ComplexF.val out.1 = ComplexF.val w := by rw [eout, pc]
  rw [eo]
  have inv_le : ‖c⁻¹‖ ≤ (2 : ℝ) ^ (301 : ℤ) := by
    rw [norm_inv, ← hnc]
    refine (inv_anti₀ (zpow_pos two_pos _) nc_lo).trans (le_of_eq ?_)
    rw [← zpow_neg]; norm_num
  have h1 : ‖ComplexF.val w‖ ≤ ‖c⁻¹‖ + ‖ComplexF.val w - c⁻¹‖ := by
    have := norm_add_le c⁻¹ (ComplexF.val w - c⁻¹)
    rwa [add_sub_cancel] at this
  have h2 : 16 * u * ‖c⁻¹‖ ≤ ‖c⁻¹‖ := by
    have := mul_le_mul_of_nonneg_right (show 16 * u ≤ 1 by linarith) (norm_nonneg c⁻¹); linarith
  have h3 : (2 : ℝ) ^ (302 : ℤ) = 2 ^ (301 : ℤ) + 2 ^ (301 : ℤ) := by
    rw [show (302 : ℤ) = 1 + 301 by norm_num, zpow_add₀ two_ne_zero, zpow_one, two_mul]
  have near' : ‖ComplexF.val w - c⁻¹‖ ≤ 16 * u * ‖c⁻¹‖ := by
    rw [hc]
    exact near
  calc ‖ComplexF.val w‖ ≤ ‖c⁻¹‖ + ‖ComplexF.val w - c⁻¹‖ := h1
    _ ≤ ‖c⁻¹‖ + ‖c⁻¹‖ := add_le_add le_rfl (near'.trans h2)
    _ ≤ (2 : ℝ) ^ (301 : ℤ) + (2 : ℝ) ^ (301 : ℤ) := add_le_add inv_le inv_le
    _ = (2 : ℝ) ^ (302 : ℤ) := h3.symm

/-! ### `Disc.sqrt` -/

/-- PyTorch's root of a complex number with positive real part, as this page assumes it (L1). -/
def torch.csqrt (c : ComplexF) : Prog ComplexF := Prog.any fun w =>
  ComplexF.IsFin c → 0 < (ComplexF.val c).re → (2 : ℝ) ^ (-301 : ℤ) ≤ ‖ComplexF.val c‖ →
    ‖ComplexF.val c‖ ≤ 2 ^ (201 : ℤ) → ComplexF.IsFin w ∧
      ‖ComplexF.val w - OutsideFactsV3.csqrtExact (ComplexF.val c)‖ ≤
        16 * u * ‖OutsideFactsV3.csqrtExact (ComplexF.val c)‖

theorem torch.exists_csqrt (c : ComplexF) : ∃ w, w ∈ torch.csqrt c := by
  obtain ⟨M⟩ := arith_exists
  by_cases h : 0 < (ComplexF.val c).re ∧ (2 : ℝ) ^ (-301 : ℤ) ≤ ‖ComplexF.val c‖ ∧ ‖ComplexF.val c‖ ≤ 2 ^ (201 : ℤ)
  swap
  · exact ⟨(float64Zero, float64Zero), fun _ a b c => absurd ⟨a, b, c⟩ h⟩
  obtain ⟨re, lo, hi⟩ := h
  have nrm := (csqrtExact_sq_and_re re).2.2.1
  obtain ⟨w, wf, near⟩ := near_complex M (z := OutsideFactsV3.csqrtExact (ComplexF.val c)) (by
      rw [nrm, Real.sqrt_le_left (zpow_nonneg zero_le_two _), sq, ← zpow_add₀ two_ne_zero]
      exact hi.trans (zpow_le_zpow_right₀ one_le_two (by norm_num))) (by
      rw [nrm]
      refine Real.le_sqrt_of_sq_le ?_
      rw [sq, ← zpow_add₀ two_ne_zero]
      exact le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num)) lo)
  exact ⟨w, fun _ _ _ _ => ⟨wf, near⟩⟩

/-- `clamp(max=1)` of PyTorch. -/
noncomputable def clampMax1 (x : Float64Val) : Float64Val :=
  open Classical in if Float64Val.lt float64One x then float64One else x

open Classical in
/-- The radius that line 206 passes to the new disc: `spread` where the disc stays right of 0, else infinite. -/
noncomputable def Disc.sqrt.radius (M : ArithModel) (d : Disc) (spread : Float64Val) : Float64Val :=
  if Float64Val.lt (M.mul_rn d.2 (M.add_rn float64One (lit M (1 / 10 ^ 9)))) d.1.1 then spread else .posInf

/-- `Disc.sqrt` (lines 200-207): the disc and whether the monitor counted an event, here or in `__init__`. -/
noncomputable def Disc.sqrt (M : ArithModel) (d : Disc) : Prog (Disc × Bool) := do
  let s ← torch.cabs d.1
  let root ← torch.csqrt d.1
  let a1 ← torch.cabs root
  let a2 ← torch.cabs root
  let p := clampMax1 (M.div_rn d.2 s)
  let spread := M.add_rn
    (M.mul_rn (M.mul_rn a1 (M.sub_rn float64One (M.sqrt_rn (M.sub_rn float64One p))))
      (M.add_rn float64One (lit M (1 / 10 ^ 9))))
    (M.mul_rn (lit M (1 / 10 ^ 14)) a2)
  let q ← Disc.__init__ M root (Disc.sqrt.radius M d spread)
  pure (q.1, disc_event_div s || q.2)

theorem Disc.sqrt.exists_result (M : ArithModel) (d : Disc) : ∃ p, p ∈ Disc.sqrt M d :=
  Prog.exists_bind (torch.exists_cabs _) fun _ _ => Prog.exists_bind (torch.exists_csqrt _) fun _ _ =>
    Prog.exists_bind (torch.exists_cabs _) fun _ _ => Prog.exists_bind (torch.exists_cabs _) fun _ _ =>
      Prog.exists_bind (Disc.__init__.exists_result M _ _) fun _ _ => Prog.exists_pure _

/-- The modulus of the root of line 203, against the modulus `σ` of the exact root. -/
private lemma sqrt_mod {w : ComplexF} {a : Float64Val} {σ A : ℝ} (ha : a ∈ torch.cabs w) (wf : ComplexF.IsFin w)
    (σ0 : 0 < σ) (hA : A = (1 - 22 * u) * σ)
    (nw_b : (1 - 16 * u) * σ ≤ ‖ComplexF.val w‖ ∧ ‖ComplexF.val w‖ ≤ (1 + 16 * u) * σ)
    (nw_lo : (2 : ℝ) ^ (-152 : ℤ) ≤ ‖ComplexF.val w‖) (nw_hi : ‖ComplexF.val w‖ ≤ (2 : ℝ) ^ (102 : ℤ)) :
    a.IsFin ∧ A ≤ a.val ∧ a.val ≤ (2 : ℝ) ^ (103 : ℤ) := by
  have hu0 := u_pos
  have hu := u_small
  set nw := ‖ComplexF.val w‖ with hnw
  have af : a.IsFin := ha.2.1 wf (nw_hi.trans (zpow_le_zpow_right₀ one_le_two (by norm_num)))
  obtain ⟨-, -, rel, -⟩ := ha.2.2 af
  have h1 := abs_le.1 (rel (le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-301 : ℤ) ≤ -152)) nw_lo))
  rw [← hnw] at h1
  have c1 : 0 ≤ 1 - 51 / 10 * u := by linarith
  refine ⟨af, ?_, ?_⟩
  · have h2 := mul_le_mul_of_nonneg_left nw_b.1 c1
    have h3 : A ≤ (1 - 51 / 10 * u) * ((1 - 16 * u) * σ) := by
      have e : (1 - 51 / 10 * u) * ((1 - 16 * u) * σ) = ((1 - 51 / 10 * u) * (1 - 16 * u)) * σ := by ring
      rw [e, hA]
      refine mul_le_mul_of_nonneg_right ?_ σ0.le
      unfold u; norm_num
    linarith [h1.1]
  · have h2 : a.val ≤ 2 * nw := by
      have : 51 / 10 * u * nw ≤ nw := by
        have := mul_le_mul_of_nonneg_right (show 51 / 10 * u ≤ 1 by linarith) (norm_nonneg (ComplexF.val w))
        rw [← hnw] at this; linarith
      linarith [h1.2]
    rw [show (103 : ℤ) = 1 + 102 by norm_num, zpow_add₀ two_ne_zero, zpow_one]
    linarith

/-- The number `1 - √(1 - p)` of lines 202-204, with `p` the held `r/|c|`. -/
private lemma sqrt_gap (M : ArithModel) {r s : Float64Val} {nc : ℝ} (rf : r.IsFin) (sf : s.IsFin)
    (s_lo : (1 - 51 / 10 * u) * nc ≤ s.val) (s_hi : s.val ≤ (1 + 51 / 10 * u) * nc)
    (nc_lo : (2 : ℝ) ^ (-301 : ℤ) ≤ nc) (s_200 : s.val ≤ (2 : ℝ) ^ (200 : ℤ))
    (r_big : (2 : ℝ) ^ (-466 : ℤ) ≤ r.val) (rnc : r.val * (1 + 9 / 10 ^ 10) < nc) :
    let b := M.sub_rn float64One (M.sqrt_rn (M.sub_rn float64One (clampMax1 (M.div_rn r s))))
    b.IsFin ∧ 0 ≤ b.val ∧ b.val ≤ 2 ∧ 0 ≤ 1 - Real.sqrt (1 - r.val / nc) ∧
      1 - Real.sqrt (1 - r.val / nc) ≤ 1 ∧
      (1 - Real.sqrt (1 - r.val / nc)) * (1 - 1 / 10 ^ 10) - 4 * u ≤ b.val := by
  intro b'
  have hu0 := u_pos
  have hu := u_small
  have r0 : 0 ≤ r.val := le_trans (zpow_nonneg zero_le_two _) r_big
  have nc_pos : 0 < nc := lt_of_lt_of_le (zpow_pos two_pos _) nc_lo
  have nc0 : 0 ≤ nc := nc_pos.le
  have s0 : 0 < s.val := lt_of_lt_of_le (mul_pos (by linarith) nc_pos) s_lo
  set p0 := M.div_rn r s with hp0
  -- p
  set y := r.val / nc with hy
  have y0 : 0 ≤ y := div_nonneg r0 nc0
  have y9 : y * (1 + 9 / 10 ^ 10) < 1 := by
    rw [hy, div_mul_eq_mul_div, div_lt_one nc_pos]; exact rnc
  have y1 : y < 1 := by
    have : 0 ≤ y * (9 / 10 ^ 10) := mul_nonneg y0 (by norm_num)
    linarith
  have gapy : 8 / 10 ^ 10 ≤ 1 - y := by
    by_contra h
    have h1 := mul_lt_mul_of_pos_right (show 1 - 8 / 10 ^ 10 < y by linarith [lt_of_not_ge h])
      (show (0 : ℝ) < 1 + 9 / 10 ^ 10 by norm_num)
    have h2 : (1 : ℝ) ≤ (1 - 8 / 10 ^ 10) * (1 + 9 / 10 ^ 10) := by norm_num
    linarith
  have r_s_hi : r.val / s.val ≤ y * (1 + 6 * u) := by
    rw [div_le_iff₀ s0, hy]
    have h1 : nc ≤ (1 + 6 * u) * s.val := by
      have h2 := mul_le_mul_of_nonneg_left s_lo (show (0 : ℝ) ≤ 1 + 6 * u by linarith)
      have h3 : nc ≤ (1 + 6 * u) * ((1 - 51 / 10 * u) * nc) := by
        have e : (1 + 6 * u) * ((1 - 51 / 10 * u) * nc) = ((1 + 6 * u) * (1 - 51 / 10 * u)) * nc := by ring
        rw [e]
        refine le_mul_of_one_le_left nc0 ?_
        unfold u; norm_num
      linarith
    have h4 := mul_le_mul_of_nonneg_left h1 (div_nonneg r0 nc0)
    have e1 : r.val / nc * nc = r.val := div_mul_cancel₀ _ nc_pos.ne'
    have e2 : r.val / nc * ((1 + 6 * u) * s.val) = r.val / nc * (1 + 6 * u) * s.val := by ring
    linarith
  have r_s_lo : y * (1 - 6 * u) ≤ r.val / s.val := by
    rw [le_div_iff₀ s0, hy]
    have h1 : (1 - 6 * u) * s.val ≤ nc := by
      have h2 := mul_le_mul_of_nonneg_left s_hi (show (0 : ℝ) ≤ 1 - 6 * u by linarith)
      have h3 : (1 - 6 * u) * ((1 + 51 / 10 * u) * nc) ≤ nc := by
        have e : (1 - 6 * u) * ((1 + 51 / 10 * u) * nc) = ((1 - 6 * u) * (1 + 51 / 10 * u)) * nc := by ring
        rw [e]
        refine mul_le_of_le_one_left nc0 ?_
        unfold u; norm_num
      linarith
    have h4 := mul_le_mul_of_nonneg_left h1 (div_nonneg r0 nc0)
    have e1 : r.val / nc * nc = r.val := div_mul_cancel₀ _ nc_pos.ne'
    have e2 : r.val / nc * (1 - 6 * u) * s.val = r.val / nc * ((1 - 6 * u) * s.val) := by ring
    linarith
  have rs_big : (2 : ℝ) ^ (-700 : ℤ) ≤ r.val / s.val := by
    rw [le_div_iff₀ s0]
    refine le_trans ?_ r_big
    have h1 := mul_le_mul_of_nonneg_left s_200 (show (0 : ℝ) ≤ 2 ^ (-700 : ℤ) from zpow_nonneg zero_le_two _)
    rw [← zpow_add₀ two_ne_zero] at h1
    exact h1.trans (zpow_le_zpow_right₀ one_le_two (by norm_num))
  have rs_le : r.val / s.val ≤ 2 := by
    refine r_s_hi.trans ?_
    have h1 := mul_le_mul y1.le (show 1 + 6 * u ≤ 2 by linarith) (by linarith) zero_le_one
    linarith
  obtain ⟨p0f, p0_lo0, p0_hi0⟩ := div_pm M rf sf s0.ne' (le_trans (two_neg (by norm_num)) rs_big)
    (le_big (by linarith))
  rw [← hp0] at p0f p0_lo0 p0_hi0
  have p_hi : p0.val ≤ y * (1 + 8 * u) := by
    refine p0_hi0.trans ((mul_le_mul_of_nonneg_left r_s_hi (by linarith)).trans ?_)
    have e : (1 + u) * (y * (1 + 6 * u)) = y * ((1 + u) * (1 + 6 * u)) := by ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ y0
    unfold u; norm_num
  have p_lo : y * (1 - 7 * u) ≤ p0.val := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left r_s_lo (show (0 : ℝ) ≤ 1 - u by linarith)).trans p0_lo0)
    have e : (1 - u) * (y * (1 - 6 * u)) = y * ((1 - u) * (1 - 6 * u)) := by ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ y0
    unfold u; norm_num
  have p00 : 0 ≤ p0.val := le_trans (mul_nonneg y0 (by linarith)) p_lo
  have p01 : p0.val < 1 := by
    refine lt_of_le_of_lt p_hi (lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ y0) y9)
    unfold u; norm_num
  have one : float64One.IsFin := trivial
  have cl : clampMax1 p0 = p0 := by
    unfold clampMax1
    rw [if_neg]
    intro lt
    obtain ⟨v, hv, e⟩ := exists_finite_of_isFin p0f
    have : (1 : ℝ) < p0.val := by rw [e] at lt ⊢; exact lt
    linarith
  obtain ⟨qf, q_lo, q_hi⟩ := sub_pm M one p0f (by rw [val_float64One]; linarith)
    (by rw [val_float64One]; exact le_big (by linarith))
  rw [val_float64One] at q_lo q_hi
  set q := M.sub_rn float64One p0 with hq
  have q0 : 0 ≤ q.val := le_trans (mul_nonneg (by linarith) (by linarith)) q_lo
  have q1 : q.val ≤ 1 := by
    have h1 := sub_rn_val M qf
    rw [val_float64One] at h1
    change q.val = M.rn (1 - p0.val) at h1
    rw [h1]; exact rn_le_of_le M isFloat64Unbounded_one (by linarith)
  have sq1 : Real.sqrt q.val ≤ 1 := by rw [Real.sqrt_le_one]; exact q1
  obtain ⟨tf, tv⟩ := fsqrt M qf q0 (le_big (sq1.trans (by norm_num)))
  set t := M.sqrt_rn q with ht
  have t1 : t.val ≤ 1 := by rw [tv]; exact rn_le_of_le M isFloat64Unbounded_one sq1
  have t0 : 0 ≤ t.val := by rw [tv]; exact rn_nonneg M (Real.sqrt_nonneg _)
  have t_le : t.val ≤ (1 + u) ^ 2 * Real.sqrt (1 - p0.val) := by
    have h1 := rn_rel_err M (sqrt_normal (isFloat64Unbounded_val qf) q0)
    rw [← tv, abs_of_nonneg (Real.sqrt_nonneg _), abs_le] at h1
    have h2 : Real.sqrt q.val ≤ (1 + u) * Real.sqrt (1 - p0.val) := by
      rw [Real.sqrt_le_left (mul_nonneg (by linarith) (Real.sqrt_nonneg _)), mul_pow,
        Real.sq_sqrt (by linarith)]
      refine q_hi.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
      rw [sq]
      exact le_mul_of_one_le_left (by linarith) (by linarith)
    have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 1 + u by linarith)
    have e : (1 + u) * ((1 + u) * Real.sqrt (1 - p0.val)) = (1 + u) ^ 2 * Real.sqrt (1 - p0.val) := by ring
    linarith [h1.2]
  obtain ⟨bf, b_lo, b_hi⟩ := sub_pm M one tf (by rw [val_float64One]; linarith)
    (by rw [val_float64One]; exact le_big (by linarith))
  rw [val_float64One] at b_lo b_hi
  set b := M.sub_rn float64One t with hb
  have b0 : 0 ≤ b.val := le_trans (mul_nonneg (by linarith) (by linarith)) b_lo
  have b2 : b.val ≤ 2 := by
    refine b_hi.trans ?_
    have h1 := mul_le_mul (show 1 + u ≤ 2 by linarith) (show 1 - t.val ≤ 1 by linarith) (by linarith) zero_le_two
    linarith
  set fy := 1 - Real.sqrt (1 - y) with hfy
  have sy0 : 0 ≤ Real.sqrt (1 - y) := Real.sqrt_nonneg _
  have sy1 : Real.sqrt (1 - y) ≤ 1 := by rw [Real.sqrt_le_one]; linarith
  have sy2 : Real.sqrt (1 - y) ^ 2 = 1 - y := Real.sq_sqrt (by linarith)
  have sy_lo : 28 / 10 ^ 6 ≤ Real.sqrt (1 - y) := by
    refine Real.le_sqrt_of_sq_le (le_trans (by norm_num) gapy)
  have sy_pos : 0 < Real.sqrt (1 - y) := lt_of_lt_of_le (by norm_num) sy_lo
  have fy_y : y / 2 ≤ fy := by
    have h1 : Real.sqrt (1 - y) ≤ 1 - y / 2 := by
      rw [Real.sqrt_le_left (by linarith)]
      have := sq_nonneg (y / 2)
      have e : (1 - y / 2) ^ 2 = 1 - y + (y / 2) ^ 2 := by ring
      linarith
    rw [hfy]; linarith
  have fy0 : 0 ≤ fy := le_trans (by linarith) fy_y
  have fy1 : fy ≤ 1 := by rw [hfy]; linarith
  have b_ge : fy * (1 - 1 / 10 ^ 10) - 4 * u ≤ b.val := by
    set sy := Real.sqrt (1 - y) with hsy
    set δ := 7 * u * y / (2 * sy) with hδ
    have δ0 : 0 ≤ δ := div_nonneg (mul_nonneg (by linarith) y0) (by linarith)
    have root : Real.sqrt (1 - p0.val) ≤ sy + δ := by
      rw [Real.sqrt_le_left (add_nonneg sy0 δ0)]
      have e1 : 2 * sy * δ = 7 * u * y := by
        rw [hδ]; field_simp
      have e2 : (sy + δ) ^ 2 = sy ^ 2 + 2 * sy * δ + δ ^ 2 := by ring
      have := sq_nonneg δ
      linarith
    have δ_le : δ ≤ fy * (1 / 10 ^ 10) := by
      rw [hδ, div_le_iff₀ (by linarith)]
      have h1 : 7 * u * y ≤ 14 * u * fy := by
        have := mul_le_mul_of_nonneg_left fy_y (show 0 ≤ 14 * u by linarith)
        linarith
      have h2 : 14 * u ≤ 1 / 10 ^ 10 * (2 * (28 / 10 ^ 6)) := by unfold u; norm_num
      have h3 := mul_le_mul_of_nonneg_right h2 fy0
      have h4 := mul_le_mul_of_nonneg_left sy_lo (mul_nonneg fy0 (show (0 : ℝ) ≤ 2 / 10 ^ 10 by norm_num))
      linarith
    have rp1 : Real.sqrt (1 - p0.val) ≤ 1 := by rw [Real.sqrt_le_one]; linarith
    have rp0 : 0 ≤ Real.sqrt (1 - p0.val) := Real.sqrt_nonneg _
    have t_le' : t.val ≤ Real.sqrt (1 - p0.val) + 21 / 10 * u := by
      refine t_le.trans ?_
      have h1 : (1 + u) ^ 2 ≤ 1 + 21 / 10 * u := by
        have : u * u ≤ u * (1 / 10) := mul_le_mul_of_nonneg_left (by linarith) hu0.le
        have e : (1 + u) ^ 2 = 1 + 2 * u + u * u := by ring
        linarith
      have h2 := mul_le_mul_of_nonneg_right h1 rp0
      have h3 := mul_le_mul_of_nonneg_left rp1 (show 0 ≤ 21 / 10 * u by linarith)
      linarith
    have h1 : fy - δ - 21 / 10 * u ≤ 1 - t.val := by rw [hfy]; linarith
    have h2 : (1 - t.val) - u ≤ (1 - u) * (1 - t.val) := by
      have h3 := mul_le_mul_of_nonneg_left (show 1 - t.val ≤ 1 by linarith) hu0.le
      linarith
    linarith
  have eb : b' = b := by
    change M.sub_rn float64One (M.sqrt_rn (M.sub_rn float64One (clampMax1 p0))) = b
    rw [cl]
  rw [eb]
  exact ⟨bf, b0, b2, fy0, fy1, b_ge⟩

/-- The radius `spread` of lines 204-205 is at least `σ·(1 - √(1 - p))`. -/
private lemma sqrt_spread (M : ArithModel) {a1 a2 b k1 : Float64Val} {σ fy A : ℝ} (a1f : a1.IsFin) (a2f : a2.IsFin)
    (bf : b.IsFin) (k1f : k1.IsFin) (σ0 : 0 < σ) (hA : A = (1 - 22 * u) * σ) (A_lo : (2 : ℝ) ^ (-152 : ℤ) ≤ A)
    (a1_lo : A ≤ a1.val) (a1_hi : a1.val ≤ (2 : ℝ) ^ (103 : ℤ)) (a2_lo : A ≤ a2.val)
    (a2_hi : a2.val ≤ (2 : ℝ) ^ (103 : ℤ)) (b0 : 0 ≤ b.val) (b2 : b.val ≤ 2) (fy0 : 0 ≤ fy) (fy1 : fy ≤ 1)
    (b_ge : fy * (1 - 1 / 10 ^ 10) - 4 * u ≤ b.val) (k1b : 1 + 99 / 10 ^ 11 ≤ k1.val) (k1_hi : k1.val ≤ 11 / 10) :
    let spread := M.add_rn (M.mul_rn (M.mul_rn a1 b) k1) (M.mul_rn (lit M (1 / 10 ^ 14)) a2)
    spread.IsFin ∧ 0 ≤ spread.val ∧ σ * fy ≤ spread.val := by
  intro spread
  have hspread : spread = M.add_rn (M.mul_rn (M.mul_rn a1 b) k1) (M.mul_rn (lit M (1 / 10 ^ 14)) a2) := rfl
  have hu0 := u_pos
  have hu := u_small
  have A0 : 0 < A := lt_of_lt_of_le (zpow_pos two_pos _) A_lo
  have k10 : 0 ≤ k1.val := le_trans (by norm_num) k1b
  -- the three products and the sum
  have a1_0 : 0 ≤ a1.val := A0.le.trans a1_lo
  have a2_0 : 0 ≤ a2.val := A0.le.trans a2_lo
  have p103 : (0 : ℝ) ≤ 2 ^ (103 : ℤ) := zpow_nonneg zero_le_two _
  have h103 : (2 : ℝ) ^ (103 : ℤ) * 16 ≤ 2 ^ (1000 : ℤ) := by
    rw [show (2 : ℝ) ^ (103 : ℤ) * 16 = 2 ^ (107 : ℤ) by
      rw [show (107 : ℤ) = 103 + 4 by norm_num, zpow_add₀ two_ne_zero 103]; norm_num]
    exact zpow_le_zpow_right₀ one_le_two (by norm_num)
  have ab_hi : a1.val * b.val ≤ 2 ^ (103 : ℤ) * 2 := mul_le_mul a1_hi b2 b0 p103
  have ab0 : 0 ≤ a1.val * b.val := mul_nonneg a1_0 b0
  obtain ⟨m1f, m1v⟩ := fmul M a1f bf (by
    rw [abs_of_nonneg ab0]
    exact (ab_hi.trans (mul_le_mul_of_nonneg_left (by norm_num) p103)).trans h103)
  set m1 := M.mul_rn a1 b with hm1
  have m10 : 0 ≤ m1.val := by rw [m1v]; exact rn_nonneg M ab0
  have m1_hi : m1.val ≤ 2 ^ (103 : ℤ) * 4 := by
    rw [m1v]
    refine (rn_mono M ab_hi).trans ?_
    rw [rn_of_unbounded M (by
      rw [show (2 : ℝ) ^ (103 : ℤ) * 2 = 2 ^ (104 : ℤ) by
        rw [show (104 : ℤ) = 103 + 1 by norm_num, zpow_add₀ two_ne_zero 103, zpow_one]]
      exact isFloat64Unbounded_zpow (by norm_num))]
    linarith
  have m1k_hi : m1.val * k1.val ≤ 2 ^ (103 : ℤ) * 8 := by
    have := mul_le_mul m1_hi (show k1.val ≤ 2 by linarith) k10 (mul_nonneg p103 (by norm_num))
    linarith
  have m1k0 : 0 ≤ m1.val * k1.val := mul_nonneg m10 k10
  obtain ⟨m2f, m2v⟩ := fmul M m1f k1f (by
    rw [abs_of_nonneg m1k0]
    exact (m1k_hi.trans (mul_le_mul_of_nonneg_left (by norm_num) p103)).trans h103)
  set m2 := M.mul_rn m1 k1 with hm2
  have m20 : 0 ≤ m2.val := by rw [m2v]; exact rn_nonneg M m1k0
  obtain ⟨gf, g_lo, g_hi⟩ := c14 M
  set g := lit M (1 / 10 ^ 14 : ℝ) with hg
  have g0 : 0 ≤ g.val := le_trans (mul_nonneg (by linarith) (by norm_num)) g_lo
  have ga_hi : g.val * a2.val ≤ 2 ^ (103 : ℤ) := by
    have := mul_le_mul (g_hi.trans (by norm_num : (1 : ℝ) / 10 ^ 13 ≤ 1)) a2_hi a2_0 zero_le_one
    linarith
  have ga0 : 0 ≤ g.val * a2.val := mul_nonneg g0 a2_0
  obtain ⟨m3f, m3v⟩ := fmul M gf a2f (by
    rw [abs_of_nonneg ga0]
    exact (ga_hi.trans (le_mul_of_one_le_right p103 (by norm_num))).trans h103)
  set m3 := M.mul_rn g a2 with hm3
  have m30 : 0 ≤ m3.val := by rw [m3v]; exact rn_nonneg M ga0
  have m2_hi : m2.val ≤ 2 ^ (103 : ℤ) * 8 := by
    rw [m2v]
    refine (rn_mono M m1k_hi).trans ?_
    rw [rn_of_unbounded M (by
      rw [show (2 : ℝ) ^ (103 : ℤ) * 8 = 2 ^ (106 : ℤ) by
        rw [show (106 : ℤ) = 103 + 3 by norm_num, zpow_add₀ two_ne_zero 103]; norm_num]
      exact isFloat64Unbounded_zpow (by norm_num))]
  have m3_hi : m3.val ≤ 2 ^ (103 : ℤ) := by
    rw [m3v]
    refine (rn_mono M ga_hi).trans ?_
    rw [rn_of_unbounded M (isFloat64Unbounded_zpow (by norm_num))]
  obtain ⟨spf, spv⟩ := fadd M m2f m3f (by
    rw [abs_of_nonneg (add_nonneg m20 m30)]
    refine (add_le_add m2_hi m3_hi).trans (le_trans ?_ h103)
    exact (add_le_add le_rfl (le_mul_of_one_le_right p103 (by norm_num : (1 : ℝ) ≤ 8))).trans
      (le_of_eq (by ring)))
  rw [← hspread] at spf spv
  have sp0 : 0 ≤ spread.val := by rw [spv]; exact rn_nonneg M (add_nonneg m20 m30)
  have sp_ge : σ * fy ≤ spread.val := by
    have sp_lo : (1 - u) * (m2.val + m3.val) ≤ spread.val := by
      have h := rn_add_err M (a := m2.val) (b := m3.val) (isFloat64Unbounded_val m2f) (isFloat64Unbounded_val m3f)
      rw [← spv, abs_of_nonneg (add_nonneg m20 m30), abs_le] at h
      linarith [h.1]
    set X := fy * (1 - 1 / 10 ^ 10) - 4 * u with hX
    have m1_lo : (1 - u) * (A * X) - etaMin / 2 ≤ m1.val := by
      have h1 := (abs_le.1 (abs_rn_sub_le_of_nonneg M ab0)).1
      rw [← m1v] at h1
      have h2 : A * X ≤ a1.val * b.val := by
        rcases le_total 0 X with hX0 | hX0
        · exact mul_le_mul a1_lo b_ge hX0 a1_0
        · exact (mul_nonpos_of_nonneg_of_nonpos A0.le hX0).trans ab0
      have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 1 - u by linarith)
      linarith
    have m2_lo : (1 - u) * (k1.val * m1.val) - etaMin / 2 ≤ m2.val := by
      have h1 := (abs_le.1 (abs_rn_sub_le_of_nonneg M m1k0)).1
      rw [← m2v] at h1
      linarith
    have m3_lo : (1 - u) * ((1 - u) * (1 / 10 ^ 14) * A) - etaMin / 2 ≤ m3.val := by
      have h1 := (abs_le.1 (abs_rn_sub_le_of_nonneg M ga0)).1
      rw [← m3v] at h1
      have h2 := mul_le_mul g_lo a2_lo A0.le g0
      have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 1 - u by linarith)
      linarith
    have η0 : 0 ≤ etaMin := etaMin_pos.le
    have η : 4 * etaMin ≤ u * A := by
      have h1 : 4 * etaMin ≤ u * (2 : ℝ) ^ (-152 : ℤ) := by
        have h2 := eta_le (-154) (by norm_num)
        have h3 : (2 : ℝ) ^ (-154 : ℤ) = 2 ^ (-152 : ℤ) * (1 / 4) := by
          rw [show (-154 : ℤ) = -152 + -2 by norm_num, zpow_add₀ two_ne_zero]; norm_num [zpow_neg]
        rw [h3] at h2
        exact (mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 4)).trans (le_of_eq (by ring))
      exact h1.trans (mul_le_mul_of_nonneg_left A_lo hu0.le)
    have k1_2 : k1.val ≤ 2 := by linarith
    have m2_lo' : (1 - u) ^ 2 * (k1.val * (A * X)) - 2 * etaMin ≤ m2.val := by
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left m1_lo k10) (show (0 : ℝ) ≤ 1 - u by linarith)
      have h2 : (1 - u) * (k1.val * (etaMin / 2)) ≤ etaMin := by
        have h3 := mul_le_mul_of_nonneg_right k1_2 (show 0 ≤ etaMin / 2 by linarith)
        have h4 := mul_le_of_le_one_left (mul_nonneg k10 (show 0 ≤ etaMin / 2 by linarith))
          (show 1 - u ≤ 1 by linarith)
        linarith
      have e : (1 - u) * (k1.val * ((1 - u) * (A * X) - etaMin / 2))
          = (1 - u) ^ 2 * (k1.val * (A * X)) - (1 - u) * (k1.val * (etaMin / 2)) := by ring
      linarith
    have total : (1 - u) ^ 3 * (k1.val * (A * X)) + (1 - u) ^ 3 * (1 / 10 ^ 14) * A - 3 * etaMin ≤ spread.val := by
      refine le_trans ?_ sp_lo
      have h1 := mul_le_mul_of_nonneg_left (add_le_add m2_lo' m3_lo) (show (0 : ℝ) ≤ 1 - u by linarith)
      refine le_trans ?_ h1
      have e : (1 - u) * ((1 - u) ^ 2 * (k1.val * (A * X)) - 2 * etaMin
            + ((1 - u) * ((1 - u) * (1 / 10 ^ 14) * A) - etaMin / 2))
          = (1 - u) ^ 3 * (k1.val * (A * X)) + (1 - u) ^ 3 * (1 / 10 ^ 14) * A - (1 - u) * (5 / 2 * etaMin) := by
        ring
      have h2 : (1 - u) * (5 / 2 * etaMin) ≤ 5 / 2 * etaMin :=
        mul_le_of_le_one_left (by linarith) (by linarith)
      linarith
    have f14 : 80 * u ≤ (1 - u) ^ 3 * (1 / 10 ^ 14) := by unfold u; norm_num
    have main : fy * (1 + 8 / 10 ^ 10) - 5 * u ≤ (1 - u) ^ 3 * (k1.val * X) := by
      have k3 : 1 + 98 / 10 ^ 11 ≤ (1 - u) ^ 3 * k1.val * 1 := by
        rw [mul_one]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left k1b (pow_nonneg (by linarith) 3))
        unfold u; norm_num
      have k4 : (1 - u) ^ 3 * k1.val ≤ 11 / 10 := by
        have h1 : (1 - u) ^ 3 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
        have h2 := mul_le_of_le_one_left k10 h1
        linarith
      have k5 : 1 + 8 / 10 ^ 10 ≤ (1 - u) ^ 3 * k1.val * (1 - 1 / 10 ^ 10) := by
        have h1 := mul_le_mul_of_nonneg_right k3 (show (0 : ℝ) ≤ 1 - 1 / 10 ^ 10 by norm_num)
        rw [mul_one] at h1
        refine le_trans (by norm_num) h1
      have e : (1 - u) ^ 3 * (k1.val * X)
          = ((1 - u) ^ 3 * k1.val * (1 - 1 / 10 ^ 10)) * fy - ((1 - u) ^ 3 * k1.val) * (4 * u) := by
        rw [hX]; ring
      have h3 := mul_le_mul_of_nonneg_right k5 fy0
      have h4 := mul_le_mul_of_nonneg_right k4 (show 0 ≤ 4 * u by linarith)
      linarith
    have h1 := mul_le_mul_of_nonneg_left main A0.le
    have h2 := mul_le_mul_of_nonneg_right f14 A0.le
    have h3 : A * ((1 - u) ^ 3 * (k1.val * X)) = (1 - u) ^ 3 * (k1.val * (A * X)) := by ring
    have h4 : σ * fy ≤ A * (fy * (1 + 8 / 10 ^ 10)) := by
      have e : A * (fy * (1 + 8 / 10 ^ 10)) = ((1 - 22 * u) * (1 + 8 / 10 ^ 10)) * (σ * fy) := by rw [hA]; ring
      rw [e]
      refine le_mul_of_one_le_left (mul_nonneg σ0.le fy0) ?_
      unfold u; norm_num
    have uA : 0 ≤ u * A := mul_nonneg hu0.le A0.le
    linarith
  exact ⟨spf, sp0, sp_ge⟩

/-- **`Disc.sqrt`** (lines 200-207), no event counted. The disc was made by `Disc.__init__` and encloses `x`.
`big`: as for `Disc.inv`. `csqrtExact z = z^(1/2)` is the principal root. -/
theorem Disc.sqrt.contract (M : ArithModel) {d : Disc} {x : ℂ} (made : Made d) (enc : MidRad.Encloses d x)
    (big : d.2.IsFin → ‖ComplexF.val d.1‖ ≤ (2 : ℝ) ^ (1000 : ℤ)) {out : Disc}
    (mem : (out, false) ∈ Disc.sqrt M d) :
    NonNegOrInf out.2 ∧ Made out ∧ (out.2.IsFin → d.2.IsFin ∧ ComplexF.IsFin d.1 ∧
      d.2.val * (1 + 9 / 10 ^ 10) ≤ (ComplexF.val d.1).re ∧
      (∀ z : ℂ, ‖z - ComplexF.val d.1‖ ≤ d.2.val → 0 < z.re) ∧
      MidRad.Reserve out (OutsideFactsV3.csqrtExact x)) := by
  have hu0 := u_pos
  have hu := u_small
  obtain ⟨s, hs, e1⟩ := Prog.mem_bind.1 mem
  obtain ⟨w, hw, e2⟩ := Prog.mem_bind.1 e1
  obtain ⟨a1, ha1, e3⟩ := Prog.mem_bind.1 e2
  obtain ⟨a2, ha2, e4⟩ := Prog.mem_bind.1 e3
  obtain ⟨p, hp, e5⟩ := Prog.mem_bind.1 e4
  obtain ⟨eout, eev⟩ := Prod.ext_iff.1 (Prog.mem_pure.1 e5)
  have ev := Bool.or_eq_false_iff.1 eev.symm
  have hp1 : p = (out, false) := Prod.ext eout.symm ev.2
  rw [hp1] at hp
  set p0 := M.div_rn d.2 s with hp0
  set spread := M.add_rn
    (M.mul_rn (M.mul_rn a1 (M.sub_rn float64One (M.sqrt_rn (M.sub_rn float64One (clampMax1 p0)))))
      (M.add_rn float64One (lit M (1 / 10 ^ 9))))
    (M.mul_rn (lit M (1 / 10 ^ 14)) a2) with hspread
  obtain ⟨k1f, k1_lo, k1_hi⟩ := one_plus M (x := 1 / 10 ^ 9) (by norm_num) (by norm_num)
  set k1 := M.add_rn float64One (lit M (1 / 10 ^ 9)) with hk1
  have k1b : 1 + 99 / 10 ^ 11 ≤ k1.val := by
    refine le_trans ?_ k1_lo
    unfold u; norm_num
  have k10 : 0 ≤ k1.val := le_trans (by norm_num) k1b
  set m := M.mul_rn d.2 k1 with hm
  have mnn : NonNegOrInf m := nonNegOrInf_mul_rn M enc.1 (nonNegOrInf_of_fin k1f k10)
  have hp' : (out, false) ∈ Disc.__init__ M w (Disc.sqrt.radius M d spread) := hp
  clear hp
  by_cases right : Float64Val.lt m d.1.1
  swap
  · rw [Disc.sqrt.radius, ← hk1, ← hm, if_neg right] at hp'
    obtain ⟨-, nn, fin, -, -, md⟩ := Disc.__init__.contract M (r := .posInf) ⟨by simp, fun h => h.elim⟩ hp'
    exact ⟨nn, md, fun h => ((fin h).2.1).elim⟩
  rw [Disc.sqrt.radius, ← hk1, ← hm, if_pos right] at hp'
  have mf : m.IsFin := by
    cases m' : m with
    | finite v hv => trivial
    | posInf =>
      rw [m'] at right
      cases n' : d.1.1 <;> rw [n'] at right <;> exact right.elim
    | negInf => exact absurd m' mnn.1
    | nan => rw [m'] at right; cases n' : d.1.1 <;> rw [n'] at right <;> exact right.elim
  have rf : d.2.IsFin := (mul_rn_isFin_args M mf).1
  obtain ⟨cf, rlo, low⟩ := made rf
  have r0 : 0 ≤ d.2.val := enc.1.2 rf
  have xc : ‖x - ComplexF.val d.1‖ ≤ d.2.val := (enc.2.2 rf).2
  have sf : s.IsFin := hs.2.1 cf (big rf)
  obtain ⟨s_lo, s_hi⟩ := made_modulus made rf hs sf
  set c := ComplexF.val d.1 with hc
  set nc := ‖c‖ with hnc
  have nc0 : 0 ≤ nc := norm_nonneg _
  have r_big : (2 : ℝ) ^ (-466 : ℤ) ≤ d.2.val := floor466.trans rlo
  have m_lo : d.2.val * (1 + 9 / 10 ^ 10) ≤ m.val := by
    have rk : (2 : ℝ) ^ (-466 : ℤ) ≤ d.2.val * k1.val :=
      r_big.trans (le_mul_of_one_le_right r0 (le_trans (by norm_num) k1b))
    have h1 := (rn_pm M (x := d.2.val * k1.val) (le_trans (zpow_le_zpow_right₀ one_le_two
      (by norm_num : (-1022 : ℤ) ≤ -466)) rk)).1
    rw [← mul_rn_val M mf] at h1
    refine le_trans ?_ h1
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k1_lo r0) (show (0 : ℝ) ≤ 1 - u by linarith)
    refine le_trans ?_ h2
    have e : (1 - u) * (d.2.val * ((1 - u) * (1 + (1 - u) * (1 / 10 ^ 9))))
        = d.2.val * ((1 - u) ^ 2 * (1 + (1 - u) * (1 / 10 ^ 9))) := by ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ r0
    unfold u; norm_num
  have mre : m.val < c.re := by
    obtain ⟨v1, h1', e1'⟩ := exists_finite_of_isFin mf
    obtain ⟨v2, h2', e2'⟩ := exists_finite_of_isFin cf.1
    have : c.re = d.1.1.val := rfl
    rw [this]
    rw [e1', e2'] at right ⊢; exact right
  have rre : d.2.val * (1 + 9 / 10 ^ 10) < c.re := lt_of_le_of_lt m_lo mre
  have r9 : 0 ≤ d.2.val * (9 / 10 ^ 10) := mul_nonneg r0 (by norm_num)
  have re0 : 0 < c.re := by linarith [zpow_pos (two_pos (α := ℝ)) (-466)]
  have re_le : c.re ≤ nc := (le_abs_self _).trans (Complex.abs_re_le_norm c)
  have rnc : d.2.val * (1 + 9 / 10 ^ 10) < nc := lt_of_lt_of_le rre re_le
  have rc : d.2.val < nc := by linarith
  have c_ne : c ≠ 0 := by
    intro h; rw [h] at re0; simp at re0
  have nc_lo : (2 : ℝ) ^ (-301 : ℤ) ≤ nc := by
    rcases low with h | h
    · exact absurd h c_ne
    · exact half_301.trans h
  have s_nc : 1 / 2 * nc ≤ s.val :=
    (mul_le_mul_of_nonneg_right (by linarith) nc0).trans s_lo
  have s0 : 0 < s.val := lt_of_lt_of_le (mul_pos (by norm_num) (lt_of_lt_of_le (zpow_pos two_pos _) nc_lo)) s_nc
  have s_200 : s.val ≤ (2 : ℝ) ^ (200 : ℤ) := by
    have h := ev.1
    simp only [disc_event_div, decide_eq_false_iff_not] at h
    exact le_of_not_gt fun g => h ⟨sf, g⟩
  have nc_201 : nc ≤ (2 : ℝ) ^ (201 : ℤ) := by
    have h2 : (2 : ℝ) ^ (201 : ℤ) = 2 * 2 ^ (200 : ℤ) := by
      rw [show (201 : ℤ) = 1 + 200 by norm_num, zpow_add₀ two_ne_zero, zpow_one]
    linarith
  -- the root
  obtain ⟨wf, w_near⟩ := hw cf re0 nc_lo nc_201
  obtain ⟨sq_c, -, nrm, -⟩ := csqrtExact_sq_and_re re0
  set rt := OutsideFactsV3.csqrtExact c with hrt
  set σ := ‖rt‖ with hσ
  have σ_eq : σ = Real.sqrt nc := nrm
  have σ_lo : (2 : ℝ) ^ (-151 : ℤ) ≤ σ := by
    rw [σ_eq]
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq, ← zpow_add₀ two_ne_zero]
    exact le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num)) nc_lo
  have σ_hi : σ ≤ (2 : ℝ) ^ (101 : ℤ) := by
    rw [σ_eq, Real.sqrt_le_left (zpow_nonneg zero_le_two _), sq, ← zpow_add₀ two_ne_zero]
    exact nc_201.trans (zpow_le_zpow_right₀ one_le_two (by norm_num))
  have σ0 : 0 < σ := lt_of_lt_of_le (zpow_pos two_pos _) σ_lo
  set nw := ‖ComplexF.val w‖ with hnw
  have uσ : u * σ ≤ σ / 10 ^ 12 := by
    have := mul_le_mul_of_nonneg_right (show u ≤ 1 / 10 ^ 12 by linarith) σ0.le; linarith
  have nw_b : (1 - 16 * u) * σ ≤ nw ∧ nw ≤ (1 + 16 * u) * σ := by
    have h1 := norm_le_norm_add_norm_sub' rt (ComplexF.val w)
    rw [norm_sub_rev] at h1
    have h2 := norm_le_norm_add_norm_sub' (ComplexF.val w) rt
    constructor <;> linarith
  have nw_lo : (2 : ℝ) ^ (-152 : ℤ) ≤ nw := by
    refine le_trans ?_ nw_b.1
    have h1 := mul_le_mul (show 1 / 2 ≤ 1 - 16 * u by linarith) σ_lo (zpow_nonneg zero_le_two _) (by linarith)
    refine le_trans ?_ h1
    rw [show (-152 : ℤ) = -1 + -151 by norm_num, zpow_add₀ two_ne_zero]
    norm_num
  have nw_hi : nw ≤ (2 : ℝ) ^ (102 : ℤ) := by
    refine nw_b.2.trans ?_
    have h1 := mul_le_mul (show 1 + 16 * u ≤ 2 by linarith) σ_hi σ0.le zero_le_two
    rw [show (102 : ℤ) = 1 + 101 by norm_num, zpow_add₀ two_ne_zero, zpow_one]
    exact h1
  set A := (1 - 22 * u) * σ with hA
  have A_lo : (2 : ℝ) ^ (-152 : ℤ) ≤ A := by
    have h1 := mul_le_mul (show 1 / 2 ≤ 1 - 22 * u by linarith) σ_lo (zpow_nonneg zero_le_two _) (by linarith)
    refine le_trans ?_ h1
    rw [show (-152 : ℤ) = -1 + -151 by norm_num, zpow_add₀ two_ne_zero]
    norm_num
  have A0 : 0 < A := lt_of_lt_of_le (zpow_pos two_pos _) A_lo
  have mod : ∀ a : Float64Val, a ∈ torch.cabs w → a.IsFin ∧ A ≤ a.val ∧ a.val ≤ (2 : ℝ) ^ (103 : ℤ) :=
    fun a ha => sqrt_mod ha wf σ0 hA nw_b nw_lo nw_hi
  obtain ⟨a1f, a1_lo, a1_hi⟩ := mod a1 ha1
  obtain ⟨a2f, a2_lo, a2_hi⟩ := mod a2 ha2
  -- p
  have gg := sqrt_gap M rf sf s_lo s_hi nc_lo s_200 r_big rnc
  set b := M.sub_rn float64One (M.sqrt_rn (M.sub_rn float64One (clampMax1 p0))) with hb
  obtain ⟨bf, b0, b2, fy0, fy1, b_ge⟩ := gg
  set fy := 1 - Real.sqrt (1 - d.2.val / nc) with hfy
  -- the three products and the sum
  have ss := sqrt_spread M a1f a2f bf k1f σ0 hA A_lo a1_lo a1_hi a2_lo a2_hi b0 b2 fy0 fy1 b_ge k1b k1_hi
  rw [← hspread] at ss
  obtain ⟨spf, sp0, sp_ge⟩ := ss
  -- the new disc
  obtain ⟨d1, nn, -, -, reserve, md⟩ := Disc.__init__.contract M (r := spread) (nonNegOrInf_of_fin spf sp0) hp'
  refine ⟨nn, md, fun _ => ?_⟩
  have right_half : ∀ z : ℂ, ‖z - c‖ ≤ d.2.val → 0 < z.re := by
    intro z hz
    have h1 := (abs_le.1 ((Complex.abs_re_le_norm (z - c)).trans hz)).1
    rw [Complex.sub_re] at h1
    linarith
  refine ⟨rf, cf, rre.le, right_half, reserve rt (OutsideFactsV3.csqrtExact x) (fun _ => ?_) (fun _ => ?_)⟩
  · have h1 : 16 * u * σ ≤ 20 * u * nw := by
      have h2 : 16 / 20 * σ ≤ nw := by
        refine le_trans (mul_le_mul_of_nonneg_right ?_ σ0.le) nw_b.1
        unfold u; norm_num
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 20 * u by linarith)
      linarith
    have h4 : (0 : ℝ) ≤ 2 ^ (-1000 : ℤ) := zpow_nonneg zero_le_two _
    linarith
  · have h1 := csqrt_perturbation_bound (c := c) (z := x) (r := d.2.val) re0 (right_half x xc) r0 xc rc
    rw [← hrt, ← hσ, ← hnc, ← hfy] at h1
    exact h1.trans (sp_ge.trans (le_mul_of_one_le_right sp0 (by linarith)))

/-! ### A disc that satisfies the assumptions -/

/-! ### The assumptions can hold together -/

/-- `Disc.__init__.contract` (two assumptions). -/
example (M : ArithModel) : ∃ p : Disc × Bool, NonNegOrInf float64One ∧
    p ∈ Disc.__init__ M (float64Zero, float64Zero) float64One :=
  let ⟨p, hp⟩ := Disc.__init__.exists_result M (float64Zero, float64Zero) float64One
  ⟨p, nonNegOrInf_one, hp⟩

private lemma zero_disc : ComplexF.val (float64Zero, float64Zero) = 0 := Complex.ext rfl rfl

private lemma made_example : Made ((float64Zero, float64Zero), float64One) ∧
    MidRad.Encloses (((float64Zero, float64Zero), float64One) : Disc) 0 ∧
    (float64One.IsFin → ‖ComplexF.val (float64Zero, float64Zero)‖ ≤ (2 : ℝ) ^ (1000 : ℤ)) := by
  refine ⟨fun _ => ⟨⟨trivial, trivial⟩, ?_, Or.inl zero_disc⟩,
    ⟨nonNegOrInf_one, fun h => Kind.noConfusion h, fun _ => ⟨⟨trivial, trivial⟩, ?_⟩⟩, fun _ => ?_⟩
  · change 1 / 10 ^ 140 * (1 - u) ≤ (1 : ℝ)
    unfold u; norm_num
  · change ‖(0 : ℂ) - ComplexF.val (float64Zero, float64Zero)‖ ≤ (1 : ℝ)
    rw [zero_disc]; simp
  · rw [zero_disc, norm_zero]; exact zpow_nonneg zero_le_two _

private lemma cabs_zero : float64Zero ∈ torch.cabs (float64Zero, float64Zero) := by
  refine ⟨nonNegOrInf_of_fin trivial (le_of_eq val_float64Zero.symm), fun _ _ => trivial,
    fun _ => ⟨⟨trivial, trivial⟩, fun _ => val_float64Zero, fun h => ?_, fun h => absurd zero_disc h⟩⟩
  rw [zero_disc, norm_zero] at h
  exact absurd h (not_le.2 (zpow_pos two_pos _))

private lemma init_zero (M : ArithModel) (r : Float64Val) :
    ∃ q : Disc, (q, false) ∈ Disc.__init__ M (float64Zero, float64Zero) r := by
  have e : disc_event float64Zero = false := by
    simp [disc_event, val_float64Zero]
  refine ⟨_, Prog.mem_bind.2 ⟨float64Zero, cabs_zero, Prog.mem_pure.2 (Prod.ext rfl ?_)⟩⟩
  exact e.symm

/-- `Disc.inv.contract`: the disc of centre 0 and radius 1, and a run of `Disc.inv` with no event. -/
example (M : ArithModel) : ∃ (d : Disc) (x : ℂ) (out : Disc), Made d ∧ MidRad.Encloses d x ∧
    (d.2.IsFin → ‖ComplexF.val d.1‖ ≤ (2 : ℝ) ^ (1000 : ℤ)) ∧ (out, false) ∈ Disc.inv M d := by
  set n := M.mul_rn float64Zero (M.sub_rn float64One (lit M (2 / 10 ^ 15))) with hn
  have hw : (float64Zero, float64Zero) ∈ torch.reciprocal (float64Zero, float64Zero) := by
    intro _ h
    rw [zero_disc, norm_zero] at h
    exact absurd h (not_le.2 (zpow_pos two_pos _))
  obtain ⟨q, hq⟩ := init_zero M (Disc.inv.radius M ((float64Zero, float64Zero), float64One) n)
  have e : disc_event_div n = false := by
    have c := lit_pm M (x := 2 / 10 ^ 15) (le_trans (zpow_le_zpow_right₀ one_le_two
      (by norm_num : (-1000 : ℤ) ≤ -60)) (by norm_num [zpow_neg])) (by norm_num)
    have c1 : (lit M (2 / 10 ^ 15)).val ≤ 1 := c.2.2.trans (by unfold u; norm_num)
    have one : float64One.IsFin := trivial
    obtain ⟨sf, -⟩ := fsub M one c.1 (le_big (by
      have c0 : 0 ≤ (lit M (2 / 10 ^ 15)).val := le_trans (mul_nonneg (by linarith [u_small]) (by norm_num)) c.2.1
      rw [val_float64One, abs_le]; constructor <;> linarith))
    have zf : float64Zero.IsFin := trivial
    obtain ⟨-, v⟩ := fmul M zf sf (by rw [val_float64Zero, zero_mul, abs_zero]; exact zpow_nonneg zero_le_two _)
    rw [val_float64Zero, zero_mul, rn_zero M, ← hn] at v
    have h : ¬ (2 : ℝ) ^ (200 : ℤ) < n.val := by
      rw [v]; exact not_lt.2 (zpow_nonneg zero_le_two _)
    simp only [disc_event_div, decide_eq_false_iff_not]
    exact fun g => h g.2
  refine ⟨((float64Zero, float64Zero), float64One), 0, q, made_example.1, made_example.2.1, made_example.2.2, ?_⟩
  refine Prog.mem_bind.2 ⟨float64Zero, cabs_zero, Prog.mem_bind.2 ⟨(float64Zero, float64Zero), hw,
    Prog.mem_bind.2 ⟨(q, false), hq, Prog.mem_pure.2 (Prod.ext rfl ?_)⟩⟩⟩
  change false = (disc_event_div n || false)
  rw [e]; rfl

/-- `Disc.sqrt.contract`: the same disc, and a run of `Disc.sqrt` with no event. -/
example (M : ArithModel) : ∃ (d : Disc) (x : ℂ) (out : Disc), Made d ∧ MidRad.Encloses d x ∧
    (d.2.IsFin → ‖ComplexF.val d.1‖ ≤ (2 : ℝ) ^ (1000 : ℤ)) ∧ (out, false) ∈ Disc.sqrt M d := by
  have hw : (float64Zero, float64Zero) ∈ torch.csqrt (float64Zero, float64Zero) := by
    intro _ h
    rw [zero_disc] at h
    exact absurd h (lt_irrefl _)
  set d : Disc := ((float64Zero, float64Zero), float64One) with hd
  set spread := M.add_rn
    (M.mul_rn (M.mul_rn float64Zero (M.sub_rn float64One (M.sqrt_rn (M.sub_rn float64One
      (clampMax1 (M.div_rn d.2 float64Zero))))))
      (M.add_rn float64One (lit M (1 / 10 ^ 9))))
    (M.mul_rn (lit M (1 / 10 ^ 14)) float64Zero) with hs
  obtain ⟨q, hq⟩ := init_zero M (Disc.sqrt.radius M d spread)
  have e : disc_event_div float64Zero = false := by
    have h : ¬ (2 : ℝ) ^ (200 : ℤ) < float64Zero.val := by
      rw [val_float64Zero]; exact not_lt.2 (zpow_nonneg zero_le_two _)
    simp only [disc_event_div, decide_eq_false_iff_not]
    exact fun g => h g.2
  refine ⟨d, 0, q, made_example.1, made_example.2.1, made_example.2.2, ?_⟩
  refine Prog.mem_bind.2 ⟨float64Zero, cabs_zero, Prog.mem_bind.2 ⟨(float64Zero, float64Zero), hw,
    Prog.mem_bind.2 ⟨float64Zero, cabs_zero, Prog.mem_bind.2 ⟨float64Zero, cabs_zero,
      Prog.mem_bind.2 ⟨(q, false), hq, Prog.mem_pure.2 (Prod.ext rfl ?_)⟩⟩⟩⟩⟩
  change false = (disc_event_div float64Zero || false)
  rw [e]; rfl

/-- `boundary_value.contract`, the circle: `c = 1`, `v = 0`. -/
example (M : ArithModel) := (boundary_value.contract M float64One float64Zero).2.2.2 trivial trivial
  (le_of_eq val_float64Zero.symm) (by rw [val_float64Zero, val_float64One]; norm_num)
  (by rw [val_float64One]; exact zpow_le_one_of_nonpos₀ one_le_two (by norm_num))
  (by rw [val_float64One]; exact one_le_zpow₀ one_le_two (by norm_num))

private lemma two_example : (3 : ℝ) / 2 ≤ float64Two.val ∧ float64Two.val ≤ 15 ∧
    |(2 : ℝ) - float64Two.val| ≤ 2 * u * float64Two.val := by
  rw [val_float64Two]
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [sub_self, abs_zero]; exact mul_nonneg (mul_nonneg zero_le_two u_nonneg) zero_le_two

/-- `ellipse_boundary.contract`: `rho = 2`, `n = 24`. -/
example (M : ArithModel) : ∃ out, out ∈ ellipse_boundary M float64Two 24 ∧
    ∀ θ : ℝ, 0 ≤ θ → θ ≤ Real.pi → ∃ k,
      MidRad.Encloses (out k) ⟨(2 + 1 / 2) / 2 * Real.cos θ, (2 - 1 / 2) / 2 * Real.sin θ⟩ := by
  obtain ⟨out, h⟩ := ellipse_boundary.exists_result M float64Two 24
  have two : float64Two.IsFin := trivial
  exact ⟨out, h, (ellipse_boundary.contract M two two_example.1 two_example.2.1 two_example.2.2
    (Or.inl rfl) h).2⟩

/-- `ellipse_fill.contract`: `rho = 2`, `(nx, ny) = (10, 5)`. -/
example (M : ArithModel) : ∃ out, out ∈ ellipse_fill M float64Two 10 5 ∧
    ∃ radius : Float64Val, radius.IsFin ∧ ∀ d ∈ out, d.2 = radius ∧ ComplexF.IsFin d.1 := by
  obtain ⟨out, h⟩ := ellipse_fill.exists_result M float64Two 10 5
  have two : float64Two.IsFin := trivial
  exact ⟨out, h, (ellipse_fill.contract M two two_example.1 two_example.2.1 two_example.2.2
    (Or.inl rfl) (Or.inl rfl) h).1⟩

/-! ## `pieces`, one step: widened ranges and curves with the cover (lines 81-82, 85-91, 95-104, 110-117)

`LEAN_SCOPE.md` names one step of `pieces`. The definition follows the loop. Two calls stand in it as arguments, because
they are not part of this step: `origin` (`_origin_pieces`, lines 92-94 and 55-67) and `coverInterval`
(`_cover_interval`, line 122; its contract is assumed, as the page's section says). Line 105 is in the definition
because it can stop the call and because `_cover_interval` needs what it gives.
The result is the list of rows before `u0 = 0`, `u1 = 1` are added (lines 123-125, placing only).
The order of the rows is not the order of the code; only membership is used.

**Proved:** every point of `B ∩ M_ij` of a cell that is not an origin cell is in the image of a row of `(i, j)`,
if `_cover_interval` does what the page says of it (`Covers`, shown below: `pieces.covers_cover_interval`).
**Not proved here:** the origin cells; the page's conclusions (b), (c), (d). -/

/-- One row without `u0 = 0`, `u1 = 1`: cell, kind of the piece, interval, lower and upper curve. -/
structure pieces.Row where
  i : ℕ
  j : ℕ
  kind : ℕ
  a : Float64Val
  b : Float64Val
  lo : ℕ × Float64Val
  hi : ℕ × Float64Val

/-- The held mesh: `nr` intervals in the radius, `nx` in `x`; `rk 0 .. rk nr` are `mesh.r_knots`, `xk 0 .. xk nx`
are `mesh.x_knots`. -/
structure pieces.Mesh where
  nr : ℕ
  nx : ℕ
  rk : ℕ → Float64Val
  xk : ℕ → Float64Val

/-- Python's `max(a, b)`. -/
noncomputable def pyMax (a b : Float64Val) : Float64Val := open Classical in if Float64Val.lt a b then b else a

/-- Python's `min(a, b)`. -/
noncomputable def pyMin (a b : Float64Val) : Float64Val := open Classical in if Float64Val.lt b a then b else a

/-- `np.searchsorted` of an array that does not decrease: the number of entries below `v`. -/
noncomputable def searchsorted (a : ℕ → Float64Val) (len : ℕ) (v : Float64Val) : ℕ :=
  open Classical in ((Finset.range len).filter fun k => Float64Val.lt (a k) v).card

/-- `math.hypot` with the relative error that the page of `pieces` assumes, `100 u`. -/
def math.hypot100 (x y : Float64Val) : Prog Float64Val :=
  Lib.rel (x.IsFin ∧ y.IsFin) (100 * u) (Real.sqrt (x.val ^ 2 + y.val ^ 2))

theorem math.exists_hypot100 (x y : Float64Val) : ∃ f, f ∈ math.hypot100 x y :=
  Lib.exists_rel (by linarith [u_pos])

namespace pieces

/-- `1 - INFLATE` and `1 + INFLATE`. -/
noncomputable def down (M : ArithModel) : Float64Val := M.sub_rn float64One (lit M (1 / 10 ^ 13))
noncomputable def up (M : ArithModel) : Float64Val := M.add_rn float64One (lit M (1 / 10 ^ 13))

/-- `boundary_crossing` (lines 43-52) for `f.1 < g.1`, the only calls here. -/
noncomputable def boundary_crossing (M : ArithModel) (f g : ℕ × Float64Val) : Option Float64Val :=
  open Classical in
  if f.1 = 0 ∧ g.1 = 1 then
    if Float64Val.lt float64Zero g.2 then some (M.div_rn f.2 g.2) else none
  else if f.1 = 0 ∧ g.1 = 2 then
    if Float64Val.lt f.2 g.2 then some (M.sqrt_rn (M.sub_rn (M.mul_rn g.2 g.2) (M.mul_rn f.2 f.2))) else none
  else if f.1 = 1 ∧ g.1 = 2 then
    some (M.div_rn g.2 (M.sqrt_rn (M.add_rn float64One (M.mul_rn f.2 f.2))))
  else none

/-- `sin_a`, `sin_b` (lines 90-91). -/
noncomputable def sinOf (M : ArithModel) (x : Float64Val) : Float64Val :=
  M.sqrt_rn (M.mul_rn (M.sub_rn float64One x) (M.add_rn float64One x))

/-- The curves and the ends in `v` of one cell (lines 86, 95-104, 106-107). -/
structure Data where
  kind : ℕ
  inner : Float64Val
  outer : Float64Val
  lower : List (ℕ × Float64Val)
  upper : List (ℕ × Float64Val)
  v_start : Float64Val
  v_end : Float64Val

/-- Kind 0 (lines 96-99): `v = z`. -/
noncomputable def data0 (M : ArithModel) (r1 r2 z1 z2 x_a x_b sin_a sin_b inner outer : Float64Val) : Data :=
  open Classical in
  { kind := 0, inner := inner, outer := outer
    lower := [(0, r1), (1, M.mul_rn (M.div_rn sin_b x_b) (down M))] ++
      (if Float64Val.lt float64Zero inner then [(2, inner)] else [])
    upper := [(0, r2), (2, outer)] ++
      (if Float64Val.lt float64Zero x_a then [(1, M.mul_rn (M.div_rn sin_a x_a) (up M))] else [])
    v_start := pyMax z1 (M.mul_rn (M.mul_rn inner x_a) (down M))
    v_end := pyMin z2 (M.mul_rn (M.mul_rn outer x_b) (up M)) }

/-- Kind 1 (lines 101-104): `v = ρ`. -/
noncomputable def data1 (M : ArithModel) (r1 r2 z1 z2 x_a x_b sin_a sin_b inner outer : Float64Val) : Data :=
  open Classical in
  { kind := 1, inner := inner, outer := outer
    lower := [(0, z1), (1, M.mul_rn (M.div_rn x_a sin_a) (down M))] ++
      (if Float64Val.lt float64Zero inner then [(2, inner)] else [])
    upper := [(0, z2), (2, outer)] ++
      (if Float64Val.lt float64Zero sin_b then [(1, M.mul_rn (M.div_rn x_b sin_b) (up M))] else [])
    v_start := pyMax r1 (M.mul_rn (M.mul_rn inner sin_b) (down M))
    v_end := pyMin r2 (M.mul_rn (M.mul_rn outer sin_a) (up M)) }

noncomputable def data (M : ArithModel) (mesh : Mesh) (r1 r2 z1 z2 sqrt2 : Float64Val) (i j : ℕ) : Data :=
  open Classical in
  let inner := M.mul_rn (mesh.rk i) (down M)
  let outer := M.mul_rn (mesh.rk (i + 1)) (up M)
  let x_a := mesh.xk j
  let x_b := mesh.xk (j + 1)
  if Float64Val.lt (M.add_rn x_a x_b) sqrt2 then
    data0 M r1 r2 z1 z2 x_a x_b (sinOf M x_a) (sinOf M x_b) inner outer
  else data1 M r1 r2 z1 z2 x_a x_b (sinOf M x_a) (sinOf M x_b) inner outer

/-- The marks before sorting (lines 110-116): the ends, `inner`, the crossings that lie strictly between. -/
noncomputable def rawMarks (M : ArithModel) (D : Data) : List Float64Val :=
  open Classical in
  [D.v_start, D.v_end] ++
  (if Float64Val.lt D.v_start D.inner ∧ Float64Val.lt D.inner D.v_end then [D.inner] else []) ++
  (D.lower ++ D.upper).flatMap fun f => (D.lower ++ D.upper).filterMap fun g =>
    if f.1 < g.1 then
      (boundary_crossing M f g).bind fun m =>
        if Float64Val.lt D.v_start m ∧ Float64Val.lt m D.v_end then some m else none
    else none

/-- `sorted(marks)` of a set (line 117). -/
noncomputable def marks (M : ArithModel) (D : Data) : List Float64Val := by
  classical exact ((rawMarks M D).mergeSort fun a b => decide (a.val ≤ b.val)).dedup

/-- Lines 119-121: the neighbours; one mark is taken twice. -/
def neighbours {α : Type} : List α → List (α × α)
  | [] => []
  | [x] => [(x, x)]
  | [x, y] => [(x, y)]
  | x :: y :: z :: l => (x, y) :: neighbours (y :: z :: l)

/-- The type of `_cover_interval`: `i j kind a b lower upper sliver tol`. -/
abbrev CoverCall := ℕ → ℕ → ℕ → Float64Val → Float64Val → List (ℕ × Float64Val) → List (ℕ × Float64Val) →
  Float64Val → Float64Val → Prog (List Row)

noncomputable def sliver (M : ArithModel) (r2 z2 : Float64Val) : Float64Val :=
  M.mul_rn (lit M (1 / 10 ^ 10)) (M.add_rn r2 z2)

noncomputable def tol (M : ArithModel) (r2 z2 : Float64Val) : Float64Val :=
  M.mul_rn (lit M (1 / 10 ^ 13)) (M.add_rn r2 z2)

/-- One round of the loop over `j` (lines 89-122). -/
noncomputable def cell (M : ArithModel) (mesh : Mesh) (r1 r2 z1 z2 sqrt2 : Float64Val)
    (origin : ℕ → ℕ → Prog (List Row)) (coverInterval : CoverCall) (i j : ℕ) : Prog (List Row) :=
  open Classical in
  if i = 0 ∧ r1.val = 0 ∧ z1.val = 0 then origin i j
  else do
    let D := data M mesh r1 r2 z1 z2 sqrt2 i j
    Prog.require (if D.kind = 0 then Float64Val.le (mesh.xk (j + 1)) (lit M (87 / 100))
      else Float64Val.le (lit M (1 / 2)) (mesh.xk j))
    if Float64Val.lt D.v_end D.v_start then pure []
    else do
      let parts ← Prog.each fun k : Fin (neighbours (marks M D)).length =>
        coverInterval i j D.kind ((neighbours (marks M D)).get k).1 ((neighbours (marks M D)).get k).2
          D.lower D.upper (sliver M r2 z2) (tol M r2 z2)
      pure (List.ofFn parts).flatten

end pieces

/-- `pieces(mesh, box, cover_ends)`, lines 70-125 without the data tests of lines 77-79 (they are hypotheses of the
contract) and without the constant columns of lines 123-125. `sqrt2` is the held `2 ** .5`. -/
noncomputable def pieces (M : ArithModel) (mesh : pieces.Mesh) (r1 r2 z1 z2 sqrt2 : Float64Val)
    (origin : ℕ → ℕ → Prog (List pieces.Row)) (coverInterval : pieces.CoverCall) : Prog (List pieces.Row) := do
  let h1 ← math.hypot100 r1 z1
  let h2 ← math.hypot100 r2 z2
  let h3 ← math.hypot100 r2 z1
  let h4 ← math.hypot100 r1 z2
  let r_lo := M.mul_rn h1 (pieces.down M)
  let r_hi := M.mul_rn h2 (pieces.up M)
  let x_lo := M.mul_rn (M.div_rn z1 h3) (pieces.down M)
  let x_hi := M.mul_rn (M.div_rn z2 h4) (pieces.up M)
  Prog.require (Float64Val.lt r_hi (mesh.rk (mesh.nr - 1)))
  let I := Finset.Ico (searchsorted mesh.rk (mesh.nr + 1) r_lo - 1) (searchsorted mesh.rk (mesh.nr + 1) r_hi)
  let J := Finset.Ico (searchsorted mesh.xk (mesh.nx + 1) x_lo - 1)
    (min (searchsorted mesh.xk (mesh.nx + 1) x_hi) mesh.nx)
  let _ ← Prog.each fun i : {i // i ∈ I} => Prog.require
    (Float64Val.le (M.mul_rn (mesh.rk (i.1 + 1)) (pieces.up M)) (M.mul_rn (lit M 200) (M.add_rn r2 z2)))
  let cells ← Prog.each fun p : {p // p ∈ I ×ˢ J} =>
    pieces.cell M mesh r1 r2 z1 z2 sqrt2 origin coverInterval p.1.1 p.1.2
  pure ((I ×ˢ J).attach.toList.flatMap cells)

namespace _cover_interval

/-- What the audit needs of the sizes beyond `pieces.CoverPre`: all numbers of the curves are not above `2^400`, the
radii of the circles not below `2^-400`, and `2^-100 <= r2 + z2 <= 2^100`. Without the lower bound for the radii the
squares underflow and the cover is false. All of this is shown at lines 78-86 and 95-105. -/
structure Sizes (r2 z2 : Float64Val) (lower upper : List (ℕ × Float64Val)) : Prop where
  fin : r2.IsFin ∧ z2.IsFin
  box : (2 : ℝ) ^ (-100 : ℤ) ≤ r2.val + z2.val ∧ r2.val + z2.val ≤ 2 ^ (100 : ℤ)
  small : ∀ f ∈ lower ++ upper, f.2.val ≤ (2 : ℝ) ^ (400 : ℤ)
  circles : ∀ f ∈ lower ++ upper, f.1 = 2 → (2 : ℝ) ^ (-400 : ℤ) ≤ f.2.val

end _cover_interval

namespace pieces

/-- The exact value of a curve at `v`. -/
noncomputable def curveValue (f : ℕ × Float64Val) (v : ℝ) : ℝ :=
  if f.1 = 0 then f.2.val else if f.1 = 1 then f.2.val * v else Real.sqrt (f.2.val ^ 2 - v ^ 2)

/-- The `v` of the point `(s1, s2)` of a row. -/
noncomputable def vOf (row : Row) (s1 : ℝ) : ℝ := (row.a.val + row.b.val) / 2 + s1 * (row.b.val - row.a.val) / 2

/-- Both curves of the row are defined at this `v` (a circle of radius `c` only for `v <= c`). -/
def Defined (row : Row) (s1 : ℝ) : Prop :=
  (row.lo.1 = 2 → vOf row s1 ≤ row.lo.2.val) ∧ (row.hi.1 = 2 → vOf row s1 ≤ row.hi.2.val)

/-- The map `Φ` of a row of kind 0 or 1 with `u0 = 0`, `u1 = 1` (page, "The map Φ of a row"). -/
noncomputable def map (row : Row) (s1 s2 : ℝ) : ℝ × ℝ :=
  let v := vOf row s1
  let w := curveValue row.lo v + (curveValue row.hi v - curveValue row.lo v) * ((1 + s2) / 2)
  if row.kind = 0 then (w, v) else (v, w)

/-- What the section `_cover_interval` of the page assumes about one call. All of it is shown at line 122. -/
structure CoverPre (M : ArithModel) (r2 z2 a b : Float64Val) (lower upper : List (ℕ × Float64Val))
    (sl tl : Float64Val) (inner outer : Float64Val) : Prop where
  ends : a.IsFin ∧ b.IsFin ∧ 0 ≤ a.val ∧ a.val ≤ b.val
  curves : ∀ f ∈ lower ++ upper, (f.1 = 0 ∨ f.1 = 1 ∨ f.1 = 2) ∧ f.2.IsFin ∧ 0 ≤ f.2.val
  constants : (∃ f ∈ lower, f.1 = 0) ∧ (∃ f ∈ upper, f.1 = 0)
  inner_free : ¬(a.val < inner.val ∧ inner.val < b.val)
  upper_circle : (2, outer) ∈ upper ∧ (∀ f ∈ upper, f.1 = 2 → f.2 = outer) ∧ b.val ≤ 8702 / 10000 * outer.val
  lower_circle : (∀ f ∈ lower, f.1 = 2 → f.2 = inner) ∧ inner.val < outer.val
  lower_bound : ∀ f ∈ lower, ∀ v, a.val ≤ v → v ≤ b.val → (f.1 = 2 → v ≤ f.2.val) →
    curveValue f v ≤ 2001 / 10 * (r2.val + z2.val)
  slivers : sl = sliver M r2 z2 ∧ tl = tol M r2 z2 ∧ sl.IsFin ∧ 0 < sl.val

/-- The page's contract of `_cover_interval`, the part that the cover uses. `_cover_interval` below does it
(`pieces.covers_cover_interval`). -/
def Covers (M : ArithModel) (r2 z2 : Float64Val) (coverInterval : CoverCall) : Prop :=
  ∀ i j kind a b lower upper sl tl, (∃ inner outer, CoverPre M r2 z2 a b lower upper sl tl inner outer) →
    _root_.holds.covers._cover_interval.Sizes r2 z2 lower upper →
    ∀ rows ∈ coverInterval i j kind a b lower upper sl tl, ∀ v y : ℝ, a.val ≤ v → v ≤ b.val →
      (∀ f ∈ lower, (f.1 = 2 → v ≤ f.2.val) → curveValue f v ≤ y) →
      (∀ f ∈ upper, (f.1 = 2 → v ≤ f.2.val) ∧ y ≤ curveValue f v) →
      ∃ row ∈ rows, row.i = i ∧ row.j = j ∧ row.kind = kind ∧ row.a.val ≤ v ∧ v ≤ row.b.val ∧
        (row.lo.1 = 2 → v ≤ row.lo.2.val) ∧ (row.hi.1 = 2 → v ≤ row.hi.2.val) ∧
        curveValue row.lo v ≤ y ∧ y ≤ curveValue row.hi v

/-! ### Small facts -/

private lemma lt_fin {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) : Float64Val.lt a b ↔ a.val < b.val := by
  cases a <;> cases b <;> first | exact Iff.rfl | exact ha.elim | exact hb.elim

private lemma le_fin {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) : Float64Val.le a b ↔ a.val ≤ b.val := by
  cases a <;> cases b <;> first | exact Iff.rfl | exact ha.elim | exact hb.elim

private lemma pyMax_spec {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) :
    (pyMax a b).IsFin ∧ a.val ≤ (pyMax a b).val ∧ b.val ≤ (pyMax a b).val ∧
      (pyMax a b = a ∨ pyMax a b = b) := by
  unfold pyMax
  split_ifs with h
  · rw [lt_fin ha hb] at h; exact ⟨hb, h.le, le_rfl, Or.inr rfl⟩
  · rw [lt_fin ha hb] at h; exact ⟨ha, le_rfl, le_of_not_gt h, Or.inl rfl⟩

private lemma pyMin_spec {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) :
    (pyMin a b).IsFin ∧ (pyMin a b).val ≤ a.val ∧ (pyMin a b).val ≤ b.val ∧
      (pyMin a b = a ∨ pyMin a b = b) := by
  unfold pyMin
  split_ifs with h
  · rw [lt_fin hb ha] at h; exact ⟨hb, h.le, le_rfl, Or.inr rfl⟩
  · rw [lt_fin hb ha] at h; exact ⟨ha, le_rfl, le_of_not_gt h, Or.inl rfl⟩

private lemma big_lo {x : ℝ} (h : 1 / 10 ^ 60 ≤ x) : (2 : ℝ) ^ (-1000 : ℤ) ≤ x :=
  le_trans (le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1000 : ℤ) ≤ -200))
    (by norm_num [zpow_neg])) h

private lemma big_hi {x : ℝ} (h : x ≤ 10 ^ 60) : x ≤ (2 : ℝ) ^ (1000 : ℤ) :=
  h.trans (le_trans (by norm_num) (zpow_le_zpow_right₀ one_le_two (by norm_num : (200 : ℤ) ≤ 1000)))

/-- A held number that is 0 or between `10^-60` and `10^60`. -/
private def Mod (x : ℝ) : Prop := x = 0 ∨ (1 / 10 ^ 60 ≤ x ∧ x ≤ 10 ^ 60)

private lemma mul0 (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) (h : Mod (a.val * b.val)) :
    (M.mul_rn a b).IsFin ∧ (1 - u) * (a.val * b.val) ≤ (M.mul_rn a b).val ∧
      (M.mul_rn a b).val ≤ (1 + u) * (a.val * b.val) := by
  rcases h with h | ⟨lo, hi⟩
  · obtain ⟨f, v⟩ := fmul M ha hb (by rw [h, abs_zero]; exact zpow_nonneg zero_le_two _)
    rw [v, h, rn_zero M]; exact ⟨f, by simp, by simp⟩
  · exact mul_pm M ha hb (big_lo lo) (big_hi hi)

private lemma div0 (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) (hb0 : 0 < b.val)
    (h : Mod (a.val / b.val)) :
    (M.div_rn a b).IsFin ∧ (1 - u) * (a.val / b.val) ≤ (M.div_rn a b).val ∧
      (M.div_rn a b).val ≤ (1 + u) * (a.val / b.val) := by
  rcases h with h | ⟨lo, hi⟩
  · obtain ⟨f, v⟩ := fdiv M ha hb hb0.ne' (by rw [h, abs_zero]; exact zpow_nonneg zero_le_two _)
    rw [v, h, rn_zero M]; exact ⟨f, by simp, by simp⟩
  · exact div_pm M ha hb hb0.ne' (big_lo lo) (big_hi hi)

private lemma sqrt0 (M : ArithModel) {a : Float64Val} (ha : a.IsFin) (h0 : 0 ≤ a.val) (hi : a.val ≤ 10 ^ 60) :
    (M.sqrt_rn a).IsFin ∧ (1 - u) * Real.sqrt a.val ≤ (M.sqrt_rn a).val ∧
      (M.sqrt_rn a).val ≤ (1 + u) * Real.sqrt a.val := by
  have s : Real.sqrt a.val ≤ 10 ^ 60 := by
    rw [Real.sqrt_le_left (by positivity)]
    exact hi.trans (by norm_num)
  obtain ⟨f, v⟩ := fsqrt M ha h0 (big_hi s)
  refine ⟨f, ?_⟩
  rw [v]
  rcases sqrt_normal (isFloat64Unbounded_val ha) h0 with h | h
  · rw [h, rn_zero M]; simp
  · rw [abs_of_nonneg (Real.sqrt_nonneg _)] at h; exact rn_pm M h

private lemma down_spec (M : ArithModel) : (down M).IsFin ∧ 1 - 910 * u ≤ (down M).val ∧
    (down M).val ≤ 1 - 890 * u := by
  have l := lit_pm M (x := 1 / 10 ^ 13) (big_lo (by norm_num)) (by norm_num)
  have hu := u_small
  have hu0 := u_pos
  have l1 : (lit M (1 / 10 ^ 13)).val ≤ 1 := l.2.2.trans (by unfold u; norm_num)
  have l0 : 0 ≤ (lit M (1 / 10 ^ 13)).val := le_trans (mul_nonneg (by linarith) (by norm_num)) l.2.1
  have s := sub_pm M (a := float64One) trivial l.1 (by rw [val_float64One]; linarith)
    (by rw [val_float64One]; exact le_big (by linarith))
  rw [val_float64One] at s
  refine ⟨s.1, le_trans ?_ s.2.1, s.2.2.trans ?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub_le_sub_left l.2.2 1) (by linarith))
    unfold u; norm_num
  · refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left l.2.1 1) (by linarith)) ?_
    unfold u; norm_num

private lemma up_spec (M : ArithModel) : (up M).IsFin ∧ 1 + 890 * u ≤ (up M).val ∧ (up M).val ≤ 1 + 910 * u := by
  have l := lit_pm M (x := 1 / 10 ^ 13) (big_lo (by norm_num)) (by norm_num)
  have hu := u_small
  have hu0 := u_pos
  have l1 : (lit M (1 / 10 ^ 13)).val ≤ 1 := l.2.2.trans (by unfold u; norm_num)
  have l0 : 0 ≤ (lit M (1 / 10 ^ 13)).val := le_trans (mul_nonneg (by linarith) (by norm_num)) l.2.1
  have s := add_pm M (a := float64One) trivial l.1 (by rw [val_float64One]; linarith)
    (by rw [val_float64One]; exact le_big (by linarith))
  rw [val_float64One] at s
  refine ⟨s.1, le_trans ?_ s.2.1, s.2.2.trans ?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add_right l.2.1 1) (by linarith))
    unfold u; norm_num
  · refine le_trans (mul_le_mul_of_nonneg_left (add_le_add_right l.2.2 1) (by linarith)) ?_
    unfold u; norm_num

/-- A rounded product with a factor near a known number. -/
private lemma chain {p x y X Y c : ℝ} (h : p ≤ c * (x * y)) (c0 : 0 ≤ c) (x0 : 0 ≤ x) (y0 : 0 ≤ y)
    (hx : x ≤ X) (hy : y ≤ Y) : p ≤ c * (X * Y) :=
  h.trans (mul_le_mul_of_nonneg_left (mul_le_mul hx hy y0 (x0.trans hx)) c0)

private lemma chain' {p x y X Y c : ℝ} (h : c * (x * y) ≤ p) (c0 : 0 ≤ c) (X0 : 0 ≤ X) (Y0 : 0 ≤ Y)
    (hx : X ≤ x) (hy : Y ≤ y) : c * (X * Y) ≤ p :=
  le_trans (mul_le_mul_of_nonneg_left (mul_le_mul hx hy Y0 (X0.trans hx)) c0) h

/-! ### The mesh lines in exact arithmetic -/

private lemma below_line {x S ρ z R : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) (S0 : 0 ≤ S) (S2 : S ^ 2 = 1 - x ^ 2)
    (ρ0 : 0 ≤ ρ) (z0 : 0 ≤ z) (R0 : 0 ≤ R) (R2 : R ^ 2 = ρ ^ 2 + z ^ 2) (h : z ≤ x * R) :
    R * S ≤ ρ ∧ z * S ≤ x * ρ := by
  have h2 : z ^ 2 ≤ x ^ 2 * R ^ 2 := by
    have := pow_le_pow_left₀ z0 h 2; rwa [mul_pow] at this
  constructor
  · refine le_of_pow_le_pow_left₀ two_ne_zero ρ0 ?_
    rw [mul_pow, S2]
    linear_combination h2 + R2
  · refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg x0 ρ0) ?_
    rw [mul_pow, mul_pow, S2]
    rw [R2] at h2
    linear_combination h2

private lemma above_line {x S ρ z R : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) (S0 : 0 ≤ S) (S2 : S ^ 2 = 1 - x ^ 2)
    (ρ0 : 0 ≤ ρ) (z0 : 0 ≤ z) (R0 : 0 ≤ R) (R2 : R ^ 2 = ρ ^ 2 + z ^ 2) (h : x * R ≤ z) :
    ρ ≤ R * S ∧ x * ρ ≤ z * S := by
  have h2 : x ^ 2 * R ^ 2 ≤ z ^ 2 := by
    have := pow_le_pow_left₀ (mul_nonneg x0 R0) h 2; rwa [mul_pow] at this
  constructor
  · refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg R0 S0) ?_
    rw [mul_pow, S2]
    linear_combination h2 - R2
  · refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg z0 S0) ?_
    rw [mul_pow, mul_pow, S2]
    rw [R2] at h2
    linear_combination h2

/-! ### The held sine and the held slopes -/

private lemma sin_spec (M : ArithModel) {x : Float64Val} (xf : x.IsFin) (x0 : 0 ≤ x.val) (x1 : x.val ≤ 1)
    (gap : 1 - x.val = 0 ∨ 99 / 10 ^ 14 ≤ 1 - x.val) :
    (sinOf M x).IsFin ∧ (1 - 3 * u) * Real.sqrt (1 - x.val ^ 2) ≤ (sinOf M x).val ∧
      (sinOf M x).val ≤ (1 + 3 * u) * Real.sqrt (1 - x.val ^ 2) := by
  have hu := u_small
  have hu0 := u_pos
  have d0 : 0 ≤ 1 - x.val := by linarith
  have s := sub_pm M (a := float64One) trivial xf (by rw [val_float64One]; linarith)
    (by rw [val_float64One]; exact le_big (by linarith))
  have t := add_pm M (a := float64One) trivial xf (by rw [val_float64One]; linarith)
    (by rw [val_float64One]; exact le_big (by linarith))
  rw [val_float64One] at s t
  unfold sinOf
  set p := M.sub_rn float64One x with hp
  set q := M.add_rn float64One x with hq
  have p0 : 0 ≤ p.val := le_trans (mul_nonneg (by linarith) d0) s.2.1
  have q0 : 0 ≤ q.val := le_trans (mul_nonneg (by linarith) (by linarith)) t.2.1
  have p2 : p.val ≤ 2 := s.2.2.trans ((mul_le_mul (show 1 + u ≤ 2 by linarith) (show 1 - x.val ≤ 1 by linarith)
    d0 zero_le_two).trans (by norm_num))
  have q3 : q.val ≤ 3 := t.2.2.trans ((mul_le_mul (show 1 + u ≤ 3 / 2 by linarith) (show 1 + x.val ≤ 2 by linarith)
    (by linarith) (by norm_num)).trans (by norm_num))
  have pq : Mod (p.val * q.val) := by
    rcases gap with h | h
    · left
      have : p.val = 0 := le_antisymm (by have := s.2.2; rwa [h, mul_zero] at this) p0
      rw [this, zero_mul]
    · right
      constructor
      · have p1 : 1 / 10 ^ 13 ≤ p.val := by
          refine le_trans ?_ s.2.1
          refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by linarith))
          unfold u; norm_num
        have q1 : (1 : ℝ) / 2 ≤ q.val := by
          refine le_trans ?_ t.2.1
          refine le_trans ?_ (mul_le_mul_of_nonneg_left (show 1 ≤ 1 + x.val by linarith) (by linarith))
          linarith
        exact le_trans (by norm_num) (mul_le_mul p1 q1 (by norm_num) p0)
      · exact (mul_le_mul p2 q3 q0 zero_le_two).trans (by norm_num)
  have m := mul0 M s.1 t.1 pq
  set w := M.mul_rn p q with hw
  have w0 : 0 ≤ w.val := le_trans (mul_nonneg (by linarith) (mul_nonneg p0 q0)) m.2.1
  have w6 : w.val ≤ 10 ^ 60 := m.2.2.trans ((mul_le_mul (show 1 + u ≤ 2 by linarith) (mul_le_mul p2 q3 q0
    zero_le_two) (mul_nonneg p0 q0) zero_le_two).trans (by norm_num))
  have r := sqrt0 M m.1 w0 w6
  have e : 1 - x.val ^ 2 = (1 - x.val) * (1 + x.val) := by ring
  set E := 1 - x.val ^ 2 with hE
  have E0 : 0 ≤ E := by rw [e]; exact mul_nonneg d0 (by linarith)
  have w_hi : w.val ≤ (1 + u) ^ 3 * E := by
    have h := chain m.2.2 (by linarith) p0 q0 s.2.2 t.2.2
    rw [e]; exact h.trans (le_of_eq (by ring))
  have w_lo : (1 - u) ^ 3 * E ≤ w.val := by
    have h := chain' m.2.1 (by linarith) (mul_nonneg (by linarith) d0)
      (mul_nonneg (by linarith) (by linarith : (0 : ℝ) ≤ 1 + x.val)) s.2.1 t.2.1
    rw [e]; exact le_trans (le_of_eq (by ring)) h
  refine ⟨r.1, le_trans ?_ r.2.1, r.2.2.trans ?_⟩
  · have k : (1 - 3 * u) ^ 2 ≤ (1 - u) ^ 5 := by
      have : (0 : ℝ) ≤ 1 - u := by linarith
      unfold u; norm_num
    have h : (1 - 3 * u) * Real.sqrt E ≤ Real.sqrt ((1 - u) ^ 2 * w.val) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, Real.sq_sqrt E0]
      refine (mul_le_mul_of_nonneg_right k E0).trans ?_
      have := mul_le_mul_of_nonneg_left w_lo (sq_nonneg (1 - u))
      exact le_trans (le_of_eq (by ring)) this
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith : (0 : ℝ) ≤ 1 - u)] at h
  · have k : (1 + u) ^ 5 ≤ (1 + 3 * u) ^ 2 := by unfold u; norm_num
    have h : Real.sqrt ((1 + u) ^ 2 * w.val) ≤ (1 + 3 * u) * Real.sqrt E := by
      rw [Real.sqrt_le_left (mul_nonneg (by linarith) (Real.sqrt_nonneg _)), mul_pow (1 + 3 * u), Real.sq_sqrt E0]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right k E0)
      have := mul_le_mul_of_nonneg_left w_hi (sq_nonneg (1 + u))
      exact this.trans (le_of_eq (by ring))
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith : (0 : ℝ) ≤ 1 + u)] at h

/-- A held slope `RN(RN(p / q) * f)` for a quotient that is 0 or moderate. -/
private lemma slope (M : ArithModel) {p q f : Float64Val} (pf : p.IsFin) (qf : q.IsFin) (ff : f.IsFin)
    (p0 : 0 ≤ p.val) (q0 : 0 < q.val) (h : p.val / q.val = 0 ∨ (1 / 10 ^ 30 ≤ p.val / q.val ∧ p.val / q.val ≤ 10 ^ 30))
    (f_lo : 1 / 2 ≤ f.val) (f_hi : f.val ≤ 2) :
    (M.mul_rn (M.div_rn p q) f).IsFin ∧ 0 ≤ (M.mul_rn (M.div_rn p q) f).val ∧
      (1 - u) ^ 2 * (p.val / q.val * f.val) ≤ (M.mul_rn (M.div_rn p q) f).val ∧
      (M.mul_rn (M.div_rn p q) f).val ≤ (1 + u) ^ 2 * (p.val / q.val * f.val) := by
  have hu := u_small
  have hu0 := u_pos
  have f0 : 0 ≤ f.val := by linarith
  have c0 : 0 ≤ p.val / q.val := div_nonneg p0 q0.le
  have d := div0 M pf qf q0 (h.imp id fun h => ⟨le_trans (by norm_num) h.1, h.2.trans (by norm_num)⟩)
  set t := M.div_rn p q with ht
  set c := p.val / q.val with hc
  have t0 : 0 ≤ t.val := le_trans (mul_nonneg (by linarith) c0) d.2.1
  have tm : Mod (t.val * f.val) := by
    rcases h with h | ⟨l, g⟩
    · left
      have : t.val = 0 := le_antisymm (by have := d.2.2; rwa [h, mul_zero] at this) t0
      rw [this, zero_mul]
    · right
      have t_lo : 1 / 10 ^ 31 ≤ t.val := by
        refine le_trans ?_ d.2.1
        refine le_trans ?_ (mul_le_mul_of_nonneg_left l (by linarith))
        unfold u; norm_num
      have t_hi : t.val ≤ 10 ^ 31 := by
        refine d.2.2.trans ((mul_le_mul (show 1 + u ≤ 2 by linarith) g c0 zero_le_two).trans (by norm_num))
      exact ⟨le_trans (by norm_num) (mul_le_mul t_lo f_lo (by norm_num) t0),
        (mul_le_mul t_hi f_hi f0 (by positivity)).trans (by norm_num)⟩
  have m := mul0 M d.1 ff tm
  have u1 : 0 ≤ 1 - u := by linarith
  refine ⟨m.1, le_trans (mul_nonneg u1 (mul_nonneg t0 f0)) m.2.1, ?_, ?_⟩
  · have h1 := chain' m.2.1 u1 (mul_nonneg u1 c0) f0 d.2.1 le_rfl
    exact le_trans (le_of_eq (by ring)) h1
  · have h1 := chain m.2.2 (by linarith) t0 f0 d.2.2 le_rfl
    exact h1.trans (le_of_eq (by ring))

/-- A held end `RN(RN(R s) f)`. -/
private lemma endv (M : ArithModel) {R s f : Float64Val} (Rf : R.IsFin) (sf : s.IsFin) (ff : f.IsFin)
    (R0 : R.val = 0 ∨ (1 / 10 ^ 13 ≤ R.val ∧ R.val ≤ 10 ^ 13))
    (s0 : s.val = 0 ∨ (1 / 10 ^ 30 ≤ s.val ∧ s.val ≤ 2)) (f_lo : 1 / 2 ≤ f.val) (f_hi : f.val ≤ 2) :
    (M.mul_rn (M.mul_rn R s) f).IsFin ∧ (1 - u) ^ 2 * (R.val * s.val * f.val) ≤ (M.mul_rn (M.mul_rn R s) f).val ∧
      (M.mul_rn (M.mul_rn R s) f).val ≤ (1 + u) ^ 2 * (R.val * s.val * f.val) := by
  have hu := u_small
  have hu0 := u_pos
  have f0 : 0 ≤ f.val := by linarith
  have u1 : 0 ≤ 1 - u := by linarith
  have Rn : 0 ≤ R.val := by rcases R0 with h | h <;> [exact h.ge; exact le_trans (by norm_num) h.1]
  have sn : 0 ≤ s.val := by rcases s0 with h | h <;> [exact h.ge; exact le_trans (by norm_num) h.1]
  have m1m : Mod (R.val * s.val) := by
    rcases R0 with h | ⟨l, g⟩
    · left; rw [h, zero_mul]
    rcases s0 with h | ⟨l', g'⟩
    · left; rw [h, mul_zero]
    exact Or.inr ⟨le_trans (by norm_num) (mul_le_mul l l' (by norm_num) Rn),
      (mul_le_mul g g' sn (by positivity)).trans (by norm_num)⟩
  have m1 := mul0 M Rf sf m1m
  set t := M.mul_rn R s with ht
  have t0 : 0 ≤ t.val := le_trans (mul_nonneg u1 (mul_nonneg Rn sn)) m1.2.1
  have m2m : Mod (t.val * f.val) := by
    by_cases h : R.val * s.val = 0
    · left
      have : t.val = 0 := le_antisymm (by have := m1.2.2; rwa [h, mul_zero] at this) t0
      rw [this, zero_mul]
    · right
      obtain ⟨l, g⟩ := m1m.resolve_left h
      have hR : 1 / 10 ^ 13 ≤ R.val ∧ R.val ≤ 10 ^ 13 := R0.resolve_left fun e => h (by rw [e, zero_mul])
      have hs : 1 / 10 ^ 30 ≤ s.val ∧ s.val ≤ 2 := s0.resolve_left fun e => h (by rw [e, mul_zero])
      have p_lo : 1 / 10 ^ 43 ≤ R.val * s.val :=
        le_trans (by norm_num) (mul_le_mul hR.1 hs.1 (by norm_num) Rn)
      have p_hi : R.val * s.val ≤ 10 ^ 14 := (mul_le_mul hR.2 hs.2 sn (by positivity)).trans (by norm_num)
      have t_lo : 1 / 10 ^ 44 ≤ t.val := by
        refine le_trans ?_ m1.2.1
        refine le_trans ?_ (mul_le_mul_of_nonneg_left p_lo u1)
        unfold u; norm_num
      have t_hi : t.val ≤ 10 ^ 15 :=
        m1.2.2.trans ((mul_le_mul (show 1 + u ≤ 2 by linarith) p_hi (mul_nonneg Rn sn) zero_le_two).trans
          (by norm_num))
      exact ⟨le_trans (by norm_num) (mul_le_mul t_lo f_lo (by norm_num) t0),
        (mul_le_mul t_hi f_hi f0 (by positivity)).trans (by norm_num)⟩
  have m2 := mul0 M m1.1 ff m2m
  refine ⟨m2.1, ?_, ?_⟩
  · have h1 := chain' m2.2.1 u1 (mul_nonneg u1 (mul_nonneg Rn sn)) f0 m1.2.1 le_rfl
    exact le_trans (le_of_eq (by ring)) h1
  · have h1 := chain m2.2.2 (by linarith) t0 f0 m1.2.2 le_rfl
    exact h1.trans (le_of_eq (by ring))

/-! ### The marks -/

private lemma neighbours_spec : ∀ (l : List Float64Val), l.Pairwise (fun a b => a.val ≤ b.val) →
    ∀ v : ℝ, (∃ x ∈ l, x.val ≤ v) → (∃ y ∈ l, v ≤ y.val) →
    ∃ p ∈ neighbours l, p.1 ∈ l ∧ p.2 ∈ l ∧ p.1.val ≤ v ∧ v ≤ p.2.val ∧ p.1.val ≤ p.2.val ∧
      ∀ m ∈ l, ¬(p.1.val < m.val ∧ m.val < p.2.val)
  | [], _, _, ⟨_, h, _⟩, _ => by simp at h
  | [x], _, v, ⟨a, ha, h1⟩, ⟨b, hb, h2⟩ => by
    rw [List.mem_singleton] at ha hb
    rw [ha] at h1
    rw [hb] at h2
    refine ⟨(x, x), by simp [neighbours], by simp, by simp, h1, h2, le_rfl, fun m _ h => ?_⟩
    exact absurd (h.1.trans h.2) (lt_irrefl _)
  | [x, y], hs, v, ⟨a, ha, h1⟩, ⟨b, hb, h2⟩ => by
    have xy : x.val ≤ y.val := (List.pairwise_cons.1 hs).1 y (by simp)
    have h1' : x.val ≤ v := by
      rcases List.mem_cons.1 ha with rfl | ha
      · exact h1
      · rw [List.mem_singleton] at ha; subst ha; exact xy.trans h1
    have h2' : v ≤ y.val := by
      rcases List.mem_cons.1 hb with rfl | hb
      · exact h2.trans xy
      · rw [List.mem_singleton] at hb; subst hb; exact h2
    refine ⟨(x, y), by simp [neighbours], by simp, by simp, h1', h2', xy, fun m hm h => ?_⟩
    rcases List.mem_cons.1 hm with rfl | hm
    · exact lt_irrefl _ h.1
    · rw [List.mem_singleton] at hm; subst hm; exact lt_irrefl _ h.2
  | x :: y :: z :: l, hs, v, ⟨a, ha, h1⟩, ⟨b, hb, h2⟩ => by
    have hx := (List.pairwise_cons.1 hs).1
    have hs' := (List.pairwise_cons.1 hs).2
    have xy : x.val ≤ y.val := hx y (by simp)
    have hy : ∀ m ∈ y :: z :: l, y.val ≤ m.val := by
      intro m hm
      rcases List.mem_cons.1 hm with rfl | hm
      · exact le_rfl
      · exact (List.pairwise_cons.1 hs').1 m hm
    have h1' : x.val ≤ v := by
      rcases List.mem_cons.1 ha with rfl | ha
      · exact h1
      · exact (hx a ha).trans h1
    by_cases hv : v ≤ y.val
    · refine ⟨(x, y), by simp [neighbours], by simp, by simp, h1', hv, xy, fun m hm h => ?_⟩
      rcases List.mem_cons.1 hm with rfl | hm
      · exact lt_irrefl _ h.1
      · exact absurd h.2 (not_lt.2 (hy m hm))
    · have hv' : y.val ≤ v := (not_le.1 hv).le
      have hb' : b ∈ y :: z :: l := by
        rcases List.mem_cons.1 hb with rfl | hb
        · exact absurd (h2.trans xy) hv
        · exact hb
      obtain ⟨p, hp, m1, m2, q1, q2, q3, free⟩ :=
        neighbours_spec (y :: z :: l) hs' v ⟨y, by simp, hv'⟩ ⟨b, hb', h2⟩
      refine ⟨p, by simp only [neighbours]; exact List.mem_cons_of_mem _ hp, List.mem_cons_of_mem _ m1,
        List.mem_cons_of_mem _ m2, q1, q2, q3, fun m hm h => ?_⟩
      rcases List.mem_cons.1 hm with rfl | hm
      · exact absurd (h.1.trans_le' (hy _ m1)) (not_lt.2 xy)
      · exact free m hm h

private lemma mem_marks (M : ArithModel) (D : Data) (m : Float64Val) : m ∈ marks M D ↔ m ∈ rawMarks M D := by
  classical
  unfold marks
  rw [List.mem_dedup, List.mem_mergeSort]

private lemma marks_sorted (M : ArithModel) (D : Data) : (marks M D).Pairwise (fun a b => a.val ≤ b.val) := by
  classical
  unfold marks
  refine List.Pairwise.sublist (List.dedup_sublist _) ?_
  have h := List.pairwise_mergeSort (le := fun a b : Float64Val => decide (a.val ≤ b.val))
    (fun a b c h1 h2 => by
      rw [decide_eq_true_iff] at h1 h2 ⊢; exact h1.trans h2)
    (fun a b => by
      rcases le_total a.val b.val with h | h <;> simp [h]) (rawMarks M D)
  exact h.imp fun h => of_decide_eq_true h

private lemma raw_between (M : ArithModel) (D : Data) (sf : D.v_start.IsFin) (ef : D.v_end.IsFin)
    (le : D.v_start.val ≤ D.v_end.val) (m : Float64Val) (hm : m ∈ rawMarks M D) :
    m.IsFin ∧ D.v_start.val ≤ m.val ∧ m.val ≤ D.v_end.val := by
  classical
  have between : ∀ m : Float64Val, Float64Val.lt D.v_start m → Float64Val.lt m D.v_end →
      m.IsFin ∧ D.v_start.val ≤ m.val ∧ m.val ≤ D.v_end.val := by
    intro m h1 h2
    have mf : m.IsFin := by
      cases hs : D.v_start <;> rw [hs] at sf h1 <;> try exact sf.elim
      cases he : D.v_end <;> rw [he] at ef h2 <;> try exact ef.elim
      cases m
      · trivial
      · exact h2.elim
      · exact h1.elim
      · exact h1.elim
    exact ⟨mf, ((lt_fin sf mf).1 h1).le, ((lt_fin mf ef).1 h2).le⟩
  unfold rawMarks at hm
  rcases List.mem_append.1 hm with hm | hm
  · rcases List.mem_append.1 hm with hm | hm
    · rcases List.mem_cons.1 hm with rfl | hm
      · exact ⟨sf, le_rfl, le⟩
      · rw [List.mem_singleton] at hm; subst hm; exact ⟨ef, le, le_rfl⟩
    · split_ifs at hm with h
      · rw [List.mem_singleton] at hm; subst hm; exact between _ h.1 h.2
      · simp at hm
  · obtain ⟨f, _, hm⟩ := List.mem_flatMap.1 hm
    obtain ⟨g, _, hm⟩ := List.mem_filterMap.1 hm
    split_ifs at hm with h
    obtain ⟨t, _, ht⟩ := Option.bind_eq_some_iff.1 hm
    split_ifs at ht with k
    obtain rfl := Option.some.inj ht
    exact between _ k.1 k.2

/-! ### The contract -/

/-- The assumptions of the page's section `pieces` (`Audit/holds/covers.md`, "Assumes") that the cover uses. The
page names the supplier of each. `R i` is the exact radius `R_i` for `i < nr` (`R_nr` is infinite). The page asks
`r1 < r2`, `z1 < z2`; its bullet on boxes at the origin and the tests of lines 87 and 105 are not here (the two
tests are steps of the definition). -/
structure Good (mesh : Mesh) (R : ℕ → ℝ) (r1 r2 z1 z2 : Float64Val) : Prop where
  /-- Page, "The t knots and the x knots increase strictly", with `L0 > 0`, which the page takes from test :84. -/
  R0 : R 0 = 0
  R_inc : ∀ i k, i < k → k < mesh.nr → R i < R k
  /-- Page, "The held radii do not decrease and have a relative error <= 3.1u, except the last one". The last held
  radius is `L0 / 1e-300` rounded (`holds/enclosures.py`, `Mesh.__init__`): only its order is used. -/
  rk_fin : ∀ i < mesh.nr, (mesh.rk i).IsFin ∧ |(mesh.rk i).val - R i| ≤ 31 / 10 * u * R i
  rk_mono : ∀ i k, i ≤ k → k < mesh.nr → (mesh.rk i).val ≤ (mesh.rk k).val
  rk_last : Float64Val.le (mesh.rk (mesh.nr - 1)) (mesh.rk mesh.nr)
  nr_pos : 1 ≤ mesh.nr
  /-- Test, lines 78-79. The test compares with the double `1e-12`, which is a little below `10^-12`: so the lower
  end here is `99 / 10^14`. -/
  rk_mod : ∀ i < mesh.nr, (mesh.rk i).val = 0 ∨ (99 / 10 ^ 14 ≤ (mesh.rk i).val ∧ (mesh.rk i).val ≤ 10 ^ 12)
  /-- Page, "the x knots increase strictly from 0 to 1". The held knots are the knots of the cells `M_ij`. -/
  xk_fin : ∀ j ≤ mesh.nx, (mesh.xk j).IsFin
  x0 : (mesh.xk 0).val = 0
  x1 : (mesh.xk mesh.nx).val = 1
  x_inc : ∀ j k, j < k → k ≤ mesh.nx → (mesh.xk j).val < (mesh.xk k).val
  /-- Test, lines 78-79, on `x_j` and `1 - x_j`. -/
  xk_mod : ∀ j ≤ mesh.nx, ((mesh.xk j).val = 0 ∨ 99 / 10 ^ 14 ≤ (mesh.xk j).val) ∧
    (1 - (mesh.xk j).val = 0 ∨ 99 / 10 ^ 14 ≤ 1 - (mesh.xk j).val)
  /-- Data check `models/exact_checks.py:236-238`, and the test of lines 78-79. -/
  box_fin : r1.IsFin ∧ r2.IsFin ∧ z1.IsFin ∧ z2.IsFin
  box_r : 0 ≤ r1.val ∧ r1.val < r2.val
  box_z : 0 ≤ z1.val ∧ z1.val < z2.val
  box_mod : ∀ v ∈ [r1.val, r2.val, z1.val, z2.val], v = 0 ∨ (99 / 10 ^ 14 ≤ v ∧ v ≤ 10 ^ 12)

private lemma hyp_spec {a b f : Float64Val} (af : a.IsFin) (bf : b.IsFin) (a0 : 0 ≤ a.val) (b0 : 0 ≤ b.val)
    (am : a.val = 0 ∨ (99 / 10 ^ 14 ≤ a.val ∧ a.val ≤ 10 ^ 12))
    (bm : b.val = 0 ∨ (99 / 10 ^ 14 ≤ b.val ∧ b.val ≤ 10 ^ 12)) (h : f ∈ math.hypot100 a b) :
    let y := Real.sqrt (a.val ^ 2 + b.val ^ 2)
    f.IsFin ∧ (1 - 100 * u) * y ≤ f.val ∧ f.val ≤ (1 + 100 * u) * y ∧ (y = 0 ∨ 99 / 10 ^ 14 ≤ y) ∧
      y ≤ 2 * 10 ^ 12 := by
  intro y
  have hu0 := u_pos
  have y0 : 0 ≤ y := Real.sqrt_nonneg _
  have a_le : a.val ≤ 10 ^ 12 := by rcases am with h | h <;> [(rw [h]; positivity); exact h.2]
  have b_le : b.val ≤ 10 ^ 12 := by rcases bm with h | h <;> [(rw [h]; positivity); exact h.2]
  have y_hi : y ≤ 2 * 10 ^ 12 := by
    rw [Real.sqrt_le_left (by positivity)]
    have h1 := pow_le_pow_left₀ a0 a_le 2
    have h2 := pow_le_pow_left₀ b0 b_le 2
    nlinarith
  have part : ∀ c : ℝ, 0 ≤ c → c ^ 2 ≤ a.val ^ 2 + b.val ^ 2 → c ≤ y := fun c c0 h =>
    Real.le_sqrt_of_sq_le h
  have y_lo : y = 0 ∨ 99 / 10 ^ 14 ≤ y := by
    rcases am with ha | ha
    · rcases bm with hb | hb
      · left; change Real.sqrt _ = 0; rw [ha, hb]; simp
      · right; exact hb.1.trans (part _ b0 (le_add_of_nonneg_left (sq_nonneg _)))
    · right; exact ha.1.trans (part _ a0 (le_add_of_nonneg_right (sq_nonneg _)))
  have big : (2 * 10 ^ 12 : ℝ) ≤ omegaMax / 2 := by
    have := two_zpow_le_omegaMax (e := 100) (by norm_num)
    have h2 : (4 * 10 ^ 12 : ℝ) ≤ 2 ^ (100 : ℤ) := by norm_num
    linarith
  have normal : y = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |y| := by
    refine y_lo.imp id fun h => ?_
    rw [abs_of_nonneg y0]
    exact normal_of (big_lo (le_trans (by norm_num) h))
  obtain ⟨ff, e⟩ := h ⟨af, bf⟩ normal (by rw [abs_of_nonneg y0]; exact y_hi.trans big)
  rw [abs_of_nonneg y0, abs_le] at e
  change -(100 * u * y) ≤ f.val - y ∧ f.val - y ≤ 100 * u * y at e
  exact ⟨ff, by linarith [e.1], by linarith [e.2], y_lo, y_hi⟩

/-- Lines 81-82: the widened ranges contain the radius and `z / R` of every point of the box. -/
private lemma ranges (M : ArithModel) {r1 r2 z1 z2 h1 h2 h3 h4 : Float64Val} {mesh : Mesh} {R : ℕ → ℝ}
    (g : Good mesh R r1 r2 z1 z2) (m1 : h1 ∈ math.hypot100 r1 z1) (m2 : h2 ∈ math.hypot100 r2 z2)
    (m3 : h3 ∈ math.hypot100 r2 z1) (m4 : h4 ∈ math.hypot100 r1 z2) {ρ z : ℝ} (ρ1 : r1.val ≤ ρ) (ρ2 : ρ ≤ r2.val)
    (ζ1 : z1.val ≤ z) (ζ2 : z ≤ z2.val) :
    let Rp := Real.sqrt (ρ ^ 2 + z ^ 2)
    let r_lo := M.mul_rn h1 (down M)
    let r_hi := M.mul_rn h2 (up M)
    let x_lo := M.mul_rn (M.div_rn z1 h3) (down M)
    let x_hi := M.mul_rn (M.div_rn z2 h4) (up M)
    r_lo.IsFin ∧ r_hi.IsFin ∧ x_lo.IsFin ∧ x_hi.IsFin ∧
    r_lo.val ≤ Rp * (1 - 700 * u) ∧ Rp * (1 + 700 * u) ≤ r_hi.val ∧
    (0 < Rp → x_lo.val ≤ z / Rp ∧ z / Rp < x_hi.val) := by
  intro Rp r_lo r_hi x_lo x_hi
  have hu := u_small
  have hu0 := u_pos
  obtain ⟨r1f, r2f, z1f, z2f⟩ := g.box_fin
  obtain ⟨r10, r12⟩ := g.box_r
  obtain ⟨z10, z12⟩ := g.box_z
  have m_r1 := g.box_mod r1.val (by simp)
  have m_r2 := g.box_mod r2.val (by simp)
  have m_z1 := g.box_mod z1.val (by simp)
  have m_z2 := g.box_mod z2.val (by simp)
  have r20 : 0 < r2.val := lt_of_le_of_lt r10 r12
  have z20 : 0 < z2.val := lt_of_le_of_lt z10 z12
  have ρ0 : 0 ≤ ρ := r10.trans ρ1
  have z0 : 0 ≤ z := z10.trans ζ1
  have Rp0 : 0 ≤ Rp := Real.sqrt_nonneg _
  obtain ⟨f1, l1, u1, y1, b1⟩ := hyp_spec r1f z1f r10 z10 m_r1 m_z1 m1
  obtain ⟨f2, l2, u2, y2, b2⟩ := hyp_spec r2f z2f r20.le z20.le m_r2 m_z2 m2
  obtain ⟨f3, l3, u3, y3, b3⟩ := hyp_spec r2f z1f r20.le z10 m_r2 m_z1 m3
  obtain ⟨f4, l4, u4, y4, b4⟩ := hyp_spec r1f z2f r10 z20.le m_r1 m_z2 m4
  set Y1 := Real.sqrt (r1.val ^ 2 + z1.val ^ 2) with hY1
  set Y2 := Real.sqrt (r2.val ^ 2 + z2.val ^ 2) with hY2
  set Y3 := Real.sqrt (r2.val ^ 2 + z1.val ^ 2) with hY3
  set Y4 := Real.sqrt (r1.val ^ 2 + z2.val ^ 2) with hY4
  have Y1R : Y1 ≤ Rp := Real.sqrt_le_sqrt (add_le_add (pow_le_pow_left₀ r10 ρ1 2) (pow_le_pow_left₀ z10 ζ1 2))
  have RY2 : Rp ≤ Y2 := Real.sqrt_le_sqrt (add_le_add (pow_le_pow_left₀ ρ0 ρ2 2) (pow_le_pow_left₀ z0 ζ2 2))
  have Y10 : 0 ≤ Y1 := Real.sqrt_nonneg _
  have Y2p : 0 < Y2 := Real.sqrt_pos.2 (by positivity)
  have Y3p : 0 < Y3 := Real.sqrt_pos.2 (by positivity)
  have Y4p : 0 < Y4 := Real.sqrt_pos.2 (by positivity)
  have big12 : ∀ {y : ℝ}, 0 < y → (y = 0 ∨ 99 / 10 ^ 14 ≤ y) → 99 / 10 ^ 14 ≤ y := fun p h =>
    h.resolve_left p.ne'
  have f_lo : ∀ {h : Float64Val} {y : ℝ}, (1 - 100 * u) * y ≤ h.val → 99 / 10 ^ 14 ≤ y → 1 / 10 ^ 13 ≤ h.val := by
    intro h y l p
    refine le_trans ?_ l
    refine le_trans ?_ (mul_le_mul_of_nonneg_left p (by linarith))
    unfold u; norm_num
  have f_hi : ∀ {h : Float64Val} {y : ℝ}, h.val ≤ (1 + 100 * u) * y → 0 ≤ y → y ≤ 2 * 10 ^ 12 → h.val ≤ 10 ^ 13 := by
    intro h y l y0 b
    refine l.trans ?_
    refine (mul_le_mul (show 1 + 100 * u ≤ 2 by linarith) b y0 zero_le_two).trans (by norm_num)
  obtain ⟨df, dl, du⟩ := down_spec M
  obtain ⟨uf, ul, uu⟩ := up_spec M
  have d0 : 0 ≤ (down M).val := le_trans (by linarith) dl
  have up0 : 0 ≤ (up M).val := le_trans (by linarith) ul
  -- r_lo
  have lo_part : r_lo.IsFin ∧ r_lo.val ≤ Rp * (1 - 700 * u) := by
    have h1n : 0 ≤ h1.val := le_trans (mul_nonneg (by linarith) Y10) l1
    have mm : Mod (h1.val * (down M).val) := by
      rcases y1 with h | h
      · left
        have : h1.val = 0 := le_antisymm (by rw [h, mul_zero] at u1; exact u1) h1n
        rw [this, zero_mul]
      · right
        have a := f_lo l1 h
        have b := f_hi u1 Y10 b1
        have dl' : 1 / 2 ≤ (down M).val := le_trans (by linarith) dl
        exact ⟨le_trans (by norm_num) (mul_le_mul a dl' (by norm_num) h1n),
          (mul_le_mul b (show (down M).val ≤ 1 by linarith) d0 (by positivity)).trans (by norm_num)⟩
    have m := mul0 M f1 df mm
    refine ⟨m.1, ?_⟩
    have h := chain m.2.2 (by linarith) h1n d0 (u1.trans (mul_le_mul_of_nonneg_left Y1R (by linarith))) du
    refine h.trans ?_
    have k : (1 + u) * (1 + 100 * u) * (1 - 890 * u) ≤ 1 - 700 * u := by unfold u; norm_num
    have := mul_le_mul_of_nonneg_left k Rp0
    exact le_trans (le_of_eq (by ring)) this
  have hi_part : r_hi.IsFin ∧ Rp * (1 + 700 * u) ≤ r_hi.val := by
    have a := f_lo l2 (big12 Y2p y2)
    have b := f_hi u2 Y2p.le b2
    have h2n : 0 ≤ h2.val := le_trans (by norm_num) a
    have ul' : 1 / 2 ≤ (up M).val := le_trans (by linarith) ul
    have mm : Mod (h2.val * (up M).val) := Or.inr ⟨le_trans (by norm_num) (mul_le_mul a ul' (by norm_num) h2n),
      (mul_le_mul b (show (up M).val ≤ 2 by linarith) up0 (by positivity)).trans (by norm_num)⟩
    have m := mul0 M f2 uf mm
    refine ⟨m.1, ?_⟩
    have h := chain' m.2.1 (by linarith) (mul_nonneg (by linarith) Rp0) (by linarith : (0 : ℝ) ≤ 1 + 890 * u)
      ((mul_le_mul_of_nonneg_left RY2 (by linarith)).trans l2) ul
    refine le_trans ?_ h
    have k : 1 + 700 * u ≤ (1 - u) * (1 - 100 * u) * (1 + 890 * u) := by unfold u; norm_num
    have := mul_le_mul_of_nonneg_left k Rp0
    exact this.trans (le_of_eq (by ring))
  -- the quotients
  have quot : ∀ {num h f : Float64Val} {y : ℝ}, num.IsFin → 0 ≤ num.val →
      (num.val = 0 ∨ (99 / 10 ^ 14 ≤ num.val ∧ num.val ≤ 10 ^ 12)) → h.IsFin → 0 < y → 99 / 10 ^ 14 ≤ y →
      y ≤ 2 * 10 ^ 12 → (1 - 100 * u) * y ≤ h.val → h.val ≤ (1 + 100 * u) * y → f.IsFin →
      1 / 2 ≤ f.val → f.val ≤ 2 →
      (M.mul_rn (M.div_rn num h) f).IsFin ∧
        (1 - u) ^ 2 * (num.val / h.val * f.val) ≤ (M.mul_rn (M.div_rn num h) f).val ∧
        (M.mul_rn (M.div_rn num h) f).val ≤ (1 + u) ^ 2 * (num.val / h.val * f.val) := by
    intro num h f y nf n0 nm hf yp yl yh l hh ff fl fh
    have a := f_lo l yl
    have b := f_hi hh yp.le yh
    have h0 : 0 < h.val := lt_of_lt_of_le (by norm_num) a
    have q : num.val / h.val = 0 ∨ (1 / 10 ^ 30 ≤ num.val / h.val ∧ num.val / h.val ≤ 10 ^ 30) := by
      rcases nm with e | ⟨l', h'⟩
      · left; rw [e, zero_div]
      · right
        constructor
        · rw [le_div_iff₀ h0]
          exact le_trans (mul_le_mul_of_nonneg_left b (by norm_num)) (le_trans (by norm_num) l')
        · rw [div_le_iff₀ h0]
          exact h'.trans (le_trans (by norm_num) (mul_le_mul_of_nonneg_left a (by positivity)))
    have s := slope M nf hf ff n0 h0 q fl fh
    exact ⟨s.1, s.2.2.1, s.2.2.2⟩
  have xlo := quot (f := down M) z1f z10 m_z1 f3 Y3p (big12 Y3p y3) b3 l3 u3 df (le_trans (by linarith) dl)
    (by linarith)
  have xhi := quot (f := up M) z2f z20.le m_z2 f4 Y4p (big12 Y4p y4) b4 l4 u4 uf (le_trans (by linarith) ul)
    (by linarith)
  refine ⟨lo_part.1, hi_part.1, xlo.1, xhi.1, lo_part.2, hi_part.2, fun Rpos => ?_⟩
  have Rsq : Rp ^ 2 = ρ ^ 2 + z ^ 2 := Real.sq_sqrt (by positivity)
  have Y3sq : Y3 ^ 2 = r2.val ^ 2 + z1.val ^ 2 := Real.sq_sqrt (by positivity)
  have Y4sq : Y4 ^ 2 = r1.val ^ 2 + z2.val ^ 2 := Real.sq_sqrt (by positivity)
  -- monotonicity of z / R
  have mono_lo : z1.val * Rp ≤ z * Y3 := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg z0 Y3p.le) ?_
    rw [mul_pow, mul_pow, Rsq, Y3sq]
    have h : z1.val * ρ ≤ z * r2.val := mul_le_mul ζ1 ρ2 ρ0 z0
    have := pow_le_pow_left₀ (mul_nonneg z10 ρ0) h 2
    rw [mul_pow, mul_pow] at this
    linear_combination this
  have mono_hi : z * Y4 ≤ z2.val * Rp := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg z20.le Rp0) ?_
    rw [mul_pow, mul_pow, Rsq, Y4sq]
    have h : z * r1.val ≤ z2.val * ρ := mul_le_mul ζ2 ρ1 r10 z20.le
    have := pow_le_pow_left₀ (mul_nonneg z0 r10) h 2
    rw [mul_pow, mul_pow] at this
    linear_combination this
  have h3p : 0 < h3.val := lt_of_lt_of_le (by norm_num) (f_lo l3 (big12 Y3p y3))
  have h4p : 0 < h4.val := lt_of_lt_of_le (by norm_num) (f_lo l4 (big12 Y4p y4))
  have zR0 : 0 ≤ z / Rp := div_nonneg z0 Rp0
  have t3 : z1.val / h3.val * (1 - 100 * u) ≤ z / Rp := by
    have a : z1.val / Y3 ≤ z / Rp := by
      rw [div_le_div_iff₀ Y3p Rpos]; exact mono_lo
    have b : z1.val / h3.val * (1 - 100 * u) ≤ z1.val / Y3 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ h3p Y3p, mul_assoc]
      exact mul_le_mul_of_nonneg_left l3 z10
    exact b.trans a
  have t4 : z / Rp ≤ z2.val / h4.val * (1 + 100 * u) := by
    have a : z / Rp ≤ z2.val / Y4 := by
      rw [div_le_div_iff₀ Rpos Y4p]; exact mono_hi
    have b : z2.val / Y4 ≤ z2.val / h4.val * (1 + 100 * u) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ Y4p h4p, mul_assoc]
      exact mul_le_mul_of_nonneg_left u4 z20.le
    exact a.trans b
  constructor
  · refine xlo.2.2.trans ?_
    have c0 : 0 ≤ z1.val / h3.val := div_nonneg z10 h3p.le
    have k : (1 + u) ^ 2 * (1 - 890 * u) ≤ 1 - 100 * u := by unfold u; norm_num
    refine le_trans ?_ t3
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left du c0) (sq_nonneg _)) ?_
    have := mul_le_mul_of_nonneg_left k c0
    exact le_trans (le_of_eq (by ring)) this
  · refine lt_of_le_of_lt t4 (lt_of_lt_of_le ?_ xhi.2.1)
    have c0 : 0 < z2.val / h4.val := div_pos z20 h4p
    have k : 1 + 100 * u < (1 - u) ^ 2 * (1 + 890 * u) := by unfold u; norm_num
    refine lt_of_lt_of_le (mul_lt_mul_of_pos_left k c0) ?_
    refine le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ul c0.le)
      (sq_nonneg (1 - u)))

/-- A point of a box in `(v, w)` is the image of a point of `[-1, 1]^2`. -/
private lemma square {a b l h v w : ℝ} (av : a ≤ v) (vb : v ≤ b) (lw : l ≤ w) (wh : w ≤ h) :
    ∃ s1 s2 : ℝ, -1 ≤ s1 ∧ s1 ≤ 1 ∧ -1 ≤ s2 ∧ s2 ≤ 1 ∧
      (a + b) / 2 + s1 * (b - a) / 2 = v ∧ l + (h - l) * ((1 + s2) / 2) = w := by
  have one : ∀ a b v : ℝ, a ≤ v → v ≤ b → ∃ s : ℝ, -1 ≤ s ∧ s ≤ 1 ∧ (a + b) / 2 + s * (b - a) / 2 = v := by
    intro a b v av vb
    rcases (av.trans vb).eq_or_lt with h | h
    · exact ⟨0, by norm_num, zero_le_one, by rw [← h] at vb ⊢; linarith⟩
    · have d : 0 < b - a := by linarith
      refine ⟨(2 * v - a - b) / (b - a), ?_, ?_, ?_⟩
      · rw [le_div_iff₀ d]; linarith
      · rw [div_le_one d]; linarith
      · rw [div_mul_cancel₀ _ d.ne']; ring
  obtain ⟨s1, a1, a2, e1⟩ := one a b v av vb
  obtain ⟨s2, a3, a4, e2⟩ := one l h w lw wh
  exact ⟨s1, s2, a1, a2, a3, a4, e1, by linear_combination e2⟩

/-! ### One cell -/

/-- What one cell of the loop over `i` gives: the two circles (line 86) against the exact radii, and the test of
line 87. `B` is `r2 + z2`. -/
private structure Radii (inner outer : Float64Val) (Ri Ro B : ℝ) : Prop where
  inf : inner.IsFin
  outf : outer.IsFin
  Ri0 : 0 ≤ Ri
  in0 : 0 ≤ inner.val
  inR : inner.val ≤ Ri
  Ro_out : Ro ≤ outer.val
  out_pos : 0 < outer.val
  in_out : inner.val < outer.val
  out_box : outer.val ≤ 200 * B * (1 + 4 * u)
  in_end : inner.val = 0 ∨ (1 / 10 ^ 13 ≤ inner.val ∧ inner.val ≤ 10 ^ 13)
  out_end : outer.val = 0 ∨ (1 / 10 ^ 13 ≤ outer.val ∧ outer.val ≤ 10 ^ 13)

private lemma radii (M : ArithModel) {r1 r2 z1 z2 : Float64Val} {mesh : Mesh} {R : ℕ → ℝ}
    (g : Good mesh R r1 r2 z1 z2) {i : ℕ} (hi : i + 1 < mesh.nr)
    (outer_ok : Float64Val.le (M.mul_rn (mesh.rk (i + 1)) (up M)) (M.mul_rn (lit M 200) (M.add_rn r2 z2))) :
    Radii (M.mul_rn (mesh.rk i) (down M)) (M.mul_rn (mesh.rk (i + 1)) (up M)) (R i) (R (i + 1))
      (r2.val + z2.val) := by
  have hu := u_small
  have hu0 := u_pos
  obtain ⟨r1f, r2f, z1f, z2f⟩ := g.box_fin
  obtain ⟨r10, r12⟩ := g.box_r
  obtain ⟨z10, z12⟩ := g.box_z
  have r20 : 0 < r2.val := lt_of_le_of_lt r10 r12
  have z20 : 0 < z2.val := lt_of_le_of_lt z10 z12
  have r2m := (g.box_mod r2.val (by simp)).resolve_left r20.ne'
  have z2m := (g.box_mod z2.val (by simp)).resolve_left z20.ne'
  obtain ⟨df, dl, du⟩ := down_spec M
  obtain ⟨uf, ul, uu⟩ := up_spec M
  have d_half : 1 / 2 ≤ (down M).val := le_trans (by linarith) dl
  have d_two : (down M).val ≤ 2 := by linarith
  have u_half : 1 / 2 ≤ (up M).val := le_trans (by linarith) ul
  have u_two : (up M).val ≤ 2 := by linarith
  have d0 : 0 ≤ (down M).val := le_trans (by norm_num) d_half
  have up0 : 0 ≤ (up M).val := le_trans (by norm_num) u_half
  -- the knots
  have hi' : i < mesh.nr := by omega
  obtain ⟨rif, rie⟩ := g.rk_fin i hi'
  obtain ⟨rof, roe⟩ := g.rk_fin (i + 1) hi
  have Ri0 : 0 ≤ R i := by
    rcases Nat.eq_zero_or_pos i with h | h
    · rw [h, g.R0]
    · have := g.R_inc 0 i h hi'; rw [g.R0] at this; exact this.le
  have Ro0 : 0 < R (i + 1) := by
    have := g.R_inc 0 (i + 1) (Nat.succ_pos _) hi; rwa [g.R0] at this
  have rie' := abs_le.1 rie
  have roe' := abs_le.1 roe
  set ri := (mesh.rk i).val with hri
  set ro := (mesh.rk (i + 1)).val with hro
  have ri_mod := g.rk_mod i hi'
  rw [← hri] at ri_mod
  have ro_mod : 99 / 10 ^ 14 ≤ ro ∧ ro ≤ 10 ^ 12 := by
    refine (g.rk_mod (i + 1) hi).resolve_left fun h => ?_
    rw [← hro] at h
    rw [h] at roe'
    have : 31 / 10 * u * R (i + 1) ≤ R (i + 1) / 2 := by
      have := mul_le_mul_of_nonneg_right (show 31 / 10 * u ≤ 1 / 2 by linarith) Ro0.le; linarith
    linarith [roe'.1]
  have ri0 : 0 ≤ ri := by rcases ri_mod with h | h <;> [exact h.ge; exact le_trans (by norm_num) h.1]
  have ri_ro : ri ≤ ro := g.rk_mono i (i + 1) (Nat.le_succ _) hi
  -- inner and outer
  set inner := M.mul_rn (mesh.rk i) (down M) with hin
  set outer := M.mul_rn (mesh.rk (i + 1)) (up M) with hout
  have in_mod : Mod (ri * (down M).val) := by
    rcases ri_mod with h | h
    · left; rw [h, zero_mul]
    · exact Or.inr ⟨le_trans (by norm_num) (mul_le_mul h.1 d_half (by norm_num) ri0),
        (mul_le_mul h.2 d_two d0 (by positivity)).trans (by norm_num)⟩
  have out_mod : Mod (ro * (up M).val) := Or.inr
    ⟨le_trans (by norm_num) (mul_le_mul ro_mod.1 u_half (by norm_num) (le_trans (by norm_num) ro_mod.1)),
      (mul_le_mul ro_mod.2 u_two up0 (by positivity)).trans (by norm_num)⟩
  have inn := mul0 M rif df (by rw [← hri]; exact in_mod)
  have outn := mul0 M rof uf (by rw [← hro]; exact out_mod)
  rw [← hin, ← hri] at inn
  rw [← hout, ← hro] at outn
  have in0 : 0 ≤ inner.val := le_trans (mul_nonneg (by linarith) (mul_nonneg ri0 d0)) inn.2.1
  have inR : inner.val ≤ R i := by
    have h := chain inn.2.2 (by linarith) ri0 d0 (show ri ≤ R i * (1 + 31 / 10 * u) by linarith [rie'.2]) du
    refine h.trans ?_
    have k : (1 + u) * (1 + 31 / 10 * u) * (1 - 890 * u) ≤ 1 := by unfold u; norm_num
    have := mul_le_mul_of_nonneg_left k Ri0
    rw [mul_one] at this
    exact le_trans (le_of_eq (by ring)) this
  have Ro_out : R (i + 1) ≤ outer.val := by
    have h := chain' outn.2.1 (by linarith) (mul_nonneg (show (0 : ℝ) ≤ 1 - 31 / 10 * u by linarith) Ro0.le)
      (show (0 : ℝ) ≤ 1 + 890 * u by linarith) (show (1 - 31 / 10 * u) * R (i + 1) ≤ ro by linarith [roe'.1]) ul
    refine le_trans ?_ h
    have k : 1 ≤ (1 - u) * (1 - 31 / 10 * u) * (1 + 890 * u) := by unfold u; norm_num
    have := mul_le_mul_of_nonneg_left k Ro0.le
    rw [mul_one] at this
    exact this.trans (le_of_eq (by ring))
  have out_pos : 0 < outer.val := lt_of_lt_of_le Ro0 Ro_out
  have in_out : inner.val < outer.val := by
    have ro0 : 0 < ro := lt_of_lt_of_le (by norm_num) ro_mod.1
    have h1 : inner.val ≤ (1 + u) * (1 - 890 * u) * ro := by
      refine (chain inn.2.2 (by linarith) ri0 d0 ri_ro du).trans (le_of_eq (by ring))
    have h2 : (1 - u) * (1 + 890 * u) * ro ≤ outer.val := by
      refine le_trans (le_of_eq (by ring)) (chain' outn.2.1 (by linarith) ro0.le
        (show (0 : ℝ) ≤ 1 + 890 * u by linarith) le_rfl ul)
    have k : (1 + u) * (1 - 890 * u) < (1 - u) * (1 + 890 * u) := by unfold u; norm_num
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le (mul_lt_mul_of_pos_right k ro0) h2)
  -- the bound of line 87
  have out_box : outer.val ≤ 200 * (r2.val + z2.val) * (1 + 4 * u) := by
    have sum0 : 0 ≤ r2.val + z2.val := by linarith
    have a := add_pm M r2f z2f sum0 (big_hi (le_trans (add_le_add r2m.2 z2m.2) (by norm_num)))
    have l := lit_pm M (x := 200) (big_lo (by norm_num)) (by norm_num)
    have a0 : 0 ≤ (M.add_rn r2 z2).val := le_trans (mul_nonneg (by linarith) sum0) a.2.1
    have a_lo : 1 / 10 ^ 13 ≤ (M.add_rn r2 z2).val := by
      refine le_trans ?_ a.2.1
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add r2m.1 z2m.1) (by linarith))
      unfold u; norm_num
    have a_hi : (M.add_rn r2 z2).val ≤ 10 ^ 14 := a.2.2.trans ((mul_le_mul (show 1 + u ≤ 2 by linarith)
      (add_le_add r2m.2 z2m.2) sum0 zero_le_two).trans (by norm_num))
    have l_lo : 1 ≤ (lit M 200).val := le_trans (by unfold u; norm_num) l.2.1
    have l_hi : (lit M 200).val ≤ 400 := l.2.2.trans (by unfold u; norm_num)
    have l0 : 0 ≤ (lit M 200).val := le_trans zero_le_one l_lo
    have b := mul0 M l.1 a.1 (Or.inr ⟨le_trans (by norm_num) (mul_le_mul l_lo a_lo (by norm_num) l0),
      (mul_le_mul l_hi a_hi a0 (by norm_num)).trans (by norm_num)⟩)
    have h := (le_fin outn.1 b.1).1 outer_ok
    refine h.trans (b.2.2.trans ?_)
    have h1 := chain (le_refl ((1 + u) * ((lit M 200).val * (M.add_rn r2 z2).val))) (by linarith) l0 a0 l.2.2 a.2.2
    refine h1.trans ?_
    have k : (1 + u) ^ 3 ≤ 1 + 4 * u := by unfold u; norm_num
    have := mul_le_mul_of_nonneg_left k (show 0 ≤ 200 * (r2.val + z2.val) by linarith)
    exact le_trans (le_of_eq (by ring)) this
  have in_end : inner.val = 0 ∨ (1 / 10 ^ 13 ≤ inner.val ∧ inner.val ≤ 10 ^ 13) := by
    rcases ri_mod with h | h
    · left
      exact le_antisymm (by have := inn.2.2; rwa [h, zero_mul, mul_zero] at this) in0
    · refine Or.inr ⟨le_trans ?_ inn.2.1, inR.trans ?_⟩
      · have := mul_le_mul h.1 dl (by linarith) ri0
        refine le_trans ?_ (mul_le_mul_of_nonneg_left this (by linarith))
        unfold u; norm_num
      · have h1 : R i ≤ ri * 2 := by
          have h2 := rie'.2
          have h3 := rie'.1
          have : 31 / 10 * u * R i ≤ R i / 2 := by
            have := mul_le_mul_of_nonneg_right (show 31 / 10 * u ≤ 1 / 2 by linarith) Ri0; linarith
          linarith
        exact h1.trans (le_trans (mul_le_mul_of_nonneg_right h.2 zero_le_two) (by norm_num))
  have out_end : outer.val = 0 ∨ (1 / 10 ^ 13 ≤ outer.val ∧ outer.val ≤ 10 ^ 13) := by
    refine Or.inr ⟨?_, outn.2.2.trans ?_⟩
    · refine le_trans ?_ outn.2.1
      have := mul_le_mul ro_mod.1 ul (by linarith) (le_trans (by norm_num) ro_mod.1)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left this (by linarith))
      unfold u; norm_num
    · have h := mul_le_mul ro_mod.2 u_two up0 (by positivity)
      refine (mul_le_mul (show 1 + u ≤ 2 by linarith) h
        (mul_nonneg (le_trans (by norm_num) ro_mod.1) up0) zero_le_two).trans (by norm_num)
  exact ⟨inn.1, outn.1, Ri0, in0, inR, Ro_out, out_pos, in_out, out_box, in_end, out_end⟩

/-- The two `x` knots of a cell (lines 89-91) and the held sines. -/
private structure Knots (x_a x_b : Float64Val) : Prop where
  xaf : x_a.IsFin
  xbf : x_b.IsFin
  xa0 : 0 ≤ x_a.val
  xab : x_a.val < x_b.val
  xb1 : x_b.val ≤ 1
  mxa : (x_a.val = 0 ∨ 99 / 10 ^ 14 ≤ x_a.val) ∧ (1 - x_a.val = 0 ∨ 99 / 10 ^ 14 ≤ 1 - x_a.val)
  mxb : (x_b.val = 0 ∨ 99 / 10 ^ 14 ≤ x_b.val) ∧ (1 - x_b.val = 0 ∨ 99 / 10 ^ 14 ≤ 1 - x_b.val)

private lemma knots {r1 r2 z1 z2 : Float64Val} {mesh : Mesh} {R : ℕ → ℝ} (g : Good mesh R r1 r2 z1 z2) {j : ℕ}
    (hj : j < mesh.nx) : Knots (mesh.xk j) (mesh.xk (j + 1)) := by
  have xaf := g.xk_fin j hj.le
  have xbf := g.xk_fin (j + 1) hj
  have xa0 : 0 ≤ (mesh.xk j).val := by
    rcases Nat.eq_zero_or_pos j with h | h
    · rw [h, g.x0]
    · have := g.x_inc 0 j h hj.le; rw [g.x0] at this; exact this.le
  have xab := g.x_inc j (j + 1) (Nat.lt_succ_self _) hj
  have xb1 : (mesh.xk (j + 1)).val ≤ 1 := by
    rcases (Nat.succ_le_of_lt hj).eq_or_lt with h | h
    · rw [show j + 1 = mesh.nx from h, g.x1]
    · have := g.x_inc (j + 1) mesh.nx h le_rfl; rw [g.x1] at this; exact this.le
  exact ⟨xaf, xbf, xa0, xab, xb1, g.xk_mod j hj.le, g.xk_mod (j + 1) hj⟩

/-- What the two shapes of a cell need of the sines. -/
private structure Sines (x_a x_b sin_a sin_b : Float64Val) (Sa Sb : ℝ) : Prop where
  saf : sin_a.IsFin
  sbf : sin_b.IsFin
  Sa0 : 0 ≤ Sa
  Sb0 : 0 ≤ Sb
  Sa1 : Sa ≤ 1
  Sb1 : Sb ≤ 1
  Sa2 : Sa ^ 2 = 1 - x_a.val ^ 2
  Sb2 : Sb ^ 2 = 1 - x_b.val ^ 2
  Sa_pos : 0 < Sa
  Sb_mod : Sb = 0 ∨ 1 / 10 ^ 6 ≤ Sb
  sa_in : (1 - 3 * u) * Sa ≤ sin_a.val ∧ sin_a.val ≤ (1 + 3 * u) * Sa
  sb_in : (1 - 3 * u) * Sb ≤ sin_b.val ∧ sin_b.val ≤ (1 + 3 * u) * Sb
  sa_lo : 1 / 10 ^ 7 ≤ sin_a.val
  sa_two : sin_a.val ≤ 2
  sa_pos : 0 < sin_a.val
  sb0 : 0 ≤ sin_b.val
  sb_two : sin_b.val ≤ 2
  sb_mod : sin_b.val = 0 ∨ (1 / 10 ^ 30 ≤ sin_b.val ∧ sin_b.val ≤ 2)
  xa1 : x_a.val ≤ 1
  xb0 : 0 ≤ x_b.val
  xb_lo : 99 / 10 ^ 14 ≤ x_b.val

private lemma sines (M : ArithModel) {x_a x_b : Float64Val} (k : Knots x_a x_b) :
    Sines x_a x_b (sinOf M x_a) (sinOf M x_b) (Real.sqrt (1 - x_a.val ^ 2)) (Real.sqrt (1 - x_b.val ^ 2)) := by
  have hu := u_small
  have hu0 := u_pos
  obtain ⟨xaf, xbf, xa0, xab, xb1, mxa, mxb⟩ := k
  have xa1 : x_a.val ≤ 1 := le_of_lt (lt_of_lt_of_le xab xb1)
  have xb0 : 0 ≤ x_b.val := xa0.trans xab.le
  have xb_lo : 99 / 10 ^ 14 ≤ x_b.val := mxb.1.resolve_left (lt_of_le_of_lt xa0 xab).ne'
  have xa_gap : 99 / 10 ^ 14 ≤ 1 - x_a.val := mxa.2.resolve_left (by
    have := lt_of_lt_of_le xab xb1; intro h; linarith)
  have sa := sin_spec M xaf xa0 xa1 mxa.2
  have sb := sin_spec M xbf xb0 xb1 mxb.2
  set Sa := Real.sqrt (1 - x_a.val ^ 2) with hSa
  set Sb := Real.sqrt (1 - x_b.val ^ 2) with hSb
  set sin_a := sinOf M x_a with hsa
  set sin_b := sinOf M x_b with hsb
  have sq_nonneg' : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ 1 - x ^ 2 := fun x x0 x1 => by
    have := pow_le_one₀ (n := 2) x0 x1; linarith
  have Sa0 : 0 ≤ Sa := Real.sqrt_nonneg _
  have Sb0 : 0 ≤ Sb := Real.sqrt_nonneg _
  have Sa2 : Sa ^ 2 = 1 - x_a.val ^ 2 := Real.sq_sqrt (sq_nonneg' _ xa0 xa1)
  have Sb2 : Sb ^ 2 = 1 - x_b.val ^ 2 := Real.sq_sqrt (sq_nonneg' _ xb0 xb1)
  have S_le : ∀ x : ℝ, Real.sqrt (1 - x ^ 2) ≤ 1 := fun x => by
    rw [Real.sqrt_le_left zero_le_one]; nlinarith
  have Sa1 : Sa ≤ 1 := S_le _
  have Sb1 : Sb ≤ 1 := S_le _
  have S_lo : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 99 / 10 ^ 14 ≤ 1 - x → 1 / 10 ^ 6 ≤ Real.sqrt (1 - x ^ 2) := by
    intro x x0 x1 h
    refine Real.le_sqrt_of_sq_le ?_
    have e : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
    rw [e]
    rcases le_total x (1 / 2) with hx | hx
    · have := mul_le_mul (show 1 / 2 ≤ 1 - x by linarith) (show 1 ≤ 1 + x by linarith) zero_le_one (by linarith)
      exact le_trans (by norm_num) this
    · have := mul_le_mul h (show 3 / 2 ≤ 1 + x by linarith) (by norm_num) (by linarith)
      exact le_trans (by norm_num) this
  have Sa_lo : 1 / 10 ^ 6 ≤ Sa := S_lo _ xa0 xa1 xa_gap
  have Sa_pos : 0 < Sa := lt_of_lt_of_le (by norm_num) Sa_lo
  have Sb_mod : Sb = 0 ∨ 1 / 10 ^ 6 ≤ Sb := by
    rcases mxb.2 with h | h
    · left
      have : x_b.val = 1 := by linarith
      rw [hSb, this]; norm_num
    · exact Or.inr (S_lo _ xb0 xb1 h)
  have u3 : (1 : ℝ) / 2 ≤ 1 - 3 * u := by linarith
  have sin_two : ∀ {s S : ℝ}, s ≤ (1 + 3 * u) * S → 0 ≤ S → S ≤ 1 → s ≤ 2 := by
    intro s S h S0 S1
    exact h.trans ((mul_le_mul (show 1 + 3 * u ≤ 2 by linarith) S1 S0 zero_le_two).trans (by norm_num))
  have sa_lo : 1 / 10 ^ 7 ≤ sin_a.val := by
    refine le_trans ?_ sa.2.1
    exact le_trans (by norm_num) (mul_le_mul u3 Sa_lo (by norm_num) (by linarith))
  have sa_two : sin_a.val ≤ 2 := sin_two sa.2.2 Sa0 Sa1
  have sa_pos : 0 < sin_a.val := lt_of_lt_of_le (by norm_num) sa_lo
  have sb0 : 0 ≤ sin_b.val := le_trans (mul_nonneg (by linarith) Sb0) sb.2.1
  have sb_two : sin_b.val ≤ 2 := sin_two sb.2.2 Sb0 Sb1
  have sb_mod : sin_b.val = 0 ∨ (1 / 10 ^ 30 ≤ sin_b.val ∧ sin_b.val ≤ 2) := by
    rcases Sb_mod with h | h
    · left
      exact le_antisymm (by have := sb.2.2; rwa [h, mul_zero] at this) sb0
    · refine Or.inr ⟨le_trans ?_ sb.2.1, sb_two⟩
      exact le_trans (by norm_num) (mul_le_mul u3 h (by norm_num) (by linarith))
  exact ⟨sa.1, sb.1, Sa0, Sb0, Sa1, Sb1, Sa2, Sb2, Sa_pos, Sb_mod, sa.2, sb.2, sa_lo, sa_two, sa_pos, sb0,
    sb_two, sb_mod, xa1, xb0, xb_lo⟩

private lemma slopes (M : ArithModel) {p q : Float64Val} {κ : ℝ} (pf : p.IsFin) (qf : q.IsFin) (p0 : 0 ≤ p.val)
    (q0 : 0 < q.val) (κ0 : 0 ≤ κ)
    (h : p.val / q.val = 0 ∨ (1 / 10 ^ 30 ≤ p.val / q.val ∧ p.val / q.val ≤ 10 ^ 30))
    (lo : (1 - 4 * u) * κ ≤ p.val / q.val) (hi : p.val / q.val ≤ (1 + 4 * u) * κ) :
    ((M.mul_rn (M.div_rn p q) (down M)).IsFin ∧ 0 ≤ (M.mul_rn (M.div_rn p q) (down M)).val ∧
        (M.mul_rn (M.div_rn p q) (down M)).val ≤ κ * (1 - 800 * u)) ∧
      ((M.mul_rn (M.div_rn p q) (up M)).IsFin ∧ 0 ≤ (M.mul_rn (M.div_rn p q) (up M)).val ∧
        κ ≤ (M.mul_rn (M.div_rn p q) (up M)).val) := by
  have hu := u_small
  have hu0 := u_pos
  obtain ⟨df, dl, du⟩ := down_spec M
  obtain ⟨uf, ul, uu⟩ := up_spec M
  have d_half : 1 / 2 ≤ (down M).val := le_trans (by linarith) dl
  have d_two : (down M).val ≤ 2 := by linarith
  have u_half : 1 / 2 ≤ (up M).val := le_trans (by linarith) ul
  have u_two : (up M).val ≤ 2 := by linarith
  have d0 : 0 ≤ (down M).val := le_trans (by norm_num) d_half
  have up0 : 0 ≤ (up M).val := le_trans (by norm_num) u_half
  have d := slope M pf qf df p0 q0 h d_half d_two
  have e := slope M pf qf uf p0 q0 h u_half u_two
  have c0 : 0 ≤ p.val / q.val := div_nonneg p0 q0.le
  refine ⟨⟨d.1, d.2.1, ?_⟩, e.1, e.2.1, ?_⟩
  · refine (chain d.2.2.2 (sq_nonneg _) c0 d0 hi du).trans ?_
    have k : (1 + u) ^ 2 * (1 + 4 * u) * (1 - 890 * u) ≤ 1 - 800 * u := by unfold u; norm_num
    have := mul_le_mul_of_nonneg_left k κ0
    exact le_trans (le_of_eq (by ring)) this
  · refine le_trans ?_ (chain' e.2.2.1 (sq_nonneg _) (mul_nonneg (by linarith) κ0)
      (show (0 : ℝ) ≤ 1 + 890 * u by linarith) lo ul)
    have k : 1 ≤ (1 - u) ^ 2 * (1 - 4 * u) * (1 + 890 * u) := by unfold u; norm_num
    have := mul_le_mul_of_nonneg_left k κ0
    rw [mul_one] at this
    exact this.trans (le_of_eq (by ring))

/-- The curves and ends of one cell, in the terms of the point `(v, w)`. -/
private structure Shape (D : Data) (r2 z2 inner outer : Float64Val) (v w : ℝ) : Prop where
  vsf : D.v_start.IsFin
  vef : D.v_end.IsFin
  vs0 : 0 ≤ D.v_start.val
  vs_v : D.v_start.val ≤ v
  v_ve : v ≤ D.v_end.val
  Din : D.inner = inner
  curves : ∀ f ∈ D.lower ++ D.upper, (f.1 = 0 ∨ f.1 = 1 ∨ f.1 = 2) ∧ f.2.IsFin ∧ 0 ≤ f.2.val
  consts : (∃ f ∈ D.lower, f.1 = 0) ∧ (∃ f ∈ D.upper, f.1 = 0)
  upc : (2, outer) ∈ D.upper ∧ (∀ f ∈ D.upper, f.1 = 2 → f.2 = outer) ∧ D.v_end.val ≤ 8702 / 10000 * outer.val
  lowc : ∀ f ∈ D.lower, f.1 = 2 → f.2 = inner
  lowb : ∀ f ∈ D.lower, ∀ t, 0 ≤ t → t ≤ D.v_end.val → (f.1 = 2 → t ≤ f.2.val) →
    curveValue f t ≤ 2001 / 10 * (r2.val + z2.val)
  lo_v : ∀ f ∈ D.lower, (f.1 = 2 → v ≤ f.2.val) → curveValue f v ≤ w
  up_v : ∀ f ∈ D.upper, (f.1 = 2 → v ≤ f.2.val) ∧ w ≤ curveValue f v

private lemma c0 (c : Float64Val) (t : ℝ) : curveValue (0, c) t = c.val := by simp [curveValue]
private lemma c1 (c : Float64Val) (t : ℝ) : curveValue (1, c) t = c.val * t := by simp [curveValue]
private lemma c2 (c : Float64Val) (t : ℝ) : curveValue (2, c) t = Real.sqrt (c.val ^ 2 - t ^ 2) := by
  simp [curveValue]

private lemma circle_lo {c Rp t w : ℝ} (c0 : 0 ≤ c) (h : c ≤ Rp) (w0 : 0 ≤ w) (e : t ^ 2 + w ^ 2 = Rp ^ 2) :
    Real.sqrt (c ^ 2 - t ^ 2) ≤ w := by
  rw [Real.sqrt_le_left w0]
  have := pow_le_pow_left₀ c0 h 2
  linarith

private lemma circle_hi {c Rp t w : ℝ} (R0 : 0 ≤ Rp) (h : Rp ≤ c) (e : t ^ 2 + w ^ 2 = Rp ^ 2) :
    w ≤ Real.sqrt (c ^ 2 - t ^ 2) := by
  refine Real.le_sqrt_of_sq_le ?_
  have := pow_le_pow_left₀ R0 h 2
  linarith

/-- Lower curves stay below `200.1 (r2 + z2)`. -/
private lemma out_fin {inner outer : Float64Val} {Ri Ro B : ℝ} (ra : Radii inner outer Ri Ro B) (B0 : 0 ≤ B) :
    outer.val * (1 + 200 * u) ≤ 2001 / 10 * B := by
  have hu := u_small
  have hu0 := u_pos
  have h := mul_le_mul_of_nonneg_right ra.out_box (show (0 : ℝ) ≤ 1 + 200 * u by linarith)
  refine h.trans ?_
  have k : 200 * (1 + 4 * u) * (1 + 200 * u) ≤ 2001 / 10 := by unfold u; norm_num
  have := mul_le_mul_of_nonneg_right k B0
  exact le_trans (le_of_eq (by ring)) this

private lemma inner_low {inner outer : Float64Val} {Ri Ro B : ℝ} (ra : Radii inner outer Ri Ro B) (B0 : 0 ≤ B)
    (t : ℝ) : Real.sqrt (inner.val ^ 2 - t ^ 2) ≤ 2001 / 10 * B := by
  have hu0 := u_pos
  refine le_trans ?_ ((le_mul_of_one_le_right ra.out_pos.le (by linarith)).trans (out_fin ra B0))
  refine le_trans ?_ ra.in_out.le
  rw [Real.sqrt_le_left ra.in0]
  nlinarith [sq_nonneg t]

private lemma circle_mem {inner : Float64Val} [Decidable (Float64Val.lt float64Zero inner)] {f : ℕ × Float64Val}
    (hf : f ∈ (if Float64Val.lt float64Zero inner then [((2 : ℕ), inner)] else [])) : f = (2, inner) := by
  split_ifs at hf
  · exact List.mem_singleton.1 hf
  · simp at hf

private lemma shape0 (M : ArithModel) {r1 r2 z1 z2 x_a x_b inner outer sin_a sin_b : Float64Val} {Sa Sb Ri Ro ρ z Rp : ℝ}
    (r1f : r1.IsFin) (r2f : r2.IsFin) (z1f : z1.IsFin) (z2f : z2.IsFin) (r10 : 0 ≤ r1.val) (r20 : 0 < r2.val)
    (z10 : 0 ≤ z1.val) (z20 : 0 < z2.val) (ρ1 : r1.val ≤ ρ) (ρ2 : ρ ≤ r2.val) (ζ1 : z1.val ≤ z) (ζ2 : z ≤ z2.val)
    (ra : Radii inner outer Ri Ro (r2.val + z2.val)) (k : Knots x_a x_b) (sn : Sines x_a x_b sin_a sin_b Sa Sb)
    (Rp0 : 0 ≤ Rp) (Rsq : Rp ^ 2 = ρ ^ 2 + z ^ 2) (R_lo : Ri ≤ Rp) (R_hi : Rp ≤ Ro)
    (x_lo : x_a.val * Rp ≤ z) (x_hi : z ≤ x_b.val * Rp)
    (req : Float64Val.le x_b (lit M (87 / 100))) :
    Shape (data0 M r1 r2 z1 z2 x_a x_b sin_a sin_b inner outer) r2 z2 inner outer z ρ := by
  classical
  have hu := u_small
  have hu0 := u_pos
  obtain ⟨inf, outf, Ri0, in0, inR, Ro_out, out_pos, in_out, out_box, in_end, out_end⟩ := id ra
  obtain ⟨xaf, xbf, xa0, xab, xb1, mxa, mxb⟩ := k
  obtain ⟨saf, sbf, Sa0, Sb0, Sa1, Sb1, Sa2, Sb2, Sa_pos, Sb_mod, sa_in, sb_in, sa_lo, sa_two, sa_pos, sb0,
    sb_two, sb_mod, xa1, xb0, xb_lo⟩ := sn
  have sa : sin_a.IsFin ∧ (1 - 3 * u) * Sa ≤ sin_a.val ∧ sin_a.val ≤ (1 + 3 * u) * Sa := ⟨saf, sa_in⟩
  have sb : sin_b.IsFin ∧ (1 - 3 * u) * Sb ≤ sin_b.val ∧ sin_b.val ≤ (1 + 3 * u) * Sb := ⟨sbf, sb_in⟩
  have u3 : (1 : ℝ) / 2 ≤ 1 - 3 * u := by linarith
  obtain ⟨df, dl, du⟩ := down_spec M
  obtain ⟨uf, ul, uu⟩ := up_spec M
  have d_half : 1 / 2 ≤ (down M).val := le_trans (by linarith) dl
  have d_two : (down M).val ≤ 2 := by linarith
  have u_half : 1 / 2 ≤ (up M).val := le_trans (by linarith) ul
  have u_two : (up M).val ≤ 2 := by linarith
  have d0 : 0 ≤ (down M).val := le_trans (by norm_num) d_half
  have up0 : 0 ≤ (up M).val := le_trans (by norm_num) u_half
  have ρ0 : 0 ≤ ρ := r10.trans ρ1
  have z0 : 0 ≤ z := z10.trans ζ1
  have Rz : z ≤ Rp := by
    refine le_of_pow_le_pow_left₀ two_ne_zero Rp0 ?_
    rw [Rsq]; exact le_add_of_nonneg_left (sq_nonneg _)
  have Rρ : ρ ≤ Rp := by
    refine le_of_pow_le_pow_left₀ two_ne_zero Rp0 ?_
    rw [Rsq]; exact le_add_of_nonneg_right (sq_nonneg _)
  have Rout : Rp ≤ outer.val := R_hi.trans Ro_out
  have Rin : inner.val ≤ Rp := inR.trans R_lo
  have zρ : z ^ 2 + ρ ^ 2 = Rp ^ 2 := by rw [Rsq]; ring
  have B0 : 0 ≤ r2.val + z2.val := by linarith
  have out_fin' := out_fin ra B0
  have const_low : ∀ c : ℝ, c ≤ r2.val + z2.val → c ≤ 2001 / 10 * (r2.val + z2.val) := fun c h =>
    h.trans (le_mul_of_one_le_left B0 (by norm_num))
  have sin_end : sin_a.val = 0 ∨ (1 / 10 ^ 30 ≤ sin_a.val ∧ sin_a.val ≤ 2) :=
    Or.inr ⟨le_trans (by norm_num) sa_lo, sa_two⟩
  have xa_end : x_a.val = 0 ∨ (1 / 10 ^ 30 ≤ x_a.val ∧ x_a.val ≤ 2) :=
    mxa.1.imp id fun h => ⟨le_trans (by norm_num) h, xa1.trans one_le_two⟩
  have xb_end : x_b.val = 0 ∨ (1 / 10 ^ 30 ≤ x_b.val ∧ x_b.val ≤ 2) :=
    Or.inr ⟨le_trans (by norm_num) xb_lo, xb1.trans one_le_two⟩
  have xb_pos : 0 < x_b.val := lt_of_lt_of_le (by norm_num) xb_lo
  -- ends
  have es := endv M inf xaf df in_end xa_end d_half d_two
  have ee := endv M outf xbf uf out_end xb_end u_half u_two
  have ms := pyMax_spec z1f es.1
  have me := pyMin_spec z2f ee.1
  have es_z : (M.mul_rn (M.mul_rn inner x_a) (down M)).val ≤ z := by
    refine (chain es.2.2 (sq_nonneg _) (mul_nonneg in0 xa0) d0 (mul_le_mul_of_nonneg_right inR xa0) du).trans ?_
    have k : (1 + u) ^ 2 * (1 - 890 * u) ≤ 1 := by unfold u; norm_num
    have h1 := mul_le_mul_of_nonneg_left k (mul_nonneg Ri0 xa0)
    rw [mul_one] at h1
    refine le_trans (le_trans (le_of_eq (by ring)) h1) (le_trans ?_ x_lo)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left R_lo xa0
  have ee_lo : outer.val * x_b.val ≤ (M.mul_rn (M.mul_rn outer x_b) (up M)).val := by
    refine le_trans ?_ (chain' ee.2.1 (sq_nonneg _) (mul_nonneg out_pos.le xb0)
      (show (0 : ℝ) ≤ 1 + 890 * u by linarith) le_rfl ul)
    have k : 1 ≤ (1 - u) ^ 2 * (1 + 890 * u) := by unfold u; norm_num
    have h1 := mul_le_mul_of_nonneg_left k (mul_nonneg out_pos.le xb0)
    rw [mul_one] at h1
    exact h1.trans (le_of_eq (by ring))
  have z_ee : z ≤ (M.mul_rn (M.mul_rn outer x_b) (up M)).val := by
    refine le_trans x_hi (le_trans ?_ ee_lo)
    rw [mul_comm outer.val]
    exact mul_le_mul_of_nonneg_left Rout xb0
  have ee_hi : (M.mul_rn (M.mul_rn outer x_b) (up M)).val ≤ outer.val * x_b.val * (1 + 920 * u) := by
    refine (chain ee.2.2 (sq_nonneg _) (mul_nonneg out_pos.le xb0) up0 le_rfl uu).trans ?_
    have k : (1 + u) ^ 2 * (1 + 910 * u) ≤ 1 + 920 * u := by unfold u; norm_num
    have h1 := mul_le_mul_of_nonneg_left k (mul_nonneg out_pos.le xb0)
    exact le_trans (le_of_eq (by ring)) h1
  -- slopes
  have qb : sin_b.val / x_b.val = 0 ∨ (1 / 10 ^ 30 ≤ sin_b.val / x_b.val ∧ sin_b.val / x_b.val ≤ 10 ^ 30) := by
    rcases sb_mod with h | h
    · left; rw [h, zero_div]
    · refine Or.inr ⟨?_, ?_⟩
      · rw [le_div_iff₀ xb_pos]
        exact le_trans (mul_le_mul_of_nonneg_left xb1 (by norm_num)) (by rw [mul_one]; exact h.1)
      · rw [div_le_iff₀ xb_pos]
        exact h.2.trans (le_trans (by norm_num) (mul_le_mul_of_nonneg_left xb_lo (by positivity)))
  have κb0 : 0 ≤ Sb / x_b.val := div_nonneg Sb0 xb0
  have lb := (slopes M (κ := Sb / x_b.val) sb.1 xbf sb0 xb_pos κb0 qb
    (by
      rw [← mul_div_assoc]
      exact (div_le_div_iff_of_pos_right xb_pos).2
        (le_trans (mul_le_mul_of_nonneg_right (by linarith) Sb0) sb.2.1))
    (by
      rw [← mul_div_assoc]
      exact (div_le_div_iff_of_pos_right xb_pos).2
        (le_trans sb.2.2 (mul_le_mul_of_nonneg_right (by linarith) Sb0)))).1
  have la : Float64Val.lt float64Zero x_a →
      (M.mul_rn (M.div_rn sin_a x_a) (up M)).IsFin ∧ 0 ≤ (M.mul_rn (M.div_rn sin_a x_a) (up M)).val ∧
        0 < x_a.val ∧ Sa / x_a.val ≤ (M.mul_rn (M.div_rn sin_a x_a) (up M)).val := by
    intro h
    have xp : 0 < x_a.val := by
      have := (lt_fin (a := float64Zero) trivial xaf).1 h; rwa [val_float64Zero] at this
    have xl : 99 / 10 ^ 14 ≤ x_a.val := mxa.1.resolve_left xp.ne'
    have qa : sin_a.val / x_a.val = 0 ∨ (1 / 10 ^ 30 ≤ sin_a.val / x_a.val ∧ sin_a.val / x_a.val ≤ 10 ^ 30) := by
      refine Or.inr ⟨?_, ?_⟩
      · rw [le_div_iff₀ xp]
        exact le_trans (mul_le_mul_of_nonneg_left xa1 (by norm_num)) (by
          rw [mul_one]; exact le_trans (by norm_num) sa_lo)
      · rw [div_le_iff₀ xp]
        exact sa_two.trans (le_trans (by norm_num) (mul_le_mul_of_nonneg_left xl (by positivity)))
    have s := (slopes M (κ := Sa / x_a.val) sa.1 xaf sa_pos.le xp (div_nonneg Sa0 xa0) qa
      (by
        rw [← mul_div_assoc]
        exact (div_le_div_iff_of_pos_right xp).2
          (le_trans (mul_le_mul_of_nonneg_right (by linarith) Sa0) sa.2.1))
      (by
        rw [← mul_div_assoc]
        exact (div_le_div_iff_of_pos_right xp).2
          (le_trans sa.2.2 (mul_le_mul_of_nonneg_right (by linarith) Sa0)))).2
    exact ⟨s.1, s.2.1, xp, s.2.2⟩
  have low : z ≤ x_b.val * Rp := x_hi
  have geo_b := below_line xb0 xb1 Sb0 Sb2 ρ0 z0 Rp0 Rsq low
  have geo_a := above_line xa0 xa1 Sa0 Sa2 ρ0 z0 Rp0 Rsq x_lo
  set cb := M.mul_rn (M.div_rn sin_b x_b) (down M) with hcb
  -- the request of line 105
  have xb87 : x_b.val ≤ 87 / 100 * (1 + u) := by
    have l := lit_pm M (x := 87 / 100) (big_lo (by norm_num)) (by norm_num)
    have := (le_fin xbf l.1).1 req
    exact this.trans (le_trans l.2.2 (le_of_eq (mul_comm _ _)))
  refine ⟨ms.1, me.1, z10.trans ms.2.1, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold data0
    rcases ms.2.2.2 with h | h
    · change (pyMax z1 _).val ≤ z; rw [h]; exact ζ1
    · change (pyMax z1 _).val ≤ z; rw [h]; exact es_z
  · unfold data0
    rcases me.2.2.2 with h | h
    · change z ≤ (pyMin z2 _).val; rw [h]; exact ζ2
    · change z ≤ (pyMin z2 _).val; rw [h]; exact z_ee
  · intro f hf
    unfold data0 at hf
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with ((rfl | rfl) | h) | ((rfl | rfl) | h)
    · exact ⟨Or.inl rfl, r1f, r10⟩
    · exact ⟨Or.inr (Or.inl rfl), lb.1, lb.2.1⟩
    · rw [circle_mem h]; exact ⟨Or.inr (Or.inr rfl), inf, in0⟩
    · exact ⟨Or.inl rfl, r2f, r20.le⟩
    · exact ⟨Or.inr (Or.inr rfl), outf, out_pos.le⟩
    · split_ifs at h with hx
      · rw [List.mem_singleton] at h; subst h; exact ⟨Or.inr (Or.inl rfl), (la hx).1, (la hx).2.1⟩
      · simp at h
  · unfold data0
    exact ⟨⟨(0, r1), by simp, rfl⟩, ⟨(0, r2), by simp, rfl⟩⟩
  · unfold data0
    refine ⟨by simp, ?_, ?_⟩
    · intro f hf h2
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with (rfl | rfl) | h
      · exact absurd h2 (show (0 : ℕ) ≠ 2 by decide)
      · rfl
      · split_ifs at h
        · rw [List.mem_singleton] at h; subst h; exact absurd h2 (by decide : (1 : ℕ) ≠ 2)
        · simp at h
    · refine me.2.2.1.trans (ee_hi.trans ?_)
      have k : 87 / 100 * (1 + u) * (1 + 920 * u) ≤ 8702 / 10000 := by unfold u; norm_num
      have h1 := mul_le_mul xb87 (le_refl (1 + 920 * u)) (by linarith) (by linarith)
      have h2 := mul_le_mul_of_nonneg_left (h1.trans k) out_pos.le
      refine le_trans (le_of_eq (by ring)) (h2.trans (le_of_eq (by ring)))
  · intro f hf h2
    unfold data0 at hf
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with (rfl | rfl) | h
    · exact absurd h2 (by decide : (0 : ℕ) ≠ 2)
    · exact absurd h2 (by decide : (1 : ℕ) ≠ 2)
    · rw [circle_mem h]
  · intro f hf t t0 te _
    unfold data0 at hf te
    have te' : t ≤ outer.val * x_b.val * (1 + 920 * u) := te.trans (me.2.2.1.trans ee_hi)
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with (rfl | rfl) | h
    · rw [c0]; exact const_low _ (by linarith)
    · rw [c1]
      refine le_trans (mul_le_mul lb.2.2 te' t0 (mul_nonneg κb0 (by linarith))) ?_
      refine le_trans ?_ out_fin'
      have e1 : Sb / x_b.val * (1 - 800 * u) * (outer.val * x_b.val * (1 + 920 * u))
          = Sb * (outer.val * ((1 - 800 * u) * (1 + 920 * u))) := by
        field_simp
      rw [e1]
      have k : (1 - 800 * u) * (1 + 920 * u) ≤ 1 + 200 * u := by unfold u; norm_num
      have h1 := mul_le_mul_of_nonneg_left k out_pos.le
      have h2 : 0 ≤ outer.val * ((1 - 800 * u) * (1 + 920 * u)) :=
        mul_nonneg out_pos.le (mul_nonneg (by linarith) (by linarith))
      exact (mul_le_of_le_one_left h2 Sb1).trans h1
    · rw [circle_mem h, c2]; exact inner_low ra B0 t
  · intro f hf _
    unfold data0 at hf
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with (rfl | rfl) | h
    · rw [c0]; exact ρ1
    · rw [c1]
      have h1 : z * Sb / x_b.val ≤ ρ := by
        rw [div_le_iff₀ xb_pos, mul_comm ρ]; exact geo_b.2
      refine le_trans (mul_le_mul_of_nonneg_right
        (lb.2.2.trans (mul_le_of_le_one_right κb0 (by linarith))) z0) ?_
      exact le_trans (le_of_eq (by ring)) h1
    · rw [circle_mem h, c2]; exact circle_lo in0 Rin ρ0 zρ
  · intro f hf
    unfold data0 at hf
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with (rfl | rfl) | h
    · exact ⟨fun h => absurd h (by decide : (0 : ℕ) ≠ 2), by rw [c0]; exact ρ2⟩
    · exact ⟨fun _ => Rz.trans Rout, by rw [c2]; exact circle_hi Rp0 Rout zρ⟩
    · split_ifs at h with hx
      · rw [List.mem_singleton] at h; subst h
        refine ⟨fun h => absurd h (by decide : (1 : ℕ) ≠ 2), ?_⟩
        rw [c1]
        have l := la hx
        have h1 : ρ ≤ z * Sa / x_a.val := by
          rw [le_div_iff₀ l.2.2.1, mul_comm ρ]; exact geo_a.2
        refine le_trans h1 (le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right l.2.2.2 z0))
      · simp at h

/-- Line 103: the slope of the lower line of kind 1. -/
private lemma slope_a1 (M : ArithModel) {x_a x_b sin_a sin_b : Float64Val} {Sa Sb : ℝ} (k : Knots x_a x_b)
    (sn : Sines x_a x_b sin_a sin_b Sa Sb) :
    (M.mul_rn (M.div_rn x_a sin_a) (down M)).IsFin ∧ 0 ≤ (M.mul_rn (M.div_rn x_a sin_a) (down M)).val ∧
      (M.mul_rn (M.div_rn x_a sin_a) (down M)).val ≤ x_a.val / Sa * (1 - 800 * u) := by
  have hu := u_small
  have hu0 := u_pos
  obtain ⟨xaf, xbf, xa0, xab, xb1, mxa, mxb⟩ := k
  obtain ⟨saf, sbf, Sa0, Sb0, Sa1, Sb1, Sa2, Sb2, Sa_pos, Sb_mod, sa_in, sb_in, sa_lo, sa_two, sa_pos, sb0,
    sb_two, sb_mod, xa1, xb0, xb_lo⟩ := sn
  have sa : sin_a.IsFin ∧ (1 - 3 * u) * Sa ≤ sin_a.val ∧ sin_a.val ≤ (1 + 3 * u) * Sa := ⟨saf, sa_in⟩
  have sb : sin_b.IsFin ∧ (1 - 3 * u) * Sb ≤ sin_b.val ∧ sin_b.val ≤ (1 + 3 * u) * Sb := ⟨sbf, sb_in⟩
  have u3 : (1 : ℝ) / 2 ≤ 1 - 3 * u := by linarith
  -- slopes
  have qa : x_a.val / sin_a.val = 0 ∨ (1 / 10 ^ 30 ≤ x_a.val / sin_a.val ∧ x_a.val / sin_a.val ≤ 10 ^ 30) := by
    rcases mxa.1 with h | h
    · left; rw [h, zero_div]
    · refine Or.inr ⟨?_, ?_⟩
      · rw [le_div_iff₀ sa_pos]
        exact le_trans (mul_le_mul_of_nonneg_left sa_two (by norm_num)) (le_trans (by norm_num) h)
      · rw [div_le_iff₀ sa_pos]
        exact xa1.trans (le_trans (by norm_num) (mul_le_mul_of_nonneg_left sa_lo (by positivity)))
  have κa0 : 0 ≤ x_a.val / Sa := div_nonneg xa0 Sa0
  have la := (slopes M (κ := x_a.val / Sa) xaf sa.1 xa0 sa_pos κa0 qa
    (by
      rw [← mul_div_assoc, div_le_div_iff₀ Sa_pos sa_pos]
      have h1 := mul_le_mul_of_nonneg_left sa.2.2 (mul_nonneg (show (0 : ℝ) ≤ 1 - 4 * u by linarith) xa0)
      refine le_trans h1 ?_
      have k : (1 - 4 * u) * (1 + 3 * u) ≤ 1 := by unfold u; norm_num
      have h2 := mul_le_mul_of_nonneg_right k (mul_nonneg xa0 Sa0)
      rw [one_mul] at h2
      exact le_trans (le_of_eq (by ring)) h2)
    (by
      rw [← mul_div_assoc, div_le_div_iff₀ sa_pos Sa_pos]
      have h1 := mul_le_mul_of_nonneg_left sa.2.1 (mul_nonneg (show (0 : ℝ) ≤ 1 + 4 * u by linarith) xa0)
      refine le_trans ?_ h1
      have k : 1 ≤ (1 + 4 * u) * (1 - 3 * u) := by unfold u; norm_num
      have h2 := mul_le_mul_of_nonneg_right k (mul_nonneg xa0 Sa0)
      rw [one_mul] at h2
      exact h2.trans (le_of_eq (by ring)))).1
  exact la

/-- Line 104: the slope of the upper line of kind 1. -/
private lemma slope_b1 (M : ArithModel) {x_a x_b sin_a sin_b : Float64Val} {Sa Sb : ℝ} (k : Knots x_a x_b)
    (sn : Sines x_a x_b sin_a sin_b Sa Sb) :
    Float64Val.lt float64Zero sin_b →
      (M.mul_rn (M.div_rn x_b sin_b) (up M)).IsFin ∧ 0 ≤ (M.mul_rn (M.div_rn x_b sin_b) (up M)).val ∧
        0 < Sb ∧ x_b.val / Sb ≤ (M.mul_rn (M.div_rn x_b sin_b) (up M)).val := by
  have hu := u_small
  have hu0 := u_pos
  obtain ⟨xaf, xbf, xa0, xab, xb1, mxa, mxb⟩ := k
  obtain ⟨saf, sbf, Sa0, Sb0, Sa1, Sb1, Sa2, Sb2, Sa_pos, Sb_mod, sa_in, sb_in, sa_lo, sa_two, sa_pos, sb0,
    sb_two, sb_mod, xa1, xb0, xb_lo⟩ := sn
  have sa : sin_a.IsFin ∧ (1 - 3 * u) * Sa ≤ sin_a.val ∧ sin_a.val ≤ (1 + 3 * u) * Sa := ⟨saf, sa_in⟩
  have sb : sin_b.IsFin ∧ (1 - 3 * u) * Sb ≤ sin_b.val ∧ sin_b.val ≤ (1 + 3 * u) * Sb := ⟨sbf, sb_in⟩
  have u3 : (1 : ℝ) / 2 ≤ 1 - 3 * u := by linarith
  intro h
  have sp : 0 < sin_b.val := by
    have := (lt_fin (a := float64Zero) trivial sb.1).1 h; rwa [val_float64Zero] at this
  have sl : 1 / 10 ^ 30 ≤ sin_b.val := (sb_mod.resolve_left sp.ne').1
  have Sp : 0 < Sb := by
    refine lt_of_le_of_ne Sb0 fun h => ?_
    have := sb.2.2
    rw [← h, mul_zero] at this
    linarith
  have Sl : 1 / 10 ^ 6 ≤ Sb := Sb_mod.resolve_left Sp.ne'
  have s7 : 1 / 10 ^ 7 ≤ sin_b.val :=
    le_trans (le_trans (by norm_num) (mul_le_mul u3 Sl (by norm_num) (by linarith))) sb.2.1
  have qb : x_b.val / sin_b.val = 0 ∨ (1 / 10 ^ 30 ≤ x_b.val / sin_b.val ∧ x_b.val / sin_b.val ≤ 10 ^ 30) := by
    refine Or.inr ⟨?_, ?_⟩
    · rw [le_div_iff₀ sp]
      exact le_trans (mul_le_mul_of_nonneg_left sb_two (by norm_num)) (le_trans (by norm_num) xb_lo)
    · rw [div_le_iff₀ sp]
      exact xb1.trans (le_trans (by norm_num) (mul_le_mul_of_nonneg_left s7 (by positivity)))
  have s := (slopes M (κ := x_b.val / Sb) xbf sb.1 xb0 sp (div_nonneg xb0 Sb0) qb
    (by
      rw [← mul_div_assoc, div_le_div_iff₀ Sp sp]
      have h1 := mul_le_mul_of_nonneg_left sb.2.2 (mul_nonneg (show (0 : ℝ) ≤ 1 - 4 * u by linarith) xb0)
      refine le_trans h1 ?_
      have k : (1 - 4 * u) * (1 + 3 * u) ≤ 1 := by unfold u; norm_num
      have h2 := mul_le_mul_of_nonneg_right k (mul_nonneg xb0 Sb0)
      rw [one_mul] at h2
      exact le_trans (le_of_eq (by ring)) h2)
    (by
      rw [← mul_div_assoc, div_le_div_iff₀ sp Sp]
      have h1 := mul_le_mul_of_nonneg_left sb.2.1 (mul_nonneg (show (0 : ℝ) ≤ 1 + 4 * u by linarith) xb0)
      refine le_trans ?_ h1
      have k : 1 ≤ (1 + 4 * u) * (1 - 3 * u) := by unfold u; norm_num
      have h2 := mul_le_mul_of_nonneg_right k (mul_nonneg xb0 Sb0)
      rw [one_mul] at h2
      exact h2.trans (le_of_eq (by ring)))).2
  exact ⟨s.1, s.2.1, Sp, s.2.2⟩

private lemma shape1 (M : ArithModel) {r1 r2 z1 z2 x_a x_b inner outer sin_a sin_b : Float64Val} {Sa Sb Ri Ro ρ z Rp : ℝ}
    (r1f : r1.IsFin) (r2f : r2.IsFin) (z1f : z1.IsFin) (z2f : z2.IsFin) (r10 : 0 ≤ r1.val) (r20 : 0 < r2.val)
    (z10 : 0 ≤ z1.val) (z20 : 0 < z2.val) (ρ1 : r1.val ≤ ρ) (ρ2 : ρ ≤ r2.val) (ζ1 : z1.val ≤ z) (ζ2 : z ≤ z2.val)
    (ra : Radii inner outer Ri Ro (r2.val + z2.val)) (k : Knots x_a x_b) (sn : Sines x_a x_b sin_a sin_b Sa Sb)
    (Rp0 : 0 ≤ Rp) (Rsq : Rp ^ 2 = ρ ^ 2 + z ^ 2) (R_lo : Ri ≤ Rp) (R_hi : Rp ≤ Ro)
    (x_lo : x_a.val * Rp ≤ z) (x_hi : z ≤ x_b.val * Rp)
    (req : Float64Val.le (lit M (1 / 2)) x_a) :
    Shape (data1 M r1 r2 z1 z2 x_a x_b sin_a sin_b inner outer) r2 z2 inner outer ρ z := by
  classical
  have hu := u_small
  have hu0 := u_pos
  obtain ⟨inf, outf, Ri0, in0, inR, Ro_out, out_pos, in_out, out_box, in_end, out_end⟩ := id ra
  obtain ⟨xaf, xbf, xa0, xab, xb1, mxa, mxb⟩ := id k
  obtain ⟨saf, sbf, Sa0, Sb0, Sa1, Sb1, Sa2, Sb2, Sa_pos, Sb_mod, sa_in, sb_in, sa_lo, sa_two, sa_pos, sb0,
    sb_two, sb_mod, xa1, xb0, xb_lo⟩ := id sn
  have sa : sin_a.IsFin ∧ (1 - 3 * u) * Sa ≤ sin_a.val ∧ sin_a.val ≤ (1 + 3 * u) * Sa := ⟨saf, sa_in⟩
  have sb : sin_b.IsFin ∧ (1 - 3 * u) * Sb ≤ sin_b.val ∧ sin_b.val ≤ (1 + 3 * u) * Sb := ⟨sbf, sb_in⟩
  have u3 : (1 : ℝ) / 2 ≤ 1 - 3 * u := by linarith
  obtain ⟨df, dl, du⟩ := down_spec M
  obtain ⟨uf, ul, uu⟩ := up_spec M
  have d_half : 1 / 2 ≤ (down M).val := le_trans (by linarith) dl
  have d_two : (down M).val ≤ 2 := by linarith
  have u_half : 1 / 2 ≤ (up M).val := le_trans (by linarith) ul
  have u_two : (up M).val ≤ 2 := by linarith
  have d0 : 0 ≤ (down M).val := le_trans (by norm_num) d_half
  have up0 : 0 ≤ (up M).val := le_trans (by norm_num) u_half
  have ρ0 : 0 ≤ ρ := r10.trans ρ1
  have z0 : 0 ≤ z := z10.trans ζ1
  have Rz : z ≤ Rp := by
    refine le_of_pow_le_pow_left₀ two_ne_zero Rp0 ?_
    rw [Rsq]; exact le_add_of_nonneg_left (sq_nonneg _)
  have Rρ : ρ ≤ Rp := by
    refine le_of_pow_le_pow_left₀ two_ne_zero Rp0 ?_
    rw [Rsq]; exact le_add_of_nonneg_right (sq_nonneg _)
  have Rout : Rp ≤ outer.val := R_hi.trans Ro_out
  have Rin : inner.val ≤ Rp := inR.trans R_lo
  have zρ : z ^ 2 + ρ ^ 2 = Rp ^ 2 := by rw [Rsq]; ring
  have B0 : 0 ≤ r2.val + z2.val := by linarith
  have out_fin' := out_fin ra B0
  have const_low : ∀ c : ℝ, c ≤ r2.val + z2.val → c ≤ 2001 / 10 * (r2.val + z2.val) := fun c h =>
    h.trans (le_mul_of_one_le_left B0 (by norm_num))
  have sin_end : sin_a.val = 0 ∨ (1 / 10 ^ 30 ≤ sin_a.val ∧ sin_a.val ≤ 2) :=
    Or.inr ⟨le_trans (by norm_num) sa_lo, sa_two⟩
  have xa_end : x_a.val = 0 ∨ (1 / 10 ^ 30 ≤ x_a.val ∧ x_a.val ≤ 2) :=
    mxa.1.imp id fun h => ⟨le_trans (by norm_num) h, xa1.trans one_le_two⟩
  have xb_end : x_b.val = 0 ∨ (1 / 10 ^ 30 ≤ x_b.val ∧ x_b.val ≤ 2) :=
    Or.inr ⟨le_trans (by norm_num) xb_lo, xb1.trans one_le_two⟩
  -- ends
  have es := endv M inf sb.1 df in_end sb_mod d_half d_two
  have ee := endv M outf sa.1 uf out_end sin_end u_half u_two
  have ms := pyMax_spec r1f es.1
  have me := pyMin_spec r2f ee.1
  have low : z ≤ x_b.val * Rp := x_hi
  have geo_b := below_line xb0 xb1 Sb0 Sb2 ρ0 z0 Rp0 Rsq low
  have geo_a := above_line xa0 xa1 Sa0 Sa2 ρ0 z0 Rp0 Rsq x_lo
  have es_ρ : (M.mul_rn (M.mul_rn inner sin_b) (down M)).val ≤ ρ := by
    refine (chain es.2.2 (sq_nonneg _) (mul_nonneg in0 sb0) d0
      (mul_le_mul inR sb.2.2 sb0 Ri0) du).trans ?_
    have k : (1 + u) ^ 2 * (1 + 3 * u) * (1 - 890 * u) ≤ 1 := by unfold u; norm_num
    have h1 := mul_le_mul_of_nonneg_left k (mul_nonneg Ri0 Sb0)
    rw [mul_one] at h1
    refine le_trans (le_trans (le_of_eq (by ring)) h1) (le_trans ?_ geo_b.1)
    exact mul_le_mul_of_nonneg_right R_lo Sb0
  have ee_lo : outer.val * Sa ≤ (M.mul_rn (M.mul_rn outer sin_a) (up M)).val := by
    refine le_trans ?_ (chain' ee.2.1 (sq_nonneg _)
      (mul_nonneg out_pos.le (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - 3 * u) Sa0))
      (show (0 : ℝ) ≤ 1 + 890 * u by linarith)
      (mul_le_mul_of_nonneg_left sa.2.1 out_pos.le) ul)
    have k : 1 ≤ (1 - u) ^ 2 * (1 - 3 * u) * (1 + 890 * u) := by unfold u; norm_num
    have h1 := mul_le_mul_of_nonneg_left k (mul_nonneg out_pos.le Sa0)
    rw [mul_one] at h1
    exact h1.trans (le_of_eq (by ring))
  have ρ_ee : ρ ≤ (M.mul_rn (M.mul_rn outer sin_a) (up M)).val :=
    le_trans geo_a.1 (le_trans (mul_le_mul_of_nonneg_right Rout Sa0) ee_lo)
  have ee_hi : (M.mul_rn (M.mul_rn outer sin_a) (up M)).val ≤ outer.val * Sa * (1 + 930 * u) := by
    refine (chain ee.2.2 (sq_nonneg _) (mul_nonneg out_pos.le sa_pos.le) up0
      (mul_le_mul_of_nonneg_left sa.2.2 out_pos.le) uu).trans ?_
    have k : (1 + u) ^ 2 * (1 + 3 * u) * (1 + 910 * u) ≤ 1 + 930 * u := by unfold u; norm_num
    have h1 := mul_le_mul_of_nonneg_left k (mul_nonneg out_pos.le Sa0)
    exact le_trans (le_of_eq (by ring)) h1
  have la := slope_a1 M k sn
  have lb := slope_b1 M k sn
  have κa0 : 0 ≤ x_a.val / Sa := div_nonneg xa0 Sa0
  set ca := M.mul_rn (M.div_rn x_a sin_a) (down M) with hca
  -- the request of line 105
  have xa5 : 1 / 2 ≤ x_a.val := by
    have l := flit M (x := (1 / 2 : ℝ)) (by
      rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; exact le_big (by norm_num))
    have h := (le_fin l.1 xaf).1 req
    rw [l.2, rn_of_isFloat64 M isFloat64_half] at h
    exact h
  have Sa87 : Sa ≤ 8661 / 10000 := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) ?_
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) xa5 2
    rw [Sa2]; norm_num only at this ⊢; linarith only [this]
  refine ⟨ms.1, me.1, r10.trans ms.2.1, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold data1
    rcases ms.2.2.2 with h | h
    · change (pyMax r1 _).val ≤ ρ; rw [h]; exact ρ1
    · change (pyMax r1 _).val ≤ ρ; rw [h]; exact es_ρ
  · unfold data1
    rcases me.2.2.2 with h | h
    · change ρ ≤ (pyMin r2 _).val; rw [h]; exact ρ2
    · change ρ ≤ (pyMin r2 _).val; rw [h]; exact ρ_ee
  · intro f hf
    unfold data1 at hf
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with ((rfl | rfl) | h) | ((rfl | rfl) | h)
    · exact ⟨Or.inl rfl, z1f, z10⟩
    · exact ⟨Or.inr (Or.inl rfl), la.1, la.2.1⟩
    · rw [circle_mem h]; exact ⟨Or.inr (Or.inr rfl), inf, in0⟩
    · exact ⟨Or.inl rfl, z2f, z20.le⟩
    · exact ⟨Or.inr (Or.inr rfl), outf, out_pos.le⟩
    · split_ifs at h with hx
      · rw [List.mem_singleton] at h; subst h; exact ⟨Or.inr (Or.inl rfl), (lb hx).1, (lb hx).2.1⟩
      · simp at h
  · unfold data1
    exact ⟨⟨(0, z1), by simp, rfl⟩, ⟨(0, z2), by simp, rfl⟩⟩
  · unfold data1
    refine ⟨by simp, ?_, ?_⟩
    · intro f hf h2
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with (rfl | rfl) | h
      · exact absurd h2 (show (0 : ℕ) ≠ 2 by decide)
      · rfl
      · split_ifs at h
        · rw [List.mem_singleton] at h; subst h; exact absurd h2 (by decide : (1 : ℕ) ≠ 2)
        · simp at h
    · refine me.2.2.1.trans (ee_hi.trans ?_)
      have k : 8661 / 10000 * (1 + 930 * u) ≤ 8702 / 10000 := by unfold u; norm_num
      have h1 := mul_le_mul Sa87 (le_refl (1 + 930 * u)) (by linarith) (by linarith)
      have h2 := mul_le_mul_of_nonneg_left (h1.trans k) out_pos.le
      refine le_trans (le_of_eq (by ring)) (h2.trans (le_of_eq (by ring)))
  · intro f hf h2
    unfold data1 at hf
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with (rfl | rfl) | h
    · exact absurd h2 (by decide : (0 : ℕ) ≠ 2)
    · exact absurd h2 (by decide : (1 : ℕ) ≠ 2)
    · rw [circle_mem h]
  · intro f hf t t0 te _
    unfold data1 at hf te
    have te' : t ≤ outer.val * Sa * (1 + 930 * u) := te.trans (me.2.2.1.trans ee_hi)
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with (rfl | rfl) | h
    · rw [c0]; exact const_low _ (by linarith)
    · rw [c1]
      refine le_trans (mul_le_mul la.2.2 te' t0 (mul_nonneg κa0 (by linarith))) ?_
      refine le_trans ?_ out_fin'
      have e1 : x_a.val / Sa * (1 - 800 * u) * (outer.val * Sa * (1 + 930 * u))
          = x_a.val * (outer.val * ((1 - 800 * u) * (1 + 930 * u))) := by
        have := Sa_pos.ne'
        field_simp
      rw [e1]
      have k : (1 - 800 * u) * (1 + 930 * u) ≤ 1 + 200 * u := by unfold u; norm_num
      have h1 := mul_le_mul_of_nonneg_left k out_pos.le
      have h2 : 0 ≤ outer.val * ((1 - 800 * u) * (1 + 930 * u)) :=
        mul_nonneg out_pos.le (mul_nonneg (by linarith) (by linarith))
      exact (mul_le_of_le_one_left h2 xa1).trans h1
    · rw [circle_mem h, c2]; exact inner_low ra B0 t
  · intro f hf _
    unfold data1 at hf
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with (rfl | rfl) | h
    · rw [c0]; exact ζ1
    · rw [c1]
      have h1 : ρ * x_a.val / Sa ≤ z := by
        rw [div_le_iff₀ Sa_pos, mul_comm ρ]; exact geo_a.2
      refine le_trans (mul_le_mul_of_nonneg_right
        (la.2.2.trans (mul_le_of_le_one_right κa0 (by linarith))) ρ0) ?_
      exact le_trans (le_of_eq (by ring)) h1
    · rw [circle_mem h, c2]; exact circle_lo in0 Rin z0 Rsq.symm
  · intro f hf
    unfold data1 at hf
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with (rfl | rfl) | h
    · exact ⟨fun h => absurd h (by decide : (0 : ℕ) ≠ 2), by rw [c0]; exact ζ2⟩
    · exact ⟨fun _ => Rρ.trans Rout, by rw [c2]; exact circle_hi Rp0 Rout Rsq.symm⟩
    · split_ifs at h with hx
      · rw [List.mem_singleton] at h; subst h
        refine ⟨fun h => absurd h (by decide : (1 : ℕ) ≠ 2), ?_⟩
        rw [c1]
        have l := lb hx
        have h1 : z ≤ ρ * x_b.val / Sb := by
          rw [le_div_iff₀ l.2.2.1, mul_comm ρ]; exact geo_b.2
        refine le_trans h1 (le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right l.2.2.2 ρ0))
      · simp at h

private lemma slope_small (M : ArithModel) {p q m : Float64Val} (f : (M.mul_rn (M.div_rn p q) m).IsFin)
    (pf : p.IsFin) (qf : q.IsFin) (p0 : 0 ≤ p.val) (p1 : p.val ≤ 2) (qlo : 1 / 10 ^ 31 ≤ q.val) (m0 : 0 ≤ m.val)
    (m2 : m.val ≤ 2) : (M.mul_rn (M.div_rn p q) m).val ≤ (2 : ℝ) ^ (400 : ℤ) := by
  have df := (mul_rn_isFin_args M f).1
  have q0 : 0 < q.val := lt_of_lt_of_le (by positivity) qlo
  have h1 : p.val / q.val ≤ (2 : ℝ) ^ (200 : ℤ) := by
    rw [div_le_iff₀ q0]
    refine p1.trans (le_trans ?_ (mul_le_mul_of_nonneg_left qlo (zpow_pos two_pos _).le))
    have : (2 : ℝ) ^ (110 : ℤ) ≤ 2 ^ (200 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right this (by positivity))
    norm_num
  have d : (M.div_rn p q).val = M.rn (p.val / q.val) := div_rn_val M pf qf df
  have d0 : 0 ≤ (M.div_rn p q).val := by rw [d]; exact rn_nonneg M (div_nonneg p0 q0.le)
  have d1 : (M.div_rn p q).val ≤ (2 : ℝ) ^ (200 : ℤ) := by
    rw [d]; exact rn_le_of_le M (isFloat64Unbounded_zpow (by norm_num)) h1
  have h2 : (M.div_rn p q).val * m.val ≤ (2 : ℝ) ^ (201 : ℤ) := by
    refine (mul_le_mul d1 m2 m0 (zpow_pos two_pos _).le).trans (le_of_eq ?_)
    rw [show (201 : ℤ) = 200 + 1 by norm_num, zpow_add₀ two_ne_zero (200 : ℤ), zpow_one]
  rw [mul_rn_val M f]
  exact (rn_le_of_le M (isFloat64Unbounded_zpow (by norm_num)) h2).trans
    (zpow_le_zpow_right₀ one_le_two (by norm_num))

/-- The sizes of the curves of one cell (lines 95-105): what `_cover_interval.Sizes` asks of them. -/
private lemma data_sizes (M : ArithModel) {r1 r2 z1 z2 x_a x_b sin_a sin_b inner outer : Float64Val} {Sa Sb : ℝ}
    {D : Data} (hD : D = data0 M r1 r2 z1 z2 x_a x_b sin_a sin_b inner outer ∨
      D = data1 M r1 r2 z1 z2 x_a x_b sin_a sin_b inner outer)
    (box : ∀ v ∈ [r1.val, r2.val, z1.val, z2.val], v = 0 ∨ (99 / 10 ^ 14 ≤ v ∧ v ≤ 10 ^ 12))
    (inf : inner.IsFin) (in_end : inner.val = 0 ∨ (1 / 10 ^ 13 ≤ inner.val ∧ inner.val ≤ 10 ^ 13))
    (out_pos : 0 < outer.val) (out_end : outer.val = 0 ∨ (1 / 10 ^ 13 ≤ outer.val ∧ outer.val ≤ 10 ^ 13))
    (k : Knots x_a x_b) (sn : Sines x_a x_b sin_a sin_b Sa Sb)
    (curves : ∀ f ∈ D.lower ++ D.upper, (f.1 = 0 ∨ f.1 = 1 ∨ f.1 = 2) ∧ f.2.IsFin ∧ 0 ≤ f.2.val) :
    ∀ f ∈ D.lower ++ D.upper, f.2.val ≤ (2 : ℝ) ^ (400 : ℤ) ∧ (f.1 = 2 → (2 : ℝ) ^ (-400 : ℤ) ≤ f.2.val) := by
  classical
  intro f hf
  have fin := (curves f hf).2.1
  obtain ⟨df, dl, du⟩ := down_spec M
  obtain ⟨uf, ul, uu⟩ := up_spec M
  have hu := u_small
  have d0 : 0 ≤ (down M).val := le_trans (by linarith) dl
  have d2 : (down M).val ≤ 2 := by linarith
  have u0 : 0 ≤ (up M).val := le_trans (by linarith) ul
  have u2 : (up M).val ≤ 2 := by linarith
  have big : (10 : ℝ) ^ 13 ≤ (2 : ℝ) ^ (400 : ℤ) :=
    le_trans (by norm_num : (10 : ℝ) ^ 13 ≤ 2 ^ (44 : ℤ)) (zpow_le_zpow_right₀ one_le_two (by norm_num))
  have tiny : (2 : ℝ) ^ (-400 : ℤ) ≤ 1 / 10 ^ 13 :=
    le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-400 : ℤ) ≤ -50)) (by norm_num)
  have const : ∀ v ∈ [r1.val, r2.val, z1.val, z2.val], v ≤ (2 : ℝ) ^ (400 : ℤ) := fun v hv => by
    refine le_trans ?_ big
    rcases box v hv with h | h
    · rw [h]; positivity
    · exact h.2.trans (by norm_num)
  have circle_in : Float64Val.lt float64Zero inner →
      inner.val ≤ (2 : ℝ) ^ (400 : ℤ) ∧ (2 : ℝ) ^ (-400 : ℤ) ≤ inner.val := fun h => by
    have pos : 0 < inner.val := by
      have := (lt_fin (a := float64Zero) trivial inf).1 h; rwa [val_float64Zero] at this
    have e := in_end.resolve_left pos.ne'
    exact ⟨e.2.trans big, tiny.trans e.1⟩
  have circle_out : outer.val ≤ (2 : ℝ) ^ (400 : ℤ) ∧ (2 : ℝ) ^ (-400 : ℤ) ≤ outer.val := by
    have e := out_end.resolve_left out_pos.ne'
    exact ⟨e.2.trans big, tiny.trans e.1⟩
  have xa_lo : 0 < x_a.val → 1 / 10 ^ 31 ≤ x_a.val := fun h =>
    le_trans (by norm_num) (k.mxa.1.resolve_left h.ne')
  have xb_lo : 1 / 10 ^ 31 ≤ x_b.val := le_trans (by norm_num) sn.xb_lo
  have sa_lo : 1 / 10 ^ 31 ≤ sin_a.val := le_trans (by norm_num) sn.sa_lo
  have sb_lo : 0 < sin_b.val → 1 / 10 ^ 31 ≤ sin_b.val := fun h =>
    le_trans (by norm_num) (sn.sb_mod.resolve_left h.ne').1
  have xa1 : x_a.val ≤ 2 := sn.xa1.trans one_le_two
  have xb1 : x_b.val ≤ 2 := k.xb1.trans one_le_two
  rcases hD with e | e
  · rw [e] at hf
    simp only [data0, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_ite_nil_right] at hf
    rcases hf with ((rfl | rfl) | ⟨h, rfl⟩) | ((rfl | rfl) | ⟨h, rfl⟩)
    · exact ⟨const _ (by simp), fun h => by simp at h⟩
    · exact ⟨slope_small M fin sn.sbf k.xbf sn.sb0 sn.sb_two xb_lo d0 d2, fun h => by simp at h⟩
    · exact ⟨(circle_in h).1, fun _ => (circle_in h).2⟩
    · exact ⟨const _ (by simp), fun h => by simp at h⟩
    · exact ⟨circle_out.1, fun _ => circle_out.2⟩
    · have xp : 0 < x_a.val := by
        have := (lt_fin (a := float64Zero) trivial k.xaf).1 h; rwa [val_float64Zero] at this
      exact ⟨slope_small M fin sn.saf k.xaf sn.sa_pos.le sn.sa_two (xa_lo xp) u0 u2, fun h => by simp at h⟩
  · rw [e] at hf
    simp only [data1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_ite_nil_right] at hf
    rcases hf with ((rfl | rfl) | ⟨h, rfl⟩) | ((rfl | rfl) | ⟨h, rfl⟩)
    · exact ⟨const _ (by simp), fun h => by simp at h⟩
    · exact ⟨slope_small M fin k.xaf sn.saf k.xa0 xa1 sa_lo d0 d2, fun h => by simp at h⟩
    · exact ⟨(circle_in h).1, fun _ => (circle_in h).2⟩
    · exact ⟨const _ (by simp), fun h => by simp at h⟩
    · exact ⟨circle_out.1, fun _ => circle_out.2⟩
    · have sp : 0 < sin_b.val := by
        have := (lt_fin (a := float64Zero) trivial sn.sbf).1 h; rwa [val_float64Zero] at this
      exact ⟨slope_small M fin k.xbf sn.sbf sn.xb0 xb1 (sb_lo sp) u0 u2, fun h => by simp at h⟩

/-- Lines 89-122 for a cell that is not an origin cell: the marks cover the `v` of every point of `B ∩ M_ij`, the
assumptions of `_cover_interval` hold at every call, and the point is in the set that `_cover_interval` covers. -/
private lemma cell_cover (M : ArithModel) {r1 r2 z1 z2 sqrt2 : Float64Val} {mesh : Mesh} {R : ℕ → ℝ}
    (g : Good mesh R r1 r2 z1 z2) {origin : ℕ → ℕ → Prog (List Row)} {coverInterval : CoverCall}
    (hc : Covers M r2 z2 coverInterval) {i j : ℕ} (hi : i + 1 < mesh.nr) (hj : j < mesh.nx)
    (not_origin : ¬(i = 0 ∧ r1.val = 0 ∧ z1.val = 0))
    (outer_ok : Float64Val.le (M.mul_rn (mesh.rk (i + 1)) (up M)) (M.mul_rn (lit M 200) (M.add_rn r2 z2)))
    {rows : List Row} (mem : rows ∈ cell M mesh r1 r2 z1 z2 sqrt2 origin coverInterval i j)
    {ρ z : ℝ} (ρ1 : r1.val ≤ ρ) (ρ2 : ρ ≤ r2.val) (ζ1 : z1.val ≤ z) (ζ2 : z ≤ z2.val)
    (R_lo : R i ≤ Real.sqrt (ρ ^ 2 + z ^ 2)) (R_hi : Real.sqrt (ρ ^ 2 + z ^ 2) ≤ R (i + 1))
    (x_lo : (mesh.xk j).val * Real.sqrt (ρ ^ 2 + z ^ 2) ≤ z)
    (x_hi : z ≤ (mesh.xk (j + 1)).val * Real.sqrt (ρ ^ 2 + z ^ 2)) :
    ∃ row ∈ rows, row.i = i ∧ row.j = j ∧ row.kind ≤ 1 ∧ ∃ s1 s2 : ℝ, -1 ≤ s1 ∧ s1 ≤ 1 ∧ -1 ≤ s2 ∧ s2 ≤ 1 ∧
      Defined row s1 ∧ map row s1 s2 = (ρ, z) := by
  classical
  have hu := u_small
  have hu0 := u_pos
  obtain ⟨r1f, r2f, z1f, z2f⟩ := g.box_fin
  obtain ⟨r10, r12⟩ := g.box_r
  obtain ⟨z10, z12⟩ := g.box_z
  have r20 : 0 < r2.val := lt_of_le_of_lt r10 r12
  have z20 : 0 < z2.val := lt_of_le_of_lt z10 z12
  have r2m := (g.box_mod r2.val (by simp)).resolve_left r20.ne'
  have z2m := (g.box_mod z2.val (by simp)).resolve_left z20.ne'
  set Rp := Real.sqrt (ρ ^ 2 + z ^ 2) with hRp
  have Rp0 : 0 ≤ Rp := Real.sqrt_nonneg _
  have Rsq : Rp ^ 2 = ρ ^ 2 + z ^ 2 := Real.sq_sqrt (by positivity)
  have ra := radii M g hi outer_ok
  have kn := knots g hj
  have sn := sines M kn
  unfold cell at mem
  rw [if_neg not_origin] at mem
  obtain ⟨_, req, mem⟩ := Prog.mem_bind.1 mem
  rw [Prog.mem_require] at req
  set D := data M mesh r1 r2 z1 z2 sqrt2 i j with hD
  set inner := M.mul_rn (mesh.rk i) (down M) with hin
  set outer := M.mul_rn (mesh.rk (i + 1)) (up M) with hout
  have inf := ra.inf
  have in_out := ra.in_out
  have shape : ∃ v w : ℝ, (D.kind = 0 ∧ v = z ∧ w = ρ ∨ D.kind ≠ 0 ∧ v = ρ ∧ w = z) ∧
      Shape D r2 z2 inner outer v w := by
    by_cases kind : Float64Val.lt (M.add_rn (mesh.xk j) (mesh.xk (j + 1))) sqrt2
    · have e : D = data0 M r1 r2 z1 z2 (mesh.xk j) (mesh.xk (j + 1)) (sinOf M (mesh.xk j))
          (sinOf M (mesh.xk (j + 1))) inner outer := by
        rw [hD]; unfold data; rw [if_pos kind]
      have kind0 : D.kind = 0 := by rw [e]; rfl
      rw [if_pos kind0] at req
      refine ⟨z, ρ, Or.inl ⟨kind0, rfl, rfl⟩, ?_⟩
      rw [e]
      exact shape0 M r1f r2f z1f z2f r10 r20 z10 z20 ρ1 ρ2 ζ1 ζ2 ra kn sn Rp0 Rsq R_lo R_hi x_lo x_hi req
    · have e : D = data1 M r1 r2 z1 z2 (mesh.xk j) (mesh.xk (j + 1)) (sinOf M (mesh.xk j))
          (sinOf M (mesh.xk (j + 1))) inner outer := by
        rw [hD]; unfold data; rw [if_neg kind]
      have kind1 : D.kind ≠ 0 := by rw [e]; exact one_ne_zero
      rw [if_neg kind1] at req
      refine ⟨ρ, z, Or.inr ⟨kind1, rfl, rfl⟩, ?_⟩
      rw [e]
      exact shape1 M r1f r2f z1f z2f r10 r20 z10 z20 ρ1 ρ2 ζ1 ζ2 ra kn sn Rp0 Rsq R_lo R_hi x_lo x_hi req
  -- marks and the call of `_cover_interval`
  obtain ⟨v, w, side, vsf, vef, vs0, vs_v, v_ve, Din, curves, consts, upc, lowc, lowb, lo_v, up_v⟩ := shape
  have se : D.v_start.val ≤ D.v_end.val := vs_v.trans v_ve
  have nlt : ¬ Float64Val.lt D.v_end D.v_start := by
    rw [lt_fin vef vsf]; exact not_lt.2 se
  rw [if_neg nlt] at mem
  obtain ⟨parts, hp, e⟩ := Prog.mem_bind.1 mem
  have eq := Prog.mem_pure.1 e
  have vs_mem : D.v_start ∈ marks M D := (mem_marks M D _).2 (by unfold rawMarks; simp)
  have ve_mem : D.v_end ∈ marks M D := (mem_marks M D _).2 (by unfold rawMarks; simp)
  obtain ⟨p, pn, p1, p2, pv, vp, p12, free⟩ :=
    neighbours_spec (marks M D) (marks_sorted M D) v ⟨_, vs_mem, vs_v⟩ ⟨_, ve_mem, v_ve⟩
  have b1 := raw_between M D vsf vef se p.1 ((mem_marks M D _).1 p1)
  have b2 := raw_between M D vsf vef se p.2 ((mem_marks M D _).1 p2)
  obtain ⟨k, hk⟩ := List.mem_iff_get.1 pn
  have call := hp k
  dsimp only at call
  rw [hk] at call
  have pre : CoverPre M r2 z2 p.1 p.2 D.lower D.upper (sliver M r2 z2) (tol M r2 z2) inner outer := by
    refine ⟨⟨b1.1, b2.1, vs0.trans b1.2.1, p12⟩, curves, consts, ?_, ⟨upc.1, upc.2.1, b2.2.2.trans upc.2.2⟩,
      ⟨lowc, in_out⟩, ?_, ?_⟩
    · rintro ⟨h1, h2⟩
      have mm : D.inner ∈ marks M D := by
        refine (mem_marks M D _).2 ?_
        have k1 : Float64Val.lt D.v_start D.inner := by
          rw [Din, lt_fin vsf inf]; exact lt_of_le_of_lt b1.2.1 h1
        have k2 : Float64Val.lt D.inner D.v_end := by
          rw [Din, lt_fin inf vef]; exact lt_of_lt_of_le h2 b2.2.2
        unfold rawMarks
        rw [if_pos ⟨k1, k2⟩]; simp
      exact free _ mm (by rw [Din]; exact ⟨h1, h2⟩)
    · intro f hf t t1 t2 hd
      exact lowb f hf t (le_trans (vs0.trans b1.2.1) t1) (t2.trans b2.2.2) hd
    · have sum0 : 0 ≤ r2.val + z2.val := by linarith
      have a := add_pm M r2f z2f sum0 (big_hi (le_trans (add_le_add r2m.2 z2m.2) (by norm_num)))
      have l := lit_pm M (x := 1 / 10 ^ 10) (big_lo (by norm_num)) (by norm_num)
      have a_lo : 1 / 10 ^ 13 ≤ (M.add_rn r2 z2).val := by
        refine le_trans ?_ a.2.1
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add r2m.1 z2m.1) (by linarith))
        unfold u; norm_num
      have a_hi : (M.add_rn r2 z2).val ≤ 10 ^ 14 := a.2.2.trans ((mul_le_mul (show 1 + u ≤ 2 by linarith)
        (add_le_add r2m.2 z2m.2) sum0 zero_le_two).trans (by norm_num))
      have l_lo : 1 / 10 ^ 11 ≤ (lit M (1 / 10 ^ 10)).val := le_trans (by unfold u; norm_num) l.2.1
      have l_hi : (lit M (1 / 10 ^ 10)).val ≤ 1 := l.2.2.trans (by unfold u; norm_num)
      have l0 : 0 ≤ (lit M (1 / 10 ^ 10)).val := le_trans (by norm_num) l_lo
      have a0 : 0 ≤ (M.add_rn r2 z2).val := le_trans (by norm_num) a_lo
      have p_lo : 1 / 10 ^ 24 ≤ (lit M (1 / 10 ^ 10)).val * (M.add_rn r2 z2).val :=
        le_trans (by norm_num) (mul_le_mul l_lo a_lo (by norm_num) l0)
      have s := mul0 M l.1 a.1 (Or.inr ⟨le_trans (by norm_num) p_lo,
        (mul_le_mul l_hi a_hi a0 zero_le_one).trans (by norm_num)⟩)
      refine ⟨rfl, rfl, s.1, lt_of_lt_of_le ?_ s.2.1⟩
      exact mul_pos (by linarith) (lt_of_lt_of_le (by norm_num) p_lo)
  have sizes : _root_.holds.covers._cover_interval.Sizes r2 z2 D.lower D.upper := by
    have ds := data_sizes M (D := D) (by
      rw [hD]; unfold data; dsimp only
      split_ifs
      exacts [Or.inl rfl, Or.inr rfl]) g.box_mod ra.inf ra.in_end ra.out_pos ra.out_end kn sn curves
    refine ⟨⟨r2f, z2f⟩, ⟨?_, ?_⟩, fun f hf => (ds f hf).1, fun f hf => (ds f hf).2⟩
    · refine le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-100 : ℤ) ≤ -50)) ?_
      refine le_trans (by norm_num : (2 : ℝ) ^ (-50 : ℤ) ≤ 99 / 10 ^ 14) ?_
      exact r2m.1.trans (le_add_of_nonneg_right z20.le)
    · refine (add_le_add r2m.2 z2m.2).trans (le_trans (by norm_num : (10 : ℝ) ^ 12 + 10 ^ 12 ≤ 2 ^ (41 : ℤ)) ?_)
      exact zpow_le_zpow_right₀ one_le_two (by norm_num)
  obtain ⟨row, row_mem, ri_, rj_, rk_, av, vb, dlo, dhi, lo_w, w_hi⟩ :=
    hc i j D.kind p.1 p.2 D.lower D.upper _ _ ⟨inner, outer, pre⟩ sizes (parts k) call v w pv vp lo_v up_v
  have kind_le : D.kind ≤ 1 := by
    rw [hD]; unfold data; dsimp only
    split_ifs
    · exact Nat.zero_le 1
    · exact le_rfl
  refine ⟨row, ?_, ri_, rj_, rk_ ▸ kind_le, ?_⟩
  · rw [eq]
    exact List.mem_flatten.2 ⟨parts k, List.mem_ofFn.2 ⟨k, rfl⟩, row_mem⟩
  obtain ⟨s1, s2, a1, a2, a3, a4, ev', ew'⟩ := square av vb lo_w w_hi
  have ev'' : vOf row s1 = v := ev'
  refine ⟨s1, s2, a1, a2, a3, a4, ⟨by rw [ev'']; exact dlo, by rw [ev'']; exact dhi⟩, ?_⟩
  unfold map
  simp only [ev'', ew', rk_]
  rcases side with ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩
  · rw [if_pos h]
  · rw [if_neg h]

/-- **`pieces`, the step of `LEAN_SCOPE.md`.** Every point of `B ∩ M_ij`, for a cell `(i, j)` that is not an origin cell,
is in the image of `[-1, 1]^2` under the map of a row of the result that carries `(i, j)` and is of kind 0 or 1 (the
kinds for which `map` is the page's map).
`Good` holds the page's assumptions. `hc` is the contract of `_cover_interval` (page, section `_cover_interval`,
"Cover"); `pieces.covers_cover_interval` below gives it for the program's `_cover_interval`. `R_nr` is infinite, so the upper bound on the radius is asked only for
`i + 1 < nr`. -/
theorem contract (M : ArithModel) {r1 r2 z1 z2 sqrt2 : Float64Val} {mesh : Mesh} {R : ℕ → ℝ}
    (g : Good mesh R r1 r2 z1 z2) {origin : ℕ → ℕ → Prog (List Row)} {coverInterval : CoverCall}
    (hc : Covers M r2 z2 coverInterval) {out : List Row}
    (mem : out ∈ _root_.holds.covers.pieces M mesh r1 r2 z1 z2 sqrt2 origin coverInterval)
    {i j : ℕ} (hi : i < mesh.nr) (hj : j < mesh.nx) (not_origin : ¬(i = 0 ∧ r1.val = 0 ∧ z1.val = 0))
    {ρ z : ℝ} (ρ1 : r1.val ≤ ρ) (ρ2 : ρ ≤ r2.val) (ζ1 : z1.val ≤ z) (ζ2 : z ≤ z2.val)
    (R_lo : R i ≤ Real.sqrt (ρ ^ 2 + z ^ 2)) (R_hi : i + 1 < mesh.nr → Real.sqrt (ρ ^ 2 + z ^ 2) ≤ R (i + 1))
    (x_lo : (mesh.xk j).val * Real.sqrt (ρ ^ 2 + z ^ 2) ≤ z)
    (x_hi : z ≤ (mesh.xk (j + 1)).val * Real.sqrt (ρ ^ 2 + z ^ 2)) :
    ∃ row ∈ out, row.i = i ∧ row.j = j ∧ row.kind ≤ 1 ∧ ∃ s1 s2 : ℝ, -1 ≤ s1 ∧ s1 ≤ 1 ∧ -1 ≤ s2 ∧ s2 ≤ 1 ∧
      Defined row s1 ∧ map row s1 s2 = (ρ, z) := by
  classical
  have hu := u_small
  have hu0 := u_pos
  obtain ⟨r10, r12⟩ := g.box_r
  obtain ⟨z10, z12⟩ := g.box_z
  have ρ0 : 0 ≤ ρ := r10.trans ρ1
  have z0 : 0 ≤ z := z10.trans ζ1
  set Rp := Real.sqrt (ρ ^ 2 + z ^ 2) with hRp
  have Rsq : Rp ^ 2 = ρ ^ 2 + z ^ 2 := Real.sq_sqrt (by positivity)
  have Rpos : 0 < Rp := by
    refine lt_of_le_of_ne (Real.sqrt_nonneg _) fun h => not_origin ?_
    rw [← h] at Rsq R_lo
    have h1 : ρ ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg z]) (sq_nonneg _)
    have h2 : z ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg ρ]) (sq_nonneg _)
    have ρz : ρ = 0 := pow_eq_zero_iff two_ne_zero |>.1 h1
    have zz : z = 0 := pow_eq_zero_iff two_ne_zero |>.1 h2
    refine ⟨?_, le_antisymm (ρ1.trans ρz.le) r10, le_antisymm (ζ1.trans zz.le) z10⟩
    rcases Nat.eq_zero_or_pos i with h | h
    · exact h
    · have := g.R_inc 0 i h hi; rw [g.R0] at this; linarith
  unfold _root_.holds.covers.pieces at mem
  obtain ⟨h1, m1, mem⟩ := Prog.mem_bind.1 mem
  obtain ⟨h2, m2, mem⟩ := Prog.mem_bind.1 mem
  obtain ⟨h3, m3, mem⟩ := Prog.mem_bind.1 mem
  obtain ⟨h4, m4, mem⟩ := Prog.mem_bind.1 mem
  obtain ⟨_, last, mem⟩ := Prog.mem_bind.1 mem
  rw [Prog.mem_require] at last
  obtain ⟨_, outer_ok, mem⟩ := Prog.mem_bind.1 mem
  obtain ⟨cells, hcells, e⟩ := Prog.mem_bind.1 mem
  have eq := Prog.mem_pure.1 e
  have rg := ranges M g m1 m2 m3 m4 ρ1 ρ2 ζ1 ζ2
  simp only [← hRp] at rg
  obtain ⟨lof, hif, xlf, xhf, r_lo, r_hi, xr⟩ := rg
  obtain ⟨x_lo', x_hi'⟩ := xr Rpos
  set r_lo_ := M.mul_rn h1 (down M)
  set r_hi_ := M.mul_rn h2 (up M)
  set x_lo_ := M.mul_rn (M.div_rn z1 h3) (down M)
  set x_hi_ := M.mul_rn (M.div_rn z2 h4) (up M)
  have nr1 := g.nr_pos
  -- radial range
  have i_hi : i < searchsorted mesh.rk (mesh.nr + 1) r_hi_ := by
    have sub : Finset.range (i + 1) ⊆
        (Finset.range (mesh.nr + 1)).filter fun k => Float64Val.lt (mesh.rk k) r_hi_ := by
      intro k hk
      rw [Finset.mem_range] at hk
      have kn : k < mesh.nr := by omega
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      rw [lt_fin (g.rk_fin k kn).1 hif]
      refine lt_of_le_of_lt (g.rk_mono k i (by omega) hi) ?_
      have h := (abs_le.1 (g.rk_fin i hi).2).2
      have Ri0 : 0 ≤ R i := by
        rcases Nat.eq_zero_or_pos i with h | h
        · rw [h, g.R0]
        · have := g.R_inc 0 i h hi; rw [g.R0] at this; exact this.le
      have h1 : (mesh.rk i).val ≤ (1 + 31 / 10 * u) * Rp :=
        le_trans (by linarith) (mul_le_mul_of_nonneg_left R_lo (by linarith : (0 : ℝ) ≤ 1 + 31 / 10 * u))
      refine lt_of_le_of_lt h1 (lt_of_lt_of_le ?_ r_hi)
      rw [mul_comm]
      exact mul_lt_mul_of_pos_left (by linarith) Rpos
    have := Finset.card_le_card sub
    rw [Finset.card_range] at this
    exact this
  have hi_count : searchsorted mesh.rk (mesh.nr + 1) r_hi_ ≤ mesh.nr - 1 := by
    have sub : (Finset.range (mesh.nr + 1)).filter (fun k => Float64Val.lt (mesh.rk k) r_hi_) ⊆
        Finset.range (mesh.nr - 1) := by
      intro k hk
      rw [Finset.mem_filter, Finset.mem_range] at hk
      rw [Finset.mem_range]
      by_contra h
      rcases (show k = mesh.nr - 1 ∨ k = mesh.nr by omega) with rfl | rfl
      · have f := (g.rk_fin (mesh.nr - 1) (by omega)).1
        have h1 := (lt_fin f hif).1 hk.2
        have h2 := (lt_fin hif f).1 last
        linarith
      · have f := (g.rk_fin (mesh.nr - 1) (by omega)).1
        have h2 := (lt_fin hif f).1 last
        have h3 := g.rk_last
        have h4 := hk.2
        cases e : mesh.rk mesh.nr with
        | finite y hy =>
          have fy : (mesh.rk mesh.nr).IsFin := by rw [e]; trivial
          have h5 := (le_fin f fy).1 h3
          have h6 := (lt_fin fy hif).1 h4
          linarith
        | posInf => rw [e] at h4; revert h4; cases r_hi_ <;> exact fun h => h.elim
        | negInf =>
          rw [e] at h3
          cases e' : mesh.rk (mesh.nr - 1) with
          | finite x hx => rw [e'] at h3; exact h3.elim
          | posInf => rw [e'] at f; exact f.elim
          | negInf => rw [e'] at f; exact f.elim
          | nan => rw [e'] at f; exact f.elim
        | nan =>
          rw [e] at h3
          cases e' : mesh.rk (mesh.nr - 1) with
          | finite x hx => rw [e'] at h3; exact h3.elim
          | posInf => rw [e'] at f; exact f.elim
          | negInf => rw [e'] at f; exact f.elim
          | nan => rw [e'] at f; exact f.elim
    have := Finset.card_le_card sub
    rwa [Finset.card_range] at this
  have i1 : i + 1 < mesh.nr := by omega
  have i_lo : searchsorted mesh.rk (mesh.nr + 1) r_lo_ - 1 ≤ i := by
    have sub : (Finset.range (mesh.nr + 1)).filter (fun k => Float64Val.lt (mesh.rk k) r_lo_) ⊆
        Finset.range (i + 1) := by
      intro k hk
      rw [Finset.mem_filter, Finset.mem_range] at hk
      rw [Finset.mem_range]
      by_contra h
      have low : ∀ m, i + 1 ≤ m → m < mesh.nr → ¬ (mesh.rk m).val < r_lo_.val := by
        intro m m1 m2 h1
        have h2 := g.rk_mono (i + 1) m m1 m2
        have h3 := (abs_le.1 (g.rk_fin (i + 1) i1).2).1
        have h4 : (1 - 31 / 10 * u) * Rp ≤ (mesh.rk (i + 1)).val :=
          le_trans (mul_le_mul_of_nonneg_left (R_hi i1) (by linarith : (0 : ℝ) ≤ 1 - 31 / 10 * u)) (by linarith)
        have h5 : Rp * (1 - 700 * u) ≤ (1 - 31 / 10 * u) * Rp := by
          rw [mul_comm (1 - 31 / 10 * u)]
          exact mul_le_mul_of_nonneg_left (by linarith) Rpos.le
        linarith
      rcases (show k < mesh.nr ∨ k = mesh.nr by omega) with kn | rfl
      · exact low k (by omega) kn ((lt_fin (g.rk_fin k kn).1 lof).1 hk.2)
      · have f := (g.rk_fin (mesh.nr - 1) (by omega)).1
        have h3 := g.rk_last
        have h4 := hk.2
        cases e : mesh.rk mesh.nr with
        | finite y hy =>
          have fy : (mesh.rk mesh.nr).IsFin := by rw [e]; trivial
          have h5 := (le_fin f fy).1 h3
          have h6 := (lt_fin fy lof).1 h4
          exact low (mesh.nr - 1) (by omega) (by omega) (by linarith)
        | posInf => rw [e] at h4; revert h4; cases r_lo_ <;> exact fun h => h.elim
        | negInf =>
          rw [e] at h3
          cases e' : mesh.rk (mesh.nr - 1) with
          | finite x hx => rw [e'] at h3; exact h3.elim
          | posInf => rw [e'] at f; exact f.elim
          | negInf => rw [e'] at f; exact f.elim
          | nan => rw [e'] at f; exact f.elim
        | nan =>
          rw [e] at h3
          cases e' : mesh.rk (mesh.nr - 1) with
          | finite x hx => rw [e'] at h3; exact h3.elim
          | posInf => rw [e'] at f; exact f.elim
          | negInf => rw [e'] at f; exact f.elim
          | nan => rw [e'] at f; exact f.elim
    have := Finset.card_le_card sub
    rw [Finset.card_range] at this
    unfold searchsorted
    omega
  -- range in x
  have z_lo : (mesh.xk j).val ≤ z / Rp := by rw [le_div_iff₀ Rpos]; exact x_lo
  have z_hi : z / Rp ≤ (mesh.xk (j + 1)).val := by rw [div_le_iff₀ Rpos]; exact x_hi
  have j_hi : j < searchsorted mesh.xk (mesh.nx + 1) x_hi_ := by
    have sub : Finset.range (j + 1) ⊆
        (Finset.range (mesh.nx + 1)).filter fun k => Float64Val.lt (mesh.xk k) x_hi_ := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      rw [lt_fin (g.xk_fin k (by omega)) xhf]
      refine lt_of_le_of_lt ?_ (lt_of_le_of_lt z_lo x_hi')
      rcases (show k < j ∨ k = j by omega) with h | rfl
      · exact (g.x_inc k j h hj.le).le
      · exact le_rfl
    have := Finset.card_le_card sub
    rw [Finset.card_range] at this
    exact this
  have j_lo : searchsorted mesh.xk (mesh.nx + 1) x_lo_ - 1 ≤ j := by
    have sub : (Finset.range (mesh.nx + 1)).filter (fun k => Float64Val.lt (mesh.xk k) x_lo_) ⊆
        Finset.range (j + 1) := by
      intro k hk
      rw [Finset.mem_filter, Finset.mem_range] at hk
      rw [Finset.mem_range]
      by_contra h
      have kn : k ≤ mesh.nx := by omega
      have h1 := (lt_fin (g.xk_fin k kn) xlf).1 hk.2
      have h2 : (mesh.xk (j + 1)).val ≤ (mesh.xk k).val := by
        rcases (show j + 1 < k ∨ j + 1 = k by omega) with h | rfl
        · exact (g.x_inc (j + 1) k h kn).le
        · exact le_rfl
      linarith
    have := Finset.card_le_card sub
    rw [Finset.card_range] at this
    unfold searchsorted
    omega
  have iI : i ∈ Finset.Ico (searchsorted mesh.rk (mesh.nr + 1) r_lo_ - 1)
      (searchsorted mesh.rk (mesh.nr + 1) r_hi_) := Finset.mem_Ico.2 ⟨i_lo, i_hi⟩
  have jJ : j ∈ Finset.Ico (searchsorted mesh.xk (mesh.nx + 1) x_lo_ - 1)
      (min (searchsorted mesh.xk (mesh.nx + 1) x_hi_) mesh.nx) := Finset.mem_Ico.2 ⟨j_lo, lt_min j_hi hj⟩
  have pm := Finset.mem_product.2 (And.intro (a := (i, j).1 ∈ _) (b := (i, j).2 ∈ _) iI jJ)
  have cm := hcells ⟨(i, j), pm⟩
  obtain ⟨row, row_mem, rest⟩ := cell_cover M g hc i1 hj not_origin (outer_ok ⟨i, iI⟩) cm ρ1 ρ2 ζ1 ζ2
    R_lo (R_hi i1) x_lo x_hi
  refine ⟨row, ?_, rest⟩
  rw [eq]
  exact List.mem_flatMap.2 ⟨⟨(i, j), pm⟩, Finset.mem_toList.2 (Finset.mem_attach _ _), row_mem⟩

/-! ### The assumptions can hold together -/

/-- A `_cover_interval` that keeps every pair of constants on the whole interval does what `Covers` asks. -/
private def allRows : CoverCall := fun i j kind a b lower upper _ _ =>
  pure ((lower.filter fun f => f.1 = 0).flatMap fun lo =>
    (upper.filter fun f => f.1 = 0).map fun hi => ⟨i, j, kind, a, b, lo, hi⟩)

private lemma covers_allRows (M : ArithModel) (r2 z2 : Float64Val) : Covers M r2 z2 allRows := by
  intro i j kind a b lower upper sl tl ⟨inner, outer, pre⟩ _ rows mem v y av vb low up
  obtain ⟨lo, lo_mem, lo0⟩ := pre.constants.1
  obtain ⟨hi, hi_mem, hi0⟩ := pre.constants.2
  have e := Prog.mem_pure.1 mem
  have lo2 : lo.1 ≠ 2 := by rw [lo0]; decide
  have hi2 : hi.1 ≠ 2 := by rw [hi0]; decide
  refine ⟨⟨i, j, kind, a, b, lo, hi⟩, ?_, rfl, rfl, rfl, av, vb, fun h => absurd h lo2, fun h => absurd h hi2,
    low lo lo_mem (fun h => absurd h lo2), (up hi hi_mem).2⟩
  rw [e]
  refine List.mem_flatMap.2 ⟨lo, List.mem_filter.2 ⟨lo_mem, by simp [lo0]⟩, List.mem_map.2 ⟨hi, ?_, rfl⟩⟩
  exact List.mem_filter.2 ⟨hi_mem, by simp [hi0]⟩

/-- The mesh with radii `0, 100, ∞` and `x` knots `0, 1/2, 3/4, 1`, the box `[1, 2]^2`: the assumptions of
`contract` hold, the call has a result, and the point `(3/2, 3/2)` of the cell `(0, 1)` is in the image of a row. -/
example (M : ArithModel) : ∃ (mesh : Mesh) (R : ℕ → ℝ) (out : List Row),
    Good mesh R float64One float64Two float64One float64Two ∧ Covers M float64Two float64Two allRows ∧
    out ∈ _root_.holds.covers.pieces M mesh float64One float64Two float64One float64Two (lit M (3 / 2))
      (fun _ _ => pure []) allRows ∧
    ∃ row ∈ out, row.i = 0 ∧ row.j = 1 ∧ row.kind ≤ 1 ∧ ∃ s1 s2 : ℝ, -1 ≤ s1 ∧ s1 ≤ 1 ∧ -1 ≤ s2 ∧ s2 ≤ 1 ∧
      Defined row s1 ∧ map row s1 s2 = (3 / 2, 3 / 2) := by
  classical
  have hu := u_small
  have hu0 := u_pos
  have exact_lit : ∀ x : ℝ, IsFloat64 x → |x| ≤ (2 : ℝ) ^ (1000 : ℤ) → (lit M x).IsFin ∧ (lit M x).val = x := by
    intro x f h
    obtain ⟨a, b⟩ := flit M h
    exact ⟨a, b.trans (rn_of_isFloat64 M f)⟩
  have big : ∀ x : ℝ, 0 ≤ x → x ≤ 1000 → |x| ≤ (2 : ℝ) ^ (1000 : ℤ) := fun x h0 h => by
    rw [abs_of_nonneg h0]; exact le_big (by linarith)
  have h100 := exact_lit 100 (by exact_mod_cast isFloat64_natCast (n := 100) (by norm_num))
    (big 100 (by norm_num) (by norm_num))
  have h12 := exact_lit (1 / 2) isFloat64_half (big _ (by norm_num) (by norm_num))
  have h34 := exact_lit (3 / 4) (by
    have h := NSOrbit.KitFloat.isFloat64_dyadic (m := 3) (e := -2) (by norm_num) (by norm_num) (by norm_num)
    have e : ((3 : ℤ) : ℝ) * (2 : ℝ) ^ (-2 : ℤ) = 3 / 4 := by rw [zpow_neg]; norm_num
    rwa [e] at h) (big _ (by norm_num) (by norm_num))
  have h32 := exact_lit (3 / 2) (by
    have h := NSOrbit.KitFloat.isFloat64_dyadic (m := 3) (e := -1) (by norm_num) (by norm_num) (by norm_num)
    have e : ((3 : ℤ) : ℝ) * (2 : ℝ) ^ (-1 : ℤ) = 3 / 2 := by rw [zpow_neg]; norm_num
    rwa [e] at h) (big _ (by norm_num) (by norm_num))
  set mesh : Mesh := ⟨2, 3, fun i => if i = 0 then float64Zero else if i = 1 then lit M 100 else .posInf,
    fun j => if j = 0 then float64Zero else if j = 1 then lit M (1 / 2) else if j = 2 then lit M (3 / 4)
      else float64One⟩ with hmesh
  set R : ℕ → ℝ := fun i => if i = 0 then 0 else 100 with hR
  have rk0 : mesh.rk 0 = float64Zero := rfl
  have rk1 : mesh.rk 1 = lit M 100 := rfl
  have xk0 : mesh.xk 0 = float64Zero := rfl
  have xk1 : mesh.xk 1 = lit M (1 / 2) := rfl
  have xk2 : mesh.xk 2 = lit M (3 / 4) := rfl
  have xk3 : mesh.xk 3 = float64One := rfl
  have two_nr : ∀ i, i < mesh.nr → i = 0 ∨ i = 1 := fun i hi => by
    have : i < 2 := hi
    omega
  have four : ∀ j, j ≤ mesh.nx → j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := fun j hj => by
    have : j ≤ 3 := hj
    omega
  have good : Good mesh R float64One float64Two float64One float64Two := by
    refine ⟨rfl, ?_, ?_, ?_, ?_, (show (1 : ℕ) ≤ 2 by norm_num), ?_, ?_, val_float64Zero, val_float64One, ?_, ?_,
      ⟨trivial, trivial, trivial, trivial⟩, ?_, ?_, ?_⟩
    · intro i k hik hk
      have : k < 2 := hk
      have e1 : i = 0 := by omega
      have e2 : k = 1 := by omega
      subst e1 e2; simp [hR]
    · intro i hi
      rcases two_nr i hi with rfl | rfl
      · rw [rk0]; exact ⟨trivial, by simp [hR, val_float64Zero]⟩
      · rw [rk1]
        refine ⟨h100.1, ?_⟩
        rw [h100.2]
        have : R 1 = 100 := by simp [hR]
        rw [this, sub_self, abs_zero]; positivity
    · intro i k hik hk
      rcases two_nr k hk with rfl | rfl
      · have : i = 0 := by omega
        subst this; exact le_rfl
      · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        · rw [rk0, rk1, val_float64Zero, h100.2]; norm_num
        · exact le_rfl
    · change Float64Val.le (lit M 100) .posInf
      have := h100.1
      revert this
      cases lit M 100 <;> exact fun h => by first | trivial | exact h.elim
    · intro i hi
      rcases two_nr i hi with rfl | rfl
      · rw [rk0]; exact Or.inl val_float64Zero
      · rw [rk1, h100.2]; right; norm_num
    · intro j hj
      rcases four j hj with rfl | rfl | rfl | rfl
      · rw [xk0]; trivial
      · rw [xk1]; exact h12.1
      · rw [xk2]; exact h34.1
      · rw [xk3]; trivial
    · intro j k hjk hk
      rcases four k hk with rfl | rfl | rfl | rfl <;>
        rcases four j (hjk.le.trans hk) with rfl | rfl | rfl | rfl <;>
        first
          | omega
          | (simp only [xk0, xk1, xk2, xk3, val_float64Zero, val_float64One, h12.2, h34.2]; norm_num)
    · intro j hj
      rcases four j hj with rfl | rfl | rfl | rfl <;>
        simp only [xk0, xk1, xk2, xk3, val_float64Zero, val_float64One, h12.2, h34.2] <;> norm_num
    · rw [val_float64One, val_float64Two]; norm_num
    · rw [val_float64One, val_float64Two]; norm_num
    · intro v hv
      simp only [val_float64One, val_float64Two, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> right <;> norm_num
  have cov := covers_allRows M float64Two float64Two
  -- the call
  obtain ⟨h1, m1⟩ := math.exists_hypot100 float64One float64One
  obtain ⟨h2, m2⟩ := math.exists_hypot100 float64Two float64Two
  obtain ⟨h3, m3⟩ := math.exists_hypot100 float64Two float64One
  obtain ⟨h4, m4⟩ := math.exists_hypot100 float64One float64Two
  have mod_two : float64Two.val = 0 ∨ (99 / 10 ^ 14 ≤ float64Two.val ∧ float64Two.val ≤ 10 ^ 12) := by
    rw [val_float64Two]; right; norm_num
  have pos_two : 0 ≤ float64Two.val := by rw [val_float64Two]; norm_num
  have hy := hyp_spec (a := float64Two) (b := float64Two) trivial trivial pos_two pos_two mod_two mod_two m2
  obtain ⟨h2f, h2lo, h2hi, -, -⟩ := hy
  have Y : Real.sqrt (float64Two.val ^ 2 + float64Two.val ^ 2) ≤ 3 := by
    rw [val_float64Two, Real.sqrt_le_left (by norm_num)]; norm_num
  have h2_3 : h2.val ≤ 4 := by
    refine h2hi.trans ((mul_le_mul (show 1 + 100 * u ≤ 4 / 3 by linarith) Y (Real.sqrt_nonneg _)
      (by norm_num)).trans (by norm_num))
  have h2_0 : 0 ≤ h2.val := le_trans (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) h2lo
  obtain ⟨uf, ul, uu⟩ := up_spec M
  have up0 : 0 ≤ (up M).val := le_trans (by linarith) ul
  set r_hi := M.mul_rn h2 (up M) with hrhi
  have rhi : r_hi.IsFin ∧ r_hi.val ≤ 10 := by
    have p : h2.val * (up M).val ≤ 8 := (mul_le_mul h2_3 (show (up M).val ≤ 2 by linarith) up0
      (by norm_num)).trans (by norm_num)
    have p0 : 0 ≤ h2.val * (up M).val := mul_nonneg h2_0 up0
    obtain ⟨f, v⟩ := fmul M h2f uf (by rw [abs_of_nonneg p0]; exact le_big (by linarith))
    refine ⟨f, ?_⟩
    rw [hrhi, v]
    refine rn_le_of_le M ?_ (p.trans (by norm_num))
    exact_mod_cast (isFloat64_natCast (n := 10) (by norm_num)).1
  have last : Float64Val.lt r_hi (mesh.rk (mesh.nr - 1)) := by
    change Float64Val.lt r_hi (lit M 100)
    rw [lt_fin rhi.1 h100.1, h100.2]; linarith [rhi.2]
  have i_zero : ∀ (lo : ℕ) (i : ℕ), i ∈ Finset.Ico lo (searchsorted mesh.rk (mesh.nr + 1) r_hi) → i = 0 := by
    intro lo i hi
    have sub : (Finset.range (mesh.nr + 1)).filter (fun k => Float64Val.lt (mesh.rk k) r_hi) ⊆
        Finset.range 1 := by
      intro k hk
      rw [Finset.mem_filter, Finset.mem_range] at hk
      rw [Finset.mem_range]
      have k3 : k < 3 := hk.1
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
      · norm_num
      · have := hk.2
        rw [rk1, lt_fin h100.1 rhi.1, h100.2] at this
        linarith [rhi.2]
      · have h := hk.2
        change Float64Val.lt .posInf r_hi at h
        cases r_hi <;> exact h.elim
    have h := Finset.card_le_card sub
    rw [Finset.card_range] at h
    have := (Finset.mem_Ico.1 hi).2
    unfold searchsorted at this
    omega
  have outer : Float64Val.le (M.mul_rn (mesh.rk (0 + 1)) (up M))
      (M.mul_rn (lit M 200) (M.add_rn float64Two float64Two)) := by
    have l200 := exact_lit 200 (by exact_mod_cast isFloat64_natCast (n := 200) (by norm_num))
      (big 200 (by norm_num) (by norm_num))
    have a := add_pm M (a := float64Two) (b := float64Two) trivial trivial (by rw [val_float64Two]; norm_num)
      (by rw [val_float64Two]; exact le_big (by norm_num))
    rw [val_float64Two] at a
    have a2 : 2 ≤ (M.add_rn float64Two float64Two).val := le_trans (by linarith) a.2.1
    have a8 : (M.add_rn float64Two float64Two).val ≤ 8 := a.2.2.trans (by linarith)
    have o := mul_pm M h100.1 uf (big_lo (by
      rw [h100.2]; exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left (show 1 ≤ (up M).val by linarith)
        (by norm_num : (0 : ℝ) ≤ 100)))) (big_hi (by
      rw [h100.2]; exact (mul_le_mul_of_nonneg_left (show (up M).val ≤ 2 by linarith)
        (by norm_num : (0 : ℝ) ≤ 100)).trans (by norm_num)))
    have q := mul_pm M l200.1 a.1 (big_lo (by
      rw [l200.2]; exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left a2 (by norm_num : (0 : ℝ) ≤ 200))))
      (big_hi (by
      rw [l200.2]; exact (mul_le_mul_of_nonneg_left a8 (by norm_num : (0 : ℝ) ≤ 200)).trans (by norm_num)))
    change Float64Val.le (M.mul_rn (lit M 100) (up M)) _
    rw [le_fin o.1 q.1]
    have o_hi : (M.mul_rn (lit M 100) (up M)).val ≤ 200 := by
      refine o.2.2.trans ?_
      rw [h100.2]
      have : (up M).val ≤ 3 / 2 := by linarith
      nlinarith
    have q_lo : 200 ≤ (M.mul_rn (lit M 200) (M.add_rn float64Two float64Two)).val := by
      refine le_trans ?_ q.2.1
      rw [l200.2]
      nlinarith
    exact o_hi.trans q_lo
  have cells : ∀ i j : ℕ, i = 0 → j < 3 → ∃ rows, rows ∈ cell M mesh float64One float64Two float64One float64Two
      (lit M (3 / 2)) (fun _ _ => pure []) allRows i j := by
    intro i j hi hj
    unfold cell
    have no : ¬(i = 0 ∧ float64One.val = 0 ∧ float64One.val = 0) := by
      rw [val_float64One]; exact fun h => one_ne_zero h.2.1
    rw [if_neg no]
    refine Prog.exists_bind (Prog.exists_require ?_) fun _ _ => ?_
    · have sums : ∀ a b : Float64Val, a.IsFin → b.IsFin → 0 ≤ a.val + b.val → a.val + b.val ≤ 2 →
          (a.val + b.val ≤ 7 / 5 ∨ 8 / 5 ≤ a.val + b.val) →
          (Float64Val.lt (M.add_rn a b) (lit M (3 / 2)) ↔ a.val + b.val < 3 / 2) := by
        intro a b af bf s0 s2 gap
        have s := add_pm M af bf s0 (le_big (by linarith))
        rw [lt_fin s.1 h32.1, h32.2]
        rcases gap with g | g
        · have : (M.add_rn a b).val < 3 / 2 := by
            refine lt_of_le_of_lt (s.2.2.trans (mul_le_mul (show 1 + u ≤ 101 / 100 by linarith) g s0
              (by norm_num))) (by norm_num)
          exact ⟨fun _ => by linarith, fun _ => this⟩
        · have : 3 / 2 ≤ (M.add_rn a b).val := by
            refine le_trans ?_ (le_trans (mul_le_mul (show 99 / 100 ≤ 1 - u by linarith) g (by norm_num)
              (by linarith)) s.2.1)
            norm_num
          exact ⟨fun h => absurd h (not_lt.2 this), fun h => by linarith⟩
      have l87 := lit_pm M (x := 87 / 100) (big_lo (by norm_num)) (by norm_num)
      have c87 : 3 / 4 ≤ (lit M (87 / 100)).val := le_trans (by unfold u; norm_num) l87.2.1
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
      · have k : (data M mesh float64One float64Two float64One float64Two (lit M (3 / 2)) i 0).kind = 0 := by
          have : Float64Val.lt (M.add_rn (mesh.xk 0) (mesh.xk (0 + 1))) (lit M (3 / 2)) := by
            change Float64Val.lt (M.add_rn float64Zero (lit M (1 / 2))) _
            rw [sums float64Zero (lit M (1 / 2)) trivial h12.1 (by rw [val_float64Zero, h12.2]; norm_num)
              (by rw [val_float64Zero, h12.2]; norm_num) (by rw [val_float64Zero, h12.2]; norm_num),
              val_float64Zero, h12.2]
            norm_num
          unfold data; simp only [if_pos this]; rfl
        rw [if_pos k]
        change Float64Val.le (lit M (1 / 2)) _
        rw [le_fin h12.1 l87.1, h12.2]; linarith
      · have k : (data M mesh float64One float64Two float64One float64Two (lit M (3 / 2)) i 1).kind = 0 := by
          have : Float64Val.lt (M.add_rn (mesh.xk 1) (mesh.xk (1 + 1))) (lit M (3 / 2)) := by
            change Float64Val.lt (M.add_rn (lit M (1 / 2)) (lit M (3 / 4))) _
            rw [sums _ _ h12.1 h34.1 (by rw [h12.2, h34.2]; norm_num) (by rw [h12.2, h34.2]; norm_num)
              (by rw [h12.2, h34.2]; norm_num), h12.2, h34.2]
            norm_num
          unfold data; simp only [if_pos this]; rfl
        rw [if_pos k]
        change Float64Val.le (lit M (3 / 4)) _
        rw [le_fin h34.1 l87.1, h34.2]; exact c87
      · have k : (data M mesh float64One float64Two float64One float64Two (lit M (3 / 2)) i 2).kind ≠ 0 := by
          have : ¬ Float64Val.lt (M.add_rn (mesh.xk 2) (mesh.xk (2 + 1))) (lit M (3 / 2)) := by
            change ¬ Float64Val.lt (M.add_rn (lit M (3 / 4)) float64One) _
            rw [sums (lit M (3 / 4)) float64One h34.1 trivial (by rw [h34.2, val_float64One]; norm_num)
              (by rw [h34.2, val_float64One]; norm_num) (by rw [h34.2, val_float64One]; norm_num),
              h34.2, val_float64One]
            norm_num
          unfold data; simp only [if_neg this]; exact one_ne_zero
        rw [if_neg k]
        change Float64Val.le (lit M (1 / 2)) (lit M (3 / 4))
        rw [le_fin h12.1 h34.1, h12.2, h34.2]; norm_num
    · split_ifs
      · exact Prog.exists_pure _
      · exact Prog.exists_bind (Prog.exists_each fun _ => Prog.exists_pure _) fun _ _ => Prog.exists_pure _
  have run : ∃ out, out ∈ _root_.holds.covers.pieces M mesh float64One float64Two float64One float64Two
      (lit M (3 / 2)) (fun _ _ => pure []) allRows := by
    have each := Prog.exists_each (ι := {p // p ∈
        Finset.Ico (searchsorted mesh.rk (mesh.nr + 1) (M.mul_rn h1 (down M)) - 1)
          (searchsorted mesh.rk (mesh.nr + 1) r_hi) ×ˢ
        Finset.Ico (searchsorted mesh.xk (mesh.nx + 1) (M.mul_rn (M.div_rn float64One h3) (down M)) - 1)
          (min (searchsorted mesh.xk (mesh.nx + 1) (M.mul_rn (M.div_rn float64Two h4) (up M))) mesh.nx)})
      (f := fun p => cell M mesh float64One float64Two float64One float64Two (lit M (3 / 2)) (fun _ _ => pure [])
        allRows p.1.1 p.1.2)
      (fun p => by
        have h := Finset.mem_product.1 p.2
        exact cells _ _ (i_zero _ _ h.1) (lt_of_lt_of_le (Finset.mem_Ico.1 h.2).2 (min_le_right _ _)))
    obtain ⟨c, hc⟩ := each
    unfold _root_.holds.covers.pieces
    exact ⟨_, Prog.mem_bind.2 ⟨h1, m1, Prog.mem_bind.2 ⟨h2, m2, Prog.mem_bind.2 ⟨h3, m3,
      Prog.mem_bind.2 ⟨h4, m4, Prog.mem_bind.2 ⟨(), last, Prog.mem_bind.2 ⟨fun _ => (),
        fun i => Prog.mem_require.2 (by rw [i_zero _ _ i.2]; exact outer),
        Prog.mem_bind.2 ⟨c, hc, Prog.mem_pure.2 rfl⟩⟩⟩⟩⟩⟩⟩⟩
  obtain ⟨out, mem⟩ := run
  refine ⟨mesh, R, out, good, cov, mem, ?_⟩
  have Rp : Real.sqrt ((3 / 2 : ℝ) ^ 2 + (3 / 2) ^ 2) ≤ 9 / 4 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have Rp' : 2 ≤ Real.sqrt ((3 / 2 : ℝ) ^ 2 + (3 / 2) ^ 2) := Real.le_sqrt_of_sq_le (by norm_num)
  refine contract M good cov mem (i := 0) (j := 1) (show (0 : ℕ) < 2 by norm_num) (show (1 : ℕ) < 3 by norm_num)
    (by rw [val_float64One]; exact fun h => one_ne_zero h.2.1) (by rw [val_float64One]; norm_num)
    (by rw [val_float64Two]; norm_num) (by rw [val_float64One]; norm_num) (by rw [val_float64Two]; norm_num)
    ?_ (fun _ => ?_) ?_ ?_
  · have : R 0 = 0 := by simp [hR]
    rw [this]; exact Real.sqrt_nonneg _
  · have : R (0 + 1) = 100 := by simp [hR]
    rw [this]; linarith
  · rw [xk1, h12.2]; linarith
  · change _ ≤ (mesh.xk 2).val * _
    rw [xk2, h34.2]; linarith

end pieces

end holds.covers

#print axioms holds.covers.boundary_value.contract
#print axioms holds.covers.segment.contract
#print axioms holds.covers.ellipse_boundary.contract
#print axioms holds.covers.ellipse_fill.contract
#print axioms holds.covers.Disc.__init__.contract
#print axioms holds.covers.Disc.upper.contract
#print axioms holds.covers.Disc.ellipse.contract
#print axioms holds.covers.Disc.inv.contract
#print axioms holds.covers.Disc.sqrt.contract
#print axioms holds.covers.pieces.contract

namespace holds.covers

/-! ## The four operations of discs and `cos_sin` (lines 177-192, 209-211) -/

/-- What an operation of discs with no event hands on about an exact number `z`: the disc is made (`Made`, the
hypothesis of `upper`, `ellipse`, `inv`, `sqrt`), it encloses `z`, and it does so with reserve. -/
def Hands (out : Disc) (z : ℂ) : Prop := Made out ∧ MidRad.Encloses out z ∧ MidRad.Reserve out z

lemma encloses_of_reserve {d : Disc} {z : ℂ} (h : MidRad.Reserve d z) : MidRad.Encloses d z := by
  rw [Disc.reserve_iff] at h; rw [Disc.encloses_iff]
  refine ⟨h.1, fun f => ⟨(h.2 f).1, (h.2 f).2.trans ?_⟩⟩
  have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10) u_pos.le) (norm_nonneg d.1.val)
  linarith

/-- The radius that `__init__` makes is large enough for every `z` that is not farther from the centre `c` than
`r (1 + 30 u) + 24 u |c| + 2^-999`. -/
private lemma init_reserve (M : ArithModel) {c : ComplexF} {r : Float64Val} (r_nn : NonNegOrInf r) {d : Disc}
    (mem : (d, false) ∈ Disc.__init__ M c r) (z : ℂ)
    (h : d.2.IsFin → ‖z - ComplexF.val c‖ ≤ r.val * (1 + 30 * u) + 24 * u * ‖ComplexF.val c‖ + 2 ^ (-999 : ℤ)) :
    Hands d z := by
  have hu0 := u_pos
  have hu := u_small
  obtain ⟨d1, nn, fin, big, -, md⟩ := Disc.__init__.contract M r_nn mem
  have res : MidRad.Reserve d z := by
    rw [Disc.reserve_iff]
    refine ⟨nn, fun f => ⟨d1 ▸ (fin f).1, ?_⟩⟩
    have r0 := r_nn.2 (fin f).2.1
    obtain ⟨a, b⟩ := big f
    rw [d1]
    change ‖z - ComplexF.val c‖ ≤ d.2.val - 10 * u * ‖ComplexF.val c‖
    refine (h f).trans ?_
    set n := ‖ComplexF.val c‖ with hn
    have n0 : 0 ≤ n := norm_nonneg _
    have un : 0 ≤ u * n := mul_nonneg hu0.le n0
    have ur : 0 ≤ u * r.val := mul_nonneg hu0.le r0
    by_cases tiny : (2 : ℝ) ^ (-999 : ℤ) ≤ u * n + 2 * u * r.val
    · linarith
    · have t := lt_of_not_ge tiny
      have p0 : (0 : ℝ) < 2 ^ (-999 : ℤ) := zpow_pos two_pos _
      have un' : u * n < 2 ^ (-999 : ℤ) := by linarith
      have ur' : u * r.val < 2 ^ (-999 : ℤ) := by linarith
      have inv : ∀ x : ℝ, u * x < 2 ^ (-999 : ℤ) → x ≤ 2 ^ (-946 : ℤ) := by
        intro x hx
        have e : (2 : ℝ) ^ (-999 : ℤ) = u * 2 ^ (-946 : ℤ) := by
          rw [u_eq, ← zpow_add₀ two_ne_zero]; norm_num
        rw [e] at hx
        exact (lt_of_mul_lt_mul_left hx hu0.le).le
      have nb := inv n un'
      have rb := inv r.val ur'
      have s1 : r.val * (30 * u) ≤ r.val := mul_le_of_le_one_right r0 (by linarith)
      have s2 : 34 * u * n ≤ n := by
        have := mul_le_mul_of_nonneg_right (show 34 * u ≤ 1 by linarith) n0
        linarith
      have s3 : (2 : ℝ) ^ (-999 : ℤ) ≤ 2 ^ (-946 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
      have s4 : 4 * (2 : ℝ) ^ (-946 : ℤ) ≤ 2 ^ (-600 : ℤ) := by
        have e : (4 : ℝ) * 2 ^ (-946 : ℤ) = 2 ^ (-944 : ℤ) := by
          rw [show (-944 : ℤ) = 2 + -946 by norm_num, zpow_add₀ two_ne_zero]; norm_num
        rw [e]; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
      have s5 := floor_big
      linarith
  exact ⟨md, encloses_of_reserve res, res⟩

private lemma norm_le_parts {e t : ℂ} {k : ℝ} (k0 : 0 ≤ k) (h1 : |e.re| ≤ k * |t.re|) (h2 : |e.im| ≤ k * |t.im|) :
    ‖e‖ ≤ k * ‖t‖ := by
  have a := pow_le_pow_left₀ (abs_nonneg _) h1 2
  have b := pow_le_pow_left₀ (abs_nonneg _) h2 2
  rw [mul_pow, sq_abs, sq_abs] at a b
  have s : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg k0 (norm_nonneg _)) two_ne_zero).1 ?_
  rw [mul_pow, s, s]
  linarith

/-- A centre whose parts are rounded once from the parts of `t`. -/
private lemma centre_bounds {C t : ℂ} (h1 : |C.re - t.re| ≤ u * |t.re|) (h2 : |C.im - t.im| ≤ u * |t.im|) :
    ‖C - t‖ ≤ 2 * u * ‖C‖ ∧ ‖t‖ ≤ (1 + 2 * u) * ‖C‖ ∧ ‖C‖ ≤ (1 + u) * ‖t‖ := by
  have hu0 := u_pos
  have hu := u_small
  have h : ‖C - t‖ ≤ u * ‖t‖ := norm_le_parts hu0.le (by rwa [Complex.sub_re]) (by rwa [Complex.sub_im])
  have t0 := norm_nonneg t
  have C0 := norm_nonneg C
  have a : ‖t‖ ≤ ‖C‖ + ‖C - t‖ := by
    have := norm_le_norm_add_norm_sub' t C
    rwa [norm_sub_rev] at this
  have b : ‖C‖ ≤ ‖t‖ + ‖C - t‖ := norm_le_norm_add_norm_sub' C t
  have c : ‖t‖ ≤ (1 + 2 * u) * ‖C‖ := by
    have h3 : (1 - u) * ‖t‖ ≤ ‖C‖ := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1 + 2 * u by linarith)
    refine le_trans ?_ h4
    rw [← mul_assoc]
    refine le_mul_of_one_le_left t0 ?_
    have : 2 * u * u ≤ u := by
      have := mul_le_mul_of_nonneg_right (show 2 * u ≤ 1 by linarith) hu0.le
      linarith
    have e : (1 + 2 * u) * (1 - u) = 1 + u - 2 * u * u := by ring
    linarith
  refine ⟨?_, c, by linarith⟩
  refine h.trans ((mul_le_mul_of_nonneg_left c hu0.le).trans ?_)
  have e : u * ((1 + 2 * u) * ‖C‖) = (u * (1 + 2 * u)) * ‖C‖ := by ring
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ C0
  have : u * (2 * u) ≤ u * 1 := mul_le_mul_of_nonneg_left (by linarith) hu0.le
  linarith

private lemma add_part (M : ArithModel) {a b : Float64Val} (f : (M.add_rn a b).IsFin) :
    a.IsFin ∧ b.IsFin ∧ |(M.add_rn a b).val - (a.val + b.val)| ≤ u * |a.val + b.val| := by
  have ab := add_rn_isFin_args M f
  rw [add_rn_val M f]
  exact ⟨ab.1, ab.2, rn_add_err M (isFloat64Unbounded_val ab.1) (isFloat64Unbounded_val ab.2)⟩

private lemma sub_part (M : ArithModel) {a b : Float64Val} (f : (M.sub_rn a b).IsFin) :
    a.IsFin ∧ b.IsFin ∧ |(M.sub_rn a b).val - (a.val - b.val)| ≤ u * |a.val - b.val| := by
  have ab := sub_rn_isFin_args M f
  rw [sub_rn_val M f, sub_eq_add_neg]
  exact ⟨ab.1, ab.2, rn_add_err M (isFloat64Unbounded_val ab.1) (isFloat64Unbounded_neg (isFloat64Unbounded_val ab.2))⟩

private lemma rn_up (M : ArithModel) {a b : Float64Val} (f : (M.add_rn a b).IsFin) (a0 : 0 ≤ a.val)
    (b0 : 0 ≤ b.val) : (1 - u) * (a.val + b.val) ≤ (M.add_rn a b).val := by
  obtain ⟨-, -, h⟩ := add_part M f
  rw [abs_of_nonneg (add_nonneg a0 b0), abs_le] at h
  linarith [h.1]

/-- A finite sum of radii, times `1 + 30 u`, is not below the exact sum. -/
private lemma radius_sum (M : ArithModel) {a b : Float64Val} (f : (M.add_rn a b).IsFin) (a0 : 0 ≤ a.val)
    (b0 : 0 ≤ b.val) : a.val + b.val ≤ (M.add_rn a b).val * (1 + 30 * u) := by
  have hu0 := u_pos
  have hu := u_small
  have h := mul_le_mul_of_nonneg_right (rn_up M f a0 b0) (show 0 ≤ 1 + 30 * u by linarith)
  refine le_trans ?_ h
  have e : (1 - u) * (a.val + b.val) * (1 + 30 * u) = ((1 - u) * (1 + 30 * u)) * (a.val + b.val) := by ring
  rw [e]
  refine le_mul_of_one_le_left (add_nonneg a0 b0) ?_
  have : 30 * u * u ≤ 29 * u := mul_le_mul_of_nonneg_right (by linarith) hu0.le
  have e2 : (1 - u) * (1 + 30 * u) = 1 + 29 * u - 30 * u * u := by ring
  linarith

/-! ### `Disc.__add__`, `Disc.__sub__` -/

/-- Lines 178-179: two discs. -/
noncomputable def Disc.__add__ (M : ArithModel) (a b : Disc) : Prog (Disc × Bool) :=
  Disc.__init__ M (M.add_rn a.1.1 b.1.1, M.add_rn a.1.2 b.1.2) (M.add_rn a.2 b.2)

/-- Line 180: a disc and a real number. The imaginary part is added to 0, without error. -/
noncomputable def Disc.__add__.number (M : ArithModel) (a : Disc) (o : Float64Val) : Prog (Disc × Bool) :=
  Disc.__init__ M (M.add_rn a.1.1 o, a.1.2) a.2

/-- Lines 183-184: two discs. -/
noncomputable def Disc.__sub__ (M : ArithModel) (a b : Disc) : Prog (Disc × Bool) :=
  Disc.__init__ M (M.sub_rn a.1.1 b.1.1, M.sub_rn a.1.2 b.1.2) (M.add_rn a.2 b.2)

/-- Line 185: a disc and a real number. -/
noncomputable def Disc.__sub__.number (M : ArithModel) (a : Disc) (o : Float64Val) : Prog (Disc × Bool) :=
  Disc.__init__ M (M.sub_rn a.1.1 o, a.1.2) a.2

private lemma add_discs (M : ArithModel) {a b out : Disc} {x y : ℂ} (ea : MidRad.Encloses a x)
    (eb : MidRad.Encloses b y) (mem : (out, false) ∈ Disc.__add__ M a b) :
    Hands out (x + y) ∧ (out.2.IsFin → a.2.IsFin ∧ b.2.IsFin ∧ ∀ A B : ℝ, ‖ComplexF.val a.1‖ ≤ A →
      ‖ComplexF.val b.1‖ ≤ B → ‖ComplexF.val out.1‖ ≤ (1 + 20 * u) * (A + B)) := by
  have hu0 := u_pos
  have hu := u_small
  rw [Disc.encloses_iff] at ea eb
  have r_nn := nonNegOrInf_add_rn M ea.1 eb.1
  unfold Disc.__add__ at mem
  obtain ⟨d1, -, fin, -, -, -⟩ := Disc.__init__.contract M r_nn mem
  set C : ComplexF := (M.add_rn a.1.1 b.1.1, M.add_rn a.1.2 b.1.2) with hC
  have facts : out.2.IsFin → a.2.IsFin ∧ b.2.IsFin ∧ ‖x - ComplexF.val a.1‖ ≤ a.2.val ∧
      ‖y - ComplexF.val b.1‖ ≤ b.2.val ∧ (M.add_rn a.2 b.2).IsFin ∧
      ‖ComplexF.val C - (ComplexF.val a.1 + ComplexF.val b.1)‖ ≤ 2 * u * ‖ComplexF.val C‖ ∧
      ‖ComplexF.val C‖ ≤ (1 + u) * ‖ComplexF.val a.1 + ComplexF.val b.1‖ := by
    intro f
    obtain ⟨cf, rf, -⟩ := fin f
    have rs := add_rn_isFin_args M rf
    have p1 := add_part M cf.1
    have p2 := add_part M cf.2
    have cb := centre_bounds (C := ComplexF.val C) (t := ComplexF.val a.1 + ComplexF.val b.1) p1.2.2 p2.2.2
    exact ⟨rs.1, rs.2, (ea.2 rs.1).2, (eb.2 rs.2).2, rf, cb.1, cb.2.2⟩
  refine ⟨init_reserve M r_nn mem _ fun f => ?_, fun f => ?_⟩
  · obtain ⟨af, bf, xa, yb, rf, e, -⟩ := facts f
    have a0 := ea.1.2 af
    have b0 := eb.1.2 bf
    have rs := radius_sum M rf a0 b0
    have t : ‖x + y - ComplexF.val C‖ ≤ ‖x - ComplexF.val a.1‖ + ‖y - ComplexF.val b.1‖ +
        ‖ComplexF.val C - (ComplexF.val a.1 + ComplexF.val b.1)‖ := by
      rw [norm_sub_rev (ComplexF.val C)]
      refine le_trans (le_of_eq (congrArg _ ?_)) (norm_add₃_le)
      ring
    have n0 : 0 ≤ u * ‖ComplexF.val C‖ := mul_nonneg hu0.le (norm_nonneg _)
    have p0 : (0 : ℝ) ≤ 2 ^ (-999 : ℤ) := zpow_nonneg zero_le_two _
    linarith
  · obtain ⟨af, bf, -, -, -, -, up⟩ := facts f
    refine ⟨af, bf, fun A B hA hB => ?_⟩
    rw [d1]
    have h := (norm_add_le (ComplexF.val a.1) (ComplexF.val b.1)).trans (add_le_add hA hB)
    exact up.trans (mul_le_mul (by linarith) h (norm_nonneg _) (by linarith))

private lemma sub_discs (M : ArithModel) {a b out : Disc} {x y : ℂ} (ea : MidRad.Encloses a x)
    (eb : MidRad.Encloses b y) (mem : (out, false) ∈ Disc.__sub__ M a b) :
    Hands out (x - y) ∧ (out.2.IsFin → a.2.IsFin ∧ b.2.IsFin ∧ ∀ A B : ℝ, ‖ComplexF.val a.1‖ ≤ A →
      ‖ComplexF.val b.1‖ ≤ B → ‖ComplexF.val out.1‖ ≤ (1 + 20 * u) * (A + B)) := by
  have hu0 := u_pos
  have hu := u_small
  rw [Disc.encloses_iff] at ea eb
  have r_nn := nonNegOrInf_add_rn M ea.1 eb.1
  unfold Disc.__sub__ at mem
  obtain ⟨d1, -, fin, -, -, -⟩ := Disc.__init__.contract M r_nn mem
  set C : ComplexF := (M.sub_rn a.1.1 b.1.1, M.sub_rn a.1.2 b.1.2) with hC
  have facts : out.2.IsFin → a.2.IsFin ∧ b.2.IsFin ∧ ‖x - ComplexF.val a.1‖ ≤ a.2.val ∧
      ‖y - ComplexF.val b.1‖ ≤ b.2.val ∧ (M.add_rn a.2 b.2).IsFin ∧
      ‖ComplexF.val C - (ComplexF.val a.1 - ComplexF.val b.1)‖ ≤ 2 * u * ‖ComplexF.val C‖ ∧
      ‖ComplexF.val C‖ ≤ (1 + u) * ‖ComplexF.val a.1 - ComplexF.val b.1‖ := by
    intro f
    obtain ⟨cf, rf, -⟩ := fin f
    have rs := add_rn_isFin_args M rf
    have p1 := sub_part M cf.1
    have p2 := sub_part M cf.2
    have cb := centre_bounds (C := ComplexF.val C) (t := ComplexF.val a.1 - ComplexF.val b.1) p1.2.2 p2.2.2
    exact ⟨rs.1, rs.2, (ea.2 rs.1).2, (eb.2 rs.2).2, rf, cb.1, cb.2.2⟩
  refine ⟨init_reserve M r_nn mem _ fun f => ?_, fun f => ?_⟩
  · obtain ⟨af, bf, xa, yb, rf, e, -⟩ := facts f
    have a0 := ea.1.2 af
    have b0 := eb.1.2 bf
    have rs := radius_sum M rf a0 b0
    have t : ‖x - y - ComplexF.val C‖ ≤ ‖x - ComplexF.val a.1‖ + ‖y - ComplexF.val b.1‖ +
        ‖ComplexF.val C - (ComplexF.val a.1 - ComplexF.val b.1)‖ := by
      rw [norm_sub_rev (ComplexF.val C), ← norm_neg (y - ComplexF.val b.1)]
      refine le_trans (le_of_eq (congrArg _ ?_)) (norm_add₃_le)
      ring
    have n0 : 0 ≤ u * ‖ComplexF.val C‖ := mul_nonneg hu0.le (norm_nonneg _)
    have p0 : (0 : ℝ) ≤ 2 ^ (-999 : ℤ) := zpow_nonneg zero_le_two _
    linarith
  · obtain ⟨af, bf, -, -, -, -, up⟩ := facts f
    refine ⟨af, bf, fun A B hA hB => ?_⟩
    rw [d1]
    have h := (norm_sub_le (ComplexF.val a.1) (ComplexF.val b.1)).trans (add_le_add hA hB)
    exact up.trans (mul_le_mul (by linarith) h (norm_nonneg _) (by linarith))

/-- The common part of lines 180 and 185: the number `q` (`o` or `-o`) is added to the real part. -/
private lemma shift_disc (M : ArithModel) {a out : Disc} {x : ℂ} {q y : ℝ} {C : ComplexF}
    (ea : MidRad.Encloses a x) (near : |q - y| ≤ 10 * u * |q| + 2 ^ (-1000 : ℤ)) (res : q ≠ y → MidRad.Reserve a x)
    (mem : (out, false) ∈ Disc.__init__ M C a.2) (cre : out.2.IsFin → |C.1.val - (a.1.1.val + q)| ≤ u * |a.1.1.val + q|)
    (cim : C.2 = a.1.2) :
    Hands out (x + y) ∧ (out.2.IsFin → a.2.IsFin ∧ ∀ A : ℝ, ‖ComplexF.val a.1‖ ≤ A →
      ‖ComplexF.val out.1‖ ≤ (1 + 20 * u) * (A + |q|)) := by
  have hu0 := u_pos
  have hu := u_small
  rw [Disc.encloses_iff] at ea
  obtain ⟨d1, -, fin, -, -, -⟩ := Disc.__init__.contract M ea.1 mem
  have facts : out.2.IsFin → a.2.IsFin ∧ ‖x - ComplexF.val a.1‖ ≤ a.2.val ∧
      ‖ComplexF.val C - (ComplexF.val a.1 + q)‖ ≤ 2 * u * ‖ComplexF.val C‖ ∧
      ‖ComplexF.val a.1 + q‖ ≤ (1 + 2 * u) * ‖ComplexF.val C‖ ∧
      ‖ComplexF.val C‖ ≤ (1 + u) * ‖ComplexF.val a.1 + q‖ := by
    intro f
    obtain ⟨-, rf, -⟩ := fin f
    have cb := centre_bounds (C := ComplexF.val C) (t := ComplexF.val a.1 + q)
      (by simpa [ComplexF.val] using cre f) (by
        have : (ComplexF.val C).im - (ComplexF.val a.1 + q).im = 0 := by simp [ComplexF.val, cim]
        rw [this, abs_zero]; exact mul_nonneg hu0.le (abs_nonneg _))
    exact ⟨rf, (ea.2 rf).2, cb⟩
  refine ⟨init_reserve M ea.1 mem _ fun f => ?_, fun f => ?_⟩
  · obtain ⟨af, xa, e, big, -⟩ := facts f
    have a0 := ea.1.2 af
    set c := ComplexF.val a.1 with hc
    set D := ComplexF.val C with hD
    have n0 : 0 ≤ u * ‖D‖ := mul_nonneg hu0.le (norm_nonneg _)
    have ur : 0 ≤ a.2.val * (30 * u) := mul_nonneg a0 (by linarith)
    have t : ‖x + y - D‖ ≤ ‖x - c‖ + |q - y| + ‖D - (c + q)‖ := by
      have e1 : ‖((y : ℂ) - q)‖ = |q - y| := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      rw [← e1, norm_sub_rev D]
      refine le_trans (le_of_eq (congrArg _ ?_)) (norm_add₃_le)
      ring
    have p0 : (0 : ℝ) ≤ 2 ^ (-999 : ℤ) := zpow_nonneg zero_le_two _
    have p1 : (2 : ℝ) ^ (-1000 : ℤ) ≤ 2 ^ (-999 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
    by_cases h : q = y
    · have : |q - y| = 0 := by rw [h, sub_self, abs_zero]
      linarith
    · have rv := res h
      rw [Disc.reserve_iff] at rv
      have xr : ‖x - c‖ ≤ a.2.val - 10 * u * ‖c‖ := (rv.2 af).2
      have qn : |q| ≤ (1 + 2 * u) * ‖D‖ + ‖c‖ := by
        have : ‖(q : ℂ)‖ ≤ ‖c + q‖ + ‖c‖ := by
          have h1 := norm_sub_le (c + (q : ℂ)) c
          rwa [add_sub_cancel_left] at h1
        rw [Complex.norm_real, Real.norm_eq_abs] at this
        exact this.trans (add_le_add big le_rfl)
      have h2 := mul_le_mul_of_nonneg_left qn (show 0 ≤ 10 * u by linarith)
      have h3 : 10 * u * ((1 + 2 * u) * ‖D‖) ≤ 11 * u * ‖D‖ := by
        have h4 : 2 * u * u ≤ u / 10 := by
          have := mul_le_mul_of_nonneg_right (show 2 * u ≤ 1 / 10 by linarith) hu0.le
          linarith
        have h5 : 10 * u * (1 + 2 * u) ≤ 11 * u := by
          have e2 : 10 * u * (1 + 2 * u) = 10 * u + 10 * (2 * u * u) := by ring
          linarith
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right h5 (norm_nonneg _)
      linarith
  · obtain ⟨af, -, -, -, up⟩ := facts f
    refine ⟨af, fun A hA => ?_⟩
    rw [d1]
    have h := (norm_add_le (ComplexF.val a.1) (q : ℂ)).trans
      (add_le_add hA (le_of_eq (by rw [Complex.norm_real, Real.norm_eq_abs])))
    exact up.trans (mul_le_mul (by linarith) h (norm_nonneg _) (by linarith))

/-- **`Disc.__add__`** (lines 177-180), no event counted. First part: two discs. Second part: a disc and a real
number `o`, held for the exact number `y`; if `o` is not `y`, the disc must enclose `x` with reserve. `2^-1000` pays
a halving below the normal range. -/
theorem Disc.__add__.contract (M : ArithModel) {a : Disc} {x : ℂ} (ea : MidRad.Encloses a x) :
    (∀ (b out : Disc) (y : ℂ), MidRad.Encloses b y → (out, false) ∈ Disc.__add__ M a b →
      Hands out (x + y) ∧ (out.2.IsFin → a.2.IsFin ∧ b.2.IsFin ∧ ∀ A B : ℝ, ‖ComplexF.val a.1‖ ≤ A →
        ‖ComplexF.val b.1‖ ≤ B → ‖ComplexF.val out.1‖ ≤ (1 + 20 * u) * (A + B))) ∧
    (∀ (o : Float64Val) (out : Disc) (y : ℝ), (o.IsFin → |o.val - y| ≤ 10 * u * |o.val| + 2 ^ (-1000 : ℤ)) →
      (o.IsFin → o.val ≠ y → MidRad.Reserve a x) → (out, false) ∈ Disc.__add__.number M a o →
      Hands out (x + y) ∧ (out.2.IsFin → a.2.IsFin ∧ o.IsFin ∧ ∀ A : ℝ, ‖ComplexF.val a.1‖ ≤ A →
        ‖ComplexF.val out.1‖ ≤ (1 + 20 * u) * (A + |o.val|))) := by
  refine ⟨fun b out y eb mem => add_discs M ea eb mem, fun o out y near res mem => ?_⟩
  unfold Disc.__add__.number at mem
  have nn : NonNegOrInf a.2 := ((Disc.encloses_iff a x).1 ea).1
  have of : out.2.IsFin → o.IsFin := by
    intro f
    obtain ⟨cf, -, -⟩ := (Disc.__init__.contract M nn mem).2.2.1 f
    exact (add_rn_isFin_args M cf.1).2
  by_cases o_fin : o.IsFin
  · obtain ⟨h, b⟩ := shift_disc M (q := o.val) (y := y) ea (near o_fin) (res o_fin) mem (fun f => by
      obtain ⟨cf, -, -⟩ := (Disc.__init__.contract M nn mem).2.2.1 f
      exact (add_part M cf.1).2.2) rfl
    exact ⟨h, fun f => ⟨(b f).1, o_fin, (b f).2⟩⟩
  · have no : ¬out.2.IsFin := fun f => o_fin (of f)
    obtain ⟨-, dn, -, -, -, md⟩ := Disc.__init__.contract M nn mem
    have r : MidRad.Reserve out (x + y) := by
      rw [Disc.reserve_iff]; exact ⟨dn, fun f => (no f).elim⟩
    exact ⟨⟨md, encloses_of_reserve r, r⟩, fun f => (no f).elim⟩

/-- **`Disc.__sub__`** (lines 182-185), no event counted. As `Disc.__add__`, with `x - y`. -/
theorem Disc.__sub__.contract (M : ArithModel) {a : Disc} {x : ℂ} (ea : MidRad.Encloses a x) :
    (∀ (b out : Disc) (y : ℂ), MidRad.Encloses b y → (out, false) ∈ Disc.__sub__ M a b →
      Hands out (x - y) ∧ (out.2.IsFin → a.2.IsFin ∧ b.2.IsFin ∧ ∀ A B : ℝ, ‖ComplexF.val a.1‖ ≤ A →
        ‖ComplexF.val b.1‖ ≤ B → ‖ComplexF.val out.1‖ ≤ (1 + 20 * u) * (A + B))) ∧
    (∀ (o : Float64Val) (out : Disc) (y : ℝ), (o.IsFin → |o.val - y| ≤ 10 * u * |o.val| + 2 ^ (-1000 : ℤ)) →
      (o.IsFin → o.val ≠ y → MidRad.Reserve a x) → (out, false) ∈ Disc.__sub__.number M a o →
      Hands out (x - y) ∧ (out.2.IsFin → a.2.IsFin ∧ o.IsFin ∧ ∀ A : ℝ, ‖ComplexF.val a.1‖ ≤ A →
        ‖ComplexF.val out.1‖ ≤ (1 + 20 * u) * (A + |o.val|))) := by
  refine ⟨fun b out y eb mem => sub_discs M ea eb mem, fun o out y near res mem => ?_⟩
  unfold Disc.__sub__.number at mem
  have nn : NonNegOrInf a.2 := ((Disc.encloses_iff a x).1 ea).1
  have of : out.2.IsFin → o.IsFin := by
    intro f
    obtain ⟨cf, -, -⟩ := (Disc.__init__.contract M nn mem).2.2.1 f
    exact (sub_rn_isFin_args M cf.1).2
  have cast : (x - (y : ℂ)) = x + ((-y : ℝ) : ℂ) := by push_cast; ring
  rw [cast]
  by_cases o_fin : o.IsFin
  · have near' : |(-o.val) - (-y)| ≤ 10 * u * |(-o.val)| + 2 ^ (-1000 : ℤ) := by
      rw [neg_sub_neg, abs_sub_comm, abs_neg]; exact near o_fin
    obtain ⟨h, b⟩ := shift_disc M (q := -o.val) (y := -y) ea near'
      (fun ne => res o_fin fun e => ne (by rw [e])) mem (fun f => by
        obtain ⟨cf, -, -⟩ := (Disc.__init__.contract M nn mem).2.2.1 f
        have := (sub_part M cf.1).2.2
        rwa [← sub_eq_add_neg]) rfl
    exact ⟨h, fun f => ⟨(b f).1, o_fin, fun A hA => by simpa using (b f).2 A hA⟩⟩
  · have no : ¬out.2.IsFin := fun f => o_fin (of f)
    obtain ⟨-, dn, -, -, -, md⟩ := Disc.__init__.contract M nn mem
    have r : MidRad.Reserve out (x + ((-y : ℝ) : ℂ)) := by
      rw [Disc.reserve_iff]; exact ⟨dn, fun f => (no f).elim⟩
    exact ⟨⟨md, encloses_of_reserve r, r⟩, fun f => (no f).elim⟩

/-! ### `Disc.__mul__` -/

/-- PyTorch's product of two complex numbers, as `covers.md` assumes it (L1): a finite result of finite factors, whose
exact product is 0 or not below `2^-1000`, has a relative error `16 u`. -/
def torch.cmul (a b : ComplexF) : Prog ComplexF := Prog.any fun w =>
  ComplexF.IsFin a → ComplexF.IsFin b → ComplexF.IsFin w →
    (ComplexF.val a * ComplexF.val b = 0 ∨ (2 : ℝ) ^ (-1000 : ℤ) ≤ ‖ComplexF.val a * ComplexF.val b‖) →
    ‖ComplexF.val w - ComplexF.val a * ComplexF.val b‖ ≤ 16 * u * ‖ComplexF.val a * ComplexF.val b‖

/-- PyTorch's product of a complex and a real number (L1): the same with `3 u`. -/
def torch.cmul_real (a : ComplexF) (o : Float64Val) : Prog ComplexF := Prog.any fun w =>
  ComplexF.IsFin a → o.IsFin → ComplexF.IsFin w →
    (ComplexF.val a * (o.val : ℂ) = 0 ∨ (2 : ℝ) ^ (-1000 : ℤ) ≤ ‖ComplexF.val a * (o.val : ℂ)‖) →
    ‖ComplexF.val w - ComplexF.val a * (o.val : ℂ)‖ ≤ 3 * u * ‖ComplexF.val a * (o.val : ℂ)‖

/-- The radius that line 190 passes to the new disc; `s1`, `s2` are the held moduli of the two centres. -/
noncomputable def Disc.__mul__.radius (M : ArithModel) (ra rb s1 s2 : Float64Val) : Float64Val :=
  M.mul_rn (M.add_rn (M.add_rn (M.mul_rn s1 rb) (M.mul_rn s2 ra)) (M.mul_rn ra rb))
    (M.add_rn float64One (lit M (1 / 10 ^ 14)))

/-- Lines 188-190: two discs. -/
noncomputable def Disc.__mul__ (M : ArithModel) (a b : Disc) : Prog (Disc × Bool) := do
  let w ← torch.cmul a.1 b.1
  let s1 ← torch.cabs a.1
  let s2 ← torch.cabs b.1
  Disc.__init__ M w (Disc.__mul__.radius M a.2 b.2 s1 s2)

/-- Lines 191-192: a disc and a real number. -/
noncomputable def Disc.__mul__.number (M : ArithModel) (a : Disc) (o : Float64Val) : Prog (Disc × Bool) := do
  let w ← torch.cmul_real a.1 o
  let p ← Disc.__init__ M w (M.mul_rn (M.mul_rn a.2 o.abs) (M.add_rn float64One (lit M (1 / 10 ^ 14))))
  pure (p.1, disc_event o.abs || p.2)

/-- `1 + 1e-14` as held. -/
private lemma k14 (M : ArithModel) : (M.add_rn float64One (lit M (1 / 10 ^ 14))).IsFin ∧
    1 + 80 * u ≤ (M.add_rn float64One (lit M (1 / 10 ^ 14))).val := by
  have hu0 := u_pos
  have hu := u_small
  obtain ⟨kf, k_lo, k_hi⟩ := c14 M
  set k0 := lit M (1 / 10 ^ 14 : ℝ) with hk0
  have k00 : 0 ≤ k0.val := le_trans (mul_nonneg (by linarith) (by norm_num)) k_lo
  have one : float64One.IsFin := trivial
  obtain ⟨f, a, -⟩ := add_pm M one kf (by rw [val_float64One]; linarith)
    (by rw [val_float64One]; exact le_big (by linarith))
  rw [val_float64One] at a
  refine ⟨f, le_trans ?_ a⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (show 1 + (1 - u) * (1 / 10 ^ 14) ≤ 1 + k0.val by linarith)
    (show (0 : ℝ) ≤ 1 - u by linarith))
  unfold u; norm_num

/-- A rounding of a number that is 0 or normal loses at most the factor `1 - u`. -/
private lemma rn_lo (M : ArithModel) {x : ℝ} (h : x = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ x) : (1 - u) * x ≤ M.rn x := by
  rcases h with h | h
  · rw [h, rn_zero, mul_zero]
  · exact rn_ge_of_normal M h

private lemma mul_lo (M : ArithModel) {a b : Float64Val} (f : (M.mul_rn a b).IsFin)
    (h : a.val * b.val = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ a.val * b.val) :
    a.IsFin ∧ b.IsFin ∧ (1 - u) * (a.val * b.val) ≤ (M.mul_rn a b).val := by
  have ab := mul_rn_isFin_args M f
  rw [mul_rn_val M f]
  exact ⟨ab.1, ab.2, rn_lo M h⟩

/-- The sizes of the radius and of the held modulus of a made disc with finite radius. -/
private lemma made_sizes {d : Disc} (made : Made d) (fin : d.2.IsFin) {s : Float64Val} (hs : s ∈ torch.cabs d.1)
    (sf : s.IsFin) :
    (2 : ℝ) ^ (-466 : ℤ) ≤ d.2.val ∧ (s.val = 0 ∨ (2 : ℝ) ^ (-302 : ℤ) ≤ s.val) ∧
      (ComplexF.val d.1 = 0 ∨ (2 : ℝ) ^ (-301 : ℤ) ≤ ‖ComplexF.val d.1‖) ∧
      (1 - 51 / 10 * u) * ‖ComplexF.val d.1‖ ≤ s.val := by
  have hu0 := u_pos
  have hu := u_small
  obtain ⟨-, rlo, low⟩ := made fin
  obtain ⟨s_lo, s_hi⟩ := made_modulus made fin hs sf
  have half : (2 : ℝ) ^ (-301 : ℤ) = 2 ^ (-300 : ℤ) * (1 / 2) := by
    rw [show (-301 : ℤ) = -300 + -1 by norm_num, zpow_add₀ two_ne_zero, zpow_neg_one]; norm_num
  have size : ComplexF.val d.1 = 0 ∨ (2 : ℝ) ^ (-301 : ℤ) ≤ ‖ComplexF.val d.1‖ := by
    rcases low with h | h
    · exact Or.inl h
    refine Or.inr (le_trans ?_ h)
    rw [half]
    exact mul_le_mul_of_nonneg_left (by unfold u; norm_num) (zpow_nonneg zero_le_two _)
  refine ⟨floor466.trans rlo, ?_, size, s_lo⟩
  rcases size with h | h
  · rw [h, norm_zero, mul_zero] at s_lo s_hi
    exact Or.inl (le_antisymm s_hi s_lo)
  refine Or.inr (le_trans ?_ s_lo)
  have e : (2 : ℝ) ^ (-302 : ℤ) = 1 / 2 * 2 ^ (-301 : ℤ) := by
    rw [show (-302 : ℤ) = -1 + -301 by norm_num, zpow_add₀ two_ne_zero, zpow_neg_one]; norm_num
  rw [e]
  exact mul_le_mul (by linarith) h (zpow_nonneg zero_le_two _) (by linarith)

private lemma zero_or_ge {x y : ℝ} {e1 e2 : ℤ} (hx : x = 0 ∨ (2 : ℝ) ^ e1 ≤ x) (hy : y = 0 ∨ (2 : ℝ) ^ e2 ≤ y)
    {e : ℤ} (he : e ≤ e1 + e2) : x * y = 0 ∨ (2 : ℝ) ^ e ≤ x * y := by
  rcases hx with h | h
  · exact Or.inl (by rw [h, zero_mul])
  rcases hy with h' | h'
  · exact Or.inl (by rw [h', mul_zero])
  refine Or.inr ((zpow_le_zpow_right₀ one_le_two he).trans ?_)
  rw [zpow_add₀ two_ne_zero]
  exact mul_le_mul h h' (zpow_nonneg zero_le_two _) (le_trans (zpow_nonneg zero_le_two _) h)

private lemma mul_radius (M : ArithModel) {ra rb s1 s2 : Float64Val} {n1 n2 : ℝ}
    (f : (Disc.__mul__.radius M ra rb s1 s2).IsFin)
    (ra_big : ra.IsFin → (2 : ℝ) ^ (-466 : ℤ) ≤ ra.val) (rb_big : rb.IsFin → (2 : ℝ) ^ (-466 : ℤ) ≤ rb.val)
    (s1_size : s1.IsFin → ra.IsFin → (s1.val = 0 ∨ (2 : ℝ) ^ (-302 : ℤ) ≤ s1.val) ∧ (1 - 51 / 10 * u) * n1 ≤ s1.val)
    (s2_size : s2.IsFin → rb.IsFin → (s2.val = 0 ∨ (2 : ℝ) ^ (-302 : ℤ) ≤ s2.val) ∧ (1 - 51 / 10 * u) * n2 ≤ s2.val)
    (n10 : 0 ≤ n1) (n20 : 0 ≤ n2) :
    ra.IsFin ∧ rb.IsFin ∧ s1.IsFin ∧ s2.IsFin ∧
      n1 * rb.val + n2 * ra.val + ra.val * rb.val ≤ (Disc.__mul__.radius M ra rb s1 s2).val := by
  have hu0 := u_pos
  have hu := u_small
  unfold Disc.__mul__.radius at f ⊢
  obtain ⟨kf, k_lo⟩ := k14 M
  set k := M.add_rn float64One (lit M (1 / 10 ^ 14)) with hk
  set p1 := M.mul_rn s1 rb with hp1
  set p2 := M.mul_rn s2 ra with hp2
  set p3 := M.mul_rn ra rb with hp3
  set q := M.add_rn p1 p2 with hq
  set S := M.add_rn q p3 with hS
  have Sf := (mul_rn_isFin_args M f).1
  have qp := add_rn_isFin_args M Sf
  have pp := add_rn_isFin_args M qp.1
  have a1 := mul_rn_isFin_args M pp.1
  have a2 := mul_rn_isFin_args M pp.2
  have a3 := mul_rn_isFin_args M qp.2
  have rbf := a1.2
  have raf := a2.2
  have rab := ra_big raf
  have rbb := rb_big rbf
  obtain ⟨z1, l1⟩ := s1_size a1.1 raf
  obtain ⟨z2, l2⟩ := s2_size a2.1 rbf
  have c1 : 0 ≤ 1 - 51 / 10 * u := by linarith
  have c2 : (0 : ℝ) ≤ 1 - u := by linarith
  have s10 : 0 ≤ s1.val := le_trans (mul_nonneg c1 n10) l1
  have s20 : 0 ≤ s2.val := le_trans (mul_nonneg c1 n20) l2
  have ra0 : 0 ≤ ra.val := le_trans (zpow_nonneg zero_le_two _) rab
  have rb0 : 0 ≤ rb.val := le_trans (zpow_nonneg zero_le_two _) rbb
  have v1 := (mul_lo M pp.1 (zero_or_ge z1 (Or.inr rbb) (by norm_num))).2.2
  have v2 := (mul_lo M pp.2 (zero_or_ge z2 (Or.inr rab) (by norm_num))).2.2
  have p3big : (2 : ℝ) ^ (-932 : ℤ) ≤ ra.val * rb.val := by
    have := mul_le_mul rab rbb (zpow_nonneg zero_le_two _) ra0
    rwa [← zpow_add₀ two_ne_zero, show (-466 : ℤ) + -466 = -932 by norm_num] at this
  have v3 := (mul_lo M qp.2 (Or.inr ((zpow_le_zpow_right₀ one_le_two (by norm_num)).trans p3big))).2.2
  rw [← hp1] at v1
  rw [← hp2] at v2
  rw [← hp3] at v3
  have p10 : 0 ≤ p1.val := le_trans (mul_nonneg c2 (mul_nonneg s10 rb0)) v1
  have p20 : 0 ≤ p2.val := le_trans (mul_nonneg c2 (mul_nonneg s20 ra0)) v2
  have p30 : 0 ≤ p3.val := le_trans (mul_nonneg c2 (mul_nonneg ra0 rb0)) v3
  have vq := rn_up M qp.1 p10 p20
  rw [← hq] at vq
  have q0 : 0 ≤ q.val := le_trans (mul_nonneg c2 (add_nonneg p10 p20)) vq
  have vS := rn_up M Sf q0 p30
  rw [← hS] at vS
  set E := s1.val * rb.val + s2.val * ra.val + ra.val * rb.val with hE
  have E3 : ra.val * rb.val ≤ E := by
    rw [hE]
    exact le_add_of_nonneg_left (add_nonneg (mul_nonneg s10 rb0) (mul_nonneg s20 ra0))
  have E0 : 0 ≤ E := le_trans (mul_nonneg ra0 rb0) E3
  have S_lo : (1 - u) ^ 3 * E ≤ S.val := by
    have h1 : (1 - u) * (s1.val * rb.val + s2.val * ra.val) * (1 - u) ≤ q.val := by
      refine le_trans ?_ vq
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) c2
    have h2 : (1 - u) ^ 2 * E ≤ q.val + p3.val := by
      have h3 : (1 - u) ^ 2 * (ra.val * rb.val) ≤ p3.val := by
        refine le_trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg ra0 rb0)) v3
        rw [sq]; exact mul_le_of_le_one_left c2 (by linarith)
      have e : (1 - u) ^ 2 * E = (1 - u) * (s1.val * rb.val + s2.val * ra.val) * (1 - u)
          + (1 - u) ^ 2 * (ra.val * rb.val) := by rw [hE]; ring
      rw [e]; exact add_le_add h1 h3
    have h4 := (mul_le_mul_of_nonneg_left h2 c2).trans vS
    refine le_trans (le_of_eq ?_) h4
    ring
  have S0 : 0 ≤ S.val := le_trans (mul_nonneg (pow_nonneg c2 _) E0) S_lo
  have k1 : 1 ≤ k.val := le_trans (by linarith) k_lo
  have Sk : (2 : ℝ) ^ (-1022 : ℤ) ≤ S.val * k.val := by
    refine le_trans ?_ (le_mul_of_one_le_right S0 k1)
    refine le_trans ?_ S_lo
    have h1 : (1 : ℝ) / 2 ≤ (1 - u) ^ 3 := by unfold u; norm_num
    have h2 := mul_le_mul h1 (p3big.trans E3) (zpow_nonneg zero_le_two _) (pow_nonneg c2 _)
    refine le_trans ?_ h2
    have e : (1 : ℝ) / 2 * 2 ^ (-932 : ℤ) = 2 ^ (-933 : ℤ) := by
      rw [show (-933 : ℤ) = -1 + -932 by norm_num, zpow_add₀ two_ne_zero, zpow_neg_one]; norm_num
    rw [e]; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
  have vR := (mul_lo M f (Or.inr Sk)).2.2
  refine ⟨raf, rbf, a1.1, a2.1, le_trans ?_ vR⟩
  have E_lo : (1 - 51 / 10 * u) * (n1 * rb.val + n2 * ra.val + ra.val * rb.val) ≤ E := by
    have h1 := mul_le_mul_of_nonneg_right l1 rb0
    have h2 := mul_le_mul_of_nonneg_right l2 ra0
    have h3 : (1 - 51 / 10 * u) * (ra.val * rb.val) ≤ ra.val * rb.val :=
      mul_le_of_le_one_left (mul_nonneg ra0 rb0) (by linarith)
    have e : (1 - 51 / 10 * u) * (n1 * rb.val + n2 * ra.val + ra.val * rb.val)
        = (1 - 51 / 10 * u) * n1 * rb.val + (1 - 51 / 10 * u) * n2 * ra.val
          + (1 - 51 / 10 * u) * (ra.val * rb.val) := by ring
    rw [e, hE]; exact add_le_add (add_le_add h1 h2) h3
  set F := n1 * rb.val + n2 * ra.val + ra.val * rb.val with hF
  have F0 : 0 ≤ F := add_nonneg (add_nonneg (mul_nonneg n10 rb0) (mul_nonneg n20 ra0)) (mul_nonneg ra0 rb0)
  have h5 : (1 - u) ^ 3 * ((1 - 51 / 10 * u) * F) ≤ S.val :=
    (mul_le_mul_of_nonneg_left E_lo (pow_nonneg c2 _)).trans S_lo
  have h6 := mul_le_mul h5 k_lo (by linarith) S0
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h6 c2)
  have e : (1 - u) * ((1 - u) ^ 3 * ((1 - 51 / 10 * u) * F) * (1 + 80 * u))
      = ((1 - u) ^ 4 * (1 - 51 / 10 * u) * (1 + 80 * u)) * F := by ring
  rw [e]
  refine le_mul_of_one_le_left F0 ?_
  unfold u; norm_num

private lemma mul_discs (M : ArithModel) {a b out : Disc} {x y : ℂ} (ma : Made a) (mb : Made b)
    (ea : MidRad.Encloses a x) (eb : MidRad.Encloses b y) (mem : (out, false) ∈ Disc.__mul__ M a b) :
    Hands out (x * y) ∧ (out.2.IsFin → a.2.IsFin ∧ b.2.IsFin ∧ ∀ A B : ℝ, ‖ComplexF.val a.1‖ ≤ A →
      ‖ComplexF.val b.1‖ ≤ B → ‖ComplexF.val out.1‖ ≤ (1 + 20 * u) * (A * B)) := by
  have hu0 := u_pos
  have hu := u_small
  rw [Disc.encloses_iff] at ea eb
  unfold Disc.__mul__ at mem
  obtain ⟨w, hw, e1⟩ := Prog.mem_bind.1 mem
  obtain ⟨s1, h1, e2⟩ := Prog.mem_bind.1 e1
  obtain ⟨s2, h2, mem⟩ := Prog.mem_bind.1 e2
  have r_nn : NonNegOrInf (Disc.__mul__.radius M a.2 b.2 s1 s2) := by
    obtain ⟨kf, k_lo⟩ := k14 M
    have knn := nonNegOrInf_of_fin kf (le_trans (by linarith) k_lo)
    exact nonNegOrInf_mul_rn M (nonNegOrInf_add_rn M (nonNegOrInf_add_rn M (nonNegOrInf_mul_rn M h1.1 eb.1)
      (nonNegOrInf_mul_rn M h2.1 ea.1)) (nonNegOrInf_mul_rn M ea.1 eb.1)) knn
  obtain ⟨d1, -, fin, -, -, -⟩ := Disc.__init__.contract M r_nn mem
  set c1 := ComplexF.val a.1 with hc1
  set c2 := ComplexF.val b.1 with hc2
  have facts : out.2.IsFin → a.2.IsFin ∧ b.2.IsFin ∧ ‖x - c1‖ ≤ a.2.val ∧ ‖y - c2‖ ≤ b.2.val ∧
      ‖c1‖ * b.2.val + ‖c2‖ * a.2.val + a.2.val * b.2.val ≤ (Disc.__mul__.radius M a.2 b.2 s1 s2).val ∧
      ‖ComplexF.val w - c1 * c2‖ ≤ 16 * u * ‖c1 * c2‖ := by
    intro f
    obtain ⟨wf, rf, -⟩ := fin f
    obtain ⟨raf, rbf, s1f, s2f, big⟩ := mul_radius M (n1 := ‖c1‖) (n2 := ‖c2‖) rf
      (fun g => floor466.trans (ma g).2.1) (fun g => floor466.trans (mb g).2.1)
      (fun sf g => ⟨(made_sizes ma g h1 sf).2.1, (made_sizes ma g h1 sf).2.2.2⟩)
      (fun sf g => ⟨(made_sizes mb g h2 sf).2.1, (made_sizes mb g h2 sf).2.2.2⟩) (norm_nonneg _) (norm_nonneg _)
    have z1 := (made_sizes ma raf h1 s1f).2.2.1
    have z2 := (made_sizes mb rbf h2 s2f).2.2.1
    rw [← hc1] at z1
    rw [← hc2] at z2
    have cf1 := (h1.2.2 s1f).1
    have cf2 := (h2.2.2 s2f).1
    have size : c1 * c2 = 0 ∨ (2 : ℝ) ^ (-1000 : ℤ) ≤ ‖c1 * c2‖ := by
      rcases z1 with h | h
      · exact Or.inl (by rw [h, zero_mul])
      rcases z2 with h' | h'
      · exact Or.inl (by rw [h', mul_zero])
      refine Or.inr ?_
      rw [norm_mul]
      have := mul_le_mul h h' (zpow_nonneg zero_le_two _) (norm_nonneg _)
      rw [← zpow_add₀ two_ne_zero] at this
      exact (zpow_le_zpow_right₀ one_le_two (by norm_num)).trans this
    exact ⟨raf, rbf, (ea.2 raf).2, (eb.2 rbf).2, big, hw cf1 cf2 wf size⟩
  have up : out.2.IsFin → ‖ComplexF.val w‖ ≤ (1 + 16 * u) * (‖c1‖ * ‖c2‖) ∧
      ‖ComplexF.val w - c1 * c2‖ ≤ 17 * u * ‖ComplexF.val w‖ := by
    intro f
    obtain ⟨-, -, -, -, -, e⟩ := facts f
    have h3 := norm_le_norm_add_norm_sub' (ComplexF.val w) (c1 * c2)
    have h4 := norm_le_norm_add_norm_sub' (c1 * c2) (ComplexF.val w)
    rw [norm_sub_rev] at h4
    have m0 := norm_nonneg (c1 * c2)
    have w0 := norm_nonneg (ComplexF.val w)
    constructor
    · rw [← norm_mul]; linarith
    have h5 : (1 - 16 * u) * ‖c1 * c2‖ ≤ ‖ComplexF.val w‖ := by linarith
    have h6 : 16 * u * ‖c1 * c2‖ ≤ 17 * u * ‖ComplexF.val w‖ := by
      have h7 : 16 / 17 * ‖c1 * c2‖ ≤ ‖ComplexF.val w‖ := by
        refine le_trans (mul_le_mul_of_nonneg_right ?_ m0) h5
        unfold u; norm_num
      have h8 := mul_le_mul_of_nonneg_left h7 (show 0 ≤ 17 * u by linarith)
      linarith
    linarith
  refine ⟨init_reserve M r_nn mem _ fun f => ?_, fun f => ?_⟩
  · obtain ⟨af, bf, xa, yb, big, -⟩ := facts f
    have a0 := ea.1.2 af
    have b0 := eb.1.2 bf
    have e := (up f).2
    set r := Disc.__mul__.radius M a.2 b.2 s1 s2 with hr
    have P0 : 0 ≤ ‖c1‖ * b.2.val + ‖c2‖ * a.2.val + a.2.val * b.2.val :=
      add_nonneg (add_nonneg (mul_nonneg (norm_nonneg _) b0) (mul_nonneg (norm_nonneg _) a0)) (mul_nonneg a0 b0)
    have ur : 0 ≤ r.val * (30 * u) := mul_nonneg (P0.trans big) (by linarith)
    have prod : ‖x * y - c1 * c2‖ ≤ ‖c1‖ * b.2.val + ‖c2‖ * a.2.val + a.2.val * b.2.val := by
      have id : x * y - c1 * c2 = c1 * (y - c2) + c2 * (x - c1) + (x - c1) * (y - c2) := by ring
      rw [id]
      refine norm_add₃_le.trans ?_
      rw [norm_mul, norm_mul, norm_mul]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left yb (norm_nonneg _))
        (mul_le_mul_of_nonneg_left xa (norm_nonneg _))) (mul_le_mul xa yb (norm_nonneg _) a0)
    have t : ‖x * y - ComplexF.val w‖ ≤ ‖x * y - c1 * c2‖ + ‖ComplexF.val w - c1 * c2‖ := by
      have h := norm_sub_le_norm_sub_add_norm_sub (x * y) (c1 * c2) (ComplexF.val w)
      rwa [norm_sub_rev (c1 * c2)] at h
    have n0 : 0 ≤ u * ‖ComplexF.val w‖ := mul_nonneg hu0.le (norm_nonneg _)
    have p0 : (0 : ℝ) ≤ 2 ^ (-999 : ℤ) := zpow_nonneg zero_le_two _
    linarith
  · obtain ⟨af, bf, -, -, -, -⟩ := facts f
    refine ⟨af, bf, fun A B hA hB => ?_⟩
    rw [d1]
    refine (up f).1.trans (mul_le_mul (by linarith) ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by linarith))
    exact mul_le_mul hA hB (norm_nonneg _) (le_trans (norm_nonneg _) hA)

private lemma mul_number (M : ArithModel) {a out : Disc} {x : ℂ} {o : Float64Val} {y : ℝ} (ma : Made a)
    (ea : MidRad.Encloses a x)
    (near : o.IsFin → |o.val - y| ≤ 20 * u * |y| ∨ (o.val = 0 ∧ ‖x‖ * |y| ≤ 2 ^ (-999 : ℤ)))
    (mem : (out, false) ∈ Disc.__mul__.number M a o) :
    Hands out (x * y) ∧ (out.2.IsFin → a.2.IsFin ∧ o.IsFin ∧ ∀ A : ℝ, ‖ComplexF.val a.1‖ ≤ A →
      ‖ComplexF.val out.1‖ ≤ (1 + 20 * u) * (A * |o.val|)) := by
  have hu0 := u_pos
  have hu := u_small
  rw [Disc.encloses_iff] at ea
  unfold Disc.__mul__.number at mem
  obtain ⟨w, hw, e1⟩ := Prog.mem_bind.1 mem
  obtain ⟨p, hp, e2⟩ := Prog.mem_bind.1 e1
  obtain ⟨eout, eev⟩ := Prod.ext_iff.1 (Prog.mem_pure.1 e2)
  have ev := Bool.or_eq_false_iff.1 eev.symm
  have hp1 : p = (out, false) := Prod.ext eout.symm ev.2
  rw [hp1] at hp
  have quiet : ¬(o.abs.IsFin ∧ o.abs.val ≠ 0 ∧ |o.abs.val| < (2 : ℝ) ^ (-300 : ℤ)) := by
    have h := ev.1
    simp only [disc_event, decide_eq_false_iff_not] at h
    exact h
  obtain ⟨kf, k_lo⟩ := k14 M
  set k := M.add_rn float64One (lit M (1 / 10 ^ 14)) with hk
  set t := M.mul_rn a.2 o.abs with ht
  have knn := nonNegOrInf_of_fin kf (le_trans (by linarith) k_lo)
  have r_nn : NonNegOrInf (M.mul_rn t k) :=
    nonNegOrInf_mul_rn M (nonNegOrInf_mul_rn M ea.1 (nonNegOrInf_abs o)) knn
  obtain ⟨d1, -, fin, -, -, -⟩ := Disc.__init__.contract M r_nn hp
  set c := ComplexF.val a.1 with hc
  have abs_fin : o.abs.IsFin → o.IsFin ∧ o.abs.val = |o.val| := by
    cases o <;> simp [Float64Val.abs, Float64Val.IsFin, Float64Val.val]
  have facts : out.2.IsFin → a.2.IsFin ∧ o.IsFin ∧ ‖x - c‖ ≤ a.2.val ∧ a.2.val * |o.val| ≤ (M.mul_rn t k).val ∧
      ‖ComplexF.val w - c * (o.val : ℂ)‖ ≤ 3 * u * ‖c * (o.val : ℂ)‖ := by
    intro f
    obtain ⟨wf, rf, -⟩ := fin f
    have tk := mul_rn_isFin_args M rf
    have ta := mul_rn_isFin_args M tk.1
    obtain ⟨of, oa⟩ := abs_fin ta.2
    have raf := ta.1
    have rab : (2 : ℝ) ^ (-466 : ℤ) ≤ a.2.val := floor466.trans (ma raf).2.1
    have r0 : 0 ≤ a.2.val := le_trans (zpow_nonneg zero_le_two _) rab
    have o0 : 0 ≤ |o.val| := abs_nonneg _
    have osize : |o.val| = 0 ∨ (2 : ℝ) ^ (-300 : ℤ) ≤ |o.val| := by
      by_cases h : |o.val| = 0
      · exact Or.inl h
      refine Or.inr (le_of_not_gt fun g => quiet ⟨ta.2, ?_, ?_⟩)
      · rwa [oa]
      · rwa [oa, abs_abs]
    have cf : ComplexF.IsFin a.1 := (ma raf).1
    have csize : c = 0 ∨ (2 : ℝ) ^ (-301 : ℤ) ≤ ‖c‖ := by
      rcases (ma raf).2.2 with h | h
      · exact Or.inl h
      refine Or.inr (le_trans ?_ h)
      have e : (2 : ℝ) ^ (-301 : ℤ) = 2 ^ (-300 : ℤ) * (1 / 2) := by
        rw [show (-301 : ℤ) = -300 + -1 by norm_num, zpow_add₀ two_ne_zero, zpow_neg_one]; norm_num
      rw [e]
      exact mul_le_mul_of_nonneg_left (by unfold u; norm_num) (zpow_nonneg zero_le_two _)
    have size : c * (o.val : ℂ) = 0 ∨ (2 : ℝ) ^ (-1000 : ℤ) ≤ ‖c * (o.val : ℂ)‖ := by
      rcases csize with h | h
      · exact Or.inl (by rw [h, zero_mul])
      rcases osize with h' | h'
      · exact Or.inl (by rw [abs_eq_zero.1 h', Complex.ofReal_zero, mul_zero])
      refine Or.inr ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have := mul_le_mul h h' (zpow_nonneg zero_le_two _) (norm_nonneg _)
      rw [← zpow_add₀ two_ne_zero] at this
      exact (zpow_le_zpow_right₀ one_le_two (by norm_num)).trans this
    have c2 : (0 : ℝ) ≤ 1 - u := by linarith
    have zt : a.2.val * o.abs.val = 0 ∨ (2 : ℝ) ^ (-766 : ℤ) ≤ a.2.val * o.abs.val := by
      rw [oa]; exact zero_or_ge (Or.inr rab) osize (by norm_num)
    have t_lo : (1 - u) * (a.2.val * |o.val|) ≤ t.val := by
      have := (mul_lo M tk.1 (zt.imp_right ((zpow_le_zpow_right₀ one_le_two (by norm_num)).trans ·))).2.2
      rwa [← ht, oa] at this
    have t0 : 0 ≤ t.val := le_trans (mul_nonneg c2 (mul_nonneg r0 o0)) t_lo
    have zk : t.val * k.val = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ t.val * k.val := by
      have k1 : 1 ≤ k.val := le_trans (by linarith) k_lo
      rw [oa] at zt
      rcases zt with h | h
      · have : t.val = 0 := by rw [ht, mul_rn_val M tk.1, oa, h, rn_zero]
        exact Or.inl (by rw [this, zero_mul])
      refine Or.inr (le_trans ?_ (le_mul_of_one_le_right t0 k1))
      refine le_trans ?_ t_lo
      have h1 := mul_le_mul (show 1 / 2 ≤ 1 - u by linarith) h (zpow_nonneg zero_le_two _) c2
      refine le_trans ?_ h1
      have e : (1 : ℝ) / 2 * 2 ^ (-766 : ℤ) = 2 ^ (-767 : ℤ) := by
        rw [show (-767 : ℤ) = -1 + -766 by norm_num, zpow_add₀ two_ne_zero, zpow_neg_one]; norm_num
      rw [e]; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
    have R_lo := (mul_lo M rf zk).2.2
    refine ⟨raf, of, (ea.2 raf).2, le_trans ?_ R_lo, hw cf of wf size⟩
    have h1 := mul_le_mul t_lo k_lo (by linarith) t0
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 c2)
    have e : (1 - u) * ((1 - u) * (a.2.val * |o.val|) * (1 + 80 * u))
        = ((1 - u) ^ 2 * (1 + 80 * u)) * (a.2.val * |o.val|) := by ring
    rw [e]
    refine le_mul_of_one_le_left (mul_nonneg r0 o0) ?_
    unfold u; norm_num
  have up : out.2.IsFin → ‖ComplexF.val w‖ ≤ (1 + 3 * u) * (‖c‖ * |o.val|) ∧
      ‖c‖ * |o.val| ≤ (1 + 4 * u) * ‖ComplexF.val w‖ := by
    intro f
    obtain ⟨-, -, -, -, e⟩ := facts f
    have n : ‖c * (o.val : ℂ)‖ = ‖c‖ * |o.val| := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h3 := norm_le_norm_add_norm_sub' (ComplexF.val w) (c * (o.val : ℂ))
    have h4 := norm_le_norm_add_norm_sub' (c * (o.val : ℂ)) (ComplexF.val w)
    rw [norm_sub_rev] at h4
    rw [n] at e h3 h4
    have m0 : 0 ≤ ‖c‖ * |o.val| := mul_nonneg (norm_nonneg _) (abs_nonneg _)
    refine ⟨by linarith, ?_⟩
    have h5 : (1 - 3 * u) * (‖c‖ * |o.val|) ≤ ‖ComplexF.val w‖ := by linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h5 (show 0 ≤ 1 + 4 * u by linarith))
    rw [← mul_assoc]
    refine le_mul_of_one_le_left m0 ?_
    unfold u; norm_num
  refine ⟨init_reserve M r_nn hp _ fun f => ?_, fun f => ?_⟩
  · obtain ⟨af, of, xa, big, e⟩ := facts f
    have a0 := ea.1.2 af
    set R := (M.mul_rn t k).val with hR
    have R0 : 0 ≤ R := (mul_nonneg a0 (abs_nonneg _)).trans big
    have uR : 0 ≤ R * (30 * u) := mul_nonneg R0 (by linarith)
    have n0 : 0 ≤ u * ‖ComplexF.val w‖ := mul_nonneg hu0.le (norm_nonneg _)
    have p0 : (0 : ℝ) ≤ 2 ^ (-999 : ℤ) := zpow_nonneg zero_le_two _
    have split : ‖x * y - ComplexF.val w‖ ≤ ‖x * (y - o.val)‖ + ‖(x - c) * o.val‖ +
        ‖ComplexF.val w - c * (o.val : ℂ)‖ := by
      rw [norm_sub_rev (ComplexF.val w)]
      refine le_trans (le_of_eq (congrArg _ ?_)) (norm_add₃_le)
      ring
    rcases near of with h | ⟨h0, hx⟩
    · have yo : |y - o.val| ≤ 2001 / 100 * u * |o.val| := by
        rw [abs_sub_comm]
        have h1 : |y| ≤ |o.val| + |o.val - y| := by
          have := abs_sub_abs_le_abs_sub y o.val
          rw [abs_sub_comm] at this
          linarith
        have h2 : (1 - 20 * u) * |y| ≤ |o.val| := by linarith
        have h3 : 20 * u * |y| ≤ 2001 / 100 * u * |o.val| := by
          have h4 : 2000 / 2001 * |y| ≤ |o.val| := by
            refine le_trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) h2
            unfold u; norm_num
          have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2001 / 100 * u by linarith)
          linarith
        linarith
      have xn : ‖x‖ ≤ ‖c‖ + a.2.val := by
        have := norm_le_norm_add_norm_sub' x c
        linarith
      have t1 : ‖x * (y - o.val)‖ ≤ (‖c‖ + a.2.val) * (2001 / 100 * u * |o.val|) := by
        have : ‖((y : ℂ) - o.val)‖ = |y - o.val| := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        rw [norm_mul, this]
        exact mul_le_mul xn yo (abs_nonneg _) (add_nonneg (norm_nonneg _) a0)
      have t2 : ‖(x - c) * o.val‖ ≤ a.2.val * |o.val| := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right xa (abs_nonneg _)
      have t3 : ‖ComplexF.val w - c * (o.val : ℂ)‖ ≤ 3 * u * (‖c‖ * |o.val|) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at e; exact e
      have cw := (up f).2
      set W := ‖ComplexF.val w‖ with hW
      set m := ‖c‖ * |o.val| with hm
      set q := a.2.val * |o.val| with hq
      have q0 : 0 ≤ q := mul_nonneg a0 (abs_nonneg _)
      have sum : ‖x * y - ComplexF.val w‖ ≤ q * (1 + 2001 / 100 * u) + 2301 / 100 * u * m := by
        have e1 : (‖c‖ + a.2.val) * (2001 / 100 * u * |o.val|) = 2001 / 100 * u * m + 2001 / 100 * u * q := by
          rw [hm, hq]; ring
        linarith
      have s1 : q * (1 + 2001 / 100 * u) ≤ R * (1 + 30 * u) :=
        mul_le_mul big (by linarith) (by linarith) R0
      have s2 : 2301 / 100 * u * m ≤ 24 * u * W := by
        have h1 := mul_le_mul_of_nonneg_left cw (show 0 ≤ 2301 / 100 * u by linarith)
        refine h1.trans ?_
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        unfold u; norm_num
      linarith
    · have W0 : ComplexF.val w = 0 := by
        rw [h0, Complex.ofReal_zero, mul_zero, sub_zero, norm_zero, mul_zero] at e
        exact norm_le_zero_iff.1 e
      have : ‖x * y - ComplexF.val w‖ = ‖x‖ * |y| := by
        rw [W0, sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      linarith
  · obtain ⟨af, of, -, -, -⟩ := facts f
    refine ⟨af, of, fun A hA => ?_⟩
    rw [d1]
    refine (up f).1.trans (mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right hA (abs_nonneg _))
      (mul_nonneg (norm_nonneg _) (abs_nonneg _)) (by linarith))

/-- **`Disc.__mul__`** (lines 187-192), no event counted. The disc was made and encloses `x`. First part: two such
discs. Second part: a disc and a real number `o`, held for the exact number `y`: with relative error `20 u`, or
(a halving below the smallest double, which the monitor cannot see) `o = 0` and `|x y| <= 2^-999`. -/
theorem Disc.__mul__.contract (M : ArithModel) {a : Disc} {x : ℂ} (ma : Made a) (ea : MidRad.Encloses a x) :
    (∀ (b out : Disc) (y : ℂ), Made b → MidRad.Encloses b y → (out, false) ∈ Disc.__mul__ M a b →
      Hands out (x * y) ∧ (out.2.IsFin → a.2.IsFin ∧ b.2.IsFin ∧ ∀ A B : ℝ, ‖ComplexF.val a.1‖ ≤ A →
        ‖ComplexF.val b.1‖ ≤ B → ‖ComplexF.val out.1‖ ≤ (1 + 20 * u) * (A * B))) ∧
    (∀ (o : Float64Val) (out : Disc) (y : ℝ),
      (o.IsFin → |o.val - y| ≤ 20 * u * |y| ∨ (o.val = 0 ∧ ‖x‖ * |y| ≤ 2 ^ (-999 : ℤ))) →
      (out, false) ∈ Disc.__mul__.number M a o →
      Hands out (x * y) ∧ (out.2.IsFin → a.2.IsFin ∧ o.IsFin ∧ ∀ A : ℝ, ‖ComplexF.val a.1‖ ≤ A →
        ‖ComplexF.val out.1‖ ≤ (1 + 20 * u) * (A * |o.val|))) :=
  ⟨fun _ _ _ mb eb mem => mul_discs M ma mb ea eb mem, fun _ _ _ near mem => mul_number M ma ea near mem⟩

/-! ### The hypotheses of the three contracts can hold together -/

private lemma cabs_of_zero {c : ComplexF} (cf : ComplexF.IsFin c) (z : ComplexF.val c = 0) :
    float64Zero ∈ torch.cabs c := by
  refine ⟨nonNegOrInf_of_fin trivial (le_of_eq val_float64Zero.symm), fun _ _ => trivial,
    fun _ => ⟨cf, fun _ => val_float64Zero, fun h => ?_, fun h => absurd z h⟩⟩
  rw [z, norm_zero] at h
  exact absurd h (not_le.2 (zpow_pos two_pos _))

private lemma init_of_zero (M : ArithModel) {c : ComplexF} (cf : ComplexF.IsFin c) (z : ComplexF.val c = 0)
    (r : Float64Val) : ∃ q : Disc, (q, false) ∈ Disc.__init__ M c r := by
  have e : disc_event float64Zero = false := by
    simp [disc_event, val_float64Zero]
  exact ⟨_, Prog.mem_bind.2 ⟨float64Zero, cabs_of_zero cf z, Prog.mem_pure.2 (Prod.ext rfl e.symm)⟩⟩

/-- `Disc.__add__.contract` and `Disc.__sub__.contract`: two discs of centre 0 and radius 1, with runs with no event. -/
example (M : ArithModel) : ∃ (a b : Disc) (x y : ℂ), MidRad.Encloses a x ∧ MidRad.Encloses b y ∧
    (∃ out : Disc, (out, false) ∈ Disc.__add__ M a b) ∧ ∃ out : Disc, (out, false) ∈ Disc.__sub__ M a b := by
  have zf : float64Zero.IsFin := trivial
  have s0 : float64Zero.val + float64Zero.val = 0 := by rw [val_float64Zero, add_zero]
  have d0 : float64Zero.val - float64Zero.val = 0 := by rw [val_float64Zero, sub_zero]
  obtain ⟨af, av⟩ := fadd M zf zf (by rw [s0, abs_zero]; exact zpow_nonneg zero_le_two _)
  obtain ⟨sf, sv⟩ := fsub M zf zf (by rw [d0, abs_zero]; exact zpow_nonneg zero_le_two _)
  rw [s0, rn_zero M] at av
  rw [d0, rn_zero M] at sv
  refine ⟨((float64Zero, float64Zero), float64One), ((float64Zero, float64Zero), float64One), 0, 0,
    made_example.2.1, made_example.2.1, ?_, ?_⟩
  · exact init_of_zero M (c := (M.add_rn float64Zero float64Zero, M.add_rn float64Zero float64Zero))
      ⟨af, af⟩ (Complex.ext av av) _
  · exact init_of_zero M (c := (M.sub_rn float64Zero float64Zero, M.sub_rn float64Zero float64Zero))
      ⟨sf, sf⟩ (Complex.ext sv sv) _

/-- `Disc.__mul__.contract`: the same two discs, with a run of the product with no event. -/
example (M : ArithModel) : ∃ (a b : Disc) (x y : ℂ), Made a ∧ Made b ∧ MidRad.Encloses a x ∧
    MidRad.Encloses b y ∧ ∃ out : Disc, (out, false) ∈ Disc.__mul__ M a b := by
  obtain ⟨q, hq⟩ := init_zero M (Disc.__mul__.radius M float64One float64One float64Zero float64Zero)
  have hw : (float64Zero, float64Zero) ∈ torch.cmul (float64Zero, float64Zero) (float64Zero, float64Zero) := by
    intro _ _ _ _
    rw [zero_disc]
    simp
  refine ⟨((float64Zero, float64Zero), float64One), ((float64Zero, float64Zero), float64One), 0, 0,
    made_example.1, made_example.1, made_example.2.1, made_example.2.1, q, ?_⟩
  exact Prog.mem_bind.2 ⟨(float64Zero, float64Zero), hw, Prog.mem_bind.2 ⟨float64Zero, cabs_zero,
    Prog.mem_bind.2 ⟨float64Zero, cabs_zero, hq⟩⟩⟩

/-! ## `_cover_interval` (lines 128-162) -/

/-- `boundary_value_shifted` (lines 34-40). `plus` is `sign = 1`. -/
noncomputable def boundary_value_shifted (M : ArithModel) (kind : ℕ) (c v : Float64Val) (plus : Bool) : Float64Val :=
  open Classical in
  if kind < 2 then boundary_value M kind c v
  else
    let d := M.sub_rn (M.mul_rn c c) (M.mul_rn v v)
    let p := M.mul_rn (M.mul_rn (lit M (1 / 10 ^ 15)) c) c
    let radicand := if plus then M.add_rn d p else M.sub_rn d p
    if Float64Val.lt float64Zero radicand then M.sqrt_rn radicand else .negInf

namespace _cover_interval

/-- `gap` (lines 133-135). -/
noncomputable def gap (M : ArithModel) (lo hi : ℕ × Float64Val) (v : Float64Val) : Float64Val :=
  open Classical in
  let below := boundary_value_shifted M lo.1 lo.2 v false
  let above := boundary_value_shifted M hi.1 hi.2 v true
  if below = .negInf then .negInf else M.sub_rn below above

/-- Python's `max(l, key=...)`: the first of the largest. -/
noncomputable def maxBy {α : Type} (key : α → Float64Val) : α → List α → α
  | best, [] => best
  | best, x :: l => open Classical in maxBy key (if Float64Val.lt (key best) (key x) then x else best) l

/-- Python's `min(l, key=...)`: the first of the smallest. -/
noncomputable def minBy {α : Type} (key : α → Float64Val) : α → List α → α
  | best, [] => best
  | best, x :: l => open Classical in minBy key (if Float64Val.lt (key x) (key best) then x else best) l

/-- The loop of lines 153-156 with at most `n` rounds; `none` if it has not ended. -/
noncomputable def right (M : ArithModel) (g : Float64Val → Float64Val) (tl b : Float64Val)
    (row : Float64Val → Float64Val → pieces.Row) : ℕ → Float64Val → Float64Val → Option (List pieces.Row × Float64Val)
  | 0, a, _ => open Classical in if Float64Val.le (g a) tl ∧ Float64Val.lt a b then none else some ([], a)
  | n + 1, a, w => open Classical in
    if Float64Val.le (g a) tl ∧ Float64Val.lt a b then
      (right M g tl b row n (pyMin (M.add_rn a w) b) (M.mul_rn w (lit M 8))).map fun p =>
        (row a (pyMin (M.add_rn a w) b) :: p.1, p.2)
    else some ([], a)

/-- The loop of lines 157-160; `a` is the left end that the first loop leaves. -/
noncomputable def left (M : ArithModel) (g : Float64Val → Float64Val) (tl a : Float64Val)
    (row : Float64Val → Float64Val → pieces.Row) : ℕ → Float64Val → Float64Val → Option (List pieces.Row × Float64Val)
  | 0, b, _ => open Classical in if Float64Val.le (g b) tl ∧ Float64Val.lt a b then none else some ([], b)
  | n + 1, b, w => open Classical in
    if Float64Val.le (g b) tl ∧ Float64Val.lt a b then
      (left M g tl a row n (pyMax (M.sub_rn b w) a) (M.mul_rn w (lit M 8))).map fun p =>
        (row (pyMax (M.sub_rn b w) a) b :: p.1, p.2)
    else some ([], b)

end _cover_interval

/-- `_cover_interval` (lines 128-162). `single` is `cover_ends == "single"`; the program always passes "slivers".
The result is the list of rows that are appended. -/
noncomputable def _cover_interval (M : ArithModel) (single : Bool) (i j kind : ℕ) (a b : Float64Val)
    (lower upper : List (ℕ × Float64Val)) (sl tl : Float64Val) : Prog (List pieces.Row) :=
  open Classical in
  match lower, upper with
  | l0 :: ls, h0 :: hs =>
    let mid := M.div_rn (M.add_rn a b) float64Two
    let lo := _cover_interval.maxBy (fun f => boundary_value M f.1 f.2 mid) l0 ls
    let hi := _cover_interval.minBy (fun f => boundary_value M f.1 f.2 mid) h0 hs
    let g := _cover_interval.gap M lo hi
    let row := fun x y => ({ i := i, j := j, kind := kind, a := x, b := y, lo := lo, hi := hi } : pieces.Row)
    if Float64Val.lt tl (g a) ∧ Float64Val.lt tl (g b) then pure []
    else if Float64Val.le (g mid) float64Zero ∨ Float64Val.le (M.sub_rn b a) (M.mul_rn (lit M 4) sl) then
      pure [row a b]
    else if single then
      let a' := if Float64Val.le (g a) tl then M.add_rn a sl else a
      let b' := if Float64Val.le (g b) tl then M.sub_rn b sl else b
      let rows1 := if Float64Val.le (g a) tl then [row a (M.add_rn a sl)] else []
      let rows2 := if Float64Val.le (g b) tl then [row (M.sub_rn b sl) b] else []
      do
        Prog.require (Float64Val.lt tl (g a') ∧ Float64Val.lt tl (g b'))
        pure (rows1 ++ rows2)
    else Prog.any fun out => ∃ (n m : ℕ) (p q : List pieces.Row × Float64Val),
      _cover_interval.right M g tl b row n a sl = some p ∧
      _cover_interval.left M g tl p.2 row m b sl = some q ∧
      (Float64Val.le q.2 p.2 ∨ (Float64Val.lt tl (g p.2) ∧ Float64Val.lt tl (g q.2))) ∧ out = p.1 ++ q.1
  | _, _ => Prog.any fun _ => False

namespace _cover_interval

/-! ### Small facts -/

private lemma half_unbounded {x : ℝ} (hx : IsFloat64Unbounded x) (big : (2 : ℝ) ^ (-1022 : ℤ) ≤ x / 2) :
    IsFloat64Unbounded (x / 2) := by
  obtain ⟨m, e, h1, h2, rfl⟩ := hx
  have he : (-1073 : ℤ) ≤ e := by
    by_contra h
    have e1 : e = -1074 := by omega
    have m1 : (m : ℝ) ≤ 2 ^ 53 - 1 := by exact_mod_cast (le_abs_self m).trans h1
    have p : (0 : ℝ) < 2 ^ (-1074 : ℤ) := zpow_pos two_pos _
    have b2 : (2 : ℝ) ^ (-1022 : ℤ) = 2 ^ 52 * 2 ^ (-1074 : ℤ) := by
      rw [show (-1022 : ℤ) = 52 + -1074 by norm_num, zpow_add₀ two_ne_zero]; norm_num
    rw [e1, b2, le_div_iff₀ two_pos] at big
    have := mul_le_mul_of_nonneg_right m1 p.le
    have e3 : (2 : ℝ) ^ 52 * 2 ^ (-1074 : ℤ) * 2 = 2 ^ 53 * 2 ^ (-1074 : ℤ) := by ring
    have e4 : ((2 : ℝ) ^ 53 - 1) * 2 ^ (-1074 : ℤ) = 2 ^ 53 * 2 ^ (-1074 : ℤ) - 2 ^ (-1074 : ℤ) := by ring
    linarith
  refine ⟨m, e - 1, h1, by omega, ?_⟩
  rw [zpow_sub₀ two_ne_zero, zpow_one, mul_div_assoc]

private lemma lt_fin' {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) : Float64Val.lt a b ↔ a.val < b.val := by
  cases a <;> cases b <;> first | exact Iff.rfl | exact ha.elim | exact hb.elim

private lemma le_fin' {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) : Float64Val.le a b ↔ a.val ≤ b.val := by
  cases a <;> cases b <;> first | exact Iff.rfl | exact ha.elim | exact hb.elim

private lemma pow2_unb {x : ℝ} (h : IsFloat64Unbounded x) (k : ℕ) : IsFloat64Unbounded (2 ^ k * x) := by
  obtain ⟨m, e, h1, h2, rfl⟩ := h
  refine ⟨m, e + k, h1, by omega, ?_⟩
  rw [zpow_add₀ two_ne_zero, zpow_natCast]; ring

private lemma z2 {a b c : ℤ} (h : a + b = c) : (2 : ℝ) ^ a * 2 ^ b = 2 ^ c := by
  rw [← zpow_add₀ two_ne_zero, h]

private lemma zle {a b : ℤ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ 2 ^ b := zpow_le_zpow_right₀ one_le_two h

private lemma zpos (a : ℤ) : (0 : ℝ) < 2 ^ a := zpow_pos two_pos a

/-- `pyMin (a + w) b` of the first loop. -/
private lemma step_right (M : ArithModel) {a b w : Float64Val} (af : a.IsFin) (bf : b.IsFin) (wf : w.IsFin)
    (a0 : 0 ≤ a.val) (ab : a.val ≤ b.val) (bb : b.val ≤ (2 : ℝ) ^ (400 : ℤ)) (w0 : 0 ≤ w.val)
    (wb : w.val ≤ (2 : ℝ) ^ (600 : ℤ)) :
    (pyMin (M.add_rn a w) b).IsFin ∧ a.val ≤ (pyMin (M.add_rn a w) b).val ∧
      (pyMin (M.add_rn a w) b).val ≤ b.val ∧
      ((pyMin (M.add_rn a w) b).val < b.val → w.val < b.val) ∧
      (b.val ≤ w.val → (pyMin (M.add_rn a w) b).val = b.val) := by
  have hs : |a.val + w.val| ≤ (2 : ℝ) ^ (1000 : ℤ) := by
    rw [abs_of_nonneg (add_nonneg a0 w0)]
    have h1 : a.val + w.val ≤ 2 ^ (600 : ℤ) + 2 ^ (600 : ℤ) := add_le_add (ab.trans (bb.trans (zle (by norm_num)))) wb
    refine h1.trans ?_
    rw [← two_mul, show (2 : ℝ) * 2 ^ (600 : ℤ) = 2 ^ (601 : ℤ) by
      rw [show (601 : ℤ) = 1 + 600 by norm_num, zpow_add₀ two_ne_zero, zpow_one]]
    exact zle (by norm_num)
  obtain ⟨sf, sv⟩ := fadd M af wf hs
  have au := isFloat64Unbounded_val af
  have bu := isFloat64Unbounded_val bf
  have wu := isFloat64Unbounded_val wf
  have s_a : a.val ≤ (M.add_rn a w).val := by rw [sv]; exact le_rn_of_le M au (le_add_of_nonneg_right w0)
  have s_w : w.val ≤ (M.add_rn a w).val := by rw [sv]; exact le_rn_of_le M wu (le_add_of_nonneg_left a0)
  unfold pyMin
  by_cases h : Float64Val.lt b (M.add_rn a w)
  · rw [if_pos h]
    exact ⟨bf, ab, le_rfl, fun g => (lt_irrefl _ g).elim, fun _ => rfl⟩
  · rw [if_neg h]
    have hle : (M.add_rn a w).val ≤ b.val := le_of_not_gt fun g => h ((lt_fin' bf sf).2 g)
    exact ⟨sf, s_a, hle, fun g => lt_of_le_of_lt s_w g,
      fun g => le_antisymm hle (g.trans s_w)⟩

private lemma step_left (M : ArithModel) {a b w top : Float64Val} (af : a.IsFin) (bf : b.IsFin) (wf : w.IsFin)
    (a0 : 0 ≤ a.val) (ab : a.val ≤ b.val) (bb : b.val ≤ (2 : ℝ) ^ (400 : ℤ)) (w0 : 0 ≤ w.val)
    (wb : w.val ≤ (2 : ℝ) ^ (600 : ℤ)) (bt : b.val ≤ top.val) :
    (pyMax (M.sub_rn b w) a).IsFin ∧ a.val ≤ (pyMax (M.sub_rn b w) a).val ∧
      (pyMax (M.sub_rn b w) a).val ≤ b.val ∧
      (a.val < (pyMax (M.sub_rn b w) a).val → w.val < b.val) ∧
      (top.val ≤ w.val → (pyMax (M.sub_rn b w) a).val = a.val) := by
  have b0 : 0 ≤ b.val := a0.trans ab
  have hs : |b.val - w.val| ≤ (2 : ℝ) ^ (1000 : ℤ) := by
    have h1 : |b.val - w.val| ≤ 2 ^ (600 : ℤ) := by
      have := bb.trans (zle (show (400 : ℤ) ≤ 600 by norm_num))
      exact abs_sub_le_iff.2 ⟨(sub_le_self _ w0).trans this, (sub_le_self _ b0).trans wb⟩
    exact h1.trans (zle (by norm_num))
  obtain ⟨sf, sv⟩ := fsub M bf wf hs
  have au := isFloat64Unbounded_val af
  have bu := isFloat64Unbounded_val bf
  have s_b : (M.sub_rn b w).val ≤ b.val := by rw [sv]; exact rn_le_of_le M bu (by linarith)
  have s_neg : b.val ≤ w.val → (M.sub_rn b w).val ≤ 0 := fun g => by
    rw [sv]; exact rn_nonpos M (by linarith)
  unfold pyMax
  by_cases h : Float64Val.lt (M.sub_rn b w) a
  · rw [if_pos h]
    exact ⟨af, le_rfl, ab, fun g => (lt_irrefl _ g).elim, fun _ => rfl⟩
  · rw [if_neg h]
    have hle : a.val ≤ (M.sub_rn b w).val := le_of_not_gt fun g => h ((lt_fin' sf af).2 g)
    refine ⟨sf, hle, s_b, fun g => ?_, fun g => ?_⟩
    · by_contra hc
      have := s_neg (le_of_not_gt hc)
      linarith
    · exact le_antisymm ((s_neg (bt.trans g)).trans a0) hle

private lemma eight (M : ArithModel) : (lit M 8).IsFin ∧ (lit M 8).val = 8 := by
  obtain ⟨f, v⟩ := flit M (x := 8) (by rw [abs_of_pos (by norm_num)]; exact le_big (by norm_num))
  exact ⟨f, by rw [v, rn_of_isFloat64 M isFloat64_eight]⟩

private lemma times_eight (M : ArithModel) {w : Float64Val} (wf : w.IsFin) (w0 : 0 ≤ w.val)
    (wb : w.val ≤ (2 : ℝ) ^ (400 : ℤ)) :
    (M.mul_rn w (lit M 8)).IsFin ∧ (M.mul_rn w (lit M 8)).val = 8 * w.val ∧ 0 ≤ (M.mul_rn w (lit M 8)).val ∧
      (M.mul_rn w (lit M 8)).val ≤ (2 : ℝ) ^ (600 : ℤ) ∧ 4 * w.val ≤ (M.mul_rn w (lit M 8)).val := by
  obtain ⟨ef8, ev8⟩ := eight M
  have small : 8 * w.val ≤ 2 ^ (600 : ℤ) := by
    have h1 := mul_le_mul_of_nonneg_left wb (show (0 : ℝ) ≤ 8 by norm_num)
    refine h1.trans ?_
    have : (8 : ℝ) * 2 ^ (400 : ℤ) = 2 ^ (403 : ℤ) := by
      rw [show (403 : ℤ) = 3 + 400 by norm_num, zpow_add₀ two_ne_zero]; norm_num
    rw [this]; exact zle (by norm_num)
  have e : w.val * 8 = 8 * w.val := mul_comm _ _
  obtain ⟨f, v⟩ := fmul M wf ef8 (by
    rw [ev8, e, abs_of_nonneg (mul_nonneg (by norm_num) w0)]; exact small.trans (zle (by norm_num)))
  have ex : (M.mul_rn w (lit M 8)).val = 8 * w.val := by
    rw [v, ev8, e, show (8 : ℝ) * w.val = 2 ^ 3 * w.val by norm_num]
    exact rn_of_unbounded M (pow2_unb (isFloat64Unbounded_val wf) 3)
  exact ⟨f, ex, by rw [ex]; exact mul_nonneg (by norm_num) w0, by rw [ex]; exact small, by rw [ex]; linarith⟩

private lemma right_spec (M : ArithModel) (g : Float64Val → Float64Val) (tl b : Float64Val)
    (row : Float64Val → Float64Val → pieces.Row) (hrow : ∀ x y, (row x y).a = x ∧ (row x y).b = y)
    (bf : b.IsFin) (bb : b.val ≤ (2 : ℝ) ^ (400 : ℤ)) :
    ∀ (n : ℕ) (a w : Float64Val) (out : List pieces.Row × Float64Val), a.IsFin → 0 ≤ a.val → a.val ≤ b.val →
      (a.val < b.val → w.IsFin ∧ 0 ≤ w.val ∧ w.val ≤ (2 : ℝ) ^ (600 : ℤ)) → right M g tl b row n a w = some out →
      out.2.IsFin ∧ a.val ≤ out.2.val ∧ out.2.val ≤ b.val ∧ ¬(Float64Val.le (g out.2) tl ∧ Float64Val.lt out.2 b) ∧
      (∀ r ∈ out.1, ∃ x y : Float64Val, r = row x y ∧ x.IsFin ∧ y.IsFin ∧ a.val ≤ x.val ∧ x.val ≤ y.val ∧
        y.val ≤ b.val) ∧
      (∀ v : ℝ, a.val ≤ v → v ≤ out.2.val → a.val < out.2.val → ∃ r ∈ out.1, r.a.val ≤ v ∧ v ≤ r.b.val) := by
  intro n
  induction n with
  | zero =>
    intro a w out af a0 ab _ h
    simp only [right] at h
    split_ifs at h with c
    obtain rfl := Option.some.inj h
    exact ⟨af, le_rfl, ab, c, by simp, fun v _ _ lt => (lt_irrefl _ lt).elim⟩
  | succ n ih =>
    intro a w out af a0 ab hw h
    simp only [right] at h
    split_ifs at h with c
    swap
    · obtain rfl := Option.some.inj h
      exact ⟨af, le_rfl, ab, c, by simp, fun v _ _ lt => (lt_irrefl _ lt).elim⟩
    have alt : a.val < b.val := (lt_fin' af bf).1 c.2
    obtain ⟨wf, w0, wb⟩ := hw alt
    obtain ⟨ef, ae, eb, ew, -⟩ := step_right M af bf wf a0 ab bb w0 wb
    set e := pyMin (M.add_rn a w) b with he
    obtain ⟨p, hp, eq⟩ := Option.map_eq_some_iff.1 h
    have hw' : e.val < b.val → (M.mul_rn w (lit M 8)).IsFin ∧ 0 ≤ (M.mul_rn w (lit M 8)).val ∧
        (M.mul_rn w (lit M 8)).val ≤ (2 : ℝ) ^ (600 : ℤ) := by
      intro lt
      obtain ⟨f, -, v0, vb, -⟩ := times_eight M wf w0 ((ew lt).le.trans bb)
      exact ⟨f, v0, vb⟩
    obtain ⟨pf, ep, pb, stop, rows, cov⟩ := ih e _ p ef (a0.trans ae) eb hw' hp
    rw [← eq]
    refine ⟨pf, ae.trans ep, pb, stop, ?_, ?_⟩
    · intro r hr
      rcases List.mem_cons.1 hr with h | h
      · exact ⟨a, e, h, af, ef, le_rfl, ae, eb⟩
      · obtain ⟨x, y, h1, h2, h3, h4, h5, h6⟩ := rows r h
        exact ⟨x, y, h1, h2, h3, ae.trans h4, h5, h6⟩
    · intro v va vp _
      by_cases ve : v ≤ e.val
      · exact ⟨row a e, List.mem_cons_self, by rw [(hrow a e).1]; exact va, by rw [(hrow a e).2]; exact ve⟩
      · have ve' := lt_of_not_ge ve
        obtain ⟨r, hr, h⟩ := cov v ve'.le vp (lt_of_lt_of_le ve' vp)
        exact ⟨r, List.mem_cons_of_mem _ hr, h⟩

private lemma left_spec (M : ArithModel) (g : Float64Val → Float64Val) (tl a : Float64Val)
    (row : Float64Val → Float64Val → pieces.Row) (hrow : ∀ x y, (row x y).a = x ∧ (row x y).b = y)
    (af : a.IsFin) (a0 : 0 ≤ a.val) :
    ∀ (n : ℕ) (b w : Float64Val) (out : List pieces.Row × Float64Val), b.IsFin → a.val ≤ b.val →
      b.val ≤ (2 : ℝ) ^ (400 : ℤ) →
      (a.val < b.val → w.IsFin ∧ 0 ≤ w.val ∧ w.val ≤ (2 : ℝ) ^ (600 : ℤ)) → left M g tl a row n b w = some out →
      out.2.IsFin ∧ a.val ≤ out.2.val ∧ out.2.val ≤ b.val ∧ ¬(Float64Val.le (g out.2) tl ∧ Float64Val.lt a out.2) ∧
      (∀ r ∈ out.1, ∃ x y : Float64Val, r = row x y ∧ x.IsFin ∧ y.IsFin ∧ a.val ≤ x.val ∧ x.val ≤ y.val ∧
        y.val ≤ b.val) ∧
      (∀ v : ℝ, out.2.val ≤ v → v ≤ b.val → out.2.val < b.val → ∃ r ∈ out.1, r.a.val ≤ v ∧ v ≤ r.b.val) := by
  intro n
  induction n with
  | zero =>
    intro b w out bf ab _ _ h
    simp only [left] at h
    split_ifs at h with c
    obtain rfl := Option.some.inj h
    exact ⟨bf, ab, le_rfl, c, by simp, fun v _ _ lt => (lt_irrefl _ lt).elim⟩
  | succ n ih =>
    intro b w out bf ab bb hw h
    simp only [left] at h
    split_ifs at h with c
    swap
    · obtain rfl := Option.some.inj h
      exact ⟨bf, ab, le_rfl, c, by simp, fun v _ _ lt => (lt_irrefl _ lt).elim⟩
    have alt : a.val < b.val := (lt_fin' af bf).1 c.2
    obtain ⟨wf, w0, wb⟩ := hw alt
    obtain ⟨ef, ae, eb, ew, -⟩ := step_left M (top := b) af bf wf a0 ab bb w0 wb le_rfl
    set e := pyMax (M.sub_rn b w) a with he
    obtain ⟨p, hp, eq⟩ := Option.map_eq_some_iff.1 h
    have hw' : a.val < e.val → (M.mul_rn w (lit M 8)).IsFin ∧ 0 ≤ (M.mul_rn w (lit M 8)).val ∧
        (M.mul_rn w (lit M 8)).val ≤ (2 : ℝ) ^ (600 : ℤ) := by
      intro lt
      obtain ⟨f, -, v0, vb, -⟩ := times_eight M wf w0 ((ew lt).le.trans bb)
      exact ⟨f, v0, vb⟩
    obtain ⟨pf, ep, pb, stop, rows, cov⟩ := ih e _ p ef ae (eb.trans bb) hw' hp
    rw [← eq]
    refine ⟨pf, ep, pb.trans eb, stop, ?_, ?_⟩
    · intro r hr
      rcases List.mem_cons.1 hr with h | h
      · exact ⟨e, b, h, ef, bf, ae, eb, le_rfl⟩
      · obtain ⟨x, y, h1, h2, h3, h4, h5, h6⟩ := rows r h
        exact ⟨x, y, h1, h2, h3, h4, h5, h6.trans eb⟩
    · intro v vp vb _
      by_cases ve : e.val ≤ v
      · exact ⟨row e b, List.mem_cons_self, by rw [(hrow e b).1]; exact ve, by rw [(hrow e b).2]; exact vb⟩
      · have ve' := lt_of_not_ge ve
        obtain ⟨r, hr, h⟩ := cov v vp ve'.le (lt_of_le_of_lt vp ve')
        exact ⟨r, List.mem_cons_of_mem _ hr, h⟩

/-! ### The loops end -/

private lemma right_ends (M : ArithModel) (g : Float64Val → Float64Val) (tl b : Float64Val)
    (row : Float64Val → Float64Val → pieces.Row) (bf : b.IsFin) (bb : b.val ≤ (2 : ℝ) ^ (400 : ℤ)) :
    ∀ (k : ℕ) (a w : Float64Val), a.IsFin → 0 ≤ a.val → a.val ≤ b.val →
      (a.val < b.val → w.IsFin ∧ 0 ≤ w.val ∧ w.val ≤ (2 : ℝ) ^ (600 : ℤ) ∧ b.val ≤ 4 ^ k * w.val) →
      ∃ n r, right M g tl b row n a w = some r := by
  intro k
  induction k with
  | zero =>
    intro a w af a0 ab hw
    by_cases c : Float64Val.le (g a) tl ∧ Float64Val.lt a b
    swap
    · exact ⟨0, ([], a), by simp only [right]; rw [if_neg c]⟩
    have alt : a.val < b.val := (lt_fin' af bf).1 c.2
    obtain ⟨wf, w0, wb, big⟩ := hw alt
    rw [pow_zero, one_mul] at big
    obtain ⟨ef, -, -, -, full⟩ := step_right M af bf wf a0 ab bb w0 wb
    have no : ¬(Float64Val.le (g (pyMin (M.add_rn a w) b)) tl ∧ Float64Val.lt (pyMin (M.add_rn a w) b) b) :=
      fun h => (lt_irrefl b.val) (by have := (lt_fin' ef bf).1 h.2; rwa [full big] at this)
    refine ⟨1, _, by simp only [right]; rw [if_pos c, if_neg no]; rfl⟩
  | succ k ih =>
    intro a w af a0 ab hw
    by_cases c : Float64Val.le (g a) tl ∧ Float64Val.lt a b
    swap
    · exact ⟨0, ([], a), by simp only [right]; rw [if_neg c]⟩
    have alt : a.val < b.val := (lt_fin' af bf).1 c.2
    obtain ⟨wf, w0, wb, big⟩ := hw alt
    obtain ⟨ef, ae, eb, ew, -⟩ := step_right M af bf wf a0 ab bb w0 wb
    obtain ⟨n, r, h⟩ := ih (pyMin (M.add_rn a w) b) (M.mul_rn w (lit M 8)) ef (a0.trans ae) eb (fun lt => by
      have wlt := ew lt
      obtain ⟨f, v, v0, vb, v4⟩ := times_eight M wf w0 (wlt.le.trans bb)
      refine ⟨f, v0, vb, big.trans ?_⟩
      rw [pow_succ, mul_assoc]
      exact mul_le_mul_of_nonneg_left v4 (pow_nonneg (by norm_num) _))
    exact ⟨n + 1, _, by simp only [right]; rw [if_pos c, h]; rfl⟩

private lemma left_ends (M : ArithModel) (g : Float64Val → Float64Val) (tl a : Float64Val)
    (row : Float64Val → Float64Val → pieces.Row) (af : a.IsFin) (a0 : 0 ≤ a.val) (top : Float64Val) :
    ∀ (k : ℕ) (b w : Float64Val), b.IsFin → a.val ≤ b.val → b.val ≤ (2 : ℝ) ^ (400 : ℤ) → b.val ≤ top.val →
      (a.val < b.val → w.IsFin ∧ 0 ≤ w.val ∧ w.val ≤ (2 : ℝ) ^ (600 : ℤ) ∧ top.val ≤ 4 ^ k * w.val) →
      ∃ n r, left M g tl a row n b w = some r := by
  intro k
  induction k with
  | zero =>
    intro b w bf ab bb bt hw
    by_cases c : Float64Val.le (g b) tl ∧ Float64Val.lt a b
    swap
    · exact ⟨0, ([], b), by simp only [left]; rw [if_neg c]⟩
    have alt : a.val < b.val := (lt_fin' af bf).1 c.2
    obtain ⟨wf, w0, wb, big⟩ := hw alt
    rw [pow_zero, one_mul] at big
    obtain ⟨ef, -, -, -, full⟩ := step_left M (top := top) af bf wf a0 ab bb w0 wb bt
    have no : ¬(Float64Val.le (g (pyMax (M.sub_rn b w) a)) tl ∧ Float64Val.lt a (pyMax (M.sub_rn b w) a)) :=
      fun h => (lt_irrefl a.val) (by have := (lt_fin' af ef).1 h.2; rwa [full big] at this)
    refine ⟨1, _, by simp only [left]; rw [if_pos c, if_neg no]; rfl⟩
  | succ k ih =>
    intro b w bf ab bb bt hw
    by_cases c : Float64Val.le (g b) tl ∧ Float64Val.lt a b
    swap
    · exact ⟨0, ([], b), by simp only [left]; rw [if_neg c]⟩
    have alt : a.val < b.val := (lt_fin' af bf).1 c.2
    obtain ⟨wf, w0, wb, big⟩ := hw alt
    obtain ⟨ef, ae, eb, ew, -⟩ := step_left M (top := top) af bf wf a0 ab bb w0 wb bt
    obtain ⟨n, r, h⟩ := ih (pyMax (M.sub_rn b w) a) (M.mul_rn w (lit M 8)) ef ae (eb.trans bb) (eb.trans bt)
      (fun lt => by
        have wlt := ew lt
        obtain ⟨f, v, v0, vb, v4⟩ := times_eight M wf w0 (wlt.le.trans bb)
        refine ⟨f, v0, vb, big.trans ?_⟩
        rw [pow_succ, mul_assoc]
        exact mul_le_mul_of_nonneg_left v4 (pow_nonneg (by norm_num) _))
    exact ⟨n + 1, _, by simp only [left]; rw [if_pos c, h]; rfl⟩

/-! ### The circles moved to the safe side -/

private lemma shifted_circle (M : ArithModel) {c v : Float64Val} (cf : c.IsFin) (vf : v.IsFin) (v0 : 0 ≤ v.val)
    (vc : v.val ≤ c.val) (clo : (2 : ℝ) ^ (-400 : ℤ) ≤ c.val) (chi : c.val ≤ (2 : ℝ) ^ (400 : ℤ)) :
    let d := M.sub_rn (M.mul_rn c c) (M.mul_rn v v)
    let p := M.mul_rn (M.mul_rn (lit M (1 / 10 ^ 15)) c) c
    ((M.sub_rn d p).IsFin ∧ (0 < (M.sub_rn d p).val → (M.sqrt_rn (M.sub_rn d p)).IsFin ∧
        0 ≤ (M.sqrt_rn (M.sub_rn d p)).val ∧ (M.sqrt_rn (M.sub_rn d p)).val ≤ Real.sqrt (c.val ^ 2 - v.val ^ 2))) ∧
    ((M.add_rn d p).IsFin ∧ 0 < (M.add_rn d p).val ∧ (M.sqrt_rn (M.add_rn d p)).IsFin ∧
      Real.sqrt (c.val ^ 2 - v.val ^ 2) ≤ (M.sqrt_rn (M.add_rn d p)).val ∧
      (M.sqrt_rn (M.add_rn d p)).val ≤ (2 : ℝ) ^ (401 : ℤ)) := by
  intro d p
  have hu0 := u_pos
  have hu := u_small
  have c0 : 0 < c.val := lt_of_lt_of_le (zpos _) clo
  set C := c.val ^ 2 with hC
  set V := v.val ^ 2 with hV
  have V0 : 0 ≤ V := sq_nonneg _
  have VC : V ≤ C := pow_le_pow_left₀ v0 vc 2
  have Clo : (2 : ℝ) ^ (-800 : ℤ) ≤ C := by
    have := pow_le_pow_left₀ (zpos _).le clo 2
    rwa [sq, z2 (c := -800) (by norm_num)] at this
  have Chi : C ≤ (2 : ℝ) ^ (800 : ℤ) := by
    have := pow_le_pow_left₀ c0.le chi 2
    refine this.trans (le_of_eq ?_)
    rw [sq, z2 (c := 800) (by norm_num)]
  have C0 : 0 < C := lt_of_lt_of_le (zpos _) Clo
  have uC : (2 : ℝ) ^ (-853 : ℤ) ≤ u * C := by
    have := mul_le_mul_of_nonneg_left Clo hu0.le
    rwa [u_eq, z2 (c := -853) (by norm_num), ← u_eq] at this
  have eta : etaMin ≤ u * C / 1000 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right uC (by norm_num))
    have e : (2 : ℝ) ^ (-853 : ℤ) = etaMin * 2 ^ (221 : ℤ) := by
      rw [etaMin_eq, z2 (c := -853) (by norm_num)]
    have : (1000 : ℝ) ≤ 2 ^ (221 : ℤ) :=
      le_trans (show (1000 : ℝ) ≤ 2 ^ (10 : ℤ) by norm_num) (zle (by norm_num))
    rw [e, le_div_iff₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_left this etaMin_nonneg
  have eC : c.val * c.val = C := (sq _).symm
  have eV : v.val * v.val = V := (sq _).symm
  have big : (2 : ℝ) ^ (802 : ℤ) ≤ 2 ^ (1000 : ℤ) := zle (by norm_num)
  obtain ⟨af, av⟩ := fmul M cf cf (by rw [eC, abs_of_pos C0]; exact Chi.trans (zle (by norm_num)))
  obtain ⟨bf, bv⟩ := fmul M vf vf (by rw [eV, abs_of_nonneg V0]; exact (VC.trans Chi).trans (zle (by norm_num)))
  rw [eC] at av
  rw [eV] at bv
  set a := M.mul_rn c c with ha
  set b := M.mul_rn v v with hb
  have a_lo : (1 - u) * C ≤ a.val := by
    rw [av]; exact rn_ge_of_normal M ((zle (by norm_num)).trans Clo)
  have a_hi : a.val ≤ (1 + u) * C := by
    rw [av]; exact rn_le_of_normal M ((zle (by norm_num)).trans Clo)
  have b_lo : (1 - u) * V - etaMin / 2 ≤ b.val := by rw [bv]; exact rn_ge M V0
  have b_hi : b.val ≤ (1 + u) * V + etaMin / 2 := by rw [bv]; exact rn_le M V0
  have a0 : 0 ≤ a.val := le_trans (mul_nonneg (by linarith) C0.le) a_lo
  have b0 : 0 ≤ b.val := by rw [bv]; exact rn_nonneg M V0
  have uCle : u * C ≤ C / 10 ^ 12 := by
    have := mul_le_mul_of_nonneg_right (show u ≤ 1 / 10 ^ 12 by linarith) C0.le; linarith
  have uV : (1 + u) * V ≤ (1 + u) * C := mul_le_mul_of_nonneg_left VC (by linarith)
  have e1 : (1 + u) * C = C + u * C := by ring
  have e2 : (1 + u) * V = V + u * V := by ring
  have e3 : (1 - u) * C = C - u * C := by ring
  have e4 : (1 - u) * V = V - u * V := by ring
  have uVC : u * V ≤ u * C := mul_le_mul_of_nonneg_left VC hu0.le
  have uV0 : 0 ≤ u * V := mul_nonneg hu0.le V0
  have uC0 : 0 ≤ u * C := mul_nonneg hu0.le C0.le
  have η0 : 0 ≤ etaMin := etaMin_nonneg
  have ab : |a.val - b.val| ≤ C + 2 * (u * C) := by
    rw [abs_le]; constructor <;> linarith
  obtain ⟨df, dv⟩ := fsub M af bf (ab.trans (by
    have : C + 2 * (u * C) ≤ 2 * 2 ^ (800 : ℤ) := by
      rw [two_mul ((2 : ℝ) ^ (800 : ℤ))]
      exact add_le_add Chi ((show 2 * (u * C) ≤ C by linarith).trans Chi)
    refine this.trans (le_trans (le_of_eq ?_) (zle (show (801 : ℤ) ≤ 1000 by norm_num)))
    rw [show (801 : ℤ) = 1 + 800 by norm_num, zpow_add₀ two_ne_zero, zpow_one]))
  change d.IsFin at df
  change d.val = M.rn (a.val - b.val) at dv
  have d_err : |d.val - (a.val - b.val)| ≤ u * |a.val - b.val| := by
    rw [dv, sub_eq_add_neg]
    exact rn_add_err M (isFloat64Unbounded_val af) (isFloat64Unbounded_neg (isFloat64Unbounded_val bf))
  have d_near : |d.val - (C - V)| ≤ 32 / 10 * (u * C) := by
    have h1 : u * |a.val - b.val| ≤ 101 / 100 * (u * C) := by
      have := mul_le_mul_of_nonneg_left ab hu0.le
      have h2 : u * (C + 2 * (u * C)) = u * C + 2 * u * (u * C) := by ring
      have h3 : 2 * u * (u * C) ≤ 1 / 100 * (u * C) :=
        mul_le_mul_of_nonneg_right (by linarith) uC0
      linarith
    have h4 := abs_le.1 (d_err.trans h1)
    rw [abs_le]
    constructor <;> linarith [h4.1, h4.2]
  obtain ⟨qf, q_lo, q_hi⟩ : (lit M (1 / 10 ^ 15)).IsFin ∧ 9006 / 1000 * u ≤ (lit M (1 / 10 ^ 15)).val ∧
      (lit M (1 / 10 ^ 15)).val ≤ 901 / 100 * u := by
    have h := lit_pm M (x := 1 / 10 ^ 15)
      (le_trans (zle (show (-1000 : ℤ) ≤ -60 by norm_num)) (by norm_num)) (by norm_num)
    exact ⟨h.1, le_trans (by unfold u; norm_num) h.2.1, h.2.2.trans (by unfold u; norm_num)⟩
  set q := lit M (1 / 10 ^ 15) with hq
  have q0 : 0 < q.val := lt_of_lt_of_le (mul_pos (by norm_num) hu0) q_lo
  have qlow : (2 : ℝ) ^ (-50 : ℤ) ≤ q.val := le_trans (by unfold u; norm_num [zpow_neg]) q_lo
  have qc_lo : (2 : ℝ) ^ (-450 : ℤ) ≤ q.val * c.val := by
    have := mul_le_mul qlow clo (zpos _).le q0.le
    rwa [z2 (c := -450) (by norm_num)] at this
  have qc_hi : q.val * c.val ≤ 2 ^ (400 : ℤ) := by
    have := mul_le_mul_of_nonneg_right (show q.val ≤ 1 by linarith) c0.le
    linarith
  obtain ⟨tf, tv⟩ := fmul M qf cf (by
    rw [abs_of_nonneg (mul_nonneg q0.le c0.le)]; exact qc_hi.trans (zle (by norm_num)))
  set t := M.mul_rn q c with ht
  have t_lo : (1 - u) * (q.val * c.val) ≤ t.val := by
    rw [tv]; exact rn_ge_of_normal M ((zle (by norm_num)).trans qc_lo)
  have t_hi : t.val ≤ (1 + u) * (q.val * c.val) := by
    rw [tv]; exact rn_le_of_normal M ((zle (by norm_num)).trans qc_lo)
  have t450 : (2 : ℝ) ^ (-451 : ℤ) ≤ t.val := by
    refine le_trans ?_ t_lo
    have := mul_le_mul (show 1 / 2 ≤ 1 - u by linarith) qc_lo (zpos _).le (by linarith)
    refine le_trans (le_of_eq ?_) this
    rw [show (-451 : ℤ) = -1 + -450 by norm_num, zpow_add₀ two_ne_zero, zpow_neg_one]; norm_num
  have t0 : 0 ≤ t.val := le_trans (zpos _).le t450
  have tc_lo : (2 : ℝ) ^ (-851 : ℤ) ≤ t.val * c.val := by
    have := mul_le_mul t450 clo (zpos _).le t0
    rwa [z2 (c := -851) (by norm_num)] at this
  have tc_hi : t.val * c.val ≤ 2 ^ (801 : ℤ) := by
    have h1 : t.val ≤ 2 ^ (401 : ℤ) := by
      have h2 := mul_le_mul (show 1 + u ≤ 2 by linarith) qc_hi (mul_nonneg q0.le c0.le) zero_le_two
      refine t_hi.trans (h2.trans (le_of_eq ?_))
      rw [show (401 : ℤ) = 1 + 400 by norm_num, zpow_add₀ two_ne_zero, zpow_one]
    have := mul_le_mul h1 chi c0.le (zpos _).le
    rwa [z2 (c := 801) (by norm_num)] at this
  obtain ⟨pf, pv⟩ := fmul M tf cf (by
    rw [abs_of_nonneg (mul_nonneg t0 c0.le)]; exact tc_hi.trans (zle (by norm_num)))
  change p.IsFin at pf
  change p.val = M.rn (t.val * c.val) at pv
  have p_lo : 9 * (u * C) ≤ p.val := by
    have h1 : (1 - u) * (t.val * c.val) ≤ p.val := by
      rw [pv]; exact rn_ge_of_normal M ((zle (by norm_num)).trans tc_lo)
    have h2 : (1 - u) * (q.val * c.val) * c.val ≤ t.val * c.val := mul_le_mul_of_nonneg_right t_lo c0.le
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 - u by linarith)
    refine le_trans ?_ (h3.trans h1)
    have e : (1 - u) * ((1 - u) * (q.val * c.val) * c.val) = (1 - u) ^ 2 * q.val * C := by rw [hC]; ring
    rw [e, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ C0.le
    refine le_trans ?_ (mul_le_mul_of_nonneg_left q_lo (sq_nonneg (1 - u)))
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hu0.le
    unfold u; norm_num
  have p_hi : p.val ≤ 902 / 100 * (u * C) := by
    have h1 : p.val ≤ (1 + u) * (t.val * c.val) := by
      rw [pv]; exact rn_le_of_normal M ((zle (by norm_num)).trans tc_lo)
    have h2 : t.val * c.val ≤ (1 + u) * (q.val * c.val) * c.val := mul_le_mul_of_nonneg_right t_hi c0.le
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 + u by linarith)).trans ?_)
    have e : (1 + u) * ((1 + u) * (q.val * c.val) * c.val) = (1 + u) ^ 2 * q.val * C := by rw [hC]; ring
    rw [e, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ C0.le
    refine (mul_le_mul_of_nonneg_left q_hi (sq_nonneg (1 + u))).trans ?_
    unfold u; norm_num
  have p0 : 0 ≤ p.val := le_trans (mul_nonneg (by norm_num) uC0) p_lo
  have dabs : |d.val| ≤ C + 4 * (u * C) := by
    have := abs_le.1 d_near
    rw [abs_le]; constructor <;> linarith [this.1, this.2]
  have Cbig : C + 14 * (u * C) ≤ 2 ^ (801 : ℤ) := by
    have : C + 14 * (u * C) ≤ 2 * 2 ^ (800 : ℤ) := by
      rw [two_mul ((2 : ℝ) ^ (800 : ℤ))]
      exact add_le_add Chi ((show 14 * (u * C) ≤ C by linarith).trans Chi)
    refine this.trans (le_of_eq ?_)
    rw [show (801 : ℤ) = 1 + 800 by norm_num, zpow_add₀ two_ne_zero, zpow_one]
  have sm : |d.val - p.val| ≤ C + 14 * (u * C) := by
    have := abs_le.1 dabs
    rw [abs_le]; constructor <;> linarith [this.1, this.2]
  have sp : |d.val + p.val| ≤ C + 14 * (u * C) := by
    have := abs_le.1 dabs
    rw [abs_le]; constructor <;> linarith [this.1, this.2]
  have i801 : (2 : ℝ) ^ (801 : ℤ) ≤ 2 ^ (1000 : ℤ) := zle (by norm_num)
  obtain ⟨mf, mv⟩ := fsub M df pf (sm.trans (Cbig.trans i801))
  obtain ⟨sf, sv⟩ := fadd M df pf (sp.trans (Cbig.trans i801))
  have uu : u * (C + 14 * (u * C)) ≤ 101 / 100 * (u * C) := by
    have h2 : u * (C + 14 * (u * C)) = u * C + 14 * u * (u * C) := by ring
    have h3 : 14 * u * (u * C) ≤ 1 / 100 * (u * C) := mul_le_mul_of_nonneg_right (by linarith) uC0
    linarith
  have du := isFloat64Unbounded_val df
  have pu := isFloat64Unbounded_val pf
  have m_err : |(M.sub_rn d p).val - (d.val - p.val)| ≤ 101 / 100 * (u * C) := by
    rw [mv, sub_eq_add_neg]
    refine (rn_add_err M du (isFloat64Unbounded_neg pu)).trans ?_
    rw [← sub_eq_add_neg]
    exact (mul_le_mul_of_nonneg_left sm hu0.le).trans uu
  have s_err : |(M.add_rn d p).val - (d.val + p.val)| ≤ 101 / 100 * (u * C) := by
    rw [sv]
    exact (rn_add_err M du pu).trans ((mul_le_mul_of_nonneg_left sp hu0.le).trans uu)
  have root : ∀ R : Float64Val, R.IsFin → 0 < R.val → R.val ≤ 2 ^ (801 : ℤ) →
      (M.sqrt_rn R).IsFin ∧ (1 - u) * Real.sqrt R.val ≤ (M.sqrt_rn R).val ∧
        (M.sqrt_rn R).val ≤ (1 + u) * Real.sqrt R.val := by
    intro R Rf R0 Rb
    have s_hi : Real.sqrt R.val ≤ 2 ^ (1000 : ℤ) := by
      rw [Real.sqrt_le_left (zpos _).le, sq, z2 (c := 2000) (by norm_num)]
      exact Rb.trans (zle (by norm_num))
    obtain ⟨f, v⟩ := fsqrt M Rf R0.le s_hi
    have s_lo : (2 : ℝ) ^ (-1022 : ℤ) ≤ Real.sqrt R.val := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [sq, z2 (c := -2044) (by norm_num)]
      have eta : etaMin ≤ R.val := by
        obtain ⟨n, hn⟩ := exists_int_mul_etaMin (isFloat64Unbounded_val Rf)
        have n0 : 0 < n := by
          rw [hn] at R0
          exact_mod_cast (pos_iff_pos_of_mul_pos R0).2 etaMin_pos
        rw [hn]
        exact le_mul_of_one_le_left etaMin_nonneg (by exact_mod_cast n0)
      refine le_trans ?_ eta
      rw [etaMin_eq]; exact zle (by norm_num)
    rw [v]
    exact ⟨f, rn_ge_of_normal M s_lo, rn_le_of_normal M s_lo⟩
  constructor
  · refine ⟨mf, fun R0 => ?_⟩
    have me := abs_le.1 m_err
    have de := abs_le.1 d_near
    have Rhi : (M.sub_rn d p).val ≤ C - V - 4 * (u * C) := by linarith [me.2, de.2]
    have Rb : (M.sub_rn d p).val ≤ 2 ^ (801 : ℤ) :=
      Rhi.trans ((show C - V - 4 * (u * C) ≤ C + 14 * (u * C) by linarith).trans Cbig)
    obtain ⟨f, lo, hi⟩ := root _ mf R0 Rb
    have s0 : 0 ≤ (M.sqrt_rn (M.sub_rn d p)).val :=
      le_trans (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) lo
    refine ⟨f, s0, Real.le_sqrt_of_sq_le ?_⟩
    have h1 := pow_le_pow_left₀ s0 hi 2
    rw [mul_pow, Real.sq_sqrt R0.le] at h1
    set R := (M.sub_rn d p).val with hR
    have RC : R ≤ C := by linarith
    have h2 : (1 + u) ^ 2 * R ≤ R + 3 * (u * C) := by
      have e : (1 + u) ^ 2 * R = R + (2 * u + u ^ 2) * R := by ring
      have h3 : (2 * u + u ^ 2) * R ≤ (3 * u) * C := by
        refine mul_le_mul ?_ RC R0.le (by linarith)
        have : u ^ 2 ≤ u := by
          rw [sq]; exact mul_le_of_le_one_right hu0.le (by linarith)
        linarith
      linarith
    linarith
  · have se := abs_le.1 s_err
    have de := abs_le.1 d_near
    have Rlo : C - V + 4 * (u * C) ≤ (M.add_rn d p).val := by linarith [se.1, de.1]
    have Rhi : (M.add_rn d p).val ≤ C + 14 * (u * C) := by linarith [se.2, de.2]
    have R0 : 0 < (M.add_rn d p).val := by
      have : 0 < u * C := mul_pos hu0 C0
      linarith
    obtain ⟨f, lo, hi⟩ := root _ sf R0 (Rhi.trans Cbig)
    have s0 : 0 ≤ (M.sqrt_rn (M.add_rn d p)).val :=
      le_trans (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) lo
    refine ⟨sf, R0, f, ?_, ?_⟩
    · rw [Real.sqrt_le_left s0]
      have h1 := pow_le_pow_left₀ (mul_nonneg (show 0 ≤ 1 - u by linarith) (Real.sqrt_nonneg _)) lo 2
      rw [mul_pow, Real.sq_sqrt R0.le] at h1
      set R := (M.add_rn d p).val with hR
      have h2 : R - 3 * (u * C) ≤ (1 - u) ^ 2 * R := by
        have e : (1 - u) ^ 2 * R = R - 2 * u * R + u ^ 2 * R := by ring
        have h3 : 2 * u * R ≤ 2 * u * (C + 14 * (u * C)) := mul_le_mul_of_nonneg_left Rhi (by linarith)
        have h4 : 2 * u * (C + 14 * (u * C)) = 2 * (u * (C + 14 * (u * C))) := by ring
        have h5 : 0 ≤ u ^ 2 * R := mul_nonneg (sq_nonneg _) R0.le
        linarith
      linarith
    · have h1 : Real.sqrt (M.add_rn d p).val ≤ 3 / 2 * c.val := by
        rw [Real.sqrt_le_left (by positivity)]
        have e : (3 / 2 * c.val) ^ 2 = 9 / 4 * C := by rw [hC]; ring
        rw [e]; linarith
      have h2 := mul_le_mul (show 1 + u ≤ 5 / 4 by linarith) h1 (Real.sqrt_nonneg _) (by norm_num)
      refine hi.trans (h2.trans ?_)
      have h3 : (2 : ℝ) ^ (401 : ℤ) = 2 * 2 ^ (400 : ℤ) := by
        rw [show (401 : ℤ) = 1 + 400 by norm_num, zpow_add₀ two_ne_zero, zpow_one]
      rw [h3]
      exact (show 5 / 4 * (3 / 2 * c.val) ≤ 2 * c.val by linarith).trans (mul_le_mul_of_nonneg_left chi zero_le_two)

/-! ### The choice of the two curves -/

private noncomputable def ext : Float64Val → EReal
  | .finite v _ => (v : EReal)
  | .posInf => ⊤
  | _ => ⊥

private lemma lt_ext {a b : Float64Val} (ha : a ≠ .nan) (hb : b ≠ .nan) : Float64Val.lt a b ↔ ext a < ext b := by
  cases a <;> cases b <;>
    simp [Float64Val.lt, ext, EReal.coe_lt_coe_iff, EReal.coe_lt_top, EReal.bot_lt_coe] at ha hb ⊢

private lemma maxBy_spec {α : Type} (key : α → Float64Val) :
    ∀ (l : List α) (best : α), (∀ x ∈ best :: l, key x ≠ .nan) →
      maxBy key best l ∈ best :: l ∧ ∀ x ∈ best :: l, ext (key x) ≤ ext (key (maxBy key best l)) := by
  intro l
  induction l with
  | nil => intro best _; simp [maxBy]
  | cons y l ih =>
    intro best h
    classical
    have hb := h best List.mem_cons_self
    have hy := h y (List.mem_cons_of_mem _ List.mem_cons_self)
    set c := (if Float64Val.lt (key best) (key y) then y else best) with hc
    have cm : c = y ∨ c = best := by
      rw [hc]; split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    have cge : ext (key best) ≤ ext (key c) ∧ ext (key y) ≤ ext (key c) := by
      rw [hc]; split_ifs with g
      · exact ⟨((lt_ext hb hy).1 g).le, le_rfl⟩
      · exact ⟨le_rfl, le_of_not_gt fun g' => g ((lt_ext hb hy).2 g')⟩
    have h' : ∀ x ∈ c :: l, key x ≠ .nan := by
      intro x hx
      rcases List.mem_cons.1 hx with e | e
      · rcases cm with f | f <;> rw [e, f]
        exacts [hy, hb]
      · exact h x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e))
    obtain ⟨m, ge⟩ := ih c h'
    have eq : maxBy key best (y :: l) = maxBy key c l := by rw [hc]; simp only [maxBy]
    rw [eq]
    refine ⟨?_, fun x hx => ?_⟩
    · rcases List.mem_cons.1 m with e | e
      · rw [e]
        rcases cm with f | f <;> rw [f]
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e)
    · have top := ge c List.mem_cons_self
      rcases List.mem_cons.1 hx with e | e
      · rw [e]; exact cge.1.trans top
      rcases List.mem_cons.1 e with e | e
      · rw [e]; exact cge.2.trans top
      · exact ge x (List.mem_cons_of_mem _ e)

private lemma minBy_mem {α : Type} (key : α → Float64Val) :
    ∀ (l : List α) (best : α), minBy key best l ∈ best :: l := by
  intro l
  induction l with
  | nil => intro best; simp [minBy]
  | cons y l ih =>
    intro best
    classical
    simp only [minBy]
    split_ifs
    · exact List.mem_cons_of_mem _ (ih y)
    · rcases List.mem_cons.1 (ih best) with e | e
      · rw [e]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e)

/-! ### The held values of the curves -/

private lemma flt_iff {v c : Float64Val} (hv : v.IsFin) (hc : c.IsFin) : NSOrbit.Rnd3a.flt v c ↔ v.val < c.val := by
  cases v <;> cases c <;> first | exact Iff.rfl | exact hv.elim | exact hc.elim

/-- `boundary_value` at a `v` with `0 <= v <= 2^401`: finite, or `-inf` for a circle that is not defined there. -/
private lemma bv_cases (M : ArithModel) {f : ℕ × Float64Val} {v : Float64Val} (kind : f.1 = 0 ∨ f.1 = 1 ∨ f.1 = 2)
    (cf : f.2.IsFin) (c0 : 0 ≤ f.2.val) (small : f.2.val ≤ (2 : ℝ) ^ (400 : ℤ))
    (circ : f.1 = 2 → (2 : ℝ) ^ (-400 : ℤ) ≤ f.2.val) (vf : v.IsFin) (v0 : 0 ≤ v.val)
    (vb : v.val ≤ (2 : ℝ) ^ (401 : ℤ)) :
    ((boundary_value M f.1 f.2 v).IsFin ∧ (f.1 = 2 → v.val < f.2.val)) ∨
      (f.1 = 2 ∧ boundary_value M f.1 f.2 v = .negInf) := by
  rcases kind with h | h | h
  · left
    refine ⟨?_, fun e => by rw [h] at e; exact absurd e (by norm_num)⟩
    simp only [boundary_value, h, if_pos]; exact cf
  · left
    refine ⟨?_, fun e => by rw [h] at e; exact absurd e (by norm_num)⟩
    have e : boundary_value M f.1 f.2 v = M.mul_rn f.2 v := by simp [boundary_value, h]
    rw [e]
    refine (fmul M cf vf ?_).1
    rw [abs_of_nonneg (mul_nonneg c0 v0)]
    have := mul_le_mul small vb v0 (zpos _).le
    rw [z2 (c := 801) (by norm_num)] at this
    exact this.trans (zle (by norm_num))
  · by_cases lt : v.val < f.2.val
    · left
      refine ⟨?_, fun _ => lt⟩
      rw [h]
      exact ((boundary_value.contract M f.2 v).2.2.2 cf vf v0 lt
        ((zle (by norm_num)).trans (circ h)) (small.trans (zle (by norm_num)))).1
    · right
      refine ⟨h, ?_⟩
      rw [h]
      refine (boundary_value.contract M f.2 v).2.2.1 fun g => lt ?_
      exact (lt_fin' vf cf).1 g

/-- The lower side of the gap: `-inf`, or not above the exact curve (up to one rounding of a line). -/
private lemma shifted_lower (M : ArithModel) {f : ℕ × Float64Val} {v : Float64Val}
    (kind : f.1 = 0 ∨ f.1 = 1 ∨ f.1 = 2) (cf : f.2.IsFin) (c0 : 0 ≤ f.2.val)
    (small : f.2.val ≤ (2 : ℝ) ^ (400 : ℤ)) (circ : f.1 = 2 → (2 : ℝ) ^ (-400 : ℤ) ≤ f.2.val) (vf : v.IsFin)
    (v0 : 0 ≤ v.val) (vb : v.val ≤ (2 : ℝ) ^ (400 : ℤ)) (def_ : f.1 = 2 → v.val ≤ f.2.val) :
    boundary_value_shifted M f.1 f.2 v false = .negInf ∨
      ((boundary_value_shifted M f.1 f.2 v false).IsFin ∧ 0 ≤ (boundary_value_shifted M f.1 f.2 v false).val ∧
        (boundary_value_shifted M f.1 f.2 v false).val ≤ (1 + u) * pieces.curveValue f v.val + etaMin ∧
        (boundary_value_shifted M f.1 f.2 v false).val ≤ (2 : ℝ) ^ (801 : ℤ)) := by
  have hu0 := u_pos
  have hu := u_small
  have η0 : 0 ≤ etaMin := etaMin_nonneg
  have i801 : (2 : ℝ) ^ (400 : ℤ) ≤ 2 ^ (801 : ℤ) := zle (by norm_num)
  rcases kind with h | h | h
  · right
    have e : boundary_value_shifted M f.1 f.2 v false = f.2 := by simp [boundary_value_shifted, boundary_value, h]
    have cv : pieces.curveValue f v.val = f.2.val := by simp [pieces.curveValue, h]
    rw [e, cv]
    have : f.2.val ≤ (1 + u) * f.2.val := le_mul_of_one_le_left c0 (by linarith)
    exact ⟨cf, c0, by linarith, small.trans i801⟩
  · right
    have e : boundary_value_shifted M f.1 f.2 v false = M.mul_rn f.2 v := by
      simp [boundary_value_shifted, boundary_value, h]
    have cv : pieces.curveValue f v.val = f.2.val * v.val := by simp [pieces.curveValue, h]
    have p0 := mul_nonneg c0 v0
    have pb : f.2.val * v.val ≤ 2 ^ (800 : ℤ) := by
      have := mul_le_mul small vb v0 (zpos _).le
      rwa [z2 (c := 800) (by norm_num)] at this
    obtain ⟨m, mv⟩ := fmul M cf vf (by rw [abs_of_nonneg p0]; exact pb.trans (zle (by norm_num)))
    rw [e, cv]
    refine ⟨m, by rw [mv]; exact rn_nonneg M p0, ?_, ?_⟩
    · rw [mv]
      have := rn_le M p0
      linarith
    · rw [mv]; exact rn_le_of_le M (isFloat64Unbounded_zpow (by norm_num)) (pb.trans (zle (by norm_num)))
  · have vc := def_ h
    obtain ⟨⟨mf, lo⟩, -⟩ := shifted_circle M cf vf v0 vc (circ h) small
    have e : boundary_value_shifted M f.1 f.2 v false =
        (open Classical in
          if Float64Val.lt float64Zero (M.sub_rn (M.sub_rn (M.mul_rn f.2 f.2) (M.mul_rn v v))
              (M.mul_rn (M.mul_rn (lit M (1 / 10 ^ 15)) f.2) f.2)) then
            M.sqrt_rn (M.sub_rn (M.sub_rn (M.mul_rn f.2 f.2) (M.mul_rn v v))
              (M.mul_rn (M.mul_rn (lit M (1 / 10 ^ 15)) f.2) f.2))
          else .negInf) := by
      simp [boundary_value_shifted, h]
    have cv : pieces.curveValue f v.val = Real.sqrt (f.2.val ^ 2 - v.val ^ 2) := by
      simp [pieces.curveValue, h]
    rw [e, cv]
    classical
    split_ifs with pos
    swap
    · exact Or.inl rfl
    right
    have zf : float64Zero.IsFin := trivial
    have R0 := (lt_fin' zf mf).1 pos
    rw [val_float64Zero] at R0
    obtain ⟨sf, s0, sle⟩ := lo R0
    refine ⟨sf, s0, ?_, ?_⟩
    · have := Real.sqrt_nonneg (f.2.val ^ 2 - v.val ^ 2)
      have h2 : Real.sqrt (f.2.val ^ 2 - v.val ^ 2) ≤ (1 + u) * Real.sqrt (f.2.val ^ 2 - v.val ^ 2) :=
        le_mul_of_one_le_left this (by linarith)
      linarith
    · refine sle.trans (le_trans ?_ (small.trans i801))
      rw [Real.sqrt_le_left c0]
      linarith [sq_nonneg v.val]

/-- The upper side of the gap: finite and not below the exact curve (up to one rounding of a line). -/
private lemma shifted_upper (M : ArithModel) {f : ℕ × Float64Val} {v : Float64Val}
    (kind : f.1 = 0 ∨ f.1 = 1 ∨ f.1 = 2) (cf : f.2.IsFin) (c0 : 0 ≤ f.2.val)
    (small : f.2.val ≤ (2 : ℝ) ^ (400 : ℤ)) (circ : f.1 = 2 → (2 : ℝ) ^ (-400 : ℤ) ≤ f.2.val) (vf : v.IsFin)
    (v0 : 0 ≤ v.val) (vb : v.val ≤ (2 : ℝ) ^ (400 : ℤ)) (def_ : f.1 = 2 → v.val ≤ f.2.val) :
    (boundary_value_shifted M f.1 f.2 v true).IsFin ∧ 0 ≤ (boundary_value_shifted M f.1 f.2 v true).val ∧
      (1 - u) * pieces.curveValue f v.val - etaMin ≤ (boundary_value_shifted M f.1 f.2 v true).val ∧
      (boundary_value_shifted M f.1 f.2 v true).val ≤ (2 : ℝ) ^ (801 : ℤ) := by
  have hu0 := u_pos
  have hu := u_small
  have η0 : 0 ≤ etaMin := etaMin_nonneg
  have i801 : (2 : ℝ) ^ (400 : ℤ) ≤ 2 ^ (801 : ℤ) := zle (by norm_num)
  rcases kind with h | h | h
  · have e : boundary_value_shifted M f.1 f.2 v true = f.2 := by simp [boundary_value_shifted, boundary_value, h]
    have cv : pieces.curveValue f v.val = f.2.val := by simp [pieces.curveValue, h]
    rw [e, cv]
    have : (1 - u) * f.2.val ≤ f.2.val := mul_le_of_le_one_left c0 (by linarith)
    exact ⟨cf, c0, by linarith, small.trans i801⟩
  · have e : boundary_value_shifted M f.1 f.2 v true = M.mul_rn f.2 v := by
      simp [boundary_value_shifted, boundary_value, h]
    have cv : pieces.curveValue f v.val = f.2.val * v.val := by simp [pieces.curveValue, h]
    have p0 := mul_nonneg c0 v0
    have pb : f.2.val * v.val ≤ 2 ^ (800 : ℤ) := by
      have := mul_le_mul small vb v0 (zpos _).le
      rwa [z2 (c := 800) (by norm_num)] at this
    obtain ⟨m, mv⟩ := fmul M cf vf (by rw [abs_of_nonneg p0]; exact pb.trans (zle (by norm_num)))
    rw [e, cv]
    refine ⟨m, by rw [mv]; exact rn_nonneg M p0, ?_, ?_⟩
    · rw [mv]
      have := rn_ge M p0
      linarith
    · rw [mv]; exact rn_le_of_le M (isFloat64Unbounded_zpow (by norm_num)) (pb.trans (zle (by norm_num)))
  · have vc := def_ h
    obtain ⟨-, sf, R0, f', ge, le401⟩ := shifted_circle M cf vf v0 vc (circ h) small
    have e : boundary_value_shifted M f.1 f.2 v true =
        M.sqrt_rn (M.add_rn (M.sub_rn (M.mul_rn f.2 f.2) (M.mul_rn v v))
          (M.mul_rn (M.mul_rn (lit M (1 / 10 ^ 15)) f.2) f.2)) := by
      have zf : float64Zero.IsFin := trivial
      have pos := (lt_fin' zf sf).2 (by rwa [val_float64Zero])
      unfold boundary_value_shifted
      rw [if_neg (show ¬ f.1 < 2 by omega)]
      exact if_pos pos
    have cv : pieces.curveValue f v.val = Real.sqrt (f.2.val ^ 2 - v.val ^ 2) := by
      simp [pieces.curveValue, h]
    rw [e, cv]
    have s0 := Real.sqrt_nonneg (f.2.val ^ 2 - v.val ^ 2)
    refine ⟨f', s0.trans ge, ?_, le401.trans (zle (by norm_num))⟩
    have : (1 - u) * Real.sqrt (f.2.val ^ 2 - v.val ^ 2) ≤ Real.sqrt (f.2.val ^ 2 - v.val ^ 2) :=
      mul_le_of_le_one_left s0 (by linarith)
    linarith

/-! ### `gap(v) > tol` implies `lo(v) > hi(v)` -/

private lemma tol_bounds (M : ArithModel) {r2 z2' : Float64Val} (rf : r2.IsFin) (zf : z2'.IsFin)
    (lo : (2 : ℝ) ^ (-100 : ℤ) ≤ r2.val + z2'.val) (hi : r2.val + z2'.val ≤ 2 ^ (100 : ℤ)) :
    (pieces.tol M r2 z2').IsFin ∧ 999 / 1000 * (1 / 10 ^ 13) * (r2.val + z2'.val) ≤ (pieces.tol M r2 z2').val := by
  have hu0 := u_pos
  have hu := u_small
  set S := r2.val + z2'.val with hS
  have S0 : 0 < S := lt_of_lt_of_le (zpos _) lo
  obtain ⟨sf, sv⟩ := fadd M rf zf (by rw [← hS, abs_of_pos S0]; exact hi.trans (zle (by norm_num)))
  rw [← hS] at sv
  have s_lo : (1 - u) * S ≤ (M.add_rn r2 z2').val := by
    rw [sv]; exact rn_ge_of_normal M ((zle (by norm_num)).trans lo)
  have s_hi : (M.add_rn r2 z2').val ≤ (1 + u) * S := by
    rw [sv]; exact rn_le_of_normal M ((zle (by norm_num)).trans lo)
  have s0 : 0 ≤ (M.add_rn r2 z2').val := le_trans (mul_nonneg (by linarith) S0.le) s_lo
  obtain ⟨kf, k_lo, k_hi⟩ : (lit M (1 / 10 ^ 13)).IsFin ∧ (1 - u) * (1 / 10 ^ 13) ≤ (lit M (1 / 10 ^ 13)).val ∧
      (lit M (1 / 10 ^ 13)).val ≤ (1 + u) * (1 / 10 ^ 13) := by
    have h := lit_pm M (x := 1 / 10 ^ 13)
      (le_trans (zle (show (-1000 : ℤ) ≤ -60 by norm_num)) (by norm_num)) (by norm_num)
    exact ⟨h.1, h.2.1, h.2.2⟩
  have k0 : 0 ≤ (lit M (1 / 10 ^ 13)).val := le_trans (mul_nonneg (by linarith) (by norm_num)) k_lo
  have prod_lo : (1 - u) * (1 / 10 ^ 13) * ((1 - u) * S) ≤ (lit M (1 / 10 ^ 13)).val * (M.add_rn r2 z2').val :=
    mul_le_mul k_lo s_lo (mul_nonneg (by linarith) S0.le) k0
  have prod_n : (2 : ℝ) ^ (-1022 : ℤ) ≤ (lit M (1 / 10 ^ 13)).val * (M.add_rn r2 z2').val := by
    refine le_trans ?_ prod_lo
    have h1 : (2 : ℝ) ^ (-60 : ℤ) ≤ (1 - u) * (1 / 10 ^ 13) * (1 - u) := by unfold u; norm_num [zpow_neg]
    have h2 := mul_le_mul h1 lo (zpos _).le (mul_nonneg (mul_nonneg (by linarith) (by norm_num)) (by linarith))
    rw [z2 (c := -160) (by norm_num)] at h2
    refine (zle (by norm_num)).trans (h2.trans (le_of_eq (by ring)))
  have prod_hi : (lit M (1 / 10 ^ 13)).val * (M.add_rn r2 z2').val ≤ 2 ^ (101 : ℤ) := by
    have h1 : (lit M (1 / 10 ^ 13)).val ≤ 1 := k_hi.trans (by unfold u; norm_num)
    have h2 : (M.add_rn r2 z2').val ≤ 2 ^ (101 : ℤ) := by
      have h3 := mul_le_mul (show 1 + u ≤ 2 by linarith) hi S0.le zero_le_two
      refine s_hi.trans (h3.trans (le_of_eq ?_))
      rw [show (101 : ℤ) = 1 + 100 by norm_num, zpow_add₀ two_ne_zero, zpow_one]
    have := mul_le_mul h1 h2 s0 zero_le_one
    rwa [one_mul] at this
  obtain ⟨tf, tv⟩ := fmul M kf sf (by
    rw [abs_of_nonneg (mul_nonneg k0 s0)]; exact prod_hi.trans (zle (by norm_num)))
  refine ⟨tf, ?_⟩
  unfold pieces.tol
  rw [tv]
  refine le_trans ?_ (rn_ge_of_normal M prod_n)
  have h := mul_le_mul_of_nonneg_left prod_lo (show 0 ≤ 1 - u by linarith)
  refine le_trans ?_ h
  have e : (1 - u) * ((1 - u) * (1 / 10 ^ 13) * ((1 - u) * S)) = (1 - u) ^ 3 * (1 / 10 ^ 13) * S := by ring
  rw [e]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by norm_num)) S0.le
  unfold u; norm_num

private lemma gap_spec (M : ArithModel) {r2 z2' tl : Float64Val} {lo hi : ℕ × Float64Val} {v : Float64Val}
    (rf : r2.IsFin) (zf : z2'.IsFin) (Slo : (2 : ℝ) ^ (-100 : ℤ) ≤ r2.val + z2'.val)
    (Shi : r2.val + z2'.val ≤ 2 ^ (100 : ℤ)) (htl : tl = pieces.tol M r2 z2')
    (lk : lo.1 = 0 ∨ lo.1 = 1 ∨ lo.1 = 2) (lf : lo.2.IsFin) (l0 : 0 ≤ lo.2.val)
    (ls : lo.2.val ≤ (2 : ℝ) ^ (400 : ℤ)) (lc : lo.1 = 2 → (2 : ℝ) ^ (-400 : ℤ) ≤ lo.2.val)
    (hk : hi.1 = 0 ∨ hi.1 = 1 ∨ hi.1 = 2) (hf : hi.2.IsFin) (h0 : 0 ≤ hi.2.val)
    (hs : hi.2.val ≤ (2 : ℝ) ^ (400 : ℤ)) (hc : hi.1 = 2 → (2 : ℝ) ^ (-400 : ℤ) ≤ hi.2.val)
    (vf : v.IsFin) (v0 : 0 ≤ v.val) (vb : v.val ≤ (2 : ℝ) ^ (400 : ℤ))
    (ld : lo.1 = 2 → v.val ≤ lo.2.val) (hd : hi.1 = 2 → v.val ≤ hi.2.val)
    (bound : pieces.curveValue lo v.val ≤ 2001 / 10 * (r2.val + z2'.val)) :
    (gap M lo hi v = .negInf ∨ (gap M lo hi v).IsFin) ∧
      (Float64Val.lt tl (gap M lo hi v) → pieces.curveValue hi v.val < pieces.curveValue lo v.val) := by
  have hu0 := u_pos
  have hu := u_small
  have η0 : 0 ≤ etaMin := etaMin_nonneg
  set S := r2.val + z2'.val with hS
  have S0 : 0 < S := lt_of_lt_of_le (zpos _) Slo
  obtain ⟨tf, tlo⟩ := tol_bounds M rf zf Slo Shi
  rw [← htl, ← hS] at tlo
  rw [← htl] at tf
  have t0 : 0 ≤ tl.val := le_trans (mul_nonneg (by norm_num) S0.le) tlo
  have low := shifted_lower M lk lf l0 ls lc vf v0 vb ld
  obtain ⟨af, a0, a_lo, a_hi⟩ := shifted_upper M hk hf h0 hs hc vf v0 vb hd
  set below := boundary_value_shifted M lo.1 lo.2 v false with hbe
  set above := boundary_value_shifted M hi.1 hi.2 v true with hab
  have eg : gap M lo hi v = (open Classical in if below = .negInf then .negInf else M.sub_rn below above) := rfl
  rcases low with neg | ⟨bf, b0, b_up, b_hi⟩
  · rw [eg, if_pos neg]
    exact ⟨Or.inl rfl, fun g => by cases tl <;> exact g.elim⟩
  have nn : below ≠ .negInf := fun e => by rw [e] at bf; exact bf.elim
  rw [eg, if_neg nn]
  have diff : |below.val - above.val| ≤ 2 ^ (801 : ℤ) := by
    rw [abs_le]; constructor <;> linarith
  obtain ⟨gf, gv⟩ := fsub M bf af (diff.trans (zle (by norm_num)))
  refine ⟨Or.inr gf, fun g => ?_⟩
  have lt := (lt_fin' tf gf).1 g
  rw [gv] at lt
  set d := below.val - above.val with hdd
  have dpos : 0 < d := by
    by_contra h
    have := rn_nonpos M (le_of_not_gt h)
    linarith
  have err : |M.rn d - d| ≤ u * |d| := by
    rw [hdd, sub_eq_add_neg]
    exact rn_add_err M (isFloat64Unbounded_val bf) (isFloat64Unbounded_neg (isFloat64Unbounded_val af))
  rw [abs_of_pos dpos, abs_le] at err
  have d_lo : 998 / 1000 * (1 / 10 ^ 13) * S ≤ d := by
    have h1 : 999 / 1000 * (1 / 10 ^ 13) * S ≤ (1 + u) * d := by linarith [err.2]
    have h2 : (1 + u) * (998 / 1000 * (1 / 10 ^ 13) * S) ≤ 999 / 1000 * (1 / 10 ^ 13) * S := by
      have e : (1 + u) * (998 / 1000 * (1 / 10 ^ 13) * S) = ((1 + u) * (998 / 1000) * (1 / 10 ^ 13)) * S := by ring
      rw [e]
      refine mul_le_mul_of_nonneg_right ?_ S0.le
      unfold u; norm_num
    exact le_of_mul_le_mul_left (h2.trans h1) (by linarith)
  set L := pieces.curveValue lo v.val with hL
  set H := pieces.curveValue hi v.val with hH
  have L0 : 0 ≤ L := by
    rw [hL]; unfold pieces.curveValue
    split_ifs
    · exact l0
    · exact mul_nonneg l0 v0
    · exact Real.sqrt_nonneg _
  have H0 : 0 ≤ H := by
    rw [hH]; unfold pieces.curveValue
    split_ifs
    · exact h0
    · exact mul_nonneg h0 v0
    · exact Real.sqrt_nonneg _
  have eta : etaMin ≤ u * S := by
    refine le_trans (eta_le (-100) (by norm_num)) (mul_le_mul_of_nonneg_left Slo hu0.le)
  have uS : 0 ≤ u * S := mul_nonneg hu0.le S0.le
  have uS' : u * S ≤ S / 10 ^ 12 := by
    have := mul_le_mul_of_nonneg_right (show u ≤ 1 / 10 ^ 12 by linarith) S0.le; linarith
  have uL : u * L ≤ 2001 / 10 * (u * S) := by
    have := mul_le_mul_of_nonneg_left bound hu0.le; linarith
  have below_hi : below.val ≤ 2001 / 10 * S + 201 * (u * S) + etaMin := by
    have e : (1 + u) * L = L + u * L := by ring
    linarith
  have H_hi : H ≤ 2002 / 10 * S := by
    have h1 : (1 - u) * H ≤ 2001 / 10 * S + 201 * (u * S) + 2 * etaMin := by linarith
    have h2 : 2001 / 10 * S + 201 * (u * S) + 2 * etaMin ≤ (1 - u) * (2002 / 10 * S) := by
      have e : (1 - u) * (2002 / 10 * S) = 2002 / 10 * S - 2002 / 10 * (u * S) := by ring
      linarith
    exact le_of_mul_le_mul_left (h1.trans h2) (by linarith)
  have uH : u * H ≤ 2002 / 10 * (u * S) := by
    have := mul_le_mul_of_nonneg_left H_hi hu0.le; linarith
  have key : d - u * (L + H) - 2 * etaMin ≤ L - H := by
    have e1 : (1 + u) * L = L + u * L := by ring
    have e2 : (1 - u) * H = H - u * H := by ring
    have e3 : u * (L + H) = u * L + u * H := by ring
    linarith
  have fin : 404 * (u * S) < 998 / 1000 * (1 / 10 ^ 13) * S := by
    have e : 404 * (u * S) = (404 * u) * S := by ring
    rw [e]
    refine mul_lt_mul_of_pos_right ?_ S0
    unfold u; norm_num
  have e3 : u * (L + H) = u * L + u * H := by ring
  linarith

/-! ### `lo - hi` is monotone -/

private lemma circle_anti {c x y : ℝ} (x0 : 0 ≤ x) (xy : x ≤ y) : Real.sqrt (c ^ 2 - y ^ 2) ≤ Real.sqrt (c ^ 2 - x ^ 2) :=
  Real.sqrt_le_sqrt (sub_le_sub_left (pow_le_pow_left₀ x0 xy 2) _)

private lemma sqrt_concave {A B d : ℝ} (B0 : 0 ≤ B) (BA : B ≤ A) (d0 : 0 ≤ d) :
    Real.sqrt (A + d) + Real.sqrt B ≤ Real.sqrt (B + d) + Real.sqrt A := by
  have A0 : 0 ≤ A := B0.trans BA
  have m : Real.sqrt (A + d) * Real.sqrt B ≤ Real.sqrt (B + d) * Real.sqrt A := by
    rw [← Real.sqrt_mul (add_nonneg A0 d0), ← Real.sqrt_mul (add_nonneg B0 d0)]
    refine Real.sqrt_le_sqrt ?_
    have := mul_le_mul_of_nonneg_left BA d0
    nlinarith
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
  rw [add_sq, add_sq, Real.sq_sqrt (add_nonneg A0 d0), Real.sq_sqrt B0, Real.sq_sqrt (add_nonneg B0 d0),
    Real.sq_sqrt A0]
  linarith

private lemma two_circles {i o x y : ℝ} (x0 : 0 ≤ x) (xy : x ≤ y) (yi : y ≤ i) (io : i ≤ o) :
    Real.sqrt (i ^ 2 - y ^ 2) - Real.sqrt (o ^ 2 - y ^ 2) ≤
      Real.sqrt (i ^ 2 - x ^ 2) - Real.sqrt (o ^ 2 - x ^ 2) := by
  have y0 : 0 ≤ y := x0.trans xy
  have h1 : y ^ 2 ≤ i ^ 2 := pow_le_pow_left₀ y0 yi 2
  have h2 : i ^ 2 ≤ o ^ 2 := pow_le_pow_left₀ (y0.trans yi) io 2
  have h3 : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ x0 xy 2
  have := sqrt_concave (A := o ^ 2 - y ^ 2) (B := i ^ 2 - y ^ 2) (d := y ^ 2 - x ^ 2) (by linarith)
    (by linarith) (by linarith)
  rw [show o ^ 2 - y ^ 2 + (y ^ 2 - x ^ 2) = o ^ 2 - x ^ 2 by ring,
    show i ^ 2 - y ^ 2 + (y ^ 2 - x ^ 2) = i ^ 2 - x ^ 2 by ring] at this
  linarith

private lemma monotone_gap {lo hi : ℕ × Float64Val} {a b : ℝ} (a0 : 0 ≤ a)
    (lk : lo.1 = 0 ∨ lo.1 = 1 ∨ lo.1 = 2) (l0 : 0 ≤ lo.2.val)
    (hk : hi.1 = 0 ∨ hi.1 = 1 ∨ hi.1 = 2) (h0 : 0 ≤ hi.2.val)
    (ld : lo.1 = 2 → b ≤ lo.2.val) (io : lo.1 = 2 → hi.1 = 2 → lo.2.val ≤ hi.2.val)
    {p q v : ℝ} (ap : a ≤ p) (qb : q ≤ b) (pv : p ≤ v) (vq : v ≤ q)
    (gp : pieces.curveValue hi p < pieces.curveValue lo p)
    (gq : pieces.curveValue hi q < pieces.curveValue lo q) :
    pieces.curveValue hi v < pieces.curveValue lo v := by
  have p0 : 0 ≤ p := a0.trans ap
  have v00 : 0 ≤ v := p0.trans pv
  have vb : v ≤ b := vq.trans qb
  have mono : (∀ x y : ℝ, p ≤ x → x ≤ y → y ≤ q →
        pieces.curveValue lo x - pieces.curveValue hi x ≤ pieces.curveValue lo y - pieces.curveValue hi y) ∨
      (∀ x y : ℝ, p ≤ x → x ≤ y → y ≤ q →
        pieces.curveValue lo y - pieces.curveValue hi y ≤ pieces.curveValue lo x - pieces.curveValue hi x) := by
    have c0 : ∀ f : ℕ × Float64Val, f.1 = 0 → ∀ x, pieces.curveValue f x = f.2.val := fun f h x => by
      simp [pieces.curveValue, h]
    have c1 : ∀ f : ℕ × Float64Val, f.1 = 1 → ∀ x, pieces.curveValue f x = f.2.val * x := fun f h x => by
      simp [pieces.curveValue, h]
    have c2 : ∀ f : ℕ × Float64Val, f.1 = 2 → ∀ x, pieces.curveValue f x = Real.sqrt (f.2.val ^ 2 - x ^ 2) :=
      fun f h x => by simp [pieces.curveValue, h]
    rcases lk with l | l | l <;> rcases hk with h | h | h
    · exact Or.inl fun x y _ _ _ => by rw [c0 lo l, c0 lo l, c0 hi h, c0 hi h]
    · refine Or.inr fun x y _ xy _ => ?_
      rw [c0 lo l, c0 lo l, c1 hi h, c1 hi h]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left xy h0) _
    · refine Or.inl fun x y px xy _ => ?_
      rw [c0 lo l, c0 lo l, c2 hi h, c2 hi h]
      exact sub_le_sub_left (circle_anti (p0.trans px) xy) _
    · refine Or.inl fun x y _ xy _ => ?_
      rw [c1 lo l, c1 lo l, c0 hi h, c0 hi h]
      exact sub_le_sub_right (mul_le_mul_of_nonneg_left xy l0) _
    · rcases le_total hi.2.val lo.2.val with s | s
      · refine Or.inl fun x y _ xy _ => ?_
        rw [c1 lo l, c1 lo l, c1 hi h, c1 hi h]
        have := mul_le_mul_of_nonneg_left xy (sub_nonneg.2 s)
        linarith
      · refine Or.inr fun x y _ xy _ => ?_
        rw [c1 lo l, c1 lo l, c1 hi h, c1 hi h]
        have := mul_le_mul_of_nonneg_left xy (sub_nonneg.2 s)
        linarith
    · refine Or.inl fun x y px xy _ => ?_
      rw [c1 lo l, c1 lo l, c2 hi h, c2 hi h]
      exact sub_le_sub (mul_le_mul_of_nonneg_left xy l0) (circle_anti (p0.trans px) xy)
    · refine Or.inr fun x y px xy _ => ?_
      rw [c2 lo l, c2 lo l, c0 hi h, c0 hi h]
      exact sub_le_sub_right (circle_anti (p0.trans px) xy) _
    · refine Or.inr fun x y px xy _ => ?_
      rw [c2 lo l, c2 lo l, c1 hi h, c1 hi h]
      exact sub_le_sub (circle_anti (p0.trans px) xy) (mul_le_mul_of_nonneg_left xy h0)
    · refine Or.inr fun x y px xy yq => ?_
      rw [c2 lo l, c2 lo l, c2 hi h, c2 hi h]
      exact two_circles (p0.trans px) xy ((yq.trans qb).trans (ld l)) (io l h)
  have pq : p ≤ q := pv.trans vq
  rcases mono with m | m
  · have := m p v le_rfl pv vq
    linarith
  · have := m v q pv vq le_rfl
    linarith

/-! ### The crossing of the lower line with the inner circle -/

private lemma half_exact (M : ArithModel) {x d : ℝ} (hx : x = M.rn d) (lo : (2 : ℝ) ^ (-1000 : ℤ) ≤ x)
    (_ : True) : M.rn (x / 2) = x / 2 := by
  have h := M.rn_mem d
  rw [← hx] at h
  have pos : 0 < x := lt_of_lt_of_le (zpos _) lo
  have big : (2 : ℝ) ^ (-1022 : ℤ) ≤ x / 2 := by
    have e : (2 : ℝ) ^ (-1022 : ℤ) * 2 = 2 ^ (-1021 : ℤ) := by
      rw [show (-1021 : ℤ) = -1022 + 1 by norm_num, zpow_add₀ two_ne_zero, zpow_one]
    rw [le_div_iff₀ two_pos, e]
    exact (zle (by norm_num)).trans lo
  exact rn_of_unbounded M (half_unbounded h big)

private lemma line_circle (M : ArithModel) {s c : Float64Val} (sf : s.IsFin) (s0 : 0 ≤ s.val)
    (sb : s.val ≤ (2 : ℝ) ^ (400 : ℤ)) (cf : c.IsFin) (clo : (2 : ℝ) ^ (-400 : ℤ) ≤ c.val)
    (chi : c.val ≤ (2 : ℝ) ^ (400 : ℤ)) :
    let v0 := M.div_rn c (M.sqrt_rn (M.add_rn float64One (M.mul_rn s s)))
    v0.IsFin ∧ (2 : ℝ) ^ (-801 : ℤ) ≤ v0.val ∧ ∀ m : Float64Val, m.IsFin → 0 ≤ m.val → m.val < c.val →
      (M.mul_rn s m).val ≤ (M.sqrt_rn (M.sub_rn (M.mul_rn c c) (M.mul_rn m m))).val →
      m.val ≤ (1 + 12 * u) * v0.val := by
  intro v0
  have hu0 := u_pos
  have hu := u_small
  have η0 : 0 ≤ etaMin := etaMin_nonneg
  have c0 : 0 < c.val := lt_of_lt_of_le (zpos _) clo
  have S0 : 0 ≤ s.val ^ 2 := sq_nonneg _
  have Sb : s.val ^ 2 ≤ 2 ^ (800 : ℤ) := by
    have := pow_le_pow_left₀ s0 sb 2
    refine this.trans (le_of_eq ?_)
    rw [sq, z2 (c := 800) (by norm_num)]
  have ss : s.val * s.val = s.val ^ 2 := (sq _).symm
  obtain ⟨pf, pv⟩ := fmul M sf sf (by rw [ss, abs_of_nonneg S0]; exact Sb.trans (zle (by norm_num)))
  rw [ss] at pv
  have p0 : 0 ≤ (M.mul_rn s s).val := by rw [pv]; exact rn_nonneg M S0
  have pb : (M.mul_rn s s).val ≤ 2 ^ (800 : ℤ) := by
    rw [pv]; exact rn_le_of_le M (isFloat64Unbounded_zpow (by norm_num)) Sb
  have p_hi : (M.mul_rn s s).val ≤ (1 + u) * s.val ^ 2 + etaMin / 2 := by rw [pv]; exact rn_le M S0
  have one : float64One.IsFin := trivial
  have tb : (1 : ℝ) + (M.mul_rn s s).val ≤ 2 ^ (801 : ℤ) := by
    have e : (2 : ℝ) ^ (801 : ℤ) = 2 * 2 ^ (800 : ℤ) := by
      rw [show (801 : ℤ) = 1 + 800 by norm_num, zpow_add₀ two_ne_zero, zpow_one]
    have : (1 : ℝ) ≤ 2 ^ (800 : ℤ) := by
      have := zle (show (0 : ℤ) ≤ 800 by norm_num)
      rwa [zpow_zero] at this
    rw [e, two_mul ((2 : ℝ) ^ (800 : ℤ))]
    exact add_le_add this pb
  obtain ⟨tf, tv⟩ := fadd M one pf (by
    rw [val_float64One, abs_of_nonneg (by linarith)]; exact tb.trans (zle (by norm_num)))
  rw [val_float64One] at tv
  set t := M.add_rn float64One (M.mul_rn s s) with ht
  have t1 : 1 ≤ t.val := by
    rw [tv]; exact le_rn_of_le M isFloat64Unbounded_one (le_add_of_nonneg_right p0)
  have tb' : t.val ≤ 2 ^ (801 : ℤ) := by
    rw [tv]; exact rn_le_of_le M (isFloat64Unbounded_zpow (by norm_num)) tb
  have t_hi : t.val ≤ (1 + u) * (1 + (M.mul_rn s s).val) := by
    rw [tv]
    refine rn_le_of_normal M (le_trans ?_ (le_add_of_nonneg_right p0))
    have := zle (show (-1022 : ℤ) ≤ 0 by norm_num)
    rwa [zpow_zero] at this
  have rt1 : 1 ≤ Real.sqrt t.val := by
    rw [Real.le_sqrt zero_le_one (le_trans zero_le_one t1), one_pow]; exact t1
  have rtb : Real.sqrt t.val ≤ 2 ^ (401 : ℤ) := by
    rw [Real.sqrt_le_left (zpos _).le, sq, z2 (c := 802) (by norm_num)]
    exact tb'.trans (zle (by norm_num))
  obtain ⟨qf, qv⟩ := fsqrt M tf (le_trans zero_le_one t1) (rtb.trans (zle (by norm_num)))
  set q := M.sqrt_rn t with hq
  have q1 : 1 ≤ q.val := by rw [qv]; exact le_rn_of_le M isFloat64Unbounded_one rt1
  have qb : q.val ≤ 2 ^ (401 : ℤ) := by
    rw [qv]; exact rn_le_of_le M (isFloat64Unbounded_zpow (by norm_num)) rtb
  have q_hi : q.val ≤ (1 + u) * Real.sqrt t.val := by
    rw [qv]
    refine rn_le_of_normal M (le_trans ?_ rt1)
    have := zle (show (-1022 : ℤ) ≤ 0 by norm_num)
    rwa [zpow_zero] at this
  have q0 : 0 < q.val := lt_of_lt_of_le one_pos q1
  have quot_lo : (2 : ℝ) ^ (-801 : ℤ) ≤ c.val / q.val := by
    rw [le_div_iff₀ q0]
    refine le_trans (mul_le_mul_of_nonneg_left qb (zpos _).le) (le_trans (le_of_eq ?_) clo)
    exact z2 (by norm_num)
  have quot_hi : c.val / q.val ≤ 2 ^ (400 : ℤ) := (div_le_self c0.le q1).trans chi
  have quot0 : 0 ≤ c.val / q.val := (div_pos c0 q0).le
  obtain ⟨vf, vv⟩ := fdiv M cf qf q0.ne' (by rw [abs_of_nonneg quot0]; exact quot_hi.trans (zle (by norm_num)))
  change v0.IsFin at vf
  change v0.val = M.rn (c.val / q.val) at vv
  have v_lo : (2 : ℝ) ^ (-801 : ℤ) ≤ v0.val := by
    rw [vv]; exact le_rn_of_le M (isFloat64Unbounded_zpow (by norm_num)) quot_lo
  have v_low : (1 - u) * (c.val / q.val) ≤ v0.val := by
    rw [vv]; exact rn_ge_of_normal M ((zle (by norm_num)).trans quot_lo)
  refine ⟨vf, v_lo, fun m mf m0 mc held => ?_⟩
  have mb : m.val ≤ 2 ^ (400 : ℤ) := mc.le.trans chi
  have mm : m.val * m.val = m.val ^ 2 := (sq _).symm
  have cc : c.val * c.val = c.val ^ 2 := (sq _).symm
  set C := c.val ^ 2 with hC
  set N := m.val ^ 2 with hN
  have N0 : 0 ≤ N := sq_nonneg _
  have NC : N ≤ C := pow_le_pow_left₀ m0 mc.le 2
  have Clo : (2 : ℝ) ^ (-800 : ℤ) ≤ C := by
    have := pow_le_pow_left₀ (zpos _).le clo 2
    rwa [sq, z2 (c := -800) (by norm_num)] at this
  have Chi : C ≤ (2 : ℝ) ^ (800 : ℤ) := by
    have := pow_le_pow_left₀ c0.le chi 2
    refine this.trans (le_of_eq ?_)
    rw [sq, z2 (c := 800) (by norm_num)]
  have C0 : 0 < C := lt_of_lt_of_le (zpos _) Clo
  have eta : etaMin ≤ u * C / 1000 := by
    have uC : (2 : ℝ) ^ (-853 : ℤ) ≤ u * C := by
      have := mul_le_mul_of_nonneg_left Clo hu0.le
      rwa [u_eq, z2 (c := -853) (by norm_num), ← u_eq] at this
    refine le_trans ?_ (div_le_div_of_nonneg_right uC (by norm_num))
    have e : (2 : ℝ) ^ (-853 : ℤ) = etaMin * 2 ^ (221 : ℤ) := by
      rw [etaMin_eq, z2 (c := -853) (by norm_num)]
    have : (1000 : ℝ) ≤ 2 ^ (221 : ℤ) :=
      le_trans (show (1000 : ℝ) ≤ 2 ^ (10 : ℤ) by norm_num) (zle (by norm_num))
    rw [e, le_div_iff₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_left this η0
  obtain ⟨Af, Av⟩ := fmul M cf cf (by rw [cc, abs_of_pos C0]; exact Chi.trans (zle (by norm_num)))
  obtain ⟨Bf, Bv⟩ := fmul M mf mf (by rw [mm, abs_of_nonneg N0]; exact (NC.trans Chi).trans (zle (by norm_num)))
  rw [cc] at Av
  rw [mm] at Bv
  set A := M.mul_rn c c with hA
  set B := M.mul_rn m m with hB
  have A_hi : A.val ≤ (1 + u) * C := by rw [Av]; exact rn_le_of_normal M ((zle (by norm_num)).trans Clo)
  have B_lo : (1 - u) * N - etaMin / 2 ≤ B.val := by rw [Bv]; exact rn_ge M N0
  have B0 : 0 ≤ B.val := by rw [Bv]; exact rn_nonneg M N0
  have BA : B.val ≤ A.val := by rw [Av, Bv]; exact rn_mono M NC
  have A0 : 0 ≤ A.val := B0.trans BA
  have Ab : A.val ≤ 2 ^ (800 : ℤ) := by rw [Av]; exact rn_le_of_le M (isFloat64Unbounded_zpow (by norm_num)) Chi
  have AB0 : 0 ≤ A.val - B.val := sub_nonneg.2 BA
  have ABb : A.val - B.val ≤ 2 ^ (800 : ℤ) := (sub_le_self _ B0).trans Ab
  obtain ⟨Df, Dv⟩ := fsub M Af Bf (by rw [abs_of_nonneg AB0]; exact ABb.trans (zle (by norm_num)))
  set D := M.sub_rn A B with hD
  have D0 : 0 ≤ D.val := by rw [Dv]; exact rn_nonneg M AB0
  have Db : D.val ≤ 2 ^ (800 : ℤ) := by rw [Dv]; exact rn_le_of_le M (isFloat64Unbounded_zpow (by norm_num)) ABb
  have D_hi : D.val ≤ (1 + u) * (A.val - B.val) + etaMin / 2 := by rw [Dv]; exact rn_le M AB0
  have rD : Real.sqrt D.val ≤ 2 ^ (400 : ℤ) := by
    rw [Real.sqrt_le_left (zpos _).le, sq, z2 (c := 800) (by norm_num)]
    exact Db
  obtain ⟨Ef, Ev⟩ := fsqrt M Df D0 (rD.trans (zle (by norm_num)))
  set E := M.sqrt_rn D with hE
  have E0 : 0 ≤ E.val := by rw [Ev]; exact rn_nonneg M (Real.sqrt_nonneg _)
  have E_hi : E.val ≤ (1 + u) * Real.sqrt D.val + etaMin / 2 := by rw [Ev]; exact rn_le M (Real.sqrt_nonneg _)
  have sm0 := mul_nonneg s0 m0
  obtain ⟨Gf, Gv⟩ := fmul M sf mf (by
    rw [abs_of_nonneg sm0]
    have := mul_le_mul sb mb m0 (zpos _).le
    rw [z2 (c := 800) (by norm_num)] at this
    exact this.trans (zle (by norm_num)))
  have G_lo : (1 - u) * (s.val * m.val) - etaMin / 2 ≤ (M.mul_rn s m).val := by rw [Gv]; exact rn_ge M sm0
  -- the squares
  have key : (s.val * m.val) ^ 2 ≤ C - N + 8 * (u * C) := by
    have h1 : (1 - u) * (s.val * m.val) ≤ (1 + u) * Real.sqrt D.val + etaMin := by linarith
    have uC0 : 0 ≤ u * C := mul_nonneg hu0.le C0.le
    have rt := Real.sqrt_nonneg D.val
    have rtC : Real.sqrt D.val ≤ 3 / 2 * c.val := by
      rw [Real.sqrt_le_left (by positivity)]
      have e : (3 / 2 * c.val) ^ 2 = 9 / 4 * C := by rw [hC]; ring
      have h2 : D.val ≤ (1 + u) * A.val + etaMin / 2 := by
        have : (1 + u) * (A.val - B.val) ≤ (1 + u) * A.val :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        linarith
      have h3 : (1 + u) * A.val ≤ (1 + u) * ((1 + u) * C) := mul_le_mul_of_nonneg_left A_hi (by linarith)
      have h4 : (1 + u) * ((1 + u) * C) = C + 2 * (u * C) + u * (u * C) := by ring
      have h5 : u * (u * C) ≤ u * C := mul_le_of_le_one_left uC0 (by linarith)
      have uCC : u * C ≤ C / 10 ^ 12 := by
        have := mul_le_mul_of_nonneg_right (show u ≤ 1 / 10 ^ 12 by linarith) C0.le; linarith
      rw [e]; linarith
    have h6 := pow_le_pow_left₀ (mul_nonneg (by linarith) sm0) h1 2
    have c1 : c.val ≤ 2 ^ (400 : ℤ) := chi
    have etac : etaMin * c.val ≤ u * C / 100 := by
      have h7 : etaMin ≤ u * c.val / 100 := by
        have h8 : (2 : ℝ) ^ (-453 : ℤ) ≤ u * c.val := by
          have := mul_le_mul_of_nonneg_left clo hu0.le
          rwa [u_eq, z2 (c := -453) (by norm_num), ← u_eq] at this
        refine le_trans ?_ (div_le_div_of_nonneg_right h8 (by norm_num))
        have e : (2 : ℝ) ^ (-453 : ℤ) = etaMin * 2 ^ (621 : ℤ) := by
          rw [etaMin_eq, z2 (c := -453) (by norm_num)]
        have : (100 : ℝ) ≤ 2 ^ (621 : ℤ) :=
          le_trans (show (100 : ℝ) ≤ 2 ^ (7 : ℤ) by norm_num) (zle (by norm_num))
        rw [e, le_div_iff₀ (by norm_num)]
        exact mul_le_mul_of_nonneg_left this η0
      have := mul_le_mul_of_nonneg_right h7 c0.le
      have e2 : u * c.val / 100 * c.val = u * C / 100 := by rw [hC]; ring
      linarith
    have etaeta : etaMin ^ 2 ≤ etaMin * c.val := by
      rw [sq]
      refine mul_le_mul_of_nonneg_left ?_ η0
      rw [etaMin_eq]
      exact (zle (by norm_num)).trans clo
    have h9 : ((1 + u) * Real.sqrt D.val + etaMin) ^ 2 ≤ (1 + u) ^ 2 * D.val + u * C / 10 := by
      have e : ((1 + u) * Real.sqrt D.val + etaMin) ^ 2 =
          (1 + u) ^ 2 * (Real.sqrt D.val) ^ 2 + 2 * (1 + u) * (etaMin * Real.sqrt D.val) + etaMin ^ 2 := by ring
      rw [e, Real.sq_sqrt D0]
      have h10 : etaMin * Real.sqrt D.val ≤ 3 / 2 * (etaMin * c.val) := by
        have := mul_le_mul_of_nonneg_left rtC η0; linarith
      have h11 : 2 * (1 + u) * (etaMin * Real.sqrt D.val) ≤ 3 * (etaMin * Real.sqrt D.val) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg η0 rt)
      linarith
    have h12 : D.val ≤ C - N + 21 / 10 * (u * C) := by
      have h13 : (1 + u) * (A.val - B.val) ≤ (1 + u) * ((1 + u) * C - ((1 - u) * N - etaMin / 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h14 : (1 + u) * ((1 + u) * C - ((1 - u) * N - etaMin / 2)) =
          C - N + 2 * (u * C) + u * (u * C) + u * (u * N) + (1 + u) * (etaMin / 2) := by ring
      have uN : u * N ≤ u * C := mul_le_mul_of_nonneg_left NC hu0.le
      have uN0 : 0 ≤ u * N := mul_nonneg hu0.le N0
      have h15 : u * (u * C) ≤ u * C / 100 := by
        have := mul_le_mul_of_nonneg_right (show u ≤ 1 / 100 by linarith) uC0; linarith
      have h16 : u * (u * N) ≤ u * C / 100 := by
        have := mul_le_mul_of_nonneg_right (show u ≤ 1 / 100 by linarith) uN0; linarith
      have h17 : (1 + u) * (etaMin / 2) ≤ etaMin := by
        have := mul_le_mul_of_nonneg_right (show 1 + u ≤ 2 by linarith) (show 0 ≤ etaMin / 2 by linarith)
        linarith
      linarith
    have h18 : (1 + u) ^ 2 * D.val ≤ D.val + 21 / 10 * (u * C) := by
      have e : (1 + u) ^ 2 * D.val = D.val + (2 * u + u ^ 2) * D.val := by ring
      have h19 : D.val ≤ 101 / 100 * C := by
        have uCC : u * C ≤ C / 10 ^ 12 := by
          have := mul_le_mul_of_nonneg_right (show u ≤ 1 / 10 ^ 12 by linarith) C0.le; linarith
        linarith
      have h20 : (2 * u + u ^ 2) * D.val ≤ (2 * u + u * (1 / 100)) * D.val := by
        refine mul_le_mul_of_nonneg_right ?_ D0
        rw [sq]
        have := mul_le_mul_of_nonneg_left (show u ≤ 1 / 100 by linarith) hu0.le
        linarith
      have h21 : (2 * u + u * (1 / 100)) * D.val ≤ (2 * u + u * (1 / 100)) * (101 / 100 * C) :=
        mul_le_mul_of_nonneg_left h19 (by linarith)
      have h22 : (2 * u + u * (1 / 100)) * (101 / 100 * C) = 201 / 100 * (101 / 100) * (u * C) := by ring
      linarith
    have h23 : ((1 - u) * (s.val * m.val)) ^ 2 ≤ C - N + 43 / 10 * (u * C) := by linarith
    have h24 : (s.val * m.val) ^ 2 - 2 * u * (s.val * m.val) ^ 2 ≤ ((1 - u) * (s.val * m.val)) ^ 2 := by
      have e : ((1 - u) * (s.val * m.val)) ^ 2 =
          (s.val * m.val) ^ 2 - 2 * u * (s.val * m.val) ^ 2 + (u * (s.val * m.val)) ^ 2 := by ring
      have := sq_nonneg (u * (s.val * m.val))
      linarith
    have uCC : u * C ≤ C / 10 ^ 12 := by
      have := mul_le_mul_of_nonneg_right (show u ≤ 1 / 10 ^ 12 by linarith) C0.le; linarith
    have X0 := sq_nonneg (s.val * m.val)
    have h25 : (s.val * m.val) ^ 2 ≤ 3 / 2 * C := by
      have h26 : 2 * u * (s.val * m.val) ^ 2 ≤ 1 / 100 * (s.val * m.val) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) X0
      linarith
    have h27 : 2 * u * (s.val * m.val) ^ 2 ≤ 3 * (u * C) := by
      have := mul_le_mul_of_nonneg_left h25 (show 0 ≤ 2 * u by linarith)
      linarith
    linarith
  have mX : m.val ^ 2 * (1 + s.val ^ 2) ≤ C * (1 + 8 * u) := by
    have e1 : m.val ^ 2 * (1 + s.val ^ 2) = N + (s.val * m.val) ^ 2 := by rw [hN]; ring
    have e2 : C * (1 + 8 * u) = C + 8 * (u * C) := by ring
    linarith
  -- the held crossing
  have t_le : t.val ≤ (1 + 3 * u) * (1 + s.val ^ 2) := by
    have h1 : 1 + (M.mul_rn s s).val ≤ (1 + 3 / 2 * u) * (1 + s.val ^ 2) := by
      have h2 : etaMin / 2 ≤ u / 2 := by
        have h3 : etaMin ≤ u := by
          rw [etaMin_eq, u_eq]; exact zle (by norm_num)
        linarith
      have e : (1 + 3 / 2 * u) * (1 + s.val ^ 2) = 1 + s.val ^ 2 + 3 / 2 * u + 3 / 2 * (u * s.val ^ 2) := by ring
      have e2 : (1 + u) * s.val ^ 2 = s.val ^ 2 + u * s.val ^ 2 := by ring
      have := mul_nonneg hu0.le S0
      linarith
    have h4 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 + u by linarith)
    refine t_hi.trans (h4.trans ?_)
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    have e : (1 + u) * (1 + 3 / 2 * u) = 1 + 5 / 2 * u + 3 / 2 * u * u := by ring
    have : 3 / 2 * u * u ≤ 1 / 2 * u := mul_le_mul_of_nonneg_right (by linarith) hu0.le
    linarith
  have q_sq : q.val ^ 2 ≤ (1 + 6 * u) * (1 + s.val ^ 2) := by
    have h1 := pow_le_pow_left₀ q0.le q_hi 2
    rw [mul_pow, Real.sq_sqrt (le_trans zero_le_one t1)] at h1
    have h2 := mul_le_mul_of_nonneg_left t_le (sq_nonneg (1 + u))
    refine h1.trans (h2.trans ?_)
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    unfold u; norm_num
  have final : (m.val * q.val) ^ 2 ≤ ((1 + 8 * u) * c.val) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left q_sq (sq_nonneg m.val)
    have h2 := mul_le_mul_of_nonneg_left mX (show 0 ≤ 1 + 6 * u by linarith)
    have e1 : (m.val * q.val) ^ 2 = m.val ^ 2 * q.val ^ 2 := by ring
    have e2 : m.val ^ 2 * ((1 + 6 * u) * (1 + s.val ^ 2)) = (1 + 6 * u) * (m.val ^ 2 * (1 + s.val ^ 2)) := by ring
    have e3 : (1 + 6 * u) * (C * (1 + 8 * u)) = ((1 + 6 * u) * (1 + 8 * u)) * C := by ring
    have e4 : ((1 + 8 * u) * c.val) ^ 2 = (1 + 8 * u) ^ 2 * C := by rw [hC]; ring
    have h3 : (1 + 6 * u) * (1 + 8 * u) ≤ (1 + 8 * u) ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h4 := mul_le_mul_of_nonneg_right h3 C0.le
    linarith
  have mq : m.val * q.val ≤ (1 + 8 * u) * c.val :=
    (pow_le_pow_iff_left₀ (mul_nonneg m0 q0.le) (mul_nonneg (by linarith) c0.le) two_ne_zero).1 final
  have mq' : m.val ≤ (1 + 8 * u) * (c.val / q.val) := by
    rw [← mul_div_assoc, le_div_iff₀ q0]; exact mq
  have h1 : (1 + 8 * u) * (c.val / q.val) ≤ (1 + 12 * u) * ((1 - u) * (c.val / q.val)) := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ quot0
    unfold u; norm_num
  exact mq'.trans (h1.trans (mul_le_mul_of_nonneg_left v_low (by linarith)))

/-! ### The contract -/

/-- The part of the contract about the returned rows. -/
def Concl (M : ArithModel) (r2 z2' : Float64Val) (i j kind : ℕ) (a b : Float64Val)
    (lower upper : List (ℕ × Float64Val)) (inner : Float64Val) (rows : List pieces.Row) : Prop :=
  ∃ lo ∈ lower, ∃ hi ∈ upper,
    (∀ row ∈ rows, row.i = i ∧ row.j = j ∧ row.kind = kind ∧ row.lo = lo ∧ row.hi = hi ∧ row.a.IsFin ∧
      row.b.IsFin ∧ a.val ≤ row.a.val ∧ row.a.val ≤ row.b.val ∧ row.b.val ≤ b.val) ∧
    (lo.1 = 2 → b.val ≤ lo.2.val) ∧ (hi.1 = 2 → b.val ≤ hi.2.val) ∧
    (∀ v y : ℝ, a.val ≤ v → v ≤ b.val →
      (∀ f ∈ lower, (f.1 = 2 → v ≤ f.2.val) → pieces.curveValue f v ≤ y) →
      (∀ f ∈ upper, (f.1 = 2 → v ≤ f.2.val) ∧ y ≤ pieces.curveValue f v) →
      ∃ row ∈ rows, row.a.val ≤ v ∧ v ≤ row.b.val ∧ pieces.curveValue lo v ≤ y ∧ y ≤ pieces.curveValue hi v) ∧
    (lo.1 = 2 → b.val ≤ inner.val) ∧
    (lo.1 = 2 → ∀ f ∈ lower, f.1 = 1 → ∀ v0, pieces.boundary_crossing M f lo = some v0 →
      v0.IsFin ∧ (¬(a.val < v0.val ∧ v0.val < b.val) → b.val ≤ (1 + 40 * u) * v0.val))

theorem contract (M : ArithModel) (single : Bool) (i j kind : ℕ) (a b : Float64Val)
    (lower upper : List (ℕ × Float64Val)) (sl tl r2 z2' inner outer : Float64Val)
    (pre : pieces.CoverPre M r2 z2' a b lower upper sl tl inner outer) (sizes : Sizes r2 z2' lower upper) :
    (∀ rows ∈ _cover_interval M single i j kind a b lower upper sl tl,
      Concl M r2 z2' i j kind a b lower upper inner rows) ∧
    (single = false → ∃ rows, rows ∈ _cover_interval M single i j kind a b lower upper sl tl) := by
  obtain ⟨⟨af, bf, a0, ab⟩, curves, consts, ifree, ⟨outm, outeq, bout⟩, ⟨ineq, io⟩, lbound,
    ⟨esl, etl, slf, slpos⟩⟩ := pre
  obtain ⟨⟨rf, zf⟩, ⟨Slo, Shi⟩, small, circ⟩ := sizes
  have hu0 := u_pos
  have hu := u_small
  have η0 : 0 ≤ etaMin := etaMin_nonneg
  have facts : ∀ f ∈ lower ++ upper, (f.1 = 0 ∨ f.1 = 1 ∨ f.1 = 2) ∧ f.2.IsFin ∧ 0 ≤ f.2.val ∧
      f.2.val ≤ (2 : ℝ) ^ (400 : ℤ) ∧ (f.1 = 2 → (2 : ℝ) ^ (-400 : ℤ) ≤ f.2.val) := fun f hf =>
    ⟨(curves f hf).1, (curves f hf).2.1, (curves f hf).2.2, small f hf, circ f hf⟩
  obtain ⟨fk, fk_mem, -⟩ := consts.1
  obtain ⟨hk, hk_mem, -⟩ := consts.2
  cases lower with
  | nil => exact absurd fk_mem (by simp)
  | cons l0 ls =>
  cases upper with
  | nil => exact absurd hk_mem (by simp)
  | cons h0 hs =>
  set lower := l0 :: ls with hlower
  set upper := h0 :: hs with hupper
  have ofl : ∀ f ∈ lower, f ∈ lower ++ upper := fun f h => List.mem_append_left _ h
  have ofu : ∀ f ∈ upper, f ∈ lower ++ upper := fun f h => List.mem_append_right _ h
  have o400 := (facts _ (ofu _ outm)).2.2.2.1
  have o0 := (facts _ (ofu _ outm)).2.2.1
  have bo : b.val ≤ outer.val := bout.trans (by
    have : outer.val * (8702 / 10000) ≤ outer.val := mul_le_of_le_one_right o0 (by norm_num)
    linarith)
  have b400 : b.val ≤ (2 : ℝ) ^ (400 : ℤ) := bo.trans o400
  have b0 : 0 ≤ b.val := a0.trans ab
  have au := isFloat64Unbounded_val af
  have bu := isFloat64Unbounded_val bf
  -- the middle
  set mid := M.div_rn (M.add_rn a b) float64Two with hmid
  have sumb : a.val + b.val ≤ 2 ^ (401 : ℤ) := by
    have : (2 : ℝ) ^ (401 : ℤ) = 2 * 2 ^ (400 : ℤ) := by
      rw [show (401 : ℤ) = 1 + 400 by norm_num, zpow_add₀ two_ne_zero, zpow_one]
    rw [this, two_mul ((2 : ℝ) ^ (400 : ℤ))]
    exact add_le_add (ab.trans b400) b400
  obtain ⟨sf, sv⟩ := fadd M af bf (by
    rw [abs_of_nonneg (add_nonneg a0 b0)]; exact sumb.trans (zle (by norm_num)))
  have two : float64Two.IsFin := trivial
  have s0 : 0 ≤ (M.add_rn a b).val := by rw [sv]; exact rn_nonneg M (add_nonneg a0 b0)
  have shi : (M.add_rn a b).val ≤ 2 ^ (401 : ℤ) := by
    rw [sv]; exact rn_le_of_le M (isFloat64Unbounded_zpow (by norm_num)) sumb
  obtain ⟨mf, mv⟩ := fdiv M sf two (by rw [val_float64Two]; norm_num) (by
    rw [val_float64Two, abs_of_nonneg (div_nonneg s0 zero_le_two)]
    exact (div_le_self s0 one_le_two).trans (shi.trans (zle (by norm_num))))
  rw [val_float64Two] at mv
  rw [← hmid] at mf mv
  have m0 : 0 ≤ mid.val := by rw [mv]; exact rn_nonneg M (div_nonneg s0 zero_le_two)
  have m401 : mid.val ≤ (2 : ℝ) ^ (401 : ℤ) := by
    rw [mv]
    exact rn_le_of_le M (isFloat64Unbounded_zpow (by norm_num)) ((div_le_self s0 one_le_two).trans shi)
  -- the two curves
  set lo := maxBy (fun f => boundary_value M f.1 f.2 mid) l0 ls with hlo
  set hi := minBy (fun f => boundary_value M f.1 f.2 mid) h0 hs with hhi
  have keys : ∀ f ∈ lower, boundary_value M f.1 f.2 mid ≠ .nan := by
    intro f hf e
    obtain ⟨k, cf, c0, cs, cc⟩ := facts f (ofl f hf)
    rcases bv_cases M k cf c0 cs cc mf m0 m401 with h | h
    · rw [e] at h; exact h.1
    · rw [e] at h; exact Float64Val.noConfusion h.2
  obtain ⟨lom, lomax⟩ := maxBy_spec (fun f => boundary_value M f.1 f.2 mid) ls l0 keys
  change lo ∈ lower at lom
  change ∀ f ∈ lower, ext (boundary_value M f.1 f.2 mid) ≤ ext (boundary_value M lo.1 lo.2 mid) at lomax
  have him : hi ∈ upper := minBy_mem _ hs h0
  obtain ⟨lk, lf, l00, ls4, lc⟩ := facts lo (ofl lo lom)
  obtain ⟨kk, kf, k00, ks4, kc⟩ := facts hi (ofu hi him)
  -- a circle that is chosen as the lower curve is defined at the middle
  have lomid : lo.1 = 2 → mid.val < lo.2.val ∧ (boundary_value M lo.1 lo.2 mid).IsFin := by
    intro e
    rcases bv_cases M lk lf l00 ls4 lc mf m0 m401 with h | h
    · exact ⟨h.2 e, h.1⟩
    · exfalso
      obtain ⟨k, hk, k0⟩ := consts.1
      have := lomax k hk
      rw [h.2] at this
      have cf := (facts k (ofl k hk)).2.1
      have ek : boundary_value M k.1 k.2 mid = k.2 := by simp [boundary_value, k0]
      rw [ek] at this
      obtain ⟨y, hy⟩ := exists_finite_of_isFin cf
      obtain ⟨hy', e2⟩ := hy
      rw [e2] at this
      exact absurd (le_bot_iff.1 this) (EReal.coe_ne_bot _)
  have lo_inner : lo.1 = 2 → lo.2 = inner := fun e => ineq lo lom e
  have mid_between : ∀ c : Float64Val, c.IsFin → mid.val < c.val → ¬(c.val ≤ a.val) := by
    intro c cf lt le
    have cu := isFloat64Unbounded_val cf
    have h1 : c.val + c.val ≤ a.val + b.val := add_le_add le (le.trans ab)
    have h2 : 2 * c.val ≤ (M.add_rn a b).val := by
      rw [sv]
      have : IsFloat64Unbounded (2 * c.val) := by
        have := pow2_unb cu 1
        rwa [pow_one] at this
      exact le_rn_of_le M this (by linarith)
    have h3 : c.val ≤ mid.val := by
      rw [mv]; exact le_rn_of_le M cu (by linarith)
    linarith
  have b_inner : lo.1 = 2 → b.val ≤ inner.val := by
    intro e
    have lt := (lomid e).1
    rw [lo_inner e] at lt
    have inf : inner.IsFin := by rw [← lo_inner e]; exact lf
    by_contra h
    have h' := lt_of_not_ge h
    exact mid_between inner inf lt (le_of_not_gt fun g => ifree ⟨g, h'⟩)
  have ldef : lo.1 = 2 → b.val ≤ lo.2.val := fun e => by rw [lo_inner e]; exact b_inner e
  have hdef : hi.1 = 2 → b.val ≤ hi.2.val := fun e => by rw [outeq hi him e]; exact bo
  -- the crossing with the lower line
  have cross : lo.1 = 2 → ∀ f ∈ lower, f.1 = 1 → ∀ v0, pieces.boundary_crossing M f lo = some v0 →
      v0.IsFin ∧ (¬(a.val < v0.val ∧ v0.val < b.val) → b.val ≤ (1 + 40 * u) * v0.val) := by
    intro e f hf f1 v0 hv
    obtain ⟨-, sf', s00, s400, -⟩ := facts f (ofl f hf)
    have ev : v0 = M.div_rn lo.2 (M.sqrt_rn (M.add_rn float64One (M.mul_rn f.2 f.2))) := by
      have : pieces.boundary_crossing M f lo =
          some (M.div_rn lo.2 (M.sqrt_rn (M.add_rn float64One (M.mul_rn f.2 f.2)))) := by
        simp [pieces.boundary_crossing, f1, e]
      rw [this] at hv
      exact (Option.some.inj hv).symm
    have key := line_circle M sf' s00 s400 lf (lc e) ls4
    rw [← ev] at key
    obtain ⟨vf, v_lo, m_le⟩ := key
    refine ⟨vf, fun nb => ?_⟩
    have v00 : 0 < v0.val := lt_of_lt_of_le (zpos _) v_lo
    -- the middle is not above the crossing
    have held := lomax f hf
    have e1 : boundary_value M f.1 f.2 mid = M.mul_rn f.2 mid := by simp [boundary_value, f1]
    obtain ⟨cf2, cv2⟩ := (lomid e)
    have e2 : boundary_value M lo.1 lo.2 mid =
        M.sqrt_rn (M.sub_rn (M.mul_rn lo.2 lo.2) (M.mul_rn mid mid)) := by
      have fl : NSOrbit.Rnd3a.flt mid lo.2 := (flt_iff mf lf).2 cf2
      simp [boundary_value, e, fl]
    have pf : (M.mul_rn f.2 mid).IsFin := by
      refine (fmul M sf' mf ?_).1
      rw [abs_of_nonneg (mul_nonneg s00 m0)]
      have := mul_le_mul s400 m401 m0 (zpos _).le
      rw [z2 (c := 801) (by norm_num)] at this
      exact this.trans (zle (by norm_num))
    have held' : (M.mul_rn f.2 mid).val ≤ (boundary_value M lo.1 lo.2 mid).val := by
      rw [e1] at held
      have h1 := exists_finite_of_isFin pf
      have h2 := exists_finite_of_isFin cv2
      obtain ⟨x, hx, ex⟩ := h1
      obtain ⟨y, hy, ey⟩ := h2
      rw [ex, ey] at held ⊢
      exact EReal.coe_le_coe_iff.1 held
    rw [e2] at held'
    have mv0 := m_le mid mf m0 cf2 held'
    have va : v0.val < b.val → v0.val ≤ a.val := fun g => le_of_not_gt fun g' => nb ⟨g', g⟩
    rcases lt_or_ge v0.val b.val with g | g
    swap
    · exact g.trans (le_mul_of_one_le_left v00.le (by linarith))
    have va' := va g
    have h1 : (1 - u) * (v0.val + b.val) ≤ (M.add_rn a b).val := by
      rw [sv]
      have h2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ a.val + b.val := by
        have : (2 : ℝ) ^ (-1022 : ℤ) ≤ v0.val := (zle (by norm_num)).trans v_lo
        linarith
      refine le_trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) (rn_ge_of_normal M h2)
    have h3 : (1 - u) * (v0.val + b.val) / 2 - etaMin / 2 ≤ mid.val := by
      rw [mv]
      have := rn_ge M (div_nonneg s0 zero_le_two)
      have h4 : (1 - u) * ((M.add_rn a b).val / 2) = (M.add_rn a b).val / 2 - u * ((M.add_rn a b).val / 2) := by
        ring
      have h5 : (1 - u) * (v0.val + b.val) / 2 ≤ (M.add_rn a b).val / 2 := by linarith
      have h6 : (M.add_rn a b).val / 2 ≤ M.rn ((M.add_rn a b).val / 2) := by
        have hd : IsFloat64Unbounded ((M.add_rn a b).val / 2) ∨ True := Or.inr trivial
        exact le_of_eq (half_exact M sv ((zle (by norm_num : (-1000 : ℤ) ≤ -801)).trans
          (v_lo.trans (va'.trans (by
            rw [sv]
            exact le_rn_of_le M au (le_add_of_nonneg_right b0))))) trivial).symm
      linarith
    have eta : etaMin ≤ u * v0.val := by
      have h7 : etaMin ≤ u * (2 : ℝ) ^ (-801 : ℤ) := eta_le (-801) (by norm_num)
      exact h7.trans (mul_le_mul_of_nonneg_left v_lo hu0.le)
    have h8 : (1 - u) * (v0.val + b.val) ≤ 2 * ((1 + 12 * u) * v0.val) + u * v0.val := by linarith
    have h9 : (1 - u) * b.val ≤ (1 - u) * ((1 + 40 * u) * v0.val) := by
      have e3 : (1 - u) * ((1 + 40 * u) * v0.val) = v0.val + 39 * (u * v0.val) - 40 * u * (u * v0.val) := by ring
      have e4 : (1 - u) * (v0.val + b.val) = v0.val - u * v0.val + (1 - u) * b.val := by ring
      have uv : 0 ≤ u * v0.val := mul_nonneg hu0.le v00.le
      have h10 : 40 * u * (u * v0.val) ≤ u * v0.val := mul_le_of_le_one_left uv (by linarith)
      have e5 : 2 * ((1 + 12 * u) * v0.val) = 2 * v0.val + 24 * (u * v0.val) := by ring
      linarith
    exact le_of_mul_le_mul_left h9 (by linarith)
  -- the gap
  have at_ : ∀ v : Float64Val, v.IsFin → a.val ≤ v.val → v.val ≤ b.val →
      (gap M lo hi v = .negInf ∨ (gap M lo hi v).IsFin) ∧
      (Float64Val.lt tl (gap M lo hi v) → pieces.curveValue hi v.val < pieces.curveValue lo v.val) := by
    intro v vf av vb
    exact gap_spec M rf zf Slo Shi etl lk lf l00 ls4 lc kk kf k00 ks4 kc vf (a0.trans av) (vb.trans b400)
      (fun e => vb.trans (ldef e)) (fun e => vb.trans (hdef e))
      (lbound lo lom v.val av vb (fun e => vb.trans (ldef e)))
  have between : ∀ p q : Float64Val, p.IsFin → q.IsFin → a.val ≤ p.val → p.val ≤ b.val → a.val ≤ q.val →
      q.val ≤ b.val → Float64Val.lt tl (gap M lo hi p) → Float64Val.lt tl (gap M lo hi q) →
      ∀ v : ℝ, p.val ≤ v → v ≤ q.val → pieces.curveValue hi v < pieces.curveValue lo v := by
    intro p q pf qf ap pb aq qb gp gq v pv vq
    have io' : lo.1 = 2 → hi.1 = 2 → lo.2.val ≤ hi.2.val := fun e e' => by
      rw [lo_inner e, outeq hi him e']; exact io.le
    exact monotone_gap a0 lk l00 kk k00 ldef io' ap qb pv vq ((at_ p pf ap pb).2 gp) ((at_ q qf aq qb).2 gq)
  -- the cover, from any list of rows
  have close : ∀ rows : List pieces.Row,
      (∀ row ∈ rows, ∃ x y : Float64Val,
        row = { i := i, j := j, kind := kind, a := x, b := y, lo := lo, hi := hi } ∧ x.IsFin ∧ y.IsFin ∧
          a.val ≤ x.val ∧ x.val ≤ y.val ∧ y.val ≤ b.val) →
      (∀ v : ℝ, a.val ≤ v → v ≤ b.val → pieces.curveValue lo v ≤ pieces.curveValue hi v →
        ∃ row ∈ rows, row.a.val ≤ v ∧ v ≤ row.b.val) →
      Concl M r2 z2' i j kind a b lower upper inner rows := by
    intro rows shape cov
    refine ⟨lo, lom, hi, him, ?_, ldef, hdef, ?_, b_inner, cross⟩
    · intro row hr
      obtain ⟨x, y, rfl, xf, yf, ax, xy, yb⟩ := shape row hr
      exact ⟨rfl, rfl, rfl, rfl, rfl, xf, yf, ax, xy, yb⟩
    · intro v y av vb low up
      have l1 := low lo lom (fun e => vb.trans (ldef e))
      have l2 := (up hi him).2
      obtain ⟨row, hr, h1, h2⟩ := cov v av vb (l1.trans l2)
      exact ⟨row, hr, h1, h2, l1, l2⟩
  -- the function
  set row := fun x y : Float64Val =>
    ({ i := i, j := j, kind := kind, a := x, b := y, lo := lo, hi := hi } : pieces.Row) with hrow
  have rowab : ∀ x y, (row x y).a = x ∧ (row x y).b = y := fun x y => ⟨rfl, rfl⟩
  classical
  have code : _cover_interval M single i j kind a b lower upper sl tl =
      (open Classical in
      if Float64Val.lt tl (gap M lo hi a) ∧ Float64Val.lt tl (gap M lo hi b) then pure []
      else if Float64Val.le (gap M lo hi mid) float64Zero ∨
          Float64Val.le (M.sub_rn b a) (M.mul_rn (lit M 4) sl) then pure [row a b]
      else if single then
        (do
          Prog.require (Float64Val.lt tl (gap M lo hi (if Float64Val.le (gap M lo hi a) tl then M.add_rn a sl else a)) ∧
            Float64Val.lt tl (gap M lo hi (if Float64Val.le (gap M lo hi b) tl then M.sub_rn b sl else b)))
          pure ((if Float64Val.le (gap M lo hi a) tl then [row a (M.add_rn a sl)] else []) ++
            (if Float64Val.le (gap M lo hi b) tl then [row (M.sub_rn b sl) b] else [])))
      else Prog.any fun out => ∃ (n m : ℕ) (p q : List pieces.Row × Float64Val),
        right M (gap M lo hi) tl b row n a sl = some p ∧
        left M (gap M lo hi) tl p.2 row m b sl = some q ∧
        (Float64Val.le q.2 p.2 ∨ (Float64Val.lt tl (gap M lo hi p.2) ∧ Float64Val.lt tl (gap M lo hi q.2))) ∧
        out = p.1 ++ q.1) := rfl
  rw [code]
  have shape_ab : ∀ r ∈ [row a b], ∃ x y : Float64Val,
      r = row x y ∧ x.IsFin ∧ y.IsFin ∧ a.val ≤ x.val ∧ x.val ≤ y.val ∧ y.val ≤ b.val := by
    intro r hr
    exact ⟨a, b, List.mem_singleton.1 hr, af, bf, le_rfl, ab, le_rfl⟩
  by_cases g1 : Float64Val.lt tl (gap M lo hi a) ∧ Float64Val.lt tl (gap M lo hi b)
  · rw [if_pos g1]
    refine ⟨fun rows hr => ?_, fun _ => ⟨[], Prog.mem_pure.2 rfl⟩⟩
    rw [Prog.mem_pure] at hr
    subst hr
    refine close [] (by simp) fun v av vb le => ?_
    exact absurd (between a b af bf le_rfl ab ab le_rfl g1.1 g1.2 v av vb) (not_lt.2 le)
  rw [if_neg g1]
  by_cases g2 : Float64Val.le (gap M lo hi mid) float64Zero ∨
      Float64Val.le (M.sub_rn b a) (M.mul_rn (lit M 4) sl)
  · rw [if_pos g2]
    refine ⟨fun rows hr => ?_, fun _ => ⟨[row a b], Prog.mem_pure.2 rfl⟩⟩
    rw [Prog.mem_pure] at hr
    subst hr
    exact close _ shape_ab fun v av vb _ => ⟨_, List.mem_singleton_self _, av, vb⟩
  rw [if_neg g2]
  push Not at g2
  have g4 := g2.2
  have quad : (lit M 4).IsFin ∧ (lit M 4).val = 4 := by
    obtain ⟨f, v⟩ := flit M (x := 4) (by rw [abs_of_pos (by norm_num)]; exact le_big (by norm_num))
    exact ⟨f, by rw [v]; exact rn_of_unbounded M ⟨1, 2, by norm_num, by norm_num, by norm_num⟩⟩
  have sl101 : sl.val ≤ (2 : ℝ) ^ (101 : ℤ) := by
    rw [esl]
    have S0 : 0 < r2.val + z2'.val := lt_of_lt_of_le (zpos _) Slo
    obtain ⟨sf2, sv2⟩ := fadd M rf zf (by rw [abs_of_pos S0]; exact Shi.trans (zle (by norm_num)))
    have s2 : (M.add_rn r2 z2').val ≤ 2 ^ (100 : ℤ) := by
      rw [sv2]; exact rn_le_of_le M (isFloat64Unbounded_zpow (by norm_num)) Shi
    have s20 : 0 ≤ (M.add_rn r2 z2').val := by rw [sv2]; exact rn_nonneg M S0.le
    obtain ⟨kf, -, k_hi⟩ := lit_pm M (x := 1 / 10 ^ 10)
      (le_trans (zle (show (-1000 : ℤ) ≤ -60 by norm_num)) (by norm_num)) (by norm_num)
    have k1 : (lit M (1 / 10 ^ 10)).val ≤ 1 := k_hi.trans (by unfold u; norm_num)
    have k0 : 0 ≤ (lit M (1 / 10 ^ 10)).val := by
      obtain ⟨-, k_lo, -⟩ := lit_pm M (x := 1 / 10 ^ 10)
        (le_trans (zle (show (-1000 : ℤ) ≤ -60 by norm_num)) (by norm_num)) (by norm_num)
      exact le_trans (mul_nonneg (by linarith) (by norm_num)) k_lo
    have prod : (lit M (1 / 10 ^ 10)).val * (M.add_rn r2 z2').val ≤ 2 ^ (100 : ℤ) := by
      have := mul_le_mul k1 s2 s20 zero_le_one
      rwa [one_mul] at this
    obtain ⟨-, tv⟩ := fmul M kf sf2 (by
      rw [abs_of_nonneg (mul_nonneg k0 s20)]; exact prod.trans (zle (by norm_num)))
    unfold pieces.sliver
    rw [tv]
    exact (rn_le_of_le M (isFloat64Unbounded_zpow (by norm_num)) prod).trans (zle (by norm_num))
  have four_b : 4 * sl.val ≤ 2 ^ (103 : ℤ) := by
    have : (2 : ℝ) ^ (103 : ℤ) = 4 * 2 ^ (101 : ℤ) := by
      rw [show (103 : ℤ) = 2 + 101 by norm_num, zpow_add₀ two_ne_zero]; norm_num
    linarith
  obtain ⟨qf, qv⟩ := fmul M quad.1 slf (by
    rw [quad.2, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 4 * sl.val)]; exact four_b.trans (zle (by norm_num)))
  rw [quad.2, show (4 : ℝ) * sl.val = 2 ^ 2 * sl.val by norm_num,
    rn_of_unbounded M (pow2_unb (isFloat64Unbounded_val slf) 2)] at qv
  have ba : |b.val - a.val| ≤ 2 ^ (1000 : ℤ) := by
    rw [abs_of_nonneg (sub_nonneg.2 ab)]
    exact (sub_le_self _ a0).trans (b400.trans (zle (by norm_num)))
  obtain ⟨df, dv⟩ := fsub M bf af ba
  have gt4 := (lt_fin' qf df).1 (by
    have := (le_fin' df qf).not.1 g4
    exact (lt_fin' qf df).2 (lt_of_not_ge this))
  rw [qv, dv] at gt4
  have wide : sl.val < b.val - a.val := by
    by_contra h
    have h' : b.val - a.val ≤ sl.val := le_of_not_gt h
    have : M.rn (b.val - a.val) ≤ sl.val := rn_le_of_le M (isFloat64Unbounded_val slf) h'
    linarith
  have altb : a.val < b.val := by linarith
  have ar : a.val ≤ (M.add_rn a sl).val ∧ (M.add_rn a sl).val ≤ b.val ∧ (M.add_rn a sl).IsFin := by
    obtain ⟨f, v⟩ := fadd M af slf (by
      rw [abs_of_nonneg (add_nonneg a0 slpos.le)]
      have : a.val + sl.val ≤ b.val := by linarith
      exact this.trans (b400.trans (zle (by norm_num))))
    exact ⟨by rw [v]; exact le_rn_of_le M au (le_add_of_nonneg_right slpos.le),
      by rw [v]; exact rn_le_of_le M bu (by linarith), f⟩
  have br : a.val ≤ (M.sub_rn b sl).val ∧ (M.sub_rn b sl).val ≤ b.val ∧ (M.sub_rn b sl).IsFin := by
    obtain ⟨f, v⟩ := fsub M bf slf (by
      rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ b.val - sl.val)]
      exact (sub_le_self _ slpos.le).trans (b400.trans (zle (by norm_num))))
    exact ⟨by rw [v]; exact le_rn_of_le M au (by linarith),
      by rw [v]; exact rn_le_of_le M bu (by linarith [slpos]), f⟩
  have tf : tl.IsFin := by rw [etl]; exact (tol_bounds M rf zf Slo Shi).1
  have notle : ∀ v : Float64Val, v.IsFin → a.val ≤ v.val → v.val ≤ b.val →
      ¬Float64Val.le (gap M lo hi v) tl → Float64Val.lt tl (gap M lo hi v) := by
    intro v vf av vb h
    rcases (at_ v vf av vb).1 with e | e
    · refine absurd ?_ h
      rw [e]
      cases tl <;> first | trivial | exact tf.elim
    · exact (lt_fin' tf e).2 (lt_of_not_ge fun g => h ((le_fin' e tf).2 g))
  by_cases g3 : single = true
  · rw [if_pos g3]
    refine ⟨fun rows hr => ?_, fun h => absurd g3 (by simp [h])⟩
    obtain ⟨_, req, hr⟩ := Prog.mem_bind.1 hr
    rw [Prog.mem_require] at req
    rw [Prog.mem_pure] at hr
    subst hr
    set a' := (if Float64Val.le (gap M lo hi a) tl then M.add_rn a sl else a) with ha'
    set b' := (if Float64Val.le (gap M lo hi b) tl then M.sub_rn b sl else b) with hb'
    have a'r : a.val ≤ a'.val ∧ a'.val ≤ b.val ∧ a'.IsFin := by
      rw [ha']; split_ifs
      · exact ar
      · exact ⟨le_rfl, ab, af⟩
    have b'r : a.val ≤ b'.val ∧ b'.val ≤ b.val ∧ b'.IsFin := by
      rw [hb']; split_ifs
      · exact br
      · exact ⟨ab, le_rfl, bf⟩
    refine close _ ?_ ?_
    · intro r hr
      rcases List.mem_append.1 hr with h | h
      · split_ifs at h with c
        · exact ⟨a, M.add_rn a sl, List.mem_singleton.1 h, af, ar.2.2, le_rfl, ar.1, ar.2.1⟩
        · exact absurd h (by simp)
      · split_ifs at h with c
        · exact ⟨M.sub_rn b sl, b, List.mem_singleton.1 h, br.2.2, bf, br.1, br.2.1, le_rfl⟩
        · exact absurd h (by simp)
    · intro v av vb le
      by_cases c1 : Float64Val.le (gap M lo hi a) tl ∧ v ≤ (M.add_rn a sl).val
      · exact ⟨row a (M.add_rn a sl), List.mem_append_left _ (by rw [if_pos c1.1]; simp), av, c1.2⟩
      by_cases c2 : Float64Val.le (gap M lo hi b) tl ∧ (M.sub_rn b sl).val ≤ v
      · exact ⟨row (M.sub_rn b sl) b, List.mem_append_right _ (by rw [if_pos c2.1]; simp), c2.2, vb⟩
      have va' : a'.val ≤ v := by
        rw [ha']; split_ifs with c
        · exact (le_of_not_ge fun g => c1 ⟨c, g⟩)
        · exact av
      have vb' : v ≤ b'.val := by
        rw [hb']; split_ifs with c
        · exact (le_of_not_ge fun g => c2 ⟨c, g⟩)
        · exact vb
      exact absurd (between a' b' a'r.2.2 b'r.2.2 a'r.1 a'r.2.1 b'r.1 b'r.2.1 req.1 req.2 v va' vb') (not_lt.2 le)
  · rw [if_neg g3]
    have sl600 : sl.val ≤ (2 : ℝ) ^ (600 : ℤ) := sl101.trans (zle (by norm_num))
    constructor
    · intro rows hr
      obtain ⟨n, m, p, q, hp, hq, req, rfl⟩ := hr
      obtain ⟨pf, ap, pb, pstop, prows, pcov⟩ := right_spec M (gap M lo hi) tl b row rowab bf b400 n a sl p af a0 ab
        (fun _ => ⟨slf, slpos.le, sl600⟩) hp
      obtain ⟨qf, pq, qb, qstop, qrows, qcov⟩ := left_spec M (gap M lo hi) tl p.2 row rowab pf (a0.trans ap) m b sl q
        bf pb b400 (fun _ => ⟨slf, slpos.le, sl600⟩) hq
      refine close _ ?_ ?_
      · intro r hr
        rcases List.mem_append.1 hr with h | h
        · exact prows r h
        · obtain ⟨x, y, h1, h2, h3, h4, h5, h6⟩ := qrows r h
          exact ⟨x, y, h1, h2, h3, ap.trans h4, h5, h6⟩
      · intro v av vb le
        have R : v ≤ p.2.val → a.val < p.2.val → ∃ row' ∈ p.1 ++ q.1, row'.a.val ≤ v ∧ v ≤ row'.b.val := by
          intro h1 h2
          obtain ⟨r, hr, h⟩ := pcov v av h1 h2
          exact ⟨r, List.mem_append_left _ hr, h⟩
        have L : q.2.val ≤ v → q.2.val < b.val → ∃ row' ∈ p.1 ++ q.1, row'.a.val ≤ v ∧ v ≤ row'.b.val := by
          intro h1 h2
          obtain ⟨r, hr, h⟩ := qcov v h1 vb h2
          exact ⟨r, List.mem_append_right _ hr, h⟩
        rcases lt_or_ge v p.2.val with h | h
        · exact R h.le (lt_of_le_of_lt av h)
        rcases lt_or_ge q.2.val v with h' | h'
        · exact L h'.le (lt_of_lt_of_le h' vb)
        rcases req with req | req
        · have qp := (le_fin' qf pf).1 req
          have e1 : v = p.2.val := le_antisymm (h'.trans qp) h
          have e2 : v = q.2.val := le_antisymm h' (qp.trans h)
          rcases lt_or_ge a.val p.2.val with g | g
          · exact R e1.le g
          · exact L e2.ge (by linarith)
        · exact absurd (between p.2 q.2 pf qf ap pb (ap.trans pq) qb req.1 req.2 v h h') (not_lt.2 le)
    · intro _
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (b.val / sl.val) (show (1 : ℝ) < 4 by norm_num)
      have big : b.val ≤ 4 ^ k * sl.val := by
        rw [div_lt_iff₀ slpos] at hk
        exact hk.le
      obtain ⟨n, p, hp⟩ := right_ends M (gap M lo hi) tl b row bf b400 k a sl af a0 ab
        (fun _ => ⟨slf, slpos.le, sl600, big⟩)
      obtain ⟨pf, ap, pb, pstop, -, -⟩ := right_spec M (gap M lo hi) tl b row rowab bf b400 n a sl p af a0 ab
        (fun _ => ⟨slf, slpos.le, sl600⟩) hp
      obtain ⟨m, q, hq⟩ := left_ends M (gap M lo hi) tl p.2 row pf (a0.trans ap) b k b sl bf pb b400 le_rfl
        (fun _ => ⟨slf, slpos.le, sl600, big⟩)
      obtain ⟨qf, pq, qb, qstop, -, -⟩ := left_spec M (gap M lo hi) tl p.2 row rowab pf (a0.trans ap) m b sl q
        bf pb b400 (fun _ => ⟨slf, slpos.le, sl600⟩) hq
      refine ⟨p.1 ++ q.1, n, m, p, q, hp, hq, ?_, rfl⟩
      rcases lt_or_ge p.2.val q.2.val with h | h
      swap
      · exact Or.inl ((le_fin' qf pf).2 h)
      right
      have pltb : p.2.val < b.val := lt_of_lt_of_le h qb
      exact ⟨notle p.2 pf ap pb fun g => pstop ⟨g, (lt_fin' pf bf).2 pltb⟩,
        notle q.2 qf (ap.trans pq) qb fun g => qstop ⟨g, (lt_fin' pf qf).2 h⟩⟩

/-- The join with `pieces`: its hypothesis `pieces.Covers` holds for the program's `_cover_interval`, so
`pieces.contract` can be used with it. -/
theorem _root_.holds.covers.pieces.covers_cover_interval (M : ArithModel) (single : Bool) (r2 z2 : Float64Val) :
    pieces.Covers M r2 z2 (_root_.holds.covers._cover_interval M single) := by
  intro i j kind a b lower upper sl tl ⟨inner, outer, pre⟩ sizes rows mem v y av vb low up
  obtain ⟨lo, -, hi, -, rows_ok, blo, bhi, cover, -, -⟩ :=
    (_root_.holds.covers._cover_interval.contract M single i j kind a b lower upper sl tl r2 z2 inner outer pre
      sizes).1 rows mem
  obtain ⟨row, rm, ra, rb, c1, c2⟩ := cover v y av vb low up
  obtain ⟨e1, e2, e3, e4, e5, -⟩ := rows_ok row rm
  refine ⟨row, rm, e1, e2, e3, ra, rb, fun h => ?_, fun h => ?_, by rw [e4]; exact c1, by rw [e5]; exact c2⟩
  · rw [e4] at h ⊢; exact vb.trans (blo h)
  · rw [e5] at h ⊢; exact vb.trans (bhi h)

end _cover_interval

/-! ## `Disc.cos_sin` (lines 209-211) -/

/-- PyTorch's cosh of a double (`Audit/Common/Assumptions.md`, section 3: 1 unit in the last place), with the
margin `100 u` of the page. At `+inf` it is `+inf`. -/
def torch.cosh (t : Float64Val) : Prog Float64Val := Prog.any fun h =>
  (NonNegOrInf t → NonNegOrInf h ∧ (h.IsFin → t.IsFin)) ∧
    (t.IsFin → h.IsFin → |h.val - Real.cosh t.val| ≤ 100 * u * Real.cosh t.val)

/-- PyTorch's cosine of a complex double (L1, section 8): the error that the page assumes. -/
def torch.ccos (c : ComplexF) : Prog ComplexF := Prog.any fun w =>
  ComplexF.IsFin c → ComplexF.IsFin w →
    ‖ComplexF.val w - Complex.cos (ComplexF.val c)‖ ≤
      9 * u * Real.cosh (ComplexF.val c).im + 20 * u * ‖Complex.cos (ComplexF.val c)‖

/-- PyTorch's sine of a complex double. -/
def torch.csin (c : ComplexF) : Prog ComplexF := Prog.any fun w =>
  ComplexF.IsFin c → ComplexF.IsFin w →
    ‖ComplexF.val w - Complex.sin (ComplexF.val c)‖ ≤
      9 * u * Real.cosh (ComplexF.val c).im + 20 * u * ‖Complex.sin (ComplexF.val c)‖

/-- The radius that line 210 passes to the two discs; `h` is the held cosh. -/
noncomputable def Disc.cos_sin.err (M : ArithModel) (r h : Float64Val) : Float64Val :=
  M.mul_rn (M.mul_rn (M.add_rn r (lit M (1 / 10 ^ 15))) h) (M.add_rn float64One (lit M (1 / 10 ^ 13)))

/-- `Disc.cos_sin` (lines 209-211): the two discs and whether the monitor counted an event. -/
noncomputable def Disc.cos_sin (M : ArithModel) (a : Disc) : Prog ((Disc × Disc) × Bool) := do
  let h ← torch.cosh (M.add_rn a.1.2.abs a.2)
  let c ← torch.ccos a.1
  let s ← torch.csin a.1
  let p ← Disc.__init__ M c (Disc.cos_sin.err M a.2 h)
  let q ← Disc.__init__ M s (Disc.cos_sin.err M a.2 h)
  pure ((p.1, q.1), p.2 || q.2)

private lemma sq_cos_le (z : ℂ) : ‖Complex.cos z‖ ≤ Real.cosh z.im ∧ ‖Complex.sin z‖ ≤ Real.cosh z.im := by
  have h1 := Real.sin_sq_add_cos_sq z.re
  have h2 := Real.cosh_sq z.im
  have c0 := (Real.cosh_pos z.im).le
  have key : ∀ w : ℂ, Complex.normSq w ≤ Real.cosh z.im ^ 2 → ‖w‖ ≤ Real.cosh z.im := fun w h => by
    rw [Complex.norm_def]
    exact (Real.sqrt_le_sqrt h).trans (le_of_eq (Real.sqrt_sq c0))
  constructor
  · refine key _ ?_
    have re : (Complex.cos z).re = Real.cos z.re * Real.cosh z.im := by
      rw [Complex.cos_eq]
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have im : (Complex.cos z).im = -(Real.sin z.re * Real.sinh z.im) := by
      rw [Complex.cos_eq]
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [Complex.normSq_apply, re, im]
    nlinarith [sq_nonneg (Real.sin z.re), sq_nonneg (Real.cos z.re)]
  · refine key _ ?_
    have re : (Complex.sin z).re = Real.sin z.re * Real.cosh z.im := by
      rw [Complex.sin_eq]
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have im : (Complex.sin z).im = Real.cos z.re * Real.sinh z.im := by
      rw [Complex.sin_eq]
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [Complex.normSq_apply, re, im]
    nlinarith [sq_nonneg (Real.sin z.re), sq_nonneg (Real.cos z.re)]

/-- Between the centre and a point of the disc the sine and the cosine change by at most `r cosh(|Im c| + r)`. -/
private lemma lipschitz {c x : ℂ} {r : ℝ} (hx : ‖x - c‖ ≤ r) :
    ‖Complex.cos x - Complex.cos c‖ ≤ r * Real.cosh (|c.im| + r) ∧
      ‖Complex.sin x - Complex.sin c‖ ≤ r * Real.cosh (|c.im| + r) := by
  have r0 : 0 ≤ r := (norm_nonneg _).trans hx
  set K := Real.cosh (|c.im| + r) with hK
  have bound : ∀ z ∈ Metric.closedBall c r, Real.cosh z.im ≤ K := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    rw [hK]
    refine Real.cosh_le_cosh.2 ?_
    have h1 : |z.im - c.im| ≤ r := by
      have := (Complex.abs_im_le_norm (z - c)).trans hz
      rwa [Complex.sub_im] at this
    rw [abs_of_nonneg (add_nonneg (abs_nonneg c.im) r0)]
    have h2 := abs_add_le (z.im - c.im) c.im
    rw [sub_add_cancel] at h2
    linarith
  have mc : c ∈ Metric.closedBall c r := Metric.mem_closedBall_self r0
  have mx : x ∈ Metric.closedBall c r := by rwa [Metric.mem_closedBall, dist_eq_norm]
  have K0 : 0 ≤ K := (Real.cosh_pos _).le
  have final : K * ‖x - c‖ ≤ r * K := by
    rw [mul_comm r]; exact mul_le_mul_of_nonneg_left hx K0
  constructor
  · refine le_trans ((convex_closedBall c r).norm_image_sub_le_of_norm_deriv_le
      (f := Complex.cos) (C := K) (fun z _ => Complex.differentiable_cos z) (fun z hz => ?_) mc mx) final
    rw [Complex.deriv_cos, norm_neg]
    exact (sq_cos_le z).2.trans (bound z hz)
  · refine le_trans ((convex_closedBall c r).norm_image_sub_le_of_norm_deriv_le
      (f := Complex.sin) (C := K) (fun z _ => Complex.differentiable_sin z) (fun z hz => ?_) mc mx) final
    rw [Complex.deriv_sin]
    exact (sq_cos_le z).1.trans (bound z hz)

private lemma cosh_sub_ge {A d : ℝ} (A0 : 0 ≤ A) (d0 : 0 ≤ d) : (1 - d) * Real.cosh A ≤ Real.cosh (A - d) := by
  have h1 : Real.sinh A * Real.sinh d ≤ Real.cosh A * Real.sinh d :=
    mul_le_mul_of_nonneg_right (Real.sinh_lt_cosh A).le (Real.sinh_nonneg_iff.2 d0)
  have h2 : Real.cosh A * (Real.cosh d - Real.sinh d) ≤ Real.cosh (A - d) := by
    rw [Real.cosh_sub]; linarith
  rw [Real.cosh_sub_sinh] at h2
  refine le_trans ?_ h2
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg d) (Real.cosh_pos A).le

/-- What one of the two calls of `Disc.__init__` gives. `f` is `cos` or `sin`. -/
private lemma one_of_two (M : ArithModel) {a d : Disc} {x : ℂ} {h : Float64Val} {w : ComplexF} {f : ℂ → ℂ}
    (ea : MidRad.Encloses a x)
    (hh : h ∈ torch.cosh (M.add_rn a.1.2.abs a.2))
    (hw : ComplexF.IsFin a.1 → ComplexF.IsFin w → ‖ComplexF.val w - f (ComplexF.val a.1)‖ ≤
      9 * u * Real.cosh (ComplexF.val a.1).im + 20 * u * ‖f (ComplexF.val a.1)‖)
    (hf : ‖f (ComplexF.val a.1)‖ ≤ Real.cosh (ComplexF.val a.1).im)
    (lip : ∀ r : ℝ, ‖x - ComplexF.val a.1‖ ≤ r → ‖f x - f (ComplexF.val a.1)‖ ≤
      r * Real.cosh (|(ComplexF.val a.1).im| + r))
    (mem : (d, false) ∈ Disc.__init__ M w (Disc.cos_sin.err M a.2 h)) :
    Hands d (f x) ∧ (d.2.IsFin → a.2.IsFin ∧
      ‖ComplexF.val d.1‖ ≤ (1 + 40 * u) * Real.cosh (ComplexF.val a.1).im) := by
  have hu0 := u_pos
  have hu := u_small
  rw [Disc.encloses_iff] at ea
  obtain ⟨rnn, ea⟩ := ea
  have inn : NonNegOrInf a.1.2.abs := by
    cases hc : a.1.2 with
    | finite v hv => exact ⟨by simp [Float64Val.abs], fun _ => abs_nonneg _⟩
    | posInf => exact ⟨by simp [Float64Val.abs], fun f => f.elim⟩
    | negInf => exact ⟨by simp [Float64Val.abs], fun f => f.elim⟩
    | nan => exact ⟨by simp [Float64Val.abs], fun f => f.elim⟩
  have tnn := nonNegOrInf_add_rn M inn rnn
  obtain ⟨hnn, hfin⟩ := hh.1 tnn
  obtain ⟨qf, q_lo, q_hi⟩ : (lit M (1 / 10 ^ 15)).IsFin ∧ 9006 / 1000 * u ≤ (lit M (1 / 10 ^ 15)).val ∧
      (lit M (1 / 10 ^ 15)).val ≤ 901 / 100 * u := by
    have h := lit_pm M (x := 1 / 10 ^ 15)
      (le_trans (zpow_le_zpow_right₀ one_le_two (show (-1000 : ℤ) ≤ -60 by norm_num)) (by norm_num)) (by norm_num)
    exact ⟨h.1, le_trans (by unfold u; norm_num) h.2.1, h.2.2.trans (by unfold u; norm_num)⟩
  set q := lit M (1 / 10 ^ 15) with hq
  have q0 : 0 < q.val := lt_of_lt_of_le (mul_pos (by norm_num) hu0) q_lo
  have qnn : NonNegOrInf q := nonNegOrInf_of_fin qf q0.le
  obtain ⟨kf, k_lo, k_hi⟩ : (M.add_rn float64One (lit M (1 / 10 ^ 13))).IsFin ∧
      1 + 850 * u ≤ (M.add_rn float64One (lit M (1 / 10 ^ 13))).val ∧
      (M.add_rn float64One (lit M (1 / 10 ^ 13))).val ≤ 11 / 10 := by
    have h := lit_pm M (x := 1 / 10 ^ 13)
      (le_trans (zpow_le_zpow_right₀ one_le_two (show (-1000 : ℤ) ≤ -60 by norm_num)) (by norm_num)) (by norm_num)
    obtain ⟨lf, l_lo, l_hi⟩ := h
    have l0 : 0 ≤ (lit M (1 / 10 ^ 13)).val := le_trans (mul_nonneg (by linarith) (by norm_num)) l_lo
    have l1 : (lit M (1 / 10 ^ 13)).val ≤ 1 / 10 ^ 12 := l_hi.trans (by unfold u; norm_num)
    have one : float64One.IsFin := trivial
    obtain ⟨f, v⟩ := fadd M one lf (by
      rw [val_float64One, abs_of_nonneg (by linarith)]
      exact le_big (by linarith))
    rw [val_float64One] at v
    have n : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 + (lit M (1 / 10 ^ 13)).val := by
      refine le_trans ?_ (le_add_of_nonneg_right l0)
      have := zpow_le_zpow_right₀ (one_le_two : (1 : ℝ) ≤ 2) (show (-1022 : ℤ) ≤ 0 by norm_num)
      rwa [zpow_zero] at this
    refine ⟨f, ?_, ?_⟩
    · rw [v]
      refine le_trans ?_ (rn_ge_of_normal M n)
      have h1 : (1 - u) * (1 + (1 - u) * (1 / 10 ^ 13)) ≤ (1 - u) * (1 + (lit M (1 / 10 ^ 13)).val) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      refine le_trans ?_ h1
      unfold u; norm_num
    · rw [v]
      refine (rn_le_of_normal M n).trans ?_
      have h1 := mul_le_mul (show 1 + u ≤ 1001 / 1000 by linarith) (show 1 + (lit M (1 / 10 ^ 13)).val ≤ 1001 / 1000 by linarith)
        (by linarith) (by norm_num)
      exact h1.trans (by norm_num)
  set k := M.add_rn float64One (lit M (1 / 10 ^ 13)) with hk
  have k0 : 0 ≤ k.val := le_trans (by linarith) k_lo
  have knn : NonNegOrInf k := nonNegOrInf_of_fin kf k0
  have errnn : NonNegOrInf (Disc.cos_sin.err M a.2 h) :=
    nonNegOrInf_mul_rn M (nonNegOrInf_mul_rn M (nonNegOrInf_add_rn M rnn qnn) hnn) knn
  obtain ⟨d1, dnn, -, -, -, -⟩ := Disc.__init__.contract M errnn mem
  have facts : d.2.IsFin → a.2.IsFin ∧ ComplexF.IsFin a.1 ∧ ComplexF.IsFin w ∧
      (Disc.cos_sin.err M a.2 h).IsFin ∧ ‖ComplexF.val w - f (ComplexF.val a.1)‖ ≤
        9 * u * Real.cosh (ComplexF.val a.1).im + 20 * u * ‖f (ComplexF.val a.1)‖ ∧
      ‖f x - f (ComplexF.val a.1)‖ + 9 * u * Real.cosh (ComplexF.val a.1).im +
          600 * u ^ 2 * Real.cosh (ComplexF.val a.1).im ≤ (Disc.cos_sin.err M a.2 h).val := by
    intro df
    obtain ⟨-, -, fin, -, -, -⟩ := Disc.__init__.contract M errnn mem
    obtain ⟨wf, ef, -⟩ := fin df
    obtain ⟨Pf, -⟩ := mul_rn_isFin_args M ef
    obtain ⟨Sf, hf'⟩ := mul_rn_isFin_args M Pf
    obtain ⟨rf, -⟩ := add_rn_isFin_args M Sf
    obtain ⟨cf, xc⟩ := ea rf
    change ComplexF.IsFin a.1 at cf
    change ‖x - ComplexF.val a.1‖ ≤ a.2.val at xc
    refine ⟨rf, cf, wf, ef, hw cf wf, ?_⟩
    have tf : (M.add_rn a.1.2.abs a.2).IsFin := hfin hf'
    obtain ⟨af, -⟩ := add_rn_isFin_args M tf
    have r0 : 0 ≤ a.2.val := rnn.2 rf
    have av : a.1.2.abs.val = |(ComplexF.val a.1).im| := by
      change a.1.2.abs.val = |a.1.2.val|
      obtain ⟨y, hy, e⟩ := exists_finite_of_isFin cf.2
      rw [e]; rfl
    set A := |(ComplexF.val a.1).im| + a.2.val with hA
    have A0 : 0 ≤ A := add_nonneg (abs_nonneg _) r0
    set t := M.add_rn a.1.2.abs a.2 with ht
    have tv : t.val = M.rn A := by rw [ht, add_rn_val M tf, av]
    have t_lo : A - u * A ≤ t.val := by
      have := abs_le.1 (rn_add_err M (isFloat64Unbounded_val af) (isFloat64Unbounded_val rf))
      rw [av, abs_of_nonneg A0, ← tv] at this
      rw [hA] at this ⊢
      linarith [this.1]
    have t0 : 0 ≤ t.val := by rw [tv]; exact rn_nonneg M A0
    have hb := hh.2 tf hf'
    have C1 : 1 ≤ Real.cosh t.val := Real.one_le_cosh _
    have h_lo : (1 - 100 * u) * Real.cosh t.val ≤ h.val := by
      have := (abs_le.1 hb).1; linarith
    have h0 : 0 ≤ h.val := le_trans (mul_nonneg (by linarith) (by linarith)) h_lo
    -- the argument is finite only below 712
    have Ab : A ≤ 713 := by
      have h1 : h.val ≤ (2 : ℝ) ^ (1024 : ℤ) := by
        have := abs_val_le_omegaMax hf'
        rw [abs_of_nonneg h0] at this
        exact this.trans omegaMax_lt_two_zpow.le
      have h2 : Real.exp t.val ≤ 2 ^ (1027 : ℕ) := by
        have h3 : Real.exp t.val ≤ 2 * Real.cosh t.val := by
          rw [Real.cosh_eq]; linarith [Real.exp_pos (-t.val)]
        have h4 : (1 / 2 : ℝ) * Real.cosh t.val ≤ (1 - 100 * u) * Real.cosh t.val :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        have c2 : Real.cosh t.val ≤ 2 * h.val := by linarith
        have c3 : Real.exp t.val ≤ 4 * h.val := by linarith
        refine c3.trans ((mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 4 by norm_num)).trans ?_)
        have e4 : (4 : ℝ) * 2 ^ (1024 : ℤ) = 2 ^ (1026 : ℤ) := by
          rw [show (1026 : ℤ) = 2 + 1024 from rfl, zpow_add₀ two_ne_zero (2 : ℤ)]
          congr 1
          norm_num
        rw [e4, ← zpow_natCast (2 : ℝ) 1027]
        exact zpow_le_zpow_right₀ one_le_two (by norm_num)
      have h7 : t.val ≤ 712 := by
        have h8 : t.val ≤ Real.log (2 ^ 1027) := by
          rw [Real.le_log_iff_exp_le (pow_pos two_pos _)]; exact h2
        rw [Real.log_pow] at h8
        have h9 := Real.log_two_lt_d9
        have h10 : ((1027 : ℕ) : ℝ) * Real.log 2 ≤ 1027 * 0.6931471808 := by
          push_cast; exact mul_le_mul_of_nonneg_left h9.le (by norm_num)
        exact h8.trans (h10.trans (by norm_num))
      have h11 : u * A ≤ A / 1000 := by
        have := mul_le_mul_of_nonneg_right (show u ≤ 1 / 1000 by linarith) A0; linarith
      linarith
    have uA : u * A ≤ 713 * u := by
      have := mul_le_mul_of_nonneg_left Ab hu0.le; linarith
    set K := Real.cosh A with hK
    have K1 : 1 ≤ K := Real.one_le_cosh _
    have coshK : (1 - 713 * u) * K ≤ Real.cosh t.val := by
      have h1 := cosh_sub_ge A0 (mul_nonneg hu0.le A0)
      have h2 : Real.cosh (A - u * A) ≤ Real.cosh t.val := by
        refine Real.cosh_le_cosh.2 ?_
        have : 0 ≤ A - u * A := by
          have := mul_le_mul_of_nonneg_right (show u ≤ 1 by linarith) A0; linarith
        rw [abs_of_nonneg this, abs_of_nonneg t0]; exact t_lo
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (by linarith)) (h1.trans h2)
      linarith
    have h_K : (1 - 100 * u) * ((1 - 713 * u) * K) ≤ h.val :=
      le_trans (mul_le_mul_of_nonneg_left coshK (by linarith)) h_lo
    have h_half : 1 / 2 ≤ h.val := by
      have h1 : (1 - 100 * u) * 1 ≤ (1 - 100 * u) * Real.cosh t.val :=
        mul_le_mul_of_nonneg_left C1 (by linarith)
      linarith
    -- the radius
    have sb : (M.add_rn a.2 q).val = M.rn (a.2.val + q.val) := add_rn_val M Sf
    have rq0 : 0 ≤ a.2.val + q.val := add_nonneg r0 q0.le
    have s_lo : (1 - u) * (a.2.val + q.val) ≤ (M.add_rn a.2 q).val := by
      have := (abs_le.1 (rn_add_err M (isFloat64Unbounded_val rf) (isFloat64Unbounded_val qf))).1
      rw [abs_of_nonneg rq0, ← sb] at this
      linarith
    have s0 : 0 ≤ (M.add_rn a.2 q).val := le_trans (mul_nonneg (by linarith) rq0) s_lo
    have rq_low : (2 : ℝ) ^ (-60 : ℤ) ≤ (1 - u) * (a.2.val + q.val) := by
      have h1 : (2 : ℝ) ^ (-60 : ℤ) ≤ (1 - u) * (9006 / 1000 * u) := by unfold u; norm_num [zpow_neg]
      exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
    have prod_n : (2 : ℝ) ^ (-1022 : ℤ) ≤ (M.add_rn a.2 q).val * h.val := by
      have h1 := mul_le_mul (rq_low.trans s_lo) h_half (by norm_num) s0
      refine le_trans ?_ h1
      rw [show (1 / 2 : ℝ) = 2 ^ (-1 : ℤ) by norm_num [zpow_neg], ← zpow_add₀ two_ne_zero]
      exact zpow_le_zpow_right₀ one_le_two (by norm_num)
    have pv : (M.mul_rn (M.add_rn a.2 q) h).val = M.rn ((M.add_rn a.2 q).val * h.val) := mul_rn_val M Pf
    have p_lo : (1 - u) * ((M.add_rn a.2 q).val * h.val) ≤ (M.mul_rn (M.add_rn a.2 q) h).val := by
      rw [pv]; exact rn_ge_of_normal M prod_n
    have p_n : (2 : ℝ) ^ (-1022 : ℤ) ≤ (M.mul_rn (M.add_rn a.2 q) h).val := by
      rw [pv]
      exact le_rn_of_le M (isFloat64Unbounded_zpow (by norm_num)) prod_n
    have p0 : 0 ≤ (M.mul_rn (M.add_rn a.2 q) h).val := le_trans (zpow_pos two_pos _).le p_n
    have ev : (Disc.cos_sin.err M a.2 h).val = M.rn ((M.mul_rn (M.add_rn a.2 q) h).val * k.val) :=
      mul_rn_val M ef
    have e_lo : (1 - u) * ((M.mul_rn (M.add_rn a.2 q) h).val * k.val) ≤ (Disc.cos_sin.err M a.2 h).val := by
      rw [ev]
      refine rn_ge_of_normal M (p_n.trans (le_mul_of_one_le_right p0 (le_trans (by linarith) k_lo)))
    have chain : (1 - u) * ((1 - u) * (((1 - u) * (a.2.val + q.val)) *
        ((1 - 100 * u) * ((1 - 713 * u) * K))) * (1 + 850 * u)) ≤ (Disc.cos_sin.err M a.2 h).val := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (by linarith)) e_lo
      refine mul_le_mul ?_ k_lo (by linarith) p0
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (by linarith)) p_lo
      exact mul_le_mul s_lo h_K (mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))) s0
    have factor : 1 + 30 * u ≤ (1 - u) ^ 3 * (1 - 100 * u) * (1 - 713 * u) * (1 + 850 * u) := by
      unfold u; norm_num
    have err_lo : (1 + 30 * u) * ((a.2.val + q.val) * K) ≤ (Disc.cos_sin.err M a.2 h).val := by
      refine le_trans ?_ chain
      have e : (1 - u) * ((1 - u) * (((1 - u) * (a.2.val + q.val)) *
          ((1 - 100 * u) * ((1 - 713 * u) * K))) * (1 + 850 * u)) =
          ((1 - u) ^ 3 * (1 - 100 * u) * (1 - 713 * u) * (1 + 850 * u)) * ((a.2.val + q.val) * K) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right factor (mul_nonneg rq0 (by linarith))
    have l1 := lip a.2.val xc
    have coshim : Real.cosh (ComplexF.val a.1).im ≤ K := by
      refine Real.cosh_le_cosh.2 ?_
      rw [abs_of_nonneg A0, hA]
      exact le_add_of_nonneg_right r0
    set Ci := Real.cosh (ComplexF.val a.1).im with hCi
    have Ci0 : 0 ≤ Ci := (Real.cosh_pos _).le
    have K0 : 0 ≤ K := by linarith
    have h1 : 9 * u * Ci + 600 * u ^ 2 * Ci ≤ q.val * K := by
      have h2 : 9 * u + 600 * u ^ 2 ≤ q.val := le_trans (by unfold u; norm_num) q_lo
      have h3 := mul_le_mul h2 coshim Ci0 q0.le
      linarith
    have h4 : (a.2.val + q.val) * K ≤ (1 + 30 * u) * ((a.2.val + q.val) * K) :=
      le_mul_of_one_le_left (mul_nonneg rq0 K0) (by linarith)
    have e5 : (a.2.val + q.val) * K = a.2.val * K + q.val * K := by ring
    linarith
  have res : Hands d (f x) := by
    refine init_reserve M errnn mem (f x) fun df => ?_
    obtain ⟨rf, cf, wf, ef, near, big⟩ := facts df
    set C := ComplexF.val w with hC
    set F := f (ComplexF.val a.1) with hF
    set Ci := Real.cosh (ComplexF.val a.1).im with hCi
    have Ci0 : 0 ≤ Ci := (Real.cosh_pos _).le
    have tri : ‖f x - C‖ ≤ ‖f x - F‖ + ‖C - F‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub (f x) F C
      rwa [norm_sub_rev F C] at this
    have FC : ‖F‖ ≤ ‖C‖ + ‖C - F‖ := by
      have := norm_le_norm_add_norm_sub' F C
      rwa [norm_sub_rev F C] at this
    have FCi : u * ‖F‖ ≤ u * Ci := mul_le_mul_of_nonneg_left hf hu0.le
    have near' : ‖C - F‖ ≤ 29 * u * Ci := by linarith
    have uF : 20 * u * ‖F‖ ≤ 20 * u * ‖C‖ + 580 * u ^ 2 * Ci := by
      have h1 := mul_le_mul_of_nonneg_left (FC.trans (add_le_add le_rfl near')) (show 0 ≤ 20 * u by linarith)
      have e : 20 * u * (‖C‖ + 29 * u * Ci) = 20 * u * ‖C‖ + 580 * u ^ 2 * Ci := by ring
      linarith
    have e0 : 0 ≤ (Disc.cos_sin.err M a.2 h).val := by
      refine errnn.2 ef
    have uu : 0 ≤ u ^ 2 * Ci := mul_nonneg (sq_nonneg _) Ci0
    have s1 : (Disc.cos_sin.err M a.2 h).val ≤ (Disc.cos_sin.err M a.2 h).val * (1 + 30 * u) :=
      le_mul_of_one_le_right e0 (by linarith)
    have s2 : 20 * u * ‖C‖ ≤ 24 * u * ‖C‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have s3 : (0 : ℝ) ≤ 2 ^ (-999 : ℤ) := (zpow_pos two_pos _).le
    linarith
  refine ⟨res, fun df => ?_⟩
  obtain ⟨rf, cf, wf, ef, near, -⟩ := facts df
  refine ⟨rf, ?_⟩
  rw [d1]
  set Ci := Real.cosh (ComplexF.val a.1).im with hCi
  have Ci0 : 0 ≤ Ci := (Real.cosh_pos _).le
  have h1 := norm_le_norm_add_norm_sub' (ComplexF.val w) (f (ComplexF.val a.1))
  have FCi : u * ‖f (ComplexF.val a.1)‖ ≤ u * Ci := mul_le_mul_of_nonneg_left hf hu0.le
  have h2 : 0 ≤ u * Ci := mul_nonneg hu0.le Ci0
  linarith

/-- **`Disc.cos_sin`** (lines 209-211). `a` encloses `x`, no event. The two new discs are made by `Disc.__init__` with no event and enclose `cos x` and
`sin x` with reserve. If one of the radii is finite, so is the radius of `a`, and the centre is not larger than
`(1 + 40 u) cosh(Im c)`. -/
theorem Disc.cos_sin.contract (M : ArithModel) {a : Disc} {x : ℂ} (ea : MidRad.Encloses a x)
    (p q : Disc) (mem : ((p, q), false) ∈ Disc.cos_sin M a) :
    (Hands p (Complex.cos x) ∧ (p.2.IsFin → a.2.IsFin ∧
        ‖ComplexF.val p.1‖ ≤ (1 + 40 * u) * Real.cosh (ComplexF.val a.1).im)) ∧
      (Hands q (Complex.sin x) ∧ (q.2.IsFin → a.2.IsFin ∧
        ‖ComplexF.val q.1‖ ≤ (1 + 40 * u) * Real.cosh (ComplexF.val a.1).im)) := by
  unfold Disc.cos_sin at mem
  obtain ⟨h, hh, m1⟩ := Prog.mem_bind.1 mem
  obtain ⟨c, hc, m2⟩ := Prog.mem_bind.1 m1
  obtain ⟨s, hs, m3⟩ := Prog.mem_bind.1 m2
  obtain ⟨P, hP, m4⟩ := Prog.mem_bind.1 m3
  obtain ⟨Q, hQ, m5⟩ := Prog.mem_bind.1 m4
  rw [Prog.mem_pure] at m5
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 m5
  obtain ⟨ep, eq⟩ := Prod.ext_iff.1 e1
  change p = P.1 at ep
  change q = Q.1 at eq
  change false = (P.2 || Q.2) at e2
  obtain ⟨P2, Q2⟩ := Bool.or_eq_false_iff.1 e2.symm
  have mp : (p, false) ∈ Disc.__init__ M c (Disc.cos_sin.err M a.2 h) := by
    rw [ep, ← P2]; exact hP
  have mq : (q, false) ∈ Disc.__init__ M s (Disc.cos_sin.err M a.2 h) := by
    rw [eq, ← Q2]; exact hQ
  exact ⟨one_of_two M (f := Complex.cos) ea hh hc (sq_cos_le _).1 (fun r hr => (lipschitz hr).1) mp,
    one_of_two M (f := Complex.sin) ea hh hs (sq_cos_le _).2 (fun r hr => (lipschitz hr).2) mq⟩

theorem Disc.cos_sin.exists_result (M : ArithModel) (a : Disc) : ∃ p, p ∈ Disc.cos_sin M a := by
  refine Prog.exists_bind (p := torch.cosh _) ?_ fun h _ => ?_
  · refine ⟨.posInf, fun _ => ⟨⟨by simp, fun f => f.elim⟩, fun f => f.elim⟩, fun _ f => f.elim⟩
  refine Prog.exists_bind (p := torch.ccos _) ⟨(.posInf, .posInf), fun _ f => f.1.elim⟩ fun c _ => ?_
  refine Prog.exists_bind (p := torch.csin _) ⟨(.posInf, .posInf), fun _ f => f.1.elim⟩ fun s _ => ?_
  refine Prog.exists_bind (Disc.__init__.exists_result M _ _) fun P _ => ?_
  refine Prog.exists_bind (Disc.__init__.exists_result M _ _) fun Q _ => ?_
  exact Prog.exists_pure _

/-! ## The hypothesis on the size of the centre that `inv` and `sqrt` take -/

/-- "A finite radius implies `|centre| <= 2^1000`" does **not** follow from `Disc.__init__` with no event: the monitor
`disc` looks at small moduli only. A disc with centre `2^1010` and radius 0 is made with a finite radius. So
`param_map` has to supply the bound from the sizes of its arguments. -/
theorem Disc.__init__.large_centre (M : ArithModel) :
    ∃ d : Disc, (d, false) ∈ Disc.__init__ M (lit M (2 ^ (1010 : ℤ)), float64Zero) float64Zero ∧
      d.2.IsFin ∧ (2 : ℝ) ^ (1000 : ℤ) < ‖ComplexF.val d.1‖ := by
  have hu0 := u_pos
  have hu := u_small
  have i1023 : (2 : ℝ) ^ (1010 : ℤ) ≤ omegaMax := two_zpow_le_omegaMax (by norm_num)
  have big0 : (0 : ℝ) ≤ 2 ^ (1010 : ℤ) := (zpow_pos two_pos _).le
  obtain ⟨sf, sv⟩ := lit_val M (x := 2 ^ (1010 : ℤ)) (by rwa [abs_of_nonneg big0])
  rw [rn_of_unbounded M (isFloat64Unbounded_zpow (by norm_num))] at sv
  set s := lit M (2 ^ (1010 : ℤ)) with hs
  have cval : ComplexF.val (s, float64Zero) = ((2 ^ (1010 : ℤ) : ℝ) : ℂ) := by
    apply Complex.ext
    · change s.val = _; rw [sv, Complex.ofReal_re]
    · change float64Zero.val = _; rw [val_float64Zero, Complex.ofReal_im]
  have cnorm : ‖ComplexF.val (s, float64Zero)‖ = 2 ^ (1010 : ℤ) := by
    rw [cval, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg big0]
  have c0 : ComplexF.val (s, float64Zero) ≠ 0 := by
    intro e
    rw [e, norm_zero] at cnorm
    exact (zpow_pos (two_pos (α := ℝ)) (1010 : ℤ)).ne cnorm
  have cf : ComplexF.IsFin (s, float64Zero) := ⟨sf, trivial⟩
  have mem : s ∈ torch.cabs (s, float64Zero) := by
    refine ⟨nonNegOrInf_of_fin sf (by rw [sv]; exact big0), fun _ _ => sf,
      fun _ => ⟨cf, fun e => absurd e c0, fun _ => ?_, fun _ small => ?_⟩⟩
    · rw [sv, cnorm, sub_self, abs_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) hu0.le) big0
    · rw [cnorm] at small
      exact absurd small (not_lt.2 (zpow_le_zpow_right₀ one_le_two (by norm_num)))
  refine ⟨((s, float64Zero), M.add_rn (M.mul_rn (M.add_rn float64Zero (M.mul_rn (lit M (4 / 10 ^ 15)) s))
    (M.add_rn float64One (lit M (4 / 10 ^ 15)))) (lit M (1 / 10 ^ 140))),
    Prog.mem_bind.2 ⟨s, mem, Prog.mem_pure.2 ?_⟩, ?_, ?_⟩
  · have ev : disc_event s = false := by
      unfold disc_event
      classical
      rw [decide_eq_false_iff_not]
      rintro ⟨-, -, lt⟩
      rw [sv, abs_of_nonneg big0] at lt
      exact absurd lt (not_lt.2 (zpow_le_zpow_right₀ one_le_two (by norm_num)))
    rw [ev]
  · change (M.add_rn (M.mul_rn (M.add_rn float64Zero (M.mul_rn (lit M (4 / 10 ^ 15)) s))
      (M.add_rn float64One (lit M (4 / 10 ^ 15)))) (lit M (1 / 10 ^ 140))).IsFin
    have m140 : (10 : ℝ) ^ (-140 : ℤ) = 1 / 10 ^ 140 := by norm_num [zpow_neg]
    obtain ⟨qf, -, q_hi⟩ := lit_pm M (x := 4 / 10 ^ 15)
      (le_trans (zpow_le_zpow_right₀ one_le_two (show (-1000 : ℤ) ≤ -60 by norm_num)) (by norm_num)) (by norm_num)
    have q1 : (lit M (4 / 10 ^ 15)).val ≤ 1 / 10 ^ 10 := q_hi.trans (by unfold u; norm_num)
    have q0 : 0 ≤ (lit M (4 / 10 ^ 15)).val := by
      obtain ⟨-, q_lo, -⟩ := lit_pm M (x := 4 / 10 ^ 15)
        (le_trans (zpow_le_zpow_right₀ one_le_two (show (-1000 : ℤ) ≤ -60 by norm_num)) (by norm_num)) (by norm_num)
      exact le_trans (mul_nonneg (by linarith) (by norm_num)) q_lo
    have i1005 : (2 : ℝ) ^ (1005 : ℤ) ≤ 2 ^ (1000 : ℤ) * 32 := by
      rw [show (1005 : ℤ) = 1000 + 5 by norm_num, zpow_add₀ two_ne_zero]; norm_num
    have s1010 : (2 : ℝ) ^ (1010 : ℤ) = 2 ^ (1000 : ℤ) * 1024 := by
      rw [show (1010 : ℤ) = 1000 + 10 by norm_num, zpow_add₀ two_ne_zero]; norm_num
    have T0 : (0 : ℝ) < 2 ^ (1000 : ℤ) := zpow_pos two_pos _
    have p_le : (lit M (4 / 10 ^ 15)).val * s.val ≤ 2 ^ (990 : ℤ) := by
      rw [sv]
      have h1 : (4 / 10 ^ 15 : ℝ) ≤ 4 / 10 ^ 15 := le_rfl
      have q2 : (lit M (4 / 10 ^ 15)).val ≤ 2 ^ (-20 : ℤ) := q_hi.trans (by unfold u; norm_num [zpow_neg])
      have := mul_le_mul_of_nonneg_right q2 big0
      rwa [← zpow_add₀ two_ne_zero, show (-20 : ℤ) + 1010 = 990 by norm_num] at this
    have p0 : 0 ≤ (lit M (4 / 10 ^ 15)).val * s.val := mul_nonneg q0 (by rw [sv]; exact big0)
    obtain ⟨pf, pv⟩ := fmul M qf sf (by
      rw [abs_of_nonneg p0]; exact p_le.trans (zpow_le_zpow_right₀ one_le_two (by norm_num)))
    have P0 : 0 ≤ (M.mul_rn (lit M (4 / 10 ^ 15)) s).val := by rw [pv]; exact rn_nonneg M p0
    have P1 : (M.mul_rn (lit M (4 / 10 ^ 15)) s).val ≤ 2 ^ (990 : ℤ) := by
      rw [pv]; exact rn_le_of_le M (isFloat64Unbounded_zpow (by norm_num)) p_le
    have z : float64Zero.IsFin := trivial
    obtain ⟨af, av⟩ := fadd M z pf (by
      rw [val_float64Zero, zero_add, abs_of_nonneg P0]
      exact P1.trans (zpow_le_zpow_right₀ one_le_two (by norm_num)))
    rw [val_float64Zero, zero_add, rn_of_unbounded M (isFloat64Unbounded_val pf)] at av
    have one : float64One.IsFin := trivial
    obtain ⟨kf, kv⟩ := fadd M one qf (by
      rw [val_float64One, abs_of_nonneg (by linarith)]; exact le_big (by linarith))
    rw [val_float64One] at kv
    have two : IsFloat64Unbounded (2 : ℝ) := by
      have := isFloat64Unbounded_zpow (e := 1) (by norm_num)
      rwa [zpow_one] at this
    have K0 : 0 ≤ (M.add_rn float64One (lit M (4 / 10 ^ 15))).val := by
      rw [kv]; exact rn_nonneg M (by linarith)
    have K2 : (M.add_rn float64One (lit M (4 / 10 ^ 15))).val ≤ 2 := by
      rw [kv]; exact rn_le_of_le M two (by linarith)
    have w_le : (M.add_rn float64Zero (M.mul_rn (lit M (4 / 10 ^ 15)) s)).val *
        (M.add_rn float64One (lit M (4 / 10 ^ 15))).val ≤ 2 ^ (991 : ℤ) := by
      rw [av]
      have := mul_le_mul P1 K2 K0 (zpow_pos two_pos _).le
      rwa [show (991 : ℤ) = 990 + 1 by norm_num, zpow_add₀ two_ne_zero, zpow_one]
    have w0 : 0 ≤ (M.add_rn float64Zero (M.mul_rn (lit M (4 / 10 ^ 15)) s)).val *
        (M.add_rn float64One (lit M (4 / 10 ^ 15))).val := mul_nonneg (by rw [av]; exact P0) K0
    obtain ⟨mf, mv⟩ := fmul M af kf (by
      rw [abs_of_nonneg w0]; exact w_le.trans (zpow_le_zpow_right₀ one_le_two (by norm_num)))
    have tiny : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 10 ^ 140 := by
      have h1 : (10 : ℝ) ^ 140 ≤ (2 ^ 4) ^ 140 := pow_le_pow_left₀ (by norm_num) (by norm_num) 140
      have h2 : ((2 : ℝ) ^ 4) ^ 140 ≤ 2 ^ 1000 := by
        rw [← pow_mul]; exact pow_le_pow_right₀ one_le_two (by norm_num)
      rw [zpow_neg, one_div]
      refine inv_anti₀ (by positivity) ?_
      rw [show (1000 : ℤ) = ((1000 : ℕ) : ℤ) from rfl, zpow_natCast]
      exact h1.trans h2
    obtain ⟨ef, -, e_hi⟩ := lit_pm M (x := 1 / 10 ^ 140) tiny (by norm_num)
    have e1 : (lit M (1 / 10 ^ 140)).val ≤ 1 := e_hi.trans (by unfold u; norm_num)
    have e0 : 0 ≤ (lit M (1 / 10 ^ 140)).val := by
      obtain ⟨-, e_lo, -⟩ := lit_pm M (x := 1 / 10 ^ 140) tiny (by norm_num)
      exact le_trans (mul_nonneg (by linarith) (by positivity)) e_lo
    refine (fadd M mf ef ?_).1
    have m0 : 0 ≤ (M.mul_rn (M.add_rn float64Zero (M.mul_rn (lit M (4 / 10 ^ 15)) s))
        (M.add_rn float64One (lit M (4 / 10 ^ 15)))).val := by rw [mv]; exact rn_nonneg M w0
    have m1 : (M.mul_rn (M.add_rn float64Zero (M.mul_rn (lit M (4 / 10 ^ 15)) s))
        (M.add_rn float64One (lit M (4 / 10 ^ 15)))).val ≤ 2 ^ (991 : ℤ) := by
      rw [mv]; exact rn_le_of_le M (isFloat64Unbounded_zpow (by norm_num)) w_le
    rw [abs_of_nonneg (add_nonneg m0 e0)]
    have one_le : (1 : ℝ) ≤ 2 ^ (991 : ℤ) := by
      have := zpow_le_zpow_right₀ (one_le_two : (1 : ℝ) ≤ 2) (show (0 : ℤ) ≤ 991 by norm_num)
      rwa [zpow_zero] at this
    have h992 : (2 : ℝ) ^ (991 : ℤ) * 2 ≤ 2 ^ (1000 : ℤ) := by
      have e : (2 : ℝ) ^ (991 : ℤ) * 2 = 2 ^ (992 : ℤ) := by
        rw [show (992 : ℤ) = 991 + 1 by norm_num, zpow_add₀ two_ne_zero, zpow_one]
      rw [e]; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
    exact (add_le_add m1 (e1.trans one_le)).trans ((mul_two _).symm.le.trans h992)
  · change (2 : ℝ) ^ (1000 : ℤ) < ‖ComplexF.val (s, float64Zero)‖
    rw [cnorm]
    exact zpow_lt_zpow_right₀ one_lt_two (by norm_num)

/-! ## `param_map` in the mode "discs" (lines 230-271) -/

namespace param_map

/-- `(y - x) / 2` of lines 235, 236. -/
noncomputable def half (M : ArithModel) (x y : Float64Val) : Float64Val := M.div_rn (M.sub_rn y x) float64Two

/-- `(y + x) / 2` of lines 235, 236. -/
noncomputable def mean (M : ArithModel) (x y : Float64Val) : Float64Val := M.div_rn (M.add_rn y x) float64Two

/-- Lines 235, 236: `s * half + mean`. -/
noncomputable def affine (M : ArithModel) (s : Disc) (x y : Float64Val) : Prog (Disc × Bool) := do
  let p ← Disc.__mul__.number M s (half M x y)
  let q ← Disc.__add__.number M p.1 (mean M x y)
  pure (q.1, p.2 || q.2)

/-- Lines 242-243: a constant made as `outer * 0. + a`. -/
noncomputable def const (M : ArithModel) (outer : Disc) (a : Float64Val) : Prog (Disc × Bool) := do
  let p ← Disc.__mul__.number M outer float64Zero
  let q ← Disc.__add__.number M p.1 a
  pure (q.1, p.2 || q.2)

/-- Lines 262-266: one curve of a row. All five kinds are formed; `K` picks. -/
noncomputable def curve (M : ArithModel) (outer cos sin one : Disc) (K : ℕ) (c : Float64Val) :
    Prog (Disc × Bool) := do
  let p0 ← const M outer c
  let p1 ← Disc.__mul__.number M outer c
  let cc ← const M outer (M.mul_rn c c)
  let sq ← Disc.__mul__ M outer outer
  let d ← Disc.__sub__ M cc.1 sq.1
  let p2 ← Disc.sqrt M (if K = 2 then d.1 else one)
  let i3 ← Disc.inv M (if K = 3 then cos else one)
  let p3 ← Disc.__mul__.number M i3.1 c
  let i4 ← Disc.inv M (if K = 4 then sin else one)
  let p4 ← Disc.__mul__.number M i4.1 c
  pure (if K = 0 then p0.1 else if K = 1 then p1.1 else if K = 2 then p2.1 else if K = 3 then p3.1 else p4.1,
    p0.2 || p1.2 || cc.2 || sq.2 || d.2 || p2.2 || i3.2 || p3.2 || i4.2 || p4.2)

/-- The discs that `param_map` returns for one row and one table disc. -/
structure Out where
  rho : Disc
  z : Disc
  r : Disc
  cos : Disc
  sin : Disc

/-! ### The exact formulas -/

/-- The exact value of a curve of kind `K` with the constant `c` at `v`. -/
noncomputable def curveC (K : ℕ) (c : ℝ) (v : ℂ) : ℂ :=
  if K = 0 then (c : ℂ) else if K = 1 then v * (c : ℂ)
  else if K = 2 then OutsideFactsV3.csqrtExact ((c : ℂ) ^ 2 - v ^ 2)
  else if K = 3 then (Complex.cos v)⁻¹ * (c : ℂ) else (Complex.sin v)⁻¹ * (c : ℂ)

/-- The root of a curve is taken of a number with positive real part, a divisor is not 0. -/
def Analytic (K : ℕ) (c : ℝ) (v : ℂ) : Prop :=
  (K = 2 → 0 < ((c : ℂ) ^ 2 - v ^ 2).re) ∧ (K = 3 → Complex.cos v ≠ 0) ∧ (K = 4 → Complex.sin v ≠ 0)

/-- `v` at the complex `s1 = x`. -/
noncomputable def vC (row : pieces.Row) (x : ℂ) : ℂ :=
  x * (((row.b.val - row.a.val) / 2 : ℝ) : ℂ) + (((row.a.val + row.b.val) / 2 : ℝ) : ℂ)

/-- The distance from the lower curve to the upper one, `y`, at the complex `s2 = y`. -/
noncomputable def yC (u0 u1 : Float64Val) (y : ℂ) : ℂ :=
  y * (((u1.val - u0.val) / 2 : ℝ) : ℂ) + (((u0.val + u1.val) / 2 : ℝ) : ℂ)

noncomputable def wC (row : pieces.Row) (u0 u1 : Float64Val) (x y : ℂ) : ℂ :=
  curveC row.lo.1 row.lo.2.val (vC row x) +
    (curveC row.hi.1 row.hi.2.val (vC row x) - curveC row.lo.1 row.lo.2.val (vC row x)) * yC u0 u1 y

noncomputable def rhoC (row : pieces.Row) (u0 u1 : Float64Val) (x y : ℂ) : ℂ :=
  if row.kind = 2 then wC row u0 u1 x y * Complex.cos (vC row x)
  else if row.kind = 0 then wC row u0 u1 x y else vC row x

noncomputable def zC (row : pieces.Row) (u0 u1 : Float64Val) (x y : ℂ) : ℂ :=
  if row.kind = 2 then wC row u0 u1 x y * Complex.sin (vC row x)
  else if row.kind = 0 then vC row x else wC row u0 u1 x y

noncomputable def RC (row : pieces.Row) (u0 u1 : Float64Val) (x y : ℂ) : ℂ :=
  if row.kind = 2 then wC row u0 u1 x y
  else OutsideFactsV3.csqrtExact (rhoC row u0 u1 x y ^ 2 + zC row u0 u1 x y ^ 2)

/-- What the contract needs of the numbers of a row. (b) and (c) of `pieces` on the page give the kinds; the sizes
are far above what the box and the mesh allow. -/
structure Sizes (row : pieces.Row) (u0 u1 : Float64Val) : Prop where
  fin : row.a.IsFin ∧ row.b.IsFin ∧ row.lo.2.IsFin ∧ row.hi.2.IsFin ∧ u0.IsFin ∧ u1.IsFin
  size : |row.a.val| ≤ 10 ^ 15 ∧ |row.b.val| ≤ 10 ^ 15 ∧ |row.lo.2.val| ≤ 10 ^ 15 ∧ |row.hi.2.val| ≤ 10 ^ 15 ∧
    |u0.val| ≤ 10 ^ 15 ∧ |u1.val| ≤ 10 ^ 15
  kind : row.kind = 0 ∨ row.kind = 1 ∨ row.kind = 2
  lengths : row.kind ≠ 2 → (row.lo.1 = 0 ∨ row.lo.1 = 1 ∨ row.lo.1 = 2) ∧ (row.hi.1 = 0 ∨ row.hi.1 = 1 ∨ row.hi.1 = 2)
  angles : row.kind = 2 → (row.lo.1 = 0 ∨ row.lo.1 = 3 ∨ row.lo.1 = 4) ∧
    (row.hi.1 = 0 ∨ row.hi.1 = 3 ∨ row.hi.1 = 4) ∧ |row.a.val| ≤ 2 ∧ |row.b.val| ≤ 2

/-- A table disc of `grids`: made by `Disc.__init__` with no event, finite, centre and radius not above 100. -/
def Given (s : Disc) : Prop := Made s ∧ s.2.IsFin ∧ s.2.val ≤ 100 ∧ ‖ComplexF.val s.1‖ ≤ 100

end param_map

/-- `param_map` in the mode "discs" (lines 230-271), one row and one table disc for each of `s1`, `s2`. -/
noncomputable def param_map (M : ArithModel) (row : pieces.Row) (u0 u1 : Float64Val) (s1 s2 : Disc) :
    Prog (param_map.Out × Bool) := do
  let outer ← param_map.affine M s1 row.a row.b
  let inner ← param_map.affine M s2 u0 u1
  let cs ← Disc.cos_sin M outer.1
  let one ← param_map.const M outer.1 float64One
  let lo ← param_map.curve M outer.1 cs.1.1 cs.1.2 one.1 row.lo.1 row.lo.2
  let hi ← param_map.curve M outer.1 cs.1.1 cs.1.2 one.1 row.hi.1 row.hi.2
  let diff ← Disc.__sub__ M hi.1 lo.1
  let prod ← Disc.__mul__ M diff.1 inner.1
  let w ← Disc.__add__ M lo.1 prod.1
  let wc ← Disc.__mul__ M w.1 cs.1.1
  let ws ← Disc.__mul__ M w.1 cs.1.2
  let rho := if row.kind = 2 then wc.1 else if row.kind = 0 then w.1 else outer.1
  let z := if row.kind = 2 then ws.1 else if row.kind = 0 then outer.1 else w.1
  let rr ← Disc.__mul__ M rho rho
  let zz ← Disc.__mul__ M z z
  let sum ← Disc.__add__ M rr.1 zz.1
  let root ← Disc.sqrt M (if row.kind = 2 then one.1 else sum.1)
  pure ({ rho := rho, z := z, r := if row.kind = 2 then w.1 else root.1, cos := cs.1.1, sin := cs.1.2 },
    outer.2 || inner.2 || cs.2 || one.2 || lo.2 || hi.2 || diff.2 || prod.2 || w.2 || wc.2 || ws.2 || rr.2 ||
      zz.2 || sum.2 || root.2)

namespace param_map

/-! ### The steps -/

private lemma big100 {x : ℝ} (h : x ≤ 10 ^ 100) : x ≤ (2 : ℝ) ^ (1000 : ℤ) := by
  have h1 : (10 : ℝ) ^ 100 ≤ (2 ^ 4) ^ 100 := pow_le_pow_left₀ (by norm_num) (by norm_num) 100
  have h2 : ((2 : ℝ) ^ 4) ^ 100 ≤ 2 ^ 1000 := by
    rw [← pow_mul]; exact pow_le_pow_right₀ one_le_two (by norm_num)
  have e : (2 : ℝ) ^ (1000 : ℤ) = 2 ^ (1000 : ℕ) := zpow_natCast (2 : ℝ) 1000
  rw [e]; exact h.trans (h1.trans h2)

private lemma w20 : 1 + 20 * u ≤ 2 := by unfold u; norm_num

private lemma w20' : 0 ≤ 1 + 20 * u := by have := u_pos; linarith

private lemma big15 : (10 : ℝ) ^ 15 ≤ 2 ^ 50 := by norm_num

private lemma made_of_hands {d : Disc} {x : ℂ} (h : Hands d x) : Made d ∧ MidRad.Encloses d x := ⟨h.1, h.2.1⟩

private lemma add_step (M : ArithModel) {a b out : Disc} {x y : ℂ} (ha : Hands a x) (hb : Hands b y)
    (mem : (out, false) ∈ Disc.__add__ M a b) :
    Hands out (x + y) ∧ (out.2.IsFin → a.2.IsFin ∧ b.2.IsFin ∧ ∀ A B : ℝ, ‖ComplexF.val a.1‖ ≤ A →
      ‖ComplexF.val b.1‖ ≤ B → ‖ComplexF.val out.1‖ ≤ (1 + 20 * u) * (A + B)) :=
  (Disc.__add__.contract M ha.2.1).1 b out y hb.2.1 mem

private lemma sub_step (M : ArithModel) {a b out : Disc} {x y : ℂ} (ha : Hands a x) (hb : Hands b y)
    (mem : (out, false) ∈ Disc.__sub__ M a b) :
    Hands out (x - y) ∧ (out.2.IsFin → a.2.IsFin ∧ b.2.IsFin ∧ ∀ A B : ℝ, ‖ComplexF.val a.1‖ ≤ A →
      ‖ComplexF.val b.1‖ ≤ B → ‖ComplexF.val out.1‖ ≤ (1 + 20 * u) * (A + B)) :=
  (Disc.__sub__.contract M ha.2.1).1 b out y hb.2.1 mem

private lemma mul_step (M : ArithModel) {a b out : Disc} {x y : ℂ} (ha : Hands a x) (hb : Hands b y)
    (mem : (out, false) ∈ Disc.__mul__ M a b) :
    Hands out (x * y) ∧ (out.2.IsFin → a.2.IsFin ∧ b.2.IsFin ∧ ∀ A B : ℝ, ‖ComplexF.val a.1‖ ≤ A →
      ‖ComplexF.val b.1‖ ≤ B → ‖ComplexF.val out.1‖ ≤ (1 + 20 * u) * (A * B)) :=
  (Disc.__mul__.contract M ha.1 ha.2.1).1 b out y hb.1 hb.2.1 mem

/-- A disc times a double that is its own exact value. -/
private lemma scale_step (M : ArithModel) {a out : Disc} {x : ℂ} {o : Float64Val} (ha : Hands a x)
    (mem : (out, false) ∈ Disc.__mul__.number M a o) :
    Hands out (x * (o.val : ℂ)) ∧ (out.2.IsFin → a.2.IsFin ∧ o.IsFin ∧ ∀ A : ℝ, ‖ComplexF.val a.1‖ ≤ A →
      ‖ComplexF.val out.1‖ ≤ (1 + 20 * u) * (A * |o.val|)) := by
  refine (Disc.__mul__.contract M ha.1 ha.2.1).2 o out o.val (fun _ => Or.inl ?_) mem
  rw [sub_self, abs_zero]
  exact mul_nonneg (mul_nonneg (by norm_num) u_pos.le) (abs_nonneg _)

private lemma const_step (M : ArithModel) {outer out : Disc} {v : ℂ} {a : Float64Val} {y : ℝ} (ho : Hands outer v)
    (near : a.IsFin → |a.val - y| ≤ 10 * u * |a.val| + 2 ^ (-1000 : ℤ))
    (mem : (out, false) ∈ const M outer a) :
    Hands out (y : ℂ) ∧ (out.2.IsFin → a.IsFin ∧ ‖ComplexF.val out.1‖ ≤ (1 + 20 * u) * |a.val|) := by
  unfold const at mem
  obtain ⟨p, hp, m1⟩ := Prog.mem_bind.1 mem
  obtain ⟨q, hq, m2⟩ := Prog.mem_bind.1 m1
  rw [Prog.mem_pure] at m2
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 m2
  change out = q.1 at e1
  change false = (p.2 || q.2) at e2
  obtain ⟨P, Q⟩ := Bool.or_eq_false_iff.1 e2.symm
  have mp : (p.1, false) ∈ Disc.__mul__.number M outer float64Zero := by rw [← P]; exact hp
  have mq : (out, false) ∈ Disc.__add__.number M p.1 a := by rw [e1, ← Q]; exact hq
  obtain ⟨hz, bz⟩ := scale_step M ho mp
  rw [val_float64Zero, Complex.ofReal_zero, mul_zero] at hz
  obtain ⟨h, b⟩ := (Disc.__add__.contract M hz.2.1).2 a out y near (fun _ _ => hz.2.2) mq
  rw [zero_add] at h
  refine ⟨h, fun f => ?_⟩
  obtain ⟨pf, af, bnd⟩ := b f
  refine ⟨af, ?_⟩
  obtain ⟨of', -, bp⟩ := bz pf
  have p0 := bp ‖ComplexF.val outer.1‖ le_rfl
  rw [val_float64Zero, abs_zero, mul_zero, mul_zero] at p0
  have := bnd 0 p0
  rwa [zero_add] at this

private lemma exact_near (a : Float64Val) : a.IsFin → |a.val - a.val| ≤ 10 * u * |a.val| + 2 ^ (-1000 : ℤ) := by
  intro _
  rw [sub_self, abs_zero]
  have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10) u_pos.le) (abs_nonneg a.val)
  have := zpow_pos (two_pos (α := ℝ)) (-1000 : ℤ)
  linarith

private lemma disc_le {d : Disc} {x : ℂ} (e : MidRad.Encloses d x) (f : d.2.IsFin) {A R : ℝ}
    (ha : ‖ComplexF.val d.1‖ ≤ A) (hr : d.2.val ≤ R) : ‖x‖ ≤ A + R := by
  rw [Disc.encloses_iff] at e
  have h := (e.2 f).2
  change ‖x - ComplexF.val d.1‖ ≤ d.2.val at h
  have := norm_le_norm_add_norm_sub' x (ComplexF.val d.1)
  linarith

/-- The two rounded constants of one of the lines 235, 236. -/
private lemma halves (M : ArithModel) {a b : Float64Val} {B : ℝ} (af : a.IsFin) (bf : b.IsFin) (ab : |a.val| ≤ B)
    (bb : |b.val| ≤ B) (B1 : 1 ≤ B) (B15 : B ≤ 10 ^ 15) :
    (half M a b).IsFin ∧ |(half M a b).val| ≤ 6 / 5 * B ∧ (mean M a b).IsFin ∧ |(mean M a b).val| ≤ 6 / 5 * B ∧
      |(mean M a b).val - (a.val + b.val) / 2| ≤
        10 * u * |(mean M a b).val| + 2 ^ (-1000 : ℤ) ∧
      (disc_event (half M a b).abs = false →
        |(half M a b).val - (b.val - a.val) / 2| ≤ 20 * u * |(b.val - a.val) / 2| ∨
          ((half M a b).val = 0 ∧ |(b.val - a.val) / 2| ≤ 2 ^ (-1070 : ℤ))) := by
  have hu0 := u_pos
  have hu := u_small
  have B0 : 0 ≤ B := (abs_nonneg _).trans ab
  have au := isFloat64Unbounded_val af
  have bu := isFloat64Unbounded_val bf
  have η0 : 0 ≤ etaMin := etaMin_nonneg
  have η1 : etaMin ≤ 2 ^ (-1070 : ℤ) / 8 := by
    have e : (2 : ℝ) ^ (-1070 : ℤ) = 16 * 2 ^ (-1074 : ℤ) := by
      rw [show (-1070 : ℤ) = 4 + -1074 from rfl, zpow_add₀ two_ne_zero (4 : ℤ)]
      congr 1
      norm_num
    have p4 := zpow_pos (two_pos (α := ℝ)) (-1074 : ℤ)
    rw [etaMin_eq, e]
    linarith
  have two : float64Two.IsFin := trivial
  -- both are a rounded half of a rounded sum or difference
  have step : ∀ s : Float64Val, s.IsFin → |s.val| ≤ 22 / 10 * B →
      (M.div_rn s float64Two).IsFin ∧ |(M.div_rn s float64Two).val| ≤ 6 / 5 * B ∧
        |(M.div_rn s float64Two).val - s.val / 2| ≤ u * |s.val / 2| + etaMin / 2 := by
    intro s sf sb
    have h2 : |s.val / 2| ≤ 11 / 10 * B := by
      rw [abs_div, abs_two]; linarith
    obtain ⟨f, v⟩ := fdiv M sf two (by rw [val_float64Two]; norm_num) (by
      rw [val_float64Two]; exact h2.trans (big100 (le_trans (show 11 / 10 * B ≤ 10 ^ 16 by linarith) (by norm_num))))
    rw [val_float64Two] at v
    refine ⟨f, ?_, by rw [v]; exact abs_rn_sub_le M _⟩
    have h1 := abs_rn_sub_le M (s.val / 2)
    have h2' := abs_sub_abs_le_abs_sub (M.rn (s.val / 2)) (s.val / 2)
    have h3 : u * |s.val / 2| ≤ B / 100 := by
      have := mul_le_mul (show u ≤ 1 / 200 by linarith) h2 (abs_nonneg _) (by norm_num)
      linarith
    have h4 : etaMin ≤ B / 100 := by
      have h5 : etaMin ≤ 1 / 100 := by
        rw [etaMin_eq]
        refine le_trans (zpow_le_zpow_right₀ one_le_two (show (-1074 : ℤ) ≤ -7 by norm_num)) ?_
        norm_num [zpow_neg]
      linarith
    rw [v]
    linarith
  have sub_b : |b.val - a.val| ≤ 2 * B := (abs_sub _ _).trans (by linarith)
  have add_b : |b.val + a.val| ≤ 2 * B := (abs_add_le _ _).trans (by linarith)
  have big2 : (2 : ℝ) * B ≤ 2 ^ (1000 : ℤ) := big100 (le_trans (show 2 * B ≤ 10 ^ 16 by linarith) (by norm_num))
  obtain ⟨df, dv⟩ := fsub M bf af (sub_b.trans big2)
  obtain ⟨sf, sv⟩ := fadd M bf af (add_b.trans big2)
  have derr : |(M.sub_rn b a).val - (b.val - a.val)| ≤ u * |b.val - a.val| := by
    rw [dv, sub_eq_add_neg b.val]
    exact rn_add_err M bu (isFloat64Unbounded_neg au)
  have serr : |(M.add_rn b a).val - (b.val + a.val)| ≤ u * |b.val + a.val| := by
    rw [sv]; exact rn_add_err M bu au
  have dsize : |(M.sub_rn b a).val| ≤ 22 / 10 * B := by
    have h1 := abs_sub_abs_le_abs_sub (M.sub_rn b a).val (b.val - a.val)
    have h2 : u * |b.val - a.val| ≤ |b.val - a.val| / 10 := by
      have := mul_le_mul_of_nonneg_right (show u ≤ 1 / 10 by linarith) (abs_nonneg (b.val - a.val)); linarith
    linarith
  have ssize : |(M.add_rn b a).val| ≤ 22 / 10 * B := by
    have h1 := abs_sub_abs_le_abs_sub (M.add_rn b a).val (b.val + a.val)
    have h2 : u * |b.val + a.val| ≤ |b.val + a.val| / 10 := by
      have := mul_le_mul_of_nonneg_right (show u ≤ 1 / 10 by linarith) (abs_nonneg (b.val + a.val)); linarith
    linarith
  obtain ⟨hf, hb, he⟩ := step _ df dsize
  obtain ⟨mf, mb, me⟩ := step _ sf ssize
  refine ⟨hf, hb, mf, mb, ?_, ?_⟩
  · set m := (mean M a b).val with hm
    set s := (M.add_rn b a).val with hs
    change |m - s / 2| ≤ u * |s / 2| + etaMin / 2 at me
    have h1 : |s / 2 - (a.val + b.val) / 2| ≤ u * |b.val + a.val| / 2 := by
      rw [show s / 2 - (a.val + b.val) / 2 = (s - (b.val + a.val)) / 2 by ring, abs_div, abs_two]
      linarith
    have h2 : |b.val + a.val| ≤ |s| + u * |b.val + a.val| := by
      have := abs_sub_abs_le_abs_sub (b.val + a.val) s
      rw [abs_sub_comm] at this
      linarith
    have h3 : u * |b.val + a.val| ≤ |b.val + a.val| / 10 := by
      have := mul_le_mul_of_nonneg_right (show u ≤ 1 / 10 by linarith) (abs_nonneg (b.val + a.val)); linarith
    have h4 : |b.val + a.val| ≤ 4 * |s / 2| * (10 / 18) * 2 := by
      have : |s| = 2 * |s / 2| := by rw [abs_div, abs_two]; ring
      linarith [abs_nonneg (s / 2)]
    have h5 : u * |b.val + a.val| / 2 ≤ 3 * (u * |s / 2|) := by
      have h6 : |b.val + a.val| ≤ 6 * |s / 2| := by linarith [abs_nonneg (s / 2)]
      have := mul_le_mul_of_nonneg_left h6 hu0.le
      linarith
    have h7 : |s / 2| ≤ |m| + u * |s / 2| + etaMin / 2 := by
      have := abs_sub_abs_le_abs_sub (s / 2) m
      rw [abs_sub_comm] at this
      linarith
    have h8 : |s / 2| ≤ 3 / 2 * |m| + etaMin := by
      have := mul_le_mul_of_nonneg_right (show u ≤ 1 / 10 by linarith) (abs_nonneg (s / 2))
      linarith [abs_nonneg m]
    have h9 : |m - (a.val + b.val) / 2| ≤ 4 * (u * |s / 2|) + etaMin / 2 := by
      have := abs_sub_le m (s / 2) ((a.val + b.val) / 2)
      linarith
    have h10 := mul_le_mul_of_nonneg_left h8 (show 0 ≤ 4 * u by linarith)
    have h11 : 4 * u * etaMin ≤ etaMin / 2 := by
      have := mul_le_mul_of_nonneg_right (show 4 * u ≤ 1 / 2 by linarith) η0; linarith
    have h12 : etaMin ≤ 2 ^ (-1000 : ℤ) := by
      rw [etaMin_eq]; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
    have h13 : 0 ≤ u * |m| := mul_nonneg hu0.le (abs_nonneg _)
    linarith
  · intro ev
    set o := (half M a b).val with ho
    set d := (M.sub_rn b a).val with hd
    set h := (b.val - a.val) / 2 with hh
    change |o - d / 2| ≤ u * |d / 2| + etaMin / 2 at he
    have dh : |d / 2 - h| ≤ u * |h| := by
      rw [show d / 2 - h = (d - (b.val - a.val)) / 2 by rw [hh]; ring, abs_div, abs_two,
        show |h| = |b.val - a.val| / 2 by rw [hh, abs_div, abs_two]]
      linarith
    have hd2 : |h| ≤ |d / 2| + u * |h| := by
      have := abs_sub_abs_le_abs_sub h (d / 2)
      rw [abs_sub_comm] at this
      linarith
    have uh : u * |h| ≤ |h| / 10 := by
      have := mul_le_mul_of_nonneg_right (show u ≤ 1 / 10 by linarith) (abs_nonneg h); linarith
    have ud : u * |d / 2| ≤ |d / 2| / 10 := by
      have := mul_le_mul_of_nonneg_right (show u ≤ 1 / 10 by linarith) (abs_nonneg (d / 2)); linarith
    by_cases o0 : o = 0
    · refine Or.inr ⟨o0, ?_⟩
      rw [o0, zero_sub, abs_neg] at he
      linarith
    refine Or.inl ?_
    have big : (2 : ℝ) ^ (-300 : ℤ) ≤ |o| := by
      unfold disc_event at ev
      classical
      rw [decide_eq_false_iff_not] at ev
      have af' : (half M a b).abs.IsFin ∧ (half M a b).abs.val = |o| := by
        obtain ⟨y, hy, e⟩ := exists_finite_of_isFin hf
        have e' : half M a b = .finite y hy := e
        rw [ho, e']; exact ⟨trivial, rfl⟩
      by_contra c
      refine ev ⟨af'.1, by rw [af'.2]; exact (abs_pos.2 o0).ne', ?_⟩
      rw [af'.2, abs_abs]
      exact lt_of_not_ge c
    have tiny : etaMin ≤ u * (2 : ℝ) ^ (-600 : ℤ) := by
      rw [etaMin_eq, u_eq, ← zpow_add₀ two_ne_zero]
      exact zpow_le_zpow_right₀ one_le_two (by norm_num)
    have d_big : (2 : ℝ) ^ (-600 : ℤ) ≤ |d / 2| := by
      have h1 := abs_sub_abs_le_abs_sub o (d / 2)
      have h2 : (2 : ℝ) ^ (-600 : ℤ) * 4 ≤ 2 ^ (-300 : ℤ) := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num, ← zpow_add₀ two_ne_zero]
        exact zpow_le_zpow_right₀ one_le_two (by norm_num)
      have h3 : etaMin ≤ 2 ^ (-600 : ℤ) := by
        rw [etaMin_eq]; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
      linarith
    have eta : etaMin ≤ u * |d / 2| := tiny.trans (mul_le_mul_of_nonneg_left d_big hu0.le)
    have h4 : |o - h| ≤ |o - d / 2| + |d / 2 - h| := abs_sub_le _ _ _
    have h5 : |d / 2| ≤ |h| + u * |h| := by
      have := abs_sub_abs_le_abs_sub (d / 2) h
      linarith
    have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 2 * u by linarith)
    have h7 : 2 * u * (u * |h|) ≤ u * |h| := by
      have := mul_le_mul_of_nonneg_right (show 2 * u ≤ 1 by linarith) (mul_nonneg hu0.le (abs_nonneg h))
      linarith
    have h8 : 0 ≤ u * |h| := mul_nonneg hu0.le (abs_nonneg h)
    linarith

/-! ### One affine line, one curve -/

private lemma affine_step (M : ArithModel) {s out : Disc} {x : ℂ} (gs : Given s) (es : MidRad.Encloses s x)
    {a b : Float64Val} {B : ℝ} (af : a.IsFin) (bf : b.IsFin) (ab : |a.val| ≤ B) (bb : |b.val| ≤ B) (B1 : 1 ≤ B)
    (B15 : B ≤ 10 ^ 15) (mem : (out, false) ∈ affine M s a b) :
    Hands out (x * (((b.val - a.val) / 2 : ℝ) : ℂ) + (((a.val + b.val) / 2 : ℝ) : ℂ)) ∧
      (out.2.IsFin → ‖ComplexF.val out.1‖ ≤ (1 + 20 * u) * ((1 + 20 * u) * (100 * (6 / 5 * B)) + 6 / 5 * B)) := by
  obtain ⟨sm, sf, sr, sc⟩ := gs
  unfold affine at mem
  obtain ⟨p, hp, m1⟩ := Prog.mem_bind.1 mem
  obtain ⟨q, hq, m2⟩ := Prog.mem_bind.1 m1
  rw [Prog.mem_pure] at m2
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 m2
  change out = q.1 at e1
  change false = (p.2 || q.2) at e2
  obtain ⟨P, Q⟩ := Bool.or_eq_false_iff.1 e2.symm
  have mp : (p.1, false) ∈ Disc.__mul__.number M s (half M a b) := by rw [← P]; exact hp
  have mq : (out, false) ∈ Disc.__add__.number M p.1 (mean M a b) := by rw [e1, ← Q]; exact hq
  obtain ⟨hf, hb, mf, mb, mnear, hnear⟩ := halves M af bf ab bb B1 B15
  have ev : disc_event (half M a b).abs = false := by
    have h := mp
    unfold Disc.__mul__.number at h
    obtain ⟨w, _, h1⟩ := Prog.mem_bind.1 h
    obtain ⟨r, _, h2⟩ := Prog.mem_bind.1 h1
    rw [Prog.mem_pure] at h2
    exact (Bool.or_eq_false_iff.1 (Prod.ext_iff.1 h2).2.symm).1
  have xb : ‖x‖ ≤ 200 := (disc_le es sf sc sr).trans (by norm_num)
  have near : (half M a b).IsFin → |(half M a b).val - (b.val - a.val) / 2| ≤ 20 * u * |(b.val - a.val) / 2| ∨
      ((half M a b).val = 0 ∧ ‖x‖ * |(b.val - a.val) / 2| ≤ 2 ^ (-999 : ℤ)) := by
    intro _
    rcases hnear ev with h | ⟨h0, h1⟩
    · exact Or.inl h
    refine Or.inr ⟨h0, ?_⟩
    have h2 := mul_le_mul xb h1 (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 200)
    refine h2.trans ?_
    have h3 : (2 : ℝ) ^ (-999 : ℤ) = 2 ^ (71 : ℤ) * 2 ^ (-1070 : ℤ) := by
      rw [← zpow_add₀ two_ne_zero]; norm_num
    rw [h3]
    exact mul_le_mul_of_nonneg_right (by norm_num) (zpow_pos two_pos _).le
  obtain ⟨hz, bz⟩ := (Disc.__mul__.contract M sm es).2 _ p.1 _ near mp
  obtain ⟨h, bnd⟩ := (Disc.__add__.contract M hz.2.1).2 (mean M a b) out _ (fun _ => mnear) (fun _ _ => hz.2.2) mq
  refine ⟨h, fun f => ?_⟩
  obtain ⟨pf, -, b1⟩ := bnd f
  obtain ⟨-, -, b2⟩ := bz pf
  have p0 := b2 100 sc
  have w0 := w20'
  have h1 := b1 ((1 + 20 * u) * (100 * (6 / 5 * B)))
    (p0.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by norm_num)) w0))
  exact h1.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl mb) w0)

private lemma inv_step (M : ArithModel) {d out : Disc} {x : ℂ} (h : Hands d x)
    (big : d.2.IsFin → ‖ComplexF.val d.1‖ ≤ (2 : ℝ) ^ (1000 : ℤ)) (mem : (out, false) ∈ Disc.inv M d) :
    Hands out x⁻¹ ∧ (out.2.IsFin → d.2.IsFin ∧ x ≠ 0) := by
  obtain ⟨nn, made, fin⟩ := Disc.inv.contract M h.1 h.2.1 big mem
  have res : MidRad.Reserve out x⁻¹ := by
    by_cases f : out.2.IsFin
    · exact (fin f).2.2.2.2.2
    · rw [Disc.reserve_iff]; exact ⟨nn, fun g => absurd g f⟩
  exact ⟨⟨made, encloses_of_reserve res, res⟩, fun f => ⟨(fin f).1, (fin f).2.2.2.2.1⟩⟩

private lemma init_centre (M : ArithModel) {c : ComplexF} {r : Float64Val} {p : Disc × Bool}
    (mem : p ∈ Disc.__init__ M c r) : p.1.1 = c := by
  unfold Disc.__init__ at mem
  obtain ⟨s, _, h⟩ := Prog.mem_bind.1 mem
  rw [Prog.mem_pure] at h
  rw [h]

private lemma sqrt_step (M : ArithModel) {d out : Disc} {x : ℂ} (h : Hands d x)
    (big : d.2.IsFin → ‖ComplexF.val d.1‖ ≤ (2 : ℝ) ^ (400 : ℤ)) (mem : (out, false) ∈ Disc.sqrt M d) :
    Hands out (OutsideFactsV3.csqrtExact x) ∧ (out.2.IsFin → d.2.IsFin ∧ 0 < x.re ∧
      ∀ A : ℝ, ‖ComplexF.val d.1‖ ≤ A → ‖ComplexF.val out.1‖ ≤ A + 2) := by
  have hu0 := u_pos
  have hu := u_small
  have big' : d.2.IsFin → ‖ComplexF.val d.1‖ ≤ (2 : ℝ) ^ (1000 : ℤ) := fun f =>
    (big f).trans (zpow_le_zpow_right₀ one_le_two (by norm_num))
  obtain ⟨nn, made, fin⟩ := Disc.sqrt.contract M h.1 h.2.1 big' mem
  have res : MidRad.Reserve out (OutsideFactsV3.csqrtExact x) := by
    by_cases f : out.2.IsFin
    · exact (fin f).2.2.2.2
    · rw [Disc.reserve_iff]; exact ⟨nn, fun g => absurd g f⟩
  refine ⟨⟨made, encloses_of_reserve res, res⟩, fun f => ?_⟩
  obtain ⟨df, cf, re_ge, pos, -⟩ := fin f
  have enc := h.2.1
  rw [Disc.encloses_iff] at enc
  have xd := (enc.2 df).2
  change ‖x - ComplexF.val d.1‖ ≤ d.2.val at xd
  refine ⟨df, pos x xd, fun A hA => ?_⟩
  -- the centre of the new disc is the library's root
  obtain ⟨-, floor, c0⟩ := h.1 df
  set c := ComplexF.val d.1 with hc
  have d0 : 0 < d.2.val := lt_of_lt_of_le (mul_pos (by positivity) (by linarith)) floor
  have re0 : 0 < c.re := by
    refine lt_of_lt_of_le (mul_pos d0 ?_) re_ge
    positivity
  have cne : c ≠ 0 := fun e => by rw [e] at re0; simp at re0
  have clo : (2 : ℝ) ^ (-301 : ℤ) ≤ ‖c‖ := by
    rcases c0 with e | e
    · exact absurd e cne
    refine le_trans ?_ e
    rw [show (-301 : ℤ) = -300 + -1 by norm_num, zpow_add₀ two_ne_zero]
    refine mul_le_mul_of_nonneg_left ?_ (zpow_pos two_pos _).le
    rw [zpow_neg_one]; linarith
  have mem' := mem
  unfold Disc.sqrt at mem'
  obtain ⟨s, hs, e1⟩ := Prog.mem_bind.1 mem'
  obtain ⟨w, hw, e2⟩ := Prog.mem_bind.1 e1
  obtain ⟨a1, ha1, e3⟩ := Prog.mem_bind.1 e2
  obtain ⟨a2, ha2, e4⟩ := Prog.mem_bind.1 e3
  obtain ⟨p, hp, e5⟩ := Prog.mem_bind.1 e4
  obtain ⟨eout, eev⟩ := Prod.ext_iff.1 (Prog.mem_pure.1 e5)
  change out = p.1 at eout
  change false = (disc_event_div s || p.2) at eev
  obtain ⟨ev, -⟩ := Bool.or_eq_false_iff.1 eev.symm
  have sf : s.IsFin := hs.2.1 cf (big' df)
  have sb : s.val ≤ (2 : ℝ) ^ (200 : ℤ) := by
    unfold disc_event_div at ev
    classical
    rw [decide_eq_false_iff_not] at ev
    exact le_of_not_gt fun g => ev ⟨sf, g⟩
  have chi : ‖c‖ ≤ (2 : ℝ) ^ (201 : ℤ) := by
    have h1 := ((hs.2.2 sf).2.2.1 clo)
    rw [← hc] at h1
    have h2 := (abs_le.1 h1).1
    have h3 : 51 / 10 * u * ‖c‖ ≤ ‖c‖ / 2 := by
      have := mul_le_mul_of_nonneg_right (show 51 / 10 * u ≤ 1 / 2 by linarith) (norm_nonneg c); linarith
    have h4 : (2 : ℝ) ^ (201 : ℤ) = 2 * 2 ^ (200 : ℤ) := by
      rw [show (201 : ℤ) = 1 + 200 by norm_num, zpow_add₀ two_ne_zero, zpow_one]
    have h5 : ‖c‖ ≤ 2 * s.val := by linarith
    exact h5.trans ((mul_le_mul_of_nonneg_left sb zero_le_two).trans h4.ge)
  obtain ⟨wf, near⟩ := hw cf re0 clo chi
  rw [← hc] at near
  have eo : ComplexF.val out.1 = ComplexF.val w := by rw [eout, init_centre M hp]
  have sq : OutsideFactsV3.csqrtExact c ^ 2 = c := by
    unfold OutsideFactsV3.csqrtExact
    rw [one_div]
    exact Complex.cpow_nat_inv_pow c two_ne_zero
  have nsq : ‖OutsideFactsV3.csqrtExact c‖ ^ 2 = ‖c‖ := by rw [← norm_pow, sq]
  set q := ‖OutsideFactsV3.csqrtExact c‖ with hq
  have q0 : 0 ≤ q := norm_nonneg _
  have h1 := norm_le_norm_add_norm_sub' (ComplexF.val w) (OutsideFactsV3.csqrtExact c)
  rw [eo]
  have h2 : ‖ComplexF.val w‖ ≤ q + 16 * u * q := h1.trans (add_le_add le_rfl near)
  have h3 : 16 * u * q ≤ q := by
    have := mul_le_mul_of_nonneg_right (show 16 * u ≤ 1 by linarith) q0; linarith
  have h4 : 2 * q ≤ q ^ 2 + 1 := by nlinarith [sq_nonneg (q - 1)]
  linarith

/-- The root of line 270: the sign condition, and a bound for the centre of the root. -/
private lemma sqrt_step400 (M : ArithModel) {d out : Disc} {x : ℂ} (h : Hands d x)
    (big : d.2.IsFin → ‖ComplexF.val d.1‖ ≤ (2 : ℝ) ^ (400 : ℤ)) (mem : (out, false) ∈ Disc.sqrt M d) :
    Hands out (OutsideFactsV3.csqrtExact x) ∧ (out.2.IsFin → d.2.IsFin ∧ 0 < x.re ∧
      ‖ComplexF.val out.1‖ ≤ (2 : ℝ) ^ (401 : ℤ)) := by
  obtain ⟨H, F⟩ := sqrt_step M h big mem
  refine ⟨H, fun f => ?_⟩
  obtain ⟨df, re, b⟩ := F f
  refine ⟨df, re, (b _ (big df)).trans ?_⟩
  have h1 : (2 : ℝ) ≤ 2 ^ (400 : ℤ) := by
    have := zpow_le_zpow_right₀ (one_le_two : (1 : ℝ) ≤ 2) (show (1 : ℤ) ≤ 400 by norm_num)
    rwa [zpow_one] at this
  have h2 : (2 : ℝ) ^ (401 : ℤ) = 2 ^ (400 : ℤ) + 2 ^ (400 : ℤ) := by
    rw [show (401 : ℤ) = 1 + 400 by norm_num, zpow_add₀ two_ne_zero, zpow_one, two_mul]
  rw [h2]
  exact add_le_add le_rfl h1

/-- What is needed of one curve. -/
private lemma curve_step (M : ArithModel) {outer cos sin one d : Disc} {v cv sv : ℂ} {K : ℕ} {c : Float64Val}
    (Ho : Hands outer v) (Bo : outer.2.IsFin → ‖ComplexF.val outer.1‖ ≤ 2 ^ (60 : ℤ)) (Hc : Hands cos cv)
    (Hs : Hands sin sv) (H1 : Hands one 1) (B1 : one.2.IsFin → ‖ComplexF.val one.1‖ ≤ 2) (cf : c.IsFin)
    (cb : |c.val| ≤ 10 ^ 15)
    (kinds : (K = 0 ∨ K = 1 ∨ K = 2) ∨ ((K = 0 ∨ K = 3 ∨ K = 4) ∧
      (cos.2.IsFin → ‖ComplexF.val cos.1‖ ≤ (2 : ℝ) ^ (1000 : ℤ)) ∧
      (sin.2.IsFin → ‖ComplexF.val sin.1‖ ≤ (2 : ℝ) ^ (1000 : ℤ))))
    (mem : (d, false) ∈ curve M outer cos sin one K c) :
    Hands d (if K = 0 then (c.val : ℂ) else if K = 1 then v * (c.val : ℂ)
        else if K = 2 then OutsideFactsV3.csqrtExact ((c.val : ℂ) ^ 2 - v ^ 2)
        else if K = 3 then cv⁻¹ * (c.val : ℂ) else sv⁻¹ * (c.val : ℂ)) ∧
      (d.2.IsFin → (K = 2 → 0 < ((c.val : ℂ) ^ 2 - v ^ 2).re) ∧ (K = 3 → cv ≠ 0) ∧ (K = 4 → sv ≠ 0)) ∧
      ((K = 0 ∨ K = 1 ∨ K = 2) → d.2.IsFin → ‖ComplexF.val d.1‖ ≤ 2 ^ (126 : ℤ)) ∧
      (d.2.IsFin → ‖ComplexF.val d.1‖ ≤ 2 ^ (360 : ℤ)) := by
  have hu0 := u_pos
  have hu := u_small
  have w0 := w20'
  have w2 := w20
  unfold curve at mem
  obtain ⟨p0, h0, m⟩ := Prog.mem_bind.1 mem
  obtain ⟨p1, h1, m⟩ := Prog.mem_bind.1 m
  obtain ⟨cc, hcc, m⟩ := Prog.mem_bind.1 m
  obtain ⟨sq, hsq, m⟩ := Prog.mem_bind.1 m
  obtain ⟨dd, hdd, m⟩ := Prog.mem_bind.1 m
  obtain ⟨p2, h2, m⟩ := Prog.mem_bind.1 m
  obtain ⟨i3, hi3, m⟩ := Prog.mem_bind.1 m
  obtain ⟨p3, h3, m⟩ := Prog.mem_bind.1 m
  obtain ⟨i4, hi4, m⟩ := Prog.mem_bind.1 m
  obtain ⟨p4, h4, m⟩ := Prog.mem_bind.1 m
  rw [Prog.mem_pure] at m
  obtain ⟨ed, ev⟩ := Prod.ext_iff.1 m
  change d = _ at ed
  change false = _ at ev
  have ev' := ev.symm
  simp only [Bool.or_eq_false_iff] at ev'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨f0, f1⟩, fcc⟩, fsq⟩, fdd⟩, f2⟩, fi3⟩, f3⟩, fi4⟩, f4⟩ := ev'
  have pair : ∀ {P : Prog (Disc × Bool)} {p : Disc × Bool}, p ∈ P → p.2 = false → (p.1, false) ∈ P := by
    intro P p h f; rw [← f]; exact h
  -- the constant and the line
  have c_near : c.IsFin → |c.val - c.val| ≤ 10 * u * |c.val| + 2 ^ (-1000 : ℤ) := exact_near c
  obtain ⟨H0, B0⟩ := const_step M Ho c_near (pair h0 f0)
  obtain ⟨H1', B1'⟩ := scale_step M Ho (pair h1 f1)
  -- the circle
  have sq0 : (0 : ℝ) ≤ c.val * c.val := mul_self_nonneg _
  have csq : c.val * c.val ≤ 10 ^ 30 := by
    have := mul_le_mul cb cb (abs_nonneg _) (by positivity : (0 : ℝ) ≤ 10 ^ 15)
    rw [← abs_mul, abs_of_nonneg sq0] at this
    exact this.trans (by norm_num)
  obtain ⟨c2f, c2v⟩ := fmul M cf cf (by rw [abs_of_nonneg sq0]; exact big100 (csq.trans (by norm_num)))
  have c2near : (M.mul_rn c c).IsFin → |(M.mul_rn c c).val - c.val * c.val| ≤
      10 * u * |(M.mul_rn c c).val| + 2 ^ (-1000 : ℤ) := by
    intro _
    rw [c2v]
    have e1 := abs_rn_sub_le_of_nonneg M sq0
    have r0 := rn_nonneg M sq0
    rw [abs_of_nonneg r0]
    have e2 := (abs_le.1 e1).1
    have h5 : etaMin / 2 ≤ 2 ^ (-1000 : ℤ) / 2 := by
      have : etaMin ≤ 2 ^ (-1000 : ℤ) := by
        rw [etaMin_eq]; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
      linarith
    have h6 : u * (c.val * c.val) ≤ c.val * c.val / 10 := by
      have := mul_le_mul_of_nonneg_right (show u ≤ 1 / 10 by linarith) sq0; linarith
    have h7 : c.val * c.val ≤ 2 * M.rn (c.val * c.val) + etaMin := by linarith
    have h8 := mul_le_mul_of_nonneg_left h7 hu0.le
    have h9 : u * etaMin ≤ etaMin / 2 := by
      have := mul_le_mul_of_nonneg_right (show u ≤ 1 / 2 by linarith) etaMin_nonneg; linarith
    have h10 : 0 ≤ u * M.rn (c.val * c.val) := mul_nonneg hu0.le r0
    linarith
  obtain ⟨Hcc, Bcc⟩ := const_step M (y := c.val * c.val) Ho c2near (pair hcc fcc)
  obtain ⟨Hsq, Bsq⟩ := mul_step M Ho Ho (pair hsq fsq)
  obtain ⟨Hdd, Bdd⟩ := sub_step M Hcc Hsq (pair hdd fdd)
  have exact_sq : (((c.val * c.val : ℝ)) : ℂ) - v * v = (c.val : ℂ) ^ 2 - v ^ 2 := by push_cast; ring
  rw [exact_sq] at Hdd
  -- the bound of the number under the root
  have dd_bound : dd.1.2.IsFin → ‖ComplexF.val dd.1.1‖ ≤ 2 ^ (123 : ℤ) := by
    intro f
    obtain ⟨ccf, sqf, b⟩ := Bdd f
    obtain ⟨a2f, bb1⟩ := Bcc ccf
    obtain ⟨of1, -, bb2⟩ := Bsq sqf
    have o := Bo of1
    have hA : ‖ComplexF.val cc.1.1‖ ≤ 2 ^ (101 : ℤ) := by
      refine bb1.trans ?_
      have h5 : |(M.mul_rn c c).val| ≤ 2 ^ (100 : ℤ) := by
        rw [c2v, abs_of_nonneg (rn_nonneg M sq0)]
        exact rn_le_of_le M (isFloat64Unbounded_zpow (by norm_num)) (csq.trans (by norm_num))
      have h6 := mul_le_mul w2 h5 (abs_nonneg _) zero_le_two
      rwa [show (101 : ℤ) = 1 + 100 by norm_num, zpow_add₀ two_ne_zero, zpow_one]
    have hB : ‖ComplexF.val sq.1.1‖ ≤ 2 ^ (121 : ℤ) := by
      refine (bb2 _ _ o o).trans ?_
      have h6 := mul_le_mul_of_nonneg_right w2 (mul_nonneg (zpow_pos two_pos (60 : ℤ)).le (zpow_pos two_pos (60 : ℤ)).le)
      refine h6.trans (le_of_eq ?_)
      rw [← zpow_add₀ two_ne_zero, show (121 : ℤ) = 1 + (60 + 60) by norm_num, zpow_add₀ two_ne_zero (1 : ℤ), zpow_one]
    refine (b _ _ hA hB).trans ?_
    have h7 : (2 : ℝ) ^ (101 : ℤ) + 2 ^ (121 : ℤ) ≤ 2 ^ (122 : ℤ) := by
      have h8 : (2 : ℝ) ^ (101 : ℤ) ≤ 2 ^ (121 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
      have h9 : (2 : ℝ) ^ (122 : ℤ) = 2 * 2 ^ (121 : ℤ) := by
        rw [show (122 : ℤ) = 1 + 121 by norm_num, zpow_add₀ two_ne_zero, zpow_one]
      rw [h9, two_mul ((2 : ℝ) ^ (121 : ℤ))]
      exact add_le_add h8 le_rfl
    refine (mul_le_mul w2 h7 (add_nonneg (zpow_pos two_pos _).le (zpow_pos two_pos _).le) zero_le_two).trans
      (le_of_eq ?_)
    rw [show (123 : ℤ) = 1 + 122 by norm_num, zpow_add₀ two_ne_zero (1 : ℤ), zpow_one]
  -- the root
  have Hin : Hands (if K = 2 then dd.1 else one) (if K = 2 then (c.val : ℂ) ^ 2 - v ^ 2 else 1) := by
    split_ifs
    · exact Hdd
    · exact H1
  have Bin : (if K = 2 then dd.1 else one).2.IsFin →
      ‖ComplexF.val (if K = 2 then dd.1 else one).1‖ ≤ 2 ^ (123 : ℤ) := by
    split_ifs
    · exact dd_bound
    · intro f
      refine (B1 f).trans ?_
      have := zpow_le_zpow_right₀ (one_le_two : (1 : ℝ) ≤ 2) (show (1 : ℤ) ≤ 123 by norm_num)
      rwa [zpow_one] at this
  obtain ⟨H2, B2⟩ := sqrt_step M Hin (fun f => (Bin f).trans (zpow_le_zpow_right₀ one_le_two (by norm_num)))
    (pair h2 f2)
  -- the reciprocals
  have I3 : Hands (if K = 3 then cos else one) (if K = 3 then cv else 1) := by
    split_ifs
    · exact Hc
    · exact H1
  have I4 : Hands (if K = 4 then sin else one) (if K = 4 then sv else 1) := by
    split_ifs
    · exact Hs
    · exact H1
  have two_big : (2 : ℝ) ≤ 2 ^ (1000 : ℤ) := by
    have := zpow_le_zpow_right₀ (one_le_two : (1 : ℝ) ≤ 2) (show (1 : ℤ) ≤ 1000 by norm_num)
    rwa [zpow_one] at this
  have big3 : (if K = 3 then cos else one).2.IsFin →
      ‖ComplexF.val (if K = 3 then cos else one).1‖ ≤ (2 : ℝ) ^ (1000 : ℤ) := by
    split_ifs with k
    · rcases kinds with h | h
      · omega
      · exact h.2.1
    · exact fun f => (B1 f).trans two_big
  have big4 : (if K = 4 then sin else one).2.IsFin →
      ‖ComplexF.val (if K = 4 then sin else one).1‖ ≤ (2 : ℝ) ^ (1000 : ℤ) := by
    split_ifs with k
    · rcases kinds with h | h
      · omega
      · exact h.2.2
    · exact fun f => (B1 f).trans two_big
  obtain ⟨R3, F3⟩ := inv_step M I3 big3 (pair hi3 fi3)
  obtain ⟨R4, F4⟩ := inv_step M I4 big4 (pair hi4 fi4)
  obtain ⟨H3, B3⟩ := scale_step M R3 (pair h3 f3)
  obtain ⟨H4, B4⟩ := scale_step M R4 (pair h4 f4)
  have K5 : K = 0 ∨ K = 1 ∨ K = 2 ∨ K = 3 ∨ K = 4 := by rcases kinds with h | h <;> omega
  have rec_bound : ∀ {i q : Disc} {e : Disc} {y : ℂ}, Hands e y →
      (e.2.IsFin → ‖ComplexF.val e.1‖ ≤ (2 : ℝ) ^ (1000 : ℤ)) → (i, false) ∈ Disc.inv M e →
      (q.2.IsFin → i.2.IsFin ∧ c.IsFin ∧ ∀ A : ℝ, ‖ComplexF.val i.1‖ ≤ A →
        ‖ComplexF.val q.1‖ ≤ (1 + 20 * u) * (A * |c.val|)) →
      q.2.IsFin → ‖ComplexF.val q.1‖ ≤ 2 ^ (360 : ℤ) := by
    intro i q e y He be mi Bq f
    obtain ⟨if1, -, b⟩ := Bq f
    have ib := Disc.inv.centre M He.1 He.2.1 be mi if1
    refine (b _ ib).trans ?_
    have h5 : (2 : ℝ) ^ (302 : ℤ) * |c.val| ≤ 2 ^ (302 : ℤ) * 2 ^ (50 : ℤ) :=
      mul_le_mul_of_nonneg_left (cb.trans (by norm_num)) (zpow_pos two_pos _).le
    have h6 := mul_le_mul w2 h5 (mul_nonneg (zpow_pos two_pos _).le (abs_nonneg _)) zero_le_two
    refine h6.trans (le_trans (le_of_eq ?_) (zpow_le_zpow_right₀ one_le_two (show (353 : ℤ) ≤ 360 by norm_num)))
    rw [← zpow_add₀ two_ne_zero, show (353 : ℤ) = 1 + (302 + 50) by norm_num, zpow_add₀ two_ne_zero (1 : ℤ), zpow_one]
  have low3 : (K = 0 ∨ K = 1 ∨ K = 2) → d.2.IsFin → ‖ComplexF.val d.1‖ ≤ 2 ^ (126 : ℤ) := by
    intro k f
    rcases k with k | k | k <;> subst k
    · have f' : p0.1.2.IsFin := by rw [ed] at f; simpa using f
      have e : d = p0.1 := by rw [ed]; simp
      rw [e]
      refine (B0 f').2.trans ?_
      have := mul_le_mul w2 cb (abs_nonneg _) zero_le_two
      exact this.trans (by norm_num)
    · have f' : p1.1.2.IsFin := by rw [ed] at f; simpa using f
      have e : d = p1.1 := by rw [ed]; simp
      rw [e]
      obtain ⟨of1, -, b⟩ := B1' f'
      refine (b _ (Bo of1)).trans ?_
      have h5 : (2 : ℝ) ^ (60 : ℤ) * |c.val| ≤ 2 ^ (60 : ℤ) * 2 ^ (50 : ℤ) :=
        mul_le_mul_of_nonneg_left (cb.trans (by norm_num)) (zpow_pos two_pos _).le
      have h6 := mul_le_mul w2 h5 (mul_nonneg (zpow_pos two_pos _).le (abs_nonneg _)) zero_le_two
      refine h6.trans (le_trans (le_of_eq ?_) (zpow_le_zpow_right₀ one_le_two (show (111 : ℤ) ≤ 126 by norm_num)))
      rw [← zpow_add₀ two_ne_zero, show (111 : ℤ) = 1 + (60 + 50) by norm_num, zpow_add₀ two_ne_zero (1 : ℤ), zpow_one]
    · have f' : p2.1.2.IsFin := by rw [ed] at f; simpa using f
      have e : d = p2.1 := by rw [ed]; simp
      rw [e]
      obtain ⟨inf, -, b⟩ := B2 f'
      refine (b _ (Bin inf)).trans ?_
      have h5 : (2 : ℝ) ≤ 2 ^ (123 : ℤ) := by
        have := zpow_le_zpow_right₀ (one_le_two : (1 : ℝ) ≤ 2) (show (1 : ℤ) ≤ 123 by norm_num)
        rwa [zpow_one] at this
      have h6 : (2 : ℝ) ^ (124 : ℤ) = 2 * 2 ^ (123 : ℤ) := by
        rw [show (124 : ℤ) = 1 + 123 by norm_num, zpow_add₀ two_ne_zero, zpow_one]
      have h7 : (2 : ℝ) ^ (124 : ℤ) ≤ 2 ^ (126 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
      refine (add_le_add le_rfl h5).trans (le_trans (le_of_eq ?_) h7)
      rw [h6, two_mul ((2 : ℝ) ^ (123 : ℤ))]
  refine ⟨?_, fun f => ?_, low3, fun f => ?_⟩
  · rcases K5 with k | k | k | k | k <;> subst k
    · rw [ed]; simpa using H0
    · rw [ed]; simpa using H1'
    · rw [ed]; simpa using H2
    · rw [ed]; simpa using H3
    · rw [ed]; simpa using H4
  · refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩
    · subst k
      have f' : p2.1.2.IsFin := by rw [ed] at f; simpa using f
      have := (B2 f').2.1
      simpa using this
    · subst k
      have f' : p3.1.2.IsFin := by rw [ed] at f; simpa using f
      have := (F3 (B3 f').1).2
      simpa using this
    · subst k
      have f' : p4.1.2.IsFin := by rw [ed] at f; simpa using f
      have := (F4 (B4 f').1).2
      simpa using this
  · rcases K5 with k | k | k | k | k
    iterate 3
      exact (low3 (by omega) f).trans (zpow_le_zpow_right₀ one_le_two (by norm_num))
    · subst k
      have f' : p3.1.2.IsFin := by rw [ed] at f; simpa using f
      have e : d = p3.1 := by rw [ed]; simp
      rw [e]
      exact rec_bound I3 big3 (pair hi3 fi3) B3 f'
    · subst k
      have f' : p4.1.2.IsFin := by rw [ed] at f; simpa using f
      have e : d = p4.1 := by rw [ed]; simp
      rw [e]
      exact rec_bound I4 big4 (pair hi4 fi4) B4 f'

/-! ### The contract -/

/-- **`param_map`** (lines 230-271), mode "discs". The table discs enclose `s1 = x` and `s2 = y`; the run counts no
event. A finite radius disc for `R` has a centre below `2^450`; `param_map.inverted_centres` uses this to give
the bound `2^1000` that `Disc.inv.contract` assumes for the discs that the callers invert (`R + L0`, `R`,
`R^2 / rc^2 + 1`). The discs for `rho`, `z`, `R`, `cos v`, `sin v` enclose the exact values with reserve (if their radius is
finite). If a radius is finite, then every root in its formula was taken of a number with positive real part and every
divisor is not 0. Since the run does not depend on `x`, `y`, both hold on the whole given discs. -/
theorem disc_contract (M : ArithModel) (row : pieces.Row) (u0 u1 : Float64Val) (s1 s2 : Disc)
    (sizes : Sizes row u0 u1) (g1 : Given s1) (g2 : Given s2) (out : Out)
    (mem : (out, false) ∈ param_map M row u0 u1 s1 s2) :
    ∀ x y : ℂ, MidRad.Encloses s1 x → MidRad.Encloses s2 y →
      Hands out.rho (rhoC row u0 u1 x y) ∧ Hands out.z (zC row u0 u1 x y) ∧ Hands out.r (RC row u0 u1 x y) ∧
      Hands out.cos (Complex.cos (vC row x)) ∧ Hands out.sin (Complex.sin (vC row x)) ∧
      (row.kind ≠ 1 → out.rho.2.IsFin → Analytic row.lo.1 row.lo.2.val (vC row x) ∧
        Analytic row.hi.1 row.hi.2.val (vC row x)) ∧
      (row.kind ≠ 0 → out.z.2.IsFin → Analytic row.lo.1 row.lo.2.val (vC row x) ∧
        Analytic row.hi.1 row.hi.2.val (vC row x)) ∧
      (out.r.2.IsFin → Analytic row.lo.1 row.lo.2.val (vC row x) ∧ Analytic row.hi.1 row.hi.2.val (vC row x) ∧
        (row.kind ≠ 2 → 0 < (rhoC row u0 u1 x y ^ 2 + zC row u0 u1 x y ^ 2).re)) ∧
      (out.r.2.IsFin → ‖ComplexF.val out.r.1‖ ≤ (2 : ℝ) ^ (450 : ℤ)) := by
  intro x y ex ey
  have hu0 := u_pos
  have hu := u_small
  have w0 := w20'
  have w2 := w20
  obtain ⟨⟨af, bf, lf, hf, f0, f1⟩, ⟨ab, bb, lb, hb, b0, b1⟩, kind, lengths, angles⟩ := sizes
  unfold param_map at mem
  obtain ⟨outer, ho, m⟩ := Prog.mem_bind.1 mem
  obtain ⟨inner, hin, m⟩ := Prog.mem_bind.1 m
  obtain ⟨cs, hcs, m⟩ := Prog.mem_bind.1 m
  obtain ⟨one, hone, m⟩ := Prog.mem_bind.1 m
  obtain ⟨lo, hlo, m⟩ := Prog.mem_bind.1 m
  obtain ⟨hi, hhi, m⟩ := Prog.mem_bind.1 m
  obtain ⟨diff, hdi, m⟩ := Prog.mem_bind.1 m
  obtain ⟨prod, hpr, m⟩ := Prog.mem_bind.1 m
  obtain ⟨w, hw, m⟩ := Prog.mem_bind.1 m
  obtain ⟨wc, hwc, m⟩ := Prog.mem_bind.1 m
  obtain ⟨ws, hws, m⟩ := Prog.mem_bind.1 m
  obtain ⟨rr, hrr, m⟩ := Prog.mem_bind.1 m
  obtain ⟨zz, hzz, m⟩ := Prog.mem_bind.1 m
  obtain ⟨sum, hsum, m⟩ := Prog.mem_bind.1 m
  obtain ⟨root, hroot, m⟩ := Prog.mem_bind.1 m
  rw [Prog.mem_pure] at m
  obtain ⟨eo, ev⟩ := Prod.ext_iff.1 m
  change out = _ at eo
  change false = _ at ev
  have ev' := ev.symm
  simp only [Bool.or_eq_false_iff] at ev'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨Fo, Fin'⟩, Fcs⟩, Fone⟩, Flo⟩, Fhi⟩, Fdi⟩, Fpr⟩, Fw⟩, Fwc⟩, Fws⟩, Frr⟩, Fzz⟩,
    Fsum⟩, Froot⟩ := ev'
  have pair : ∀ {P : Prog (Disc × Bool)} {p : Disc × Bool}, p ∈ P → p.2 = false → (p.1, false) ∈ P := by
    intro P p h f; rw [← f]; exact h
  have mcs : ((cs.1.1, cs.1.2), false) ∈ Disc.cos_sin M outer.1 := by rw [← Fcs]; exact hcs
  -- the two affine lines
  have one15 : (1 : ℝ) ≤ 10 ^ 15 := by norm_num
  obtain ⟨Ho, Bo⟩ := affine_step M g1 ex af bf ab bb one15 le_rfl (pair ho Fo)
  obtain ⟨Hi, Bi⟩ := affine_step M g2 ey f0 f1 b0 b1 one15 le_rfl (pair hin Fin')
  change Hands outer.1 (vC row x) at Ho
  change Hands inner.1 (yC u0 u1 y) at Hi
  have size60 : (1 + 20 * u) * ((1 + 20 * u) * (100 * (6 / 5 * (10 : ℝ) ^ 15)) + 6 / 5 * 10 ^ 15) ≤
      2 ^ (60 : ℤ) := by
    have h1 : (1 + 20 * u) * (100 * (6 / 5 * (10 : ℝ) ^ 15)) ≤ 2 * (100 * (6 / 5 * 10 ^ 15)) :=
      mul_le_mul_of_nonneg_right w2 (by norm_num)
    have h2 := mul_le_mul w2 (add_le_add h1 (le_refl (6 / 5 * (10 : ℝ) ^ 15)))
      (add_nonneg (mul_nonneg w0 (by norm_num)) (by norm_num)) zero_le_two
    exact h2.trans (by norm_num)
  have Bo60 : outer.1.2.IsFin → ‖ComplexF.val outer.1.1‖ ≤ 2 ^ (60 : ℤ) := fun f => (Bo f).trans size60
  have Bi60 : inner.1.2.IsFin → ‖ComplexF.val inner.1.1‖ ≤ 2 ^ (60 : ℤ) := fun f => (Bi f).trans size60
  -- cosine and sine
  obtain ⟨⟨Hcos, Bcos⟩, ⟨Hsin, Bsin⟩⟩ := Disc.cos_sin.contract M Ho.2.1 cs.1.1 cs.1.2 mcs
  -- the constant 1
  have one_f : float64One.IsFin := trivial
  obtain ⟨H1, B1⟩ := const_step M (y := 1) Ho (fun _ => by
    rw [val_float64One, sub_self, abs_zero]
    have := zpow_pos (two_pos (α := ℝ)) (-1000 : ℤ)
    have h5 : 0 ≤ 10 * u * |(1 : ℝ)| := mul_nonneg (mul_nonneg (by norm_num) hu0.le) (abs_nonneg _)
    linarith) (pair hone Fone)
  rw [Complex.ofReal_one] at H1
  have B1' : one.1.2.IsFin → ‖ComplexF.val one.1.1‖ ≤ 2 := fun f => by
    refine (B1 f).2.trans ?_
    rw [val_float64One, abs_one, mul_one]; exact w2
  -- the two curves
  have kinds : ∀ K : ℕ, (row.kind ≠ 2 → K = 0 ∨ K = 1 ∨ K = 2) → (row.kind = 2 → K = 0 ∨ K = 3 ∨ K = 4) →
      (K = 0 ∨ K = 1 ∨ K = 2) ∨ ((K = 0 ∨ K = 3 ∨ K = 4) ∧
        (cs.1.1.2.IsFin → ‖ComplexF.val cs.1.1.1‖ ≤ (2 : ℝ) ^ (1000 : ℤ)) ∧
        (cs.1.2.2.IsFin → ‖ComplexF.val cs.1.2.1‖ ≤ (2 : ℝ) ^ (1000 : ℤ))) := by
    intro K h1 h2
    by_cases k : row.kind = 2
    swap
    · exact Or.inl (h1 k)
    refine Or.inr ⟨h2 k, ?_⟩
    obtain ⟨-, -, a2, b2⟩ := angles k
    obtain ⟨-, Bo2⟩ := affine_step M g1 ex af bf a2 b2 (by norm_num) (by norm_num) (pair ho Fo)
    have size300 : (1 + 20 * u) * ((1 + 20 * u) * (100 * (6 / 5 * (2 : ℝ))) + 6 / 5 * 2) ≤ 300 := by
      unfold u; norm_num
    have coshb : outer.1.2.IsFin → (1 + 40 * u) * Real.cosh (ComplexF.val outer.1.1).im ≤ 2 ^ (1000 : ℤ) := by
      intro f
      have n300 := (Bo2 f).trans size300
      have im : |(ComplexF.val outer.1.1).im| ≤ 300 := (Complex.abs_im_le_norm _).trans n300
      have h3 : Real.cosh (ComplexF.val outer.1.1).im ≤ Real.exp 300 := by
        have h4 : Real.cosh (ComplexF.val outer.1.1).im ≤ Real.cosh 300 := by
          refine Real.cosh_le_cosh.2 ?_
          rwa [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 300)]
        refine h4.trans ?_
        rw [Real.cosh_eq]
        have := Real.exp_le_exp.2 (show (-300 : ℝ) ≤ 300 by norm_num)
        linarith
      have h5 : Real.exp 300 ≤ (2 : ℝ) ^ 600 := by
        have h6 : Real.exp 1 ≤ 4 := (Real.exp_one_lt_d9.trans (by norm_num)).le
        have h7 := pow_le_pow_left₀ (Real.exp_pos 1).le h6 300
        rw [← Real.exp_nat_mul] at h7
        have e1 : ((300 : ℕ) : ℝ) * 1 = 300 := by norm_num
        have e2 : (4 : ℝ) ^ 300 = 2 ^ 600 := by
          rw [show (600 : ℕ) = 2 * 300 from rfl, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
        rwa [e1, e2] at h7
      have h8 : (1 + 40 * u) * Real.cosh (ComplexF.val outer.1.1).im ≤ 2 * 2 ^ 600 :=
        mul_le_mul (by unfold u; norm_num) (h3.trans h5) (Real.cosh_pos _).le zero_le_two
      refine h8.trans ?_
      rw [← pow_succ', ← zpow_natCast (2 : ℝ) (600 + 1)]
      exact zpow_le_zpow_right₀ one_le_two (by norm_num)
    exact ⟨fun f => (Bcos f).2.trans (coshb (Bcos f).1), fun f => (Bsin f).2.trans (coshb (Bsin f).1)⟩
  obtain ⟨Hlo, Alo, Blo, Clo⟩ := curve_step M Ho Bo60 Hcos Hsin H1 B1' lf lb
    (kinds _ (fun k => (lengths k).1) (fun k => (angles k).1)) (pair hlo Flo)
  obtain ⟨Hhi, Ahi, Bhi, Chi⟩ := curve_step M Ho Bo60 Hcos Hsin H1 B1' hf hb
    (kinds _ (fun k => (lengths k).2) (fun k => (angles k).2.1)) (pair hhi Fhi)
  change Hands lo.1 (curveC row.lo.1 row.lo.2.val (vC row x)) at Hlo
  change Hands hi.1 (curveC row.hi.1 row.hi.2.val (vC row x)) at Hhi
  -- between the curves
  obtain ⟨Hdi, Bdi⟩ := sub_step M Hhi Hlo (pair hdi Fdi)
  obtain ⟨Hpr, Bpr⟩ := mul_step M Hdi Hi (pair hpr Fpr)
  obtain ⟨Hw, Bw⟩ := add_step M Hlo Hpr (pair hw Fw)
  change Hands w.1 (wC row u0 u1 x y) at Hw
  obtain ⟨Hwc, Bwc⟩ := mul_step M Hw Hcos (pair hwc Fwc)
  obtain ⟨Hws, Bws⟩ := mul_step M Hw Hsin (pair hws Fws)
  set rho := if row.kind = 2 then wc.1 else if row.kind = 0 then w.1 else outer.1 with hrho
  set z := if row.kind = 2 then ws.1 else if row.kind = 0 then outer.1 else w.1 with hz
  have Hrho : Hands rho (rhoC row u0 u1 x y) := by
    rw [hrho]; unfold rhoC; split_ifs
    exacts [Hwc, Hw, Ho]
  have Hz : Hands z (zC row u0 u1 x y) := by
    rw [hz]; unfold zC; split_ifs
    exacts [Hws, Ho, Hw]
  obtain ⟨Hrr, Brr⟩ := mul_step M Hrho Hrho (pair hrr Frr)
  obtain ⟨Hzz, Bzz⟩ := mul_step M Hz Hz (pair hzz Fzz)
  obtain ⟨Hsum, Bsum⟩ := add_step M Hrr Hzz (pair hsum Fsum)
  have Hin : Hands (if row.kind = 2 then one.1 else sum.1)
      (if row.kind = 2 then 1 else rhoC row u0 u1 x y ^ 2 + zC row u0 u1 x y ^ 2) := by
    split_ifs
    · exact H1
    · rw [sq, sq]; exact Hsum
  -- the sizes of a row of kind 0 or 1
  have mono : ∀ {p q : ℝ} {i j k : ℤ}, 0 ≤ q → p ≤ 2 ^ i → q ≤ 2 ^ j → 1 + i + j ≤ k →
      (1 + 20 * u) * (p * q) ≤ 2 ^ k ∨ p < 0 := by
    intro p q i j k q0 hp hq h
    by_cases p0 : p < 0
    · exact Or.inr p0
    left
    have h1 := mul_le_mul hp hq q0 (zpow_pos two_pos i).le
    have h2 := mul_le_mul w2 h1 (mul_nonneg (le_of_not_gt p0) q0) zero_le_two
    refine h2.trans (le_trans (le_of_eq ?_) (zpow_le_zpow_right₀ one_le_two h))
    rw [zpow_add₀ two_ne_zero, zpow_add₀ two_ne_zero, zpow_one, mul_assoc]
  have addb : ∀ {p q : ℝ} {i k : ℤ}, 0 ≤ p → 0 ≤ q → p ≤ 2 ^ i → q ≤ 2 ^ i → i + 2 ≤ k →
      (1 + 20 * u) * (p + q) ≤ 2 ^ k := by
    intro p q i k p0 q0 hp hq h
    have h1 := mul_le_mul w2 (add_le_add hp hq) (add_nonneg p0 q0) zero_le_two
    refine h1.trans (le_trans (le_of_eq ?_) (zpow_le_zpow_right₀ one_le_two h))
    rw [zpow_add₀ two_ne_zero, show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num]; ring
  have wb : row.kind ≠ 2 → w.1.2.IsFin → ‖ComplexF.val w.1.1‖ ≤ 2 ^ (192 : ℤ) := by
    intro k f
    obtain ⟨lf1, prf, b⟩ := Bw f
    obtain ⟨dif, inf, b'⟩ := Bpr prf
    obtain ⟨hif, lof, b''⟩ := Bdi dif
    have l := Blo (lengths k).1 lf1
    have h := Bhi (lengths k).2 hif
    have d : ‖ComplexF.val diff.1.1‖ ≤ 2 ^ (128 : ℤ) :=
      (b'' _ _ h l).trans (addb (zpow_pos two_pos _).le (zpow_pos two_pos _).le le_rfl le_rfl (by norm_num))
    have p : ‖ComplexF.val prod.1.1‖ ≤ 2 ^ (190 : ℤ) := by
      refine (b' _ _ d (Bi60 inf)).trans ?_
      rcases mono (k := 190) (zpow_pos two_pos (60 : ℤ)).le (le_refl ((2 : ℝ) ^ (128 : ℤ))) le_rfl (by norm_num) with
        h | h
      · exact h
      · exact absurd h (not_lt.2 (zpow_pos two_pos _).le)
    exact (b _ _ (l.trans (zpow_le_zpow_right₀ one_le_two (show (126 : ℤ) ≤ 190 by norm_num))) p).trans
      (addb (zpow_pos two_pos _).le (zpow_pos two_pos _).le le_rfl le_rfl (by norm_num))
  have sumb : row.kind ≠ 2 → sum.1.2.IsFin → ‖ComplexF.val sum.1.1‖ ≤ 2 ^ (400 : ℤ) := by
    intro k f
    obtain ⟨rrf, zzf, b⟩ := Bsum f
    obtain ⟨rf, -, br⟩ := Brr rrf
    obtain ⟨zf, -, bz⟩ := Bzz zzf
    have o192 : outer.1.2.IsFin → ‖ComplexF.val outer.1.1‖ ≤ 2 ^ (192 : ℤ) := fun g =>
      (Bo60 g).trans (zpow_le_zpow_right₀ one_le_two (by norm_num))
    have r192 : ‖ComplexF.val rho.1‖ ≤ 2 ^ (192 : ℤ) := by
      revert rf
      rw [hrho, if_neg k]
      split_ifs
      exacts [wb k, o192]
    have z192 : ‖ComplexF.val z.1‖ ≤ 2 ^ (192 : ℤ) := by
      revert zf
      rw [hz, if_neg k]
      split_ifs
      exacts [o192, wb k]
    have square : ∀ p : ℝ, 0 ≤ p → p ≤ 2 ^ (192 : ℤ) → (1 + 20 * u) * (p * p) ≤ 2 ^ (385 : ℤ) := by
      intro p p0 hp
      rcases mono (k := 385) p0 hp hp (by norm_num) with h | h
      · exact h
      · exact absurd h (not_lt.2 p0)
    have A := (br _ _ r192 r192).trans (square _ (zpow_pos two_pos _).le le_rfl)
    have B := (bz _ _ z192 z192).trans (square _ (zpow_pos two_pos _).le le_rfl)
    exact (b _ _ A B).trans (addb (zpow_pos two_pos _).le (zpow_pos two_pos _).le le_rfl le_rfl (by norm_num))
  -- the same for every kind of row, wider: it is what the radius disc of a polar row needs
  have wany : w.1.2.IsFin → ‖ComplexF.val w.1.1‖ ≤ 2 ^ (426 : ℤ) := by
    intro f
    obtain ⟨lf1, prf, b⟩ := Bw f
    obtain ⟨dif, inf, b'⟩ := Bpr prf
    obtain ⟨hif, lof, b''⟩ := Bdi dif
    have l := Clo lf1
    have h := Chi hif
    have d : ‖ComplexF.val diff.1.1‖ ≤ 2 ^ (362 : ℤ) :=
      (b'' _ _ h l).trans (addb (zpow_pos two_pos _).le (zpow_pos two_pos _).le le_rfl le_rfl (by norm_num))
    have p : ‖ComplexF.val prod.1.1‖ ≤ 2 ^ (424 : ℤ) := by
      refine (b' _ _ d (Bi60 inf)).trans ?_
      rcases mono (k := 424) (zpow_pos two_pos (60 : ℤ)).le (le_refl ((2 : ℝ) ^ (362 : ℤ))) le_rfl (by norm_num) with
        h | h
      · exact h
      · exact absurd h (not_lt.2 (zpow_pos two_pos _).le)
    exact (b _ _ (l.trans (zpow_le_zpow_right₀ one_le_two (show (360 : ℤ) ≤ 424 by norm_num))) p).trans
      (addb (zpow_pos two_pos _).le (zpow_pos two_pos _).le le_rfl le_rfl (by norm_num))
  have Bin : (if row.kind = 2 then one.1 else sum.1).2.IsFin →
      ‖ComplexF.val (if row.kind = 2 then one.1 else sum.1).1‖ ≤ 2 ^ (400 : ℤ) := by
    split_ifs with k
    · intro f
      refine (B1' f).trans ?_
      have := zpow_le_zpow_right₀ (one_le_two : (1 : ℝ) ≤ 2) (show (1 : ℤ) ≤ 400 by norm_num)
      rwa [zpow_one] at this
    · exact sumb k
  obtain ⟨Hroot, Broot⟩ := sqrt_step400 M Hin Bin (pair hroot Froot)
  have HR : Hands (if row.kind = 2 then w.1 else root.1) (RC row u0 u1 x y) := by
    unfold RC
    by_cases k : row.kind = 2
    · rw [if_pos k, if_pos k]; exact Hw
    · rw [if_neg k, if_neg k]
      rw [if_neg k] at Hroot
      exact Hroot
  -- a finite radius goes back to the two curves
  have back : w.1.2.IsFin → Analytic row.lo.1 row.lo.2.val (vC row x) ∧
      Analytic row.hi.1 row.hi.2.val (vC row x) := by
    intro f
    obtain ⟨lof, prf, -⟩ := Bw f
    obtain ⟨dif, -, -⟩ := Bpr prf
    obtain ⟨hif, -, -⟩ := Bdi dif
    exact ⟨Alo lof, Ahi hif⟩
  rw [eo]
  refine ⟨Hrho, Hz, HR, Hcos, Hsin, fun k f => ?_, fun k f => ?_, fun f => ?_, fun f => ?_⟩
  · change rho.2.IsFin at f
    rw [hrho] at f
    split_ifs at f with k2 k0
    · exact back (Bwc f).1
    · exact back f
    · omega
  · change z.2.IsFin at f
    rw [hz] at f
    split_ifs at f with k2 k0
    · exact back (Bws f).1
    · exact back f
  · change (if row.kind = 2 then w.1 else root.1).2.IsFin at f
    by_cases k : row.kind = 2
    · rw [if_pos k] at f
      exact ⟨(back f).1, (back f).2, fun n => absurd k n⟩
    rw [if_neg k] at f
    obtain ⟨inf, re, -⟩ := Broot f
    rw [if_neg k] at inf re
    obtain ⟨rrf, zzf, -⟩ := Bsum inf
    obtain ⟨rf, -, -⟩ := Brr rrf
    obtain ⟨zf, -, -⟩ := Bzz zzf
    have wf : w.1.2.IsFin := by
      rcases kind with h | h | h
      · rw [hrho, if_neg k, if_pos h] at rf; exact rf
      · have h0 : row.kind ≠ 0 := by omega
        rw [hz, if_neg k, if_neg h0] at zf; exact zf
      · exact absurd h k
    exact ⟨(back wf).1, (back wf).2, fun _ => re⟩
  · change (if row.kind = 2 then w.1 else root.1).2.IsFin at f
    change ‖ComplexF.val (if row.kind = 2 then w.1 else root.1).1‖ ≤ 2 ^ (450 : ℤ)
    by_cases k : row.kind = 2
    · rw [if_pos k] at f ⊢
      exact (wany f).trans (zpow_le_zpow_right₀ one_le_two (by norm_num))
    · rw [if_neg k] at f ⊢
      exact (Broot f).2.2.trans (zpow_le_zpow_right₀ one_le_two (by norm_num))

theorem exists_result (M : ArithModel) (row : pieces.Row) (u0 u1 : Float64Val) (s1 s2 : Disc) :
    ∃ p, p ∈ param_map M row u0 u1 s1 s2 := by
  have init := Disc.__init__.exists_result M
  have mn : ∀ a o, ∃ p, p ∈ Disc.__mul__.number M a o := fun a o =>
    Prog.exists_bind (p := torch.cmul_real _ _) ⟨(.posInf, .posInf), fun _ _ h => h.1.elim⟩ fun _ _ =>
      Prog.exists_bind (init _ _) fun _ _ => Prog.exists_pure _
  have mm : ∀ a b, ∃ p, p ∈ Disc.__mul__ M a b := fun a b =>
    Prog.exists_bind (p := torch.cmul _ _) ⟨(.posInf, .posInf), fun _ _ h => h.1.elim⟩ fun _ _ =>
      Prog.exists_bind (torch.exists_cabs _) fun _ _ => Prog.exists_bind (torch.exists_cabs _) fun _ _ => init _ _
  have cst : ∀ a o, ∃ p, p ∈ const M a o := fun a o =>
    Prog.exists_bind (mn _ _) fun _ _ => Prog.exists_bind (init _ _) fun _ _ => Prog.exists_pure _
  have aff : ∀ s x y, ∃ p, p ∈ affine M s x y := fun s x y =>
    Prog.exists_bind (mn _ _) fun _ _ => Prog.exists_bind (init _ _) fun _ _ => Prog.exists_pure _
  have crv : ∀ o c s one K x, ∃ p, p ∈ curve M o c s one K x := fun o c s one K x =>
    Prog.exists_bind (cst _ _) fun _ _ => Prog.exists_bind (mn _ _) fun _ _ =>
    Prog.exists_bind (cst _ _) fun _ _ => Prog.exists_bind (mm _ _) fun _ _ =>
    Prog.exists_bind (init _ _) fun _ _ => Prog.exists_bind (Disc.sqrt.exists_result M _) fun _ _ =>
    Prog.exists_bind (Disc.inv.exists_result M _) fun _ _ => Prog.exists_bind (mn _ _) fun _ _ =>
    Prog.exists_bind (Disc.inv.exists_result M _) fun _ _ => Prog.exists_bind (mn _ _) fun _ _ =>
    Prog.exists_pure _
  unfold param_map
  refine Prog.exists_bind (aff _ _ _) fun _ _ => Prog.exists_bind (aff _ _ _) fun _ _ => ?_
  refine Prog.exists_bind (Disc.cos_sin.exists_result M _) fun _ _ => Prog.exists_bind (cst _ _) fun _ _ => ?_
  refine Prog.exists_bind (crv _ _ _ _ _ _) fun _ _ => Prog.exists_bind (crv _ _ _ _ _ _) fun _ _ => ?_
  refine Prog.exists_bind (init _ _) fun _ _ => Prog.exists_bind (mm _ _) fun _ _ => ?_
  refine Prog.exists_bind (init _ _) fun _ _ => Prog.exists_bind (mm _ _) fun _ _ => ?_
  refine Prog.exists_bind (mm _ _) fun _ _ => Prog.exists_bind (mm _ _) fun _ _ => ?_
  refine Prog.exists_bind (mm _ _) fun _ _ => Prog.exists_bind (init _ _) fun _ _ => ?_
  exact Prog.exists_bind (Disc.sqrt.exists_result M _) fun _ _ => Prog.exists_pure _

end param_map

/-! ## `param_map` in the mode "numbers" (lines 230-271) -/

/-- What is assumed of a real sine or cosine of the card, `f` for the exact value `e` (two units in the last place):
a relative error `<= 5.1 u` if `|e| >= 2^-1022`; below that only an absolute error `<= 3 eta`, `eta = 2^-1074`. -/
def torch.trig_near (e : ℝ) (f : Float64Val) : Prop :=
  ((2 : ℝ) ^ (-1022 : ℤ) ≤ |e| → |f.val - e| ≤ 51 / 10 * u * |e|) ∧
    (|e| < (2 : ℝ) ^ (-1022 : ℤ) → |f.val - e| ≤ 3 * etaMin)

/-- The real cosine of the card, also near `pi/2` (what the page assumes). -/
def torch.cos (t : Float64Val) : Prog Float64Val := Prog.any fun f =>
  t.IsFin → f.IsFin ∧ torch.trig_near (Real.cos t.val) f

/-- The real sine of the card, in the same way. -/
def torch.sin (t : Float64Val) : Prog Float64Val := Prog.any fun f =>
  t.IsFin → f.IsFin ∧ torch.trig_near (Real.sin t.val) f

namespace param_map

/-- `v` (and with `u0`, `u1`, `s2` also `y`) as held: `s * half + mean`. -/
noncomputable def arg (M : ArithModel) (s x y : Float64Val) : Float64Val :=
  M.add_rn (M.mul_rn s (half M x y)) (mean M x y)

/-- The events of the range monitor in `arg`. -/
noncomputable def arg_event (M : ArithModel) (s x y : Float64Val) : Bool :=
  Monitor.small ((M.sub_rn y x).val / 2) (half M x y) || Monitor.small ((M.add_rn y x).val / 2) (mean M x y) ||
    Monitor.small (s.val * (half M x y).val) (M.mul_rn s (half M x y))

/-- `const(a)` for the angle or length `v`: `v * 0 + a`. -/
noncomputable def constR (M : ArithModel) (v a : Float64Val) : Float64Val := M.add_rn (M.mul_rn v float64Zero) a

/-- The curve of kind `K` with constant `c` at the held `v`; `cs`, `sn` are the held cosine and sine of `v`. -/
noncomputable def curveR (M : ArithModel) (v cs sn : Float64Val) (K : ℕ) (c : Float64Val) : Float64Val :=
  if K = 0 then constR M v c else if K = 1 then M.mul_rn v c
  else if K = 2 then M.sqrt_rn (M.sub_rn (constR M v (M.mul_rn c c)) (M.mul_rn v v))
  else if K = 3 then M.mul_rn (M.div_rn float64One cs) c else M.mul_rn (M.div_rn float64One sn) c

/-- The events of the range monitor in the curve that is used. -/
noncomputable def curve_event (M : ArithModel) (v cs sn : Float64Val) (K : ℕ) (c : Float64Val) : Bool :=
  if K = 0 then false else if K = 1 then Monitor.small (v.val * c.val) (M.mul_rn v c)
  else if K = 2 then Monitor.small (c.val * c.val) (M.mul_rn c c) || Monitor.small (v.val * v.val) (M.mul_rn v v)
  else if K = 3 then Monitor.small (float64One.val / cs.val) (M.div_rn float64One cs) ||
    Monitor.small ((M.div_rn float64One cs).val * c.val) (M.mul_rn (M.div_rn float64One cs) c)
  else Monitor.small (float64One.val / sn.val) (M.div_rn float64One sn) ||
    Monitor.small ((M.div_rn float64One sn).val * c.val) (M.mul_rn (M.div_rn float64One sn) c)

/-- What `param_map` returns in the mode "numbers" for one row and one point, with `v`, `y`, the two curves and `w`. -/
structure NOut where
  v : Float64Val
  y : Float64Val
  lo : Float64Val
  hi : Float64Val
  w : Float64Val
  rho : Float64Val
  z : Float64Val
  r : Float64Val
  cos : Float64Val
  sin : Float64Val

/-- The mode "numbers", one row and one point `(s1, s2)`. -/
noncomputable def numbers (M : ArithModel) (row : pieces.Row) (u0 u1 s1 s2 : Float64Val) : Prog (NOut × Bool) := do
  let v := arg M s1 row.a row.b
  let y := arg M s2 u0 u1
  let cs ← torch.cos v
  let sn ← torch.sin v
  let lo := curveR M v cs sn row.lo.1 row.lo.2
  let hi := curveR M v cs sn row.hi.1 row.hi.2
  let d := M.sub_rn hi lo
  let w := M.add_rn lo (M.mul_rn d y)
  let rho := if row.kind = 2 then M.mul_rn w cs else if row.kind = 0 then w else v
  let z := if row.kind = 2 then M.mul_rn w sn else if row.kind = 0 then v else w
  let r := if row.kind = 2 then w else M.sqrt_rn (M.add_rn (M.mul_rn rho rho) (M.mul_rn z z))
  pure ({ v := v, y := y, lo := lo, hi := hi, w := w, rho := rho, z := z, r := r, cos := cs, sin := sn },
    arg_event M s1 row.a row.b || arg_event M s2 u0 u1 || curve_event M v cs sn row.lo.1 row.lo.2 ||
      curve_event M v cs sn row.hi.1 row.hi.2 || Monitor.small (d.val * y.val) (M.mul_rn d y) ||
      (if row.kind = 2 then Monitor.small (w.val * cs.val) (M.mul_rn w cs) ||
          Monitor.small (w.val * sn.val) (M.mul_rn w sn)
        else Monitor.small (rho.val * rho.val) (M.mul_rn rho rho) || Monitor.small (z.val * z.val) (M.mul_rn z z)))

/-- The exact value of a curve at a real `v`. -/
noncomputable def curveE (K : ℕ) (c v : ℝ) : ℝ :=
  if K = 0 then c else if K = 1 then v * c else if K = 2 then Real.sqrt (c ^ 2 - v ^ 2)
  else if K = 3 then c / Real.cos v else c / Real.sin v

/-- What the mode "numbers" needs of a row. -/
structure RowsN (row : pieces.Row) (u0 u1 s1 s2 : Float64Val) : Prop where
  fin : row.a.IsFin ∧ row.b.IsFin ∧ row.lo.2.IsFin ∧ row.hi.2.IsFin ∧ u0.IsFin ∧ u1.IsFin ∧ s1.IsFin ∧ s2.IsFin
  s : |s1.val| ≤ 1 ∧ |s2.val| ≤ 1
  u : ∃ k0 k1 : ℕ, k0 < k1 ∧ k1 ≤ 2 ^ 13 ∧ u0.val = k0 / 2 ^ 13 ∧ u1.val = k1 / 2 ^ 13
  ab : row.a.val ≤ row.b.val
  kind : row.kind = 0 ∨ row.kind = 1 ∨ row.kind = 2
  c : (0 ≤ row.lo.2.val ∧ row.lo.2.val ≤ 10 ^ 15) ∧ (0 ≤ row.hi.2.val ∧ row.hi.2.val ≤ 10 ^ 15)
  lengths : row.kind ≠ 2 → 0 ≤ row.a.val ∧ row.b.val ≤ 10 ^ 15 ∧
    (∀ f, f = row.lo ∨ f = row.hi → (f.1 = 0 ∨ f.1 = 1 ∨ f.1 = 2) ∧
      (f.1 = 2 → (2 : ℝ) ^ (-400 : ℤ) ≤ f.2.val ∧ row.b.val ≤ 8702 / 10000 * f.2.val))
  angles : row.kind = 2 → |row.a.val| ≤ 2 ∧ |row.b.val| ≤ 2 ∧
    (∀ f, f = row.lo ∨ f = row.hi → (f.1 = 0 ∨ f.1 = 3 ∨ f.1 = 4) ∧
      (f.1 = 3 → ∀ v, row.a.val - 1 / 10 ^ 12 ≤ v → v ≤ row.b.val + 1 / 10 ^ 12 → 7 / 10 ≤ Real.cos v) ∧
      (f.1 = 4 → ∀ v, row.a.val - 1 / 10 ^ 12 ≤ v → v ≤ row.b.val + 1 / 10 ^ 12 → 7 / 10 ≤ Real.sin v))

/-! ### Rounding facts -/

private lemma zz {a b : ℤ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ 2 ^ b := zpow_le_zpow_right₀ one_le_two h

private lemma zp (a : ℤ) : (0 : ℝ) < 2 ^ a := zpow_pos two_pos a

private lemma big100' {x : ℝ} (h : x ≤ 10 ^ 100) : x ≤ (2 : ℝ) ^ (1000 : ℤ) := by
  have h1 : (10 : ℝ) ^ 100 ≤ (2 ^ 4) ^ 100 := pow_le_pow_left₀ (by norm_num) (by norm_num) 100
  have h2 : ((2 : ℝ) ^ 4) ^ 100 ≤ 2 ^ 1000 := by
    rw [← pow_mul]; exact pow_le_pow_right₀ one_le_two (by norm_num)
  have e : (2 : ℝ) ^ (1000 : ℤ) = 2 ^ (1000 : ℕ) := zpow_natCast (2 : ℝ) 1000
  rw [e]; exact h.trans (h1.trans h2)

/-- A rounded number that the monitor lets pass has a relative error `u`. -/
private lemma quiet_rn (M : ArithModel) {x : ℝ} {r : Float64Val} (quiet : Monitor.small x r = false) (rf : r.IsFin)
    (rv : r.val = M.rn x) : |r.val - x| ≤ u * |x| := by
  rw [rv]
  refine rn_rel_err M ?_
  by_cases h0 : x = 0
  · exact Or.inl h0
  refine Or.inr (le_of_lt (lt_of_not_ge fun hc => h0 ((Monitor.small_eq_false _ _).1 quiet rf ?_)))
  have h1 := abs_le.1 hc
  have au : IsFloat64Unbounded ((2 : ℝ) ^ (-1022 : ℤ)) := isFloat64Unbounded_zpow (by norm_num)
  have h2 : |M.rn x| ≤ 2 ^ (-1022 : ℤ) := by
    rw [abs_le]
    exact ⟨le_rn_of_le M (isFloat64Unbounded_neg au) h1.1, rn_le_of_le M au h1.2⟩
  rw [rv]
  exact lt_of_le_of_lt h2 (zpow_lt_zpow_right₀ one_lt_two (by norm_num))

private lemma qmul (M : ArithModel) {a b : Float64Val} (af : a.IsFin) (bf : b.IsFin) {A : ℝ}
    (h : |a.val * b.val| ≤ A) (hA : A ≤ 10 ^ 99)
    (quiet : Monitor.small (a.val * b.val) (M.mul_rn a b) = false) :
    (M.mul_rn a b).IsFin ∧ |(M.mul_rn a b).val - a.val * b.val| ≤ u * |a.val * b.val| ∧
      (M.mul_rn a b).val = M.rn (a.val * b.val) := by
  obtain ⟨f, v⟩ := fmul M af bf (h.trans (big100' (hA.trans (by norm_num))))
  exact ⟨f, quiet_rn M quiet f v, v⟩

private lemma sum_err (M : ArithModel) {a b : Float64Val} (af : a.IsFin) (bf : b.IsFin)
    (h : |a.val + b.val| ≤ 10 ^ 99) :
    (M.add_rn a b).IsFin ∧ |(M.add_rn a b).val - (a.val + b.val)| ≤ u * |a.val + b.val| ∧
      (M.add_rn a b).val = M.rn (a.val + b.val) := by
  obtain ⟨f, v⟩ := fadd M af bf (big100' (h.trans (by norm_num)))
  refine ⟨f, ?_, v⟩
  rw [v]; exact rn_add_err M (isFloat64Unbounded_val af) (isFloat64Unbounded_val bf)

private lemma dif_err (M : ArithModel) {a b : Float64Val} (af : a.IsFin) (bf : b.IsFin)
    (h : |a.val - b.val| ≤ 10 ^ 99) :
    (M.sub_rn a b).IsFin ∧ |(M.sub_rn a b).val - (a.val - b.val)| ≤ u * |a.val - b.val| ∧
      (M.sub_rn a b).val = M.rn (a.val - b.val) := by
  obtain ⟨f, v⟩ := fsub M af bf (big100' (h.trans (by norm_num)))
  refine ⟨f, ?_, v⟩
  rw [v, sub_eq_add_neg]
  exact rn_add_err M (isFloat64Unbounded_val af) (isFloat64Unbounded_neg (isFloat64Unbounded_val bf))

private lemma abs_le_of_err {x y k : ℝ} (h : |x - y| ≤ k * |y|) (hk : k ≤ 1) : |x| ≤ 2 * |y| := by
  have h1 := abs_sub_abs_le_abs_sub x y
  have h2 := mul_le_mul_of_nonneg_right hk (abs_nonneg y)
  linarith

/-- The halving of a double that the monitor lets pass is exact. -/
private lemma half_quiet (M : ArithModel) {d : Float64Val} (df : d.IsFin) (hb : |d.val| ≤ 10 ^ 99)
    (quiet : Monitor.small (d.val / 2) (M.div_rn d float64Two) = false) :
    (M.div_rn d float64Two).IsFin ∧ (M.div_rn d float64Two).val = d.val / 2 := by
  have two : float64Two.IsFin := trivial
  have h2 : |d.val / 2| ≤ 10 ^ 99 := by
    rw [abs_div, abs_two]; linarith [abs_nonneg d.val]
  obtain ⟨f, v⟩ := fdiv M df two (by rw [val_float64Two]; norm_num) (by
    rw [val_float64Two]; exact big100' (h2.trans (by norm_num)))
  rw [val_float64Two] at v
  refine ⟨f, ?_⟩
  rw [v]
  by_cases h0 : d.val = 0
  · rw [h0, zero_div, rn_zero]
  have big : (2 : ℝ) ^ (-1022 : ℤ) ≤ |d.val / 2| := by
    by_contra hc
    have h1 := abs_le.1 (le_of_lt (lt_of_not_ge hc))
    have au : IsFloat64Unbounded ((2 : ℝ) ^ (-1022 : ℤ)) := isFloat64Unbounded_zpow (by norm_num)
    have h3 : |M.rn (d.val / 2)| ≤ 2 ^ (-1022 : ℤ) := by
      rw [abs_le]
      exact ⟨le_rn_of_le M (isFloat64Unbounded_neg au) h1.1, rn_le_of_le M au h1.2⟩
    have h4 : d.val / 2 = 0 := (Monitor.small_eq_false _ _).1 quiet f (by
      rw [v]; exact lt_of_le_of_lt h3 (zpow_lt_zpow_right₀ one_lt_two (by norm_num)))
    exact h0 (by linarith)
  have du := isFloat64Unbounded_val df
  refine rn_of_unbounded M ?_
  rcases le_or_gt 0 d.val with s | s
  · rw [abs_of_nonneg (div_nonneg s zero_le_two)] at big
    exact half_unbounded' du big
  · rw [abs_of_neg (div_neg_of_neg_of_pos s two_pos), ← neg_div] at big
    have := half_unbounded' (isFloat64Unbounded_neg du) big
    rw [neg_div] at this
    exact isFloat64Unbounded_neg_iff.1 this
where
  half_unbounded' {x : ℝ} (hx : IsFloat64Unbounded x) (big : (2 : ℝ) ^ (-1022 : ℤ) ≤ x / 2) :
      IsFloat64Unbounded (x / 2) := by
    obtain ⟨m, e, h1, h2, rfl⟩ := hx
    have he : (-1073 : ℤ) ≤ e := by
      by_contra h
      have e1 : e = -1074 := by omega
      have m1 : (m : ℝ) ≤ 2 ^ 53 - 1 := by exact_mod_cast (le_abs_self m).trans h1
      have p : (0 : ℝ) < 2 ^ (-1074 : ℤ) := zpow_pos two_pos _
      have b2 : (2 : ℝ) ^ (-1022 : ℤ) = 2 ^ 52 * 2 ^ (-1074 : ℤ) := by
        rw [show (-1022 : ℤ) = 52 + -1074 by norm_num, zpow_add₀ two_ne_zero]; norm_num
      rw [e1, b2, le_div_iff₀ two_pos] at big
      have := mul_le_mul_of_nonneg_right m1 p.le
      have e3 : (2 : ℝ) ^ 52 * 2 ^ (-1074 : ℤ) * 2 = 2 ^ 53 * 2 ^ (-1074 : ℤ) := by ring
      have e4 : ((2 : ℝ) ^ 53 - 1) * 2 ^ (-1074 : ℤ) = 2 ^ 53 * 2 ^ (-1074 : ℤ) - 2 ^ (-1074 : ℤ) := by ring
      linarith
    refine ⟨m, e - 1, h1, by omega, ?_⟩
    rw [zpow_sub₀ two_ne_zero, zpow_one, mul_div_assoc]

/-- Below `2^(k+1)` a rounding errs by at most `2^(k-53)`. -/
private lemma ulp_err (M : ArithModel) {x : ℝ} (k : ℤ) (hk : -1022 ≤ k) (hx : |x| < 2 ^ (k + 1)) :
    |M.rn x - x| ≤ 2 ^ (k - 53) := by
  set g : ℝ := 2 ^ (k - 52) with hg
  have g0 : 0 < g := zp _
  set n : ℤ := round (x / g) with hn
  have near : |x / g - n| ≤ 1 / 2 := abs_sub_round _
  have hclose : |(n : ℝ) * g - x| ≤ 2 ^ (k - 53) := by
    have e : (n : ℝ) * g - x = -((x / g - n) * g) := by rw [sub_mul, div_mul_cancel₀ x g0.ne']; ring
    rw [e, abs_neg, abs_mul, abs_of_pos g0]
    have h1 := mul_le_mul_of_nonneg_right near g0.le
    refine h1.trans (le_of_eq ?_)
    rw [hg, show k - 53 = k - 52 + -1 by ring, zpow_add₀ two_ne_zero (k - 52), zpow_neg_one]; ring
  have nb : |(n : ℝ)| ≤ 2 ^ 53 := by
    have h1 : |x / g| < 2 ^ 53 := by
      rw [abs_div, abs_of_pos g0, div_lt_iff₀ g0]
      refine hx.trans_le (le_of_eq ?_)
      rw [hg, show k + 1 = 53 + (k - 52) by ring, zpow_add₀ two_ne_zero]; norm_num
    have h2 : |(n : ℝ)| < 2 ^ 53 + 1 := by
      have := abs_sub_abs_le_abs_sub (n : ℝ) (x / g)
      rw [abs_sub_comm] at this
      linarith
    have h3 : |n| < 2 ^ 53 + 1 := by exact_mod_cast h2
    have h4 : |n| ≤ 2 ^ 53 := by omega
    exact_mod_cast h4
  have rep : IsFloat64Unbounded ((n : ℝ) * g) := by
    have nbz : |n| ≤ (2 : ℤ) ^ 53 := by exact_mod_cast nb
    by_cases h : |n| ≤ 2 ^ 53 - 1
    · exact ⟨n, k - 52, h, by omega, rfl⟩
    have e : |n| = 2 ^ 53 := by omega
    rcases abs_eq (by positivity : (0 : ℤ) ≤ 2 ^ 53) |>.1 e with e | e
    · refine ⟨2 ^ 52, k - 51, by norm_num, by omega, ?_⟩
      rw [e, hg, show k - 51 = k - 52 + 1 by ring, zpow_add₀ two_ne_zero (k - 52), zpow_one]; push_cast; ring
    · refine ⟨-2 ^ 52, k - 51, by norm_num, by omega, ?_⟩
      rw [e, hg, show k - 51 = k - 52 + 1 by ring, zpow_add₀ two_ne_zero (k - 52), zpow_one]; push_cast; ring
  exact (M.rn_nearest x _ rep).trans hclose

/-- `b - a` is exact for `a <= b <= 2 a`. -/
private lemma sterbenz {a b : ℝ} (ha : IsFloat64Unbounded a) (hb : IsFloat64Unbounded b) (ab : a ≤ b)
    (b2 : b ≤ 2 * a) : IsFloat64Unbounded (b - a) := by
  obtain ⟨m, e, h1, h2, rfl⟩ := ha
  obtain ⟨n, f, h3, h4, rfl⟩ := hb
  have p : ∀ i : ℤ, (0 : ℝ) < 2 ^ i := zp
  have hshift : ∀ i j : ℤ, i ≤ j → (2 : ℝ) ^ j = ((2 : ℤ) ^ (j - i).toNat : ℤ) * 2 ^ i := by
    intro i j h
    rw [Int.cast_pow, Int.cast_ofNat, ← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add₀ two_ne_zero]
    congr 1; ring
  have key : ∀ (N : ℤ) (i : ℤ) (M0 : ℤ), -1074 ≤ i → |M0| ≤ 2 ^ 53 - 1 →
      (n : ℝ) * 2 ^ f - m * 2 ^ e = N * 2 ^ i → (n : ℝ) * 2 ^ f - m * 2 ^ e ≤ (M0 : ℝ) * 2 ^ i →
      IsFloat64Unbounded ((n : ℝ) * 2 ^ f - m * 2 ^ e) := by
    intro N i M0 hi hM eq le
    refine ⟨N, i, ?_, hi, eq⟩
    have d0 : (0 : ℝ) ≤ n * 2 ^ f - m * 2 ^ e := sub_nonneg.2 ab
    rw [eq] at d0 le
    have N0 : (0 : ℝ) ≤ N := nonneg_of_mul_nonneg_left d0 (p i)
    have NM : (N : ℝ) ≤ M0 := le_of_mul_le_mul_right le (p i)
    have N0' : 0 ≤ N := by exact_mod_cast N0
    have NM' : N ≤ M0 := by exact_mod_cast NM
    rw [abs_of_nonneg N0']
    exact NM'.trans ((le_abs_self _).trans hM)
  rcases le_total e f with h | h
  · refine key (n * 2 ^ (f - e).toNat - m) e m h2 h1 ?_ (by linarith)
    rw [hshift e f h]; push_cast; ring
  · refine key (n - m * 2 ^ (e - f).toNat) f n h4 h3 ?_ (by linarith [show (0 : ℝ) ≤ m * 2 ^ e by linarith])
    rw [hshift f e h]; push_cast; ring

/-- `RN(s h) > -h` for a double `s > -1` and `h = k / 2^14`. -/
private lemma above_neg (M : ArithModel) {s h : ℝ} (su : IsFloat64Unbounded s) (s1 : -1 < s) {k : ℕ} (k0 : 0 < k)
    (kb : k ≤ 2 ^ 13) (hh : h = k / 2 ^ 14) : -h < M.rn (s * h) := by
  have hu0 := u_pos
  have h0 : 0 < h := by rw [hh]; positivity
  have sn : -1 + u ≤ s := by
    obtain ⟨m, e, m1, -, rfl⟩ := su
    rcases le_or_gt (-53 : ℤ) e with c | c
    · have hsplit : (2 : ℝ) ^ e = ((2 : ℤ) ^ (e + 53).toNat : ℤ) * 2 ^ (-53 : ℤ) := by
        rw [Int.cast_pow, Int.cast_ofNat, ← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add₀ two_ne_zero]
        congr 1; ring
      rw [hsplit] at s1 ⊢
      set N : ℤ := m * 2 ^ (e + 53).toNat with hN
      have eq : (m : ℝ) * (((2 : ℤ) ^ (e + 53).toNat : ℤ) * 2 ^ (-53 : ℤ)) = (N : ℝ) * u := by
        rw [hN, u_eq]; push_cast; ring
      rw [eq] at s1 ⊢
      have q : u = 1 / (9007199254740992 : ℤ) := by unfold u; norm_num
      have h1 : -(9007199254740992 : ℤ) < N := by
        have h2 : -((9007199254740992 : ℤ) : ℝ) < N := by
          rw [q] at s1
          have := mul_lt_mul_of_pos_right s1 (show (0 : ℝ) < ((9007199254740992 : ℤ) : ℝ) by norm_num)
          rw [mul_one_div, div_mul_cancel₀ _ (by norm_num : ((9007199254740992 : ℤ) : ℝ) ≠ 0)] at this
          linarith
        exact_mod_cast h2
      have h3 : -(9007199254740992 : ℤ) + 1 ≤ N := by omega
      have h4 : (-((9007199254740992 : ℤ) : ℝ) + 1) * u ≤ (N : ℝ) * u :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h3) hu0.le
      have e5 : (-((9007199254740992 : ℤ) : ℝ) + 1) * u = -1 + u := by rw [q]; norm_num
      linarith
    · have m2 : |(m : ℝ)| ≤ 2 ^ 53 := by
        have : |m| ≤ 2 ^ 53 := by omega
        exact_mod_cast this
      have h1 : |(m : ℝ) * 2 ^ e| ≤ 2 ^ 53 * 2 ^ (-54 : ℤ) := by
        rw [abs_mul, abs_of_pos (zp e)]
        exact mul_le_mul m2 (zz (by omega)) (zp e).le (by positivity)
      have h2 : (2 : ℝ) ^ 53 * 2 ^ (-54 : ℤ) = 1 / 2 := by norm_num [zpow_neg]
      have h3 := (abs_le.1 (h1.trans h2.le)).1
      have : u ≤ 1 / 4 := by unfold u; norm_num
      linarith
  have x_lo : -h + u * h ≤ s * h := by
    have := mul_le_mul_of_nonneg_right sn h0.le
    linarith
  obtain ⟨j, jlo, jhi⟩ : ∃ j : ℕ, 2 ^ j ≤ k ∧ k < 2 ^ (j + 1) :=
    ⟨Nat.log 2 k, Nat.pow_log_le_self 2 k0.ne', Nat.lt_pow_succ_log_self one_lt_two k⟩
  have j13 : j ≤ 13 := by
    by_contra c
    have : 2 ^ 14 ≤ k := (pow_le_pow_right₀ one_le_two (by omega)).trans jlo
    omega
  rcases eq_or_lt_of_le jlo with pow | notpow
  · have f : IsFloat64Unbounded (-((2 ^ 53 - 1 : ℤ) * 2 ^ ((j : ℤ) - 67))) :=
      isFloat64Unbounded_neg ⟨2 ^ 53 - 1, (j : ℤ) - 67, by norm_num, by omega, rfl⟩
    have hj : h = 2 ^ 53 * 2 ^ ((j : ℤ) - 67) := by
      rw [hh, ← pow, show (j : ℤ) - 67 = j + -67 by ring, zpow_add₀ two_ne_zero, zpow_natCast]
      push_cast; norm_num [zpow_neg]; ring
    have uh : u * h = 2 ^ ((j : ℤ) - 67) := by
      rw [hj, u_eq, ← mul_assoc]; norm_num [zpow_neg]
    have le : -((2 ^ 53 - 1 : ℤ) * 2 ^ ((j : ℤ) - 67) : ℝ) ≤ s * h := by
      have e : -((2 ^ 53 - 1 : ℤ) * 2 ^ ((j : ℤ) - 67) : ℝ) = -h + u * h := by
        rw [uh, hj]; push_cast; ring
      rw [e]; exact x_lo
    refine lt_of_lt_of_le ?_ (le_rn_of_le M f le)
    have e : -((2 ^ 53 - 1 : ℤ) * 2 ^ ((j : ℤ) - 67) : ℝ) = -h + 2 ^ ((j : ℤ) - 67) := by
      rw [hj]; push_cast; ring
    rw [e]; linarith [zp ((j : ℤ) - 67)]
  · set g : ℝ := 2 ^ ((j : ℤ) - 66) with hg
    have g0 : 0 < g := zp _
    have hM : h = ((k * 2 ^ (52 - j) : ℕ) : ℝ) * g := by
      have e : (2 : ℝ) ^ (52 - j) * g = 1 / 2 ^ 14 := by
        rw [hg, ← zpow_natCast, ← zpow_add₀ two_ne_zero, show ((52 - j : ℕ) : ℤ) + ((j : ℤ) - 66) = -14 by omega]
        norm_num [zpow_neg]
      rw [hh]; push_cast
      rw [mul_assoc, e]; ring
    have Mhi : k * 2 ^ (52 - j) < 2 ^ 53 := by
      have := mul_lt_mul_of_pos_right jhi (pow_pos (by norm_num : 0 < 2) (52 - j))
      rwa [← pow_add, show j + 1 + (52 - j) = 53 by omega] at this
    have M0 : 1 ≤ k * 2 ^ (52 - j) := Nat.mul_pos k0 (pow_pos (by norm_num : 0 < 2) _)
    obtain ⟨n, hn⟩ : ∃ n : ℕ, n = k * 2 ^ (52 - j) := ⟨_, rfl⟩
    rw [← hn] at hM Mhi M0
    have f : IsFloat64Unbounded (-h + g) := by
      refine ⟨-((n : ℤ) - 1), (j : ℤ) - 66, ?_, by omega, ?_⟩
      · have h1 : (n : ℤ) < 2 ^ 53 := by exact_mod_cast Mhi
        have h2 : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast M0
        rw [abs_neg, abs_of_nonneg (by omega)]; omega
      · rw [← hg]
        conv_lhs => rw [hM]
        push_cast; ring
    have uh : g < 2 * (u * h) := by
      have h1 : (2 : ℝ) ^ j < k := by exact_mod_cast notpow
      have e : g = 2 * (u * ((2 : ℝ) ^ j / 2 ^ 14)) := by
        rw [hg, u_eq, show (j : ℤ) - 66 = j + -66 by ring, zpow_add₀ two_ne_zero, zpow_natCast]
        norm_num [zpow_neg]; ring
      rw [e, hh]
      exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (div_lt_div_of_pos_right h1 (by positivity)) hu0) two_pos
    by_contra c
    have c' := le_of_not_gt c
    rcases le_or_gt (-h + g) (s * h) with ge | lt
    · have := le_rn_of_le M f ge
      linarith
    · have near := M.rn_nearest (s * h) _ f
      have uh0 : 0 ≤ u * h := mul_nonneg hu0.le h0.le
      have l : u * h ≤ |M.rn (s * h) - s * h| := by
        rw [abs_sub_comm]
        refine le_trans ?_ (le_abs_self _)
        linarith
      rw [abs_of_pos (sub_pos.2 lt)] at near
      linarith

/-! ### `v` and `y` -/

private lemma arg_bounds (M : ArithModel) {s x y : Float64Val} (sf : s.IsFin) (xf : x.IsFin) (yf : y.IsFin)
    (s1 : |s.val| ≤ 1) (xb : |x.val| ≤ 10 ^ 15) (yb : |y.val| ≤ 10 ^ 15) (xy : x.val ≤ y.val)
    (quiet : arg_event M s x y = false) :
    let v0 := s.val * ((y.val - x.val) / 2) + (x.val + y.val) / 2
    (arg M s x y).IsFin ∧
      |(arg M s x y).val - v0| ≤ 1001 / 1000 * u * ((y.val - x.val) * |s.val| + |x.val + y.val| / 2 + |v0|) ∧
      |(arg M s x y).val - v0| ≤ 10 ^ 2 * u * (|x.val| + |y.val|) := by
  intro v0
  have hu0 := u_pos
  have hu := u_small
  unfold arg_event at quiet
  rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff] at quiet
  obtain ⟨⟨q1, q2⟩, q3⟩ := quiet
  have d_abs : |y.val - x.val| = y.val - x.val := abs_of_nonneg (sub_nonneg.2 xy)
  have d_b : |y.val - x.val| ≤ 2 * 10 ^ 15 := (abs_sub _ _).trans (by linarith)
  have e_b : |y.val + x.val| ≤ 2 * 10 ^ 15 := (abs_add_le _ _).trans (by linarith)
  obtain ⟨df, de, -⟩ := dif_err M yf xf (d_b.trans (by norm_num))
  obtain ⟨ef, ee, -⟩ := sum_err M yf xf (e_b.trans (by norm_num))
  set d := M.sub_rn y x with hd
  set e := M.add_rn y x with he
  have d2 : |d.val| ≤ 2 * |y.val - x.val| := abs_le_of_err de (by linarith)
  have e2 : |e.val| ≤ 2 * |y.val + x.val| := abs_le_of_err ee (by linarith)
  obtain ⟨hf, hv⟩ := half_quiet M df (d2.trans (le_trans (mul_le_mul_of_nonneg_left d_b zero_le_two) (by norm_num))) q1
  obtain ⟨mf, mv⟩ := half_quiet M ef (e2.trans (le_trans (mul_le_mul_of_nonneg_left e_b zero_le_two) (by norm_num))) q2
  change (half M x y).IsFin at hf
  change (half M x y).val = d.val / 2 at hv
  change (mean M x y).IsFin at mf
  change (mean M x y).val = e.val / 2 at mv
  set h := half M x y with hh
  set m := mean M x y with hm
  set H := (y.val - x.val) / 2 with hH
  set S := (x.val + y.val) / 2 with hS
  have H0 : 0 ≤ H := by rw [hH]; linarith
  have h_err : |h.val - H| ≤ u * H := by
    rw [hv, hH, show d.val / 2 - (y.val - x.val) / 2 = (d.val - (y.val - x.val)) / 2 by ring, abs_div, abs_two]
    rw [d_abs] at de; linarith
  have m_err : |m.val - S| ≤ u * |S| := by
    rw [mv, hS, show e.val / 2 - (x.val + y.val) / 2 = (e.val - (y.val + x.val)) / 2 by ring, abs_div, abs_two,
      show |(x.val + y.val) / 2| = |y.val + x.val| / 2 by rw [abs_div, abs_two, add_comm]]
    linarith
  have H_b : H ≤ 10 ^ 15 := by
    rw [hH]; have := le_abs_self (y.val - x.val); linarith
  have h_abs : |h.val| ≤ (1 + u) * H := by
    have := abs_sub_abs_le_abs_sub h.val H
    rw [abs_of_nonneg H0] at this
    linarith
  have sh : |s.val * h.val| ≤ |s.val| * ((1 + u) * H) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left h_abs (abs_nonneg _)
  have sh_b : |s.val * h.val| ≤ 2 * 10 ^ 15 := by
    refine sh.trans ?_
    have := mul_le_mul s1 (mul_le_mul (show 1 + u ≤ 2 by linarith) H_b H0 zero_le_two)
      (mul_nonneg (by linarith) H0) zero_le_one
    linarith
  obtain ⟨pf, pe, -⟩ := qmul M sf hf sh_b (by norm_num) q3
  set p := M.mul_rn s h with hp
  have p_b : |p.val| ≤ 4 * 10 ^ 15 := (abs_le_of_err pe (by linarith)).trans (by linarith)
  have S_b : |S| ≤ 10 ^ 15 := by
    rw [hS, abs_div, abs_two]; have := abs_add_le x.val y.val; linarith
  have m_b : |m.val| ≤ 2 * 10 ^ 15 := (abs_le_of_err m_err (by linarith)).trans (by linarith)
  obtain ⟨vf, ve, -⟩ := sum_err M pf mf ((abs_add_le _ _).trans (le_trans (add_le_add p_b m_b) (by norm_num)))
  set v := M.add_rn p m with hv'
  have av : arg M s x y = v := rfl
  rw [av]
  have sH : 0 ≤ |s.val| * H := mul_nonneg (abs_nonneg _) H0
  have S0 : 0 ≤ |S| := abs_nonneg _
  -- the sum before the last rounding
  have E1 : |p.val + m.val - v0| ≤ u * (|s.val| * H * (2 + u) + |S|) := by
    have e3 : p.val + m.val - v0 = (p.val - s.val * h.val) + s.val * (h.val - H) + (m.val - S) := by
      change _ = _
      simp only [v0, hH, hS]; ring
    rw [e3]
    have t1 : |p.val - s.val * h.val| ≤ u * (|s.val| * ((1 + u) * H)) :=
      pe.trans (mul_le_mul_of_nonneg_left sh hu0.le)
    have t2 : |s.val * (h.val - H)| ≤ |s.val| * (u * H) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left h_err (abs_nonneg _)
    have := abs_add_le (p.val - s.val * h.val + s.val * (h.val - H)) (m.val - S)
    have := abs_add_le (p.val - s.val * h.val) (s.val * (h.val - H))
    have e4 : u * (|s.val| * ((1 + u) * H)) + |s.val| * (u * H) + u * |S| =
        u * (|s.val| * H * (2 + u) + |S|) := by ring
    linarith
  have E2 : |v.val - v0| ≤ u * |v0| + (1 + u) * (u * (|s.val| * H * (2 + u) + |S|)) := by
    have h1 : |p.val + m.val| ≤ |v0| + u * (|s.val| * H * (2 + u) + |S|) := by
      have := abs_sub_abs_le_abs_sub (p.val + m.val) v0
      linarith
    have h2 := abs_sub_le v.val (p.val + m.val) v0
    have h3 := mul_le_mul_of_nonneg_left h1 hu0.le
    have e5 : u * (|v0| + u * (|s.val| * H * (2 + u) + |S|)) + u * (|s.val| * H * (2 + u) + |S|) =
        u * |v0| + (1 + u) * (u * (|s.val| * H * (2 + u) + |S|)) := by ring
    linarith
  have E3 : |v.val - v0| ≤ 1001 / 1000 * u * ((y.val - x.val) * |s.val| + |x.val + y.val| / 2 + |v0|) := by
    refine E2.trans ?_
    have eH : (y.val - x.val) * |s.val| = |s.val| * H * 2 := by rw [hH]; ring
    have eS : |x.val + y.val| / 2 = |S| := by rw [hS, abs_div, abs_two]
    rw [eH, eS]
    have c1 : (1 + u) * (2 + u) ≤ 2002 / 1000 := by unfold u; norm_num
    have c2 : 1 + u ≤ 1001 / 1000 := by linarith
    have h1 := mul_le_mul_of_nonneg_right c1 (mul_nonneg hu0.le sH)
    have h2 := mul_le_mul_of_nonneg_right c2 (mul_nonneg hu0.le S0)
    have h3 : 0 ≤ u * |v0| := mul_nonneg hu0.le (abs_nonneg _)
    have e6 : (1 + u) * (u * (|s.val| * H * (2 + u) + |S|)) =
        (1 + u) * (2 + u) * (u * (|s.val| * H)) + (1 + u) * (u * |S|) := by ring
    linarith
  refine ⟨vf, E3, E3.trans ?_⟩
  have xy0 : 0 ≤ |x.val| + |y.val| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have H1 : y.val - x.val ≤ |x.val| + |y.val| := by
    have := le_abs_self y.val; have := neg_le_abs x.val; linarith
  have S1 : |x.val + y.val| / 2 ≤ |x.val| + |y.val| := by
    have := abs_add_le x.val y.val; linarith
  have P : (y.val - x.val) * |s.val| ≤ |x.val| + |y.val| := by
    have := mul_le_mul H1 s1 (abs_nonneg _) xy0; linarith
  have V : |v0| ≤ 2 * (|x.val| + |y.val|) := by
    have h1 : |v0| ≤ |s.val * H| + |S| := abs_add_le _ _
    rw [abs_mul, abs_of_nonneg H0] at h1
    have h2 : |s.val| * H ≤ |x.val| + |y.val| := by
      have := mul_le_mul s1 (show H ≤ |x.val| + |y.val| by rw [hH]; linarith) H0 zero_le_one
      linarith
    have h3 : |S| ≤ |x.val| + |y.val| := by
      rw [hS, abs_div, abs_two]; exact S1
    linarith
  have total : (y.val - x.val) * |s.val| + |x.val + y.val| / 2 + |v0| ≤ 4 * (|x.val| + |y.val|) := by linarith
  have := mul_le_mul_of_nonneg_left total (show 0 ≤ 1001 / 1000 * u by linarith)
  have e7 : 1001 / 1000 * u * (4 * (|x.val| + |y.val|)) = 4004 / 1000 * (u * (|x.val| + |y.val|)) := by ring
  have uxy := mul_nonneg hu0.le xy0
  linarith

private lemma dyadic (k : ℕ) (kb : k ≤ 2 ^ 14) (e : ℤ) (he : -1074 ≤ e) : IsFloat64Unbounded ((k : ℝ) * 2 ^ e) := by
  refine ⟨k, e, ?_, he, by simp⟩
  have : (k : ℤ) ≤ 2 ^ 14 := by exact_mod_cast kb
  rw [abs_of_nonneg (Int.natCast_nonneg k)]
  exact this.trans (by norm_num)

private lemma y_bounds (M : ArithModel) {s u0 u1 : Float64Val} (sf : s.IsFin) (f0 : u0.IsFin) (f1 : u1.IsFin)
    (s1 : |s.val| ≤ 1) {k0 k1 : ℕ} (lt : k0 < k1) (kb : k1 ≤ 2 ^ 13) (e0 : u0.val = k0 / 2 ^ 13)
    (e1 : u1.val = k1 / 2 ^ 13) (quiet : arg_event M s u0 u1 = false) :
    let y0 := s.val * ((u1.val - u0.val) / 2) + (u0.val + u1.val) / 2
    (arg M s u0 u1).IsFin ∧
      |(arg M s u0 u1).val - y0| ≤ 1001 / 1000 * u * ((u1.val - u0.val) * |s.val| / 2 + y0) ∧
      u0.val ≤ (arg M s u0 u1).val ∧ (arg M s u0 u1).val ≤ u1.val ∧
      (-1 < s.val → 0 < (arg M s u0 u1).val) := by
  intro y0
  have hu0 := u_pos
  have hu := u_small
  unfold arg_event at quiet
  rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff] at quiet
  obtain ⟨⟨q1, q2⟩, q3⟩ := quiet
  have m14 : (2 : ℝ) ^ (-13 : ℤ) = 1 / 2 ^ 13 := by norm_num [zpow_neg]
  have m15 : (2 : ℝ) ^ (-14 : ℤ) = 1 / 2 ^ 14 := by norm_num [zpow_neg]
  have dnat : u1.val - u0.val = ((k1 - k0 : ℕ) : ℝ) * 2 ^ (-13 : ℤ) := by
    rw [e0, e1, m14, Nat.cast_sub lt.le]; ring
  have enat : u1.val + u0.val = ((k1 + k0 : ℕ) : ℝ) * 2 ^ (-13 : ℤ) := by
    rw [e0, e1, m14]; push_cast; ring
  have du : IsFloat64Unbounded (u1.val - u0.val) := by
    rw [dnat]; exact dyadic _ (by omega) _ (by norm_num)
  have eu : IsFloat64Unbounded (u1.val + u0.val) := by
    rw [enat]; exact dyadic _ (by omega) _ (by norm_num)
  have k1r : (k1 : ℝ) ≤ 2 ^ 13 := by exact_mod_cast kb
  have k0r : (k0 : ℝ) < k1 := by exact_mod_cast lt
  have u0b : 0 ≤ u0.val := by rw [e0]; positivity
  have u01 : u0.val < u1.val := by rw [e0, e1]; exact div_lt_div_of_pos_right k0r (by positivity)
  have u1b : u1.val ≤ 1 := by rw [e1, div_le_one (by positivity)]; exact k1r
  have d_b : |u1.val - u0.val| ≤ 10 ^ 99 := by
    rw [abs_of_pos (sub_pos.2 u01)]; exact (show u1.val - u0.val ≤ 1 by linarith).trans (by norm_num)
  have e_b : |u1.val + u0.val| ≤ 10 ^ 99 := by
    rw [abs_of_nonneg (by linarith)]; exact (show u1.val + u0.val ≤ 2 by linarith).trans (by norm_num)
  obtain ⟨df, -, dv⟩ := dif_err M f1 f0 d_b
  obtain ⟨ef, -, ev⟩ := sum_err M f1 f0 e_b
  rw [rn_of_unbounded M du] at dv
  rw [rn_of_unbounded M eu] at ev
  obtain ⟨hf, hv⟩ := half_quiet M df (by rw [dv]; exact d_b) q1
  obtain ⟨mf, mv⟩ := half_quiet M ef (by rw [ev]; exact e_b) q2
  rw [dv] at hv
  rw [ev] at mv
  change (half M u0 u1).IsFin at hf
  change (half M u0 u1).val = (u1.val - u0.val) / 2 at hv
  change (mean M u0 u1).IsFin at mf
  change (mean M u0 u1).val = (u1.val + u0.val) / 2 at mv
  set h := half M u0 u1 with hh
  set m := mean M u0 u1 with hm
  have H0 : 0 < h.val := by rw [hv]; linarith
  have sh : |s.val * h.val| ≤ h.val := by
    rw [abs_mul, abs_of_pos H0]; exact mul_le_of_le_one_left H0.le s1
  have h1 : h.val ≤ 1 := by rw [hv]; linarith
  obtain ⟨pf, pe, pv⟩ := qmul M sf hf (sh.trans h1) (by norm_num) q3
  set p := M.mul_rn s h with hp
  have p_hi : p.val ≤ h.val := by
    rw [pv]; exact rn_le_of_le M (isFloat64Unbounded_val hf) ((le_abs_self _).trans sh)
  have p_lo : -h.val ≤ p.val := by
    rw [pv]; exact le_rn_of_le M (isFloat64Unbounded_neg (isFloat64Unbounded_val hf)) (abs_le.1 sh).1
  have mh : m.val - h.val = u0.val := by rw [mv, hv]; ring
  have mh' : m.val + h.val = u1.val := by rw [mv, hv]; ring
  have sum_lo : u0.val ≤ p.val + m.val := by linarith
  have sum_hi : p.val + m.val ≤ u1.val := by linarith
  obtain ⟨vf, ve, vv⟩ := sum_err M pf mf (by
    rw [abs_of_nonneg (u0b.trans sum_lo)]; exact (sum_hi.trans u1b).trans (by norm_num))
  set v := M.add_rn p m with hv'
  have av : arg M s u0 u1 = v := rfl
  rw [av]
  have vlo : u0.val ≤ v.val := by rw [vv]; exact le_rn_of_le M (isFloat64Unbounded_val f0) sum_lo
  have vhi : v.val ≤ u1.val := by rw [vv]; exact rn_le_of_le M (isFloat64Unbounded_val f1) sum_hi
  have ey : y0 = s.val * h.val + m.val := by simp only [y0]; rw [hv, mv]; ring
  have y00 : 0 ≤ y0 := by
    rw [ey]; have := (abs_le.1 sh).1; linarith
  refine ⟨vf, ?_, vlo, vhi, fun sm => ?_⟩
  · have t1 : |p.val + m.val - y0| ≤ u * (|s.val| * h.val) := by
      rw [ey, show p.val + m.val - (s.val * h.val + m.val) = p.val - s.val * h.val by ring]
      rw [abs_mul, abs_of_pos H0] at pe
      exact pe
    have t2 : |p.val + m.val| ≤ y0 + u * (|s.val| * h.val) := by
      have h2 := abs_sub_abs_le_abs_sub (p.val + m.val) y0
      rw [abs_of_nonneg y00] at h2
      linarith
    have t3 := abs_sub_le v.val (p.val + m.val) y0
    have t4 := mul_le_mul_of_nonneg_left t2 hu0.le
    have e3 : (u1.val - u0.val) * |s.val| / 2 = |s.val| * h.val := by rw [hv]; ring
    rw [e3]
    have sH : 0 ≤ u * (|s.val| * h.val) := mul_nonneg hu0.le (mul_nonneg (abs_nonneg _) H0.le)
    have uy : 0 ≤ u * y0 := mul_nonneg hu0.le y00
    have t5 : u * (u * (|s.val| * h.val)) ≤ (u * (|s.val| * h.val)) / 1000 := by
      have := mul_le_mul_of_nonneg_right (show u ≤ 1 / 1000 by linarith) sH; linarith
    have e4 : u * (y0 + u * (|s.val| * h.val)) = u * y0 + u * (u * (|s.val| * h.val)) := by ring
    have e5 : 1001 / 1000 * u * (|s.val| * h.val + y0) =
        1001 / 1000 * (u * (|s.val| * h.val)) + 1001 / 1000 * (u * y0) := by ring
    linarith
  · rcases Nat.eq_zero_or_pos k0 with z | pos
    swap
    · have : 0 < u0.val := by rw [e0]; exact div_pos (by exact_mod_cast pos) (by positivity)
      linarith
    have u00 : u0.val = 0 := by rw [e0, z]; simp
    have mhh : m.val = h.val := by linarith
    have hk : h.val = k1 / 2 ^ 14 := by rw [hv, u00, e1]; ring
    have above := above_neg M (isFloat64Unbounded_val sf) sm (by omega : 0 < k1) kb hk
    rw [← pv] at above
    have pos : 0 < p.val + m.val := by linarith
    obtain ⟨n1, en1⟩ := exists_int_mul_etaMin (isFloat64Unbounded_val pf)
    obtain ⟨n2, en2⟩ := exists_int_mul_etaMin (isFloat64Unbounded_val mf)
    have eta : etaMin ≤ p.val + m.val := by
      have e3 : p.val + m.val = ((n1 + n2 : ℤ) : ℝ) * etaMin := by
        rw [en1, en2]; push_cast; ring
      have n0 : 0 < n1 + n2 := by
        rw [e3] at pos
        exact_mod_cast (pos_iff_pos_of_mul_pos pos).2 etaMin_pos
      rw [e3]
      exact le_mul_of_one_le_left etaMin_nonneg (by exact_mod_cast n0)
    have etau : IsFloat64Unbounded etaMin := by
      rw [etaMin_eq]; exact isFloat64Unbounded_zpow (by norm_num)
    rw [vv]
    exact lt_of_lt_of_le etaMin_pos (le_rn_of_le M etau eta)

/-! ### One curve -/

/-- `v * 0 + a` is `a`. -/
private lemma const_spec (M : ArithModel) {v : Float64Val} (vf : v.IsFin) (a : Float64Val) (af : a.IsFin)
    (ab : |a.val| ≤ 10 ^ 99) : (constR M v a).IsFin ∧ (constR M v a).val = a.val := by
  have zf : float64Zero.IsFin := trivial
  obtain ⟨mf, mv⟩ := fmul M vf zf (by
    rw [val_float64Zero, mul_zero, abs_zero]; exact (zp _).le)
  rw [val_float64Zero, mul_zero, rn_zero] at mv
  obtain ⟨sf, -, sv⟩ := sum_err M mf af (by rw [mv, zero_add]; exact ab)
  refine ⟨sf, ?_⟩
  change (M.add_rn (M.mul_rn v float64Zero) a).val = a.val
  rw [sv, mv, zero_add, rn_of_unbounded M (isFloat64Unbounded_val af)]

private lemma circle_bounds (M : ArithModel) {v c : Float64Val} (vf : v.IsFin) (cf : c.IsFin)
    (vb : |v.val| ≤ 10 ^ 16) (c0 : 0 ≤ c.val) (cb : c.val ≤ 10 ^ 15) (clo : (2 : ℝ) ^ (-400 : ℤ) ≤ c.val)
    (vc : |v.val| ≤ 8703 / 10000 * c.val) (qq1 : Monitor.small (c.val * c.val) (M.mul_rn c c) = false)
    (qq2 : Monitor.small (v.val * v.val) (M.mul_rn v v) = false) :
    let l := M.sqrt_rn (M.sub_rn (constR M v (M.mul_rn c c)) (M.mul_rn v v))
    let L := Real.sqrt (c.val ^ 2 - v.val ^ 2)
    l.IsFin ∧ |L| ≤ 10 ^ 32 ∧ |l.val - L| ≤ 20 * u * |L| ∧ |l.val - L| ≤ 1001 / 1000 * u * (c.val ^ 2 / L + L) := by
  intro l L
  have hu0 := u_pos
  have hu := u_small
  have ca : |c.val| ≤ 10 ^ 15 := by rw [abs_of_nonneg c0]; exact cb
  have qq : Monitor.small (c.val * c.val) (M.mul_rn c c) = false ∧
      Monitor.small (v.val * v.val) (M.mul_rn v v) = false := ⟨qq1, qq2⟩
  have ccb : |c.val * c.val| ≤ 10 ^ 30 := by
    rw [abs_mul]; exact (mul_le_mul ca ca (abs_nonneg _) (by positivity)).trans (by norm_num)
  have vvb : |v.val * v.val| ≤ 10 ^ 32 := by
    rw [abs_mul]; exact (mul_le_mul vb vb (abs_nonneg _) (by positivity)).trans (by norm_num)
  obtain ⟨Af, Ae, -⟩ := qmul M cf cf ccb (by norm_num) qq.1
  obtain ⟨Bf, Be, -⟩ := qmul M vf vf vvb (by norm_num) qq.2
  set A := M.mul_rn c c with hA
  set B := M.mul_rn v v with hB
  obtain ⟨kf, ke⟩ := const_spec M vf A Af ((abs_le_of_err Ae (by linarith)).trans
    (le_trans (mul_le_mul_of_nonneg_left ccb zero_le_two) (by norm_num)))
  set C := c.val ^ 2 with hC
  set N := v.val ^ 2 with hN
  have c0' : 0 < c.val := lt_of_lt_of_le (zp _) clo
  have C0 : 0 < C := pow_pos c0' 2
  have N0 : 0 ≤ N := sq_nonneg _
  have NC : N ≤ 7575 / 10000 * C := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) vc 2
    rw [sq_abs] at h1
    have e : (8703 / 10000 * c.val) ^ 2 = (8703 / 10000) ^ 2 * C := by rw [hC]; ring
    have h2 : (8703 / 10000 : ℝ) ^ 2 ≤ 7575 / 10000 := by norm_num
    have h3 := mul_le_mul_of_nonneg_right h2 C0.le
    linarith
  rw [← sq, ← hC, abs_of_pos C0] at Ae
  rw [← sq, ← hN, abs_of_nonneg N0] at Be
  have Ae' := abs_le.1 Ae
  have Be' := abs_le.1 Be
  have uC : u * C ≤ C / 10 ^ 12 := by
    have := mul_le_mul_of_nonneg_right (show u ≤ 1 / 10 ^ 12 by linarith) C0.le; linarith
  have uN : u * N ≤ u * C := mul_le_mul_of_nonneg_left (by linarith) hu0.le
  have uC0 : 0 ≤ u * C := mul_nonneg hu0.le C0.le
  have uN0 : 0 ≤ u * N := mul_nonneg hu0.le N0
  have AB0 : |A.val - B.val - (C - N)| ≤ u * C + u * N := by
    rw [abs_le]; constructor <;> linarith
  have AB : |A.val - B.val - (C - N)| ≤ 2 * (u * C) := AB0.trans (by linarith)
  have ABab : |A.val - B.val| ≤ C - N + 2 * (u * C) := by
    have := abs_le.1 AB
    rw [abs_le]; constructor <;> linarith
  have kB : |(constR M v A).val - B.val| ≤ 10 ^ 99 := by
    rw [ke]
    refine ABab.trans ?_
    have : C ≤ 10 ^ 30 := by
      rw [hC, sq]; exact (le_abs_self _).trans ccb
    exact (show C - N + 2 * (u * C) ≤ 10 ^ 31 by linarith).trans (by norm_num)
  obtain ⟨Df, De, -⟩ := dif_err M kf Bf kB
  rw [ke] at De
  set D := M.sub_rn (constR M v A) B with hD
  have D_near : |D.val - (C - N)| ≤ 2001 / 1000 * (u * C) := by
    have h1 := abs_sub_le D.val (A.val - B.val) (C - N)
    have h2 := De.trans (mul_le_mul_of_nonneg_left ABab hu0.le)
    have h3 : u * (C - N + 2 * (u * C)) = u * C - u * N + 2 * u * (u * C) := by ring
    have h4 : 2 * u * (u * C) ≤ (u * C) / 1000 := by
      have := mul_le_mul_of_nonneg_right (show 2 * u ≤ 1 / 1000 by linarith) uC0; linarith
    linarith
  set L2 := C - N with hL2
  have L2lo : 2425 / 10000 * C ≤ L2 := by rw [hL2]; linarith
  have L20 : 0 < L2 := lt_of_lt_of_le (mul_pos (by norm_num) C0) L2lo
  have D_near' : |D.val - L2| ≤ 10 * (u * L2) := by
    refine D_near.trans ?_
    have h1 : u * C ≤ 4124 / 1000 * (u * L2) := by
      have := mul_le_mul_of_nonneg_left (show C ≤ 4124 / 1000 * L2 by linarith) hu0.le; linarith
    have h2 : 0 ≤ u * L2 := mul_nonneg hu0.le L20.le
    linarith
  have D0 : 0 ≤ D.val := by
    have := (abs_le.1 D_near').1
    have h1 : 10 * (u * L2) ≤ L2 / 2 := by
      have := mul_le_mul_of_nonneg_right (show 10 * u ≤ 1 / 2 by linarith) L20.le; linarith
    linarith
  set R := Real.sqrt L2 with hR
  have R0 : 0 < R := Real.sqrt_pos.2 L20
  have R2 : R ^ 2 = L2 := Real.sq_sqrt L20.le
  set Q := Real.sqrt D.val with hQ
  have Q0 : 0 ≤ Q := Real.sqrt_nonneg _
  have Q2 : Q ^ 2 = D.val := Real.sq_sqrt D0
  have Qlo : (1 - 10 * u) * R ≤ Q := by
    refine Real.le_sqrt_of_sq_le ?_
    have h1 := (abs_le.1 D_near').1
    have e : ((1 - 10 * u) * R) ^ 2 = R ^ 2 - 20 * (u * R ^ 2) + 100 * u * (u * R ^ 2) := by ring
    rw [e, R2]
    have h2 : 100 * u * (u * L2) ≤ u * L2 := by
      have := mul_le_mul_of_nonneg_right (show 100 * u ≤ 1 by linarith) (mul_nonneg hu0.le L20.le); linarith
    have h3 : 0 ≤ u * L2 := mul_nonneg hu0.le L20.le
    linarith
  have uR : u * R ≤ R / 10 ^ 12 := by
    have := mul_le_mul_of_nonneg_right (show u ≤ 1 / 10 ^ 12 by linarith) R0.le; linarith
  have Qhi : Q ≤ (1 + 6 * u) * R := by
    rw [hQ, Real.sqrt_le_left (mul_nonneg (by linarith) R0.le)]
    have h1 := (abs_le.1 D_near').2
    have e : ((1 + 6 * u) * R) ^ 2 = R ^ 2 + 12 * (u * R ^ 2) + 36 * u * (u * R ^ 2) := by ring
    rw [e, R2]
    have h2 : 0 ≤ 36 * u * (u * L2) := mul_nonneg (by linarith) (mul_nonneg hu0.le L20.le)
    have h3 : 0 ≤ u * L2 := mul_nonneg hu0.le L20.le
    linarith
  have QR : |Q - R| ≤ 10006 / 10000 * (u * C / R) := by
    have e : (Q - R) * (Q + R) = D.val - L2 := by rw [← Q2, ← R2]; ring
    have h1 : |Q - R| * (Q + R) ≤ 2001 / 1000 * (u * C) := by
      have h2 : |Q - R| * (Q + R) = |D.val - L2| := by
        rw [← e, abs_mul, abs_of_nonneg (show 0 ≤ Q + R by linarith)]
      rw [h2]; exact D_near
    have h3 : (2 - 10 * u) * R ≤ Q + R := by linarith
    have h4 := (mul_le_mul_of_nonneg_left h3 (abs_nonneg (Q - R))).trans h1
    have h5 : 2001 / 1000 ≤ 10006 / 10000 * (2 - 10 * u) := by linarith
    have h6 := mul_le_mul_of_nonneg_left h5 (mul_nonneg (abs_nonneg (Q - R)) R0.le)
    rw [mul_div_assoc', le_div_iff₀ R0]
    have h7 : 0 ≤ |Q - R| * R := mul_nonneg (abs_nonneg _) R0.le
    have e1 : |Q - R| * R * (10006 / 10000 * (2 - 10 * u)) =
        10006 / 10000 * (|Q - R| * ((2 - 10 * u) * R)) := by ring
    linarith
  have s_big : Q ≤ 2 ^ (1000 : ℤ) := by
    refine Qhi.trans (big100' ?_)
    have h1 : R ≤ 10 ^ 16 := by
      rw [hR, Real.sqrt_le_left (by positivity)]
      have : C ≤ 10 ^ 30 := by
        rw [hC, sq]; exact (le_abs_self _).trans ccb
      exact (show L2 ≤ 10 ^ 30 by linarith).trans (by norm_num)
    have := mul_le_mul (show 1 + 6 * u ≤ 2 by linarith) h1 R0.le zero_le_two
    exact this.trans (by norm_num)
  obtain ⟨lf, lv⟩ := fsqrt M Df D0 s_big
  have Rbig : (2 : ℝ) ^ (-500 : ℤ) ≤ R := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq, ← zpow_add₀ two_ne_zero]
    have h1 : (2 : ℝ) ^ (-800 : ℤ) ≤ C := by
      have := pow_le_pow_left₀ (zp _).le clo 2
      rwa [sq, ← zpow_add₀ two_ne_zero] at this
    have h2 : (2 : ℝ) ^ (-500 + -500 : ℤ) ≤ 2425 / 10000 * 2 ^ (-800 : ℤ) := by
      rw [show (-500 + -500 : ℤ) = -200 + -800 by norm_num, zpow_add₀ two_ne_zero (-200 : ℤ)]
      refine mul_le_mul_of_nonneg_right ?_ (zp _).le
      exact (zz (show (-200 : ℤ) ≤ -3 by norm_num)).trans (by norm_num [zpow_neg])
    exact h2.trans ((mul_le_mul_of_nonneg_left h1 (by norm_num)).trans L2lo)
  have Qn : (2 : ℝ) ^ (-1022 : ℤ) ≤ Q := by
    have h1 : (2 : ℝ) ^ (-500 : ℤ) * (1 / 2) ≤ R * (1 - 10 * u) :=
      mul_le_mul Rbig (by linarith) (by norm_num) R0.le
    have h2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-500 : ℤ) * (1 / 2) := by
      rw [show (1 / 2 : ℝ) = 2 ^ (-1 : ℤ) by norm_num [zpow_neg], ← zpow_add₀ two_ne_zero]
      exact zz (by norm_num)
    exact h2.trans (h1.trans (le_trans (le_of_eq (mul_comm _ _)) Qlo))
  have l_err : |(M.sqrt_rn D).val - Q| ≤ u * Q := by
    rw [lv, ← hQ]
    have := rn_rel_err M (x := Q) (Or.inr (by rwa [abs_of_nonneg Q0]))
    rwa [abs_of_nonneg Q0] at this
  have total : |(M.sqrt_rn D).val - R| ≤ 1001 / 1000 * u * (C / R + R) := by
    have h1 := abs_sub_le (M.sqrt_rn D).val Q R
    have h2 := mul_le_mul_of_nonneg_left Qhi hu0.le
    have h3 : u * ((1 + 6 * u) * R) = u * R + 6 * u * (u * R) := by ring
    have h4 : 6 * u * (u * R) ≤ (u * R) / 1000 := by
      have := mul_le_mul_of_nonneg_right (show 6 * u ≤ 1 / 1000 by linarith) (mul_nonneg hu0.le R0.le); linarith
    have h5 : 0 ≤ u * C / R := div_nonneg uC0 R0.le
    have e : 1001 / 1000 * u * (C / R + R) = 1001 / 1000 * (u * C / R) + 1001 / 1000 * (u * R) := by ring
    linarith
  have CR : C / R ≤ 4124 / 1000 * R := by
    rw [div_le_iff₀ R0]
    have e : 4124 / 1000 * R * R = 4124 / 1000 * L2 := by rw [← R2]; ring
    linarith
  have Lval : L = R := rfl
  change (M.sqrt_rn D).IsFin ∧ |L| ≤ 10 ^ 32 ∧ |(M.sqrt_rn D).val - L| ≤ 20 * u * |L| ∧
    |(M.sqrt_rn D).val - L| ≤ 1001 / 1000 * u * (C / L + L)
  rw [Lval]
  refine ⟨lf, ?_, ?_, total⟩
  · rw [abs_of_nonneg R0.le, hR, Real.sqrt_le_left (by positivity)]
    have : C ≤ 10 ^ 30 := by
      rw [hC, sq]; exact (le_abs_self _).trans ccb
    exact (show L2 ≤ 10 ^ 30 by linarith).trans (by norm_num)
  · rw [abs_of_nonneg R0.le]
    refine total.trans ?_
    have h1 : C / R + R ≤ 5124 / 1000 * R := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1001 / 1000 * u by linarith)
    have h3 : 0 ≤ u * R := mul_nonneg hu0.le R0.le
    have e : 1001 / 1000 * u * (5124 / 1000 * R) = 1001 / 1000 * (5124 / 1000) * (u * R) := by ring
    linarith

private lemma trig_bounds (M : ArithModel) {c : Float64Val} (cf : c.IsFin) (c0 : 0 ≤ c.val) (cb : c.val ≤ 10 ^ 15)
    (t : Float64Val) (tf : t.IsFin) (T : ℝ) (te : |t.val - T| ≤ 51 / 10 * u * |T|) (Tlo : 69 / 100 ≤ T)
    (Tb : |T| ≤ 1) (q1 : Monitor.small (float64One.val / t.val) (M.div_rn float64One t) = false)
    (q2 : Monitor.small ((M.div_rn float64One t).val * c.val) (M.mul_rn (M.div_rn float64One t) c) = false) :
    (M.mul_rn (M.div_rn float64One t) c).IsFin ∧ |c.val / T| ≤ 10 ^ 32 ∧
      |(M.mul_rn (M.div_rn float64One t) c).val - c.val / T| ≤
        1001 / 1000 * (51 / 10 * u + 2 * u) * |c.val / T| ∧
      c.val / 2 ≤ (M.mul_rn (M.div_rn float64One t) c).val := by
  have hu0 := u_pos
  have hu := u_small
  have one : float64One.IsFin := trivial
  have T0 : 0 < T := by linarith
  rw [abs_of_pos T0] at te Tb
  have te' := abs_le.1 te
  have uT : 51 / 10 * u * T ≤ T / 10 ^ 12 := by
    have := mul_le_mul_of_nonneg_right (show 51 / 10 * u ≤ 1 / 10 ^ 12 by linarith) T0.le; linarith
  have t0 : 68 / 100 ≤ t.val := by linarith
  have tpos : 0 < t.val := by linarith
  have inv_b : |float64One.val / t.val| ≤ 2 := by
    rw [val_float64One, abs_of_pos (by positivity), div_le_iff₀ tpos]; linarith
  obtain ⟨Qf, Qv⟩ := fdiv M one tf tpos.ne' (inv_b.trans (big100' (by norm_num)))
  have Qe := quiet_rn M q1 Qf Qv
  set q := M.div_rn float64One t with hq
  rw [val_float64One] at Qe inv_b
  rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / t.val)] at Qe inv_b
  have Qe' := abs_le.1 Qe
  have q0 : 0 ≤ q.val := by
    have h1 : u * (1 / t.val) ≤ 1 / t.val := by
      have := mul_le_mul_of_nonneg_right (show u ≤ 1 by linarith) (show (0 : ℝ) ≤ 1 / t.val by positivity)
      linarith
    linarith
  have q4 : q.val ≤ 4 := by
    have h1 : u * (1 / t.val) ≤ 2 := by
      have := mul_le_mul (show u ≤ 1 by linarith) inv_b (by positivity) zero_le_one
      linarith
    linarith
  have qc : |q.val * c.val| ≤ 4 * 10 ^ 15 := by
    rw [abs_of_nonneg (mul_nonneg q0 c0)]
    exact mul_le_mul q4 cb c0 (by norm_num)
  obtain ⟨lf, le, -⟩ := qmul M Qf cf qc (by norm_num) q2
  have le' := abs_le.1 le
  rw [abs_of_nonneg (mul_nonneg q0 c0)] at le'
  set X := c.val / T with hX
  have X0 : 0 ≤ X := div_nonneg c0 T0.le
  have cX : c.val = X * T := by rw [hX, div_mul_cancel₀ _ T0.ne']
  -- the held quotient against `1 / T`
  have qX_lo : (1 - u) * (1 - 51 / 10 * u) * X ≤ q.val * c.val := by
    have h1 : (1 - u) / t.val ≤ q.val := by
      have e : (1 - u) / t.val = 1 / t.val - u * (1 / t.val) := by ring
      linarith
    have h2 : (1 - 51 / 10 * u) / T ≤ 1 / t.val := by
      rw [div_le_div_iff₀ T0 tpos]
      have h3 : t.val ≤ (1 + 51 / 10 * u) * T := by linarith
      have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1 - 51 / 10 * u by linarith)
      have h5 : (1 - 51 / 10 * u) * (1 + 51 / 10 * u) ≤ 1 := by
        have : (1 - 51 / 10 * u) * (1 + 51 / 10 * u) = 1 - (51 / 10) ^ 2 * u ^ 2 := by ring
        have := sq_nonneg u
        linarith
      have h6 := mul_le_mul_of_nonneg_right h5 T0.le
      linarith
    have h7 : (1 - u) * ((1 - 51 / 10 * u) / T) ≤ q.val := by
      have h8 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 - u by linarith)
      have e : (1 - u) * (1 / t.val) = (1 - u) / t.val := by ring
      linarith
    have h9 := mul_le_mul_of_nonneg_right h7 c0
    have e : (1 - u) * ((1 - 51 / 10 * u) / T) * c.val = (1 - u) * (1 - 51 / 10 * u) * X := by
      rw [hX]; ring
    linarith
  have qX_hi : q.val * c.val ≤ (1 + u) * (1 + 51001 / 10000 * u) * X := by
    have h1 : q.val ≤ (1 + u) / t.val := by
      have e : (1 + u) / t.val = 1 / t.val + u * (1 / t.val) := by ring
      linarith
    have h2 : 1 / t.val ≤ (1 + 51001 / 10000 * u) / T := by
      rw [div_le_div_iff₀ tpos T0]
      have h3 : (1 - 51 / 10 * u) * T ≤ t.val := by linarith
      have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1 + 51001 / 10000 * u by linarith)
      have h5 : 1 ≤ (1 + 51001 / 10000 * u) * (1 - 51 / 10 * u) := by
        have e : (1 + 51001 / 10000 * u) * (1 - 51 / 10 * u) =
            1 + 1 / 10000 * u - 51001 / 10000 * (51 / 10) * u * u := by ring
        have : 51001 / 10000 * (51 / 10) * u * u ≤ 1 / 10000 * u :=
          mul_le_mul_of_nonneg_right (by linarith) hu0.le
        linarith
      have h6 := mul_le_mul_of_nonneg_right h5 T0.le
      linarith
    have h7 : q.val ≤ (1 + u) * ((1 + 51001 / 10000 * u) / T) := by
      have h8 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 + u by linarith)
      have e : (1 + u) * (1 / t.val) = (1 + u) / t.val := by ring
      linarith
    have h9 := mul_le_mul_of_nonneg_right h7 c0
    have e : (1 + u) * ((1 + 51001 / 10000 * u) / T) * c.val = (1 + u) * (1 + 51001 / 10000 * u) * X := by
      rw [hX]; ring
    linarith
  have up : (M.mul_rn q c).val ≤ (1 + u) * ((1 + u) * (1 + 51001 / 10000 * u) * X) := by
    have h1 : (M.mul_rn q c).val ≤ (1 + u) * (q.val * c.val) := by linarith
    exact h1.trans (mul_le_mul_of_nonneg_left qX_hi (by linarith))
  have down : (1 - u) * ((1 - u) * (1 - 51 / 10 * u) * X) ≤ (M.mul_rn q c).val := by
    have h1 : (1 - u) * (q.val * c.val) ≤ (M.mul_rn q c).val := by linarith
    exact (mul_le_mul_of_nonneg_left qX_lo (by linarith)).trans h1
  have err : |(M.mul_rn q c).val - X| ≤ 1001 / 1000 * (51 / 10 * u + 2 * u) * X := by
    have U : (1 + u) * ((1 + u) * (1 + 51001 / 10000 * u)) ≤ 1 + 1001 / 1000 * (51 / 10 * u + 2 * u) := by
      unfold u; norm_num
    have D : 1 - 1001 / 1000 * (51 / 10 * u + 2 * u) ≤ (1 - u) * ((1 - u) * (1 - 51 / 10 * u)) := by
      have : (1 - u) * ((1 - u) * (1 - 51 / 10 * u)) =
          1 - 71 / 10 * u + 112 / 10 * u ^ 2 - 51 / 10 * u ^ 3 := by ring
      have h1 : u ^ 3 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
      have h2 := sq_nonneg u
      linarith
    have h1 := mul_le_mul_of_nonneg_right U X0
    have h2 := mul_le_mul_of_nonneg_right D X0
    rw [abs_le]; constructor <;> linarith
  have X_b : X ≤ 2 * 10 ^ 15 := by
    rw [hX, div_le_iff₀ T0]; linarith
  refine ⟨lf, ?_, ?_, ?_⟩
  · rw [abs_of_nonneg X0]; exact X_b.trans (by norm_num)
  · rw [abs_of_nonneg X0]; exact err
  · have h1 : c.val ≤ X := by
      rw [cX]; exact mul_le_of_le_one_right X0 Tb
    have h2 := (abs_le.1 err).1
    have h3 : 1001 / 1000 * (51 / 10 * u + 2 * u) * X ≤ X / 2 := by
      have := mul_le_mul_of_nonneg_right (show 1001 / 1000 * (51 / 10 * u + 2 * u) ≤ 1 / 2 by linarith) X0
      linarith
    linarith

private lemma curve_bounds (M : ArithModel) {v cs sn c : Float64Val} {K : ℕ} (vf : v.IsFin) (cf : c.IsFin)
    (vb : |v.val| ≤ 10 ^ 16) (c0 : 0 ≤ c.val) (cb : c.val ≤ 10 ^ 15)
    (kinds : (K = 0 ∨ K = 1 ∨ (K = 2 ∧ (2 : ℝ) ^ (-400 : ℤ) ≤ c.val ∧ |v.val| ≤ 8703 / 10000 * c.val)) ∨
      (K = 3 ∧ cs.IsFin ∧ |cs.val - Real.cos v.val| ≤ 51 / 10 * u * |Real.cos v.val| ∧ 69 / 100 ≤ Real.cos v.val) ∨
      (K = 4 ∧ sn.IsFin ∧ |sn.val - Real.sin v.val| ≤ 51 / 10 * u * |Real.sin v.val| ∧ 69 / 100 ≤ Real.sin v.val))
    (quiet : curve_event M v cs sn K c = false) :
    let l := curveR M v cs sn K c
    let L := curveE K c.val v.val
    l.IsFin ∧ |L| ≤ 10 ^ 32 ∧ |l.val - L| ≤ 20 * u * |L| ∧
      (K = 0 → l.val = c.val) ∧ (K = 1 → |l.val - L| ≤ u * |L|) ∧
      (K = 2 → |l.val - L| ≤ 1001 / 1000 * u * (c.val ^ 2 / L + L)) ∧
      ((K = 3 ∨ K = 4) → |l.val - L| ≤ 1001 / 1000 * (51 / 10 * u + 2 * u) * |L| ∧ c.val / 2 ≤ l.val) := by
  intro l L
  have hu0 := u_pos
  have hu := u_small
  have ca : |c.val| ≤ 10 ^ 15 := by rw [abs_of_nonneg c0]; exact cb
  rcases kinds with (k | k | ⟨k, clo, vc⟩) | ⟨k, csf, cse, cpos⟩ | ⟨k, snf, sne, spos⟩
  · obtain ⟨f, e⟩ := const_spec M vf c cf (ca.trans (by norm_num))
    have el : l = constR M v c := by simp [l, curveR, k]
    have eL : L = c.val := by simp [L, curveE, k]
    rw [el, eL]
    refine ⟨f, ca.trans (by norm_num), ?_, fun _ => e, fun h => by omega, fun h => by omega, fun h => by omega⟩
    rw [e, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) hu0.le) (abs_nonneg _)
  · have el : l = M.mul_rn v c := by simp [l, curveR, k]
    have eL : L = v.val * c.val := by simp [L, curveE, k]
    have qq : Monitor.small (v.val * c.val) (M.mul_rn v c) = false := by simpa [curve_event, k] using quiet
    have vcb : |v.val * c.val| ≤ 10 ^ 31 := by
      rw [abs_mul]
      exact (mul_le_mul vb ca (abs_nonneg _) (by positivity)).trans (by norm_num)
    obtain ⟨f, e, -⟩ := qmul M vf cf vcb (by norm_num) qq
    rw [el, eL]
    refine ⟨f, vcb.trans (by norm_num), e.trans ?_, fun h => by omega, fun _ => e, fun h => by omega,
      fun h => by omega⟩
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  · have el : l = M.sqrt_rn (M.sub_rn (constR M v (M.mul_rn c c)) (M.mul_rn v v)) := by simp [l, curveR, k]
    have eL : L = Real.sqrt (c.val ^ 2 - v.val ^ 2) := by simp [L, curveE, k]
    have qq : Monitor.small (c.val * c.val) (M.mul_rn c c) = false ∧
        Monitor.small (v.val * v.val) (M.mul_rn v v) = false := by
      simpa [curve_event, k, Bool.or_eq_false_iff] using quiet
    obtain ⟨h1, h2, h3, h4⟩ := circle_bounds M vf cf vb c0 cb clo vc qq.1 qq.2
    rw [el, eL]
    exact ⟨h1, h2, h3, fun h => by omega, fun h => by omega, fun _ => h4, fun h => by omega⟩
  · have el : l = M.mul_rn (M.div_rn float64One cs) c := by simp [l, curveR, k]
    have eL : L = c.val / Real.cos v.val := by simp [L, curveE, k]
    have qq : Monitor.small (float64One.val / cs.val) (M.div_rn float64One cs) = false ∧
        Monitor.small ((M.div_rn float64One cs).val * c.val) (M.mul_rn (M.div_rn float64One cs) c) = false := by
      simpa [curve_event, k, Bool.or_eq_false_iff] using quiet
    obtain ⟨f, b, e, pos⟩ := trig_bounds M cf c0 cb cs csf _ cse cpos (Real.abs_cos_le_one _) qq.1 qq.2
    rw [el, eL]
    refine ⟨f, b, e.trans ?_, fun h => by omega, fun h => by omega, fun h => by omega, fun _ => ⟨e, pos⟩⟩
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  · have el : l = M.mul_rn (M.div_rn float64One sn) c := by simp [l, curveR, k]
    have eL : L = c.val / Real.sin v.val := by simp [L, curveE, k]
    have qq : Monitor.small (float64One.val / sn.val) (M.div_rn float64One sn) = false ∧
        Monitor.small ((M.div_rn float64One sn).val * c.val) (M.mul_rn (M.div_rn float64One sn) c) = false := by
      simpa [curve_event, k, Bool.or_eq_false_iff] using quiet
    obtain ⟨f, b, e, pos⟩ := trig_bounds M cf c0 cb sn snf _ sne spos (Real.abs_sin_le_one _) qq.1 qq.2
    rw [el, eL]
    refine ⟨f, b, e.trans ?_, fun h => by omega, fun h => by omega, fun h => by omega, fun _ => ⟨e, pos⟩⟩
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

/-! ### The bound `2.05 u` for the angle -/

private lemma arg_close (M : ArithModel) {s x y : Float64Val} (sf : s.IsFin) (xf : x.IsFin) (yf : y.IsFin)
    (s1 : |s.val| ≤ 1) (x0 : 0 < x.val) (xy : x.val ≤ y.val) (y2 : y.val ≤ 2 * x.val)
    (narrow : y.val - x.val < 1 / 10) (yb : y.val ≤ 16 / 10) (quiet : arg_event M s x y = false) :
    |(arg M s x y).val - (s.val * ((y.val - x.val) / 2) + (x.val + y.val) / 2)| ≤ 205 / 100 * u := by
  have hu0 := u_pos
  have hu := u_small
  unfold arg_event at quiet
  rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff] at quiet
  obtain ⟨⟨q1, q2⟩, q3⟩ := quiet
  have y0 : 0 < y.val := x0.trans_le xy
  have small : ∀ z : ℝ, |z| ≤ 4 → |z| ≤ 10 ^ 99 := fun z h => h.trans (by norm_num)
  have d_b : |y.val - x.val| ≤ 4 := by rw [abs_of_nonneg (sub_nonneg.2 xy)]; linarith
  have e_b : |y.val + x.val| ≤ 4 := by rw [abs_of_nonneg (by linarith)]; linarith
  obtain ⟨df, -, dv⟩ := dif_err M yf xf (small _ d_b)
  obtain ⟨ef, -, ev⟩ := sum_err M yf xf (small _ e_b)
  rw [rn_of_unbounded M (sterbenz (isFloat64Unbounded_val xf) (isFloat64Unbounded_val yf) xy y2)] at dv
  obtain ⟨hf, hv⟩ := half_quiet M df (by rw [dv]; exact small _ d_b) q1
  have ee : |(M.add_rn y x).val - (y.val + x.val)| ≤ 2 * u := by
    have h := ulp_err M (x := y.val + x.val) 1 (by norm_num) (by
      rw [abs_of_nonneg (by linarith)]
      exact lt_of_lt_of_le (show y.val + x.val < 4 by linarith) (by norm_num))
    rw [ev]
    refine h.trans (le_of_eq ?_)
    rw [u_eq]; norm_num [zpow_neg]
  have e_abs : |(M.add_rn y x).val| ≤ 10 ^ 99 := by
    have h1 := abs_sub_abs_le_abs_sub (M.add_rn y x).val (y.val + x.val)
    exact (show |(M.add_rn y x).val| ≤ 5 by linarith).trans (by norm_num)
  obtain ⟨mf, mv⟩ := half_quiet M ef e_abs q2
  rw [dv] at hv
  change (half M x y).IsFin at hf
  change (half M x y).val = (y.val - x.val) / 2 at hv
  change (mean M x y).IsFin at mf
  change (mean M x y).val = (M.add_rn y x).val / 2 at mv
  set h := half M x y with hh
  set m := mean M x y with hm
  have H0 : 0 ≤ h.val := by rw [hv]; linarith
  have H1 : h.val ≤ 5 / 100 := by rw [hv]; linarith
  have sh : |s.val * h.val| ≤ h.val := by
    rw [abs_mul, abs_of_nonneg H0]; exact mul_le_of_le_one_left H0 s1
  obtain ⟨pf, pe, -⟩ := qmul M sf hf (sh.trans H1) (by norm_num) q3
  set p := M.mul_rn s h with hp
  have p_err : |p.val - s.val * h.val| ≤ 5 / 100 * u := by
    refine pe.trans ?_
    have := mul_le_mul_of_nonneg_left (sh.trans H1) hu0.le
    linarith
  have m_err : |m.val - (x.val + y.val) / 2| ≤ u := by
    rw [mv, show (M.add_rn y x).val / 2 - (x.val + y.val) / 2 = ((M.add_rn y x).val - (y.val + x.val)) / 2 by ring,
      abs_div, abs_two]
    linarith
  have P := abs_le.1 p_err
  have Q := abs_le.1 m_err
  have S := abs_le.1 sh
  have mid_lo : x.val ≤ s.val * h.val + (x.val + y.val) / 2 := by
    have := S.1; rw [hv] at this ⊢; linarith
  have mid_hi : s.val * h.val + (x.val + y.val) / 2 ≤ y.val := by
    have := S.2; rw [hv] at this ⊢; linarith
  have sum_b : |p.val + m.val| < 2 := by
    rw [abs_lt]; constructor <;> linarith
  obtain ⟨-, -, vv⟩ := sum_err M pf mf (sum_b.le.trans (by norm_num))
  have ve : |(M.add_rn p m).val - (p.val + m.val)| ≤ u := by
    have h := ulp_err M (x := p.val + m.val) 0 (by norm_num) (sum_b.trans_le (by norm_num))
    rw [vv]
    refine h.trans (le_of_eq ?_)
    rw [u_eq]; norm_num [zpow_neg]
  have av : arg M s x y = M.add_rn p m := rfl
  rw [av, ← hv]
  have V := abs_le.1 ve
  rw [abs_le]; constructor <;> linarith

/-- The error of `lo + (hi - lo) * y` as computed. -/
private lemma width_error {lo hi d q w y Lo Hi : ℝ} (y0' : 0 ≤ y) (y1' : y ≤ 1)
    (loe : |lo - Lo| ≤ 20 * u * |Lo|) (de : |d - (hi - lo)| ≤ u * |hi - lo|) (qe : |q - d * y| ≤ u * |d * y|)
    (we : |w - (lo + q)| ≤ u * |lo + q|) :
    |w - (Lo + (Hi - Lo) * y)| ≤ 1001 / 1000 * u * (2 * y * |Hi - Lo| + |Lo + (Hi - Lo) * y|) +
      1001 / 1000 * ((1 - y) * |lo - Lo| + y * |hi - Hi|) := by
  have hu0 := u_pos
  have hu := u_small
  set w0 := Lo + (Hi - Lo) * y with hw0
  set elo := |lo - Lo| with helo
  set ehi := |hi - Hi| with hehi
  set D := |Hi - Lo| with hD
  have y0 := y0'
  have y1 : 0 ≤ 1 - y := sub_nonneg.2 y1'
  have elo0 : 0 ≤ elo := abs_nonneg _
  have ehi0 : 0 ≤ ehi := abs_nonneg _
  have D0 : 0 ≤ D := abs_nonneg _
  set Δ := (1 - y) * elo + y * ehi with hΔ
  have Δ0 : 0 ≤ Δ := add_nonneg (mul_nonneg y1 elo0) (mul_nonneg y0 ehi0)
  set wt := lo + (hi - lo) * y with hwt
  have t1 : |wt - w0| ≤ Δ := by
    have e : wt - w0 = (1 - y) * (lo - Lo) + y * (hi - Hi) := by rw [hwt, hw0]; ring
    rw [e]
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg y1, abs_of_nonneg y0]
  have dd : |hi - lo| ≤ D + elo + ehi := by
    have e : hi - lo = (Hi - Lo) + (hi - Hi) - (lo - Lo) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    have := abs_add_le (Hi - Lo) (hi - Hi)
    linarith
  set B := y * (D + elo + ehi) with hB
  have B0 : 0 ≤ B := mul_nonneg y0 (by linarith)
  have t2 : |lo + q - wt| ≤ u * (2 + u) * B := by
    have e : lo + q - wt = (q - d * y) + (d - (hi - lo)) * y := by
      rw [hwt]; ring
    rw [e]
    have h1 : |d * y| ≤ (1 + u) * |hi - lo| * y := by
      rw [abs_mul, abs_of_nonneg y0]
      refine mul_le_mul_of_nonneg_right ?_ y0
      have := abs_sub_abs_le_abs_sub d (hi - lo)
      linarith
    have h2 := qe.trans (mul_le_mul_of_nonneg_left h1 hu0.le)
    have h3 : |(d - (hi - lo)) * y| ≤ u * |hi - lo| * y := by
      rw [abs_mul, abs_of_nonneg y0]; exact mul_le_mul_of_nonneg_right de y0
    have h4 := abs_add_le (q - d * y) ((d - (hi - lo)) * y)
    have h5 : u * (2 + u) * (|hi - lo| * y) ≤ u * (2 + u) * B := by
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hu0.le (by linarith))
      rw [hB, mul_comm y]
      exact mul_le_mul_of_nonneg_right dd y0
    have e2 : u * ((1 + u) * |hi - lo| * y) + u * |hi - lo| * y =
        u * (2 + u) * (|hi - lo| * y) := by ring
    linarith
  have t3 : |w - w0| ≤ (1 + u) * (u * (2 + u) * B) + u * (|w0| + Δ) + Δ := by
    have h1 := abs_sub_le w (lo + q) w0
    have h2 := abs_sub_le (lo + q) wt w0
    have h3 : |lo + q| ≤ |w0| + Δ + u * (2 + u) * B := by
      have h4 := abs_sub_abs_le_abs_sub (lo + q) w0
      linarith
    have h5 := we.trans (mul_le_mul_of_nonneg_left h3 hu0.le)
    have e : (1 + u) * (u * (2 + u) * B) = u * (2 + u) * B + u * (u * (2 + u) * B) := by ring
    have e' : u * (|w0| + Δ + u * (2 + u) * B) = u * (|w0| + Δ) + u * (u * (2 + u) * B) := by ring
    linarith
  -- the errors of the curves in `B` are of second order
  have yelo : y * elo ≤ 20 * u * (|w0| + y * D) := by
    have h1 : |Lo| ≤ |w0| + y * D := by
      have e : Lo = w0 - y * (Hi - Lo) := by rw [hw0]; ring
      have h2 : |Lo| ≤ |w0| + |y * (Hi - Lo)| := by
        conv_lhs => rw [e]
        exact abs_sub _ _
      rwa [abs_mul, abs_of_nonneg y0] at h2
    have h3 : y * elo ≤ elo := mul_le_of_le_one_left elo0 y1'
    have h4 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 20 * u by linarith)
    exact h3.trans (loe.trans h4)
  have yehi : y * ehi ≤ Δ := by
    have := mul_nonneg y1 elo0; rw [hΔ]; linarith
  have B_le : B ≤ y * D + 20 * u * (|w0| + y * D) + Δ := by
    have e : B = y * D + y * elo + y * ehi := by rw [hB]; ring
    linarith
  have yD : 0 ≤ y * D := mul_nonneg y0 D0
  have w00 : 0 ≤ |w0| := abs_nonneg _
  refine t3.trans ?_
  set P := y * D with hP
  set W := |w0| with hW
  have c1 : (1 + u) * (2 + u) ≤ 2001 / 1000 := by
    have e : (1 + u) * (2 + u) = 2 + 3 * u + u * u := by ring
    have : u * u ≤ u := mul_le_of_le_one_left hu0.le (by linarith)
    linarith
  have h1 : (1 + u) * (u * (2 + u) * B) ≤ 2001 / 1000 * (u * B) := by
    have e : (1 + u) * (u * (2 + u) * B) = (1 + u) * (2 + u) * (u * B) := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right c1 (mul_nonneg hu0.le B0)
  have h2 := mul_le_mul_of_nonneg_left B_le (show 0 ≤ 2001 / 1000 * u by linarith)
  have uu : 20 * u * (u * (W + P)) ≤ u * (W + P) / 10 ^ 6 := by
    have := mul_le_mul_of_nonneg_right (show 20 * u ≤ 1 / 10 ^ 6 by linarith)
      (mul_nonneg hu0.le (add_nonneg w00 yD))
    linarith
  have uΔ : u * Δ ≤ Δ / 10 ^ 6 := by
    have := mul_le_mul_of_nonneg_right (show u ≤ 1 / 10 ^ 6 by linarith) Δ0; linarith
  have e1 : 2001 / 1000 * u * (P + 20 * u * (W + P) + Δ) =
      2001 / 1000 * (u * P) + 2001 / 1000 * (20 * u * (u * (W + P))) + 2001 / 1000 * (u * Δ) := by ring
  have e2 : 1001 / 1000 * u * (2 * y * D + W) =
      2002 / 1000 * (u * P) + 1001 / 1000 * (u * W) := by rw [hP]; ring
  have e3 : u * (W + P) = u * W + u * P := by ring
  have e4 : u * (W + Δ) = u * W + u * Δ := by ring
  have uP : 0 ≤ u * P := mul_nonneg hu0.le yD
  have uW : 0 ≤ u * W := mul_nonneg hu0.le w00
  linarith

/-- `R` in the rows of kind 0 and 1. -/
private lemma radius_bounds (M : ArithModel) {rho z : Float64Val} (rf : rho.IsFin) (zf : z.IsFin)
    (rb : |rho.val| ≤ 10 ^ 36) (zb : |z.val| ≤ 10 ^ 36)
    (q1 : Monitor.small (rho.val * rho.val) (M.mul_rn rho rho) = false)
    (q2 : Monitor.small (z.val * z.val) (M.mul_rn z z) = false) :
    (M.sqrt_rn (M.add_rn (M.mul_rn rho rho) (M.mul_rn z z))).IsFin ∧
      |(M.sqrt_rn (M.add_rn (M.mul_rn rho rho) (M.mul_rn z z))).val - Real.sqrt (rho.val ^ 2 + z.val ^ 2)| ≤
        2001 / 1000 * u * Real.sqrt (rho.val ^ 2 + z.val ^ 2) := by
  have hu0 := u_pos
  have hu := u_small
  obtain ⟨r, hr⟩ : ∃ r, r = M.sqrt_rn (M.add_rn (M.mul_rn rho rho) (M.mul_rn z z)) := ⟨_, rfl⟩
  rw [← hr]
  have sqb : ∀ x : Float64Val, |x.val| ≤ 10 ^ 36 → |x.val * x.val| ≤ 10 ^ 72 := by
    intro x hx
    rw [abs_mul]; exact (mul_le_mul hx hx (abs_nonneg _) (by positivity)).trans (by norm_num)
  obtain ⟨Af, Ae, Av⟩ := qmul M rf rf (sqb _ rb) (by norm_num) q1
  obtain ⟨Bf, Be, Bv⟩ := qmul M zf zf (sqb _ zb) (by norm_num) q2
  set A := M.mul_rn rho rho with hA
  set B := M.mul_rn z z with hB
  have A0 : 0 ≤ A.val := by rw [Av]; exact rn_nonneg M (mul_self_nonneg _)
  have B0 : 0 ≤ B.val := by rw [Bv]; exact rn_nonneg M (mul_self_nonneg _)
  rw [abs_of_nonneg (mul_self_nonneg rho.val), ← sq] at Ae
  rw [abs_of_nonneg (mul_self_nonneg z.val), ← sq] at Be
  set a2 := rho.val ^ 2 with ha2
  set b2 := z.val ^ 2 with hb2
  have a20 : 0 ≤ a2 := sq_nonneg _
  have b20 : 0 ≤ b2 := sq_nonneg _
  have a2b : a2 ≤ 10 ^ 72 := by rw [ha2, sq]; exact (le_abs_self _).trans (sqb _ rb)
  have b2b : b2 ≤ 10 ^ 72 := by rw [hb2, sq]; exact (le_abs_self _).trans (sqb _ zb)
  have Ae' := abs_le.1 Ae
  have Be' := abs_le.1 Be
  have ua : u * a2 ≤ a2 := mul_le_of_le_one_left a20 (by linarith)
  have ub : u * b2 ≤ b2 := mul_le_of_le_one_left b20 (by linarith)
  have AB : |A.val + B.val| ≤ 10 ^ 99 := by
    rw [abs_of_nonneg (by linarith)]
    exact (show A.val + B.val ≤ 4 * 10 ^ 72 by linarith).trans (by norm_num)
  obtain ⟨Cf, Ce, Cv⟩ := sum_err M Af Bf AB
  set C := M.add_rn A B with hC
  rw [abs_of_nonneg (by linarith : 0 ≤ A.val + B.val)] at Ce
  have C0 : 0 ≤ C.val := by rw [Cv]; exact rn_nonneg M (add_nonneg A0 B0)
  set N := a2 + b2 with hN
  have N0 : 0 ≤ N := by positivity
  have uN0 : 0 ≤ u * N := mul_nonneg hu0.le N0
  have AB_near : |A.val + B.val - N| ≤ u * N := by
    have e : u * N = u * a2 + u * b2 := by rw [hN]; ring
    rw [abs_le]; constructor <;> linarith
  have C_near : |C.val - N| ≤ (2 * u + u * u) * N := by
    have h1 := abs_sub_le C.val (A.val + B.val) N
    have h2 : A.val + B.val ≤ N + u * N := by
      have := (abs_le.1 AB_near).2; linarith
    have h3 := Ce.trans (mul_le_mul_of_nonneg_left h2 hu0.le)
    have e : u * (N + u * N) + u * N = (2 * u + u * u) * N := by ring
    linarith
  set R := Real.sqrt N with hR
  have R0 : 0 ≤ R := Real.sqrt_nonneg _
  have R2 : R ^ 2 = N := Real.sq_sqrt N0
  set Q := Real.sqrt C.val with hQ
  have Q0 : 0 ≤ Q := Real.sqrt_nonneg _
  have Q2 : Q ^ 2 = C.val := Real.sq_sqrt C0
  set δ := 2 * u + u * u with hδ
  have δ0 : 0 ≤ δ := by positivity
  have δ1 : δ ≤ 1 / 10 ^ 6 := by
    have : u * u ≤ u := mul_le_of_le_one_left hu0.le (by linarith)
    linarith
  have QR : |Q - R| ≤ 10001 / 10000 * u * R := by
    have c : (1001 / 1000 * δ) ≤ 1 := by linarith
    have CN := abs_le.1 C_near
    have key : δ ≤ 2 * (10001 / 10000 * u) - (10001 / 10000 * u) ^ 2 := by
      have h1 : u * u ≤ u / 10 ^ 12 := by
        have := mul_le_mul_of_nonneg_right (show u ≤ 1 / 10 ^ 12 by linarith) hu0.le; linarith
      have e : (10001 / 10000 * u) ^ 2 = (10001 / 10000) ^ 2 * (u * u) := by ring
      rw [hδ, e]; linarith
    set t := 10001 / 10000 * u with ht
    have t0 : 0 ≤ t := by positivity
    have t1 : t ≤ 1 := by rw [ht]; linarith
    have lower : (1 - t) * R ≤ Q := by
      refine Real.le_sqrt_of_sq_le ?_
      have e : ((1 - t) * R) ^ 2 = (1 - (2 * t - t ^ 2)) * R ^ 2 := by ring
      rw [e, R2]
      have := mul_le_mul_of_nonneg_right key N0
      linarith
    have upper : Q ≤ (1 + t) * R := by
      rw [hQ, Real.sqrt_le_left (mul_nonneg (by linarith) R0)]
      have e : ((1 + t) * R) ^ 2 = (1 + (2 * t + t ^ 2)) * R ^ 2 := by ring
      rw [e, R2]
      have h1 : δ ≤ 2 * t + t ^ 2 := by
        have := sq_nonneg t; linarith
      have := mul_le_mul_of_nonneg_right h1 N0
      linarith
    rw [abs_le]; constructor <;> linarith
  have Qb : Q ≤ 2 ^ (1000 : ℤ) := by
    refine big100' ?_
    rw [hQ, Real.sqrt_le_left (by positivity)]
    have h1 := (abs_le.1 C_near).2
    have h2 : δ * N ≤ N := mul_le_of_le_one_left N0 (by linarith)
    exact (show C.val ≤ 4 * 10 ^ 72 by linarith).trans (by norm_num)
  obtain ⟨lf, lv⟩ := fsqrt M Cf C0 Qb
  have Qn : Q = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |Q| := by
    by_cases hC0 : C.val = 0
    · left; rw [hQ, hC0, Real.sqrt_zero]
    refine Or.inr ?_
    rw [abs_of_nonneg Q0]
    refine Real.le_sqrt_of_sq_le ?_
    -- a quiet square is zero or at least `2^-1000`
    have square : ∀ x S : Float64Val, S = M.mul_rn x x → S.IsFin → 0 ≤ S.val → S.val = M.rn (x.val * x.val) →
        Monitor.small (x.val * x.val) S = false → S.val ≠ 0 → (2 : ℝ) ^ (-1000 : ℤ) ≤ S.val := by
      intro x S _ Sf S0 Sv qs ne
      by_contra h
      have z := (Monitor.small_eq_false _ _).1 qs Sf (by rw [abs_of_nonneg S0]; exact lt_of_not_ge h)
      exact ne (by rw [Sv, z, rn_zero])
    have big : (2 : ℝ) ^ (-1000 : ℤ) ≤ A.val + B.val := by
      by_cases hA0 : A.val = 0
      · have hB0 : B.val ≠ 0 := by
          intro hB0
          exact hC0 (by rw [Cv, hA0, hB0, add_zero, rn_zero])
        exact (square z B hB Bf B0 Bv q2 hB0).trans (le_add_of_nonneg_left A0)
      · exact (square rho A hA Af A0 Av q1 hA0).trans (le_add_of_nonneg_right B0)
    have pw : IsFloat64Unbounded ((2 : ℝ) ^ (-1000 : ℤ)) := isFloat64Unbounded_zpow (by norm_num)
    have h1 : (2 : ℝ) ^ (-1000 : ℤ) ≤ C.val := by rw [Cv]; exact le_rn_of_le M pw big
    refine le_trans ?_ h1
    rw [sq, ← zpow_add₀ two_ne_zero]
    exact zz (by norm_num)
  have r_err : |r.val - Q| ≤ u * Q := by
    have h := rn_rel_err M Qn
    rw [abs_of_nonneg Q0] at h
    rw [hr]
    change |(M.sqrt_rn C).val - Q| ≤ u * Q
    rw [lv, ← hQ]; exact h
  refine ⟨by rw [hr]; exact lf, ?_⟩
  have h1 := abs_sub_le r.val Q R
  have h2 : Q ≤ (1 + 10001 / 10000 * u) * R := by
    have := (abs_le.1 QR).2; linarith
  have h3 := r_err.trans (mul_le_mul_of_nonneg_left h2 hu0.le)
  have h4 : u * (u * R) ≤ u * R / 10 ^ 6 := by
    have := mul_le_mul_of_nonneg_right (show u ≤ 1 / 10 ^ 6 by linarith) (mul_nonneg hu0.le R0); linarith
  have e : u * ((1 + 10001 / 10000 * u) * R) = u * R + 10001 / 10000 * (u * (u * R)) := by ring
  have e2 : 10001 / 10000 * u * R = 10001 / 10000 * (u * R) := by ring
  have e3 : 2001 / 1000 * u * R = 2001 / 1000 * (u * R) := by ring
  have uR : 0 ≤ u * R := mul_nonneg hu0.le R0
  linarith

private lemma length_bound {v v0 a b s : ℝ} (a0 : 0 ≤ a) (ab : a ≤ b) (s1 : |s| ≤ 1) (v0lo : a ≤ v0) (v0hi : v0 ≤ b)
    (close : |v - v0| ≤ 1001 / 1000 * u * ((b - a) * |s| + |a + b| / 2 + |v0|)) (hv : v0 = s * ((b - a) / 2) + (a + b) / 2) :
    |v - v0| ≤ 251 / 100 * u * b := by
  have hu0 := u_pos
  refine close.trans ?_
  have b0 : 0 ≤ b := a0.trans ab
  have h1 : |a + b| = a + b := abs_of_nonneg (add_nonneg a0 b0)
  have h2 : |v0| = v0 := abs_of_nonneg (a0.trans v0lo)
  have h3 : (b - a) * |s| ≤ b - a := mul_le_of_le_one_right (sub_nonneg.2 ab) s1
  have h4 : v0 ≤ (b - a) / 2 + (a + b) / 2 := by
    have h7 : s * ((b - a) / 2) ≤ 1 * ((b - a) / 2) :=
      mul_le_mul_of_nonneg_right ((le_abs_self s).trans s1) (by linarith)
    linarith
  have h5 : (b - a) * |s| + |a + b| / 2 + |v0| ≤ 5 / 2 * b := by
    rw [h1, h2]; linarith
  have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 1001 / 1000 * u by linarith)
  have ub := mul_nonneg hu0.le b0
  linarith

private lemma tiny1022 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 10 ^ 20 := by
  have h : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-80 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
  exact h.trans (by norm_num)

/-- The cosine of a double of modulus `<= 2.1` is not below `2^-1022`: no double is closer than `10^-17` to `pi/2`.
So for the cosine of an angle of a row the relative error holds. -/
private lemma cos_not_tiny {v : Float64Val} (vf : v.IsFin) (h : |v.val| ≤ 21 / 10) :
    (2 : ℝ) ^ (-1022 : ℤ) ≤ |Real.cos v.val| := by
  obtain ⟨m, e, hm, -, hv⟩ := isFloat64Unbounded_val vf
  refine tiny1022.trans ?_
  rw [← Real.cos_abs]
  rcases le_or_gt |v.val| 1 with h1 | h1
  · have c := Real.one_sub_sq_div_two_le_cos (x := |v.val|)
    have sq : |v.val| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) h1
    have half : (1 / 2 : ℝ) ≤ Real.cos |v.val| := by linarith
    exact le_trans (by norm_num) (half.trans (le_abs_self _))
  have e52 : -52 ≤ e := by
    by_contra hc
    have h2 : (2 : ℝ) ^ e ≤ 2 ^ (-53 : ℤ) := zpow_le_zpow_right₀ one_le_two (by omega)
    have h3 : |(m : ℝ)| ≤ 2 ^ 53 - 1 := by exact_mod_cast hm
    have h4 : |v.val| ≤ (2 ^ 53 - 1) * 2 ^ (-53 : ℤ) := by
      rw [hv, abs_mul, abs_of_pos (zpow_pos (two_pos (α := ℝ)) e)]
      exact mul_le_mul h3 h2 (zpow_pos two_pos e).le (by norm_num)
    have h5 : (2 ^ 53 - 1 : ℝ) * 2 ^ (-53 : ℤ) ≤ 1 := by norm_num
    linarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, e = -52 + n := ⟨(e + 52).toNat, by omega⟩
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k = |m| * 2 ^ n := ⟨_, rfl⟩
  have grid : |v.val| = (k : ℝ) * 2 ^ (-52 : ℤ) := by
    rw [hv, abs_mul, abs_of_pos (zpow_pos (two_pos (α := ℝ)) e), hn, zpow_add₀ two_ne_zero, zpow_natCast, hk]
    push_cast
    ring
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  have far : 1 / 10 ^ 17 ≤ abs (Real.pi / 2 - |v.val|) := by
    have e2 : (2 : ℝ) ^ (-52 : ℤ) = 1 / 4503599627370496 := by norm_num
    rw [grid, e2]
    rcases le_or_gt k 7074237752028440 with c | c
    · have c' : (k : ℝ) ≤ 7074237752028440 := by exact_mod_cast c
      refine le_trans ?_ (le_abs_self _)
      linarith
    · have c' : (7074237752028441 : ℝ) ≤ k := by exact_mod_cast (show (7074237752028441 : ℤ) ≤ k by omega)
      refine le_trans ?_ (neg_le_abs _)
      linarith
  have dsmall : abs (Real.pi / 2 - |v.val|) ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  rw [← Real.sin_pi_div_two_sub]
  set d := Real.pi / 2 - |v.val|
  have sd : Real.sin |d| ≤ |Real.sin d| := by
    rcases le_total 0 d with c | c
    · rw [abs_of_nonneg c]; exact le_abs_self _
    · rw [abs_of_nonpos c, Real.sin_neg]; exact neg_le_abs _
  have low := Real.mul_le_sin (abs_nonneg d) (by linarith)
  have half : (1 / 2 : ℝ) ≤ 2 / Real.pi := by
    rw [le_div_iff₀ Real.pi_pos]
    linarith
  have := mul_le_mul half far (by norm_num) (le_trans (by norm_num) half)
  linarith

/-- **Contract of `param_map`, mode "numbers"** (lines 230-271), one row and one point. -/
theorem numbers_contract (M : ArithModel) (row : pieces.Row) (u0 u1 s1 s2 : Float64Val)
    (H : RowsN row u0 u1 s1 s2) :
    ∀ out ∈ numbers M row u0 u1 s1 s2, out.2 = false →
      let o := out.1
      let v0 := s1.val * ((row.b.val - row.a.val) / 2) + (row.a.val + row.b.val) / 2
      let y0 := s2.val * ((u1.val - u0.val) / 2) + (u0.val + u1.val) / 2
      let Lo := curveE row.lo.1 row.lo.2.val o.v.val
      let Hi := curveE row.hi.1 row.hi.2.val o.v.val
      let w0 := Lo + (Hi - Lo) * o.y.val
      (o.v.IsFin ∧ o.y.IsFin ∧ o.lo.IsFin ∧ o.hi.IsFin ∧ o.w.IsFin ∧ o.rho.IsFin ∧ o.z.IsFin ∧ o.r.IsFin) ∧
      |o.v.val - v0| ≤ 1001 / 1000 * u * ((row.b.val - row.a.val) * |s1.val| + |row.a.val + row.b.val| / 2 + |v0|) ∧
      (0 ≤ row.a.val → |o.v.val - v0| ≤ 251 / 100 * u * row.b.val) ∧
      (row.kind = 2 → 0 < row.a.val → row.b.val ≤ 2 * row.a.val → row.b.val - row.a.val < 1 / 10 →
        row.b.val ≤ 16 / 10 → |o.v.val - v0| ≤ 205 / 100 * u) ∧
      (|o.y.val - y0| ≤ 1001 / 1000 * u * ((u1.val - u0.val) * |s2.val| / 2 + y0) ∧
        u0.val ≤ o.y.val ∧ o.y.val ≤ u1.val) ∧
      (∀ f l, (f = row.lo ∧ l = o.lo) ∨ (f = row.hi ∧ l = o.hi) →
        let L := curveE f.1 f.2.val o.v.val
        (f.1 = 0 → l.val = f.2.val) ∧ (f.1 = 1 → |l.val - L| ≤ u * |L|) ∧
        (f.1 = 2 → |l.val - L| ≤ 1001 / 1000 * u * (f.2.val ^ 2 / L + L)) ∧
        (f.1 = 3 ∨ f.1 = 4 → |l.val - L| ≤ 1001 / 1000 * (51 / 10 * u + 2 * u) * |L|)) ∧
      |o.w.val - w0| ≤ 1001 / 1000 * u * (2 * o.y.val * |Hi - Lo| + |w0|) +
        1001 / 1000 * ((1 - o.y.val) * |o.lo.val - Lo| + o.y.val * |o.hi.val - Hi|) ∧
      (row.kind = 0 → o.rho = o.w ∧ o.z = o.v) ∧ (row.kind = 1 → o.rho = o.v ∧ o.z = o.w) ∧
      (row.kind ≠ 2 → |o.r.val - Real.sqrt (o.rho.val ^ 2 + o.z.val ^ 2)| ≤
        2001 / 1000 * u * Real.sqrt (o.rho.val ^ 2 + o.z.val ^ 2)) ∧
      (row.kind = 2 → |o.cos.val - Real.cos o.v.val| ≤ 51 / 10 * u * |Real.cos o.v.val| ∧
        torch.trig_near (Real.sin o.v.val) o.sin ∧
        o.rho.val = M.rn (o.w.val * o.cos.val) ∧ o.z.val = M.rn (o.w.val * o.sin.val) ∧ o.r = o.w ∧
        (-1 < s2.val → row.lo.1 = 0 → row.lo.2.val = 0 → 0 < row.hi.2.val → 0 < o.r.val)) := by
  intro out hout quiet
  have hu0 := u_pos
  have hu := u_small
  unfold numbers at hout
  rw [Prog.mem_bind] at hout
  obtain ⟨cs, hcs, hout⟩ := hout
  rw [Prog.mem_bind] at hout
  obtain ⟨sn, hsn, hout⟩ := hout
  rw [Prog.mem_pure] at hout
  obtain rfl := hout
  dsimp only at quiet ⊢
  rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff,
    Bool.or_eq_false_iff] at quiet
  obtain ⟨⟨⟨⟨⟨qv, qy⟩, qlo⟩, qhi⟩, qd⟩, qlast⟩ := quiet
  obtain ⟨af, bf, cf, cf', f0, f1, s1f, s2f⟩ := H.fin
  obtain ⟨k0, k1, klt, kb, e0, e1⟩ := H.u
  have ab_b : |row.a.val| ≤ 10 ^ 15 ∧ |row.b.val| ≤ 10 ^ 15 := by
    by_cases hk : row.kind = 2
    · obtain ⟨ha, hb, -⟩ := H.angles hk
      exact ⟨ha.trans (by norm_num), hb.trans (by norm_num)⟩
    · obtain ⟨ha, hb, -⟩ := H.lengths hk
      have := H.ab
      exact ⟨by rw [abs_of_nonneg ha]; linarith, by rw [abs_of_nonneg (ha.trans H.ab)]; exact hb⟩
  obtain ⟨vf, ve, vc⟩ := arg_bounds M s1f af bf H.s.1 ab_b.1 ab_b.2 H.ab qv
  obtain ⟨yf, ye, ylo, yhi, ypos⟩ := y_bounds M s2f f0 f1 H.s.2 klt kb e0 e1 qy
  have close205 : row.kind = 2 → 0 < row.a.val → row.b.val ≤ 2 * row.a.val → row.b.val - row.a.val < 1 / 10 →
      row.b.val ≤ 16 / 10 → |(arg M s1 row.a row.b).val -
        (s1.val * ((row.b.val - row.a.val) / 2) + (row.a.val + row.b.val) / 2)| ≤ 205 / 100 * u :=
    fun _ h1 h2 h3 h4 => arg_close M s1f af bf H.s.1 h1 H.ab h2 h3 h4 qv
  obtain ⟨v, hv⟩ : ∃ t, t = arg M s1 row.a row.b := ⟨_, rfl⟩
  simp only [← hv] at *
  obtain ⟨y, hy⟩ : ∃ t, t = arg M s2 u0 u1 := ⟨_, rfl⟩
  simp only [← hy] at *
  obtain ⟨v0, hv0⟩ : ∃ v0 : ℝ, v0 = s1.val * ((row.b.val - row.a.val) / 2) + (row.a.val + row.b.val) / 2 := ⟨_, rfl⟩
  simp only [← hv0] at close205 ve vc ⊢
  have H0 : 0 ≤ (row.b.val - row.a.val) / 2 := by have := H.ab; linarith
  have sH : |s1.val * ((row.b.val - row.a.val) / 2)| ≤ (row.b.val - row.a.val) / 2 := by
    rw [abs_mul, abs_of_nonneg H0]; exact mul_le_of_le_one_left H0 H.s.1
  have v0lo : row.a.val ≤ v0 := by
    have := (abs_le.1 sH).1; rw [hv0]; linarith
  have v0hi : v0 ≤ row.b.val := by
    have := (abs_le.1 sH).2; rw [hv0]; linarith
  have vc' : |v.val - v0| ≤ 10 ^ 2 * u * (|row.a.val| + |row.b.val|) := vc
  have y0b : 0 ≤ y.val ∧ y.val ≤ 1 := by
    have k1r : (k1 : ℝ) ≤ 2 ^ 13 := by exact_mod_cast kb
    have h0 : 0 ≤ u0.val := by rw [e0]; positivity
    have h1 : u1.val ≤ 1 := by rw [e1, div_le_one (by positivity)]; exact k1r
    exact ⟨h0.trans ylo, yhi.trans h1⟩
  have v_b : |v.val| ≤ 10 ^ 16 := by
    have h1 := abs_sub_abs_le_abs_sub v.val v0
    have h2 : |v0| ≤ 10 ^ 15 := by
      have h3 := abs_le.1 ab_b.1
      have h4 := abs_le.1 ab_b.2
      rw [abs_le]; constructor <;> linarith
    have h5 : 10 ^ 2 * u * (|row.a.val| + |row.b.val|) ≤ 1 * (2 * 10 ^ 15) :=
      mul_le_mul (by linarith) (by linarith [ab_b.1, ab_b.2]) (add_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
    linarith
  have csv := hcs vf
  have snv := hsn vf
  have cos_rel : row.kind = 2 → |cs.val - Real.cos v.val| ≤ 51 / 10 * u * |Real.cos v.val| := by
    intro hk
    refine csv.2.1 (cos_not_tiny vf ?_)
    obtain ⟨ha, hb, -⟩ := H.angles hk
    have h5 : 10 ^ 2 * u * (|row.a.val| + |row.b.val|) ≤ 1 / 10 := by
      have h6 := mul_le_mul_of_nonneg_left (show |row.a.val| + |row.b.val| ≤ 4 by linarith)
        (show 0 ≤ 10 ^ 2 * u by positivity)
      have : u ≤ 1 / 10 ^ 15 := by linarith
      linarith
    have h7 : |v0| ≤ 2 := by
      have h3 := abs_le.1 ha
      have h4 := abs_le.1 hb
      rw [abs_le]; constructor <;> linarith
    have h8 := abs_sub_abs_le_abs_sub v.val v0
    have h9 := vc'.trans h5
    linarith
  -- the two curves
  have curve : ∀ f : ℕ × Float64Val, f = row.lo ∨ f = row.hi → f.2.IsFin → 0 ≤ f.2.val → f.2.val ≤ 10 ^ 15 →
      curve_event M v cs sn f.1 f.2 = false →
      let l := curveR M v cs sn f.1 f.2
      let L := curveE f.1 f.2.val v.val
      l.IsFin ∧ |L| ≤ 10 ^ 32 ∧ |l.val - L| ≤ 20 * u * |L| ∧
        (f.1 = 0 → l.val = f.2.val) ∧ (f.1 = 1 → |l.val - L| ≤ u * |L|) ∧
        (f.1 = 2 → |l.val - L| ≤ 1001 / 1000 * u * (f.2.val ^ 2 / L + L)) ∧
        ((f.1 = 3 ∨ f.1 = 4) → |l.val - L| ≤ 1001 / 1000 * (51 / 10 * u + 2 * u) * |L| ∧ f.2.val / 2 ≤ l.val) := by
    intro f hf ff c0 cb q
    refine curve_bounds M vf ff v_b c0 cb ?_ q
    by_cases hk : row.kind = 2
    · obtain ⟨ha, hb, hf'⟩ := H.angles hk
      obtain ⟨kinds, h3, h4⟩ := hf' f hf
      have near : row.a.val - 1 / 10 ^ 12 ≤ v.val ∧ v.val ≤ row.b.val + 1 / 10 ^ 12 := by
        have h5 : 10 ^ 2 * u * (|row.a.val| + |row.b.val|) ≤ 1 / 10 ^ 12 := by
          have h6 := mul_le_mul_of_nonneg_left (show |row.a.val| + |row.b.val| ≤ 4 by linarith)
            (show 0 ≤ 10 ^ 2 * u by positivity)
          have : u ≤ 1 / 10 ^ 15 := by linarith
          linarith
        have h7 := abs_le.1 (vc'.trans h5)
        constructor <;> linarith
      rcases kinds with k | k | k
      · exact Or.inl (Or.inl k)
      · exact Or.inr (Or.inl ⟨k, csv.1, cos_rel hk, le_trans (by norm_num) (h3 k v.val near.1 near.2)⟩)
      · have s7 := h4 k v.val near.1 near.2
        have big : (2 : ℝ) ^ (-1022 : ℤ) ≤ |Real.sin v.val| :=
          tiny1022.trans (le_trans (by norm_num) (s7.trans (le_abs_self _)))
        exact Or.inr (Or.inr ⟨k, snv.1, snv.2.1 big, le_trans (by norm_num) s7⟩)
    · obtain ⟨ha, hb, hf'⟩ := H.lengths hk
      obtain ⟨kinds, circ⟩ := hf' f hf
      refine Or.inl ?_
      rcases kinds with k | k | k
      · exact Or.inl k
      · exact Or.inr (Or.inl k)
      obtain ⟨clo, bc⟩ := circ k
      refine Or.inr (Or.inr ⟨k, clo, ?_⟩)
      have b0 : 0 ≤ row.b.val := ha.trans H.ab
      have h1 : |v.val - v0| ≤ 10 ^ 2 * u * (2 * row.b.val) := by
        refine vc'.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        rw [abs_of_nonneg ha, abs_of_nonneg b0]; have := H.ab; linarith
      have h2 : 10 ^ 2 * u * (2 * row.b.val) ≤ row.b.val / 10 ^ 12 := by
        have : u ≤ 1 / 10 ^ 15 := by linarith
        have h3 := mul_le_mul_of_nonneg_right this b0
        linarith
      have h4 := abs_le.1 (h1.trans h2)
      rw [abs_le]
      constructor <;> linarith
  obtain ⟨lof, lob, loe, lo0, lo1, lo2, lo3⟩ := curve row.lo (Or.inl rfl) cf H.c.1.1 H.c.1.2 qlo
  obtain ⟨hif, hib, hie, hi0, hi1, hi2, hi3⟩ := curve row.hi (Or.inr rfl) cf' H.c.2.1 H.c.2.2 qhi
  obtain ⟨lo, hlo⟩ : ∃ t, t = curveR M v cs sn row.lo.1 row.lo.2 := ⟨_, rfl⟩
  simp only [← hlo] at *
  obtain ⟨hi, hhi⟩ : ∃ t, t = curveR M v cs sn row.hi.1 row.hi.2 := ⟨_, rfl⟩
  simp only [← hhi] at *
  obtain ⟨Lo, hLo⟩ : ∃ t, t = curveE row.lo.1 row.lo.2.val v.val := ⟨_, rfl⟩
  rw [← hLo] at lob loe lo1 lo2 lo3 ⊢
  obtain ⟨Hi, hHi⟩ : ∃ t, t = curveE row.hi.1 row.hi.2.val v.val := ⟨_, rfl⟩
  rw [← hHi] at hib hie hi1 hi2 hi3 ⊢
  have held : ∀ (l : Float64Val) (L : ℝ), |L| ≤ 10 ^ 32 → |l.val - L| ≤ 20 * u * |L| → |l.val| ≤ 10 ^ 33 := by
    intro l L hL he
    have h1 := abs_sub_abs_le_abs_sub l.val L
    have h2 : 20 * u * |L| ≤ 1 * |L| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    exact (show |l.val| ≤ 2 * 10 ^ 32 by linarith).trans (by norm_num)
  have lo_b := held lo Lo lob loe
  have hi_b := held hi Hi hib hie
  have dab : |hi.val - lo.val| ≤ 2 * 10 ^ 33 := (abs_sub _ _).trans (by linarith)
  obtain ⟨df, de, dv⟩ := dif_err M hif lof (dab.trans (by norm_num))
  obtain ⟨d, hd⟩ : ∃ t, t = M.sub_rn hi lo := ⟨_, rfl⟩
  simp only [← hd] at *
  have d_b : |d.val| ≤ 4 * 10 ^ 33 := (abs_le_of_err de (by linarith)).trans (by linarith)
  have y_abs : |y.val| ≤ 1 := by rw [abs_of_nonneg y0b.1]; exact y0b.2
  have dy : |d.val * y.val| ≤ 4 * 10 ^ 33 := by
    rw [abs_mul]; exact (mul_le_mul d_b y_abs (abs_nonneg _) (by positivity)).trans (by norm_num)
  obtain ⟨qf, qe, qval⟩ := qmul M df yf dy (by norm_num) qd
  obtain ⟨q, hq⟩ : ∃ t, t = M.mul_rn d y := ⟨_, rfl⟩
  simp only [← hq] at *
  have q_b : |q.val| ≤ 8 * 10 ^ 33 := (abs_le_of_err qe (by linarith)).trans (by linarith)
  have lq : |lo.val + q.val| ≤ 10 ^ 35 := (abs_add_le _ _).trans ((add_le_add lo_b q_b).trans (by norm_num))
  obtain ⟨wf, we, wval⟩ := sum_err M lof qf (lq.trans (by norm_num))
  obtain ⟨w, hw⟩ : ∃ t, t = M.add_rn lo q := ⟨_, rfl⟩
  simp only [← hw] at *
  have w_b : |w.val| ≤ 10 ^ 36 := (abs_le_of_err we (by linarith)).trans
    ((mul_le_mul_of_nonneg_left lq zero_le_two).trans (by norm_num))
  -- the error of `w`
  have w_err : |w.val - (Lo + (Hi - Lo) * y.val)| ≤
      1001 / 1000 * u * (2 * y.val * |Hi - Lo| + |Lo + (Hi - Lo) * y.val|) +
      1001 / 1000 * ((1 - y.val) * |lo.val - Lo| + y.val * |hi.val - Hi|) :=
    width_error y0b.1 y0b.2 loe de qe we
  have coords : ∀ x : Float64Val, x = w ∨ x = v → x.IsFin ∧ |x.val| ≤ 10 ^ 36 := by
    rintro x (rfl | rfl)
    · exact ⟨wf, w_b⟩
    · exact ⟨vf, v_b.trans (by norm_num)⟩
  have vclose : |v.val - v0| ≤ 1001 / 1000 * u * ((row.b.val - row.a.val) * |s1.val| +
      |row.a.val + row.b.val| / 2 + |v0|) := ve
  have vlen : 0 ≤ row.a.val → |v.val - v0| ≤ 251 / 100 * u * row.b.val :=
    fun a0 => length_bound a0 H.ab H.s.1 v0lo v0hi vclose hv0
  have curves : ∀ f l, (f = row.lo ∧ l = lo) ∨ (f = row.hi ∧ l = hi) →
      let L := curveE f.1 f.2.val v.val
      (f.1 = 0 → l.val = f.2.val) ∧ (f.1 = 1 → |l.val - L| ≤ u * |L|) ∧
      (f.1 = 2 → |l.val - L| ≤ 1001 / 1000 * u * (f.2.val ^ 2 / L + L)) ∧
      (f.1 = 3 ∨ f.1 = 4 → |l.val - L| ≤ 1001 / 1000 * (51 / 10 * u + 2 * u) * |L|) := by
    rintro f l (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [hLo] at lo1 lo2 lo3
      exact ⟨lo0, lo1, lo2, fun h => (lo3 h).1⟩
    · rw [hHi] at hi1 hi2 hi3
      exact ⟨hi0, hi1, hi2, fun h => (hi3 h).1⟩
  have yclose : |y.val - (s2.val * ((u1.val - u0.val) / 2) + (u0.val + u1.val) / 2)| ≤
      1001 / 1000 * u * ((u1.val - u0.val) * |s2.val| / 2 +
        (s2.val * ((u1.val - u0.val) / 2) + (u0.val + u1.val) / 2)) := ye
  rcases H.kind with hk | hk | hk
  · have n2 : row.kind ≠ 2 := by omega
    rw [if_neg n2] at qlast
    simp only [if_neg n2, if_pos hk, Bool.or_eq_false_iff] at qlast ⊢
    obtain ⟨c1, c2⟩ := coords w (Or.inl rfl)
    obtain ⟨c3, c4⟩ := coords v (Or.inr rfl)
    obtain ⟨rf, re⟩ := radius_bounds M c1 c3 c2 c4 qlast.1 qlast.2
    exact ⟨⟨vf, yf, lof, hif, wf, c1, c3, rf⟩, vclose, vlen, close205, ⟨yclose, ylo, yhi⟩, curves, w_err,
      fun _ => by simp, fun h => by omega, fun _ => re, fun h => absurd h n2⟩
  · have n2 : row.kind ≠ 2 := by omega
    have n0 : row.kind ≠ 0 := by omega
    rw [if_neg n2] at qlast
    simp only [if_neg n2, if_neg n0, Bool.or_eq_false_iff] at qlast ⊢
    obtain ⟨c1, c2⟩ := coords v (Or.inr rfl)
    obtain ⟨c3, c4⟩ := coords w (Or.inl rfl)
    obtain ⟨rf, re⟩ := radius_bounds M c1 c3 c2 c4 qlast.1 qlast.2
    exact ⟨⟨vf, yf, lof, hif, wf, c1, c3, rf⟩, vclose, vlen, close205, ⟨yclose, ylo, yhi⟩, curves, w_err,
      fun h => absurd h n0, fun _ => by simp, fun _ => re, fun h => absurd h n2⟩
  · have n0 : row.kind ≠ 0 := by omega
    have n1 : row.kind ≠ 1 := by omega
    rw [if_pos hk, Bool.or_eq_false_iff] at qlast
    simp only [if_pos hk]
    have trig_b : ∀ t : Float64Val, ∀ T : ℝ, torch.trig_near T t → |T| ≤ 1 → |t.val| ≤ 2 := by
      intro t T h hT
      have h1 := abs_sub_abs_le_abs_sub t.val T
      have h2 : |t.val - T| ≤ 1 := by
        rcases le_or_gt ((2 : ℝ) ^ (-1022 : ℤ)) |T| with c | c
        · refine (h.1 c).trans ?_
          have := mul_le_mul (show 51 / 10 * u ≤ 1 by linarith) hT (abs_nonneg _) zero_le_one
          linarith
        · have e : etaMin ≤ (2 : ℝ) ^ (-80 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
          have w : 3 * (2 : ℝ) ^ (-80 : ℤ) ≤ 1 := by norm_num
          exact (h.2 c).trans (by linarith)
      linarith
    have prod : ∀ t : Float64Val, t.IsFin → |t.val| ≤ 2 → Monitor.small (w.val * t.val) (M.mul_rn w t) = false →
        (M.mul_rn w t).IsFin ∧ (M.mul_rn w t).val = M.rn (w.val * t.val) := by
      intro t tf tb qt
      have h : |w.val * t.val| ≤ 10 ^ 36 * 2 := by
        rw [abs_mul]; exact mul_le_mul w_b tb (abs_nonneg _) (by positivity)
      obtain ⟨f, -, e⟩ := qmul M wf tf h (by norm_num) qt
      exact ⟨f, e⟩
    obtain ⟨rf, re⟩ := prod cs csv.1 (trig_b _ _ csv.2 (Real.abs_cos_le_one _)) qlast.1
    obtain ⟨zf, ze⟩ := prod sn snv.1 (trig_b _ _ snv.2 (Real.abs_sin_le_one _)) qlast.2
    refine ⟨⟨vf, yf, lof, hif, wf, rf, zf, wf⟩, vclose, vlen, close205, ⟨yclose, ylo, yhi⟩, curves, w_err,
      fun h => absurd h n0, fun h => absurd h n1, fun h => absurd hk h, fun _ => ⟨cos_rel hk, snv.2, re, ze, by simp, ?_⟩⟩
    intro s2m lk lc hc
    have ypos' : 0 < y.val := ypos s2m
    have lo_zero : lo.val = 0 := by rw [lo0 lk, lc]
    have hi_pos : 0 < hi.val := by
      obtain ⟨-, -, hf'⟩ := H.angles hk
      rcases (hf' row.hi (Or.inr rfl)).1 with k | k | k
      · rw [hi0 k]; exact hc
      · exact lt_of_lt_of_le (half_pos hc) (hi3 (Or.inl k)).2
      · exact lt_of_lt_of_le (half_pos hc) (hi3 (Or.inr k)).2
    have dval : d.val = hi.val := by
      rw [dv, lo_zero, sub_zero, rn_of_unbounded M (isFloat64Unbounded_val hif)]
    have q_pos : 0 < q.val := by
      have ne : d.val * y.val ≠ 0 := by
        rw [dval]; exact (mul_pos hi_pos ypos').ne'
      have q0 : 0 ≤ q.val := by
        rw [qval, dval]; exact rn_nonneg M (mul_nonneg hi_pos.le ypos'.le)
      refine lt_of_le_of_ne q0 fun h => ne ?_
      exact (Monitor.small_eq_false _ _).1 qd qf (by rw [← h, abs_zero]; exact zp _)
    change 0 < w.val
    rw [wval, lo_zero, zero_add, rn_of_unbounded M (isFloat64Unbounded_val qf)]
    exact q_pos

end param_map

namespace param_map

private lemma root_real {a : ℝ} (h : 0 ≤ a) : OutsideFactsV3.csqrtExact (a : ℂ) = ((Real.sqrt a : ℝ) : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow h]
  unfold OutsideFactsV3.csqrtExact
  congr 1
  push_cast; ring

private lemma curveC_real (K : ℕ) (c v : ℝ) (h : K = 2 → v ^ 2 ≤ c ^ 2) :
    curveC K c (v : ℂ) = ((curveE K c v : ℝ) : ℂ) := by
  unfold curveC curveE
  by_cases h0 : K = 0
  · rw [if_pos h0, if_pos h0]
  rw [if_neg h0, if_neg h0]
  by_cases h1 : K = 1
  · rw [if_pos h1, if_pos h1]; push_cast; ring
  rw [if_neg h1, if_neg h1]
  by_cases h2 : K = 2
  · rw [if_pos h2, if_pos h2, ← root_real (sub_nonneg.2 (h h2))]; push_cast; ring_nf
  rw [if_neg h2, if_neg h2]
  by_cases h3 : K = 3
  · rw [if_pos h3, if_pos h3]; push_cast; ring
  rw [if_neg h3, if_neg h3]; push_cast; ring

/-- At real `s1 = x`, `s2 = y` the continued formulas of the mode "discs" are the values of the map itself, where the
curves of the row are defined. `v`, the two curves and `w` are those of the page. -/
theorem real_values (row : pieces.Row) (u0 u1 : Float64Val) (x y : ℝ) :
    let v := x * ((row.b.val - row.a.val) / 2) + (row.a.val + row.b.val) / 2
    let lo := curveE row.lo.1 row.lo.2.val v
    let w := lo + (curveE row.hi.1 row.hi.2.val v - lo) * (y * ((u1.val - u0.val) / 2) + (u0.val + u1.val) / 2)
    let rho := if row.kind = 2 then w * Real.cos v else if row.kind = 0 then w else v
    let z := if row.kind = 2 then w * Real.sin v else if row.kind = 0 then v else w
    (row.lo.1 = 2 → v ^ 2 ≤ row.lo.2.val ^ 2) → (row.hi.1 = 2 → v ^ 2 ≤ row.hi.2.val ^ 2) →
      vC row x = (v : ℂ) ∧ rhoC row u0 u1 x y = (rho : ℂ) ∧ zC row u0 u1 x y = (z : ℂ) ∧
      RC row u0 u1 x y = ((if row.kind = 2 then w else Real.sqrt (rho ^ 2 + z ^ 2) : ℝ) : ℂ) := by
  intro v lo w rho z hlo hhi
  have ev : vC row x = (v : ℂ) := by simp only [vC, v]; push_cast; ring
  have ew : wC row u0 u1 x y = (w : ℂ) := by
    unfold wC
    rw [ev, curveC_real _ _ _ hlo, curveC_real _ _ _ hhi]
    simp only [yC, w, lo]; push_cast; ring
  have er : rhoC row u0 u1 x y = (rho : ℂ) := by
    unfold rhoC
    simp only [rho]
    split_ifs
    · rw [ew, ev, ← Complex.ofReal_cos, Complex.ofReal_mul]
    · exact ew
    · exact ev
  have ez : zC row u0 u1 x y = (z : ℂ) := by
    unfold zC
    simp only [z]
    split_ifs
    · rw [ew, ev, ← Complex.ofReal_sin, Complex.ofReal_mul]
    · exact ev
    · exact ew
  refine ⟨ev, er, ez, ?_⟩
  unfold RC
  by_cases h : row.kind = 2
  · rw [if_pos h, if_pos h]; exact ew
  · rw [if_neg h, if_neg h, er, ez, ← root_real (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    push_cast; rfl

/-- **What the callers of `param_map` invert** (`models/cell_models.py` lines 409, 412, 416-417;
`holds/enclosures.py` lines 454, 457, 460-461): `R + L0`, `R` and `R^2 * c + 1`, where `R` is the disc that `param_map`
returns. If the radius of such a disc is finite then its centre is below `2^1000`, which `Disc.inv.contract` assumes.
`L0` is the held constant of the map, `c` the held `1 / rc^2`. -/
theorem inverted_centres (M : ArithModel) (row : pieces.Row) (u0 u1 : Float64Val) (s1 s2 : Disc)
    (sizes : Sizes row u0 u1) (g1 : Given s1) (g2 : Given s2) (out : Out)
    (mem : (out, false) ∈ param_map M row u0 u1 s1 s2) {x y : ℂ} (ex : MidRad.Encloses s1 x)
    (ey : MidRad.Encloses s2 y) {L0 c : Float64Val} (hL : |L0.val| ≤ 100) (hc : |c.val| ≤ 1) :
    (out.r.2.IsFin → ‖ComplexF.val out.r.1‖ ≤ (2 : ℝ) ^ (1000 : ℤ)) ∧
    (∀ A : Disc, (A, false) ∈ Disc.__add__.number M out.r L0 → A.2.IsFin →
      ‖ComplexF.val A.1‖ ≤ (2 : ℝ) ^ (1000 : ℤ)) ∧
    (∀ p q w : Disc, (p, false) ∈ Disc.__mul__ M out.r out.r → (q, false) ∈ Disc.__mul__.number M p c →
      (w, false) ∈ Disc.__add__.number M q float64One → w.2.IsFin → ‖ComplexF.val w.1‖ ≤ (2 : ℝ) ^ (1000 : ℤ)) := by
  obtain ⟨-, -, hr, -, -, -, -, -, big⟩ := disc_contract M row u0 u1 s1 s2 sizes g1 g2 out mem x y ex ey
  have hu0 := u_pos
  have w0 := w20'
  have w2 : 1 + 20 * u ≤ 2 := by
    have := u_small
    linarith
  have near : ∀ o : Float64Val, o.IsFin → |o.val - o.val| ≤ 10 * u * |o.val| + 2 ^ (-1000 : ℤ) := by
    intro o _
    rw [sub_self, abs_zero]
    exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) u_pos.le) (abs_nonneg _)) (zp _).le
  have n100 : (100 : ℝ) ≤ 2 ^ (450 : ℤ) :=
    le_trans (by norm_num : (100 : ℝ) ≤ 2 ^ (7 : ℤ)) (zz (by norm_num))
  have twice : ∀ {T : ℝ} {k : ℤ}, 0 ≤ T → T ≤ 2 ^ k → (1 + 20 * u) * T ≤ 2 ^ (k + 1) := by
    intro T k T0 hT
    refine (mul_le_mul w2 hT T0 zero_le_two).trans (le_of_eq ?_)
    rw [zpow_add_one₀ two_ne_zero, mul_comm]
  have two : ∀ {P Q : ℝ} {k : ℤ}, P ≤ 2 ^ k → Q ≤ 2 ^ k → P + Q ≤ 2 ^ (k + 1) := by
    intro P Q k hP hQ
    rw [zpow_add_one₀ two_ne_zero]
    linarith
  refine ⟨fun f => (big f).trans (zz (by norm_num)), fun A mA f => ?_, fun p q w mp mq mw f => ?_⟩
  · obtain ⟨-, h⟩ := (Disc.__add__.contract M hr.2.1).2 L0 A L0.val (near L0) (fun _ h => absurd rfl h) mA
    obtain ⟨rf, -, b⟩ := h f
    refine (b _ (big rf)).trans ?_
    refine (twice (add_nonneg (zp _).le (abs_nonneg _)) (two le_rfl (hL.trans n100))).trans (zz (by norm_num))
  · obtain ⟨hp, bp⟩ := mul_step M hr hr mp
    obtain ⟨hq, bq⟩ := (Disc.__mul__.contract M hp.1 hp.2.1).2 c q c.val (fun _ => Or.inl (by
      rw [sub_self, abs_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) u_pos.le) (abs_nonneg _))) mq
    obtain ⟨-, h⟩ := (Disc.__add__.contract M hq.2.1).2 float64One w float64One.val (near float64One)
      (fun _ h => absurd rfl h) mw
    obtain ⟨qf, -, bw⟩ := h f
    obtain ⟨pf, -, bqc⟩ := bq qf
    obtain ⟨rf, -, brr⟩ := bp pf
    have rr : (2 : ℝ) ^ (450 : ℤ) * 2 ^ (450 : ℤ) = 2 ^ (900 : ℤ) := by
      rw [← zpow_add₀ two_ne_zero]; norm_num
    have P : ‖ComplexF.val p.1‖ ≤ 2 ^ (901 : ℤ) := by
      refine (brr _ _ (big rf) (big rf)).trans ?_
      rw [rr]
      exact (twice (zp _).le le_rfl).trans (zz (by norm_num))
    have Q : ‖ComplexF.val q.1‖ ≤ 2 ^ (902 : ℤ) := by
      refine (bqc _ P).trans ?_
      have h1 : (2 : ℝ) ^ (901 : ℤ) * |c.val| ≤ 2 ^ (901 : ℤ) := by
        have := mul_le_mul_of_nonneg_left hc (zp 901).le
        rwa [mul_one] at this
      exact (twice (mul_nonneg (zp _).le (abs_nonneg _)) h1).trans (zz (by norm_num))
    refine (bw _ Q).trans ?_
    have one : |float64One.val| ≤ (2 : ℝ) ^ (902 : ℤ) := by
      rw [val_float64One, abs_one]
      exact le_trans (by norm_num : (1 : ℝ) ≤ 2 ^ (0 : ℤ)) (zz (by norm_num))
    exact (twice (add_nonneg (zp _).le (abs_nonneg _)) (two le_rfl one)).trans (zz (by norm_num))

end param_map

/-- **Contract of `param_map`** (lines 230-271), both modes: discs (`param_map.disc_contract`, and at real `s1`, `s2`
`param_map.real_values`) and numbers (`param_map.numbers_contract`). -/
theorem param_map.contract : type_of% @param_map.disc_contract ∧ type_of% @param_map.real_values ∧
    type_of% @param_map.numbers_contract :=
  ⟨@param_map.disc_contract, @param_map.real_values, @param_map.numbers_contract⟩

end holds.covers

#print axioms holds.covers._cover_interval.contract
#print axioms holds.covers.Disc.__add__.contract
#print axioms holds.covers.Disc.__sub__.contract
#print axioms holds.covers.Disc.__mul__.contract
#print axioms holds.covers.param_map.inverted_centres
#print axioms holds.covers.Disc.cos_sin.contract
#print axioms holds.covers.param_map.contract
#print axioms holds.covers.pieces.covers_cover_interval
