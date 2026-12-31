import Audit.Common.HoldAngles

/-!
# `holds/enclosures.py`, `cell_errors`: from first order to the held point, and the local coordinates

Page: `holds/enclosures.md`, section `cell_errors`, "Why", "Where S and S' come from", steps 4 to 6:
`NodeFacts.radius_full`, `NodeFacts.quot_v`, `NodeFacts.quot_w`, `arc_second`; `t_error`, `s_error`,
`coordinate_error`.
-/

open NSOrbit NSOrbit.KitFloat

namespace holds.enclosures.HoldQuotients

/-! ## From first order to the held point -/

/-- **The radius at the held point.** `(dv, dw)` is the error of the node; `dv` obeys `outer_node`, `dw - W dv` is the
rounding of `blend_value` at the held `v` plus the second order of the sides (`r u / 1000`). Then the radius is off by
`31.91 u` (the page: `31.9`, and `2.01 u` for the rounded root: `33.92`). -/
theorem radius_full {v w r dv dw Wv Av d : ℝ} (rp : 9 / 10 ≤ r) (w0 : 0 ≤ w) (wr : w ≤ r) (h : v ^ 2 + w ^ 2 = r ^ 2)
    (hdv : |dv| ≤ Av * u) (hdw : |dw - Wv * dv| ≤ (d + r / 1000) * u)
    (first : |v + w * Wv| * Av + w * d ≤ 319 / 10 * r ^ 2) (sv : |dv| ≤ 100 * u) (sw : |dw| ≤ 1000 * u) :
    |Real.sqrt ((v + dv) ^ 2 + (w + dw) ^ 2) - r| ≤ 3191 / 100 * u * r := by
  have hu := u_nonneg
  have us : u ≤ 1 / 10 ^ 15 := by unfold u; norm_num
  have r0 : 0 < r := by linarith
  set Q := (v + dv) ^ 2 + (w + dw) ^ 2 with hQ
  have Q0 : 0 ≤ Q := add_nonneg (sq_nonneg _) (sq_nonneg _)
  set s := Real.sqrt Q with hs
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have s2 : s ^ 2 = Q := Real.sq_sqrt Q0
  have diff : Q - r ^ 2 = 2 * ((v + w * Wv) * dv + w * (dw - Wv * dv)) + (dv ^ 2 + dw ^ 2) := by
    rw [hQ, ← h]; ring
  have main : |(v + w * Wv) * dv + w * (dw - Wv * dv)| ≤ (319 / 10 + 1 / 1000) * r ^ 2 * u := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg w0]
    have h1 := mul_le_mul_of_nonneg_left hdv (abs_nonneg (v + w * Wv))
    have h2 := mul_le_mul_of_nonneg_left hdw w0
    have h3 := mul_le_mul_of_nonneg_right first hu
    have h4 := mul_le_mul_of_nonneg_right wr (show 0 ≤ r / 1000 * u by positivity)
    linear_combination h1 + h2 + h3 + h4
  have small : dv ^ 2 + dw ^ 2 ≤ r ^ 2 * u / 10 ^ 6 := by
    have h1 : dv ^ 2 ≤ (100 * u) ^ 2 := sq_le_sq' (by linarith [(abs_le.1 sv).1]) (abs_le.1 sv).2
    have h2 : dw ^ 2 ≤ (1000 * u) ^ 2 := sq_le_sq' (by linarith [(abs_le.1 sw).1]) (abs_le.1 sw).2
    have h3 : (100 * u) ^ 2 + (1000 * u) ^ 2 ≤ (81 / 100) * u / 10 ^ 6 := by
      have := mul_le_mul_of_nonneg_right (show 1010000 * u ≤ 81 / 100 / 10 ^ 6 by linarith) hu
      linear_combination this
    have h4 : 81 / 100 ≤ r ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9 / 10) rp 2
      linarith
    have h5 := mul_le_mul_of_nonneg_right h4 hu
    linarith
  have Qd : |s ^ 2 - r ^ 2| ≤ (2 * (319 / 10 + 1 / 1000) + 1 / 10 ^ 6) * r ^ 2 * u := by
    rw [s2, diff]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num),
      abs_of_nonneg (show 0 ≤ dv ^ 2 + dw ^ 2 by positivity)]
    linear_combination 2 * main + small
  have e : |s ^ 2 - r ^ 2| = |s - r| * (s + r) := by
    rw [show s ^ 2 - r ^ 2 = (s - r) * (s + r) by ring, abs_mul, abs_of_nonneg (add_nonneg s0 r0.le)]
  have crude : |s - r| ≤ 100 * u * r := by
    refine le_of_mul_le_mul_right ?_ r0
    refine (mul_le_mul_of_nonneg_left (show r ≤ s + r by linarith) (abs_nonneg _)).trans (e.symm.le.trans (Qd.trans ?_))
    have := mul_nonneg hu (sq_nonneg r)
    linear_combination (100 - (2 * (319 / 10 + 1 / 1000) + 1 / 10 ^ 6)) * this
  have sl : (2 - 100 * u) * r ≤ s + r := by
    have := (abs_le.1 crude).1
    linarith
  have key : |s - r| * ((2 - 100 * u) * r) ≤ (2 * (319 / 10 + 1 / 1000) + 1 / 10 ^ 6) * r ^ 2 * u :=
    (mul_le_mul_of_nonneg_left sl (abs_nonneg _)).trans (e.symm.le.trans Qd)
  have b : (2 * (319 / 10 + 1 / 1000) + 1 / 10 ^ 6) ≤ 3191 / 100 * (2 - 100 * u) := by linarith
  have m := mul_le_mul_of_nonneg_right b (mul_nonneg hu (sq_nonneg r))
  have p : 0 < (2 - 100 * u) * r := mul_pos (by linarith) r0
  refine le_of_mul_le_mul_right (key.trans ?_) p
  linear_combination m

/-- **A quotient at the held point**, `x = y / r` with `(y, z)` the two coordinates of the node, exact; `(yh, zh)` held.
`c` is the cross product. Then `|x' - x| <= (z / r) * P`. -/
theorem quotient_shift {y z yh zh r rh P rho : ℝ} (y0 : 0 ≤ y) (z0 : 0 ≤ z) (yh0 : 0 ≤ yh) (r0 : 0 < r) (rh0 : 0 < rh)
    (h : y ^ 2 + z ^ 2 = r ^ 2) (hh : yh ^ 2 + zh ^ 2 = rh ^ 2) (cross : |yh * z - y * zh| ≤ P * r ^ 2)
    (ratio : yh * z + y * zh ≤ rho * (yh * r + y * rh)) (rho0 : 0 ≤ rho) (den : 0 < yh * r + y * rh)
    (P0 : 0 ≤ P) (zz : 0 ≤ yh * z + y * zh) :
    |yh / rh - y / r| ≤ rho * P * r / rh := by
  have e1 : yh / rh - y / r = (yh * r - y * rh) / (rh * r) := by field_simp
  have e2 : (yh * r - y * rh) * (yh * r + y * rh) = (yh * z - y * zh) * (yh * z + y * zh) := by
    have a : (yh * r - y * rh) * (yh * r + y * rh) = yh ^ 2 * r ^ 2 - y ^ 2 * rh ^ 2 := by ring
    have b : (yh * z - y * zh) * (yh * z + y * zh) = yh ^ 2 * z ^ 2 - y ^ 2 * zh ^ 2 := by ring
    rw [a, b, ← h, ← hh]; ring
  have e3 : |yh * r - y * rh| * (yh * r + y * rh) = |yh * z - y * zh| * (yh * z + y * zh) := by
    have := congrArg abs e2
    rwa [abs_mul, abs_mul, abs_of_pos den, abs_of_nonneg zz] at this
  have b : |yh * r - y * rh| ≤ rho * (P * r ^ 2) := by
    refine le_of_mul_le_mul_right ?_ den
    rw [e3]
    have := mul_le_mul cross ratio zz (mul_nonneg P0 (sq_nonneg _))
    linear_combination this
  rw [e1, abs_div, abs_of_pos (mul_pos rh0 r0), div_le_div_iff₀ (mul_pos rh0 r0) rh0]
  have := mul_le_mul_of_nonneg_right b rh0.le
  linear_combination this

/-- **The angle at the held node**: both quotients. `(dv, dw)` as in `radius_full`; `rh` the held radius before its own
rounding. The quotient `v/r` is off by `38.3 u w/r`, and `w/r` by `38.3 u v/r`. -/
theorem angle_full {v w r dv dw Wv Av d b : ℝ} (rp : 9 / 10 ≤ r) (v0 : 0 ≤ v) (w0 : 0 ≤ w) (wlow : 4928 / 10000 * r ≤ w)
    (h : v ^ 2 + w ^ 2 = r ^ 2) (hb : 34 / 10000 * b ≤ v) (hA : Av ≤ 1152 / 100 * b) (hdv : |dv| ≤ Av * u)
    (hdw : |dw - Wv * dv| ≤ (d + r / 1000) * u) (Sg0 : 0 ≤ w - v * Wv)
    (first : (w - v * Wv) * Av + v * d ≤ 382 / 10 * r ^ 2) (sv : |dv| ≤ 100 * u) (sw : |dw| ≤ 1000 * u)
    (close : |Real.sqrt ((v + dv) ^ 2 + (w + dw) ^ 2) - r| ≤ 3191 / 100 * u * r) (r3 : r ≤ 3) (vp : 0 < v) :
    |(v + dv) / Real.sqrt ((v + dv) ^ 2 + (w + dw) ^ 2) - v / r| ≤ 383 / 10 * u * (w / r) ∧
      |(w + dw) / Real.sqrt ((v + dv) ^ 2 + (w + dw) ^ 2) - w / r| ≤ 383 / 10 * u * (v / r) := by
  have hu := u_nonneg
  have us : u ≤ 1 / 10 ^ 15 := by unfold u; norm_num
  have r0 : 0 < r := by linarith
  set rh := Real.sqrt ((v + dv) ^ 2 + (w + dw) ^ 2) with hrh
  have Q0 : 0 ≤ (v + dv) ^ 2 + (w + dw) ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hh : (v + dv) ^ 2 + (w + dw) ^ 2 = rh ^ 2 := (Real.sq_sqrt Q0).symm
  have rhl : (1 - 3191 / 100 * u) * r ≤ rh := by have := (abs_le.1 close).1; linarith
  have rhu : rh ≤ (1 + 3191 / 100 * u) * r := by have := (abs_le.1 close).2; linarith
  have rh0 : 0 < rh := lt_of_lt_of_le (mul_pos (by linarith) r0) rhl
  have b0 : 0 ≤ b := by
    have h1 := (abs_nonneg dv).trans hdv
    have h2 : 0 ≤ Av := by
      have up : (0 : ℝ) < u := by unfold u; positivity
      exact nonneg_of_mul_nonneg_left h1 up
    linarith
  have dvv : |dv| ≤ 3400 * u * v := by
    have h1 : Av ≤ 3389 * v := by linarith
    have := hdv.trans (mul_le_mul_of_nonneg_right h1 hu)
    have := mul_nonneg hu v0
    linarith
  have yh0 : 0 ≤ v + dv := by
    have h1 := (abs_le.1 dvv).1
    have h2 := mul_le_mul_of_nonneg_right (show 3400 * u ≤ 1 by linarith) v0
    linarith
  have vlow : (1 - 3400 * u) * v ≤ v + dv := by have := (abs_le.1 dvv).1; linarith
  have zh0 : 0 ≤ w + dw := by
    have := (abs_le.1 sw).1
    linarith
  -- the cross product
  have cross : |(v + dv) * w - v * (w + dw)| ≤ (383 / 10 - 9 / 100) * u * r ^ 2 := by
    have e : (v + dv) * w - v * (w + dw) = (w - v * Wv) * dv - v * (dw - Wv * dv) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg Sg0, abs_of_nonneg v0]
    have h1 := mul_le_mul_of_nonneg_left hdv Sg0
    have h2 := mul_le_mul_of_nonneg_left hdw v0
    have h3 := mul_le_mul_of_nonneg_right first hu
    have vr : v ≤ r := (sq_le_sq₀ v0 r0.le).1 (by have := sq_nonneg w; linarith)
    have h4 := mul_le_mul_of_nonneg_right vr (show 0 ≤ r / 1000 * u by positivity)
    have := mul_nonneg hu (sq_nonneg r)
    linear_combination h1 + h2 + h3 + h4 + (9 / 1000) * this
  have den : 0 < (v + dv) * r + v * rh := by
    have := mul_nonneg yh0 r0.le
    have := mul_pos vp rh0
    linarith
  have den' : 0 < (w + dw) * r + w * rh := by
    have := mul_nonneg zh0 r0.le
    have := mul_pos (show 0 < w by linarith) rh0
    linarith
  -- the two ratios
  have ratio1 : (v + dv) * w + v * (w + dw) ≤ w / r * (1 + 1 / 10 ^ 8) * ((v + dv) * r + v * rh) := by
    have e : w / r * ((v + dv) * r + v * rh) = (v + dv) * w + v * (w * rh / r) := by field_simp
    have a1 : (1 - 3191 / 100 * u) * w ≤ w * rh / r := by
      rw [le_div_iff₀ r0]
      have := mul_le_mul_of_nonneg_left rhl w0
      linear_combination this
    have a2 : w + dw ≤ (1 + 1 / 10 ^ 9) * (w * rh / r) := by
      have h0 := (abs_le.1 sw).2
      have a3 : 4 / 10 ≤ w := by linarith
      have h1 := mul_le_mul_of_nonneg_left a1 (show (0 : ℝ) ≤ 1 + 1 / 10 ^ 9 by norm_num)
      have h2 := mul_le_mul_of_nonneg_right (show 3192 / 100 * u ≤ 1 / 10 ^ 11 by linarith) w0
      have h3 := mul_nonneg hu w0
      linarith
    have a4 := mul_le_mul_of_nonneg_left a2 v0
    have a5 : 0 ≤ (v + dv) * w := mul_nonneg yh0 w0
    have a6 : 0 ≤ v * (w * rh / r) := mul_nonneg v0 (div_nonneg (mul_nonneg w0 rh0.le) r0.le)
    rw [mul_right_comm, e]
    linear_combination a4 + (1 / 10 ^ 8) * a5 + (1 / 10 ^ 8 - 1 / 10 ^ 9) * a6
  have ratio2 : (w + dw) * v + w * (v + dv) ≤ v / r * (1 + 1 / 10 ^ 8) * ((w + dw) * r + w * rh) := by
    have e : v / r * ((w + dw) * r + w * rh) = (w + dw) * v + w * (v * rh / r) := by field_simp
    have a1 : (1 - 3191 / 100 * u) * v ≤ v * rh / r := by
      rw [le_div_iff₀ r0]
      have := mul_le_mul_of_nonneg_left rhl v0
      linear_combination this
    have a2 : v + dv ≤ (1 + 1 / 10 ^ 9) * (v * rh / r) := by
      have h1 := (abs_le.1 dvv).2
      have h2 := mul_le_mul_of_nonneg_right
        (show 1 + 3400 * u ≤ (1 + 1 / 10 ^ 9) * (1 - 3191 / 100 * u) by linarith) v0
      have h3 := mul_le_mul_of_nonneg_left a1 (show (0 : ℝ) ≤ 1 + 1 / 10 ^ 9 by norm_num)
      linarith
    have a4 := mul_le_mul_of_nonneg_left a2 w0
    have a5 : 0 ≤ (w + dw) * v := mul_nonneg zh0 v0
    have a6 : 0 ≤ w * (v * rh / r) := mul_nonneg w0 (div_nonneg (mul_nonneg v0 rh0.le) r0.le)
    rw [mul_right_comm, e]
    linear_combination a4 + (1 / 10 ^ 8) * a5 + (1 / 10 ^ 8 - 1 / 10 ^ 9) * a6
  set P := (383 / 10 - 9 / 100) * u with hP
  have P0 : 0 ≤ P := mul_nonneg (by norm_num) hu
  have fin : ∀ q : ℝ, 0 ≤ q → q * (1 + 1 / 10 ^ 8) * P * r / rh ≤ 383 / 10 * u * q := by
    intro q q0
    rw [div_le_iff₀ rh0]
    have h1 := mul_le_mul_of_nonneg_left rhl (show 0 ≤ 383 / 10 * u * q by positivity)
    refine le_trans ?_ h1
    have h2 : (1 + 1 / 10 ^ 8) * (383 / 10 - 9 / 100) ≤ 383 / 10 * (1 - 3191 / 100 * u) := by linarith
    have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg (mul_nonneg q0 hu) r0.le)
    rw [hP]; linear_combination h3
  have wr0 : 0 ≤ w / r := div_nonneg w0 r0.le
  have vr0 : 0 ≤ v / r := div_nonneg v0 r0.le
  constructor
  · refine (quotient_shift v0 w0 yh0 r0 rh0 h hh cross ratio1 (mul_nonneg wr0 (by norm_num)) den P0
      (add_nonneg (mul_nonneg yh0 w0) (mul_nonneg v0 zh0))).trans (fin _ wr0)
  · refine (quotient_shift w0 v0 zh0 r0 rh0 (by rw [← h]; ring) (by rw [← hh]; ring) ?_ ratio2
      (mul_nonneg vr0 (by norm_num)) den' P0 (add_nonneg (mul_nonneg zh0 v0) (mul_nonneg w0 yh0))).trans
      (fin _ vr0)
    have e : (w + dw) * v - w * (v + dv) = -((v + dv) * w - v * (w + dw)) := by ring
    rw [e, abs_neg]; exact cross

/-- The second order of an arc side: `sqrt (c^2 - (v+dv)^2)` against `l - (v/l) dv`. -/
theorem arc_second {c v dv l : ℝ} (v0 : 0 ≤ v) (l0 : 48989 / 100000 ≤ l) (vl : v ≤ 17796 / 10000 * l)
    (hl : l ^ 2 = c ^ 2 - v ^ 2) (sv : |dv| ≤ 100 * u) :
    |Real.sqrt (c ^ 2 - (v + dv) ^ 2) - l - -(v / l) * dv| ≤ 10 * dv ^ 2 := by
  have us : u ≤ 1 / 10 ^ 15 := by unfold u; norm_num
  have lp : 0 < l := by linarith
  have lb : l ≤ 2000 ∨ 2000 < l := le_or_gt _ _
  set t := v / l with ht
  have t0 : 0 ≤ t := div_nonneg v0 lp.le
  have t1 : t ≤ 17796 / 10000 := by rw [ht, div_le_iff₀ lp]; exact vl
  have sv' : |dv| ≤ 1 / 10 ^ 12 := sv.trans (by linarith)
  obtain ⟨d1, d2⟩ := abs_le.1 sv'
  have tdl : |t * dv| ≤ 2 / 10 ^ 12 := by
    rw [abs_mul, abs_of_nonneg t0]
    have := mul_le_mul t1 sv' (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 17796 / 10000)
    linarith
  obtain ⟨e1, e2⟩ := abs_le.1 tdl
  set m := l - t * dv with hm
  have m0 : 48 / 100 ≤ m := by rw [hm]; linarith
  have q : c ^ 2 - (v + dv) ^ 2 = m ^ 2 - (1 + t ^ 2) * dv ^ 2 := by
    have tv : t * l = v := by rw [ht]; exact div_mul_cancel₀ v lp.ne'
    rw [hm]
    clear_value t
    linear_combination (-1) * hl + (2 * dv) * tv
  have k : (1 + t ^ 2) ≤ 417 / 100 := by
    have := pow_le_pow_left₀ t0 t1 2
    linarith
  have dv2 : dv ^ 2 ≤ 1 / 10 ^ 24 := by
    have := sq_le_sq' d1 d2
    linarith
  have E0 : 0 ≤ (1 + t ^ 2) * dv ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
  have E1 : (1 + t ^ 2) * dv ^ 2 ≤ 417 / 100 * dv ^ 2 := mul_le_mul_of_nonneg_right k (sq_nonneg _)
  have m2 : 2304 / 10000 ≤ m ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 48 / 100) m0 2
    linarith
  have Q0 : 0 ≤ m ^ 2 - (1 + t ^ 2) * dv ^ 2 := by linarith
  set s := Real.sqrt (c ^ 2 - (v + dv) ^ 2) with hs
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have s2 : s ^ 2 = m ^ 2 - (1 + t ^ 2) * dv ^ 2 := by rw [hs, q]; exact Real.sq_sqrt Q0
  have e : s - l - -t * dv = s - m := by rw [hm]; ring
  rw [e]
  have prod : |s - m| * (s + m) = (1 + t ^ 2) * dv ^ 2 := by
    have : (s - m) * (s + m) = -((1 + t ^ 2) * dv ^ 2) := by linear_combination s2
    have := congrArg abs this
    rwa [abs_mul, abs_neg, abs_of_nonneg (show 0 ≤ s + m by linarith), abs_of_nonneg E0] at this
  have h1 : |s - m| * (48 / 100) ≤ 417 / 100 * dv ^ 2 :=
    (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)).trans (prod.le.trans E1)
  have := sq_nonneg dv
  linarith

/-! ## Step 6: the local coordinates of a mesh cell -/

/-- `t = R/(R+L)` from a held radius: the radius off by `37 u`, a rounded sum and a rounded quotient. -/
theorem t_error {R L Rh s th : ℝ} (R0 : 0 < R) (L0 : 0 < L) (hR : |Rh - R| ≤ 37 * u * R)
    (hs : |s - (Rh + L)| ≤ u * |Rh + L|) (ht : |th - Rh / s| ≤ u * |Rh / s|) :
    |th - R / (R + L)| ≤ (371 / 10 * (R / (R + L) * (1 - R / (R + L))) + 201 / 100 * (R / (R + L))) * u := by
  have hu := u_nonneg
  have us : u ≤ 1 / 10 ^ 15 := by unfold u; norm_num
  obtain ⟨a1, a2⟩ := abs_le.1 hR
  have uR : 37 * u * R ≤ R / 10 ^ 12 := by
    have := mul_le_mul_of_nonneg_right (show 37 * u ≤ 1 / 10 ^ 12 by linarith) R0.le
    linear_combination this
  have Rh0 : 0 < Rh := by linarith
  have S0 : 0 < Rh + L := by linarith
  have SR : 0 < R + L := by linarith
  rw [abs_of_pos S0] at hs
  obtain ⟨b1, b2⟩ := abs_le.1 hs
  have us' := mul_le_mul_of_nonneg_right (show u ≤ 1 / 10 ^ 15 from us) S0.le
  have s0 : 0 < s := by linarith
  set t := R / (R + L) with htdef
  set th' := Rh / (Rh + L) with hth
  have t0 : 0 < t := div_pos R0 SR
  have t1 : t < 1 := by rw [htdef, div_lt_one SR]; linarith
  have th0 : 0 < th' := div_pos Rh0 S0
  -- the shift of the radius
  have shift : |th' - t| ≤ 3701 / 100 * u * (t * (1 - t)) := by
    have e : th' - t = (Rh - R) * L / ((Rh + L) * (R + L)) := by
      rw [hth, htdef]; field_simp; ring
    have e' : t * (1 - t) = R * L / ((R + L) * (R + L)) := by rw [htdef]; field_simp; ring
    rw [e, e', abs_div, abs_mul, abs_of_pos L0, abs_of_pos (mul_pos S0 SR), ← mul_div_assoc,
      div_le_div_iff₀ (mul_pos S0 SR) (mul_pos SR SR)]
    have h1 := mul_le_mul_of_nonneg_right hR (show 0 ≤ L * ((R + L) * (R + L)) by positivity)
    have h2 : 37 * (R + L) ≤ 3701 / 100 * (Rh + L) := by linarith
    have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ u * R * L * (R + L) by positivity)
    linear_combination h1 + h3
  -- the two roundings
  have q : |Rh / s - th'| ≤ 1001 / 1000 * u * th' := by
    have e : Rh / s - th' = th' * (((Rh + L) - s) / s) := by
      rw [hth]; field_simp
    rw [e, abs_mul, abs_of_pos th0, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ th0.le
    rw [abs_div, abs_of_pos s0, abs_sub_comm, div_le_iff₀ s0]
    refine (abs_le.2 ⟨b1, b2⟩).trans ?_
    have h1 : Rh + L ≤ 1001 / 1000 * s := by linarith
    have := mul_le_mul_of_nonneg_left h1 hu
    linear_combination this
  have thb : th' ≤ (1001 / 1000) * t := by
    have := (abs_le.1 shift).2
    have h2 : t * (1 - t) ≤ t := mul_le_of_le_one_right t0.le (by linarith)
    have h3 := mul_le_mul (show 3701 / 100 * u ≤ 1 / 1000 by linarith) h2
      (mul_nonneg t0.le (by linarith)) (by norm_num)
    linarith
  have q' : |Rh / s - th'| ≤ 1003 / 1000 * u * t := by
    refine q.trans ?_
    have h1 := mul_le_mul_of_nonneg_left thb (show 0 ≤ 1001 / 1000 * u by positivity)
    have := mul_nonneg hu t0.le
    linarith
  have qs0 : 0 < Rh / s := div_pos Rh0 s0
  have qb : Rh / s ≤ (1002 / 1000) * t := by
    have h1 := (abs_le.1 q').2
    have h2 := mul_le_mul_of_nonneg_right (show 1003 / 1000 * u ≤ 1 / 10000 by linarith) t0.le
    linarith
  rw [abs_of_pos qs0] at ht
  have r2 : |th - Rh / s| ≤ 1002 / 1000 * u * t := by
    refine ht.trans ?_
    have := mul_le_mul_of_nonneg_left qb hu
    linear_combination this
  have tot := (abs_sub_le th (Rh / s) t).trans (add_le_add r2 ((abs_sub_le (Rh / s) th' t).trans (add_le_add q' shift)))
  refine tot.trans ?_
  have h1 : 0 ≤ u * t := mul_nonneg hu t0.le
  have h2 : 0 ≤ u * (t * (1 - t)) := mul_nonneg hu (mul_nonneg t0.le (by linarith))
  linarith

/-- `s = L/(R+L)`: the same with the other numerator, `s = 1 - t`. -/
theorem s_error {R L Rh sm sh : ℝ} (R0 : 0 < R) (L0 : 0 < L) (hR : |Rh - R| ≤ 37 * u * R)
    (hs : |sm - (Rh + L)| ≤ u * |Rh + L|) (ht : |sh - L / sm| ≤ u * |L / sm|) :
    |sh - L / (R + L)| ≤ (371 / 10 * (L / (R + L) * (1 - L / (R + L))) + 301 / 100 * (L / (R + L))) * u := by
  have hu := u_nonneg
  have us : u ≤ 1 / 10 ^ 15 := by unfold u; norm_num
  obtain ⟨a1, a2⟩ := abs_le.1 hR
  have uR : 37 * u * R ≤ R / 10 ^ 12 := by
    have := mul_le_mul_of_nonneg_right (show 37 * u ≤ 1 / 10 ^ 12 by linarith) R0.le
    linear_combination this
  have Rh0 : 0 < Rh := by linarith
  have S0 : 0 < Rh + L := by linarith
  have SR : 0 < R + L := by linarith
  rw [abs_of_pos S0] at hs
  obtain ⟨b1, b2⟩ := abs_le.1 hs
  have us' := mul_le_mul_of_nonneg_right (show u ≤ 1 / 10 ^ 15 from us) S0.le
  have s0 : 0 < sm := by linarith
  set s := L / (R + L) with hsdef
  set s' := L / (Rh + L) with hs'
  have t0 : 0 < s := div_pos L0 SR
  have t1 : s < 1 := by rw [hsdef, div_lt_one SR]; linarith
  have th0 : 0 < s' := div_pos L0 S0
  have shift : |s' - s| ≤ 3701 / 100 * u * (s * (1 - s)) := by
    have e : s' - s = (R - Rh) * L / ((Rh + L) * (R + L)) := by
      rw [hs', hsdef]; field_simp; ring
    have e' : s * (1 - s) = L * R / ((R + L) * (R + L)) := by rw [hsdef]; field_simp; ring
    rw [e, e', abs_div, abs_mul, abs_of_pos L0, abs_of_pos (mul_pos S0 SR), abs_sub_comm, ← mul_div_assoc,
      div_le_div_iff₀ (mul_pos S0 SR) (mul_pos SR SR)]
    have h1 := mul_le_mul_of_nonneg_right hR (show 0 ≤ L * ((R + L) * (R + L)) by positivity)
    have h2 : 37 * (R + L) ≤ 3701 / 100 * (Rh + L) := by linarith
    have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ u * R * L * (R + L) by positivity)
    linear_combination h1 + h3
  have q : |L / sm - s'| ≤ 1001 / 1000 * u * s' := by
    have e : L / sm - s' = s' * (((Rh + L) - sm) / sm) := by
      rw [hs']; field_simp
    rw [e, abs_mul, abs_of_pos th0, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ th0.le
    rw [abs_div, abs_of_pos s0, abs_sub_comm, div_le_iff₀ s0]
    refine (abs_le.2 ⟨b1, b2⟩).trans ?_
    have h1 : Rh + L ≤ 1001 / 1000 * sm := by linarith
    have := mul_le_mul_of_nonneg_left h1 hu
    linear_combination this
  have thb : s' ≤ (1001 / 1000) * s := by
    have := (abs_le.1 shift).2
    have h2 : s * (1 - s) ≤ s := mul_le_of_le_one_right t0.le (by linarith)
    have h3 := mul_le_mul (show 3701 / 100 * u ≤ 1 / 1000 by linarith) h2
      (mul_nonneg t0.le (by linarith)) (by norm_num)
    linarith
  have q' : |L / sm - s'| ≤ 1003 / 1000 * u * s := by
    refine q.trans ?_
    have h1 := mul_le_mul_of_nonneg_left thb (show 0 ≤ 1001 / 1000 * u by positivity)
    have := mul_nonneg hu t0.le
    linarith
  have qs0 : 0 < L / sm := div_pos L0 s0
  have qb : L / sm ≤ (1002 / 1000) * s := by
    have h1 := (abs_le.1 q').2
    have h2 := mul_le_mul_of_nonneg_right (show 1003 / 1000 * u ≤ 1 / 10000 by linarith) t0.le
    linarith
  rw [abs_of_pos qs0] at ht
  have r2 : |sh - L / sm| ≤ 1002 / 1000 * u * s := by
    refine ht.trans ?_
    have := mul_le_mul_of_nonneg_left qb hu
    linear_combination this
  have tot := (abs_sub_le sh (L / sm) s).trans (add_le_add r2 ((abs_sub_le (L / sm) s' s).trans (add_le_add q' shift)))
  refine tot.trans ?_
  have h1 : 0 ≤ u * s := mul_nonneg hu t0.le
  have h2 : 0 ≤ u * (s * (1 - s)) := mul_nonneg hu (mul_nonneg t0.le (by linarith))
  linarith

/-- The local coordinate `(t - t_i)/h_i - 1` (or `(x - x_j)/g_j - 1`): a rounded difference, a held half width, a
rounded quotient and difference. `E u` bounds the error of `t`. -/
theorem coordinate_error {t t0 h th hh d q xi E : ℝ} (hp : 0 < h) (E0 : 0 ≤ E) (ht : |th - t| ≤ E * u)
    (hE : E * u ≤ h / 10 ^ 6) (inside : |(t - t0) / h - 1| ≤ 1 + 1 / 10 ^ 5) (hhh : |hh - h| ≤ u * h)
    (hd : |d - (th - t0)| ≤ u * |th - t0|) (hq : |q - d / hh| ≤ u * |d / hh|) (hxi : |xi - (q - 1)| ≤ u * |q - 1|) :
    |xi - ((t - t0) / h - 1)| ≤ (E / h + 901 / 100) * u := by
  have hu := u_nonneg
  have us : u ≤ 1 / 10 ^ 15 := by unfold u; norm_num
  set z := (t - t0) / h with hz
  have zb : |z| ≤ 2 + 1 / 10 ^ 5 := by
    have := abs_sub_abs_le_abs_sub z 1
    rw [abs_one] at this
    linarith
  set e := (th - t) / h with he
  have eb : |e| ≤ E / h * u := by
    rw [he, abs_div, abs_of_pos hp, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right ht hp.le
  have e6 : E / h * u ≤ 1 / 10 ^ 6 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hp]; linarith
  have tz : th - t0 = h * (z + e) := by rw [hz, he]; field_simp; ring
  set d1 := (d - (th - t0)) / h with hd1
  have d1b : |d1| ≤ u * |z + e| := by
    rw [hd1, abs_div, abs_of_pos hp, div_le_iff₀ hp]
    refine hd.trans (le_of_eq ?_)
    rw [tz, abs_mul, abs_of_pos hp]; ring
  have de : d = h * (z + e + d1) := by rw [hd1]; field_simp; rw [hz, he]; field_simp; ring
  obtain ⟨g1, g2⟩ := abs_le.1 hhh
  have uh := mul_le_mul_of_nonneg_right us hp.le
  have hh0 : 0 < hh := by linarith
  have ze : |z + e| ≤ 2 + 2 / 10 ^ 5 := (abs_add_le _ _).trans (by linarith [eb.trans e6])
  have d1s : |d1| ≤ u * (2 + 2 / 10 ^ 5) := d1b.trans (mul_le_mul_of_nonneg_left ze hu)
  -- the quotient by the held half width
  have quo : |d / hh - (z + e + d1)| ≤ u * (201 / 100) := by
    have e1 : d / hh - (z + e + d1) = (z + e + d1) * ((h - hh) / hh) := by rw [de]; field_simp; try ring
    have r1 : |(h - hh) / hh| ≤ u * (1 + 1 / 10 ^ 6) := by
      rw [abs_div, abs_of_pos hh0, abs_sub_comm, div_le_iff₀ hh0]
      refine hhh.trans ?_
      have h1 : h ≤ (1 + 1 / 10 ^ 6) * hh := by linarith
      have := mul_le_mul_of_nonneg_left h1 hu
      linear_combination this
    have s1 : |z + e + d1| ≤ 2 + 3 / 10 ^ 5 := by
      refine (abs_add_le _ _).trans ?_
      have : u * (2 + 2 / 10 ^ 5) ≤ 1 / 10 ^ 5 := by linarith
      linarith
    rw [e1, abs_mul]
    refine (mul_le_mul s1 r1 (abs_nonneg _) (by norm_num)).trans ?_
    have := mul_le_mul_of_nonneg_left (show (2 + 3 / 10 ^ 5) * (1 + 1 / 10 ^ 6) ≤ (201 / 100 : ℝ) by norm_num) hu
    linear_combination this
  have dh : |d / hh| ≤ 2 + 4 / 10 ^ 5 := by
    have h1 := abs_sub_abs_le_abs_sub (d / hh) (z + e + d1)
    have h2 : |z + e + d1| ≤ 2 + 3 / 10 ^ 5 := by
      refine (abs_add_le _ _).trans ?_
      have : u * (2 + 2 / 10 ^ 5) ≤ 1 / 10 ^ 5 := by linarith
      linarith
    have : u * (201 / 100) ≤ 1 / 10 ^ 5 := by linarith
    linarith
  have qb : |q - d / hh| ≤ u * (2 + 4 / 10 ^ 5) := hq.trans (mul_le_mul_of_nonneg_left dh hu)
  have q1 : |q - 1| ≤ 1 + 1 / 10 ^ 4 := by
    have a : q - 1 = (z - 1) + (e + d1 + (d / hh - (z + e + d1)) + (q - d / hh)) := by ring
    rw [a]
    refine (abs_add_le _ _).trans ?_
    have b : |e + d1 + (d / hh - (z + e + d1)) + (q - d / hh)| ≤ 2 / 10 ^ 6 := by
      refine (abs_add_le _ _).trans (le_trans (add_le_add ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add (eb.trans e6) d1s)) quo)) qb) ?_)
      linarith
    linarith
  have last : |xi - (q - 1)| ≤ u * (1 + 1 / 10 ^ 4) := hxi.trans (mul_le_mul_of_nonneg_left q1 hu)
  have split : xi - (z - 1) = (xi - (q - 1)) + (q - d / hh) + (d / hh - (z + e + d1)) + d1 + e := by ring
  rw [split]
  refine (abs_add_le _ _).trans (le_trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add last qb)) quo)) d1s)) eb) ?_)
  have : (1 + 1 / 10 ^ 4) + (2 + 4 / 10 ^ 5) + 201 / 100 + (2 + 2 / 10 ^ 5) ≤ (901 / 100 : ℝ) := by norm_num
  have := mul_le_mul_of_nonneg_left this hu
  linear_combination this

end holds.enclosures.HoldQuotients

#print axioms holds.enclosures.HoldQuotients.radius_full
#print axioms holds.enclosures.HoldQuotients.quotient_shift
#print axioms holds.enclosures.HoldQuotients.angle_full
#print axioms holds.enclosures.HoldQuotients.arc_second
#print axioms holds.enclosures.HoldQuotients.t_error
#print axioms holds.enclosures.HoldQuotients.s_error
#print axioms holds.enclosures.HoldQuotients.coordinate_error
