import Audit.Common.HoldPieceNode

/-!
# `holds/enclosures.py`, `cell_errors`: from one held node to its local coordinates (the ring, the coordinates, the sum `S'`)

Page: `holds/enclosures.md`, section `cell_errors`, "Where S and S' come from", steps 2, 3 and 6.

* `inner_node_sharp`: with the node error `18.015 u` the inner variable has the error that `node_chain` asks, without
  the factor `1 + 2u` of `inner_node`.
* `ringM`, `ringN`: `M_i = max t(1-t)` and `N_i = max min(t, 1-t)` of the ring; `ring_t`, `ring_s`: the three cases of
  step 6; `near_ring`: a point within `10^-5` of a half width of the ring satisfies what these ask (that a node which passes
  the test of line 707 is such a point is by hand, page, step 4).
* `quotient_held`: `x = z / rr` from the held radius is off by `3.01 u` from the quotient of the held point.
* `coordinate_t`, `coordinate_s`, `coordinate_eta`: **from the operations of one node to the local coordinates** of the
  mesh cell. The radius is the one of `node_chain` (within `31.91 u`).
* `box_local`: the sum `S'` of step 3 for a node of a box.

Taken from the page and not derived here: the fields of `NodeFacts` (by `node_chain`, which gives the radius and the
quotients), `t_{i+1} - t_i <= M_i` (by (D2)), and `E u <= h / 10^6` (by (D2)).
-/

open NSOrbit NSOrbit.KitFloat

namespace holds.enclosures.HoldQuotients

/-- **The inner variable**, with the node error `18.015 u`: `kh = fl (sh * g2 + mid)`, the product exact. With
`g = 2 g2 = d' - c'` this is the hypothesis `hk` of `node_chain`. -/
theorem inner_node_sharp {s sh g2 mid k kh : ℝ} (g0 : 0 ≤ g2) (hs : |sh - s| ≤ 18015 / 1000 * u)
    (hk : k = s * g2 + mid) (k0 : 0 ≤ k) (hv : |kh - (sh * g2 + mid)| ≤ u * |sh * g2 + mid|) :
    |kh - k| ≤ (901 / 100 * (2 * g2) + k) * u := by
  have hu := u_nonneg
  have us : u ≤ 1 / 10 ^ 15 := by unfold u; norm_num
  have e1 : |sh * g2 + mid - k| ≤ 18015 / 1000 * u * g2 := by
    have e : sh * g2 + mid - k = (sh - s) * g2 := by rw [hk]; ring
    rw [e, abs_mul, abs_of_nonneg g0]
    exact mul_le_mul_of_nonneg_right hs g0
  have e2 : |sh * g2 + mid| ≤ k + 18015 / 1000 * u * g2 := by
    have := abs_sub_abs_le_abs_sub (sh * g2 + mid) k
    rw [abs_of_nonneg k0] at this
    linarith
  have t := (abs_sub_le kh (sh * g2 + mid) k).trans
    (add_le_add (hv.trans (mul_le_mul_of_nonneg_left e2 hu)) e1)
  have a := mul_le_mul_of_nonneg_right (show 18015 / 1000 * u + 18015 / 1000 ≤ 901 / 100 * 2 by linarith)
    (mul_nonneg hu g0)
  linarith

/-! ## The ring -/

/-- `M_i`: the largest `t (1 - t)` on `[ti, tj]`. -/
noncomputable def ringM (ti tj : ℝ) : ℝ :=
  if tj ≤ 1 / 2 then tj * (1 - tj) else if 1 / 2 ≤ ti then ti * (1 - ti) else 1 / 4

/-- `N_i`: the largest `min t (1 - t)` on `[ti, tj]`. -/
noncomputable def ringN (ti tj : ℝ) : ℝ := if tj ≤ 1 / 2 then tj else if 1 / 2 ≤ ti then 1 - ti else 1 / 2

lemma ringM_le_ringN {ti tj : ℝ} (t0 : 0 ≤ ti) (ij : ti ≤ tj) (t1 : tj ≤ 1) :
    0 ≤ ringM ti tj ∧ ringM ti tj ≤ ringN ti tj := by
  unfold ringM ringN
  split_ifs with a b
  · exact ⟨mul_nonneg (t0.trans ij) (by linarith), by nlinarith only [sq_nonneg tj]⟩
  · exact ⟨mul_nonneg t0 (by linarith), by nlinarith only [b, ij, t1]⟩
  · exact ⟨by norm_num, by norm_num⟩

/-- **Step 6, the form with `t`** (ring with `t_{i+1} <= 1/2`). -/
theorem ring_t {ti tj t : ℝ} (t0 : 0 ≤ ti) (ij : ti ≤ tj) (half : tj ≤ 1 / 2)
    (tau : t * (1 - t) ≤ (1 + 1 / 10 ^ 5) * ringM ti tj) (tb : t ≤ (1 + 1 / 10 ^ 5) * ringN ti tj) :
    371 / 10 * (t * (1 - t)) + 201 / 100 * t ≤ 371 / 10 * ringM ti tj + 4 * ringN ti tj := by
  obtain ⟨m0, mn⟩ := ringM_le_ringN t0 ij (show tj ≤ 1 by linarith)
  exact ring_form tau (by linarith) mn m0

/-- **Step 6, the form with `s = 1 - t`** (ring with `t_{i+1} > 1/2`). If the ring holds `1/2`, no bound for `s` is
needed: `37.1 s (1-s) + 3.01 s <= 11.1`. -/
theorem ring_s {ti tj s : ℝ} (t0 : 0 ≤ ti) (ij : ti ≤ tj) (t1 : tj ≤ 1) (half : ¬tj ≤ 1 / 2)
    (tau : s * (1 - s) ≤ (1 + 1 / 10 ^ 5) * ringM ti tj)
    (sb : 1 / 2 ≤ ti → s ≤ (1 + 1 / 10 ^ 5) * ringN ti tj) :
    371 / 10 * (s * (1 - s)) + 301 / 100 * s ≤ 371 / 10 * ringM ti tj + 4 * ringN ti tj := by
  obtain ⟨m0, mn⟩ := ringM_le_ringN t0 ij t1
  by_cases h : 1 / 2 ≤ ti
  · exact ring_form tau (by have := sb h; have := mn; have := m0; linarith) mn m0
  · have eM : ringM ti tj = 1 / 4 := by unfold ringM; rw [if_neg half, if_neg h]
    have eN : ringN ti tj = 1 / 2 := by unfold ringN; rw [if_neg half, if_neg h]
    rw [eM, eN]
    nlinarith only [sq_nonneg (s - 4011 / 7420)]

/-- **A point near the ring** (within `10^-5` of a half width; the test of line 707 allows `10^-6` for the computed
local coordinate) has `t (1-t)`, `t` and `1 - t`
within the factor `1 + 10^-5` of the bounds of the ring. `width`: `t_{i+1} - t_i <= M_i`. -/
theorem near_ring {ti tj t : ℝ} (t0 : 0 ≤ ti) (ij : ti < tj) (t1 : tj ≤ 1) (width : tj - ti ≤ ringM ti tj)
    (lo : ti - (tj - ti) / 2 / 10 ^ 5 ≤ t) (hi : t ≤ tj + (tj - ti) / 2 / 10 ^ 5) (a0 : 0 ≤ t) (a1 : t ≤ 1) :
    t * (1 - t) ≤ (1 + 1 / 10 ^ 5) * ringM ti tj ∧ (tj ≤ 1 / 2 → t ≤ (1 + 1 / 10 ^ 5) * ringN ti tj) ∧
      (1 / 2 ≤ ti → 1 - t ≤ (1 + 1 / 10 ^ 5) * ringN ti tj) := by
  obtain ⟨m0, _⟩ := ringM_le_ringN t0 ij.le t1
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · -- the nearest point `c` of the ring
    set c := max ti (min t tj) with hc
    have c1 : ti ≤ c := le_max_left _ _
    have c2 : c ≤ tj := max_le ij.le (min_le_right _ _)
    have dist : |t - c| ≤ (tj - ti) / 2 / 10 ^ 5 := by
      rcases le_total t ti with a | a
      · have e : c = ti := by rw [hc]; exact max_eq_left ((min_le_left _ _).trans a)
        rw [e, abs_le]; constructor <;> linarith
      · rcases le_total t tj with b | b
        · have e : c = t := by rw [hc, min_eq_left b]; exact max_eq_right a
          rw [e, sub_self, abs_zero]; linarith
        · have e : c = tj := by rw [hc, min_eq_right b]; exact max_eq_right ij.le
          rw [e, abs_le]; constructor <;> linarith
    have big : c * (1 - c) ≤ ringM ti tj := by
      unfold ringM
      split_ifs with h h'
      · nlinarith only [mul_nonneg (sub_nonneg.2 c2) (show 0 ≤ 1 - tj - c by linarith)]
      · nlinarith only [mul_nonneg (sub_nonneg.2 c1) (show 0 ≤ c + ti - 1 by linarith)]
      · nlinarith only [sq_nonneg (c - 1 / 2)]
    have slope : t * (1 - t) - c * (1 - c) ≤ |t - c| := by
      have e : t * (1 - t) - c * (1 - c) = (t - c) * (1 - t - c) := by ring
      have c0 : 0 ≤ c := t0.trans c1
      have b : |1 - t - c| ≤ 1 := by rw [abs_le]; constructor <;> linarith [c2.trans t1]
      rw [e]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) b
    linarith
  · have e : ringN ti tj = tj := by unfold ringN; rw [if_pos h]
    rw [e]; linarith
  · have nh : ¬tj ≤ 1 / 2 := fun k => by linarith
    have e : ringN ti tj = 1 - ti := by unfold ringN; rw [if_neg nh, if_pos h]
    rw [e]; linarith

/-! ## The quotient from the held radius -/

/-- `x = fl (z / fl (sqrt (fl (fl (y^2) + fl (z^2)))))` against the quotient of the held point `(y, z)`: `3.01 u`. -/
theorem quotient_held {y z a b s rr xr : ℝ} (z0 : 0 ≤ z) (pos : 0 < y ^ 2 + z ^ 2)
    (ha : |a - y * y| ≤ u * |y * y|) (hb : |b - z * z| ≤ u * |z * z|) (hs : |s - (a + b)| ≤ u * |a + b|)
    (hr : |rr - Real.sqrt s| ≤ u * Real.sqrt s) (hx : |xr - z / rr| ≤ u * |z / rr|) :
    |xr - z / Real.sqrt (y ^ 2 + z ^ 2)| ≤ 301 / 100 * u := by
  have hu := u_nonneg
  have us : u ≤ 1 / 10 ^ 15 := by unfold u; norm_num
  set Q := y ^ 2 + z ^ 2 with hQ
  rw [abs_of_nonneg (mul_self_nonneg y)] at ha
  rw [abs_of_nonneg (mul_self_nonneg z)] at hb
  have ab : |(a + b) - Q| ≤ u * Q := by
    have e : (a + b) - Q = (a - y * y) + (b - z * z) := by rw [hQ]; ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add ha hb).trans (le_of_eq ?_))
    rw [hQ]; ring
  have abb : |a + b| ≤ (1 + u) * Q := by
    have := abs_sub_abs_le_abs_sub (a + b) Q
    rw [abs_of_nonneg pos.le] at this
    linarith
  have sQ : |s - Q| ≤ (2 * u + u * u) * Q := by
    refine (abs_sub_le s (a + b) Q).trans ((add_le_add (hs.trans (mul_le_mul_of_nonneg_left abb hu)) ab).trans
      (le_of_eq ?_))
    ring
  set q := Real.sqrt Q with hq
  set t := Real.sqrt s with ht
  have q0 : 0 < q := Real.sqrt_pos.2 pos
  have q2 : q ^ 2 = Q := Real.sq_sqrt pos.le
  have uu := mul_le_mul_of_nonneg_left us hu
  have low : (1 - 3 * u) * q ≤ t := by
    refine Real.le_sqrt_of_sq_le ?_
    have a1 := (abs_le.1 sQ).1
    have a2 : (1 - 3 * u) ^ 2 ≤ 1 - (2 * u + u * u) := by
      have := mul_le_mul_of_nonneg_left (show 10 * u ≤ 4 by linarith) hu
      linarith
    have a3 := mul_le_mul_of_nonneg_right a2 pos.le
    have e : ((1 - 3 * u) * q) ^ 2 = (1 - 3 * u) ^ 2 * Q := by rw [mul_pow, q2]
    rw [e]; linarith
  have t0 : 0 < t := lt_of_lt_of_le (mul_pos (by linarith) q0) low
  have s0 : 0 ≤ s := by
    have h := Real.sqrt_pos.1 (ht ▸ t0)
    exact h.le
  have t2 : t ^ 2 = s := Real.sq_sqrt s0
  have tq : |t - q| ≤ 1001 / 1000 * u * q := by
    have e : |t - q| * (t + q) = |s - Q| := by
      have : (t - q) * (t + q) = s - Q := by rw [← t2, ← q2]; ring
      rw [← this, abs_mul, abs_of_nonneg (add_nonneg t0.le q0.le)]
    have sum : (2 - 3 * u) * q ≤ t + q := by linarith
    have k := (mul_le_mul_of_nonneg_left sum (abs_nonneg (t - q))).trans (e.le.trans sQ)
    have c : (2 * u + u * u) ≤ 1001 / 1000 * u * (2 - 3 * u) := by
      have := mul_le_mul_of_nonneg_left (show 5000 * u ≤ 1 by linarith) hu
      linarith
    have d := mul_le_mul_of_nonneg_right c pos.le
    refine le_of_mul_le_mul_right (k.trans (d.trans (le_of_eq ?_)))
      (mul_pos (show 0 < 2 - 3 * u by linarith) q0)
    rw [← q2]; ring
  have rq : |rr - q| ≤ 2003 / 1000 * u * q := by
    have tb : t ≤ (1 + 2 * u) * q := by
      have h1 := (abs_le.1 tq).2
      have := mul_le_mul_of_nonneg_right (show 1001 / 1000 * u ≤ 2 * u by linarith) q0.le
      linarith
    refine (abs_sub_le rr t q).trans ((add_le_add (hr.trans (mul_le_mul_of_nonneg_left tb hu)) tq).trans ?_)
    have h1 := mul_le_mul_of_nonneg_right
      (show u * (1 + 2 * u) + 1001 / 1000 * u ≤ 2003 / 1000 * u by
        have := mul_le_mul_of_nonneg_left (show 1000 * u ≤ 1 by linarith) hu
        linarith) q0.le
    linarith
  have rlow : (1 - 3 * u) * q ≤ rr := by
    have h1 := (abs_le.1 rq).1
    have := mul_le_mul_of_nonneg_right (show 2003 / 1000 * u ≤ 3 * u by linarith) q0.le
    linarith
  have rp : 0 < rr := lt_of_lt_of_le (mul_pos (by linarith) q0) rlow
  have zq : z ≤ q := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [hQ]; linarith [sq_nonneg y]
  have w1 : z / q ≤ 1 := (div_le_one q0).2 zq
  have w0 : 0 ≤ z / q := div_nonneg z0 q0.le
  have d1 : |z / rr - z / q| ≤ 2004 / 1000 * u := by
    have e : z / rr - z / q = (z / q) * ((q - rr) / rr) := by field_simp
    rw [e, abs_mul, abs_of_nonneg w0, abs_div, abs_of_pos rp, abs_sub_comm]
    have h1 : |rr - q| / rr ≤ 2004 / 1000 * u := by
      rw [div_le_iff₀ rp]
      refine rq.trans ?_
      have h2 := mul_le_mul_of_nonneg_left rlow (show 0 ≤ 2004 / 1000 * u by linarith)
      have h3 : 2003 / 1000 * u ≤ 2004 / 1000 * u * (1 - 3 * u) := by
        have := mul_le_mul_of_nonneg_left (show 10000 * u ≤ 1 by linarith) hu
        linarith
      have h4 := mul_le_mul_of_nonneg_right h3 q0.le
      linarith
    exact (mul_le_of_le_one_left (div_nonneg (abs_nonneg _) rp.le) w1).trans h1
  have b1 : |z / rr| ≤ 1 + 2004 / 1000 * u := by
    have := abs_sub_abs_le_abs_sub (z / rr) (z / q)
    rw [abs_of_nonneg w0] at this
    linarith
  refine (abs_sub_le xr (z / rr) (z / q)).trans ((add_le_add (hx.trans (mul_le_mul_of_nonneg_left b1 hu)) d1).trans ?_)
  have := mul_le_mul_of_nonneg_left (show 1000 * u ≤ 1 by linarith) hu
  linarith

/-! ## From the operations of one node to the local coordinates -/

/-- **The coordinate in `t`** of a ring with `t_{i+1} <= 1/2`: `R` the exact radius of the node, `Rh` the held one
before rounding (`node_chain`), `rr` the rounded radius, `sm = fl (rr + L)`, `th = fl (rr / sm)`,
`xi = fl (fl (fl (th - t_i) / hh) - 1)`. Then `|xi - exact| <= ((37.1 M + 4 N) / h + 9.01) u`. -/
theorem coordinate_t {ti tj R L y z a b s rr sm th hh d q xi : ℝ} (R0 : 0 < R) (L0 : 0 < L)
    (t0 : 0 ≤ ti) (ij : ti < tj) (half : tj ≤ 1 / 2) (width : tj - ti ≤ ringM ti tj)
    (close : |Real.sqrt (y ^ 2 + z ^ 2) - R| ≤ 3191 / 100 * u * R)
    (ha : |a - y * y| ≤ u * |y * y|) (hb : |b - z * z| ≤ u * |z * z|) (hs : |s - (a + b)| ≤ u * |a + b|)
    (hr : |rr - Real.sqrt s| ≤ u * Real.sqrt s)
    (hsm : |sm - (rr + L)| ≤ u * |rr + L|) (hth : |th - rr / sm| ≤ u * |rr / sm|)
    (inside : |(R / (R + L) - ti) / ((tj - ti) / 2) - 1| ≤ 1 + 1 / 10 ^ 5)
    (small : (371 / 10 * ringM ti tj + 4 * ringN ti tj) * u ≤ (tj - ti) / 2 / 10 ^ 6)
    (hhh : |hh - (tj - ti) / 2| ≤ u * ((tj - ti) / 2)) (hd : |d - (th - ti)| ≤ u * |th - ti|)
    (hq : |q - d / hh| ≤ u * |d / hh|) (hxi : |xi - (q - 1)| ≤ u * |q - 1|) :
    |xi - ((R / (R + L) - ti) / ((tj - ti) / 2) - 1)|
      ≤ ((371 / 10 * ringM ti tj + 4 * ringN ti tj) / ((tj - ti) / 2) + 901 / 100) * u := by
  have hp : 0 < (tj - ti) / 2 := by linarith
  have t1 : tj ≤ 1 := by linarith
  have hR := radius_rounded R0 close ha hb hs hr
  have te := t_error R0 L0 hR hsm hth
  set t := R / (R + L) with ht
  have SR : 0 < R + L := by linarith
  have a0 : 0 ≤ t := (div_pos R0 SR).le
  have a1 : t ≤ 1 := by rw [ht, div_le_one SR]; linarith
  have inside' := abs_le.1 inside
  have l1 : ti - (tj - ti) / 2 / 10 ^ 5 ≤ t := by
    have h1 : -(1 / 10 ^ 5) ≤ (t - ti) / ((tj - ti) / 2) := by linarith [inside'.1]
    rw [le_div_iff₀ hp] at h1; linarith
  have l2 : t ≤ tj + (tj - ti) / 2 / 10 ^ 5 := by
    have h1 : (t - ti) / ((tj - ti) / 2) ≤ 2 + 1 / 10 ^ 5 := by linarith [inside'.2]
    rw [div_le_iff₀ hp] at h1; linarith
  obtain ⟨tau, tb, _⟩ := near_ring t0 ij t1 width l1 l2 a0 a1
  have E := ring_t t0 ij.le half tau (tb half)
  obtain ⟨m0, mn⟩ := ringM_le_ringN t0 ij.le t1
  have et := te.trans (mul_le_mul_of_nonneg_right E u_nonneg)
  have E0 : 0 ≤ 371 / 10 * ringM ti tj + 4 * ringN ti tj := by linarith
  exact coordinate_error hp E0 et small inside hhh hd hq hxi

/-- **The coordinate in `t`** of a ring with `t_{i+1} > 1/2`, in the form with `s`: `sh = fl (L / sm)`, the knot
`s0 = 1 - t_{i+1}` (exact, as `t_{i+1} >= 1/2`), `xi = fl (1 - fl (fl (sh - s0) / hh))`. -/
theorem coordinate_s {ti tj R L y z a b s rr sm sh hh d q xi : ℝ} (R0 : 0 < R) (L0 : 0 < L)
    (t0 : 0 ≤ ti) (ij : ti < tj) (t1 : tj ≤ 1) (half : ¬tj ≤ 1 / 2) (width : tj - ti ≤ ringM ti tj)
    (close : |Real.sqrt (y ^ 2 + z ^ 2) - R| ≤ 3191 / 100 * u * R)
    (ha : |a - y * y| ≤ u * |y * y|) (hb : |b - z * z| ≤ u * |z * z|) (hs : |s - (a + b)| ≤ u * |a + b|)
    (hr : |rr - Real.sqrt s| ≤ u * Real.sqrt s)
    (hsm : |sm - (rr + L)| ≤ u * |rr + L|) (hsh : |sh - L / sm| ≤ u * |L / sm|)
    (inside : |(L / (R + L) - (1 - tj)) / ((tj - ti) / 2) - 1| ≤ 1 + 1 / 10 ^ 5)
    (small : (371 / 10 * ringM ti tj + 4 * ringN ti tj) * u ≤ (tj - ti) / 2 / 10 ^ 6)
    (hhh : |hh - (tj - ti) / 2| ≤ u * ((tj - ti) / 2)) (hd : |d - (sh - (1 - tj))| ≤ u * |sh - (1 - tj)|)
    (hq : |q - d / hh| ≤ u * |d / hh|) (hxi : |xi - (1 - q)| ≤ u * |1 - q|) :
    |xi - (1 - (L / (R + L) - (1 - tj)) / ((tj - ti) / 2))|
      ≤ ((371 / 10 * ringM ti tj + 4 * ringN ti tj) / ((tj - ti) / 2) + 901 / 100) * u := by
  have hp : 0 < (tj - ti) / 2 := by linarith
  have hR := radius_rounded R0 close ha hb hs hr
  have se := s_error R0 L0 hR hsm hsh
  set w := L / (R + L) with hw
  have SR : 0 < R + L := by linarith
  have a0 : 0 ≤ w := (div_pos L0 SR).le
  have a1 : w ≤ 1 := by rw [hw, div_le_one SR]; linarith
  have inside' := abs_le.1 inside
  have l1 : (1 - tj) - (tj - ti) / 2 / 10 ^ 5 ≤ w := by
    have h1 : -(1 / 10 ^ 5) ≤ (w - (1 - tj)) / ((tj - ti) / 2) := by linarith [inside'.1]
    rw [le_div_iff₀ hp] at h1; linarith
  have l2 : w ≤ (1 - ti) + (tj - ti) / 2 / 10 ^ 5 := by
    have h1 : (w - (1 - tj)) / ((tj - ti) / 2) ≤ 2 + 1 / 10 ^ 5 := by linarith [inside'.2]
    rw [div_le_iff₀ hp] at h1; linarith
  -- the point `1 - w` of the ring
  obtain ⟨tau, _, sb⟩ := near_ring (t := 1 - w) t0 ij t1 width (by linarith) (by linarith) (by linarith)
    (by linarith)
  have tau' : w * (1 - w) ≤ (1 + 1 / 10 ^ 5) * ringM ti tj := by
    have e : (1 - w) * (1 - (1 - w)) = w * (1 - w) := by ring
    rwa [e] at tau
  have E := ring_s t0 ij.le t1 half tau' (fun h => by have := sb h; rwa [sub_sub_cancel] at this)
  obtain ⟨m0, mn⟩ := ringM_le_ringN t0 ij.le t1
  have es := se.trans (mul_le_mul_of_nonneg_right E u_nonneg)
  have E0 : 0 ≤ 371 / 10 * ringM ti tj + 4 * ringN ti tj := by linarith
  have h := coordinate_error (xi := -xi) (q := q) (d := d) (hh := hh) hp E0 es small inside hhh hd hq (by
    have e : -xi - (q - 1) = -(xi - (1 - q)) := by ring
    rw [e, abs_neg, abs_sub_comm q 1]; exact hxi)
  have e : -xi - ((w - (1 - tj)) / ((tj - ti) / 2) - 1) = -(xi - (1 - (w - (1 - tj)) / ((tj - ti) / 2))) := by
    ring
  rwa [e, abs_neg] at h

/-- **The coordinate in `x`**: `x` the exact `z / R`, `xh` the quotient of the held point (`node_chain`, with `Q` the
other quotient), `xr` the computed quotient (`quotient_held`), `g` the half width with `Q <= q (1 + 10^-6)` on the
cell. Then `|eta - exact| <= ((38.4 q + 3.01) / g + 9.01) u`. -/
theorem coordinate_eta {x xh xr Q qj x0 g gh d q eta : ℝ} (h1 : |xh - x| ≤ 383 / 10 * u * Q)
    (h2 : |xr - xh| ≤ 301 / 100 * u) (hQ : Q ≤ (1 + 1 / 10 ^ 6) * qj) (q0 : 0 ≤ qj) (hp : 0 < g)
    (inside : |(x - x0) / g - 1| ≤ 1 + 1 / 10 ^ 5) (small : (384 / 10 * qj + 301 / 100) * u ≤ g / 10 ^ 6)
    (hgh : |gh - g| ≤ u * g) (hd : |d - (xr - x0)| ≤ u * |xr - x0|) (hq : |q - d / gh| ≤ u * |d / gh|)
    (heta : |eta - (q - 1)| ≤ u * |q - 1|) :
    |eta - ((x - x0) / g - 1)| ≤ ((384 / 10 * qj + 301 / 100) / g + 901 / 100) * u := by
  have E0 : 0 ≤ 384 / 10 * qj + 301 / 100 := by linarith
  exact coordinate_error hp E0 (quotient_cell h1 h2 hQ q0) small inside hgh hd hq heta

/-! ## Step 3: the sum `S'` of a box -/

/-- **A node of a box**: the held point is off by `E1 u`, `E2 u` with `E1 + E2 <= 65.8 D` (`box_shift`), each local
coordinate is computed as in `box_coordinate`. Then `d (d+1)/2 * 1.0002` times the sum of the two errors is at most
`S' = d (d+1) (80 D/h + 6) u`. `small` is (D3). -/
theorem box_local {r rh r1 z zh z1 width D E1 E2 d1 f q1 xi d2 q2 eta deg : ℝ} (wp : 0 < width) (wD : width ≤ D)
    (deg1 : 1 ≤ deg) (small : deg * (deg + 1) * (80 * (D / width) + 6) * u ≤ 9 / 10 ^ 10)
    (E10 : 0 ≤ E1) (E20 : 0 ≤ E2) (sum : E1 + E2 ≤ 658 / 10 * D)
    (hr : |rh - r| ≤ E1 * u) (hz : |zh - z| ≤ E2 * u)
    (inr : |2 * (r - r1) / width - 1| ≤ 1 + 1 / 10 ^ 5) (inz : |2 * (z - z1) / width - 1| ≤ 1 + 1 / 10 ^ 5)
    (hf : |f - 2 / width| ≤ u * |2 / width|)
    (hd1 : |d1 - (rh - r1)| ≤ u * |rh - r1|) (hq1 : |q1 - d1 * f| ≤ u * |d1 * f|)
    (hxi : |xi - (q1 - 1)| ≤ u * |q1 - 1|)
    (hd2 : |d2 - (zh - z1)| ≤ u * |zh - z1|) (hq2 : |q2 - d2 * f| ≤ u * |d2 * f|)
    (heta : |eta - (q2 - 1)| ≤ u * |q2 - 1|) :
    deg * (deg + 1) / 2 * (10002 / 10000) *
        (|xi - (2 * (r - r1) / width - 1)| + |eta - (2 * (z - z1) / width - 1)|)
      ≤ deg * (deg + 1) * (80 * (D / width) + 6) * u := by
  have hu := u_nonneg
  have rho1 : 1 ≤ D / width := (one_le_div wp).2 wD
  have D0 : 0 < D := lt_of_lt_of_le wp wD
  have dd : 2 ≤ deg * (deg + 1) := by
    have := mul_le_mul deg1 (show 2 ≤ deg + 1 by linarith) (by norm_num) (by linarith)
    linarith
  have Du : D * u ≤ width / (8 * 10 ^ 6 * 10) := by
    have a : 2 * (80 * (D / width)) * u ≤ 9 / 10 ^ 10 := by
      refine le_trans ?_ small
      refine mul_le_mul_of_nonneg_right ?_ hu
      exact mul_le_mul dd (by linarith) (by positivity) (by positivity)
    have e : 2 * (80 * (D / width)) * u = 160 * (D * u) / width := by ring
    rw [e, div_le_iff₀ wp] at a
    linarith
  have s1 : E1 * u ≤ width / 10 ^ 6 := by
    refine (mul_le_mul_of_nonneg_right (show E1 ≤ 658 / 10 * D by linarith) hu).trans ?_
    linarith
  have s2 : E2 * u ≤ width / 10 ^ 6 := by
    refine (mul_le_mul_of_nonneg_right (show E2 ≤ 658 / 10 * D by linarith) hu).trans ?_
    linarith
  have b1 := box_coordinate wp E10 hr s1 inr hd1 hf hq1 hxi
  have b2 := box_coordinate wp E20 hz s2 inz hd2 hf hq2 heta
  have tot : |xi - (2 * (r - r1) / width - 1)| + |eta - (2 * (z - z1) / width - 1)|
      ≤ (1316 / 10 * (D / width) + 18) * u := by
    refine (add_le_add b1 b2).trans ?_
    have e : 2 * E1 / width + 9 + (2 * E2 / width + 9) = 2 * (E1 + E2) / width + 18 := by ring
    have h : 2 * (E1 + E2) / width ≤ 1316 / 10 * (D / width) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) wp.le
    rw [← add_mul, e]
    exact mul_le_mul_of_nonneg_right (by linarith) hu
  refine (mul_le_mul_of_nonneg_left tot (by positivity)).trans ?_
  have key : (10002 / 10000) * (1316 / 10 * (D / width) + 18) / 2 ≤ 80 * (D / width) + 6 := by linarith
  have := mul_le_mul_of_nonneg_left key (show 0 ≤ deg * (deg + 1) * u by positivity)
  linarith

end holds.enclosures.HoldQuotients

/-- The hypotheses on the ring can hold: the ring `[1/4, 3/8]`, whose width is at most `M = 15/64`. -/
example : (3 / 8 : ℝ) - 1 / 4 ≤ holds.enclosures.HoldQuotients.ringM (1 / 4) (3 / 8) := by
  unfold holds.enclosures.HoldQuotients.ringM
  rw [if_pos (by norm_num)]; norm_num

#print axioms holds.enclosures.HoldQuotients.inner_node_sharp
#print axioms holds.enclosures.HoldQuotients.ring_t
#print axioms holds.enclosures.HoldQuotients.ring_s
#print axioms holds.enclosures.HoldQuotients.near_ring
#print axioms holds.enclosures.HoldQuotients.quotient_held
#print axioms holds.enclosures.HoldQuotients.coordinate_t
#print axioms holds.enclosures.HoldQuotients.coordinate_s
#print axioms holds.enclosures.HoldQuotients.coordinate_eta
#print axioms holds.enclosures.HoldQuotients.box_local
