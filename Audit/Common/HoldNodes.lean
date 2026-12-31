import Mathlib
import NSOrbit.Proofs.KitFloat

/-!
# `holds/enclosures.py`, `cell_errors`: one held node, and where the nodes lie

Page: `holds/enclosures.md`, section `cell_errors`, "Why", "Where S and S' come from", steps 2 to 4. All over `ℝ`.
A rounded operation is a number with the relative error `u` (`IEEE` model).

* step 2: `outer_node`, `inner_node`, `line_value`, `arc_value`, `blend_value`;
* step 3: `box_shift`;
* step 4, "where the nodes lie": `where_radius`, `where_w`, `where_b`, `line_ratio`.
-/

open NSOrbit NSOrbit.KitFloat

namespace holds.enclosures.HoldQuotients

/-! ## Step 2: the held node -/

/-- The outer variable: `s * ((b-a)/2) + (a+b)/2`, `s` the exact Gauss node, `sh` the held one. -/
theorem outer_node {a b s sh h m p vh : ℝ} (a0 : 0 ≤ a) (ab : a ≤ b) (s1 : |s| ≤ 1) (hs : |sh - s| ≤ 18015 / 1000 * u)
    (hh : |h - (b - a) / 2| ≤ u * ((b - a) / 2)) (hm : |m - (a + b) / 2| ≤ u * ((a + b) / 2))
    (hp : |p - sh * h| ≤ u * |sh * h|) (hv : |vh - (p + m)| ≤ u * |p + m|) :
    |vh - (s * ((b - a) / 2) + (a + b) / 2)|
      ≤ (1051 / 100 * b - 950 / 100 * a + (s * ((b - a) / 2) + (a + b) / 2)) * u := by
  have hu := u_nonneg
  have us : u ≤ 1 / 10 ^ 15 := by unfold u; norm_num
  set H := (b - a) / 2 with hH
  set S := (a + b) / 2 with hS
  set v := s * H + S with hvdef
  have H0 : 0 ≤ H := by rw [hH]; linarith
  have S0 : 0 ≤ S := by rw [hS]; linarith
  have HS : H ≤ S := by rw [hH, hS]; linarith
  obtain ⟨s1l, s1u⟩ := abs_le.1 s1
  have sH : |s * H| ≤ H := by
    rw [abs_mul, abs_of_nonneg H0]; exact mul_le_of_le_one_left H0 s1
  have v0 : 0 ≤ v := by have := (abs_le.1 sH).1; rw [hvdef]; linarith
  have shb : |sh| ≤ 1001 / 1000 := by
    have := abs_sub_abs_le_abs_sub sh s
    linarith
  have hb : |h| ≤ (1 + u) * H := by
    have := abs_sub_abs_le_abs_sub h H
    rw [abs_of_nonneg H0] at this
    linarith
  have shb' : |sh| ≤ 1 + 19 * u := by
    have := abs_sub_abs_le_abs_sub sh s
    linarith
  have shh : |sh * h| ≤ (1 + 21 * u) * H := by
    rw [abs_mul]
    have := mul_le_mul shb' hb (abs_nonneg _) (by linarith)
    have h2 := mul_le_mul_of_nonneg_right (show (1 + 19 * u) * (1 + u) ≤ 1 + 21 * u by
      have := mul_le_mul_of_nonneg_left us hu; linarith) H0
    linarith
  have e1 : |sh * h - s * H| ≤ (18015 / 1000 * u * (1 + u) + u) * H := by
    have e : sh * h - s * H = (sh - s) * h + s * (h - H) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have t1 := mul_le_mul hs hb (abs_nonneg _) (by linarith)
    have t2 := mul_le_mul s1 hh (abs_nonneg _) (by norm_num)
    linear_combination t1 + t2
  have e2 : |p - sh * h| ≤ u * ((1 + 21 * u) * H) := hp.trans (mul_le_mul_of_nonneg_left shh hu)
  have e3 : |p + m - v| ≤ (18015 / 1000 * u * (1 + u) + u) * H + u * ((1 + 21 * u) * H) + u * S := by
    have e : p + m - v = (sh * h - s * H) + (p - sh * h) + (m - S) := by rw [hvdef]; ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add e1 e2)) hm)
  have pm : |p + m| ≤ v + 30 * u * (H + S) := by
    have h1 := abs_sub_abs_le_abs_sub (p + m) v
    rw [abs_of_nonneg v0] at h1
    have h2 : (18015 / 1000 * u * (1 + u) + u) * H + u * ((1 + 21 * u) * H) + u * S ≤ 30 * u * (H + S) := by
      have h3 := mul_le_mul_of_nonneg_right (show 18015 / 1000 * u * (1 + u) + u + u * (1 + 21 * u) ≤ 30 * u by
        have := mul_le_mul_of_nonneg_left us hu; linarith) H0
      have h4 := mul_le_mul_of_nonneg_right (show u ≤ 30 * u by linarith) S0
      linarith
    linarith
  have tot := (abs_sub_le vh (p + m) v).trans (add_le_add (hv.trans (mul_le_mul_of_nonneg_left pm hu)) e3)
  refine tot.trans ?_
  have eb : 1051 / 100 * b - 950 / 100 * a + v = 2001 / 100 * H + 101 / 100 * S + v := by
    rw [hH, hS]; ring
  rw [eb]
  have uu : u * u ≤ u * (1 / 10 ^ 15) := mul_le_mul_of_nonneg_left us hu
  have k1 : 18015 / 1000 * u * (1 + u) + u + u * (1 + 21 * u) + 30 * u * u ≤ 20016 / 1000 * u := by linarith
  have k2 : u + 30 * u * u ≤ 1001 / 1000 * u := by linarith
  have h5 := mul_le_mul_of_nonneg_right k1 H0
  have h6 := mul_le_mul_of_nonneg_right k2 S0
  have h7 := mul_le_mul_of_nonneg_left HS hu
  have h8 := mul_nonneg hu S0
  linarith

/-- The inner variable: half width `g2 = (d'-c')/2` and middle are exact, and so is the product (`d'-c'` is a power of
two). -/
theorem inner_node {s sh g2 mid k kh : ℝ} (g0 : 0 ≤ g2) (hs : |sh - s| ≤ 1802 / 100 * u) (hk : k = s * g2 + mid)
    (k0 : 0 ≤ k) (hv : |kh - (sh * g2 + mid)| ≤ u * |sh * g2 + mid|) :
    |kh - k| ≤ (901 / 100 * (2 * g2) * (1 + 2 * u) + k) * u := by
  have hu := u_nonneg
  have e1 : |sh * g2 + mid - k| ≤ 1802 / 100 * u * g2 := by
    have e : sh * g2 + mid - k = (sh - s) * g2 := by rw [hk]; ring
    rw [e, abs_mul, abs_of_nonneg g0]
    exact mul_le_mul_of_nonneg_right hs g0
  have e2 : |sh * g2 + mid| ≤ k + 1802 / 100 * u * g2 := by
    have := abs_sub_abs_le_abs_sub (sh * g2 + mid) k
    rw [abs_of_nonneg k0] at this
    linarith
  have := (abs_sub_le kh (sh * g2 + mid) k).trans (add_le_add (hv.trans (mul_le_mul_of_nonneg_left e2 hu)) e1)
  have := mul_nonneg (mul_nonneg hu hu) g0
  linarith

/-- A side that is a line `c v`. -/
theorem line_value {c v lh : ℝ} (h : |lh - v * c| ≤ u * |v * c|) (l0 : 0 ≤ v * c) : |lh - v * c| ≤ (v * c) * u := by
  rw [abs_of_nonneg l0] at h; linarith

/-- A side that is an arc `sqrt (c^2 - v^2)` of exact value `l`, evaluated at the held `v`: `e = c^2/l + l`. -/
theorem arc_value {c v l q1 q2 q3 lh : ℝ} (c0 : 0 < c) (v0 : 0 ≤ v) (l0 : 0 ≤ l) (hl : l ^ 2 = c ^ 2 - v ^ 2)
    (big : 4899 / 10000 * c ≤ l) (h1 : |q1 - c * c| ≤ u * |c * c|) (h2 : |q2 - v * v| ≤ u * |v * v|)
    (h3 : |q3 - (q1 - q2)| ≤ u * |q1 - q2|) (h4 : |lh - Real.sqrt q3| ≤ u * Real.sqrt q3) :
    |lh - l| ≤ 1001 / 1000 * (c ^ 2 / l + l) * u := by
  have hu := u_nonneg
  have us : u ≤ 1 / 10 ^ 15 := by unfold u; norm_num
  have lp : 0 < l := lt_of_lt_of_le (by positivity) big
  have vc : v * v ≤ c * c := by nlinarith only [hl, sq_nonneg l]
  rw [abs_of_nonneg (mul_self_nonneg c)] at h1
  rw [abs_of_nonneg (mul_self_nonneg v)] at h2
  have cc : 0 ≤ c * c := mul_self_nonneg c
  have lc : l * l ≤ c * c := by nlinarith only [hl, sq_nonneg v]
  have d1 : |(q1 - q2) - l * l| ≤ u * (c * c + v * v) := by
    have e : (q1 - q2) - l * l = (q1 - c * c) - (q2 - v * v) := by nlinarith only [hl]
    rw [e]
    refine (abs_sub _ _).trans ?_
    linarith
  have dq : |q3 - l * l| ≤ u * (c * c + v * v + l * l) + 2 * u * u * (c * c) := by
    have a1 : |q1 - q2| ≤ l * l + u * (c * c + v * v) := by
      have := abs_sub_abs_le_abs_sub (q1 - q2) (l * l)
      rw [abs_of_nonneg (mul_self_nonneg l)] at this
      linarith
    have a2 := (abs_sub_le q3 (q1 - q2) (l * l)).trans (add_le_add (h3.trans (mul_le_mul_of_nonneg_left a1 hu)) d1)
    have a3 := mul_le_mul_of_nonneg_left (show c * c + v * v ≤ 2 * (c * c) by linarith) (mul_nonneg hu hu)
    linear_combination a2 + a3
  have dq' : |q3 - l * l| ≤ u * (2 * (c * c)) + 2 * u * u * (c * c) := by
    have : c * c + v * v + l * l = 2 * (c * c) := by nlinarith only [hl]
    rw [this] at dq; exact dq
  have q30 : 0 ≤ q3 := by
    have a1 := (abs_le.1 dq').1
    have a2 : 24 / 100 * (c * c) ≤ l * l := by
      have := mul_le_mul big big (by positivity) l0
      have h9 : 0 ≤ c * c := cc
      linear_combination this + (4899 / 10000 * (4899 / 10000) - 24 / 100) * h9
    have a3 := mul_le_mul_of_nonneg_right (show u * 2 + 2 * u * u ≤ 1 / 10 by
      have := mul_le_mul_of_nonneg_left us hu; linarith) cc
    nlinarith only [a1, a2, a3, cc]
  set s := Real.sqrt q3 with hs
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have s2 : s * s = q3 := Real.mul_self_sqrt q30
  have a1 : |s - l| * (s + l) = |q3 - l * l| := by
    have e : (s - l) * (s + l) = q3 - l * l := by rw [← s2]; ring
    rw [← e, abs_mul, abs_of_nonneg (add_nonneg s0 l0)]
  have a3 : |s - l| * l ≤ u * (2 * (c * c)) + 2 * u * u * (c * c) :=
    (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)).trans (a1.le.trans dq')
  have a5 : |s - l| ≤ 9 * u * l := by
    have c4 : c * c ≤ 417 / 100 * (l * l) := by
      have := mul_le_mul big big (by positivity) l0
      have h9 : 0 ≤ c * c := cc
      linear_combination (417 / 100) * this + (417 / 100 * (4899 / 10000 * (4899 / 10000)) - 1) * h9
    have b1 : |s - l| * l ≤ (9 * u * l) * l := by
      refine a3.trans ?_
      have b2 := mul_le_mul_of_nonneg_left c4 (show 0 ≤ u * 2 + 2 * u * u from
        add_nonneg (mul_nonneg hu (by norm_num)) (mul_nonneg (mul_nonneg (by norm_num) hu) hu))
      have b3 : (u * 2 + 2 * u * u) * (417 / 100) ≤ 9 * u := by
        have := mul_le_mul_of_nonneg_left us hu; linarith
      have b4 := mul_le_mul_of_nonneg_right b3 (mul_self_nonneg l)
      linear_combination b2 + b4
    exact le_of_mul_le_mul_right b1 lp
  have sl : s ≤ (1 + 9 * u) * l := by
    have := (abs_le.1 a5).2
    linarith
  have sl' : (1 - 9 * u) * l ≤ s := by
    have := (abs_le.1 a5).1
    linarith
  have a8 : |s - l| * l ≤ u * (c * c) * (1 + 10 * u) := by
    have U0 : 0 ≤ u * (c * c) := mul_nonneg hu cc
    have b0 : |s - l| * l * (2 - 9 * u) ≤ 2 * (u * (c * c) * (1 + u)) := by
      have b : |s - l| * ((2 - 9 * u) * l) ≤ |s - l| * (s + l) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      have := b.trans (a1.le.trans dq')
      linear_combination this
    have b1 : 2 * (1 + u) ≤ (1 + 10 * u) * (2 - 9 * u) := by
      have := mul_le_mul_of_nonneg_left us hu; linarith
    have b2 := mul_le_mul_of_nonneg_left b1 U0
    have b3 : |s - l| * l * (2 - 9 * u) ≤ u * (c * c) * (1 + 10 * u) * (2 - 9 * u) := by
      linear_combination b0 + b2
    exact le_of_mul_le_mul_right b3 (by linarith)
  have a9 : |s - l| ≤ u * (c ^ 2 / l) * (1 + 10 * u) := by
    have e : u * (c ^ 2 / l) * (1 + 10 * u) * l = u * (c * c) * (1 + 10 * u) := by
      field_simp
    exact le_of_mul_le_mul_right (a8.trans_eq e.symm) lp
  have a10 : |lh - s| ≤ u * ((1 + 9 * u) * l) := h4.trans (mul_le_mul_of_nonneg_left sl hu)
  refine (abs_sub_le lh s l).trans ((add_le_add a10 a9).trans ?_)
  have X0 : 0 ≤ u * (c ^ 2 / l) := mul_nonneg hu (div_nonneg (sq_nonneg _) l0)
  have Y0 : 0 ≤ u * l := mul_nonneg hu l0
  have k1 := mul_le_mul_of_nonneg_left (show 1 + 10 * u ≤ 1001 / 1000 by linarith) X0
  have k2 := mul_le_mul_of_nonneg_left (show 1 + 9 * u ≤ 1001 / 1000 by linarith) Y0
  linear_combination k1 + k2

/-- The inner coordinate of a node, blended between the two sides in floating point, at the held sides' errors `el u`, `eh u`: the held value against
`(1-k) lo + k hi` with the exact sides at the held `v`. `G = 2 g2 = d' - c'`. -/
theorem blend_value {l h lh hh k kh d1 p w el eh G : ℝ} (l0 : 0 ≤ l) (h0 : 0 ≤ h) (l3 : l ≤ 10) (h3 : h ≤ 10)
    (el0 : 0 ≤ el) (eh0 : 0 ≤ eh) (el1 : el ≤ 100) (eh1 : eh ≤ 100) (G0 : 0 ≤ G) (G1 : G ≤ 1)
    (k0 : 0 ≤ k) (k1 : k ≤ 1) (hl : |lh - l| ≤ el * u) (hhh : |hh - h| ≤ eh * u)
    (hk : |kh - k| ≤ (901 / 100 * G + k) * u) (h1 : |d1 - (hh - lh)| ≤ u * |hh - lh|)
    (h2 : |p - d1 * kh| ≤ u * |d1 * kh|) (h3' : |w - (lh + p)| ≤ u * |lh + p|) :
    |w - ((1 - k) * l + k * h)|
      ≤ ((1 - k) * el + k * eh + 901 / 100 * G * |h - l| + 3 * k * |h - l| + ((1 - k) * l + k * h)) * u
        + 100000 * u ^ 2 := by
  have hu := u_nonneg
  have us : u ≤ 1 / 10 ^ 15 := by unfold u; norm_num
  set W := (1 - k) * l + k * h with hW
  have W0 : 0 ≤ W := add_nonneg (mul_nonneg (by linarith) l0) (mul_nonneg k0 h0)
  have W1 : W ≤ 10 := by
    have a := mul_le_mul_of_nonneg_left l3 (show 0 ≤ 1 - k by linarith)
    have b := mul_le_mul_of_nonneg_left h3 k0
    linarith
  set D := |h - l| with hD
  have D0 : 0 ≤ D := abs_nonneg _
  have D1 : D ≤ 10 := abs_le.2 ⟨by linarith, by linarith⟩
  set el' := el * u with hel
  set eh' := eh * u with heh
  have el'0 : 0 ≤ el' := mul_nonneg el0 hu
  have eh'0 : 0 ≤ eh' := mul_nonneg eh0 hu
  have ee : el' + eh' ≤ 200 * u := by
    have a := mul_le_mul_of_nonneg_right el1 hu
    have b := mul_le_mul_of_nonneg_right eh1 hu
    linarith
  have dd : |(hh - lh) - (h - l)| ≤ el' + eh' := by
    have e : (hh - lh) - (h - l) = (hh - h) - (lh - l) := by ring
    rw [e]
    exact (abs_sub _ _).trans (by linarith)
  have db : |hh - lh| ≤ D + (el' + eh') := by
    have := abs_sub_abs_le_abs_sub (hh - lh) (h - l)
    linarith
  have kk : |kh - k| ≤ 11 * u := by
    refine hk.trans (mul_le_mul_of_nonneg_right ?_ hu); linarith
  have khb : |kh| ≤ k + 11 * u := by
    have := abs_sub_abs_le_abs_sub kh k
    rw [abs_of_nonneg k0] at this
    linarith
  have hhlh : |hh - lh| ≤ 11 := by
    have h5 : 200 * u ≤ 1 := by linarith
    linarith
  set del := d1 - (hh - lh) with hdel
  have delb : |del| ≤ u * (D + (el' + eh')) := h1.trans (mul_le_mul_of_nonneg_left db hu)
  have d1b : |d1| ≤ D + 500 * u := by
    have e : d1 = (hh - lh) + del := by rw [hdel]; ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add db delb).trans ?_)
    have h5 := mul_le_mul_of_nonneg_left (show D + (el' + eh') ≤ 11 by linarith) hu
    linarith
  have prod : |d1 * kh| ≤ D * k + 1000 * u := by
    rw [abs_mul]
    have := mul_le_mul d1b khb (abs_nonneg _) (by linarith)
    have a := mul_le_mul_of_nonneg_left D1 (show 0 ≤ 11 * u by linarith)
    have b := mul_le_mul_of_nonneg_left k1 (show 0 ≤ 500 * u by linarith)
    have c := mul_le_mul_of_nonneg_left (show 5500 * u ≤ 1 by linarith) hu
    linear_combination this + a + b + c + (1000 - 110 - 500 - 1) * hu
  have split : (lh + p) - W = ((1 - k) * (lh - l) + k * (hh - h)) + ((p - d1 * kh) + d1 * (kh - k) + k * del) := by
    rw [hW, hdel]; ring
  have t1 : |(1 - k) * (lh - l) + k * (hh - h)| ≤ (1 - k) * el' + k * eh' := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (show 0 ≤ 1 - k by linarith)]
      exact mul_le_mul_of_nonneg_left hl (by linarith)
    · rw [abs_mul, abs_of_nonneg k0]; exact mul_le_mul_of_nonneg_left hhh k0
  have t2 : |(p - d1 * kh) + d1 * (kh - k) + k * del|
      ≤ u * (D * k + 1000 * u) + (D + 500 * u) * ((901 / 100 * G + k) * u) + k * (u * (D + (el' + eh'))) := by
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · exact h2.trans (mul_le_mul_of_nonneg_left prod hu)
    · rw [abs_mul]; exact mul_le_mul d1b hk (abs_nonneg _) (by linarith)
    · rw [abs_mul, abs_of_nonneg k0]; exact mul_le_mul_of_nonneg_left delb k0
  have mid : |(lh + p) - W|
      ≤ ((1 - k) * el + k * eh + 901 / 100 * G * D + 3 * k * D) * u + 20000 * u ^ 2 := by
    rw [split]
    refine (abs_add_le _ _).trans ((add_le_add t1 t2).trans ?_)
    have u2 : 0 ≤ u ^ 2 := sq_nonneg _
    have a1 : 500 * u * ((901 / 100 * G + k) * u) ≤ 6000 * u ^ 2 := by
      have h5 := mul_le_mul_of_nonneg_right (show 901 / 100 * G + k ≤ 11 by linarith) u2
      linear_combination 500 * h5 + 500 * u2
    have a2 : k * (u * (el' + eh')) ≤ 200 * u ^ 2 := by
      have h5 := mul_le_mul_of_nonneg_left ee hu
      have h6 : 0 ≤ u * (el' + eh') := mul_nonneg hu (add_nonneg el'0 eh'0)
      have h7 := mul_le_of_le_one_left h6 k1
      linear_combination h5 + h7
    rw [hel, heh] at a2 ⊢
    linear_combination a1 + a2 + 12800 * u2
  have last : |lh + p| ≤ W + 2000 * u := by
    have := abs_sub_abs_le_abs_sub (lh + p) W
    rw [abs_of_nonneg W0] at this
    have h5 : ((1 - k) * el + k * eh + 901 / 100 * G * D + 3 * k * D) * u + 20000 * u ^ 2
        ≤ 2000 * u := by
      have a : (1 - k) * el + k * eh ≤ 100 := by
        have x := mul_le_mul_of_nonneg_left el1 (show 0 ≤ 1 - k by linarith)
        have y := mul_le_mul_of_nonneg_left eh1 k0
        linarith
      have b : G * D ≤ 10 := (mul_le_of_le_one_left D0 G1).trans D1
      have c : k * D ≤ 10 := (mul_le_of_le_one_left D0 k1).trans D1
      have d : (1 - k) * el + k * eh + 901 / 100 * G * D + 3 * k * D ≤ 1000 := by linarith
      have e := mul_le_mul_of_nonneg_right d hu
      have f : 20000 * u ^ 2 ≤ 1000 * u := by
        have g := mul_le_mul_of_nonneg_right (show 20000 * u ≤ 1000 by linarith) hu
        linear_combination g
      linear_combination e + f
    linarith
  refine (abs_sub_le w (lh + p) W).trans ((add_le_add (h3'.trans (mul_le_mul_of_nonneg_left last hu)) mid).trans ?_)
  have u2 : 0 ≤ u ^ 2 := sq_nonneg _
  linarith

/-! ## Step 3: a node of a box -/

/-- The distance of the held point from the exact one, box of far distance `D`: the outer variable off by
`|dv| <= (10.51 b - 9.5 a + v) u`, the value `w` by `W dv` (`W` the slope of the sides) and the rounding `d u` of
`blend_value`, with the sizes of (D4). -/
theorem box_shift {D a b v dv W dw d : ℝ} (D0 : 0 ≤ D) (a0 : 0 ≤ a) (av : a ≤ v) (vb : v ≤ b) (bD : b ≤ D)
    (hdv : |dv| ≤ (1051 / 100 * b - 950 / 100 * a + v) * u) (slope : |W| * b ≤ 2 * D) (hd : d ≤ 3121 / 100 * D)
    (hdw : |dw - W * dv| ≤ (d + D / 100) * u) : |dv| + |dw| ≤ 658 / 10 * D * u := by
  have hu := u_nonneg
  have A : 1051 / 100 * b - 950 / 100 * a + v ≤ 1152 / 100 * b := by linarith
  have h1 : |dv| ≤ 1152 / 100 * b * u := hdv.trans (mul_le_mul_of_nonneg_right A hu)
  have h2 : |W * dv| ≤ 2304 / 100 * D * u := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans ?_
    have := mul_le_mul_of_nonneg_right slope (show (0 : ℝ) ≤ 1152 / 100 * u by linarith)
    linear_combination this
  have h3 : |dw| ≤ 2304 / 100 * D * u + (d + D / 100) * u := by
    have := abs_sub_abs_le_abs_sub dw (W * dv)
    linarith
  have h4 : |dv| ≤ 1152 / 100 * D * u :=
    h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bD (by norm_num)) hu)
  have h5 := mul_le_mul_of_nonneg_right hd hu
  have h6 := mul_nonneg D0 hu
  linarith

/-- The size `e` of an arc side, `c^2/l + l`, with `0.4899 c <= l <= c`: at most `2.5312 c`. So `d <= 31.21 D`. -/
theorem arc_size {c l : ℝ} (c0 : 0 < c) (big : 4899 / 10000 * c ≤ l) (le : l ≤ c) : c ^ 2 / l + l ≤ 25312 / 10000 * c := by
  have lp : 0 < l := lt_of_lt_of_le (by positivity) big
  rw [div_add' _ _ _ lp.ne', div_le_iff₀ lp]
  have := mul_nonneg (sub_nonneg.2 le) (sub_nonneg.2 big)
  have c2 : 0 ≤ c ^ 2 := sq_nonneg c
  nlinarith only [this, le, big, c0, lp, c2]

/-! ## Step 4: where the nodes lie -/

/-- The test of line 707 on the radius: `t` within `e (t_{i+1} - t_i)` of the ring, `e = 0.51 10^-6`, in units of the
inner radius (`t = r/(r+m)`), and `K = R_{i+1}/R_i <= 2`. -/
theorem where_radius {r m K e : ℝ} (r0 : 0 ≤ r) (m0 : 0 < m) (m1 : m ≤ 10 ^ 5) (K1 : 1 ≤ K) (K2 : K ≤ 2000001 / 1000000) (e0 : 0 ≤ e)
    (e1 : e ≤ 51 / 10 ^ 8)
    (lo : 1 / (1 + m) - e * (K / (K + m) - 1 / (1 + m)) ≤ r / (r + m))
    (hi : r / (r + m) ≤ K / (K + m) + e * (K / (K + m) - 1 / (1 + m))) :
    1 - 51 / 10 ^ 8 ≤ r ∧ r ≤ K * (1 + 52 / 10 ^ 8) := by
  have a : 0 < 1 + m := by linarith
  have b : 0 < K + m := by linarith
  have c : 0 < r + m := by linarith
  have width : K / (K + m) - 1 / (1 + m) = m * (K - 1) / ((K + m) * (1 + m)) := by field_simp; ring
  have dlo : 1 / (1 + m) - r / (r + m) = m * (1 - r) / ((r + m) * (1 + m)) := by field_simp; ring
  have dhi : r / (r + m) - K / (K + m) = m * (r - K) / ((r + m) * (K + m)) := by field_simp; ring
  constructor
  · rcases le_or_gt 1 r with h | h
    · have : (0 : ℝ) ≤ 51 / 10 ^ 8 := by norm_num
      linarith
    have h1 : m * (1 - r) / ((r + m) * (1 + m)) ≤ e * (m * (K - 1) / ((K + m) * (1 + m))) := by
      rw [← dlo, ← width]; linarith
    rw [← mul_div_assoc, div_le_div_iff₀ (mul_pos c a) (mul_pos b a)] at h1
    have h2 : (1 - r) * (K + m) ≤ e * (K - 1) * (r + m) := by
      have : 0 < m * (1 + m) := mul_pos m0 a
      refine le_of_mul_le_mul_right ?_ this
      linear_combination h1
    have h3 : e * (K - 1) * (r + m) ≤ e * (K + m) := by
      have h4 : (K - 1) * (r + m) ≤ K + m := by
        have h5 := mul_le_mul_of_nonneg_left (show r + m ≤ 1 + m by linarith) (show 0 ≤ K - 1 by linarith)
        have h6 : (K - 1) * (1 + m) ≤ K + m := by
          have := mul_le_mul_of_nonneg_right (show K - 2 ≤ 1 / 1000000 by linarith) m0.le
          linear_combination this + (1 / 1000000) * m1
        linarith
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h4 e0
    have := le_of_mul_le_mul_right (h2.trans h3) b
    linarith
  · rcases le_or_gt r K with h | h
    · have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 1 + 52 / 10 ^ 8 by norm_num) (show 0 ≤ K by linarith)
      linarith
    have h1 : m * (r - K) / ((r + m) * (K + m)) ≤ e * (m * (K - 1) / ((K + m) * (1 + m))) := by
      rw [← dhi, ← width]; linarith
    rw [← mul_div_assoc, div_le_div_iff₀ (mul_pos c b) (mul_pos b a)] at h1
    have h2 : (r - K) * (1 + m) ≤ e * (K - 1) * (r + m) := by
      have : 0 < m * (K + m) := mul_pos m0 b
      refine le_of_mul_le_mul_right ?_ this
      linear_combination h1
    have h3 : (r + m) ≤ r * (1 + m) := by
      have := mul_le_mul_of_nonneg_right (show 1 ≤ r by linarith) m0.le
      linarith
    have h4 : e * (K - 1) * (r + m) ≤ (e * (1000001 / 1000000) * r) * (1 + m) := by
      have h5 : (K - 1) * (r + m) ≤ (1000001 / 1000000) * (r * (1 + m)) :=
        mul_le_mul (by linarith) h3 c.le (by norm_num)
      have h6 := mul_le_mul_of_nonneg_left h5 e0
      linear_combination h6
    have h8 := le_of_mul_le_mul_right (h2.trans h4) a
    have h9 : e * (1000001 / 1000000) * r ≤ 5101 / 10 ^ 10 * r :=
      mul_le_mul_of_nonneg_right (by linarith) r0
    have h10 : r * (1 - 5101 / 10 ^ 10) ≤ K := by linarith
    have h11 := mul_le_mul_of_nonneg_right h10 (show (0 : ℝ) ≤ 1 + 52 / 10 ^ 8 by norm_num)
    have h12 : r ≤ r * (1 - 5101 / 10 ^ 10) * (1 + 52 / 10 ^ 8) := by
      have := mul_le_mul_of_nonneg_left
        (show (1 : ℝ) ≤ (1 - 5101 / 10 ^ 10) * (1 + 52 / 10 ^ 8) by norm_num) r0
      linear_combination this
    exact h12.trans h11

/-- With `v <= 0.8701 r` (line 105 of `covers.py` and the test of line 707) the other coordinate is large. -/
theorem where_w {v w r : ℝ} (v0 : 0 ≤ v) (w0 : 0 ≤ w) (r0 : 0 ≤ r) (h : v ^ 2 + w ^ 2 = r ^ 2)
    (hv : v ≤ 8701 / 10000 * r) : 4928 / 10000 * r ≤ w ∧ 5664 / 10000 * v ≤ w := by
  have h1 := pow_le_pow_left₀ v0 hv 2
  have h2 : (4928 / 10000 * r) ^ 2 ≤ w ^ 2 := by
    have := sq_nonneg r
    nlinarith only [h1, h, this]
  have h3 : (5664 / 10000 * v) ^ 2 ≤ w ^ 2 := by
    have := sq_nonneg v
    nlinarith only [h1, h, this]
  exact ⟨(sq_le_sq₀ (by positivity) w0).1 h2, (sq_le_sq₀ (by positivity) w0).1 h3⟩

/-- The outermost node `v = b - e (b - a)` bounds `b`. -/
theorem where_b {a b e r : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (e0 : 0 ≤ e) (e1 : e ≤ 3436 / 10 ^ 6)
    (hv : b - e * (b - a) ≤ 8701 / 10000 * r) (hr : r ≤ 200001 / 100000) : b ≤ 17464 / 10000 := by
  have h1 := mul_nonneg e0 a0
  have h2 := mul_le_mul_of_nonneg_right e1 b0
  linarith

/-- A side that is a line `y = c v`: `b <= 2.05 a`. `Pa`, `Pb` are the distances from the origin of the points of the
line at `a` and at `b`, `ra`, `rb` of the nodes of the corner pieces; a node is at most `e (Pb - Pa) + e * 2.00001`
from its corner. -/
theorem line_ratio {Pa Pb ra rb e : ℝ} (Pa0 : 0 ≤ Pa) (ab : Pa ≤ Pb) (e0 : 0 ≤ e) (e1 : e ≤ 3436 / 10 ^ 6)
    (ha : |ra - Pa| ≤ e * (Pb - Pa) + e * (200001 / 100000)) (hb : |rb - Pb| ≤ e * (Pb - Pa) + e * (200001 / 100000))
    (ra1 : 999999 / 1000000 ≤ ra) (rb1 : rb ≤ 200002 / 100000) : Pb ≤ 205 / 100 * Pa := by
  have Pb0 : 0 ≤ Pb := Pa0.trans ab
  have d0 : 0 ≤ Pb - Pa := sub_nonneg.2 ab
  have h1 := mul_le_mul_of_nonneg_right e1 d0
  have h2 := mul_le_mul_of_nonneg_right e1 (show (0 : ℝ) ≤ 200001 / 100000 by norm_num)
  have a1 := (abs_le.1 ha).2
  have b1 := (abs_le.1 hb).1
  have B : Pb ≤ 20139 / 10000 := by
    have h3 := mul_le_mul_of_nonneg_left (show Pb - Pa ≤ Pb by linarith) (show (0 : ℝ) ≤ 3436 / 10 ^ 6 by norm_num)
    linarith
  have A : 9895 / 10000 ≤ Pa := by
    linarith
  linarith

end holds.enclosures.HoldQuotients

#print axioms holds.enclosures.HoldQuotients.outer_node
#print axioms holds.enclosures.HoldQuotients.inner_node
#print axioms holds.enclosures.HoldQuotients.line_value
#print axioms holds.enclosures.HoldQuotients.arc_value
#print axioms holds.enclosures.HoldQuotients.blend_value
#print axioms holds.enclosures.HoldQuotients.box_shift
#print axioms holds.enclosures.HoldQuotients.arc_size
#print axioms holds.enclosures.HoldQuotients.where_radius
#print axioms holds.enclosures.HoldQuotients.where_w
#print axioms holds.enclosures.HoldQuotients.where_b
#print axioms holds.enclosures.HoldQuotients.line_ratio
