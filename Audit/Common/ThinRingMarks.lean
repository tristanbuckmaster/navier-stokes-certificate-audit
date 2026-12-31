import Audit.Common.OmittedSets

/-!
# The marks of a very thin ring: the geometric facts that `OmittedSets.thin_marks` takes as hypotheses (point DF6)

Page `defect/projected.md`, `projected_defect`, "Why", *Very thin rings*, case (c); program `defect/projected.py`,
`ring_pieces`, lines 91-99: a mark is `math.asin(v / radius)` or `math.acos(v / radius)` with `0 < v < radius`, kept
if it lies in `[start, stop]` (line 102).

`asin_point` and `acos_point`: with the quotient rounded to nearest and the library's `asin`, `acos` within a relative
`4u` (the bound that the page assumes; `Assumptions.md`, L10), the point of the mark lies on its side up to
`5.1 u rho` and `7.3 u r`. `side_apart`: the test `h_min >= 0.625` gives sides of length at least 1 (the rounded
difference is what is tested, so `5/4` itself does not follow). `marks_at_most_eight`: the count of the page, from
these facts.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace ThinRing

/-- `sin x >= x cos x` on `[0, pi/2]`. -/
lemma mul_cos_le_sin {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ Real.pi / 2) : x * Real.cos x ≤ Real.sin x := by
  rcases lt_or_eq_of_le x1 with h | h
  · have c : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h⟩
    have t := Real.le_tan x0 h
    rw [Real.tan_eq_sin_div_cos, le_div_iff₀ c] at t
    exact t
  · rw [h, Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero]; exact zero_le_one

/-- The rounded quotient: between `(1-u) v/r` and `(1+u) v/r`, and in `[0, 1]`. -/
lemma quotient_bounds (M : ArithModel) {v r : ℝ} (v0 : 0 ≤ v) (vr : v < r) (normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ v / r) :
    (1 - u) * (v / r) ≤ M.rn (v / r) ∧ M.rn (v / r) ≤ (1 + u) * (v / r) ∧ 0 ≤ M.rn (v / r) ∧ M.rn (v / r) ≤ 1 := by
  have r0 : 0 < r := lt_of_le_of_lt v0 vr
  refine ⟨rn_ge_of_normal M normal, rn_le_of_normal M normal, rn_nonneg M (div_nonneg v0 r0.le), ?_⟩
  exact rn_le_of_le M isFloat64Unbounded_one (by rw [div_le_one r0]; exact vr.le)

/-- A mark `asin (v / r)`: `r sin alpha = v` up to `5.1 u v`. -/
theorem asin_point (M : ArithModel) {v r α : ℝ} (v0 : 0 ≤ v) (vr : v < r)
    (normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ v / r)
    (lib : |α - Real.arcsin (M.rn (v / r))| ≤ 4 * u * Real.arcsin (M.rn (v / r))) :
    |r * Real.sin α - v| ≤ 51 / 10 * u * v := by
  have u0 : 0 < u := by unfold u; positivity
  have r0 : 0 < r := lt_of_le_of_lt v0 vr
  obtain ⟨lo, hi, q0, q1⟩ := quotient_bounds M v0 vr normal
  set q := M.rn (v / r) with hq
  set x := Real.arcsin q with hx
  have x0 : 0 ≤ x := Real.arcsin_nonneg.2 q0
  have x1 : x ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two q
  have x2 : x ≤ 2 := by linarith [Real.pi_le_four]
  have sx : Real.sin x = q := Real.sin_arcsin (by linarith) q1
  have cx : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], x1⟩
  set h := α - x with hh
  have hb : |h| ≤ 4 * u * x := lib
  have sq : h ^ 2 ≤ 64 * u ^ 2 := by
    have : |h| ≤ 8 * u := hb.trans (by
      have := mul_le_mul_of_nonneg_left x2 (show 0 ≤ 4 * u by positivity)
      linarith)
    have := pow_le_pow_left₀ (abs_nonneg h) this 2
    rw [sq_abs] at this
    linarith
  have key : |Real.sin α - q| ≤ q * (4 * u + 32 * u ^ 2) := by
    have e : Real.sin α - q = Real.cos x * Real.sin h - q * (1 - Real.cos h) := by
      have : α = x + h := by rw [hh]; ring
      rw [this, Real.sin_add, sx]; ring
    have c1 : 0 ≤ 1 - Real.cos h := by linarith [Real.cos_le_one h]
    have c2 : 1 - Real.cos h ≤ 32 * u ^ 2 := by
      have := Real.one_sub_sq_div_two_le_cos (x := h)
      linarith
    have s1 : |Real.cos x * Real.sin h| ≤ q * (4 * u) := by
      rw [abs_mul, abs_of_nonneg cx]
      refine (mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs.trans hb) cx).trans ?_
      have := mul_le_mul_of_nonneg_left (mul_cos_le_sin x0 x1) (show 0 ≤ 4 * u by positivity)
      rw [sx] at this
      linarith
    have s2 : |q * (1 - Real.cos h)| ≤ q * (32 * u ^ 2) := by
      rw [abs_of_nonneg (mul_nonneg q0 c1)]
      exact mul_le_mul_of_nonneg_left c2 q0
    rw [e]
    refine (abs_sub _ _).trans ?_
    linarith
  have rq_hi : r * q ≤ (1 + u) * v := by
    have := mul_le_mul_of_nonneg_left hi r0.le
    have e : r * ((1 + u) * (v / r)) = (1 + u) * v := by field_simp
    linarith
  have rq_lo : (1 - u) * v ≤ r * q := by
    have := mul_le_mul_of_nonneg_left lo r0.le
    have e : r * ((1 - u) * (v / r)) = (1 - u) * v := by field_simp
    linarith
  have a : |r * q - v| ≤ u * v := by
    rw [abs_le]; constructor <;> linarith
  have b : |r * (Real.sin α - q)| ≤ (1 + u) * v * (4 * u + 32 * u ^ 2) := by
    rw [abs_mul, abs_of_pos r0]
    refine (mul_le_mul_of_nonneg_left key r0.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right rq_hi (by positivity)
  have num : (1 + u) * (4 * u + 32 * u ^ 2) + u ≤ 51 / 10 * u := by unfold u; norm_num
  have e : r * Real.sin α - v = r * (Real.sin α - q) + (r * q - v) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add b a).trans ?_)
  have := mul_le_mul_of_nonneg_right num v0
  linarith

/-- A mark `acos (v / r)`: `r cos beta = v` up to `7.3 u r`. -/
theorem acos_point (M : ArithModel) {v r β : ℝ} (v0 : 0 ≤ v) (vr : v < r)
    (normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ v / r)
    (lib : |β - Real.arccos (M.rn (v / r))| ≤ 4 * u * Real.arccos (M.rn (v / r))) :
    |r * Real.cos β - v| ≤ 73 / 10 * u * r := by
  have u0 : 0 < u := by unfold u; positivity
  have r0 : 0 < r := lt_of_le_of_lt v0 vr
  obtain ⟨lo, hi, q0, q1⟩ := quotient_bounds M v0 vr normal
  set q := M.rn (v / r) with hq
  set x := Real.arccos q with hx
  have x0 : 0 ≤ x := Real.arccos_nonneg q
  have x1 : x ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.2 q0
  have x2 : x ≤ 15708 / 10000 := by linarith [Real.pi_lt_d4]
  have cx : Real.cos x = q := Real.cos_arccos (by linarith) q1
  set h := β - x with hh
  have hb : |h| ≤ 4 * u * (15708 / 10000) :=
    lib.trans (mul_le_mul_of_nonneg_left x2 (by positivity))
  have key : |Real.cos β - q| ≤ 4 * u * (15708 / 10000) + 32 * u ^ 2 := by
    have e : Real.cos β - q = -(q * (1 - Real.cos h)) - Real.sin x * Real.sin h := by
      have : β = x + h := by rw [hh]; ring
      rw [this, Real.cos_add, cx]; ring
    have c1 : 0 ≤ 1 - Real.cos h := by linarith [Real.cos_le_one h]
    have sq : h ^ 2 ≤ 64 * u ^ 2 := by
      have : |h| ≤ 8 * u := hb.trans (by linarith)
      have := pow_le_pow_left₀ (abs_nonneg h) this 2
      rw [sq_abs] at this
      linarith
    have c2 : 1 - Real.cos h ≤ 32 * u ^ 2 := by
      have := Real.one_sub_sq_div_two_le_cos (x := h)
      linarith
    have s1 : |q * (1 - Real.cos h)| ≤ 32 * u ^ 2 := by
      rw [abs_of_nonneg (mul_nonneg q0 c1)]
      exact (mul_le_of_le_one_left c1 q1).trans c2
    have s2 : |Real.sin x * Real.sin h| ≤ 4 * u * (15708 / 10000) := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one x)).trans (Real.abs_sin_le_abs.trans hb)
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]
    linarith
  have vr1 : v / r ≤ 1 := by rw [div_le_one r0]; exact vr.le
  have a : |r * q - v| ≤ u * r := by
    have h1 := mul_le_mul_of_nonneg_left hi r0.le
    have h2 := mul_le_mul_of_nonneg_left lo r0.le
    have e1 : r * ((1 + u) * (v / r)) = v + u * v := by field_simp
    have e2 : r * ((1 - u) * (v / r)) = v - u * v := by field_simp
    have h3 := mul_le_mul_of_nonneg_left vr.le u0.le
    rw [abs_le]; constructor <;> linarith
  have b : |r * (Real.cos β - q)| ≤ r * (4 * u * (15708 / 10000) + 32 * u ^ 2) := by
    rw [abs_mul, abs_of_pos r0]
    exact mul_le_mul_of_nonneg_left key r0.le
  have num : (4 * u * (15708 / 10000) + 32 * u ^ 2) + u ≤ 73 / 10 * u := by unfold u; norm_num
  have e : r * Real.cos β - v = r * (Real.cos β - q) + (r * q - v) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add b a).trans ?_)
  have := mul_le_mul_of_nonneg_right num r0.le
  linarith

/-- `defect/projected.py:419-423`: the tested number is half of the rounded difference. If it is at least `0.625`,
the exact side is at least 1. -/
theorem side_apart (M : ArithModel) {lo hi : ℝ} (test : 5 / 4 ≤ M.rn (hi - lo)) : 1 ≤ hi - lo := by
  by_contra h
  have := rn_le_of_le M isFloat64Unbounded_one (le_of_lt (not_le.1 h))
  linarith

/-- At most one of the two sides of one kind has marks in the window. -/
private lemma one_side {start stop : ℝ} (α : Fin 2 → Fin 2 → ℝ) (A : Finset (Fin 2 × Fin 2))
    (rad side : Fin 2 → ℝ) (f : ℝ → ℝ) (rad0 : ∀ r, 0 ≤ rad r ∧ rad r ≤ 10 ^ 5)
    (close : ∀ r r', |rad r - rad r'| ≤ 1 / 10 ^ 9) (window : stop - start ≤ 12 / 10 ^ 14)
    (inside : ∀ p ∈ A, α p.1 p.2 ∈ Set.Icc start stop)
    (point : ∀ p ∈ A, |rad p.2 * f (α p.1 p.2) - side p.1| ≤ 1 / 10 ^ 9)
    (f1 : ∀ a, |f a| ≤ 1) (lip : ∀ a b : ℝ, |f a - f b| ≤ |a - b|) (apart : 1 ≤ side 1 - side 0) :
    A.card ≤ 2 := by
  have same : ∀ p ∈ A, ∀ q ∈ A, p.1 = q.1 := by
    intro p hp q hq
    have a := inside p hp
    have b := inside q hq
    have ang : |α p.1 p.2 - α q.1 q.2| ≤ 12 / 10 ^ 14 := by
      rw [abs_le]
      constructor <;> linarith [a.1, a.2, b.1, b.2]
    have r' : |rad q.2| ≤ 10 ^ 5 := by
      rw [abs_of_nonneg (rad0 q.2).1]; exact (rad0 q.2).2
    have mid : |rad p.2 * f (α p.1 p.2) - rad q.2 * f (α q.1 q.2)| ≤ 1 / 10 ^ 9 + 10 ^ 5 * (12 / 10 ^ 14) := by
      have e : rad p.2 * f (α p.1 p.2) - rad q.2 * f (α q.1 q.2) =
          (rad p.2 - rad q.2) * f (α p.1 p.2) + rad q.2 * (f (α p.1 p.2) - f (α q.1 q.2)) := by ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (f1 _)).trans (close _ _)
      · rw [abs_mul]
        exact mul_le_mul r' ((lip _ _).trans ang) (abs_nonneg _) (by norm_num)
    have total : |side p.1 - side q.1| < 1 := by
      have h1 := abs_le.1 (point p hp)
      have h2 := abs_le.1 (point q hq)
      have h3 := abs_le.1 mid
      have n : (1 : ℝ) / 10 ^ 9 + (1 / 10 ^ 9 + 10 ^ 5 * (12 / 10 ^ 14)) + 1 / 10 ^ 9 < 1 := by norm_num
      rw [abs_lt]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
    have two : ∀ i j : Fin 2, |side i - side j| < 1 → i = j := by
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

/-- **At most 8 marks in a very thin ring**, from the program's quotients and the library's bounds. `rad 0`, `rad 1`
are the inner and the outer radius, `rho`, `z` the sides of the cell `K`, `A`, `B` the pairs (side, radius) whose
`asin`, `acos` marks are kept (line 102: in `[start, stop]`), `c0`, `c1` the two corner marks. `window` is what
`OmittedSets.thin_window` gives when all intervals are shorter than `1e-14`. -/
theorem marks_at_most_eight (M : ArithModel) {start stop c0 c1 : ℝ} (α β : Fin 2 → Fin 2 → ℝ)
    (A B : Finset (Fin 2 × Fin 2)) (rad rho z : Fin 2 → ℝ)
    (inner0 : 0 ≤ rad 0) (ordered : rad 0 ≤ rad 1) (big : rad 1 ≤ 10 ^ 5)
    (thin : rad 1 - rad 0 ≤ 24 / 10 * u * rad 1)
    (rho0 : ∀ a, 0 ≤ rho a ∧ rho a ≤ 10 ^ 5) (z0 : ∀ a, 0 ≤ z a)
    (window : stop - start ≤ 12 / 10 ^ 14)
    (markA : ∀ p ∈ A, rho p.1 < rad p.2 ∧ (2 : ℝ) ^ (-1022 : ℤ) ≤ rho p.1 / rad p.2 ∧
      |α p.1 p.2 - Real.arcsin (M.rn (rho p.1 / rad p.2))| ≤ 4 * u * Real.arcsin (M.rn (rho p.1 / rad p.2)) ∧
      α p.1 p.2 ∈ Set.Icc start stop)
    (markB : ∀ p ∈ B, z p.1 < rad p.2 ∧ (2 : ℝ) ^ (-1022 : ℤ) ≤ z p.1 / rad p.2 ∧
      |β p.1 p.2 - Real.arccos (M.rn (z p.1 / rad p.2))| ≤ 4 * u * Real.arccos (M.rn (z p.1 / rad p.2)) ∧
      β p.1 p.2 ∈ Set.Icc start stop)
    (test_rho : 5 / 4 ≤ M.rn (rho 1 - rho 0)) (test_z : 5 / 4 ≤ M.rn (z 1 - z 0)) :
    (({start, stop, c0, c1} ∪ A.image fun p => α p.1 p.2) ∪ B.image fun p => β p.1 p.2).card ≤ 8 := by
  have u0 : 0 < u := by unfold u; positivity
  have nA : 51 / 10 * u * 10 ^ 5 ≤ 1 / 10 ^ 9 := by unfold u; norm_num
  have nB : 73 / 10 * u * 10 ^ 5 ≤ 1 / 10 ^ 9 := by unfold u; norm_num
  have nC : 24 / 10 * u * 10 ^ 5 ≤ 1 / 10 ^ 9 := by unfold u; norm_num
  have rads : ∀ r, 0 ≤ rad r ∧ rad r ≤ 10 ^ 5 := by
    intro r
    fin_cases r
    · exact ⟨inner0, ordered.trans big⟩
    · exact ⟨inner0.trans ordered, big⟩
  have gap : rad 1 - rad 0 ≤ 1 / 10 ^ 9 :=
    thin.trans ((mul_le_mul_of_nonneg_left big (mul_nonneg (by norm_num) u0.le)).trans nC)
  have close : ∀ r r', |rad r - rad r'| ≤ 1 / 10 ^ 9 := by
    intro r r'
    rw [abs_le]
    fin_cases r <;> fin_cases r' <;> simp only [Fin.zero_eta, Fin.mk_one] <;> constructor <;> linarith
  have a2 : A.card ≤ 2 := by
    refine one_side (start := start) (stop := stop) α A rad rho Real.sin rads close window
      (fun p hp => (markA p hp).2.2.2) (fun p hp => ?_) Real.abs_sin_le_one
      (fun a b => by simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul a b) (side_apart M test_rho)
    obtain ⟨lt, normal, lib, -⟩ := markA p hp
    exact (asin_point M (rho0 _).1 lt normal lib).trans
      ((mul_le_mul_of_nonneg_left (rho0 _).2 (mul_nonneg (by norm_num) u0.le)).trans nA)
  have b2 : B.card ≤ 2 := by
    refine one_side (start := start) (stop := stop) β B rad z Real.cos rads close window
      (fun p hp => (markB p hp).2.2.2) (fun p hp => ?_) Real.abs_cos_le_one
      (fun a b => by simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul a b) (side_apart M test_z)
    obtain ⟨lt, normal, lib, -⟩ := markB p hp
    exact (acos_point M (z0 _) lt normal lib).trans
      ((mul_le_mul_of_nonneg_left (rads _).2 (mul_nonneg (by norm_num) u0.le)).trans nB)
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

/-- A numerical instance of the hypotheses on one mark: the side 3, the radius 5. -/
example (M : ArithModel) : |(5 : ℝ) * Real.sin (Real.arcsin (M.rn (3 / 5))) - 3| ≤ 51 / 10 * u * 3 := by
  have u0 : 0 < u := by unfold u; positivity
  have n : (2 : ℝ) ^ (-1022 : ℤ) ≤ 3 / 5 := by
      have h : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
      refine h.trans ?_
      rw [zpow_neg_one]; norm_num
  refine asin_point M (by norm_num) (by norm_num) n ?_
  rw [sub_self, abs_zero]
  exact mul_nonneg (by positivity) (Real.arcsin_nonneg.2 (rn_nonneg M (by norm_num)))

end ThinRing

#print axioms ThinRing.asin_point
#print axioms ThinRing.acos_point
#print axioms ThinRing.side_apart
#print axioms ThinRing.marks_at_most_eight
