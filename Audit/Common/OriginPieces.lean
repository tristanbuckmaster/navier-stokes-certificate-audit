import Audit.Common.HoldPieceNode

/-!
# `holds/covers.py`, `_origin_pieces`: the model, the curves are defined, cover

Page `holds/covers.md`. A model of the function: the marks are a list that increases from the first end to the last;
the curve `hi` of a row has the least of the three held values at the held middle; its constant is inflated. The
functions of the library are held numbers with a relative error `<= 100 u`; they enter as fields of `Marks` and `Row`.
`defined`, `cover`.
-/

open NSOrbit NSOrbit.KitFloat Complex

namespace holds.covers.OriginPieces

/-- Consecutive pairs of a list of marks from `x` to `y` cover `[x, y]`. -/
lemma pairs_cover (t : List ℝ) : ∀ (x y v : ℝ), (x :: t).getLast (List.cons_ne_nil _ _) = y → x < y → x ≤ v → v ≤ y →
    ∃ e ∈ (x :: t).zip t, e.1 ≤ v ∧ v ≤ e.2 := by
  induction t with
  | nil =>
    intro x y v h xy _ _
    simp at h; linarith
  | cons z t ih =>
    intro x y v h xy xv vy
    rcases le_or_gt v z with c | c
    · exact ⟨(x, z), by simp, xv, c⟩
    · have h' : (z :: t).getLast (List.cons_ne_nil _ _) = y := by
        rwa [List.getLast_cons (List.cons_ne_nil _ _)] at h
      obtain ⟨e, mem, k⟩ := ih z y v h' (c.trans_le vy) c.le vy
      exact ⟨e, List.mem_cons_of_mem _ mem, k⟩

/-- A pair of consecutive marks of a sorted list: both are marks, they increase, and no mark lies between. -/
lemma pairs_adjacent (l : List ℝ) (s : l.Pairwise (· < ·)) (e : ℝ × ℝ) (he : e ∈ l.zip l.tail) :
    e.1 ∈ l ∧ e.2 ∈ l ∧ e.1 < e.2 ∧ ∀ m ∈ l, m ≤ e.1 ∨ e.2 ≤ m := by
  induction l with
  | nil => simp at he
  | cons x t ih =>
    cases t with
    | nil => simp at he
    | cons z t =>
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at he
      obtain ⟨xlt, st⟩ := List.pairwise_cons.1 s
      rcases he with rfl | he
      · refine ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self, xlt z List.mem_cons_self, ?_⟩
        intro m hm
        rcases List.mem_cons.1 hm with rfl | hm
        · exact Or.inl le_rfl
        rcases List.mem_cons.1 hm with rfl | hm
        · exact Or.inr le_rfl
        exact Or.inr ((List.pairwise_cons.1 st).1 m hm).le
      · obtain ⟨m1, m2, lt, adj⟩ := ih st he
        refine ⟨List.mem_cons_of_mem _ m1, List.mem_cons_of_mem _ m2, lt, fun m hm => ?_⟩
        rcases List.mem_cons.1 hm with rfl | hm
        · exact Or.inl (xlt _ m1).le
        exact adj m hm

/-- The least of the three held values at the held middle, with the kind that is chosen. `hcos`, `hsin` are the held
cosine and sine of `m`, `v3`, `v4` the held quotients `r2 / hcos`, `z2 / hsin`. -/
def Chosen (kind : ℕ) (outer v3 v4 m : ℝ) : Prop :=
  (kind = 0 ∧ outer ≤ v3 ∧ (0 < m → outer ≤ v4)) ∨ (kind = 3 ∧ v3 ≤ outer ∧ (0 < m → v3 ≤ v4)) ∨
    (kind = 4 ∧ 0 < m ∧ v4 ≤ outer ∧ v4 ≤ v3)

/-- One new row: the two marks, the held middle and the held library values at it. -/
structure Row (r2 outer : ℝ) where
  a : ℝ
  b : ℝ
  m : ℝ
  cm : ℝ
  sm : ℝ
  v3 : ℝ
  v4 : ℝ
  kind : ℕ
  c : ℝ
  hm : |m - (a + b) / 2| ≤ u
  hcm : |cm - Real.cos m| ≤ 100 * u * |Real.cos m|
  hsm : |sm - Real.sin m| ≤ 100 * u * |Real.sin m|
  h3 : |v3 - r2 / cm| ≤ u * |r2 / cm|
  h4 : |v4 - r2 / sm| ≤ u * |r2 / sm|
  choice : Chosen kind outer v3 v4 m
  /-- the constant of `hi` with the factor `1 + 10^-13` (`r2 = z2`) -/
  hc : (if kind = 0 then outer else r2) ≤ c ∧ c ≤ (1 + 902 * u) * (if kind = 0 then outer else r2)

/-- The curve `hi` of a row, exact. -/
noncomputable def Row.hi {r2 outer : ℝ} (R : Row r2 outer) (v : ℝ) : ℝ :=
  if R.kind = 0 then R.c else if R.kind = 3 then R.c / Real.cos v else R.c / Real.sin v

/-- The box and the marks of `_origin_pieces`: `lo`, `hi` the ends, `th` the held corner angle, `t1`, `t2` the held
arc cosine and arc sine of `q = r2 / outer` (held: `qh`). -/
structure Marks where
  r2 : ℝ
  outer : ℝ
  lo : ℝ
  hi : ℝ
  th : ℝ
  qh : ℝ
  t1 : ℝ
  t2 : ℝ
  marks : List ℝ
  r2pos : 0 < r2
  outer0 : 0 < outer
  lo1 : -(3 / 10 ^ 13) ≤ lo
  hi1 : hi ≤ Real.pi / 2 + 3 / 10 ^ 13
  lohi : lo < hi
  hth : |th - Real.pi / 4| ≤ 79 * u
  hqh : r2 < outer → |qh - r2 / outer| ≤ u * (r2 / outer) ∧ qh < 1
  ht1 : r2 < outer → |t1 - Real.arccos qh| ≤ 100 * u * Real.arccos qh
  ht2 : r2 < outer → |t2 - Real.arcsin qh| ≤ 100 * u * Real.arcsin qh
  sorted : marks.Pairwise (· < ·)
  first : ∃ t, marks = lo :: t
  last : marks.getLast? = some hi
  mem : ∀ x, x ∈ marks ↔ (x = lo ∨ x = hi ∨ x = th ∨ (r2 < outer ∧ x = t1) ∨ (r2 < outer ∧ x = t2)) ∧ lo ≤ x ∧ x ≤ hi

/-- A row of these marks. -/
def Marks.Has (M : Marks) (R : Row M.r2 M.outer) : Prop := (R.a, R.b) ∈ M.marks.zip M.marks.tail

lemma adj (M : Marks) (R : Row M.r2 M.outer) (h : M.Has R) :
    M.lo ≤ R.a ∧ R.a < R.b ∧ R.b ≤ M.hi ∧
      ∀ x, (x = M.th ∨ (M.r2 < M.outer ∧ x = M.t1) ∨ (M.r2 < M.outer ∧ x = M.t2)) → x ≤ R.a ∨ R.b ≤ x := by
  obtain ⟨m1, m2, lt, ad⟩ := pairs_adjacent M.marks M.sorted _ h
  refine ⟨((M.mem _).1 m1).2.1, lt, ((M.mem _).1 m2).2.2, fun x hx => ?_⟩
  rcases lt_or_ge x M.lo with c | c
  · exact Or.inl (c.le.trans ((M.mem _).1 m1).2.1)
  rcases lt_or_ge M.hi x with c' | c'
  · exact Or.inr (((M.mem _).1 m2).2.2.trans c'.le)
  refine ad x ((M.mem x).2 ⟨?_, c, c'⟩)
  rcases hx with h | h | h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

lemma small_u : 0 ≤ u ∧ u ≤ 1 / 10 ^ 15 := ⟨u_nonneg, by unfold u; norm_num⟩

/-- Positivity of the held cosine or sine gives that of the exact one, and they are within `100 u`. -/
lemma held_rel {y x : ℝ} (h : |y - x| ≤ 100 * u * |x|) (x0 : 0 < x) :
    (1 - 100 * u) * x ≤ y ∧ y ≤ (1 + 100 * u) * x ∧ 0 < y := by
  obtain ⟨hu, us⟩ := small_u
  rw [abs_of_pos x0] at h
  obtain ⟨a, b⟩ := abs_le.1 h
  have s := mul_le_mul_of_nonneg_right (show 100 * u ≤ 1 / 2 by linarith) x0.le
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Two held quotients of the same number: `r2 / cm <= r2 / sm` gives `sin m <= (1 + 205 u) cos m`. -/
lemma quotient_le {r2 x y cx cy vx vy : ℝ} (r0 : 0 < r2) (x0 : 0 < x) (y0 : 0 < y)
    (hx : |cx - x| ≤ 100 * u * |x|) (hy : |cy - y| ≤ 100 * u * |y|) (h1 : |vx - r2 / cx| ≤ u * |r2 / cx|)
    (h2 : |vy - r2 / cy| ≤ u * |r2 / cy|) (le : vx ≤ vy) : y ≤ (1 + 205 * u) * x := by
  obtain ⟨hu, us⟩ := small_u
  obtain ⟨x1, x2, x3⟩ := held_rel hx x0
  obtain ⟨y1, y2, y3⟩ := held_rel hy y0
  have px : 0 < r2 / cx := div_pos r0 x3
  have py : 0 < r2 / cy := div_pos r0 y3
  rw [abs_of_pos px] at h1
  rw [abs_of_pos py] at h2
  have a1 := (abs_le.1 h1).1
  have a2 := (abs_le.1 h2).2
  have k : (1 - u) * (r2 / cx) ≤ (1 + u) * (r2 / cy) := by linarith
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ x3 y3] at k
  have k2 : (1 - u) * cy ≤ (1 + u) * cx := by
    refine le_of_mul_le_mul_left ?_ r0
    linarith
  have k3 : (1 - u) * ((1 - 100 * u) * y) ≤ (1 + u) * ((1 + 100 * u) * x) :=
    (mul_le_mul_of_nonneg_left y1 (by linarith)).trans (k2.trans (mul_le_mul_of_nonneg_left x2 (by linarith)))
  have uu := mul_le_mul_of_nonneg_left us hu
  have k4 : (1 + u) * (1 + 100 * u) ≤ (1 + 205 * u) * ((1 - u) * (1 - 100 * u)) := by
    have c := mul_le_mul_of_nonneg_left us (mul_nonneg hu hu)
    linarith [mul_nonneg hu hu, mul_nonneg (mul_nonneg hu hu) hu]
  have k5 := mul_le_mul_of_nonneg_right k4 x0.le
  have p : 0 < (1 - u) * (1 - 100 * u) := mul_pos (by linarith) (by linarith)
  refine le_of_mul_le_mul_left ?_ p
  linarith

/-- An exact value against a held quotient: `vx <= outer` gives `r2 <= outer (1 + 102 u) x`, and the reverse. -/
lemma outer_vs {r2 x cx vx outer : ℝ} (r0 : 0 < r2) (x0 : 0 < x) (hx : |cx - x| ≤ 100 * u * |x|)
    (h1 : |vx - r2 / cx| ≤ u * |r2 / cx|) (le : outer ≤ vx) : outer * x ≤ (1 + 102 * u) * r2 := by
  obtain ⟨hu, us⟩ := small_u
  obtain ⟨x1, x2, x3⟩ := held_rel hx x0
  have px : 0 < r2 / cx := div_pos r0 x3
  rw [abs_of_pos px] at h1
  have a1 := (abs_le.1 h1).2
  have k : outer ≤ (1 + u) * r2 / cx := by rw [mul_div_assoc]; linarith
  rw [le_div_iff₀ x3] at k
  rcases le_or_gt outer 0 with o | o
  · have := mul_nonpos_of_nonpos_of_nonneg o x0.le
    have := mul_nonneg (show 0 ≤ 1 + 102 * u by linarith) r0.le
    linarith
  have k2 := (mul_le_mul_of_nonneg_left x1 o.le).trans k
  have uu := mul_le_mul_of_nonneg_left us hu
  have k3 : 1 + u ≤ (1 + 102 * u) * (1 - 100 * u) := by linarith
  have k4 := mul_le_mul_of_nonneg_right k3 r0.le
  refine le_of_mul_le_mul_left ?_ (show 0 < 1 - 100 * u by linarith)
  linarith

lemma cos_shift (x : ℝ) : Real.cos (Real.pi / 4 + x) = Real.sqrt 2 / 2 * (Real.cos x - Real.sin x) := by
  rw [Real.cos_add, Real.cos_pi_div_four, Real.sin_pi_div_four]; ring

lemma sin_shift (x : ℝ) : Real.sin (Real.pi / 4 + x) = Real.sqrt 2 / 2 * (Real.cos x + Real.sin x) := by
  rw [Real.sin_add, Real.cos_pi_div_four, Real.sin_pi_div_four]; ring

/-- Near `pi/4`: `sin v <= (1 + 597 u) cos v` for `v <= pi/4 + 290 u`. -/
lemma tan_near {v : ℝ} (v0 : 0 ≤ v) (hv : v ≤ Real.pi / 4 + 290 * u) : Real.sin v ≤ (1 + 597 * u) * Real.cos v := by
  obtain ⟨hu, us⟩ := small_u
  have p3 := Real.pi_gt_three
  have p4 := Real.pi_lt_four
  set x := 290 * u with hx
  have x0 : 0 ≤ x := by rw [hx]; linarith
  have x1 : x ≤ 1 / 10 ^ 12 := by rw [hx]; linarith
  have m : ∀ y, 0 ≤ y → y ≤ Real.pi / 4 + x → Real.sin y ≤ Real.sin (Real.pi / 4 + x) ∧
      Real.cos (Real.pi / 4 + x) ≤ Real.cos y := by
    intro y y0 yx
    constructor
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) yx
    · exact Real.cos_le_cos_of_nonneg_of_le_pi y0 (by linarith) yx
  obtain ⟨s, c⟩ := m v v0 hv
  refine s.trans (le_trans ?_ (mul_le_mul_of_nonneg_left c (by linarith)))
  rw [sin_shift, cos_shift, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have sx : Real.sin x ≤ x := Real.sin_le x0
  have sx0 : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi x0 (by linarith)
  have cx : 1 - x ^ 2 / 2 ≤ Real.cos x := Real.one_sub_sq_div_two_le_cos
  have x2 : x ^ 2 ≤ 1 / 10 ^ 12 := by
    have := pow_le_pow_left₀ x0 x1 2
    linarith
  have a := mul_le_mul_of_nonneg_left sx (show 0 ≤ 2 + 597 * u by linarith)
  have b := mul_le_mul_of_nonneg_left cx (show 0 ≤ 597 * u by linarith)
  have d : (2 + 597 * u) * x ≤ 597 * u * (1 - x ^ 2 / 2) := by
    have e := mul_le_mul_of_nonneg_left x2 hu
    have f := mul_le_mul_of_nonneg_left us hu
    rw [hx] at e ⊢
    linarith
  linarith

/-- `sin m <= (1 + 205 u) cos m` gives `m <= pi/4 + 103 u`. -/
lemma mid_bound {m : ℝ} (m1 : m ≤ Real.pi / 2) (h : Real.sin m ≤ (1 + 205 * u) * Real.cos m) :
    m ≤ Real.pi / 4 + 103 * u := by
  obtain ⟨hu, us⟩ := small_u
  have p3 := Real.pi_gt_three
  have p4 := Real.pi_lt_four
  by_contra c
  rw [not_le] at c
  set x := 103 * u with hx
  have x0 : 0 < x := by
    have : (0 : ℝ) < u := by unfold u; positivity
    rw [hx]; linarith
  have x1 : x ≤ 1 / 10 ^ 12 := by rw [hx]; linarith
  have s : Real.sin (Real.pi / 4 + x) ≤ Real.sin m :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) m1 c.le
  have co : Real.cos m ≤ Real.cos (Real.pi / 4 + x) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) c.le
  have key := s.trans (h.trans (mul_le_mul_of_nonneg_left co (by linarith)))
  rw [sin_shift, cos_shift, mul_left_comm] at key
  have key' := le_of_mul_le_mul_left key (by positivity : (0 : ℝ) < Real.sqrt 2 / 2)
  have sx : x - x ^ 3 / 4 < Real.sin x :=
    lt_of_le_of_lt (by have := pow_nonneg x0.le 3; linarith) (Real.sin_gt_sub_cube x0)
  have cx : Real.cos x ≤ 1 := Real.cos_le_one _
  have sx0 : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi x0.le (by linarith)
  have x3 : x ^ 3 ≤ x / 10 ^ 12 := by
    have := pow_le_pow_left₀ x0.le x1 2
    have := mul_le_mul_of_nonneg_left (show x ^ 2 ≤ 1 / 10 ^ 12 by linarith) x0.le
    linarith
  have a := mul_le_mul_of_nonneg_left cx (show 0 ≤ 205 * u by linarith)
  have b : 205 * u < (2 + 205 * u) * (x - x ^ 3 / 4) := by
    have up : (0 : ℝ) < u := by unfold u; positivity
    have h1 : 2 * (x - x / (4 * 10 ^ 12)) ≤ (2 + 205 * u) * (x - x ^ 3 / 4) := by
      refine mul_le_mul (by linarith) (by linarith) (by
        have : x / (4 * 10 ^ 12) ≤ x := by linarith
        linarith) (by linarith)
    rw [hx] at h1 ⊢
    linarith
  have c' := mul_lt_mul_of_pos_left sx (show 0 < 2 + 205 * u by linarith)
  linarith

/-- **The curve `hi` is defined**: `cos v >= 0.7` for kind 3, `sin v >= 0.7` for kind 4, and the exact middle is below
`pi/2`. The upper end is assumed: every mark below the last one is `<= pi/2 - 10^-8`. -/
theorem defined (M : Marks) (R : Row M.r2 M.outer) (h : M.Has R) (below : R.a ≤ Real.pi / 2 - 1 / 10 ^ 8)
    (v : ℝ) (va : R.a ≤ v) (vb : v ≤ R.b) :
    (R.kind = 3 → 7 / 10 ≤ Real.cos v) ∧ (R.kind = 4 → 7 / 10 ≤ Real.sin v) := by
  obtain ⟨hu, us⟩ := small_u
  have p3 := Real.pi_gt_three
  have p4 := Real.pi_lt_four
  obtain ⟨al, ab, bh, side⟩ := adj M R h
  have lo1 := M.lo1
  have hi1 := M.hi1
  have th := abs_le.1 M.hth
  have mid := abs_le.1 R.hm
  have split := side M.th (Or.inl rfl)
  have mlt : R.m < Real.pi / 2 := by linarith
  have mgt : -(1 / 10 ^ 12) ≤ R.m := by linarith
  have cp : 0 < Real.cos R.m := Real.cos_pos_of_mem_Ioo ⟨by linarith, mlt⟩
  have half : (7 : ℝ) / 10 ≤ Real.sqrt 2 / 2 * (994 / 1000) := by
    have : (707 / 500 : ℝ) ≤ Real.sqrt 2 := by
      rw [show (707 / 500 : ℝ) = Real.sqrt ((707 / 500) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have near : ∀ x : ℝ, |x| ≤ 1 / 200 → 7 / 10 ≤ Real.cos (Real.pi / 4 + x) ∧ 7 / 10 ≤ Real.sin (Real.pi / 4 + x) := by
    intro x hx
    have cx : 1 - x ^ 2 / 2 ≤ Real.cos x := Real.one_sub_sq_div_two_le_cos
    have sx : |Real.sin x| ≤ |x| := Real.abs_sin_le_abs
    have x2 : x ^ 2 ≤ 1 / 10 ^ 4 := by
      have := pow_le_pow_left₀ (abs_nonneg x) hx 2
      rw [sq_abs] at this; linarith
    have sx' := abs_le.1 (sx.trans hx)
    have s2 : 0 ≤ Real.sqrt 2 / 2 := by positivity
    rw [cos_shift, sin_shift]
    exact ⟨half.trans (mul_le_mul_of_nonneg_left (by linarith) s2),
      half.trans (mul_le_mul_of_nonneg_left (by linarith) s2)⟩
  have low : ∀ y : ℝ, -(1 / 10 ^ 12) ≤ y → y ≤ Real.pi / 4 + 1 / 200 → 7 / 10 ≤ Real.cos y := by
    intro y y1 y2
    have c := (near (1 / 200) (by rw [abs_of_nonneg] <;> norm_num)).1
    have : Real.cos (Real.pi / 4 + 1 / 200) ≤ Real.cos |y| :=
      Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) (abs_le.2 ⟨by linarith, y2⟩)
    rw [Real.cos_abs] at this
    exact c.trans this
  have high : ∀ y : ℝ, Real.pi / 4 - 1 / 200 ≤ y → y ≤ Real.pi / 2 + 1 / 10 ^ 12 → 7 / 10 ≤ Real.sin y := by
    intro y y1 y2
    have c := low (Real.pi / 2 - y) (by linarith) (by linarith)
    rwa [Real.cos_pi_div_two_sub] at c
  constructor
  · intro k3
    have ch := R.choice
    unfold Chosen at ch
    rcases ch with ⟨k, _⟩ | ⟨_, _, le⟩ | ⟨k, _⟩
    · omega
    swap
    · omega
    have mup : R.m ≤ Real.pi / 4 + 103 * u := by
      rcases le_or_gt R.m 0 with m0 | m0
      · linarith
      have sp : 0 < Real.sin R.m := Real.sin_pos_of_pos_of_lt_pi m0 (by linarith)
      exact mid_bound mlt.le (quotient_le M.r2pos cp sp R.hcm R.hsm R.h3 R.h4 (le m0))
    refine low v (by linarith) (vb.trans ?_)
    rcases split with s | s
    · linarith
    · linarith
  · intro k4
    have ch := R.choice
    unfold Chosen at ch
    rcases ch with ⟨k, _⟩ | ⟨k, _⟩ | ⟨_, m0, _, le⟩
    · omega
    · omega
    have sp : 0 < Real.sin R.m := Real.sin_pos_of_pos_of_lt_pi m0 (by linarith)
    have q := quotient_le M.r2pos sp cp R.hsm R.hcm R.h4 R.h3 le
    have mlow : Real.pi / 4 - 103 * u ≤ R.m := by
      have := mid_bound (m := Real.pi / 2 - R.m) (by linarith) (by
        rwa [Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub])
      linarith
    refine high v (le_trans ?_ va) (by linarith)
    rcases split with s | s
    · linarith
    · linarith

/-- **Any row whose interval holds `v`** has its curve `hi` above the point of the box at the angle `v`. -/
theorem cover_row (M : Marks) (R : Row M.r2 M.outer) (has : M.Has R)
    (below : ∀ x ∈ M.marks, x < M.hi → x ≤ Real.pi / 2 - 1 / 10 ^ 8)
    (v s : ℝ) (va : R.a ≤ v) (vb : v ≤ R.b) (s0 : 0 ≤ s) (so : s ≤ M.outer) (sc : s * Real.cos v ≤ M.r2)
    (ss : s * Real.sin v ≤ M.r2) : s ≤ R.hi v := by
  obtain ⟨m1, m2, lt, _⟩ := pairs_adjacent M.marks M.sorted _ has
  have alow : R.a ≤ Real.pi / 2 - 1 / 10 ^ 8 :=
    below _ m1 (lt.trans_le ((M.mem _).1 m2).2.2)
  have df := defined M R has alow v va vb
  have c1 := R.hc.1
  unfold Row.hi
  split_ifs with k0 k3
  · rw [if_pos k0] at c1; exact so.trans c1
  · rw [if_neg k0] at c1
    have cp : 0 < Real.cos v := lt_of_lt_of_le (by norm_num) (df.1 k3)
    rw [le_div_iff₀ cp]; exact sc.trans c1
  · rw [if_neg k0] at c1
    have k4 : R.kind = 4 := by
      have := R.choice
      unfold Chosen at this
      rcases this with ⟨k, _⟩ | ⟨k, _⟩ | ⟨k, _⟩
      · exact absurd k k0
      · exact absurd k k3
      · exact k
    have sp : 0 < Real.sin v := lt_of_lt_of_le (by norm_num) (df.2 k4)
    rw [le_div_iff₀ sp]; exact ss.trans c1

/-- **Cover.** A point `(s cos v, s sin v)` of the box at the origin with `s <= outer` and `v` between the ends lies
under the curve `hi` of a row whose interval holds `v`. `lo = 0`. The rows are those of the consecutive marks. -/
theorem cover (M : Marks) (rows : ∀ e ∈ M.marks.zip M.marks.tail, ∃ R : Row M.r2 M.outer, R.a = e.1 ∧ R.b = e.2)
    (below : ∀ x ∈ M.marks, x < M.hi → x ≤ Real.pi / 2 - 1 / 10 ^ 8)
    (v s : ℝ) (v1 : M.lo ≤ v) (v2 : v ≤ M.hi) (s0 : 0 ≤ s) (so : s ≤ M.outer) (sc : s * Real.cos v ≤ M.r2)
    (ss : s * Real.sin v ≤ M.r2) :
    ∃ R : Row M.r2 M.outer, M.Has R ∧ R.a ≤ v ∧ v ≤ R.b ∧ s ≤ R.hi v := by
  obtain ⟨t, ht⟩ := M.first
  have last : (M.lo :: t).getLast (List.cons_ne_nil _ _) = M.hi := by
    have := M.last
    rw [ht, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at this
    exact Option.some.inj this
  obtain ⟨e, mem, e1, e2⟩ := pairs_cover t M.lo M.hi v last M.lohi v1 v2
  have mem' : e ∈ M.marks.zip M.marks.tail := by rw [ht]; exact mem
  obtain ⟨R, ra, rb⟩ := rows e mem'
  have has : M.Has R := by
    unfold Marks.Has
    rw [ra, rb]; exact mem'
  have has : M.Has R := by
    unfold Marks.Has
    rw [ra, rb]; exact mem'
  have va : R.a ≤ v := ra ▸ e1
  have vb : v ≤ R.b := rb ▸ e2
  exact ⟨R, has, va, vb, cover_row M R has below v s va vb s0 so sc ss⟩

/-- The size of kinds 3 and 4 at one angle: `sin v <= (1+597u) cos v` and `c <= (1+902u) r2`. -/
lemma size_corner {r2 c s x y : ℝ} (r0 : 0 < r2) (s0 : 0 ≤ s) (x0 : 0 < x) (s1 : s ≤ c / x)
    (cc : c ≤ (1 + 902 * u) * r2) (t : y ≤ (1 + 597 * u) * x) :
    s * x ≤ (1 + 1500 * u) * r2 ∧ s * y ≤ (1 + 1500 * u) * r2 := by
  obtain ⟨hu, us⟩ := small_u
  have h1 : s * x ≤ c := by rwa [le_div_iff₀ x0] at s1
  have h2 := h1.trans cc
  have h3 := mul_le_mul_of_nonneg_left t s0
  have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 + 597 * u by linarith)
  have uu : (1 + 597 * u) * (1 + 902 * u) ≤ 1 + 1500 * u := by
    have := mul_le_mul_of_nonneg_left (show 597 * 902 * u ≤ 1 by linarith) hu
    linarith
  have h5 := mul_le_mul_of_nonneg_right uu r0.le
  have h6 := mul_le_mul_of_nonneg_right (show 1 + 902 * u ≤ 1 + 1500 * u by linarith) r0.le
  exact ⟨by linarith, by linarith⟩

/-- `sin` of the held arc sine, or `cos` of the held arc cosine, is within `120 u` of `q` (`q >= 0.7`). -/
lemma held_angle {t t0 e : ℝ} (e0 : 0 ≤ e) (h : |t - t0| ≤ e) :
    |Real.cos t - Real.cos t0| ≤ |Real.sin t0| * e + e ^ 2 / 2 ∧
      |Real.sin t - Real.sin t0| ≤ |Real.cos t0| * e + e ^ 2 / 2 := by
  set d := t - t0 with hd
  have et : t = t0 + d := by rw [hd]; ring
  have cd : |Real.cos d - 1| ≤ e ^ 2 / 2 := by
    have a : 1 - d ^ 2 / 2 ≤ Real.cos d := Real.one_sub_sq_div_two_le_cos
    have b := Real.cos_le_one d
    have c := pow_le_pow_left₀ (abs_nonneg d) h 2
    rw [sq_abs] at c
    rw [abs_le]; constructor <;> linarith [sq_nonneg e]
  have sd : |Real.sin d| ≤ e := Real.abs_sin_le_abs.trans h
  constructor
  · have e1 : Real.cos t - Real.cos t0 = Real.cos t0 * (Real.cos d - 1) - Real.sin t0 * Real.sin d := by
      rw [et, Real.cos_add]; ring
    rw [e1, add_comm]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans cd
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left sd (abs_nonneg _)
  · have e1 : Real.sin t - Real.sin t0 = Real.sin t0 * (Real.cos d - 1) + Real.cos t0 * Real.sin d := by
      rw [et, Real.sin_add]; ring
    rw [e1, add_comm (|Real.cos t0| * e)]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans cd
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left sd (abs_nonneg _)

/-- **Size, kind 0**, one coordinate: `f` is `cos` (with the arc cosine, angles above `tq` are good) as an abstract
function that is concave on the interval. Here the arithmetic: `f v <= (1 + 590 u) q`. -/
lemma size_outer {r2 outer c s fv : ℝ} (o0 : 0 < outer) (s0 : 0 ≤ s) (s1 : s ≤ c)
    (cc : c ≤ (1 + 902 * u) * outer) (fv0 : fv ≤ 1) (q : r2 < outer → fv ≤ (1 + 590 * u) * (r2 / outer))
    (r0 : 0 < r2) : s * fv ≤ (1 + 1500 * u) * r2 := by
  obtain ⟨hu, us⟩ := small_u
  rcases le_or_gt outer r2 with h | h
  · have h1 := mul_le_mul_of_nonneg_left fv0 s0
    have h2 := s1.trans cc
    have h3 := mul_le_mul_of_nonneg_left h (show 0 ≤ 1 + 902 * u by linarith)
    have h4 := mul_le_mul_of_nonneg_right (show 1 + 902 * u ≤ 1 + 1500 * u by linarith) r0.le
    linarith
  · have h1 := mul_le_mul_of_nonneg_left (q h) s0
    have h2 := mul_le_mul_of_nonneg_right (s1.trans cc)
      (show 0 ≤ (1 + 590 * u) * (r2 / outer) from mul_nonneg (by linarith) (div_nonneg r0.le o0.le))
    have e : (1 + 902 * u) * outer * ((1 + 590 * u) * (r2 / outer)) = (1 + 902 * u) * (1 + 590 * u) * r2 := by
      field_simp
    have uu : (1 + 902 * u) * (1 + 590 * u) ≤ 1 + 1500 * u := by
      have := mul_le_mul_of_nonneg_left (show 902 * 590 * u ≤ 1 by linarith) hu
      linarith
    have h5 := mul_le_mul_of_nonneg_right uu r0.le
    linarith

end holds.covers.OriginPieces

#print axioms holds.covers.OriginPieces.defined
#print axioms holds.covers.OriginPieces.cover
#print axioms holds.covers.OriginPieces.cover_row
