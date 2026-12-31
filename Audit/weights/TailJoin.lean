import Audit.weights.TailTests

/-!
# `weights/tail.py`, `tail_tests`: from the mesh cells to the points

Page `tail.md`, `tail_tests`. The theorems of `TailTests.lean` and `TailPointwise.lean` are about one mesh cell and the
numbers that the program forms for it. Here: every point lies in a mesh cell (`mesh_cover`); the list of a
certificate cell has every mesh cell that holds one of its points (`certificate_cells.contract`, conclusion 3), so the
table test holds at every point of `K` (`table_at_points`); and the pointwise inequality holds at every point of a mesh
cell with the length and the charges of each `K` there (`pointwise_at_points`) and outside the square
(`pointwise_outside`). The axis `r Q = 0` is left out: it has measure 0.
-/

open NSOrbit NSOrbit.KitFloat Common

open scoped Classical

namespace weights.tail.tail_tests

/-- A point, given by its distance `R` to the origin and the cosine `x` of the polar angle, lies in the mesh cell
`[t_lo, t_up] × [x_lo, x_up]`; `top`: the last ring. -/
def InCell (L0 tlo tup xlo xup : ℝ) (top : Prop) (R x : ℝ) : Prop :=
  L0 * tlo / (1 - tlo) ≤ R ∧ (¬ top → R ≤ L0 * tup / (1 - tup)) ∧ xlo ≤ x ∧ x ≤ xup

/-- One interval of knots from 0 to 1 holds `y`. -/
lemma knot_interval (a : ℕ → ℝ) (n : ℕ) (n0 : 0 < n) (a0 : a 0 = 0) (an : a n = 1) {y : ℝ} (y0 : 0 ≤ y)
    (y1 : y ≤ 1) : ∃ i < n, a i ≤ y ∧ y ≤ a (i + 1) := by
  have h : ∀ m, y ≤ a m → 0 < m → ∃ i < m, a i ≤ y ∧ y ≤ a (i + 1) := by
    intro m
    induction m with
    | zero => intro _ h; exact absurd h (lt_irrefl 0)
    | succ m ih =>
      intro le _
      rcases le_or_gt (a m) y with c | c
      · exact ⟨m, by omega, c, le⟩
      · rcases Nat.eq_zero_or_pos m with e | e
        · rw [e, a0] at c; linarith
        · obtain ⟨i, hi, k⟩ := ih c.le e
          exact ⟨i, by omega, k⟩
  exact h n (an ▸ y1) n0

/-- **The mesh cells cover the half plane.** Knots `t` from 0 to 1 that increase, knots `x` from 0 to 1. -/
theorem mesh_cover (tk xk : ℕ → ℝ) (n m : ℕ) (n0 : 0 < n) (m0 : 0 < m) (t0 : tk 0 = 0) (tn : tk n = 1)
    (tlt : ∀ i < n, tk i < 1) (x0 : xk 0 = 0) (xm : xk m = 1) {L0 R x : ℝ} (L00 : 0 < L0) (R0 : 0 ≤ R) (xl : 0 ≤ x)
    (xu : x ≤ 1) : ∃ i < n, ∃ j < m, InCell L0 (tk i) (tk (i + 1)) (xk j) (xk (j + 1)) (tk (i + 1) = 1) R x := by
  have d : 0 < R + L0 := by linarith
  set t := R / (R + L0) with ht
  have t1 : t < 1 := by rw [ht, div_lt_one d]; linarith
  obtain ⟨i, hi, a, b⟩ := knot_interval tk n n0 t0 tn (div_nonneg R0 d.le) t1.le
  obtain ⟨j, hj, c, e⟩ := knot_interval xk m m0 x0 xm xl xu
  refine ⟨i, hi, j, hj, ?_, fun top => ?_, c, e⟩
  · rw [div_le_iff₀ (by linarith [tlt i hi])]
    rw [le_div_iff₀ d] at a
    linarith
  · have up : tk (i + 1) < 1 := by
      rcases eq_or_lt_of_le (show i + 1 ≤ n from hi) with h | h
      · exact absurd (h ▸ tn) top
      · exact tlt _ h
    rw [le_div_iff₀ (by linarith)]
    rw [div_le_iff₀ d] at b
    linarith

/-- **Conclusions 1 and 2 of `tail_tests` at the points of `K`.** `mesh z` the point set of the mesh cell `z`, `box` the
point set of `K`. `covers` is `mesh_cover`. `lists` is `certificate_cells.contract`, conclusion 3, with the list of
`K` made of the mesh cells whose `met` holds `K` (`weights/tail.py`, line 303). The other hypotheses are those of
`table.contract`. -/
theorem table_at_points (M : ArithModel) (c w0 : Float64Val) (hc : c.IsFin ∧ 0 ≤ c.val) (hw : w0.IsFin ∧ 0 ≤ w0.val)
    {Z P : Type} (K : List Z) (I : Z → Inp) (T : Row) (ok : ∀ z ∈ K, Ok M c w0 (I z))
    (margin0 : ∀ z ∈ K, 0 ≤ (coeffs M c w0 (I z)).margin.val) (limit : T.T2.val ≤ 80000) (g : Gaps)
    (hg : g ∈ against M K (fun z => coeffs M c w0 (I z)) T) (passed : Passed g) (mesh : Z → Set P) (box : Set P)
    (covers : ∀ p ∈ box, ∃ z, p ∈ mesh z) (lists : ∀ z, ∀ p ∈ box, p ∈ mesh z → z ∈ K) :
    ∀ p ∈ box, ∃ z, p ∈ mesh z ∧ TableBounds c w0 (I z) T := by
  intro p hp
  obtain ⟨z, hz⟩ := covers p hp
  exact ⟨z, hz, table.contract M c w0 hc hw K I T ok margin0 limit g hg passed z (lists z p hp hz)⟩

/-- The inequalities of conclusion 3 at one point, for one `σ` (the body of `PointBoundAt`). -/
def Ineq (c w0 : Float64Val) (I : Inp) (σ t Q lam gp g0 ell ch1 ch2 ch0 : ℝ) (k : ℕ) : Prop :=
  ∀ th cform S th' S' Thp Thm vpU SU Ap Am vpL SL D cf w' Cp Cm Bp Bm D2 : ℝ,
    RelH c I th cform S → RelE I th' S' Thp Thm → RelOmega I vpU SU Ap Am → RelS c w0 I vpL SL D cf w' Cp Cm →
    RelB I Bp Bm D2 →
    let s := 1 - t
    let r := I.L0 * t / s
    let k1 : ℝ := ((k - 1 : ℕ) : ℝ) ^ 2
    let k2 : ℝ := ((k - 2 : ℕ) : ℝ) ^ 2
    let A := (vpL - D - cf * w' + Cp + Cm) - 1 / 2 * Real.sqrt (7 / 2) * gp * ell - ch1
      + 2 * min (1 / 4 + Ap + Am - vpU - lam - ch0 + (1 - Thp - Thm - th') * k1 / (r * Q) ^ 2) 0
      + max (th - cform) 0 * k2 / (r * Q) ^ 2
    let B := (Bp + Bm - D2) - 1 / 2 * Real.sqrt (7 / 2) * (I.L0 ^ 2 / s ^ 2) * gp / ell - I.L0 ^ 2 / s ^ 2 * ch2
    σ ≤ A ∧ 0 ≤ B + σ * k1 / (t * Q) ^ 2 ∧
      7 / 2 * (I.L0 / s) ^ 2 * g0 ^ 2 ≤ 4 * (A - σ) * (B + σ * k1 / (t * Q) ^ 2)

/-- What the potentials give at a point with `t = R / (R + L0)`: the bounds of `λ` and of the two gradients of the
vorticity (page, "Potentials"; contract of `_sub_cell_suprema`). -/
structure Fields (I : Inp) (P : PIn) (t lam gp g0 : ℝ) : Prop where
  lam_le : lam ≤ (1 - t) ^ 2 * P.lam_sup.val / I.L0
  gp0 : 0 ≤ gp
  g00 : 0 ≤ g0
  gp_le : I.t_lo.val ≠ 0 → gp ≤ (1 - t) ^ 3 * P.Pn.val / (I.L0 ^ 2 * t)
  gp_first : I.t_lo.val = 0 → gp ≤ P.g.val
  g0_le : I.t_lo.val ≠ 0 → g0 ≤ (1 - t) ^ 3 * P.P0.val / (I.L0 ^ 2 * t)
  g0_first : I.t_lo.val = 0 → g0 ≤ P.g.val

/-- The point is in the mesh cell of `I` and off the axis. The field `q`, `Q <= Q_up`, holds on the whole cell by the
contract of `SplineCells.__init__` (page `tail.md`, `tail_enclosures`, conclusion 2); no Lean theorem gives it here. -/
structure Point (I : Inp) (P : PIn) (xlo xup R x : ℝ) : Prop where
  cell : InCell I.L0 I.t_lo.val I.t_up.val xlo xup (I.t_up.val = 1) R x
  R0 : 0 < R
  x0 : 0 ≤ x
  x1 : x < 1
  q : Real.sqrt (1 - x ^ 2) ≤ P.Q_up.val

/-- The numbers of a point of a mesh cell that `PointBound` asks for. -/
lemma point_numbers {I : Inp} {P : PIn} {xlo xup R x : ℝ} (L0 : 0 < I.L0) (tl : 0 ≤ I.t_lo.val)
    (tl1 : I.t_lo.val < 1) (tu : 0 ≤ I.t_up.val) (tu1 : I.t_up.val ≤ 1) (p : Point I P xlo xup R x) :
    let t := R / (R + I.L0)
    I.t_lo.val ≤ t ∧ t ≤ I.t_up.val ∧ 0 < t ∧ t < 1 ∧ 0 < Real.sqrt (1 - x ^ 2) ∧ 1 - t = I.L0 / (R + I.L0) := by
  intro t
  have R0 := p.R0
  have d : 0 < R + I.L0 := by linarith
  have t1 : t < 1 := by rw [div_lt_one d]; linarith
  refine ⟨?_, ?_, div_pos R0 d, t1, ?_, ?_⟩
  · have a := p.cell.1
    rw [div_le_iff₀ (by linarith)] at a
    rw [le_div_iff₀ d]
    linarith
  · by_cases top : I.t_up.val = 1
    · rw [top]; exact t1.le
    · have b := p.cell.2.1 top
      have : I.t_up.val < 1 := lt_of_le_of_ne tu1 top
      rw [le_div_iff₀ (by linarith)] at b
      rw [div_le_iff₀ d]
      linarith
  · refine Real.sqrt_pos.2 ?_
    have := pow_lt_one₀ p.x0 p.x1 two_ne_zero
    linarith
  · change 1 - R / (R + I.L0) = _
    rw [one_sub_div d.ne', add_sub_cancel_left]

/-- **Conclusion 3 of `tail_tests` at the points of a mesh cell, for the cells `K` there.** `h` is
from `pointwise.contract`. `met`, `chg`, `len` are conclusions 3, 6 and 5 of `certificate_cells.contract` for this mesh
cell, and `PIn` takes `ell_lo`, `ell_hi` and the three charges from that result (`weights/tail.py`, lines 379-399).
`boxes` and `H0`: `H` is the largest side of the boxes. -/
theorem pointwise_at_points_at (c w0 : Float64Val) (I : Inp) (P : PIn) {σ : ℝ} (h : PointBoundAt c w0 I P σ)
    (L0 : 0 < I.L0) (tl : 0 ≤ I.t_lo.val) (tl1 : I.t_lo.val < 1) (tu : 0 ≤ I.t_up.val) (tu1 : I.t_up.val ≤ 1)
    (xlo xup : ℝ) (cells : List certificate_cells.Cell) (Z : certificate_cells.Out)
    (ch_nonneg : ∀ K ∈ cells, ∀ q, 0 ≤ (K.ch q).val)
    (boxes : ∀ K ∈ cells, 0 ≤ K.r1.val ∧ 0 ≤ K.z1.val ∧ K.r2.val ≤ P.H.val ∧ K.z2.val ≤ P.H.val)
    (H0 : 0 < P.H.val)
    (met : ∀ R x : ℝ, Point I P xlo xup R x → ∀ K ∈ cells, K.r1.val ≤ R * Real.sqrt (1 - x ^ 2) →
      R * Real.sqrt (1 - x ^ 2) ≤ K.r2.val → K.z1.val ≤ R * x → R * x ≤ K.z2.val →
      K ∈ Z.met ∧ Z.ell_lo.val ≤ K.ell.val * (I.L0 / (R + I.L0)) ∧ K.ell.val * (I.L0 / (R + I.L0)) ≤ Z.ell_hi.val)
    (chg : ∀ K ∈ Z.met, ∀ q, (1 + 90000 * u) * (K.ch q).val ≤ (Z.charges q).val)
    (ell_pos : ∀ K ∈ cells, 0 < K.ell.val)
    (lo : P.ell_lo = Z.ell_lo) (hi : P.ell_hi = Z.ell_hi)
    (c0 : P.ch0 = Z.charges 0) (c1 : P.ch1 = Z.charges 1) (c2 : P.ch2 = Z.charges 2) :
    ∀ R x : ℝ, Point I P xlo xup R x → ∀ K ∈ cells, K.r1.val ≤ R * Real.sqrt (1 - x ^ 2) →
      R * Real.sqrt (1 - x ^ 2) ≤ K.r2.val → K.z1.val ≤ R * x → R * x ≤ K.z2.val → ∀ k, P.k ≤ k →
      ∀ lam gp g0, Fields I P (R / (R + I.L0)) lam gp g0 →
      Ineq c w0 I σ (R / (R + I.L0)) (Real.sqrt (1 - x ^ 2)) lam gp g0 K.ell.val (K.ch 1).val (K.ch 2).val
        (K.ch 0).val k := by
  refine fun R x p K hK b1 b2 b3 b4 k hk lam gp g0 f => ?_
  obtain ⟨t1, t2, t0, t3, q0, es⟩ := point_numbers L0 tl tl1 tu tu1 p
  obtain ⟨mem, l1, l2⟩ := met R x p K hK b1 b2 b3 b4
  have le : ∀ q, (K.ch q).val ≤ (Z.charges q).val := by
    intro q
    refine le_trans (le_mul_of_one_le_left (ch_nonneg K hK q) ?_) (chg K mem q)
    have := u_nonneg
    linarith
  have far : I.L0 / (3 / 2 * P.H.val + I.L0) ≤ 1 - R / (R + I.L0) := by
    rw [es]
    have R0 := p.R0
    refine div_le_div_of_nonneg_left L0.le (by linarith) (add_le_add ?_ le_rfl)
    have x2 : 0 ≤ 1 - x ^ 2 := (Real.sqrt_pos.1 q0).le
    obtain ⟨r10, z10, r2H, z2H⟩ := boxes K hK
    have e : (R * Real.sqrt (1 - x ^ 2)) ^ 2 + (R * x) ^ 2 = R ^ 2 := by
      rw [mul_pow, Real.sq_sqrt x2]; ring
    have a := pow_le_pow_left₀ (mul_nonneg R0.le (Real.sqrt_nonneg _)) (b2.trans r2H) 2
    have b := pow_le_pow_left₀ (mul_nonneg R0.le p.x0) (b4.trans z2H) 2
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    have := sq_nonneg P.H.val
    nlinarith only [e, a, b, this]
  unfold Ineq
  exact h (R / (R + I.L0)) (Real.sqrt (1 - x ^ 2)) lam gp g0 K.ell.val (K.ch 0).val (K.ch 1).val (K.ch 2).val k
    t1 t2 t0.le t3 q0.le p.q (Or.inl ⟨t0, q0⟩) hk f.lam_le f.gp0 f.g00 f.gp_le f.gp_first f.g0_le f.g0_first
    (ell_pos K hK) (by rw [lo, es]; exact l1) (by rw [hi, es]; exact l2)
    (ch_nonneg K hK 0) (c0 ▸ le 0) (ch_nonneg K hK 1) (c1 ▸ le 1) (ch_nonneg K hK 2) (c2 ▸ le 2) (Or.inr far)

/-- `pointwise_at_points_at` for the number `σ` of `pointwise.contract`. -/
theorem pointwise_at_points (c w0 : Float64Val) (I : Inp) (P : PIn) (bound : PointBound c w0 I P)
    (L0 : 0 < I.L0) (tl : 0 ≤ I.t_lo.val) (tl1 : I.t_lo.val < 1) (tu : 0 ≤ I.t_up.val) (tu1 : I.t_up.val ≤ 1)
    (xlo xup : ℝ) (cells : List certificate_cells.Cell) (Z : certificate_cells.Out)
    (ch_nonneg : ∀ K ∈ cells, ∀ q, 0 ≤ (K.ch q).val)
    (boxes : ∀ K ∈ cells, 0 ≤ K.r1.val ∧ 0 ≤ K.z1.val ∧ K.r2.val ≤ P.H.val ∧ K.z2.val ≤ P.H.val)
    (H0 : 0 < P.H.val)
    (met : ∀ R x : ℝ, Point I P xlo xup R x → ∀ K ∈ cells, K.r1.val ≤ R * Real.sqrt (1 - x ^ 2) →
      R * Real.sqrt (1 - x ^ 2) ≤ K.r2.val → K.z1.val ≤ R * x → R * x ≤ K.z2.val →
      K ∈ Z.met ∧ Z.ell_lo.val ≤ K.ell.val * (I.L0 / (R + I.L0)) ∧ K.ell.val * (I.L0 / (R + I.L0)) ≤ Z.ell_hi.val)
    (chg : ∀ K ∈ Z.met, ∀ q, (1 + 90000 * u) * (K.ch q).val ≤ (Z.charges q).val)
    (ell_pos : ∀ K ∈ cells, 0 < K.ell.val)
    (lo : P.ell_lo = Z.ell_lo) (hi : P.ell_hi = Z.ell_hi)
    (c0 : P.ch0 = Z.charges 0) (c1 : P.ch1 = Z.charges 1) (c2 : P.ch2 = Z.charges 2) :
    ∃ σ : ℝ, 0 ≤ σ ∧ ∀ R x : ℝ, Point I P xlo xup R x → ∀ K ∈ cells, K.r1.val ≤ R * Real.sqrt (1 - x ^ 2) →
      R * Real.sqrt (1 - x ^ 2) ≤ K.r2.val → K.z1.val ≤ R * x → R * x ≤ K.z2.val → ∀ k, P.k ≤ k →
      ∀ lam gp g0, Fields I P (R / (R + I.L0)) lam gp g0 →
      Ineq c w0 I σ (R / (R + I.L0)) (Real.sqrt (1 - x ^ 2)) lam gp g0 K.ell.val (K.ch 1).val (K.ch 2).val
        (K.ch 0).val k := by
  obtain ⟨σ, σ0, h⟩ := bound
  exact ⟨σ, σ0, pointwise_at_points_at c w0 I P h L0 tl tl1 tu tu1 xlo xup cells Z ch_nonneg boxes H0 met chg ell_pos lo hi c0 c1 c2⟩

/-- **The same outside the square**, where `ell = cex / s` and the charges are 0. `out` is conclusion 5 of
`certificate_cells.contract` for a mesh cell with `outside`; such a point has `r >= H` or `z >= H` in the program's
`outside` (conclusion 4). -/
theorem pointwise_outside_at (c w0 : Float64Val) (I : Inp) (P : PIn) {σ : ℝ} (h : PointBoundAt c w0 I P σ)
    (L0 : 0 < I.L0) (tl : 0 ≤ I.t_lo.val) (tl1 : I.t_lo.val < 1) (tu : 0 ≤ I.t_up.val) (tu1 : I.t_up.val ≤ 1)
    (xlo xup cex : ℝ) (cex0 : 0 < cex) (lo : P.ell_lo.val ≤ cex) (hi : cex ≤ P.ell_hi.val)
    (ch : 0 ≤ P.ch0.val ∧ 0 ≤ P.ch1.val ∧ 0 ≤ P.ch2.val) :
    ∀ R x : ℝ, Point I P xlo xup R x → ∀ k, P.k ≤ k →
      ∀ lam gp g0, Fields I P (R / (R + I.L0)) lam gp g0 →
      Ineq c w0 I σ (R / (R + I.L0)) (Real.sqrt (1 - x ^ 2)) lam gp g0 (cex / (I.L0 / (R + I.L0))) 0 0 0 k := by
  refine fun R x p k hk lam gp g0 f => ?_
  obtain ⟨t1, t2, t0, t3, q0, es⟩ := point_numbers L0 tl tl1 tu tu1 p
  have s0 : 0 < I.L0 / (R + I.L0) := div_pos L0 (by linarith [p.R0])
  have prod : cex / (I.L0 / (R + I.L0)) * (I.L0 / (R + I.L0)) = cex := div_mul_cancel₀ _ s0.ne'
  unfold Ineq
  exact fun th cform S th' S' Thp Thm vpU SU Ap Am vpL SL D cf w' Cp Cm Bp Bm D2 r1 r2 r3 r4 r5 => by
    exact h (R / (R + I.L0)) (Real.sqrt (1 - x ^ 2)) lam gp g0 (cex / (I.L0 / (R + I.L0))) 0 0 0 k t1 t2 t0.le t3
      q0.le p.q (Or.inl ⟨t0, q0⟩) hk f.lam_le f.gp0 f.g00 f.gp_le f.gp_first f.g0_le f.g0_first (div_pos cex0 s0)
      (by rw [es, prod]; exact lo) (by rw [es, prod]; exact hi) le_rfl ch.1 le_rfl ch.2.1 le_rfl
      ch.2.2 (Or.inl rfl) th cform S th' S' Thp Thm vpU SU Ap Am vpL SL D cf w' Cp Cm Bp Bm D2 r1 r2 r3 r4 r5

/-- `pointwise_outside_at` for the number `σ` of `pointwise.contract`. -/
theorem pointwise_outside (c w0 : Float64Val) (I : Inp) (P : PIn) (bound : PointBound c w0 I P)
    (L0 : 0 < I.L0) (tl : 0 ≤ I.t_lo.val) (tl1 : I.t_lo.val < 1) (tu : 0 ≤ I.t_up.val) (tu1 : I.t_up.val ≤ 1)
    (xlo xup cex : ℝ) (cex0 : 0 < cex) (lo : P.ell_lo.val ≤ cex) (hi : cex ≤ P.ell_hi.val)
    (ch : 0 ≤ P.ch0.val ∧ 0 ≤ P.ch1.val ∧ 0 ≤ P.ch2.val) :
    ∃ σ : ℝ, 0 ≤ σ ∧ ∀ R x : ℝ, Point I P xlo xup R x → ∀ k, P.k ≤ k →
      ∀ lam gp g0, Fields I P (R / (R + I.L0)) lam gp g0 →
      Ineq c w0 I σ (R / (R + I.L0)) (Real.sqrt (1 - x ^ 2)) lam gp g0 (cex / (I.L0 / (R + I.L0))) 0 0 0 k := by
  obtain ⟨σ, σ0, h⟩ := bound
  exact ⟨σ, σ0, pointwise_outside_at c w0 I P h L0 tl tl1 tu tu1 xlo xup cex cex0 lo hi ch⟩

end weights.tail.tail_tests

#print axioms weights.tail.tail_tests.table_at_points
#print axioms weights.tail.tail_tests.pointwise_at_points
