import Audit.defect.ProjectedBoundCentreExact

/-!
# `defect/projected.py`, `centre_harmonics`: the contract

Page: `projected.md`, `centre_harmonics`. `defect.projected.centre_harmonics` is lines 331-347 for all components, nodes
and labels: the products of balls, `mids`, `rads`, the three rows of weights and the test that no weight is negative.
`centre_harmonics.contract` is conclusions 1 and 2 of the page.

* Conclusion 1: where `rads` is finite, `mids` and `rads` enclose the exact coefficient, for each component, node and
  label. A component without a term keeps 0 (`none`).
* Conclusion 2: the numbers of the first row are `≥ 0` and at least the exact upper weight; those of the other two rows
  are at least the exact weight times `1 - x²`. The weight is the product of the two balls of the grid, and the case of a
  negative high word is proved (`weight_high`).

Hypotheses, each a contract of another function: the samples and the matrix of the torus are enclosed, the integer product
fits (`MiddleFits`), a component is a trigonometric polynomial whose modes the torus resolves (`plan_centre_cell`), and the
balls of the weights are as `arb_to_ball` makes them.
Outside: `evaluate_batch`, the first call, the chunks (they only split the nodes), the sums of item 3, the number 0 of item 4.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd1b Common
open arith.kernels.balls (ball_mul_RR ball_mul_RR_def mag_R product_radius)

namespace defect.projected

namespace centre_harmonics

/-- What `ball_product` gets for one component: the rows of samples (`h`, `l` is the integer product). -/
structure Rows (m k N1 N2 : ℕ) where
  a : Fin m → Fin N1 × Fin N2 → RealBall
  h : Arr .real m k
  l : Arr .real m k
  row1 : Fin m → Float64Val
  row2 : Fin m → Float64Val
  radA : Fin m → Float64Val

/-- The columns of `torus_matrix`; label `j` has its real and imaginary part in the columns `re j`, `im j`. -/
structure Columns (k L N1 N2 : ℕ) where
  b : Fin k → Fin N1 × Fin N2 → RealBall
  col1 : Fin k → Float64Val
  col2 : Fin k → Float64Val
  radB : Fin k → Float64Val
  re : Fin L → Fin k
  im : Fin L → Fin k

/-- Line 334. -/
noncomputable def product (M : ArithModel) {m k L N1 N2 : ℕ} (R : Rows m k N1 N2) (C : Columns k L N1 N2) :
    BallMat .real m k :=
  arith.balls.ball_product M (k := .real) R.h R.l R.row1 R.row2 R.radA C.col1 C.col2 C.radB

/-- The returned `mids`, `rads` and the three rows of weights. -/
structure Out (m L : ℕ) where
  mids : Fin 3 → Fin m → Fin L → Bound.CF
  rads : Fin 3 → Fin m → Fin L → Float64Val
  weights : Fin 3 → Fin m → Float64Val

end centre_harmonics

open centre_harmonics

/-- Lines 331-347: `wt`, `wx` are the balls of the two one-dimensional weights at a node, `q` the ball of `1 - x²`. -/
noncomputable def centre_harmonics (M : ArithModel) {m k L N1 N2 : ℕ} (R : Fin 3 → Option (Rows m k N1 N2))
    (C : Columns k L N1 N2) (wt wx q : Fin m → RealBall) : Prog (Out m L) := Prog.any fun r =>
  (∀ c i j, match R c with
    | none => r.mids c i j = (float64Zero, float64Zero) ∧ r.rads c i j = float64Zero
    | some A => (r.mids c i j, r.rads c i j) ∈ Bound.centreEntry M (Fintype.card (Fin N1 × Fin N2))
        (product M A C i (C.re j)) (product M A C i (C.im j))) ∧
  (∀ i, float64Zero.le (Bound.upperW M (ball_mul_RR M (wt i) (wx i)))) ∧
  r.weights = fun c i =>
    let w := Bound.upperW M (ball_mul_RR M (wt i) (wx i))
    if c = 0 then w else M.mul_rn w (Bound.upperW M (q i))

namespace centre_harmonics

/-- What `arb_to_ball` (`orbit/tables.py`) gives for the exact number `x`: a small low word, and a radius that pays the
distance with a factor `1 + 4u`. -/
structure Made (a : RealBall) (x : ℝ) : Prop where
  small : a.hi.IsFin → a.lo.IsFin ∧ |a.lo.val| ≤ u * |a.hi.val|
  rad0 : NonNegOrInf a.rad
  pays : a.rad.IsFin → (1 + 4 * u) * |x - (a.hi.val + a.lo.val)| ≤ a.rad.val

/-- *Why*, item 2, for a ball of `arb_to_ball` with a negative high word. -/
lemma made_high {a : RealBall} {x : ℝ} (h : Made a x) (hf : a.hi.IsFin) (rf : a.rad.IsFin) (x0 : 0 ≤ x) :
    0 ≤ a.hi.val ∨ x ≤ a.hi.val + a.rad.val := by
  rcases le_or_gt 0 a.hi.val with c | c
  · exact Or.inl c
  refine Or.inr ?_
  have s := (h.small hf).2
  have p := h.pays rf
  rw [abs_of_neg c] at s
  have l := (abs_le.1 s).2
  have d := le_abs_self (x - (a.hi.val + a.lo.val))
  have u0 := u_pos
  have us := u_le
  have t : x + (1 - u) * -a.hi.val ≤ |x - (a.hi.val + a.lo.val)| := by linarith
  have t2 := mul_le_mul_of_nonneg_left t (show (0 : ℝ) ≤ 1 + 4 * u by linarith)
  have e1 : 0 ≤ u * x := mul_nonneg u0.le x0
  have e2 : 0 ≤ u * -a.hi.val * (3 - 4 * u) :=
    mul_nonneg (mul_nonneg u0.le (by linarith)) (by linarith)
  linarith only [t2, p, e1, e2]

lemma weight_high_real {h l m p Sg r X η t : ℝ} (hn : h < 0) (hl : |l| ≤ u * |h|)
    (mid : |h + l - m| ≤ 13 * u ^ 2 * p + 2 * η) (p0 : 0 ≤ p) (hp : 1 / 2 * p ≤ |m|) (X0 : 0 ≤ X)
    (Xm : X ≤ m + Sg) (hr : (1 + 4 * u) * Sg + t ≤ r) (η0 : 0 ≤ η) (ηt : 4 * η ≤ t) : X ≤ h + r := by
  have u0 := u_pos
  have us := u_le
  rw [abs_of_neg hn] at hl
  obtain ⟨q, hq⟩ : ∃ q, q = -h := ⟨_, rfl⟩
  have eh : h = -q := by linarith
  subst eh
  rw [neg_neg] at hl
  have q0 : 0 < q := by linarith
  obtain ⟨w, hw⟩ : ∃ w, w = u * q := ⟨_, rfl⟩
  have w0 : 0 ≤ w := by rw [hw]; exact mul_nonneg u0.le q0.le
  have wq : w ≤ q / 10 ^ 6 := by
    rw [hw]
    have := mul_le_mul_of_nonneg_right us q0.le
    linarith
  rw [← hw] at hl
  have l1 := abs_le.1 hl
  have m1 := abs_le.1 mid
  -- `13 u² p` is small against `u q`
  obtain ⟨z, hz⟩ : ∃ z, z = 13 * u ^ 2 * p := ⟨_, rfl⟩
  rw [← hz] at mid m1
  have z0 : 0 ≤ z := by rw [hz]; positivity
  have zp : z ≤ u * p / 10 ^ 6 := by
    rw [hz]
    have := mul_le_mul_of_nonneg_right us (mul_nonneg u0.le p0)
    linarith
  have zp' : z ≤ p / 10 ^ 6 := by
    have := mul_le_mul_of_nonneg_right us p0
    linarith
  have mb : |m| ≤ q + w + z + 2 * η := abs_le.2 ⟨by linarith [m1.2], by linarith [m1.1]⟩
  have pq : p ≤ 3 * q + 5 * η := by linarith
  have up : u * p ≤ 3 * w + 5 * η := by
    have := mul_le_mul_of_nonneg_left pq u0.le
    have e : u * η ≤ η := by
      have := mul_le_mul_of_nonneg_right (show u ≤ 1 by linarith) η0
      linarith
    rw [hw]
    linarith
  have S : q - w - z - 2 * η ≤ Sg := by linarith [m1.1]
  have uS := mul_le_mul_of_nonneg_left S (show (0 : ℝ) ≤ 4 * u by linarith)
  have rest : 4 * u * (w + z + 2 * η) ≤ (w + z + 2 * η) / 10 ^ 6 := by
    have := mul_le_mul_of_nonneg_right us (show (0 : ℝ) ≤ w + z + 2 * η by linarith)
    linarith
  have : 4 * w - (w + z + 2 * η) / 10 ^ 6 ≤ 4 * u * Sg := by linarith only [uS, rest, hw]
  linarith [m1.2, l1.2]

/-- *Why*, item 2, "the weight with `h < 0`": the product of two balls. -/
theorem weight_high (M : ArithModel) {a b : RealBall} {x y : ℝ} (ha : Made a x) (hb : Made b y)
    (rf : (ball_mul_RR M a b).rad.IsFin) (hf : (ball_mul_RR M a b).hi.IsFin) (xy : 0 ≤ x * y) :
    0 ≤ (ball_mul_RR M a b).hi.val ∨ x * y ≤ (ball_mul_RR M a b).hi.val + (ball_mul_RR M a b).rad.val := by
  rcases le_or_gt 0 (ball_mul_RR M a b).hi.val with c | c
  · exact Or.inl c
  refine Or.inr ?_
  obtain ⟨-, -, k3, k4, -⟩ := ball_mul_RR.contract M a b
  obtain ⟨fra, frb, fa, fb⟩ := k3 rf
  have u0 := u_pos
  have us := u_le
  have weak : ∀ (s : RealBall) (z : ℝ), Made s z → SmallLow s.hi s.lo := fun s z h f => by
    refine ⟨(h.small f).1, (h.small f).2.trans ?_⟩
    have := mul_nonneg u0.le (abs_nonneg s.hi.val)
    linarith
  obtain ⟨-, -, -, low, mid⟩ := k4 (weak a x ha) (weak b y hb) hf
  have hrad : (ball_mul_RR M a b).rad = product_radius M (mag_R a) a.rad (mag_R b) b.rad float64Pow2Neg103 := by
    rw [ball_mul_RR_def]
  obtain ⟨ma1, -, ma3⟩ := arith.kernels.balls.mag_R.contract a
  obtain ⟨mb1, -, mb3⟩ := arith.kernels.balls.mag_R.contract b
  have c0 : NonNegOrInf float64Pow2Neg103 := nonNegOrInf_of_fin trivial (zpow_nonneg (by norm_num) _)
  have rl := (product_radius.contract M (ra := a.rad) (rb := b.rad) ma1 mb1 c0).2.2 ha.rad0 hb.rad0 (hrad ▸ rf)
  rw [← hrad, ma3, mb3] at rl
  have ra0 := ha.rad0.2 fra
  have rb0 := hb.rad0.2 frb
  have cv : 0 ≤ float64Pow2Neg103.val := c0.2 trivial
  have pa := ha.pays fra
  have pb := hb.pays frb
  have sa := (ha.small fa).2
  have sb := (hb.small fb).2
  generalize float64Pow2Neg103.val = cc at rl cv
  generalize (ball_mul_RR M a b).rad.val = r at rl ⊢
  generalize (ball_mul_RR M a b).hi.val = h at *
  generalize (ball_mul_RR M a b).lo.val = l at *
  generalize a.hi.val = h1 at *
  generalize b.hi.val = h2 at *
  generalize a.lo.val = l1 at *
  generalize b.lo.val = l2 at *
  generalize a.rad.val = r1 at *
  generalize b.rad.val = r2 at *
  have n1 : |h1 + l1| ≤ (1 + 2 * u) * |h1| := by
    have := abs_add_le h1 l1
    have := mul_nonneg u0.le (abs_nonneg h1)
    linarith
  have n2 : |h2 + l2| ≤ (1 + 2 * u) * |h2| := by
    have := abs_add_le h2 l2
    have := mul_nonneg u0.le (abs_nonneg h2)
    linarith
  have big : ∀ s t : ℝ, |t| ≤ u * |s| → 3 / 4 * |s| ≤ |s + t| := by
    intro s t st
    have := abs_sub_abs_le_abs_sub s (-t)
    rw [sub_neg_eq_add, abs_neg] at this
    have := mul_le_mul_of_nonneg_right us (abs_nonneg s)
    have := abs_nonneg s
    linarith
  set D1 := |x - (h1 + l1)| with hD1
  set D2 := |y - (h2 + l2)| with hD2
  have d1 : 0 ≤ D1 := abs_nonneg _
  have d2 : 0 ≤ D2 := abs_nonneg _
  refine weight_high_real (m := (h1 + l1) * (h2 + l2)) (p := |h1 * h2|)
    (Sg := |h1 + l1| * D2 + |h2 + l2| * D1 + D1 * D2) (η := etaMin) (t := 2 ^ (-1000 : ℤ)) c low mid
    (abs_nonneg _) ?_ xy ?_ (le_trans ?_ rl) etaMin_nonneg ?_
  · rw [abs_mul, abs_mul]
    have := mul_le_mul (big h1 l1 sa) (big h2 l2 sb) (mul_nonneg (by norm_num) (abs_nonneg _)) (abs_nonneg _)
    have := mul_nonneg (abs_nonneg h1) (abs_nonneg h2)
    linarith
  · have e : x * y = (h1 + l1) * (h2 + l2) + ((h1 + l1) * (y - (h2 + l2)) + (h2 + l2) * (x - (h1 + l1)) +
        (x - (h1 + l1)) * (y - (h2 + l2))) := by ring
    rw [e]
    refine add_le_add le_rfl (add_le_add (add_le_add ?_ ?_) ?_)
    all_goals exact (le_abs_self _).trans (abs_mul _ _).le
  · have t1 : (1 + 4 * u) * (|h1 + l1| * D2) ≤ (1 + 2 * u) * |h1| * ((1 + 2 * u) * |h2| * cc + r2) := by
      have := mul_le_mul n1 pb (mul_nonneg (by linarith) d2) (mul_nonneg (by linarith) (abs_nonneg _))
      have := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + 2 * u) (abs_nonneg h1))
        (mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + 2 * u) (abs_nonneg h2)) cv)
      linarith
    have t2 : (1 + 4 * u) * (|h2 + l2| * D1) ≤ (1 + 2 * u) * |h2| * r1 := by
      have := mul_le_mul n2 pa (mul_nonneg (by linarith) d1) (mul_nonneg (by linarith) (abs_nonneg _))
      linarith
    have t3 : (1 + 4 * u) * (D1 * D2) ≤ r2 * r1 := by
      have a1 := mul_le_mul pa pb (mul_nonneg (by linarith) d2) ra0
      have a2 := mul_nonneg (mul_nonneg d1 d2) (mul_nonneg u0.le (by linarith : (0 : ℝ) ≤ 4 * (1 + 4 * u)))
      linarith
    linarith
  · rw [etaMin_eq, show (-1000 : ℤ) = 1 + 1 + (-1002) by norm_num, zpow_add₀ two_ne_zero, zpow_add₀ two_ne_zero]
    have := zpow_le_zpow_right₀ (one_le_two : (1 : ℝ) ≤ 2) (show (-1074 : ℤ) ≤ -1002 by norm_num)
    rw [zpow_one]
    linarith

/-- The upper end of the ball of a weight is at least the exact weight, for either sign of the high word. -/
lemma upper_made (M : ArithModel) {a : RealBall} {x : ℝ} (h : Made a x) (x0 : 1 / 10 ^ 100 ≤ x)
    (fin : (Bound.upperW M a).IsFin) : (1 + 3 * u) * x ≤ (Bound.upperW M a).val := by
  have f := add_rn_isFin_args M (mul_rn_isFin_args M fin).1
  have g := add_rn_isFin_args M f.1
  have x00 : 0 ≤ x := le_trans (by positivity) x0
  have rad0 := h.rad0.2 f.2
  refine Bound.upperW.contract M fin (by rwa [pow_one]) ?_ rad0 (made_high h g.1 f.2 x00)
  have p := h.pays f.2
  have := le_abs_self (x - (a.hi.val + a.lo.val))
  have := mul_nonneg u_nonneg (abs_nonneg (x - (a.hi.val + a.lo.val)))
  linarith

lemma upper_weight (M : ArithModel) {a b : RealBall} {x y : ℝ} (ha : Made a x) (hb : Made b y)
    (xy : 1 / 10 ^ 100 ≤ x * y) (fin : (Bound.upperW M (ball_mul_RR M a b)).IsFin) :
    (1 + 3 * u) * (x * y) ≤ (Bound.upperW M (ball_mul_RR M a b)).val := by
  have f := add_rn_isFin_args M (mul_rn_isFin_args M fin).1
  have g := add_rn_isFin_args M f.1
  have lof := (Bound.abs_facts g.2).1
  have xy0 : 0 ≤ x * y := le_trans (by positivity) xy
  obtain ⟨k1, k2, k3, -, -⟩ := ball_mul_RR.contract M a b
  obtain ⟨fra, frb, fa, fb⟩ := k3 f.2
  have enc : ∀ (s : RealBall) (z : ℝ), Made s z → s.hi.IsFin → s.rad.IsFin → _root_.Encloses s z := by
    intro s z h hf rf
    refine .of_finite hf (h.small hf).1 rf (h.small hf).2 ?_
    have p := h.pays rf
    have := mul_nonneg u_nonneg (abs_nonneg (z - (s.hi.val + s.lo.val)))
    linarith
  have e := k1 x y (enc a x ha fa fra) (enc b y hb fb frb)
  have v := arith.kernels.balls.ball_facts_R e f.2 g.1
  refine Bound.upperW.contract M fin (by rwa [pow_one]) ?_ ((k2 ha.rad0 hb.rad0).2 f.2)
    (weight_high M ha hb f.2 g.1 xy0)
  have d := v.2.2.2.1
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at d
  linarith [le_abs_self (x * y - ((ball_mul_RR M a b).hi.val + (ball_mul_RR M a b).lo.val))]

/-- The rows of one component fit: the hypotheses of `ball_product.contract_low`. -/
structure Fits {m k L N1 N2 : ℕ} (R : Rows m k N1 N2) (C : Columns k L N1 N2)
    (A : Fin m → Fin N1 × Fin N2 → ℂ) : Prop where
  left : arith.MatrixCallsLow.RowsFitLow (k := .real) R.a A R.radA
  product : arith.balls.MiddleFits (k := .real) R.h R.l R.row1 R.row2 C.col1 C.col2 fun i j =>
    ∑ t, arith.balls.midpoint (k := .real) (R.a i t) * arith.balls.midpoint (k := .real) (C.b j t)
  norm_a : ∀ i, ∑ t, ‖arith.balls.midpoint (k := .real) (R.a i t)‖ ^ 2 ≤ (R.row2 i).val ^ 2

/-- **The contract of `centre_harmonics`**, conclusions 1 and 2 of the page. `co c i w` is the exact coefficient of the
mode `w` of component `c` at node `i`, `S` the modes of `F₀`; `W i` and `V i` are the exact one-dimensional upper weights
at node `i`, `Y i` is `1 - x²` there. -/
theorem contract (M : ArithModel) {m k L N1 N2 : ℕ} (n1 : 0 < N1) (n2 : 0 < N2)
    {R : Fin 3 → Option (Rows m k N1 N2)} {C : Columns k L N1 N2} {wt wx q : Fin m → RealBall}
    {A : Fin 3 → Fin m → Fin N1 × Fin N2 → ℂ} {B : Fin k → Fin N1 × Fin N2 → ℂ}
    (fits : ∀ c r, R c = some r → Fits r C (A c))
    (right : arith.MatrixCallsLow.RowsFitLow (k := .real) C.b B C.radB)
    (norm_b : ∀ j, ∑ t, ‖arith.balls.midpoint (k := .real) (C.b j t)‖ ^ 2 ≤ (C.col1 j).val ^ 2)
    (S : Finset (ℤ × ℤ)) (co : Fin 3 → Fin m → ℤ × ℤ → ℂ)
    (size : ∀ w ∈ S, 2 * |w.1| + 1 ≤ N1 ∧ 2 * |w.2| + 1 ≤ N2)
    (sample : ∀ c i t, A c i t = ∑ w ∈ S, co c i w * (Bound.wave N1 w.1 (t.1 : ℕ) * Bound.wave N2 w.2 (t.2 : ℕ)))
    (empty : ∀ c, R c = none → ∀ i w, co c i w = 0)
    (label : Fin L → ℤ × ℤ) (l1 : ∀ j, 2 * |(label j).1| < N1) (l2 : ∀ j, 2 * |(label j).2| < N2)
    (matrix : ∀ j (t : Fin N1 × Fin N2), B (C.re j) t + Complex.I * B (C.im j) t =
      Bound.wave N1 (-(label j).1) (t.1 : ℕ) * Bound.wave N2 (-(label j).2) (t.2 : ℕ))
    {W V Y : Fin m → ℝ} (hW : ∀ i, Made (wt i) (W i)) (hV : ∀ i, Made (wx i) (V i)) (hY : ∀ i, Made (q i) (Y i))
    (low : ∀ i, 1 / 10 ^ 100 ≤ W i * V i ∧ 1 / 10 ^ 100 ≤ Y i) :
    ∀ r ∈ centre_harmonics M R C wt wx q,
      (∀ c i j, (r.rads c i j).IsFin → Bound.CFin (r.mids c i j) ∧ 0 ≤ (r.rads c i j).val ∧
        ‖(if label j ∈ S then co c i (label j) else 0) - Bound.cv (r.mids c i j)‖
          ≤ (1 + 6 * u) * (r.rads c i j).val + 16 * etaMin) ∧
      (∀ i, float64Zero.le (r.weights 0 i)) ∧
      (∀ i, (r.weights 0 i).IsFin → W i * V i ≤ (r.weights 0 i).val) ∧
      ∀ c i, c ≠ 0 → (r.weights c i).IsFin → W i * V i * Y i ≤ (r.weights c i).val := by
  rintro r ⟨entries, test, weights⟩
  refine ⟨fun c i j fin => ?_, fun i => ?_, fun i fin => ?_, fun c i c0 fin => ?_⟩
  · have e := entries c i j
    match h : R c with
    | none =>
      rw [h] at e
      simp only at e
      rw [e.1, e.2, empty c h]
      have z : Bound.cv (float64Zero, float64Zero) = 0 := rfl
      refine ⟨⟨trivial, trivial⟩, le_rfl, ?_⟩
      rw [z, ite_self, sub_zero, norm_zero, val_float64Zero, mul_zero, zero_add]
      exact mul_nonneg (by norm_num) etaMin_nonneg
    | some a =>
      rw [h] at e
      have f := fits c a h
      exact Bound.centre_harmonics.coefficient_enclosed M n1 n2 f.left right f.product f.norm_a norm_b i (C.re j)
        (C.im j) e fin S (co c i) size (label j) (l1 j) (l2 j) (sample c i) (matrix j)
  · rw [weights]
    simpa using test i
  · rw [weights] at fin ⊢
    simp only [if_true] at fin ⊢
    have := upper_weight M (hW i) (hV i) (low i).1 fin
    have p : 0 ≤ W i * V i := le_trans (by positivity) (low i).1
    have := mul_nonneg u_nonneg p
    linarith
  · rw [weights] at fin ⊢
    simp only [if_neg c0] at fin ⊢
    have g := mul_rn_isFin_args M fin
    have a := upper_weight M (hW i) (hV i) (low i).1 g.1
    have b := upper_made M (hY i) (low i).2 g.2
    have p : 0 ≤ W i * V i := le_trans (by positivity) (low i).1
    have p' : 0 ≤ Y i := le_trans (by positivity) (low i).2
    have u0 := u_nonneg
    have ab := mul_le_mul a b (mul_nonneg (by linarith) p') (le_trans (mul_nonneg (by linarith) p) a)
    rw [mul_rn_val M fin]
    refine le_trans ?_ (rn_ge M (le_trans (mul_nonneg (mul_nonneg (by linarith) p) (mul_nonneg (by linarith) p')) ab))
    have pp : 1 / 10 ^ 200 ≤ W i * V i * Y i := by
      have := mul_le_mul (low i).1 (low i).2 (by positivity) p
      refine le_trans (le_of_eq ?_) this
      rw [div_mul_div_comm, ← pow_add, one_mul]
    have tiny : etaMin / 2 ≤ u * (W i * V i * Y i) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left pp u0)
      have c : (10 : ℝ) ^ 200 ≤ 2 ^ 800 := by
        rw [show (2 : ℝ) ^ 800 = (2 ^ 4) ^ 200 by rw [← pow_mul]]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) 200
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) c) u0)
      rw [etaMin_half_eq, u_eq, one_div, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ two_ne_zero]
      exact zpow_le_zpow_right₀ one_le_two (by norm_num)
    have k : 1 + u ≤ (1 - u) * ((1 + 3 * u) * (1 + 3 * u)) := by rw [u_eq]; norm_num
    have k1 := mul_le_mul_of_nonneg_right k (mul_nonneg p p')
    have k2 := mul_le_mul_of_nonneg_left ab one_sub_u_nonneg
    linarith

end centre_harmonics

end defect.projected

#print axioms defect.projected.centre_harmonics.contract
