import Audit.Common.Library
import Audit.holds.covers

/-!
# `holds/enclosures.py`: the Gauss rule and the weights of the pieces

Page: `enclosures.md`, sections `gauss_rule` and `HoldErrors.weights_of_pieces`. So far these two functions.

No supporting theorem is used for them. The old `rnd_503` speaks of numbers of the host, not of the Arb tests of
`gauss_rule`. The old `rnd_369` speaks of the weight times the Jacobian at the Gauss nodes and needs that no product
is tiny; the page of `weights_of_pieces` claims the bound on all of `[-1, 1]`.
-/

open NSOrbit NSOrbit.KitFloat Common Assume
open holds.covers (boundary_value pyMax flit fadd fsub fmul fdiv)

namespace holds.enclosures

/-! ### Facts on rounding -/

private lemma u_small : u ≤ 1 / 10 ^ 15 := KitFloat.u_le

private lemma eta_small : etaMin ≤ 1 / 10 ^ 30 := by
  have h : etaMin ≤ (2 : ℝ) ^ (-100 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  exact h.trans (by norm_num)

/-- Half of a 64-bit number is stored with an error of at most `η / 2` (it is exact above the smallest numbers). -/
private lemma half_error (M : ArithModel) {s : ℝ} (hs : IsFloat64Unbounded s) :
    |M.rn (s / 2) - s / 2| ≤ etaMin / 2 := by
  have h0 : (0 : ℝ) ≤ etaMin / 2 := by linarith [etaMin_pos]
  obtain ⟨m, e, hm, he, rfl⟩ := hs
  have two : (2 : ℝ) ≠ 0 := by norm_num
  have split : ∀ k : ℤ, (2 : ℝ) ^ k / 2 = (2 : ℝ) ^ (k - 1) := fun k => by
    rw [zpow_sub_one₀ two]; ring
  by_cases h : -1074 ≤ e - 1
  · have hf : IsFloat64Unbounded ((m : ℝ) * (2 : ℝ) ^ e / 2) :=
      ⟨m, e - 1, hm, h, by rw [mul_div_assoc, split]⟩
    rw [rn_of_unbounded M hf, sub_self, abs_zero]; exact h0
  have e0 : e = -1074 := by omega
  subst e0
  have hm' := abs_le.1 hm
  have key : ∀ k : ℤ, |k| ≤ 2 ^ 53 - 1 → |(m : ℝ) - 2 * k| ≤ 1 →
      |M.rn ((m : ℝ) * (2 : ℝ) ^ (-1074 : ℤ) / 2) - (m : ℝ) * (2 : ℝ) ^ (-1074 : ℤ) / 2| ≤ etaMin / 2 := by
    intro k hk h1
    have hf : IsFloat64Unbounded ((k : ℝ) * (2 : ℝ) ^ (-1074 : ℤ)) := ⟨k, -1074, hk, le_rfl, rfl⟩
    refine (M.rn_nearest _ _ hf).trans ?_
    have e1 : (k : ℝ) * (2 : ℝ) ^ (-1074 : ℤ) - (m : ℝ) * (2 : ℝ) ^ (-1074 : ℤ) / 2
        = -(((m : ℝ) - 2 * k) * (etaMin / 2)) := by unfold etaMin; ring
    rw [e1, abs_neg, abs_mul, abs_of_nonneg h0]
    exact mul_le_of_le_one_left h0 h1
  rcases Int.even_or_odd' m with ⟨k, rfl | rfl⟩
  · refine key k (abs_le.2 ⟨by omega, by omega⟩) ?_
    push_cast; rw [sub_self, abs_zero]; norm_num
  · refine key k (abs_le.2 ⟨by omega, by omega⟩) ?_
    push_cast; rw [add_sub_cancel_left, abs_one]

/-- Twice a 64-bit number is a number of the format without the limit of size. -/
private lemma double_unbounded {s : ℝ} (hs : IsFloat64Unbounded s) : IsFloat64Unbounded (2 * s) := by
  obtain ⟨m, e, hm, he, rfl⟩ := hs
  refine ⟨m, e + 1, hm, by omega, ?_⟩
  rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring

private lemma rn_two_sided (M : ArithModel) (x : ℝ) :
    x - (u * |x| + etaMin / 2) ≤ M.rn x ∧ M.rn x ≤ x + (u * |x| + etaMin / 2) := by
  have h := abs_le.1 (abs_rn_sub_le M x)
  constructor <;> linarith [h.1, h.2]

private lemma lt_of_fin {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) (h : a.val < b.val) :
    Float64Val.lt a b := by
  obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin ha
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin hb
  exact h

private lemma pyMax_fin {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) :
    (pyMax a b).IsFin ∧ (pyMax a b).val = max a.val b.val := by
  obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin ha
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin hb
  unfold holds.covers.pyMax
  change _ ∧ _ = max x y
  split_ifs with h
  · change x < y at h
    exact ⟨trivial, (max_eq_right h.le).symm⟩
  · change ¬ x < y at h
    exact ⟨trivial, (max_eq_left (not_lt.1 h)).symm⟩

/-! ## `gauss_rule` -/

/-- `gauss_rule`, lines 61-71. `x a`, `w a` are the exact nodes and weights of the Gauss rule with `m = N + 2` nodes
on `[-1, 1]`, in increasing order of the nodes (specification FLINT: this is what Arb encloses; their properties are
not used here). The rule of NumPy is only a proposal: any numbers. For each `a` the two differences are enclosed by Arb
and compared with the double written `2e-15`. -/
noncomputable irreducible_def gauss_rule (M : ArithModel) (N : ℕ) (x w : Fin (N + 2) → ℝ) :
    Prog ((Fin (N + 2) → Float64Val) × (Fin (N + 2) → Float64Val)) := do
  Prog.require (N ≤ 24)
  let nodes ← Prog.any fun _ : Fin (N + 2) → Float64Val => True
  let weights ← Prog.any fun _ : Fin (N + 2) → Float64Val => True
  let _ ← Prog.each fun a : Fin (N + 2) => (do
    let dx ← Arb.of (x a - (nodes a).val)
    let dw ← Arb.of (w a - (weights a).val)
    Prog.require ((nodes a).IsFin ∧ (weights a).IsFin ∧
      |dx.mid| + dx.rad < (lit M (2 / 10 ^ 15)).val ∧ |dw.mid| + dw.rad < (lit M (2 / 10 ^ 15)).val) : Prog Unit)
  pure (nodes, weights)

private lemma limit_bounds (M : ArithModel) :
    (19 : ℝ) / 10 ^ 16 ≤ (lit M (2 / 10 ^ 15)).val ∧ (lit M (2 / 10 ^ 15)).val ≤ 2 / 10 ^ 15 * (1 + u) := by
  have hv : (lit M (2 / 10 ^ 15)).val = M.rn (2 / 10 ^ 15) :=
    (lit_val M (by
      rw [abs_of_nonneg (by positivity)]; exact le_trans (by norm_num) two_le_omegaMax)).2
  have hn : (2 : ℝ) ^ (-1022 : ℤ) ≤ |(2 : ℝ) / 10 ^ 15| := by
    rw [abs_of_nonneg (by positivity)]
    exact le_trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show (-1022 : ℤ) ≤ -60 by norm_num))
      (by norm_num)
  have h := abs_le.1 (rn_rel_err M (Or.inr hn))
  rw [abs_of_nonneg (show (0 : ℝ) ≤ 2 / 10 ^ 15 by positivity)] at h
  rw [hv]
  have := u_small
  constructor <;> linarith [h.1, h.2]

private lemma arb_abs_le {a : Arb} {y : ℝ} (h : a.Contains y) : |y| ≤ |a.mid| + a.rad := by
  have h1 := abs_sub_abs_le_abs_sub y a.mid
  unfold Arb.Contains at h
  linarith

/-- **`gauss_rule`** (lines 61-71). A result exists only for `N <= 24`; it has `m = N + 2` nodes and weights. Each is
within the double written `2e-15`, so within `2·10^-15 (1 + u)`, of the exact one. A weight above `0.0176` has a
relative error below `1.2·10^-13`; nodes whose exact values are more than `5·10^-15` apart keep their order.
`0.0176 < w a`: the page states it for all weights of the rule with 20 nodes; it is a property of that rule and is not
proved here. -/
theorem gauss_rule.contract (M : ArithModel) (N : ℕ) (x w : Fin (N + 2) → ℝ)
    (r : (Fin (N + 2) → Float64Val) × (Fin (N + 2) → Float64Val)) (hr : r ∈ gauss_rule M N x w) :
    N ≤ 24 ∧
    (∀ a, (r.1 a).IsFin ∧ (r.2 a).IsFin ∧
      |(r.1 a).val - x a| < 2 / 10 ^ 15 * (1 + u) ∧ |(r.2 a).val - w a| < 2 / 10 ^ 15 * (1 + u)) ∧
    (∀ a, (176 : ℝ) / 10 ^ 4 < w a → ∃ δ : ℝ, |δ| < 12 / 10 ^ 14 ∧ (r.2 a).val = w a * (1 + δ)) ∧
    (∀ a b, x a + 5 / 10 ^ 15 < x b → (r.1 a).val < (r.1 b).val) := by
  rw [gauss_rule_def] at hr
  obtain ⟨_, hN, hr⟩ := Prog.mem_bind.1 hr
  obtain ⟨nodes, _, hr⟩ := Prog.mem_bind.1 hr
  obtain ⟨weights, _, hr⟩ := Prog.mem_bind.1 hr
  obtain ⟨_, ht, hr⟩ := Prog.mem_bind.1 hr
  rw [Prog.mem_require] at hN
  rw [Prog.mem_pure] at hr
  subst hr
  have all : ∀ a, (nodes a).IsFin ∧ (weights a).IsFin ∧
      |(nodes a).val - x a| < 2 / 10 ^ 15 * (1 + u) ∧ |(weights a).val - w a| < 2 / 10 ^ 15 * (1 + u) := by
    intro a
    obtain ⟨dx, hdx, h⟩ := Prog.mem_bind.1 (Prog.mem_each.1 ht a)
    obtain ⟨dw, hdw, h⟩ := Prog.mem_bind.1 h
    rw [Prog.mem_require] at h
    obtain ⟨f1, f2, h1, h2⟩ := h
    refine ⟨f1, f2, ?_, ?_⟩
    · rw [abs_sub_comm]
      exact lt_of_le_of_lt (arb_abs_le hdx) (lt_of_lt_of_le h1 (limit_bounds M).2)
    · rw [abs_sub_comm]
      exact lt_of_le_of_lt (arb_abs_le hdw) (lt_of_lt_of_le h2 (limit_bounds M).2)
  have small : 2 / 10 ^ 15 * (1 + u) ≤ (21 : ℝ) / 10 ^ 16 := by have := u_small; linarith
  refine ⟨hN, all, fun a ha => ?_, fun a b hab => ?_⟩
  · have w0 : 0 < w a := lt_trans (by norm_num) ha
    refine ⟨((weights a).val - w a) / w a, ?_, ?_⟩
    · rw [abs_div, abs_of_pos w0, div_lt_iff₀ w0]
      have := lt_of_lt_of_le (all a).2.2.2 small
      linarith
    · field_simp
      ring
  · have h1 := abs_lt.1 (lt_of_lt_of_le (all a).2.2.1 small)
    have h2 := abs_lt.1 (lt_of_lt_of_le (all b).2.2.1 small)
    change (nodes a).val < (nodes b).val
    linarith [h1.2, h2.1]

/-- With `N <= 24` there is a result (nodes of `[-1, 1]`, weights of `[0, 2]`): the proposal of the nearest doubles
passes the tests. -/
theorem gauss_rule.exists_result (M : ArithModel) (N : ℕ) (hN : N ≤ 24) (x w : Fin (N + 2) → ℝ)
    (hx : ∀ a, |x a| ≤ 1) (hw : ∀ a, |w a| ≤ 2) : ∃ r, r ∈ gauss_rule M N x w := by
  have close : ∀ y : ℝ, |y| ≤ 2 → (lit M y).IsFin ∧ |y - (lit M y).val| < (lit M (2 / 10 ^ 15)).val := by
    intro y hy
    have h := lit_val M (hy.trans two_le_omegaMax)
    refine ⟨h.1, ?_⟩
    rw [h.2, abs_sub_comm]
    have h1 := abs_rn_sub_le M y
    have h2 := mul_le_mul_of_nonneg_left hy u_pos.le
    have : u * 2 = 1 / 4503599627370496 := by unfold u; norm_num
    have := eta_small
    have := (limit_bounds M).1
    linarith
  rw [gauss_rule_def]
  refine Prog.exists_bind (Prog.exists_require hN) fun _ _ => ?_
  refine ⟨(fun a => lit M (x a), fun a => lit M (w a)), Prog.mem_bind.2 ⟨fun a => lit M (x a), trivial,
    Prog.mem_bind.2 ⟨fun a => lit M (w a), trivial, Prog.mem_bind.2 ⟨fun _ => (), ?_, rfl⟩⟩⟩⟩
  refine Prog.mem_each.2 fun a => ?_
  have h1 := close (x a) ((hx a).trans (by norm_num))
  have h2 := close (w a) (hw a)
  refine Prog.mem_bind.2 ⟨⟨x a - (lit M (x a)).val, 0, le_rfl⟩, ?_, Prog.mem_bind.2
    ⟨⟨w a - (lit M (w a)).val, 0, le_rfl⟩, ?_, ?_⟩⟩
  · change |_ - _| ≤ (0 : ℝ); rw [sub_self, abs_zero]
  · change |_ - _| ≤ (0 : ℝ); rw [sub_self, abs_zero]
  · refine Prog.mem_require.2 ⟨h1.1, h2.1, ?_, ?_⟩
    · rw [add_zero]; exact h1.2
    · rw [add_zero]; exact h2.2

/-! ## `HoldErrors.weights_of_pieces` -/

/-- The exact curve of a side `(kind, c)` at `v`: the constant `c`, the line `c v`, the arc `√(c² - v²)`. -/
noncomputable def side (s : ℕ × Float64Val) (v : ℝ) : ℝ :=
  if s.1 = 0 then s.2.val else if s.1 = 1 then s.2.val * v else Real.sqrt (s.2.val ^ 2 - v ^ 2)

/-- What the page assumes of a side at an end `v` of the piece. `2^-500 <= c` for an arc: the page does not name it;
`covers.pieces` supplies it (circles have radius at least `9·10^-13`, `holds/covers.py:78, 86`). -/
structure SideOk (s : ℕ × Float64Val) (v : ℝ) : Prop where
  kind : s.1 < 3
  fin : s.2.IsFin
  size : |side s v| ≤ 5800
  arc : s.1 = 2 → (2 : ℝ) ^ (-500 : ℤ) ≤ s.2.val ∧ s.2.val ≤ 5800 ∧ 4899 / 10000 * s.2.val ≤ side s v

/-- A row of `covers.pieces` (or a half of one) that is not polar. -/
structure PieceOk (q : holds.covers.pieces.Row) : Prop where
  a_fin : q.a.IsFin
  b_fin : q.b.IsFin
  /-- `0 <= a <= b`: `covers.pieces`, conclusion (b). -/
  a_nonneg : 0 ≤ q.a.val
  a_le_b : q.a.val ≤ q.b.val
  lo_a : SideOk q.lo q.a.val
  lo_b : SideOk q.lo q.b.val
  hi_a : SideOk q.hi q.a.val
  hi_b : SideOk q.hi q.b.val
  /-- The lower side is not negative: all slopes and roots of `holds/covers.py:90-107` are `>= 0`, and so are its
  constants `r1`, `z1` (data check `0 <= r1`, `0 <= z1`, `models/exact_checks.py:236-238`; `covers.md`, `pieces`,
  Assumes). Without it the bound `T` is false: if all four values are negative, the factor `1 + 10^-12` lowers
  them. -/
  lo_a_nonneg : 0 ≤ side q.lo q.a.val
  lo_b_nonneg : 0 ≤ side q.lo q.b.val

/-- `weights_of_pieces`, lines 536-547: the held values `(lo_a, lo_b)`, `(hi_a, hi_b)` of the two sides at the ends.
An upper arc is replaced by its tangent at the held middle. -/
noncomputable def HoldErrors.weights_of_pieces.ends (M : ArithModel) (q : holds.covers.pieces.Row) :
    (Float64Val × Float64Val) × (Float64Val × Float64Val) :=
  let mid := M.div_rn (M.add_rn q.a q.b) float64Two
  let half_w := M.div_rn (M.sub_rn q.b q.a) float64Two
  let lo := (boundary_value M q.lo.1 q.lo.2 q.a, boundary_value M q.lo.1 q.lo.2 q.b)
  let hi :=
    if q.hi.1 < 2 then (boundary_value M q.hi.1 q.hi.2 q.a, boundary_value M q.hi.1 q.hi.2 q.b)
    else
      let apex := boundary_value M 2 q.hi.2 mid
      let step := M.mul_rn (M.div_rn mid apex) half_w
      (M.add_rn apex step, M.sub_rn apex step)
  (lo, hi)

/-- `weights_of_pieces`, lines 550-553: the three numbers `(A, B, T)` of one piece. -/
noncomputable def HoldErrors.weights_of_pieces.line (M : ArithModel) (lo hi : Float64Val × Float64Val) :
    Float64Val × Float64Val × Float64Val :=
  let t := lit M (1 / 10 ^ 11)
  let gap_a := M.add_rn (pyMax (M.sub_rn hi.1 lo.1) float64Zero) t
  let gap_b := M.add_rn (pyMax (M.sub_rn hi.2 lo.2) float64Zero) t
  let top := pyMax (pyMax (pyMax hi.1 hi.2) lo.1) lo.2
  (M.div_rn (M.add_rn gap_a gap_b) float64Two, M.div_rn (M.sub_rn gap_b gap_a) float64Two,
    M.add_rn (M.mul_rn top (M.add_rn float64One (lit M (1 / 10 ^ 12)))) t)

/-- `HoldErrors.weights_of_pieces`, lines 530-554: for each piece the four values, the test of line 548, and the
three numbers. The pieces do not depend on each other. -/
noncomputable irreducible_def HoldErrors.weights_of_pieces (M : ArithModel) {n : ℕ}
    (P : Fin n → holds.covers.pieces.Row) : Prog (Fin n → Float64Val × Float64Val × Float64Val) :=
  Prog.each fun k => (do
    let e := HoldErrors.weights_of_pieces.ends M (P k)
    let big := lit M (10 ^ 9)
    Prog.require (Float64Val.lt e.1.1.abs big ∧ Float64Val.lt e.1.2.abs big ∧ Float64Val.lt e.2.1.abs big ∧
      Float64Val.lt e.2.2.abs big)
    pure (HoldErrors.weights_of_pieces.line M e.1 e.2) : Prog (Float64Val × Float64Val × Float64Val))

/-! ### The values of the sides -/

private lemma arc_facts {c v : ℝ} (hc : 0 < c) (v0 : 0 ≤ v) (h : 4899 / 10000 * c ≤ Real.sqrt (c ^ 2 - v ^ 2)) :
    v < c ∧ v ≤ 8718 / 10000 * c := by
  have h0 : 0 < 4899 / 10000 * c := by positivity
  have h1 := (Real.le_sqrt' h0).1 h
  have h2 : v ^ 2 ≤ (8718 / 10000 * c) ^ 2 := by nlinarith [sq_nonneg c]
  have h3 : v ≤ 8718 / 10000 * c := by
    have := abs_le_abs_of_nonneg v0 (le_abs_self v)
    exact (pow_le_pow_iff_left₀ v0 (by positivity) two_ne_zero).1 h2
  exact ⟨by linarith, h3⟩

/-- The page's `1.005/λ + λ ≤ 2.55`. -/
private lemma arc_factor {c l : ℝ} (hc : 0 < c) (h1 : 4899 / 10000 * c ≤ l) (h2 : l ≤ c) :
    1005 / 1000 * c ^ 2 / l + l ≤ 255 / 100 * c := by
  have l0 : 0 < l := lt_of_lt_of_le (by positivity) h1
  rw [div_add' _ _ _ l0.ne', div_le_iff₀ l0]
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), mul_nonneg hc.le (sub_nonneg.2 h1)]

private lemma sqrt_le_radius {c v : ℝ} (hc : 0 ≤ c) : Real.sqrt (c ^ 2 - v ^ 2) ≤ c :=
  (Real.sqrt_le_left hc).2 (by nlinarith [sq_nonneg v])

/-- A held arc at a held `v`, from the contract of `boundary_value`. -/
private lemma held_arc (M : ArithModel) {c v : Float64Val} (hc : c.IsFin) (hv : v.IsFin) (v0 : 0 ≤ v.val)
    (c_lo : (2 : ℝ) ^ (-500 : ℤ) ≤ c.val) (c_hi : c.val ≤ 5800)
    (h : 4899 / 10000 * c.val ≤ Real.sqrt (c.val ^ 2 - v.val ^ 2)) :
    (boundary_value M 2 c v).IsFin ∧
      |(boundary_value M 2 c v).val - Real.sqrt (c.val ^ 2 - v.val ^ 2)| ≤ 255 / 100 * u * c.val := by
  have c0 : 0 < c.val := lt_of_lt_of_le (by positivity) c_lo
  have hf := arc_facts c0 v0 h
  have big : c.val ≤ (2 : ℝ) ^ (500 : ℤ) :=
    c_hi.trans (le_trans (by norm_num) (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (show (13 : ℤ) ≤ 500 by norm_num)))
  have k := (holds.covers.boundary_value.contract M c v).2.2.2 hc hv v0 hf.1 c_lo big
  refine ⟨k.1, (k.2.2.2 hf.2).1.trans ?_⟩
  have h2 := mul_le_mul_of_nonneg_right (arc_factor c0 h (sqrt_le_radius c0.le)) u_pos.le
  linarith

/-- A side at an end: the constant is exact, a line has one rounding, an arc errs by at most `2.55 u c`. -/
private lemma held_end (M : ArithModel) (s : ℕ × Float64Val) {v : Float64Val} (hv : v.IsFin) (v0 : 0 ≤ v.val)
    (ok : SideOk s v.val) :
    (boundary_value M s.1 s.2 v).IsFin ∧
      |(boundary_value M s.1 s.2 v).val - side s v.val| ≤ 26 / 10 * 5800 * u := by
  have hu : 0 < u := u_pos
  obtain ⟨k, c⟩ := s
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by have := ok.kind; simp only at this; omega
  have hc : c.IsFin := ok.fin
  rcases hk with rfl | rfl | rfl
  · have e : boundary_value M 0 c v = c := (holds.covers.boundary_value.contract M c v).1
    have es : side (0, c) v.val = c.val := by simp [side]
    refine ⟨by rw [e]; exact hc, ?_⟩
    rw [e, es, sub_self, abs_zero]; positivity
  · have es : side (1, c) v.val = c.val * v.val := by simp [side]
    have hs := ok.size
    rw [es] at hs
    have k := (holds.covers.boundary_value.contract M c v).2.1.2 hc hv (hs.trans (by
      exact le_trans (by norm_num) (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        (show (13 : ℤ) ≤ 1000 by norm_num))))
    refine ⟨k.1, ?_⟩
    rw [k.2, es]
    refine (abs_rn_sub_le M _).trans ?_
    have h1 := mul_le_mul_of_nonneg_left hs hu.le
    have h2 : etaMin ≤ u := by
      unfold etaMin u
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith
  · obtain ⟨c_lo, c_hi, h⟩ := ok.arc rfl
    have es : side (2, c) v.val = Real.sqrt (c.val ^ 2 - v.val ^ 2) := by simp [side]
    rw [es] at h ⊢
    have k := held_arc M hc hv v0 c_lo c_hi h
    refine ⟨k.1, k.2.trans ?_⟩
    have := mul_le_mul_of_nonneg_left c_hi (show 0 ≤ 255 / 100 * u by positivity)
    have : 0 ≤ u := hu.le
    linarith

/-! ### The shapes of the curves -/

private lemma sqrt_mul_le {c a b : ℝ} (ha : a ^ 2 ≤ c ^ 2) (hb : b ^ 2 ≤ c ^ 2) :
    Real.sqrt (c ^ 2 - a ^ 2) * Real.sqrt (c ^ 2 - b ^ 2) ≤ c ^ 2 - a * b := by
  have h0 : 0 ≤ c ^ 2 - a * b := by nlinarith [sq_nonneg (a - b)]
  rw [← Real.sqrt_mul (sub_nonneg.2 ha), Real.sqrt_le_left h0]
  nlinarith [mul_nonneg (sq_nonneg c) (sq_nonneg (a - b))]

/-- An arc is concave: it lies above its chord. -/
private lemma arc_chord {c a b t : ℝ} (ha : a ^ 2 ≤ c ^ 2) (hb : b ^ 2 ≤ c ^ 2) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    (1 - t) * Real.sqrt (c ^ 2 - a ^ 2) + t * Real.sqrt (c ^ 2 - b ^ 2)
      ≤ Real.sqrt (c ^ 2 - ((1 - t) * a + t * b) ^ 2) := by
  apply Real.le_sqrt_of_sq_le
  have s1 := Real.sq_sqrt (sub_nonneg.2 ha)
  have s2 := Real.sq_sqrt (sub_nonneg.2 hb)
  have h := mul_le_mul_of_nonneg_left (sqrt_mul_le ha hb)
    (show 0 ≤ 2 * (t * (1 - t)) by have := sub_nonneg.2 t1; positivity)
  linear_combination h + (1 - t) ^ 2 * s1 + t ^ 2 * s2

/-- An arc lies below its tangent at any point inside the circle. -/
private lemma arc_tangent {c m v : ℝ} (hm : m ^ 2 < c ^ 2) (hv : v ^ 2 ≤ c ^ 2) :
    Real.sqrt (c ^ 2 - v ^ 2) ≤ Real.sqrt (c ^ 2 - m ^ 2) - m / Real.sqrt (c ^ 2 - m ^ 2) * (v - m) := by
  have l0 : 0 < Real.sqrt (c ^ 2 - m ^ 2) := Real.sqrt_pos.2 (sub_pos.2 hm)
  have s := Real.mul_self_sqrt (sub_pos.2 hm).le
  have h := sqrt_mul_le hv hm.le
  have e : Real.sqrt (c ^ 2 - m ^ 2) - m / Real.sqrt (c ^ 2 - m ^ 2) * (v - m)
      = (c ^ 2 - v * m) / Real.sqrt (c ^ 2 - m ^ 2) := by
    rw [eq_div_iff l0.ne', sub_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ l0.ne']
    linear_combination s
  rw [e, le_div_iff₀ l0]
  exact h

/-! ### The tangent of an upper arc -/

/-- The page's count for the tangent at the held middle `m`, in units of `c u`: apex `A`, quotient `q`, product `p`,
the two ends `x`, `y`. The page finds `6.6`; here `6.5`, because the half width and the middle are counted together. -/
private lemma tangent_count {w η c l a b m h A q p x y : ℝ} (w0 : 0 ≤ w) (w1 : w ≤ 1 / 10 ^ 15)
    (η0 : 0 ≤ η) (η1 : 10 ^ 6 * η ≤ w * c) (c0 : 0 < c) (c1 : c ≤ 5800)
    (a0 : 0 ≤ a) (am : a ≤ m) (mb : m ≤ b) (bc : b ≤ 8718 / 10000 * c)
    (hm : |m - (a + b) / 2| ≤ w * ((a + b) / 2) + η) (h0 : 0 ≤ h) (hh : |h - (b - a) / 2| ≤ w * ((b - a) / 2) + η)
    (l1 : 4899 / 10000 * c ≤ l) (l2 : l ≤ c) (ls : l ^ 2 = c ^ 2 - m ^ 2)
    (hA : |A - l| ≤ 255 / 100 * w * c) (hq : |q - m / A| ≤ w * (m / A) + η) (hp : |p - q * h| ≤ w * |q * h| + η)
    (hx : |x - (A + p)| ≤ w * |A + p| + η) (hy : |y - (A - p)| ≤ w * |A - p| + η) :
    |x - (l + m / l * (m - a))| ≤ 65 / 10 * w * c ∧ |y - (l - m / l * (b - m))| ≤ 65 / 10 * w * c ∧
    l + m / l * (m - a) ≤ 13 / 10 * c ∧ l - m / l * (b - m) ≤ 13 / 10 * c := by
  have m0 : 0 ≤ m := a0.trans am
  have l0 : 0 < l := lt_of_lt_of_le (by positivity) l1
  have wc : 0 ≤ w * c := mul_nonneg w0 c0.le
  have wc1 : w * c ≤ c / 10 ^ 15 := by
    have := mul_le_mul_of_nonneg_right w1 c0.le; linarith
  have ηw : η ≤ w * c / 10 ^ 6 := by linarith
  obtain ⟨g, hg⟩ : ∃ g, g = (b - a) / 2 := ⟨_, rfl⟩
  rw [← hg] at hh
  have g0 : 0 ≤ g := by rw [hg]; linarith
  have gc : g ≤ c / 2 := by rw [hg]; linarith
  have d1 : w * ((a + b) / 2) ≤ w * c := mul_le_mul_of_nonneg_left (by linarith) w0
  have wg : w * g ≤ w * c := mul_le_mul_of_nonneg_left (by linarith) w0
  have dm : |m - (a + b) / 2| ≤ 2 * (w * c) := hm.trans (by linarith)
  have hg2 : h ≤ g + 2 * (w * c) := by linarith [(abs_le.1 hh).2]
  have hhc : h ≤ c := by linarith
  have gbm : g ≤ 8718 / 10000 * c - m + 2 * (w * c) := by
    have := (abs_le.1 dm).2
    rw [hg]; linarith
  have mc : m ≤ c := by linarith
  have mg : m * g ≤ m * (8718 / 10000 * c - m) + 2 * (w * c) * c := by
    have h1 := mul_le_mul_of_nonneg_left gbm m0
    have h2 := mul_le_mul_of_nonneg_left mc (show 0 ≤ 2 * (w * c) by linarith)
    linear_combination h1 + h2
  have mh : m * h ≤ m * g + 2 * (w * c) * c := by
    have h1 := mul_le_mul_of_nonneg_left hg2 m0
    have h2 := mul_le_mul_of_nonneg_left mc (show 0 ≤ 2 * (w * c) by linarith)
    linear_combination h1 + h2
  have wcc : w * c * c ≤ c ^ 2 / 10 ^ 15 := by
    have := mul_le_mul_of_nonneg_right wc1 c0.le; linear_combination this
  have c2 : 0 < c ^ 2 := by positivity
  have l24 : 24 / 100 * c ^ 2 ≤ l ^ 2 := by
    have := mul_le_mul l1 l1 (by positivity) l0.le
    nlinarith only [this, c2]
  -- the two facts `f <= 0.215` and `f / λ <= 0.256` of the page, with the constants a little larger
  have quad : m * (8718 / 10000 * c - m) ≤ 26 / 100 * l ^ 2 := by
    rw [ls]; nlinarith only [sq_nonneg (m - 589 / 1000 * c), c2]
  have amgm : m * (8718 / 10000 * c - m) ≤ 19001 / 100000 * c ^ 2 := by
    nlinarith only [sq_nonneg (m - 4359 / 10000 * c), c2]
  have mg261 : m * g ≤ 261 / 1000 * l ^ 2 := by linarith only [mg, quad, wcc, l24, c2]
  have mh262 : m * h ≤ 262 / 1000 * l ^ 2 := by linarith only [mh, mg, quad, wcc, l24, c2]
  have cl : 4899 / 10000 * c ^ 2 ≤ c * l := by
    have := mul_le_mul_of_nonneg_left l1 c0.le; linear_combination this
  have mhl : m * h ≤ 2234 / 10000 * c * l := by
    rcases le_total l (855 / 1000 * c) with hl | hl
    · have h1 := mul_le_mul_of_nonneg_right hl l0.le
      have h2 : m * g ≤ 261 / 1000 * (855 / 1000 * c * l) := by
        refine mg261.trans ?_
        have : l ^ 2 ≤ 855 / 1000 * c * l := by rw [sq]; exact h1
        linarith
      linarith only [mh, h2, wcc, cl, c2]
    · have h1 := mul_le_mul_of_nonneg_left hl c0.le
      have h2 : m * g ≤ 1901 / 10000 * c ^ 2 := by linarith only [mg, amgm, wcc, c2]
      linarith only [mh, h2, h1, wcc, cl, c2]
  have hA' := abs_le.1 hA
  have Alo : 999 / 1000 * l ≤ A := by linarith only [hA'.1, wc1, l1, c0]
  have A0 : 0 < A := lt_of_lt_of_le (by positivity) Alo
  obtain ⟨f, hf⟩ : ∃ f, f = m / A * h := ⟨_, rfl⟩
  have f0 : 0 ≤ f := by rw [hf]; exact mul_nonneg (div_nonneg m0 A0.le) h0
  have fA : f * A = m * h := by rw [hf, div_mul_eq_mul_div, div_mul_cancel₀ _ A0.ne']
  have fc : f ≤ 2237 / 10000 * c := by
    refine le_of_mul_le_mul_right ?_ A0
    rw [fA]
    have h1 := mul_le_mul_of_nonneg_left Alo (show (0 : ℝ) ≤ 2237 / 10000 * c by positivity)
    have h2 : 0 ≤ c * l := mul_nonneg c0.le l0.le
    linarith only [mhl, h1, h2]
  -- the error of the apex in the quotient
  have e2 : |m / A * h - m / l * h| ≤ 67 / 100 * w * c := by
    have e : m / A * h - m / l * h = m * h / (A * l) * (l - A) := by
      field_simp
    have r : m * h / (A * l) ≤ 2625 / 10000 := by
      rw [div_le_iff₀ (mul_pos A0 l0)]
      have h1 := mul_le_mul_of_nonneg_right Alo l0.le
      linarith only [mh262, h1, sq_nonneg l]
    have r0 : 0 ≤ m * h / (A * l) := div_nonneg (mul_nonneg m0 h0) (mul_pos A0 l0).le
    rw [e, abs_mul, abs_of_nonneg r0, abs_sub_comm]
    have h1 := mul_le_mul r hA (abs_nonneg _) (by norm_num)
    linarith only [h1, wc]
  -- the errors of the middle and of the half width, times the slope
  have mlq : m / l ≤ 178 / 100 := (div_le_iff₀ l0).2 (by linarith only [bc, mb, l1, c0])
  have ml0 : 0 ≤ m / l := div_nonneg m0 l0.le
  have wb : w * b ≤ 8718 / 10000 * (w * c) := by
    have := mul_le_mul_of_nonneg_left bc w0; linear_combination this
  have slope : ∀ d, |h - d| ≤ w * b + 2 * η → |m / l * h - m / l * d| ≤ 156 / 100 * w * c := by
    intro d hd
    rw [← mul_sub, abs_mul, abs_of_nonneg ml0]
    have h1 := mul_le_mul mlq (hd.trans (show w * b + 2 * η ≤ 87181 / 100000 * (w * c) by linarith only [wb, ηw, wc]))
      (abs_nonneg _) (by norm_num)
    linarith only [h1, wc]
  have hh' := abs_le.1 hh
  have hm' := abs_le.1 hm
  have ea := slope (m - a) (abs_le.2 ⟨by rw [hg] at hh'; linarith only [hh'.1, hm'.2],
    by rw [hg] at hh'; linarith only [hh'.2, hm'.1]⟩)
  have eb := slope (b - m) (abs_le.2 ⟨by rw [hg] at hh'; linarith only [hh'.1, hm'.1],
    by rw [hg] at hh'; linarith only [hh'.2, hm'.2]⟩)
  -- the rounding of the quotient and of the product
  have e4 : |p - f| ≤ 47 / 100 * w * c := by
    have h1 : |q * h - f| ≤ w * f + η * h := by
      have e : q * h - f = (q - m / A) * h := by rw [hf]; ring
      rw [e, abs_mul, abs_of_nonneg h0]
      refine (mul_le_mul_of_nonneg_right hq h0).trans (le_of_eq ?_)
      rw [hf]; ring
    have h2 : |q * h| ≤ f + (w * f + η * h) := by
      have := abs_sub_abs_le_abs_sub (q * h) f
      rw [abs_of_nonneg f0] at this
      linarith only [this, h1]
    have h3 := abs_sub_le p (q * h) f
    have h4 : η * h ≤ 58 / 10000 * (w * c) := by
      have h5 := mul_le_mul_of_nonneg_left (hhc.trans c1) η0
      linarith only [h5, ηw, wc]
    have h6 : w * f ≤ 2237 / 10000 * (w * c) := by
      have := mul_le_mul_of_nonneg_left fc w0; linear_combination this
    have h7 := mul_le_mul_of_nonneg_left h2 w0
    have h8 : w * (w * f + η * h) ≤ (w * c) / 10 ^ 6 := by
      have h9 : w * f + η * h ≤ c := by
        have : w * c ≤ c / 10 ^ 15 := wc1
        linarith only [h6, h4, this, c0]
      have h10 := mul_le_mul_of_nonneg_left h9 w0
      have h11 : w * (w * f + η * h) ≤ w * (230 / 1000 * (w * c)) := mul_le_mul_of_nonneg_left (by linarith only [h6, h4, wc]) w0
      have h12 := mul_le_mul_of_nonneg_right w1 wc
      linarith only [h11, h12, wc]
    linarith only [h3, hp, h1, h7, h8, h4, h6, ηw, wc]
  have e4' := abs_le.1 e4
  have pc : |p| ≤ 2238 / 10000 * c := by
    rw [abs_le]; constructor <;> linarith only [e4'.1, e4'.2, f0, fc, wc1, c0]
  have pc' := abs_le.1 pc
  have end_bound : ∀ z : ℝ, -(12241 / 10000 * c) ≤ z → z ≤ 12241 / 10000 * c → w * |z| + η ≤ 123 / 100 * w * c := by
    intro z z1 z2
    have h1 := mul_le_mul_of_nonneg_left (abs_le.2 ⟨z1, z2⟩) w0
    linarith only [h1, ηw, wc]
  have hx' := abs_le.1 (hx.trans (end_bound (A + p) (by linarith only [pc'.1, Alo, l0, c0])
    (by linarith only [pc'.2, hA'.2, l2, wc1, c0])))
  have hy' := abs_le.1 (hy.trans (end_bound (A - p) (by linarith only [pc'.2, Alo, l0, c0])
    (by linarith only [pc'.1, hA'.2, l2, wc1, c0])))
  rw [← hf] at e2
  have e2' := abs_le.1 e2
  have ea' := abs_le.1 ea
  have eb' := abs_le.1 eb
  refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, ?_, ?_⟩
  · linarith only [hx'.1, hA'.1, e4'.1, e2'.1, ea'.1, wc]
  · linarith only [hx'.2, hA'.2, e4'.2, e2'.2, ea'.2, wc]
  · linarith only [hy'.1, hA'.1, e4'.2, e2'.2, eb'.2, wc]
  · linarith only [hy'.2, hA'.2, e4'.1, e2'.1, eb'.1, wc]
  · have h1 : m / l * g ≤ 261 / 1000 * l := by
      rw [div_mul_eq_mul_div, div_le_iff₀ l0]
      linear_combination mg261
    have h2 : m - a ≤ g + 2 * (w * c) := by
      rw [hg]; linarith only [(abs_le.1 dm).2]
    have h3 := mul_le_mul_of_nonneg_left h2 ml0
    have h4 := mul_le_mul_of_nonneg_right mlq (show 0 ≤ 2 * (w * c) by linarith only [wc])
    linarith only [h1, h3, h4, l2, wc1, c0]
  · have := mul_nonneg ml0 (sub_nonneg.2 mb)
    linarith only [this, l2, c0]

/-- The two held values of the tangent (lines 545-547) and the exact tangent at the held middle. -/
private lemma held_tangent (M : ArithModel) {c a b : Float64Val} (hc : c.IsFin) (ha : a.IsFin) (hb : b.IsFin)
    (a0 : 0 ≤ a.val) (ab : a.val ≤ b.val) (c_lo : (2 : ℝ) ^ (-500 : ℤ) ≤ c.val) (c_hi : c.val ≤ 5800)
    (arc_b : 4899 / 10000 * c.val ≤ Real.sqrt (c.val ^ 2 - b.val ^ 2)) :
    let mid := M.div_rn (M.add_rn a b) float64Two
    let half_w := M.div_rn (M.sub_rn b a) float64Two
    let apex := boundary_value M 2 c mid
    let step := M.mul_rn (M.div_rn mid apex) half_w
    ∃ Ta Tb : ℝ, (M.add_rn apex step).IsFin ∧ (M.sub_rn apex step).IsFin ∧
      |(M.add_rn apex step).val - Ta| ≤ 7 * 5800 * u ∧ |(M.sub_rn apex step).val - Tb| ≤ 7 * 5800 * u ∧
      Ta ≤ 13 / 10 * 5800 ∧ Tb ≤ 13 / 10 * 5800 ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        Real.sqrt (c.val ^ 2 - ((1 - t) * a.val + t * b.val) ^ 2) ≤ (1 - t) * Ta + t * Tb := by
  intro mid half_w apex step
  have c0 : 0 < c.val := lt_of_lt_of_le (by positivity) c_lo
  have u0 : 0 < u := u_pos
  have u1 := u_small
  have η0 : 0 < etaMin := etaMin_pos
  have bf := arc_facts c0 (a0.trans ab) arc_b
  have hb5 : b.val ≤ 5800 := bf.1.le.trans c_hi
  have two : float64Two.val = 2 := val_float64Two
  have big : ∀ z : ℝ, |z| ≤ 10 ^ 9 → |z| ≤ (2 : ℝ) ^ (1000 : ℤ) := fun z hz =>
    hz.trans (le_trans (by norm_num) (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (show (30 : ℤ) ≤ 1000 by norm_num)))
  have nn : ∀ z : ℝ, 0 ≤ z → z ≤ 10 ^ 9 → |z| ≤ (2 : ℝ) ^ (1000 : ℤ) := fun z z0 z1 =>
    big z (by rwa [abs_of_nonneg z0])
  have ha_u := isFloat64Unbounded_val ha
  have hb_u := isFloat64Unbounded_val hb
  -- the middle
  have S := fadd M ha hb (nn _ (by linarith) (by linarith))
  have S_u := isFloat64Unbounded_val S.1
  have Mi := fdiv M S.1 isFin_float64Two (by rw [two]; norm_num) (nn _ (by
      rw [S.2, two]; exact div_nonneg (rn_nonneg M (by linarith)) (by norm_num)) (by
      rw [S.2, two]
      have := (rn_two_sided M (a.val + b.val)).2
      rw [abs_of_nonneg (show 0 ≤ a.val + b.val by linarith)] at this
      have h2 := mul_le_mul_of_nonneg_right u1 (show 0 ≤ a.val + b.val by linarith)
      have := eta_small
      linarith))
  have mval : mid.val = M.rn ((M.add_rn a b).val / 2) := by
    show (M.div_rn (M.add_rn a b) float64Two).val = _
    rw [Mi.2, two]
  have am : a.val ≤ mid.val := by
    have h1 : 2 * a.val ≤ (M.add_rn a b).val := by
      rw [S.2, ← rn_of_unbounded M (double_unbounded ha_u)]
      exact rn_mono M (by linarith)
    have := rn_mono M (show a.val ≤ (M.add_rn a b).val / 2 by linarith)
    rwa [rn_of_unbounded M ha_u, ← mval] at this
  have mb : mid.val ≤ b.val := by
    have h1 : (M.add_rn a b).val ≤ 2 * b.val := by
      rw [S.2, ← rn_of_unbounded M (double_unbounded hb_u)]
      exact rn_mono M (by linarith)
    rw [mval]
    have := rn_mono M (show (M.add_rn a b).val / 2 ≤ b.val by linarith)
    rwa [rn_of_unbounded M hb_u] at this
  have hm : |mid.val - (a.val + b.val) / 2| ≤ u * ((a.val + b.val) / 2) + etaMin := by
    have h1 := half_error M S_u
    rw [← mval] at h1
    have h2 := abs_rn_sub_le M (a.val + b.val)
    rw [← S.2, abs_of_nonneg (show 0 ≤ a.val + b.val by linarith)] at h2
    have h1' := abs_le.1 h1
    have h2' := abs_le.1 h2
    rw [abs_le]
    constructor <;> linarith [h1'.1, h1'.2, h2'.1, h2'.2]
  have m0 : 0 ≤ mid.val := a0.trans am
  -- the half width
  have D := fsub M hb ha (nn _ (by linarith) (by linarith))
  have D_u := isFloat64Unbounded_val D.1
  have D0 : 0 ≤ (M.sub_rn b a).val := by rw [D.2]; exact rn_nonneg M (by linarith)
  have D1 : (M.sub_rn b a).val ≤ 2 * 5800 := by
    rw [D.2]
    have := (rn_two_sided M (b.val - a.val)).2
    rw [abs_of_nonneg (show 0 ≤ b.val - a.val by linarith)] at this
    have h2 := mul_le_mul_of_nonneg_right u1 (show 0 ≤ b.val - a.val by linarith)
    have := eta_small
    linarith
  have H := fdiv M D.1 isFin_float64Two (by rw [two]; norm_num) (nn _ (by
      rw [two]; exact div_nonneg D0 (by norm_num)) (by rw [two]; linarith))
  have hval : half_w.val = M.rn ((M.sub_rn b a).val / 2) := by
    show (M.div_rn (M.sub_rn b a) float64Two).val = _
    rw [H.2, two]
  have h0 : 0 ≤ half_w.val := by rw [hval]; exact rn_nonneg M (by linarith)
  have hh : |half_w.val - (b.val - a.val) / 2| ≤ u * ((b.val - a.val) / 2) + etaMin := by
    have h1 := half_error M D_u
    rw [← hval] at h1
    have h2 := abs_rn_sub_le M (b.val - a.val)
    rw [← D.2, abs_of_nonneg (show 0 ≤ b.val - a.val by linarith)] at h2
    have h1' := abs_le.1 h1
    have h2' := abs_le.1 h2
    rw [abs_le]
    constructor <;> linarith [h1'.1, h1'.2, h2'.1, h2'.2]
  -- the apex
  have mbc : mid.val ≤ 8718 / 10000 * c.val := mb.trans bf.2
  have msq : mid.val ^ 2 ≤ b.val ^ 2 := pow_le_pow_left₀ m0 mb 2
  have arc_m : 4899 / 10000 * c.val ≤ Real.sqrt (c.val ^ 2 - mid.val ^ 2) :=
    arc_b.trans (Real.sqrt_le_sqrt (by linarith))
  have Ap := held_arc M hc Mi.1 m0 c_lo c_hi arc_m
  obtain ⟨l, hl⟩ : ∃ l, l = Real.sqrt (c.val ^ 2 - mid.val ^ 2) := ⟨_, rfl⟩
  rw [← hl] at Ap arc_m
  have l0 : 0 < l := lt_of_lt_of_le (by positivity) arc_m
  have lc : l ≤ c.val := by rw [hl]; exact sqrt_le_radius c0.le
  have mc2 : mid.val ^ 2 < c.val ^ 2 := by
    have : mid.val < c.val := by linarith
    exact pow_lt_pow_left₀ this m0 two_ne_zero
  have ls : l ^ 2 = c.val ^ 2 - mid.val ^ 2 := by rw [hl]; exact Real.sq_sqrt (by linarith)
  have ηc : 10 ^ 6 * etaMin ≤ u * c.val := by
    have h1 := mul_le_mul_of_nonneg_left c_lo u0.le
    have h2 : (2 : ℝ) ^ (20 : ℤ) * etaMin ≤ u * (2 : ℝ) ^ (-500 : ℤ) := by
      unfold etaMin u
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h3 := mul_le_mul_of_nonneg_right (show (10 : ℝ) ^ 6 ≤ (2 : ℝ) ^ (20 : ℤ) by norm_num) η0.le
    exact h3.trans (h2.trans h1)
  have Ap' := abs_le.1 Ap.2
  have uc : u * c.val ≤ c.val / 10 ^ 15 := by
    have := mul_le_mul_of_nonneg_right u1 c0.le; linarith
  have A45 : 48 / 100 * c.val ≤ apex.val := by
    show _ ≤ (boundary_value M 2 c mid).val
    linarith [Ap'.1]
  have A0 : 0 < apex.val := lt_of_lt_of_le (by positivity) A45
  -- the quotient and the product
  have ratio : mid.val / apex.val ≤ 2 := (div_le_iff₀ A0).2 (by linarith)
  have ratio0 : 0 ≤ mid.val / apex.val := div_nonneg m0 A0.le
  have Q := fdiv M Mi.1 Ap.1 A0.ne' (nn _ ratio0 (ratio.trans (by norm_num)))
  have Qa : |(M.div_rn mid apex).val - mid.val / apex.val| ≤ u * (mid.val / apex.val) + etaMin := by
    rw [Q.2]
    have := abs_rn_sub_le M (mid.val / apex.val)
    rw [abs_of_nonneg ratio0] at this
    linarith
  have Q0 : 0 ≤ (M.div_rn mid apex).val := by rw [Q.2]; exact rn_nonneg M ratio0
  have Q3 : (M.div_rn mid apex).val ≤ 3 := by
    have h1 := (abs_le.1 Qa).2
    have h2 := mul_le_mul_of_nonneg_right u1 ratio0
    have := eta_small
    linarith
  have h58 : half_w.val ≤ 5800 := by
    have h1 := (abs_le.1 hh).2
    have h2 := mul_le_mul_of_nonneg_right u1 (show 0 ≤ (b.val - a.val) / 2 by linarith)
    have := eta_small
    have : b.val - a.val ≤ 5800 := by linarith
    linarith
  have qh : (M.div_rn mid apex).val * half_w.val ≤ 3 * 5800 := mul_le_mul Q3 h58 h0 (by norm_num)
  have P := fmul M Q.1 H.1 (nn _ (mul_nonneg Q0 h0) (qh.trans (by norm_num)))
  have Pa : |step.val - (M.div_rn mid apex).val * half_w.val| ≤
      u * |(M.div_rn mid apex).val * half_w.val| + etaMin := by
    show |(M.mul_rn (M.div_rn mid apex) half_w).val - _| ≤ _
    have e : (M.mul_rn (M.div_rn mid apex) half_w).val = M.rn ((M.div_rn mid apex).val * half_w.val) := P.2
    rw [e]
    have := abs_rn_sub_le M ((M.div_rn mid apex).val * half_w.val)
    linarith
  have P1 : |step.val| ≤ 10 ^ 5 := by
    have h1 := abs_sub_abs_le_abs_sub step.val ((M.div_rn mid apex).val * half_w.val)
    have h2 : |(M.div_rn mid apex).val * half_w.val| = (M.div_rn mid apex).val * half_w.val :=
      abs_of_nonneg (mul_nonneg Q0 h0)
    rw [h2] at h1 Pa
    have h3 := mul_le_mul_of_nonneg_right u1 (mul_nonneg Q0 h0)
    have := eta_small
    linarith
  have A1 : apex.val ≤ 10 ^ 5 := by
    show (boundary_value M 2 c mid).val ≤ _
    linarith [Ap'.2]
  have step_fin : step.IsFin := P.1
  have ap1 : |apex.val + step.val| ≤ 10 ^ 9 := by
    have := abs_add_le apex.val step.val
    rw [abs_of_pos A0] at this
    linarith
  have ap2 : |apex.val - step.val| ≤ 10 ^ 9 := by
    have := abs_sub apex.val step.val
    rw [abs_of_pos A0] at this
    linarith
  have X := fadd M Ap.1 step_fin (big _ ap1)
  have Y := fsub M Ap.1 step_fin (big _ ap2)
  have Xa : |(M.add_rn apex step).val - (apex.val + step.val)| ≤ u * |apex.val + step.val| + etaMin := by
    have e : (M.add_rn apex step).val = M.rn (apex.val + step.val) := X.2
    rw [e]
    have := abs_rn_sub_le M (apex.val + step.val)
    linarith
  have Ya : |(M.sub_rn apex step).val - (apex.val - step.val)| ≤ u * |apex.val - step.val| + etaMin := by
    have e : (M.sub_rn apex step).val = M.rn (apex.val - step.val) := Y.2
    rw [e]
    have := abs_rn_sub_le M (apex.val - step.val)
    linarith
  have T := tangent_count u0.le u1 η0.le ηc c0 c_hi a0 am mb bf.2 hm h0 hh arc_m lc ls Ap.2 Qa Pa Xa Ya
  have uc5 : 65 / 10 * u * c.val ≤ 7 * 5800 * u := by
    have := mul_le_mul_of_nonneg_left c_hi (show 0 ≤ 65 / 10 * u by positivity)
    linarith
  refine ⟨l + mid.val / l * (mid.val - a.val), l - mid.val / l * (b.val - mid.val), X.1, Y.1,
    T.1.trans uc5, T.2.1.trans uc5, by linarith [T.2.2.1], by linarith [T.2.2.2], fun t t0 t1 => ?_⟩
  have v0 : 0 ≤ (1 - t) * a.val + t * b.val :=
    add_nonneg (mul_nonneg (sub_nonneg.2 t1) a0) (mul_nonneg t0 (a0.trans ab))
  have vb : (1 - t) * a.val + t * b.val ≤ b.val := by
    have := mul_le_mul_of_nonneg_left ab (sub_nonneg.2 t1); linarith
  have vc : ((1 - t) * a.val + t * b.val) ^ 2 ≤ c.val ^ 2 :=
    pow_le_pow_left₀ v0 (vb.trans bf.1.le) 2
  have := arc_tangent mc2 vc
  rw [← hl] at this
  linear_combination this

/-! ### The three numbers of one piece -/

private lemma held_gap (M : ArithModel) {h l : Float64Val} (hh : h.IsFin) (hl : l.IsFin) {H L : ℝ}
    (eh : |h.val - H| ≤ 7 * 5800 * u) (el : |l.val - L| ≤ 26 / 10 * 5800 * u)
    (L0 : 0 ≤ L) (L1 : L ≤ 5800) (H0 : -5800 ≤ H) (H1 : H ≤ 13 / 10 * 5800) :
    (M.add_rn (pyMax (M.sub_rn h l) float64Zero) (lit M (1 / 10 ^ 11))).IsFin ∧
    max (H - L) 0 + 2 * 5800 * u ≤ (M.add_rn (pyMax (M.sub_rn h l) float64Zero) (lit M (1 / 10 ^ 11))).val ∧
    (M.add_rn (pyMax (M.sub_rn h l) float64Zero) (lit M (1 / 10 ^ 11))).val ≤ 14 / 10 * 5800 := by
  have u0 : 0 < u := u_pos
  have u1 := u_small
  have η0 : 0 < etaMin := etaMin_pos
  have η1 := eta_small
  have un : u = 1 / 9007199254740992 := by unfold u; norm_num
  have big : ∀ z : ℝ, |z| ≤ 10 ^ 9 → |z| ≤ (2 : ℝ) ^ (1000 : ℤ) := fun z hz =>
    hz.trans (le_trans (by norm_num) (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (show (30 : ℤ) ≤ 1000 by norm_num)))
  have eh' := abs_le.1 eh
  have el' := abs_le.1 el
  have hz : |h.val - l.val| ≤ 10 ^ 9 := by
    rw [abs_le]; constructor <;> linarith [eh'.1, eh'.2, el'.1, el'.2]
  have S := fsub M hh hl (big _ hz)
  have P := pyMax_fin S.1 isFin_float64Zero
  rw [val_float64Zero] at P
  have t := flit M (x := 1 / 10 ^ 11) (big _ (by rw [abs_of_nonneg (by positivity)]; norm_num))
  have tb : 15 * 5800 * u ≤ (lit M (1 / 10 ^ 11)).val ∧ (lit M (1 / 10 ^ 11)).val ≤ 16 * 5800 * u := by
    rw [t.2]
    have h1 := abs_le.1 (abs_rn_sub_le M (1 / 10 ^ 11 : ℝ))
    rw [abs_of_nonneg (show (0 : ℝ) ≤ 1 / 10 ^ 11 by positivity)] at h1
    constructor <;> linarith [h1.1, h1.2]
  have D0 : 0 ≤ max (h.val - l.val) 0 := le_max_right _ _
  have D1 : max (h.val - l.val) 0 ≤ 131 / 100 * 5800 :=
    max_le (by linarith [eh'.2, el'.1]) (by norm_num)
  have d2 : max (h.val - l.val) 0 - u * max (h.val - l.val) 0 - etaMin ≤ max (M.sub_rn h l).val 0 ∧
      max (M.sub_rn h l).val 0 ≤ max (h.val - l.val) 0 + u * max (h.val - l.val) 0 + etaMin := by
    rw [S.2]
    rcases le_total 0 (h.val - l.val) with s | s
    · have r := rn_two_sided M (h.val - l.val)
      rw [abs_of_nonneg s] at r
      rw [max_eq_left s, max_eq_left (rn_nonneg M s)]
      constructor <;> linarith [r.1, r.2]
    · have r : M.rn (h.val - l.val) ≤ 0 := by
        have := rn_mono M s; rwa [NSOrbit.KitFloat.rn_zero] at this
      rw [max_eq_right s, max_eq_right r]
      constructor <;> linarith
  have d20 : 0 ≤ max (M.sub_rn h l).val 0 := le_max_right _ _
  have d21 : max (M.sub_rn h l).val 0 ≤ 132 / 100 * 5800 := by
    have := mul_le_mul_of_nonneg_right u1 D0
    linarith [d2.2]
  have G := fadd M P.1 t.1 (big _ (by
    rw [P.2, abs_of_nonneg (add_nonneg d20 (le_trans (by positivity) tb.1))]; linarith [tb.2]))
  rw [P.2] at G
  have s0 : 0 ≤ max (M.sub_rn h l).val 0 + (lit M (1 / 10 ^ 11)).val :=
    add_nonneg d20 (le_trans (by positivity) tb.1)
  have g := rn_two_sided M (max (M.sub_rn h l).val 0 + (lit M (1 / 10 ^ 11)).val)
  rw [abs_of_nonneg s0, ← G.2] at g
  have us : u * (max (M.sub_rn h l).val 0 + (lit M (1 / 10 ^ 11)).val) ≤ u * (133 / 100 * 5800) :=
    mul_le_mul_of_nonneg_left (by linarith [tb.2]) u0.le
  have uD : u * max (h.val - l.val) 0 ≤ u * (131 / 100 * 5800) := mul_le_mul_of_nonneg_left D1 u0.le
  have E : max (H - L) 0 ≤ max (h.val - l.val) 0 + 96 / 10 * 5800 * u :=
    max_le (by linarith [le_max_left (h.val - l.val) 0, eh'.1, el'.2]) (by positivity)
  have ηu : etaMin ≤ u / 10 := by rw [un]; linarith
  refine ⟨G.1, ?_, ?_⟩
  · linarith [g.1, d2.1, tb.1]
  · linarith [g.2, d2.2, tb.2]

private lemma line_spec (M : ArithModel) {lo hi : Float64Val × Float64Val} (f1 : lo.1.IsFin) (f2 : lo.2.IsFin)
    (f3 : hi.1.IsFin) (f4 : hi.2.IsFin) {La Lb Ha Hb : ℝ}
    (e1 : |lo.1.val - La| ≤ 26 / 10 * 5800 * u) (e2 : |lo.2.val - Lb| ≤ 26 / 10 * 5800 * u)
    (e3 : |hi.1.val - Ha| ≤ 7 * 5800 * u) (e4 : |hi.2.val - Hb| ≤ 7 * 5800 * u)
    (La0 : 0 ≤ La) (La1 : La ≤ 5800) (Lb0 : 0 ≤ Lb) (Lb1 : Lb ≤ 5800)
    (Ha0 : -5800 ≤ Ha) (Ha1 : Ha ≤ 13 / 10 * 5800) (Hb0 : -5800 ≤ Hb) (Hb1 : Hb ≤ 13 / 10 * 5800) :
    let r := HoldErrors.weights_of_pieces.line M lo hi
    r.1.IsFin ∧ r.2.1.IsFin ∧ r.2.2.IsFin ∧ |r.2.1.val| < r.1.val ∧
    max (Ha - La) 0 ≤ r.1.val - r.2.1.val ∧ max (Hb - Lb) 0 ≤ r.1.val + r.2.1.val ∧
    max (max La Lb) (max Ha Hb) ≤ r.2.2.val := by
  intro r
  have u0 : 0 < u := u_pos
  have u1 := u_small
  have η0 : 0 < etaMin := etaMin_pos
  have η1 := eta_small
  have un : u = 1 / 9007199254740992 := by unfold u; norm_num
  have ηu : etaMin ≤ u / 10 := by rw [un]; linarith
  have two : float64Two.val = 2 := val_float64Two
  have big : ∀ z : ℝ, |z| ≤ 10 ^ 9 → |z| ≤ (2 : ℝ) ^ (1000 : ℤ) := fun z hz =>
    hz.trans (le_trans (by norm_num) (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (show (30 : ℤ) ≤ 1000 by norm_num)))
  have nn : ∀ z : ℝ, 0 ≤ z → z ≤ 10 ^ 9 → |z| ≤ (2 : ℝ) ^ (1000 : ℤ) := fun z z0 z1 =>
    big z (by rwa [abs_of_nonneg z0])
  have G1 := held_gap M f3 f1 e3 e1 La0 La1 Ha0 Ha1
  have G2 := held_gap M f4 f2 e4 e2 Lb0 Lb1 Hb0 Hb1
  -- the top value
  have P1 := pyMax_fin f3 f4
  have P2 := pyMax_fin P1.1 f1
  have P3 := pyMax_fin P2.1 f2
  have Mv : (pyMax (pyMax (pyMax hi.1 hi.2) lo.1) lo.2).val = max (max (max hi.1.val hi.2.val) lo.1.val) lo.2.val := by
    rw [P3.2, P2.2, P1.2]
  unfold r HoldErrors.weights_of_pieces.line
  dsimp only
  obtain ⟨ga, hga⟩ : ∃ g, g = M.add_rn (pyMax (M.sub_rn hi.1 lo.1) float64Zero) (lit M (1 / 10 ^ 11)) := ⟨_, rfl⟩
  obtain ⟨gb, hgb⟩ : ∃ g, g = M.add_rn (pyMax (M.sub_rn hi.2 lo.2) float64Zero) (lit M (1 / 10 ^ 11)) := ⟨_, rfl⟩
  obtain ⟨top, htop⟩ : ∃ g, g = pyMax (pyMax (pyMax hi.1 hi.2) lo.1) lo.2 := ⟨_, rfl⟩
  rw [← hga] at G1
  rw [← hgb] at G2
  rw [← htop] at Mv
  have top_fin : top.IsFin := htop ▸ P3.1
  rw [← hga, ← hgb, ← htop]
  have ga0 : 0 ≤ ga.val := le_trans (add_nonneg (le_max_right _ _) (by positivity)) G1.2.1
  have gb0 : 0 ≤ gb.val := le_trans (add_nonneg (le_max_right _ _) (by positivity)) G2.2.1
  -- the half sum and the half difference
  have S := fadd M G1.1 G2.1 (nn _ (add_nonneg ga0 gb0) (by linarith [G1.2.2, G2.2.2]))
  have D := fsub M G2.1 G1.1 (big _ (by
    rw [abs_le]; constructor <;> linarith [G1.2.2, G2.2.2]))
  have Sa := abs_le.1 (abs_rn_sub_le M (ga.val + gb.val))
  rw [← S.2, abs_of_nonneg (add_nonneg ga0 gb0)] at Sa
  have Da := abs_le.1 (abs_rn_sub_le M (gb.val - ga.val))
  rw [← D.2] at Da
  have us : u * (ga.val + gb.val) ≤ u * (28 / 10 * 5800) :=
    mul_le_mul_of_nonneg_left (by linarith [G1.2.2, G2.2.2]) u0.le
  have dabs : |gb.val - ga.val| ≤ 14 / 10 * 5800 := by
    rw [abs_le]; constructor <;> linarith [G1.2.2, G2.2.2]
  have ud := mul_le_mul_of_nonneg_left dabs u0.le
  have S1 : (M.add_rn ga gb).val ≤ 29 / 10 * 5800 := by linarith [Sa.2, G1.2.2, G2.2.2]
  have S0 : 0 ≤ (M.add_rn ga gb).val := by rw [S.2]; exact rn_nonneg M (add_nonneg ga0 gb0)
  have D1 : |(M.sub_rn gb ga).val| ≤ 15 / 10 * 5800 := by
    have h := (abs_le.1 dabs)
    rw [abs_le]; constructor <;> linarith [Da.1, Da.2, h.1, h.2]
  have A := fdiv M S.1 isFin_float64Two (by rw [two]; norm_num) (nn _ (by
    rw [two]; exact div_nonneg S0 (by norm_num)) (by rw [two]; linarith))
  have B := fdiv M D.1 isFin_float64Two (by rw [two]; norm_num) (big _ (by
    rw [two, abs_div, abs_two]; linarith))
  have Aa := abs_le.1 (half_error M (isFloat64Unbounded_val S.1))
  rw [two] at A B
  rw [← A.2] at Aa
  have Ba := abs_le.1 (half_error M (isFloat64Unbounded_val D.1))
  rw [← B.2] at Ba
  -- `A - B >= ga - u max(ga, gb)` and `A + B >= gb - u max(ga, gb)`
  have um : ∀ g : ℝ, g ≤ 14 / 10 * 5800 → u * g ≤ u * (14 / 10 * 5800) := fun g hg =>
    mul_le_mul_of_nonneg_left hg u0.le
  have um1 := um _ G1.2.2
  have um2 := um _ G2.2.2
  have dd : |gb.val - ga.val| = gb.val - ga.val ∨ |gb.val - ga.val| = ga.val - gb.val := by
    rcases abs_cases (gb.val - ga.val) with h | h
    · exact Or.inl h.1
    · exact Or.inr (by rw [h.1]; ring)
  have half : u * (ga.val + gb.val) / 2 + u * |gb.val - ga.val| / 2 ≤ u * (14 / 10 * 5800) := by
    rcases dd with h | h <;> rw [h]
    · linear_combination um2
    · linear_combination um1
  have AmB : ga.val - u * (14 / 10 * 5800) - 2 * etaMin ≤
      (M.div_rn (M.add_rn ga gb) float64Two).val - (M.div_rn (M.sub_rn gb ga) float64Two).val := by
    linarith [Aa.1, Ba.2, Sa.1, Da.2, half]
  have ApB : gb.val - u * (14 / 10 * 5800) - 2 * etaMin ≤
      (M.div_rn (M.add_rn ga gb) float64Two).val + (M.div_rn (M.sub_rn gb ga) float64Two).val := by
    linarith [Aa.1, Ba.1, Sa.1, Da.1, half]
  refine ⟨A.1, B.1, ?_⟩
  -- the top
  have T12 := flit M (x := 1 / 10 ^ 12) (big _ (by rw [abs_of_nonneg (by positivity)]; norm_num))
  have t12 : 0 ≤ (lit M (1 / 10 ^ 12)).val ∧ (lit M (1 / 10 ^ 12)).val ≤ 2 / 10 ^ 12 := by
    rw [T12.2]
    refine ⟨rn_nonneg M (by positivity), ?_⟩
    have h1 := abs_le.1 (abs_rn_sub_le M (1 / 10 ^ 12 : ℝ))
    rw [abs_of_nonneg (show (0 : ℝ) ≤ 1 / 10 ^ 12 by positivity)] at h1
    linarith [h1.2]
  have one : float64One.IsFin := isFin_float64One
  have U1 := fadd M one T12.1 (big _ (by
    rw [val_float64One, abs_of_nonneg (add_nonneg zero_le_one t12.1)]; linarith [t12.2]))
  rw [val_float64One] at U1
  have u1_lo : 1 ≤ (M.add_rn float64One (lit M (1 / 10 ^ 12))).val := by
    have h1 : IsFloat64Unbounded (1 : ℝ) := by
      have := isFloat64Unbounded_val one; rwa [val_float64One] at this
    have h2 := rn_mono M (show (1 : ℝ) ≤ 1 + (lit M (1 / 10 ^ 12)).val by linarith [t12.1])
    rw [rn_of_unbounded M h1] at h2
    rw [U1.2]; exact h2
  have u1_hi : (M.add_rn float64One (lit M (1 / 10 ^ 12))).val ≤ 1 + 3 / 10 ^ 12 := by
    have h1 := (rn_two_sided M (1 + (lit M (1 / 10 ^ 12)).val)).2
    rw [abs_of_nonneg (add_nonneg zero_le_one t12.1), ← U1.2] at h1
    have h2 := mul_le_mul_of_nonneg_right u1 (add_nonneg zero_le_one t12.1)
    linarith [t12.2]
  have Mhi : top.val ≤ 131 / 100 * 5800 := by
    rw [Mv]
    have h3 := abs_le.1 e3
    have h4 := abs_le.1 e4
    have h1 := abs_le.1 e1
    have h2 := abs_le.1 e2
    refine max_le (max_le (max_le ?_ ?_) ?_) ?_ <;>
      linarith [h1.2, h2.2, h3.2, h4.2]
  have Mlo : -(26 / 10 * 5800 * u) ≤ top.val := by
    have h1 := abs_le.1 e1
    have : lo.1.val ≤ top.val := by
      rw [Mv]; exact le_trans (le_max_right _ _) (le_max_left _ _)
    linarith [h1.1]
  obtain ⟨u12, hu12⟩ : ∃ z, z = (M.add_rn float64One (lit M (1 / 10 ^ 12))) := ⟨_, rfl⟩
  rw [← hu12] at u1_lo u1_hi U1 ⊢
  have u12_fin : u12.IsFin := U1.1
  have Mabs : |top.val * u12.val| ≤ 132 / 100 * 5800 := by
    rw [abs_mul, abs_of_nonneg (le_trans zero_le_one u1_lo)]
    have h1 : |top.val| ≤ 131 / 100 * 5800 := by
      rw [abs_le]; refine ⟨le_trans ?_ Mlo, Mhi⟩; rw [un]; norm_num
    exact (mul_le_mul h1 u1_hi (le_trans zero_le_one u1_lo) (by norm_num)).trans (by norm_num)
  have P := fmul M top_fin u12_fin (big _ (Mabs.trans (by norm_num)))
  have Pa := abs_le.1 (abs_rn_sub_le M (top.val * u12.val))
  rw [← P.2] at Pa
  have uP := mul_le_mul_of_nonneg_left Mabs u0.le
  have prod : top.val - 1 / 10 ^ 20 ≤ top.val * u12.val := by
    rcases le_total 0 top.val with s | s
    · have := mul_le_mul_of_nonneg_left u1_lo s
      linarith
    · have h1 := mul_le_mul_of_nonneg_left u1_hi (neg_nonneg.2 s)
      have h2 : -top.val ≤ 26 / 10 * 5800 * u := by linarith
      have h3 : 26 / 10 * 5800 * u * (3 / 10 ^ 12) ≤ 1 / 10 ^ 20 := by rw [un]; norm_num
      have h4 := mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ 3 / 10 ^ 12 by positivity)
      linarith
  have t := flit M (x := 1 / 10 ^ 11) (big _ (by rw [abs_of_nonneg (by positivity)]; norm_num))
  have tb : 15 * 5800 * u ≤ (lit M (1 / 10 ^ 11)).val ∧ (lit M (1 / 10 ^ 11)).val ≤ 16 * 5800 * u := by
    rw [t.2]
    have h1 := abs_le.1 (abs_rn_sub_le M (1 / 10 ^ 11 : ℝ))
    rw [abs_of_nonneg (show (0 : ℝ) ≤ 1 / 10 ^ 11 by positivity)] at h1
    constructor <;> linarith [h1.1, h1.2]
  have Pabs : |(M.mul_rn top u12).val + (lit M (1 / 10 ^ 11)).val| ≤ 134 / 100 * 5800 := by
    have h := abs_le.1 Mabs
    have h1 : u * (132 / 100 * 5800) ≤ 1 / 10 ^ 9 := by rw [un]; norm_num
    have h2 : 16 * 5800 * u ≤ 1 / 10 ^ 9 := by rw [un]; norm_num
    have h3 : 0 ≤ (lit M (1 / 10 ^ 11)).val := le_trans (by positivity) tb.1
    rw [abs_le]; constructor <;> linarith [Pa.1, Pa.2, h.1, h.2, tb.2]
  have T := fadd M P.1 t.1 (big _ (Pabs.trans (by norm_num)))
  have Ta := abs_le.1 (abs_rn_sub_le M ((M.mul_rn top u12).val + (lit M (1 / 10 ^ 11)).val))
  rw [← T.2] at Ta
  have uT := mul_le_mul_of_nonneg_left Pabs u0.le
  have Tlo : top.val + 7 * 5800 * u ≤ (M.add_rn (M.mul_rn top u12) (lit M (1 / 10 ^ 11))).val := by
    have h20 : 1 / 10 ^ 20 ≤ u * 5800 / 10 := by rw [un]; norm_num
    linarith [Ta.1, Pa.1, prod, tb.1]
  have strict : |(M.div_rn (M.sub_rn gb ga) float64Two).val| < (M.div_rn (M.add_rn ga gb) float64Two).val := by
    rw [abs_lt]
    constructor
    · linarith [le_max_right (Hb - Lb) 0, G2.2.1, ApB]
    · linarith [le_max_right (Ha - La) 0, G1.2.1, AmB]
  refine ⟨T.1, strict, ?_, ?_, le_trans ?_ Tlo⟩
  · refine max_le ?_ ?_
    · have h2 : 0 ≤ 6 / 10 * 5800 * u := by positivity
      linarith [le_max_left (Ha - La) 0, G1.2.1, AmB]
    · linarith [le_max_right (Ha - La) 0, G1.2.1, AmB]
  · refine max_le ?_ ?_
    · linarith [le_max_left (Hb - Lb) 0, G2.2.1, ApB]
    · linarith [le_max_right (Hb - Lb) 0, G2.2.1, ApB]
  · have h1 := abs_le.1 e1
    have h2 := abs_le.1 e2
    have h3 := abs_le.1 e3
    have h4 := abs_le.1 e4
    have m1 : lo.1.val ≤ top.val := by rw [Mv]; exact le_trans (le_max_right _ _) (le_max_left _ _)
    have m2 : lo.2.val ≤ top.val := by rw [Mv]; exact le_max_right _ _
    have m3 : hi.1.val ≤ top.val := by
      rw [Mv]; exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
    have m4 : hi.2.val ≤ top.val := by
      rw [Mv]; exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
    have hu : 0 ≤ 5800 * u := by positivity
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;> linarith [h1.1, h2.1, h3.1, h4.1]

/-! ### All together -/

/-- The four held values of one piece, and curves of the exact sides that the three numbers must dominate. -/
private lemma ends_spec (M : ArithModel) {q : holds.covers.pieces.Row} (H : PieceOk q) :
    let e := HoldErrors.weights_of_pieces.ends M q
    e.1.1.IsFin ∧ e.1.2.IsFin ∧ e.2.1.IsFin ∧ e.2.2.IsFin ∧
    ∃ La Lb Ha Hb : ℝ,
      |e.1.1.val - La| ≤ 26 / 10 * 5800 * u ∧ |e.1.2.val - Lb| ≤ 26 / 10 * 5800 * u ∧
      |e.2.1.val - Ha| ≤ 7 * 5800 * u ∧ |e.2.2.val - Hb| ≤ 7 * 5800 * u ∧
      0 ≤ La ∧ La ≤ 5800 ∧ 0 ≤ Lb ∧ Lb ≤ 5800 ∧
      -5800 ≤ Ha ∧ Ha ≤ 13 / 10 * 5800 ∧ -5800 ≤ Hb ∧ Hb ≤ 13 / 10 * 5800 ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        let v := (1 - t) * q.a.val + t * q.b.val
        (1 - t) * La + t * Lb ≤ side q.lo v ∧ side q.lo v ≤ max La Lb ∧ side q.hi v ≤ (1 - t) * Ha + t * Hb := by
  intro e
  have u0 : 0 < u := u_pos
  have un : u = 1 / 9007199254740992 := by unfold u; norm_num
  have b0 : 0 ≤ q.b.val := H.a_nonneg.trans H.a_le_b
  have La := held_end M q.lo H.a_fin H.a_nonneg H.lo_a
  have Lb := held_end M q.lo H.b_fin b0 H.lo_b
  have hlo : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (1 - t) * side q.lo q.a.val + t * side q.lo q.b.val ≤ side q.lo ((1 - t) * q.a.val + t * q.b.val) ∧
      side q.lo ((1 - t) * q.a.val + t * q.b.val) ≤ max (side q.lo q.a.val) (side q.lo q.b.val) := by
    intro t t0 t1
    have conv : ∀ x y : ℝ, (1 - t) * x + t * y ≤ max x y := fun x y => by
      have h1 := mul_le_mul_of_nonneg_left (le_max_left x y) (sub_nonneg.2 t1)
      have h2 := mul_le_mul_of_nonneg_left (le_max_right x y) t0
      linarith
    have v0 : q.a.val ≤ (1 - t) * q.a.val + t * q.b.val := by
      have := mul_le_mul_of_nonneg_left H.a_le_b t0; linarith
    have hk : q.lo.1 = 0 ∨ q.lo.1 = 1 ∨ q.lo.1 = 2 := by have := H.lo_a.kind; omega
    rcases hk with k | k | k
    · have es : ∀ v, side q.lo v = q.lo.2.val := fun v => by simp [side, k]
      simp only [es]
      exact ⟨le_of_eq (by ring), le_max_left _ _⟩
    · have es : ∀ v, side q.lo v = q.lo.2.val * v := fun v => by simp [side, k]
      simp only [es]
      refine ⟨le_of_eq (by ring), ?_⟩
      have := conv (q.lo.2.val * q.a.val) (q.lo.2.val * q.b.val)
      linear_combination this
    · have es : ∀ v, side q.lo v = Real.sqrt (q.lo.2.val ^ 2 - v ^ 2) := fun v => by simp [side, k]
      have c0 : 0 < q.lo.2.val := lt_of_lt_of_le (by positivity) (H.lo_b.arc k).1
      have hb := (H.lo_b.arc k).2.2
      rw [es] at hb
      have bf := arc_facts c0 b0 hb
      have a2 : q.a.val ^ 2 ≤ q.lo.2.val ^ 2 := pow_le_pow_left₀ H.a_nonneg (H.a_le_b.trans bf.1.le) 2
      have b2 : q.b.val ^ 2 ≤ q.lo.2.val ^ 2 := pow_le_pow_left₀ b0 bf.1.le 2
      simp only [es]
      refine ⟨arc_chord a2 b2 t0 t1, le_trans ?_ (le_max_left _ _)⟩
      exact Real.sqrt_le_sqrt (by have := pow_le_pow_left₀ H.a_nonneg v0 2; linarith)
  have size : ∀ (s : ℕ × Float64Val) (v : ℝ), SideOk s v → -5800 ≤ side s v ∧ side s v ≤ 5800 := fun s v h =>
    abs_le.1 h.size
  by_cases hk : q.hi.1 < 2
  · have e2 : e.2 = (boundary_value M q.hi.1 q.hi.2 q.a, boundary_value M q.hi.1 q.hi.2 q.b) := by
      simp only [e, HoldErrors.weights_of_pieces.ends, if_pos hk]
    have Ua := held_end M q.hi H.a_fin H.a_nonneg H.hi_a
    have Ub := held_end M q.hi H.b_fin b0 H.hi_b
    have less : (26 : ℝ) / 10 * 5800 * u ≤ 7 * 5800 * u := by rw [un]; norm_num
    refine ⟨La.1, Lb.1, by rw [e2]; exact Ua.1, by rw [e2]; exact Ub.1,
      side q.lo q.a.val, side q.lo q.b.val, side q.hi q.a.val, side q.hi q.b.val, La.2, Lb.2,
      by rw [e2]; exact Ua.2.trans less, by rw [e2]; exact Ub.2.trans less,
      H.lo_a_nonneg, (size _ _ H.lo_a).2, H.lo_b_nonneg, (size _ _ H.lo_b).2,
      (size _ _ H.hi_a).1, (size _ _ H.hi_a).2.trans (by norm_num),
      (size _ _ H.hi_b).1, (size _ _ H.hi_b).2.trans (by norm_num), fun t t0 t1 => ?_⟩
    refine ⟨(hlo t t0 t1).1, (hlo t t0 t1).2, le_of_eq ?_⟩
    have hk' : q.hi.1 = 0 ∨ q.hi.1 = 1 := by omega
    rcases hk' with k | k <;> simp only [side, k, if_true, one_ne_zero, if_false] <;> ring
  · have k : q.hi.1 = 2 := by have := H.hi_a.kind; omega
    have es : ∀ v, side q.hi v = Real.sqrt (q.hi.2.val ^ 2 - v ^ 2) := fun v => by simp [side, k]
    have arc := H.hi_b.arc k
    rw [es] at arc
    have T := held_tangent M H.hi_a.fin H.a_fin H.b_fin H.a_nonneg H.a_le_b arc.1 arc.2.1 arc.2.2
    obtain ⟨Ta, Tb, f1, f2, t1', t2', T1, T2, dom⟩ := T
    have e2 : e.2 = (M.add_rn (boundary_value M 2 q.hi.2 (M.div_rn (M.add_rn q.a q.b) float64Two))
          (M.mul_rn (M.div_rn (M.div_rn (M.add_rn q.a q.b) float64Two)
            (boundary_value M 2 q.hi.2 (M.div_rn (M.add_rn q.a q.b) float64Two)))
            (M.div_rn (M.sub_rn q.b q.a) float64Two)),
        M.sub_rn (boundary_value M 2 q.hi.2 (M.div_rn (M.add_rn q.a q.b) float64Two))
          (M.mul_rn (M.div_rn (M.div_rn (M.add_rn q.a q.b) float64Two)
            (boundary_value M 2 q.hi.2 (M.div_rn (M.add_rn q.a q.b) float64Two)))
            (M.div_rn (M.sub_rn q.b q.a) float64Two))) := by
      simp only [e, HoldErrors.weights_of_pieces.ends, if_neg hk]
    have Ta0 : -5800 ≤ Ta := by
      have h := dom 0 le_rfl zero_le_one
      simp only [sub_zero, one_mul, zero_mul, add_zero] at h
      linarith [Real.sqrt_nonneg (q.hi.2.val ^ 2 - q.a.val ^ 2)]
    have Tb0 : -5800 ≤ Tb := by
      have h := dom 1 zero_le_one le_rfl
      simp only [sub_self, one_mul, zero_mul, zero_add] at h
      linarith [Real.sqrt_nonneg (q.hi.2.val ^ 2 - q.b.val ^ 2)]
    refine ⟨La.1, Lb.1, by rw [e2]; exact f1, by rw [e2]; exact f2,
      side q.lo q.a.val, side q.lo q.b.val, Ta, Tb, La.2, Lb.2,
      by rw [e2]; exact t1', by rw [e2]; exact t2',
      H.lo_a_nonneg, (size _ _ H.lo_a).2, H.lo_b_nonneg, (size _ _ H.lo_b).2,
      Ta0, T1, Tb0, T2, fun t t0 t1 => ?_⟩
    refine ⟨(hlo t t0 t1).1, (hlo t t0 t1).2, ?_⟩
    rw [es]; exact dom t t0 t1

/-- **`HoldErrors.weights_of_pieces`** (lines 530-554). For each piece that satisfies the assumptions, at every
`s` in `[-1, 1]`, with `v = (a + b)/2 + (b - a)/2 s` the outer variable: `A + B s` is at least the positive part of
`hi(v) - lo(v)`, and `T` is at least every point between `lo(v)` and `hi(v)`. Also `|B| < A` for the held numbers, so
`A + B s >= (1 - |s|) A > 0`: the caller needs it for the relative error of the held factor.
The test of line 548 is not used; tiny numbers are counted, so no assumption about them is needed. -/
theorem HoldErrors.weights_of_pieces.contract (M : ArithModel) {n : ℕ} (P : Fin n → holds.covers.pieces.Row)
    (r : Fin n → Float64Val × Float64Val × Float64Val) (hr : r ∈ HoldErrors.weights_of_pieces M P) (k : Fin n)
    (H : PieceOk (P k)) :
    (r k).1.IsFin ∧ (r k).2.1.IsFin ∧ (r k).2.2.IsFin ∧ |(r k).2.1.val| < (r k).1.val ∧
    ∀ s : ℝ, -1 ≤ s → s ≤ 1 →
      let v := ((P k).a.val + (P k).b.val) / 2 + ((P k).b.val - (P k).a.val) / 2 * s
      max (side (P k).hi v - side (P k).lo v) 0 ≤ (r k).1.val + (r k).2.1.val * s ∧
      ∀ y ∈ Set.uIcc (side (P k).lo v) (side (P k).hi v), y ≤ (r k).2.2.val := by
  rw [HoldErrors.weights_of_pieces_def] at hr
  obtain ⟨_, _, hr⟩ := Prog.mem_bind.1 (Prog.mem_each.1 hr k)
  rw [Prog.mem_pure] at hr
  obtain ⟨f1, f2, f3, f4, La, Lb, Ha, Hb, e1, e2, e3, e4, La0, La1, Lb0, Lb1, Ha0, Ha1, Hb0, Hb1, shape⟩ :=
    ends_spec M H
  have L := line_spec M f1 f2 f3 f4 e1 e2 e3 e4 La0 La1 Lb0 Lb1 Ha0 Ha1 Hb0 Hb1
  rw [← hr] at L
  obtain ⟨g1, g2, g3, g4, A1, A2, A3⟩ := L
  refine ⟨g1, g2, g3, g4, fun s s0 s1 => ?_⟩
  intro v
  have t0 : 0 ≤ (1 + s) / 2 := by linarith
  have t1 : (1 + s) / 2 ≤ 1 := by linarith
  have ev : v = (1 - (1 + s) / 2) * (P k).a.val + (1 + s) / 2 * (P k).b.val := by unfold v; ring
  have h := shape _ t0 t1
  dsimp only at h
  rw [← ev] at h
  obtain ⟨c1, c2, c3⟩ := h
  have w1 : 0 ≤ 1 - (1 + s) / 2 := by linarith
  have line : (r k).1.val + (r k).2.1.val * s =
      (1 - (1 + s) / 2) * ((r k).1.val - (r k).2.1.val) + (1 + s) / 2 * ((r k).1.val + (r k).2.1.val) := by ring
  have I1 := mul_le_mul_of_nonneg_left A1 w1
  have I2 := mul_le_mul_of_nonneg_left A2 t0
  refine ⟨?_, fun y hy => ?_⟩
  · rw [line]
    refine max_le ?_ (add_nonneg (mul_nonneg w1 (le_trans (le_max_right _ _) A1))
      (mul_nonneg t0 (le_trans (le_max_right _ _) A2)))
    have J1 := mul_le_mul_of_nonneg_left (le_max_left (Ha - La) 0) w1
    have J2 := mul_le_mul_of_nonneg_left (le_max_left (Hb - Lb) 0) t0
    linear_combination c1 + c3 + J1 + J2 + I1 + I2
  · have hy' : y ≤ max (side (P k).lo v) (side (P k).hi v) := hy.2
    refine hy'.trans (max_le ?_ ?_)
    · exact c2.trans (le_trans (le_max_left _ _) A3)
    · have h1 := mul_le_mul_of_nonneg_left (le_max_left Ha Hb) w1
      have h2 := mul_le_mul_of_nonneg_left (le_max_right Ha Hb) t0
      exact le_trans (by linarith) (le_trans (le_max_right _ _) A3)

/-- If all pieces satisfy the assumptions, the test of line 548 passes and there is a result. -/
theorem HoldErrors.weights_of_pieces.exists_result (M : ArithModel) {n : ℕ} (P : Fin n → holds.covers.pieces.Row)
    (H : ∀ k, PieceOk (P k)) : ∃ r, r ∈ HoldErrors.weights_of_pieces M P := by
  rw [HoldErrors.weights_of_pieces_def]
  refine Prog.exists_each fun k => ?_
  obtain ⟨f1, f2, f3, f4, La, Lb, Ha, Hb, e1, e2, e3, e4, La0, La1, Lb0, Lb1, Ha0, Ha1, Hb0, Hb1, _⟩ :=
    ends_spec M (H k)
  have un : u = 1 / 9007199254740992 := by unfold u; norm_num
  have small : 7 * 5800 * u ≤ 1 := by rw [un]; norm_num
  have small' : 26 / 10 * 5800 * u ≤ 1 := by rw [un]; norm_num
  have nine : IsFloat64Unbounded ((10 : ℝ) ^ 9) :=
    ⟨10 ^ 9, 0, by rw [abs_of_nonneg (by positivity)]; norm_num, by norm_num, by push_cast; norm_num⟩
  have big := lit_val M (x := 10 ^ 9) (by
    rw [abs_of_nonneg (by positivity)]
    exact (two_zpow_le_omegaMax (show (30 : ℤ) ≤ 1023 by norm_num)).trans' (by norm_num))
  rw [rn_of_unbounded M nine] at big
  have test : ∀ x : Float64Val, x.IsFin → -10000 ≤ x.val → x.val ≤ 10000 →
      Float64Val.lt x.abs (lit M (10 ^ 9)) := by
    intro x hx h1 h2
    refine lt_of_fin (isFin_abs_iff.2 hx) big.1 ?_
    rw [val_abs, big.2]
    exact lt_of_le_of_lt (abs_le.2 ⟨h1, h2⟩) (by norm_num)
  have b1 := abs_le.1 e1
  have b2 := abs_le.1 e2
  have b3 := abs_le.1 e3
  have b4 := abs_le.1 e4
  refine Prog.exists_bind (Prog.exists_require ⟨test _ f1 ?_ ?_, test _ f2 ?_ ?_, test _ f3 ?_ ?_,
    test _ f4 ?_ ?_⟩) fun _ _ => Prog.exists_pure _ <;>
    linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2]

/-- The assumptions can hold: the piece `0 <= v <= 1` between the constants `0` and `2`. -/
theorem HoldErrors.weights_of_pieces.exists_example :
    ∃ q : holds.covers.pieces.Row, PieceOk q := by
  have z : ∀ v : ℝ, side (0, float64Zero) v = 0 := fun v => by simp [side, val_float64Zero]
  have t : ∀ v : ℝ, side (0, float64Two) v = 2 := fun v => by simp [side, val_float64Two]
  have okz : ∀ v : ℝ, SideOk (0, float64Zero) v := fun v =>
    ⟨by simp, isFin_float64Zero, by rw [z]; norm_num, fun h => by simp at h⟩
  have okt : ∀ v : ℝ, SideOk (0, float64Two) v := fun v =>
    ⟨by simp, isFin_float64Two, by rw [t]; norm_num, fun h => by simp at h⟩
  exact ⟨⟨0, 0, 0, float64Zero, float64One, (0, float64Zero), (0, float64Two)⟩,
    { a_fin := isFin_float64Zero, b_fin := isFin_float64One, a_nonneg := by rw [val_float64Zero],
      a_le_b := by rw [val_float64Zero, val_float64One]; norm_num,
      lo_a := okz _, lo_b := okz _, hi_a := okt _, hi_b := okt _,
      lo_a_nonneg := by rw [z], lo_b_nonneg := by rw [z] }⟩

end holds.enclosures

#print axioms holds.enclosures.gauss_rule.contract
#print axioms holds.enclosures.gauss_rule.exists_result
#print axioms holds.enclosures.HoldErrors.weights_of_pieces.contract
#print axioms holds.enclosures.HoldErrors.weights_of_pieces.exists_result
#print axioms holds.enclosures.HoldErrors.weights_of_pieces.exists_example
