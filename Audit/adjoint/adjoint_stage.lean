import Audit.Common.Library
import Audit.adjoint.decimal_up

/-!
# `adjoint/adjoint_stage.py`

Page: `adjoint_stage.md`. Here: `_midpoint_and_error`, `_decimal_up`, and the one step of `merge` that calculates
(lines 184-188, 200-220, 224-236).

Outside Lean: reading the 16 stored parts and comparing them (lines 157-183), `dual_norm_bounds` (its doubles `delta`
and `norms` are arguments here), the table `lambda_bar` as a dictionary (all `k` entries are present), and the branch
with `J_s` not empty, which the page does not cover: here `J_a` is all of `0, ..., k-1`, so `delta_Ms` is the decimal of
the ball 0. The counts `n_rechecked` and the constant `passed` are not in `Out`.

An earlier statement, RND-314, about one library with all its facts at once, is not used.
-/

open NSOrbit NSOrbit.KitFloat Common
open scoped Classical

namespace adjoint.adjoint_stage

/-- `adjoint.adjoint_stage._midpoint_and_error`, lines 150-153. `v` is the Arb ball, `decimal_up` the function of lines
124-129. `t` is the midpoint written with 30 decimal digits: nothing is assumed about it. `w` is the Arb ball `|v - t|`:
it contains `|x - t|` for every `x` of `v`. -/
def _midpoint_and_error (decimal_up : Arb → Prog ℚ) (v : Arb) : Prog (ℚ × ℚ) := do
  let t ← (Prog.any fun _ => True : Prog ℚ)
  let w ← (Prog.any fun w : Arb => ∀ x, v.Contains x → w.Contains |x - t| : Prog Arb)
  let D ← decimal_up w
  pure (t, D)

/-- What is assumed of `_decimal_up` (its section of the page): for a ball that has a number `≥ 0`, the result is a
fraction `D ≥ 0` that is not below any number of the ball. -/
def DecimalUpContract (decimal_up : Arb → Prog ℚ) : Prop :=
  ∀ a D, D ∈ decimal_up a → (∃ y, a.Contains y ∧ 0 ≤ y) → 0 ≤ D ∧ ∀ y, a.Contains y → y ≤ (D : ℝ)

theorem _midpoint_and_error.exists_result (decimal_up : Arb → Prog ℚ) (total : ∀ a, ∃ D, D ∈ decimal_up a) (v : Arb) :
    ∃ r, r ∈ _midpoint_and_error decimal_up v := by
  have w : ∀ x, v.Contains x → (⟨|v.mid - (0 : ℚ)|, v.rad, v.rad_nonneg⟩ : Arb).Contains |x - (0 : ℚ)| := by
    intro x hx
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    rw [sub_sub_sub_cancel_right]; exact hx
  obtain ⟨D, hD⟩ := total ⟨|v.mid - (0 : ℚ)|, v.rad, v.rad_nonneg⟩
  exact ⟨(0, D), 0, trivial, _, w, D, hD, rfl⟩

/-- `_midpoint_and_error`. `dec`: the conclusion of `_decimal_up`. The callers are lines 233 and 235. The pair `(t, D)` has `0 ≤ D` and `|x - t| ≤ D` for each `x` of `v`. -/
theorem _midpoint_and_error.contract (decimal_up : Arb → Prog ℚ) (dec : DecimalUpContract decimal_up) (v : Arb)
    (t D : ℚ) (out : (t, D) ∈ _midpoint_and_error decimal_up v) :
    0 ≤ D ∧ ∀ x, v.Contains x → |x - t| ≤ (D : ℝ) := by
  obtain ⟨t', -, w, hw, D', hD, out⟩ := out
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Prog.mem_pure.1 out)
  have mid : v.Contains v.mid := by
    change |v.mid - v.mid| ≤ v.rad
    rw [sub_self, abs_zero]; exact v.rad_nonneg
  have c := dec w D hD ⟨_, hw _ mid, abs_nonneg _⟩
  exact ⟨c.1, fun x hx => c.2 _ (hw x hx)⟩

/-- The assumption on `_decimal_up` can hold, with a result for every ball. -/
example : ∃ decimal_up : Arb → Prog ℚ, DecimalUpContract decimal_up ∧ ∀ a, ∃ D, D ∈ decimal_up a := by
  refine ⟨fun a => Prog.any fun D : ℚ => 0 ≤ D ∧ a.mid + a.rad ≤ (D : ℝ), fun a D h _ => ?_, fun a => ?_⟩
  · exact ⟨h.1, fun y hy => (Arb.Contains.le_upper hy).trans h.2⟩
  · obtain ⟨n, hn⟩ := exists_nat_ge (a.mid + a.rad)
    exact ⟨n, Nat.cast_nonneg _, by exact_mod_cast hn⟩

/-! ## `_decimal_up` -/

/-- `adjoint.adjoint_stage._decimal_up`, lines 124-129. The input is a ball (`inl`) or a double (`inr`). For a ball:
`float(a.upper())` is the upper end rounded up at the working precision and then to a double (`defect.defect.upper_end`,
`float_of`). The text `inf` or `nan` gives no result. -/
noncomputable def _decimal_up (M : ArithModel) : Arb ⊕ Float64Val → Prog ℚ
  | .inl b =>
    if b.mid = 0 ∧ b.rad = 0 then pure 0 else do
      let y ← defect.defect.upper_end b
      let v ← defect.defect.float_of y
      adjoint.decimal_up.written M v
  | .inr d => if d.IsFin ∧ d.val = 0 then pure 0 else adjoint.decimal_up.written M d

/-- `y` is a number of the ball, or the value of the finite double. -/
def Stands : Arb ⊕ Float64Val → ℝ → Prop
  | .inl b, y => b.Contains y
  | .inr d, y => d.IsFin ∧ y = d.val

/-- `_decimal_up`. Assumed as on the page: a ball has a number `≥ 0`, a double is `≥ 0`. Then a result `D` is `≥ 0`
and not below any number of the input; a double input is finite; and `D = 0` only if the input is exactly 0. -/
theorem _decimal_up.contract (M : ArithModel) (a : Arb ⊕ Float64Val) (D : ℚ)
    (ball : ∀ b, a = .inl b → ∃ y, b.Contains y ∧ 0 ≤ y)
    (double : ∀ d, a = .inr d → d.IsFin → 0 ≤ d.val) (out : D ∈ _decimal_up M a) :
    0 ≤ D ∧ (∀ y, Stands a y → y ≤ (D : ℝ)) ∧ (∀ d, a = .inr d → d.IsFin) ∧
      (D = 0 → ∀ y, Stands a y → y = 0) := by
  have u0 := u_nonneg
  have T0 : (0 : ℝ) < 1 / 10 ^ 300 := one_div_pos.2 (pow_pos (by norm_num) _)
  have small := adjoint.decimal_up.eta_tiny
  have e0 := etaMin_nonneg
  -- what a written result says
  have w : ∀ v : Float64Val, D ∈ adjoint.decimal_up.written M v → v.IsFin ∧ (0 ≤ v.val →
      0 < D ∧ v.val ≤ (D : ℝ) ∧ (1 + 84 * u) * v.val + 1 / 10 ^ 300 / 4 ≤ (D : ℝ)) := by
    intro v h
    have b := adjoint.decimal_up.written_bound M h
    refine ⟨b.1, fun v0 => ?_⟩
    have c := b.2 v0
    have m : v.val ≤ (1 + 84 * u) * v.val := le_mul_of_one_le_left v0 (by linarith)
    have d4 : (0 : ℝ) < 1 / 10 ^ 300 / 4 := div_pos T0 (by norm_num)
    have : (0 : ℝ) < (D : ℝ) := by linarith
    exact ⟨by exact_mod_cast this, by linarith, c⟩
  cases a with
  | inl b =>
    simp only [_decimal_up] at out
    split_ifs at out with z
    · obtain rfl : D = 0 := Prog.mem_pure.1 out
      have zero : ∀ y, b.Contains y → y = 0 := by
        intro y hy
        unfold Arb.Contains at hy
        rw [z.1, z.2, sub_zero] at hy
        exact abs_nonpos_iff.1 hy
      refine ⟨le_rfl, fun y hy => ?_, by simp, fun _ => zero⟩
      rw [zero y hy, Rat.cast_zero]
    · obtain ⟨y0, hy0, out⟩ := out
      obtain ⟨v, hv, out⟩ := out
      obtain ⟨fv, rest⟩ := w v out
      obtain ⟨err, sign⟩ := hv fv
      obtain ⟨y1, hy1, y10⟩ := ball b rfl
      have le : ∀ y, b.Contains y → y ≤ y0 := fun y hy => hy.le_upper.trans hy0.1
      have y00 : 0 ≤ y0 := y10.trans (le _ hy1)
      have v0 := sign y00
      obtain ⟨Dp, -, big⟩ := rest v0
      have main : y0 ≤ (D : ℝ) := by
        rw [abs_of_nonneg y00] at err
        have low : y0 * (1 - 2 * u) - etaMin ≤ v.val := by
          have h := (abs_le.1 err).1
          have m : max (2 * u * y0) etaMin ≤ 2 * u * y0 + etaMin :=
            max_le (le_add_of_nonneg_right e0) (le_add_of_nonneg_left (mul_nonneg (by linarith) y00))
          linarith
        have m := mul_le_mul_of_nonneg_left low (show (0 : ℝ) ≤ 1 + 84 * u by linarith)
        have k : 1 ≤ (1 + 84 * u) * (1 - 2 * u) := by rw [u_eq]; norm_num
        have n := mul_le_mul_of_nonneg_right k y00
        have k2 : 1 + 84 * u ≤ 2 := by rw [u_eq]; norm_num
        have n2 := mul_le_mul_of_nonneg_right k2 e0
        have e : (1 + 84 * u) * (y0 * (1 - 2 * u) - etaMin) =
            (1 + 84 * u) * (1 - 2 * u) * y0 - (1 + 84 * u) * etaMin := by ring
        generalize (1 : ℝ) / 10 ^ 300 = T at T0 small big
        linarith
      refine ⟨Dp.le, fun y hy => (le y hy).trans main, by simp, fun h => absurd h Dp.ne'⟩
  | inr d =>
    simp only [_decimal_up] at out
    split_ifs at out with z
    · obtain rfl : D = 0 := Prog.mem_pure.1 out
      refine ⟨le_rfl, fun y hy => ?_, fun d' h => ?_, fun _ y hy => ?_⟩
      · rw [hy.2, z.2, Rat.cast_zero]
      · cases h; exact z.1
      · rw [hy.2, z.2]
    · obtain ⟨fd, rest⟩ := w d out
      obtain ⟨Dp, le, -⟩ := rest (double d rfl fd)
      refine ⟨Dp.le, fun y hy => ?_, fun d' h => ?_, fun h => absurd h Dp.ne'⟩
      · rw [hy.2]; exact le
      · cases h; exact fd

/-- The assumption of `_midpoint_and_error.contract` on `_decimal_up` holds. -/
theorem _decimal_up.decimalUpContract (M : ArithModel) : DecimalUpContract fun a => _decimal_up M (.inl a) := by
  intro a D h nonneg
  have c := _decimal_up.contract M (.inl a) D (fun b e => by cases e; exact nonneg) (fun d e => by cases e) h
  exact ⟨c.1, fun y hy => c.2.1 y hy⟩

/-- For a double up to `2^1000`, and for a ball up to `2^998`, there is a result. -/
theorem _decimal_up.exists_result (M : ArithModel) (a : Arb ⊕ Float64Val)
    (ball : ∀ b, a = .inl b → |b.mid + b.rad| ≤ (2 : ℝ) ^ (998 : ℤ))
    (double : ∀ d, a = .inr d → d.IsFin ∧ |d.val| ≤ (2 : ℝ) ^ (1000 : ℤ)) : ∃ D, D ∈ _decimal_up M a := by
  cases a with
  | inl b =>
    simp only [_decimal_up]
    split_ifs
    · exact Prog.exists_pure _
    have size := ball b rfl
    set y := b.mid + b.rad with hy
    have big : IsFloat64Unbounded ((2 : ℝ) ^ (998 : ℤ)) := isFloat64Unbounded_zpow (by norm_num)
    have le : (2 : ℝ) ^ (998 : ℤ) ≤ 2 ^ (1000 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
    have om : |y| ≤ omegaMax :=
      size.trans ((zpow_le_zpow_right₀ one_le_two (by norm_num)).trans (two_zpow_le_omegaMax (e := 1023) le_rfl))
    have l := lit_val M om
    have vs : |(lit M y).val| ≤ (2 : ℝ) ^ (1000 : ℤ) := by
      rw [l.2]; exact (abs_rn_le_of_abs_le M big size).trans le
    obtain ⟨D, hD⟩ := adjoint.decimal_up.written.exists_result M l.1 vs
    refine ⟨D, y, ⟨le_rfl, le_add_of_nonneg_right (mul_nonneg (zpow_nonneg zero_le_two _) (abs_nonneg _))⟩,
      lit M y, fun _ => ?_, hD⟩
    rw [l.2]
    refine ⟨?_, fun h => rn_nonneg M h⟩
    have h1 := abs_rn_sub_le M y
    have hu : 0 ≤ u * |y| := mul_nonneg u_nonneg (abs_nonneg _)
    have h2 := le_max_left (2 * u * |y|) etaMin
    have h3 := le_max_right (2 * u * |y|) etaMin
    linarith
  | inr d =>
    simp only [_decimal_up]
    split_ifs
    · exact Prog.exists_pure _
    exact adjoint.decimal_up.written.exists_result M (double d rfl).1 (double d rfl).2

/-- The assumptions of `_decimal_up.contract` can hold: the double 0. -/
example (M : ArithModel) : ∃ (a : Arb ⊕ Float64Val) (D : ℚ), (∀ b, a = .inl b → ∃ y, b.Contains y ∧ 0 ≤ y) ∧
    (∀ d, a = .inr d → d.IsFin → 0 ≤ d.val) ∧ D ∈ _decimal_up M a := by
  refine ⟨.inr float64Zero, 0, by simp, fun d h _ => ?_, ?_⟩
  · obtain rfl := Sum.inr.inj h
    rw [val_float64Zero]
  · simp only [_decimal_up, isFin_float64Zero, val_float64Zero, and_self, if_true]
    rfl

/-! ## The ball operations of `merge` -/

/-- A sum, difference or product of two balls encloses every such number (`Assumptions.md`, section 5). -/
def arbOp (op : ℝ → ℝ → ℝ) (a b : Arb) : Prog Arb :=
  Prog.any fun w => ∀ x y, a.Contains x → b.Contains y → w.Contains (op x y)

/-- The ball `arb(0)`. -/
def zeroBall : Arb := ⟨0, 0, le_rfl⟩

/-- `sum(..., zero)`: the balls added one after the other. -/
def arbSum {k : ℕ} (f : Fin k → Arb) : Prog Arb :=
  (List.finRange k).foldlM (fun acc i => arbOp (· + ·) acc (f i)) zeroBall

/-- `abs(v)`. -/
def arbAbs (v : Arb) : Prog Arb := Prog.any fun w => ∀ x, v.Contains x → w.Contains |x|

/-- `_upper_square`, lines 145-147: `arb(v.abs_upper()) ** 2`, a ball of the square of a bound of the modulus. -/
def _upper_square (v : Arb) : Prog Arb := Prog.any fun w => ∃ A, (∀ x, v.Contains x → |x| ≤ A) ∧ w.Contains (A ^ 2)

/-- `_upper_sqrt`, lines 140-142: `arb(v.upper()).sqrt()`, a ball of the root of an upper end. -/
def _upper_sqrt (v : Arb) : Prog Arb := Prog.any fun w => ∃ B, (∀ x, v.Contains x → x ≤ B) ∧ w.Contains (Real.sqrt B)

/-- `_upper_sqrt(sum((_upper_square(v) for v in row), zero))`. -/
def rootOfSquares {k : ℕ} (row : Fin k → Arb) : Prog Arb := do
  let sq ← Prog.each fun l => _upper_square (row l)
  let s ← arbSum sq
  _upper_sqrt s

/-- `combination(j, alpha)`, lines 200-204: `sum(U[l][j] * lambda_bar[alpha][l] for l)`. -/
def combination {k : ℕ} (U : Fin k → Fin k → Arb) (lam : Fin k → Arb) (j : Fin k) : Prog Arb := do
  let p ← Prog.each fun l => arbOp (· * ·) (U l j) (lam l)
  arbSum p

lemma zero_contains : zeroBall.Contains 0 := by
  unfold Arb.Contains zeroBall; simp

lemma arbSum_contains {k : ℕ} {f : Fin k → Arb} {s : Arb} (h : s ∈ arbSum f) (x : Fin k → ℝ)
    (hx : ∀ i, (f i).Contains (x i)) : s.Contains (∑ i, x i) := by
  have key : ∀ (l : List (Fin k)) (acc s : Arb) (X : ℝ), acc.Contains X →
      s ∈ l.foldlM (fun acc i => arbOp (· + ·) acc (f i)) acc → s.Contains (X + (l.map x).sum) := by
    intro l
    induction l with
    | nil =>
      intro acc s X hX hs
      obtain rfl : s = acc := Prog.mem_pure.1 hs
      simpa using hX
    | cons i l ih =>
      intro acc s X hX hs
      rw [List.foldlM_cons] at hs
      obtain ⟨t, ht, hs⟩ := hs
      have := ih t s _ (ht X (x i) hX (hx i)) hs
      rwa [List.map_cons, List.sum_cons, ← add_assoc]
  have := key _ _ _ 0 zero_contains h
  rwa [zero_add, ← Fin.sum_univ_def] at this

lemma rootOfSquares_contains {k : ℕ} {row : Fin k → Arb} {r : Arb} (h : r ∈ rootOfSquares row) :
    ∃ B, 0 ≤ B ∧ r.Contains (Real.sqrt B) ∧ ∀ x : Fin k → ℝ, (∀ l, (row l).Contains (x l)) → ∑ l, x l ^ 2 ≤ B := by
  obtain ⟨sq, hsq, h⟩ := h
  obtain ⟨s, hs, h⟩ := h
  obtain ⟨B, hB, hr⟩ := h
  choose A hA hc using hsq
  have S : s.Contains (∑ l, A l ^ 2) := arbSum_contains hs _ hc
  have le := hB _ S
  refine ⟨B, le_trans (Finset.sum_nonneg fun _ _ => sq_nonneg _) le, hr, fun x hx => ?_⟩
  refine le_trans (Finset.sum_le_sum fun l _ => ?_) le
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hA l _ (hx l)) 2

/-! ## `merge` -/

/-- What `merge` returns (without the entries that are passed on unchanged). -/
structure Out (k : ℕ) where
  delta_adj : Fin k → ℚ
  c_norm : Fin k → ℚ
  c_sup : Fin k → Fin k → ℚ
  e_row : Fin k → ℚ
  m0 : Fin k → ℚ × ℚ
  m1 : Fin k → Fin k → ℚ × ℚ
  d_sup : ℚ
  delta_Ms : ℚ
  pin_norms : Fin k → ℚ

/-- `adjoint.adjoint_stage.merge`, lines 184-236, one step, with `J_a` all of `0, ..., k-1`. `d_a, radius, kappaBound`
are exact numbers; `U l j`, `lam0 l`, `lam i l` (`lambda_bar`), `couplings j l`, `pair_b n l`, `pair_F0 n`,
`pair_Fe n i` are the balls made by `_ball`; `delta j` is the double of `dual_norm_bounds`. -/
noncomputable def merge (M : ArithModel) {k : ℕ} (m : ℕ) (d_a radius : Fin k → ℚ) (kappaBound : ℚ)
    (U : Fin k → Fin k → Arb) (lam0 : Fin k → Arb) (lam couplings pair_b : Fin k → Fin k → Arb)
    (pair_F0 : Fin k → Arb) (pair_Fe : Fin k → Fin k → Arb) (delta : Fin k → Float64Val) : Prog (Out k) := do
  Prog.require (∑ i, |2 * m * d_a i| * radius i ≤ kappaBound)
  let delta_adj ← Prog.each fun j => _decimal_up M (.inr (delta j))
  let c_norm ← Prog.each fun j => do
    let r ← rootOfSquares (couplings j)
    _decimal_up M (.inl r)
  let c_sup ← Prog.each fun j => Prog.each fun l => do
    let a ← arbAbs (couplings j l)
    _decimal_up M (.inl a)
  let e_row ← Prog.each fun n => do
    let diff ← Prog.each fun l => arbOp (· - ·) (pair_b n l) (U l n)
    let r ← rootOfSquares diff
    _decimal_up M (.inl r)
  let m0 ← Prog.each fun n => do
    let c ← combination U lam0 n
    let v ← arbOp (· - ·) c (pair_F0 n)
    _midpoint_and_error (fun a => _decimal_up M (.inl a)) v
  let m1 ← Prog.each fun n => Prog.each fun i => do
    let c ← combination U (lam i) n
    let v ← arbOp (· - ·) c (pair_Fe n i)
    _midpoint_and_error (fun a => _decimal_up M (.inl a)) v
  let delta_Ms ← _decimal_up M (.inl zeroBall)
  pure ⟨delta_adj, c_norm, c_sup, e_row, m0, m1, 0, delta_Ms, fun _ => 1⟩

/-- `merge`, lines 184-236. Assumed: `delta_j ≥ 0` where it is finite (a sum of roots, `dual_norm_bounds`). If the call
returns, then the test of κ passed and the entries are as in the table of the page, for all numbers of the balls:
`delta_adj_j ≥ delta_j` (finite), `c_norm_j ≥ (Σ_l c_jl²)^(1/2)`, `c_sup_jl ≥ |c_jl|`,
`e_row_n ≥ (Σ_l (b_nl - U_ln)²)^(1/2)`, `m0_n` and `m1_ni` are pairs `(t, D)` with `|x - t| ≤ D`, and
`d_sup = 0`, `delta_Ms = 0`, `pin_norms = 1`. -/
theorem merge.contract (M : ArithModel) {k : ℕ} (m : ℕ) (d_a radius : Fin k → ℚ) (kappaBound : ℚ)
    (U : Fin k → Fin k → Arb) (lam0 : Fin k → Arb) (lam couplings pair_b : Fin k → Fin k → Arb)
    (pair_F0 : Fin k → Arb) (pair_Fe : Fin k → Fin k → Arb) (delta : Fin k → Float64Val)
    (delta0 : ∀ j, (delta j).IsFin → 0 ≤ (delta j).val) (o : Out k)
    (out : o ∈ merge M m d_a radius kappaBound U lam0 lam couplings pair_b pair_F0 pair_Fe delta) :
    ∑ i, |2 * m * d_a i| * radius i ≤ kappaBound ∧
    (∀ j, (delta j).IsFin ∧ (delta j).val ≤ (o.delta_adj j : ℝ) ∧ 0 ≤ o.delta_adj j) ∧
    (∀ j (c : Fin k → ℝ), (∀ l, (couplings j l).Contains (c l)) → Real.sqrt (∑ l, c l ^ 2) ≤ (o.c_norm j : ℝ)) ∧
    (∀ j l (c : ℝ), (couplings j l).Contains c → |c| ≤ (o.c_sup j l : ℝ)) ∧
    (∀ n (b V : Fin k → ℝ), (∀ l, (pair_b n l).Contains (b l)) → (∀ l, (U l n).Contains (V l)) →
      Real.sqrt (∑ l, (b l - V l) ^ 2) ≤ (o.e_row n : ℝ)) ∧
    (∀ n (V L : Fin k → ℝ) (F : ℝ), (∀ l, (U l n).Contains (V l)) → (∀ l, (lam0 l).Contains (L l)) →
      (pair_F0 n).Contains F → |(∑ l, V l * L l) - F - (o.m0 n).1| ≤ ((o.m0 n).2 : ℝ)) ∧
    (∀ n i (V L : Fin k → ℝ) (F : ℝ), (∀ l, (U l n).Contains (V l)) → (∀ l, (lam i l).Contains (L l)) →
      (pair_Fe n i).Contains F → |(∑ l, V l * L l) - F - (o.m1 n i).1| ≤ ((o.m1 n i).2 : ℝ)) ∧
    o.d_sup = 0 ∧ o.delta_Ms = 0 ∧ ∀ i, o.pin_norms i = 1 := by
  obtain ⟨_, test, out⟩ := out
  obtain ⟨dadj, hdadj, out⟩ := out
  obtain ⟨cn, hcn, out⟩ := out
  obtain ⟨cs, hcs, out⟩ := out
  obtain ⟨er, her, out⟩ := out
  obtain ⟨m0, hm0, out⟩ := out
  obtain ⟨m1, hm1, out⟩ := out
  obtain ⟨dM, hdM, out⟩ := out
  obtain rfl := Prog.mem_pure.1 out
  -- `_decimal_up` of a ball with a number `≥ 0`
  have dec : ∀ (a : Arb) (D : ℚ) (y : ℝ), D ∈ _decimal_up M (.inl a) → a.Contains y → 0 ≤ y → y ≤ (D : ℝ) :=
    fun a D y h hy y0 => (_decimal_up.decimalUpContract M a D h ⟨y, hy, y0⟩).2 y hy
  have mid : ∀ a : Arb, a.Contains a.mid := fun a => by
    change |a.mid - a.mid| ≤ a.rad
    rw [sub_self, abs_zero]; exact a.rad_nonneg
  have root : ∀ (row : Fin k → Arb) (D : ℚ), D ∈ (rootOfSquares row >>= fun r => _decimal_up M (.inl r)) →
      ∀ x : Fin k → ℝ, (∀ l, (row l).Contains (x l)) → Real.sqrt (∑ l, x l ^ 2) ≤ (D : ℝ) := by
    intro row D h x hx
    obtain ⟨r, hr, h⟩ := h
    obtain ⟨B, -, hB, le⟩ := rootOfSquares_contains hr
    exact (Real.sqrt_le_sqrt (le x hx)).trans (dec r D _ h hB (Real.sqrt_nonneg _))
  have mm : ∀ (lam' pF : Arb) (lamr : Fin k → Arb) (n : Fin k) (tD : ℚ × ℚ),
      tD ∈ (combination U lamr n >>= fun c => arbOp (· - ·) c pF >>= fun v =>
        _midpoint_and_error (fun a => _decimal_up M (.inl a)) v) →
      ∀ (V L : Fin k → ℝ) (F : ℝ), (∀ l, (U l n).Contains (V l)) → (∀ l, (lamr l).Contains (L l)) →
        pF.Contains F → |(∑ l, V l * L l) - F - tD.1| ≤ (tD.2 : ℝ) := by
    intro _ pF lamr n tD h V L F hV hL hF
    obtain ⟨c, hc, h⟩ := h
    obtain ⟨v, hv, h⟩ := h
    obtain ⟨p, hp, hc⟩ := hc
    have C : c.Contains (∑ l, V l * L l) := arbSum_contains hc _ fun l => hp l _ _ (hV l) (hL l)
    have Vv := hv _ _ C hF
    exact (_midpoint_and_error.contract _ (_decimal_up.decimalUpContract M) v tD.1 tD.2 h).2 _ Vv
  refine ⟨test, fun j => ?_, fun j c hc => ?_, fun j l c hc => ?_, fun n b V hb hV => ?_,
    fun n V L F hV hL hF => ?_, fun n i V L F hV hL hF => ?_, rfl, ?_, fun _ => rfl⟩
  · have c := _decimal_up.contract M (.inr (delta j)) (dadj j) (fun b e => by cases e)
      (fun d e => by cases e; exact delta0 j) (hdadj j)
    have f := c.2.2.1 (delta j) rfl
    exact ⟨f, c.2.1 _ ⟨f, rfl⟩, c.1⟩
  · exact root _ _ (hcn j) c hc
  · obtain ⟨a, ha, h⟩ := hcs j l
    exact dec a _ _ h (ha _ hc) (abs_nonneg _)
  · obtain ⟨diff, hdiff, h⟩ := her n
    exact root diff _ h _ fun l => hdiff l _ _ (hb l) (hV l)
  · exact mm zeroBall (pair_F0 n) lam0 n _ (hm0 n) V L F hV hL hF
  · exact mm zeroBall (pair_Fe n i) (lam i) n _ (hm1 n i) V L F hV hL hF
  · change dM = 0
    simp only [_decimal_up, zeroBall, and_self, if_true] at hdM
    exact Prog.mem_pure.1 hdM

/-- There is a result, and the assumptions of `merge.contract` can hold: all numbers 0. -/
example (M : ArithModel) (k m : ℕ) : ∃ o, o ∈ merge M (k := k) m (fun _ => 0) (fun _ => 1) 0 (fun _ _ => zeroBall)
    (fun _ => zeroBall) (fun _ _ => zeroBall) (fun _ _ => zeroBall) (fun _ _ => zeroBall) (fun _ => zeroBall)
    (fun _ _ => zeroBall) (fun _ => float64Zero) := by
  have op : ∀ o : ℝ → ℝ → ℝ, o 0 0 = 0 → zeroBall ∈ arbOp o zeroBall zeroBall := by
    intro o ho x y hx hy
    have z : ∀ t, zeroBall.Contains t → t = 0 := by
      intro t ht
      unfold Arb.Contains zeroBall at ht
      simpa using ht
    rw [z x hx, z y hy, ho]; exact zero_contains
  have zero : ∀ t, zeroBall.Contains t → t = 0 := by
    intro t ht
    unfold Arb.Contains zeroBall at ht
    simpa using ht
  have sum : ∀ n : ℕ, zeroBall ∈ arbSum (k := n) fun _ => zeroBall := by
    intro n
    unfold arbSum
    induction List.finRange n with
    | nil => rfl
    | cons i l ih =>
      rw [List.foldlM_cons]
      exact ⟨zeroBall, op _ (add_zero 0), ih⟩
  have dz : (0 : ℚ) ∈ _decimal_up M (.inl zeroBall) := by
    simp only [_decimal_up, zeroBall, and_self, if_true]; rfl
  have dd : (0 : ℚ) ∈ _decimal_up M (.inr float64Zero) := by
    simp only [_decimal_up, isFin_float64Zero, val_float64Zero, and_self, if_true]; rfl
  have root : zeroBall ∈ rootOfSquares (k := k) fun _ => zeroBall := by
    refine ⟨fun _ => zeroBall, fun _ => ⟨0, fun x hx => by rw [zero x hx, abs_zero], ?_⟩, zeroBall, sum k,
      0, fun x hx => (zero x hx).le, ?_⟩
    · simpa using zero_contains
    · simpa using zero_contains
  have comb : ∀ n : Fin k, zeroBall ∈ combination (fun _ _ => zeroBall) (fun _ => zeroBall) n :=
    fun n => ⟨fun _ => zeroBall, fun _ => op _ (mul_zero 0), sum k⟩
  have mid : ((0 : ℚ), (0 : ℚ)) ∈ _midpoint_and_error (fun a => _decimal_up M (.inl a)) zeroBall := by
    refine ⟨0, trivial, zeroBall, fun x hx => ?_, 0, dz, rfl⟩
    rw [zero x hx, Rat.cast_zero, sub_zero, abs_zero]; exact zero_contains
  refine ⟨⟨fun _ => 0, fun _ => 0, fun _ _ => 0, fun _ => 0, fun _ => (0, 0), fun _ _ => (0, 0), 0, 0, fun _ => 1⟩,
    (), by simp [Prog.mem_require], fun _ => 0, fun _ => dd, fun _ => 0, fun _ => ⟨zeroBall, root, dz⟩,
    fun _ _ => 0, fun _ _ => ⟨zeroBall, fun x hx => by rw [zero x hx, abs_zero]; exact zero_contains, dz⟩,
    fun _ => 0, fun _ => ⟨fun _ => zeroBall, fun _ => op _ (sub_zero 0), zeroBall, root, dz⟩,
    fun _ => (0, 0), fun n => ⟨zeroBall, comb n, zeroBall, op _ (sub_zero 0), mid⟩,
    fun _ _ => (0, 0), fun n _ => ⟨zeroBall, comb n, zeroBall, op _ (sub_zero 0), mid⟩, 0, dz, rfl⟩

end adjoint.adjoint_stage

#print axioms adjoint.adjoint_stage._midpoint_and_error.contract
#print axioms adjoint.adjoint_stage._decimal_up.contract
#print axioms adjoint.adjoint_stage.merge.contract
