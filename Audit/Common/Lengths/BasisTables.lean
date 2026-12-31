import Audit.Common.Lengths.BasisFunctions
import Audit.Common.Lengths.BasisRadii

/-!
# The tables of the basis functions with their radii

Page: `Common/Lengths.md`, section 4, "The tables with their radii". Theorem: `Common.Lengths.basis_tables`.

The exact entries are those of `basis_table_on_cell`, `orbit/tables.py:163-180`. On a cell in `x` they are the
derivatives of order 0 to 3 of `x^e0 (1 - x²)^e1 φ`. On a cell in `t` they are `f = t^e0 (1 - t)^e1 φ`, `D f`, `D² f`,
`D³ f` with `D = t(1-t) d/dt`, and three combinations `(f + D f)/2`, `(D f + D² f)/2`, `f + D f/2`.
The stored balls are made by `arb_to_ball`, and `eta` by `CellGrid.table`.

The numbers that differ from the page (all cruder): `X = 2.32·10^7` for `1.16·10^7`, the factor `9.3·10^5` for each
`D` (page: `4.63·10^5`), `T_x = 2.5·10^6` for `2.4·10^6`, `T_t = 1200` for `1100`. The bound 300 is that of the page.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd1b Common Polynomial Set Finset
open orbit.cell_grid bounds.arb_tables arith.kernels.balls
open Common.Lengths.Basis

namespace Common.Lengths

/-! ### The exact entries -/

/-- The function `g` of the local variable on the cell `[l, r]`: `g ((x - l)/half - 1)`, as `hermite_values`. -/
noncomputable def onCell (l r : ℝ) (g : ℝ[X]) : ℝ[X] :=
  g.comp (C ((r - l) / 2)⁻¹ * X + C (-(l * ((r - l) / 2)⁻¹) - 1))

/-- A table of a cell in `x`: derivative, function, node. -/
noncomputable def xTable (l r : ℝ) (φ : ℕ → ℝ[X]) (e0 e1 : ℕ) {n N : ℕ} (x : Fin N → ℝ) :
    Fin 4 × Fin n × Fin N → ℝ :=
  fun e => (derivative^[e.1.val] (X ^ e0 * (1 - X ^ 2) ^ e1 * onCell l r (φ e.2.1.val))).eval (x e.2.2)

/-- `D = t (1 - t) d/dt`. -/
noncomputable def Dt (g : ℝ[X]) : ℝ[X] := X * (1 - X) * derivative g

/-- The seven rows of `_radial_rows` for `f`. -/
noncomputable def tRows (f : ℝ[X]) : Fin 7 → ℝ[X] :=
  ![f, Dt f, Dt (Dt f), Dt (Dt (Dt f)), C (1 / 2) * f + C (1 / 2) * Dt f,
    C (1 / 2) * Dt f + C (1 / 2) * Dt (Dt f), f + C (1 / 2) * Dt f]

/-- The highest power of `D` in each row. -/
def rowOrder : Fin 7 → ℕ := ![0, 1, 2, 3, 1, 2, 1]

/-- A table of a cell in `t`: row, function, node. -/
noncomputable def tTable (l r : ℝ) (φ : ℕ → ℝ[X]) (e0 e1 : ℕ) {n N : ℕ} (t : Fin N → ℝ) :
    Fin 7 × Fin n × Fin N → ℝ :=
  fun e => (tRows (X ^ e0 * (1 - X) ^ e1 * onCell l r (φ e.2.1.val)) e.1).eval (t e.2.2)

/-! ### The functions on a cell -/

private lemma onCell_eval (l r : ℝ) (g : ℝ[X]) (k : ℕ) (x : ℝ) :
    (derivative^[k] (onCell l r g)).eval x =
      ((r - l) / 2)⁻¹ ^ k * (derivative^[k] g).eval ((x - l) * ((r - l) / 2)⁻¹ - 1) := by
  rw [onCell, iterate_derivative_affine, eval_mul, eval_C, eval_comp, eval_add, eval_mul, eval_C, eval_X, eval_C]
  congr 2
  ring

private lemma local_mem {l r x : ℝ} (lr : l < r) (hx : x ∈ Icc l r) :
    (x - l) * ((r - l) / 2)⁻¹ - 1 ∈ Icc (-1 : ℝ) 1 := by
  have H : 0 < (r - l) / 2 := by linarith
  have h0 : 0 ≤ (x - l) * ((r - l) / 2)⁻¹ := mul_nonneg (by linarith [hx.1]) (inv_nonneg.2 H.le)
  have h2 : (x - l) * ((r - l) / 2)⁻¹ ≤ 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ H]; linarith [hx.2]
  exact ⟨by linarith, by linarith⟩

/-- On the cell `[l, r]` a derivative of order `k` costs `half^-k` times the factor of the local variable. -/
theorem onCell_bounds {l r : ℝ} {n : ℕ} {φ : ℕ → ℝ[X]} (space : SpaceFunctions ((r - l) / 2) n φ) (lr : l < r)
    {x : ℝ} (hx : x ∈ Icc l r) (k : ℕ) :
    ∑ j ∈ range n, |(derivative^[k] (onCell l r (φ j))).eval x| ≤ ((r - l) / 2)⁻¹ ^ k * (300 * cheb 48 k) ∧
      ∀ j < n, |(derivative^[k] (onCell l r (φ j))).eval x| ≤ ((r - l) / 2)⁻¹ ^ k * (35 * cheb 48 k) := by
  have H : 0 < (r - l) / 2 := by linarith
  have d := space_derivatives H.le space k (local_mem lr hx)
  have e : ∀ j, |(derivative^[k] (onCell l r (φ j))).eval x| =
      ((r - l) / 2)⁻¹ ^ k * |(derivative^[k] (φ j)).eval ((x - l) * ((r - l) / 2)⁻¹ - 1)| := fun j => by
    rw [onCell_eval, abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.2 H.le) _)]
  constructor
  · rw [sum_congr rfl fun j _ => e j, ← mul_sum]
    exact mul_le_mul_of_nonneg_left d.1 (pow_nonneg (inv_nonneg.2 H.le) _)
  · intro j hj
    rw [e]
    exact mul_le_mul_of_nonneg_left (d.2 j hj) (pow_nonneg (inv_nonneg.2 H.le) _)

/-! ### The tables in `x` -/

/-- The bound for the derivative of order `o` of `x^e0 (1 - x²)^e1 φ`, per unit of the sum of the `|φ|`. -/
private noncomputable def nu (o : ℕ) : ℝ :=
  ∑ i ∈ range (o + 1), (o.choose i : ℝ) * cheb 6 (o - i) * (5000 ^ i * cheb 48 i)

private lemma nu_le (o : Fin 4) : nu o.val ≤ 23200000 ^ o.val ∧ nu o.val ≤ 82 * 10 ^ 19 ∧ 0 ≤ nu o.val := by
  obtain ⟨a0, a1, a2, a3⟩ := cheb6
  obtain ⟨b0, b1, b2, b3⟩ := cheb48
  have c : Nat.choose 2 1 = 2 ∧ Nat.choose 3 1 = 3 ∧ Nat.choose 3 2 = 3 := by decide
  obtain ⟨o, ho⟩ := o
  change nu o ≤ 23200000 ^ o ∧ nu o ≤ 82 * 10 ^ 19 ∧ 0 ≤ nu o
  interval_cases o <;>
    simp only [nu, sum_range_succ, sum_range_zero, Nat.choose_zero_right, Nat.choose_self, c.1, c.2.1, c.2.2,
      Nat.sub_zero, Nat.sub_self, Nat.reduceSub, Nat.reduceAdd, a0, a1, a2, a3, b0, b1, b2, b3] <;>
    norm_num

private lemma x_exact {l r : ℝ} {n : ℕ} {φ : ℕ → ℝ[X]} (space : SpaceFunctions ((r - l) / 2) n φ) (l0 : 0 ≤ l)
    (lr : l < r) (r1 : r ≤ 1) (wide : 2 / 10 ^ 4 ≤ (r - l) / 2) {e0 e1 : ℕ} (h0 : e0 ≤ 2) (h1 : e1 ≤ 2)
    {x : ℝ} (hx : x ∈ Icc l r) (o : ℕ) :
    ∑ j ∈ range n, |(derivative^[o] (X ^ e0 * (1 - X ^ 2) ^ e1 * onCell l r (φ j))).eval x| ≤ 300 * nu o ∧
      ∀ j < n, |(derivative^[o] (X ^ e0 * (1 - X ^ 2) ^ e1 * onCell l r (φ j))).eval x| ≤ 35 * nu o := by
  set g : ℝ[X] := X ^ e0 * (1 - X ^ 2) ^ e1 with hg
  have x11 : x ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], hx.2.trans r1⟩
  have deg : g.natDegree ≤ 6 := by
    have a : (X ^ e0 : ℝ[X]).natDegree ≤ 2 := (natDegree_X_pow_le _).trans h0
    have q : (1 - X ^ 2 : ℝ[X]).natDegree ≤ 2 :=
      (natDegree_sub_le _ _).trans (by rw [natDegree_one, natDegree_X_pow]; exact max_le (by omega) le_rfl)
    have b : ((1 - X ^ 2 : ℝ[X]) ^ e1).natDegree ≤ 4 :=
      natDegree_pow_le.trans ((Nat.mul_le_mul h1 q).trans (by norm_num))
    exact natDegree_mul_le.trans (by omega)
  have bd : ∀ y ∈ Icc (-1 : ℝ) 1, |g.eval y| ≤ 1 := by
    intro y hy
    have a : |y| ≤ 1 := abs_le.2 hy
    have b : |1 - y ^ 2| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg y, hy.1, hy.2]
    rw [hg, eval_mul, eval_pow, eval_pow, eval_sub, eval_one, eval_pow, eval_X, abs_mul, abs_pow, abs_pow]
    exact mul_le_one₀ (pow_le_one₀ (abs_nonneg _) a) (pow_nonneg (abs_nonneg _) _)
      (pow_le_one₀ (abs_nonneg _) b)
  have gb : ∀ k, |(derivative^[k] g).eval x| ≤ cheb 6 k := fun k => by
    have := derivative_bound (k := k) deg bd x11
    rwa [one_mul] at this
  have c6 : ∀ k, 0 ≤ cheb 6 k := fun k => (abs_nonneg _).trans (gb k)
  have H : 0 < (r - l) / 2 := by linarith
  have inv : ((r - l) / 2)⁻¹ ≤ 5000 := (inv_anti₀ (by norm_num) wide).trans_eq (by norm_num)
  have step : ∀ j, |(derivative^[o] (g * onCell l r (φ j))).eval x| ≤
      ∑ i ∈ range (o + 1), (o.choose i : ℝ) * cheb 6 (o - i) *
        |(derivative^[i] (onCell l r (φ j))).eval x| := by
    intro j
    rw [iterate_derivative_mul, eval_finsetSum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [eval_smul, eval_mul, nsmul_eq_mul, abs_mul, abs_mul, Nat.abs_cast, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (gb _) (Nat.cast_nonneg _)) (abs_nonneg _)
  have pow : ∀ (i : ℕ) (B : ℝ), 0 ≤ B → 0 ≤ cheb 48 i →
      ((r - l) / 2)⁻¹ ^ i * (B * cheb 48 i) ≤ B * (5000 ^ i * cheb 48 i) := by
    intro i B B0 c0
    rw [mul_left_comm B]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.2 H.le) inv i) (mul_nonneg B0 c0)
  have c48 : ∀ i, 0 ≤ cheb 48 i := fun i => by
    have h1 : ∀ y ∈ Icc (-1 : ℝ) 1, |(1 : ℝ[X]).eval y| ≤ 1 := fun y _ => by rw [eval_one, abs_one]
    have := derivative_bound (n := 48) (k := i) (P := 1) (by rw [natDegree_one]; norm_num) h1
      (show (0 : ℝ) ∈ Icc (-1 : ℝ) 1 from ⟨by norm_num, by norm_num⟩)
    rw [one_mul] at this
    exact (abs_nonneg _).trans this
  constructor
  · refine (sum_le_sum fun j _ => step j).trans ?_
    rw [sum_comm, nu, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_sum, mul_left_comm (300 : ℝ)]
    exact mul_le_mul_of_nonneg_left (((onCell_bounds space lr hx i).1).trans (pow i 300 (by norm_num) (c48 i)))
      (mul_nonneg (Nat.cast_nonneg _) (c6 _))
  · intro j hj
    refine (step j).trans ?_
    rw [nu, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_left_comm (35 : ℝ)]
    exact mul_le_mul_of_nonneg_left (((onCell_bounds space lr hx i).2 j hj).trans (pow i 35 (by norm_num) (c48 i)))
      (mul_nonneg (Nat.cast_nonneg _) (c6 _))

private theorem x_tables (M : ArithModel) {l r : ℝ} {n : ℕ} {φ : ℕ → ℝ[X]}
    (space : SpaceFunctions ((r - l) / 2) n φ) (l0 : 0 ≤ l) (lr : l < r) (r1 : r ≤ 1)
    (wide : 2 / 10 ^ 4 ≤ (r - l) / 2) {e0 e1 : ℕ} (h0 : e0 ≤ 2) (h1 : e1 ≤ 2) {N : ℕ} (x : Fin N → ℝ)
    (node : ∀ i, x i ∈ Icc l r) (q : Fin 4 × Fin n × Fin N → RealBall)
    (st : StoredTable M (xTable l r φ e0 e1 x) q) {m : ℕ} (orders : Fin m → Fin 4) (B : BandTable m n N)
    (out : B ∈ CellGrid.table M (fun o j i => (q (orders o, j, i)).hi) (fun o j i => (q (orders o, j, i)).lo)
      (fun o j i => (q (orders o, j, i)).rad)) (fin : B.eta.IsFin) :
    0 ≤ B.eta.val ∧ ∀ o i, ∑ j, (|(B.hi o j i).val| + |(B.lo o j i).val| + B.eta.val) ≤
      2500000 * 23200000 ^ (orders o).val := by
  rw [CellGrid.table_def] at out
  obtain ⟨eta, heta, rfl⟩ := out
  have n49 : n ≤ 49 := (space_bounds (by linarith) space).1
  have big : ∀ e, |xTable (n := n) l r φ e0 e1 x e| ≤ 35 * (82 * 10 ^ 19) := fun e =>
    ((x_exact space l0 lr r1 wide h0 h1 (node e.2.2) e.1.val).2 e.2.1.val e.2.1.isLt).trans
      (mul_le_mul_of_nonneg_left (nu_le e.1).2.1 (by norm_num))
  have s := stored_sizes M _ q st
    (fun e : Fin m × Fin n × Fin N => (orders e.1, e.2.1, e.2.2)) _ big heta fin
  refine ⟨s.1, fun o i => ?_⟩
  set k := orders o with hk
  have R : (2 + 1 / 10 ^ 5 : ℝ) * (1001 / 1000 * 2 ^ (-60 : ℤ) * (35 * (82 * 10 ^ 19))) + 1 / 10 ^ 28 ≤ 49900 := by
    norm_num
  have one : ∀ j : Fin n, |(q (k, j, i)).hi.val| + |(q (k, j, i)).lo.val| + eta.val ≤
      (1 + 1 / 10 ^ 5) * |xTable (n := n) l r φ e0 e1 x (k, j, i)| + 49900 := fun j => by
    have := s.2 (o, j, i)
    dsimp only at this
    rw [← hk] at this
    linarith
  have T : ∑ j : Fin n, |xTable (n := n) l r φ e0 e1 x (k, j, i)| ≤ 300 * nu k.val := by
    change ∑ j : Fin n, |(derivative^[k.val] (X ^ e0 * (1 - X ^ 2) ^ e1 * onCell l r (φ j.val))).eval (x i)| ≤ _
    rw [Fin.sum_univ_eq_sum_range
      (fun j => |(derivative^[k.val] (X ^ e0 * (1 - X ^ 2) ^ e1 * onCell l r (φ j))).eval (x i)|)]
    exact (x_exact space l0 lr r1 wide h0 h1 (node i) k.val).1
  refine (sum_le_sum fun j _ => one j).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have nR : (n : ℝ) ≤ 49 := by exact_mod_cast n49
  have nu0 := (nu_le k).2.2
  have p1 : (1 : ℝ) ≤ 23200000 ^ k.val := one_le_pow₀ (by norm_num)
  have nuk := (nu_le k).1
  have a := mul_le_mul_of_nonneg_left (T.trans (mul_le_mul_of_nonneg_left nuk (by norm_num)))
    (show (0 : ℝ) ≤ 1 + 1 / 10 ^ 5 by norm_num)
  linarith [mul_le_mul_of_nonneg_right nR (show (0 : ℝ) ≤ 49900 by norm_num)]

/-! ### The tables in `t` -/

/-- `D (t^e0 (1-t)^e1 g) = t^e0 (1-t)^e1 (E g)`. -/
private noncomputable def Lp (e0 e1 : ℕ) : ℝ[X] := C (e0 : ℝ) * (1 - X) - C (e1 : ℝ) * X

private noncomputable def Ev (e0 e1 : ℕ) (g : ℝ[X]) : ℝ[X] := Dt g + Lp e0 e1 * g

private lemma Dt_weight (e0 e1 : ℕ) (g : ℝ[X]) :
    Dt (X ^ e0 * (1 - X) ^ e1 * g) = X ^ e0 * (1 - X) ^ e1 * Ev e0 e1 g := by
  have a : X * derivative (X ^ e0 : ℝ[X]) = C (e0 : ℝ) * X ^ e0 := by
    cases e0 with
    | zero => simp
    | succ k => rw [derivative_X_pow_succ]; push_cast; ring
  have b : (1 - X) * derivative ((1 - X) ^ e1 : ℝ[X]) = -(C (e1 : ℝ) * (1 - X) ^ e1) := by
    cases e1 with
    | zero => simp
    | succ k =>
      rw [derivative_pow_succ, derivative_sub, derivative_one, derivative_X]
      push_cast; ring
  unfold Dt Ev Lp Dt
  rw [derivative_mul, derivative_mul]
  linear_combination ((1 - X) ^ (e1 + 1) * g : ℝ[X]) * a + (X ^ (e0 + 1) * g : ℝ[X]) * b

private noncomputable def eRows (e0 e1 : ℕ) (g : ℝ[X]) : Fin 7 → ℝ[X] :=
  ![g, Ev e0 e1 g, Ev e0 e1 (Ev e0 e1 g), Ev e0 e1 (Ev e0 e1 (Ev e0 e1 g)),
    C (1 / 2) * g + C (1 / 2) * Ev e0 e1 g,
    C (1 / 2) * Ev e0 e1 g + C (1 / 2) * Ev e0 e1 (Ev e0 e1 g), g + C (1 / 2) * Ev e0 e1 g]

private lemma tRows_weight (e0 e1 : ℕ) (g : ℝ[X]) (row : Fin 7) :
    tRows (X ^ e0 * (1 - X) ^ e1 * g) row = X ^ e0 * (1 - X) ^ e1 * eRows e0 e1 g row := by
  fin_cases row <;> simp [tRows, eRows, Dt_weight] <;> ring

private lemma abs_coeff {a x c : ℝ} (h : |a| ≤ c) : |a * x| ≤ c * |x| := by
  rw [abs_mul]; exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

/-- The largest coefficient of `|g|`, `|ts g'|`, `|ts² g''|`, `|ts³ g'''|` in each row. -/
private noncomputable def alpha : Fin 7 → ℝ × ℝ × ℝ × ℝ :=
  ![(1, 0, 0, 0), (4, 1, 0, 0), (18, 9, 1, 0), (90, 67, 15, 1), (5 / 2, 1 / 2, 0, 0), (11, 5, 1 / 2, 0),
    (3, 1 / 2, 0, 0)]

private lemma row_pointwise {e0 e1 : ℕ} (h0 : e0 ≤ 4) (h1 : e1 ≤ 4) (g : ℝ[X]) {t : ℝ} (t0 : 0 ≤ t)
    (t1 : t ≤ 1) (row : Fin 7) :
    |(eRows e0 e1 g row).eval t| ≤ (alpha row).1 * |g.eval t| +
      (alpha row).2.1 * |t * (1 - t) * (derivative g).eval t| +
      (alpha row).2.2.1 * |(t * (1 - t)) ^ 2 * (derivative (derivative g)).eval t| +
      (alpha row).2.2.2 * |(t * (1 - t)) ^ 3 * (derivative (derivative (derivative g))).eval t| := by
  set p0 := g.eval t with hp0
  set q1 := t * (1 - t) * (derivative g).eval t with hq1
  set q2 := (t * (1 - t)) ^ 2 * (derivative (derivative g)).eval t with hq2
  set q3 := (t * (1 - t)) ^ 3 * (derivative (derivative (derivative g))).eval t with hq3
  set L : ℝ := e0 * (1 - t) - e1 * t with hL
  set Mm : ℝ := -((e0 : ℝ) + e1) * (t * (1 - t)) with hMm
  set dM : ℝ := -((e0 : ℝ) + e1) * (t * (1 - t)) * (1 - 2 * t) with hdM
  have E1 : (Ev e0 e1 g).eval t = q1 + L * p0 := by
    simp only [Ev, Dt, Lp, eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_one, hq1, hp0, hL]
  have E2 : (Ev e0 e1 (Ev e0 e1 g)).eval t = q2 + (1 - 2 * t + 2 * L) * q1 + (Mm + L ^ 2) * p0 := by
    simp only [Ev, Dt, Lp, derivative_add, derivative_mul, derivative_sub, derivative_C, derivative_X,
      derivative_one, eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_one, eval_zero, hq1, hq2, hp0, hL, hMm]
    ring
  have E3 : (Ev e0 e1 (Ev e0 e1 (Ev e0 e1 g))).eval t = q3 + (3 * (1 - 2 * t) + 3 * L) * q2 +
      ((1 - 2 * t) ^ 2 - 2 * (t * (1 - t)) + 3 * L * (1 - 2 * t) + 3 * (Mm + L ^ 2)) * q1 +
      (dM + 3 * L * Mm + L ^ 3) * p0 := by
    simp only [Ev, Dt, Lp, derivative_add, derivative_mul, derivative_sub, derivative_C, derivative_X,
      derivative_one, derivative_zero, eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_one, eval_zero, hq1, hq2,
      hq3, hp0, hL, hMm, hdM]
    ring
  have e00 : (0 : ℝ) ≤ e0 := Nat.cast_nonneg _
  have e10 : (0 : ℝ) ≤ e1 := Nat.cast_nonneg _
  have e04 : (e0 : ℝ) ≤ 4 := by exact_mod_cast h0
  have e14 : (e1 : ℝ) ≤ 4 := by exact_mod_cast h1
  have s0 : 0 ≤ 1 - t := by linarith
  have ts0 : 0 ≤ t * (1 - t) := mul_nonneg t0 s0
  have ts4 : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
  have d1 : |1 - 2 * t| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have L4 : |L| ≤ 4 := by
    have a : (e0 : ℝ) * (1 - t) ≤ 4 := (mul_le_mul e04 (show 1 - t ≤ 1 by linarith) s0 (by norm_num)).trans (by norm_num)
    have b : (e1 : ℝ) * t ≤ 4 := (mul_le_mul e14 t1 t0 (by norm_num)).trans (by norm_num)
    have a0 := mul_nonneg e00 s0
    have b0 := mul_nonneg e10 t0
    rw [hL, abs_le]
    exact ⟨by linarith, by linarith⟩
  have M2 : |Mm| ≤ 2 := by
    rw [hMm, neg_mul, abs_neg, abs_of_nonneg (mul_nonneg (add_nonneg e00 e10) ts0)]
    exact (mul_le_mul (by linarith : (e0 : ℝ) + e1 ≤ 8) ts4 ts0 (by norm_num)).trans (by norm_num)
  have dM2 : |dM| ≤ 2 := by
    have e : dM = Mm * (1 - 2 * t) := by rw [hdM, hMm]
    rw [e, abs_mul]
    exact (mul_le_mul M2 d1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have L2 : L ^ 2 ≤ 16 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) L4 2).trans (by norm_num)
  have ML : |Mm + L ^ 2| ≤ 18 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (sq_nonneg L)]
    linarith
  have c21 : |1 - 2 * t + 2 * L| ≤ 9 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_two]; linarith
  have c32 : |3 * (1 - 2 * t) + 3 * L| ≤ 15 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]; linarith
  have c31 : |(1 - 2 * t) ^ 2 - 2 * (t * (1 - t)) + 3 * L * (1 - 2 * t) + 3 * (Mm + L ^ 2)| ≤ 67 := by
    have a : |(1 - 2 * t) ^ 2 - 2 * (t * (1 - t))| ≤ 1 := by
      have sq1 : (1 - 2 * t) ^ 2 ≤ 1 := by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) d1
      rw [abs_le]
      exact ⟨by linarith [sq_nonneg (1 - 2 * t)], by linarith⟩
    have b : |3 * L * (1 - 2 * t)| ≤ 12 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left L4 (by norm_num)) d1 (abs_nonneg _) (by norm_num)).trans
        (by norm_num)
    have c : |3 * (Mm + L ^ 2)| ≤ 54 := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]; linarith
    exact (abs_add_le _ _).trans (by
      have := abs_add_le ((1 - 2 * t) ^ 2 - 2 * (t * (1 - t))) (3 * L * (1 - 2 * t))
      linarith)
  have c30 : |dM + 3 * L * Mm + L ^ 3| ≤ 90 := by
    have b : |3 * L * Mm| ≤ 24 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left L4 (by norm_num)) M2 (abs_nonneg _) (by norm_num)).trans
        (by norm_num)
    have c : |L ^ 3| ≤ 64 := by
      rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) L4 3).trans (by norm_num)
    exact (abs_add_le _ _).trans (by
      have := abs_add_le dM (3 * L * Mm)
      linarith)
  have b1 : |(Ev e0 e1 g).eval t| ≤ 4 * |p0| + |q1| := by
    rw [E1]
    exact (abs_add_le _ _).trans (by linarith [abs_coeff (x := p0) L4])
  have b2 : |(Ev e0 e1 (Ev e0 e1 g)).eval t| ≤ 18 * |p0| + 9 * |q1| + |q2| := by
    rw [E2]
    refine (abs_add_three _ _ _).trans ?_
    linarith [abs_coeff (x := q1) c21, abs_coeff (x := p0) ML]
  have b3 : |(Ev e0 e1 (Ev e0 e1 (Ev e0 e1 g))).eval t| ≤ 90 * |p0| + 67 * |q1| + 15 * |q2| + |q3| := by
    rw [E3]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add (abs_add_three _ _ _) le_rfl).trans ?_
    linarith [abs_coeff (x := q2) c32, abs_coeff (x := q1) c31, abs_coeff (x := p0) c30]
  have half : ∀ a b : ℝ, |1 / 2 * a + 1 / 2 * b| ≤ 1 / 2 * |a| + 1 / 2 * |b| := fun a b =>
    (abs_add_le _ _).trans_eq (by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)])
  have a0 := abs_nonneg p0
  have a1 := abs_nonneg q1
  have a2 := abs_nonneg q2
  fin_cases row <;>
    simp only [eRows, alpha, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, eval_add, eval_mul, eval_C, zero_mul, add_zero, one_mul]
  · exact le_rfl
  · exact b1
  · exact b2
  · exact b3
  · rw [← hp0]
    exact (half _ _).trans (by linarith)
  · exact (half _ _).trans (by linarith)
  · rw [← hp0]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith

/-- The bound of each row, per unit of the sum of the `|φ|`. -/
private noncomputable def rho (row : Fin 7) : ℝ :=
  (alpha row).1 + (alpha row).2.1 * (200 * cheb 48 1) + (alpha row).2.2.1 * (200 ^ 2 * cheb 48 2) +
    (alpha row).2.2.2 * (200 ^ 3 * cheb 48 3)

private lemma rho_le (row : Fin 7) :
    rho row ≤ 930000 ^ rowOrder row ∧ rho row ≤ 53 * 10 ^ 15 ∧ 0 ≤ rho row := by
  obtain ⟨-, b1, b2, b3⟩ := cheb48
  unfold rho
  rw [b1, b2, b3]
  fin_cases row <;>
    simp only [alpha, rowOrder, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;>
    norm_num

private lemma alpha_nonneg (row : Fin 7) :
    0 ≤ (alpha row).1 ∧ 0 ≤ (alpha row).2.1 ∧ 0 ≤ (alpha row).2.2.1 ∧ 0 ≤ (alpha row).2.2.2 := by
  fin_cases row <;>
    simp only [alpha, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;>
    norm_num

private lemma t_exact {l r : ℝ} {n : ℕ} {φ : ℕ → ℝ[X]} (space : SpaceFunctions ((r - l) / 2) n φ) (l0 : 0 ≤ l)
    (lr : l < r) (r1 : r ≤ 1) (near : min (r * (1 - l)) (1 / 4) ≤ 200 * ((r - l) / 2)) {e0 e1 : ℕ} (h0 : e0 ≤ 4)
    (h1 : e1 ≤ 4) {t : ℝ} (ht : t ∈ Icc l r) (row : Fin 7) :
    ∑ j ∈ range n, |(tRows (X ^ e0 * (1 - X) ^ e1 * onCell l r (φ j)) row).eval t| ≤
        (1 - t) ^ e1 * (300 * rho row) ∧
      ∀ j < n, |(tRows (X ^ e0 * (1 - X) ^ e1 * onCell l r (φ j)) row).eval t| ≤
        (1 - t) ^ e1 * (35 * rho row) := by
  have t0 : 0 ≤ t := l0.trans ht.1
  have t1 : t ≤ 1 := ht.2.trans r1
  have s0 : 0 ≤ 1 - t := by linarith
  have H : 0 < (r - l) / 2 := by linarith
  set H' := (r - l) / 2 with hH
  have ts0 : 0 ≤ t * (1 - t) := mul_nonneg t0 s0
  have ts : t * (1 - t) ≤ 200 * H' := by
    refine le_trans (le_min ?_ ?_) near
    · exact mul_le_mul ht.2 (by linarith [ht.1]) s0 (by linarith)
    · nlinarith [sq_nonneg (t - 1 / 2)]
  have ratio : t * (1 - t) * H'⁻¹ ≤ 200 := by
    rw [← div_eq_mul_inv, div_le_iff₀ H]; exact ts
  have weight : ∀ j, |(tRows (X ^ e0 * (1 - X) ^ e1 * onCell l r (φ j)) row).eval t| ≤
      (1 - t) ^ e1 * |(eRows e0 e1 (onCell l r (φ j)) row).eval t| := by
    intro j
    rw [tRows_weight, eval_mul, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [eval_mul, eval_pow, eval_pow, eval_sub, eval_one, eval_X,
      abs_of_nonneg (mul_nonneg (pow_nonneg t0 _) (pow_nonneg s0 _))]
    exact mul_le_of_le_one_left (pow_nonneg s0 _) (pow_le_one₀ t0 t1)
  have c48 : 0 ≤ cheb 48 1 ∧ 0 ≤ cheb 48 2 ∧ 0 ≤ cheb 48 3 := by
    obtain ⟨-, b1, b2, b3⟩ := cheb48
    rw [b1, b2, b3]; norm_num
  -- one derivative of order `k` with its factor `(t (1-t))^k`
  have scaled : ∀ (k : ℕ) (j : ℕ), |(t * (1 - t)) ^ k * (derivative^[k] (onCell l r (φ j))).eval t| =
      (t * (1 - t)) ^ k * |(derivative^[k] (onCell l r (φ j))).eval t| := fun k j => by
    rw [abs_mul, abs_of_nonneg (pow_nonneg ts0 _)]
  have cost : ∀ (k : ℕ) (B : ℝ), 0 ≤ B → 0 ≤ cheb 48 k →
      (t * (1 - t)) ^ k * (H'⁻¹ ^ k * (B * cheb 48 k)) ≤ B * (200 ^ k * cheb 48 k) := by
    intro k B B0 c0
    rw [← mul_assoc, ← mul_pow, mul_left_comm B]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg ts0 (inv_nonneg.2 H.le)) ratio k)
      (mul_nonneg B0 c0)
  have sum_k : ∀ k, 0 ≤ cheb 48 k →
      ∑ j ∈ range n, |(t * (1 - t)) ^ k * (derivative^[k] (onCell l r (φ j))).eval t| ≤
        300 * (200 ^ k * cheb 48 k) := by
    intro k c0
    rw [sum_congr rfl fun j _ => scaled k j, ← mul_sum]
    exact (mul_le_mul_of_nonneg_left (onCell_bounds space lr ht k).1 (pow_nonneg ts0 _)).trans
      (cost k 300 (by norm_num) c0)
  have one_k : ∀ k, 0 ≤ cheb 48 k → ∀ j < n,
      |(t * (1 - t)) ^ k * (derivative^[k] (onCell l r (φ j))).eval t| ≤ 35 * (200 ^ k * cheb 48 k) := by
    intro k c0 j hj
    rw [scaled]
    exact (mul_le_mul_of_nonneg_left ((onCell_bounds space lr ht k).2 j hj) (pow_nonneg ts0 _)).trans
      (cost k 35 (by norm_num) c0)
  have val0 : ∑ j ∈ range n, |(onCell l r (φ j)).eval t| ≤ 300 ∧ ∀ j < n, |(onCell l r (φ j)).eval t| ≤ 35 := by
    have b := onCell_bounds space lr ht 0
    simp only [Function.iterate_zero_apply, pow_zero, one_mul, cheb48.1, mul_one] at b
    exact b
  obtain ⟨z0, z1, z2, z3⟩ := alpha_nonneg row
  have point := fun j => row_pointwise h0 h1 (onCell l r (φ j)) t0 t1 row
  constructor
  · refine (sum_le_sum fun j _ => weight j).trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ((sum_le_sum fun j _ => point j).trans ?_) (pow_nonneg s0 _)
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum]
    have k1 := sum_k 1 c48.1
    have k2 := sum_k 2 c48.2.1
    have k3 := sum_k 3 c48.2.2
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, pow_one] at k1 k2 k3
    refine (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left val0.1 z0)
      (mul_le_mul_of_nonneg_left k1 z1)) (mul_le_mul_of_nonneg_left k2 z2))
      (mul_le_mul_of_nonneg_left k3 z3)).trans (le_of_eq ?_)
    unfold rho; ring
  · intro j hj
    refine (weight j).trans (mul_le_mul_of_nonneg_left ((point j).trans ?_) (pow_nonneg s0 _))
    have k1 := one_k 1 c48.1 j hj
    have k2 := one_k 2 c48.2.1 j hj
    have k3 := one_k 3 c48.2.2 j hj
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, pow_one] at k1 k2 k3
    refine (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (val0.2 j hj) z0)
      (mul_le_mul_of_nonneg_left k1 z1)) (mul_le_mul_of_nonneg_left k2 z2))
      (mul_le_mul_of_nonneg_left k3 z3)).trans (le_of_eq ?_)
    unfold rho; ring

private theorem t_tables (M : ArithModel) {l r : ℝ} {n : ℕ} {φ : ℕ → ℝ[X]}
    (space : SpaceFunctions ((r - l) / 2) n φ) (l0 : 0 ≤ l) (lr : l < r) (r1 : r ≤ 1)
    (near : min (r * (1 - l)) (1 / 4) ≤ 200 * ((r - l) / 2)) {a b : ℝ} (la : l ≤ a) (br : b ≤ r)
    (last : b ≤ 1 - 1 / 10 ^ 5) (steps : 1 - a ≤ 151 / 100 * (1 - b)) {e0 e1 : ℕ} (h0 : e0 ≤ 4) (h1 : e1 ≤ 4)
    {N : ℕ} (t : Fin N → ℝ) (node : ∀ i, t i ∈ Icc a b) (q : Fin 7 × Fin n × Fin N → RealBall)
    (st : StoredTable M (tTable l r φ e0 e1 t) q) {m : ℕ} (orders : Fin m → Fin 7) (B : BandTable m n N)
    (out : B ∈ CellGrid.table M (fun o j i => (q (orders o, j, i)).hi) (fun o j i => (q (orders o, j, i)).lo)
      (fun o j i => (q (orders o, j, i)).rad)) (fin : B.eta.IsFin) :
    0 ≤ B.eta.val ∧ ∀ o i, ∑ j, (|(B.hi o j i).val| + |(B.lo o j i).val| + B.eta.val) ≤
      1200 * (1 - t i) ^ e1 * 930000 ^ rowOrder (orders o) := by
  rw [CellGrid.table_def] at out
  obtain ⟨eta, heta, rfl⟩ := out
  have n49 : n ≤ 49 := (space_bounds (by linarith) space).1
  have inCell : ∀ i, t i ∈ Icc l r := fun i => ⟨la.trans (node i).1, (node i).2.trans br⟩
  have s5 : ∀ i, 1 / 10 ^ 5 ≤ 1 - t i := fun i => by linarith [(node i).2]
  have change_s : ∀ i i', (1 - t i') ^ e1 ≤ (151 / 100) ^ 4 * (1 - t i) ^ e1 := by
    intro i i'
    have h : 1 - t i' ≤ 151 / 100 * (1 - t i) := by linarith [(node i').1, (node i).2]
    have s' : 0 ≤ 1 - t i' := le_trans (by positivity) (s5 i')
    have s : 0 ≤ 1 - t i := le_trans (by positivity) (s5 i)
    refine (pow_le_pow_left₀ s' h e1).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h1) (pow_nonneg s _)
  have big : ∀ i, ∀ e, |tTable (n := n) l r φ e0 e1 t e| ≤
      (151 / 100) ^ 4 * (1 - t i) ^ e1 * (35 * (53 * 10 ^ 15)) := by
    intro i e
    have h := (t_exact space l0 lr r1 near h0 h1 (inCell e.2.2) e.1).2 e.2.1.val e.2.1.isLt
    refine h.trans (mul_le_mul (change_s i e.2.2) (mul_le_mul_of_nonneg_left (rho_le e.1).2.1 (by norm_num))
      (mul_nonneg (by norm_num) (rho_le e.1).2.2) (mul_nonneg (by positivity)
      (pow_nonneg (le_trans (by positivity) (s5 i)) _)))
  have size := fun i => stored_sizes M _ q st
    (fun e : Fin m × Fin n × Fin N => (orders e.1, e.2.1, e.2.2)) _ (big i) heta fin
  have eta0 : 0 ≤ eta.val := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h
      rw [band_eta_def] at heta
      obtain ⟨c, -, z, hz, -⟩ := heta
      obtain ⟨k, -⟩ := hz.1
      exact (((Fintype.equivFin (Fin m × Fin n × Fin 0)).symm k).2.2).elim0
    · exact (size ⟨0, h⟩).1
  refine ⟨eta0, fun o i => ?_⟩
  set k := orders o with hk
  set W := (1 - t i) ^ e1 with hW
  have s0 : 0 ≤ 1 - t i := le_trans (by positivity) (s5 i)
  have W0 : 0 ≤ W := pow_nonneg s0 _
  have Wlo : 1 / 10 ^ 20 ≤ W := by
    have s1 : 1 - t i ≤ 1 := by linarith [(inCell i).1]
    refine le_trans ?_ (pow_le_pow_of_le_one s0 s1 h1)
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by positivity) (s5 i) 4)
  have R : (2 + 1 / 10 ^ 5 : ℝ) *
      (1001 / 1000 * 2 ^ (-60 : ℤ) * ((151 / 100) ^ 4 * W * (35 * (53 * 10 ^ 15)))) ≤ 17 * W := by
    have e : (2 + 1 / 10 ^ 5 : ℝ) *
        (1001 / 1000 * 2 ^ (-60 : ℤ) * ((151 / 100) ^ 4 * W * (35 * (53 * 10 ^ 15)))) =
        (2 + 1 / 10 ^ 5 : ℝ) * (1001 / 1000 * 2 ^ (-60 : ℤ) * ((151 / 100) ^ 4 * (35 * (53 * 10 ^ 15)))) * W := by
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (by norm_num) W0
  have one : ∀ j : Fin n, |(q (k, j, i)).hi.val| + |(q (k, j, i)).lo.val| + eta.val ≤
      (1 + 1 / 10 ^ 5) * |tTable (n := n) l r φ e0 e1 t (k, j, i)| + (17 * W + 1 / 10 ^ 28) := fun j => by
    have := (size i).2 (o, j, i)
    dsimp only at this
    rw [← hk, ← hW] at this
    linarith
  have T : ∑ j : Fin n, |tTable (n := n) l r φ e0 e1 t (k, j, i)| ≤ W * (300 * rho k) := by
    change ∑ j : Fin n, |(tRows (X ^ e0 * (1 - X) ^ e1 * onCell l r (φ j.val)) k).eval (t i)| ≤ _
    rw [Fin.sum_univ_eq_sum_range
      (fun j => |(tRows (X ^ e0 * (1 - X) ^ e1 * onCell l r (φ j)) k).eval (t i)|)]
    exact (t_exact space l0 lr r1 near h0 h1 (inCell i) k).1
  refine (sum_le_sum fun j _ => one j).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have nR : (n : ℝ) ≤ 49 := by exact_mod_cast n49
  have p1 : (1 : ℝ) ≤ 930000 ^ rowOrder k := one_le_pow₀ (by norm_num)
  have rk := (rho_le k).1
  have a := mul_le_mul_of_nonneg_left (T.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left rk (by norm_num)) W0)) (show (0 : ℝ) ≤ 1 + 1 / 10 ^ 5 by norm_num)
  have c := mul_le_mul_of_nonneg_right nR (show (0 : ℝ) ≤ 17 * W + 1 / 10 ^ 28 by positivity)
  have WA := mul_le_mul_of_nonneg_left p1 W0
  rw [mul_one] at WA
  have e : 1200 * W * 930000 ^ rowOrder k = 1200 * (W * 930000 ^ rowOrder k) := by ring
  have e' : (1 + 1 / 10 ^ 5 : ℝ) * (W * (300 * 930000 ^ rowOrder k)) =
      (1 + 1 / 10 ^ 5) * 300 * (W * 930000 ^ rowOrder k) := by ring
  rw [e]
  rw [e'] at a
  linarith

/-! ### The theorem -/

/-- **The basis functions and their tables** (page `Common/Lengths.md`, section 4).

`SpaceFunctions` says what the functions of a cell are (the constant one, or those of a Hermite space that passes the
data checks). The cell of the space is `[l, r]`, inside `[0, 1]`.

1. At most 49 functions. On the cell their moduli add up to at most 300, and one is at most 35. For the derivative
   of order `k` in the local variable these bounds get the factor `cheb 48 k` (1, 4608, 7074816, 6508830720).
2. A table in `x` (data check: half width `≥ 2·10^-4`; powers `≤ 2`): for the orders that are selected, the sum over
   the functions of the sizes of the stored entries and `eta` is at most `T_x X^o`, `T_x = 2.5·10^6`,
   `X = 2.32·10^7`.
3. A table in `t` (data check: `min(r(1-l), 1/4) ≤ 200 half`; powers `≤ 4`) on a cell `[a, b]` of the grid inside
   `[l, r]`, with `b ≤ 1 - 10^-5` and `1 - a ≤ 1.51 (1 - b)` (page, section 2, "The cells of the grid"): the same sum
   is at most `T_t (1-t)^e1 A^d`, `T_t = 1200`, `A = 9.3·10^5`, `d` the power of `D` in the row. -/
theorem basis_tables (M : ArithModel) {l r : ℝ} {n : ℕ} {φ : ℕ → ℝ[X]}
    (space : SpaceFunctions ((r - l) / 2) n φ) (l0 : 0 ≤ l) (lr : l < r) (r1 : r ≤ 1) :
    (n ≤ 49 ∧ ∀ y ∈ Icc (-1 : ℝ) 1,
      ∑ j ∈ range n, |(φ j).eval y| ≤ 300 ∧ (∀ j < n, |(φ j).eval y| ≤ 35) ∧
      ∀ k, ∑ j ∈ range n, |(derivative^[k] (φ j)).eval y| ≤ 300 * cheb 48 k) ∧
    (2 / 10 ^ 4 ≤ (r - l) / 2 → ∀ e0 e1 : ℕ, e0 ≤ 2 → e1 ≤ 2 → ∀ (N : ℕ) (x : Fin N → ℝ), (∀ i, x i ∈ Icc l r) →
      ∀ q : Fin 4 × Fin n × Fin N → RealBall, StoredTable M (xTable l r φ e0 e1 x) q →
      ∀ (m : ℕ) (orders : Fin m → Fin 4) (B : BandTable m n N),
      B ∈ CellGrid.table M (fun o j i => (q (orders o, j, i)).hi) (fun o j i => (q (orders o, j, i)).lo)
        (fun o j i => (q (orders o, j, i)).rad) → B.eta.IsFin →
      0 ≤ B.eta.val ∧ ∀ o i, ∑ j, (|(B.hi o j i).val| + |(B.lo o j i).val| + B.eta.val) ≤
        2500000 * 23200000 ^ (orders o).val) ∧
    (min (r * (1 - l)) (1 / 4) ≤ 200 * ((r - l) / 2) → ∀ a b : ℝ, l ≤ a → b ≤ r → b ≤ 1 - 1 / 10 ^ 5 →
      1 - a ≤ 151 / 100 * (1 - b) → ∀ e0 e1 : ℕ, e0 ≤ 4 → e1 ≤ 4 → ∀ (N : ℕ) (t : Fin N → ℝ),
      (∀ i, t i ∈ Icc a b) →
      ∀ q : Fin 7 × Fin n × Fin N → RealBall, StoredTable M (tTable l r φ e0 e1 t) q →
      ∀ (m : ℕ) (orders : Fin m → Fin 7) (B : BandTable m n N),
      B ∈ CellGrid.table M (fun o j i => (q (orders o, j, i)).hi) (fun o j i => (q (orders o, j, i)).lo)
        (fun o j i => (q (orders o, j, i)).rad) → B.eta.IsFin →
      0 ≤ B.eta.val ∧ ∀ o i, ∑ j, (|(B.hi o j i).val| + |(B.lo o j i).val| + B.eta.val) ≤
        1200 * (1 - t i) ^ e1 * 930000 ^ rowOrder (orders o)) := by
  have half0 : 0 ≤ (r - l) / 2 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have b := space_bounds half0 space
    exact ⟨b.1, fun y hy => ⟨(b.2.2 y hy).1, (b.2.2 y hy).2, fun k => (space_derivatives half0 space k hy).1⟩⟩
  · intro wide e0 e1 h0 h1 N x node q st m orders B out fin
    exact x_tables M space l0 lr r1 wide h0 h1 x node q st orders B out fin
  · intro near a b la br last steps e0 e1 h0 h1 N t node q st m orders B out fin
    exact t_tables M space l0 lr r1 near la br last steps h0 h1 t node q st orders B out fin

/-! ### The assumptions can be met -/

/-- A space, a table of its values, stored balls, and a table on the card with a finite `eta`. -/
example (M : ArithModel) : ∃ (q : Fin 4 × Fin 1 × Fin 1 → RealBall) (B : BandTable 4 1 1),
    StoredTable M (xTable 0 1 (fun _ => 1) 0 0 (fun _ : Fin 1 => (0 : ℝ))) q ∧
    B ∈ CellGrid.table M (fun o j i => (q (o, j, i)).hi) (fun o j i => (q (o, j, i)).lo)
      (fun o j i => (q (o, j, i)).rad) ∧ B.eta.IsFin := by
  have dbl : ∀ e : Fin 4 × Fin 1 × Fin 1, IsFloat64 (xTable 0 1 (fun _ => 1) 0 0 (fun _ : Fin 1 => (0 : ℝ)) e) := by
    rintro ⟨o, j, i⟩
    have one : onCell 0 1 (1 : ℝ[X]) = 1 := by rw [onCell, one_comp]
    change IsFloat64 ((derivative^[o.val] (X ^ 0 * (1 - X ^ 2) ^ 0 * onCell 0 1 (1 : ℝ[X]))).eval 0)
    rw [one, pow_zero, pow_zero, one_mul, one_mul]
    rcases Nat.eq_zero_or_pos o.val with h | h
    · rw [h, Function.iterate_zero_apply, eval_one]; exact RoundingBallsAux.isFloat64_one
    · rw [iterate_derivative_eq_zero (p := (1 : ℝ[X])) (by rw [natDegree_one]; exact h), eval_zero]; exact isFloat64_zero
  obtain ⟨q, st, fin⟩ := exact_stored M _ dbl
  obtain ⟨B, hB⟩ := CellGrid.table.exists_result M (n_orders := 4) (F := 1) (n := 1) (by norm_num) (by norm_num)
    (by norm_num) (fun o j i => (q (o, j, i)).hi) (fun o j i => (q (o, j, i)).lo) (fun o j i => (q (o, j, i)).rad)
  refine ⟨q, B, st, hB, ?_⟩
  rw [CellGrid.table_def] at hB
  obtain ⟨eta, heta, rfl⟩ := hB
  exact eta_fin M _ _ (fun e => (fin _).1) (fun e => (fin _).2.1) (fun e => (fin _).2.2.1) (fun e => (fin _).2.2.2)
    heta

end Common.Lengths
