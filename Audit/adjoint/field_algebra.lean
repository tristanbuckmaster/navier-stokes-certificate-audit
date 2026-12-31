import Audit.Common.Assumptions

/-!
# `adjoint/field_algebra.py`

Page: `field_algebra.md`. Here: `advection_pair`, `square_norm`, `gradient_square`, `gradient_transpose`.

One entry of each array is one number. A list of slots is `Fin 16 → Float64Val` (the samples) or `Fin 16 → ℝ` (the
exact field at one point). `x` and `q = 1 - x^2` are exact, `xh` and `qh` are the held numbers.

Outside Lean: that the slots have the meaning (F1) of the page and that the numbers `e`, `A` bound the samples (F2).
They stand in the theorems as assumptions. The symbolic use (F5, degrees) is not in Lean: the definitions below are
the rounded ones. The exact formulas `advection_exact`, `square_norm_exact`, `gradient_square_exact`,
`gradient_transpose_exact` are the same text without rounding.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace adjoint.field_algebra

/-! ## The program -/

/-- `along`, lines 13-14: `f[0] g1 - q (f[3] g2) + f[6] g9`. -/
noncomputable def along (M : ArithModel) (q f0 f3 f6 g1 g2 g9 : Float64Val) : Float64Val :=
  M.add_rn (M.sub_rn (M.mul_rn f0 g1) (M.mul_rn q (M.mul_rn f3 g2))) (M.mul_rn f6 g9)

/-- `advection_pair`, lines 10-21, in the order of the operations. The argument `x` of the program is not used. -/
noncomputable def advection_pair (M : ArithModel) (w z : Fin 16 → Float64Val) (q : Float64Val) : Fin 3 → Float64Val :=
  ![M.sub_rn (M.sub_rn (along M q (z 0) (z 3) (z 6) (w 1) (w 2) (w 9)) (along M q (w 0) (w 3) (w 6) (z 1) (z 2) (z 9)))
      (M.mul_rn q (M.sub_rn (M.mul_rn (w 13) (z 6)) (M.mul_rn (w 14) (z 3)))),
    M.sub_rn (M.sub_rn (M.add_rn
        (M.sub_rn (along M q (z 0) (z 3) (z 6) (w 4) (w 5) (w 10)) (along M q (w 0) (w 3) (w 6) (z 4) (z 5) (z 10)))
        (M.mul_rn (z 3) (w 0))) (M.mul_rn (w 3) (z 0)))
      (M.sub_rn (M.mul_rn (w 14) (z 0)) (M.mul_rn (w 12) (z 6))),
    M.sub_rn (M.sub_rn (M.add_rn
        (M.sub_rn (along M q (z 0) (z 3) (z 6) (w 7) (w 8) (w 11)) (along M q (w 0) (w 3) (w 6) (z 7) (z 8) (z 11)))
        (M.mul_rn (z 6) (w 0))) (M.mul_rn (w 6) (z 0)))
      (M.sub_rn (M.mul_rn (w 12) (z 3)) (M.mul_rn (w 13) (z 0)))]

/-- `square_norm`, lines 24-26. -/
noncomputable def square_norm (M : ArithModel) (w : Fin 16 → Float64Val) (q : Float64Val) : Float64Val :=
  M.add_rn (M.mul_rn (w 0) (w 0)) (M.mul_rn q (M.add_rn (M.mul_rn (w 3) (w 3)) (M.mul_rn (w 6) (w 6))))

/-- `_square`, lines 29-30. -/
noncomputable def _square (M : ArithModel) (v : Float64Val) : Float64Val := M.mul_rn v v

/-- Line 41: `rad_x + pol`. -/
noncomputable def L1 (M : ArithModel) (w : Fin 16 → Float64Val) : Float64Val := M.add_rn (w 2) (w 3)
/-- Line 41: `w15 - azi`. -/
noncomputable def L2 (M : ArithModel) (w : Fin 16 → Float64Val) : Float64Val := M.sub_rn (w 15) (w 6)
/-- `x * pol + rad - q * pol_x`. -/
noncomputable def L3 (M : ArithModel) (w : Fin 16 → Float64Val) (x q : Float64Val) : Float64Val :=
  M.sub_rn (M.add_rn (M.mul_rn x (w 3)) (w 0)) (M.mul_rn q (w 5))
/-- `x * azi - q * azi_x`. -/
noncomputable def L4 (M : ArithModel) (w : Fin 16 → Float64Val) (x q : Float64Val) : Float64Val :=
  M.sub_rn (M.mul_rn x (w 6)) (M.mul_rn q (w 8))
/-- `pol_p - x * azi`. -/
noncomputable def L5 (M : ArithModel) (w : Fin 16 → Float64Val) (x : Float64Val) : Float64Val :=
  M.sub_rn (w 10) (M.mul_rn x (w 6))
/-- `azi_p + rad + x * pol`. -/
noncomputable def L6 (M : ArithModel) (w : Fin 16 → Float64Val) (x : Float64Val) : Float64Val :=
  M.add_rn (M.add_rn (w 11) (w 0)) (M.mul_rn x (w 3))

/-- `gradient_square`, lines 38-43. -/
noncomputable def gradient_square (M : ArithModel) (w : Fin 16 → Float64Val) (x q : Float64Val) : Float64Val :=
  let inner := M.add_rn (M.add_rn (M.add_rn (_square M (w 4)) (_square M (w 7))) (_square M (L1 M w)))
    (_square M (L2 M w))
  M.add_rn (M.add_rn (M.add_rn (M.add_rn (M.add_rn (_square M (w 1)) (M.mul_rn q inner))
    (_square M (L3 M w x q))) (_square M (L4 M w x q))) (_square M (L5 M w x))) (_square M (L6 M w x))

/-- `gradient_transpose`, lines 46-52. -/
noncomputable def gradient_transpose (M : ArithModel) (w : Fin 16 → Float64Val) (z : Fin 3 → Float64Val)
    (x q : Float64Val) : Fin 3 → Float64Val :=
  ![M.add_rn (M.mul_rn (w 1) (z 0)) (M.mul_rn q (M.add_rn (M.mul_rn (w 4) (z 1)) (M.mul_rn (w 7) (z 2)))),
    M.sub_rn (M.add_rn (M.mul_rn (L3 M w x q) (z 1)) (M.mul_rn (L4 M w x q) (z 2))) (M.mul_rn (L1 M w) (z 0)),
    M.add_rn (M.add_rn (M.mul_rn (L2 M w) (z 0)) (M.mul_rn (L5 M w x) (z 1))) (M.mul_rn (L6 M w x) (z 2))]

/-! ## The exact objects -/

/-- A field `(F_r, s F_θ, s F_φ)`. -/
def vec (s a b c : ℝ) : Fin 3 → ℝ := ![a, s * b, s * c]

/-- `R` times the gradient in the moving frame: first index the direction of the derivative (`r, θ, φ`), second the
component. `F` are the slots, `h` is `∂_φ A / q`. -/
def grad (x q s : ℝ) (F : Fin 16 → ℝ) (h : ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![F 1, s * F 4, s * F 7],
    ![-s * (F 2 + F 3), x * F 3 + F 0 - q * F 5, x * F 6 - q * F 8],
    ![s * (h - F 6), F 10 - x * F 6, F 11 + F 0 + x * F 3]]

def advection_exact (w z : Fin 16 → ℝ) (q : ℝ) : Fin 3 → ℝ :=
  ![(z 0 * w 1 - q * (z 3 * w 2) + z 6 * w 9) - (w 0 * z 1 - q * (w 3 * z 2) + w 6 * z 9)
      - q * (w 13 * z 6 - w 14 * z 3),
    (z 0 * w 4 - q * (z 3 * w 5) + z 6 * w 10) - (w 0 * z 4 - q * (w 3 * z 5) + w 6 * z 10)
      + z 3 * w 0 - w 3 * z 0 - (w 14 * z 0 - w 12 * z 6),
    (z 0 * w 7 - q * (z 3 * w 8) + z 6 * w 11) - (w 0 * z 7 - q * (w 3 * z 8) + w 6 * z 11)
      + z 6 * w 0 - w 6 * z 0 - (w 12 * z 3 - w 13 * z 0)]

def square_norm_exact (w : Fin 16 → ℝ) (q : ℝ) : ℝ := w 0 * w 0 + q * (w 3 * w 3 + w 6 * w 6)

def gradient_square_exact (w : Fin 16 → ℝ) (x q : ℝ) : ℝ :=
  w 1 ^ 2 + q * (w 4 ^ 2 + w 7 ^ 2 + (w 2 + w 3) ^ 2 + (w 15 - w 6) ^ 2)
    + (x * w 3 + w 0 - q * w 5) ^ 2 + (x * w 6 - q * w 8) ^ 2 + (w 10 - x * w 6) ^ 2
    + (w 11 + w 0 + x * w 3) ^ 2

def gradient_transpose_exact (w : Fin 16 → ℝ) (z : Fin 3 → ℝ) (x q : ℝ) : Fin 3 → ℝ :=
  ![w 1 * z 0 + q * (w 4 * z 1 + w 7 * z 2),
    (x * w 3 + w 0 - q * w 5) * z 1 + (x * w 6 - q * w 8) * z 2 - (w 2 + w 3) * z 0,
    (w 15 - w 6) * z 0 + (w 10 - x * w 6) * z 1 + (w 11 + w 0 + x * w 3) * z 2]

/-! ## Rounded numbers with their bounds -/

/-- `v` is the rounded value of `y`: `S` bounds the size of `y`, there are at most `k` roundings on a path, and `n`
losses of very small numbers. -/
def Near (v : Float64Val) (y S : ℝ) (k : ℕ) (n : ℝ) : Prop :=
  |y| ≤ S ∧ |v.val - y| + S ≤ (1 + u) ^ k * (S + n * etaMin)

namespace Near

variable (M : ArithModel) {a b : Float64Val} {y ya yb S Sa Sb : ℝ} {k ka kb K : ℕ} {n na nb : ℝ}

lemma pow_nn (k : ℕ) : (0 : ℝ) ≤ (1 + u) ^ k := pow_nonneg one_add_u_pos.le k

lemma size_nn {v : Float64Val} (h : Near v y S k n) : 0 ≤ S := (abs_nonneg _).trans h.1

lemma atom (a : Float64Val) : Near a a.val |a.val| 0 0 := ⟨le_rfl, by simp⟩

lemma mono {v : Float64Val} {k' : ℕ} {n' : ℝ} (h : Near v y S k n) (hk : k ≤ k') (hn : n ≤ n') (n0 : 0 ≤ n) :
    Near v y S k' n' := by
  have S0 := h.size_nn
  have e0 := etaMin_nonneg
  refine ⟨h.1, h.2.trans ?_⟩
  refine mul_le_mul (pow_le_pow_right₀ one_le_one_add_u hk)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hn e0)) (add_nonneg S0 (mul_nonneg n0 e0)) (pow_nn _)

private lemma sum_core {r ya yb Sa Sb ea eb na nb : ℝ} {K : ℕ}
    (ha : ea + Sa ≤ (1 + u) ^ K * (Sa + na * etaMin)) (hb : eb + Sb ≤ (1 + u) ^ K * (Sb + nb * etaMin))
    (hr : |r - (ya + yb)| ≤ (ea + eb) + u * (ea + eb + Sa + Sb)) :
    |r - (ya + yb)| + (Sa + Sb) ≤ (1 + u) ^ (K + 1) * ((Sa + Sb) + (na + nb) * etaMin) := by
  have u0 := u_nonneg
  have h1 : (1 + u) * (ea + eb + Sa + Sb) ≤
      (1 + u) * ((1 + u) ^ K * ((Sa + Sb) + (na + nb) * etaMin)) := by
    refine mul_le_mul_of_nonneg_left ?_ one_add_u_pos.le
    have e : (1 + u) ^ K * ((Sa + Sb) + (na + nb) * etaMin) =
        (1 + u) ^ K * (Sa + na * etaMin) + (1 + u) ^ K * (Sb + nb * etaMin) := by ring
    rw [e]; linarith
  rw [pow_succ']
  have e : (1 + u) * (1 + u) ^ K * ((Sa + Sb) + (na + nb) * etaMin) =
      (1 + u) * ((1 + u) ^ K * ((Sa + Sb) + (na + nb) * etaMin)) := by ring
  rw [e]
  refine le_trans ?_ h1
  have e2 : (1 + u) * (ea + eb + Sa + Sb) = ((ea + eb) + u * (ea + eb + Sa + Sb)) + (Sa + Sb) := by ring
  rw [e2]; exact add_le_add hr le_rfl

lemma add (f : (M.add_rn a b).IsFin) (ha : Near a ya Sa ka na) (hb : Near b yb Sb kb nb) (K : ℕ) (h1 : ka ≤ K)
    (h2 : kb ≤ K) (na0 : 0 ≤ na) (nb0 : 0 ≤ nb) : Near (M.add_rn a b) (ya + yb) (Sa + Sb) (K + 1) (na + nb) := by
  have u0 := u_nonneg
  have ha' := ha.mono h1 le_rfl na0
  have hb' := hb.mono h2 le_rfl nb0
  refine ⟨(abs_add_le _ _).trans (add_le_add ha.1 hb.1), ?_⟩
  refine sum_core ha'.2 hb'.2 ?_
  have r := add_rn_rel_err M f
  have t : |a.val + b.val - (ya + yb)| ≤ |a.val - ya| + |b.val - yb| := by
    rw [show a.val + b.val - (ya + yb) = (a.val - ya) + (b.val - yb) by ring]; exact abs_add_le _ _
  have s : |a.val + b.val| ≤ |a.val - ya| + |b.val - yb| + Sa + Sb := by
    have e : a.val + b.val = (a.val - ya) + (b.val - yb) + ya + yb := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) ha.1)) hb.1)
  have s' := mul_le_mul_of_nonneg_left s u0
  have := abs_sub_le (M.add_rn a b).val (a.val + b.val) (ya + yb)
  linarith

lemma sub (f : (M.sub_rn a b).IsFin) (ha : Near a ya Sa ka na) (hb : Near b yb Sb kb nb) (K : ℕ) (h1 : ka ≤ K)
    (h2 : kb ≤ K) (na0 : 0 ≤ na) (nb0 : 0 ≤ nb) : Near (M.sub_rn a b) (ya - yb) (Sa + Sb) (K + 1) (na + nb) := by
  have u0 := u_nonneg
  have ha' := ha.mono h1 le_rfl na0
  have hb' := hb.mono h2 le_rfl nb0
  refine ⟨(abs_sub _ _).trans (add_le_add ha.1 hb.1), ?_⟩
  have key := sum_core (r := (M.sub_rn a b).val) (ya := ya) (yb := -yb) ha'.2 hb'.2 (by
      rw [← sub_eq_add_neg]
      have r := sub_rn_rel_err M f
      have t : |a.val - b.val - (ya - yb)| ≤ |a.val - ya| + |b.val - yb| := by
        rw [show a.val - b.val - (ya - yb) = (a.val - ya) - (b.val - yb) by ring]; exact abs_sub _ _
      have s : |a.val - b.val| ≤ |a.val - ya| + |b.val - yb| + Sa + Sb := by
        have e : a.val - b.val = (a.val - ya) - (b.val - yb) + ya - yb := by ring
        rw [e]
        refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) ha.1)) hb.1)
      have s' := mul_le_mul_of_nonneg_left s u0
      have := abs_sub_le (M.sub_rn a b).val (a.val - b.val) (ya - yb)
      linarith)
  rwa [← sub_eq_add_neg] at key

/-- A product with a held weight `wh` of an exact `0 ≤ w ≤ 1`, with relative error `2 u`. -/
lemma wmul {wh : Float64Val} {w : ℝ} (f : (M.mul_rn wh b).IsFin) (w0 : 0 ≤ w) (w1 : w ≤ 1)
    (hw : |wh.val - w| ≤ 2 * u * w) (hb : Near b y S k n) (n0 : 0 ≤ n) :
    Near (M.mul_rn wh b) (w * y) (w * S) (k + 3) (n + 1 / 2) := by
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  have S0 := hb.size_nn
  have P0 := pow_nn k
  set P := (1 + u) ^ k with hP
  have P1 : (1 : ℝ) ≤ P := one_le_one_add_u_pow k
  refine ⟨by rw [abs_mul, abs_of_nonneg w0]; exact mul_le_mul_of_nonneg_left hb.1 w0, ?_⟩
  set Q := P * (S + n * etaMin) with hQ
  have Q0 : 0 ≤ Q := mul_nonneg P0 (add_nonneg S0 (mul_nonneg n0 e0))
  have hbQ : |b.val - y| + S ≤ Q := hb.2
  have bQ : |b.val| ≤ Q := by
    have := abs_sub_abs_le_abs_sub b.val y
    have := hb.1
    linarith
  have whQ : |wh.val| ≤ w * (1 + 2 * u) := by
    have := abs_sub_abs_le_abs_sub wh.val w
    rw [abs_of_nonneg w0] at this
    linarith
  have prod : |wh.val * b.val| ≤ w * (1 + 2 * u) * Q := by
    rw [abs_mul]
    exact mul_le_mul whQ bQ (abs_nonneg _) (mul_nonneg w0 (by linarith))
  have r := mul_rn_abs_err M f
  have r' := mul_le_mul_of_nonneg_left prod u0
  have t1 : |wh.val * b.val - w * b.val| ≤ 2 * u * w * Q := by
    rw [← sub_mul, abs_mul]
    exact mul_le_mul hw bQ (abs_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) u0) w0)
  have t2 : |w * b.val - w * y| = w * |b.val - y| := by rw [← mul_sub, abs_mul, abs_of_nonneg w0]
  have tri := abs_sub_le (M.mul_rn wh b).val (wh.val * b.val) (w * y)
  have tri2 := abs_sub_le (wh.val * b.val) (w * b.val) (w * y)
  have t3 := mul_le_mul_of_nonneg_left hbQ w0
  have total : |(M.mul_rn wh b).val - w * y| + w * S ≤ w * Q * (1 + 3 * u + 2 * u ^ 2) + etaMin / 2 := by
    have e : w * Q * (1 + 3 * u + 2 * u ^ 2) = u * (w * (1 + 2 * u) * Q) + 2 * u * w * Q + w * Q := by ring
    rw [e]; rw [mul_add] at t3; linarith
  refine total.trans ?_
  have wQ : w * Q ≤ P * (w * S + n * etaMin) := by
    have h1 : w * n * etaMin ≤ n * etaMin :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_left n0 w1) e0
    have e : w * Q = P * (w * S + w * n * etaMin) := by rw [hQ]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) P0
  have c3 : 1 + 3 * u + 2 * u ^ 2 ≤ (1 + u) ^ 3 := by
    have e : (1 + u) ^ 3 = 1 + 3 * u + 2 * u ^ 2 + (u ^ 2 + u ^ 3) := by ring
    have := pow_nonneg u0 2
    have := pow_nonneg u0 3
    linarith
  have half : etaMin / 2 ≤ (1 + u) ^ 3 * P * (etaMin / 2) := by
    refine le_mul_of_one_le_left (by linarith) ?_
    have := one_le_mul_of_one_le_of_one_le (one_le_one_add_u_pow 3) P1
    exact this
  have main : w * Q * (1 + 3 * u + 2 * u ^ 2) ≤ (1 + u) ^ 3 * (P * (w * S + n * etaMin)) := by
    rw [mul_comm ((1 + u) ^ 3)]
    exact mul_le_mul wQ c3 (by positivity) (mul_nonneg P0 (add_nonneg (mul_nonneg w0 S0) (mul_nonneg n0 e0)))
  have e : (1 + u) ^ (k + 3) * (w * S + (n + 1 / 2) * etaMin) =
      (1 + u) ^ 3 * (P * (w * S + n * etaMin)) + (1 + u) ^ 3 * P * (etaMin / 2) := by
    rw [pow_add, ← hP]; ring
  rw [e]; exact add_le_add main half

/-- A product with a stored number that is taken as it is. -/
lemma mulr (f : (M.mul_rn a b).IsFin) (ha : Near a ya Sa k n) (n0 : 0 ≤ n) :
    Near (M.mul_rn a b) (ya * b.val) (Sa * |b.val|) (k + 1) (n * |b.val| + 1 / 2) := by
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  have S0 := ha.size_nn
  have P0 := pow_nn k
  set P := (1 + u) ^ k with hP
  have B0 := abs_nonneg b.val
  refine ⟨by rw [abs_mul]; exact mul_le_mul_of_nonneg_right ha.1 B0, ?_⟩
  have haQ : |a.val - ya| + Sa ≤ P * (Sa + n * etaMin) := ha.2
  have aQ : |a.val| ≤ |a.val - ya| + Sa := by
    have := abs_sub_abs_le_abs_sub a.val ya
    have := ha.1
    linarith
  have r := mul_rn_abs_err M f
  have p : |a.val * b.val| ≤ (|a.val - ya| + Sa) * |b.val| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right aQ B0
  have r' := mul_le_mul_of_nonneg_left p u0
  have t : |a.val * b.val - ya * b.val| = |a.val - ya| * |b.val| := by rw [← sub_mul, abs_mul]
  have tri := abs_sub_le (M.mul_rn a b).val (a.val * b.val) (ya * b.val)
  have total : |(M.mul_rn a b).val - ya * b.val| + Sa * |b.val| ≤
      (1 + u) * ((|a.val - ya| + Sa) * |b.val|) + etaMin / 2 := by
    have e : (1 + u) * ((|a.val - ya| + Sa) * |b.val|) =
        u * ((|a.val - ya| + Sa) * |b.val|) + |a.val - ya| * |b.val| + Sa * |b.val| := by ring
    rw [e]; linarith
  refine total.trans ?_
  have m := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right haQ B0) one_add_u_pos.le
  have half : etaMin / 2 ≤ (1 + u) * P * (etaMin / 2) := by
    refine le_mul_of_one_le_left (by linarith) ?_
    exact one_le_mul_of_one_le_of_one_le one_le_one_add_u (one_le_one_add_u_pow k)
  have e : (1 + u) ^ (k + 1) * (Sa * |b.val| + (n * |b.val| + 1 / 2) * etaMin) =
      (1 + u) * (P * (Sa + n * etaMin) * |b.val|) + (1 + u) * P * (etaMin / 2) := by
    rw [pow_succ, ← hP]; ring
  rw [e]; exact add_le_add m half

/-- A product of two stored numbers. -/
lemma prod (f : (M.mul_rn a b).IsFin) : Near (M.mul_rn a b) (a.val * b.val) (|a.val| * |b.val|) 1 (1 / 2) := by
  have h := mulr M f (atom a) le_rfl
  exact h.mono (by norm_num) (by norm_num) (by norm_num)

/-- The error in the usual form, if `(1 + u)^k ≤ 1 + c u` and the losses are small. -/
lemma err {v : Float64Val} {c N E P : ℝ} (h : Near v y S k n) (n0 : 0 ≤ n) (hc : (1 + u) ^ k ≤ 1 + c * u)
    (c0 : 0 ≤ c) (hN : (1 + c * u) * n ≤ N) (hE : |y - E| ≤ P) {T : ℝ} (hS : S ≤ T) :
    |v.val - E| ≤ P + c * u * T + N * etaMin := by
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  have S0 := h.size_nn
  have h1 := h.2.trans (mul_le_mul_of_nonneg_right hc (add_nonneg S0 (mul_nonneg n0 e0)))
  have h2 := mul_le_mul_of_nonneg_right hN e0
  have h3 := mul_le_mul_of_nonneg_left hS (mul_nonneg c0 u0)
  have tri := abs_sub_le v.val y E
  have e : (1 + c * u) * (S + n * etaMin) = S + c * u * S + (1 + c * u) * n * etaMin := by ring
  rw [e] at h1
  linarith

end Near

private lemma pow10 : (1 + u) ^ 10 ≤ 1 + 11 * u := by rw [u_eq]; norm_num
private lemma pow8 : (1 + u) ^ 8 ≤ 1 + 9 * u := by rw [u_eq]; norm_num

/-- One product of two samples. -/
private lemma sample {a' a b' b ea eb Aa Ab : ℝ} (ha : |a' - a| ≤ ea) (ha' : |a'| ≤ Aa) (hb : |b' - b| ≤ eb)
    (hb' : |b| ≤ Ab) : |a' * b' - a * b| ≤ Aa * eb + ea * Ab := by
  have e : a' * b' - a * b = a' * (b' - b) + (a' - a) * b := by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]; exact mul_le_mul ha' hb (abs_nonneg _) ((abs_nonneg _).trans ha')
  · rw [abs_mul]; exact mul_le_mul ha hb' (abs_nonneg _) ((abs_nonneg _).trans ha)

/-- A weight `0 ≤ w ≤ 1` does not enlarge a bound. -/
private lemma weighted {w d c : ℝ} (w0 : 0 ≤ w) (w1 : w ≤ 1) (h : |d| ≤ c) : |w * d| ≤ c := by
  rw [abs_mul, abs_of_nonneg w0]
  exact (mul_le_of_le_one_left (abs_nonneg _) w1).trans h

/-- Three numbers times three partial sums of one sum. -/
private lemma row3 {a b c r s t R : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (c0 : 0 ≤ c) (hr : r ≤ R) (hs : s ≤ R)
    (ht : t ≤ R) : a * r + b * s + c * t ≤ (a + b + c) * R := by
  have h1 := mul_le_mul_of_nonneg_left hr a0
  have h2 := mul_le_mul_of_nonneg_left hs b0
  have h3 := mul_le_mul_of_nonneg_left ht c0
  have e : (a + b + c) * R = a * R + b * R + c * R := by ring
  linarith

private lemma le_mul_w {w a b : ℝ} (w1 : w ≤ 1) (a0 : 0 ≤ a) (h : a ≤ b) : w * a ≤ b :=
  (mul_le_of_le_one_left a0 w1).trans h

/-! ## `advection_pair` -/

/-- The slots 0, 3, 6 of a list of bounds. -/
def three (e : Fin 16 → ℝ) : ℝ := e 0 + e 3 + e 6
/-- The slots 0-14. -/
def all15 (e : Fin 16 → ℝ) : ℝ :=
  e 0 + e 1 + e 2 + e 3 + e 4 + e 5 + e 6 + e 7 + e 8 + e 9 + e 10 + e 11 + e 12 + e 13 + e 14
/-- The slots 0-11. -/
def all12 (e : Fin 16 → ℝ) : ℝ :=
  e 0 + e 1 + e 2 + e 3 + e 4 + e 5 + e 6 + e 7 + e 8 + e 9 + e 10 + e 11

/-- Exactly calculated, `(a1, s a2, s a3) = R [(∇w)^T z - (w·∇) z]`. The component `a` of `(∇w)^T z` is
`Σ_b (∂_a w_b) z_b`, that of `(w·∇) z` is `Σ_b w_b (∂_b z_a)`. The assumptions `c12, c13, c14` say that the slots
12-14 of `w` are `R curl w`, the second and third divided by `s`. -/
theorem advection_identity {w z : Fin 16 → ℝ} {x q s : ℝ} (s2 : s ^ 2 = q) (q0 : q ≠ 0)
    (c12 : w 12 = 2 * x * w 6 - q * w 8 - w 10) (c13 : w 13 = w 9 / q - w 6 - w 7)
    (c14 : w 14 = w 4 + w 2 + w 3) (a : Fin 3) :
    vec s (advection_exact w z q 0) (advection_exact w z q 1) (advection_exact w z q 2) a =
      (∑ b, grad x q s w (w 9 / q) a b * vec s (z 0) (z 3) (z 6) b) -
      (∑ b, grad x q s z (z 9 / q) b a * vec s (w 0) (w 3) (w 6) b) := by
  subst s2
  have s0 : s ≠ 0 := fun h => q0 (by rw [h]; ring)
  fin_cases a <;> simp [vec, grad, advection_exact, Fin.sum_univ_three, c12, c13, c14] <;> (try field_simp) <;> ring

private lemma along_near (M : ArithModel) {qh f0 f3 f6 g1 g2 g9 : Float64Val} {q : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1)
    (hq : |qh.val - q| ≤ 2 * u * q) (f : (along M qh f0 f3 f6 g1 g2 g9).IsFin) :
    (f0.IsFin ∧ f3.IsFin ∧ f6.IsFin ∧ g1.IsFin ∧ g2.IsFin ∧ g9.IsFin) ∧
    Near (along M qh f0 f3 f6 g1 g2 g9) (f0.val * g1.val - q * (f3.val * g2.val) + f6.val * g9.val)
      (|f0.val| * |g1.val| + q * (|f3.val| * |g2.val|) + |f6.val| * |g9.val|) 6 2 := by
  unfold along at f ⊢
  obtain ⟨fa, fc⟩ := add_rn_isFin_args M f
  obtain ⟨fp, fq⟩ := sub_rn_isFin_args M fa
  have fr := (mul_rn_isFin_args M fq).2
  have h1 := mul_rn_isFin_args M fp
  have h2 := mul_rn_isFin_args M fr
  have h3 := mul_rn_isFin_args M fc
  refine ⟨⟨h1.1, h2.1, h3.1, h1.2, h2.2, h3.2⟩, ?_⟩
  have n1 := Near.prod M fp
  have n2 := Near.wmul M fq q0 q1 hq (Near.prod M fr) (by norm_num)
  have n3 := Near.prod M fc
  have n4 := Near.sub M fa n1 n2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have n5 := Near.add M f n4 n3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact n5.mono le_rfl (by norm_num) (by norm_num)

/-- One component of `advection_pair` with its exact value `y` and size `S`. -/
def AdvBounds (M : ArithModel) (wh zh : Fin 16 → Float64Val) (qh : Float64Val) (w z eW AW eZ AZ : Fin 16 → ℝ)
    (q : ℝ) (c : Fin 3) : Prop :=
  ∃ y S, Near (advection_pair M wh zh qh c) y S 10 6 ∧
      ((∀ i : Fin 16, i.val < 15 → ¬ (c = 0 ∧ (i = 4 ∨ i = 5 ∨ i = 7 ∨ i = 8 ∨ i = 10 ∨ i = 11 ∨ i = 12))
          → ¬ (c = 1 ∧ (i = 1 ∨ i = 2 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 11 ∨ i = 13))
          → ¬ (c = 2 ∧ (i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 5 ∨ i = 9 ∨ i = 10 ∨ i = 14)) → (wh i).IsFin) ∧
       (∀ i : Fin 16, i.val < 12 → ¬ (c = 0 ∧ (i = 4 ∨ i = 5 ∨ i = 7 ∨ i = 8 ∨ i = 10 ∨ i = 11))
          → ¬ (c = 1 ∧ (i = 1 ∨ i = 2 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 11))
          → ¬ (c = 2 ∧ (i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 5 ∨ i = 9 ∨ i = 10)) → (zh i).IsFin)) ∧
      (|y - advection_exact w z q c| ≤
          three AZ * all15 eW + three eZ * all15 AW + three AW * all12 eZ + three eW * all12 AZ ∧
        S ≤ three AZ * all15 AW + three AW * all12 AZ)

private lemma adv_first (M : ArithModel) {wh zh : Fin 16 → Float64Val} {qh : Float64Val} {w z eW AW eZ AZ : Fin 16 → ℝ} {q : ℝ}
    (q0 : 0 < q) (q1 : q ≤ 1) (hq : |qh.val - q| ≤ 2 * u * q)
    (we : ∀ i, (wh i).IsFin → |(wh i).val - w i| ≤ eW i) (wA : ∀ i, |w i| ≤ AW i) (whA : ∀ i, |(wh i).val| ≤ AW i)
    (ze : ∀ i, (zh i).IsFin → |(zh i).val - z i| ≤ eZ i) (zA : ∀ i, |z i| ≤ AZ i) (zhA : ∀ i, |(zh i).val| ≤ AZ i)
    (eW0 : ∀ i, 0 ≤ eW i) (eZ0 : ∀ i, 0 ≤ eZ i)
    (f : (advection_pair M wh zh qh 0).IsFin) : AdvBounds M wh zh qh w z eW AW eZ AZ q 0 := by
  unfold AdvBounds
  have u0 := u_nonneg
  have AW0 : ∀ i, 0 ≤ AW i := fun i => (abs_nonneg _).trans (wA i)
  have AZ0 : ∀ i, 0 ≤ AZ i := fun i => (abs_nonneg _).trans (zA i)
  have q0' := q0.le
  -- a product `z_v w_a` and a product `w_v z_a` of samples
  have pz : ∀ v a : Fin 16, (zh v).IsFin → (wh a).IsFin →
      |(zh v).val * (wh a).val - z v * w a| ≤ AZ v * eW a + eZ v * AW a :=
    fun v a hv ha => sample (ze v hv) (zhA v) (we a ha) (wA a)
  have pw : ∀ v a : Fin 16, (wh v).IsFin → (zh a).IsFin →
      |(wh v).val * (zh a).val - w v * z a| ≤ AW v * eZ a + eW v * AZ a :=
    fun v a hv ha => sample (we v hv) (whA v) (ze a ha) (zA a)
  have mag : ∀ (a b : ℝ) (i j : Fin 16), |a| ≤ AZ i → |b| ≤ AW j → |a| * |b| ≤ AZ i * AW j :=
    fun a b i j ha hb => mul_le_mul ha hb (abs_nonneg _) (AZ0 i)
  have mag' : ∀ (a b : ℝ) (i j : Fin 16), |a| ≤ AW i → |b| ≤ AZ j → |a| * |b| ≤ AW i * AZ j :=
    fun a b i j ha hb => mul_le_mul ha hb (abs_nonneg _) (AW0 i)
  simp only [advection_pair, Matrix.cons_val_zero] at f ⊢
  obtain ⟨fa, fb⟩ := sub_rn_isFin_args M f
  obtain ⟨f1, f2⟩ := sub_rn_isFin_args M fa
  have fi := (mul_rn_isFin_args M fb).2
  obtain ⟨fi1, fi2⟩ := sub_rn_isFin_args M fi
  obtain ⟨⟨z0, z3, z6, w1, w2, w9⟩, n1⟩ := along_near M q0' q1 hq f1
  obtain ⟨⟨w0, w3, w6, z1, z2, z9⟩, n2⟩ := along_near M q0' q1 hq f2
  have w13 := (mul_rn_isFin_args M fi1).1
  have w14 := (mul_rn_isFin_args M fi2).1
  have n3 := Near.sub M fi (Near.prod M fi1) (Near.prod M fi2) 1 le_rfl le_rfl (by norm_num) (by norm_num)
  have n4 := Near.wmul M fb q0' q1 hq n3 (by norm_num)
  have n5 := Near.sub M fa n1 n2 6 le_rfl le_rfl (by norm_num) (by norm_num)
  have n6 := Near.sub M f n5 n4 7 le_rfl (by norm_num) (by norm_num) (by norm_num)
  refine ⟨_, _, n6.mono (by norm_num) (by norm_num) (by norm_num), ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro i hi h0 _ _
    fin_cases i <;> first | assumption | exact absurd hi (by decide) | exact absurd (h0 ⟨trivial, by decide⟩) id
  · intro i hi h0 _ _
    fin_cases i <;> first | assumption | exact absurd hi (by decide) | exact absurd (h0 ⟨trivial, by decide⟩) id
  · have t1 := pz 0 1 (by assumption) (by assumption)
    have t2 := weighted q0' q1 (pz 3 2 (by assumption) (by assumption))
    have t3 := pz 6 9 (by assumption) (by assumption)
    have t4 := pw 0 1 (by assumption) (by assumption)
    have t5 := weighted q0' q1 (pw 3 2 (by assumption) (by assumption))
    have t6 := pw 6 9 (by assumption) (by assumption)
    have t7 := weighted q0' q1 (pz 6 13 (by assumption) (by assumption))
    have t8 := weighted q0' q1 (pz 3 14 (by assumption) (by assumption))
    have split : ((zh 0).val * (wh 1).val - q * ((zh 3).val * (wh 2).val) + (zh 6).val * (wh 9).val -
          ((wh 0).val * (zh 1).val - q * ((wh 3).val * (zh 2).val) + (wh 6).val * (zh 9).val) -
          q * ((wh 13).val * (zh 6).val - (wh 14).val * (zh 3).val)) - advection_exact w z q 0 =
        ((zh 0).val * (wh 1).val - z 0 * w 1) - q * ((zh 3).val * (wh 2).val - z 3 * w 2)
        + ((zh 6).val * (wh 9).val - z 6 * w 9) - ((wh 0).val * (zh 1).val - w 0 * z 1)
        + q * ((wh 3).val * (zh 2).val - w 3 * z 2) - ((wh 6).val * (zh 9).val - w 6 * z 9)
        - q * ((zh 6).val * (wh 13).val - z 6 * w 13) + q * ((zh 3).val * (wh 14).val - z 3 * w 14) := by
      simp [advection_exact]; ring
    have bound : |((zh 0).val * (wh 1).val - q * ((zh 3).val * (wh 2).val) + (zh 6).val * (wh 9).val -
          ((wh 0).val * (zh 1).val - q * ((wh 3).val * (zh 2).val) + (wh 6).val * (zh 9).val) -
          q * ((wh 13).val * (zh 6).val - (wh 14).val * (zh 3).val)) - advection_exact w z q 0| ≤
        (AZ 0 * eW 1 + AZ 3 * (eW 2 + eW 14) + AZ 6 * (eW 9 + eW 13)) +
        (eZ 0 * AW 1 + eZ 3 * (AW 2 + AW 14) + eZ 6 * (AW 9 + AW 13)) +
        (AW 0 * eZ 1 + AW 3 * eZ 2 + AW 6 * eZ 9) + (eW 0 * AZ 1 + eW 3 * AZ 2 + eW 6 * AZ 9) := by
      rw [split]
      rw [abs_le] at t1 t2 t3 t4 t5 t6 t7 t8 ⊢
      constructor <;> linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2, t5.1, t5.2, t6.1, t6.2,
        t7.1, t7.2, t8.1, t8.2]
    refine bound.trans ?_
    have := eW0 0; have := eW0 1; have := eW0 2; have := eW0 3; have := eW0 4; have := eW0 5; have := eW0 6
    have := eW0 7; have := eW0 8; have := eW0 9; have := eW0 10; have := eW0 11; have := eW0 12; have := eW0 13
    have := eW0 14; have := eZ0 0; have := eZ0 1; have := eZ0 2; have := eZ0 3; have := eZ0 4; have := eZ0 5
    have := eZ0 6; have := eZ0 7; have := eZ0 8; have := eZ0 9; have := eZ0 10; have := eZ0 11
    have := AW0 0; have := AW0 1; have := AW0 2; have := AW0 3; have := AW0 4; have := AW0 5; have := AW0 6
    have := AW0 7; have := AW0 8; have := AW0 9; have := AW0 10; have := AW0 11; have := AW0 12
    have := AW0 13; have := AW0 14
    have := AZ0 0; have := AZ0 1; have := AZ0 2; have := AZ0 3; have := AZ0 4; have := AZ0 5; have := AZ0 6
    have := AZ0 7; have := AZ0 8; have := AZ0 9; have := AZ0 10; have := AZ0 11
    refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
    · exact row3 (AZ0 0) (AZ0 3) (AZ0 6) (by unfold all15; linarith) (by unfold all15; linarith)
        (by unfold all15; linarith)
    · exact row3 (eZ0 0) (eZ0 3) (eZ0 6) (by unfold all15; linarith)
        (by unfold all15; linarith) (by unfold all15; linarith)
    · exact row3 (AW0 0) (AW0 3) (AW0 6) (by unfold all12; linarith) (by unfold all12; linarith)
        (by unfold all12; linarith)
    · exact row3 (eW0 0) (eW0 3) (eW0 6) (by unfold all12; linarith)
        (by unfold all12; linarith) (by unfold all12; linarith)
  · have m1 := mag _ _ 0 1 (zhA 0) (whA 1)
    have m2 := le_mul_w q1 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mag _ _ 3 2 (zhA 3) (whA 2))
    have m3 := mag _ _ 6 9 (zhA 6) (whA 9)
    have m4 := mag' _ _ 0 1 (whA 0) (zhA 1)
    have m5 := le_mul_w q1 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mag' _ _ 3 2 (whA 3) (zhA 2))
    have m6 := mag' _ _ 6 9 (whA 6) (zhA 9)
    have m7 : q * (|(wh 13).val| * |(zh 6).val| + |(wh 14).val| * |(zh 3).val|) ≤
        AZ 6 * AW 13 + AZ 3 * AW 14 := by
      refine le_mul_w q1 (by positivity) (add_le_add ?_ ?_)
      · rw [mul_comm]; exact mag _ _ 6 13 (zhA 6) (whA 13)
      · rw [mul_comm]; exact mag _ _ 3 14 (zhA 3) (whA 14)
    have s1 : AZ 0 * AW 1 + AZ 3 * (AW 2 + AW 14) + AZ 6 * (AW 9 + AW 13) ≤ three AZ * all15 AW := by
      have := AW0 0; have := AW0 1; have := AW0 2; have := AW0 3; have := AW0 4; have := AW0 5; have := AW0 6
      have := AW0 7; have := AW0 8; have := AW0 9; have := AW0 10; have := AW0 11; have := AW0 12
      have := AW0 13; have := AW0 14
      exact row3 (AZ0 0) (AZ0 3) (AZ0 6) (by unfold all15; linarith) (by unfold all15; linarith)
        (by unfold all15; linarith)
    have s2' : AW 0 * AZ 1 + AW 3 * AZ 2 + AW 6 * AZ 9 ≤ three AW * all12 AZ := by
      have := AZ0 0; have := AZ0 1; have := AZ0 2; have := AZ0 3; have := AZ0 4; have := AZ0 5; have := AZ0 6
      have := AZ0 7; have := AZ0 8; have := AZ0 9; have := AZ0 10; have := AZ0 11
      exact row3 (AW0 0) (AW0 3) (AW0 6) (by unfold all12; linarith) (by unfold all12; linarith)
        (by unfold all12; linarith)
    linarith

private lemma adv_second (M : ArithModel) {wh zh : Fin 16 → Float64Val} {qh : Float64Val} {w z eW AW eZ AZ : Fin 16 → ℝ} {q : ℝ}
    (q0 : 0 < q) (q1 : q ≤ 1) (hq : |qh.val - q| ≤ 2 * u * q)
    (we : ∀ i, (wh i).IsFin → |(wh i).val - w i| ≤ eW i) (wA : ∀ i, |w i| ≤ AW i) (whA : ∀ i, |(wh i).val| ≤ AW i)
    (ze : ∀ i, (zh i).IsFin → |(zh i).val - z i| ≤ eZ i) (zA : ∀ i, |z i| ≤ AZ i) (zhA : ∀ i, |(zh i).val| ≤ AZ i)
    (eW0 : ∀ i, 0 ≤ eW i) (eZ0 : ∀ i, 0 ≤ eZ i)
    (f : (advection_pair M wh zh qh 1).IsFin) : AdvBounds M wh zh qh w z eW AW eZ AZ q 1 := by
  unfold AdvBounds
  have u0 := u_nonneg
  have AW0 : ∀ i, 0 ≤ AW i := fun i => (abs_nonneg _).trans (wA i)
  have AZ0 : ∀ i, 0 ≤ AZ i := fun i => (abs_nonneg _).trans (zA i)
  have q0' := q0.le
  -- a product `z_v w_a` and a product `w_v z_a` of samples
  have pz : ∀ v a : Fin 16, (zh v).IsFin → (wh a).IsFin →
      |(zh v).val * (wh a).val - z v * w a| ≤ AZ v * eW a + eZ v * AW a :=
    fun v a hv ha => sample (ze v hv) (zhA v) (we a ha) (wA a)
  have pw : ∀ v a : Fin 16, (wh v).IsFin → (zh a).IsFin →
      |(wh v).val * (zh a).val - w v * z a| ≤ AW v * eZ a + eW v * AZ a :=
    fun v a hv ha => sample (we v hv) (whA v) (ze a ha) (zA a)
  have mag : ∀ (a b : ℝ) (i j : Fin 16), |a| ≤ AZ i → |b| ≤ AW j → |a| * |b| ≤ AZ i * AW j :=
    fun a b i j ha hb => mul_le_mul ha hb (abs_nonneg _) (AZ0 i)
  have mag' : ∀ (a b : ℝ) (i j : Fin 16), |a| ≤ AW i → |b| ≤ AZ j → |a| * |b| ≤ AW i * AZ j :=
    fun a b i j ha hb => mul_le_mul ha hb (abs_nonneg _) (AW0 i)
  simp only [advection_pair, Matrix.cons_val_one, Matrix.cons_val_zero] at f ⊢
  obtain ⟨fa, fb⟩ := sub_rn_isFin_args M f
  obtain ⟨fc, fd⟩ := sub_rn_isFin_args M fa
  obtain ⟨fe, fg⟩ := add_rn_isFin_args M fc
  obtain ⟨f1, f2⟩ := sub_rn_isFin_args M fe
  obtain ⟨fi1, fi2⟩ := sub_rn_isFin_args M fb
  obtain ⟨⟨z0, z3, z6, w4, w5, w10⟩, n1⟩ := along_near M q0' q1 hq f1
  obtain ⟨⟨w0, w3, w6, z4, z5, z10⟩, n2⟩ := along_near M q0' q1 hq f2
  have w14 := (mul_rn_isFin_args M fi1).1
  have w12 := (mul_rn_isFin_args M fi2).1
  have n3 := Near.sub M fb (Near.prod M fi1) (Near.prod M fi2) 1 le_rfl le_rfl (by norm_num) (by norm_num)
  have n5 := Near.sub M fe n1 n2 6 le_rfl le_rfl (by norm_num) (by norm_num)
  have n6 := Near.add M fc n5 (Near.prod M fg) 7 le_rfl (by norm_num) (by norm_num) (by norm_num)
  have n7 := Near.sub M fa n6 (Near.prod M fd) 8 le_rfl (by norm_num) (by norm_num) (by norm_num)
  have n8 := Near.sub M f n7 n3 9 le_rfl (by norm_num) (by norm_num) (by norm_num)
  refine ⟨_, _, n8.mono (by norm_num) (by norm_num) (by norm_num), ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro i hi _ h1 _
    fin_cases i <;> first | assumption | exact absurd hi (by decide) | exact absurd (h1 ⟨trivial, by decide⟩) id
  · intro i hi _ h1 _
    fin_cases i <;> first | assumption | exact absurd hi (by decide) | exact absurd (h1 ⟨trivial, by decide⟩) id
  · have t1 := pz 0 4 (by assumption) (by assumption)
    have t2 := weighted q0' q1 (pz 3 5 (by assumption) (by assumption))
    have t3 := pz 6 10 (by assumption) (by assumption)
    have t4 := pw 0 4 (by assumption) (by assumption)
    have t5 := weighted q0' q1 (pw 3 5 (by assumption) (by assumption))
    have t6 := pw 6 10 (by assumption) (by assumption)
    have t7 := pw 0 3 (by assumption) (by assumption)
    have t8 := pw 3 0 (by assumption) (by assumption)
    have t9 := pz 0 14 (by assumption) (by assumption)
    have t10 := pz 6 12 (by assumption) (by assumption)
    have split : ((zh 0).val * (wh 4).val - q * ((zh 3).val * (wh 5).val) + (zh 6).val * (wh 10).val -
          ((wh 0).val * (zh 4).val - q * ((wh 3).val * (zh 5).val) + (wh 6).val * (zh 10).val) +
          (zh 3).val * (wh 0).val - (wh 3).val * (zh 0).val -
          ((wh 14).val * (zh 0).val - (wh 12).val * (zh 6).val)) - advection_exact w z q 1 =
        ((zh 0).val * (wh 4).val - z 0 * w 4) - q * ((zh 3).val * (wh 5).val - z 3 * w 5)
        + ((zh 6).val * (wh 10).val - z 6 * w 10) - ((wh 0).val * (zh 4).val - w 0 * z 4)
        + q * ((wh 3).val * (zh 5).val - w 3 * z 5) - ((wh 6).val * (zh 10).val - w 6 * z 10)
        + ((wh 0).val * (zh 3).val - w 0 * z 3) - ((wh 3).val * (zh 0).val - w 3 * z 0)
        - ((zh 0).val * (wh 14).val - z 0 * w 14) + ((zh 6).val * (wh 12).val - z 6 * w 12) := by
      simp [advection_exact]; ring
    have bound : |((zh 0).val * (wh 4).val - q * ((zh 3).val * (wh 5).val) + (zh 6).val * (wh 10).val -
          ((wh 0).val * (zh 4).val - q * ((wh 3).val * (zh 5).val) + (wh 6).val * (zh 10).val) +
          (zh 3).val * (wh 0).val - (wh 3).val * (zh 0).val -
          ((wh 14).val * (zh 0).val - (wh 12).val * (zh 6).val)) - advection_exact w z q 1| ≤
        (AZ 0 * (eW 4 + eW 14) + AZ 3 * eW 5 + AZ 6 * (eW 10 + eW 12)) +
        (eZ 0 * (AW 4 + AW 14) + eZ 3 * AW 5 + eZ 6 * (AW 10 + AW 12)) +
        (AW 0 * (eZ 4 + eZ 3) + AW 3 * (eZ 5 + eZ 0) + AW 6 * eZ 10) +
        (eW 0 * (AZ 4 + AZ 3) + eW 3 * (AZ 5 + AZ 0) + eW 6 * AZ 10) := by
      rw [split]
      rw [abs_le] at t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 ⊢
      constructor <;> linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2, t5.1, t5.2, t6.1, t6.2,
        t7.1, t7.2, t8.1, t8.2, t9.1, t9.2, t10.1, t10.2]
    refine bound.trans ?_
    have := eW0 0; have := eW0 1; have := eW0 2; have := eW0 3; have := eW0 4; have := eW0 5; have := eW0 6
    have := eW0 7; have := eW0 8; have := eW0 9; have := eW0 10; have := eW0 11; have := eW0 12; have := eW0 13
    have := eW0 14; have := eZ0 0; have := eZ0 1; have := eZ0 2; have := eZ0 3; have := eZ0 4; have := eZ0 5
    have := eZ0 6; have := eZ0 7; have := eZ0 8; have := eZ0 9; have := eZ0 10; have := eZ0 11
    have := AW0 0; have := AW0 1; have := AW0 2; have := AW0 3; have := AW0 4; have := AW0 5; have := AW0 6
    have := AW0 7; have := AW0 8; have := AW0 9; have := AW0 10; have := AW0 11; have := AW0 12
    have := AW0 13; have := AW0 14
    have := AZ0 0; have := AZ0 1; have := AZ0 2; have := AZ0 3; have := AZ0 4; have := AZ0 5; have := AZ0 6
    have := AZ0 7; have := AZ0 8; have := AZ0 9; have := AZ0 10; have := AZ0 11
    refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
    · exact row3 (AZ0 0) (AZ0 3) (AZ0 6) (by unfold all15; linarith) (by unfold all15; linarith)
        (by unfold all15; linarith)
    · exact row3 (eZ0 0) (eZ0 3) (eZ0 6) (by unfold all15; linarith)
        (by unfold all15; linarith) (by unfold all15; linarith)
    · exact row3 (AW0 0) (AW0 3) (AW0 6) (by unfold all12; linarith) (by unfold all12; linarith)
        (by unfold all12; linarith)
    · exact row3 (eW0 0) (eW0 3) (eW0 6) (by unfold all12; linarith)
        (by unfold all12; linarith) (by unfold all12; linarith)
  · have m1 := mag _ _ 0 4 (zhA 0) (whA 4)
    have m2 := le_mul_w q1 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mag _ _ 3 5 (zhA 3) (whA 5))
    have m3 := mag _ _ 6 10 (zhA 6) (whA 10)
    have m4 := mag' _ _ 0 4 (whA 0) (zhA 4)
    have m5 := le_mul_w q1 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mag' _ _ 3 5 (whA 3) (zhA 5))
    have m6 := mag' _ _ 6 10 (whA 6) (zhA 10)
    have m7 : |(zh 3).val| * |(wh 0).val| ≤ AW 0 * AZ 3 := by
      rw [mul_comm]; exact mag' _ _ 0 3 (whA 0) (zhA 3)
    have m8 := mag' _ _ 3 0 (whA 3) (zhA 0)
    have m9 : |(wh 14).val| * |(zh 0).val| ≤ AZ 0 * AW 14 := by
      rw [mul_comm]; exact mag _ _ 0 14 (zhA 0) (whA 14)
    have m10 : |(wh 12).val| * |(zh 6).val| ≤ AZ 6 * AW 12 := by
      rw [mul_comm]; exact mag _ _ 6 12 (zhA 6) (whA 12)
    have s1 : AZ 0 * (AW 4 + AW 14) + AZ 3 * AW 5 + AZ 6 * (AW 10 + AW 12) ≤ three AZ * all15 AW := by
      have := AW0 0; have := AW0 1; have := AW0 2; have := AW0 3; have := AW0 4; have := AW0 5; have := AW0 6
      have := AW0 7; have := AW0 8; have := AW0 9; have := AW0 10; have := AW0 11; have := AW0 12
      have := AW0 13; have := AW0 14
      exact row3 (AZ0 0) (AZ0 3) (AZ0 6) (by unfold all15; linarith) (by unfold all15; linarith)
        (by unfold all15; linarith)
    have s2' : AW 0 * (AZ 4 + AZ 3) + AW 3 * (AZ 5 + AZ 0) + AW 6 * AZ 10 ≤ three AW * all12 AZ := by
      have := AZ0 0; have := AZ0 1; have := AZ0 2; have := AZ0 3; have := AZ0 4; have := AZ0 5; have := AZ0 6
      have := AZ0 7; have := AZ0 8; have := AZ0 9; have := AZ0 10; have := AZ0 11
      exact row3 (AW0 0) (AW0 3) (AW0 6) (by unfold all12; linarith) (by unfold all12; linarith)
        (by unfold all12; linarith)
    linarith

private lemma adv_third (M : ArithModel) {wh zh : Fin 16 → Float64Val} {qh : Float64Val} {w z eW AW eZ AZ : Fin 16 → ℝ} {q : ℝ}
    (q0 : 0 < q) (q1 : q ≤ 1) (hq : |qh.val - q| ≤ 2 * u * q)
    (we : ∀ i, (wh i).IsFin → |(wh i).val - w i| ≤ eW i) (wA : ∀ i, |w i| ≤ AW i) (whA : ∀ i, |(wh i).val| ≤ AW i)
    (ze : ∀ i, (zh i).IsFin → |(zh i).val - z i| ≤ eZ i) (zA : ∀ i, |z i| ≤ AZ i) (zhA : ∀ i, |(zh i).val| ≤ AZ i)
    (eW0 : ∀ i, 0 ≤ eW i) (eZ0 : ∀ i, 0 ≤ eZ i)
    (f : (advection_pair M wh zh qh 2).IsFin) : AdvBounds M wh zh qh w z eW AW eZ AZ q 2 := by
  unfold AdvBounds
  have u0 := u_nonneg
  have AW0 : ∀ i, 0 ≤ AW i := fun i => (abs_nonneg _).trans (wA i)
  have AZ0 : ∀ i, 0 ≤ AZ i := fun i => (abs_nonneg _).trans (zA i)
  have q0' := q0.le
  -- a product `z_v w_a` and a product `w_v z_a` of samples
  have pz : ∀ v a : Fin 16, (zh v).IsFin → (wh a).IsFin →
      |(zh v).val * (wh a).val - z v * w a| ≤ AZ v * eW a + eZ v * AW a :=
    fun v a hv ha => sample (ze v hv) (zhA v) (we a ha) (wA a)
  have pw : ∀ v a : Fin 16, (wh v).IsFin → (zh a).IsFin →
      |(wh v).val * (zh a).val - w v * z a| ≤ AW v * eZ a + eW v * AZ a :=
    fun v a hv ha => sample (we v hv) (whA v) (ze a ha) (zA a)
  have mag : ∀ (a b : ℝ) (i j : Fin 16), |a| ≤ AZ i → |b| ≤ AW j → |a| * |b| ≤ AZ i * AW j :=
    fun a b i j ha hb => mul_le_mul ha hb (abs_nonneg _) (AZ0 i)
  have mag' : ∀ (a b : ℝ) (i j : Fin 16), |a| ≤ AW i → |b| ≤ AZ j → |a| * |b| ≤ AW i * AZ j :=
    fun a b i j ha hb => mul_le_mul ha hb (abs_nonneg _) (AW0 i)
  simp only [advection_pair, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at f ⊢
  obtain ⟨fa, fb⟩ := sub_rn_isFin_args M f
  obtain ⟨fc, fd⟩ := sub_rn_isFin_args M fa
  obtain ⟨fe, fg⟩ := add_rn_isFin_args M fc
  obtain ⟨f1, f2⟩ := sub_rn_isFin_args M fe
  obtain ⟨fi1, fi2⟩ := sub_rn_isFin_args M fb
  obtain ⟨⟨z0, z3, z6, w7, w8, w11⟩, n1⟩ := along_near M q0' q1 hq f1
  obtain ⟨⟨w0, w3, w6, z7, z8, z11⟩, n2⟩ := along_near M q0' q1 hq f2
  have w12 := (mul_rn_isFin_args M fi1).1
  have w13 := (mul_rn_isFin_args M fi2).1
  have n3 := Near.sub M fb (Near.prod M fi1) (Near.prod M fi2) 1 le_rfl le_rfl (by norm_num) (by norm_num)
  have n5 := Near.sub M fe n1 n2 6 le_rfl le_rfl (by norm_num) (by norm_num)
  have n6 := Near.add M fc n5 (Near.prod M fg) 7 le_rfl (by norm_num) (by norm_num) (by norm_num)
  have n7 := Near.sub M fa n6 (Near.prod M fd) 8 le_rfl (by norm_num) (by norm_num) (by norm_num)
  have n8 := Near.sub M f n7 n3 9 le_rfl (by norm_num) (by norm_num) (by norm_num)
  refine ⟨_, _, n8.mono (by norm_num) (by norm_num) (by norm_num), ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro i hi _ _ h2
    fin_cases i <;> first | assumption | exact absurd hi (by decide) | exact absurd (h2 ⟨trivial, by decide⟩) id
  · intro i hi _ _ h2
    fin_cases i <;> first | assumption | exact absurd hi (by decide) | exact absurd (h2 ⟨trivial, by decide⟩) id
  · have t1 := pz 0 7 (by assumption) (by assumption)
    have t2 := weighted q0' q1 (pz 3 8 (by assumption) (by assumption))
    have t3 := pz 6 11 (by assumption) (by assumption)
    have t4 := pw 0 7 (by assumption) (by assumption)
    have t5 := weighted q0' q1 (pw 3 8 (by assumption) (by assumption))
    have t6 := pw 6 11 (by assumption) (by assumption)
    have t7 := pw 0 6 (by assumption) (by assumption)
    have t8 := pw 6 0 (by assumption) (by assumption)
    have t9 := pz 3 12 (by assumption) (by assumption)
    have t10 := pz 0 13 (by assumption) (by assumption)
    have split : ((zh 0).val * (wh 7).val - q * ((zh 3).val * (wh 8).val) + (zh 6).val * (wh 11).val -
          ((wh 0).val * (zh 7).val - q * ((wh 3).val * (zh 8).val) + (wh 6).val * (zh 11).val) +
          (zh 6).val * (wh 0).val - (wh 6).val * (zh 0).val -
          ((wh 12).val * (zh 3).val - (wh 13).val * (zh 0).val)) - advection_exact w z q 2 =
        ((zh 0).val * (wh 7).val - z 0 * w 7) - q * ((zh 3).val * (wh 8).val - z 3 * w 8)
        + ((zh 6).val * (wh 11).val - z 6 * w 11) - ((wh 0).val * (zh 7).val - w 0 * z 7)
        + q * ((wh 3).val * (zh 8).val - w 3 * z 8) - ((wh 6).val * (zh 11).val - w 6 * z 11)
        + ((wh 0).val * (zh 6).val - w 0 * z 6) - ((wh 6).val * (zh 0).val - w 6 * z 0)
        - ((zh 3).val * (wh 12).val - z 3 * w 12) + ((zh 0).val * (wh 13).val - z 0 * w 13) := by
      simp [advection_exact]; ring
    have bound : |((zh 0).val * (wh 7).val - q * ((zh 3).val * (wh 8).val) + (zh 6).val * (wh 11).val -
          ((wh 0).val * (zh 7).val - q * ((wh 3).val * (zh 8).val) + (wh 6).val * (zh 11).val) +
          (zh 6).val * (wh 0).val - (wh 6).val * (zh 0).val -
          ((wh 12).val * (zh 3).val - (wh 13).val * (zh 0).val)) - advection_exact w z q 2| ≤
        (AZ 0 * (eW 7 + eW 13) + AZ 3 * (eW 8 + eW 12) + AZ 6 * eW 11) +
        (eZ 0 * (AW 7 + AW 13) + eZ 3 * (AW 8 + AW 12) + eZ 6 * AW 11) +
        (AW 0 * (eZ 7 + eZ 6) + AW 3 * eZ 8 + AW 6 * (eZ 11 + eZ 0)) +
        (eW 0 * (AZ 7 + AZ 6) + eW 3 * AZ 8 + eW 6 * (AZ 11 + AZ 0)) := by
      rw [split]
      rw [abs_le] at t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 ⊢
      constructor <;> linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2, t5.1, t5.2, t6.1, t6.2,
        t7.1, t7.2, t8.1, t8.2, t9.1, t9.2, t10.1, t10.2]
    refine bound.trans ?_
    have := eW0 0; have := eW0 1; have := eW0 2; have := eW0 3; have := eW0 4; have := eW0 5; have := eW0 6
    have := eW0 7; have := eW0 8; have := eW0 9; have := eW0 10; have := eW0 11; have := eW0 12; have := eW0 13
    have := eW0 14; have := eZ0 0; have := eZ0 1; have := eZ0 2; have := eZ0 3; have := eZ0 4; have := eZ0 5
    have := eZ0 6; have := eZ0 7; have := eZ0 8; have := eZ0 9; have := eZ0 10; have := eZ0 11
    have := AW0 0; have := AW0 1; have := AW0 2; have := AW0 3; have := AW0 4; have := AW0 5; have := AW0 6
    have := AW0 7; have := AW0 8; have := AW0 9; have := AW0 10; have := AW0 11; have := AW0 12
    have := AW0 13; have := AW0 14
    have := AZ0 0; have := AZ0 1; have := AZ0 2; have := AZ0 3; have := AZ0 4; have := AZ0 5; have := AZ0 6
    have := AZ0 7; have := AZ0 8; have := AZ0 9; have := AZ0 10; have := AZ0 11
    refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
    · exact row3 (AZ0 0) (AZ0 3) (AZ0 6) (by unfold all15; linarith) (by unfold all15; linarith)
        (by unfold all15; linarith)
    · exact row3 (eZ0 0) (eZ0 3) (eZ0 6) (by unfold all15; linarith)
        (by unfold all15; linarith) (by unfold all15; linarith)
    · exact row3 (AW0 0) (AW0 3) (AW0 6) (by unfold all12; linarith) (by unfold all12; linarith)
        (by unfold all12; linarith)
    · exact row3 (eW0 0) (eW0 3) (eW0 6) (by unfold all12; linarith)
        (by unfold all12; linarith) (by unfold all12; linarith)
  · have m1 := mag _ _ 0 7 (zhA 0) (whA 7)
    have m2 := le_mul_w q1 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mag _ _ 3 8 (zhA 3) (whA 8))
    have m3 := mag _ _ 6 11 (zhA 6) (whA 11)
    have m4 := mag' _ _ 0 7 (whA 0) (zhA 7)
    have m5 := le_mul_w q1 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mag' _ _ 3 8 (whA 3) (zhA 8))
    have m6 := mag' _ _ 6 11 (whA 6) (zhA 11)
    have m7 : |(zh 6).val| * |(wh 0).val| ≤ AW 0 * AZ 6 := by
      rw [mul_comm]; exact mag' _ _ 0 6 (whA 0) (zhA 6)
    have m8 := mag' _ _ 6 0 (whA 6) (zhA 0)
    have m9 : |(wh 12).val| * |(zh 3).val| ≤ AZ 3 * AW 12 := by
      rw [mul_comm]; exact mag _ _ 3 12 (zhA 3) (whA 12)
    have m10 : |(wh 13).val| * |(zh 0).val| ≤ AZ 0 * AW 13 := by
      rw [mul_comm]; exact mag _ _ 0 13 (zhA 0) (whA 13)
    have s1 : AZ 0 * (AW 7 + AW 13) + AZ 3 * (AW 8 + AW 12) + AZ 6 * AW 11 ≤ three AZ * all15 AW := by
      have := AW0 0; have := AW0 1; have := AW0 2; have := AW0 3; have := AW0 4; have := AW0 5; have := AW0 6
      have := AW0 7; have := AW0 8; have := AW0 9; have := AW0 10; have := AW0 11; have := AW0 12
      have := AW0 13; have := AW0 14
      exact row3 (AZ0 0) (AZ0 3) (AZ0 6) (by unfold all15; linarith) (by unfold all15; linarith)
        (by unfold all15; linarith)
    have s2' : AW 0 * (AZ 7 + AZ 6) + AW 3 * AZ 8 + AW 6 * (AZ 11 + AZ 0) ≤ three AW * all12 AZ := by
      have := AZ0 0; have := AZ0 1; have := AZ0 2; have := AZ0 3; have := AZ0 4; have := AZ0 5; have := AZ0 6
      have := AZ0 7; have := AZ0 8; have := AZ0 9; have := AZ0 10; have := AZ0 11
      exact row3 (AW0 0) (AW0 3) (AW0 6) (by unfold all12; linarith) (by unfold all12; linarith)
        (by unfold all12; linarith)
    linarith

/-- `advection_pair`. (F2): `eW, AW` and `eZ, AZ` bound the errors and sizes of the samples `wh, zh` of the exact
slots `w, z`. (F3): `qh` is the held `q`. (F1): `c12, c13, c14`.
Then:
1. exactly calculated, `(a1, s a2, s a3) = R [(∇w)^T z - (w·∇) z]`;
2. if a returned number is finite, then every slot that it reads is finite, and it differs from the exact `a_c` by at
   most `A_v(z) e_a(w) + e_v(z) A_a(w) + A_v(w) e_a(z) + e_v(w) A_a(z) + 11 u [A_v(z) A_a(w) + A_v(w) A_a(z)]
   + 2^-1071`. -/
theorem advection_pair.contract (M : ArithModel) {wh zh : Fin 16 → Float64Val} {qh : Float64Val}
    {w z eW AW eZ AZ : Fin 16 → ℝ} {x q s : ℝ}
    (q0 : 0 < q) (q1 : q ≤ 1) (s2 : s ^ 2 = q)
    (hq : |qh.val - q| ≤ 2 * u * q)
    (we : ∀ i, (wh i).IsFin → |(wh i).val - w i| ≤ eW i) (wA : ∀ i, |w i| ≤ AW i) (whA : ∀ i, |(wh i).val| ≤ AW i)
    (ze : ∀ i, (zh i).IsFin → |(zh i).val - z i| ≤ eZ i) (zA : ∀ i, |z i| ≤ AZ i) (zhA : ∀ i, |(zh i).val| ≤ AZ i)
    (eW0 : ∀ i, 0 ≤ eW i) (eZ0 : ∀ i, 0 ≤ eZ i)
    (c12 : w 12 = 2 * x * w 6 - q * w 8 - w 10) (c13 : w 13 = w 9 / q - w 6 - w 7)
    (c14 : w 14 = w 4 + w 2 + w 3) :
    (∀ a : Fin 3, vec s (advection_exact w z q 0) (advection_exact w z q 1) (advection_exact w z q 2) a =
      (∑ b, grad x q s w (w 9 / q) a b * vec s (z 0) (z 3) (z 6) b) -
      (∑ b, grad x q s z (z 9 / q) b a * vec s (w 0) (w 3) (w 6) b)) ∧
    (∀ c, (advection_pair M wh zh qh c).IsFin →
      ((∀ i : Fin 16, i.val < 15 → ¬ (c = 0 ∧ (i = 4 ∨ i = 5 ∨ i = 7 ∨ i = 8 ∨ i = 10 ∨ i = 11 ∨ i = 12))
          → ¬ (c = 1 ∧ (i = 1 ∨ i = 2 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 11 ∨ i = 13))
          → ¬ (c = 2 ∧ (i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 5 ∨ i = 9 ∨ i = 10 ∨ i = 14)) → (wh i).IsFin) ∧
       (∀ i : Fin 16, i.val < 12 → ¬ (c = 0 ∧ (i = 4 ∨ i = 5 ∨ i = 7 ∨ i = 8 ∨ i = 10 ∨ i = 11))
          → ¬ (c = 1 ∧ (i = 1 ∨ i = 2 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 11))
          → ¬ (c = 2 ∧ (i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 5 ∨ i = 9 ∨ i = 10)) → (zh i).IsFin)) ∧
      |(advection_pair M wh zh qh c).val - advection_exact w z q c| ≤
          three AZ * all15 eW + three eZ * all15 AW + three AW * all12 eZ + three eW * all12 AZ
            + 11 * u * (three AZ * all15 AW + three AW * all12 AZ) + (2 : ℝ) ^ (-1071 : ℤ)) := by
  refine ⟨fun a => advection_identity s2 q0.ne' c12 c13 c14 a, fun c f => ?_⟩
  have u0 := u_nonneg
  have eta : (2 : ℝ) ^ (-1071 : ℤ) = 8 * etaMin := by
    rw [etaMin_eq, show (-1071 : ℤ) = 3 + -1074 by norm_num, zpow_add₀ (two_ne_zero' ℝ),
      show (2 : ℝ) ^ (3 : ℤ) = 8 by norm_num]
  have N8 : (1 + 11 * u) * 6 ≤ (8 : ℝ) := by rw [u_eq]; norm_num
  obtain ⟨y, S, near, fins, bounds⟩ : AdvBounds M wh zh qh w z eW AW eZ AZ q c := by
    revert f
    match c with
    | 0 => exact adv_first M q0 q1 hq we wA whA ze zA zhA eW0 eZ0
    | 1 => exact adv_second M q0 q1 hq we wA whA ze zA zhA eW0 eZ0
    | 2 => exact adv_third M q0 q1 hq we wA whA ze zA zhA eW0 eZ0
  refine ⟨fins, ?_⟩
  obtain ⟨hy, hS⟩ := bounds
  rw [eta]
  exact near.err (by norm_num) pow10 (by norm_num) N8 hy hS

/-- The assumptions of `advection_pair.contract` can hold: everything 0 at `q = 1`. -/
example : ∃ (qh : Float64Val) (wh zh : Fin 16 → Float64Val) (w z eW AW eZ AZ : Fin 16 → ℝ) (x q s : ℝ),
    0 < q ∧ q ≤ 1 ∧ s ^ 2 = q ∧ |qh.val - q| ≤ 2 * u * q ∧
    (∀ i, (wh i).IsFin → |(wh i).val - w i| ≤ eW i) ∧ (∀ i, |w i| ≤ AW i) ∧ (∀ i, |(wh i).val| ≤ AW i) ∧
    (∀ i, (zh i).IsFin → |(zh i).val - z i| ≤ eZ i) ∧ (∀ i, |z i| ≤ AZ i) ∧ (∀ i, |(zh i).val| ≤ AZ i) ∧
    (∀ i, 0 ≤ eW i) ∧ (∀ i, 0 ≤ eZ i) ∧
    w 12 = 2 * x * w 6 - q * w 8 - w 10 ∧ w 13 = w 9 / q - w 6 - w 7 ∧ w 14 = w 4 + w 2 + w 3 := by
  refine ⟨float64One, fun _ => float64Zero, fun _ => float64Zero, 0, 0, 0, 0, 0, 0, 0, 1, 1, one_pos, le_rfl,
    by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => le_rfl, fun _ => le_rfl, by simp, by simp, by simp⟩
  · have := u_nonneg
    simp only [val_float64One, sub_self, abs_zero]; positivity
  all_goals simp [val_float64Zero]

/-! ## Norms of vectors -/

/-- A vector of length `n` with the Euclidean norm. -/
noncomputable def vn {n : ℕ} (f : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 f

private lemma vn_norm {n : ℕ} (f : Fin n → ℝ) : ‖vn f‖ = Real.sqrt (∑ i, f i ^ 2) := by
  simp [vn, EuclideanSpace.norm_eq]

private lemma vn_add {n : ℕ} (f g : Fin n → ℝ) : vn (f + g) = vn f + vn g := rfl
private lemma vn_smul {n : ℕ} (c : ℝ) (f : Fin n → ℝ) : vn (c • f) = c • vn f := rfl

private lemma vn_mono {n : ℕ} {f g : Fin n → ℝ} (h : ∀ i, |f i| ≤ g i) : ‖vn f‖ ≤ ‖vn g‖ := by
  rw [vn_norm, vn_norm]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2

private lemma vn_col {n : ℕ} {f : Fin n → ℝ} {c : ℝ} (c0 : 0 ≤ c) (h : ∑ i, f i ^ 2 ≤ c ^ 2) : ‖vn f‖ ≤ c := by
  rw [vn_norm]; exact (Real.sqrt_le_left c0).2 h

private lemma sqrt_eta : Real.sqrt etaMin = (2 : ℝ) ^ (-537 : ℤ) := by
  have e : etaMin = ((2 : ℝ) ^ (-537 : ℤ)) ^ 2 := by
    rw [etaMin_eq, ← zpow_natCast, ← zpow_mul]; norm_num
  rw [e, Real.sqrt_sq (by positivity)]

/-! ## Lower bounds of sums of squares -/

/-- `v ≥ 0`, and `v` is at least `(1 - u)^k t` up to `c` losses of very small numbers. -/
def Low (v : Float64Val) (t : ℝ) (k : ℕ) (c : ℝ) : Prop := 0 ≤ v.val ∧ (1 - u) ^ k * t - c * etaMin ≤ v.val

namespace Low

variable (M : ArithModel) {a b : Float64Val} {s t : ℝ} {k k' K : ℕ} {c c' : ℝ}

lemma sq (f : (M.mul_rn a a).IsFin) : Low (M.mul_rn a a) (a.val ^ 2) 1 (1 / 2) := by
  have h0 : 0 ≤ a.val ^ 2 := sq_nonneg _
  rw [Low, mul_rn_val M f, ← pow_two, pow_one]
  refine ⟨rn_nonneg M h0, ?_⟩
  have := rn_ge M h0
  linarith

lemma add (f : (M.add_rn a b).IsFin) (ha : Low a s k c) (hb : Low b t k' c') (s0 : 0 ≤ s) (t0 : 0 ≤ t)
    (K : ℕ) (h1 : k ≤ K) (h2 : k' ≤ K) (c0 : 0 ≤ c) (c0' : 0 ≤ c') :
    Low (M.add_rn a b) (s + t) (K + 1) (c + c') := by
  have e0 := etaMin_nonneg
  have u1 : (0 : ℝ) ≤ 1 - u := one_sub_u_nonneg
  have h := one_sub_mul_le_add_rn M f (add_nonneg ha.1 hb.1)
  refine ⟨le_trans (mul_nonneg u1 (add_nonneg ha.1 hb.1)) h, le_trans ?_ h⟩
  have a1 := mul_le_mul_of_nonneg_right (one_sub_u_pow_anti h1) s0
  have a2 := mul_le_mul_of_nonneg_right (one_sub_u_pow_anti h2) t0
  have low : (1 - u) ^ K * (s + t) - (c + c') * etaMin ≤ a.val + b.val := by
    have := ha.2; have := hb.2
    have e : (1 - u) ^ K * (s + t) = (1 - u) ^ K * s + (1 - u) ^ K * t := by ring
    linarith
  have m := mul_le_mul_of_nonneg_left low u1
  refine le_trans ?_ m
  have small : (1 - u) * ((c + c') * etaMin) ≤ (c + c') * etaMin :=
    mul_le_of_le_one_left (mul_nonneg (add_nonneg c0 c0') e0) one_sub_u_le_one
  have e : (1 - u) * ((1 - u) ^ K * (s + t) - (c + c') * etaMin) =
      (1 - u) ^ (K + 1) * (s + t) - (1 - u) * ((c + c') * etaMin) := by rw [pow_succ']; ring
  linarith

lemma wmul {qh : Float64Val} {q : ℝ} (f : (M.mul_rn qh b).IsFin) (q0 : 0 ≤ q) (q1 : q ≤ 1)
    (hq : |qh.val - q| ≤ 2 * u * q) (hb : Low b t k c) (t0 : 0 ≤ t) (c0 : 0 ≤ c) :
    Low (M.mul_rn qh b) (q * t) (k + 4) (c + 1 / 2) := by
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  have u1 : (0 : ℝ) ≤ 1 - u := one_sub_u_nonneg
  have u2 : (0 : ℝ) ≤ 1 - 2 * u := by rw [u_eq]; norm_num
  have qlow : (1 - 2 * u) * q ≤ qh.val := by have := (abs_le.1 hq).1; linarith
  have qh0 : 0 ≤ qh.val := le_trans (mul_nonneg u2 q0) qlow
  have p0 : 0 ≤ qh.val * b.val := mul_nonneg qh0 hb.1
  rw [Low, mul_rn_val M f]
  refine ⟨rn_nonneg M p0, le_trans ?_ (rn_ge M p0)⟩
  have h1 : (1 - 2 * u) * q * ((1 - u) ^ k * t - c * etaMin) ≤ qh.val * b.val :=
    le_trans (mul_le_mul_of_nonneg_left hb.2 (mul_nonneg u2 q0)) (mul_le_mul_of_nonneg_right qlow hb.1)
  have h2 := mul_le_mul_of_nonneg_left h1 u1
  have cube : (1 - u) ^ 3 ≤ 1 - 2 * u := by rw [u_eq]; norm_num
  have qt : 0 ≤ (1 - u) ^ (k + 1) * (q * t) := mul_nonneg (pow_nonneg u1 _) (mul_nonneg q0 t0)
  have h3 : (1 - u) ^ (k + 4) * (q * t) ≤ (1 - u) * ((1 - 2 * u) * q * ((1 - u) ^ k * t)) := by
    have m := mul_le_mul_of_nonneg_right cube qt
    have e1 : (1 - u) ^ (k + 4) * (q * t) = (1 - u) ^ 3 * ((1 - u) ^ (k + 1) * (q * t)) := by
      rw [show k + 4 = 3 + (k + 1) by ring, pow_add]; ring
    have e2 : (1 - u) * ((1 - 2 * u) * q * ((1 - u) ^ k * t)) = (1 - 2 * u) * ((1 - u) ^ (k + 1) * (q * t)) := by
      rw [pow_succ]; ring
    rw [e1, e2]; exact m
  have small : (1 - u) * ((1 - 2 * u) * q * (c * etaMin)) ≤ c * etaMin := by
    have w : (1 - 2 * u) * q ≤ 1 := by
      have := mul_le_mul (show 1 - 2 * u ≤ 1 by linarith) q1 q0 zero_le_one
      linarith
    have h := mul_le_of_le_one_left (mul_nonneg c0 e0) w
    exact (mul_le_of_le_one_left (mul_nonneg (mul_nonneg u2 q0) (mul_nonneg c0 e0)) one_sub_u_le_one).trans h
  have e : (1 - u) * ((1 - 2 * u) * q * ((1 - u) ^ k * t - c * etaMin)) =
      (1 - u) * ((1 - 2 * u) * q * ((1 - u) ^ k * t)) - (1 - u) * ((1 - 2 * u) * q * (c * etaMin)) := by ring
  linarith

/-- From the lower bound of the squares to the root. -/
lemma root {v : Float64Val} {N K' : ℝ} (h : Low v (N ^ 2) k c) (N0 : 0 ≤ N) (c0 : 0 ≤ c) (K0 : 0 ≤ K')
    (hK : 1 ≤ (1 - u) ^ k * K' ^ 2) : N ≤ K' * (Real.sqrt v.val + Real.sqrt c * Real.sqrt etaMin) := by
  have e0 := etaMin_nonneg
  have v0 := h.1
  have s : v.val + c * etaMin ≤ (Real.sqrt v.val + Real.sqrt c * Real.sqrt etaMin) ^ 2 := by
    have a := Real.sq_sqrt v0
    have b := Real.sq_sqrt c0
    have d := Real.sq_sqrt e0
    have m : 0 ≤ Real.sqrt v.val * (Real.sqrt c * Real.sqrt etaMin) := by positivity
    have e : (Real.sqrt v.val + Real.sqrt c * Real.sqrt etaMin) ^ 2 = Real.sqrt v.val ^ 2
        + Real.sqrt c ^ 2 * Real.sqrt etaMin ^ 2 + 2 * (Real.sqrt v.val * (Real.sqrt c * Real.sqrt etaMin)) := by
      ring
    rw [e, a, b, d]; linarith
  have low : (1 - u) ^ k * N ^ 2 ≤ v.val + c * etaMin := by have := h.2; linarith
  have key : N ^ 2 ≤ (K' * (Real.sqrt v.val + Real.sqrt c * Real.sqrt etaMin)) ^ 2 := by
    have a := le_mul_of_one_le_left (sq_nonneg N) hK
    have b := mul_le_mul_of_nonneg_left (low.trans s) (sq_nonneg K')
    have e1 : (1 - u) ^ k * K' ^ 2 * N ^ 2 = K' ^ 2 * ((1 - u) ^ k * N ^ 2) := by ring
    have e2 : (K' * (Real.sqrt v.val + Real.sqrt c * Real.sqrt etaMin)) ^ 2 =
        K' ^ 2 * (Real.sqrt v.val + Real.sqrt c * Real.sqrt etaMin) ^ 2 := by ring
    rw [e2]; rw [e1] at a; exact a.trans b
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg K0 (by positivity)) key

end Low

/-! ## `square_norm` -/

/-- `square_norm`. (F2), (F3) as above. Then:
1. exactly calculated `b = A^2 + q (B^2 + C^2)` (`square_norm_exact`);
2. if the result is finite, then the slots 0, 3, 6 are finite, `b ≥ 0` and `|F| ≤ √b (1 + 4 u) + e_v + 2^-536`. -/
theorem square_norm.contract (M : ArithModel) {wh : Fin 16 → Float64Val} {qh : Float64Val} {w eW : Fin 16 → ℝ}
    {q : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1) (hq : |qh.val - q| ≤ 2 * u * q)
    (we : ∀ i, (wh i).IsFin → |(wh i).val - w i| ≤ eW i)
    (f : (square_norm M wh qh).IsFin) :
    ((wh 0).IsFin ∧ (wh 3).IsFin ∧ (wh 6).IsFin) ∧ 0 ≤ (square_norm M wh qh).val ∧
    Real.sqrt (square_norm_exact w q) ≤
      Real.sqrt (square_norm M wh qh).val * (1 + 4 * u) + three eW + (2 : ℝ) ^ (-536 : ℤ) := by
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  unfold square_norm at f ⊢
  obtain ⟨f0, fq⟩ := add_rn_isFin_args M f
  have fs := (mul_rn_isFin_args M fq).2
  obtain ⟨f3, f6⟩ := add_rn_isFin_args M fs
  have h0 := (mul_rn_isFin_args M f0).1
  have h3 := (mul_rn_isFin_args M f3).1
  have h6 := (mul_rn_isFin_args M f6).1
  have l1 := Low.add M fs (Low.sq M f3) (Low.sq M f6) (sq_nonneg _) (sq_nonneg _) 1 le_rfl le_rfl
    (by norm_num) (by norm_num)
  have l2 := Low.wmul M fq q0 q1 hq l1 (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num)
  have l3 := Low.add M f (Low.sq M f0) l2 (sq_nonneg _)
    (mul_nonneg q0 (add_nonneg (sq_nonneg _) (sq_nonneg _))) 6 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  refine ⟨⟨h0, h3, h6⟩, l3.1, ?_⟩
  set b := M.add_rn (M.mul_rn (wh 0) (wh 0))
    (M.mul_rn qh (M.add_rn (M.mul_rn (wh 3) (wh 3)) (M.mul_rn (wh 6) (wh 6)))) with hb
  set s := Real.sqrt q with hs
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have s2 : s ^ 2 = q := Real.sq_sqrt q0
  have s1 : s ≤ 1 := by rw [hs]; exact (Real.sqrt_le_left zero_le_one).2 (by simpa using q1)
  have len : ∀ d0 d3 d6 : ℝ, ‖vn ![d0, s * d3, s * d6]‖ = Real.sqrt (d0 * d0 + q * (d3 * d3 + d6 * d6)) := by
    intro d0 d3 d6
    rw [vn_norm, Fin.sum_univ_three]
    congr 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [← s2]; ring
  have N := Low.root (N := ‖vn ![(wh 0).val, s * (wh 3).val, s * (wh 6).val]‖) (K' := 1 + 4 * u) (v := b)
    (k := 7) (c := 2) (by
      refine ⟨l3.1, le_trans ?_ l3.2⟩
      rw [len, Real.sq_sqrt (add_nonneg (mul_self_nonneg _)
        (mul_nonneg q0 (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))))]
      apply le_of_eq
      ring) (norm_nonneg _) (by norm_num) (by linarith) (by rw [u_eq]; norm_num)
  have dif : ‖vn ![w 0 - (wh 0).val, s * (w 3 - (wh 3).val), s * (w 6 - (wh 6).val)]‖ ≤ three eW := by
    have split : ![w 0 - (wh 0).val, s * (w 3 - (wh 3).val), s * (w 6 - (wh 6).val)] =
        (w 0 - (wh 0).val) • ![1, 0, 0] + (w 3 - (wh 3).val) • ![0, s, 0] + (w 6 - (wh 6).val) • ![0, 0, s] := by
      ext i; fin_cases i <;> simp <;> ring
    have one : ∀ (d : ℝ) (g : Fin 3 → ℝ) (e : ℝ), |d| ≤ e → ∑ i, g i ^ 2 ≤ 1 → ‖d • vn g‖ ≤ e := by
      intro d g e hd hg
      rw [norm_smul, Real.norm_eq_abs]
      have := vn_col (f := g) zero_le_one (by simpa using hg)
      exact (mul_le_of_le_one_right (abs_nonneg _) this).trans hd
    have d : ∀ i, (wh i).IsFin → |w i - (wh i).val| ≤ eW i := fun i h => by rw [abs_sub_comm]; exact we i h
    rw [split, vn_add, vn_add, vn_smul, vn_smul, vn_smul]
    unfold three
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · exact one _ _ _ (d 0 h0) (by simp [Fin.sum_univ_three])
    · refine one _ _ _ (d 3 h3) ?_
      simp [Fin.sum_univ_three, s2, q1]
    · refine one _ _ _ (d 6 h6) ?_
      simp [Fin.sum_univ_three, s2, q1]
  have tri : ‖vn ![w 0, s * w 3, s * w 6]‖ ≤
      ‖vn ![(wh 0).val, s * (wh 3).val, s * (wh 6).val]‖ +
      ‖vn ![w 0 - (wh 0).val, s * (w 3 - (wh 3).val), s * (w 6 - (wh 6).val)]‖ := by
    have e : ![w 0, s * w 3, s * w 6] = ![(wh 0).val, s * (wh 3).val, s * (wh 6).val] +
        ![w 0 - (wh 0).val, s * (w 3 - (wh 3).val), s * (w 6 - (wh 6).val)] := by
      ext i; fin_cases i <;> simp <;> ring
    rw [e, vn_add]; exact norm_add_le _ _
  rw [len] at tri
  unfold square_norm_exact
  have small : (1 + 4 * u) * (Real.sqrt 2 * Real.sqrt etaMin) ≤ (2 : ℝ) ^ (-536 : ℤ) := by
    have two : Real.sqrt 2 ≤ 3 / 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
    rw [sqrt_eta, show (-536 : ℤ) = 1 + -537 by norm_num, zpow_add₀ (two_ne_zero' ℝ), zpow_one]
    have h : (1 + 4 * u) * Real.sqrt 2 ≤ 2 := by
      have := mul_le_mul_of_nonneg_left two (show 0 ≤ 1 + 4 * u by linarith)
      have k : (1 + 4 * u) * (3 / 2) ≤ 2 := by rw [u_eq]; norm_num
      linarith
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  have e : (1 + 4 * u) * (Real.sqrt b.val + Real.sqrt 2 * Real.sqrt etaMin) =
      Real.sqrt b.val * (1 + 4 * u) + (1 + 4 * u) * (Real.sqrt 2 * Real.sqrt etaMin) := by ring
  rw [e] at N
  linarith

/-- The assumptions of `square_norm.contract` can hold, with a finite result. -/
example : ∃ (M : ArithModel) (wh : Fin 16 → Float64Val) (qh : Float64Val) (w eW : Fin 16 → ℝ) (q : ℝ),
    0 ≤ q ∧ q ≤ 1 ∧ |qh.val - q| ≤ 2 * u * q ∧ (∀ i, (wh i).IsFin → |(wh i).val - w i| ≤ eW i) ∧
    (square_norm M wh qh).IsFin := by
  obtain ⟨M⟩ := arith_exists
  refine ⟨M, fun _ => float64Zero, float64One, 0, 0, 1, zero_le_one, le_rfl, ?_, ?_, ?_⟩
  · have := u_nonneg
    simp only [val_float64One, sub_self, abs_zero]; positivity
  · simp [val_float64Zero]
  · have z : M.mul_rn float64Zero float64Zero = float64Zero := mul_rn_zero_left M isFin_float64Zero
    have o : M.mul_rn float64One float64Zero = float64Zero := mul_rn_zero_right M isFin_float64One
    simp only [square_norm, z, add_rn_zero_zero M, o]
    exact isFin_float64Zero

/-! ## The nine entries of the gradient -/

/-- The nine entries `rr, rθ, rφ, θr, θθ, θφ, φr, φθ, φφ` of `R ∇F`. -/
def entries (x q s : ℝ) (F : Fin 16 → ℝ) : Fin 9 → ℝ :=
  ![F 1, s * F 4, s * F 7, -s * (F 2 + F 3), x * F 3 + F 0 - q * F 5, x * F 6 - q * F 8, s * (F 15 - F 6),
    F 10 - x * F 6, F 11 + F 0 + x * F 3]

/-- The entries are those of `grad` with `∂_φ A / q` in slot 15. -/
theorem entries_grad (x q s : ℝ) (F : Fin 16 → ℝ) :
    ∑ a, ∑ b, grad x q s F (F 15) a b ^ 2 = ∑ k, entries x q s F k ^ 2 := by
  simp [grad, entries, Fin.sum_univ_three, Fin.sum_univ_succ] <;> ring

/-- Exactly calculated, `b` is the sum of the squares of all nine entries. -/
theorem gradient_square_identity (F : Fin 16 → ℝ) {x q s : ℝ} (s2 : s ^ 2 = q) :
    ∑ a, ∑ b, grad x q s F (F 15) a b ^ 2 = gradient_square_exact F x q := by
  subst s2
  simp [grad, gradient_square_exact, Fin.sum_univ_three] <;> ring

/-- The sum of the absolute values over the twelve slots that are read, `e` with its weights. -/
def twelve (e : Fin 16 → ℝ) : ℝ :=
  e 0 + e 1 + e 2 + e 3 + e 4 + e 5 + e 6 + e 7 + e 8 + e 10 + e 11 + e 15

/-- The columns of the twelve slots, with absolute values. -/
def column (x q s : ℝ) : Fin 16 → Fin 9 → ℝ :=
  ![![0, 0, 0, 0, 1, 0, 0, 0, 1], ![1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, s, 0, 0, 0, 0, 0],
    ![0, 0, 0, s, x, 0, 0, 0, x], ![0, s, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, q, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, x, s, x, 0], ![0, 0, s, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, q, 0, 0, 0],
    0, ![0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1], 0, 0, 0, ![0, 0, 0, 0, 0, 0, s, 0, 0]]

/-- The nine entries with all signs `+`: a bound of the entries. -/
def absum (x q s : ℝ) (A : Fin 16 → ℝ) : Fin 9 → ℝ :=
  ![A 1, s * A 4, s * A 7, s * (A 2 + A 3), x * A 3 + A 0 + q * A 5, x * A 6 + q * A 8, s * (A 15 + A 6),
    A 10 + x * A 6, A 11 + A 0 + x * A 3]

/-- A slot enters the nine entries with a column of length at most `√2`. -/
private lemma absum_norm {x q s : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) (q_def : q = 1 - x ^ 2) (s2 : s ^ 2 = q)
    {A : Fin 16 → ℝ} (A0 : ∀ i, 0 ≤ A i) : ‖vn (absum x q s A)‖ ≤ Real.sqrt 2 * twelve A := by
  have r : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have r0 : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have xx : x ^ 2 ≤ 1 := by nlinarith
  have q0 : 0 ≤ q := by rw [q_def]; linarith
  have q1 : q ≤ 1 := by rw [q_def]; nlinarith [sq_nonneg x]
  have qq : q ^ 2 ≤ 1 := by nlinarith
  have one : ∀ (a : ℝ) (i : Fin 16), 0 ≤ a → ∑ k, column x q s i k ^ 2 ≤ 2 →
      ‖a • vn (column x q s i)‖ ≤ Real.sqrt 2 * a := by
    intro a i a0 h
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg a0, mul_comm]
    exact mul_le_mul_of_nonneg_right (vn_col r0 (by rw [r]; exact h)) a0
  have split : absum x q s A = A 0 • column x q s 0 + A 1 • column x q s 1 + A 2 • column x q s 2
      + A 3 • column x q s 3 + A 4 • column x q s 4 + A 5 • column x q s 5 + A 6 • column x q s 6
      + A 7 • column x q s 7 + A 8 • column x q s 8 + A 10 • column x q s 10 + A 11 • column x q s 11
      + A 15 • column x q s 15 := by
    ext k; fin_cases k <;> simp [absum, column] <;> ring
  rw [split]
  simp only [vn_add, vn_smul]
  have e : Real.sqrt 2 * twelve A = Real.sqrt 2 * A 0 + Real.sqrt 2 * A 1 + Real.sqrt 2 * A 2
      + Real.sqrt 2 * A 3 + Real.sqrt 2 * A 4 + Real.sqrt 2 * A 5 + Real.sqrt 2 * A 6 + Real.sqrt 2 * A 7
      + Real.sqrt 2 * A 8 + Real.sqrt 2 * A 10 + Real.sqrt 2 * A 11 + Real.sqrt 2 * A 15 := by
    unfold twelve; ring
  rw [e]
  have norms : ∀ i : Fin 16, ∑ k, column x q s i k ^ 2 ≤ 2 := by
    intro i
    fin_cases i <;> simp [column, Fin.sum_univ_succ] <;> nlinarith
  iterate 11 refine (norm_add_le _ _).trans (add_le_add ?_ (one _ _ (A0 _) (norms _)))
  exact one _ _ (A0 _) (norms _)

private lemma entries_le {x q s : ℝ} (x0 : 0 ≤ x) (q0 : 0 ≤ q) (s0 : 0 ≤ s) (d : Fin 16 → ℝ) (k : Fin 9) :
    |entries x q s d k| ≤ absum x q s (fun i => |d i|) k := by
  have m : ∀ (c v : ℝ), 0 ≤ c → |c * v| = c * |v| := fun c v c0 => by rw [abs_mul, abs_of_nonneg c0]
  match k with
  | 0 => exact le_of_eq rfl
  | 1 => change |s * d 4| ≤ s * |d 4|; exact le_of_eq (m s _ s0)
  | 2 => change |s * d 7| ≤ s * |d 7|; exact le_of_eq (m s _ s0)
  | 3 =>
    change |-s * (d 2 + d 3)| ≤ s * (|d 2| + |d 3|)
    rw [neg_mul, abs_neg, m s _ s0]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) s0
  | 4 =>
    change |x * d 3 + d 0 - q * d 5| ≤ x * |d 3| + |d 0| + q * |d 5|
    rw [← m x _ x0, ← m q _ q0]
    exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  | 5 =>
    change |x * d 6 - q * d 8| ≤ x * |d 6| + q * |d 8|
    rw [← m x _ x0, ← m q _ q0]
    exact abs_sub _ _
  | 6 =>
    change |s * (d 15 - d 6)| ≤ s * (|d 15| + |d 6|)
    rw [m s _ s0]
    exact mul_le_mul_of_nonneg_left (abs_sub _ _) s0
  | 7 =>
    change |d 10 - x * d 6| ≤ |d 10| + x * |d 6|
    rw [← m x _ x0]
    exact abs_sub _ _
  | 8 =>
    change |d 11 + d 0 + x * d 3| ≤ |d 11| + |d 0| + x * |d 3|
    rw [← m x _ x0]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)

private lemma entries_add (x q s : ℝ) (a b : Fin 16 → ℝ) :
    entries x q s (a + b) = entries x q s a + entries x q s b := by
  ext k; fin_cases k <;> simp [entries] <;> ring

private lemma absum_mono {x q s : ℝ} (x0 : 0 ≤ x) (q0 : 0 ≤ q) (s0 : 0 ≤ s) {a b : Fin 16 → ℝ}
    (h : ∀ i ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 15] : List (Fin 16)), a i ≤ b i) (k : Fin 9) :
    absum x q s a k ≤ absum x q s b k := by
  simp only [List.forall_mem_cons] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h10, h11, h15, -⟩ := h
  have mx : ∀ {c d : ℝ}, c ≤ d → x * c ≤ x * d := fun h => mul_le_mul_of_nonneg_left h x0
  have mq : ∀ {c d : ℝ}, c ≤ d → q * c ≤ q * d := fun h => mul_le_mul_of_nonneg_left h q0
  have ms : ∀ {c d : ℝ}, c ≤ d → s * c ≤ s * d := fun h => mul_le_mul_of_nonneg_left h s0
  match k with
  | 0 => exact h1
  | 1 => exact ms h4
  | 2 => exact ms h7
  | 3 => exact ms (add_le_add h2 h3)
  | 4 => exact add_le_add (add_le_add (mx h3) h0) (mq h5)
  | 5 => exact add_le_add (mx h6) (mq h8)
  | 6 => exact ms (add_le_add h15 h6)
  | 7 => exact add_le_add h10 (mx h6)
  | 8 => exact add_le_add (add_le_add h11 h0) (mx h3)

/-! ## The linear forms -/

/-- The rounded linear forms: each with at most 5 roundings and one loss from each product with `x` or `q`. -/
private lemma forms (M : ArithModel) {wh : Fin 16 → Float64Val} {xh qh : Float64Val} {x q : ℝ}
    (x0 : 0 ≤ x) (x1 : x ≤ 1) (q0 : 0 ≤ q) (q1 : q ≤ 1)
    (hx : |xh.val - x| ≤ 2 * u * x) (hq : |qh.val - q| ≤ 2 * u * q) :
    ((L1 M wh).IsFin → ((wh 2).IsFin ∧ (wh 3).IsFin) ∧
      Near (L1 M wh) ((wh 2).val + (wh 3).val) (|(wh 2).val| + |(wh 3).val|) 1 0) ∧
    ((L2 M wh).IsFin → ((wh 15).IsFin ∧ (wh 6).IsFin) ∧
      Near (L2 M wh) ((wh 15).val - (wh 6).val) (|(wh 15).val| + |(wh 6).val|) 1 0) ∧
    ((L3 M wh xh qh).IsFin → ((wh 3).IsFin ∧ (wh 0).IsFin ∧ (wh 5).IsFin) ∧
      Near (L3 M wh xh qh) (x * (wh 3).val + (wh 0).val - q * (wh 5).val)
        (x * |(wh 3).val| + |(wh 0).val| + q * |(wh 5).val|) 5 1) ∧
    ((L4 M wh xh qh).IsFin → ((wh 6).IsFin ∧ (wh 8).IsFin) ∧
      Near (L4 M wh xh qh) (x * (wh 6).val - q * (wh 8).val) (x * |(wh 6).val| + q * |(wh 8).val|) 4 1) ∧
    ((L5 M wh xh).IsFin → ((wh 10).IsFin ∧ (wh 6).IsFin) ∧
      Near (L5 M wh xh) ((wh 10).val - x * (wh 6).val) (|(wh 10).val| + x * |(wh 6).val|) 4 (1 / 2)) ∧
    ((L6 M wh xh).IsFin → ((wh 11).IsFin ∧ (wh 0).IsFin ∧ (wh 3).IsFin) ∧
      Near (L6 M wh xh) ((wh 11).val + (wh 0).val + x * (wh 3).val)
        (|(wh 11).val| + |(wh 0).val| + x * |(wh 3).val|) 4 (1 / 2)) := by
  have X : ∀ i, (M.mul_rn xh (wh i)).IsFin → (wh i).IsFin ∧
      Near (M.mul_rn xh (wh i)) (x * (wh i).val) (x * |(wh i).val|) 3 (1 / 2) := by
    intro i f
    refine ⟨(mul_rn_isFin_args M f).2, ?_⟩
    have h := Near.wmul M f x0 x1 hx (Near.atom (wh i)) le_rfl
    exact h.mono (by norm_num) (by norm_num) (by norm_num)
  have Q : ∀ i, (M.mul_rn qh (wh i)).IsFin → (wh i).IsFin ∧
      Near (M.mul_rn qh (wh i)) (q * (wh i).val) (q * |(wh i).val|) 3 (1 / 2) := by
    intro i f
    refine ⟨(mul_rn_isFin_args M f).2, ?_⟩
    have h := Near.wmul M f q0 q1 hq (Near.atom (wh i)) le_rfl
    exact h.mono (by norm_num) (by norm_num) (by norm_num)
  refine ⟨fun f => ?_, fun f => ?_, fun f => ?_, fun f => ?_, fun f => ?_, fun f => ?_⟩
  · unfold L1 at f ⊢
    have h := Near.add M f (Near.atom (wh 2)) (Near.atom (wh 3)) 0 le_rfl le_rfl le_rfl le_rfl
    exact ⟨add_rn_isFin_args M f, h.mono le_rfl (by norm_num) (by norm_num)⟩
  · unfold L2 at f ⊢
    have h := Near.sub M f (Near.atom (wh 15)) (Near.atom (wh 6)) 0 le_rfl le_rfl le_rfl le_rfl
    exact ⟨sub_rn_isFin_args M f, h.mono le_rfl (by norm_num) (by norm_num)⟩
  · unfold L3 at f ⊢
    obtain ⟨fa, fb⟩ := sub_rn_isFin_args M f
    obtain ⟨fm, f0⟩ := add_rn_isFin_args M fa
    obtain ⟨h3, n3⟩ := X 3 fm
    obtain ⟨h5, n5⟩ := Q 5 fb
    have a := Near.add M fa n3 (Near.atom (wh 0)) 3 le_rfl (by norm_num) (by norm_num) le_rfl
    have b := Near.sub M f a n5 4 le_rfl (by norm_num) (by norm_num) (by norm_num)
    exact ⟨⟨h3, f0, h5⟩, b.mono le_rfl (by norm_num) (by norm_num)⟩
  · unfold L4 at f ⊢
    obtain ⟨fa, fb⟩ := sub_rn_isFin_args M f
    obtain ⟨h6, n6⟩ := X 6 fa
    obtain ⟨h8, n8⟩ := Q 8 fb
    have b := Near.sub M f n6 n8 3 le_rfl le_rfl (by norm_num) (by norm_num)
    exact ⟨⟨h6, h8⟩, b.mono le_rfl (by norm_num) (by norm_num)⟩
  · unfold L5 at f ⊢
    obtain ⟨fa, fb⟩ := sub_rn_isFin_args M f
    obtain ⟨h6, n6⟩ := X 6 fb
    have b := Near.sub M f (Near.atom (wh 10)) n6 3 (by norm_num) le_rfl le_rfl (by norm_num)
    exact ⟨⟨fa, h6⟩, b.mono le_rfl (by norm_num) (by norm_num)⟩
  · unfold L6 at f ⊢
    obtain ⟨fa, fb⟩ := add_rn_isFin_args M f
    obtain ⟨f11, f0⟩ := add_rn_isFin_args M fa
    obtain ⟨h3, n3⟩ := X 3 fb
    have a := Near.add M fa (Near.atom (wh 11)) (Near.atom (wh 0)) 0 le_rfl le_rfl le_rfl le_rfl
    have b := Near.add M f a n3 3 (by norm_num) le_rfl (by norm_num) (by norm_num)
    exact ⟨⟨f11, f0, h3⟩, b.mono le_rfl (by norm_num) (by norm_num)⟩

/-! ## `gradient_square` -/

/-- `gradient_square`. (F2), (F3) as above; `w 15` is the exact `∂_φ A / q`. Then:
1. exactly calculated, `b = R^2 |∇F|^2`, the sum of the squares of all nine entries;
2. if the result is finite, then the twelve slots are finite, `b ≥ 0`, and
   `R |∇F| ≤ √b (1 + 7 u) + √2 Σ (e_i + 6 u A_i) + 2^-535`. -/
theorem gradient_square.contract (M : ArithModel) {wh : Fin 16 → Float64Val} {xh qh : Float64Val}
    {w eW AW : Fin 16 → ℝ} {x q s : ℝ}
    (x0 : 0 ≤ x) (x1 : x ≤ 1) (q_def : q = 1 - x ^ 2) (s0 : 0 ≤ s) (s2 : s ^ 2 = q)
    (hx : |xh.val - x| ≤ 2 * u * x) (hq : |qh.val - q| ≤ 2 * u * q)
    (we : ∀ i, (wh i).IsFin → |(wh i).val - w i| ≤ eW i) (whA : ∀ i, |(wh i).val| ≤ AW i) :
    (∑ a, ∑ b, grad x q s w (w 15) a b ^ 2 = gradient_square_exact w x q) ∧
    ((gradient_square M wh xh qh).IsFin →
      (∀ i ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 15] : List (Fin 16)), (wh i).IsFin) ∧
      0 ≤ (gradient_square M wh xh qh).val ∧
      Real.sqrt (∑ a, ∑ b, grad x q s w (w 15) a b ^ 2) ≤
        Real.sqrt (gradient_square M wh xh qh).val * (1 + 7 * u)
          + Real.sqrt 2 * (twelve eW + 6 * u * twelve AW) + (2 : ℝ) ^ (-535 : ℤ)) := by
  refine ⟨gradient_square_identity w s2, fun f => ?_⟩
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  have q0 : 0 ≤ q := by rw [q_def]; nlinarith
  have q1 : q ≤ 1 := by rw [q_def]; nlinarith [sq_nonneg x]
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := forms M (wh := wh) x0 x1 q0 q1 hx hq
  set l1 := L1 M wh with h1
  set l2 := L2 M wh with h2
  set l3 := L3 M wh xh qh with h3
  set l4 := L4 M wh xh qh with h4
  set l5 := L5 M wh xh with h5
  set l6 := L6 M wh xh with h6
  simp only [gradient_square, _square] at f ⊢
  rw [← h1, ← h2, ← h3, ← h4, ← h5, ← h6] at f ⊢
  obtain ⟨f5, s6⟩ := add_rn_isFin_args M f
  obtain ⟨f4, s5⟩ := add_rn_isFin_args M f5
  obtain ⟨f3, s4⟩ := add_rn_isFin_args M f4
  obtain ⟨f2, s3⟩ := add_rn_isFin_args M f3
  obtain ⟨sw1, fq⟩ := add_rn_isFin_args M f2
  have fi := (mul_rn_isFin_args M fq).2
  obtain ⟨fi2, sl2⟩ := add_rn_isFin_args M fi
  obtain ⟨fi1, sl1⟩ := add_rn_isFin_args M fi2
  obtain ⟨sw4, sw7⟩ := add_rn_isFin_args M fi1
  have c1 := n1 (mul_rn_isFin_args M sl1).1
  have c2 := n2 (mul_rn_isFin_args M sl2).1
  have c3 := n3 (mul_rn_isFin_args M s3).1
  have c4 := n4 (mul_rn_isFin_args M s4).1
  have c5 := n5 (mul_rn_isFin_args M s5).1
  have c6 := n6 (mul_rn_isFin_args M s6).1
  have F1 := (mul_rn_isFin_args M sw1).1
  have F4 := (mul_rn_isFin_args M sw4).1
  have F7 := (mul_rn_isFin_args M sw7).1
  have fin : ∀ i ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 15] : List (Fin 16)), (wh i).IsFin := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨c3.1.2.1, F1, c1.1.1, c1.1.2, F4, c3.1.2.2, c2.1.2, F7, c4.1.2, c5.1.1, c6.1.1, c2.1.1⟩
  -- the lower bound of the sum of squares
  have i1 := Low.add M fi1 (Low.sq M sw4) (Low.sq M sw7) (sq_nonneg _) (sq_nonneg _) 1 le_rfl le_rfl
    (by norm_num) (by norm_num)
  have i2 := Low.add M fi2 i1 (Low.sq M sl1) (by positivity) (sq_nonneg _) 2 le_rfl (by norm_num)
    (by norm_num) (by norm_num)
  have i3 := Low.add M fi i2 (Low.sq M sl2) (by positivity) (sq_nonneg _) 3 le_rfl (by norm_num)
    (by norm_num) (by norm_num)
  have qi := Low.wmul M fq q0 q1 hq i3 (by positivity) (by norm_num)
  have b1 := Low.add M f2 (Low.sq M sw1) qi (sq_nonneg _) (mul_nonneg q0 (by positivity)) 8 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have t1 := add_nonneg (sq_nonneg (wh 1).val) (mul_nonneg q0 (show 0 ≤ (wh 4).val ^ 2 + (wh 7).val ^ 2
    + l1.val ^ 2 + l2.val ^ 2 by positivity))
  have b2 := Low.add M f3 b1 (Low.sq M s3) t1 (sq_nonneg _) 9 le_rfl (by norm_num) (by norm_num) (by norm_num)
  have t2 := add_nonneg t1 (sq_nonneg l3.val)
  have b3 := Low.add M f4 b2 (Low.sq M s4) t2 (sq_nonneg _) 10 le_rfl (by norm_num) (by norm_num) (by norm_num)
  have t3 := add_nonneg t2 (sq_nonneg l4.val)
  have b4 := Low.add M f5 b3 (Low.sq M s5) t3 (sq_nonneg _) 11 le_rfl (by norm_num) (by norm_num) (by norm_num)
  have t4 := add_nonneg t3 (sq_nonneg l5.val)
  have b5 := Low.add M f b4 (Low.sq M s6) t4 (sq_nonneg _) 12 le_rfl (by norm_num) (by norm_num) (by norm_num)
  refine ⟨fin, b5.1, ?_⟩
  set b := M.add_rn (M.add_rn (M.add_rn (M.add_rn (M.add_rn (M.mul_rn (wh 1) (wh 1)) (M.mul_rn qh
    (M.add_rn (M.add_rn (M.add_rn (M.mul_rn (wh 4) (wh 4)) (M.mul_rn (wh 7) (wh 7))) (M.mul_rn l1 l1))
      (M.mul_rn l2 l2)))) (M.mul_rn l3 l3)) (M.mul_rn l4 l4)) (M.mul_rn l5 l5)) (M.mul_rn l6 l6) with hb
  -- the computed vector
  set Vh : Fin 9 → ℝ := ![(wh 1).val, s * (wh 4).val, s * (wh 7).val, -s * l1.val, l3.val, l4.val,
    s * l2.val, l5.val, l6.val] with hVh
  have square : ‖vn Vh‖ ^ 2 = (wh 1).val ^ 2 + q * ((wh 4).val ^ 2 + (wh 7).val ^ 2 + l1.val ^ 2 + l2.val ^ 2)
      + l3.val ^ 2 + l4.val ^ 2 + l5.val ^ 2 + l6.val ^ 2 := by
    rw [vn_norm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp [hVh, Fin.sum_univ_succ]
    rw [← s2]; ring
  have N := Low.root (N := ‖vn Vh‖) (K' := 1 + 7 * u) (v := b) (k := 13) (c := 5)
    ⟨b5.1, by rw [square]; exact le_trans (le_of_eq (by norm_num)) b5.2⟩ (norm_nonneg _) (by norm_num)
    (by linarith) (by rw [u_eq]; norm_num)
  -- the rounding of the linear forms
  set wv : Fin 16 → ℝ := fun i => (wh i).val with hwv
  have m5 : (1 + u) ^ 5 ≤ 1 + 6 * u := by rw [u_eq]; norm_num
  have two : (1 + 6 * u) * 1 ≤ (2 : ℝ) := by rw [u_eq]; norm_num
  have err : ∀ (v : Float64Val) (y S : ℝ) (k : ℕ) (n : ℝ), Near v y S k n → k ≤ 5 → 0 ≤ n → n ≤ 1 →
      |v.val - y| ≤ 6 * u * S + 2 * etaMin := by
    intro v y S k n h hk n0 n1'
    have h' := (h.mono hk n1' n0).err (E := y) (P := 0) (T := S) (c := 6) (N := 2) zero_le_one m5
      (by norm_num) two (by simp) le_rfl
    linarith
  have err0 : ∀ (v : Float64Val) (y S : ℝ), Near v y S 1 0 → |v.val - y| ≤ 6 * u * S := by
    intro v y S h
    have h' := (h.mono (show 1 ≤ 5 by norm_num) le_rfl le_rfl).err (E := y) (P := 0) (T := S) (c := 6) (N := 0)
      le_rfl m5 (by norm_num) (by simp) (by simp) le_rfl
    linarith
  have d1 := err0 _ _ _ c1.2
  have d2 := err0 _ _ _ c2.2
  have d3 := err _ _ _ _ _ c3.2 le_rfl zero_le_one le_rfl
  have d4 := err _ _ _ _ _ c4.2 (by norm_num) zero_le_one le_rfl
  have d5 := err _ _ _ _ _ c5.2 (by norm_num) (by norm_num) (by norm_num)
  have d6 := err _ _ _ _ _ c6.2 (by norm_num) (by norm_num) (by norm_num)
  set E : Fin 9 → ℝ := ![0, 0, 0, 0, 1, 1, 0, 1, 1] with hE
  have delta : ‖vn (entries x q s wv - Vh)‖ ≤
      6 * u * (Real.sqrt 2 * twelve AW) + 2 * etaMin * 2 := by
    have AW0 : ∀ i, 0 ≤ AW i := fun i => (abs_nonneg _).trans (whA i)
    have comp : ∀ k, |(entries x q s wv - Vh) k| ≤
        (6 * u) * absum x q s (fun i => |wv i|) k + (2 * etaMin) * E k := by
      have sm : ∀ (a b c : ℝ), |a - b| ≤ 6 * u * c → |s * a - s * b| ≤ 6 * u * (s * c) := by
        intro a b c h
        rw [← mul_sub, abs_mul, abs_of_nonneg s0]
        exact le_trans (mul_le_mul_of_nonneg_left h s0) (le_of_eq (by ring))
      intro k
      have own : ∀ a c : ℝ, 0 ≤ c → |a - a| ≤ 6 * u * c + 2 * etaMin * 0 := by
        intro a c c0
        rw [sub_self, abs_zero, mul_zero, add_zero]
        exact mul_nonneg (mul_nonneg (by norm_num) u0) c0
      match k with
      | 0 => exact own (wh 1).val _ (abs_nonneg _)
      | 1 => exact own (s * (wh 4).val) _ (mul_nonneg s0 (abs_nonneg _))
      | 2 => exact own (s * (wh 7).val) _ (mul_nonneg s0 (abs_nonneg _))
      | 3 =>
        change |-s * ((wh 2).val + (wh 3).val) - -s * l1.val| ≤
          6 * u * (s * (|(wh 2).val| + |(wh 3).val|)) + 2 * etaMin * 0
        rw [mul_zero, add_zero, show -s * ((wh 2).val + (wh 3).val) - -s * l1.val =
          s * l1.val - s * ((wh 2).val + (wh 3).val) by ring]
        exact sm _ _ _ d1
      | 4 =>
        change |x * (wh 3).val + (wh 0).val - q * (wh 5).val - l3.val| ≤
          6 * u * (x * |(wh 3).val| + |(wh 0).val| + q * |(wh 5).val|) + 2 * etaMin * 1
        rw [abs_sub_comm, mul_one]; exact d3
      | 5 =>
        change |x * (wh 6).val - q * (wh 8).val - l4.val| ≤
          6 * u * (x * |(wh 6).val| + q * |(wh 8).val|) + 2 * etaMin * 1
        rw [abs_sub_comm, mul_one]; exact d4
      | 6 =>
        change |s * ((wh 15).val - (wh 6).val) - s * l2.val| ≤
          6 * u * (s * (|(wh 15).val| + |(wh 6).val|)) + 2 * etaMin * 0
        rw [mul_zero, add_zero, abs_sub_comm]; exact sm _ _ _ d2
      | 7 =>
        change |(wh 10).val - x * (wh 6).val - l5.val| ≤
          6 * u * (|(wh 10).val| + x * |(wh 6).val|) + 2 * etaMin * 1
        rw [abs_sub_comm, mul_one]; exact d5
      | 8 =>
        change |(wh 11).val + (wh 0).val + x * (wh 3).val - l6.val| ≤
          6 * u * (|(wh 11).val| + |(wh 0).val| + x * |(wh 3).val|) + 2 * etaMin * 1
        rw [abs_sub_comm, mul_one]; exact d6
    have h := vn_mono comp
    refine h.trans ?_
    have u6 : (0 : ℝ) ≤ 6 * u := mul_nonneg (by norm_num) u0
    have eta2 : (0 : ℝ) ≤ 2 * etaMin := mul_nonneg (by norm_num) e0
    change ‖vn ((6 * u) • absum x q s (fun i => |wv i|) + (2 * etaMin) • E)‖ ≤ _
    rw [vn_add, vn_smul, vn_smul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_of_nonneg u6]
      refine mul_le_mul_of_nonneg_left ?_ u6
      refine le_trans (vn_mono fun k => ?_) (absum_norm x0 x1 q_def s2 AW0)
      have nn : 0 ≤ absum x q s (fun i => |wv i|) k := le_trans (abs_nonneg _) (entries_le x0 q0 s0 wv k)
      rw [abs_of_nonneg nn]
      exact absum_mono x0 q0 s0 (fun i _ => whA i) k
    · rw [norm_smul, Real.norm_of_nonneg eta2]
      refine mul_le_mul_of_nonneg_left (vn_col (by norm_num) ?_) eta2
      simp [hE, Fin.sum_univ_succ] <;> norm_num
  -- the errors of the samples
  have eW0 : ∀ i ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 15] : List (Fin 16)), |w i - wv i| ≤ eW i :=
    fun i hi => by rw [abs_sub_comm]; exact we i (fin i hi)
  set eC : Fin 16 → ℝ := fun i => max (eW i) 0 with heC
  have samples : ‖vn (entries x q s (w - wv))‖ ≤ Real.sqrt 2 * twelve eW := by
    have eC0 : ∀ i, 0 ≤ eC i := fun i => le_max_right _ _
    have same : twelve eC = twelve eW := by
      have h : ∀ i ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 15] : List (Fin 16)), eC i = eW i :=
        fun i hi => max_eq_left ((abs_nonneg _).trans (eW0 i hi))
      simp only [List.forall_mem_cons] at h
      obtain ⟨h0, h1', h2', h3', h4', h5', h6', h7', h8', h10, h11, h15, -⟩ := h
      unfold twelve
      rw [h0, h1', h2', h3', h4', h5', h6', h7', h8', h10, h11, h15]
    rw [← same]
    refine le_trans (vn_mono fun k => (entries_le x0 q0 s0 _ k).trans ?_) (absum_norm x0 x1 q_def s2 eC0)
    exact absum_mono x0 q0 s0 (fun i hi => le_trans (eW0 i hi) (le_max_left _ _)) k
  have tri : ‖vn (entries x q s w)‖ ≤
      ‖vn (entries x q s (w - wv))‖ + ‖vn (entries x q s wv - Vh)‖ + ‖vn Vh‖ := by
    have e : entries x q s w = entries x q s (w - wv) + (entries x q s wv - Vh) + Vh := by
      have h := entries_add x q s (w - wv) wv
      rw [sub_add_cancel] at h
      rw [h]; abel
    rw [e, vn_add, vn_add]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  rw [entries_grad, ← vn_norm (entries x q s w)]
  have small : (1 + 7 * u) * (Real.sqrt 5 * Real.sqrt etaMin) + 2 * etaMin * 2 ≤ (2 : ℝ) ^ (-535 : ℤ) := by
    have five : Real.sqrt 5 ≤ 9 / 4 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
    have eta : etaMin = (2 : ℝ) ^ (-537 : ℤ) * (2 : ℝ) ^ (-537 : ℤ) := by
      rw [etaMin_eq, ← zpow_add₀ (two_ne_zero' ℝ)]; norm_num
    have tiny : (2 : ℝ) ^ (-537 : ℤ) ≤ 1 / 16 := by
      have h : (2 : ℝ) ^ (-537 : ℤ) ≤ 2 ^ (-4 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
      exact h.trans (by norm_num)
    rw [sqrt_eta, show (-535 : ℤ) = 2 + -537 by norm_num, zpow_add₀ (two_ne_zero' ℝ),
      show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num, eta]
    set r := (2 : ℝ) ^ (-537 : ℤ) with hr
    have r0 : 0 ≤ r := by positivity
    have a : (1 + 7 * u) * Real.sqrt 5 ≤ 7 / 2 := by
      have := mul_le_mul_of_nonneg_left five (show 0 ≤ 1 + 7 * u by linarith)
      have k : (1 + 7 * u) * (9 / 4) ≤ 7 / 2 := by rw [u_eq]; norm_num
      linarith
    have a' := mul_le_mul_of_nonneg_right a r0
    have c : r * r ≤ 1 / 16 * r := mul_le_mul_of_nonneg_right tiny r0
    linarith
  have e : (1 + 7 * u) * (Real.sqrt b.val + Real.sqrt 5 * Real.sqrt etaMin) =
      Real.sqrt b.val * (1 + 7 * u) + (1 + 7 * u) * (Real.sqrt 5 * Real.sqrt etaMin) := by ring
  rw [e] at N
  have e2 : Real.sqrt 2 * (twelve eW + 6 * u * twelve AW) =
      Real.sqrt 2 * twelve eW + 6 * u * (Real.sqrt 2 * twelve AW) := by ring
  rw [e2]
  linarith

/-- The assumptions of `gradient_square.contract` can hold: everything 0 at `x = 0`, `q = s = 1`. -/
example : ∃ (wh : Fin 16 → Float64Val) (xh qh : Float64Val) (w eW AW : Fin 16 → ℝ) (x q s : ℝ),
    0 ≤ x ∧ x ≤ 1 ∧ q = 1 - x ^ 2 ∧ 0 ≤ s ∧ s ^ 2 = q ∧ |xh.val - x| ≤ 2 * u * x ∧
    |qh.val - q| ≤ 2 * u * q ∧ (∀ i, (wh i).IsFin → |(wh i).val - w i| ≤ eW i) ∧ (∀ i, |(wh i).val| ≤ AW i) := by
  refine ⟨fun _ => float64Zero, float64Zero, float64One, 0, 0, 0, 0, 1, 1, le_rfl, zero_le_one, by norm_num,
    zero_le_one, by norm_num, by simp [val_float64Zero], ?_, by simp [val_float64Zero], by simp [val_float64Zero]⟩
  have := u_nonneg
  simp only [val_float64One, sub_self, abs_zero]; positivity

/-! ## `gradient_transpose` -/

/-- Exactly calculated, `(b1, s b2, s b3) = R (∇w)^T z` for the vector `(z0, s z1, s z2)`. -/
theorem gradient_transpose_identity (w : Fin 16 → ℝ) (z : Fin 3 → ℝ) {x q s : ℝ} (s2 : s ^ 2 = q) (a : Fin 3) :
    vec s (gradient_transpose_exact w z x q 0) (gradient_transpose_exact w z x q 1)
      (gradient_transpose_exact w z x q 2) a = ∑ b, grad x q s w (w 15) a b * vec s (z 0) (z 1) (z 2) b := by
  subst s2
  fin_cases a <;> simp [vec, grad, gradient_transpose_exact, Fin.sum_univ_three] <;> ring

/-- `gradient_transpose`. (F2), (F3) as above; `zh` the samples of the three numbers `z`. Then:
1. exactly calculated, `(b1, s b2, s b3) = R (∇w)^T z`;
2. if a returned number `b_c` is finite, then it differs from the exact `b_c` by at most
   `A_v(z) e_a(w) + e_v(z) A_a(w) + 9 u A_v(z) A_a(w) + 2^-1072 (1 + A_v(z))`;
3. a finite returned number comes only from finite numbers. -/
theorem gradient_transpose.contract (M : ArithModel) {wh : Fin 16 → Float64Val} {zh : Fin 3 → Float64Val}
    {xh qh : Float64Val} {w eW AW : Fin 16 → ℝ} {z eZ AZ : Fin 3 → ℝ} {x q s : ℝ}
    (x0 : 0 ≤ x) (x1 : x ≤ 1) (q0 : 0 ≤ q) (q1 : q ≤ 1) (s2 : s ^ 2 = q)
    (hx : |xh.val - x| ≤ 2 * u * x) (hq : |qh.val - q| ≤ 2 * u * q)
    (we : ∀ i, (wh i).IsFin → |(wh i).val - w i| ≤ eW i) (wA : ∀ i, |w i| ≤ AW i) (whA : ∀ i, |(wh i).val| ≤ AW i)
    (ze : ∀ i, (zh i).IsFin → |(zh i).val - z i| ≤ eZ i) (zA : ∀ i, |z i| ≤ AZ i) (zhA : ∀ i, |(zh i).val| ≤ AZ i)
    (eW0 : ∀ i, 0 ≤ eW i) (eZ0 : ∀ i, 0 ≤ eZ i) :
    (∀ a : Fin 3, vec s (gradient_transpose_exact w z x q 0) (gradient_transpose_exact w z x q 1)
      (gradient_transpose_exact w z x q 2) a = ∑ b, grad x q s w (w 15) a b * vec s (z 0) (z 1) (z 2) b) ∧
    (∀ c, (gradient_transpose M wh zh xh qh c).IsFin →
      ((c = 0 → (wh 1).IsFin ∧ (wh 4).IsFin ∧ (wh 7).IsFin) ∧
       (c = 1 → ∀ i ∈ ([0, 2, 3, 5, 6, 8] : List (Fin 16)), (wh i).IsFin) ∧
       (c = 2 → ∀ i ∈ ([0, 3, 6, 10, 11, 15] : List (Fin 16)), (wh i).IsFin) ∧ ∀ i, (zh i).IsFin) ∧
      |(gradient_transpose M wh zh xh qh c).val - gradient_transpose_exact w z x q c| ≤
          (AZ 0 + AZ 1 + AZ 2) * twelve eW + (eZ 0 + eZ 1 + eZ 2) * twelve AW
            + 9 * u * ((AZ 0 + AZ 1 + AZ 2) * twelve AW)
            + (2 : ℝ) ^ (-1072 : ℤ) * (1 + (AZ 0 + AZ 1 + AZ 2))) := by
  refine ⟨fun a => gradient_transpose_identity w z s2 a, fun c f => ?_⟩
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  have eta : (2 : ℝ) ^ (-1072 : ℤ) = 4 * etaMin := by
    rw [etaMin_eq, show (-1072 : ℤ) = 2 + -1074 by norm_num, zpow_add₀ (two_ne_zero' ℝ),
      show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num]
  have AW0 : ∀ i, 0 ≤ AW i := fun i => (abs_nonneg _).trans (wA i)
  have AZ0 : ∀ i, 0 ≤ AZ i := fun i => (abs_nonneg _).trans (zA i)
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := forms M (wh := wh) x0 x1 q0 q1 hx hq
  have Z0 := abs_nonneg (zh 0).val
  have Z1 := abs_nonneg (zh 1).val
  have Z2 := abs_nonneg (zh 2).val
  have main : ∃ y S n, Near (gradient_transpose M wh zh xh qh c) y S 8 n ∧ 0 ≤ n ∧
      n ≤ 2 * (1 + (|(zh 1).val| + |(zh 2).val|)) ∧
      ((c = 0 → (wh 1).IsFin ∧ (wh 4).IsFin ∧ (wh 7).IsFin) ∧
       (c = 1 → ∀ i ∈ ([0, 2, 3, 5, 6, 8] : List (Fin 16)), (wh i).IsFin) ∧
       (c = 2 → ∀ i ∈ ([0, 3, 6, 10, 11, 15] : List (Fin 16)), (wh i).IsFin) ∧ ∀ i, (zh i).IsFin) ∧
      (|y - gradient_transpose_exact w z x q c| ≤
          (AZ 0 + AZ 1 + AZ 2) * twelve eW + (eZ 0 + eZ 1 + eZ 2) * twelve AW ∧
        S ≤ (AZ 0 + AZ 1 + AZ 2) * twelve AW) := by
    have pr : ∀ (j : Fin 3) (i : Fin 16), (zh j).IsFin → (wh i).IsFin →
        |(zh j).val * (wh i).val - z j * w i| ≤ AZ j * eW i + eZ j * AW i :=
      fun j i hz hw => sample (ze j hz) (zhA j) (we i hw) (wA i)
    have mag : ∀ (j : Fin 3) (i : Fin 16), |(zh j).val| * |(wh i).val| ≤ AZ j * AW i :=
      fun j i => mul_le_mul (zhA j) (whA i) (abs_nonneg _) (AZ0 j)
    revert f
    match c with
    | 0 =>
      intro f
      simp only [gradient_transpose, Matrix.cons_val_zero] at f ⊢
      obtain ⟨f1, fq⟩ := add_rn_isFin_args M f
      have fs := (mul_rn_isFin_args M fq).2
      obtain ⟨f4, f7⟩ := add_rn_isFin_args M fs
      obtain ⟨w1, z0⟩ := mul_rn_isFin_args M f1
      obtain ⟨w4, z1⟩ := mul_rn_isFin_args M f4
      obtain ⟨w7, z2⟩ := mul_rn_isFin_args M f7
      have zfin : ∀ i, (zh i).IsFin := by intro i; fin_cases i <;> assumption
      have a := Near.add M fs (Near.prod M f4) (Near.prod M f7) 1 le_rfl le_rfl (by norm_num) (by norm_num)
      have b := Near.wmul M fq q0 q1 hq a (by norm_num)
      have d := Near.add M f (Near.prod M f1) b 5 (by norm_num) le_rfl (by norm_num) (by norm_num)
      refine ⟨_, _, _, d.mono (show 6 ≤ 8 by norm_num) le_rfl (by norm_num), by norm_num,
        by nlinarith [Z1, Z2], ?_, ⟨?_, ?_⟩⟩
      · exact ⟨fun _ => ⟨w1, w4, w7⟩, fun h => absurd h (by decide), fun h => absurd h (by decide), zfin⟩
      · have t1 := pr 0 1 (zfin 0) (by assumption)
        have t2 := weighted q0 q1 (pr 1 4 (zfin 1) (by assumption))
        have t3 := weighted q0 q1 (pr 2 7 (zfin 2) (by assumption))
        have split : ((wh 1).val * (zh 0).val + q * ((wh 4).val * (zh 1).val + (wh 7).val * (zh 2).val))
              - gradient_transpose_exact w z x q 0 = ((zh 0).val * (wh 1).val - z 0 * w 1)
            + q * ((zh 1).val * (wh 4).val - z 1 * w 4) + q * ((zh 2).val * (wh 7).val - z 2 * w 7) := by
          simp [gradient_transpose_exact]; ring
        have bound : |((wh 1).val * (zh 0).val + q * ((wh 4).val * (zh 1).val + (wh 7).val * (zh 2).val))
              - gradient_transpose_exact w z x q 0| ≤
            (AZ 0 * eW 1 + AZ 1 * eW 4 + AZ 2 * eW 7) + (eZ 0 * AW 1 + eZ 1 * AW 4 + eZ 2 * AW 7) := by
          rw [split]
          rw [abs_le] at t1 t2 t3 ⊢
          constructor <;> linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2]
        refine bound.trans (add_le_add ?_ ?_)
        · have := eW0 0; have := eW0 1; have := eW0 2; have := eW0 3; have := eW0 4; have := eW0 5
          have := eW0 6; have := eW0 7; have := eW0 8; have := eW0 10; have := eW0 11; have := eW0 15
          exact row3 (AZ0 0) (AZ0 1) (AZ0 2) (by unfold twelve; linarith) (by unfold twelve; linarith)
            (by unfold twelve; linarith)
        · have := AW0 0; have := AW0 1; have := AW0 2; have := AW0 3; have := AW0 4; have := AW0 5
          have := AW0 6; have := AW0 7; have := AW0 8; have := AW0 10; have := AW0 11; have := AW0 15
          exact row3 (eZ0 0) (eZ0 1) (eZ0 2) (by unfold twelve; linarith)
            (by unfold twelve; linarith) (by unfold twelve; linarith)
      · have m1 : |(wh 1).val| * |(zh 0).val| ≤ AZ 0 * AW 1 := by rw [mul_comm]; exact mag 0 1
        have m2 : q * (|(wh 4).val| * |(zh 1).val| + |(wh 7).val| * |(zh 2).val|) ≤
            AZ 1 * AW 4 + AZ 2 * AW 7 := by
          refine le_mul_w q1 (by positivity) (add_le_add ?_ ?_)
          · rw [mul_comm]; exact mag 1 4
          · rw [mul_comm]; exact mag 2 7
        have s1 : AZ 0 * AW 1 + AZ 1 * AW 4 + AZ 2 * AW 7 ≤ (AZ 0 + AZ 1 + AZ 2) * twelve AW := by
          have := AW0 0; have := AW0 1; have := AW0 2; have := AW0 3; have := AW0 4; have := AW0 5
          have := AW0 6; have := AW0 7; have := AW0 8; have := AW0 10; have := AW0 11; have := AW0 15
          exact row3 (AZ0 0) (AZ0 1) (AZ0 2) (by unfold twelve; linarith) (by unfold twelve; linarith)
            (by unfold twelve; linarith)
        linarith
    | 1 =>
      intro f
      simp only [gradient_transpose, Matrix.cons_val_one, Matrix.cons_val_zero] at f ⊢
      obtain ⟨fa, fb⟩ := sub_rn_isFin_args M f
      obtain ⟨fc, fd⟩ := add_rn_isFin_args M fa
      obtain ⟨l3f, z1⟩ := mul_rn_isFin_args M fc
      obtain ⟨l4f, z2⟩ := mul_rn_isFin_args M fd
      obtain ⟨l1f, z0⟩ := mul_rn_isFin_args M fb
      have zfin : ∀ i, (zh i).IsFin := by intro i; fin_cases i <;> assumption
      have c3 := n3 l3f
      have c4 := n4 l4f
      have c1 := n1 l1f
      obtain ⟨g3, g0, g5⟩ := c3.1
      obtain ⟨g6, g8⟩ := c4.1
      obtain ⟨g2, -⟩ := c1.1
      have p3 := Near.mulr M fc c3.2 zero_le_one
      have p4 := Near.mulr M fd c4.2 zero_le_one
      have p1 := Near.mulr M fb c1.2 le_rfl
      have a := Near.add M fa p3 p4 6 le_rfl (by norm_num) (by positivity) (by positivity)
      have d := Near.sub M f a p1 7 le_rfl (by norm_num) (by positivity) (by positivity)
      refine ⟨_, _, _, d, by positivity, by nlinarith [Z1, Z2], ?_, ⟨?_, ?_⟩⟩
      · refine ⟨fun h => absurd h (by decide), fun _ => ?_, fun h => absurd h (by decide), zfin⟩
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨c3.1.2.1, c1.1.1, c3.1.1, c3.1.2.2, c4.1.1, c4.1.2⟩
      · have t1 := weighted x0 x1 (pr 1 3 (zfin 1) (by assumption))
        have t2 := pr 1 0 (zfin 1) (by assumption)
        have t3 := weighted q0 q1 (pr 1 5 (zfin 1) (by assumption))
        have t4 := weighted x0 x1 (pr 2 6 (zfin 2) (by assumption))
        have t5 := weighted q0 q1 (pr 2 8 (zfin 2) (by assumption))
        have t6 := pr 0 2 (zfin 0) (by assumption)
        have t7 := pr 0 3 (zfin 0) (by assumption)
        have split : ((x * (wh 3).val + (wh 0).val - q * (wh 5).val) * (zh 1).val
                + (x * (wh 6).val - q * (wh 8).val) * (zh 2).val - ((wh 2).val + (wh 3).val) * (zh 0).val)
              - gradient_transpose_exact w z x q 1 = x * ((zh 1).val * (wh 3).val - z 1 * w 3)
            + ((zh 1).val * (wh 0).val - z 1 * w 0) - q * ((zh 1).val * (wh 5).val - z 1 * w 5)
            + x * ((zh 2).val * (wh 6).val - z 2 * w 6) - q * ((zh 2).val * (wh 8).val - z 2 * w 8)
            - ((zh 0).val * (wh 2).val - z 0 * w 2) - ((zh 0).val * (wh 3).val - z 0 * w 3) := by
          simp [gradient_transpose_exact]; ring
        have bound : |((x * (wh 3).val + (wh 0).val - q * (wh 5).val) * (zh 1).val
                + (x * (wh 6).val - q * (wh 8).val) * (zh 2).val - ((wh 2).val + (wh 3).val) * (zh 0).val)
              - gradient_transpose_exact w z x q 1| ≤
            (AZ 0 * (eW 2 + eW 3) + AZ 1 * (eW 3 + eW 0 + eW 5) + AZ 2 * (eW 6 + eW 8))
            + (eZ 0 * (AW 2 + AW 3) + eZ 1 * (AW 3 + AW 0 + AW 5) + eZ 2 * (AW 6 + AW 8)) := by
          rw [split]
          rw [abs_le] at t1 t2 t3 t4 t5 t6 t7 ⊢
          constructor <;> linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2, t5.1, t5.2, t6.1, t6.2,
            t7.1, t7.2]
        refine bound.trans (add_le_add ?_ ?_)
        · have := eW0 0; have := eW0 1; have := eW0 2; have := eW0 3; have := eW0 4; have := eW0 5
          have := eW0 6; have := eW0 7; have := eW0 8; have := eW0 10; have := eW0 11; have := eW0 15
          exact row3 (AZ0 0) (AZ0 1) (AZ0 2) (by unfold twelve; linarith) (by unfold twelve; linarith)
            (by unfold twelve; linarith)
        · have := AW0 0; have := AW0 1; have := AW0 2; have := AW0 3; have := AW0 4; have := AW0 5
          have := AW0 6; have := AW0 7; have := AW0 8; have := AW0 10; have := AW0 11; have := AW0 15
          exact row3 (eZ0 0) (eZ0 1) (eZ0 2) (by unfold twelve; linarith)
            (by unfold twelve; linarith) (by unfold twelve; linarith)
      · have le1 : ∀ (c a : ℝ), c ≤ 1 → 0 ≤ a → c * a ≤ a := fun c a h a0 => mul_le_of_le_one_left a0 h
        have m3 : (x * |(wh 3).val| + |(wh 0).val| + q * |(wh 5).val|) * |(zh 1).val| ≤
            AZ 1 * (AW 3 + AW 0 + AW 5) := by
          rw [mul_comm]
          refine mul_le_mul (zhA 1) ?_ (by positivity) (AZ0 1)
          exact add_le_add (add_le_add ((le1 x _ x1 (abs_nonneg _)).trans (whA 3)) (whA 0))
            ((le1 q _ q1 (abs_nonneg _)).trans (whA 5))
        have m4 : (x * |(wh 6).val| + q * |(wh 8).val|) * |(zh 2).val| ≤ AZ 2 * (AW 6 + AW 8) := by
          rw [mul_comm]
          refine mul_le_mul (zhA 2) ?_ (by positivity) (AZ0 2)
          exact add_le_add ((le1 x _ x1 (abs_nonneg _)).trans (whA 6)) ((le1 q _ q1 (abs_nonneg _)).trans (whA 8))
        have m1 : (|(wh 2).val| + |(wh 3).val|) * |(zh 0).val| ≤ AZ 0 * (AW 2 + AW 3) := by
          rw [mul_comm]
          exact mul_le_mul (zhA 0) (add_le_add (whA 2) (whA 3)) (by positivity) (AZ0 0)
        have s1 : AZ 0 * (AW 2 + AW 3) + AZ 1 * (AW 3 + AW 0 + AW 5) + AZ 2 * (AW 6 + AW 8) ≤
            (AZ 0 + AZ 1 + AZ 2) * twelve AW := by
          have := AW0 0; have := AW0 1; have := AW0 2; have := AW0 3; have := AW0 4; have := AW0 5
          have := AW0 6; have := AW0 7; have := AW0 8; have := AW0 10; have := AW0 11; have := AW0 15
          exact row3 (AZ0 0) (AZ0 1) (AZ0 2) (by unfold twelve; linarith) (by unfold twelve; linarith)
            (by unfold twelve; linarith)
        linarith
    | 2 =>
      intro f
      simp only [gradient_transpose, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at f ⊢
      obtain ⟨fa, fb⟩ := add_rn_isFin_args M f
      obtain ⟨fc, fd⟩ := add_rn_isFin_args M fa
      obtain ⟨l2f, z0⟩ := mul_rn_isFin_args M fc
      obtain ⟨l5f, z1⟩ := mul_rn_isFin_args M fd
      obtain ⟨l6f, z2⟩ := mul_rn_isFin_args M fb
      have zfin : ∀ i, (zh i).IsFin := by intro i; fin_cases i <;> assumption
      have c2 := n2 l2f
      have c5 := n5 l5f
      have c6 := n6 l6f
      obtain ⟨g15, g6⟩ := c2.1
      obtain ⟨g10, -⟩ := c5.1
      obtain ⟨g11, g0, g3⟩ := c6.1
      have p2 := Near.mulr M fc c2.2 le_rfl
      have p5 := Near.mulr M fd c5.2 (by norm_num)
      have p6 := Near.mulr M fb c6.2 (by norm_num)
      have a := Near.add M fa p2 p5 5 (by norm_num) le_rfl (by positivity) (by positivity)
      have d := Near.add M f a p6 6 le_rfl (by norm_num) (by positivity) (by positivity)
      refine ⟨_, _, _, d.mono (show 7 ≤ 8 by norm_num) le_rfl (by positivity), by positivity,
        by nlinarith [Z1, Z2], ?_, ⟨?_, ?_⟩⟩
      · refine ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ?_, zfin⟩
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨c6.1.2.1, c6.1.2.2, c2.1.2, c5.1.1, c6.1.1, c2.1.1⟩
      · have t1 := pr 0 15 (zfin 0) (by assumption)
        have t2 := pr 0 6 (zfin 0) (by assumption)
        have t3 := pr 1 10 (zfin 1) (by assumption)
        have t4 := weighted x0 x1 (pr 1 6 (zfin 1) (by assumption))
        have t5 := pr 2 11 (zfin 2) (by assumption)
        have t6 := pr 2 0 (zfin 2) (by assumption)
        have t7 := weighted x0 x1 (pr 2 3 (zfin 2) (by assumption))
        have split : (((wh 15).val - (wh 6).val) * (zh 0).val + ((wh 10).val - x * (wh 6).val) * (zh 1).val
                + ((wh 11).val + (wh 0).val + x * (wh 3).val) * (zh 2).val)
              - gradient_transpose_exact w z x q 2 = ((zh 0).val * (wh 15).val - z 0 * w 15)
            - ((zh 0).val * (wh 6).val - z 0 * w 6) + ((zh 1).val * (wh 10).val - z 1 * w 10)
            - x * ((zh 1).val * (wh 6).val - z 1 * w 6) + ((zh 2).val * (wh 11).val - z 2 * w 11)
            + ((zh 2).val * (wh 0).val - z 2 * w 0) + x * ((zh 2).val * (wh 3).val - z 2 * w 3) := by
          simp [gradient_transpose_exact]; ring
        have bound : |(((wh 15).val - (wh 6).val) * (zh 0).val + ((wh 10).val - x * (wh 6).val) * (zh 1).val
                + ((wh 11).val + (wh 0).val + x * (wh 3).val) * (zh 2).val)
              - gradient_transpose_exact w z x q 2| ≤
            (AZ 0 * (eW 15 + eW 6) + AZ 1 * (eW 10 + eW 6) + AZ 2 * (eW 11 + eW 0 + eW 3))
            + (eZ 0 * (AW 15 + AW 6) + eZ 1 * (AW 10 + AW 6) + eZ 2 * (AW 11 + AW 0 + AW 3)) := by
          rw [split]
          rw [abs_le] at t1 t2 t3 t4 t5 t6 t7 ⊢
          constructor <;> linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2, t5.1, t5.2, t6.1, t6.2,
            t7.1, t7.2]
        refine bound.trans (add_le_add ?_ ?_)
        · have := eW0 0; have := eW0 1; have := eW0 2; have := eW0 3; have := eW0 4; have := eW0 5
          have := eW0 6; have := eW0 7; have := eW0 8; have := eW0 10; have := eW0 11; have := eW0 15
          exact row3 (AZ0 0) (AZ0 1) (AZ0 2) (by unfold twelve; linarith) (by unfold twelve; linarith)
            (by unfold twelve; linarith)
        · have := AW0 0; have := AW0 1; have := AW0 2; have := AW0 3; have := AW0 4; have := AW0 5
          have := AW0 6; have := AW0 7; have := AW0 8; have := AW0 10; have := AW0 11; have := AW0 15
          exact row3 (eZ0 0) (eZ0 1) (eZ0 2) (by unfold twelve; linarith)
            (by unfold twelve; linarith) (by unfold twelve; linarith)
      · have le1 : ∀ (c a : ℝ), c ≤ 1 → 0 ≤ a → c * a ≤ a := fun c a h a0 => mul_le_of_le_one_left a0 h
        have m2 : (|(wh 15).val| + |(wh 6).val|) * |(zh 0).val| ≤ AZ 0 * (AW 15 + AW 6) := by
          rw [mul_comm]
          exact mul_le_mul (zhA 0) (add_le_add (whA 15) (whA 6)) (by positivity) (AZ0 0)
        have m5 : (|(wh 10).val| + x * |(wh 6).val|) * |(zh 1).val| ≤ AZ 1 * (AW 10 + AW 6) := by
          rw [mul_comm]
          refine mul_le_mul (zhA 1) ?_ (by positivity) (AZ0 1)
          exact add_le_add (whA 10) ((le1 x _ x1 (abs_nonneg _)).trans (whA 6))
        have m6 : (|(wh 11).val| + |(wh 0).val| + x * |(wh 3).val|) * |(zh 2).val| ≤
            AZ 2 * (AW 11 + AW 0 + AW 3) := by
          rw [mul_comm]
          refine mul_le_mul (zhA 2) ?_ (by positivity) (AZ0 2)
          exact add_le_add (add_le_add (whA 11) (whA 0)) ((le1 x _ x1 (abs_nonneg _)).trans (whA 3))
        have s1 : AZ 0 * (AW 15 + AW 6) + AZ 1 * (AW 10 + AW 6) + AZ 2 * (AW 11 + AW 0 + AW 3) ≤
            (AZ 0 + AZ 1 + AZ 2) * twelve AW := by
          have := AW0 0; have := AW0 1; have := AW0 2; have := AW0 3; have := AW0 4; have := AW0 5
          have := AW0 6; have := AW0 7; have := AW0 8; have := AW0 10; have := AW0 11; have := AW0 15
          exact row3 (AZ0 0) (AZ0 1) (AZ0 2) (by unfold twelve; linarith) (by unfold twelve; linarith)
            (by unfold twelve; linarith)
        linarith
  obtain ⟨y, S, n, near, n0, nle, fins, bounds⟩ := main
  refine ⟨fins, ?_⟩
  obtain ⟨hy, hS⟩ := bounds
  set Z := |(zh 1).val| + |(zh 2).val| with hZ
  have Z0' : 0 ≤ Z := add_nonneg Z1 Z2
  have c9 : (1 + 9 * u) ≤ 2 := by rw [u_eq]; norm_num
  have hN : (1 + 9 * u) * n ≤ (1 + 9 * u) * (2 * (1 + Z)) :=
    mul_le_mul_of_nonneg_left nle (by positivity)
  have h := near.err n0 pow8 (by norm_num) hN hy hS
  refine h.trans ?_
  have ZA : Z ≤ AZ 0 + AZ 1 + AZ 2 := by
    have := add_le_add (zhA 1) (zhA 2)
    have := AZ0 0
    linarith
  have loss : (1 + 9 * u) * (2 * (1 + Z)) * etaMin ≤
      (2 : ℝ) ^ (-1072 : ℤ) * (1 + (AZ 0 + AZ 1 + AZ 2)) := by
    rw [eta]
    have k : (1 + 9 * u) * 2 ≤ 4 := by rw [u_eq]; norm_num
    have a := mul_le_mul_of_nonneg_right k (show 0 ≤ (1 + Z) * etaMin from mul_nonneg (by linarith) e0)
    have b := mul_le_mul_of_nonneg_right (show 1 + Z ≤ 1 + (AZ 0 + AZ 1 + AZ 2) by linarith)
      (show (0 : ℝ) ≤ 4 * etaMin by linarith)
    have e1 : (1 + 9 * u) * (2 * (1 + Z)) * etaMin = (1 + 9 * u) * 2 * ((1 + Z) * etaMin) := by ring
    have e2 : 4 * etaMin * (1 + (AZ 0 + AZ 1 + AZ 2)) = (1 + (AZ 0 + AZ 1 + AZ 2)) * (4 * etaMin) := by ring
    have e3 : 4 * ((1 + Z) * etaMin) = (1 + Z) * (4 * etaMin) := by ring
    rw [e1, e2]; rw [e3] at a; exact a.trans b
  linarith

/-- The assumptions of `gradient_transpose.contract` can hold: everything 0 at `x = 0`, `q = s = 1`. -/
example : ∃ (wh : Fin 16 → Float64Val) (zh : Fin 3 → Float64Val) (xh qh : Float64Val) (w eW AW : Fin 16 → ℝ)
    (z eZ AZ : Fin 3 → ℝ) (x q s : ℝ),
    0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ q ∧ q ≤ 1 ∧ s ^ 2 = q ∧ |xh.val - x| ≤ 2 * u * x ∧ |qh.val - q| ≤ 2 * u * q ∧
    (∀ i, (wh i).IsFin → |(wh i).val - w i| ≤ eW i) ∧ (∀ i, |w i| ≤ AW i) ∧ (∀ i, |(wh i).val| ≤ AW i) ∧
    (∀ i, (zh i).IsFin → |(zh i).val - z i| ≤ eZ i) ∧ (∀ i, |z i| ≤ AZ i) ∧ (∀ i, |(zh i).val| ≤ AZ i) ∧
    (∀ i, 0 ≤ eW i) ∧ (∀ i, 0 ≤ eZ i) := by
  refine ⟨fun _ => float64Zero, fun _ => float64Zero, float64Zero, float64One, 0, 0, 0, 0, 0, 0, 0, 1, 1, le_rfl,
    zero_le_one, zero_le_one, le_rfl, by norm_num, by simp [val_float64Zero], ?_, by simp [val_float64Zero],
    by simp, by simp [val_float64Zero], by simp [val_float64Zero], by simp, by simp [val_float64Zero],
    fun _ => le_rfl, fun _ => le_rfl⟩
  have := u_nonneg
  simp only [val_float64One, sub_self, abs_zero]; positivity

end adjoint.field_algebra

#print axioms adjoint.field_algebra.advection_pair.contract
#print axioms adjoint.field_algebra.square_norm.contract
#print axioms adjoint.field_algebra.gradient_square.contract
#print axioms adjoint.field_algebra.gradient_transpose.contract
