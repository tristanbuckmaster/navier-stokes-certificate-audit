import Audit.Common.Assumptions
import Audit.Common.Float
import NSOrbit.Proofs.KitFloat

/-!
# Library functions: Arb, NumPy, PyTorch, `math`, the C library, extended precision

`Common/Assumptions.lean` has the rounded arithmetic, the card and a few calls of PyTorch. This file has the other
libraries. As there, a library function is the set of all results that its document (or the row of `Assumptions.md`,
section 8, that stands in for it) allows. Nothing here is proved about the libraries. A theorem that uses one of
these objects holds for every library that keeps to the description.

Each call takes the conditions under which something is claimed. Outside of them every result is possible.
-/

open NSOrbit NSOrbit.KitFloat Common

/-! ### Arb (FLINT) -/

/-- A real ball of FLINT: it stands for some real number within `rad` of `mid`. -/
structure Arb where
  mid : ℝ
  rad : ℝ
  rad_nonneg : 0 ≤ rad

namespace Arb

/-- The ball contains `x`. -/
def Contains (a : Arb) (x : ℝ) : Prop := |x - a.mid| ≤ a.rad

/-- The result of an Arb computation whose exact value is `x`: any ball that contains it. -/
def of (x : ℝ) : Prog Arb := Prog.any fun a => a.Contains x

theorem exists_of (x : ℝ) : ∃ a, a ∈ Arb.of x :=
  ⟨⟨x, 0, le_rfl⟩, by change |x - x| ≤ (0 : ℝ); simp⟩

theorem Contains.le_upper {a : Arb} {x : ℝ} (h : a.Contains x) : x ≤ a.mid + a.rad := by
  have := (abs_le.1 h).2; linarith

theorem Contains.lower_le {a : Arb} {x : ℝ} (h : a.Contains x) : a.mid - a.rad ≤ x := by
  have := (abs_le.1 h).1; linarith

/-- `float(a)` of an exact number `y` of FLINT, `Assumptions.md`, section 8, L3: relative error `2 u`, or `η` near 0,
and the sign of a number `≥ 0` is kept. -/
def toDouble (y : ℝ) : Prog Float64Val := Prog.any fun f =>
  |y| ≤ omegaMax / 2 → f.IsFin ∧ |f.val - y| ≤ max (2 * u * |y|) etaMin ∧ (0 ≤ y → 0 ≤ f.val)

/-- The stronger reading of L3, which some places need: the nearest double. A theorem that uses this says so. -/
def toNearest (M : ArithModel) (y : ℝ) : Prog Float64Val := Prog.any fun f => |y| ≤ omegaMax → f = lit M y

/-- `float(ball)`: the midpoint. -/
def float (a : Arb) : Prog Float64Val := toDouble a.mid

/-- `float(ball.upper())`. `upper` rounds outwards, at a precision of at least 53 bits. -/
def floatUpper (a : Arb) : Prog Float64Val := Prog.any fun f =>
  ∃ y, a.mid + a.rad ≤ y ∧ y ≤ a.mid + a.rad + 2 * u * |a.mid + a.rad| ∧ f ∈ toDouble y

/-- `float(ball.lower())`. -/
def floatLower (a : Arb) : Prog Float64Val := Prog.any fun f =>
  ∃ y, a.mid - a.rad - 2 * u * |a.mid - a.rad| ≤ y ∧ y ≤ a.mid - a.rad ∧ f ∈ toDouble y

theorem exists_toNearest (M : ArithModel) (y : ℝ) : ∃ f, f ∈ toNearest M y := ⟨lit M y, fun _ => rfl⟩

/-- The nearest double is one of the results of `toDouble`. -/
theorem lit_mem_toDouble (M : ArithModel) (y : ℝ) : lit M y ∈ toDouble y := by
  intro hy
  have hom : (0 : ℝ) ≤ omegaMax := omegaMax_nonneg
  obtain ⟨hf, hv⟩ := lit_val M (x := y) (hy.trans (by linarith))
  refine ⟨hf, ?_, fun h0 => by rw [hv]; exact rn_nonneg M h0⟩
  rw [hv]
  have he := abs_rn_sub_le M y
  have hη : 0 < etaMin := etaMin_pos
  rcases le_total (etaMin / 2) (u * |y|) with h | h
  · exact le_max_of_le_left (by linarith)
  · exact le_max_of_le_right (by linarith)

theorem exists_toDouble (y : ℝ) : ∃ f, f ∈ toDouble y := by
  obtain ⟨M⟩ := arith_exists
  exact ⟨_, lit_mem_toDouble M y⟩

theorem exists_floatUpper (a : Arb) : ∃ f, f ∈ floatUpper a := by
  obtain ⟨f, hf⟩ := exists_toDouble (a.mid + a.rad)
  have : 0 ≤ 2 * u * |a.mid + a.rad| := mul_nonneg (mul_nonneg zero_le_two u_nonneg) (abs_nonneg _)
  exact ⟨f, _, le_rfl, by linarith, hf⟩

theorem exists_floatLower (a : Arb) : ∃ f, f ∈ floatLower a := by
  obtain ⟨f, hf⟩ := exists_toDouble (a.mid - a.rad)
  have : 0 ≤ 2 * u * |a.mid - a.rad| := mul_nonneg (mul_nonneg zero_le_two u_nonneg) (abs_nonneg _)
  exact ⟨f, _, by linarith, le_rfl, hf⟩

end Arb

/-- A complex ball of FLINT: a ball for each part. -/
structure ComplexArb where
  re : Arb
  im : Arb

namespace ComplexArb

def Contains (a : ComplexArb) (z : ℂ) : Prop := a.re.Contains z.re ∧ a.im.Contains z.im

/-- The result of an Arb computation whose exact value is `z`. -/
def of (z : ℂ) : Prog ComplexArb := Prog.any fun a => a.Contains z

theorem exists_of (z : ℂ) : ∃ a, a ∈ ComplexArb.of z :=
  ⟨⟨⟨z.re, 0, le_rfl⟩, ⟨z.im, 0, le_rfl⟩⟩, by change |z.re - z.re| ≤ (0 : ℝ); simp,
    by change |z.im - z.im| ≤ (0 : ℝ); simp⟩

end ComplexArb

/-! ### Functions of NumPy, PyTorch, `math` and the C library (L1, L5, L7, L10) -/

namespace Lib

/-- A library function with exact value `y`. `ok` says that all arguments are finite and lie in the domain of the
function. If `ok` holds and `y` is 0 or in the normal range, the result is finite with relative error `e`. -/
def rel (ok : Prop) (e y : ℝ) : Prog Float64Val := Prog.any fun f =>
  ok → (y = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |y|) → |y| ≤ omegaMax / 2 → f.IsFin ∧ |f.val - y| ≤ e * |y|

/-- The same with a relative error `e` and an absolute error `a`, also for results near 0. -/
def approx (ok : Prop) (e a y : ℝ) : Prog Float64Val := Prog.any fun f =>
  ok → |y| ≤ omegaMax / 2 → f.IsFin ∧ |f.val - y| ≤ e * |y| + a

theorem exists_rel {ok : Prop} {e y : ℝ} (he : u ≤ e) : ∃ f, f ∈ rel ok e y := by
  obtain ⟨M⟩ := arith_exists
  refine ⟨lit M y, fun _ h0 hy => ?_⟩
  have hom : (0 : ℝ) ≤ omegaMax := omegaMax_nonneg
  obtain ⟨hf, hv⟩ := lit_val M (x := y) (hy.trans (by linarith))
  exact ⟨hf, by rw [hv]; exact (rn_rel_err M h0).trans (mul_le_mul_of_nonneg_right he (abs_nonneg y))⟩

theorem exists_approx {ok : Prop} {e a y : ℝ} (he : u ≤ e) (ha : etaMin ≤ a) : ∃ f, f ∈ approx ok e a y := by
  obtain ⟨M⟩ := arith_exists
  refine ⟨lit M y, fun _ hy => ?_⟩
  have hom : (0 : ℝ) ≤ omegaMax := omegaMax_nonneg
  obtain ⟨hf, hv⟩ := lit_val M (x := y) (hy.trans (by linarith))
  refine ⟨hf, ?_⟩
  rw [hv]
  have h := abs_rn_sub_le M y
  have h1 : u * |y| ≤ e * |y| := mul_le_mul_of_nonneg_right he (abs_nonneg y)
  have hη : 0 < etaMin := etaMin_pos
  linarith

end Lib

/-! ### `longdouble` of NumPy (`bounds/bernstein.py`, `weights/functions.py`) -/

/-- A number of 80-bit precision: its value, and whether it is finite. -/
structure Extended where
  val : ℝ
  isFin : Bool

namespace Extended

open Classical in
/-- A double, exactly. -/
noncomputable def ofDouble (x : Float64Val) : Extended := ⟨x.val, decide x.IsFin⟩

/-- One operation with exact result `y`. `ok` says what IEEE 754 needs for a finite result (finite operands; for a
quotient a finite numerator). A finite result needs `ok`, and it has a relative error `u` (in fact `2^-64`,
`Assumptions.md`, section 5) besides an absolute error of the smallest positive number of this format. -/
def op (ok : Prop) (y : ℝ) : Prog Extended := Prog.any fun d =>
  d.isFin = true → ok ∧ |d.val - y| ≤ u * |y| + (2 : ℝ) ^ (-16445 : ℤ)

theorem exists_op {ok : Prop} (h : ok) (y : ℝ) : ∃ d, d ∈ op ok y ∧ d.isFin = true :=
  ⟨⟨y, true⟩, fun _ => ⟨h, by
    have h1 : 0 ≤ u * |y| := mul_nonneg u_nonneg (abs_nonneg _)
    have h2 : (0 : ℝ) ≤ 2 ^ (-16445 : ℤ) := zpow_nonneg zero_le_two _
    simpa using add_nonneg h1 h2⟩, rfl⟩

end Extended

/-! ### The range monitor's event -/

namespace Monitor

open Classical in
/-- The event of the range monitor for one result `r` of the exact number `x`: `r` is finite and below `2^-1000`
although `x` is not 0. -/
noncomputable def small (x : ℝ) (r : Float64Val) : Bool :=
  decide (x ≠ 0 ∧ r.IsFin ∧ |r.val| < (2 : ℝ) ^ (-1000 : ℤ))

/-- No event: a finite result below `2^-1000` comes only from an exact 0. -/
theorem small_eq_false (x : ℝ) (r : Float64Val) :
    small x r = false ↔ (r.IsFin → |r.val| < (2 : ℝ) ^ (-1000 : ℤ) → x = 0) := by
  unfold small
  rw [decide_eq_false_iff_not]
  constructor
  · intro h hf hs
    by_contra hx
    exact h ⟨hx, hf, hs⟩
  · rintro h ⟨hx, hf, hs⟩
    exact hx (h hf hs)

/-- A watched rounding with no event has a relative error `u`. -/
theorem rel_of_quiet (M : ArithModel) {x : ℝ} (quiet : small x (lit M x) = false) (hf : (lit M x).IsFin)
    (hx : |x| ≤ omegaMax) : |(lit M x).val - x| ≤ u * |x| := by
  have hv := (lit_val M hx).2
  rw [small_eq_false] at quiet
  rw [hv]
  refine rn_rel_err M ?_
  by_cases h0 : x = 0
  · exact Or.inl h0
  refine Or.inr (le_of_lt (lt_of_not_ge fun hc => h0 (quiet hf ?_)))
  have hsmall : |M.rn x| ≤ (2 : ℝ) ^ (-1022 : ℤ) :=
    abs_rn_le_of_abs_le M (isFloat64Unbounded_zpow (by norm_num)) hc
  rw [hv]
  exact lt_of_le_of_lt hsmall (zpow_lt_zpow_right₀ (by norm_num) (by norm_num))

end Monitor
