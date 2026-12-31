import Audit.holds.EnclosuresCell
import Audit.holds.fields
import Audit.Common.CheckedProduct

/-!
# `holds/enclosures.py`: `HoldErrors.cell`, definition and statement (step of lines 294-305, 316-332, 336)

Page: `enclosures.md`, section `HoldErrors.cell`. Helper file of `enclosures.lean`. The statement is
`HoldErrors.cell.Contract`, a definition of type `Prop`.

It is proved in `EnclosuresCellProof.lean`.

The block of coefficients of one mesh cell is read by plain indexing (line 316); here the block is the argument `g`.
The reshapes of lines 334, 337 only move entries. The cache is not modelled: each call gives a result of this
definition.
-/

open NSOrbit NSOrbit.KitFloat Common Assume

namespace holds.enclosures

open holds.fields (torch_quotient)

/-! ## The matrix products -/

/-- A product of two real matrices on the card: of each entry only `CheckedSigned` is assumed
(`Common/CheckedProduct.lean`; `Assumptions.md`, section 5, row "Matrix products"). -/
def matmul_real (M : ArithModel) {n : ℕ} (X Y : Fin n → Fin n → Float64Val) : Prog (Fin n → Fin n → Float64Val) :=
  Prog.any fun Z => ∀ r c, CheckedSigned (X r) (fun k => Y k c) (Z r c)

/-- The places where a real vector is not 0. -/
noncomputable def support {n : ℕ} (x : Fin n → Float64Val) : Finset (Fin n) :=
  open Classical in Finset.univ.filter fun k => (x k).val ≠ 0

/-- One entry `z` of a product of complex matrices of which one factor is real but stored as complex: `x` is the line
of the real factor, `y` the line of the other one. Assumed of it: `CheckedC true` (`Common/CheckedProduct.lean`; the
same row of `Assumptions.md`), with allowed loss. -/
def RealComplexEntry {n : ℕ} (x : Fin n → Float64Val) (y : Fin n → ComplexF) (z : ComplexF) : Prop :=
  CheckedC true (fun k => (x k, float64Zero)) y z

/-- `X @ Y` with `X` real and `Y` complex. -/
def matmul_rc {n : ℕ} (X : Fin n → Fin n → Float64Val) (Y : Fin n → Fin n → ComplexF) :
    Prog (Fin n → Fin n → ComplexF) :=
  Prog.any fun Z => ∀ r c, RealComplexEntry (X r) (fun k => Y k c) (Z r c)

/-- `X @ Y.T` with `X` complex and `Y` real. -/
def matmul_cr_T {n : ℕ} (X : Fin n → Fin n → ComplexF) (Y : Fin n → Fin n → Float64Val) :
    Prog (Fin n → Fin n → ComplexF) :=
  Prog.any fun Z => ∀ r c, RealComplexEntry (Y c) (fun k => X r k) (Z r c)

/-! ## The arguments -/

/-- What `cell(i, j)` reads. `nb = p + 2`. `hermite 0` is the table of the order `nl = 2`, `hermite 1` of `nl = 3`,
filled with zeros (line 259): the first index is the degree, the second the function. `derivative` is
`derivative_matrix(nb)`. `half 0, half 1` are `half_t[i]`, `half_x[j]`; `scale s 0, scale s 1` the scales at the two
ends. `g f a h` is the block of the true coefficients of scalar `f`, mode `a`, hold `h`. -/
structure CellArgs (p K k : ℕ) where
  hermite : Fin 2 → Fin (p + 2) → Fin (p + 2) → Float64Val
  derivative : Fin (p + 2) → Fin (p + 2) → Float64Val
  half : Fin 2 → Float64Val
  scale : Fin 2 → Fin 2 → Float64Val
  g : Fin 2 → Fin K → Fin k → Fin (p + 2) → Fin (p + 2) → ComplexF
  mean : Fin K → Bool

/-- The orders `nl` of scalar `f` in `t` (side 0) and `x` (side 1), line 320, as index into `hermite` (0 for 2,
1 for 3). -/
def order (f : Fin 2) (mean : Bool) (side : Fin 2) : Fin 2 :=
  if mean then (if f = 0 then 1 else 0)
  else if f = 0 then (if side = 0 then 1 else 0) else (if side = 0 then 0 else 1)

/-- The exponent and the end of the factor `(half / scale)^m` of column `m` (lines 296-298), with `nl = 2 + o`;
`none` for the factor 1, `some none` for 0. -/
def column (p : ℕ) (o : Fin 2) (m : ℕ) : Option (Option (Fin 2 × ℕ)) :=
  if p - 1 ≤ m ∧ m < p + 2 + o.val - 1 then some (some (1, m - (p - 1)))
  else if m < 2 + o.val then some (some (0, m))
  else if m < p + 2 + o.val - 1 then none
  else some none

/-- `scaled(nl, half, scales, u)`, lines 294-299. The power is NumPy's (L7: `8 u` here); the product with the table
is one rounding. -/
noncomputable def scaled (M : ArithModel) {p K k : ℕ} (A : CellArgs p K k) (o : Fin 2) (side : Fin 2) :
    Prog (Fin (p + 2) → Fin (p + 2) → Float64Val) := do
  let c ← Prog.each fun m : Fin (p + 2) =>
    match column p o m.val with
    | none => pure float64One
    | some none => pure float64Zero
    | some (some (e, n)) =>
      let q := M.div_rn (A.half side) (A.scale side e)
      Lib.rel q.IsFin (8 * u) (q.val ^ n)
  pure fun r m => M.mul_rn (A.hermite o r m) (c m)

/-- `matrix_power(self.derivative / h, e)`, line 327, with lines 52-58. -/
noncomputable def power (M : ArithModel) {p K k : ℕ} (A : CellArgs p K k) (side : Fin 2) (e : ℕ) :
    Prog (Fin (p + 2) → Fin (p + 2) → Float64Val) := do
  let D ← Prog.each fun r => Prog.each fun c => torch_quotient M (A.derivative r c) (A.half side)
  if e = 0 then pure (fun r c => if r = c then float64One else float64Zero)
  else if e = 1 then pure D
  else matmul_real M D D

/-! ## One entry of the arrays of lines 316-336 -/

/-- What the step makes for one derivative `(a, b)`, one scalar `f`, one mode. `C`, `Atil` are the entries of `C` and
`A` of lines 324, 325 (for every hold); the other fields are the steps to them. -/
structure CellRun (p k : ℕ) where
  T : Bool → Fin 2 → Fin (p + 2) → Fin (p + 2) → Float64Val
  raised : Fin k → Fin (p + 2) → Fin (p + 2) → Float64Val
  A1 : Fin k → Fin (p + 2) → Fin (p + 2) → Float64Val
  Atil : Fin k → Fin (p + 2) → Fin (p + 2) → Float64Val
  C1 : Fin k → Fin (p + 2) → Fin (p + 2) → ComplexF
  C : Fin k → Fin (p + 2) → Fin (p + 2) → ComplexF

/-- Lines 316-325 for scalar `f` and mode `a`. `T false` are the scaled tables of the majorants (their moduli are
taken), `T true` those of the values (monitor off). -/
noncomputable def majorants_and_values (M : ArithModel) {p K k : ℕ} (A : CellArgs p K k) (f : Fin 2) (a : Fin K) :
    Prog (CellRun p k) := do
  let T ← Prog.each fun v : Bool => Prog.each fun side => scaled M A (order f (A.mean a) side) side
  let raised ← Prog.each fun h => do
    let w ← raised_moduli (k := .complex) (fun q : Fin (p + 2) × Fin (p + 2) => A.g f a h q.1 q.2)
      (lit M (1 / 10 ^ 80))
    pure fun m n => w (m, n)
  let absT := fun side r c => Float64Val.abs (T false side r c)
  let A1 ← Prog.each fun h => matmul_real M (absT 0) (raised h)
  let Atil ← Prog.each fun h => matmul_real M (A1 h) (fun r c => absT 1 c r)
  let C1 ← Prog.each fun h => matmul_rc (T true 0) (A.g f a h)
  let C ← Prog.each fun h => matmul_cr_T (C1 h) (T true 1)
  pure ⟨T, raised, A1, Atil, C1, C⟩

/-- What the step makes of one derivative. `V` and `E` are the entries of lines 330-332, `bounds` of line 336. -/
structure CellOut (p k : ℕ) where
  Dv : Fin 2 → Fin (p + 2) → Fin (p + 2) → Float64Val
  De : Fin 2 → Fin (p + 2) → Fin (p + 2) → Float64Val
  V : Fin k → Fin (p + 2) → Fin (p + 2) → ComplexF
  E1 : Fin k → Fin (p + 2) → Fin (p + 2) → Float64Val
  E2 : Fin k → Fin (p + 2) → Fin (p + 2) → Float64Val
  E : Fin k → Fin (p + 2) → Fin (p + 2) → Float64Val
  raisedV : Fin k → Fin (p + 2) → Fin (p + 2) → Float64Val
  square : Fin k → Fin (p + 2) → Fin (p + 2) → Float64Val
  bounds : Fin (p + 2) → Fin (p + 2) → Float64Val

/-- Lines 330-336 for the derivative `jet`. The sum over the holds is in an unknown order, the square is one rounded
product (L5), the root is the rounded root. -/
noncomputable def derivatives (M : ArithModel) {p K k : ℕ} (A : CellArgs p K k) (R : CellRun p k) (jet : ℕ × ℕ) :
    Prog (CellOut p k) := do
  let order_of := fun side : Fin 2 => if side = 0 then jet.1 else jet.2
  let Dv ← Prog.each fun side => power M A side (order_of side)
  let V1 ← Prog.each fun h => matmul_rc (Dv 0) (R.C h)
  let V ← Prog.each fun h => matmul_cr_T (V1 h) (Dv 1)
  let De ← Prog.each fun side => power M A side (order_of side)
  let E1 ← Prog.each fun h => matmul_real M (De 0) (R.Atil h)
  let E2 ← Prog.each fun h => matmul_real M (E1 h) (fun r c => De 1 c r)
  let E := fun h m n => M.mul_rn (E2 h m n) (lit M (1 / 10 ^ 13))
  let r1 ← raised_moduli (k := .complex) (fun q : Fin k × Fin (p + 2) × Fin (p + 2) => V q.1 q.2.1 q.2.2)
    (lit M (1 / 10 ^ 100))
  let sum := fun h m n => M.add_rn (r1 (h, m, n)) (M.mul_rn (lit M (10 ^ 9)) (E h m n))
  let r2 ← raised_moduli (k := .real) (fun q : Fin k × Fin (p + 2) × Fin (p + 2) => sum q.1 q.2.1 q.2.2)
    (lit M (1 / 10 ^ 100))
  let square := fun h m n => M.mul_rn (r2 (h, m, n)) (r2 (h, m, n))
  let total ← Prog.each fun m => Prog.each fun n => torch.sum M (fun h => square h m n)
  pure ⟨Dv, De, V, E1, E2, E, fun h m n => r2 (h, m, n), square,
    fun m n => M.mul_rn (M.sqrt_rn (total m n)) (M.add_rn float64One (lit M (1 / 10 ^ 12)))⟩

/-- Line 333: the mode is active if the largest entry of the majorants is above 0. A "not a number" among them makes
the maximum "not a number" (L6), and then the comparison is false. -/
def active {p k : ℕ} (R : Fin 2 → CellRun p k) : Prop :=
  (∀ f h m n, (R f).Atil h m n ≠ .nan) ∧ ∃ f h m n, Float64Val.lt float64Zero ((R f).Atil h m n)

/-! ## The exact numbers -/

/-- The exact derivative matrix of Legendre series: `2 i + 1` in row `i`, column `j`, if `j > i` and `j - i` is
odd. -/
noncomputable def derivativeExact (p : ℕ) : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ := fun i j =>
  if i.val < j.val ∧ (j.val - i.val) % 2 = 1 then 2 * (i.val : ℝ) + 1 else 0

/-- The exact scaled table: the table `X` of the order `o`, its column `m` times the exact factor. `H` is the exact
half width. -/
noncomputable def scaledExact {p K k : ℕ} (A : CellArgs p K k) (X : Fin 2 → Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ)
    (H : Fin 2 → ℝ) (o side : Fin 2) : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ := fun r m =>
  X o r m * match column p o m.val with
    | none => 1
    | some none => 0
    | some (some (e, n)) => (H side / (A.scale side e).val) ^ n

/-- The exact coefficients `c` of the derivative `(a, b)` of scalar `f`, mode `a`, hold `h`. -/
noncomputable def coefficientExact {p K k : ℕ} (A : CellArgs p K k)
    (X : Fin 2 → Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ) (H : Fin 2 → ℝ) (jet : ℕ × ℕ) (f : Fin 2) (a : Fin K)
    (h : Fin k) : Matrix (Fin (p + 2)) (Fin (p + 2)) ℂ :=
  let T := fun side => (scaledExact A X H (order f (A.mean a) side) side).map (fun x => (x : ℂ))
  let D := fun (side : Fin 2) (e : ℕ) => (((H side)⁻¹ • derivativeExact p) ^ e).map (fun x => (x : ℂ))
  D 0 jet.1 * (T 0 * (Matrix.of (fun m n => (A.g f a h m n).val)) * (T 1).transpose) * (D 1 jet.2).transpose

/-! ## The statement -/

/-- The assumptions of `cell`. `X o` is the exact table of the order `2 + o` filled with zeros; `H` the exact half
widths. `H_range`, `ratio` are NOT on the page, which asks only that half widths and scales are positive: without a
range the unwatched power and product of lines 297-299 could be tiny or overflow (they stand for the monitor at
`:298-300`). No line of the program tests the two lower limits. `table_size` is the test of line 264.
`coefficients` has `10^21`, because the test of line 265 bounds the rounded modulus by `10^20`, not the exact one. `table_basis`: the columns of `X` are the Legendre coefficients of the functions of `hermite_legendre_table`
(the statement of that function); the counts of zeros that the three real products need must be derived from it. -/
structure CellFacts (M : ArithModel) {p K k : ℕ} (A : CellArgs p K k)
    (X : Fin 2 → Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ) (H : Fin 2 → ℝ) : Prop where
  p_lo : 4 ≤ p
  p_hi : p + 1 ≤ 48
  holds_le : k ≤ 1000
  H_range : ∀ side, (2 : ℝ) ^ (-60 : ℤ) ≤ H side ∧ H side ≤ 1
  ratio : ∀ side e, (2 : ℝ) ^ (-400 : ℤ) ≤ H side / (A.scale side e).val ∧
    H side / (A.scale side e).val ≤ 2 ^ (400 : ℤ)
  half_fin : ∀ side, (A.half side).IsFin
  half_err : ∀ side, |(A.half side).val - H side| ≤ u * H side
  scale_fin : ∀ side e, (A.scale side e).IsFin ∧ 0 < (A.scale side e).val
  derivative_exact : ∀ r c, (A.derivative r c).IsFin ∧ (A.derivative r c).val = derivativeExact p r c
  table_err : ∀ o r m, (A.hermite o r m).IsFin ∧ |(A.hermite o r m).val - X o r m| ≤ 2 * u * |X o r m| ∧
    (X o r m = 0 → A.hermite o r m = float64Zero)
  table_size : ∀ o r m, (A.hermite o r m).val = 0 ∨ 1 / 10 ^ 20 < |(A.hermite o r m).val|
  table_basis : ∀ o : Fin 2, ∃ (W : Matrix (Fin (2 * (2 + o.val))) (Fin (2 * (2 + o.val))) ℝ) (c : ℕ → Float64Val),
    holds.fields.vertex_rows (2 + o.val) * W = 1 ∧
    ∀ j : Fin (p + 2), j.val < p + (2 + o.val) - 1 →
      holds.fields.basis (2 + o.val) p W (fun n => (c n).val) j.val
        = ∑ i : Fin (p + 2), Polynomial.C (X o i j) * holds.fields.legP i.val
  table_zero : ∀ (o : Fin 2) (r j : Fin (p + 2)), p + (2 + o.val) - 1 ≤ j.val → X o r j = 0
  coefficients : ∀ f a h m n, (A.g f a h m n).IsFin ∧ ‖(A.g f a h m n).val‖ ≤ 10 ^ 21

/-- "No event" of the range monitor for one product of real matrices (`Assumptions.md`, section 4, "Matrix
products"): each product is 0 because a factor is 0, or it is not tiny. -/
def Quiet {n : ℕ} (X Y : Fin n → Fin n → Float64Val) : Prop :=
  ∀ r c m, (X r m).val * (Y m c).val = 0 ∨ (2 : ℝ) ^ (-1003 : ℤ) ≤ |(X r m).val * (Y m c).val|

/-- The watched products: the majorants (lines 320-323, the monitor is on) and those of `E`. The square of line 336
is watched too, but needs no hypothesis: its base is 0 or at least the floor `10^-100`. -/
structure NoEvents (M : ArithModel) {p k : ℕ} (R : CellRun p k) (out : CellOut p k) : Prop where
  A1 : ∀ h, Quiet (fun r c => Float64Val.abs (R.T false 0 r c)) (R.raised h)
  Atil : ∀ h, Quiet (R.A1 h) (fun r c => Float64Val.abs (R.T false 1 c r))
  E1 : ∀ h, Quiet (out.De 0) (R.Atil h)
  E2 : ∀ h, Quiet (out.E1 h) (fun r c => out.De 1 c r)
  E : ∀ h m n, (out.E2 h m n).val = 0 ∨ (2 : ℝ) ^ (-960 : ℤ) ≤ |(out.E2 h m n).val|

/-- **`HoldErrors.cell`**, the conclusions of the page.

1. `active`: a mode that is not active has `c = 0` for every hold, IF all majorants `Atil` are finite; an active mode
has a true coefficient that is not 0. All `Atil` are finite if the entries of the table and the quotients half width
over scale are at most `2^100` (the data: at most 10.1, (D7)).
2. and 3. No `B` is below 0. At every place where `B` is finite, for every hold: `V` and `E` are finite,
`|V - c| <= 81/100 E`, `E = 0` gives `V = c = 0`, and `B` is at least the length in `l^2` over the holds of
`|V| + 10^9 E` and of `c`.
4. A later call, after the entry has left the cache (line 694, used by `cell_errors`): its `V`, where finite, has
`|V' - c| <= 81/100 E` with the `E` of the FIRST call. That call runs inside `monitor.free()` (line 677), so nothing
is assumed about events in it. -/
def HoldErrors.cell.Contract : Prop :=
  ∀ (M : ArithModel) (p K k : ℕ) (A : CellArgs p K k) (X : Fin 2 → Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ)
    (H : Fin 2 → ℝ), CellFacts M A X H →
    ∀ (a : Fin K) (R : Fin 2 → CellRun p k), (∀ f, R f ∈ majorants_and_values M A f a) →
    ∀ (jet : ℕ × ℕ), jet.1 + jet.2 ≤ 2 → ∀ (f : Fin 2) (out : CellOut p k), out ∈ derivatives M A (R f) jet →
      NoEvents M (R f) out →
      (¬active R → (∀ f h m n, ((R f).Atil h m n).IsFin) → ∀ h, coefficientExact A X H jet f a h = 0) ∧
      (active R → ∃ f h m n, (A.g f a h m n).val ≠ 0) ∧
      ((∀ o r m, |(A.hermite o r m).val| ≤ 2 ^ (100 : ℤ)) →
        (∀ side e, H side / (A.scale side e).val ≤ 2 ^ (100 : ℤ)) → ∀ f h m n, ((R f).Atil h m n).IsFin) ∧
      (∀ m n, NonNegOrInf (out.bounds m n)) ∧
      (∀ (R' : Fin 2 → CellRun p k), (∀ f, R' f ∈ majorants_and_values M A f a) → ∀ out' ∈ derivatives M A (R' f) jet,
        ∀ m n, (out.bounds m n).IsFin → ∀ h, (out'.V h m n).IsFin →
          ‖(out'.V h m n).val - coefficientExact A X H jet f a h m n‖ ≤ 81 / 100 * (out.E h m n).val ∧
          ((out.E h m n).val = 0 → (out'.V h m n).val = 0)) ∧
      (∀ m n, (out.bounds m n).IsFin →
        (∀ h, (out.V h m n).IsFin ∧ (out.E h m n).IsFin ∧
          ‖(out.V h m n).val - coefficientExact A X H jet f a h m n‖ ≤ 81 / 100 * (out.E h m n).val ∧
          ((out.E h m n).val = 0 → (out.V h m n).val = 0 ∧ coefficientExact A X H jet f a h m n = 0)) ∧
        Real.sqrt (∑ h, (‖(out.V h m n).val‖ + 10 ^ 9 * (out.E h m n).val) ^ 2) ≤ (out.bounds m n).val ∧
        Real.sqrt (∑ h, ‖coefficientExact A X H jet f a h m n‖ ^ 2) ≤ (out.bounds m n).val)

end holds.enclosures
