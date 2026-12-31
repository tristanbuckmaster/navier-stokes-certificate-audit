import Audit.holds.enclosures
import Audit.Common.Sum
import Audit.Common.CheckedProduct
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# `holds/enclosures.py`: the error bounds, definitions and statements

Page: `enclosures.md`, sections `family_part`, `HoldErrors.form`, `HoldErrors.cell_errors`, `HoldErrors._quadrature`.
Here are only definitions. Each statement is a `Prop` named `...Contract`. Nothing here is a theorem.
The proofs stand in the files whose names begin with `EnclosuresErrors`.

What is taken from other functions, in the words of their sections, stands as a hypothesis. `raised_moduli` is used
through `err.Raised` (its contract is in `EnclosuresCell.lean`), `_majorants` and `HoldSplines.columns` through the
hypotheses of the statements that need them.
-/

open NSOrbit NSOrbit.KitFloat Common Assume
open holds.covers (pyMax)

namespace holds.enclosures

/-! ## Small operations of the libraries -/

namespace err

/-- `1 + x` of Python, with the decimal `x` of the text. -/
noncomputable def onePlus (M : ArithModel) (x : ℝ) : Float64Val := M.add_rn float64One (lit M x)

/-- `amin` (L6): one of the entries and not above any other; "not a number" is handed on. -/
def amin {ι : Type} (x : ι → Float64Val) : Prog Float64Val :=
  Prog.any fun r => (∃ i, r = x i) ∧ (r = .nan ∨ ∀ i, r.le (x i))

/-- What the contract of `raised_moduli` gives for one finite entry `v` with the result `b` (`5u + 4u^2 <= 6u`). -/
def Raised (floor : ℝ) (v : ℂ) (b : Float64Val) : Prop :=
  b.IsFin ∧ 0 ≤ b.val ∧ (v = 0 → b.val = 0) ∧ (v ≠ 0 → floor ≤ b.val) ∧ (1 - 6 * u) * ‖v‖ ≤ b.val

/-- An array on the card divided by a number of Python (L5): the product with the rounded inverse, or the quotient. -/
def div_number (M : ArithModel) (x c : Float64Val) : Prog Float64Val :=
  Prog.any fun r => r = M.mul_rn x (M.div_rn float64One c) ∨ r = M.div_rn x c

/-- cuBLAS, one entry of a matrix product: `Checked true` is assumed of it (`Assumptions.md`, section 5, row "Matrix
products"; for the certified run it is tested number by number (`CUDA.md`, section (d))), and one fact more for a diagonal entry (`diag`; then `a = b`): a finite
result is not below 0. `Checked` does not give it for line 741; it follows from the form of the sum (P4), since there
every product is a square (`SquareSum.nonneg`, `SquareSumSign.lean`). -/
def cublas (diag : Prop) {N : ℕ} (a b : Fin N → Float64Val) : Prog Float64Val :=
  Prog.any fun r => Checked true a b r ∧ (diag → r.IsFin → 0 ≤ r.val)

/-- Some number passes this, also on the diagonal: the condition is not empty. -/
lemma exists_cublas (M : ArithModel) (diag : Prop) {N : ℕ} (a b : Fin N → Float64Val) (same : diag → a = b) :
    ∃ r, r ∈ cublas diag a b := by
  obtain ⟨r, h⟩ := exists_checkedSigned M a b
  refine ⟨r, Prog.mem_any.2 ⟨h.checked, fun d rf => (h.nonneg fun k hk => ?_).2 rf⟩⟩
  have e := same d
  subst e
  unfold NegProduct at hk
  rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases hv : a k <;> rw [hv] at h1 h2 <;>
    simp [Float64Val.lt, float64Zero] at h1 h2 <;> linarith

end err

/-! ## `family_part`, the running sum of line 774 -/

/-- `family_part`, lines 771-776, the step of line 774: the two numbers `err2` of the cells are added in the order of
the cells. The sum starts at the whole number 0. A cell without spline columns, and each cell of the family `b`, adds
two zeros. -/
noncomputable def family_part.rounding2 (M : ArithModel) (err2 : List (Float64Val × Float64Val)) :
    Float64Val × Float64Val :=
  (err2.foldl (fun s e => M.add_rn s e.1) float64Zero, err2.foldl (fun s e => M.add_rn s e.2) float64Zero)

/-- The sum of line 774 loses at most a factor `1 - u` for each cell. With at most 8000 cells the factor `1.001` of
`holds/splines.py:442` pays this by far. That the `err2` are never below 0 is the contract of
`HoldSplines.columns`. -/
def family_part.Contract : Prop :=
  ∀ (M : ArithModel) (err2 : List (Float64Val × Float64Val)), (∀ e ∈ err2, NonNegOrInf e.1 ∧ NonNegOrInf e.2) →
    let R := family_part.rounding2 M err2
    NonNegOrInf R.1 ∧ NonNegOrInf R.2 ∧
    (R.1.IsFin → (∀ e ∈ err2, e.1.IsFin) ∧ (1 - u) ^ err2.length * (err2.map fun e => e.1.val).sum ≤ R.1.val ∧
      (err2.length ≤ 8000 → (err2.map fun e => e.1.val).sum ≤ (1 + 1 / 10 ^ 11) * R.1.val)) ∧
    (R.2.IsFin → (∀ e ∈ err2, e.2.IsFin) ∧ (1 - u) ^ err2.length * (err2.map fun e => e.2.val).sum ≤ R.2.val ∧
      (err2.length ≤ 8000 → (err2.map fun e => e.2.val).sum ≤ (1 + 1 / 10 ^ 11) * R.2.val))

/-! ## `HoldErrors.form` -/

namespace HoldErrors.form

/-- What the formulas of lines 344-433 read. `sg` is `s ** gamma`, `iok` is `unit / k_theta`, `k` is `k_theta`,
`eps0` is `eps0`, `epsgam` is `eps0 + gamma` (the program computes it, one rounding), `jet a b f` is
`jets_at[a, b][f]`. -/
inductive Leaf
  | t | s | x | Q | ri | chi | ch1 | sg | unit | w | beta | iok | k
  | two | four | eight | eps0 | gamma | epsgam
  | jet (a b : Fin 3) (f : Fin 2)

/-- A formula of the program: it has only sums, products and `sgn`. -/
inductive Expr
  | v (l : Leaf)
  | add (a b : Expr)
  | mul (a b : Expr)
  | sgn (a : Expr)

instance : Add Expr := ⟨.add⟩
instance : Mul Expr := ⟨.mul⟩

/-- The formulas, lines 355-432, in the order of the program. `.inl i` is `U[i]`, `.inr (i, j)` is `D[i][j]`. -/
def tree (mean : Bool) : Fin 3 ⊕ Fin 3 × Fin 3 → Expr :=
  let t : Expr := .v .t
  let s : Expr := .v .s
  let x : Expr := .v .x
  let Q : Expr := .v .Q
  let ri : Expr := .v .ri
  let chi : Expr := .v .chi
  let ch1 : Expr := .v .ch1
  let sg : Expr := .v .sg
  let unit : Expr := .v .unit
  let w : Expr := .v .w
  let beta : Expr := .v .beta
  let iok : Expr := .v .iok
  let k : Expr := .v .k
  let two : Expr := .v .two
  let four : Expr := .v .four
  let eight : Expr := .v .eight
  let eps0 : Expr := .v .eps0
  let gamma : Expr := .v .gamma
  let epsgam : Expr := .v .epsgam
  let Q2 := Q * Q
  let st := t * s
  let lam := eps0 * s + Expr.sgn (gamma * t) + unit * w * beta * chi
  let pref := (if mean then t else t * t) * sg
  let c0 := if mean then pref else pref * Q2 * Q2
  let c1 := Expr.sgn (four * x * Q2 * pref)
  let c2 := pref * (eight * x * x + Expr.sgn (four * Q2))
  let J (a b : Fin 3) (f : Fin 2) : Expr := .v (.jet a b f)
  let Pd (a b : Fin 3) (f : Fin 2) : Expr :=
    if mean || b == 0 then c0 * J a b f
    else if b == 1 then c0 * J a 1 f + c1 * J a 0 f
    else c0 * J 0 2 f + two * c1 * J 0 1 f + c2 * J 0 0 f
  let lift0 (b : Fin 3) (f : Fin 2) := Pd 0 b f
  let lift1 (b : Fin 3) (f : Fin 2) := st * Pd 1 b f + lam * Pd 0 b f
  let lift2 (f : Fin 2) :=
    st * st * Pd 2 0 f + (st * (s + Expr.sgn t + two * lam)) * Pd 1 0 f
      + (lam * lam + Expr.sgn (epsgam * st) + two * unit * w * beta * chi * ch1) * Pd 0 0 f
  let A0 := lift0 0 0
  let A1 := lift1 0 0
  let uR := if mean then Expr.sgn (Q2 * lift0 1 0) + two * x * A0 else A0
  let uT := if mean then Expr.sgn (A1 + two * A0) else lift0 0 1
  let uP := if mean then lift0 0 1 else iok * (A1 + two * A0 + Expr.sgn (Q2 * lift0 1 1) + two * x * uT)
  let A1x := lift1 1 0
  let uR_R := if mean then Expr.sgn (Q2 * A1x) + two * x * A1 else A1
  let uR_x := if mean then Expr.sgn (Q2 * lift0 2 0) + four * x * lift0 1 0 + two * A0 else lift0 1 0
  let uT_R := if mean then Expr.sgn (lift2 0 + two * A1) else lift1 0 1
  let uT_x := if mean then Expr.sgn (A1x + two * lift0 1 0) else lift0 1 1
  let uP_R := if mean then lift1 0 1
    else iok * (lift2 0 + two * A1 + Expr.sgn (Q2 * lift1 1 1) + two * x * uT_R)
  let uP_x := if mean then lift0 1 1
    else iok * (A1x + two * uR_x + Expr.sgn (Q2 * lift0 2 1) + four * x * uT_x + two * uT)
  let ik := unit * k
  let phi0 := if mean then Expr.sgn (Q * uP) else (ik * Q * pref * Q2) * J 0 0 0 + Expr.sgn (Q * uP)
  let phi1 := if mean then Expr.sgn (x * uP) else ik * uT + Expr.sgn (x * uP)
  let phi2 := if mean then uR + x * uT else ik * uP + uR + x * uT
  Sum.elim ![uR, Q * uT, Q * uP] fun p =>
    (![![uR_R * ri, Expr.sgn (Q * ri) * (uR_x + uT), phi0 * ri],
       ![(Q * ri) * uT_R, (x * uT + Expr.sgn (Q2 * uT_x) + uR) * ri, phi1 * ri],
       ![(Q * ri) * uP_R, (x * uP + Expr.sgn (Q2 * uP_x)) * ri, phi2 * ri]] : Fin 3 → Fin 3 → Expr) p.1 p.2

/-- The exact value of a formula in the version for values (`sgn a = -a`). -/
noncomputable def exact (ex : Leaf → ℂ) : Expr → ℂ
  | .v l => ex l
  | .add a b => exact ex a + exact ex b
  | .mul a b => exact ex a * exact ex b
  | .sgn a => -exact ex a

/-- The same formula with moduli and plus signs (`sgn a = a`). -/
def dom (B : Leaf → ℝ) : Expr → ℝ
  | .v l => B l
  | .add a b => dom B a + dom B b
  | .mul a b => dom B a * dom B b
  | .sgn a => dom B a

/-- The rounded values. Real and complex arrays, with the errors of the page: a sum `u`, a product `3u` times the
moduli, a change of sign is exact. No very small numbers here: the page counts them under `cell_errors`. -/
noncomputable def values (env : Leaf → ℂ) : Expr → Prog ℂ
  | .v l => pure (env l)
  | .add a b => do
    let x ← values env a
    let y ← values env b
    Prog.any fun r => ‖r - (x + y)‖ ≤ u * ‖x + y‖
  | .mul a b => do
    let x ← values env a
    let y ← values env b
    Prog.any fun r => ‖r - x * y‖ ≤ 3 * u * (‖x‖ * ‖y‖)
  | .sgn a => do
    let x ← values env a
    pure (-x)

/-- The version for bounds on real doubles (`sgn a = a`). -/
noncomputable def rounded (M : ArithModel) (env : Leaf → Float64Val) : Expr → Float64Val
  | .v l => env l
  | .add a b => M.add_rn (rounded M env a) (rounded M env b)
  | .mul a b => M.mul_rn (rounded M env a) (rounded M env b)
  | .sgn a => rounded M env a

/-- (M) of the page: the range monitor saw no event at any product of the formula. -/
def Quiet (M : ArithModel) (env : Leaf → Float64Val) : Expr → Prop
  | .v _ => True
  | .add a b => Quiet M env a ∧ Quiet M env b
  | .mul a b => Quiet M env a ∧ Quiet M env b ∧
      Monitor.small ((rounded M env a).val * (rounded M env b).val)
        (M.mul_rn (rounded M env a) (rounded M env b)) = false
  | .sgn a => Quiet M env a

/-- The factor by which a held argument of the version for values can differ: the seven arguments `eta_a`, `s ** gamma`
a power of `s` with `5u`, `i / k` with `16u`, `eps0 + gamma` with `u`, the jets `eta_J`; the other leaves are exact. -/
noncomputable def weight (etaA etaJ : ℝ) (gam : ℕ) : Leaf → ℝ
  | .t | .s | .x | .Q | .ri | .chi | .ch1 => 1 + etaA
  | .sg => (1 + 5 * u) * (1 + etaA) ^ gam
  | .iok => 1 + 16 * u
  | .epsgam => 1 + u
  | .jet _ _ _ => 1 + etaJ
  | _ => 1

/-- For bounds: a computed leaf is at least `(1 - u) ^ leafCost` times its value in `B`. The library bounds of the
page are `1 - 5u` for `s ** gamma` and `1 - 16u` for `1. / k_theta`, so the numbers are 6 and 17 (`supply_sg`,
`supply_iok`). `eps0 + gamma` has one rounding. -/
def leafCost : Leaf → ℕ
  | .sg => 6
  | .iok => 17
  | .epsgam => 1
  | _ => 0

def isJet : Leaf → Bool
  | .jet _ _ _ => true
  | _ => false

end HoldErrors.form

/-- `HoldErrors.form`, values (majorant `False`): `U` and `D`. The family `X` computes only `U`. -/
noncomputable def HoldErrors.form (mean : Bool) (env : HoldErrors.form.Leaf → ℂ) :
    Prog ((Fin 3 → ℂ) × (Fin 3 → Fin 3 → ℂ)) := do
  let U ← Prog.each fun i => HoldErrors.form.values env (HoldErrors.form.tree mean (.inl i))
  let D ← Prog.each fun i => Prog.each fun j => HoldErrors.form.values env (HoldErrors.form.tree mean (.inr (i, j)))
  pure (U, D)

/-- `HoldErrors.form`, bounds (majorant `True`): `U` and `D`. -/
noncomputable def HoldErrors.form.majorant (M : ArithModel) (mean : Bool) (env : HoldErrors.form.Leaf → Float64Val) :
    (Fin 3 → Float64Val) × (Fin 3 → Fin 3 → Float64Val) :=
  (fun i => HoldErrors.form.rounded M env (HoldErrors.form.tree mean (.inl i)),
   fun i j => HoldErrors.form.rounded M env (HoldErrors.form.tree mean (.inr (i, j))))

open HoldErrors.form in
/-- Values: every entry is the exact formula up to `(83u + 14 eta_a + gamma eta_a + eta_J)` times the formula with
moduli, products of these small numbers included. The page writes `90u`. Of these, four belong to the change to
`to_cyl` and three to the phase factor in `_quadrature`, so `form` itself may use 83. -/
def HoldErrors.form.ValuesContract : Prop :=
  ∀ (mean : Bool) (gam : ℕ) (etaA etaJ : ℝ), 0 ≤ etaA → 0 ≤ etaJ →
    ∀ (ex env : Leaf → ℂ) (B : Leaf → ℝ), (∀ l, ‖ex l‖ ≤ B l) →
      (∀ l, ‖env l - ex l‖ ≤ (weight etaA etaJ gam l - 1) * B l) →
      ∀ out ∈ HoldErrors.form mean env,
        (∀ i, ‖out.1 i - exact ex (tree mean (.inl i))‖ ≤
          ((1 + u) ^ 83 * (1 + etaA) ^ (14 + gam) * (1 + etaJ) - 1) * dom B (tree mean (.inl i))) ∧
        (∀ i j, ‖out.2 i j - exact ex (tree mean (.inr (i, j)))‖ ≤
          ((1 + u) ^ 83 * (1 + etaA) ^ (14 + gam) * (1 + etaJ) - 1) * dom B (tree mean (.inr (i, j))))

open HoldErrors.form in
/-- Bounds: for complex arguments whose moduli are at most `B`, the jets in `l^2` over the `H` holds, each finite
entry is at least `1 - 100u` times the `l^2` norm over the holds of the exact entry. A held argument dominates `B`
(up to the roundings inside `s ** gamma` and `1 / k`). -/
def HoldErrors.form.BoundsContract : Prop :=
  ∀ (M : ArithModel) (mean : Bool) (H : ℕ) (env : Leaf → Float64Val) (B : Leaf → ℝ) (ex : Fin H → Leaf → ℂ),
    (∀ l, 0 ≤ B l) → (∀ h l, isJet l = false → ‖ex h l‖ ≤ B l) →
    (∀ a b f, Real.sqrt (∑ h, ‖ex h (.jet a b f)‖ ^ 2) ≤ B (.jet a b f)) →
    (∀ l, NonNegOrInf (env l) ∧ ((env l).IsFin → (1 - u) ^ leafCost l * B l ≤ (env l).val)) →
    ∀ e, Quiet M env (tree mean e) → (rounded M env (tree mean e)).IsFin →
      (1 - 100 * u) * Real.sqrt (∑ h, ‖exact (ex h) (tree mean e)‖ ^ 2) ≤ (rounded M env (tree mean e)).val

def HoldErrors.form.Contract : Prop := HoldErrors.form.ValuesContract ∧ HoldErrors.form.BoundsContract

/-! ## `HoldErrors.cell_errors` -/

namespace HoldErrors.cell_errors

/-- Lines 592-594 for one mode and one kind: `b c i` is the raised modulus of the entry `i` (hold, degree, degree) of
the component `c`. -/
noncomputable def stored_sq (M : ArithModel) {nc n : ℕ} (b : Fin nc → Fin n → Float64Val) (r2 : Float64Val) :
    Prog Float64Val := do
  let inner ← Prog.each fun c => torch.sum M fun i =>
    M.mul_rn (M.mul_rn (M.mul_rn (b c i) (b c i)) r2) (err.onePlus M (1 / 10 ^ 12))
  torch.sum M inner

/-- `legendre_norms`: `sqrt(2i + 1)` (`__init__`, line 274). -/
noncomputable def legendre_norm (M : ArithModel) (i : ℕ) : Float64Val := M.sqrt_rn (lit M (2 * i + 1))

/-- Lines 598-603 for one mode, one kind and one pair of degrees `(i, j)`: `b` runs over holds and components,
`width` is `box[1] - box[0]`. -/
noncomputable def col_bound (M : ArithModel) {m : ℕ} (b : Fin m → Float64Val) (i j : ℕ) (width : Float64Val) :
    Prog Float64Val := do
  let sq ← torch.sum M fun a => M.mul_rn (b a) (b a)
  let q ← err.div_number M
    (M.mul_rn (M.sqrt_rn sq) (M.mul_rn (legendre_norm M i) (legendre_norm M j))) width
  pure (M.mul_rn q (err.onePlus M (1 / 10 ^ 12)))

/-- One quotient of line 612: `2 * maj / (rho - 1) * rho ** -N`. -/
noncomputable def ratio (M : ArithModel) (maj rho pw : Float64Val) : Float64Val :=
  M.mul_rn (M.div_rn (M.mul_rn float64Two maj) (M.sub_rn rho float64One)) pw

/-- What lines 612-621 compute for one piece. `i : ι` is a pair (mode, kind). -/
structure Out (ι : Type) where
  pw : Fin 6 → Float64Val
  cheb : Fin 2 → ι → Float64Val
  low : ι → Float64Val
  eps : ι → Float64Val
  rem : ι → Float64Val

open Classical in
/-- Lines 612-614 and 621. `maj a r i` is the majorant of axis `a` and ellipse `r`. -/
noncomputable def test (M : ArithModel) {ι : Type} (maj : Fin 2 → Fin 6 → ι → Float64Val)
    (rho : Fin 6 → Float64Val) (lebesgue : Float64Val) : Prog (Out ι) := do
  let pw ← Prog.each fun r => Lib.rel (rho r).IsFin (6 * u) ((rho r).val ^ (-18 : ℤ))
  let cheb ← Prog.each fun a => Prog.each fun i => err.amin fun r => ratio M (maj a r i) (rho r) (pw r)
  let m1 ← Prog.each fun a => Prog.each fun i => err.amin fun r => maj a r i
  let low ← Prog.each fun i => err.amin fun a => m1 a i
  let eps := fun i => M.mul_rn (lit M (1 / 10 ^ 9)) (low i)
  let rem := fun i => M.add_rn
    (M.add_rn (M.mul_rn (M.add_rn (cheb 0 i) (M.mul_rn lebesgue (cheb 1 i))) float64Two) (eps i))
    (M.mul_rn (lit M (1 / 10 ^ 100)) (if Float64Val.lt float64Zero (eps i) then float64One else float64Zero))
  pure ⟨pw, cheb, low, eps, rem⟩

/-- Lines 615-616: the piece is too coarse along the axis `a`. -/
def coarse (M : ArithModel) {ι : Type} (o : Out ι) (lebesgue tol : Float64Val) (a : Fin 2) : Prop :=
  (∃ i, Float64Val.lt (M.div_rn tol float64Two) (M.mul_rn (o.cheb a i) (![float64One, lebesgue] a))) ∨
    ¬ ∀ i, (o.cheb a i).IsFin

open Classical in
/-- The decision for one piece, lines 614-621: two flags "coarse"; a piece that is kept must pass `eps_s < 1e51`. -/
noncomputable def piece (M : ArithModel) {ι : Type} (maj : Fin 2 → Fin 6 → ι → Float64Val)
    (rho : Fin 6 → Float64Val) (lebesgue tol : Float64Val) : Prog (Bool × Bool × Out ι) := do
  let o ← test M maj rho lebesgue
  Prog.require (¬ coarse M o lebesgue tol 0 → ¬ coarse M o lebesgue tol 1 →
    ∀ i, Float64Val.lt (o.eps i) (lit M (10 ^ 51)))
  pure (decide (coarse M o lebesgue tol 0), decide (coarse M o lebesgue tol 1), o)

/-- (M): no event of the range monitor in lines 612 and 614. -/
def Quiet (M : ArithModel) {ι : Type} (maj : Fin 2 → Fin 6 → ι → Float64Val) (rho : Fin 6 → Float64Val)
    (o : Out ι) : Prop :=
  (∀ a r i, Monitor.small (maj a r i).val (ratio M (maj a r i) (rho r) (o.pw r)) = false) ∧
    ∀ i, Monitor.small (o.low i).val (o.eps i) = false

/-- The exact remainder of the cut series after degree 18 on the ellipse `rho` with the majorant `m`. -/
noncomputable def delta (m rho : ℝ) : ℝ := 2 * m / ((rho - 1) * rho ^ 18)

/-- A piece with its outer interval `[row.a, row.b]` and its inner interval `[c, d]`. -/
structure Piece where
  row : holds.covers.pieces.Row
  c : Float64Val
  d : Float64Val

/-- Line 629. -/
noncomputable def mid (M : ArithModel) (lo hi : Float64Val) : Float64Val :=
  M.div_rn (M.add_rn lo hi) float64Two

noncomputable def split_outer (M : ArithModel) (q : Piece) : List Piece :=
  [{ q with row := { q.row with b := mid M q.row.a q.row.b } },
   { q with row := { q.row with a := mid M q.row.a q.row.b } }]

noncomputable def split_inner (M : ArithModel) (q : Piece) : List Piece :=
  [{ q with d := mid M q.c q.d }, { q with c := mid M q.c q.d }]

/-- Lines 623-635: the halves of a coarse piece. -/
noncomputable def halves (M : ArithModel) (q : Piece) (c0 c1 : Bool) : List Piece :=
  let subs := if c0 then split_outer M q else [q]
  if c1 then subs.flatMap (split_inner M) else subs

/-- Lines 606-639: at most `n` rounds; the list must be empty at the beginning of a round. -/
noncomputable def loop (M : ArithModel) {β : Type} (tst : Piece → Prog (Bool × Bool × β)) :
    ℕ → List Piece → Prog (List (Piece × β))
  | _, [] => pure []
  | 0, _ :: _ => Prog.any fun _ => False
  | n + 1, q :: qs => do
    let ps := q :: qs
    let res ← Prog.each fun a : Fin ps.length => tst (ps.get a)
    let kept := (List.finRange ps.length).filterMap fun a =>
      if (res a).1 || (res a).2.1 then none else some (ps.get a, (res a).2.2)
    let refined := (List.finRange ps.length).flatMap fun a =>
      if (res a).1 || (res a).2.1 then halves M (ps.get a) (res a).1 (res a).2.1 else []
    let rest ← loop M tst n refined
    pure (kept ++ rest)

/-- Finite ends in their order, not larger than the sides of the page. -/
structure Good (q : Piece) : Prop where
  a_fin : q.row.a.IsFin
  b_fin : q.row.b.IsFin
  c_fin : q.c.IsFin
  d_fin : q.d.IsFin
  ab : q.row.a.val ≤ q.row.b.val
  cd : q.c.val ≤ q.d.val
  a_size : |q.row.a.val| ≤ 5800
  b_size : |q.row.b.val| ≤ 5800
  c_size : |q.c.val| ≤ 5800
  d_size : |q.d.val| ≤ 5800

/-- The point `(v, k)` of the outer and inner variable lies in the piece. -/
def Mem (q : Piece) (v k : ℝ) : Prop :=
  q.row.a.val ≤ v ∧ v ≤ q.row.b.val ∧ q.c.val ≤ k ∧ k ≤ q.d.val

/-- `p` is a part of `q`: same mesh cell, kind and sides, smaller intervals. -/
def Within (p q : Piece) : Prop :=
  p.row.i = q.row.i ∧ p.row.j = q.row.j ∧ p.row.kind = q.row.kind ∧ p.row.lo = q.row.lo ∧ p.row.hi = q.row.hi ∧
    q.row.a.val ≤ p.row.a.val ∧ p.row.b.val ≤ q.row.b.val ∧ q.c.val ≤ p.c.val ∧ p.d.val ≤ q.d.val

/-- The Legendre polynomials orthonormal on `[-1, 1]` (classical: orthonormality, and `|P_i| <= 1`). -/
structure LegendreBasis (phi : ℕ → ℝ → ℝ) (d : ℕ) : Prop where
  cont : ∀ i ≤ d, Continuous (phi i)
  ortho : ∀ i ≤ d, ∀ j ≤ d, ∫ x in (-1 : ℝ)..1, phi i x * phi j x = if i = j then 1 else 0
  bound : ∀ i ≤ d, ∀ x : ℝ, -1 ≤ x → x ≤ 1 → phi i x ^ 2 ≤ (2 * (i : ℝ) + 1) / 2

/-- The spline with the coefficients `C` in the orthonormal polynomials of the square cell of side `h`. -/
noncomputable def spline (phi : ℕ → ℝ → ℝ) (d : ℕ) (C : Fin (d + 1) → Fin (d + 1) → ℂ) (r1 z1 h r z : ℝ) : ℂ :=
  ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
    C i j * ((2 / h * phi i (2 * (r - r1) / h - 1) * phi j (2 * (z - z1) / h - 1) : ℝ) : ℂ)

/-- Lines 592-594, the cell inside `R_3`: `e2` bounds the integral of the spline, and it is 0 or above `1e-121`.
`(D3)` of the page is the last hypothesis. -/
def stored_sq.Contract : Prop :=
  ∀ (M : ArithModel) (d H nc n : ℕ) (phi : ℕ → ℝ → ℝ)
    (C : Fin nc → Fin H → Fin (d + 1) → Fin (d + 1) → ℂ) (b : Fin nc → Fin n → Float64Val)
    (e : Fin n ≃ Fin H × Fin (d + 1) × Fin (d + 1)) (r2 : Float64Val) (r1 z1 h D : ℝ),
    LegendreBasis phi d → 1 ≤ d → d ≤ 12 → H ≤ 1000 → nc ≤ 9 →
    (∀ c k, err.Raised (1 / 10 ^ 60) (C c (e k).1 (e k).2.1 (e k).2.2) (b c k)) →
    0 < h → r2.IsFin → r2.val = r1 + h → 0 ≤ r1 → 5 / 4 ≤ r2.val → r2.val ≤ D →
    (d : ℝ) * (d + 1) * (80 * D / h + 6) * u ≤ 9 / 10 ^ 10 →
    ∀ out ∈ stored_sq M b r2, out.IsFin →
      (∑ c, ∑ q, ∫ z in z1..(z1 + h), ∫ r in r1..(r1 + h), r * ‖spline phi d (C c q) r1 z1 h r z‖ ^ 2) ≤ out.val ∧
      (out.val = 0 ∨ 1 / 10 ^ 121 ≤ out.val)

/-- Lines 598-603: `Sa` is at least the norm of the columns times the norms of the basis over the side. -/
def col_bound.Contract : Prop :=
  ∀ (M : ArithModel) (m : ℕ) (C : Fin m → ℂ) (b : Fin m → Float64Val) (i j : ℕ) (width : Float64Val),
    m ≤ 9000 → i ≤ 48 → j ≤ 48 → (∀ a, err.Raised (1 / 10 ^ 60) (C a) (b a)) →
    width.IsFin → 0 < width.val → width.val ≤ 100000 →
    ∀ out ∈ col_bound M b i j width, out.IsFin →
      Real.sqrt (∑ a, ‖C a‖ ^ 2) * Real.sqrt (2 * i + 1) * Real.sqrt (2 * j + 1) / width.val ≤ out.val

/-- Lines 612-621, a kept piece. `maj` comes from `_majorants` (its conclusion: a finite entry is at least
`1 + 0.99e-9` times the exact majorant `Mo`). Then `rem` is finite, below `3e51`, and at least
`2 (delta_0 + 5.19 delta_1) + 0.99e-9 Mo`; it is 0 only if a majorant is 0. That `delta_0 + 5.19 delta_1` bounds
`sup |D - p|`, and that the samples err by at most `9.3e-10 Mo`, is proved on the page and not here. -/
def test.Contract : Prop :=
  ∀ (M : ArithModel) (ι : Type) (maj : Fin 2 → Fin 6 → ι → Float64Val) (rho : Fin 6 → Float64Val)
    (lebesgue tol : Float64Val) (Mo : Fin 2 → Fin 6 → ι → ℝ),
    (∀ a r i, NonNegOrInf (maj a r i)) → (∀ a r i, 0 ≤ Mo a r i) →
    (∀ a r i, (maj a r i).IsFin → (1 + 99 / 100 / 10 ^ 9) * Mo a r i ≤ (maj a r i).val) →
    (∀ r, (rho r).IsFin ∧ 3 / 2 ≤ (rho r).val ∧ (rho r).val ≤ 15) →
    lebesgue.IsFin → 519 / 100 ≤ lebesgue.val → lebesgue.val ≤ 52 / 10 →
    tol.IsFin → 0 ≤ tol.val → tol.val ≤ 2 / 10 ^ 7 →
    ∀ out ∈ piece M maj rho lebesgue tol, out.1 = false → out.2.1 = false → Quiet M maj rho out.2.2 → ∀ i,
      (out.2.2.rem i).IsFin ∧ (out.2.2.rem i).val ≤ 3 * 10 ^ 51 ∧
      (∃ r0 r1 a r, (maj 0 r0 i).IsFin ∧ (maj 1 r1 i).IsFin ∧ (maj a r i).IsFin ∧
        2 * (delta (Mo 0 r0 i) (rho r0).val + 519 / 100 * delta (Mo 1 r1 i) (rho r1).val)
          + 99 / 100 / 10 ^ 9 * Mo a r i ≤ (out.2.2.rem i).val) ∧
      ((out.2.2.rem i).val = 0 → ∃ a r, maj a r i = float64Zero)

/-- Lines 606-639: the kept pieces passed the test, lie in the first pieces and cover them. Two halves share the held
middle, whatever the rounding. -/
def loop.Contract : Prop :=
  ∀ (M : ArithModel) (β : Type) (tst : Piece → Prog (Bool × Bool × β)) (n : ℕ) (ps : List Piece),
    (∀ q ∈ ps, Good q) → ∀ out ∈ loop M tst n ps,
      (∀ p ∈ out, (∃ q ∈ ps, Within p.1 q) ∧ (false, false, p.2) ∈ tst p.1) ∧
      (∀ q ∈ ps, ∀ v k : ℝ, Mem q v k → ∃ p ∈ out, Mem p.1 v k ∧ Within p.1 q)

end HoldErrors.cell_errors

/-- The four steps of `cell_errors` that need Lean. -/
def HoldErrors.cell_errors.Contract : Prop :=
  HoldErrors.cell_errors.stored_sq.Contract ∧ HoldErrors.cell_errors.col_bound.Contract ∧
    HoldErrors.cell_errors.test.Contract ∧ HoldErrors.cell_errors.loop.Contract

/-! ## `HoldErrors._quadrature` -/

namespace HoldErrors._quadrature

open HoldErrors.cell_errors (Piece)

/-- Line 664: the outer variable at the node `s`. -/
noncomputable def outer (M : ArithModel) (q : Piece) (s : Float64Val) : Float64Val :=
  M.add_rn (M.mul_rn s (M.div_rn (M.sub_rn q.row.b q.row.a) float64Two))
    (M.div_rn (M.add_rn q.row.b q.row.a) float64Two)

open Classical in
/-- Lines 666-670: the weight `jac` at one node. `line` is `(A, B, T)` of `weights_of_pieces`, `s` the first node,
`wa`, `wb` the two weights of the rule. -/
noncomputable def jac (M : ArithModel) (line : Float64Val × Float64Val × Float64Val) (q : Piece)
    (s wa wb : Float64Val) : Float64Val :=
  let r := if q.row.kind = 1 then pyMax (outer M q s) float64Zero else line.2.2
  M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn (M.add_rn line.1 (M.mul_rn line.2.1 s)) r)
    (M.div_rn (M.mul_rn (M.sub_rn q.row.b q.row.a) (M.sub_rn q.d q.c)) (lit M 4))) (M.mul_rn wa wb))
    (err.onePlus M (1 / 10 ^ 10))

/-- The watched products of lines 666-670, each with its exact value. -/
noncomputable def jac_ops (M : ArithModel) (line : Float64Val × Float64Val × Float64Val) (q : Piece)
    (s wa wb : Float64Val) : List (ℝ × Float64Val) :=
  let r := if q.row.kind = 1 then pyMax (outer M q s) float64Zero else line.2.2
  let f := M.add_rn line.1 (M.mul_rn line.2.1 s)
  let p := M.mul_rn (M.sub_rn q.row.b q.row.a) (M.sub_rn q.d q.c)
  let h := M.div_rn p (lit M 4)
  let g1 := M.mul_rn f r
  let g2 := M.mul_rn g1 h
  let ww := M.mul_rn wa wb
  let g3 := M.mul_rn g2 ww
  [((M.sub_rn q.row.b q.row.a).val * (M.sub_rn q.d q.c).val, p), (p.val / 4, h), (f.val * r.val, g1),
    (g1.val * h.val, g2), (wa.val * wb.val, ww), (g2.val * ww.val, g3),
    (g3.val * (err.onePlus M (1 / 10 ^ 10)).val, M.mul_rn g3 (err.onePlus M (1 / 10 ^ 10)))]

open Classical in
/-- Lines 744-752 for one piece, one mode and one kind (the program has `nv = 400` nodes): `Dh v c h` is the sample at
the node `v`, component `c`, hold `h`; `J v` the weight. Result: the floored Gauss sum, the sum of the weights, the term of line 753. -/
noncomputable def piece_sum (M : ArithModel) {nv mc H : ℕ} (Dh : Fin nv → Fin mc → Fin H → ComplexF)
    (J : Fin nv → Float64Val) (rem : Float64Val) : Prog (Float64Val × Float64Val × Float64Val) := do
  let h ← Prog.each fun v => Prog.each fun c => torch.sum M fun k =>
    M.add_rn (M.mul_rn (Dh v c k).1 (Dh v c k).1) (M.mul_rn (Dh v c k).2 (Dh v c k).2)
  let f ← Prog.each fun v => torch.sum M (h v)
  let g ← torch.sum M fun v => M.mul_rn (f v) (J v)
  let F2 ← Lib.rel True (3 * u) ((lit M (1 / 10 ^ 100)).val ^ 2)
  let G := if Float64Val.lt float64Zero rem then pyMax g F2 else g
  Prog.require (Float64Val.lt float64Zero rem ∨ (g.IsFin ∧ g.val = 0))
  let W ← torch.sum M J
  let t := M.add_rn (M.sqrt_rn G) (M.mul_rn rem (M.sqrt_rn W))
  pure (G, W, M.mul_rn t t)

/-- Line 753: the sum over the pieces, times `1 + 5e-4`. -/
noncomputable def e2 (M : ArithModel) {n : ℕ} (term : Fin n → Float64Val) : Prog Float64Val := do
  let s ← torch.sum M term
  pure (M.mul_rn s (err.onePlus M (5 / 10 ^ 4)))

/-- One summand of line 752. -/
noncomputable def tail_term (M : ArithModel) (rem W mu : Float64Val) : Float64Val :=
  M.mul_rn (M.mul_rn (M.mul_rn rem rem) W) mu

/-- Line 752, one kind: the terms of all pieces and modes are added to `tail`. -/
noncomputable def tail (M : ArithModel) {n nm : ℕ} (old : Float64Val) (rem : Fin n → Fin nm → Float64Val)
    (W : Fin n → Float64Val) (mu : Fin nm → Float64Val) : Prog Float64Val := do
  let s ← torch.sum M fun k : Fin (n * nm) =>
    tail_term M (rem (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) (W (finProdFinEquiv.symm k).1)
      (mu (finProdFinEquiv.symm k).2)
  pure (M.add_rn old s)

/-- Line 739: a real or imaginary part of `diff * root_w`. -/
noncomputable def gram_part (M : ArithModel) (d J mu : Float64Val) : Float64Val :=
  M.mul_rn d (M.sqrt_rn (M.mul_rn J mu))

/-- Lines 740-741: each block adds `Y @ Y.T` to `gram`. A block is its number of columns and the rows `Y`. -/
noncomputable def gram (M : ArithModel) {H : ℕ} (old : Fin H → Fin H → Float64Val)
    (blocks : List ((N : ℕ) × (Fin H → Fin N → Float64Val))) : Prog (Fin H → Fin H → Float64Val) :=
  blocks.foldlM (fun g B => do
    let p ← Prog.each fun i => Prog.each fun j => err.cublas (i = j) (B.2 i) (B.2 j)
    pure fun i j => M.add_rn (g i j) (p i j)) old

/-- The weights, lines 666-670: the held `jac` is at least `1 + 0.98e-10` times the exact weight of the rule at the
exact node `x`, times the exact weights `ea`, `eb`. `T <= 7700`: the sides are at most 5800 in modulus at the ends of
a piece, but the line above the upper arc can rise to `1.12 * 5800` (`_quadrature.line_bound`). -/
def jac.Contract : Prop :=
  ∀ (M : ArithModel) (line : Float64Val × Float64Val × Float64Val) (q : Piece) (s wa wb : Float64Val)
    (x ea eb : ℝ),
    line.1.IsFin → line.2.1.IsFin → line.2.2.IsFin → |line.2.1.val| < line.1.val → 0 ≤ line.2.2.val →
    line.2.2.val ≤ 7700 → HoldErrors.cell_errors.Good q → 0 ≤ q.row.a.val →
    s.IsFin → |s.val - x| ≤ 21 / 10 ^ 16 → |x| ≤ 99313 / 100000 →
    wa.IsFin → wb.IsFin → |wa.val - ea| ≤ 21 / 10 ^ 16 → |wb.val - eb| ≤ 21 / 10 ^ 16 →
    176 / 10000 ≤ ea → 176 / 10000 ≤ eb →
    (∀ o ∈ jac_ops M line q s wa wb, Monitor.small o.1 o.2 = false) → (jac M line q s wa wb).IsFin →
    (1 + 98 / 10 ^ 12) * ((line.1.val + line.2.1.val * x)
        * (if q.row.kind = 1 then (q.row.a.val + q.row.b.val) / 2 + (q.row.b.val - q.row.a.val) / 2 * x
            else line.2.2.val)
        * ((q.row.b.val - q.row.a.val) * (q.d.val - q.c.val) / 4) * (ea * eb))
      ≤ (jac M line q s wa wb).val

/-- A rule with nodes `x` in `[-1, 1]` and weights `w` that is exact up to degree 39. The Gauss rule with `K = 20`
nodes is one (classical). Nothing else of it is used here. -/
def Rule {K : ℕ} (x w : Fin K → ℝ) : Prop :=
  (∀ a, |x a| ≤ 1) ∧ ∀ n ≤ 39, ∑ a, w a * x a ^ n = ∫ s in (-1 : ℝ)..1, s ^ n

/-- The exact weight as a function of the first variable: of degree at most 2. -/
def quadratic (c : Fin 3 → ℝ) (s : ℝ) : ℝ := c 0 + c 1 * s + c 2 * s ^ 2

/-- A polynomial of degree at most 18 in each variable. -/
noncomputable def poly {E : Type} [AddCommGroup E] [Module ℝ E] (cf : Fin 19 → Fin 19 → E) (s t : ℝ) : E :=
  ∑ i : Fin 19, ∑ j : Fin 19, (s ^ (i : ℕ) * t ^ (j : ℕ)) • cf i j

/-- The exact step of `_quadrature` (page, Why, items 2 and 7): the integral over a piece is at most the square of
(root of the Gauss sum of the samples + `(2 eps + sig)` times the root of the sum of the weights). -/
def core.Contract : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (K : ℕ) (x w : Fin K → ℝ) (c : Fin 3 → ℝ)
    (D : ℝ → ℝ → E) (cf : Fin 19 → Fin 19 → E) (Dh : Fin K → Fin K → E) (J : Fin K → Fin K → ℝ)
    (eps sig : ℝ),
    Rule x w → (∀ s, -1 ≤ s → s ≤ 1 → 0 ≤ quadratic c s) → Continuous (fun p : ℝ × ℝ => D p.1 p.2) →
    0 ≤ eps → 0 ≤ sig →
    (∀ s t, -1 ≤ s → s ≤ 1 → -1 ≤ t → t ≤ 1 → ‖D s t - poly cf s t‖ ≤ eps) →
    (∀ a b, ‖Dh a b - D (x a) (x b)‖ ≤ sig) →
    (∀ a b, 0 ≤ J a b ∧ quadratic c (x a) * w a * w b ≤ J a b) →
    ∫ s in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1, quadratic c s * ‖D s t‖ ^ 2 ≤
      (Real.sqrt (∑ a, ∑ b, J a b * ‖Dh a b‖ ^ 2) + (2 * eps + sig) * Real.sqrt (∑ a, ∑ b, J a b)) ^ 2

/-- The held samples as a vector: its norm is the `l^2` norm over components and holds. -/
noncomputable def vec {mc H : ℕ} (D : Fin mc → Fin H → ComplexF) : EuclideanSpace ℂ (Fin mc × Fin H) :=
  WithLp.toLp 2 fun p => ComplexF.val (D p.1 p.2)

/-- Conclusion 1 with the rounding, for one mode and one kind: `e2` is at least the sum over the pieces of the
integrals. `rem`, `eps`, `sig` as concluded by `cell_errors` (also: `rem = 0` only if the field is 0 on the piece);
`J` as concluded by `jac.Contract`. That the integral over the cell is at most this sum (the pieces cover the cell,
change of variables) is the page, item 1, and not here. -/
def e2.Contract : Prop :=
  ∀ (M : ArithModel) (n mc H K : ℕ) (x w : Fin K → ℝ) (c : Fin n → Fin 3 → ℝ)
    (D : Fin n → ℝ → ℝ → EuclideanSpace ℂ (Fin mc × Fin H))
    (cf : Fin n → Fin 19 → Fin 19 → EuclideanSpace ℂ (Fin mc × Fin H))
    (Dh : Fin n → Fin (K * K) → Fin mc → Fin H → ComplexF) (J : Fin n → Fin (K * K) → Float64Val)
    (rem : Fin n → Float64Val) (eps sig : Fin n → ℝ) (res : Fin n → Float64Val × Float64Val × Float64Val),
    n ≤ 10 ^ 10 → mc ≤ 9 → H ≤ 1000 → K ≤ 40 → Rule x w →
    (∀ p s, -1 ≤ s → s ≤ 1 → 0 ≤ quadratic (c p) s) →
    (∀ p, Continuous (fun y : ℝ × ℝ => D p y.1 y.2)) → (∀ p, 0 ≤ eps p) → (∀ p, 0 ≤ sig p) →
    (∀ p s t, -1 ≤ s → s ≤ 1 → -1 ≤ t → t ≤ 1 → ‖D p s t - poly (cf p) s t‖ ≤ eps p) →
    (∀ p v, ‖vec (Dh p v) - D p (x (finProdFinEquiv.symm v).1)
        (x (finProdFinEquiv.symm v).2)‖ ≤ sig p) →
    (∀ p, (rem p).IsFin ∧ 0 ≤ (rem p).val ∧ 2 * eps p + sig p ≤ (rem p).val) →
    (∀ p, (rem p).val = 0 → ∀ s t, -1 ≤ s → s ≤ 1 → -1 ≤ t → t ≤ 1 → D p s t = 0) →
    (∀ p v, NonNegOrInf (J p v)) →
    (∀ p v, (J p v).IsFin → quadratic (c p) (x (finProdFinEquiv.symm v).1)
        * w (finProdFinEquiv.symm v).1 * w (finProdFinEquiv.symm v).2
        ≤ (J p v).val ∧ (J p v).val ≤ 10 ^ 12) →
    (∀ p, res p ∈ piece_sum M (Dh p) (J p) (rem p)) →
    ∀ out ∈ e2 M (fun p => (res p).2.2), out.IsFin →
      ∑ p, ∫ s in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1, quadratic (c p) s * ‖D p s t‖ ^ 2 ≤ out.val

/-- Item 7 of the page: the same for a combination of the holds with the coefficients `y`. -/
def combination.Contract : Prop :=
  ∀ (n H : ℕ) (I X W r : Fin n → ℝ) (y : Fin H → ℝ), (∀ p, 0 ≤ X p) → (∀ p, 0 ≤ W p) → (∀ p, 0 ≤ r p) →
    (∀ p, I p ≤ (Real.sqrt (X p) + Real.sqrt (∑ h, y h ^ 2) * r p * Real.sqrt (W p)) ^ 2) →
    Real.sqrt (∑ p, I p) ≤
      Real.sqrt (∑ p, X p) + Real.sqrt (∑ h, y h ^ 2) * Real.sqrt (∑ p, r p ^ 2 * W p)

/-- Line 752: the held tail is at least `1 - 1e-3` times the old tail plus the exact sum. -/
def tail.Contract : Prop :=
  ∀ (M : ArithModel) (n nm : ℕ) (old : Float64Val) (rem : Fin n → Fin nm → Float64Val) (W : Fin n → Float64Val)
    (mu : Fin nm → Float64Val),
    n * nm ≤ 2 * 10 ^ 12 → NonNegOrInf old → (∀ p a, NonNegOrInf (rem p a)) → (∀ p, NonNegOrInf (W p)) →
    (∀ a, NonNegOrInf (mu a)) →
    (∀ p a, Monitor.small ((rem p a).val * (rem p a).val) (M.mul_rn (rem p a) (rem p a)) = false ∧
      Monitor.small ((M.mul_rn (rem p a) (rem p a)).val * (W p).val) (M.mul_rn (M.mul_rn (rem p a) (rem p a)) (W p))
        = false ∧
      Monitor.small ((M.mul_rn (M.mul_rn (rem p a) (rem p a)) (W p)).val * (mu a).val)
        (tail_term M (rem p a) (W p) (mu a)) = false) →
    ∀ out ∈ tail M old rem W mu, out.IsFin →
      (1 - 1 / 10 ^ 3) * (old.val + ∑ p, ∑ a, (rem p a).val ^ 2 * (W p).val * (mu a).val) ≤ out.val

/-- `gram` (page, Why, item 8). `Y b i col` is the exact product of the held sample and the held root, `Yh` the held
one. The blocks have at most `n1` columns, there are at most `n2` of them. `len i` is the length of the row `i`.
The three lines that `holds/merge.py` needs. -/
def gram.Contract : Prop :=
  ∀ (M : ArithModel) (H n1 n2 : ℕ) (blocks : List ((N : ℕ) × (Fin H → Fin N → Float64Val)))
    (Y : (b : Fin blocks.length) → Fin H → Fin (blocks.get b).1 → ℝ),
    H ≤ 1000 → blocks.length ≤ n2 → (∀ b ∈ blocks, b.1 ≤ n1) → ((n1 : ℝ) + n2) * u ≤ 1 / 10 ^ 9 →
    (∀ b i col, |((blocks.get b).2 i col).val - Y b i col| ≤ u * |Y b i col| + etaMin / 2) →
    ∀ out ∈ gram M (fun _ _ => float64Zero) blocks, (∀ i j, (out i j).IsFin) →
      let G : Fin H → Fin H → ℝ := fun i j => ∑ b, ∑ col, Y b i col * Y b j col
      let trG := ∑ i, G i i
      (∀ y : Fin H → ℝ, 0 ≤ ∑ i, ∑ j, y i * y j * G i j) ∧ (∀ i, 0 ≤ (out i i).val) ∧
      (∀ i j, |(out i j).val - G i j| ≤ ((n1 : ℝ) + n2 + 61 / 10) * u * (Real.sqrt (G i i) * Real.sqrt (G j j))
        + 1 / 10 ^ 314 * (Real.sqrt (G i i) + Real.sqrt (G j j)) + 1 / 10 ^ 300) ∧
      (∀ y : Fin H → ℝ, |∑ i, ∑ j, y i * y j * (G i j - (out i j).val)|
          ≤ ∑ i, ∑ j, |y i| * |y j| * |G i j - (out i j).val|) ∧
      (∀ y : Fin H → ℝ, ∑ i, ∑ j, |y i| * |y j| * |G i j - (out i j).val|
          ≤ (((n1 : ℝ) + n2 + 8) * u * trG + 1 / 10 ^ 290) * ∑ i, y i ^ 2) ∧
      (∀ y : Fin H → ℝ, ∑ i, ∑ j, |y i| * |y j| * |(out i j).val|
          ≤ (1001 / 1000 * trG + 1 / 10 ^ 290) * ∑ i, y i ^ 2)

end HoldErrors._quadrature

open HoldErrors._quadrature in
def HoldErrors._quadrature.Contract : Prop :=
  jac.Contract ∧ core.Contract ∧ e2.Contract ∧ combination.Contract ∧ HoldErrors._quadrature.tail.Contract ∧
    gram.Contract

end holds.enclosures
