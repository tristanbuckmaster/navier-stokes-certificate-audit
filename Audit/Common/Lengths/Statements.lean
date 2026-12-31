import Audit.Common.Lengths.TorusData
import Audit.Common.Lengths.Result
import Audit.Common.Lengths.Weights
import Audit.orbit.cell_grid

/-!
# The two theorems on the lengths, as statements

`RowsStatement` (`Common.Lengths.rows`) and `LengthsSufficeStatement` (`Common.Lengths.lengths_suffice`), page
`Common/Lengths.md`. Here the second is proved **from the first** (`lengths_suffice_of_rows`). The first is cut into
parts in `Parts.lean`; both are proved in `Suffice.lean`.

The five tables with test fields, all in `orbit/box.py`; in each call of `add_pairing` the rows `a` come first and the
rows `c` second:

| table | line | `a`, error length | `c`, error length | kinds |
|---|---|---|---|---|
| `centre_tests` | :1078, :530-537 | `amp` of `analyse_samples` of F, `amp_err` | `z_mid`, `z_err` | `fCentre`, `zetaSamples` |
| `tangent_tests` | :484, :530-537 | the same, F of the tangents | the same | `fTangent`, `zetaSamples` |
| `second_order_tests` | :801 | `curl_mid`, `√curl_err` | `cross_mid`, `√cross_err` | `curl`, `cross` |
| `linear_tests` | :867 | `as_rows(fields)` | `as_rows(tests_rows)` | `velocity`, `zetaKeys` |
| `kappa_tests` | :869 | `as_rows(kappa_rows)` | `as_rows(tests_rows)` | `velocityW`, `zetaKeys` |

**How a row is described.** The balls of a row are members of sets of balls. A set holds every ball that the program
can make at *any* node, key, component and sample of the cell, with either order of the operands, and more (any pair of
components, any bracketing of a short sum, a term left out). So the statements are stronger than what the program
needs, and the orientation and order of the program's formulas do not enter. The bounds are uniform over the cell, so
a row does not remember which node an entry belongs to. Nodes of the card that compute one entry by one kernel are
taken as the ball operations one by one (`arith/balls.md`).

**The hypotheses** are all inside the sets and the call predicates, each a data test or a library fact:
* `Cell`, `KeyData` (`Keys.lean`): the data tests a-h of the page and library fact L4 (narrow node balls);
* `TorusData` (`TorusData.lean`): `|j| ≤ 100`, the kernel contracts and the text of `torus_matrix`, L3 and L4 for the roots, and **no report**
  in the fault word from the matrix products (`NormRun`, `MiddlesRun`);
* `ForceSet`: at most 100 forces, `|λ| ≤ 10` (`defect/ranges.py:163-166`, `data/read.py:1159`);
* `CoSet`: `|dbeta| ≤ 40` (data test l);
* `WeightSet`: the degrees of the test weights (`p_t ≥ -2`, `p_s ≥ 4`, no angular pole, `p_d ≤ 4`: facts on the
  program's degree count), and L4 for the columns (narrow);
* the call predicates: at most 401 angles in each direction (`orbit/box.py:218-220`, `:263`; `|j| ≤ 100`), a row has at
  least one test key, fewer than `2·10^8` numbers (`orbit/box.py:546`), at most `10^8` complex entries;
* `last_reported`, `kept`: the two conditions of `fma_products.product` on its fault word;
* "results finite" is not a hypothesis: the bounds are asked only where the two error lengths are finite, and the test
  `orbit/box.py:1189` stops a run with a radius that is not finite.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd1b Common arith.kernels.balls orbit.tables orbit.box

namespace Common.Lengths

variable (M M0 : ArithModel) (lastError : List Bool → Prog ℤ) (kl : Bool) (C : Cell)

/-! ### Amplitudes -/

/-- The four fields of one key: velocity (slots 0 to 2), `R·curl` (3 to 5), slots 12 to 14, and the coefficient of
`κ` in slots 12 to 14. -/
inductive Fld
  | vel | rcurl | slot | kslot

noncomputable def fieldS (f : Fld) (K : Key C.Nt C.Nx) (it : Fin C.Nt) (ix : Fin C.Nx) (i : Fin 3) :
    Set (BallOf .complex) :=
  match f with
  | .vel => Order.velS M kl K it ix i
  | .rcurl => Order.rcurlS M kl K it ix i
  | .slot => Order.slotS M kl K it ix i
  | .kslot => Order.kslotS M kl K it ix i

/-- The amplitude balls of the field `f`, component `i`, of the keys with the exponent `e` (0 state and tangent,
1 force, 2 adjoint), at any node; or 0, for a key without the field. -/
def AmpSet (f : Fld) (e : ℕ) (i : Fin 3) : Set ComplexBall :=
  {x | x = (zeroC : ComplexBall) ∨ ∃ (it : Fin C.Nt) (ix : Fin C.Nx) (K : Key C.Nt C.Nx),
    KeyData M C it ix K ∧ K.e = e ∧ (x : BallOf .complex) ∈ fieldS M kl C f K it ix i}

/-- `forcing_mix` (`orbit/box.py:227-231`): `short_product(lam, forcing, summation="direct")` of at most 100 force
amplitudes with real factors of size at most 10. -/
def ForceSet (i : Fin 3) : Set ComplexBall :=
  {x | ∃ (nf : ℕ) (lam : Fin nf → Float64Val) (X : Fin nf → ComplexBall), nf ≤ 100 ∧
    (∀ f, (lam f).IsFin ∧ |(lam f).val| ≤ 10) ∧ (∀ f, X f ∈ AmpSet M kl C .vel 1 i) ∧
    x = shortBall M false true nf
      (fun f => if h : f < nf then ⟨lam ⟨f, h⟩, float64Zero, float64Zero, float64Zero, float64Zero⟩
        else (zeroC : ComplexBall))
      (fun f => if h : f < nf then X ⟨f, h⟩ else (zeroC : ComplexBall)) (arith.balls._short_constant M nf)}

/-! ### Samples -/

/-- The samples that a run of `torus_samples` makes of amplitudes from `A`: the balls of all its entries. -/
def Samples (A : Set ComplexBall) : Set (BallOf .real) :=
  {b | ∃ T : TorusRun, TorusData M T ∧ ∃ (n : ℕ) (amps : Fin n → Fin T.K → ComplexBall), (∀ i k, amps i k ∈ A) ∧
    ∃ out, out ∈ orbit.torus.torus_samples M T.kernel (T.middles n) T.N1pos T.N2pos T.keys T.roots1 T.roots2 amps ∧
      ∃ i s, (b : RealBall) = out i s}

/-- The velocity samples of all three components. -/
def VelSamples (e : ℕ) : Set (BallOf .real) := {x | ∃ i, x ∈ Samples M (AmpSet M kl C .vel e i)}
def RcurlSamples : Set (BallOf .real) := {x | ∃ i, x ∈ Samples M (AmpSet M kl C .rcurl 0 i)}
def SlotSamples : Set (BallOf .real) := {x | ∃ i, x ∈ Samples M (AmpSet M kl C .slot 0 i)}
def KslotSamples : Set (BallOf .real) := {x | ∃ i, x ∈ Samples M (AmpSet M kl C .kslot 0 i)}
def ForceSamples : Set (BallOf .real) := {x | ∃ i, x ∈ Samples M (ForceSet M kl C i)}

/-! ### The F formulas (`orbit/torus.py:75-93`, `orbit/box.py:150-200` and `plan_centre`) -/

noncomputable def mulR (A B : Set (BallOf .real)) : Set (BallOf .real) :=
  AnyOrder.mul M (k₁ := .real) (k₂ := .real) A B

def pm (A : Set (BallOf .real)) : Set (BallOf .real) := A ∪ AnyOrder.neg A

/-- A sum of `n` balls of `A`, bracketed in any way. -/
inductive Sums (A : Set (BallOf .real)) : ℕ → BallOf .real → Prop
  | one {a : BallOf .real} : a ∈ A → Sums A 1 a
  | add {n m : ℕ} {a b x : BallOf .real} : Sums A n a → Sums A m b →
      x ∈ (AnyOrder.add M (k₁ := .real) (k₂ := .real) {a} {b} : Set (BallOf .real)) → Sums A (n + m) x

def sumsS (A : Set (BallOf .real)) (N : ℕ) : Set (BallOf .real) := {x | ∃ n ≤ N, Sums M A n x}

/-- The node balls `q = 1 - x²`. -/
def QSet : Set (BallOf .real) :=
  {x | ∃ (it : Fin C.Nt) (ix : Fin C.Nx) (K : Key C.Nt C.Nx), KeyData M C it ix K ∧ x = K.node.q}

/-- `r.inv()` of the node balls. -/
def RinvSet : Set (BallOf .real) :=
  {x | ∃ (it : Fin C.Nt) (ix : Fin C.Nx) (K : Key C.Nt C.Nx), KeyData M C it ix K ∧
    x ∈ AnyOrder.inv M {K.node.r}}

/-- `constant_ball(dbeta)` (`orbit/box.py:278-281`, `:469`). -/
def CoSet : Set (BallOf .real) :=
  {x | ∃ d : ℚ, |d| ≤ 40 ∧ (x : RealBall) ∈ arith.balls.rational_to_ball M d}

/-- The samples of any F row, of the centre or of a tangent: `F_i = V(12+i) + r⁻¹ N_i + b_i`, resp.
`E_i = V1(12+i) + r⁻¹ (linearised N_i) + co·V3_i + V2_i`, where `N = [q(w_t u_p − w_p u_t), w_p u_r − w_r u_p,
w_r u_t − w_t u_r]`, `u` velocity and `w` `R·curl` samples. A sum of at most 8 terms: slot samples, force samples,
`co` times `κ` samples, and `±r⁻¹` times (a sum of at most 4 of `±w u`, `±q w u`, or `±q` times such a sum). The minus
signs stand outside and inside, because the polynomial arithmetic of the program writes `a - b` as `a + (-b)`. -/
def FSet : Set (BallOf .real) :=
  let WU := pm (mulR M (RcurlSamples M kl C) (VelSamples M kl C 0))
  let qWU := pm (mulR M (QSet M C) WU)
  let nl := pm (mulR M (RinvSet M C) (sumsS M (WU ∪ qWU) 4 ∪ pm (mulR M (QSet M C) (sumsS M WU 4))))
  sumsS M (SlotSamples M kl C ∪ ForceSamples M kl C ∪ mulR M (CoSet M) (KslotSamples M kl C) ∪ nl) 8

/-! ### The cross products (`orbit/box.py:617-627`, `:789-799`) -/

/-- The radial and angular weight columns of `Σ`-weights of the test integrals, combined by `CellGrid.weights`
(`orbit/cell_grid.py:280-300`): degrees without poles (`k_t = k_s = 0`, `k_y = k_v = 0`), `p_d ≤ 4`. The columns are
narrow (library fact L4): the radius is small against the middle. -/
def WeightSet : Set (BallOf .real) :=
  {w | ∃ (pd n nx : ℕ) (colt : Fin C.Nt → RealBall) (Et : Float64Val) (colx : Fin C.Nx → RealBall)
      (Ex : Float64Val), pd ≤ 4 ∧ 8 ≤ n ∧
    (colt, Et) ∈ radial_weights_on_cell M C.a C.b C.yt C.ct 0 0 pd C.L0 C.rc n true ∧
    (colx, Ex) ∈ angular_weights_on_cell M C.c C.d C.yx C.cx 0 0 nx true ∧
    (∀ i, Narrow (colt i) ((colt i).hi.val + (colt i).lo.val)) ∧
    (∀ j, Narrow (colx j) ((colx j).hi.val + (colx j).lo.val)) ∧
    ∃ it ix, (w : RealBall) = ball_mul_RR M (colt it) (colx ix)}

/-- `w_test * Fraction(1, ns)` (`:793`). `Ball.__mul__` (`arith/balls.py:395-412`) does this in three ways: nothing
for `ns = 1`, `scale2` for a power of two, else the product with `rational_to_ball(1/ns)`. -/
def ScaledWeightSet (ns : ℕ) : Set (BallOf .real) :=
  WeightSet M C ∪ {x | ∃ keepLow : Bool, x ∈ AnyOrder.scale2 M keepLow (lit M (1 / ns)) (WeightSet M C)} ∪
    mulR M (WeightSet M C) {x | (x : RealBall) ∈ arith.balls.rational_to_ball M (1 / ns)}

/-- `weight * (sym(0,s) sym(1,t) − sym(0,t) sym(1,s))` with `weight = q * r.inv() * wt`: `sym(0, ·)` the velocity
samples of a tangent, `sym(1, ·)` of an adjoint field. -/
def CrossSet (ns : ℕ) : Set (BallOf .real) :=
  let q := QSet M C
  let ri := RinvSet M C
  let wt := ScaledWeightSet M C ns
  let w := mulR M (mulR M q ri) wt ∪ mulR M (mulR M q wt) ri ∪ mulR M (mulR M ri wt) q
  let uz := pm (mulR M (VelSamples M kl C 0) (VelSamples M kl C 2))
  sumsS M (mulR M w uz) 2 ∪ mulR M w (sumsS M uz 2) ∪
    {((⟨float64Zero, float64Zero, float64Zero⟩ : RealBall) : BallOf .real)}

/-! ### The rows `ζ` and the rows of the linear tables -/

/-- `Ball.leaf(mult)`: 1 for the key `(0,0)`, else 2. -/
def MultSet : Set (BallOf .real) := {numBall M 1, numBall M 2}

/-- The weighted adjoint amplitudes `x * mult * w_i` (`orbit/box.py:507-511`, `:860-863`), `w_i` the weight, times `q`
for the slots 1 and 2. -/
def ZSet : Set (BallOf .complex) :=
  AnyOrder.mul M (AnyOrder.mul M {x : BallOf .complex | ∃ i, (x : ComplexBall) ∈ AmpSet M kl C .vel 2 i} (MultSet M))
    (WeightSet M C ∪ mulR M (WeightSet M C) (QSet M C))

/-- The velocity amplitudes of tangents and forces (`:862`). -/
def VelSet : Set ComplexBall := {x | ∃ i, x ∈ AmpSet M kl C .vel 0 i ∨ x ∈ AmpSet M kl C .vel 1 i}

/-- The velocity amplitudes of the tangents times `-(i w/2)` (`:864-865`), or 0. -/
def KappaSet : Set ComplexBall :=
  {x | x = (zeroC : ComplexBall) ∨ ∃ (it : Fin C.Nt) (ix : Fin C.Nx) (K : Key C.Nt C.Nx),
    KeyData M C it ix K ∧ K.e = 0 ∧ ∃ i, ∃ v ∈ Order.velS M kl K it ix i,
      ∃ r ∈ AnyOrder.mul M ({v} : Set (BallOf .complex)) ({K.wb M} : Set (BallOf .real)),
        x = (kappaRow M kl r : ComplexBall)}

/-! ### The calls -/

/-- The four arrays of one call of `add_pairing`. -/
structure Call where
  R : ℕ
  J : ℕ
  n : ℕ
  a : Fin R → Fin n → Float64Val
  err_a : Fin R → Float64Val
  c : Fin J → Fin n → Float64Val
  err_c : Fin J → Float64Val

/-- The place of component `i`, node `ν`, number `t` in a row `flatten(1)`. -/
def flat {m w : ℕ} (i : Fin 3) (ν : Fin m) (t : Fin w) : Fin (3 * m * w) :=
  finProdFinEquiv (finProdFinEquiv (i, ν), t)

/-- The rows `amp.flatten(1)` of F and their `err2` (`orbit/box.py:465-484`, `:1064-1078`, `:519-527`): for each row
and component either nothing was written (`amp`, `err2` stay 0), or `analyse_samples` ran on balls of F. -/
def FRows {m K nS R : ℕ} (D : Fin nS → Fin (K * 2) → Float64Val)
    (a : Fin R → Fin (3 * m * (K * 2)) → Float64Val) (err2 : Fin R → Fin (3 * m) → Float64Val) : Prop :=
  ∀ (r : Fin R) (i : Fin 3),
    (∀ ν : Fin m, (∀ t, a r (flat i ν t) = float64Zero) ∧ err2 r (finProdFinEquiv (i, ν)) = float64Zero) ∨
    ∃ y : Fin m → Fin nS → RealBall, (∀ ν s, (y ν s : BallOf .real) ∈ FSet M kl C) ∧
      ∃ amp e, (amp, e) ∈ analyse_samples M M0 lastError y D ∧ (∀ ν t, a r (flat i ν t) = amp ν t) ∧
        ∀ ν, err2 r (finProdFinEquiv (i, ν)) = e ν

/-- The rows `z_mid`, the numbers `err2` behind `z_err`, and the matrix `D`, from `test_field_analysis`
(`orbit/box.py:495-516`, `:531-533`): the keys come in chunks, `cols` numbers them; the matrix is `torus_matrix` with
`mu = 1`. Where a slot has no values, the words are 0 and `err2` is that of no chunk (the test on the matrix is added to
every entry, `:514-515`). -/
structure ZRows (T : TorusRun) {m J : ℕ} (D : Fin (T.N1 * T.N2) → Fin (T.K * 2) → Float64Val)
    (c : Fin J → Fin (3 * m * (T.K * 2)) → Float64Val) (err2 : Fin J → Fin (3 * m) → Float64Val) : Prop where
  data : TorusData M T
  run : ∃ E ∈ orbit.torus.torus_matrix M T.kernel T.N1pos T.N2pos T.keys (some float64One) T.N2 T.roots1 T.roots2,
    (∀ s (j : Fin T.K), D s (finProdFinEquiv (j, 0)) = (E s j).hi ∧ D s (finProdFinEquiv (j, 1)) = (E s j).ihi) ∧
    ∀ (z : Fin J) (i : Fin 3) (ν : Fin m),
      ((∀ t, c z (flat i ν t) = float64Zero) ∧
        ∃ out D', (out, D', err2 z (finProdFinEquiv (i, ν))) ∈ test_field_analysis M (Kc := 0) (size := fun _ => 0)
          (fun k => k.elim0) E) ∨
      ∃ (Kc : ℕ) (size : Fin Kc → ℕ) (cols : (Σ k, Fin (size k)) ≃ Fin T.K)
        (b : (k : Fin Kc) → Fin (size k) → ComplexBall), (∀ k j, (b k j : BallOf .complex) ∈ ZSet M kl C) ∧
        ∃ out D' e, (out, D', e) ∈ test_field_analysis M b E ∧
          (∀ k j, c z (flat i ν (finProdFinEquiv (cols ⟨k, j⟩, 0))) = (out k j).1 ∧
            c z (flat i ν (finProdFinEquiv (cols ⟨k, j⟩, 1))) = (out k j).2) ∧
          err2 z (finProdFinEquiv (i, ν)) = e

/-- A call of the tables `centre_tests` and `tangent_tests`. -/
def FCall (X : Call) : Prop :=
  ∃ (R J m : ℕ) (T : TorusRun) (a : Fin R → Fin (3 * m * (T.K * 2)) → Float64Val) (err_a : Fin R → Float64Val)
    (c : Fin J → Fin (3 * m * (T.K * 2)) → Float64Val) (err_c : Fin J → Float64Val)
    (D : Fin (T.N1 * T.N2) → Fin (T.K * 2) → Float64Val) (err2 : Fin R → Fin (3 * m) → Float64Val)
    (z2 : Fin J → Fin (3 * m) → Float64Val),
    X = ⟨R, J, 3 * m * (T.K * 2), a, err_a, c, err_c⟩ ∧ 0 < T.K ∧ 3 * m * (T.K * 2) < 2 * 10 ^ 8 ∧
    T.N1 ≤ 401 ∧ T.N2 ≤ 401 ∧
    FRows M M0 lastError kl C D a err2 ∧ ZRows M kl C T D c z2 ∧ (err_a, err_c) ∈ pair_with_tests M err2 z2

/-- A call of `second_order_tests` (`:784-801`). -/
def SecondCall (X : Call) : Prop :=
  ∃ (R J m ns : ℕ) (a : Fin R → Fin (3 * (m * ns)) → Float64Val) (err_a : Fin R → Float64Val)
    (c : Fin J → Fin (3 * (m * ns)) → Float64Val) (err_c : Fin J → Float64Val),
    X = ⟨R, J, 3 * (m * ns), a, err_a, c, err_c⟩ ∧ 1 ≤ ns ∧ 3 * (m * ns) < 2 * 10 ^ 8 ∧
    (∀ l, ∃ b : Fin 3 → Fin m → Fin ns → RealBall, (∀ i ν s, (b i ν s : BallOf .real) ∈ RcurlSamples M kl C) ∧
      (∀ i ν s, a l (finProdFinEquiv (i, finProdFinEquiv (ν, s))) = (b i ν s).hi) ∧
      err_a l ∈ cell_quadratic.curl_error M b) ∧
    (∀ j, ∃ b : Fin (3 * (m * ns)) → RealBall, (∀ p, (b p : BallOf .real) ∈ CrossSet M kl C ns) ∧
      (∀ p, c j p = (b p).hi) ∧ err_c j ∈ cell_quadratic.cross_error M b)

/-- One row of `as_rows` (`:847-848`) of `N` complex entries from `A`. -/
def AsRow (A : Set ComplexBall) {N : ℕ} (row : Fin (N * 2) → Float64Val) (err : Float64Val) : Prop :=
  ∃ b : Fin N → ComplexBall, (∀ p, b p ∈ A) ∧ ∃ z, (z, err) ∈ cell_linear M b ∧ row = realRow z

/-- A call of `linear_tests` (`A = VelSet`, `:867`) or of `kappa_tests` (`A = KappaSet`, `:869`). -/
def LinearCall (A : Set ComplexBall) (X : Call) : Prop :=
  ∃ (R J N : ℕ) (a : Fin R → Fin (N * 2) → Float64Val) (err_a : Fin R → Float64Val)
    (c : Fin J → Fin (N * 2) → Float64Val) (err_c : Fin J → Float64Val),
    X = ⟨R, J, N * 2, a, err_a, c, err_c⟩ ∧ N ≤ 10 ^ 8 ∧ (∀ r, AsRow M A (a r) (err_a r)) ∧
    ∀ j, AsRow M (ZSet M kl C : Set ComplexBall) (c j) (err_c j)

inductive TableName
  | centre | tangent | secondOrder | linear | kappa

/-- The kinds of the rows `a` and `c` of a table. -/
def TableName.kinds : TableName → RowKind × RowKind
  | .centre => (.fCentre, .zetaSamples)
  | .tangent => (.fTangent, .zetaSamples)
  | .secondOrder => (.curl, .cross)
  | .linear => (.velocity, .zetaKeys)
  | .kappa => (.velocityW, .zetaKeys)

/-- A call of `add_pairing` of the table `t` in the cell `C`. -/
def IsCall : TableName → Call → Prop
  | .centre, X => FCall M M0 lastError kl C X ∧ X.R = 1
  | .tangent, X => FCall M M0 lastError kl C X
  | .secondOrder, X => SecondCall M kl C X
  | .linear, X => LinearCall M kl C (VelSet M kl C) X
  | .kappa, X => LinearCall M kl C (KappaSet M kl C) X

/-! ### The first statement -/

/-- The rows of one side whose error length is finite, given that the other side has a finite one too. -/
structure Short (X : Call) (A B : ℝ) : Prop where
  err_a0 : ∀ i, NonNegOrInf (X.err_a i)
  err_c0 : ∀ j, NonNegOrInf (X.err_c j)
  bound : ∀ i j, (X.err_a i).IsFin → (X.err_c j).IsFin →
    (l2 (fun l => (X.a i l).val) ≤ A ∧ (X.err_a i).val ≤ A) ∧
    (l2 (fun l => (X.c j l).val) ≤ B ∧ (X.err_c j).val ≤ B)

/-- **`Common.Lengths.rows`, the statement.** Every row of every call of the five tables is within the limit of its
kind, and so is its error length, if the two error lengths of the entry are finite. -/
def RowsStatement : Prop :=
  ∀ (M M0 : ArithModel) (lastError : List Bool → Prog ℤ),
    (∀ l s, s ∈ lastError (l ++ [false]) → s ≠ 0) → (∀ s, s ∈ lastError [false, true] → s ≠ 0) →
    ∀ (kl : Bool) (C : Cell) (t : TableName) (X : Call), IsCall M M0 lastError kl C t X →
      Short X t.kinds.1.limit t.kinds.2.limit

/-! ### The second statement -/

/-- One call of `add_pairing` seen by one entry: `s` the pair `(middle, radius)` before, `s'` after, `d = Σ α γ` the
exact number of the call, `α`, `γ` the exact rows that the rows `a`, `c` of the call approximate within their error
lengths (conclusion 1 of the page `add_pairing`). -/
def OneCall (s s' : Float64Val × Float64Val) (d : ℝ) : Prop :=
  ∃ (kl : Bool) (C : Cell) (t : TableName) (X : Call), IsCall M M0 lastError kl C t X ∧
    ∃ (Nout : ℕ) (rows : Fin X.R → Fin Nout) (acc out : Fin Nout → Fin X.J → Float64Val × Float64Val)
      (i : Fin X.R) (j : Fin X.J) (α γ : Fin X.n → ℝ),
      Function.Injective rows ∧ out ∈ add_pairing M M0 lastError X.a X.err_a X.c X.err_c rows acc ∧
      (∀ i j, NonNegOrInf (acc (rows i) j).2) ∧ acc (rows i) j = s ∧ out (rows i) j = s' ∧
      l2 (fun l => (X.a i l).val - α l) ≤ (1 + 2 / 10 ^ 8) * (X.err_a i).val + 1 / 10 ^ 157 ∧
      l2 (fun l => (X.c j l).val - γ l) ≤ (1 + 2 / 10 ^ 8) * (X.err_c j).val + 1 / 10 ^ 157 ∧
      d = ∑ l, α l * γ l

/-- **`Common.Lengths.lengths_suffice`, the statement.** Every length and error length is at most `10^98`; and for one
entry of a table, over all its calls in the parts of a pass (fewer than `1.84·10^11`, `orbit/box.md`), the losses are
paid by the radii: conclusion 1 of `add_pairing` holds for the sums, with no condition on lengths. -/
def LengthsSufficeStatement : Prop :=
  ∀ (M M0 : ArithModel) (lastError : List Bool → Prog ℤ),
    (∀ l s, s ∈ lastError (l ++ [false]) → s ≠ 0) → (∀ s, s ∈ lastError [false, true] → s ≠ 0) →
    (∀ (kl : Bool) (C : Cell) (t : TableName) (X : Call), IsCall M M0 lastError kl C t X →
      Short X (10 ^ 98) (10 ^ 98)) ∧
    ∀ {π : Type} (parts : Finset π) (N : π → ℕ) (s : π → ℕ → Float64Val × Float64Val) (d : π → ℕ → ℝ),
      (∀ p ∈ parts, s p 0 = (float64Zero, float64Zero)) →
      (∀ p ∈ parts, ∀ t < N p, OneCall M M0 lastError (s p t) (s p (t + 1)) (d p t)) →
      (∀ p ∈ parts, (s p (N p)).2.IsFin) → (∑ p ∈ parts, (N p : ℝ)) ≤ 184 * 10 ^ 9 →
      |∑ p ∈ parts, ∑ t ∈ Finset.range (N p), d p t - ∑ p ∈ parts, (s p (N p)).1.val|
        ≤ (1 - 3 * u) * ∑ p ∈ parts, (s p (N p)).2.val + 1 / 10 ^ 46

/-- The second statement follows from the first. -/
theorem lengths_suffice_of_rows (rows : RowsStatement) : LengthsSufficeStatement := by
  intro M M0 lastError last_reported kept
  have short : ∀ (kl : Bool) (C : Cell) (t : TableName) (X : Call), IsCall M M0 lastError kl C t X →
      Short X (10 ^ 98) (10 ^ 98) := by
    intro kl C t X h
    have s := rows M M0 lastError last_reported kept kl C t X h
    refine ⟨s.err_a0, s.err_c0, fun i j fa fc => ?_⟩
    have b := s.bound i j fa fc
    have la := (RowKind.limit_le t.kinds.1).2
    have lc := (RowKind.limit_le t.kinds.2).2
    exact ⟨⟨b.1.1.trans la, b.1.2.trans la⟩, ⟨b.2.1.trans lc, b.2.2.trans lc⟩⟩
  refine ⟨short, fun {π} parts N s d start step fin calls => ?_⟩
  -- one call
  have one : ∀ x y : Float64Val × Float64Val, ∀ d : ℝ, OneCall M M0 lastError x y d → NonNegOrInf y.2 ∧
      (y.2.IsFin → x.2.IsFin ∧ ∃ loss : ℝ, loss ≤ 7 * 10 ^ 98 / 10 ^ 157 ∧
        ∀ S lam : ℝ, |S - x.1.val| ≤ (1 - 3 / 10 ^ 7) * x.2.val + lam →
          |S + d - y.1.val| ≤ (1 - 3 / 10 ^ 7) * y.2.val + lam + loss) := by
    rintro x y d ⟨kl, C, t, X, hX, Nout, rws, acc, out, i, j, α, γ, inj, result, P0, rfl, rfl, ha, hc, rfl⟩
    have sh := short kl C t X hX
    have con := (add_pairing.contract M M0 lastError result inj last_reported kept sh.err_a0 sh.err_c0 P0).2 i j
    refine ⟨con.1, fun f => ?_⟩
    obtain ⟨-, fP, -, fa, fc, -, -, -, h⟩ := con.2 f
    have b := sh.bound i j fa fc
    obtain ⟨loss, -, l1, -, -, st⟩ := h α γ (10 ^ 98) ha hc (one_le_pow₀ (by norm_num))
      (fun _ _ => b.2) (fun _ _ => b.1)
    exact ⟨fP, loss, l1, st⟩
  -- every radius on the way is finite and not negative
  have back : ∀ p ∈ parts, ∀ t ≤ N p, (s p t).2.IsFin := by
    intro p hp t ht
    refine Nat.decreasingInduction (motive := fun k _ => (s p k).2.IsFin) (fun k hk ih => ?_) (fin p hp) ht
    exact ((one _ _ _ (step p hp k hk)).2 ih).1
  have nn : ∀ p ∈ parts, 0 ≤ (s p (N p)).2.val := by
    intro p hp
    rcases Nat.eq_zero_or_pos (N p) with z | z
    · rw [z, start p hp]; exact le_of_eq val_float64Zero.symm
    · obtain ⟨k, hk⟩ : ∃ k, N p = k + 1 := ⟨N p - 1, by omega⟩
      have h := (one _ _ _ (step p hp k (by omega))).1
      rw [← hk] at h
      exact h.2 (fin p hp)
  have losses : ∀ p t, ∃ loss : ℝ, p ∈ parts → t < N p → loss ≤ 7 * 10 ^ 98 / 10 ^ 157 ∧
      ∀ S lam : ℝ, |S - (s p t).1.val| ≤ (1 - 3 / 10 ^ 7) * (s p t).2.val + lam →
        |S + d p t - (s p (t + 1)).1.val| ≤ (1 - 3 / 10 ^ 7) * (s p (t + 1)).2.val + lam + loss := by
    intro p t
    by_cases h : p ∈ parts ∧ t < N p
    · obtain ⟨-, loss, hl⟩ := (one _ _ _ (step p h.1 t h.2)).2 (back p h.1 (t + 1) h.2)
      exact ⟨loss, fun _ _ => hl⟩
    · exact ⟨0, fun hp ht => absurd ⟨hp, ht⟩ h⟩
  choose loss hloss using losses
  refine add_pairing.loss parts N s d loss (10 ^ 98) start (fun p hp t ht f => ?_) fin ?_
    (fun p hp t ht => (hloss p t hp ht).1) nn
  · exact ⟨back p hp t ht.le, (hloss p t hp ht).2⟩
  · refine (mul_le_mul_of_nonneg_right calls (by positivity)).trans ?_
    norm_num

end Common.Lengths
