import Audit.Common.Lengths.BallSizesTorus
import Audit.Common.Lengths.KeysOrder

/-!
# Part C: the hypotheses of `torus_size` from the program, and two witnesses

Statements only (`Prop`s); page `Common/Lengths.md`; the proofs are in the files `PartC...`. `torus_size` (`BallSizesTorus.lean`) bounds the samples of a run of
`torus_samples` under two conditions that no page of a library supplies as they stand:

* `rad_roots`: the radius of every entry of the torus matrix is at most `1/100`;
* `above : MiddlesAbove`: upper sides for the norms and rests that `ball_product` uses.

`TorusData` says what a run of the program is: the data and the library facts, with no size in it. `TorusOk` is what
`torus_size` asks for. **`TorusStatement` is part C**: `TorusData → TorusOk`. `WitnessStatement` and
`TorusWitness` say that the hypotheses of the other statements are not empty.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd1b Common arith.kernels.balls orbit.tables
open arith.kernels.residue_product bounds.arb_tables

namespace Common.Lengths

/-! ### The words that the norm kernels read -/

/-- `D` is the real view of the matrix `a` of complex midpoints (`IntegerOperand(real=True)`, `arith/balls.py:806-809`):
row `i` holds, for `t < K`, the words of the real part at place `2t` and those of the imaginary part at `2t + 1`; no
exponents of the columns. -/
structure WordRows {n K : ℕ} (a : Fin n → Fin K → ComplexBall) (D : Rows) : Prop where
  vals : D.n_vals = K * 2
  exps : D.inner_exp = none
  high : ∀ (i : Fin n) (t : Fin K), D.high i (2 * t) = (a i t).hi ∧ D.high i (2 * t + 1) = (a i t).ihi
  low : ∃ l, D.lo = some l ∧ ∀ (i : Fin n) (t : Fin K),
    l (((i : ℕ) : ℤ) * D.ld + ((2 * (t : ℕ) : ℕ) : ℤ)) = (a i t).lo ∧
    l (((i : ℕ) : ℤ) * D.ld + ((2 * (t : ℕ) + 1 : ℕ) : ℤ)) = (a i t).ilo

/-- `rp.to_integers(h, l, bits, plan)` without `quantise` (`arith/residue_product.py:368-412`): the runs of the three
kernels, with the hypotheses of `arith.residue_product.to_integers.contract` (shapes, the plan, no report). `norm`,
`rest` are the fields of the factor. The program gives no exponents, so the norm kernel makes them (`row_exp.isSome`);
without that the rests have no upper bound. -/
def NormRun (M : ArithModel) {n : ℕ} (D : Rows) (norm rest : Fin n → Float64Val) : Prop :=
  ∃ (g : RowIntegerArgs) (bits : ℕ) (basis : ModPlan) (root : ℕ → ℕ) (beforeR : RowArrays) (beforeN : Norms)
    (beforeQ : Rests) (aN : Norms) (aR : RowArrays) (aQ : Rests),
    g.n_rows = n ∧ g.quantise = false ∧ g.rows false beforeR = D ∧
    (24 ≤ bits ∧ bits ≤ 124) ∧ basis.n_words = arith.residue_product.to_integers.n_words bits ∧
    128 ∣ g.inner_padded ∧ g.n_inner ≤ g.inner_padded ∧
    ((g.n_inner * parts false : ℕ) : ℤ) ≤ g.ld ∧
    (∀ a < (g.rows false beforeR).n_vals, |(g.rows false beforeR).e a| ≤ 500) ∧
    (g.no_channels = false → EmitTables false basis.n_words basis root) ∧
    ((4 : ℤ) ∣ g.chan_stride ∧ (g.n_rows : ℤ) * g.inner_padded ≤ g.chan_stride) ∧
    (∀ m < basis.n_mod, ∀ m' < basis.n_mod, m ≠ m' →
      basis.chan0 m + n_channels false (basis.kind m) ≤ basis.chan0 m' ∨
      basis.chan0 m' + n_channels false (basis.kind m') ≤ basis.chan0 m) ∧
    ((∃ blocks, g.n_rows ≤ blocks * 4 ∧ row_norms_by_warp M (g.rows false beforeR) g.n_rows blocks bits beforeN = aN) ∨
      aN ∈ row_norms_by_block M (g.rows false beforeR) g.n_rows bits beforeN) ∧
    aR ∈ row_integers M false basis.n_words g basis ((g.n_rows + 3) / 4) ((g.inner_padded + 511) / 512) beforeR ∧
    row_rests M aR.partial_ ((g.inner_padded + 511) / 512) g.n_rows ((g.n_rows + 127) / 128) aN.norm g.row_exp bits
      beforeQ = aQ ∧
    aN.row_exp.isSome = true ∧ (∀ e, aN.row_exp = some e → ∀ i < g.n_rows, g.row_exp i = e i) ∧
    (¬aN.fault ∧ ¬aQ.fault) ∧
    ∀ i : Fin n, norm i = aN.norm i ∧ rest i = aQ.rest i

/-- `rp.row_norms(rad, range_check=False)` (`arith/residue_product.py:348-361`): the norm kernel on the real matrix of
the radii, without low words and exponents. -/
def RadRun (M : ArithModel) {n K : ℕ} (rad : Fin n → Fin K → Float64Val) (norm : Fin n → Float64Val) : Prop :=
  ∃ (D : Rows) (bits : ℤ) (beforeN aN : Norms),
    D.n_vals = K ∧ D.lo = none ∧ D.inner_exp = none ∧ (∀ (i : Fin n) (t : Fin K), D.high i t = rad i t) ∧
    ((∃ blocks, n ≤ blocks * 4 ∧ row_norms_by_warp M D n blocks bits beforeN = aN) ∨
      aN ∈ row_norms_by_block M D n bits beforeN) ∧
    ∀ i : Fin n, norm i = aN.norm i

/-- What the program computes in `ball_product` for two complex operands read as real rows, before the radius
(`arith/balls.py:802-816, 834-839`). `finite`: `product_of_integers` made no report. -/
structure MiddlesRun (M : ArithModel) {n S K : ℕ} (a : Fin n → Fin K → ComplexBall)
    (b : Fin S → Fin K → ComplexBall) (o : orbit.torus.Middles n S) : Prop where
  finite : ∀ i j, Float64Val.IsFin (o.h i j)
  norms : ∃ (Da Db : Rows) (na ra : Fin n → Float64Val) (nb rb : Fin S → Float64Val),
    WordRows a Da ∧ WordRows b Db ∧ NormRun M Da na ra ∧ NormRun M Db nb rb ∧
    o.row1 = (arith.residue_product.error_bound M na ra nb rb float64One).row1 ∧
    o.col1 = (arith.residue_product.error_bound M na ra nb rb float64One).col1 ∧
    o.row2 = (arith.residue_product.error_bound M na ra nb rb float64One).row2 ∧
    o.col2 = (arith.residue_product.error_bound M na ra nb rb float64One).col2
  radA : RadRun M (fun i t => (a i t).rad) o.radA
  radB : RadRun M (fun j t => (b j t).rad) o.radB

/-! ### A run of `torus_matrix` and `torus_samples` -/

/-- The kernel of `torus_matrix`, `orbit/torus.py:46-47`: `(a c).conj() * m`, each operation the ball operation of the
card, the operands of a product in either order. -/
def KernelFormula (M : ArithModel) (kernel : ComplexBall → ComplexBall → RealBall → Prog ComplexBall) : Prop :=
  ∀ a c m r, r ∈ kernel a c m →
    ∃ p ∈ AnyOrder.mul M ({a} : Set (BallOf .complex)) ({c} : Set (BallOf .complex)),
      r ∈ AnyOrder.mul M ({ball_conj_C p} : Set (BallOf .complex)) ({m} : Set (BallOf .real))

/-- The sizes and the functions of one run. `middles n` is used for `n` rows of amplitudes. -/
structure TorusRun where
  N1 : ℕ
  N2 : ℕ
  K : ℕ
  N1pos : 0 < N1
  N2pos : 0 < N2
  kernel : ComplexBall → ComplexBall → RealBall → Prog ComplexBall
  middles : (n : ℕ) → (Fin n → Fin K → ComplexBall) → (Fin (N1 * N2) → Fin K → ComplexBall) →
    Prog (orbit.torus.Middles n (N1 * N2))
  keys : Fin K → ℤ × ℤ
  roots1 : Fin N1 → ComplexBall
  roots2 : Fin N2 → ComplexBall

/-- `arb_to_ball` of the Arb ball `v`, `orbit/tables.py:66-72`: both words are `float` of a midpoint, so the nearest
double (library fact L3); `y` is the upper end that Arb computes for `|v - hi - lo|`, not above
`|mid - hi - lo| + rad + 10^-30` (L4: with 300 bits the excess is far smaller). -/
def TightBall (M : ArithModel) (v : Arb) (p : RealBall) : Prop :=
  p.hi = lit M v.mid ∧ p.lo = lit M (v.mid - p.hi.val) ∧ ∃ y : ℝ,
    (∀ x, v.Contains x → |x - p.hi.val - p.lo.val| ≤ y) ∧
    y ≤ |v.mid - p.hi.val - p.lo.val| + v.rad + 1 / 10 ^ 30 ∧ p.rad = pair_radius M (lit M y)

/-- `roots_of_unity`, one entry. -/
def TightRootBall (M : ArithModel) (c s : Arb) (r : ComplexBall) : Prop :=
  ∃ p q : RealBall, TightBall M c p ∧ TightBall M s q ∧
    r = ⟨p.hi, p.lo, q.hi, q.lo, M.mul_rn (M.add_rn p.rad q.rad) (lit M (1 + 2 ^ (-50 : ℤ)))⟩

/-- `orbit.torus.roots_of_unity(N)`, lines 23-32: `cos` and `sin` of `2πa/N` as Arb balls of radius at most `10^-20`
(library fact L4), then `arb_to_ball` and the sum of the two radii. The words are those that `float` gives, so the low
word is small; "any words with a radius that pays for them" would not be enough here. -/
def RootsRun (M : ArithModel) {N : ℕ} (roots : Fin N → ComplexBall) : Prop :=
  ∃ c s : Fin N → Arb, ∀ a, (c a).Contains (Real.cos (2 * Real.pi * (a : ℕ) / N)) ∧
    (s a).Contains (Real.sin (2 * Real.pi * (a : ℕ) / N)) ∧ (c a).rad ≤ 1 / 10 ^ 20 ∧ (s a).rad ≤ 1 / 10 ^ 20 ∧
    TightRootBall M (c a) (s a) (roots a)

/-- The data and library facts of one run. Suppliers: `keys` data `defect/ranges.py:80` (`|j| ≤ 100`); `kc`
`arb/balls.md`; `formula` the text `orbit/torus.py:46-47`; `mc` `arith/balls.md` (`ball_product`); `run` and `dft`
the text `arith/balls.py:831-842`, `orbit/torus.py:51-69`; `roots` library facts L3, L4. -/
structure TorusData (M : ArithModel) (T : TorusRun) : Prop where
  keys : T.K ≤ 40401
  kc : orbit.torus.KernelContract T.kernel
  formula : KernelFormula M T.kernel
  mc : ∀ n, orbit.torus.MiddlesContract (T.middles n)
  run : ∀ n a b o, o ∈ T.middles n a b → MiddlesRun M a b o
  roots1 : RootsRun M T.roots1
  roots2 : RootsRun M T.roots2

/-- The torus matrices of a run. -/
def TorusRun.matrices (M : ArithModel) (T : TorusRun) : Prog (Fin (T.N1 * T.N2) → Fin T.K → ComplexBall) :=
  orbit.torus.torus_matrix M T.kernel T.N1pos T.N2pos T.keys none T.N2 T.roots1 T.roots2

/-- The hypotheses of `torus_size` for a run. `above` is asked only for amplitudes with finite radii of at most
`2^400`; with a radius `+∞` the norm of the radii is not finite. -/
structure TorusOk (M : ArithModel) (T : TorusRun) : Prop where
  h1 : ∀ a : Fin T.N1, EnclosesC (T.roots1 a) (Complex.exp ((2 * Real.pi * (a : ℕ) / T.N1 : ℝ) * Complex.I))
  h2 : ∀ a : Fin T.N2, EnclosesC (T.roots2 a) (Complex.exp ((2 * Real.pi * (a : ℕ) / T.N2 : ℝ) * Complex.I))
  small1 : ∀ a : Fin T.N1, SmallLow (T.roots1 a).hi (T.roots1 a).lo ∧
    SmallLow (T.roots1 a).ihi (T.roots1 a).ilo
  small2 : ∀ a : Fin T.N2, SmallLow (T.roots2 a).hi (T.roots2 a).lo ∧
    SmallLow (T.roots2 a).ihi (T.roots2 a).ilo
  rad_roots : ∀ E ∈ T.matrices M, ∀ r k, (E r k).rad.IsFin ∧ (E r k).rad.val ≤ 1 / 100
  above : ∀ n (amps : Fin n → Fin T.K → ComplexBall) E o,
    (∀ i k, (amps i k).rad.IsFin ∧ |(amps i k).rad.val| ≤ 2 ^ (400 : ℤ)) →
    o ∈ T.middles n amps E → E ∈ T.matrices M → MiddlesAbove M amps E o

/-- **Part C, first statement.** -/
def TorusStatement : Prop := ∀ (M : ArithModel) (T : TorusRun), TorusData M T → TorusOk M T

/-- **Part C, second statement**: the hypotheses on a cell and on a key can hold together, with scalars, for each of
the three exponents. -/
def WitnessStatement : Prop :=
  ∀ M : ArithModel, ∃ (C : Cell) (it : Fin C.Nt) (ix : Fin C.Nx), ∀ e ≤ 2,
    ∃ K : Key C.Nt C.Nx, KeyData M C it ix K ∧ K.e = e ∧ K.scalars ≠ []

/-- **Part C, third statement**: there is a run with `TorusData` that has a result, so the sets of samples of the other
statements are not empty. -/
def TorusWitness : Prop :=
  ∀ M : ArithModel, ∃ T : TorusRun, TorusData M T ∧ 0 < T.K ∧
    ∃ out, out ∈ orbit.torus.torus_samples M T.kernel (T.middles 1) T.N1pos T.N2pos T.keys T.roots1 T.roots2
      (fun _ _ => zeroC)

end Common.Lengths
