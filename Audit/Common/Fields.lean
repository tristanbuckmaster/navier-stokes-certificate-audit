import Audit.Common.Cells
import Audit.Common.Float
import NSOrbit.Proofs.KitFloat
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac

/-!
# Shared objects of `orbit/`, `bounds/`, `models/`, `holds/`, `defect/`, `adjoint/`, `weights/`, `exterior/`, `plane/`,
`checks/` and the end

Stored bounds, pairs (middle, radius), meshes and quadrature rules, sums over modes, amplitudes on a cell, the bounds
of the second model, nodes of a grid cell, band tables.
-/

open NSOrbit NSOrbit.KitFloat Common MeasureTheory

/-! ### Stored upper and lower bounds -/

/-- `b` bounds `x` from above, or it is `+∞` or not a number. It is never `-∞`. -/
def UpperOf (b : Float64Val) (x : ℝ) : Prop := b ≠ .negInf ∧ (b.IsFin → x ≤ b.val)

/-- `b` bounds `x` from below, or it is `-∞` or not a number. It is never `+∞`. -/
def LowerOf (b : Float64Val) (x : ℝ) : Prop := b ≠ .posInf ∧ (b.IsFin → b.val ≤ x)

theorem upperOf_posInf (x : ℝ) : UpperOf .posInf x := ⟨by simp, fun h => h.elim⟩

theorem lowerOf_negInf (x : ℝ) : LowerOf .negInf x := ⟨by simp, fun h => h.elim⟩

/-! ### Pairs (middle, radius) -/

/-- A pair (middle, radius): `bounds/bernstein.py`, `weights/functions.py`, the discs of `holds/covers.py` (complex),
one entry of an accumulated sum or of `pairings[key]`. It is not a pair of a high and a low word. -/
abbrev MidRad (k : Kind) := NumOf k × Float64Val

/-- The radius is not negative and not `-∞`; if it is finite, the middle is finite and `z` lies within it. A real
pair encloses only real numbers. -/
def MidRad.Encloses {k : Kind} (p : MidRad k) (z : ℂ) : Prop :=
  NonNegOrInf p.2 ∧ (k = .real → z.im = 0) ∧ (p.2.IsFin → p.1.IsFin ∧ ‖z - p.1.val‖ ≤ p.2.val)

/-- "With reserve": the form in which `holds/covers.py` hands its discs on. -/
def MidRad.Reserve {k : Kind} (p : MidRad k) (z : ℂ) : Prop :=
  NonNegOrInf p.2 ∧ (k = .real → z.im = 0) ∧ (p.2.IsFin → p.1.IsFin ∧ ‖z - p.1.val‖ ≤ p.2.val - 10 * u * ‖p.1.val‖)

theorem MidRad.encloses_posInf {k : Kind} (x : NumOf k) {z : ℂ} (h : k = .real → z.im = 0) :
    MidRad.Encloses (k := k) (x, .posInf) z :=
  ⟨⟨by simp, fun h => h.elim⟩, h, fun h => h.elim⟩

theorem MidRad.reserve_posInf {k : Kind} (x : NumOf k) {z : ℂ} (h : k = .real → z.im = 0) :
    MidRad.Reserve (k := k) (x, .posInf) z :=
  ⟨⟨by simp, fun h => h.elim⟩, h, fun h => h.elim⟩

/-- A disc in the complex plane (`class Disc` of `holds/covers.py`). -/
abbrev Disc := MidRad .complex

/-- For discs the condition on real pairs in `MidRad.Encloses` is empty. -/
theorem Disc.encloses_iff (d : Disc) (z : ℂ) :
    MidRad.Encloses (k := .complex) d z ↔ NonNegOrInf d.2 ∧ (d.2.IsFin → d.1.IsFin ∧ ‖z - d.1.val‖ ≤ d.2.val) :=
  ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun e => (by cases e), h.2⟩⟩

theorem Disc.reserve_iff (d : Disc) (z : ℂ) :
    MidRad.Reserve (k := .complex) d z ↔
      NonNegOrInf d.2 ∧ (d.2.IsFin → d.1.IsFin ∧ ‖z - d.1.val‖ ≤ d.2.val - 10 * u * ‖d.1.val‖) :=
  ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun e => (by cases e), h.2⟩⟩

/-- A pair (middle, error) of exact rationals, as a stage hands it on in texts. -/
abbrev QMidRad := ℚ × ℚ

def QMidRad.Encloses (p : QMidRad) (x : ℝ) : Prop := |x - (p.1 : ℝ)| ≤ (p.2 : ℝ)

theorem QMidRad.encloses_self (q : ℚ) : QMidRad.Encloses (q, 0) q := by simp [QMidRad.Encloses]

/-! ### Meshes, cells, quadrature rules -/

/-- The mesh points of one direction, as stored. -/
structure Breaks where
  n : ℕ
  knot : Fin (n + 1) → Float64Val

/-- The mesh points are finite and increase. -/
def Breaks.Good (B : Breaks) : Prop := (∀ i, (B.knot i).IsFin) ∧ StrictMono fun i => (B.knot i).val

/-- The closed interval number `i`. -/
def Breaks.cell (B : Breaks) (i : Fin B.n) : Set ℝ := Set.Icc (B.knot i.castSucc).val (B.knot i.succ).val

theorem Breaks.exists_good : ∃ B : Breaks, B.Good :=
  ⟨⟨0, fun _ => float64Zero⟩, fun _ => trivial, Subsingleton.strictMono (α := Fin 1) _⟩

/-- A cell with its length and its three charges (made by `cells/suprema_stage.py`, read by weights, exterior and
plane). -/
structure ChargedCell where
  box : Cells.Box
  len : Float64Val
  ch : Fin 3 → Float64Val

example : ChargedCell := ⟨⟨float64Zero, float64One, float64Zero, float64One⟩, float64One, fun _ => float64Zero⟩

/-- A rule with weights `≥ 0` bounds the integral of every admissible `G ≥ 0` from above. The integral exists. -/
def UpperRule {ι P : Type} [Fintype ι] [MeasurableSpace P] (W : ι → ℝ) (node : ι → P) (μ : Measure P)
    (Adm : (P → ℝ) → Prop) : Prop :=
  (∀ n, 0 ≤ W n) ∧ ∀ G : P → ℝ, Adm G → (∀ p, 0 ≤ G p) → Integrable G μ ∧ ∫ p, G p ∂μ ≤ ∑ n, W n * G (node n)

/-- A rule with signed weights and relative error `E`: the rule applied to `G` is the integral of `G (1 + e)` with one
function `e`, `|e| ≤ E`, for all admissible `G`. The integrals exist. -/
def SignedRule {ι P : Type} [Fintype ι] [MeasurableSpace P] (W : ι → ℝ) (node : ι → P) (μ : Measure P)
    (Adm : (P → ℂ) → Prop) (E : ℝ) : Prop :=
  ∃ e : P → ℝ, (∀ p, |e p| ≤ E) ∧ ∀ G : P → ℂ, Adm G → Integrable G μ ∧ Integrable (fun p => G p * (1 + (e p : ℂ))) μ ∧
    ∑ n, (W n : ℂ) * G (node n) = ∫ p, G p * (1 + (e p : ℂ)) ∂μ

/-- The point mass with the one node `p0` and weight 1. -/
theorem upperRule_dirac {P : Type} [MeasurableSpace P] [MeasurableSingletonClass P] (p0 : P) :
    UpperRule (fun _ : Unit => (1 : ℝ)) (fun _ => p0) (Measure.dirac p0) (fun _ => True) :=
  ⟨fun _ => zero_le_one, fun G _ _ => ⟨integrable_dirac enorm_lt_top, by simp⟩⟩

theorem signedRule_dirac {P : Type} [MeasurableSpace P] [MeasurableSingletonClass P] (p0 : P) :
    SignedRule (fun _ : Unit => (1 : ℝ)) (fun _ => p0) (Measure.dirac p0) (fun _ => True) 0 :=
  ⟨fun _ => 0, fun _ => by simp, fun G _ => ⟨integrable_dirac enorm_lt_top, integrable_dirac enorm_lt_top, by simp⟩⟩

/-! ### Sums over modes -/

/-- A list of labels that stands for all modes: no label twice, never both `h` and `-h` unless `h = 0`. -/
def HalfList (K : List Label) : Prop := K.Nodup ∧ ∀ h ∈ K, -h ∈ K → h = 0

theorem halfList_zero : HalfList [0] := ⟨List.nodup_singleton _, fun _ hh _ => List.mem_singleton.1 hh⟩

/-- `f(a) = Re Σ_h mult(h) z_h e^{i h·a}`: the real function that the coefficients of a half list stand for. -/
noncomputable def modeSum (K : List Label) (z : Label → ℂ) (a : ℝ × ℝ) : ℝ :=
  (K.map fun h => (h.mult : ℝ) * (z h * Complex.exp (Complex.I * (h.1 * a.1 + h.2 * a.2))).re).sum

theorem modeSum_zero (z : Label → ℂ) (a : ℝ × ℝ) : modeSum [0] z a = (z 0).re := by
  simp [modeSum, Label.mult]

/-! ### An amplitude on a cell: powers times a polynomial -/

/-- One stored amplitude of `bounds/cell_polynomials.py` on one cell: exponents, degrees, coefficients, errors. -/
structure CellEntry (Nt Nx : ℕ) where
  pt : Float64Val
  ps : Float64Val
  pd : Float64Val
  pq : Float64Val
  nt : ℤ
  nx : ℤ
  coef : Fin Nt → Fin Nx → ComplexF
  errCoef : Float64Val
  errSum : Float64Val

/-- `T_a` of the point of `[lo, hi]` moved to `[-1, 1]`. -/
noncomputable def chebOn (a : ℕ) (lo hi t : ℝ) : ℝ :=
  (Polynomial.Chebyshev.T ℝ (a : ℤ)).eval ((2 * t - (lo + hi)) / (hi - lo))

theorem chebOn_zero (lo hi t : ℝ) : chebOn 0 lo hi t = 1 := by simp [chebOn]

/-- "An entry holds" (`bounds/cell_polynomials.md`) for the exact amplitude `A(t, x)` on the open cell
`(t0, t1) × (x0, x1)`; `slack` is 1, or 0.9 for the stronger form. `L0`, `rc` are the two lengths of the map. -/
def CellEntry.Holds {Nt Nx : ℕ} (E : CellEntry Nt Nx) (L0 rc t0 t1 x0 x1 slack : ℝ) (A : ℝ → ℝ → ℂ) : Prop :=
  (E.pt.IsFin ∧ E.ps.IsFin ∧ E.pd.IsFin ∧ E.pq.IsFin ∧ E.errCoef.IsFin ∧ E.errSum.IsFin ∧
    ∀ a b, (E.coef a b).IsFin) ∧
  ∃ c : Fin Nt → Fin Nx → ℂ,
    (∀ t ∈ Set.Ioo t0 t1, ∀ x ∈ Set.Ioo x0 x1,
      A t x = ((t ^ E.pt.val * (1 - t) ^ E.ps.val * (L0 ^ 2 * t ^ 2 + rc ^ 2 * (1 - t) ^ 2) ^ (-E.pd.val) *
        (1 - x ^ 2) ^ E.pq.val : ℝ) : ℂ) * ∑ a, ∑ b, c a b * ((chebOn a t0 t1 t * chebOn b x0 x1 x : ℝ) : ℂ)) ∧
    (∀ a b, ‖(E.coef a b).val - c a b‖ ≤ slack * E.errCoef.val) ∧
    (∀ (a : Fin Nt) (b : Fin Nx), E.nt < (a : ℤ) ∨ E.nx < (b : ℤ) → (E.coef a b).val = 0 ∧ c a b = 0) ∧
    ∑ a, ∑ b, ‖(E.coef a b).val - c a b‖ ≤ E.errSum.val

/-- The zero entry holds for the amplitude 0. -/
theorem CellEntry.exists_holds (Nt Nx : ℕ) (L0 rc t0 t1 x0 x1 slack : ℝ) :
    ∃ E : CellEntry Nt Nx, E.Holds L0 rc t0 t1 x0 x1 slack fun _ _ => 0 := by
  have z : ComplexF.val (float64Zero, float64Zero) = 0 := Complex.ext rfl rfl
  have z0 : float64Zero.val = 0 := rfl
  refine ⟨⟨float64Zero, float64Zero, float64Zero, float64Zero, -1, -1, fun _ _ => (float64Zero, float64Zero),
    float64Zero, float64Zero⟩, ⟨trivial, trivial, trivial, trivial, trivial, trivial, fun _ _ => ⟨trivial, trivial⟩⟩,
    fun _ _ => 0, fun t _ x _ => by simp, fun a b => by simp [z, z0], fun a b _ => ⟨z, rfl⟩, by simp [z, z0]⟩

/-! ### The bounds of the second model on a mesh of sub-cells -/

/-- The ten arrays of table (I) of `_sub_cell_suprema` (`bounds/second_model_suprema.md`), the four arrays of single
labels of table (II), and the flag `ok`. `C` indexes the sub-cells, `H` the labels. -/
structure Potentials (C H : Type) where
  omegaSup : C → Float64Val
  gradOmegaSup : C → Float64Val
  gradOmegaNonmean : C → Float64Val
  g0 : C → Float64Val
  lam : C → Float64Val
  strainOpnorm : C → Float64Val
  wSup : C → Float64Val
  vPlus : C → Float64Val
  vMinus : C → Float64Val
  gradOmegaUnscaled : C → Float64Val
  single : Fin 4 → H → C → Float64Val
  ok : C → Bool

/-- The exact numbers that these arrays bound. Where the last one claims nothing (a sub-cell with `t0 > 0`), the
number to put here is 0. -/
structure Suprema (C H : Type) where
  omegaSup : C → ℝ
  gradOmegaSup : C → ℝ
  gradOmegaNonmean : C → ℝ
  g0 : C → ℝ
  lam : C → ℝ
  strainOpnorm : C → ℝ
  wSup : C → ℝ
  vPlus : C → ℝ
  vMinus : C → ℝ
  gradOmegaUnscaled : C → ℝ
  single : Fin 4 → H → C → ℝ

/-- On the sub-cells with `ok`, every finite number of the arrays is an upper bound. -/
def Potentials.Above {C H : Type} (P : Potentials C H) (E : Suprema C H) : Prop :=
  ∀ c, P.ok c = true →
    UpperOf (P.omegaSup c) (E.omegaSup c) ∧ UpperOf (P.gradOmegaSup c) (E.gradOmegaSup c) ∧
    UpperOf (P.gradOmegaNonmean c) (E.gradOmegaNonmean c) ∧ UpperOf (P.g0 c) (E.g0 c) ∧
    UpperOf (P.lam c) (E.lam c) ∧ UpperOf (P.strainOpnorm c) (E.strainOpnorm c) ∧
    UpperOf (P.wSup c) (E.wSup c) ∧ UpperOf (P.vPlus c) (E.vPlus c) ∧ UpperOf (P.vMinus c) (E.vMinus c) ∧
    UpperOf (P.gradOmegaUnscaled c) (E.gradOmegaUnscaled c) ∧ ∀ p h, UpperOf (P.single p h c) (E.single p h c)

theorem Potentials.exists_above {C H : Type} (E : Suprema C H) : ∃ P : Potentials C H, P.Above E ∧ ∀ c, P.ok c = true :=
  let t : C → Float64Val := fun _ => .posInf
  ⟨⟨t, t, t, t, t, t, t, t, t, t, fun _ _ => t, fun _ => true⟩, fun _ _ =>
    ⟨upperOf_posInf _, upperOf_posInf _, upperOf_posInf _, upperOf_posInf _, upperOf_posInf _, upperOf_posInf _,
      upperOf_posInf _, upperOf_posInf _, upperOf_posInf _, upperOf_posInf _, fun _ _ => upperOf_posInf _⟩,
    fun _ => rfl⟩

/-! ### Nodes and weights of one grid cell (`orbit/cell_grid.py`) -/

/-- The balls of the nodes in t and x of one cell and of the weights for the pairs (i, j), with the error number of
the cell. -/
structure CellNodes (Nt Nx : ℕ) where
  t : BallArr .real (Fin Nt)
  x : BallArr .real (Fin Nx)
  w : BallArr .real (Fin Nt × Fin Nx)
  err : Float64Val

/-- The exact nodes and weights. -/
structure ExactNodes (Nt Nx : ℕ) where
  t : Fin Nt → ℝ
  x : Fin Nx → ℝ
  w : Fin Nt × Fin Nx → ℝ

def CellNodes.Encloses {Nt Nx : ℕ} (C : CellNodes Nt Nx) (E : ExactNodes Nt Nx) : Prop :=
  C.t.Encloses (fun i => E.t i) ∧ C.x.Encloses (fun j => E.x j) ∧ C.w.Encloses (fun n => E.w n)

theorem CellNodes.exists_encloses {Nt Nx : ℕ} (E : ExactNodes Nt Nx) : ∃ C : CellNodes Nt Nx, C.Encloses E :=
  ⟨⟨fun _ => .unknown .real, fun _ => .unknown .real, fun _ => .unknown .real, float64Zero⟩,
    fun _ => BallOf.unknown_encloses .real (fun _ => Complex.ofReal_im _),
    fun _ => BallOf.unknown_encloses .real (fun _ => Complex.ofReal_im _),
    fun _ => BallOf.unknown_encloses .real (fun _ => Complex.ofReal_im _)⟩

/-! ### Band tables (`arith/balls.py`, `bounds/arb_tables.py`, `orbit/cell_grid.py`) -/

/-- A band table: `n_tab` functions, `depth` entries in each band, `n_nodes` nodes. Entry `(t, k, i)` belongs to the
coefficient number `start i + k`. `kappa` and `eta` are the two numbers of its accuracy. -/
structure BandTable (n_tab depth n_nodes : ℕ) where
  hi : Fin n_tab → Fin depth → Fin n_nodes → Float64Val
  lo : Fin n_tab → Fin depth → Fin n_nodes → Float64Val
  start : Fin n_nodes → ℕ
  kappa : Float64Val
  eta : Float64Val

namespace BandTable

variable {n_tab depth n_nodes : ℕ}

/-- The table stands for the exact numbers `T`: the accuracy of `arith/balls.md`, `BandTable.__init__`. `e` is the
largest excess of a low word over `u |hi|`. -/
def Of (M : ArithModel) (B : BandTable n_tab depth n_nodes) (T : Fin n_tab → Fin depth → Fin n_nodes → ℝ) : Prop :=
  (B.kappa.IsFin ∧ 0 ≤ B.kappa.val ∧ B.kappa.val < 2 ^ (-60 : ℤ)) ∧ (B.eta.IsFin ∧ 0 ≤ B.eta.val) ∧
  ∃ η₀ e : ℝ, 0 ≤ η₀ ∧ 0 ≤ e ∧ (1 + 2 * u) * η₀ + e ≤ M.rn (B.eta.val * (1 + 2 ^ (-50 : ℤ))) ∧
    ∀ t k i, (B.hi t k i).IsFin ∧ (B.lo t k i).IsFin ∧ |(B.lo t k i).val| ≤ 2 * u * |(B.hi t k i).val| ∧
      |(B.lo t k i).val| ≤ u * |(B.hi t k i).val| + e ∧
      |T t k i - (B.hi t k i).val - (B.lo t k i).val| ≤ B.kappa.val * |(B.hi t k i).val| + η₀

/-- The band of one function as a matrix (nodes, coefficient numbers). -/
def dense (B : BandTable n_tab depth n_nodes) (T : Fin n_tab → Fin depth → Fin n_nodes → ℝ) (t : Fin n_tab) (n : ℕ) :
    Matrix (Fin n_nodes) (Fin n) ℝ :=
  fun i j => ∑ k : Fin depth, if B.start i + (k : ℕ) = (j : ℕ) then T t k i else 0

/-- If the band of node `i` lies inside the `n` coefficients, the matrix product is the sum over the band. -/
theorem dense_mulVec (B : BandTable n_tab depth n_nodes) (T : Fin n_tab → Fin depth → Fin n_nodes → ℝ) (t : Fin n_tab)
    {n : ℕ} (c : Fin n → ℂ) (i : Fin n_nodes) (h : B.start i + depth ≤ n) :
    ∑ j, (B.dense T t n i j : ℂ) * c j =
      ∑ k : Fin depth, (T t k i : ℂ) * c ⟨B.start i + k, lt_of_lt_of_le (Nat.add_lt_add_left k.isLt _) h⟩ := by
  unfold dense
  push_cast
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single ⟨B.start i + k, lt_of_lt_of_le (Nat.add_lt_add_left k.isLt _) h⟩]
  · simp
  · intro j _ hj
    rw [if_neg fun e => hj (Fin.ext e.symm)]
    simp
  · simp

/-- The table of zeros stands for the zero functions. -/
theorem exists_of (M : ArithModel) (n_tab depth n_nodes : ℕ) :
    ∃ B : BandTable n_tab depth n_nodes, B.Of M fun _ _ _ => 0 := by
  have z0 : float64Zero.val = 0 := rfl
  refine ⟨⟨fun _ _ _ => float64Zero, fun _ _ _ => float64Zero, fun _ => 0, float64Zero, float64Zero⟩,
    ⟨trivial, by simp [z0], by simp only [z0]; positivity⟩, ⟨trivial, by simp [z0]⟩, 0, 0, le_rfl, le_rfl, ?_,
    fun _ _ _ => ⟨trivial, trivial, by simp [z0], by simp [z0], by simp [z0]⟩⟩
  simpa [z0] using rn_nonneg M (le_refl (0 : ℝ))

end BandTable
