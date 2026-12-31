import Audit.Common.Tensor
import Mathlib.RingTheory.Polynomial.ShiftedLegendre
import Mathlib.Analysis.Matrix.PosDef

/-!
# Shared objects of `cells/` and `elimination/`

Places of blocks, Hermitian matrices and their forms, the inequality of an elimination, the matrix of a cell, cells
and fields on them, stored forms, leaves and fronts.
-/

open NSOrbit NSOrbit.KitFloat Common
open scoped Matrix ComplexOrder

/-! ### Labels of modes -/

/-- A label `(k1, k2)` of a Fourier mode in the two angles. -/
abbrev Label := ℤ × ℤ

/-- The label `(0, 0)` counts once, every other one twice (for itself and for its negative). -/
def Label.mult (h : Label) : ℕ := if h = 0 then 1 else 2

theorem Label.mult_zero : Label.mult 0 = 1 := rfl

namespace Cells

variable {k : Kind} {m n p q r J : ℕ}

/-! ### Places -/

/-- The rows `a 0, a 1, ...` of the unit matrix. -/
noncomputable def sel (a : Fin p → Fin n) : Matrix (Fin p) (Fin n) ℂ := (1 : Matrix (Fin n) (Fin n) ℂ).submatrix a id

/-- `X` put at the rows `a` and columns `b` of a zero matrix. Equal places add up. -/
noncomputable def scatter (a : Fin p → Fin m) (b : Fin q → Fin n) (X : Matrix (Fin p) (Fin q) ℂ) :
    Matrix (Fin m) (Fin n) ℂ := (sel a)ᴴ * X * sel b

theorem sel_mulVec (a : Fin p → Fin n) (v : Fin n → ℂ) : sel a *ᵥ v = v ∘ a := by
  funext i
  simp [sel, Matrix.mulVec, dotProduct, Matrix.one_apply]

/-- The part of a ball matrix at the rows `a` and columns `b` (`view`, `slice`, a list of places). No rounding. -/
def pick (A : BallMat k m n) (a : Fin p → Fin m) (b : Fin q → Fin n) : BallMat k p q := fun i j => A (a i) (b j)

theorem pick_encloses {A : BallMat k m n} {X : Matrix (Fin m) (Fin n) ℂ} (h : EnclosesMat A X) (a : Fin p → Fin m)
    (b : Fin q → Fin n) : EnclosesMat (pick A a b) (X.submatrix a b) := fun i j => h (a i) (b j)

/-! ### Hermitian matrices and their forms -/

/-- The Hermitian matrix that the lower triangle of `A` stands for. The diagonal is its real part. -/
noncomputable def herm (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if j < i then A i j else if i < j then star (A j i) else ((A i i).re : ℂ)

theorem herm_isHermitian (A : Matrix (Fin n) (Fin n) ℂ) : (herm A).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  unfold herm
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.not_gt]
  · subst h; simp
  · simp [h, h.not_gt]

/-- A Hermitian matrix is the one that its lower triangle stands for. -/
theorem herm_of_isHermitian {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) : herm A = A := by
  ext i j
  unfold herm
  split_ifs with h1 h2
  · rfl
  · exact hA.apply i j
  · have : i = j := le_antisymm (not_lt.1 h1) (not_lt.1 h2)
    subst this
    exact Complex.conj_eq_iff_re.1 (hA.apply i i)

/-- `x* A x`, the real part. -/
noncomputable def qf (A : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) : ℝ := (star x ⬝ᵥ (A *ᵥ x)).re

theorem qf_zero (x : Fin n → ℂ) : qf 0 x = 0 := by simp [qf]

/-! ### The inequality of an elimination -/

/-- `x* M x + Σ_c |f_c* x|² ≥ Σ_{p not kept} g_p |x_p|² + (kept x)* S (kept x)`, with `g_p > 0` there. `f c` are the
vectors of the negative signs, `kept` the places of the Schur complement. -/
def ElimIneq {c : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (f : Fin c → Fin n → ℂ) (g : Fin n → ℝ) (kept : Fin r → Fin n)
    (S : Matrix (Fin r) (Fin r) ℂ) : Prop :=
  (∀ p, p ∉ Finset.univ.image kept → 0 < g p) ∧ ∀ x : Fin n → ℂ,
    ∑ p ∈ (Finset.univ.image kept)ᶜ, g p * ‖x p‖ ^ 2 + qf S (x ∘ kept) ≤ qf M x + ∑ i, ‖star (f i) ⬝ᵥ x‖ ^ 2

/-- Nothing eliminated: the inequality holds with `S = M`. -/
theorem ElimIneq.refl (M : Matrix (Fin n) (Fin n) ℂ) (g : Fin n → ℝ) :
    ElimIneq M (fun i : Fin 0 => i.elim0) g id M :=
  ⟨fun p hp => absurd (Finset.mem_image.2 ⟨p, Finset.mem_univ _, rfl⟩) hp, fun x => by
    simp [Finset.image_id]⟩

/-! ### The matrix of a cell -/

/-- The exact matrices of a cell form: `F` for the vector `v`; `Fy j` and `H j` for the inner unknowns `y j`. -/
structure Form (n J : ℕ) (d : Fin J → ℕ) where
  F : Matrix (Fin n) (Fin n) ℂ
  Fy : ∀ j, Matrix (Fin (d j)) (Fin n) ℂ
  H : ∀ j, Matrix (Fin (d j)) (Fin (d j)) ℂ

namespace Form

variable {d : Fin J → ℕ}

/-- The value `v* F v + Σ_j (2 Re y_j* F_j v + y_j* H_j y_j)`. -/
noncomputable def value (E : Form n J d) (v : Fin n → ℂ) (y : ∀ j, Fin (d j) → ℂ) : ℝ :=
  qf E.F v + ∑ j, (2 * (star (y j) ⬝ᵥ (E.Fy j *ᵥ v)).re + qf (E.H j) (y j))

instance : Add (Form n J d) := ⟨fun a b => ⟨a.F + b.F, fun j => a.Fy j + b.Fy j, fun j => a.H j + b.H j⟩⟩

instance : Zero (Form n J d) := ⟨⟨0, fun _ => 0, fun _ => 0⟩⟩

/-- A term that stands only in `F`. -/
def onlyF (X : Matrix (Fin n) (Fin n) ℂ) : Form n J d := ⟨X, fun _ => 0, fun _ => 0⟩

theorem value_zero (v : Fin n → ℂ) (y : ∀ j, Fin (d j) → ℂ) : (0 : Form n J d).value v y = 0 := by
  change qf 0 v + ∑ j, (2 * (star (y j) ⬝ᵥ ((0 : Matrix (Fin (d j)) (Fin n) ℂ) *ᵥ v)).re + qf 0 (y j)) = 0
  simp [qf_zero]

end Form

/-- The stored balls of a cell form, with the lists `t_j` of the columns in which `F_j` may be nonzero. -/
structure BallForm (n J : ℕ) (d : Fin J → ℕ) where
  F : BallMat .complex n n
  Fy : ∀ j, BallMat .complex (d j) n
  H : ∀ j, BallMat .complex (d j) (d j)
  touched : Fin J → Finset (Fin n)

namespace BallForm

variable {d : Fin J → ℕ}

/-- The balls enclose the exact matrices, entry by entry. -/
def Encloses (S : BallForm n J d) (E : Form n J d) : Prop :=
  EnclosesMat S.F E.F ∧ (∀ j, EnclosesMat (S.Fy j) (E.Fy j)) ∧ (∀ j, EnclosesMat (S.H j) (E.H j))

/-- Outside of `t_j` and of the columns that are always read (`always`: hold and port columns), `F_j` holds exact
zeros. -/
def Clean (S : BallForm n J d) (always : Finset (Fin n)) : Prop :=
  ∀ j c, c ∉ S.touched j → c ∉ always → ∀ i, S.Fy j i c = BallOf.point (k := .complex) (float64Zero, float64Zero)

theorem exists_encloses (E : Form n J d) : ∃ S : BallForm n J d, S.Encloses E :=
  ⟨⟨fun _ _ => .unknown .complex, fun _ _ _ => .unknown .complex, fun _ _ _ => .unknown .complex, fun _ => ∅⟩,
    fun _ _ => BallOf.unknown_encloses .complex (fun h => by cases h),
    fun _ _ _ => BallOf.unknown_encloses .complex (fun h => by cases h),
    fun _ _ _ => BallOf.unknown_encloses .complex (fun h => by cases h)⟩

end BallForm

/-! ### Cells and fields -/

/-- A cell `[r1, r2] × [z1, z2]`: distance to the axis and height. -/
structure Box where
  r1 : Float64Val
  r2 : Float64Val
  z1 : Float64Val
  z2 : Float64Val

/-- The sides are finite, the cell is not empty and not left of the axis. -/
def Box.Valid (B : Box) : Prop :=
  B.r1.IsFin ∧ B.r2.IsFin ∧ B.z1.IsFin ∧ B.z2.IsFin ∧ 0 ≤ B.r1.val ∧ B.r1.val < B.r2.val ∧ B.z1.val < B.z2.val

/-- The closed cell as a set of points. -/
def Box.set (B : Box) : Set (ℝ × ℝ) := Set.Icc B.r1.val B.r2.val ×ˢ Set.Icc B.z1.val B.z2.val

theorem Box.exists_valid : ∃ B : Box, B.Valid :=
  ⟨⟨float64Zero, float64One, float64Zero, float64One⟩, trivial, trivial, trivial, trivial, le_rfl,
    by simp [float64Zero, float64One, Float64Val.val], by simp [float64Zero, float64One, Float64Val.val]⟩

/-- The Legendre polynomial `P_n` on `[-1, 1]`. -/
noncomputable def legendre (n : ℕ) (x : ℝ) : ℝ := Polynomial.aeval ((1 - x) / 2) (Polynomial.shiftedLegendre n)

theorem legendre_one (x : ℝ) : legendre 1 x = x := by
  have h : Polynomial.shiftedLegendre 1 = 1 - 2 * Polynomial.X := by
    simp [Polynomial.shiftedLegendre, Finset.sum_range_succ]
    ring
  simp only [legendre, h, map_sub, map_mul, map_one, map_ofNat, Polynomial.aeval_X]
  ring

/-- The polynomial of degree `a`, orthonormal on `[s, t]` for the weight 1. -/
noncomputable def onBasis (s t : ℝ) (a : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt ((2 * a + 1) / (t - s)) * legendre a ((2 * x - s - t) / (t - s))

theorem onBasis_one (s t x : ℝ) : onBasis s t 1 x = Real.sqrt (3 / (t - s)) * ((2 * x - s - t) / (t - s)) := by
  simp only [onBasis, legendre_one]
  norm_num

/-- A field on a cell: for each listed label and each component a table of coefficients. All labels that enter are
listed; no label stands for its negative (compare `modeSum` in `Common/Fields.lean`). -/
structure CellField (nh nc d e : ℕ) where
  label : Fin nh → Label
  coeff : Fin nh → Fin nc → Fin d → Fin e → ComplexF

namespace CellField

variable {nh nc d e : ℕ}

/-- The polynomial of the label number `h`, component `c`. -/
noncomputable def poly (f : CellField nh nc d e) (B : Box) (h : Fin nh) (c : Fin nc) (x z : ℝ) : ℂ :=
  ∑ a : Fin d, ∑ b : Fin e,
    (f.coeff h c a b).val * ((onBasis B.r1.val B.r2.val a x * onBasis B.z1.val B.z2.val b z : ℝ) : ℂ)

/-- The value of component `c` at the point `(x, z)` and the angles `(α, β)`. -/
noncomputable def value (f : CellField nh nc d e) (B : Box) (c : Fin nc) (x z α β : ℝ) : ℂ :=
  ∑ h : Fin nh, Complex.exp (Complex.I * ((f.label h).1 * α + (f.label h).2 * β)) * f.poly B h c x z

/-- A field without labels is 0. -/
theorem value_empty (f : CellField 0 nc d e) (B : Box) (c : Fin nc) (x z α β : ℝ) : f.value B c x z α β = 0 := by
  simp [value]

end CellField

/-! ### Stored forms, leaves, fronts -/

/-- A stored form of the elimination: whole numbers (only the lower triangle is read), exponents and losses. -/
structure StoredForm (n : ℕ) where
  ids : Fin n → ℕ
  N : Fin n → Fin n → ℤ × ℤ
  e : Fin n → ℤ
  loss : Fin n → Float64Val

/-- The matrix that a stored form stands for: `D (2^-92 N - diag loss) D` with `D = diag (2^e)`. -/
noncomputable def StoredForm.value (S : StoredForm n) : Matrix (Fin n) (Fin n) ℂ :=
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun i => (2 : ℂ) ^ S.e i
  D * (herm (fun i j => (2 : ℂ) ^ (-92 : ℤ) * ⟨(S.N i j).1, (S.N i j).2⟩) -
    Matrix.diagonal fun i => ((S.loss i).val : ℂ)) * D

theorem StoredForm.value_zero (ids : Fin n → ℕ) (e : Fin n → ℤ) :
    (StoredForm.mk ids (fun _ _ => (0, 0)) e (fun _ => float64Zero)).value = 0 := by
  have z : (fun i j : Fin n => (2 : ℂ) ^ (-92 : ℤ) *
      (⟨((((0, 0) : ℤ × ℤ).1 : ℤ) : ℝ), ((((0, 0) : ℤ × ℤ).2 : ℤ) : ℝ)⟩ : ℂ)) = (0 : Matrix (Fin n) (Fin n) ℂ) := by
    funext i j
    have w : (⟨((0 : ℤ) : ℝ), ((0 : ℤ) : ℝ)⟩ : ℂ) = 0 := Complex.ext (by simp) (by simp)
    rw [w, mul_zero]; rfl
  have h0 : herm (0 : Matrix (Fin n) (Fin n) ℂ) = 0 := by ext i j; simp [herm]
  have d : (Matrix.diagonal fun _ : Fin n => ((float64Zero.val : ℝ) : ℂ)) = 0 := by
    have : float64Zero.val = 0 := rfl
    simp [this]
  unfold StoredForm.value
  dsimp only
  rw [z, h0, d, sub_zero, Matrix.mul_zero, Matrix.zero_mul]

/-- A leaf of an elimination: a pair matrix with the numbers of its unknowns. -/
structure Leaf (k : Kind) where
  n : ℕ
  ids : Fin n → ℕ
  mat : PairMat k n n

/-- A part of a front: a leaf or an earlier front. -/
inductive FrontPart
  | leaf (i : ℕ)
  | front (f : ℕ)

/-- A front of the plan of `symbolic_fronts`: its places, the first `npiv` of which are eliminated in it. -/
structure Front where
  places : List ℕ
  npiv : ℕ
  parts : List FrontPart

/-- The fronts in the order of the work. -/
abbrev Plan := List Front

example : Plan := [⟨[0, 1], 1, [.leaf 0]⟩, ⟨[1], 1, [.front 0]⟩]

end Cells

/-- The Hermitian matrix that the lower triangle of `hi + lo` stands for. -/
noncomputable def PairMat.herm {k : Kind} {n : ℕ} (a : PairMat k n n) : Matrix (Fin n) (Fin n) ℂ :=
  Cells.herm a.exact

theorem PairMat.herm_isHermitian {k : Kind} {n : ℕ} (a : PairMat k n n) : a.herm.IsHermitian :=
  Cells.herm_isHermitian _
