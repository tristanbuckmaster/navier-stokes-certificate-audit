import Audit.cells.CellGeometryRows

/-!
# `CellGeometry._construct_theta`: the steps as expressions

Page: `cell_geometry.md`, lines 204-268. The function has about 150 small steps in three branches. They are written
once, as expressions `MExp w m` (a matrix with `m` rows and `w` columns). An expression has two readings:
* `MExp.run`: the rounded steps on the card, with the mark of the fault word;
* `MExp.exact`: the exact matrix that the same formula gives.

`MExp.run_encloses`: a run without a report encloses the exact matrix. `MExp.val e v` is the exact matrix times `v`.

The program uses some results several times. An expression forms them anew at each use. A run of the program is that
run of the expression in which all copies have the same result; so what holds for all runs of the expression holds for
the program.
-/

open NSOrbit NSOrbit.KitFloat Common arith.backends arith.kernels.balls
open scoped Matrix

noncomputable section
namespace cells.cell_geometry

/-- The steps of `_construct_theta`. The tables `x` are the exact matrices that Arb computes. -/
inductive MExp (w : ℕ) : ℕ → Type
  /-- `selector`, lines 355-360: the row `i` is the unit row of the column `idx i`, or 0. -/
  | sel {m : ℕ} (idx : Fin m → Option (Fin w)) : MExp w m
  /-- `view`: rows picked or numbered in another way. -/
  | rows {m m' : ℕ} (g : Fin m' → Fin m) (e : MExp w m) : MExp w m'
  /-- `cat` of two arrays along the rows. -/
  | vcat {m m' : ℕ} (e : MExp w m) (e' : MExp w m') : MExp w (m + m')
  | add {m : ℕ} (e e' : MExp w m) : MExp w m
  | sub {m : ℕ} (e e' : MExp w m) : MExp w m
  | neg {m : ℕ} (e : MExp w m) : MExp w m
  /-- `scale` by the exact number `re + i im`. -/
  | scale {m : ℕ} (re im : ℚ) (e : MExp w m) : MExp w m
  /-- `act`, lines 291-293: `mm(tab(x), e)`. -/
  | act {m n : ℕ} (x : Matrix (Fin m) (Fin n) ℝ) (e : MExp w n) : MExp w m
  | onR {m n nz : ℕ} (x : Matrix (Fin m) (Fin n) ℝ) (e : MExp w (n * nz)) : MExp w (m * nz)
  | onZ {m n jn : ℕ} (x : Matrix (Fin m) (Fin n) ℝ) (e : MExp w (jn * n)) : MExp w (jn * m)

/-- The balls of a unit row or of a zero row (`ar.data` of the numbers 0 and 1). -/
def selB {m w : ℕ} (idx : Fin m → Option (Fin w)) : BallMat .complex m w := fun i c =>
  if idx i = some c then BallOf.point (k := .complex) (float64One, float64Zero)
  else BallOf.point (k := .complex) (float64Zero, float64Zero)

def selE {m w : ℕ} (idx : Fin m → Option (Fin w)) : Matrix (Fin m) (Fin w) ℂ :=
  Matrix.of fun i c => if idx i = some c then 1 else 0

lemma selB_encloses {m w : ℕ} (idx : Fin m → Option (Fin w)) : EnclosesMat (selB idx) (selE idx) := by
  intro i c
  simp only [selB, selE, Matrix.of_apply]
  split_ifs
  · have h := BallOf.point_encloses (k := .complex) (float64One, float64Zero)
    have v : NumOf.val (k := .complex) (float64One, float64Zero) = 1 := by
      apply Complex.ext <;> simp [NumOf.val, ComplexF.val, float64One, float64Zero, Float64Val.val]
    rwa [v] at h
  · have h := BallOf.point_encloses (k := .complex) (float64Zero, float64Zero)
    have v : NumOf.val (k := .complex) (float64Zero, float64Zero) = 0 := by
      apply Complex.ext <;> simp [NumOf.val, ComplexF.val, float64Zero, Float64Val.val]
    rwa [v] at h

namespace MExp

variable {w : ℕ}

/-- Zeros. -/
def zero (m : ℕ) : MExp w m := .sel fun _ => none

/-- The exact matrix of an expression. -/
def exact : {m : ℕ} → MExp w m → Matrix (Fin m) (Fin w) ℂ
  | _, .sel idx => selE idx
  | _, .rows g e => fun i => exact e (g i)
  | _, .vcat e e' => Fin.addCases (motive := fun _ => Fin w → ℂ) (fun i => exact e i) (fun i => exact e' i)
  | _, .add e e' => exact e + exact e'
  | _, .sub e e' => exact e - exact e'
  | _, .neg e => -exact e
  | _, .scale re im e => (⟨(re : ℝ), (im : ℝ)⟩ : ℂ) • exact e
  | _, .act x e => cx x * exact e
  | _, .onR x e => actR x (exact e)
  | _, .onZ x e => actZ x (exact e)

/-- The exact matrix times a vector. -/
def val : {m : ℕ} → MExp w m → (Fin w → ℂ) → Fin m → ℂ
  | _, .sel idx, v => fun i => (idx i).elim 0 v
  | _, .rows g e, v => fun i => val e v (g i)
  | _, .vcat e e', v => Fin.addCases (val e v) (val e' v)
  | _, .add e e', v => fun i => val e v i + val e' v i
  | _, .sub e e', v => fun i => val e v i - val e' v i
  | _, .neg e, v => fun i => -val e v i
  | _, .scale re im e, v => fun i => (⟨(re : ℝ), (im : ℝ)⟩ : ℂ) * val e v i
  | _, .act x e, v => fun i => ∑ j, (x i j : ℂ) * val e v j
  | _, .onR x e, v => fun r =>
      ∑ j, (x (finProdFinEquiv.symm r).1 j : ℂ) * val e v (finProdFinEquiv (j, (finProdFinEquiv.symm r).2))
  | _, .onZ x e, v => fun r =>
      ∑ l, (x (finProdFinEquiv.symm r).2 l : ℂ) * val e v (finProdFinEquiv ((finProdFinEquiv.symm r).1, l))

/-- The rounded steps, with the mark of the fault word. -/
def run (M : ArithModel) (ar : arith.MatrixCallsLong.Backend) (dispatch : Bool) (smw : ℕ) :
    {m : ℕ} → MExp w m → Prog (BallMat .complex m w × Bool)
  | _, .sel idx => pure (selB idx, false)
  | _, .rows g e => do
      let a ← run M ar dispatch smw e
      pure (fun i => a.1 (g i), a.2)
  | _, .vcat e e' => do
      let a ← run M ar dispatch smw e
      let b ← run M ar dispatch smw e'
      pure (Fin.addCases a.1 b.1, a.2 || b.2)
  | _, .add e e' => do
      let a ← run M ar dispatch smw e
      let b ← run M ar dispatch smw e'
      pure (addC M a.1 b.1, a.2 || b.2)
  | _, .sub e e' => do
      let a ← run M ar dispatch smw e
      let b ← run M ar dispatch smw e'
      pure (subC M a.1 b.1, a.2 || b.2)
  | _, .neg e => do
      let a ← run M ar dispatch smw e
      pure (negC a.1, a.2)
  | _, .scale re im e => do
      let a ← run M ar dispatch smw e
      let t ← BallBackend.scaleC M re im a.1
      pure (t, a.2)
  | _, .act x e => do
      let a ← run M ar dispatch smw e
      let T ← tableOf M x
      let P ← mm_real M ar dispatch smw T a.1
      pure (P.1, a.2 || P.2)
  | _, .onR x e => do
      let a ← run M ar dispatch smw e
      let P ← cell_geometry.onR M ar dispatch smw x a.1
      pure (P.1, a.2 || P.2)
  | _, .onZ x e => do
      let a ← run M ar dispatch smw e
      let P ← cell_geometry.onZ M ar dispatch smw x a.1
      pure (P.1, a.2 || P.2)

/-- **A run without a report encloses the exact matrix.** -/
theorem run_encloses (M : ArithModel) (ar : arith.MatrixCallsLong.Backend)
    (fits : arith.MatrixCallsLong.BackendFits ar) (dispatch : Bool) (smw : ℕ) {m : ℕ} (e : MExp w m) :
    ∀ out ∈ run M ar dispatch smw e, out.2 = false → EnclosesMat out.1 (exact e) := by
  induction e with
  | sel idx =>
    rintro out rfl -
    exact selB_encloses idx
  | rows g e ih =>
    rintro out ⟨a, ha, rfl⟩ no
    exact fun i j => ih a ha no (g i) j
  | vcat e e' ih ih' =>
    rintro out ⟨a, ha, b, hb, rfl⟩ no
    have n := Bool.or_eq_false_iff.1 no
    intro i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [exact, Fin.addCases_left]
      exact ih a ha n.1 i j
    · simp only [exact, Fin.addCases_right]
      exact ih' b hb n.2 i j
  | add e e' ih ih' =>
    rintro out ⟨a, ha, b, hb, rfl⟩ no
    have n := Bool.or_eq_false_iff.1 no
    exact addC_encloses M (ih a ha n.1) (ih' b hb n.2)
  | sub e e' ih ih' =>
    rintro out ⟨a, ha, b, hb, rfl⟩ no
    have n := Bool.or_eq_false_iff.1 no
    exact subC_encloses M (ih a ha n.1) (ih' b hb n.2)
  | neg e ih =>
    rintro out ⟨a, ha, rfl⟩ no
    exact negC_encloses (ih a ha no)
  | scale re im e ih =>
    rintro out ⟨a, ha, t, ht, rfl⟩ no
    exact (BallBackend.scale.contract M a.1).2 re im t ht _ (ih a ha no)
  | act x e ih =>
    rintro out ⟨a, ha, T, hT, P, hP, rfl⟩ no
    have n := Bool.or_eq_false_iff.1 no
    exact mm_real.encloses M ar fits dispatch smw hP n.2 (tableOf_encloses M hT) (ih a ha n.1)
  | onR x e ih =>
    rintro out ⟨a, ha, P, hP, rfl⟩ no
    have n := Bool.or_eq_false_iff.1 no
    exact onR_encloses M ar fits dispatch smw (out := P) (ih a ha n.1) hP n.2
  | onZ x e ih =>
    rintro out ⟨a, ha, P, hP, rfl⟩ no
    have n := Bool.or_eq_false_iff.1 no
    exact onZ_encloses M ar fits dispatch smw (out := P) (ih a ha n.1) hP n.2

/-- `val` is the product of the exact matrix with the vector. -/
theorem exact_mulVec {m : ℕ} (e : MExp w m) (v : Fin w → ℂ) : exact e *ᵥ v = val e v := by
  have assoc : ∀ {n : ℕ} (c : Fin n → ℂ) (Y : Fin n → Fin w → ℂ),
      ∑ k, (∑ j, c j * Y j k) * v k = ∑ j, c j * ∑ k, Y j k * v k := by
    intro n c Y
    simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  induction e with
  | sel idx =>
    funext i
    simp only [exact, val, Matrix.mulVec, dotProduct, selE, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    cases h : idx i with
    | none => simp
    | some c => simp
  | rows g e ih =>
    funext i
    exact congrFun ih (g i)
  | vcat e e' ih ih' =>
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · have h := congrFun ih i
      simp only [exact, val, Matrix.mulVec, dotProduct, Fin.addCases_left] at h ⊢
      exact h
    · have h := congrFun ih' i
      simp only [exact, val, Matrix.mulVec, dotProduct, Fin.addCases_right] at h ⊢
      exact h
  | add e e' ih ih' =>
    simp only [exact, val, Matrix.add_mulVec, ih, ih']
    rfl
  | sub e e' ih ih' =>
    simp only [exact, val, Matrix.sub_mulVec, ih, ih']
    rfl
  | neg e ih =>
    simp only [exact, val, Matrix.neg_mulVec, ih]
    rfl
  | scale re im e ih =>
    simp only [exact, val, Matrix.smul_mulVec, ih]
    rfl
  | act x e ih =>
    simp only [exact, val, ← Matrix.mulVec_mulVec, ih]
    rfl
  | onR x e ih =>
    funext r
    have h := fun i => congrFun ih i
    simp only [exact, val, Matrix.mulVec, dotProduct, actR] at h ⊢
    rw [assoc]
    exact Finset.sum_congr rfl fun j _ => by rw [h]
  | onZ x e ih =>
    funext r
    have h := fun i => congrFun ih i
    simp only [exact, val, Matrix.mulVec, dotProduct, actZ] at h ⊢
    rw [assoc]
    exact Finset.sum_congr rfl fun j _ => by rw [h]

end MExp

end cells.cell_geometry
end

#print axioms cells.cell_geometry.MExp.run_encloses
#print axioms cells.cell_geometry.MExp.exact_mulVec
