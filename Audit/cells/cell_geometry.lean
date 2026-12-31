import Audit.Common.BallExpr
import Audit.arith.backends
import Audit.arith.balls
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# `cells/cell_geometry.py`: the matrices of a cell

Page: `cell_geometry.md`. Here: `geometry` (one step), `curl_of`, `CellGeometry.on_r`, `CellGeometry.on_z`,
`CellGeometry._tests`. NOT here: `_construct_theta`, `_scalar_forms`, `_energies`, `_own_rows` (they have only the
proofs by hand on the page).

What the statements take from others:
* `BallBackend.mm` and `BallBackend.hm` are the definitions of `arith/backends.lean` with their contracts, which hold
  for all sizes. They take the object `ar` of the program (in Lean: `ar`, `dispatch`, `smw`) and the assumption
  `BackendFits ar` on its tables. `mm_real` below is `mm` with a real left factor, for both types of the right one.
* A run without report is shown only for the short way of the products (`exists_result`).
* `BallBackend.table` and `rational_to_ball` are the real definitions with their proved contracts.
* Arb (`Assumptions.md`, section 5): an Arb matrix is any matrix of balls that contain the exact entries.
* The facts on the bases (`cell_geometry.md`, `IntervalBasis.__init__`) are hypotheses of the theorems.
* `mm.placeholder` and `hm.placeholder` are old stand-ins. Nothing in this file uses them. They stay only for
  `CellGeometryForms.lean` and `CellGeometryFormsScalar.lean`.
-/

open NSOrbit NSOrbit.KitFloat Common arith.backends arith.kernels.balls
open scoped Matrix Polynomial
open Polynomial (C derivative)

namespace cells.cell_geometry

/-! ### Old stand-ins

Not used in this file. `CellGeometryForms.lean` and `CellGeometryFormsScalar.lean` still use them. -/

/-- Old stand-in for `BallBackend.mm` with a real left factor: any product and any mark such that, if the mark is off
and both factors enclose matrices, the product encloses the product of these. -/
def mm.placeholder {k : Kind} {m n p : ℕ} (A : BallMat .real m n) (B : BallMat k n p) :
    Prog (BallMat k m p × Bool) :=
  Prog.any fun out => out.2 = false → ∀ X Y, EnclosesMat A X → EnclosesMat B Y → EnclosesMat out.1 (X * Y)

/-- Old stand-in for `BallBackend.hm`: the same for the conjugate transpose of the left factor times the right one. -/
def hm.placeholder {m n p : ℕ} (A : BallMat .complex m n) (B : BallMat .complex m p) :
    Prog (BallMat .complex n p × Bool) :=
  Prog.any fun out => out.2 = false → ∀ X Y, EnclosesMat A X → EnclosesMat B Y → EnclosesMat out.1 (Xᴴ * Y)

/-! ### The products: `BallBackend.mm` with a real left factor, `BallBackend.hm`

The object `ar` of the program is `ar : Backend` (bits and tables) with its `dispatch` and `smw`. The assumption
`fits : BackendFits ar` of the contracts has this supplier: the object is made at `cells/block_leaves.py:276`,
`cells/block_zero.py:395` and `count/geometry_stage.py:52`, with 100 bits (the default, `arith/backends.py:172`); the
tables of moduli come from `ModuliPlan.__init__` and `device_struct` (by reading: no theorem derives `PlanFits` from
them). -/

/-- `ar.mm` with a real left factor `A`: `BallBackend.mm`, for both types of `B`. -/
noncomputable def mm_real (M : ArithModel) (ar : arith.MatrixCallsLong.Backend) (dispatch : Bool) (smw : ℕ)
    {m n p : ℕ} (A : BallMat .real m n) : {k : Kind} → BallMat k n p → Prog (BallMat k m p × Bool)
  | .real, B => BallBackend.mm M ar dispatch smw (k₁ := .real) (k₂ := .real) A B
  | .complex, B => BallBackend.mm M ar dispatch smw (k₁ := .real) (k₂ := .complex) A B

/-- Mark off: the product encloses the product, for all sizes. -/
theorem mm_real.encloses (M : ArithModel) (ar : arith.MatrixCallsLong.Backend)
    (fits : arith.MatrixCallsLong.BackendFits ar) (dispatch : Bool) (smw : ℕ) {m n p : ℕ}
    {A : BallMat .real m n} {k : Kind} {B : BallMat k n p} {out : BallMat k m p × Bool}
    (returned : out ∈ mm_real M ar dispatch smw A B) (no_report : out.2 = false)
    {X : Matrix (Fin m) (Fin n) ℂ} {Y : Matrix (Fin n) (Fin p) ℂ} (hX : EnclosesMat A X) (hY : EnclosesMat B Y) :
    EnclosesMat out.1 (X * Y) := by
  cases k
  · exact (BallBackend.mm.contract M ar fits dispatch smw A B returned no_report X Y hX hY).1
  · exact (BallBackend.mm.contract M ar fits dispatch smw A B returned no_report X Y hX hY).1

/-- On the short way there is a run without report. More than 2,000,000 columns ask for a short inner length (the
one-pass sum). Nothing is shown here for the long way. -/
theorem mm_real.exists_result (M : ArithModel) (ar : arith.MatrixCallsLong.Backend) (dispatch : Bool) (smw : ℕ)
    {m n p : ℕ} (A : BallMat .real m n) {k : Kind} (B : BallMat k n p)
    (short : arith.MatrixCalls.mm_short .real k dispatch smw m n p) (direct : 2000000 < p → n < 2048 ∧ m < 262144) :
    ∃ P, (P, false) ∈ mm_real M ar dispatch smw A B := by
  cases k
  · obtain ⟨P, hP⟩ := arith.MatrixCalls.exists_mm M dispatch smw
      (BallBackend.product_nt M ar A (fun i j => B j i)) A B short direct
    exact ⟨P, hP⟩
  · obtain ⟨P, hP⟩ := arith.MatrixCalls.exists_mm M dispatch smw
      (BallBackend.product_nt M ar A (fun i j => B j i)) A B short direct
    exact ⟨P, hP⟩

/-- The same for `ar.hm`, with at most 2,000,000 columns. -/
theorem hm_exists (M : ArithModel) (ar : arith.MatrixCallsLong.Backend) (dispatch : Bool) (smw : ℕ) {k₁ k₂ : Kind}
    {m K n : ℕ} (A : BallMat k₁ K m) (B : BallMat k₂ K n) (short : arith.MatrixCalls.hm_short dispatch smw K m n)
    (columns : n ≤ 2000000) : ∃ P, (P, false) ∈ BallBackend.hm M ar dispatch smw A B := by
  obtain ⟨P, hP⟩ := arith.MatrixCalls.exists_hm M dispatch smw
    (BallBackend.product_nt M ar (BallBackend.adjoint A) (fun i j => B j i)) A B short
    (fun h => absurd h (by omega))
  exact ⟨P, hP⟩

/-- A product that is not larger than a short one of `hm` is short. -/
lemma hm_short_mono {dispatch : Bool} {smw K K' m m' n n' : ℕ} (hK : K' ≤ K) (hm : m' ≤ m) (hn : n' ≤ n)
    (h : arith.MatrixCalls.hm_short dispatch smw K m n) : arith.MatrixCalls.hm_short dispatch smw K' m' n' := by
  have mn : m' * n' ≤ m * n := Nat.mul_le_mul hm hn
  have t : K' * m' * n' ≤ K * m * n := Nat.mul_le_mul (Nat.mul_le_mul hK hm) hn
  unfold arith.MatrixCalls.hm_short arith.MatrixCalls.short_by_size at h ⊢
  by_cases d : dispatch = true
  · rw [if_pos d] at h ⊢
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨hK.trans h1, mn.trans h2⟩
    · exact Or.inr ⟨h1, lt_of_le_of_lt hK h2, t.trans h3⟩
  · rw [if_neg d] at h ⊢
    exact hK.trans h

/-! ### Rows that are numbered by pairs -/

lemma sum_fpe {β : Type} [AddCommMonoid β] {a b : ℕ} (f : Fin (a * b) → β) :
    ∑ r, f r = ∑ i : Fin a, ∑ j : Fin b, f (finProdFinEquiv (i, j)) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]

/-! ### `curl_of`, lines 123-126 -/

/-- One difference of balls as `evaluate` computes it: `a + (-b)`. -/
noncomputable def ballSub (M : ArithModel) : {k : Kind} → BallOf k → BallOf k → BallOf k
  | .real, a, b => BallOf.add M (k₁ := .real) (k₂ := .real) a (BallOf.neg (k := .real) b)
  | .complex, a, b => BallOf.add M (k₁ := .complex) (k₂ := .complex) a (BallOf.neg (k := .complex) b)

lemma ballSub_encloses (M : ArithModel) : {k : Kind} → {a b : BallOf k} → {x y : ℂ} → a.Encloses x →
    b.Encloses y → (ballSub M a b).Encloses (x - y)
  | .real, a, b, x, y, ha, hb => by
    rw [sub_eq_add_neg]
    exact BallOf.add_encloses M (k₁ := .real) (k₂ := .real) ha (BallOf.neg_encloses hb)
  | .complex, a, b, x, y, ha, hb => by
    rw [sub_eq_add_neg]
    exact BallOf.add_encloses M (k₁ := .complex) (k₂ := .complex) ha (BallOf.neg_encloses hb)

/-- `curl_of`, lines 123-126, with `settle = evaluate`. Indices are taken modulo 3. -/
noncomputable def curl_of (M : ArithModel) {k : Kind} {m n : ℕ} (A : Fin 3 → Fin 3 → BallMat k m n) :
    Fin 3 → BallMat k m n :=
  fun c i j => ballSub M (A (c + 2) (c + 1) i j) (A (c + 1) (c + 2) i j)

/-- **Contract of `curl_of`.** The three results enclose `M21 - M12`, `M02 - M20`, `M10 - M01`. -/
theorem curl_of.contract (M : ArithModel) {k : Kind} {m n : ℕ} (A : Fin 3 → Fin 3 → BallMat k m n)
    (X : Fin 3 → Fin 3 → Matrix (Fin m) (Fin n) ℂ) (encloses : ∀ a b, EnclosesMat (A a b) (X a b)) :
    EnclosesMat (curl_of M A 0) (X 2 1 - X 1 2) ∧ EnclosesMat (curl_of M A 1) (X 0 2 - X 2 0) ∧
      EnclosesMat (curl_of M A 2) (X 1 0 - X 0 1) := by
  have h : ∀ c, EnclosesMat (curl_of M A c) (X (c + 2) (c + 1) - X (c + 1) (c + 2)) := fun c i j =>
    ballSub_encloses M (encloses _ _ i j) (encloses _ _ i j)
  exact ⟨h 0, h 1, h 2⟩

/-! ### `CellGeometry.on_r`, lines 263-268, and `CellGeometry.on_z`, lines 270-277 -/

section Act

variable {k : Kind} {m n nz jn w : ℕ}

/-- Line 267, inner view: the rows `(j, l)` of `B` read as a matrix with the rows `j`. -/
def splitR (B : BallMat k (n * nz) w) : BallMat k n (nz * w) :=
  fun j c => B (finProdFinEquiv (j, (finProdFinEquiv.symm c).1)) (finProdFinEquiv.symm c).2

/-- Line 268: read back. -/
def joinR (P : BallMat k m (nz * w)) : BallMat k (m * nz) w :=
  fun r c => P (finProdFinEquiv.symm r).1 (finProdFinEquiv ((finProdFinEquiv.symm r).2, c))

/-- `(x ⊗ I) Y`: the row `(i, l)` is `∑ j, x i j * (row (j, l) of Y)`. -/
noncomputable def actR (x : Matrix (Fin m) (Fin n) ℝ) (Y : Matrix (Fin (n * nz)) (Fin w) ℂ) :
    Matrix (Fin (m * nz)) (Fin w) ℂ :=
  fun r c => ∑ j, (x (finProdFinEquiv.symm r).1 j : ℂ) * Y (finProdFinEquiv (j, (finProdFinEquiv.symm r).2)) c

/-- `CellGeometry.on_r`. `X` is the Arb matrix `M` of the program. Returns the product and the mark in the fault
word. -/
noncomputable def CellGeometry.on_r (M : ArithModel) (ar : arith.MatrixCallsLong.Backend) (dispatch : Bool) (smw : ℕ)
    (X : Fin m → Fin n → Arb) (B : BallMat k (n * nz) w) : Prog (BallMat k (m * nz) w × Bool) := do
  let T ← BallBackend.table M X
  let P ← mm_real M ar dispatch smw T (splitR B)
  pure (joinR P.1, P.2)

/-- **Contract of `CellGeometry.on_r`.** Without a report the result encloses `(x ⊗ I) Y`. -/
theorem CellGeometry.on_r.contract (M : ArithModel) (ar : arith.MatrixCallsLong.Backend)
    (fits : arith.MatrixCallsLong.BackendFits ar) (dispatch : Bool) (smw : ℕ) {X : Fin m → Fin n → Arb}
    {x : Matrix (Fin m) (Fin n) ℝ} (contains : ∀ i j, (X i j).Contains (x i j)) {B : BallMat k (n * nz) w}
    {Y : Matrix (Fin (n * nz)) (Fin w) ℂ} (encloses : EnclosesMat B Y)
    {out : BallMat k (m * nz) w × Bool} (returned : out ∈ CellGeometry.on_r M ar dispatch smw X B)
    (no_report : out.2 = false) : EnclosesMat out.1 (actR x Y) := by
  obtain ⟨T, hT, P, hP, rfl⟩ := returned
  have table := (BallBackend.table.contract M contains hT).1
  set xc : Matrix (Fin m) (Fin n) ℂ := fun i j => (x i j : ℂ) with hxc
  set Yt : Matrix (Fin n) (Fin (nz * w)) ℂ := fun j c => Y (finProdFinEquiv (j, (finProdFinEquiv.symm c).1))
    (finProdFinEquiv.symm c).2 with hYt
  have product : EnclosesMat P.1 (xc * Yt) :=
    mm_real.encloses M ar fits dispatch smw hP no_report table (fun _ _ => encloses _ _)
  intro r c
  have h := product (finProdFinEquiv.symm r).1 (finProdFinEquiv ((finProdFinEquiv.symm r).2, c))
  have e : (xc * Yt) (finProdFinEquiv.symm r).1 (finProdFinEquiv ((finProdFinEquiv.symm r).2, c)) =
      actR x Y r c := by
    rw [Matrix.mul_apply]
    unfold actR
    exact Finset.sum_congr rfl fun j _ => by simp only [hxc, hYt, Equiv.symm_apply_apply]
  rw [e] at h
  exact h

/-- A run without report exists on the short way. -/
theorem CellGeometry.on_r.exists_result (M : ArithModel) (ar : arith.MatrixCallsLong.Backend) (dispatch : Bool)
    (smw : ℕ) (X : Fin m → Fin n → Arb) (B : BallMat k (n * nz) w) (table : ∃ T, T ∈ BallBackend.table M X)
    (short : arith.MatrixCalls.mm_short .real k dispatch smw m n (nz * w))
    (direct : 2000000 < nz * w → n < 2048 ∧ m < 262144) :
    ∃ out, out ∈ CellGeometry.on_r M ar dispatch smw X B ∧ out.2 = false := by
  obtain ⟨T, hT⟩ := table
  obtain ⟨P, hP⟩ := mm_real.exists_result M ar dispatch smw T (splitR B) short direct
  exact ⟨(joinR P, false), ⟨T, hT, (P, false), hP, rfl⟩, rfl⟩

/-- The assumptions of `on_r.contract` can hold together. -/
example (M : ArithModel) : ∃ out : BallMat .complex (1 * 1) 1 × Bool,
    EnclosesMat out.1 (actR (0 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin (1 * 1)) (Fin 1) ℂ)) := by
  obtain ⟨ar, -, fits⟩ := arith.MatrixCallsLong.BackendFits.exists_backend true
  let X : Fin 1 → Fin 1 → Arb := fun _ _ => ⟨0, 0, le_rfl⟩
  have contains : ∀ i j, (X i j).Contains ((0 : Matrix (Fin 1) (Fin 1) ℝ) i j) := fun _ _ => by
    change |(0 : ℝ) - 0| ≤ 0
    simp
  have encloses : EnclosesMat (fun _ _ => BallOf.unknown .complex : BallMat .complex (1 * 1) 1) 0 :=
    fun _ _ => BallOf.unknown_encloses .complex (fun h => by cases h)
  have short : arith.MatrixCalls.mm_short .real .complex true 400000000 1 1 (1 * 1) :=
    Or.inl (by simp [arith.MatrixCalls.isC])
  obtain ⟨out, h, h0⟩ := CellGeometry.on_r.exists_result (w := 1) (nz := 1) M ar true 400000000 X
    (fun _ _ => BallOf.unknown .complex)
    (BallBackend.table.exists_result M X (fun _ _ => ⟨rfl, isFloat64_zero⟩)) short (fun h => absurd h (by omega))
  exact ⟨out, CellGeometry.on_r.contract M ar fits true 400000000 contains encloses h h0⟩

/-- Line 275, inner view: `[j, l, c]` with `j` and `l` exchanged, the rows are `l`. -/
def splitZ (B : BallMat k (jn * n) w) : BallMat k n (jn * w) :=
  fun l c => B (finProdFinEquiv ((finProdFinEquiv.symm c).1, l)) (finProdFinEquiv.symm c).2

/-- Line 277: and back. -/
def joinZ (P : BallMat k m (jn * w)) : BallMat k (jn * m) w :=
  fun r c => P (finProdFinEquiv.symm r).2 (finProdFinEquiv ((finProdFinEquiv.symm r).1, c))

/-- `(I ⊗ x) Y`: the row `(j, i)` is `∑ l, x i l * (row (j, l) of Y)`. -/
noncomputable def actZ (x : Matrix (Fin m) (Fin n) ℝ) (Y : Matrix (Fin (jn * n)) (Fin w) ℂ) :
    Matrix (Fin (jn * m)) (Fin w) ℂ :=
  fun r c => ∑ l, (x (finProdFinEquiv.symm r).2 l : ℂ) * Y (finProdFinEquiv ((finProdFinEquiv.symm r).1, l)) c

/-- `CellGeometry.on_z`. -/
noncomputable def CellGeometry.on_z (M : ArithModel) (ar : arith.MatrixCallsLong.Backend) (dispatch : Bool) (smw : ℕ)
    (X : Fin m → Fin n → Arb) (B : BallMat k (jn * n) w) : Prog (BallMat k (jn * m) w × Bool) := do
  let T ← BallBackend.table M X
  let P ← mm_real M ar dispatch smw T (splitZ B)
  pure (joinZ P.1, P.2)

/-- **Contract of `CellGeometry.on_z`.** Without a report the result encloses `(I ⊗ x) Y`. -/
theorem CellGeometry.on_z.contract (M : ArithModel) (ar : arith.MatrixCallsLong.Backend)
    (fits : arith.MatrixCallsLong.BackendFits ar) (dispatch : Bool) (smw : ℕ) {X : Fin m → Fin n → Arb}
    {x : Matrix (Fin m) (Fin n) ℝ} (contains : ∀ i j, (X i j).Contains (x i j)) {B : BallMat k (jn * n) w}
    {Y : Matrix (Fin (jn * n)) (Fin w) ℂ} (encloses : EnclosesMat B Y)
    {out : BallMat k (jn * m) w × Bool} (returned : out ∈ CellGeometry.on_z M ar dispatch smw X B)
    (no_report : out.2 = false) : EnclosesMat out.1 (actZ x Y) := by
  obtain ⟨T, hT, P, hP, rfl⟩ := returned
  have table := (BallBackend.table.contract M contains hT).1
  set xc : Matrix (Fin m) (Fin n) ℂ := fun i j => (x i j : ℂ) with hxc
  set Yt : Matrix (Fin n) (Fin (jn * w)) ℂ := fun l c => Y (finProdFinEquiv ((finProdFinEquiv.symm c).1, l))
    (finProdFinEquiv.symm c).2 with hYt
  have product : EnclosesMat P.1 (xc * Yt) :=
    mm_real.encloses M ar fits dispatch smw hP no_report table (fun _ _ => encloses _ _)
  intro r c
  have h := product (finProdFinEquiv.symm r).2 (finProdFinEquiv ((finProdFinEquiv.symm r).1, c))
  have e : (xc * Yt) (finProdFinEquiv.symm r).2 (finProdFinEquiv ((finProdFinEquiv.symm r).1, c)) =
      actZ x Y r c := by
    rw [Matrix.mul_apply]
    unfold actZ
    exact Finset.sum_congr rfl fun l _ => by simp only [hxc, hYt, Equiv.symm_apply_apply]
  rw [e] at h
  exact h

/-- A run without report exists on the short way. -/
theorem CellGeometry.on_z.exists_result (M : ArithModel) (ar : arith.MatrixCallsLong.Backend) (dispatch : Bool)
    (smw : ℕ) (X : Fin m → Fin n → Arb) (B : BallMat k (jn * n) w) (table : ∃ T, T ∈ BallBackend.table M X)
    (short : arith.MatrixCalls.mm_short .real k dispatch smw m n (jn * w))
    (direct : 2000000 < jn * w → n < 2048 ∧ m < 262144) :
    ∃ out, out ∈ CellGeometry.on_z M ar dispatch smw X B ∧ out.2 = false := by
  obtain ⟨T, hT⟩ := table
  obtain ⟨P, hP⟩ := mm_real.exists_result M ar dispatch smw T (splitZ B) short direct
  exact ⟨(joinZ P, false), ⟨T, hT, (P, false), hP, rfl⟩, rfl⟩

/-- The assumptions of `on_z.contract` can hold together. -/
example (M : ArithModel) : ∃ out : BallMat .complex (1 * 1) 1 × Bool,
    EnclosesMat out.1 (actZ (0 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin (1 * 1)) (Fin 1) ℂ)) := by
  obtain ⟨ar, -, fits⟩ := arith.MatrixCallsLong.BackendFits.exists_backend true
  let X : Fin 1 → Fin 1 → Arb := fun _ _ => ⟨0, 0, le_rfl⟩
  have contains : ∀ i j, (X i j).Contains ((0 : Matrix (Fin 1) (Fin 1) ℝ) i j) := fun _ _ => by
    change |(0 : ℝ) - 0| ≤ 0
    simp
  have encloses : EnclosesMat (fun _ _ => BallOf.unknown .complex : BallMat .complex (1 * 1) 1) 0 :=
    fun _ _ => BallOf.unknown_encloses .complex (fun h => by cases h)
  have short : arith.MatrixCalls.mm_short .real .complex true 400000000 1 1 (1 * 1) :=
    Or.inl (by simp [arith.MatrixCalls.isC])
  obtain ⟨out, h, h0⟩ := CellGeometry.on_z.exists_result (w := 1) (jn := 1) M ar true 400000000 X
    (fun _ _ => BallOf.unknown .complex)
    (BallBackend.table.exists_result M X (fun _ _ => ⟨rfl, isFloat64_zero⟩)) short (fun h => absurd h (by omega))
  exact ⟨out, CellGeometry.on_z.contract M ar fits true 400000000 contains encloses h h0⟩

end Act

/-! ### `geometry`, one step: the Gram matrices, lines 223-243 -/

section Gram

variable {nb n n' ny w : ℕ}

/-- `r_first`, lines 225-227: the rows `(b, j, l)` in the order `(j, b, l)`. -/
def rFirst {k : Kind} (X : BallMat k (nb * (n * n)) w) : BallMat k (n * (nb * n)) w :=
  fun r c => X (finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm r).2).1,
    finProdFinEquiv ((finProdFinEquiv.symm r).1, (finProdFinEquiv.symm (finProdFinEquiv.symm r).2).2))) c

/-- `r_back`, lines 229-231: and back. -/
def rBack {k : Kind} (Y : BallMat k (n * (nb * n)) w) : BallMat k (nb * (n * n)) w :=
  fun r c => Y (finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm r).2).1,
    finProdFinEquiv ((finProdFinEquiv.symm r).1, (finProdFinEquiv.symm (finProdFinEquiv.symm r).2).2))) c

/-- `(I ⊗ x ⊗ I) Y` on rows `(b, j, l)`: the matrix `x` acts on `j`. -/
noncomputable def midR (x : Matrix (Fin n) (Fin n) ℝ) (Y : Matrix (Fin (nb * (n * n))) (Fin w) ℂ) :
    Matrix (Fin (nb * (n * n))) (Fin w) ℂ :=
  fun r c => ∑ i, (x (finProdFinEquiv.symm (finProdFinEquiv.symm r).2).1 i : ℂ) *
    Y (finProdFinEquiv ((finProdFinEquiv.symm r).1,
      finProdFinEquiv (i, (finProdFinEquiv.symm (finProdFinEquiv.symm r).2).2))) c

/-- `y_part`, line 236: the first `ny` columns. -/
def yPart {k : Kind} {m : ℕ} (h : ny ≤ w) (X : BallMat k m w) : BallMat k m ny := fun i j => X i (Fin.castLE h j)

/-- One weighted Gram matrix, lines 223-233 and 238: `X* (I ⊗ rho ⊗ I) X`. -/
noncomputable def gram (M : ArithModel) (ar : arith.MatrixCallsLong.Backend) (dispatch : Bool) (smw : ℕ)
    (rho : Fin n → Fin n → Arb) (X : BallMat .complex (nb * (n * n)) w) : Prog (BallMat .complex w w × Bool) := do
  let P ← CellGeometry.on_r M ar dispatch smw rho (rFirst X)
  let G ← BallBackend.hm M ar dispatch smw (k₁ := .complex) (k₂ := .complex) X (rBack P.1)
  pure (G.1, P.2 || G.2)

/-- The six matrices of lines 238-243. -/
structure Grams (w ny : ℕ) where
  gram_S : BallMat .complex w w
  gram_Om : BallMat .complex w w
  gram_V : BallMat .complex w w
  yy_S : BallMat .complex ny ny
  yy_V : BallMat .complex ny ny
  yy_Om : BallMat .complex ny ny

/-- `geometry`, the step of `_new_geometry`, lines 223-243. `n = Q + 1`, `n' = Q`, `rho` and `rho'` are the corners of
these sizes of the matrix of `r`. The second component is the mark in the fault word. -/
noncomputable def geometry (M : ArithModel) (ar : arith.MatrixCallsLong.Backend) (dispatch : Bool) (smw : ℕ)
    (rho : Fin n → Fin n → Arb) (rho' : Fin n' → Fin n' → Arb) (h : ny ≤ w) (S : BallMat .complex (9 * (n * n)) w)
    (Om : BallMat .complex (3 * (n * n)) w) (V : BallMat .complex (3 * (n' * n')) w) :
    Prog (Grams w ny × Bool) := do
  let a ← gram M ar dispatch smw rho S
  let b ← gram M ar dispatch smw rho Om
  let c ← gram M ar dispatch smw rho' V
  let d ← BallBackend.hm M ar dispatch smw (k₁ := .complex) (k₂ := .complex) (yPart h S) (yPart h S)
  let e ← BallBackend.hm M ar dispatch smw (k₁ := .complex) (k₂ := .complex) (yPart h V) (yPart h V)
  let f ← BallBackend.hm M ar dispatch smw (k₁ := .complex) (k₂ := .complex) (yPart h Om) (yPart h Om)
  pure (⟨a.1, b.1, c.1, d.1, e.1, f.1⟩, a.2 || b.2 || c.2 || d.2 || e.2 || f.2)

lemma gram_encloses (M : ArithModel) (ar : arith.MatrixCallsLong.Backend)
    (fits : arith.MatrixCallsLong.BackendFits ar) (dispatch : Bool) (smw : ℕ)
    {rho : Fin n → Fin n → Arb} {x : Matrix (Fin n) (Fin n) ℝ}
    (contains : ∀ i j, (rho i j).Contains (x i j)) {X : BallMat .complex (nb * (n * n)) w}
    {Y : Matrix (Fin (nb * (n * n))) (Fin w) ℂ} (encloses : EnclosesMat X Y) {out : BallMat .complex w w × Bool}
    (returned : out ∈ gram M ar dispatch smw rho X) (no_report : out.2 = false) :
    EnclosesMat out.1 (Yᴴ * midR x Y) := by
  obtain ⟨P, hP, G, hG, rfl⟩ := returned
  obtain ⟨n1, n2⟩ := Bool.or_eq_false_iff.1 no_report
  have first : EnclosesMat (rFirst X) (fun r c => Y (finProdFinEquiv
      ((finProdFinEquiv.symm (finProdFinEquiv.symm r).2).1, finProdFinEquiv ((finProdFinEquiv.symm r).1,
        (finProdFinEquiv.symm (finProdFinEquiv.symm r).2).2))) c) := fun _ _ => encloses _ _
  have weighted := CellGeometry.on_r.contract M ar fits dispatch smw contains first hP n1
  refine (BallBackend.hm.contract M ar fits dispatch smw X (rBack P.1) hG n2 Y (midR x Y) encloses fun r c => ?_).1
  have h := weighted (finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm r).2).1,
    finProdFinEquiv ((finProdFinEquiv.symm r).1, (finProdFinEquiv.symm (finProdFinEquiv.symm r).2).2))) c
  simp only [actR, Equiv.symm_apply_apply] at h
  exact h

/-- One Gram matrix has a run without report if both products are short: `n ≤ 160` for `on_r`. -/
lemma gram_exists (M : ArithModel) (ar : arith.MatrixCallsLong.Backend) (dispatch : Bool) (smw : ℕ)
    (rho : Fin n → Fin n → Arb) (table : ∃ T, T ∈ BallBackend.table M rho) (X : BallMat .complex (nb * (n * n)) w)
    (small : n ≤ 160) (short : arith.MatrixCalls.hm_short dispatch smw (nb * (n * n)) w w) (columns : w ≤ 2000000) :
    ∃ out, out ∈ gram M ar dispatch smw rho X ∧ out.2 = false := by
  obtain ⟨P, hP, p0⟩ := CellGeometry.on_r.exists_result M ar dispatch smw rho (rFirst X) table
    (Or.inl (by simpa [arith.MatrixCalls.isC] using small)) (fun _ => ⟨by omega, by omega⟩)
  obtain ⟨G, hG⟩ := hm_exists M ar dispatch smw X (rBack P.1) short columns
  exact ⟨(G, P.2 || false), ⟨P, hP, (G, false), hG, rfl⟩, by simp [p0]⟩

/-- **A run of the step of `geometry` without report exists if all its products are short.** It is enough that the
largest one, `gram_S`, is short, and that there are at most 2,000,000 columns. Nothing is shown for larger sizes; the
contract below holds for them too. -/
theorem geometry.exists_result (M : ArithModel) (ar : arith.MatrixCallsLong.Backend) (dispatch : Bool) (smw : ℕ)
    (rho : Fin n → Fin n → Arb) (rho' : Fin n' → Fin n' → Arb)
    (table : ∃ T, T ∈ BallBackend.table M rho) (table' : ∃ T, T ∈ BallBackend.table M rho')
    (h : ny ≤ w) (degrees : n' ≤ n) (S : BallMat .complex (9 * (n * n)) w) (Om : BallMat .complex (3 * (n * n)) w)
    (V : BallMat .complex (3 * (n' * n')) w) (short : arith.MatrixCalls.hm_short dispatch smw (9 * (n * n)) w w)
    (columns : w ≤ 2000000) : ∃ out, out ∈ geometry M ar dispatch smw rho rho' h S Om V ∧ out.2 = false := by
  have small : n ≤ 160 := by
    have s := short
    unfold arith.MatrixCalls.hm_short arith.MatrixCalls.short_by_size at s
    have bound : 9 * (n * n) < 2048 := by
      by_cases d : dispatch = true
      · rw [if_pos d] at s
        rcases s with s | s
        · have := s.1; omega
        · exact s.2.1
      · rw [if_neg d] at s
        omega
    by_contra c
    have : 161 * 161 ≤ n * n := Nat.mul_le_mul (by omega) (by omega)
    omega
  have le3 : 3 * (n * n) ≤ 9 * (n * n) := Nat.mul_le_mul_right _ (by omega)
  have le3' : 3 * (n' * n') ≤ 9 * (n * n) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul degrees degrees)
  obtain ⟨a, ha, a0⟩ := gram_exists M ar dispatch smw rho table S small short columns
  obtain ⟨b, hb, b0⟩ := gram_exists M ar dispatch smw rho table Om small (hm_short_mono le3 le_rfl le_rfl short)
    columns
  obtain ⟨c, hc, c0⟩ := gram_exists M ar dispatch smw rho' table' V (degrees.trans small)
    (hm_short_mono le3' le_rfl le_rfl short) columns
  obtain ⟨d, hd⟩ := hm_exists M ar dispatch smw (yPart h S) (yPart h S) (hm_short_mono le_rfl h h short)
    (h.trans columns)
  obtain ⟨e, he⟩ := hm_exists M ar dispatch smw (yPart h V) (yPart h V) (hm_short_mono le3' h h short)
    (h.trans columns)
  obtain ⟨f, hf⟩ := hm_exists M ar dispatch smw (yPart h Om) (yPart h Om) (hm_short_mono le3 h h short)
    (h.trans columns)
  exact ⟨(⟨a.1, b.1, c.1, d, e, f⟩, a.2 || b.2 || c.2 || false || false || false),
    ⟨a, ha, b, hb, c, hc, (d, false), hd, (e, false), he, (f, false), hf, rfl⟩, by simp [a0, b0, c0]⟩

/-! #### What the Gram matrices are -/

/-- The Gram identity for an orthonormal family. -/
lemma parseval (c : Fin n → ℝ → ℝ) (s t : ℝ) (cont : ∀ l, Continuous (c l))
    (orth : ∀ l m, ∫ z in s..t, c l z * c m z = if l = m then 1 else 0) (a : Fin n → ℂ) :
    ∫ z in s..t, ‖∑ l, a l * (c l z : ℂ)‖ ^ 2 = ∑ l, ‖a l‖ ^ 2 := by
  have square : ∀ z, ((‖∑ l, a l * (c l z : ℂ)‖ ^ 2 : ℝ) : ℂ) =
      ∑ l, ∑ m, (starRingEnd ℂ (a l) * a m) * ((c l z * c m z : ℝ) : ℂ) := by
    intro z
    push_cast
    rw [← Complex.conj_mul', map_sum, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by
      rw [map_mul, Complex.conj_ofReal]; ring
  have int : ∀ l m, IntervalIntegrable (fun z => (starRingEnd ℂ (a l) * a m) * ((c l z * c m z : ℝ) : ℂ))
      MeasureTheory.volume s t := fun l m => by
    have := cont l
    have := cont m
    exact (by fun_prop : Continuous _).intervalIntegrable _ _
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [square]
  rw [intervalIntegral.integral_finsetSum fun l _ => by
    have := IntervalIntegrable.sum Finset.univ fun m _ => int l m
    simpa only [Finset.sum_fn] using this]
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [intervalIntegral.integral_finsetSum fun m _ => int l m]
  simp_rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, orth]
  rw [Finset.sum_eq_single l]
  · rw [if_pos rfl, Complex.ofReal_one, mul_one, Complex.conj_mul', Complex.ofReal_pow]
  · intro m _ hm
    rw [if_neg (Ne.symm hm), Complex.ofReal_zero, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

lemma weighted_square (b : Fin n → ℝ → ℝ) (s t : ℝ) (cont : ∀ l, Continuous (b l))
    (x : Matrix (Fin n) (Fin n) ℝ) (entry : ∀ i j, x i j = ∫ r in s..t, r * b i r * b j r) (a : Fin n → ℂ) :
    ((∫ r in s..t, r * ‖∑ j, a j * (b j r : ℂ)‖ ^ 2 : ℝ) : ℂ) =
      ∑ j, ∑ i, starRingEnd ℂ (a j) * ((x j i : ℂ) * a i) := by
  have square : ∀ r, ((r * ‖∑ j, a j * (b j r : ℂ)‖ ^ 2 : ℝ) : ℂ) =
      ∑ j, ∑ i, (starRingEnd ℂ (a j) * a i) * ((r * b j r * b i r : ℝ) : ℂ) := by
    intro r
    push_cast
    rw [← Complex.conj_mul', map_sum, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, Complex.conj_ofReal]; ring
  have int : ∀ j i, IntervalIntegrable (fun r => (starRingEnd ℂ (a j) * a i) * ((r * b j r * b i r : ℝ) : ℂ))
      MeasureTheory.volume s t := fun j i => by
    have := cont j
    have := cont i
    exact (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [square]
  rw [intervalIntegral.integral_finsetSum fun j _ => by
    have := IntervalIntegrable.sum Finset.univ fun i _ => int j i
    simpa only [Finset.sum_fn] using this]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_finsetSum fun i _ => int j i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, ← entry]
  ring

/-- `v* (Y* (I ⊗ x ⊗ I) Y) v` is the sum over the blocks `b` of the integrals of `r |∑ (Y v) b_j c_l|^2`. -/
lemma gram_identity (Y : Matrix (Fin (nb * (n * n))) (Fin w) ℂ) (x : Matrix (Fin n) (Fin n) ℝ)
    (b c : Fin n → ℝ → ℝ) (r1 r2 z1 z2 : ℝ) (cont_b : ∀ l, Continuous (b l)) (cont_c : ∀ l, Continuous (c l))
    (orth : ∀ l m, ∫ z in z1..z2, c l z * c m z = if l = m then 1 else 0)
    (entry : ∀ i j, x i j = ∫ r in r1..r2, r * b i r * b j r) (v : Fin w → ℂ) :
    star v ⬝ᵥ ((Yᴴ * midR x Y) *ᵥ v) =
      ((∑ bb : Fin nb, ∫ r in r1..r2, ∫ z in z1..z2,
        r * ‖∑ j, ∑ l, (Y *ᵥ v) (finProdFinEquiv (bb, finProdFinEquiv (j, l))) * ((b j r * c l z : ℝ) : ℂ)‖ ^ 2 : ℝ)
        : ℂ) := by
  set u := Y *ᵥ v with hu
  have left : star v ⬝ᵥ ((Yᴴ * midR x Y) *ᵥ v) = star u ⬝ᵥ (midR x Y *ᵥ v) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, ← hu]
  have weighted : ∀ bb j l, (midR x Y *ᵥ v) (finProdFinEquiv (bb, finProdFinEquiv (j, l))) =
      ∑ i, (x j i : ℂ) * u (finProdFinEquiv (bb, finProdFinEquiv (i, l))) := by
    intro bb j l
    simp only [hu, Matrix.mulVec, dotProduct, midR, Equiv.symm_apply_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => by ring
  rw [left, Complex.ofReal_sum]
  unfold dotProduct
  rw [sum_fpe]
  refine Finset.sum_congr rfl fun bb _ => ?_
  have inner : ∀ r, (∫ z in z1..z2, r * ‖∑ j, ∑ l, u (finProdFinEquiv (bb, finProdFinEquiv (j, l))) *
        ((b j r * c l z : ℝ) : ℂ)‖ ^ 2) =
      ∑ l, r * ‖∑ j, u (finProdFinEquiv (bb, finProdFinEquiv (j, l))) * (b j r : ℂ)‖ ^ 2 := by
    intro r
    have swap : ∀ z, ∑ j, ∑ l, u (finProdFinEquiv (bb, finProdFinEquiv (j, l))) * ((b j r * c l z : ℝ) : ℂ) =
        ∑ l, (∑ j, u (finProdFinEquiv (bb, finProdFinEquiv (j, l))) * (b j r : ℂ)) * (c l z : ℂ) := by
      intro z
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by push_cast; ring
    simp_rw [swap]
    rw [intervalIntegral.integral_const_mul, parseval c z1 z2 cont_c orth, Finset.mul_sum]
  simp_rw [inner]
  have int : ∀ l, IntervalIntegrable
      (fun r => r * ‖∑ j, u (finProdFinEquiv (bb, finProdFinEquiv (j, l))) * (b j r : ℂ)‖ ^ 2)
      MeasureTheory.volume r1 r2 := fun l => by
    exact (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum fun l _ => int l, Complex.ofReal_sum, sum_fpe, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [weighted_square b r1 r2 cont_b x entry]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.star_apply, weighted, Finset.mul_sum]
  rfl

/-- The `y` part: `y* (Y_y* Y_y) y` is the sum of the squares of the coefficients of `w = (y, 0, 0)`. -/
lemma yy_identity {m : ℕ} (h : ny ≤ w) (Y : Matrix (Fin m) (Fin w) ℂ) (v : Fin w → ℂ)
    (only_y : ∀ i : Fin w, ny ≤ i.val → v i = 0) :
    star (v ∘ Fin.castLE h) ⬝ᵥ (((Y.submatrix id (Fin.castLE h))ᴴ * Y.submatrix id (Fin.castLE h)) *ᵥ
      (v ∘ Fin.castLE h)) = ((∑ i, ‖(Y *ᵥ v) i‖ ^ 2 : ℝ) : ℂ) := by
  have part : Y.submatrix id (Fin.castLE h) *ᵥ (v ∘ Fin.castLE h) = Y *ᵥ v := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Function.comp_apply]
    refine Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h) _ _ (fun j hj => ?_) fun _ => rfl
    have : ny ≤ j.val := by
      by_contra c
      exact hj ⟨⟨j.val, not_le.1 c⟩, rfl⟩
    rw [only_y j this, mul_zero]
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, part, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Pi.star_apply, Complex.ofReal_pow]; exact Complex.conj_mul' _

/-- **Contract of the step of `geometry`** (`cell_geometry.md`, `geometry`, Concludes 4). `b j` and `c l` are the
bases, here any continuous functions with `c` orthonormal; `x` and `x'` are the matrices of `∫ r b_i b_j` (the corner
of `R`, or the unit matrix on an axis cell), of the sizes `Q + 1` and `Q`. `S`, `Om`, `V` enclose the three maps.
For all sizes of the products. `fits`: see "The products" above.
Without a report: the three Gram matrices enclose `Y* (I ⊗ x ⊗ I) Y`, whose forms are the weighted integrals of the
polynomials with the coefficients `Y v`; the three `yy` matrices enclose `Y_y* Y_y`, whose forms are the sums of the
squares of the coefficients; all six exact matrices are Hermitian. -/
theorem geometry.contract (M : ArithModel) (ar : arith.MatrixCallsLong.Backend)
    (fits : arith.MatrixCallsLong.BackendFits ar) (dispatch : Bool) (smw : ℕ) (r1 r2 z1 z2 : ℝ) (b c : ℕ → ℝ → ℝ)
    (cont_b : ∀ j, Continuous (b j)) (cont_c : ∀ l, Continuous (c l))
    (orth : ∀ l m, l < n → m < n → ∫ z in z1..z2, c l z * c m z = if l = m then 1 else 0)
    (degrees : n' ≤ n)
    {rho : Fin n → Fin n → Arb} {rho' : Fin n' → Fin n' → Arb}
    {x : Matrix (Fin n) (Fin n) ℝ} {x' : Matrix (Fin n') (Fin n') ℝ}
    (entry : ∀ i j, x i j = ∫ r in r1..r2, r * b i r * b j r)
    (entry' : ∀ i j, x' i j = ∫ r in r1..r2, r * b i r * b j r)
    (contains : ∀ i j, (rho i j).Contains (x i j)) (contains' : ∀ i j, (rho' i j).Contains (x' i j))
    (h : ny ≤ w) {S : BallMat .complex (9 * (n * n)) w} {Om : BallMat .complex (3 * (n * n)) w}
    {V : BallMat .complex (3 * (n' * n')) w} {Sx : Matrix (Fin (9 * (n * n))) (Fin w) ℂ}
    {Ox : Matrix (Fin (3 * (n * n))) (Fin w) ℂ} {Vx : Matrix (Fin (3 * (n' * n'))) (Fin w) ℂ}
    (hS : EnclosesMat S Sx) (hOm : EnclosesMat Om Ox) (hV : EnclosesMat V Vx)
    {out : Grams w ny × Bool} (returned : out ∈ geometry M ar dispatch smw rho rho' h S Om V)
    (no_report : out.2 = false) :
    (EnclosesMat out.1.gram_S (Sxᴴ * midR x Sx) ∧ EnclosesMat out.1.gram_Om (Oxᴴ * midR x Ox) ∧
      EnclosesMat out.1.gram_V (Vxᴴ * midR x' Vx)) ∧
    (EnclosesMat out.1.yy_S ((Sx.submatrix id (Fin.castLE h))ᴴ * Sx.submatrix id (Fin.castLE h)) ∧
      EnclosesMat out.1.yy_V ((Vx.submatrix id (Fin.castLE h))ᴴ * Vx.submatrix id (Fin.castLE h)) ∧
      EnclosesMat out.1.yy_Om ((Ox.submatrix id (Fin.castLE h))ᴴ * Ox.submatrix id (Fin.castLE h))) ∧
    (∀ v : Fin w → ℂ,
      star v ⬝ᵥ ((Sxᴴ * midR x Sx) *ᵥ v) = ((∑ bb : Fin 9, ∫ r in r1..r2, ∫ z in z1..z2,
        r * ‖∑ j : Fin n, ∑ l : Fin n, (Sx *ᵥ v) (finProdFinEquiv (bb, finProdFinEquiv (j, l))) *
          ((b j r * c l z : ℝ) : ℂ)‖ ^ 2 : ℝ) : ℂ) ∧
      star v ⬝ᵥ ((Oxᴴ * midR x Ox) *ᵥ v) = ((∑ bb : Fin 3, ∫ r in r1..r2, ∫ z in z1..z2,
        r * ‖∑ j : Fin n, ∑ l : Fin n, (Ox *ᵥ v) (finProdFinEquiv (bb, finProdFinEquiv (j, l))) *
          ((b j r * c l z : ℝ) : ℂ)‖ ^ 2 : ℝ) : ℂ) ∧
      star v ⬝ᵥ ((Vxᴴ * midR x' Vx) *ᵥ v) = ((∑ bb : Fin 3, ∫ r in r1..r2, ∫ z in z1..z2,
        r * ‖∑ j : Fin n', ∑ l : Fin n', (Vx *ᵥ v) (finProdFinEquiv (bb, finProdFinEquiv (j, l))) *
          ((b j r * c l z : ℝ) : ℂ)‖ ^ 2 : ℝ) : ℂ)) ∧
    (∀ v : Fin w → ℂ, (∀ i : Fin w, ny ≤ i.val → v i = 0) →
      star (v ∘ Fin.castLE h) ⬝ᵥ (((Sx.submatrix id (Fin.castLE h))ᴴ * Sx.submatrix id (Fin.castLE h)) *ᵥ
        (v ∘ Fin.castLE h)) = ((∑ i, ‖(Sx *ᵥ v) i‖ ^ 2 : ℝ) : ℂ) ∧
      star (v ∘ Fin.castLE h) ⬝ᵥ (((Vx.submatrix id (Fin.castLE h))ᴴ * Vx.submatrix id (Fin.castLE h)) *ᵥ
        (v ∘ Fin.castLE h)) = ((∑ i, ‖(Vx *ᵥ v) i‖ ^ 2 : ℝ) : ℂ) ∧
      star (v ∘ Fin.castLE h) ⬝ᵥ (((Ox.submatrix id (Fin.castLE h))ᴴ * Ox.submatrix id (Fin.castLE h)) *ᵥ
        (v ∘ Fin.castLE h)) = ((∑ i, ‖(Ox *ᵥ v) i‖ ^ 2 : ℝ) : ℂ)) ∧
    ((Sxᴴ * midR x Sx).IsHermitian ∧ (Oxᴴ * midR x Ox).IsHermitian ∧ (Vxᴴ * midR x' Vx).IsHermitian ∧
      ((Sx.submatrix id (Fin.castLE h))ᴴ * Sx.submatrix id (Fin.castLE h)).IsHermitian ∧
      ((Vx.submatrix id (Fin.castLE h))ᴴ * Vx.submatrix id (Fin.castLE h)).IsHermitian ∧
      ((Ox.submatrix id (Fin.castLE h))ᴴ * Ox.submatrix id (Fin.castLE h)).IsHermitian) := by
  obtain ⟨a, ha, b', hb, c', hc, d, hd, e, he, f, hf, rfl⟩ := returned
  simp only [Bool.or_eq_false_iff] at no_report
  obtain ⟨⟨⟨⟨⟨na, nb'⟩, nc⟩, nd⟩, ne⟩, nf⟩ := no_report
  -- the matrix of `r` is symmetric
  have sym : ∀ {p : ℕ} (y : Matrix (Fin p) (Fin p) ℝ), (∀ i j, y i j = ∫ r in r1..r2, r * b i r * b j r) →
      ∀ i j, y i j = y j i := by
    intro p y hy i j
    rw [hy, hy]
    exact intervalIntegral.integral_congr fun r _ => by ring
  have herm : ∀ {bl p : ℕ} (y : Matrix (Fin p) (Fin p) ℝ) (Y : Matrix (Fin (bl * (p * p))) (Fin w) ℂ),
      (∀ i j, y i j = y j i) → (Yᴴ * midR y Y).IsHermitian := by
    intro bl p y Y hy
    have flat : ∀ s t, (Yᴴ * midR y Y) s t = ∑ bb : Fin bl, ∑ l : Fin p, ∑ j : Fin p, ∑ i : Fin p,
        star (Y (finProdFinEquiv (bb, finProdFinEquiv (j, l))) s) *
          ((y j i : ℂ) * Y (finProdFinEquiv (bb, finProdFinEquiv (i, l))) t) := by
      intro s t
      rw [Matrix.mul_apply, sum_fpe]
      refine Finset.sum_congr rfl fun bb _ => ?_
      rw [sum_fpe, Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [Matrix.conjTranspose_apply, midR, Equiv.symm_apply_apply, Finset.mul_sum]
    refine Matrix.IsHermitian.ext fun s t => ?_
    rw [flat, flat, star_sum]
    refine Finset.sum_congr rfl fun bb _ => ?_
    rw [star_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp_rw [star_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [star_mul', star_mul', star_star, hy i j, Complex.star_def, Complex.conj_ofReal]
    ring
  refine ⟨⟨gram_encloses M ar fits dispatch smw contains hS ha na,
      gram_encloses M ar fits dispatch smw contains hOm hb nb',
      gram_encloses M ar fits dispatch smw contains' hV hc nc⟩, ⟨?_, ?_, ?_⟩, fun v => ⟨?_, ?_, ?_⟩,
    fun v hv => ⟨yy_identity h Sx v hv, yy_identity h Vx v hv, yy_identity h Ox v hv⟩,
    herm x Sx (sym x entry), herm x Ox (sym x entry), herm x' Vx (sym x' entry'),
    Matrix.isHermitian_conjTranspose_mul_self _, Matrix.isHermitian_conjTranspose_mul_self _,
    Matrix.isHermitian_conjTranspose_mul_self _⟩
  · exact (BallBackend.hm.contract M ar fits dispatch smw _ _ hd nd (Sx.submatrix id (Fin.castLE h))
      (Sx.submatrix id (Fin.castLE h)) (fun _ _ => hS _ _) (fun _ _ => hS _ _)).1
  · exact (BallBackend.hm.contract M ar fits dispatch smw _ _ he ne (Vx.submatrix id (Fin.castLE h))
      (Vx.submatrix id (Fin.castLE h)) (fun _ _ => hV _ _) (fun _ _ => hV _ _)).1
  · exact (BallBackend.hm.contract M ar fits dispatch smw _ _ hf nf (Ox.submatrix id (Fin.castLE h))
      (Ox.submatrix id (Fin.castLE h)) (fun _ _ => hOm _ _) (fun _ _ => hOm _ _)).1
  · exact gram_identity Sx x (fun j => b j) (fun l => c l) r1 r2 z1 z2 (fun _ => cont_b _) (fun _ => cont_c _)
      (fun l m => by rw [orth l m l.isLt m.isLt]; exact if_congr Fin.val_inj rfl rfl) entry v
  · exact gram_identity Ox x (fun j => b j) (fun l => c l) r1 r2 z1 z2 (fun _ => cont_b _) (fun _ => cont_c _)
      (fun l m => by rw [orth l m l.isLt m.isLt]; exact if_congr Fin.val_inj rfl rfl) entry v
  · exact gram_identity Vx x' (fun j => b j) (fun l => c l) r1 r2 z1 z2 (fun _ => cont_b _) (fun _ => cont_c _)
      (fun l m => by
        rw [orth l m (l.isLt.trans_le degrees) (m.isLt.trans_le degrees)]
        exact if_congr Fin.val_inj rfl rfl) entry' v

/-- The assumptions of `geometry.contract` can hold together: the cell `[0, 2] × [0, 1]`, one basis function
`1` in each direction, so the matrix of `r` is the number 2. -/
example (M : ArithModel) : ∃ out : Grams 1 1 × Bool,
    EnclosesMat out.1.gram_S ((0 : Matrix (Fin (9 * (1 * 1))) (Fin 1) ℂ)ᴴ *
      midR (fun _ _ : Fin 1 => (2 : ℝ)) 0) := by
  obtain ⟨ar, -, fits⟩ := arith.MatrixCallsLong.BackendFits.exists_backend true
  let rho : Fin 1 → Fin 1 → Arb := fun _ _ => ⟨2, 0, le_rfl⟩
  have two : IsFloat64 (2 : ℝ) := by exact_mod_cast isFloat64_natCast (n := 2) (by norm_num)
  have table : ∃ T, T ∈ BallBackend.table M rho := BallBackend.table.exists_result M rho (fun _ _ => ⟨rfl, two⟩)
  have contains : ∀ i j : Fin 1, (rho i j).Contains 2 := fun _ _ => by
    change |(2 : ℝ) - 2| ≤ 0
    simp
  have entry : ∀ i j : Fin 1, (2 : ℝ) = ∫ r in (0 : ℝ)..2, r * (fun _ : ℕ => fun _ : ℝ => (1 : ℝ)) i r *
      (fun _ : ℕ => fun _ : ℝ => (1 : ℝ)) j r := fun _ _ => by
    simp only [mul_one, integral_id]
    norm_num
  have orth : ∀ l m : ℕ, l < 1 → m < 1 → ∫ z in (0 : ℝ)..1, (fun _ : ℕ => fun _ : ℝ => (1 : ℝ)) l z *
      (fun _ : ℕ => fun _ : ℝ => (1 : ℝ)) m z = if l = m then 1 else 0 := fun l m hl hm => by
    rw [if_pos (by omega)]
    simp
  have enc : ∀ p, EnclosesMat (fun _ _ => BallOf.unknown .complex : BallMat .complex p 1) 0 := fun _ _ _ =>
    BallOf.unknown_encloses .complex (fun h => by cases h)
  have short : arith.MatrixCalls.hm_short true 400000000 (9 * (1 * 1)) 1 1 := Or.inl (by omega)
  obtain ⟨out, h, h0⟩ := geometry.exists_result (w := 1) (ny := 1) M ar true 400000000 rho rho table table le_rfl le_rfl
    (fun _ _ => BallOf.unknown .complex) (fun _ _ => BallOf.unknown .complex) (fun _ _ => BallOf.unknown .complex)
    short (by omega)
  exact ⟨out, (geometry.contract M ar fits true 400000000 0 2 0 1 (fun _ _ => 1) (fun _ _ => 1)
    (fun _ => continuous_const) (fun _ => continuous_const) orth le_rfl entry entry contains contains le_rfl (enc _)
    (enc _) (enc _) h h0).1.1⟩

end Gram

/-! ### `CellGeometry._tests`, lines 699-738 -/

section Tests

variable {N : ℕ}

/-- The facts on a basis that the test fields use (`cell_geometry.md`, `IntervalBasis.__init__`): `b j` has degree `j`,
`D` is the matrix of the derivative and `R` that of the multiplication by the variable, both with their zeros. -/
structure IsBasis (b : ℕ → ℝ[X]) (R D : Matrix (Fin N) (Fin N) ℝ) : Prop where
  degree : ∀ j < N, (b j).degree = j
  deriv : ∀ j : Fin N, derivative (b j) = ∑ i : Fin N, C (D i j) * b i
  mul : ∀ j : Fin N, j.val + 1 < N → Polynomial.X * b j = ∑ i : Fin N, C (R i j) * b i
  D_zero : ∀ i j : Fin N, j ≤ i → D i j = 0
  R_zero : ∀ i j : Fin N, j.val + 1 < i.val → R i j = 0

/-- The entry `(i, j)`, 0 outside. -/
def ent (A : Matrix (Fin N) (Fin N) ℝ) (i j : ℕ) : ℝ := if h : i < N ∧ j < N then A ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

/-- The function `block` without offsets: the corner of size `m` by `n`. -/
def corner (A : Matrix (Fin N) (Fin N) ℝ) (m n : ℕ) : Matrix (Fin m) (Fin n) ℝ := fun i j => ent A i j

/-- That corner of the unit matrix. -/
def eye (m n : ℕ) : Matrix (Fin m) (Fin n) ℝ := fun i j => if i.val = j.val then 1 else 0

/-- The matrix that line 729 inverts. -/
def Dblock (Dz : Matrix (Fin N) (Fin N) ℝ) (q : ℕ) : Matrix (Fin q) (Fin q) ℝ := fun i j => ent Dz i (j + 1)

/-- Lines 730-731. -/
noncomputable def antideriv (Dz : Matrix (Fin N) (Fin N) ℝ) (q : ℕ) : Matrix (Fin (q + 1)) (Fin q) ℝ :=
  fun i j => Fin.cases (motive := fun _ => ℝ) 0 (fun i' => (Dblock Dz q)⁻¹ i' j) i

/-- The Kronecker product, rows and columns numbered by `finProdFinEquiv`. -/
def kronE {m n p q : ℕ} (x : Matrix (Fin m) (Fin n) ℝ) (y : Matrix (Fin p) (Fin q) ℝ) :
    Matrix (Fin (m * p)) (Fin (n * q)) ℝ :=
  fun I J => x (finProdFinEquiv.symm I).1 (finProdFinEquiv.symm J).1 *
    y (finProdFinEquiv.symm I).2 (finProdFinEquiv.symm J).2

/-- Matrices side by side. -/
def hcatR {m n1 n2 : ℕ} (A : Matrix (Fin m) (Fin n1) ℝ) (B : Matrix (Fin m) (Fin n2) ℝ) :
    Matrix (Fin m) (Fin (n1 + n2)) ℝ := Matrix.of fun i => Fin.addCases (A i) (B i)

/-- A real matrix as a complex one. -/
noncomputable def cx {m n : ℕ} (x : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℂ := x.map Complex.ofReal

/-! #### The operations in balls -/

/-- `table_of` of an Arb matrix that contains the exact matrix `x`. -/
noncomputable def tableOf (M : ArithModel) {m n : ℕ} (x : Matrix (Fin m) (Fin n) ℝ) : Prog (BallMat .real m n) := do
  let A ← Prog.any fun A : Fin m → Fin n → Arb => ∀ i j, (A i j).Contains (x i j)
  BallBackend.table M A

/-- `BallBackend.kron` of two real matrices: each entry is one `ball_mul`. The order of the two factors is that of the
sorted names in the generated kernel; both are allowed. -/
noncomputable def kron (M : ArithModel) {m n p q : ℕ} (A : BallMat .real m n) (B : BallMat .real p q) :
    Prog (BallMat .real (m * p) (n * q)) :=
  Prog.any fun P => ∀ I J,
    P I J = BallOf.mul M (k₁ := .real) (k₂ := .real) (A (finProdFinEquiv.symm I).1 (finProdFinEquiv.symm J).1)
        (B (finProdFinEquiv.symm I).2 (finProdFinEquiv.symm J).2) ∨
      P I J = BallOf.mul M (k₁ := .real) (k₂ := .real) (B (finProdFinEquiv.symm I).2 (finProdFinEquiv.symm J).2)
        (A (finProdFinEquiv.symm I).1 (finProdFinEquiv.symm J).1)

/-- The inner function `kron`, line 703. -/
noncomputable def kronT (M : ArithModel) {m n p q : ℕ} (x : Matrix (Fin m) (Fin n) ℝ)
    (y : Matrix (Fin p) (Fin q) ℝ) : Prog (BallMat .real (m * p) (n * q)) := do
  let A ← tableOf M x
  let B ← tableOf M y
  kron M A B

/-- `BallBackend.cat` along the columns: matrices side by side. -/
def hcat {k : Kind} {m n1 n2 : ℕ} (A : BallMat k m n1) (B : BallMat k m n2) : BallMat k m (n1 + n2) :=
  fun i => Fin.addCases (A i) (B i)

/-- `nil`, `ar.zeros`: exact zeros. -/
noncomputable def zeroB (m n : ℕ) : BallMat .real m n := fun _ _ => BallOf.point (k := .real) float64Zero

/-- Line 725, the multiplication by `i / k`: for `k = ±1` signs and places change; otherwise one product with the ball of
`1/k`, then `times_i`. -/
noncomputable def scaleIk (M : ArithModel) (k : ℤ) {m n : ℕ} (th : BallMat .real m n) :
    Prog (BallMat .complex m n) :=
  if k = 1 then pure fun i j => BallOf.timesI (k := .real) (th i j)
  else if k = -1 then pure fun i j => BallOf.timesI (k := .real) (BallOf.neg (k := .real) (th i j))
  else do
    let c ← arith.balls.rational_to_ball M (1 / (k : ℚ))
    Prog.any fun P => ∀ i j,
      P i j = BallOf.timesI (k := .real) (BallOf.mul M (k₁ := .real) (k₂ := .real) (th i j) c) ∨
      P i j = BallOf.timesI (k := .real) (BallOf.mul M (k₁ := .real) (k₂ := .real) c (th i j))

/-! #### The function -/

/-- The three matrices of test fields; `phi1` is complex for `k ≠ 0`. -/
structure Triple (k1 : Kind) (n t : ℕ) where
  phi0 : BallMat .real n t
  phi1 : BallMat k1 n t
  phi2 : BallMat .real n t

/-- The number of test fields for `k ≠ 0`. -/
abbrev nModes (q : ℕ) : ℕ := (q + 1) * q + q * (q + 1)

/-- The degrees in `r` of the third group for `k = 0`. -/
abbrev mTheta (q : ℕ) (axis : Bool) : ℕ := if axis then q else q + 1

/-- The number of test fields for `k = 0`. -/
abbrev nZero (q : ℕ) (axis : Bool) : ℕ := q * q + q * 1 + mTheta q axis * (q + 1)

/-- The matrix in `r` of the third group, lines 734-735. -/
def thetaR (R : Matrix (Fin N) (Fin N) ℝ) (q : ℕ) (axis : Bool) : Matrix (Fin (q + 1)) (Fin (mTheta q axis)) ℝ :=
  if axis then corner R (q + 1) (mTheta q axis) else eye (q + 1) (mTheta q axis)

/-- Lines 718-727, `k ≠ 0`. -/
noncomputable def testsModes (M : ArithModel) (q : ℕ) (k : ℤ) (R D Dz : Matrix (Fin N) (Fin N) ℝ) :
    Prog (Triple .complex ((q + 1) * (q + 1)) (nModes q)) := do
  let a ← kronT M (eye (q + 1) (q + 1)) (eye (q + 1) q)
  let b ← kronT M (eye (q + 1) q) (eye (q + 1) (q + 1))
  let th1 ← kronT M (corner (1 + R * D) (q + 1) (q + 1)) (eye (q + 1) q)
  let th2 ← kronT M (corner R (q + 1) q) (corner Dz (q + 1) (q + 1))
  let p1 ← scaleIk M k (hcat th1 th2)
  pure ⟨hcat a (zeroB _ (q * (q + 1))), p1, hcat (zeroB _ ((q + 1) * q)) b⟩

/-- Lines 729-738, `k = 0`. -/
noncomputable def testsZero (M : ArithModel) (q : ℕ) (axis : Bool) (R D Dz : Matrix (Fin N) (Fin N) ℝ) :
    Prog (Triple .real ((q + 1) * (q + 1)) (nZero q axis)) := do
  let a ← kronT M (corner R (q + 1) q) (eye (q + 1) q)
  let theta ← kronT M (thetaR R q axis) (eye (q + 1) (q + 1))
  let x ← kronT M (-(corner (2 • 1 + R * D) (q + 1) q)) (antideriv Dz q)
  let y ← kronT M (eye (q + 1) q) (eye (q + 1) 1)
  pure ⟨hcat (hcat a (zeroB _ (q * 1))) (zeroB _ (mTheta q axis * (q + 1))),
    hcat (zeroB _ (q * q + q * 1)) theta,
    hcat (hcat x y) (zeroB _ (mTheta q axis * (q + 1)))⟩

/-- `CellGeometry._tests`, lines 699-738. -/
noncomputable def CellGeometry._tests (M : ArithModel) (q : ℕ) (k : ℤ) (axis : Bool)
    (R D Dz : Matrix (Fin N) (Fin N) ℝ) :
    Prog (Triple .complex ((q + 1) * (q + 1)) (nModes q) ⊕ Triple .real ((q + 1) * (q + 1)) (nZero q axis)) :=
  if k ≠ 0 then testsModes M q k R D Dz >>= fun t => pure (.inl t)
  else testsZero M q axis R D Dz >>= fun t => pure (.inr t)

/-! #### The exact matrices -/

noncomputable def modes0 (q : ℕ) : Matrix (Fin ((q + 1) * (q + 1))) (Fin (nModes q)) ℂ :=
  cx (hcatR (kronE (eye (q + 1) (q + 1)) (eye (q + 1) q)) (0 : Matrix _ (Fin (q * (q + 1))) ℝ))

noncomputable def modes1 (q : ℕ) (k : ℤ) (R D Dz : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin ((q + 1) * (q + 1))) (Fin (nModes q)) ℂ :=
  (Complex.I / (k : ℂ)) • cx (hcatR (kronE (corner (1 + R * D) (q + 1) (q + 1)) (eye (q + 1) q))
    (kronE (corner R (q + 1) q) (corner Dz (q + 1) (q + 1))))

noncomputable def modes2 (q : ℕ) : Matrix (Fin ((q + 1) * (q + 1))) (Fin (nModes q)) ℂ :=
  cx (hcatR (0 : Matrix _ (Fin ((q + 1) * q)) ℝ) (kronE (eye (q + 1) q) (eye (q + 1) (q + 1))))

noncomputable def zero0 (q : ℕ) (axis : Bool) (R : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin ((q + 1) * (q + 1))) (Fin (nZero q axis)) ℂ :=
  cx (hcatR (hcatR (kronE (corner R (q + 1) q) (eye (q + 1) q)) (0 : Matrix _ (Fin (q * 1)) ℝ))
    (0 : Matrix _ (Fin (mTheta q axis * (q + 1))) ℝ))

noncomputable def zero1 (q : ℕ) (axis : Bool) (R : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin ((q + 1) * (q + 1))) (Fin (nZero q axis)) ℂ :=
  cx (hcatR (0 : Matrix _ (Fin (q * q + q * 1)) ℝ) (kronE (thetaR R q axis) (eye (q + 1) (q + 1))))

noncomputable def zero2 (q : ℕ) (axis : Bool) (R D Dz : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin ((q + 1) * (q + 1))) (Fin (nZero q axis)) ℂ :=
  cx (hcatR (hcatR (kronE (-(corner (2 • 1 + R * D) (q + 1) q)) (antideriv Dz q))
    (kronE (eye (q + 1) q) (eye (q + 1) 1))) (0 : Matrix _ (Fin (mTheta q axis * (q + 1))) ℝ))

/-! #### Enclosure -/

lemma tableOf_encloses (M : ArithModel) {m n : ℕ} {x : Matrix (Fin m) (Fin n) ℝ} {P : BallMat .real m n}
    (h : P ∈ tableOf M x) : EnclosesMat P (cx x) := by
  obtain ⟨A, hA, hP⟩ := h
  exact (BallBackend.table.contract M hA hP).1

lemma kronT_encloses (M : ArithModel) {m n p q : ℕ} {x : Matrix (Fin m) (Fin n) ℝ} {y : Matrix (Fin p) (Fin q) ℝ}
    {P : BallMat .real (m * p) (n * q)} (h : P ∈ kronT M x y) : EnclosesMat P (cx (kronE x y)) := by
  obtain ⟨A, hA, B, hB, hP⟩ := h
  have ha := tableOf_encloses M hA
  have hb := tableOf_encloses M hB
  intro I J
  have e : cx (kronE x y) I J = cx x (finProdFinEquiv.symm I).1 (finProdFinEquiv.symm J).1 *
      cx y (finProdFinEquiv.symm I).2 (finProdFinEquiv.symm J).2 := by
    simp [cx, kronE]
  rw [e]
  rcases hP I J with h | h <;> rw [h]
  · exact BallOf.mul_encloses M (k₁ := .real) (k₂ := .real) (ha _ _) (hb _ _)
  · rw [mul_comm (cx x _ _)]
    exact BallOf.mul_encloses M (k₁ := .real) (k₂ := .real) (hb _ _) (ha _ _)

lemma hcat_encloses {k : Kind} {m n1 n2 : ℕ} {A : BallMat k m n1} {B : BallMat k m n2}
    {x : Matrix (Fin m) (Fin n1) ℝ} {y : Matrix (Fin m) (Fin n2) ℝ} (ha : EnclosesMat A (cx x))
    (hb : EnclosesMat B (cx y)) : EnclosesMat (hcat A B) (cx (hcatR x y)) := by
  intro i j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simpa [hcat, hcatR, cx] using ha i j
  · simpa [hcat, hcatR, cx] using hb i j

lemma zeroB_encloses (m n : ℕ) : EnclosesMat (zeroB m n) (cx (0 : Matrix (Fin m) (Fin n) ℝ)) := by
  intro i j
  have h := BallOf.point_encloses (k := .real) float64Zero
  have e : NumOf.val (k := .real) float64Zero = 0 := by simp [NumOf.val, float64Zero, Float64Val.val]
  rw [e] at h
  have z : cx (0 : Matrix (Fin m) (Fin n) ℝ) i j = 0 := by simp [cx]
  rw [z]
  exact h

lemma scaleIk_encloses (M : ArithModel) (k : ℤ) {m n : ℕ} {th : BallMat .real m n}
    {x : Matrix (Fin m) (Fin n) ℝ} (h : EnclosesMat th (cx x)) {P : BallMat .complex m n}
    (hP : P ∈ scaleIk M k th) : EnclosesMat P ((Complex.I / (k : ℂ)) • cx x) := by
  intro i j
  rw [Matrix.smul_apply, smul_eq_mul]
  unfold scaleIk at hP
  split_ifs at hP with h1 h2
  · have e : P = fun i j => BallOf.timesI (k := .real) (th i j) := hP
    rw [e, h1, Int.cast_one, div_one]
    exact BallOf.timesI_encloses (k := .real) (h i j)
  · have e : P = fun i j => BallOf.timesI (k := .real) (BallOf.neg (k := .real) (th i j)) := hP
    have v : Complex.I / (k : ℂ) * cx x i j = Complex.I * -(cx x i j) := by rw [h2]; push_cast; ring
    rw [e, v]
    exact BallOf.timesI_encloses (k := .real) (BallOf.neg_encloses (k := .real) (h i j))
  · obtain ⟨c, hc, hP⟩ := hP
    have enc := (arith.balls.rational_to_ball.contract M _ hc).2.2.2.2.2.2.1
    have c_enc : BallOf.Encloses (k := .real) c (((((1 / (k : ℚ) : ℚ)) : ℝ)) : ℂ) :=
      ⟨by rw [Complex.ofReal_re]; exact enc, Complex.ofReal_im _⟩
    have v : Complex.I / (k : ℂ) * cx x i j =
        Complex.I * (cx x i j * (((((1 / (k : ℚ) : ℚ)) : ℝ)) : ℂ)) := by
      push_cast; ring
    rw [v]
    rcases hP i j with e | e <;> rw [e]
    · exact BallOf.timesI_encloses (k := .real)
        (BallOf.mul_encloses M (k₁ := .real) (k₂ := .real) (h i j) c_enc)
    · rw [mul_comm (cx x i j)]
      exact BallOf.timesI_encloses (k := .real)
        (BallOf.mul_encloses M (k₁ := .real) (k₂ := .real) c_enc (h i j))

/-! #### Polynomials of the columns -/

/-- The field with the coefficients `u` of `b_i(r) c_m(z)`. -/
noncomputable def field (b c : ℕ → ℝ[X]) {nr nz : ℕ} (u : Fin (nr * nz) → ℂ) (r z : ℝ) : ℂ :=
  ∑ i : Fin nr, ∑ m : Fin nz, u (finProdFinEquiv (i, m)) * ((((b i).eval r * (c m).eval z : ℝ)) : ℂ)

/-- The polynomial of the column `j`. -/
noncomputable def colP (b : ℕ → ℝ[X]) {n t : ℕ} (A : Matrix (Fin n) (Fin t) ℝ) (j : Fin t) : ℝ[X] :=
  ∑ i : Fin n, C (A i j) * b i

lemma field_kron (b c : ℕ → ℝ[X]) {nr nz s t : ℕ} (A : Matrix (Fin nr) (Fin s) ℝ) (B : Matrix (Fin nz) (Fin t) ℝ)
    (J : Fin (s * t)) (r z : ℝ) :
    field b c (fun I => cx (kronE A B) I J) r z =
      (((colP b A (finProdFinEquiv.symm J).1).eval r : ℝ) : ℂ) *
        (((colP c B (finProdFinEquiv.symm J).2).eval z : ℝ) : ℂ) := by
  unfold field colP
  simp only [cx, kronE, Matrix.map_apply, Equiv.symm_apply_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Complex.ofReal_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_
  push_cast
  ring

lemma field_zero (b c : ℕ → ℝ[X]) {nr nz t : ℕ} (J : Fin t) (r z : ℝ) :
    field b c (nr := nr) (nz := nz) (fun I => cx (0 : Matrix (Fin (nr * nz)) (Fin t) ℝ) I J) r z = 0 := by
  simp [field, cx]

lemma field_smul (b c : ℕ → ℝ[X]) {nr nz : ℕ} (a : ℂ) (u : Fin (nr * nz) → ℂ) (r z : ℝ) :
    field b c (fun I => a * u I) r z = a * field b c u r z := by
  unfold field
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by ring

lemma hcat_left {m n1 n2 : ℕ} (A : Matrix (Fin m) (Fin n1) ℝ) (B : Matrix (Fin m) (Fin n2) ℝ) (i : Fin m)
    (t : Fin n1) : cx (hcatR A B) i (Fin.castAdd n2 t) = cx A i t := by simp [cx, hcatR]

lemma hcat_right {m n1 n2 : ℕ} (A : Matrix (Fin m) (Fin n1) ℝ) (B : Matrix (Fin m) (Fin n2) ℝ) (i : Fin m)
    (t : Fin n2) : cx (hcatR A B) i (Fin.natAdd n1 t) = cx B i t := by simp [cx, hcatR]

lemma ent_fin (A : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) : ent A i j = A i j := by
  simp [ent]

/-- A column of a corner is the whole column, if the entries below the corner are 0. -/
lemma colP_corner (b : ℕ → ℝ[X]) (A : Matrix (Fin N) (Fin N) ℝ) {m t : ℕ} (hm : m ≤ N) (j : Fin t) (hj : j.val < N)
    (zero : ∀ i : Fin N, m ≤ i.val → A i ⟨j, hj⟩ = 0) :
    colP b (corner A m t) j = ∑ i : Fin N, C (A i ⟨j, hj⟩) * b i := by
  have e : ∀ i : Fin N, C (A i ⟨j, hj⟩) * b i = C (ent A i j) * b i := by
    intro i; rw [show ent A i j = A i ⟨j, hj⟩ from ent_fin A i ⟨j, hj⟩]
  simp_rw [e]
  unfold colP corner
  rw [Fin.sum_univ_eq_sum_range (fun i => C (ent A i j) * b i),
    Fin.sum_univ_eq_sum_range (fun i => C (ent A i j) * b i)]
  refine Finset.sum_subset (Finset.range_mono hm) fun i hi hni => ?_
  have hiN : i < N := Finset.mem_range.1 hi
  have : ent A i j = 0 := by
    rw [show ent A i j = A ⟨i, hiN⟩ ⟨j, hj⟩ from ent_fin A ⟨i, hiN⟩ ⟨j, hj⟩]
    exact zero _ (not_lt.1 fun c => hni (Finset.mem_range.2 c))
  rw [this, map_zero, zero_mul]

lemma colP_eye (b : ℕ → ℝ[X]) {m t : ℕ} (j : Fin t) (hj : j.val < m) : colP b (eye m t) j = b j := by
  unfold colP eye
  rw [Finset.sum_eq_single ⟨j.val, hj⟩]
  · simp
  · intro i _ hi
    rw [if_neg (fun c => hi (Fin.ext c)), map_zero, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

lemma colP_neg (b : ℕ → ℝ[X]) {m t : ℕ} (A : Matrix (Fin m) (Fin t) ℝ) (j : Fin t) :
    colP b (-A) j = -colP b A j := by
  simp [colP]

variable {b c : ℕ → ℝ[X]} {R D RZ Dz : Matrix (Fin N) (Fin N) ℝ}

lemma sum_RD (hb : IsBasis b R D) (j : Fin N) :
    ∑ i : Fin N, C ((R * D) i j) * b i = Polynomial.X * derivative (b j) := by
  have term : ∀ l : Fin N, C (D l j) * ∑ i : Fin N, C (R i l) * b i = C (D l j) * (Polynomial.X * b l) := by
    intro l
    rcases lt_or_ge l j with h | h
    · rw [hb.mul l (by have := j.isLt; have : l.val < j.val := h; omega)]
    · rw [hb.D_zero l j h, map_zero, zero_mul, zero_mul]
  calc ∑ i : Fin N, C ((R * D) i j) * b i = ∑ l : Fin N, C (D l j) * ∑ i : Fin N, C (R i l) * b i := by
        simp only [Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ l : Fin N, C (D l j) * (Polynomial.X * b l) := Finset.sum_congr rfl fun l _ => term l
    _ = Polynomial.X * derivative (b j) := by
        rw [hb.deriv j, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring

lemma RD_zero (hb : IsBasis b R D) (i j : Fin N) (h : j.val < i.val) : (R * D) i j = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  rcases lt_or_ge l j with hl | hl
  · rw [hb.R_zero i l (by have : l.val < j.val := hl; omega), zero_mul]
  · rw [hb.D_zero l j hl, mul_zero]

lemma colP_R (hb : IsBasis b R D) {q : ℕ} (size : q + 2 ≤ N) (j : Fin q) :
    colP b (corner R (q + 1) q) j = Polynomial.X * b j := by
  have hj : j.val < N := by have := j.isLt; omega
  rw [colP_corner b R (by omega) j hj (fun i hi => hb.R_zero i _ (by
    have := j.isLt; show j.val + 1 < i.val; omega))]
  exact (hb.mul ⟨j, hj⟩ (by have := j.isLt; show j.val + 1 < N; omega)).symm

lemma colP_RD (hb : IsBasis b R D) {q t : ℕ} (size : q + 2 ≤ N) (a : ℕ) (j : Fin t) (hj : j.val < q + 1) :
    colP b (corner (a • 1 + R * D) (q + 1) t) j = a • b j + Polynomial.X * derivative (b j) := by
  have hjN : j.val < N := by omega
  rw [colP_corner b _ (by omega) j hjN (fun i hi => by
    have ne : i ≠ ⟨j, hjN⟩ := fun e => by
      have : i.val = j.val := congrArg Fin.val e
      omega
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne ne, smul_zero, zero_add]
    exact RD_zero hb i _ (by show j.val < i.val; omega))]
  have split : ∀ i : Fin N, C ((a • 1 + R * D : Matrix (Fin N) (Fin N) ℝ) i ⟨j, hjN⟩) * b i =
      (if i = ⟨j, hjN⟩ then a • b i else 0) + C ((R * D) i ⟨j, hjN⟩) * b i := by
    intro i
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, map_add, add_mul]
    congr 1
    split_ifs
    · rw [nsmul_eq_mul, mul_one, map_natCast, nsmul_eq_mul]
    · rw [smul_zero, map_zero, zero_mul]
  simp_rw [split]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _), sum_RD hb]

lemma colP_D (hc : IsBasis c RZ Dz) {q : ℕ} (size : q + 2 ≤ N) (j : Fin (q + 1)) :
    colP c (corner Dz (q + 1) (q + 1)) j = derivative (c j) := by
  have hj : j.val < N := by have := j.isLt; omega
  rw [colP_corner c Dz (by omega) j hj (fun i hi => hc.D_zero i _ (by
    have := j.isLt; show j.val ≤ i.val; omega))]
  exact (hc.deriv ⟨j, hj⟩).symm

/-! #### Independence, and the antiderivative -/

lemma indep {p : ℕ → ℝ[X]} (degree : ∀ j < N, (p j).degree = j) : ∀ n ≤ N, ∀ a : Fin n → ℝ,
    ∑ i : Fin n, C (a i) * p i = 0 → a = 0 := by
  intro n
  induction n with
  | zero => intro _ a _; funext i; exact i.elim0
  | succ n ih =>
    intro hn a h
    have top : a (Fin.last n) = 0 := by
      have co := congrArg (fun f => Polynomial.coeff f n) h
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_zero] at co
      rw [Fin.sum_univ_castSucc] at co
      have low : ∑ i : Fin n, a i.castSucc * (p (i.castSucc : ℕ)).coeff n = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hi := i.isLt
        rw [Polynomial.coeff_eq_zero_of_degree_lt (by
          rw [Fin.val_castSucc, degree i (by omega)]; exact_mod_cast hi), mul_zero]
      have lc : (p n).coeff n ≠ 0 := Polynomial.coeff_ne_zero_of_eq_degree (degree n (by omega))
      rw [low, zero_add, Fin.val_last] at co
      exact (mul_eq_zero.1 co).resolve_right lc
    have rest : ∑ i : Fin n, C (a i.castSucc) * p i = 0 := by
      rw [Fin.sum_univ_castSucc, top, map_zero, zero_mul, add_zero] at h
      exact h
    have low := ih (by omega) (fun i => a i.castSucc) rest
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · exact top
    · exact congrFun low i

/-- The matrix that line 729 inverts is invertible: it is triangular and its diagonal is not 0. -/
lemma Dblock_det (hc : IsBasis c RZ Dz) {q : ℕ} (size : q + 2 ≤ N) : IsUnit (Dblock Dz q).det := by
  have upper : (Dblock Dz q).BlockTriangular id := by
    intro i j h
    have hij : j.val < i.val := h
    have hi := i.isLt
    have e : ent Dz i (j.val + 1) = Dz ⟨i, by omega⟩ ⟨j.val + 1, by omega⟩ :=
      ent_fin Dz ⟨i, by omega⟩ ⟨j.val + 1, by omega⟩
    rw [Dblock, e]
    exact hc.D_zero _ _ (by show j.val + 1 ≤ i.val; omega)
  rw [Matrix.det_of_isUpperTriangular upper, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro i _ h
  have hi := i.isLt
  have h1 : i.val + 1 < N := by omega
  have e : Dblock Dz q i i = Dz ⟨i, by omega⟩ ⟨i.val + 1, h1⟩ := ent_fin Dz ⟨i, by omega⟩ ⟨i.val + 1, h1⟩
  rw [e] at h
  have co := congrArg (fun f => Polynomial.coeff f i.val) (hc.deriv ⟨i.val + 1, h1⟩)
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_derivative] at co
  have right : ∑ l : Fin N, Dz l ⟨i.val + 1, h1⟩ * (c l).coeff i.val = 0 := by
    refine Finset.sum_eq_zero fun l _ => ?_
    rcases lt_trichotomy l.val i.val with hl | hl | hl
    · rw [Polynomial.coeff_eq_zero_of_degree_lt (by rw [hc.degree l l.isLt]; exact_mod_cast hl), mul_zero]
    · have : l = ⟨i, by omega⟩ := Fin.ext hl
      rw [this, h, zero_mul]
    · rw [hc.D_zero l _ (by show i.val + 1 ≤ l.val; omega), zero_mul]
  rw [right] at co
  have lc : (c (i.val + 1)).coeff (i.val + 1) ≠ 0 :=
    Polynomial.coeff_ne_zero_of_eq_degree (hc.degree _ h1)
  exact mul_ne_zero lc (by positivity : ((i.val : ℝ) + 1) ≠ 0) co

/-- `C_m' = c_m`: the column `m` of `antideriv` is an antiderivative. -/
lemma colP_antideriv (hc : IsBasis c RZ Dz) {q : ℕ} (size : q + 2 ≤ N) (m : Fin q) :
    derivative (colP c (antideriv Dz q) m) = c m := by
  have each : ∀ i : Fin q, derivative (c (i.val + 1)) = ∑ l : Fin q, C (Dblock Dz q l i) * c l := by
    intro i
    have hi := i.isLt
    have h1 : i.val + 1 < N := by omega
    have whole : colP c (corner Dz q (q + 1)) i.succ = derivative (c (i.val + 1)) := by
      rw [colP_corner c Dz (by omega) i.succ (by rw [Fin.val_succ]; exact h1) (fun l hl =>
        hc.D_zero l _ (by show i.val + 1 ≤ l.val; omega))]
      exact (hc.deriv ⟨i.val + 1, h1⟩).symm
    exact whole.symm
  unfold colP
  rw [Fin.sum_univ_succ, map_add]
  have zero : antideriv Dz q 0 m = 0 := rfl
  have next : ∀ i : Fin q, antideriv Dz q i.succ m = (Dblock Dz q)⁻¹ i m := fun _ => rfl
  rw [zero, map_zero, zero_mul, map_zero, zero_add, map_sum]
  simp_rw [next, Polynomial.derivative_C_mul, Fin.val_succ, each, Finset.mul_sum]
  rw [Finset.sum_comm]
  have inverse : ∀ l, ∑ i : Fin q, C ((Dblock Dz q)⁻¹ i m) * (C (Dblock Dz q l i) * c l) =
      C ((1 : Matrix (Fin q) (Fin q) ℝ) l m) * c l := by
    intro l
    rw [← Matrix.mul_nonsing_inv _ (Dblock_det hc size), Matrix.mul_apply, map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul]; ring
  simp_rw [inverse]
  rw [Finset.sum_eq_single m]
  · rw [Matrix.one_apply_eq, map_one, one_mul]
  · intro l _ hl
    rw [Matrix.one_apply_ne hl, map_zero, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The columns of the corner of size `(q+1) × q` of `R` are independent. -/
lemma R_kernel (hb : IsBasis b R D) {q : ℕ} (size : q + 2 ≤ N) (a : Fin q → ℝ)
    (h : corner R (q + 1) q *ᵥ a = 0) : a = 0 := by
  have sum : ∑ j : Fin q, C (a j) * colP b (corner R (q + 1) q) j = 0 := by
    have e : ∑ j : Fin q, C (a j) * colP b (corner R (q + 1) q) j =
        ∑ i : Fin (q + 1), C ((corner R (q + 1) q *ᵥ a) i) * b i := by
      unfold colP
      simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [e, h]
    simp
  have times : Polynomial.X * ∑ j : Fin q, C (a j) * b j = 0 := by
    rw [Finset.mul_sum, ← sum]
    exact Finset.sum_congr rfl fun j _ => by rw [colP_R hb size]; ring
  exact indep hb.degree q (by omega) a ((mul_eq_zero.1 times).resolve_left Polynomial.X_ne_zero)

/-- A real matrix with independent columns has independent columns also for complex coefficients. -/
lemma cx_kernel {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (real : ∀ a, A *ᵥ a = 0 → a = 0) (z : Fin n → ℂ)
    (h : ∀ i, ∑ j, (A i j : ℂ) * z j = 0) : z = 0 := by
  have re : (fun j => (z j).re) = 0 := real _ (funext fun i => by
    have := congrArg Complex.re (h i)
    simpa [Complex.re_sum, Matrix.mulVec, dotProduct] using this)
  have im : (fun j => (z j).im) = 0 := real _ (funext fun i => by
    have := congrArg Complex.im (h i)
    simpa [Complex.im_sum, Matrix.mulVec, dotProduct] using this)
  exact funext fun j => Complex.ext (congrFun re j) (congrFun im j)

lemma kron_eye_right {m n p t : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (h : t ≤ p) (x : Fin (n * t) → ℂ) (i : Fin m)
    (l : Fin t) :
    (cx (kronE A (eye p t)) *ᵥ x) (finProdFinEquiv (i, Fin.castLE h l)) =
      ∑ j, (A i j : ℂ) * x (finProdFinEquiv (j, l)) := by
  unfold Matrix.mulVec dotProduct
  rw [sum_fpe]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single l]
  · simp [cx, kronE, eye]
  · intro l' _ hl
    have : (Fin.castLE h l).val ≠ l'.val := fun e => hl (Fin.ext (by simpa using e.symm))
    simp only [cx, kronE, eye, Matrix.map_apply, Equiv.symm_apply_apply, if_neg this, mul_zero, Complex.ofReal_zero,
      zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

lemma kron_eye_left {m n p t : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (h : t ≤ p) (x : Fin (t * n) → ℂ) (i : Fin t)
    (l : Fin m) :
    (cx (kronE (eye p t) B) *ᵥ x) (finProdFinEquiv (Fin.castLE h i, l)) =
      ∑ j, (B l j : ℂ) * x (finProdFinEquiv (i, j)) := by
  unfold Matrix.mulVec dotProduct
  rw [sum_fpe, Finset.sum_eq_single i]
  · simp [cx, kronE, eye]
  · intro i' _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    have : (Fin.castLE h i).val ≠ i'.val := fun e => hi (Fin.ext (by simpa using e.symm))
    simp only [cx, kronE, eye, Matrix.map_apply, Equiv.symm_apply_apply, if_neg this, zero_mul, Complex.ofReal_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

lemma eye_sum {p t : ℕ} (h : t ≤ p) (z : Fin t → ℂ) (i : Fin t) :
    ∑ j, (eye p t (Fin.castLE h i) j : ℂ) * z j = z i := by
  rw [Finset.sum_eq_single i]
  · simp [eye]
  · intro j _ hj
    have : (Fin.castLE h i).val ≠ j.val := fun e => hj (Fin.ext (by simpa using e.symm))
    simp only [eye, if_neg this, Complex.ofReal_zero, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

lemma hcat_mulVec {m n1 n2 : ℕ} (A : Matrix (Fin m) (Fin n1) ℝ) (B : Matrix (Fin m) (Fin n2) ℝ)
    (x : Fin (n1 + n2) → ℂ) :
    cx (hcatR A B) *ᵥ x = cx A *ᵥ (fun j => x (Fin.castAdd n2 j)) + cx B *ᵥ (fun j => x (Fin.natAdd n1 j)) := by
  funext i
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_add, cx, hcatR]

lemma cx_zero_mulVec {m n : ℕ} (x : Fin n → ℂ) : cx (0 : Matrix (Fin m) (Fin n) ℝ) *ᵥ x = 0 := by
  have : cx (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by ext; simp [cx]
  rw [this, Matrix.zero_mulVec]

/-! #### The properties of the columns -/

/-- `(1/r) ∂_r (r f0) + (i k / r) f1 + ∂_z f2 = 0` at every point with `r ≠ 0`. -/
def DivFree (k : ℤ) (f0 f1 f2 : ℝ → ℝ → ℂ) : Prop :=
  ∀ r z : ℝ, r ≠ 0 → ∃ d0 d2 : ℂ, HasDerivAt (fun s : ℝ => (s : ℂ) * f0 s z) d0 r ∧
    HasDerivAt (fun y => f2 r y) d2 z ∧ d0 / r + Complex.I * k / r * f1 r z + d2 = 0

lemma divFree_of (k : ℤ) {f0 f1 f2 : ℝ → ℝ → ℂ} (P0 Q0 P2 Q2 : ℝ[X])
    (h0 : ∀ r z, f0 r z = ((P0.eval r : ℝ) : ℂ) * ((Q0.eval z : ℝ) : ℂ))
    (h2 : ∀ r z, f2 r z = ((P2.eval r : ℝ) : ℂ) * ((Q2.eval z : ℝ) : ℂ))
    (eq : ∀ r z : ℝ, r ≠ 0 →
      ((((derivative (Polynomial.X * P0)).eval r : ℝ)) : ℂ) * ((Q0.eval z : ℝ) : ℂ) / r +
        Complex.I * k / r * f1 r z + ((P2.eval r : ℝ) : ℂ) * ((((derivative Q2).eval z : ℝ)) : ℂ) = 0) :
    DivFree k f0 f1 f2 := by
  intro r z hr
  refine ⟨_, _, ?_, ?_, eq r z hr⟩
  · have e : (fun s : ℝ => (s : ℂ) * f0 s z) =
        fun s : ℝ => ((((Polynomial.X * P0).eval s : ℝ)) : ℂ) * ((Q0.eval z : ℝ) : ℂ) := by
      funext s
      rw [h0, Polynomial.eval_mul, Polynomial.eval_X]
      push_cast; ring
    rw [e]
    exact (((Polynomial.X * P0).hasDerivAt r).ofReal_comp).mul_const _
  · have e : (fun y => f2 r y) = fun y => ((P2.eval r : ℝ) : ℂ) * ((Q2.eval y : ℝ) : ℂ) := funext fun y => h2 r y
    rw [e]
    exact ((Q2.hasDerivAt z).ofReal_comp).const_mul _

/-- Conclusions 1 and 2 of the page for three matrices of coefficients of `b_i(r) c_m(z)`, `i, m ≤ q`. -/
def TestProps (b c : ℕ → ℝ[X]) (q : ℕ) (k : ℤ) {t : ℕ}
    (F0 F1 F2 : Matrix (Fin ((q + 1) * (q + 1))) (Fin t) ℂ) : Prop :=
  (∀ s, DivFree k (field b c (fun I => F0 I s)) (field b c (fun I => F1 I s)) (field b c (fun I => F2 I s))) ∧
  (∀ i s, F0 (finProdFinEquiv (i, Fin.last q)) s = 0) ∧
  (∀ m s, F2 (finProdFinEquiv (Fin.last q, m)) s = 0) ∧
  (∀ x, F0 *ᵥ x = 0 → F1 *ᵥ x = 0 → F2 *ᵥ x = 0 → x = 0)

lemma modes_props (hb : IsBasis b R D) (hc : IsBasis c RZ Dz) {q : ℕ} (size : q + 2 ≤ N) {k : ℤ} (hk : k ≠ 0) :
    TestProps b c q k (modes0 q) (modes1 q k R D Dz) (modes2 q) := by
  have kc : (k : ℂ) ≠ 0 := Int.cast_ne_zero.2 hk
  refine ⟨fun s => ?_, fun i s => ?_, fun m s => ?_, fun x h0 _ h2 => ?_⟩
  · have one : (fun I => modes1 q k R D Dz I s) = fun I => (Complex.I / (k : ℂ)) *
        cx (hcatR (kronE (corner (1 + R * D) (q + 1) (q + 1)) (eye (q + 1) q))
          (kronE (corner R (q + 1) q) (corner Dz (q + 1) (q + 1)))) I s := rfl
    rw [one]
    unfold modes0 modes2
    refine Fin.addCases (fun s => ?_) (fun s => ?_) s
    · simp only [hcat_left]
      set j := (finProdFinEquiv.symm s).1 with hj
      set m := (finProdFinEquiv.symm s).2 with hm
      have jq : j.val < q + 1 := j.isLt
      have mq : m.val < q + 1 := by have := m.isLt; omega
      have e1 : colP b (corner (1 + R * D) (q + 1) (q + 1)) j = b j + Polynomial.X * derivative (b j) := by
        have := colP_RD hb size 1 j jq
        simpa using this
      refine divFree_of k (b j) (c m) 0 0 (fun r z => ?_) (fun r z => ?_) (fun r z hr => ?_)
      · rw [field_kron, colP_eye b _ jq, colP_eye c _ mq]
      · rw [field_zero]; simp
      · rw [field_smul, field_kron, ← hj, ← hm, e1, colP_eye c _ mq]
        have d : derivative (Polynomial.X * b j) = b j + Polynomial.X * derivative (b j) := by
          rw [Polynomial.derivative_mul, Polynomial.derivative_X, one_mul]
        rw [d]
        have rc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr
        simp only [Polynomial.eval_zero, Complex.ofReal_zero, zero_mul, add_zero]
        field_simp
        rw [Complex.I_sq]
        ring
    · simp only [hcat_right]
      set j := (finProdFinEquiv.symm s).1 with hj
      set m := (finProdFinEquiv.symm s).2 with hm
      have jq : j.val < q + 1 := by have := j.isLt; omega
      have mq : m.val < q + 1 := m.isLt
      refine divFree_of k 0 0 (b j) (c m) (fun r z => ?_) (fun r z => ?_) (fun r z hr => ?_)
      · rw [field_zero]; simp
      · rw [field_kron, colP_eye b _ jq, colP_eye c _ mq]
      · rw [field_smul, field_kron, ← hj, ← hm, colP_R hb size, colP_D hc size]
        have rc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr
        simp only [mul_zero, Polynomial.derivative_zero, Polynomial.eval_zero, Complex.ofReal_zero,
          zero_div, zero_add, Polynomial.eval_mul, Polynomial.eval_X, Complex.ofReal_mul]
        field_simp
        rw [Complex.I_sq]
        ring
  · unfold modes0
    refine Fin.addCases (fun s => ?_) (fun s => ?_) s
    · rw [hcat_left]
      have : q ≠ (finProdFinEquiv.symm s).2.val := (Nat.ne_of_gt (finProdFinEquiv.symm s).2.isLt)
      simp only [cx, kronE, eye, Matrix.map_apply, Equiv.symm_apply_apply, Fin.val_last, if_neg this, mul_zero,
        Complex.ofReal_zero]
    · rw [hcat_right]
      simp [cx]
  · unfold modes2
    refine Fin.addCases (fun s => ?_) (fun s => ?_) s
    · rw [hcat_left]
      simp [cx]
    · rw [hcat_right]
      have : q ≠ (finProdFinEquiv.symm s).1.val := (Nat.ne_of_gt (finProdFinEquiv.symm s).1.isLt)
      simp only [cx, kronE, eye, Matrix.map_apply, Equiv.symm_apply_apply, Fin.val_last, if_neg this, zero_mul,
        Complex.ofReal_zero]
  · unfold modes0 at h0
    unfold modes2 at h2
    rw [hcat_mulVec, cx_zero_mulVec, add_zero] at h0
    rw [hcat_mulVec, cx_zero_mulVec, zero_add] at h2
    have first : ∀ (i : Fin (q + 1)) (m : Fin q), x (Fin.castAdd (q * (q + 1)) (finProdFinEquiv (i, m))) = 0 := by
      intro i m
      have h := congrFun h0 (finProdFinEquiv (i, Fin.castLE (Nat.le_succ q) m))
      rw [kron_eye_right _ (Nat.le_succ q)] at h
      have e := eye_sum (p := q + 1) (t := q + 1) le_rfl
        (fun j => x (Fin.castAdd (q * (q + 1)) (finProdFinEquiv (j, m)))) i
      simp only [Fin.castLE_rfl, id_eq] at e
      rw [e] at h
      exact h
    have second : ∀ (i : Fin q) (m : Fin (q + 1)), x (Fin.natAdd ((q + 1) * q) (finProdFinEquiv (i, m))) = 0 := by
      intro i m
      have h := congrFun h2 (finProdFinEquiv (Fin.castLE (Nat.le_succ q) i, m))
      rw [kron_eye_left _ (Nat.le_succ q)] at h
      have e := eye_sum (p := q + 1) (t := q + 1) le_rfl
        (fun j => x (Fin.natAdd ((q + 1) * q) (finProdFinEquiv (i, j)))) m
      simp only [Fin.castLE_rfl, id_eq] at e
      rw [e] at h
      exact h
    funext s
    refine Fin.addCases (fun s => ?_) (fun s => ?_) s
    · have := first (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2
      rwa [Prod.mk.eta, Equiv.apply_symm_apply] at this
    · have := second (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2
      rwa [Prod.mk.eta, Equiv.apply_symm_apply] at this

lemma thetaR_kernel (hb : IsBasis b R D) {q : ℕ} (size : q + 2 ≤ N) (axis : Bool)
    (z : Fin (mTheta q axis) → ℂ) (h : ∀ i, ∑ j, (thetaR R q axis i j : ℂ) * z j = 0) : z = 0 := by
  cases axis with
  | true => exact cx_kernel (corner R (q + 1) q) (R_kernel hb size) z h
  | false =>
    funext i
    have e := eye_sum (p := q + 1) (t := q + 1) le_rfl z i
    simp only [Fin.castLE_rfl, id_eq] at e
    rw [Pi.zero_apply, ← e]
    exact h i

lemma zero_props (hb : IsBasis b R D) (hc : IsBasis c RZ Dz) {q : ℕ} (size : q + 2 ≤ N) (axis : Bool) :
    TestProps b c q 0 (zero0 q axis R) (zero1 q axis R) (zero2 q axis R D Dz) := by
  have q0 : 0 < N := by omega
  refine ⟨fun s => ?_, fun i s => ?_, fun m s => ?_, fun x h0 h1 h2 => ?_⟩
  · unfold zero0 zero2
    refine Fin.addCases (fun s => ?_) (fun s => ?_) s
    · simp only [hcat_left]
      refine Fin.addCases (fun s => ?_) (fun s => ?_) s
      · simp only [hcat_left]
        set j := (finProdFinEquiv.symm s).1 with hj
        set m := (finProdFinEquiv.symm s).2 with hm
        have jq : j.val < q + 1 := by have := j.isLt; omega
        have mq : m.val < q + 1 := by have := m.isLt; omega
        have e2 : colP b (corner (2 • 1 + R * D) (q + 1) q) j = 2 • b j + Polynomial.X * derivative (b j) :=
          colP_RD hb size 2 j jq
        refine divFree_of 0 (Polynomial.X * b j) (c m) (-(2 • b j + Polynomial.X * derivative (b j)))
          (colP c (antideriv Dz q) m) (fun r z => ?_) (fun r z => ?_) (fun r z hr => ?_)
        · rw [field_kron, ← hj, ← hm, colP_R hb size, colP_eye c _ mq]
        · rw [field_kron, ← hj, ← hm, colP_neg, e2]
        · have d : derivative (Polynomial.X * (Polynomial.X * b j)) =
              Polynomial.X * (2 • b j + Polynomial.X * derivative (b j)) := by
            rw [Polynomial.derivative_mul, Polynomial.derivative_mul, Polynomial.derivative_X]
            ring
          rw [d, colP_antideriv hc size]
          have rc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr
          simp only [Int.cast_zero, mul_zero, zero_div, zero_mul, add_zero, Polynomial.eval_mul,
            Polynomial.eval_X, Polynomial.eval_neg, Complex.ofReal_mul, Complex.ofReal_neg]
          field_simp
          ring
      · simp only [hcat_right]
        set j := (finProdFinEquiv.symm s).1 with hj
        set m := (finProdFinEquiv.symm s).2 with hm
        have jq : j.val < q + 1 := by have := j.isLt; omega
        have mq : m.val < q + 1 := by have := m.isLt; omega
        have m0 : m.val = 0 := by have := m.isLt; omega
        have constant : derivative (c m) = 0 := by
          rw [m0]
          exact Polynomial.derivative_of_natDegree_zero
            (Polynomial.natDegree_eq_of_degree_eq_some (hc.degree 0 q0))
        have constant0 : derivative (c 0) = 0 := m0 ▸ constant
        refine divFree_of 0 0 0 (b j) (c m) (fun r z => ?_) (fun r z => ?_) (fun r z _ => ?_)
        · rw [field_zero]; simp
        · rw [field_kron, colP_eye b _ jq, colP_eye c _ mq]
        · simp [constant0]
    · simp only [hcat_right]
      refine divFree_of 0 0 0 0 0 (fun r z => ?_) (fun r z => ?_) (fun r z _ => ?_)
      · rw [field_zero]; simp
      · rw [field_zero]; simp
      · simp
  · unfold zero0
    refine Fin.addCases (fun s => ?_) (fun s => ?_) s
    · rw [hcat_left]
      refine Fin.addCases (fun s => ?_) (fun s => ?_) s
      · rw [hcat_left]
        have : q ≠ (finProdFinEquiv.symm s).2.val := (Nat.ne_of_gt (finProdFinEquiv.symm s).2.isLt)
        simp only [cx, kronE, eye, Matrix.map_apply, Equiv.symm_apply_apply, Fin.val_last, if_neg this, mul_zero,
          Complex.ofReal_zero]
      · rw [hcat_right]
        simp [cx]
    · rw [hcat_right]
      simp [cx]
  · unfold zero2
    refine Fin.addCases (fun s => ?_) (fun s => ?_) s
    · rw [hcat_left]
      refine Fin.addCases (fun s => ?_) (fun s => ?_) s
      · rw [hcat_left]
        -- row `q` of the corner of `2 I + R D` is 0 in the columns below `q`
        have row : corner (2 • 1 + R * D) (q + 1) q (Fin.last q) (finProdFinEquiv.symm s).1 = 0 := by
          have jq := (finProdFinEquiv.symm s).1.isLt
          have qN : q < N := by omega
          have jN : (finProdFinEquiv.symm s).1.val < N := by omega
          have e : ent (2 • 1 + R * D) q (finProdFinEquiv.symm s).1.val =
              (2 • 1 + R * D : Matrix (Fin N) (Fin N) ℝ) ⟨q, qN⟩ ⟨(finProdFinEquiv.symm s).1.val, jN⟩ :=
            ent_fin _ ⟨q, qN⟩ ⟨_, jN⟩
          have ne : (⟨q, qN⟩ : Fin N) ≠ ⟨(finProdFinEquiv.symm s).1.val, jN⟩ := fun c =>
            (Nat.ne_of_gt jq) (congrArg Fin.val c)
          unfold corner
          rw [Fin.val_last, e, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne ne, smul_zero, zero_add]
          exact RD_zero hb _ _ jq
        simp only [cx, kronE, Matrix.map_apply, Matrix.neg_apply, Equiv.symm_apply_apply, row, neg_zero, zero_mul,
          Complex.ofReal_zero]
      · rw [hcat_right]
        have : q ≠ (finProdFinEquiv.symm s).1.val := (Nat.ne_of_gt (finProdFinEquiv.symm s).1.isLt)
        simp only [cx, kronE, eye, Matrix.map_apply, Equiv.symm_apply_apply, Fin.val_last, if_neg this, zero_mul,
          Complex.ofReal_zero]
    · rw [hcat_right]
      simp [cx]
  · unfold zero0 at h0
    unfold zero1 at h1
    unfold zero2 at h2
    rw [hcat_mulVec, cx_zero_mulVec, add_zero, hcat_mulVec, cx_zero_mulVec, add_zero] at h0
    rw [hcat_mulVec, cx_zero_mulVec, zero_add] at h1
    rw [hcat_mulVec, cx_zero_mulVec, add_zero, hcat_mulVec] at h2
    have first : ∀ (j : Fin q) (m : Fin q), x (Fin.castAdd (mTheta q axis * (q + 1))
        (Fin.castAdd (q * 1) (finProdFinEquiv (j, m)))) = 0 := by
      intro j m
      have col := cx_kernel (corner R (q + 1) q) (R_kernel hb size)
        (fun j => x (Fin.castAdd (mTheta q axis * (q + 1)) (Fin.castAdd (q * 1) (finProdFinEquiv (j, m)))))
        (fun i => by
          have h := congrFun h0 (finProdFinEquiv (i, Fin.castLE (Nat.le_succ q) m))
          rw [kron_eye_right _ (Nat.le_succ q)] at h
          exact h)
      exact congrFun col j
    have zero1' : (fun j => x (Fin.castAdd (mTheta q axis * (q + 1)) (Fin.castAdd (q * 1) j))) = 0 := by
      funext s
      have := first (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2
      rwa [Prod.mk.eta, Equiv.apply_symm_apply] at this
    rw [zero1', Matrix.mulVec_zero, zero_add] at h2
    have second : ∀ (i : Fin q) (m : Fin 1), x (Fin.castAdd (mTheta q axis * (q + 1))
        (Fin.natAdd (q * q) (finProdFinEquiv (i, m)))) = 0 := by
      intro i m
      have one : 1 ≤ q + 1 := by omega
      have h := congrFun h2 (finProdFinEquiv (Fin.castLE (Nat.le_succ q) i, Fin.castLE one m))
      rw [kron_eye_left _ (Nat.le_succ q)] at h
      rw [eye_sum one (fun j => x (Fin.castAdd (mTheta q axis * (q + 1))
        (Fin.natAdd (q * q) (finProdFinEquiv (i, j))))) m] at h
      exact h
    have third : ∀ (j : Fin (mTheta q axis)) (m : Fin (q + 1)),
        x (Fin.natAdd (q * q + q * 1) (finProdFinEquiv (j, m))) = 0 := by
      intro j m
      have col := thetaR_kernel hb size axis (fun j => x (Fin.natAdd (q * q + q * 1) (finProdFinEquiv (j, m))))
        (fun i => by
          have h := congrFun h1 (finProdFinEquiv (i, Fin.castLE le_rfl m))
          rw [kron_eye_right _ le_rfl] at h
          exact h)
      exact congrFun col j
    funext s
    refine Fin.addCases (fun s => ?_) (fun s => ?_) s
    · refine Fin.addCases (fun s => ?_) (fun s => ?_) s
      · have := first (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2
        rwa [Prod.mk.eta, Equiv.apply_symm_apply] at this
      · have := second (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2
        rwa [Prod.mk.eta, Equiv.apply_symm_apply] at this
    · have := third (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2
      rwa [Prod.mk.eta, Equiv.apply_symm_apply] at this

/-- On an axis cell the first two components of each column are `r` times a field with degrees `< q` in `r`. -/
lemma zero_axis (hb : IsBasis b R D) {q : ℕ} (size : q + 2 ≤ N) :
    ∃ G0 G1 : Matrix (Fin (q * (q + 1))) (Fin (nZero q true)) ℂ, ∀ s r z,
      field b c (fun I => zero0 q true R I s) r z = r * field b c (fun I => G0 I s) r z ∧
      field b c (fun I => zero1 q true R I s) r z = r * field b c (fun I => G1 I s) r z := by
  refine ⟨cx (hcatR (hcatR (kronE (eye q q) (eye (q + 1) q)) (0 : Matrix _ (Fin (q * 1)) ℝ))
      (0 : Matrix _ (Fin (mTheta q true * (q + 1))) ℝ)),
    cx (hcatR (0 : Matrix _ (Fin (q * q + q * 1)) ℝ) (kronE (eye q q) (eye (q + 1) (q + 1)))),
    fun s r z => ⟨?_, ?_⟩⟩
  · unfold zero0
    refine Fin.addCases (fun s => ?_) (fun s => ?_) s
    · simp only [hcat_left]
      refine Fin.addCases (fun s => ?_) (fun s => ?_) s
      · simp only [hcat_left]
        have jq : (finProdFinEquiv.symm s).1.val < q := (finProdFinEquiv.symm s).1.isLt
        have mq : (finProdFinEquiv.symm s).2.val < q + 1 := by
          have := (finProdFinEquiv.symm s).2.isLt; omega
        rw [field_kron, field_kron, colP_R hb size, colP_eye b _ jq, colP_eye c _ mq,
          Polynomial.eval_mul, Polynomial.eval_X]
        push_cast; ring
      · simp only [hcat_right]
        rw [field_zero, field_zero, mul_zero]
    · simp only [hcat_right]
      rw [field_zero, field_zero, mul_zero]
  · unfold zero1
    refine Fin.addCases (fun s => ?_) (fun s => ?_) s
    · simp only [hcat_left]
      rw [field_zero, field_zero, mul_zero]
    · simp only [hcat_right]
      have e : thetaR R q true = corner R (q + 1) q := rfl
      have jq : (finProdFinEquiv.symm s).1.val < q := (finProdFinEquiv.symm s).1.isLt
      have mq : (finProdFinEquiv.symm s).2.val < q + 1 := (finProdFinEquiv.symm s).2.isLt
      rw [e, field_kron]
      erw [field_kron]
      rw [colP_R hb size]
      erw [colP_eye b _ jq]
      rw [Polynomial.eval_mul, Polynomial.eval_X, Complex.ofReal_mul]
      exact mul_assoc _ _ _

/-! #### The contract -/

/-- **Contract of `CellGeometry._tests`** (`cell_geometry.md`, `_tests`). `b`, `c` are the bases in `r` and `z` with
their matrices; `N = Q + 4` in the program. For `k ≠ 0` and for `k = 0` the results enclose the exact matrices
`modes0..2` and `zero0..2`. Their columns are coefficients of `b_i c_m`, `i, m ≤ q`, of fields with divergence 0,
of degree `< q` in `z` for the first and in `r` for the third component, and independent. On an axis cell the first two
components are `r` times a field of degree `< q` in `r`. The last part counts the columns. -/
theorem CellGeometry._tests.contract (M : ArithModel) (q : ℕ) (k : ℤ) (axis : Bool) (hb : IsBasis b R D)
    (hc : IsBasis c RZ Dz) (size : q + 2 ≤ N)
    {out : Triple .complex ((q + 1) * (q + 1)) (nModes q) ⊕ Triple .real ((q + 1) * (q + 1)) (nZero q axis)}
    (returned : out ∈ CellGeometry._tests M q k axis R D Dz) :
    (∀ p, out = .inl p → k ≠ 0 ∧
      (EnclosesMat p.phi0 (modes0 q) ∧ EnclosesMat p.phi1 (modes1 q k R D Dz) ∧ EnclosesMat p.phi2 (modes2 q)) ∧
      TestProps b c q k (modes0 q) (modes1 q k R D Dz) (modes2 q)) ∧
    (∀ p, out = .inr p → k = 0 ∧
      (EnclosesMat p.phi0 (zero0 q axis R) ∧ EnclosesMat p.phi1 (zero1 q axis R) ∧
        EnclosesMat p.phi2 (zero2 q axis R D Dz)) ∧
      TestProps b c q k (zero0 q axis R) (zero1 q axis R) (zero2 q axis R D Dz) ∧
      (axis = true → ∃ G0 G1 : Matrix (Fin (q * (q + 1))) (Fin (nZero q true)) ℂ, ∀ s r z,
        field b c (fun I => zero0 q true R I s) r z = r * field b c (fun I => G0 I s) r z ∧
        field b c (fun I => zero1 q true R I s) r z = r * field b c (fun I => G1 I s) r z)) ∧
    (nModes q = 2 * q * (q + 1) ∧ nZero q false = q ^ 2 + q + (q + 1) ^ 2 ∧ nZero q true = 2 * q ^ 2 + 2 * q) := by
  have counts : nModes q = 2 * q * (q + 1) ∧ nZero q false = q ^ 2 + q + (q + 1) ^ 2 ∧
      nZero q true = 2 * q ^ 2 + 2 * q := by
    simp only [nModes, nZero, mTheta, Bool.false_eq_true, if_false, if_true]
    refine ⟨by ring, by ring, by ring⟩
  unfold CellGeometry._tests at returned
  split_ifs at returned with hk
  · obtain ⟨t, ht, e⟩ := returned
    have e : out = .inl t := e
    refine ⟨fun p hp => ?_, fun p hp => ?_, counts⟩
    · have tp : t = p := Sum.inl.inj (e.symm.trans hp)
      subst tp
      obtain ⟨a, ha, b2, hb2, th1, h1, th2, h2, p1, hp1, et⟩ := ht
      have et : t = ⟨hcat a (zeroB _ (q * (q + 1))), p1, hcat (zeroB _ ((q + 1) * q)) b2⟩ := et
      subst et
      exact ⟨hk, ⟨hcat_encloses (kronT_encloses M ha) (zeroB_encloses _ _),
        scaleIk_encloses M k (hcat_encloses (kronT_encloses M h1) (kronT_encloses M h2)) hp1,
        hcat_encloses (zeroB_encloses _ _) (kronT_encloses M hb2)⟩, modes_props hb hc size hk⟩
    · exact absurd (e.symm.trans hp) (by simp)
  · have k0 : k = 0 := not_not.1 hk
    obtain ⟨t, ht, e⟩ := returned
    have e : out = .inr t := e
    refine ⟨fun p hp => ?_, fun p hp => ?_, counts⟩
    · exact absurd (e.symm.trans hp) (by simp)
    · have tp : t = p := Sum.inr.inj (e.symm.trans hp)
      subst tp
      obtain ⟨a, ha, theta, htheta, x, hx, y, hy, et⟩ := ht
      have et : t = ⟨hcat (hcat a (zeroB _ (q * 1))) (zeroB _ (mTheta q axis * (q + 1))),
          hcat (zeroB _ (q * q + q * 1)) theta, hcat (hcat x y) (zeroB _ (mTheta q axis * (q + 1)))⟩ := et
      subst et
      refine ⟨k0, ⟨hcat_encloses (hcat_encloses (kronT_encloses M ha) (zeroB_encloses _ _)) (zeroB_encloses _ _),
        hcat_encloses (zeroB_encloses _ _) (kronT_encloses M htheta),
        hcat_encloses (hcat_encloses (kronT_encloses M hx) (kronT_encloses M hy)) (zeroB_encloses _ _)⟩,
        k0 ▸ zero_props hb hc size axis, fun _ => zero_axis hb size⟩

/-! #### The assumptions can be met, and then there is a result -/

/-- The basis `x^j / j!` satisfies the assumptions. -/
lemma exampleBasis :
    IsBasis (N := 4) (fun j => C ((j.factorial : ℝ)⁻¹) * Polynomial.X ^ j)
      (Matrix.of fun i j => if i.val = j.val + 1 then ((i.val : ℕ) : ℝ) else 0)
      (Matrix.of fun i j => if i.val + 1 = j.val then 1 else 0) := by
  refine ⟨fun j _ => ?_, fun j => ?_, fun j hj => ?_, fun i j h => ?_, fun i j h => ?_⟩
  · exact Polynomial.degree_C_mul_X_pow j (inv_ne_zero (Nat.cast_ne_zero.2 j.factorial_ne_zero))
  · fin_cases j <;>
      simp [Fin.sum_univ_four, Nat.factorial] <;> norm_num
    all_goals
      refine Polynomial.funext fun x => ?_
      simp
      try ring
  · have key : ∀ n : ℕ, Polynomial.X * (C ((n.factorial : ℝ)⁻¹) * Polynomial.X ^ n) =
        C (((n + 1 : ℕ)) : ℝ) * (C (((n + 1).factorial : ℝ)⁻¹) * Polynomial.X ^ (n + 1)) := by
      intro n
      have h : ((n.factorial : ℝ))⁻¹ = ((n + 1 : ℕ) : ℝ) * (((n + 1).factorial : ℝ))⁻¹ := by
        rw [Nat.factorial_succ, Nat.cast_mul]
        have : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
        have : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n.succ_ne_zero
        field_simp
      rw [h, map_mul]
      ring
    fin_cases j
    · simp [Fin.sum_univ_four]
    · simpa [Fin.sum_univ_four] using key 1
    · simpa [Fin.sum_univ_four] using key 2
    · exact absurd hj (by decide)
  · have : ¬ i.val + 1 = j.val := by have : j.val ≤ i.val := h; omega
    simp [this]
  · have : ¬ i.val = j.val + 1 := by omega
    simp [this]

/-- A table of small whole numbers exists. -/
lemma tableOf_exists (M : ArithModel) {m n : ℕ} (x : Matrix (Fin m) (Fin n) ℝ)
    (whole : ∀ i j, ∃ z : ℤ, |z| ≤ 100 ∧ x i j = z) : ∃ P, P ∈ tableOf M x := by
  have float : ∀ i j, IsFloat64 (x i j) := fun i j => by
    obtain ⟨z, hz, e⟩ := whole i j
    rw [e]
    exact isFloat64_int (hz.trans (by norm_num))
  let A : Fin m → Fin n → Arb := fun i j => ⟨x i j, 0, le_rfl⟩
  have mem : ∀ i j, (A i j).Contains (x i j) := fun i j => by
    change |x i j - x i j| ≤ (0 : ℝ)
    rw [sub_self, abs_zero]
  obtain ⟨P, hP⟩ := BallBackend.table.exists_result M A (fun i j => ⟨rfl, float i j⟩)
  exact ⟨P, A, mem, hP⟩

/-- The integer entries: a matrix all of whose entries are whole numbers of size at most `s`. -/
def Small {m n : ℕ} (s : ℤ) (x : Matrix (Fin m) (Fin n) ℝ) : Prop := ∀ i j, ∃ z : ℤ, |z| ≤ s ∧ x i j = z

lemma kronT_exists (M : ArithModel) {m n p q : ℕ} {x : Matrix (Fin m) (Fin n) ℝ} {y : Matrix (Fin p) (Fin q) ℝ}
    (hx : Small 100 x) (hy : Small 100 y) : ∃ P, P ∈ kronT M x y := by
  obtain ⟨A, hA⟩ := tableOf_exists M x hx
  obtain ⟨B, hB⟩ := tableOf_exists M y hy
  exact ⟨fun I J => BallOf.mul M (k₁ := .real) (k₂ := .real)
      (A (finProdFinEquiv.symm I).1 (finProdFinEquiv.symm J).1)
      (B (finProdFinEquiv.symm I).2 (finProdFinEquiv.symm J).2), A, hA, B, hB, fun _ _ => Or.inl rfl⟩

lemma scaleIk_exists (M : ArithModel) {k : ℤ} (hk : k ≠ 0) {m n : ℕ} (th : BallMat .real m n) :
    ∃ P, P ∈ scaleIk M k th := by
  unfold scaleIk
  split_ifs with h1 h2
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · have small : |(((1 / (k : ℚ) : ℚ)) : ℝ)| ≤ omegaMax := by
      have one : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
      refine le_trans ?_ (le_trans one_le_two two_le_omegaMax)
      push_cast
      rw [abs_div, abs_one]
      exact (div_le_one (lt_of_lt_of_le one_pos one)).2 one
    obtain ⟨c, hc⟩ := arith.balls.exists_rational_to_ball M (1 / (k : ℚ)) (lit_val M small).1
    exact ⟨fun i j => BallOf.timesI (k := .real) (BallOf.mul M (k₁ := .real) (k₂ := .real) (th i j) c),
      c, hc, fun _ _ => Or.inl rfl⟩

/-- With the basis `x^j / j!`, `q = 2` and any `k`, all assumptions of `_tests.contract` hold and the call has a
result. -/
theorem CellGeometry._tests.exists_result (M : ArithModel) (k : ℤ) (axis : Bool) :
    ∃ (R D : Matrix (Fin 4) (Fin 4) ℝ) (b : ℕ → ℝ[X]), IsBasis b R D ∧
      ∃ out, out ∈ CellGeometry._tests M 2 k axis R D D := by
  refine ⟨_, _, _, exampleBasis, ?_⟩
  set R : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => if i.val = j.val + 1 then ((i.val : ℕ) : ℝ) else 0 with hR
  set D : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => if i.val + 1 = j.val then 1 else 0 with hD
  have RD : R * D = Matrix.of fun i j => if i = j then ((i.val : ℕ) : ℝ) else 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hR, hD, Matrix.mul_apply, Fin.sum_univ_four]
  have zeye : ∀ m n, Small 100 (eye m n) := fun m n i j => by
    unfold eye
    split_ifs
    · exact ⟨1, by norm_num, by simp⟩
    · exact ⟨0, by norm_num, by simp⟩
  have zcorner : ∀ (A : Matrix (Fin 4) (Fin 4) ℝ), Small 100 A → ∀ m n, Small 100 (corner A m n) := by
    intro A hA m n i j
    unfold corner ent
    split_ifs
    · exact hA _ _
    · exact ⟨0, by norm_num, by simp⟩
  have zR : Small 100 R := fun i j => by
    refine ⟨if i.val = j.val + 1 then (i.val : ℤ) else 0, ?_, ?_⟩
    · split_ifs
      · have := i.isLt
        rw [abs_of_nonneg (by positivity)]; omega
      · simp
    · simp only [hR, Matrix.of_apply]; split_ifs <;> simp
  have zD : Small 100 D := fun i j => by
    refine ⟨if i.val + 1 = j.val then 1 else 0, by split_ifs <;> norm_num, ?_⟩
    simp only [hD, Matrix.of_apply]; split_ifs <;> simp
  have zRD : ∀ a : ℕ, a ≤ 2 → Small 100 (a • 1 + R * D) := by
    intro a ha i j
    refine ⟨if i = j then (a : ℤ) + i.val else 0, ?_, ?_⟩
    · split_ifs
      · have := i.isLt
        rw [abs_of_nonneg (by positivity)]; omega
      · simp
    · rw [RD, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply]
      split_ifs <;> simp
  have zOne : Small 100 (1 + R * D) := by simpa using zRD 1 (by norm_num)
  have block : Dblock D 2 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Dblock, ent, hD]
  have zanti : Small 100 (antideriv D 2) := by
    intro i j
    unfold antideriv
    refine Fin.cases ?_ (fun i' => ?_) i
    · exact ⟨0, by norm_num, by simp⟩
    · simp only [Fin.cases_succ, block, inv_one, Matrix.one_apply]
      split_ifs
      · exact ⟨1, by norm_num, by simp⟩
      · exact ⟨0, by norm_num, by simp⟩
  unfold CellGeometry._tests
  split_ifs with hk
  · obtain ⟨a, ha⟩ := kronT_exists M (zeye 3 3) (zeye 3 2)
    obtain ⟨b2, hb2⟩ := kronT_exists M (zeye 3 2) (zeye 3 3)
    obtain ⟨t1, h1⟩ := kronT_exists M (zcorner _ zOne 3 3) (zeye 3 2)
    obtain ⟨t2, h2⟩ := kronT_exists M (zcorner _ zR 3 2) (zcorner _ zD 3 3)
    obtain ⟨p1, hp1⟩ := scaleIk_exists M hk (hcat t1 t2)
    exact ⟨_, _, ⟨a, ha, b2, hb2, t1, h1, t2, h2, p1, hp1, rfl⟩, rfl⟩
  · have ztheta : Small 100 (thetaR R 2 axis) := by
      unfold thetaR
      split_ifs
      · exact zcorner _ zR _ _
      · exact zeye _ _
    have zneg : Small 100 (-(corner (2 • 1 + R * D) 3 2)) := by
      intro i j
      obtain ⟨z, hz, e⟩ := zcorner _ (zRD 2 le_rfl) 3 2 i j
      exact ⟨-z, by rwa [abs_neg], by rw [Matrix.neg_apply, e, Int.cast_neg]⟩
    obtain ⟨a, ha⟩ := kronT_exists M (zcorner _ zR 3 2) (zeye 3 2)
    obtain ⟨theta, htheta⟩ := kronT_exists M ztheta (zeye 3 3)
    obtain ⟨x, hx⟩ := kronT_exists M zneg zanti
    obtain ⟨y, hy⟩ := kronT_exists M (zeye 3 2) (zeye 3 1)
    exact ⟨_, _, ⟨a, ha, theta, htheta, x, hx, y, hy, rfl⟩, rfl⟩

end Tests

end cells.cell_geometry

#print axioms cells.cell_geometry.curl_of.contract
#print axioms cells.cell_geometry.CellGeometry.on_r.contract
#print axioms cells.cell_geometry.CellGeometry.on_z.contract
#print axioms cells.cell_geometry.CellGeometry.on_r.exists_result
#print axioms cells.cell_geometry.CellGeometry.on_z.exists_result
#print axioms cells.cell_geometry.geometry.contract
#print axioms cells.cell_geometry.geometry.exists_result
#print axioms cells.cell_geometry.CellGeometry._tests.contract
#print axioms cells.cell_geometry.CellGeometry._tests.exists_result
