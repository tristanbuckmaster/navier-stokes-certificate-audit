import Audit.Common.Cells
import Audit.Common.BallExpr
import Audit.Common.Prog
import Audit.cells.band_closing
import Audit.cells.BandTerms
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# `cells/cell_form.py`: the frame and the helpers that several functions use

Page: `cell_form.md`. The definitions of the functions and their contracts are in `cell_form.lean`.

## The frame (for all functions of this file)

* **Unknowns.** `J` is the number of own modes. Mode `j` has `T j = (y j, ξ j, x j)`: `y j` has length `d j` and is
  inner, `(ξ j, x j)` stands in `v` at the places `P.x j`. The multipliers `u j` stand at the places `P.u j`.
  `modeVec P v y j` is `T j`. Hold and port places are not named here; a writer takes them as a list of places.
* **State.** `Cells.BallForm`: the balls `F`, `Fy j`, `H j` and the lists `touched j`.
* **Exact matrices and value.** `Cells.Form` and `Cells.Form.value`: `v* F v + Σ_j (2 Re y_j* F_j v + y_j* H_j y_j)`.
  The value of the page is `(low E).value`: there `F` is the Hermitian matrix of the lower triangle of `E.F`.
* **A step.** `Adds S S' Δ`: whatever exact matrices `E` the balls of `S` enclose, those of `S'` enclose `E + Δ`.
  Here `Δ` is one exact form, written down in each contract. If `Δ` is Hermitian, the value grows by `Δ.value` and
  `H j` stays Hermitian (`Adds.grows`). Steps compose by `Adds.trans`. Where the page only says "at most" or "at least":
  `AtMost S S' D` and `AtLeast S S' D` (from `Adds` by `Adds.atMost`, `Adds.atLeast`; they compose by `.trans`).
* **Lists.** `S.Clean always`: outside of `touched j` and of `always` (hold and port places), `F j` holds exact zeros.
* **Calls into `arith/` and `cells/band_closing.py`** are the fields of `CellCalls`: `calls.accumulate`,
  `calls.add_into`, `calls.mm`, `calls.hm`, `calls.scale`, `calls.scaleC`, `calls.closing_factor_lazy`, `calls.ports_times`. Each is a set of results
  with what the page of the function concludes. Every definition and contract of this family holds for every
  `CellCalls`. Two of them matter:
  `CellCalls.backend M S fits dispatch smw keepLow step`: the definitions of `arith/backends.lean` and of
  `BandTerms.lean` with one backend object `S` (the program passes one object `ar`). `fits : BackendFits S` says that
  the tables of moduli of the object fit. Supplier: the maker of `ar` and `ModuliPlan.__init__` / `device_struct`
  (`MatrixCallsLow.backendOf_fits` derives it from the lists of `choose_moduli`, for 24 to 124 bits; that the program's
  struct is the Lean one is by reading).
  `CellCalls.anyResult S fits dispatch smw`: every result with the properties of the pages. It meets `CellCalls.Total`:
  each of these calls has a run with the mark off. The `exists_result` theorems assume `CellCalls.Total`, so they are
  about `anyResult`. They show that the assumptions of the contracts can hold together. `Total` is not proved for the
  backend object, so no run of the whole functions with the backend object is shown.
  `short_product_batch` is `arith.MatrixCalls.batch_plain` (`Common/MatrixCallsBatch.lean`).
  `closing_factor` is the definition of `band_closing.lean`, with the object `CellCalls.ar`, `dispatch`, `smw`.
  Every contract below is proved from the properties of these fields.
* **Ball matrices.** Sums, differences, parts, joins and transposes of ball
  matrices round as `balls.cuh` does (`addM`, `negM`) or not at all (`Cells.pick`, `hcat`, `trM`, `toC`).
* **Steps that several functions use:** `fStep` (a block of `F`), `symStep` (a block of `F` and its adjoint),
  `fyStep` (a block of `F j`), `adds_setH` and `adds_addH` (a matrix for `H j`), with their exact terms `fTerm`,
  `symTerm`, `fyTerm`, `gramTerm`, `onH` and the value of each. For `_CellFormPart2.add_pair` the exact term is
  `pairTerm`, for `subtract_square` it is `squareTerm`.
* **More helpers** (at the end): one ball matrix above another (`vcat`), the conjugate without transpose (`conjB`), a
  loop with the mark of the fault word (`loopM`), a matrix with its columns at places (`PortBalls`), and
  `add_row_pair` as its callers use it (`addRowStep`).

`M` is the rounded arithmetic. A mark `true` means that a bit was set in the fault word; then nothing is claimed.
-/

open NSOrbit NSOrbit.KitFloat Common Cells arith.backends
open scoped Matrix

namespace cells.cell_form

open NSOrbit NSOrbit.KitFloat Common Cells arith.backends

open scoped Matrix

variable {n J m p q : ℕ} {d : Fin J → ℕ} {k k₁ k₂ : Kind}

/-! ## The places of the unknowns -/

/-- Where the unknowns of the own modes stand in `v`. -/
structure Places (n J : ℕ) where
  z : Fin J → ℕ
  r : Fin J → ℕ
  x : ∀ j, Fin (z j) → Fin n
  u : ∀ j, Fin (r j) → Fin n

namespace Places

variable (P : Places n J)

/-- All places of all `(ξ j, x j)` and all `u j` are different (`CellForm._offsets`). -/
def Good : Prop := Function.Injective (Sum.elim (fun s : Σ j, Fin (P.z j) => P.x s.1 s.2)
  (fun s : Σ j, Fin (P.r j) => P.u s.1 s.2))

theorem Good.x_injective {P : Places n J} (h : P.Good) (j : Fin J) : Function.Injective (P.x j) := by
  intro a b hab
  have := @h (Sum.inl ⟨j, a⟩) (Sum.inl ⟨j, b⟩) hab
  simpa using this

theorem Good.u_injective {P : Places n J} (h : P.Good) (j : Fin J) : Function.Injective (P.u j) := by
  intro a b hab
  have := @h (Sum.inr ⟨j, a⟩) (Sum.inr ⟨j, b⟩) hab
  simpa using this

/-- The group of places of `(ξ j, x j)`, an entry of a list `t`. -/
def xs (j : Fin J) : Finset (Fin n) := Finset.univ.image (P.x j)

/-- The group of places of `u j`. -/
def us (j : Fin J) : Finset (Fin n) := Finset.univ.image (P.u j)

/-- One mode with one place for `(ξ, x)` and one row: the assumption `Good` can hold. -/
example : (⟨fun _ => 1, fun _ => 1, fun _ _ => 0, fun _ _ => 1⟩ : Places 2 1).Good := by
  unfold Places.Good
  decide

end Places

/-- `T j = (y j, ξ j, x j)`. -/
def modeVec (P : Places n J) (v : Fin n → ℂ) (y : ∀ j, Fin (d j) → ℂ) (j : Fin J) : Fin (d j + P.z j) → ℂ :=
  Fin.append (y j) (v ∘ P.x j)

/-- A list `t j` with more places. -/
def addList (t : Fin J → Finset (Fin n)) (j : Fin J) (s : Finset (Fin n)) : Fin J → Finset (Fin n) :=
  Function.update t j (t j ∪ s)

theorem subset_addList (t : Fin J → Finset (Fin n)) (j : Fin J) (s : Finset (Fin n)) (i : Fin J) :
    t i ⊆ addList t j s i := by
  unfold addList
  rcases eq_or_ne i j with rfl | h
  · rw [Function.update_self]; exact Finset.subset_union_left
  · rw [Function.update_of_ne h]

theorem mem_addList_self (t : Fin J → Finset (Fin n)) (j : Fin J) {s : Finset (Fin n)} {c : Fin n} (h : c ∈ s) :
    c ∈ addList t j s j := by
  rw [addList, Function.update_self]; exact Finset.mem_union_right _ h

/-! ## Exact forms -/

theorem form_ext {a b : Form n J d} (h1 : a.F = b.F) (h2 : a.Fy = b.Fy) (h3 : a.H = b.H) : a = b := by
  cases a; cases b; simp_all

@[simp] theorem add_F (a b : Form n J d) : (a + b).F = a.F + b.F := rfl

@[simp] theorem add_Fy (a b : Form n J d) (j : Fin J) : (a + b).Fy j = a.Fy j + b.Fy j := rfl

@[simp] theorem add_H (a b : Form n J d) (j : Fin J) : (a + b).H j = a.H j + b.H j := rfl

@[simp] theorem zero_F : (0 : Form n J d).F = 0 := rfl

@[simp] theorem zero_Fy (j : Fin J) : (0 : Form n J d).Fy j = 0 := rfl

@[simp] theorem zero_H (j : Fin J) : (0 : Form n J d).H j = 0 := rfl

instance : AddCommMonoid (Form n J d) where
  add := (· + ·)
  zero := 0
  add_assoc a b c := form_ext (add_assoc _ _ _) (funext fun _ => add_assoc _ _ _) (funext fun _ => add_assoc _ _ _)
  zero_add a := form_ext (zero_add _) (funext fun _ => zero_add _) (funext fun _ => zero_add _)
  add_zero a := form_ext (add_zero _) (funext fun _ => add_zero _) (funext fun _ => add_zero _)
  add_comm a b := form_ext (add_comm _ _) (funext fun _ => add_comm _ _) (funext fun _ => add_comm _ _)
  nsmul := nsmulRec

theorem value_add (a b : Form n J d) (v : Fin n → ℂ) (y : ∀ j, Fin (d j) → ℂ) :
    (a + b).value v y = a.value v y + b.value v y := by
  simp only [Form.value, qf, add_F, add_Fy, add_H, Matrix.add_mulVec, dotProduct_add, Complex.add_re, mul_add,
    Finset.sum_add_distrib]
  ring

theorem value_sum {ι : Type} (s : Finset ι) (a : ι → Form n J d) (v : Fin n → ℂ) (y : ∀ j, Fin (d j) → ℂ) :
    (∑ i ∈ s, a i).value v y = ∑ i ∈ s, (a i).value v y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Form.value_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, value_add, ih]

/-- `F` and every `H j` are Hermitian. -/
def Herm (E : Form n J d) : Prop := E.F.IsHermitian ∧ ∀ j, (E.H j).IsHermitian

theorem Herm.zero : Herm (0 : Form n J d) := ⟨Matrix.isHermitian_zero, fun _ => Matrix.isHermitian_zero⟩

theorem Herm.add {a b : Form n J d} (ha : Herm a) (hb : Herm b) : Herm (a + b) :=
  ⟨ha.1.add hb.1, fun j => (ha.2 j).add (hb.2 j)⟩

theorem Herm.sum {ι : Type} (s : Finset ι) {a : ι → Form n J d} (h : ∀ i ∈ s, Herm (a i)) : Herm (∑ i ∈ s, a i) :=
  Finset.sum_induction a Herm (fun _ _ => Herm.add) Herm.zero h

theorem herm_smul {A : Matrix (Fin n) (Fin n) ℂ} (h : A.IsHermitian) {c : ℂ} (hc : star c = c) :
    (c • A).IsHermitian := by
  change (c • A)ᴴ = c • A
  rw [Matrix.conjTranspose_smul, h.eq, hc]

/-- A term that stands only in `F j`. -/
def onFy (j : Fin J) (G : Matrix (Fin (d j)) (Fin n) ℂ) : Form n J d := ⟨0, Pi.single j G, fun _ => 0⟩

/-- A term that stands only in `H j`. -/
def onH (j : Fin J) (K : Matrix (Fin (d j)) (Fin (d j)) ℂ) : Form n J d := ⟨0, fun _ => 0, Pi.single j K⟩

theorem value_onlyF (X : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) (y : ∀ j, Fin (d j) → ℂ) :
    (Form.onlyF X : Form n J d).value v y = qf X v := by
  simp [Form.value, Form.onlyF, qf]

theorem value_onFy (j : Fin J) (G : Matrix (Fin (d j)) (Fin n) ℂ) (v : Fin n → ℂ) (y : ∀ j, Fin (d j) → ℂ) :
    (onFy j G).value v y = 2 * (star (y j) ⬝ᵥ (G *ᵥ v)).re := by
  unfold Form.value onFy
  rw [Finset.sum_eq_single j]
  · simp [qf]
  · intro i _ h; simp [Pi.single_eq_of_ne h, qf]
  · simp

theorem value_onH (j : Fin J) (K : Matrix (Fin (d j)) (Fin (d j)) ℂ) (v : Fin n → ℂ) (y : ∀ j, Fin (d j) → ℂ) :
    (onH j K).value v y = qf K (y j) := by
  unfold Form.value onH
  rw [Finset.sum_eq_single j]
  · simp [qf]
  · intro i _ h; simp [Pi.single_eq_of_ne h, qf]
  · simp

theorem Herm.onFy (j : Fin J) (G : Matrix (Fin (d j)) (Fin n) ℂ) : Herm (cell_form.onFy j G) :=
  ⟨Matrix.isHermitian_zero, fun _ => Matrix.isHermitian_zero⟩

theorem Herm.onH (j : Fin J) {K : Matrix (Fin (d j)) (Fin (d j)) ℂ} (h : K.IsHermitian) :
    Herm (cell_form.onH (n := n) j K) := by
  refine ⟨Matrix.isHermitian_zero, fun i => ?_⟩
  change (Pi.single (M := fun i => Matrix (Fin (d i)) (Fin (d i)) ℂ) j K i).IsHermitian
  rcases eq_or_ne i j with rfl | hij
  · rwa [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hij]; exact Matrix.isHermitian_zero

/-! ## The triangle of `F` that counts

`F` stands for the Hermitian matrix of its lower triangle (page). The functions that have a contract here add to both
triangles, so `Adds` speaks of every entry. But two places of the program write the lower triangle only (the loading
of part A, and `cells/band_closing.py`). Afterwards the balls of `F` need not enclose any Hermitian matrix. So the
value is read through `low`, and no statement below asks the exact `F` to be Hermitian. -/

/-- The form that the elimination reads: `F` is replaced by the Hermitian matrix of its lower triangle. -/
noncomputable def low (E : Form n J d) : Form n J d := { E with F := Cells.herm E.F }

theorem herm_add (A : Matrix (Fin n) (Fin n) ℂ) {B : Matrix (Fin n) (Fin n) ℂ} (hB : B.IsHermitian) :
    Cells.herm (A + B) = Cells.herm A + B := by
  ext i j
  simp only [Cells.herm, Matrix.add_apply]
  split_ifs with h1 h2
  · rfl
  · rw [star_add, hB.apply i j]
  · obtain rfl : i = j := le_antisymm (not_lt.1 h1) (not_lt.1 h2)
    have d : ((B i i).re : ℂ) = B i i := Complex.conj_eq_iff_re.1 (hB.apply i i)
    rw [Complex.add_re, Complex.ofReal_add, d]

theorem low_add (E : Form n J d) {Δ : Form n J d} (h : Δ.F.IsHermitian) : low (E + Δ) = low E + Δ :=
  form_ext (herm_add E.F h) rfl rfl

/-- On a Hermitian `F` nothing changes. -/
theorem low_of_herm {E : Form n J d} (h : E.F.IsHermitian) : low E = E :=
  form_ext (Cells.herm_of_isHermitian h) rfl rfl

/-! ## Products with a vector -/

/-- The square of the norm. -/
noncomputable def sq (z : Fin m → ℂ) : ℝ := ∑ i, Complex.normSq (z i)

theorem re_dot_self (z : Fin m → ℂ) : (star z ⬝ᵥ z).re = sq z := by
  simp [dotProduct, sq, Complex.normSq_apply, Complex.mul_re]

theorem dot_conjTranspose (X : Matrix (Fin p) (Fin q) ℂ) (a : Fin q → ℂ) (b : Fin p → ℂ) :
    star a ⬝ᵥ (Xᴴ *ᵥ b) = star (star b ⬝ᵥ (X *ᵥ a)) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, Matrix.star_dotProduct]

theorem dot_gram (A : Matrix (Fin m) (Fin p) ℂ) (B : Matrix (Fin m) (Fin q) ℂ) (a : Fin p → ℂ) (b : Fin q → ℂ) :
    star a ⬝ᵥ ((Aᴴ * B) *ᵥ b) = star (A *ᵥ a) ⬝ᵥ (B *ᵥ b) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]

theorem qf_gram (X : Matrix (Fin m) (Fin n) ℂ) (v : Fin n → ℂ) : qf (Xᴴ * X) v = sq (X *ᵥ v) := by
  rw [qf, dot_gram, re_dot_self]

theorem qf_add_adjoint (A : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    qf (A + Aᴴ) v = 2 * (star v ⬝ᵥ (A *ᵥ v)).re := by
  unfold qf
  rw [Matrix.add_mulVec, dotProduct_add, dot_conjTranspose, Complex.add_re, Complex.star_def, Complex.conj_re]
  ring

theorem re_ratCast_mul (f : ℚ) (z : ℂ) : ((f : ℂ) * z).re = (f : ℝ) * z.re := by
  rw [← Complex.ofReal_ratCast, Complex.re_ofReal_mul]

theorem qf_smul (f : ℚ) (A : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) : qf ((f : ℂ) • A) v = (f : ℝ) * qf A v := by
  unfold qf
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, re_ratCast_mul]

theorem sel_id : sel (id : Fin n → Fin n) = 1 := by simp [sel]

theorem sel_adjoint_dot (a : Fin p → Fin n) (v : Fin n → ℂ) (w : Fin p → ℂ) :
    star v ⬝ᵥ ((sel a)ᴴ *ᵥ w) = star (v ∘ a) ⬝ᵥ w := by
  rw [dot_conjTranspose, sel_mulVec, ← Matrix.star_dotProduct]

/-- A block put at the rows `a` and columns `b`, between two vectors. -/
theorem dot_scatter (a : Fin p → Fin m) (b : Fin q → Fin n) (X : Matrix (Fin p) (Fin q) ℂ) (u : Fin m → ℂ)
    (w : Fin n → ℂ) : star u ⬝ᵥ (scatter a b X *ᵥ w) = star (u ∘ a) ⬝ᵥ (X *ᵥ (w ∘ b)) := by
  unfold scatter
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, sel_mulVec, sel_adjoint_dot]

theorem scatter_adjoint (a : Fin p → Fin m) (b : Fin q → Fin n) (X : Matrix (Fin p) (Fin q) ℂ) :
    (scatter a b X)ᴴ = scatter b a Xᴴ := by
  simp [scatter, Matrix.mul_assoc]

theorem scatter_apply (a : Fin p → Fin m) (b : Fin q → Fin n) (X : Matrix (Fin p) (Fin q) ℂ) (r : Fin m)
    (c : Fin n) : scatter a b X r c = ∑ i, ∑ j, if a i = r ∧ b j = c then X i j else 0 := by
  unfold scatter
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h1 : a i = r <;> by_cases h2 : b j = c <;> simp [sel, Matrix.one_apply, h1, h2]

theorem scatter_outside (a : Fin p → Fin m) (b : Fin q → Fin n) (X : Matrix (Fin p) (Fin q) ℂ) {r : Fin m}
    {c : Fin n} (h : r ∉ Set.range a ∨ c ∉ Set.range b) : scatter a b X r c = 0 := by
  rw [scatter_apply]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => if_neg fun e => ?_
  rcases h with h | h
  · exact h ⟨i, e.1⟩
  · exact h ⟨j, e.2⟩

/-- A part of the columns, `e`, put at their places: the other columns get 0. -/
theorem scatter_part (a : Fin p → Fin m) (b : Fin q → Fin n) (X : Matrix (Fin p) (Fin q) ℂ) {s : ℕ}
    (e : Fin s → Fin q) (he : Function.Injective e) [DecidablePred (· ∈ Set.range e)] :
    scatter a (b ∘ e) (X.submatrix id e) =
      scatter a b (Matrix.of fun i j => if j ∈ Set.range e then X i j else 0) := by
  ext r c
  rw [scatter_apply, scatter_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : Finset.univ.filter (· ∈ Set.range e) = Finset.univ.image e := by ext; simp
  calc ∑ j : Fin s, (if a i = r ∧ (b ∘ e) j = c then X.submatrix id e i j else 0)
      = ∑ j ∈ Finset.univ.image e, (if a i = r ∧ b j = c then X i j else 0) := by
        rw [Finset.sum_image fun _ _ _ _ h => he h]; rfl
    _ = _ := by
        rw [← this, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : j ∈ Set.range e
        · simp only [if_pos h, Matrix.of_apply]
        · simp only [if_neg h, Matrix.of_apply, ite_self]

/-- The two parts of `T` in a form `T_i* Y T_j`. -/
theorem dot_append {a b c e : ℕ} (Y : Matrix (Fin (a + b)) (Fin (c + e)) ℂ) (s : Fin a → ℂ) (t : Fin b → ℂ)
    (g : Fin c → ℂ) (h : Fin e → ℂ) :
    star (Fin.append s t) ⬝ᵥ (Y *ᵥ Fin.append g h) =
      star s ⬝ᵥ (Y.submatrix (Fin.castAdd b) (Fin.castAdd e) *ᵥ g) +
      star s ⬝ᵥ (Y.submatrix (Fin.castAdd b) (Fin.natAdd c) *ᵥ h) +
      star t ⬝ᵥ (Y.submatrix (Fin.natAdd a) (Fin.castAdd e) *ᵥ g) +
      star t ⬝ᵥ (Y.submatrix (Fin.natAdd a) (Fin.natAdd c) *ᵥ h) := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_add, Pi.star_apply, Fin.append_left, Fin.append_right,
    Matrix.submatrix_apply, mul_add, Finset.sum_add_distrib]
  ring

/-! ## Ball matrices: sums, joins -/

/-- The sum of two ball matrices, rounded as `ball_add`. -/
noncomputable def addM (M : ArithModel) (A : BallMat k₁ m n) (B : BallMat k₂ m n) : BallMat (Kind.join k₁ k₂) m n :=
  fun i j => BallOf.add M (A i j) (B i j)

/-- The negative, no rounding. -/
noncomputable def negM (A : BallMat k m n) : BallMat k m n := fun i j => BallOf.neg (A i j)

/-- As complex balls, no rounding. -/
noncomputable def toC (A : BallMat k m n) : BallMat .complex m n := fun i j => BallOf.toComplex (A i j)

/-- The transpose, without conjugation. -/
def trM (A : BallMat k m n) : BallMat k n m := fun i j => A j i

/-- Two ball matrices side by side. -/
def hcat (A : BallMat k m p) (B : BallMat k m q) : BallMat k m (p + q) := fun i => Fin.append (A i) (B i)

/-- Two matrices side by side. -/
def hcatM (X : Matrix (Fin m) (Fin p) ℂ) (Y : Matrix (Fin m) (Fin q) ℂ) : Matrix (Fin m) (Fin (p + q)) ℂ :=
  Matrix.of fun i => Fin.append (X i) (Y i)

theorem addM_encloses (M : ArithModel) {A : BallMat k₁ m n} {B : BallMat k₂ m n} {X Y : Matrix (Fin m) (Fin n) ℂ}
    (hA : EnclosesMat A X) (hB : EnclosesMat B Y) : EnclosesMat (addM M A B) (X + Y) :=
  fun i j => BallOf.add_encloses M (hA i j) (hB i j)

/-- The sum of two complex ball matrices. -/
noncomputable def addC (M : ArithModel) (A B : BallMat .complex m n) : BallMat .complex m n := addM M A B

theorem addC_encloses (M : ArithModel) {A B : BallMat .complex m n} {X Y : Matrix (Fin m) (Fin n) ℂ}
    (hA : EnclosesMat A X) (hB : EnclosesMat B Y) : EnclosesMat (addC M A B) (X + Y) := addM_encloses M hA hB

theorem negM_encloses {A : BallMat k m n} {X : Matrix (Fin m) (Fin n) ℂ} (hA : EnclosesMat A X) :
    EnclosesMat (negM A) (-X) := fun i j => BallOf.neg_encloses (hA i j)

theorem toC_encloses {A : BallMat k m n} {X : Matrix (Fin m) (Fin n) ℂ} (hA : EnclosesMat A X) :
    EnclosesMat (toC A) X := fun i j => BallOf.toComplex_encloses (hA i j)

theorem trM_encloses {A : BallMat k m n} {X : Matrix (Fin m) (Fin n) ℂ} (hA : EnclosesMat A X) :
    EnclosesMat (trM A) Xᵀ := fun i j => hA j i

theorem hcat_encloses {A : BallMat k m p} {B : BallMat k m q} {X : Matrix (Fin m) (Fin p) ℂ}
    {Y : Matrix (Fin m) (Fin q) ℂ} (hA : EnclosesMat A X) (hB : EnclosesMat B Y) :
    EnclosesMat (hcat A B) (hcatM X Y) := by
  intro i j
  refine Fin.addCases (fun a => ?_) (fun b => ?_) j
  · simpa only [hcat, hcatM, Matrix.of_apply, Fin.append_left] using hA i a
  · simpa only [hcat, hcatM, Matrix.of_apply, Fin.append_right] using hB i b

theorem hcatM_mulVec (X : Matrix (Fin m) (Fin p) ℂ) (Y : Matrix (Fin m) (Fin q) ℂ) (a : Fin p → ℂ) (b : Fin q → ℂ) :
    hcatM X Y *ᵥ Fin.append a b = X *ᵥ a + Y *ᵥ b := by
  funext i
  simp only [hcatM, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    Pi.add_apply]

/-! ## The calls into `arith/` and `cells/band_closing.py` -/

open scoped ComplexOrder in
/-- The calls of this family of files, each as a set of results with what the page of the function concludes. `ar`,
`dispatch`, `smw` are the backend object that `closing_factor` receives, and `fits` the assumption on its tables. -/
class CellCalls where
  ar : arith.MatrixCallsLong.Backend
  fits : arith.MatrixCallsLong.BackendFits ar
  dispatch : Bool
  smw : ℕ
  /-- `ar.accumulate` (`arith/balls.py`). With `adjoint` the caller passes `BallBackend.adjoint X`. -/
  accumulate : {m n p q : ℕ} → {k : Kind} → BallMat .complex m n → (Fin p → Fin m) → (Fin q → Fin n) →
    BallMat k p q → ℚ → Prog (BallMat .complex m n × Bool)
  accumulate_ok : ∀ {m n p q : ℕ} {k : Kind} (T : BallMat .complex m n) (a : Fin p → Fin m) (b : Fin q → Fin n)
    (X : BallMat k p q) (f : ℚ) (out : BallMat .complex m n × Bool), out ∈ accumulate T a b X f →
    out.2 = false → Function.Injective a → Function.Injective b →
    (∀ i j, (i ∉ Set.range a ∨ j ∉ Set.range b) → out.1 i j = T i j) ∧
    ∀ Y Z, EnclosesMat T Y → EnclosesMat X Z → EnclosesMat out.1 (Y + (f : ℂ) • scatter a b Z)
  /-- `ar.add_into` (`arith/backends.py`): `X` is added to the listed block. The property is that of the contract
  `BallBackend.add_into.contract` (`arith/backends.lean`), for a complex matrix. -/
  add_into : {m n p q : ℕ} → {k : Kind} → BallMat .complex m n → (Fin p → Fin m) → (Fin q → Fin n) →
    BallMat k p q → Prog (BallMat .complex m n × Bool)
  add_into_ok : ∀ {m n p q : ℕ} {k : Kind} (T : BallMat .complex m n) (a : Fin p → Fin m) (b : Fin q → Fin n)
    (X : BallMat k p q) (out : BallMat .complex m n × Bool), out ∈ add_into T a b X →
    out.2 = false → Function.Injective a → Function.Injective b →
    (∀ i j, (i ∉ Set.range a ∨ j ∉ Set.range b) → out.1 i j = T i j) ∧
    ∀ Y Z, EnclosesMat T Y → EnclosesMat X Z → EnclosesMat out.1 (Y + ((1 : ℚ) : ℂ) • scatter a b Z)
  /-- `ar.mm`: `A B`. -/
  mm : {m p q : ℕ} → {k₁ k₂ : Kind} → BallMat k₁ m p → BallMat k₂ p q → Prog (BallMat (Kind.join k₁ k₂) m q × Bool)
  mm_ok : ∀ {m p q : ℕ} {k₁ k₂ : Kind} (A : BallMat k₁ m p) (B : BallMat k₂ p q)
    (out : BallMat (Kind.join k₁ k₂) m q × Bool), out ∈ mm A B → out.2 = false →
    ∀ X Y, EnclosesMat A X → EnclosesMat B Y → EnclosesMat out.1 (X * Y)
  /-- `ar.hm`: `A* B`. -/
  hm : {p m q : ℕ} → {k₁ k₂ : Kind} → BallMat k₁ p m → BallMat k₂ p q → Prog (BallMat (Kind.join k₁ k₂) m q × Bool)
  hm_ok : ∀ {p m q : ℕ} {k₁ k₂ : Kind} (A : BallMat k₁ p m) (B : BallMat k₂ p q)
    (out : BallMat (Kind.join k₁ k₂) m q × Bool), out ∈ hm A B → out.2 = false →
    ∀ X Y, EnclosesMat A X → EnclosesMat B Y → EnclosesMat out.1 (Xᴴ * Y)
  /-- `ar.scale` with a real factor. -/
  scale : {m n : ℕ} → {k : Kind} → ℚ → BallMat k m n → Prog (BallMat k m n)
  scale_ok : ∀ {m n : ℕ} {k : Kind} (f : ℚ) (A : BallMat k m n) (out : BallMat k m n), out ∈ scale f A →
    ∀ X, EnclosesMat A X → EnclosesMat out ((f : ℂ) • X)
  /-- `ar.scale` with a complex factor. -/
  scaleC : {m n : ℕ} → {k : Kind} → ℂ → BallMat k m n → Prog (BallMat .complex m n)
  scaleC_ok : ∀ {m n : ℕ} {k : Kind} (c : ℂ) (A : BallMat k m n) (out : BallMat .complex m n), out ∈ scaleC c A →
    ∀ X, EnclosesMat A X → EnclosesMat out (c • X)
  /-- `closing_factor_lazy` of `cells/band_closing.py` (lines 55-65): without a report `L` is one exact matrix with
  radius 0; if `G` encloses an `X` as the page assumes, a finite `eps` is `≥ 0`, and if moreover `eps < 1`, then `X` is
  positive definite and `z* X⁻¹ z ≤ |L z|² / (1 - eps)`. Nothing is tested here; `close_sources` tests `eps` later. -/
  closing_factor_lazy : {R : ℕ} → BallMat .complex R R → Prog (BallMat .complex R R × Float64Val × Bool)
  closing_factor_lazy_ok : ∀ {R : ℕ} (G : BallMat .complex R R) (out : BallMat .complex R R × Float64Val × Bool),
    out ∈ closing_factor_lazy G → out.2.2 = false → ∃ a : Arr .complex R R, out.1 = BallBackend.data a ∧
      ∀ X, EnclosesMat G X → ((∀ i j, (G i j).hi.IsFin) → X.IsHermitian) → R ≤ 2 ^ 20 →
        (out.2.1.IsFin → 0 ≤ out.2.1.val) ∧
        (out.2.1.IsFin → out.2.1.val < 1 → X.PosDef ∧ ∀ z, qf X⁻¹ z ≤ sq (a.exact *ᵥ z) / (1 - out.2.1.val))
  /-- `ports_times` of `cells/band_closing.py` (lines 532-546): `A a` is the block of columns of mode `a`, `W a` its port
  matrix (zero balls if it has none). The result encloses `Σ_a A_a W_a`. -/
  ports_times : {m R p : ℕ} → {N : Fin m → ℕ} → (∀ a, BallMat .complex R (N a)) → (∀ a, BallMat .complex (N a) p) →
    Prog (BallMat .complex R p × Bool)
  ports_times_ok : ∀ {m R p : ℕ} {N : Fin m → ℕ} (A : ∀ a, BallMat .complex R (N a))
    (W : ∀ a, BallMat .complex (N a) p) (out : BallMat .complex R p × Bool), out ∈ ports_times A W → out.2 = false →
    ∀ (X : ∀ a, Matrix (Fin R) (Fin (N a)) ℂ) (Y : ∀ a, Matrix (Fin (N a)) (Fin p) ℂ),
      (∀ a, EnclosesMat (A a) (X a)) → (∀ a, EnclosesMat (W a) (Y a)) → EnclosesMat out.1 (∑ a, X a * Y a)

/-- Each call has a run with the mark off. Used only for the `exists_result` theorems. -/
class CellCalls.Total [CellCalls] : Prop where
  accumulate : ∀ {m n p q : ℕ} {k : Kind} (T : BallMat .complex m n) (a : Fin p → Fin m) (b : Fin q → Fin n)
    (X : BallMat k p q) (f : ℚ), ∃ T', (T', false) ∈ CellCalls.accumulate T a b X f
  add_into : ∀ {m n p q : ℕ} {k : Kind} (T : BallMat .complex m n) (a : Fin p → Fin m) (b : Fin q → Fin n)
    (X : BallMat k p q), ∃ T', (T', false) ∈ CellCalls.add_into T a b X
  mm : ∀ {m p q : ℕ} {k₁ k₂ : Kind} (A : BallMat k₁ m p) (B : BallMat k₂ p q), ∃ P, (P, false) ∈ CellCalls.mm A B
  hm : ∀ {p m q : ℕ} {k₁ k₂ : Kind} (A : BallMat k₁ p m) (B : BallMat k₂ p q), ∃ P, (P, false) ∈ CellCalls.hm A B
  scale : ∀ {m n : ℕ} {k : Kind} (f : ℚ) (A : BallMat k m n), ∃ B, B ∈ CellCalls.scale f A
  scaleC : ∀ {m n : ℕ} {k : Kind} (c : ℂ) (A : BallMat k m n), ∃ B, B ∈ CellCalls.scaleC c A
  closing_factor_lazy : ∀ {R : ℕ} (G : BallMat .complex R R), ∃ L eps, (L, eps, false) ∈ CellCalls.closing_factor_lazy G
  ports_times : ∀ {m R p : ℕ} {N : Fin m → ℕ} (A : ∀ a, BallMat .complex R (N a))
    (W : ∀ a, BallMat .complex (N a) p), ∃ P, (P, false) ∈ CellCalls.ports_times A W

open scoped ComplexOrder in
/-- Every result that the pages allow. `closing_factor` still receives the object `S`. -/
@[reducible] def CellCalls.anyResult (S : arith.MatrixCallsLong.Backend) (fits : arith.MatrixCallsLong.BackendFits S)
    (dispatch : Bool) (smw : ℕ) : CellCalls where
  ar := S
  fits := fits
  dispatch := dispatch
  smw := smw
  accumulate T a b X f := Prog.any fun out => out.2 = false → Function.Injective a → Function.Injective b →
    (∀ i j, (i ∉ Set.range a ∨ j ∉ Set.range b) → out.1 i j = T i j) ∧
    ∀ Y Z, EnclosesMat T Y → EnclosesMat X Z → EnclosesMat out.1 (Y + (f : ℂ) • scatter a b Z)
  accumulate_ok _ _ _ _ _ _ h := h
  add_into T a b X := Prog.any fun out => out.2 = false → Function.Injective a → Function.Injective b →
    (∀ i j, (i ∉ Set.range a ∨ j ∉ Set.range b) → out.1 i j = T i j) ∧
    ∀ Y Z, EnclosesMat T Y → EnclosesMat X Z → EnclosesMat out.1 (Y + ((1 : ℚ) : ℂ) • scatter a b Z)
  add_into_ok _ _ _ _ _ h := h
  mm A B := Prog.any fun out => out.2 = false → ∀ X Y, EnclosesMat A X → EnclosesMat B Y → EnclosesMat out.1 (X * Y)
  mm_ok _ _ _ h := h
  hm A B := Prog.any fun out => out.2 = false → ∀ X Y, EnclosesMat A X → EnclosesMat B Y → EnclosesMat out.1 (Xᴴ * Y)
  hm_ok _ _ _ h := h
  scale f A := Prog.any fun out => ∀ X, EnclosesMat A X → EnclosesMat out ((f : ℂ) • X)
  scale_ok _ _ _ h := h
  scaleC c A := Prog.any fun out => ∀ X, EnclosesMat A X → EnclosesMat out (c • X)
  scaleC_ok _ _ _ h := h
  closing_factor_lazy G := Prog.any fun out => out.2.2 = false → ∃ a, out.1 = BallBackend.data a ∧
    ∀ X, EnclosesMat G X → ((∀ i j, (G i j).hi.IsFin) → X.IsHermitian) → _ ≤ 2 ^ 20 →
      (out.2.1.IsFin → 0 ≤ out.2.1.val) ∧
      (out.2.1.IsFin → out.2.1.val < 1 → X.PosDef ∧ ∀ z, qf X⁻¹ z ≤ sq (a.exact *ᵥ z) / (1 - out.2.1.val))
  closing_factor_lazy_ok _ _ h := h
  ports_times {_ _ _ N} A W := Prog.any fun out => out.2 = false → ∀ (X : ∀ a, Matrix (Fin _) (Fin (N a)) ℂ)
    (Y : ∀ a, Matrix (Fin (N a)) (Fin _) ℂ), (∀ a, EnclosesMat (A a) (X a)) → (∀ a, EnclosesMat (W a) (Y a)) →
      EnclosesMat out.1 (∑ a, X a * Y a)
  ports_times_ok _ _ _ h := h

/-- The assumption of the `exists_result` theorems can be met. -/
theorem CellCalls.anyResult_total (S : arith.MatrixCallsLong.Backend) (fits : arith.MatrixCallsLong.BackendFits S)
    (dispatch : Bool) (smw : ℕ) : @CellCalls.Total (CellCalls.anyResult S fits dispatch smw) := by
  letI := CellCalls.anyResult S fits dispatch smw
  constructor
  · intro m n p q k T a b X f
    classical
    refine ⟨fun i j => if i ∈ Set.range a ∧ j ∈ Set.range b then .unknown .complex else T i j, fun _ _ _ => ?_⟩
    refine ⟨fun i j h => if_neg fun c => h.elim (fun h => h c.1) (fun h => h c.2), fun Y Z hT _ i j => ?_⟩
    dsimp only
    split_ifs with h
    · exact BallOf.unknown_encloses .complex fun c => by cases c
    · rw [Matrix.add_apply, Matrix.smul_apply, scatter_outside a b Z (not_and_or.1 h), smul_zero, add_zero]
      exact hT i j
  · intro m n p q k T a b X
    classical
    refine ⟨fun i j => if i ∈ Set.range a ∧ j ∈ Set.range b then .unknown .complex else T i j, fun _ _ _ => ?_⟩
    refine ⟨fun i j h => if_neg fun c => h.elim (fun h => h c.1) (fun h => h c.2), fun Y Z hT _ i j => ?_⟩
    dsimp only
    split_ifs with h
    · exact BallOf.unknown_encloses .complex fun c => by cases c
    · rw [Matrix.add_apply, Matrix.smul_apply, scatter_outside a b Z (not_and_or.1 h), smul_zero, add_zero]
      exact hT i j
  · exact fun A B => ⟨fun _ _ => .unknown _, fun _ X Y hA hB i j => BallOf.unknown_encloses _ fun hk => by
      obtain ⟨h1, h2⟩ := Kind.join_eq_real.1 hk
      rw [Matrix.mul_apply, Complex.im_sum]
      exact Finset.sum_eq_zero fun s _ => by
        rw [Complex.mul_im, (hA i s).im_eq_zero h1, (hB s j).im_eq_zero h2, mul_zero, zero_mul, add_zero]⟩
  · exact fun A B => ⟨fun _ _ => .unknown _, fun _ X Y hA hB i j => BallOf.unknown_encloses _ fun hk => by
      obtain ⟨h1, h2⟩ := Kind.join_eq_real.1 hk
      rw [Matrix.mul_apply, Complex.im_sum]
      exact Finset.sum_eq_zero fun s _ => by
        rw [Matrix.conjTranspose_apply, Complex.mul_im, Complex.star_def, Complex.conj_im, (hA s i).im_eq_zero h1,
          (hB s j).im_eq_zero h2, mul_zero, neg_zero, zero_mul, add_zero]⟩
  · exact fun {_ _ k} f A => ⟨fun _ _ => .unknown k, fun X hA i j => BallOf.unknown_encloses k fun hk => by
      rw [Matrix.smul_apply, smul_eq_mul, ← Complex.ofReal_ratCast, Complex.im_ofReal_mul, (hA i j).im_eq_zero hk,
        mul_zero]⟩
  · exact fun c A => ⟨fun _ _ => .unknown .complex, fun _ _ _ _ => BallOf.unknown_encloses .complex fun h => by cases h⟩
  · intro R G
    have one : ¬ float64One.val < 1 := by rw [val_float64One]; exact lt_irrefl 1
    exact ⟨BallBackend.data fun _ _ => (float64Zero, float64Zero), float64One, fun _ =>
      ⟨_, rfl, fun _ _ _ _ => ⟨fun _ => by rw [val_float64One]; exact zero_le_one, fun _ h => absurd h one⟩⟩⟩
  · exact fun A W => ⟨fun _ _ => .unknown .complex, fun _ _ _ _ _ _ _ =>
      BallOf.unknown_encloses .complex fun h => by cases h⟩

/-! ### The backend object -/

/-- The calls as the program makes them: the definitions of `arith/backends.lean` with one object `S`, `dispatch`,
`smw` and the switch `keepLow` of `accumulate`; `closing_factor_lazy` and `ports_times` of `BandTerms.lean` with the
same object, `ports_times` with its batch length `step`. `scaleC` of a factor whose parts are not fractions (no caller
passes one) falls back to every allowed result. -/
@[reducible] noncomputable def CellCalls.backend (M : ArithModel) (S : arith.MatrixCallsLong.Backend)
    (fits : arith.MatrixCallsLong.BackendFits S) (dispatch : Bool) (smw : ℕ) (keepLow : Bool) (step : ℕ)
    (step_pos : 0 < step) : CellCalls := by
  classical
  letI := cells.band_closing.BandCalls.backend M S fits dispatch smw keepLow
  exact {
    ar := S
    fits := fits
    dispatch := dispatch
    smw := smw
    accumulate := fun T a b X f => BallBackend.accumulate M keepLow T a b X f
    accumulate_ok := fun T a b X f out h => BallBackend.accumulate.contract M keepLow T a b X f h
    add_into := fun T a b X => BallBackend.add_into M T a b X
    add_into_ok := fun T a b X out h => (BallBackend.add_into.contract M a b).1 _ T X out h
    mm := fun A B => BallBackend.mm M S dispatch smw A B
    mm_ok := fun A B out h no_report X Y hX hY =>
      (BallBackend.mm.contract M S fits dispatch smw A B h no_report X Y hX hY).1
    hm := fun A B => BallBackend.hm M S dispatch smw A B
    hm_ok := fun A B out h no_report X Y hX hY =>
      (BallBackend.hm.contract M S fits dispatch smw A B h no_report X Y hX hY).1
    scale := fun f A => BallBackend.scale M f A
    scale_ok := fun f A out h X hX => (BallBackend.scale.contract M A).1 f out h X hX
    scaleC := fun c A =>
      if h : ∃ r : ℚ × ℚ, c = ⟨(r.1 : ℝ), (r.2 : ℝ)⟩ then BallBackend.scaleC M h.choose.1 h.choose.2 A
      else (CellCalls.anyResult S fits dispatch smw).scaleC c A
    scaleC_ok := by
      intro m n k c A out ran X hX
      split_ifs at ran with h
      · have r := (BallBackend.scale.contract M A).2 _ _ out ran X hX
        rw [← h.choose_spec] at r
        exact r
      · exact (CellCalls.anyResult S fits dispatch smw).scaleC_ok c A out ran X hX
    closing_factor_lazy := fun G => cells.band_closing.closing_factor_lazy M G
    closing_factor_lazy_ok := by
      rintro R G ⟨L, eps, fault⟩ ran no_report
      have shape : ∃ a : Arr .complex R R, L = BallBackend.data a := by
        unfold cells.band_closing.closing_factor_lazy at ran
        simp only [Prog.mem_bind, Prog.mem_pure, Prod.mk.injEq] at ran
        obtain ⟨-, -, a, -, -, -, -, -, -, -, -, -, h, -, -⟩ := ran
        exact ⟨a, h⟩
      obtain ⟨a, ha⟩ := shape
      refine ⟨a, ha, fun X hX herm order => ?_⟩
      obtain ⟨-, sign, -, bound⟩ :=
        cells.band_closing.closing_factor_lazy.contract M hX herm order ran no_report
      refine ⟨sign.2, fun fin lt => ?_⟩
      obtain ⟨pd, ineq⟩ := bound fin lt
      refine ⟨pd, fun z => ?_⟩
      have e : (BallBackend.mid L).exact = a.exact := by
        have : BallBackend.mid (BallBackend.data a) = a := by
          funext i j
          rw [BallBackend.mid.contract, (BallBackend.data.contract a).1, BallOf.hi_point]
        rw [ha, this]
      have h := ineq z
      rw [e] at h
      simpa only [qf, sq, Complex.normSq_eq_norm_sq] using h
    ports_times := fun A W =>
      cells.band_closing.Closings.ports_times M step A (fun a => some (W a)) >>= fun r =>
        pure (r.1.getD (fun _ _ => BallOf.point (k := .complex) (float64Zero, float64Zero)), r.2)
    ports_times_ok := by
      intro m R p N A W out ran no_report X Y hX hY
      obtain ⟨r, hr, e⟩ := Prog.mem_bind.1 ran
      rw [Prog.mem_pure] at e
      subst e
      obtain ⟨some_of, enc, none_of⟩ := cells.band_closing.Closings.ports_times.contract M step A
        (fun a => some (W a)) X Y step_pos hX (fun a B h => by cases h; exact hY a) (fun a h => by cases h) r hr
        no_report
      rcases Nat.eq_zero_or_pos m with hm | hm
      · subst hm
        have z : BallOf.Encloses (BallOf.point (k := .complex) (float64Zero, float64Zero)) 0 := by
          have h := BallOf.point_encloses (k := .complex) (float64Zero, float64Zero)
          have e : NumOf.val (k := .complex) (float64Zero, float64Zero) = 0 := by
            simp [NumOf.val, ComplexF.val, float64Zero, Float64Val.val, Complex.ext_iff]
          rwa [e] at h
        intro i j
        change BallOf.Encloses (r.1.getD _ i j) _
        rw [none_of rfl, Finset.univ_eq_empty, Finset.sum_empty]
        exact z
      · obtain ⟨P, hP⟩ := some_of hm
        change EnclosesMat (r.1.getD _) _
        rw [hP]
        exact enc P hP }

variable [CellCalls]

namespace calls

/-! The calls, and their results as functions: `h fault ...` for `h : out ∈ calls.mm A B`. -/

def accumulate (T : BallMat .complex m n) (a : Fin p → Fin m) (b : Fin q → Fin n) (X : BallMat k p q) (f : ℚ) :
    Prog (BallMat .complex m n × Bool) := CellCalls.accumulate T a b X f

def mm (A : BallMat k₁ m p) (B : BallMat k₂ p q) : Prog (BallMat (Kind.join k₁ k₂) m q × Bool) := CellCalls.mm A B

def hm (A : BallMat k₁ p m) (B : BallMat k₂ p q) : Prog (BallMat (Kind.join k₁ k₂) m q × Bool) := CellCalls.hm A B

def scale (f : ℚ) (A : BallMat k m n) : Prog (BallMat k m n) := CellCalls.scale f A

def scaleC (c : ℂ) (A : BallMat k m n) : Prog (BallMat .complex m n) := CellCalls.scaleC c A

def closing_factor_lazy {R : ℕ} (G : BallMat .complex R R) : Prog (BallMat .complex R R × Float64Val × Bool) :=
  CellCalls.closing_factor_lazy G

def ports_times {R : ℕ} {N : Fin m → ℕ} (A : ∀ a, BallMat .complex R (N a)) (W : ∀ a, BallMat .complex (N a) p) :
    Prog (BallMat .complex R p × Bool) := CellCalls.ports_times A W

instance (T : BallMat .complex m n) (a : Fin p → Fin m) (b : Fin q → Fin n) (X : BallMat k p q) (f : ℚ)
    (out : BallMat .complex m n × Bool) :
    CoeFun (out ∈ accumulate T a b X f) (fun _ => out.2 = false → Function.Injective a → Function.Injective b →
      (∀ i j, (i ∉ Set.range a ∨ j ∉ Set.range b) → out.1 i j = T i j) ∧
      ∀ Y Z, EnclosesMat T Y → EnclosesMat X Z → EnclosesMat out.1 (Y + (f : ℂ) • scatter a b Z)) :=
  ⟨fun h => CellCalls.accumulate_ok T a b X f out h⟩

instance (A : BallMat k₁ m p) (B : BallMat k₂ p q) (out : BallMat (Kind.join k₁ k₂) m q × Bool) :
    CoeFun (out ∈ mm A B) (fun _ => out.2 = false → ∀ X Y, EnclosesMat A X → EnclosesMat B Y →
      EnclosesMat out.1 (X * Y)) :=
  ⟨fun h => CellCalls.mm_ok A B out h⟩

instance (A : BallMat k₁ p m) (B : BallMat k₂ p q) (out : BallMat (Kind.join k₁ k₂) m q × Bool) :
    CoeFun (out ∈ hm A B) (fun _ => out.2 = false → ∀ X Y, EnclosesMat A X → EnclosesMat B Y →
      EnclosesMat out.1 (Xᴴ * Y)) :=
  ⟨fun h => CellCalls.hm_ok A B out h⟩

instance (f : ℚ) (A : BallMat k m n) (out : BallMat k m n) :
    CoeFun (out ∈ scale f A) (fun _ => ∀ X, EnclosesMat A X → EnclosesMat out ((f : ℂ) • X)) :=
  ⟨fun h => CellCalls.scale_ok f A out h⟩

instance (c : ℂ) (A : BallMat k m n) (out : BallMat .complex m n) :
    CoeFun (out ∈ scaleC c A) (fun _ => ∀ X, EnclosesMat A X → EnclosesMat out (c • X)) :=
  ⟨fun h => CellCalls.scaleC_ok c A out h⟩

open scoped ComplexOrder in
instance {R : ℕ} (G : BallMat .complex R R) (out : BallMat .complex R R × Float64Val × Bool) :
    CoeFun (out ∈ closing_factor_lazy G) (fun _ => out.2.2 = false → ∃ a : Arr .complex R R,
      out.1 = BallBackend.data a ∧
      ∀ X, EnclosesMat G X → ((∀ i j, (G i j).hi.IsFin) → X.IsHermitian) → R ≤ 2 ^ 20 →
        (out.2.1.IsFin → 0 ≤ out.2.1.val) ∧
        (out.2.1.IsFin → out.2.1.val < 1 → X.PosDef ∧ ∀ z, qf X⁻¹ z ≤ sq (a.exact *ᵥ z) / (1 - out.2.1.val))) :=
  ⟨fun h => CellCalls.closing_factor_lazy_ok G out h⟩

instance {R : ℕ} {N : Fin m → ℕ} (A : ∀ a, BallMat .complex R (N a)) (W : ∀ a, BallMat .complex (N a) p)
    (out : BallMat .complex R p × Bool) :
    CoeFun (out ∈ ports_times A W) (fun _ => out.2 = false → ∀ (X : ∀ a, Matrix (Fin R) (Fin (N a)) ℂ)
      (Y : ∀ a, Matrix (Fin (N a)) (Fin p) ℂ), (∀ a, EnclosesMat (A a) (X a)) → (∀ a, EnclosesMat (W a) (Y a)) →
        EnclosesMat out.1 (∑ a, X a * Y a)) :=
  ⟨fun h => CellCalls.ports_times_ok A W out h⟩

theorem accumulate.exists_result [CellCalls.Total] (T : BallMat .complex m n) (a : Fin p → Fin m) (b : Fin q → Fin n)
    (X : BallMat k p q) (f : ℚ) : ∃ T', (T', false) ∈ accumulate T a b X f := CellCalls.Total.accumulate T a b X f

/-- `ar.add_into`. The definitions of `_own_and_cross_potentials` (lines 615, 616, 646), `_hold_columns` (lines
1089-1103) and `row_terms` (lines 1160-1166) call it, where the program does; the steps are in `CellFormInto.lean`. -/
def add_into (T : BallMat .complex m n) (a : Fin p → Fin m) (b : Fin q → Fin n) (X : BallMat k p q) :
    Prog (BallMat .complex m n × Bool) := CellCalls.add_into T a b X

instance (T : BallMat .complex m n) (a : Fin p → Fin m) (b : Fin q → Fin n) (X : BallMat k p q)
    (out : BallMat .complex m n × Bool) :
    CoeFun (out ∈ add_into T a b X) (fun _ => out.2 = false → Function.Injective a → Function.Injective b →
      (∀ i j, (i ∉ Set.range a ∨ j ∉ Set.range b) → out.1 i j = T i j) ∧
      ∀ Y Z, EnclosesMat T Y → EnclosesMat X Z → EnclosesMat out.1 (Y + ((1 : ℚ) : ℂ) • scatter a b Z)) :=
  ⟨fun h => CellCalls.add_into_ok T a b X out h⟩

theorem add_into.exists_result [CellCalls.Total] (T : BallMat .complex m n) (a : Fin p → Fin m) (b : Fin q → Fin n)
    (X : BallMat k p q) : ∃ T', (T', false) ∈ add_into T a b X := CellCalls.Total.add_into T a b X

theorem mm.exists_result [CellCalls.Total] (A : BallMat k₁ m p) (B : BallMat k₂ p q) : ∃ P, (P, false) ∈ mm A B :=
  CellCalls.Total.mm A B

theorem hm.exists_result [CellCalls.Total] (A : BallMat k₁ p m) (B : BallMat k₂ p q) : ∃ P, (P, false) ∈ hm A B :=
  CellCalls.Total.hm A B

theorem scale.exists_result [CellCalls.Total] (f : ℚ) (A : BallMat k m n) : ∃ B, B ∈ scale f A :=
  CellCalls.Total.scale f A

theorem scaleC.exists_result [CellCalls.Total] (c : ℂ) (A : BallMat k m n) : ∃ B, B ∈ scaleC c A :=
  CellCalls.Total.scaleC c A

theorem closing_factor_lazy.exists_result [CellCalls.Total] {R : ℕ} (C : BallMat .complex R R) :
    ∃ L eps, (L, eps, false) ∈ closing_factor_lazy C := CellCalls.Total.closing_factor_lazy C

theorem ports_times.exists_result [CellCalls.Total] {R : ℕ} {N : Fin m → ℕ} (A : ∀ a, BallMat .complex R (N a))
    (W : ∀ a, BallMat .complex (N a) p) : ∃ P, (P, false) ∈ ports_times A W := CellCalls.Total.ports_times A W

end calls

/-! ## Steps on the state -/

/-- Whatever exact matrices the balls of `S` enclose, those of `S'` enclose them plus `Δ`. -/
def Adds (S S' : BallForm n J d) (Δ : Form n J d) : Prop := ∀ E, S.Encloses E → S'.Encloses (E + Δ)

theorem Adds.refl (S : BallForm n J d) : Adds S S 0 := fun E h => by rwa [add_zero]

theorem Adds.trans {S S' S'' : BallForm n J d} {a b : Form n J d} (h1 : Adds S S' a) (h2 : Adds S' S'' b) :
    Adds S S'' (a + b) := fun E h => by rw [← add_assoc]; exact h2 _ (h1 _ h)

/-- The reading of the page: if the balls enclosed matrices with value `V` before, they enclose matrices with value
`V + Δ.value` afterwards, and `H j` stays Hermitian. `V` is read with the lower triangle of `F` (`low`). -/
theorem Adds.grows {S S' : BallForm n J d} {Δ : Form n J d} (h : Adds S S' Δ) (hΔ : Herm Δ) (E : Form n J d)
    (hE : S.Encloses E) (herm : ∀ j, (E.H j).IsHermitian) :
    ∃ E', S'.Encloses E' ∧ (∀ j, (E'.H j).IsHermitian) ∧
      ∀ v y, (low E').value v y = (low E).value v y + Δ.value v y :=
  ⟨E + Δ, h E hE, fun j => (herm j).add (hΔ.2 j), fun v y => by rw [low_add E hΔ.1, value_add]⟩

/-- "The value grows by at most `D`": for all exact matrices of the balls of `S`, with `H j` Hermitian, the balls of
`S'` enclose matrices, `H j` again Hermitian, whose value is at most the old value plus `D`, for all `v` and `y`.
Both values are read with the lower triangle of `F`. -/
def AtMost (S S' : BallForm n J d) (D : (Fin n → ℂ) → (∀ j, Fin (d j) → ℂ) → ℝ) : Prop :=
  ∀ E, S.Encloses E → (∀ j, (E.H j).IsHermitian) →
    ∃ E', S'.Encloses E' ∧ (∀ j, (E'.H j).IsHermitian) ∧ ∀ v y, (low E').value v y ≤ (low E).value v y + D v y

/-- "The value grows by at least `D`": the same with the other inequality. -/
def AtLeast (S S' : BallForm n J d) (D : (Fin n → ℂ) → (∀ j, Fin (d j) → ℂ) → ℝ) : Prop :=
  ∀ E, S.Encloses E → (∀ j, (E.H j).IsHermitian) →
    ∃ E', S'.Encloses E' ∧ (∀ j, (E'.H j).IsHermitian) ∧ ∀ v y, (low E).value v y + D v y ≤ (low E').value v y

theorem Adds.atMost {S S' : BallForm n J d} {Δ : Form n J d} (h : Adds S S' Δ) (hΔ : Herm Δ)
    {D : (Fin n → ℂ) → (∀ j, Fin (d j) → ℂ) → ℝ} (le : ∀ v y, Δ.value v y ≤ D v y) : AtMost S S' D := by
  intro E hE herm
  obtain ⟨E', h1, h2, h3⟩ := h.grows hΔ E hE herm
  exact ⟨E', h1, h2, fun v y => by rw [h3]; exact add_le_add le_rfl (le v y)⟩

theorem Adds.atLeast {S S' : BallForm n J d} {Δ : Form n J d} (h : Adds S S' Δ) (hΔ : Herm Δ)
    {D : (Fin n → ℂ) → (∀ j, Fin (d j) → ℂ) → ℝ} (ge : ∀ v y, D v y ≤ Δ.value v y) : AtLeast S S' D := by
  intro E hE herm
  obtain ⟨E', h1, h2, h3⟩ := h.grows hΔ E hE herm
  exact ⟨E', h1, h2, fun v y => by rw [h3]; exact add_le_add le_rfl (ge v y)⟩

theorem AtMost.trans {S S' S'' : BallForm n J d} {D D' : (Fin n → ℂ) → (∀ j, Fin (d j) → ℂ) → ℝ}
    (h : AtMost S S' D) (h' : AtMost S' S'' D') : AtMost S S'' (fun v y => D v y + D' v y) := by
  intro E hE herm
  obtain ⟨E1, a1, a2, a3⟩ := h E hE herm
  obtain ⟨E2, b1, b2, b3⟩ := h' E1 a1 a2
  exact ⟨E2, b1, b2, fun v y => by linarith [a3 v y, b3 v y]⟩

theorem AtLeast.trans {S S' S'' : BallForm n J d} {D D' : (Fin n → ℂ) → (∀ j, Fin (d j) → ℂ) → ℝ}
    (h : AtLeast S S' D) (h' : AtLeast S' S'' D') : AtLeast S S'' (fun v y => D v y + D' v y) := by
  intro E hE herm
  obtain ⟨E1, a1, a2, a3⟩ := h E hE herm
  obtain ⟨E2, b1, b2, b3⟩ := h' E1 a1 a2
  exact ⟨E2, b1, b2, fun v y => by linarith [a3 v y, b3 v y]⟩

/-- Outside of the lists and of `always` the exact `F j` is 0. -/
theorem exact_zero_of_clean {S : BallForm n J d} {always : Finset (Fin n)} (h : S.Clean always) {E : Form n J d}
    (hE : S.Encloses E) (j : Fin J) (c : Fin n) (hc : c ∉ S.touched j) (ha : c ∉ always) (i : Fin (d j)) :
    E.Fy j i c = 0 := by
  have e := hE.2.1 j i c
  rw [h j c hc ha i] at e
  rw [BallOf.eq_of_point_encloses e ⟨trivial, trivial⟩]
  simp [NumOf.val, ComplexF.val, float64Zero, Float64Val.val, Complex.ext_iff]

/-- `Clean` is kept by a step that only grows the lists and changes `F j` only at places of the new lists. -/
theorem clean_of {S S' : BallForm n J d} {always : Finset (Fin n)} (h : S.Clean always)
    (grow : ∀ j, S.touched j ⊆ S'.touched j)
    (same : ∀ j c, c ∉ S'.touched j → c ∉ always → ∀ i, S'.Fy j i c = S.Fy j i c) : S'.Clean always :=
  fun j c hc ha i => (same j c hc ha i).trans (h j c (fun x => hc (grow j x)) ha i)

/-- The state at the start: all balls are exact zeros and the lists are empty. -/
noncomputable def zeroState (n J : ℕ) (d : Fin J → ℕ) : BallForm n J d :=
  ⟨fun _ _ => BallOf.point (k := .complex) (float64Zero, float64Zero),
    fun _ _ _ => BallOf.point (k := .complex) (float64Zero, float64Zero),
    fun _ _ _ => BallOf.point (k := .complex) (float64Zero, float64Zero), fun _ => ∅⟩

theorem zeroState_spec (n J : ℕ) (d : Fin J → ℕ) :
    (zeroState n J d).Encloses 0 ∧ ∀ always, (zeroState n J d).Clean always := by
  have z : (BallOf.point (k := .complex) (float64Zero, float64Zero)).Encloses 0 := by
    have h := BallOf.point_encloses (k := .complex) (float64Zero, float64Zero)
    have e : NumOf.val (k := .complex) (float64Zero, float64Zero) = 0 := by
      simp [NumOf.val, ComplexF.val, float64Zero, Float64Val.val, Complex.ext_iff]
    rwa [e] at h
  exact ⟨⟨fun _ _ => z, fun _ _ _ => z, fun _ _ _ => z⟩, fun _ _ _ _ _ _ => rfl⟩

/-! ### One block of `F` -/

/-- Adds `f X` to the block of `F` with rows `a` and columns `b`. -/
noncomputable def fStep (S : BallForm n J d) (a : Fin p → Fin n) (b : Fin q → Fin n) (X : BallMat k p q) (f : ℚ) :
    Prog (BallForm n J d × Bool) := do
  let F ← calls.accumulate S.F a b X f
  pure ({ S with F := F.1 }, F.2)

/-- `f Y` at the rows `a` and columns `b` of `F`. -/
noncomputable def fTerm (a : Fin p → Fin n) (b : Fin q → Fin n) (f : ℚ) (Y : Matrix (Fin p) (Fin q) ℂ) :
    Form n J d := Form.onlyF ((f : ℂ) • scatter a b Y)

theorem value_fTerm (a : Fin p → Fin n) (b : Fin q → Fin n) (f : ℚ) (Y : Matrix (Fin p) (Fin q) ℂ)
    (v : Fin n → ℂ) (y : ∀ j, Fin (d j) → ℂ) :
    (fTerm a b f Y : Form n J d).value v y = f * (star (v ∘ a) ⬝ᵥ (Y *ᵥ (v ∘ b))).re := by
  rw [fTerm, value_onlyF, qf_smul]
  unfold qf
  rw [dot_scatter]

theorem herm_fTerm (a : Fin p → Fin n) (f : ℚ) {Y : Matrix (Fin p) (Fin p) ℂ} (h : Y.IsHermitian) :
    Herm (fTerm a a f Y : Form n J d) := by
  refine ⟨herm_smul ?_ (star_ratCast _), fun _ => Matrix.isHermitian_zero⟩
  change (scatter a a Y)ᴴ = scatter a a Y
  rw [scatter_adjoint, h.eq]

theorem fStep.exists_result [CellCalls.Total] (S : BallForm n J d) (a : Fin p → Fin n) (b : Fin q → Fin n) (X : BallMat k p q)
    (f : ℚ) : ∃ S', (S', false) ∈ fStep S a b X f := by
  obtain ⟨F, hF⟩ := calls.accumulate.exists_result S.F a b X f
  exact ⟨{ S with F := F }, (F, false), hF, rfl⟩

theorem fStep_spec {S : BallForm n J d} {a : Fin p → Fin n} {b : Fin q → Fin n} {X : BallMat k p q} {f : ℚ}
    (ha : Function.Injective a) (hb : Function.Injective b) {out : BallForm n J d × Bool}
    (h : out ∈ fStep S a b X f) (fault : out.2 = false) :
    (∀ Y, EnclosesMat X Y → Adds S out.1 (fTerm a b f Y)) ∧
      out.1.Fy = S.Fy ∧ out.1.H = S.H ∧ out.1.touched = S.touched := by
  simp only [fStep, Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨⟨F, g⟩, hF, rfl⟩ := h
  refine ⟨fun Y hX E hE => ?_, rfl, rfl, rfl⟩
  have e := (hF fault ha hb).2 E.F Y hE.1 hX
  exact ⟨e, fun j => by simpa [fTerm, Form.onlyF] using hE.2.1 j,
    fun j => by simpa [fTerm, Form.onlyF] using hE.2.2 j⟩

/-! ### The matrix of one `H j` -/

/-- A matrix written into `H j` while it holds exact zeros. -/
theorem adds_setH {S : BallForm n J d} {j : Fin J}
    (zero : S.H j = fun _ _ => BallOf.point (k := .complex) (float64Zero, float64Zero))
    {K : BallMat .complex (d j) (d j)} {Y : Matrix (Fin (d j)) (Fin (d j)) ℂ} (hK : EnclosesMat K Y) :
    Adds S { S with H := Function.update S.H j K } (onH j Y) := by
  intro E hE
  have z : E.H j = 0 := by
    ext a b
    have e := hE.2.2 j a b
    rw [zero] at e
    rw [BallOf.eq_of_point_encloses e ⟨trivial, trivial⟩]
    simp [NumOf.val, ComplexF.val, float64Zero, Float64Val.val, Complex.ext_iff]
  refine ⟨?_, fun i => ?_, fun i => ?_⟩
  · change EnclosesMat S.F (E.F + 0); rw [add_zero]; exact hE.1
  · change EnclosesMat (S.Fy i) (E.Fy i + 0); rw [add_zero]; exact hE.2.1 i
  · change EnclosesMat (Function.update S.H j K i)
      (E.H i + Pi.single (M := fun i => Matrix (Fin (d i)) (Fin (d i)) ℂ) j Y i)
    rcases eq_or_ne i j with rfl | hij
    · rw [Function.update_self, Pi.single_eq_same, z, zero_add]; exact hK
    · rw [Function.update_of_ne hij, Pi.single_eq_of_ne hij, add_zero]; exact hE.2.2 i

/-- A matrix added to `H j`, rounded as `ball_add`. -/
theorem adds_addH (M : ArithModel) (S : BallForm n J d) (j : Fin J) {K : BallMat .complex (d j) (d j)}
    {Y : Matrix (Fin (d j)) (Fin (d j)) ℂ} (hK : EnclosesMat K Y) :
    Adds S { S with H := Function.update S.H j (addC M (S.H j) K) } (onH j Y) := by
  intro E hE
  refine ⟨?_, fun i => ?_, fun i => ?_⟩
  · change EnclosesMat S.F (E.F + 0); rw [add_zero]; exact hE.1
  · change EnclosesMat (S.Fy i) (E.Fy i + 0); rw [add_zero]; exact hE.2.1 i
  · change EnclosesMat (Function.update S.H j (addC M (S.H j) K) i)
      (E.H i + Pi.single (M := fun i => Matrix (Fin (d i)) (Fin (d i)) ℂ) j Y i)
    rcases eq_or_ne i j with rfl | hij
    · rw [Function.update_self, Pi.single_eq_same]; exact addC_encloses M (hE.2.2 i) hK
    · rw [Function.update_of_ne hij, Pi.single_eq_of_ne hij, add_zero]; exact hE.2.2 i

/-! ### A block of `F` and its adjoint -/

/-- Adds `f X` to the block `(a, b)` of `F`, then `f X*` to the block `(b, a)`. -/
noncomputable def symStep (S : BallForm n J d) (a : Fin p → Fin n) (b : Fin q → Fin n) (X : BallMat k p q) (f : ℚ) :
    Prog (BallForm n J d × Bool) := do
  let F1 ← calls.accumulate S.F a b X f
  let F2 ← calls.accumulate F1.1 b a (BallBackend.adjoint X) f
  pure ({ S with F := F2.1 }, F1.2 || F2.2)

/-- `f (Y at (a, b)) + its adjoint`, in `F`. -/
noncomputable def symTerm (a : Fin p → Fin n) (b : Fin q → Fin n) (f : ℚ) (Y : Matrix (Fin p) (Fin q) ℂ) :
    Form n J d := Form.onlyF ((f : ℂ) • scatter a b Y + ((f : ℂ) • scatter a b Y)ᴴ)

theorem value_symTerm (a : Fin p → Fin n) (b : Fin q → Fin n) (f : ℚ) (Y : Matrix (Fin p) (Fin q) ℂ)
    (v : Fin n → ℂ) (y : ∀ j, Fin (d j) → ℂ) :
    (symTerm a b f Y : Form n J d).value v y = 2 * f * (star (v ∘ a) ⬝ᵥ (Y *ᵥ (v ∘ b))).re := by
  rw [symTerm, value_onlyF, qf_add_adjoint, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, re_ratCast_mul,
    dot_scatter]
  ring

theorem herm_symTerm (a : Fin p → Fin n) (b : Fin q → Fin n) (f : ℚ) (Y : Matrix (Fin p) (Fin q) ℂ) :
    Herm (symTerm a b f Y : Form n J d) :=
  ⟨Matrix.isHermitian_add_transpose_self _, fun _ => Matrix.isHermitian_zero⟩

theorem symStep.exists_result [CellCalls.Total] (S : BallForm n J d) (a : Fin p → Fin n) (b : Fin q → Fin n) (X : BallMat k p q)
    (f : ℚ) : ∃ S', (S', false) ∈ symStep S a b X f := by
  obtain ⟨F1, h1⟩ := calls.accumulate.exists_result S.F a b X f
  obtain ⟨F2, h2⟩ := calls.accumulate.exists_result F1 b a (BallBackend.adjoint X) f
  exact ⟨{ S with F := F2 }, (F1, false), h1, (F2, false), h2, rfl⟩

theorem symStep_spec {S : BallForm n J d} {a : Fin p → Fin n} {b : Fin q → Fin n} {X : BallMat k p q} {f : ℚ}
    (ha : Function.Injective a) (hb : Function.Injective b) {out : BallForm n J d × Bool}
    (h : out ∈ symStep S a b X f) (fault : out.2 = false) :
    (∀ Y, EnclosesMat X Y → Adds S out.1 (symTerm a b f Y)) ∧
      out.1.Fy = S.Fy ∧ out.1.H = S.H ∧ out.1.touched = S.touched := by
  simp only [symStep, Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨⟨F1, f1⟩, h1, ⟨F2, f2⟩, h2, rfl⟩ := h
  simp only [Bool.or_eq_false_iff] at fault
  refine ⟨fun Y hX E hE => ?_, rfl, rfl, rfl⟩
  have e1 := (h1 fault.1 ha hb).2 E.F Y hE.1 hX
  have e2 := (h2 fault.2 hb ha).2 _ Yᴴ e1 ((BallBackend.adjoint.contract X).1 Y hX)
  have key : ((f : ℂ) • scatter a b Y)ᴴ = (f : ℂ) • scatter b a Yᴴ := by
    rw [Matrix.conjTranspose_smul, scatter_adjoint, star_ratCast]
  refine ⟨?_, fun j => ?_, fun j => ?_⟩
  · change EnclosesMat F2 (E.F + ((f : ℂ) • scatter a b Y + ((f : ℂ) • scatter a b Y)ᴴ))
    rw [key, ← add_assoc]; exact e2
  · change EnclosesMat (S.Fy j) (E.Fy j + 0); rw [add_zero]; exact hE.2.1 j
  · change EnclosesMat (S.H j) (E.H j + 0); rw [add_zero]; exact hE.2.2 j

/-! ### A block of one `F j` -/

/-- Adds `f X` to the columns `a` of `F j`. -/
noncomputable def fyStep (S : BallForm n J d) (j : Fin J) (a : Fin q → Fin n) (X : BallMat k (d j) q) (f : ℚ) :
    Prog (BallForm n J d × Bool) := do
  let G ← calls.accumulate (S.Fy j) id a X f
  pure ({ S with Fy := Function.update S.Fy j G.1 }, G.2)

/-- `f Y` at the columns `a` of `F j`. -/
noncomputable def fyTerm (j : Fin J) (a : Fin q → Fin n) (f : ℚ) (Y : Matrix (Fin (d j)) (Fin q) ℂ) : Form n J d :=
  onFy j ((f : ℂ) • scatter id a Y)

theorem value_fyTerm (j : Fin J) (a : Fin q → Fin n) (f : ℚ) (Y : Matrix (Fin (d j)) (Fin q) ℂ) (v : Fin n → ℂ)
    (y : ∀ j, Fin (d j) → ℂ) : (fyTerm j a f Y).value v y = 2 * f * (star (y j) ⬝ᵥ (Y *ᵥ (v ∘ a))).re := by
  rw [fyTerm, value_onFy, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, re_ratCast_mul, dot_scatter,
    Function.comp_id]
  ring

theorem herm_fyTerm (j : Fin J) (a : Fin q → Fin n) (f : ℚ) (Y : Matrix (Fin (d j)) (Fin q) ℂ) :
    Herm (fyTerm j a f Y) := Herm.onFy _ _

theorem fyStep.exists_result [CellCalls.Total] (S : BallForm n J d) (j : Fin J) (a : Fin q → Fin n) (X : BallMat k (d j) q) (f : ℚ) :
    ∃ S', (S', false) ∈ fyStep S j a X f := by
  obtain ⟨G, hG⟩ := calls.accumulate.exists_result (S.Fy j) id a X f
  exact ⟨{ S with Fy := Function.update S.Fy j G }, (G, false), hG, rfl⟩

theorem fyStep_spec {S : BallForm n J d} {j : Fin J} {a : Fin q → Fin n} {X : BallMat k (d j) q} {f : ℚ}
    (ha : Function.Injective a) {out : BallForm n J d × Bool} (h : out ∈ fyStep S j a X f) (fault : out.2 = false) :
    (∀ Y, EnclosesMat X Y → Adds S out.1 (fyTerm j a f Y)) ∧
      out.1.F = S.F ∧ out.1.H = S.H ∧ out.1.touched = S.touched ∧
      ∀ i c, (i = j → c ∉ Set.range a) → ∀ r, out.1.Fy i r c = S.Fy i r c := by
  simp only [fyStep, Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨⟨G, g⟩, hG, rfl⟩ := h
  have acc := hG fault Function.injective_id ha
  refine ⟨fun Y hX E hE => ?_, rfl, rfl, rfl, fun i c hc r => ?_⟩
  · refine ⟨?_, fun i => ?_, fun i => ?_⟩
    · change EnclosesMat S.F (E.F + 0); rw [add_zero]; exact hE.1
    · change EnclosesMat (Function.update S.Fy j G i)
        (E.Fy i + Pi.single (M := fun i => Matrix (Fin (d i)) (Fin n) ℂ) j ((f : ℂ) • scatter id a Y) i)
      rcases eq_or_ne i j with rfl | hij
      · rw [Function.update_self, Pi.single_eq_same]; exact acc.2 _ Y (hE.2.1 i) hX
      · rw [Function.update_of_ne hij, Pi.single_eq_of_ne hij, add_zero]; exact hE.2.1 i
    · change EnclosesMat (S.H i) (E.H i + 0); rw [add_zero]; exact hE.2.2 i
  · change Function.update S.Fy j G i r c = S.Fy i r c
    rcases eq_or_ne i j with rfl | hij
    · rw [Function.update_self]; exact acc.1 r c (Or.inr (hc rfl))
    · rw [Function.update_of_ne hij]

/-! ### A Gram matrix taken from `F` -/

/-- `- f X* X` at the places `a`, in `F` (it is `fTerm a a (-f) (X* X)`). -/
noncomputable def gramTerm (a : Fin p → Fin n) (f : ℚ) (X : Matrix (Fin m) (Fin p) ℂ) : Form n J d :=
  Form.onlyF (((-f : ℚ) : ℂ) • scatter a a (Xᴴ * X))

theorem value_gramTerm (a : Fin p → Fin n) (f : ℚ) (X : Matrix (Fin m) (Fin p) ℂ) (v : Fin n → ℂ)
    (y : ∀ j, Fin (d j) → ℂ) : (gramTerm a f X : Form n J d).value v y = -(f : ℝ) * sq (X *ᵥ (v ∘ a)) := by
  rw [gramTerm, value_onlyF, qf_smul]
  have : qf (scatter a a (Xᴴ * X)) v = sq (X *ᵥ (v ∘ a)) := by
    rw [qf, dot_scatter, ← qf, qf_gram]
  rw [this]; push_cast; ring

theorem herm_gramTerm (a : Fin p → Fin n) (f : ℚ) (X : Matrix (Fin m) (Fin p) ℂ) :
    Herm (gramTerm a f X : Form n J d) := by
  refine ⟨herm_smul ?_ (star_ratCast _), fun _ => Matrix.isHermitian_zero⟩
  change (scatter a a (Xᴴ * X))ᴴ = scatter a a (Xᴴ * X)
  rw [scatter_adjoint, (Matrix.isHermitian_conjTranspose_mul_self X).eq]

section add_pair

variable (P : Places n J) (i j : Fin J)

/-! ## `_CellFormPart2.add_pair` (lines 177-197) -/

/-- Lines 195-197: `f B + f B*` for the block `B` on `y_i` and `y_j` (`h`: the two have the same length). -/
noncomputable def _CellFormPart2.add_pair.block (M : ArithModel) (B : BallMat .complex p q) (h : p = q) (f : ℚ) :
    Prog (BallMat .complex p q) := do
  let a ← calls.scale f B
  let b ← calls.scale f (fun r c => BallBackend.adjoint B (Fin.cast h r) (Fin.cast h.symm c))
  pure (addM M a b)

/-- `f (Y + Y*)`. -/
noncomputable def blockTerm (f : ℚ) (h : p = q) (Y : Matrix (Fin p) (Fin q) ℂ) : Matrix (Fin p) (Fin q) ℂ :=
  (f : ℂ) • Y + (f : ℂ) • Matrix.of fun r c => Yᴴ (Fin.cast h r) (Fin.cast h.symm c)

/-- Lines 193-197: nothing, or the block, if it is asked for. -/
noncomputable def _CellFormPart2.add_pair.asked (M : ArithModel) (B : BallMat .complex p q) (f : ℚ) (yy : Bool)
    (h : yy = true → p = q) : Prog (Option (BallMat .complex p q)) :=
  if e : yy = true then (_CellFormPart2.add_pair.block M B (h e) f) >>= fun K => pure (some K) else pure none

/-- The term that `add_pair` adds: `f B_zz` at `(z_i, z_j)` and its adjoint in `F`, `f B_yz` in `F i`, `f B_zy*` in
`F j`, nothing in `H`. Here `z = (ξ, x)`. -/
noncomputable def pairTerm (f : ℚ) (Y : Matrix (Fin (d i + P.z i)) (Fin (d j + P.z j)) ℂ) : Form n J d :=
  symTerm (P.x i) (P.x j) f (Y.submatrix (Fin.natAdd (d i)) (Fin.natAdd (d j))) +
  fyTerm i (P.x j) f (Y.submatrix (Fin.castAdd (P.z i)) (Fin.natAdd (d j))) +
  fyTerm j (P.x i) f (Y.submatrix (Fin.natAdd (d i)) (Fin.castAdd (P.z j)))ᴴ

theorem herm_pairTerm (f : ℚ) (Y : Matrix (Fin (d i + P.z i)) (Fin (d j + P.z j)) ℂ) : Herm (pairTerm P i j f Y) :=
  ((herm_symTerm _ _ _ _).add (herm_fyTerm _ _ _ _)).add (herm_fyTerm _ _ _ _)

/-- **The value of the term:** `2 f Re T_i* Y T_j` without `2 f Re y_i* Y_yy y_j`. -/
theorem value_pairTerm (f : ℚ) (Y : Matrix (Fin (d i + P.z i)) (Fin (d j + P.z j)) ℂ) (v : Fin n → ℂ)
    (y : ∀ j, Fin (d j) → ℂ) :
    (pairTerm P i j f Y).value v y = 2 * f * (star (modeVec P v y i) ⬝ᵥ (Y *ᵥ modeVec P v y j)).re -
      2 * f * (star (y i) ⬝ᵥ (Y.submatrix (Fin.castAdd (P.z i)) (Fin.castAdd (P.z j)) *ᵥ y j)).re := by
  rw [pairTerm, value_add, value_add, value_symTerm, value_fyTerm, value_fyTerm, modeVec, modeVec, dot_append,
    dot_conjTranspose]
  simp only [Complex.add_re, Complex.star_def, Complex.conj_re]
  ring

/-- With `i = j`, the returned matrix added to `H i` restores the part that was left out. -/
theorem value_pairTerm_full (f : ℚ) (Y : Matrix (Fin (d i + P.z i)) (Fin (d i + P.z i)) ℂ) (v : Fin n → ℂ)
    (y : ∀ j, Fin (d j) → ℂ) :
    (pairTerm P i i f Y +
        onH i (blockTerm f rfl (Y.submatrix (Fin.castAdd (P.z i)) (Fin.castAdd (P.z i))))).value v y =
      2 * f * (star (modeVec P v y i) ⬝ᵥ (Y *ᵥ modeVec P v y i)).re := by
  have e : ∀ A : Matrix (Fin (d i)) (Fin (d i)) ℂ, blockTerm f rfl A = (f : ℂ) • A + ((f : ℂ) • A)ᴴ := by
    intro A
    rw [Matrix.conjTranspose_smul, star_ratCast]
    rfl
  rw [value_add, value_pairTerm, value_onH, e, qf_add_adjoint, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    re_ratCast_mul]
  ring

lemma add_pair_block {M : ArithModel} {B : BallMat .complex p q} {h : p = q} {f : ℚ}
    {K : BallMat .complex p q} (hK : K ∈ _CellFormPart2.add_pair.block M B h f) {Y : Matrix (Fin p) (Fin q) ℂ}
    (hB : EnclosesMat B Y) : EnclosesMat K (blockTerm f h Y) := by
  simp only [_CellFormPart2.add_pair.block, Prog.mem_bind] at hK
  obtain ⟨a, ha, b, hb, rfl⟩ := hK
  refine addM_encloses M (ha Y hB) (hb (Matrix.of fun r c => Yᴴ (Fin.cast h r) (Fin.cast h.symm c)) ?_)
  exact fun r c => (BallBackend.adjoint.contract B).1 Y hB (Fin.cast h r) (Fin.cast h.symm c)

end add_pair

/-! ## `_CellFormPart4.leak` (lines 985-998) -/

/-- The entries of several lists one after the other. -/
def joined {g : Fin m → ℕ} {α : Type*} (f : ∀ a, Fin (g a) → α) : Fin (∑ a, g a) → α :=
  fun k => f (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2

theorem joined_apply {g : Fin m → ℕ} {α : Type*} (f : ∀ a, Fin (g a) → α) (a : Fin m) (b : Fin (g a)) :
    joined f (finSigmaFinEquiv ⟨a, b⟩) = f a b := by
  unfold joined
  rw [Equiv.symm_apply_apply]

theorem sum_joined {g : Fin m → ℕ} {β : Type*} [AddCommMonoid β] (F : ∀ a, Fin (g a) → β) :
    ∑ k, joined F k = ∑ a, ∑ b, F a b := by
  rw [← Equiv.sum_comp finSigmaFinEquiv (joined F), Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => joined_apply F a b

/-- The row places of distinct own modes, one after the other, are different (`CellForm._offsets`). -/
theorem Places.Good.joined_u_injective {P : Places n J} (h : P.Good) {seers : Fin m → Fin J}
    (hs : Function.Injective seers) : Function.Injective (joined fun a => P.u (seers a)) := by
  have all : Function.Injective (fun s : Σ j, Fin (P.r j) => P.u s.1 s.2) := Function.Injective.comp h Sum.inr_injective
  exact (all.comp (hs.sigma_map fun _ => Function.injective_id)).comp finSigmaFinEquiv.symm.injective

/-- The same for the places of `(ξ, x)`. -/
theorem Places.Good.joined_x_injective {P : Places n J} (h : P.Good) {js : Fin m → Fin J}
    (hs : Function.Injective js) : Function.Injective (joined fun a => P.x (js a)) := by
  have all : Function.Injective (fun s : Σ j, Fin (P.z j) => P.x s.1 s.2) := Function.Injective.comp h Sum.inl_injective
  exact (all.comp (hs.sigma_map fun _ => Function.injective_id)).comp finSigmaFinEquiv.symm.injective

/-- Lines 989-994 and 997-998: the Gram matrix, out of the store or formed. -/
noncomputable def _CellFormPart4.leak.gram {R c : ℕ} (X : BallMat .complex R c) :
    Option (BallMat .complex c c) → Prog (BallMat .complex c c × Bool)
  | some G => pure (G, false)
  | none => calls.hm X X

section subtract_square

variable (P : Places n J) {R c : ℕ} (js : Fin m → Fin J)

/-! ## `_CellFormPart2.subtract_square` (lines 216-255) -/

/-- Line 226: the places of `(ξ, x)` of the modes in `js`, then the places of the other columns. -/
def squareVars (cols : Fin c → Fin n) : Fin ((∑ a, P.z (js a)) + c) → Fin n :=
  Fin.append (joined fun a => P.x (js a)) cols

/-- The assumption `different` of `subtract_square`: distinct own modes, other columns that are different from each
other and from the places of the modes. -/
theorem squareVars_injective {P : Places n J} (h : P.Good) {js : Fin m → Fin J} (hs : Function.Injective js)
    {cols : Fin c → Fin n} (hc : Function.Injective cols) (apart : ∀ k j x, cols k ≠ P.x j x) :
    Function.Injective (squareVars P js cols) := by
  intro a b
  unfold squareVars
  refine Fin.addCases (fun a => ?_) (fun a => ?_) a <;> refine Fin.addCases (fun b => ?_) (fun b => ?_) b <;>
    simp only [Fin.append_left, Fin.append_right] <;> intro e
  · rw [h.joined_x_injective hs e]
  · exact absurd e.symm (apart _ _ _)
  · exact absurd e (apart _ _ _)
  · rw [hc e]

/-- Line 225: `C`, the columns of `(ξ, x)` of every `Y j`, then `rest`. -/
def squareC (Y : ∀ a, BallMat .complex R (d (js a) + P.z (js a))) (rest : BallMat .complex R c) :
    BallMat .complex R ((∑ a, P.z (js a)) + c) :=
  hcat (fun r => joined fun a b => Y a r (Fin.natAdd (d (js a)) b)) rest

/-- Line 246: the columns of `y` of every `Y j`, side by side. -/
def squareYa (Y : ∀ a, BallMat .complex R (d (js a) + P.z (js a))) : BallMat .complex R (∑ a, d (js a)) :=
  fun r => joined fun a b => Y a r (Fin.castAdd (P.z (js a)) b)

/-- The exact `C`. -/
def squareCx (Y : ∀ a, Matrix (Fin R) (Fin (d (js a) + P.z (js a))) ℂ) (rest : Matrix (Fin R) (Fin c) ℂ) :
    Matrix (Fin R) (Fin ((∑ a, P.z (js a)) + c)) ℂ :=
  hcatM (Matrix.of fun r => joined fun a b => Y a r (Fin.natAdd (d (js a)) b)) rest

/-- The exact `Y_j` on `y_j` alone. -/
def squareYy (Y : ∀ a, Matrix (Fin R) (Fin (d (js a) + P.z (js a))) ℂ) (a : Fin m) :
    Matrix (Fin R) (Fin (d (js a))) ℂ := (Y a).submatrix id (Fin.castAdd (P.z (js a)))

/-- The vector `Z = Σ_j Y_j T_j + rest v[cols]` of the page. -/
def squareZ (Y : ∀ a, Matrix (Fin R) (Fin (d (js a) + P.z (js a))) ℂ) (rest : Matrix (Fin R) (Fin c) ℂ)
    (cols : Fin c → Fin n) (v : Fin n → ℂ) (y : ∀ j, Fin (d j) → ℂ) : Fin R → ℂ :=
  (∑ a, Y a *ᵥ modeVec P v y (js a)) + rest *ᵥ (v ∘ cols)

theorem squareZ_split (Y : ∀ a, Matrix (Fin R) (Fin (d (js a) + P.z (js a))) ℂ) (rest : Matrix (Fin R) (Fin c) ℂ)
    (cols : Fin c → Fin n) (v : Fin n → ℂ) (y : ∀ j, Fin (d j) → ℂ) :
    squareZ P js Y rest cols v y =
      squareCx P js Y rest *ᵥ (v ∘ squareVars P js cols) + ∑ a, squareYy P js Y a *ᵥ y (js a) := by
  have one : ∀ a, Y a *ᵥ modeVec P v y (js a) = squareYy P js Y a *ᵥ y (js a) +
      (Y a).submatrix id (Fin.natAdd (d (js a))) *ᵥ (v ∘ P.x (js a)) := by
    intro a
    funext r
    simp only [modeVec, squareYy, Matrix.mulVec, dotProduct, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
      Pi.add_apply, Matrix.submatrix_apply, id]
  have two : (Matrix.of fun r => joined fun a b => Y a r (Fin.natAdd (d (js a)) b)) *ᵥ
      (v ∘ joined fun a => P.x (js a)) = ∑ a, (Y a).submatrix id (Fin.natAdd (d (js a))) *ᵥ (v ∘ P.x (js a)) := by
    funext r
    rw [Finset.sum_apply]
    exact sum_joined (fun a b => Y a r (Fin.natAdd (d (js a)) b) * v (P.x (js a) b))
  have three : v ∘ squareVars P js cols = Fin.append (v ∘ joined fun a => P.x (js a)) (v ∘ cols) := by
    funext k
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;> simp [squareVars]
  rw [squareZ, three, squareCx, hcatM_mulVec, two, Finset.sum_congr rfl fun a _ => one a,
    Finset.sum_add_distrib]
  abel

/-- Lines 227-235: the number of columns of a strip. -/
def squareStep (N : ℕ) : ℕ := if 2 * 4096 < N then 4096 else 2 * 4096

/-- The columns of the strip that starts at `s`. -/
def stripMap (N step s : ℕ) : Fin (min step (N - s)) → Fin N := fun c => ⟨s + c.1, by omega⟩

theorem stripMap_injective (N step s : ℕ) : Function.Injective (stripMap N step s) := by
  intro a b h
  have := congrArg Fin.val h
  exact Fin.ext (by simp only [stripMap] at this; omega)

theorem mem_range_stripMap {N step s : ℕ} (x : Fin N) :
    x ∈ Set.range (stripMap N step s) ↔ s ≤ x.1 ∧ x.1 < s + step := by
  constructor
  · rintro ⟨c, rfl⟩
    have := c.2
    change s ≤ s + c.1 ∧ s + c.1 < s + step
    omega
  · intro h
    have := x.2
    exact ⟨⟨x.1 - s, by omega⟩, Fin.ext (by change s + (x.1 - s) = x.1; omega)⟩

/-- Lines 230-235: `f C* C` is taken from `F` at the places `vars`, strip by strip; here the first `t` strips.
With at most 8192 columns there is one strip, the whole of `C`. -/
noncomputable def squareLoop {N : ℕ} (F : BallMat .complex n n) (vars : Fin N → Fin n) (C : BallMat .complex R N)
    (f : ℚ) : ℕ → Prog (BallMat .complex n n × Bool)
  | 0 => pure (F, false)
  | t + 1 => do
    let a ← squareLoop F vars C f t
    let e := stripMap N (squareStep N) (t * squareStep N)
    let G ← calls.hm C (pick C id e)
    let F' ← calls.accumulate a.1 vars (vars ∘ e) G.1 (-f)
    pure (F'.1, a.2 || G.2 || F'.2)

theorem squareLoop.exists_result [CellCalls.Total] {N : ℕ} (F : BallMat .complex n n) (vars : Fin N → Fin n)
    (C : BallMat .complex R N) (f : ℚ) (t : ℕ) : ∃ F', (F', false) ∈ squareLoop F vars C f t := by
  induction t with
  | zero => exact ⟨F, rfl⟩
  | succ t ih =>
    obtain ⟨F1, h1⟩ := ih
    obtain ⟨G, hG⟩ := calls.hm.exists_result C (pick C id (stripMap N (squareStep N) (t * squareStep N)))
    obtain ⟨F2, h2⟩ := calls.accumulate.exists_result F1 vars
      (vars ∘ stripMap N (squareStep N) (t * squareStep N)) G (-f)
    exact ⟨F2, _, h1, _, hG, _, h2, rfl⟩

/-- After `t` strips, the columns before `t * step` of `C* C` have been subtracted. -/
theorem squareLoop_spec {N : ℕ} {F : BallMat .complex n n} {vars : Fin N → Fin n} (hv : Function.Injective vars)
    {C : BallMat .complex R N} {f : ℚ} {X : Matrix (Fin R) (Fin N) ℂ} (hC : EnclosesMat C X)
    {T : Matrix (Fin n) (Fin n) ℂ} (hF : EnclosesMat F T) (t : ℕ) :
    ∀ out ∈ squareLoop F vars C f t, out.2 = false →
      EnclosesMat out.1 (T + ((-f : ℚ) : ℂ) • scatter vars vars
        (Matrix.of fun i j => if j.1 < t * squareStep N then (Xᴴ * X) i j else 0)) := by
  classical
  induction t with
  | zero =>
    intro out h _
    rw [squareLoop, Prog.mem_pure] at h
    subst h
    have z : (Matrix.of fun (i j : Fin N) => if j.1 < 0 * squareStep N then (Xᴴ * X) i j else 0) = 0 := by
      ext i j; simp
    rw [z, show scatter vars vars (0 : Matrix (Fin N) (Fin N) ℂ) = 0 by simp [scatter], smul_zero, add_zero]
    exact hF
  | succ t ih =>
    intro out h fault
    simp only [squareLoop, Prog.mem_bind, Prog.mem_pure] at h
    obtain ⟨a, ha, G, hG, F', hF', rfl⟩ := h
    simp only [Bool.or_eq_false_iff] at fault
    have part : ∀ e : Fin (min (squareStep N) (N - t * squareStep N)) → Fin N,
        Xᴴ * X.submatrix id e = (Xᴴ * X).submatrix id e := by
      intro e; ext i j; simp [Matrix.mul_apply]
    have inj := stripMap_injective N (squareStep N) (t * squareStep N)
    have G_enc := hG fault.1.2 X _ hC (pick_encloses hC id (stripMap N (squareStep N) (t * squareStep N)))
    rw [part] at G_enc
    have acc := (hF' fault.2 hv (hv.comp inj)).2 _ _ (ih a ha fault.1.1) G_enc
    rw [scatter_part vars vars _ _ inj, add_assoc, ← smul_add] at acc
    have sum : (Matrix.of fun (i j : Fin N) => if j.1 < t * squareStep N then (Xᴴ * X) i j else 0) +
        (Matrix.of fun i j => if j ∈ Set.range (stripMap N (squareStep N) (t * squareStep N))
          then (Xᴴ * X) i j else 0) =
        Matrix.of fun i j => if j.1 < (t + 1) * squareStep N then (Xᴴ * X) i j else 0 := by
      ext i j
      have m := mem_range_stripMap (step := squareStep N) (s := t * squareStep N) j
      have next : (t + 1) * squareStep N = t * squareStep N + squareStep N := Nat.succ_mul _ _
      simp only [Matrix.add_apply, Matrix.of_apply, m, next]
      by_cases h1 : j.1 < t * squareStep N
      · rw [if_pos h1, if_neg (by omega), if_pos (by omega), add_zero]
      · rw [if_neg h1, zero_add]
        exact if_congr (by omega) rfl rfl
    have sa : ∀ A B : Matrix (Fin N) (Fin N) ℂ,
        scatter vars vars A + scatter vars vars B = scatter vars vars (A + B) := by
      intro A B; simp only [scatter, Matrix.mul_add, Matrix.add_mul]
    rw [sa, sum] at acc
    exact acc

/-- Lines 253-255, for one mode `j`: `f yc` is taken from the columns `vars` of `F j`, `(f / s) yy` from `H j`, and
the list grows. -/
noncomputable def squareRow (M : ArithModel) (S : BallForm n J d) (j : Fin J) {N : ℕ} (vars : Fin N → Fin n)
    (yc : BallMat .complex (d j) N) (yy : BallMat .complex (d j) (d j)) (f s : ℚ) (new : Finset (Fin n)) :
    Prog (BallForm n J d × Bool) := do
  let s1 ← fyStep S j vars yc (-f)
  let scaled ← calls.scale (f / s) yy
  pure ({ s1.1 with H := Function.update s1.1.H j (addC M (s1.1.H j) (negM scaled)),
                    touched := addList s1.1.touched j new }, s1.2)

/-- What one mode adds. -/
noncomputable def rowTerm (j : Fin J) {N : ℕ} (vars : Fin N → Fin n) (f s : ℚ) (yc : Matrix (Fin (d j)) (Fin N) ℂ)
    (yy : Matrix (Fin (d j)) (Fin (d j)) ℂ) : Form n J d :=
  fyTerm j vars (-f) yc + onH j (-(((f / s : ℚ) : ℂ) • yy))

theorem squareRow.exists_result [CellCalls.Total] (M : ArithModel) (S : BallForm n J d) (j : Fin J) {N : ℕ} (vars : Fin N → Fin n)
    (yc : BallMat .complex (d j) N) (yy : BallMat .complex (d j) (d j)) (f s : ℚ) (new : Finset (Fin n)) :
    ∃ S', (S', false) ∈ squareRow M S j vars yc yy f s new := by
  obtain ⟨s1, h1⟩ := fyStep.exists_result S j vars yc (-f)
  obtain ⟨sc, h2⟩ := calls.scale.exists_result (f / s) yy
  exact ⟨_, _, h1, _, h2, rfl⟩

private lemma squareRow_spec {M : ArithModel} {S : BallForm n J d} {j : Fin J} {N : ℕ} {vars : Fin N → Fin n}
    (hv : Function.Injective vars) {yc : BallMat .complex (d j) N} {yy : BallMat .complex (d j) (d j)} {f s : ℚ}
    {new : Finset (Fin n)} {out : BallForm n J d × Bool} (h : out ∈ squareRow M S j vars yc yy f s new)
    (fault : out.2 = false) :
    (∀ Yc Yy, EnclosesMat yc Yc → EnclosesMat yy Yy → Adds S out.1 (rowTerm j vars f s Yc Yy)) ∧
      out.1.F = S.F ∧ out.1.touched = addList S.touched j new ∧
      ∀ i c, (i = j → c ∉ Set.range vars) → ∀ r, out.1.Fy i r c = S.Fy i r c := by
  simp only [squareRow, Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨s1, h1, scaled, h2, rfl⟩ := h
  obtain ⟨a1, F1, H1, t1, c1⟩ := fyStep_spec hv h1 fault
  refine ⟨fun Yc Yy hc hy E hE => ?_, F1, by rw [← t1], c1⟩
  have e1 := a1 Yc hc E hE
  refine ⟨?_, fun i => ?_, fun i => ?_⟩
  · change EnclosesMat s1.1.F (E.F + (0 + 0))
    have := e1.1
    change EnclosesMat s1.1.F (E.F + 0) at this
    rwa [add_zero (0 : Matrix (Fin n) (Fin n) ℂ)]
  · change EnclosesMat (s1.1.Fy i) (E.Fy i + ((fyTerm j vars (-f) Yc).Fy i + 0))
    rw [add_zero ((fyTerm j vars (-f) Yc).Fy i)]
    exact e1.2.1 i
  · change EnclosesMat (Function.update s1.1.H j (addC M (s1.1.H j) (negM scaled)) i)
      (E.H i + (0 + Pi.single (M := fun i => Matrix (Fin (d i)) (Fin (d i)) ℂ) j
        (-(((f / s : ℚ) : ℂ) • Yy)) i))
    rw [zero_add, H1]
    rcases eq_or_ne i j with rfl | hij
    · rw [Function.update_self, Pi.single_eq_same]
      exact addC_encloses M (hE.2.2 i) (negM_encloses (h2 Yy hy))
    · rw [Function.update_of_ne hij, Pi.single_eq_of_ne hij, add_zero]
      exact hE.2.2 i

/-- The loop of lines 250-255 over the modes. -/
lemma squareRows_spec {M : ArithModel} {N : ℕ} {vars : Fin N → Fin n} (hv : Function.Injective vars)
    (yc : ∀ a, BallMat .complex (d (js a)) N) (yy : ∀ a, BallMat .complex (d (js a)) (d (js a))) (f : ℚ)
    (s : Fin m → ℚ) (new : Finset (Fin n)) (Yc : ∀ a, Matrix (Fin (d (js a))) (Fin N) ℂ)
    (Yy : ∀ a, Matrix (Fin (d (js a))) (Fin (d (js a))) ℂ) (hc : ∀ a, EnclosesMat (yc a) (Yc a))
    (hy : ∀ a, EnclosesMat (yy a) (Yy a)) (l : List (Fin m)) :
    ∀ (start out : BallForm n J d × Bool), out ∈ l.foldlM (fun acc a => do
        let r ← squareRow M acc.1 (js a) vars (yc a) (yy a) f (s a) new
        pure (r.1, acc.2 || r.2)) start → out.2 = false →
      start.2 = false ∧
      Adds start.1 out.1 (l.map fun a => rowTerm (js a) vars f (s a) (Yc a) (Yy a)).sum ∧
      out.1.F = start.1.F ∧
      (∀ j, out.1.touched j = if j ∈ l.map js then start.1.touched j ∪ new else start.1.touched j) ∧
      ∀ i c, (i ∈ l.map js → c ∉ Set.range vars) → ∀ r, out.1.Fy i r c = start.1.Fy i r c := by
  induction l with
  | nil =>
    intro start out h fault
    rw [List.foldlM_nil, Prog.mem_pure] at h
    subst h
    exact ⟨fault, by simpa using Adds.refl out.1, rfl, fun j => by simp, fun _ _ _ _ => rfl⟩
  | cons a l ih =>
    intro start out h fault
    rw [List.foldlM_cons] at h
    obtain ⟨mid, hmid, rest⟩ := Prog.mem_bind.1 h
    obtain ⟨r, hr, e⟩ := Prog.mem_bind.1 hmid
    rw [Prog.mem_pure] at e
    subst e
    obtain ⟨f0, adds, F, t, same⟩ := ih _ _ rest fault
    simp only [Bool.or_eq_false_iff] at f0
    obtain ⟨b, bF, bt, bsame⟩ := squareRow_spec hv hr f0.2
    refine ⟨f0.1, ?_, F.trans bF, fun j => ?_, fun i c hic x => ?_⟩
    · rw [List.map_cons, List.sum_cons]
      exact (b _ _ (hc a) (hy a)).trans adds
    · rw [t j]
      change (if j ∈ l.map js then r.1.touched j ∪ new else r.1.touched j) = _
      rw [bt]
      unfold addList
      rcases eq_or_ne j (js a) with e | hj
      · subst e
        simp [Function.update_self]
      · simp [hj]
    · rw [same i c (fun h => hic (List.mem_cons_of_mem _ h)) x]
      exact bsame i c (fun e => hic (by rw [e]; exact List.mem_cons_self)) x

/-- The exact term of the whole function with the shares `s`. -/
noncomputable def squareTerm (Y : ∀ a, Matrix (Fin R) (Fin (d (js a) + P.z (js a))) ℂ)
    (rest : Matrix (Fin R) (Fin c) ℂ) (cols : Fin c → Fin n) (f : ℚ) (s : Fin m → ℚ) : Form n J d :=
  gramTerm (squareVars P js cols) f (squareCx P js Y rest) +
    ∑ a, rowTerm (js a) (squareVars P js cols) f (s a) ((squareYy P js Y a)ᴴ * squareCx P js Y rest)
      ((squareYy P js Y a)ᴴ * squareYy P js Y a)

theorem herm_squareTerm (Y : ∀ a, Matrix (Fin R) (Fin (d (js a) + P.z (js a))) ℂ) (rest : Matrix (Fin R) (Fin c) ℂ)
    (cols : Fin c → Fin n) (f : ℚ) (s : Fin m → ℚ) : Herm (squareTerm P js Y rest cols f s) := by
  refine (herm_gramTerm _ _ _).add (Herm.sum _ fun a _ => (herm_fyTerm _ _ _ _).add (Herm.onH _ ?_))
  change (-(((f / s a : ℚ) : ℂ) • ((squareYy P js Y a)ᴴ * squareYy P js Y a)))ᴴ = _
  rw [Matrix.conjTranspose_neg, Matrix.conjTranspose_smul, star_ratCast,
    (Matrix.isHermitian_conjTranspose_mul_self _).eq]

/-- Cauchy and Schwarz with shares. -/
theorem sq_sum_le_shares (e : Fin m → Fin R → ℂ) (s : Fin m → ℝ) (hs : ∀ a, 0 < s a) (h1 : ∑ a, s a ≤ 1) :
    sq (∑ a, e a) ≤ ∑ a, sq (e a) / s a := by
  have row : ∀ r, Complex.normSq (∑ a, e a r) ≤ ∑ a, Complex.normSq (e a r) / s a := by
    intro r
    simp only [Complex.normSq_eq_norm_sq]
    rcases isEmpty_or_nonempty (Fin m) with h | h
    · simp
    have pos : 0 < ∑ a, s a := Finset.sum_pos (fun a _ => hs a) Finset.univ_nonempty
    have t := Finset.sq_sum_div_le_sum_sq_div Finset.univ (fun a => ‖e a r‖) (g := s) fun a _ => hs a
    refine le_trans ?_ t
    rw [le_div_iff₀ pos]
    calc ‖∑ a, e a r‖ ^ 2 * ∑ a, s a ≤ ‖∑ a, e a r‖ ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ ≤ (∑ a, ‖e a r‖) ^ 2 := by
          rw [mul_one]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
  unfold sq
  simp only [Finset.sum_apply, Finset.sum_div]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun r _ => row r

theorem sq_add (a b : Fin R → ℂ) : sq (a + b) = sq a + sq b + 2 * (star a ⬝ᵥ b).re := by
  unfold sq dotProduct
  rw [Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, Pi.star_apply, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- The value of the term: `-f (|Z|² + Σ_j |Y_jy y_j|² / s_j - |Σ_j Y_jy y_j|²)`. -/
theorem value_squareTerm (Y : ∀ a, Matrix (Fin R) (Fin (d (js a) + P.z (js a))) ℂ)
    (rest : Matrix (Fin R) (Fin c) ℂ) (cols : Fin c → Fin n) (f : ℚ) (s : Fin m → ℚ) (v : Fin n → ℂ)
    (y : ∀ j, Fin (d j) → ℂ) :
    (squareTerm P js Y rest cols f s).value v y =
      -(f : ℝ) * (sq (squareZ P js Y rest cols v y) +
        ((∑ a, sq (squareYy P js Y a *ᵥ y (js a)) / (s a : ℝ)) -
          sq (∑ a, squareYy P js Y a *ᵥ y (js a)))) := by
  set w := squareCx P js Y rest *ᵥ (v ∘ squareVars P js cols) with hw
  have row : ∀ a, (rowTerm (js a) (squareVars P js cols) f (s a) ((squareYy P js Y a)ᴴ * squareCx P js Y rest)
      ((squareYy P js Y a)ᴴ * squareYy P js Y a) : Form n J d).value v y =
      -(f : ℝ) * (2 * (star (squareYy P js Y a *ᵥ y (js a)) ⬝ᵥ w).re) +
        -(f : ℝ) * (sq (squareYy P js Y a *ᵥ y (js a)) / (s a : ℝ)) := by
    intro a
    have h : qf (-(((f / s a : ℚ) : ℂ) • ((squareYy P js Y a)ᴴ * squareYy P js Y a))) (y (js a)) =
        -(f : ℝ) * (sq (squareYy P js Y a *ᵥ y (js a)) / (s a : ℝ)) := by
      rw [← neg_smul, ← Rat.cast_neg, qf_smul, qf_gram]; push_cast; ring
    rw [rowTerm, value_add, value_fyTerm, value_onH, h, dot_gram, ← hw]
    push_cast; ring
  have cross : (star (∑ a, squareYy P js Y a *ᵥ y (js a)) ⬝ᵥ w).re =
      ∑ a, (star (squareYy P js Y a *ᵥ y (js a)) ⬝ᵥ w).re := by
    rw [star_sum, sum_dotProduct, Complex.re_sum]
  rw [squareTerm, value_add, value_gramTerm, value_sum, Finset.sum_congr rfl fun a _ => row a,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← cross, squareZ_split,
    ← hw, sq_add, dotProduct_comm (star w)]
  have flip : (star w ⬝ᵥ ∑ a, squareYy P js Y a *ᵥ y (js a)).re =
      (star (∑ a, squareYy P js Y a *ᵥ y (js a)) ⬝ᵥ w).re := by
    rw [Matrix.star_dotProduct, Complex.star_def, Complex.conj_re]
  rw [dotProduct_comm _ (star w), flip]
  ring

end subtract_square

/-! ## `_CellFormPart2._substitution` (lines 353-365) -/

/-- The two maps that `_substitution` returns. -/
structure Substitution (b z : ℕ) where
  shift : ∀ {k : Kind} {m : ℕ}, BallMat k m (b + z) → Prog (BallMat .complex m (b + z) × Bool)
  two_sided : ∀ {k : Kind}, BallMat k (b + z) (b + z) → Prog (BallMat .complex (b + z) (b + z) × Bool)

/-- Lines 357-360: `X = (X_y, X_z)` to `(X_y, X_z - X_y K0)`. -/
noncomputable def _CellFormPart2._substitution.shift (M : ArithModel) {b z : ℕ} (K0 : BallMat .complex b z)
    (X : BallMat k m (b + z)) : Prog (BallMat .complex m (b + z) × Bool) := do
  let P ← calls.mm (pick X id (Fin.castAdd z)) K0
  pure (hcat (toC (pick X id (Fin.castAdd z))) (toC (addM M (pick X id (Fin.natAdd b)) (negM P.1))), P.2)

/-- `T = (I, -K; 0, I)`, so that `T (y, z) = (y - K z, z)`. -/
noncomputable def shiftMat {b z : ℕ} (K : Matrix (Fin b) (Fin z) ℂ) : Matrix (Fin (b + z)) (Fin (b + z)) ℂ :=
  (Matrix.fromBlocks 1 (-K) 0 1).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

theorem mul_shiftMat {b z : ℕ} (X : Matrix (Fin m) (Fin (b + z)) ℂ) (K : Matrix (Fin b) (Fin z) ℂ) :
    X * shiftMat K = hcatM (X.submatrix id (Fin.castAdd z))
      (X.submatrix id (Fin.natAdd b) + -(X.submatrix id (Fin.castAdd z) * K)) := by
  ext i j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp [Matrix.mul_apply, Fin.sum_univ_add, shiftMat, hcatM, Matrix.one_apply]
  · simp [Matrix.mul_apply, Fin.sum_univ_add, shiftMat, hcatM, Matrix.one_apply, add_comm]

theorem shiftMat_mulVec {b z : ℕ} (K : Matrix (Fin b) (Fin z) ℂ) (y : Fin b → ℂ) (x : Fin z → ℂ) :
    shiftMat K *ᵥ Fin.append y x = Fin.append (y - K *ᵥ x) x := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_add, shiftMat, Matrix.one_apply, sub_eq_add_neg]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_add, shiftMat, Matrix.one_apply]

lemma shift_encloses {M : ArithModel} {b z : ℕ} {K0 : BallMat .complex b z} {K : Matrix (Fin b) (Fin z) ℂ}
    (hK : EnclosesMat K0 K) {X : BallMat k m (b + z)} {out : BallMat .complex m (b + z) × Bool}
    (h : out ∈ _CellFormPart2._substitution.shift M K0 X) (fault : out.2 = false)
    {Xx : Matrix (Fin m) (Fin (b + z)) ℂ} (hX : EnclosesMat X Xx) : EnclosesMat out.1 (Xx * shiftMat K) := by
  simp only [_CellFormPart2._substitution.shift, Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨P, hP, rfl⟩ := h
  rw [mul_shiftMat]
  exact hcat_encloses (toC_encloses (pick_encloses hX _ _))
    (toC_encloses (addM_encloses M (pick_encloses hX _ _)
      (negM_encloses (hP fault _ _ (pick_encloses hX _ _) hK))))

/-! ## `_CellFormPart2._curl_pairing` (lines 492-499) -/

/-- `B = 1/2 S_i* L V_j - Ω_i* Σ Ω_j + 1/2 V_i* Lᵀ S_j`; the transpose is without conjugation. -/
noncomputable def curlPair {r1 r2 r3 ci cj : ℕ} (L : Matrix (Fin r1) (Fin r3) ℂ) (Sg : Matrix (Fin r2) (Fin r2) ℂ)
    (Si : Matrix (Fin r1) (Fin ci) ℂ) (Oi : Matrix (Fin r2) (Fin ci) ℂ) (Vi : Matrix (Fin r3) (Fin ci) ℂ)
    (Sj : Matrix (Fin r1) (Fin cj) ℂ) (Vj : Matrix (Fin r3) (Fin cj) ℂ) (Oj : Matrix (Fin r2) (Fin cj) ℂ) :
    Matrix (Fin ci) (Fin cj) ℂ :=
  (1 / 2 : ℂ) • (Siᴴ * L * Vj) - Oiᴴ * Sg * Oj + (1 / 2 : ℂ) • (Viᴴ * Lᵀ * Sj)

/-- The other order gives the adjoint: the tables of `-a` are `L` conjugated and `Σ*` (page). -/
theorem curlPair_adjoint {r1 r2 r3 ci cj : ℕ} (L : Matrix (Fin r1) (Fin r3) ℂ) (Sg : Matrix (Fin r2) (Fin r2) ℂ)
    (Si : Matrix (Fin r1) (Fin ci) ℂ) (Oi : Matrix (Fin r2) (Fin ci) ℂ) (Vi : Matrix (Fin r3) (Fin ci) ℂ)
    (Sj : Matrix (Fin r1) (Fin cj) ℂ) (Vj : Matrix (Fin r3) (Fin cj) ℂ) (Oj : Matrix (Fin r2) (Fin cj) ℂ) :
    (curlPair L Sg Si Oi Vi Sj Vj Oj)ᴴ = curlPair (L.map star) Sgᴴ Sj Oj Vj Si Vi Oi := by
  have e1 : (Lᵀ)ᴴ = L.map star := rfl
  have e2 : (L.map star)ᵀ = Lᴴ := rfl
  have half : star (1 / 2 : ℂ) = 1 / 2 := by simp
  simp only [curlPair, Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, half, e1, e2]
  abel

/-! ## Helpers for several functions -/

/-- One ball matrix above another (`cat` along the rows). No rounding. -/
def vcat (A : BallMat k m q) (B : BallMat k p q) : BallMat k (m + p) q := Fin.append (α := Fin q → BallOf k) A B

/-- Two matrices one above the other. -/
def vcatM (X : Matrix (Fin m) (Fin q) ℂ) (Y : Matrix (Fin p) (Fin q) ℂ) : Matrix (Fin (m + p)) (Fin q) ℂ :=
  Matrix.of (Fin.append (α := Fin q → ℂ) X Y)

theorem vcat_encloses {A : BallMat k m q} {B : BallMat k p q} {X : Matrix (Fin m) (Fin q) ℂ}
    {Y : Matrix (Fin p) (Fin q) ℂ} (hA : EnclosesMat A X) (hB : EnclosesMat B Y) :
    EnclosesMat (vcat A B) (vcatM X Y) := by
  intro i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;> intro j
  · have e1 : vcat A B (Fin.castAdd p a) = A a := Fin.append_left (α := Fin q → BallOf k) A B a
    have e2 : vcatM X Y (Fin.castAdd p a) = X a := Fin.append_left (α := Fin q → ℂ) X Y a
    rw [e1, e2]; exact hA a j
  · have e1 : vcat A B (Fin.natAdd m b) = B b := Fin.append_right (α := Fin q → BallOf k) A B b
    have e2 : vcatM X Y (Fin.natAdd m b) = Y b := Fin.append_right (α := Fin q → ℂ) X Y b
    rw [e1, e2]; exact hB b j

theorem vcatM_mulVec (X : Matrix (Fin m) (Fin q) ℂ) (Y : Matrix (Fin p) (Fin q) ℂ) (w : Fin q → ℂ) :
    vcatM X Y *ᵥ w = Fin.append (X *ᵥ w) (Y *ᵥ w) := by
  funext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simp only [vcatM, Matrix.mulVec, Fin.append_left]
    exact congrArg (fun r => r ⬝ᵥ w) (Fin.append_left (α := Fin q → ℂ) X Y a)
  · simp only [vcatM, Matrix.mulVec, Fin.append_right]
    exact congrArg (fun r => r ⬝ᵥ w) (Fin.append_right (α := Fin q → ℂ) X Y b)

@[simp] theorem vcatM_castAdd (X : Matrix (Fin m) (Fin q) ℂ) (Y : Matrix (Fin p) (Fin q) ℂ) (i : Fin m) :
    vcatM X Y (Fin.castAdd p i) = X i := Fin.append_left (α := Fin q → ℂ) X Y i

@[simp] theorem vcatM_natAdd (X : Matrix (Fin m) (Fin q) ℂ) (Y : Matrix (Fin p) (Fin q) ℂ) (i : Fin p) :
    vcatM X Y (Fin.natAdd m i) = Y i := Fin.append_right (α := Fin q → ℂ) X Y i

/-- The conjugate of a ball matrix, without transpose (`Ball.conj`). Exact. -/
def conjB (A : BallMat k m q) : BallMat k m q := fun i j => (A i j).conj

/-- The conjugate of a matrix, without transpose. -/
def conjM (X : Matrix (Fin m) (Fin q) ℂ) : Matrix (Fin m) (Fin q) ℂ := X.map star

theorem conjB_encloses {A : BallMat k m q} {X : Matrix (Fin m) (Fin q) ℂ} (h : EnclosesMat A X) :
    EnclosesMat (conjB A) (conjM X) := fun i j => BallOf.conj_encloses (h i j)

theorem conjM_gram (A : Matrix (Fin m) (Fin q) ℂ) : (conjM A)ᴴ * conjM A = conjM (Aᴴ * A) := by
  ext i j
  simp [conjM, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, mul_comm]

theorem sq_nonneg' (z : Fin m → ℂ) : 0 ≤ sq z := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem sq_rsmul (c : ℝ) (z : Fin m → ℂ) : sq ((c : ℂ) • z) = c ^ 2 * sq z := by
  unfold sq
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, Complex.normSq_ofReal]; ring

theorem qf_add' (A B : Matrix (Fin m) (Fin m) ℂ) (x : Fin m → ℂ) : qf (A + B) x = qf A x + qf B x := by
  simp [qf, Matrix.add_mulVec, dotProduct_add]

theorem qf_sum' {ι : Type} (s : Finset ι) (A : ι → Matrix (Fin m) (Fin m) ℂ) (x : Fin m → ℂ) :
    qf (∑ i ∈ s, A i) x = ∑ i ∈ s, qf (A i) x := by
  simp only [qf, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]

theorem qf_rsmul (r : ℝ) (A : Matrix (Fin m) (Fin m) ℂ) (x : Fin m → ℂ) : qf ((r : ℂ) • A) x = r * qf A x := by
  unfold qf
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]

theorem qf_scatter (a : Fin p → Fin m) (X : Matrix (Fin p) (Fin p) ℂ) (v : Fin m → ℂ) :
    qf (scatter a a X) v = qf X (v ∘ a) := by
  unfold qf; rw [dot_scatter]

theorem scatter_id (Z : Matrix (Fin m) (Fin q) ℂ) : scatter id id Z = Z := by simp [scatter, sel_id]

/-! ### A loop over a list with a mark of the fault word -/

/-- The loop `for a in l: state = f(state, a)`; the marks are collected. -/
def loopM {σ α : Type} (f : σ → α → Prog (σ × Bool)) (l : List α) (start : σ × Bool) : Prog (σ × Bool) :=
  l.foldlM (fun acc a => do
    let r ← f acc.1 a
    pure (r.1, acc.2 || r.2)) start

theorem loop_spec {σ α : Type} {f : σ → α → Prog (σ × Bool)} (I : List α → σ → Prop) (l : List α)
    (step : ∀ pre a s r, a ∈ l → I pre s → r ∈ f s a → r.2 = false → I (pre ++ [a]) r.1) :
    ∀ pre (start out : σ × Bool), out ∈ loopM f l start → out.2 = false →
      start.2 = false ∧ (I pre start.1 → I (pre ++ l) out.1) := by
  unfold loopM
  induction l with
  | nil =>
    intro pre start out h fault
    rw [List.foldlM_nil, Prog.mem_pure] at h
    subst h
    exact ⟨fault, by simp⟩
  | cons a l ih =>
    intro pre start out h fault
    rw [List.foldlM_cons] at h
    obtain ⟨mid, hmid, rest⟩ := Prog.mem_bind.1 h
    obtain ⟨r, hr, e⟩ := Prog.mem_bind.1 hmid
    rw [Prog.mem_pure] at e
    subst e
    obtain ⟨h1, h2⟩ := ih (fun pre b s r hb => step pre b s r (List.mem_cons_of_mem _ hb))
      (pre ++ [a]) _ _ rest fault
    simp only [Bool.or_eq_false_iff] at h1
    refine ⟨h1.1, fun hI => ?_⟩
    have := h2 (step pre a start.1 r List.mem_cons_self hI hr h1.2)
    simpa using this

theorem loop_exists {σ α : Type} {f : σ → α → Prog (σ × Bool)} (l : List α)
    (h : ∀ s a, a ∈ l → ∃ r, r ∈ f s a ∧ r.2 = false) (s : σ) :
    ∃ out, out ∈ loopM f l (s, false) ∧ out.2 = false := by
  unfold loopM
  induction l generalizing s with
  | nil => exact ⟨(s, false), rfl, rfl⟩
  | cons a l ih =>
    obtain ⟨r, hr, fr⟩ := h s a List.mem_cons_self
    obtain ⟨out, ho, fo⟩ := ih (fun s b hb => h s b (List.mem_cons_of_mem _ hb)) r.1
    refine ⟨out, ?_, fo⟩
    rw [List.foldlM_cons]
    refine Prog.mem_bind.2 ⟨(r.1, false), Prog.mem_bind.2 ⟨r, hr, ?_⟩, ho⟩
    rw [fr]; rfl

theorem hcatM_mul_vcatM {a b c e : ℕ} (X : Matrix (Fin c) (Fin a) ℂ) (Y : Matrix (Fin c) (Fin b) ℂ)
    (U : Matrix (Fin a) (Fin e) ℂ) (V : Matrix (Fin b) (Fin e) ℂ) : hcatM X Y * vcatM U V = X * U + Y * V := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.add_apply, hcatM, vcatM_castAdd, vcatM_natAdd, Matrix.of_apply,
    Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-! ### A matrix with its columns at places of `v` -/

/-- A port matrix `w` with one row for each entry of `T`, and the places in `v` of its columns. -/
structure PortBalls (n b : ℕ) where
  c : ℕ
  cols : Fin c → Fin n
  w : BallMat .complex b c

section addRow

variable (P : Places n J)

/-! ### `add_row_pair` inside its callers -/

/-- `add_row_pair(i, j, B)`, lines 199-207, inside `tail_terms` and `row_terms`: `B_z` at `(u_i, z_j)` and its adjoint in
`F`, `B_y*` in `F j`, and the group of `u_i` in `t_j`. -/
noncomputable def addRowStep (S : BallForm n J d) (i j : Fin J) (B : BallMat .complex (P.r i) (d j + P.z j)) :
    Prog (BallForm n J d × Bool) := do
  let s1 ← symStep S (P.u i) (P.x j) (pick B id (Fin.natAdd (d j))) 1
  let s2 ← fyStep s1.1 j (P.u i) (BallBackend.adjoint (pick B id (Fin.castAdd (P.z j)))) 1
  pure ({ s2.1 with touched := addList s2.1.touched j (P.us i) }, s1.2 || s2.2)

/-- The exact term: `2 Re u_i* Y T_j`, all of it. -/
noncomputable def rowPairTerm (i j : Fin J) (Y : Matrix (Fin (P.r i)) (Fin (d j + P.z j)) ℂ) : Form n J d :=
  symTerm (P.u i) (P.x j) 1 (Y.submatrix id (Fin.natAdd (d j))) +
  fyTerm j (P.u i) 1 (Y.submatrix id (Fin.castAdd (P.z j)))ᴴ

theorem herm_rowPairTerm (i j : Fin J) (Y : Matrix (Fin (P.r i)) (Fin (d j + P.z j)) ℂ) :
    Herm (rowPairTerm P i j Y : Form n J d) := (herm_symTerm _ _ _ _).add (herm_fyTerm _ _ _ _)

/-- `2 Re u_i* Y T_j`, completely. -/
theorem value_rowPairTerm (i j : Fin J) (Y : Matrix (Fin (P.r i)) (Fin (d j + P.z j)) ℂ) (v : Fin n → ℂ)
    (y : ∀ j, Fin (d j) → ℂ) : (rowPairTerm P i j Y : Form n J d).value v y =
      2 * (star (v ∘ P.u i) ⬝ᵥ (Y *ᵥ modeVec P v y j)).re := by
  have split : star (v ∘ P.u i) ⬝ᵥ (Y *ᵥ modeVec P v y j) =
      star (v ∘ P.u i) ⬝ᵥ (Y.submatrix id (Fin.castAdd (P.z j)) *ᵥ y j) +
      star (v ∘ P.u i) ⬝ᵥ (Y.submatrix id (Fin.natAdd (d j)) *ᵥ (v ∘ P.x j)) := by
    simp only [modeVec, dotProduct, Matrix.mulVec, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
      Matrix.submatrix_apply, id, mul_add, Finset.sum_add_distrib]
  have adj : (star (y j) ⬝ᵥ ((Y.submatrix id (Fin.castAdd (P.z j)))ᴴ *ᵥ (v ∘ P.u i))).re =
      (star (v ∘ P.u i) ⬝ᵥ (Y.submatrix id (Fin.castAdd (P.z j)) *ᵥ y j)).re := by
    rw [dot_conjTranspose, Complex.star_def, Complex.conj_re]
  rw [rowPairTerm, value_add, value_symTerm, value_fyTerm, adj, split, Complex.add_re]
  push_cast; ring

theorem addRowStep_spec {S : BallForm n J d} {i j : Fin J} {B : BallMat .complex (P.r i) (d j + P.z j)}
    (hu : Function.Injective (P.u i)) (hj : Function.Injective (P.x j)) {out : BallForm n J d × Bool}
    (h : out ∈ addRowStep P S i j B) (fault : out.2 = false) {Y : Matrix (Fin (P.r i)) (Fin (d j + P.z j)) ℂ}
    (hB : EnclosesMat B Y) :
    Adds S out.1 (rowPairTerm P i j Y) ∧ out.1.H = S.H ∧ out.1.touched = addList S.touched j (P.us i) ∧
      ∀ always, S.Clean always → out.1.Clean always := by
  simp only [addRowStep, Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨s1, h1, s2, h2, rfl⟩ := h
  simp only [Bool.or_eq_false_iff] at fault
  obtain ⟨a1, y1, k1, t1⟩ := symStep_spec hu hj h1 fault.1
  obtain ⟨a2, -, k2, t2, c2⟩ := fyStep_spec hu h2 fault.2
  have touched : addList s2.1.touched j (P.us i) = addList S.touched j (P.us i) := by rw [t2, t1]
  refine ⟨?_, k2.trans k1, touched, fun always hc => ?_⟩
  · have A := (a1 _ (pick_encloses hB _ _)).trans
      (a2 _ ((BallBackend.adjoint.contract _).1 _ (pick_encloses hB _ _)))
    exact fun E hE => A E hE
  · refine clean_of hc (fun l => ?_) (fun l c hcl _ r => ?_)
    · change S.touched l ⊆ addList s2.1.touched j (P.us i) l
      rw [touched]; exact subset_addList _ _ _ _
    · change c ∉ addList s2.1.touched j (P.us i) l at hcl
      change s2.1.Fy l r c = S.Fy l r c
      rw [c2 l c ?_ r, y1]
      rintro rfl ⟨x, rfl⟩
      exact hcl (mem_addList_self _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)))

theorem addRowStep.exists_result [CellCalls.Total] (S : BallForm n J d) (i j : Fin J) (B : BallMat .complex (P.r i) (d j + P.z j)) :
    ∃ out, out ∈ addRowStep P S i j B ∧ out.2 = false := by
  obtain ⟨s1, h1⟩ := symStep.exists_result S (P.u i) (P.x j) (pick B id (Fin.natAdd (d j))) 1
  obtain ⟨s2, h2⟩ := fyStep.exists_result s1 j (P.u i) (BallBackend.adjoint (pick B id (Fin.castAdd (P.z j)))) 1
  exact ⟨_, ⟨_, h1, _, h2, rfl⟩, rfl⟩

end addRow

end cells.cell_form
