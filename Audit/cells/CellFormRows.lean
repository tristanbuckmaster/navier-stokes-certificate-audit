import Audit.Common.MatrixCallsBatch
import Audit.cells.CellFormFrame
import Audit.cells.CellFormInto
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# `cells/cell_form.py`, lines 920-983 and 1115-1218: helpers for the rows with multipliers

Page: `cell_form.md`. The frame is in `CellFormFrame.lean`. `need`, `rows_against`, `row_terms`,
`_row_terms_part_B` and their contracts are in `cell_form.lean`.

Not modelled, because they only choose and name: the batches of line 926-929, the store, `seen_pairs`, `drop`, and the
selection of the targets in lines 1121-1161 and 1190-1194. The selection enters as the lists that a definition
receives; each docstring says which targets belong to a list.

`short_product_batch` is `arith.MatrixCalls.batch_plain` (`Common/MatrixCallsBatch.lean`). The other calls, among them
`calls.closing_factor_lazy` and `calls.ports_times`, are those of `CellCalls` (head of `CellFormFrame.lean`).
`closing_factor` is the definition of `band_closing.lean` with its contract.
-/

open NSOrbit NSOrbit.KitFloat Common Cells arith.backends MeasureTheory
open scoped Matrix ComplexOrder

namespace cells.cell_form

/- The calls into `arith/` and `band_closing.py`: see the head of `CellFormFrame.lean`. -/
variable [CellCalls]

open NSOrbit NSOrbit.KitFloat Common Cells arith.backends MeasureTheory

open scoped Matrix ComplexOrder

variable {n J m p q R b nj nt G : ℕ} {d : Fin J → ℕ} {k : Kind}

/-- The mark of one of several calls. -/
def anyFlag (f : Fin m → Bool) : Bool := decide (∃ a, f a = true)

theorem anyFlag_false {f : Fin m → Bool} : anyFlag f = false ↔ ∀ a, f a = false := by
  simp [anyFlag]

/-- Zero balls (`ar.zeros`). -/
noncomputable def zeroC (m n : ℕ) : BallMat .complex m n :=
  fun _ _ => BallOf.point (k := .complex) (float64Zero, float64Zero)

theorem zeroC_encloses (m n : ℕ) : EnclosesMat (zeroC m n) 0 := by
  intro _ _
  have h := BallOf.point_encloses (k := .complex) (float64Zero, float64Zero)
  have e : NumOf.val (k := .complex) (float64Zero, float64Zero) = 0 := by
    simp [NumOf.val, ComplexF.val, float64Zero, Float64Val.val, Complex.ext_iff]
  rwa [e] at h

theorem unknownC_encloses (X : Matrix (Fin m) (Fin q) ℂ) :
    EnclosesMat (k := .complex) (fun _ _ => .unknown .complex) X :=
  fun _ _ => BallOf.unknown_encloses .complex fun h => by cases h

/-! ## `_CellFormPart4.need` (lines 920-948) with `_cross_rows` (950-965) -/

/-- Rows of `P`: (component `fc` of the field, place `j`). Columns: (component `pc` of the test function, test
function). The block for one pair `(fc, pc)`. -/
def compPart (Q : BallMat .complex (3 * nj) (3 * nt)) (fc pc : Fin 3) : BallMat .complex nj nt :=
  fun j t => Q (finProdFinEquiv (fc, j)) (finProdFinEquiv (pc, t))

/-- Line 939 and 946: the half of the product for `W` (`w = 0`) or for `O` (`w = 1`). -/
def halfPart {c : ℕ} (P : BallMat .complex (2 * (3 * nj)) c) (w : Fin 2) : BallMat .complex (3 * nj) c :=
  fun r t => P (finProdFinEquiv (w, r)) t

/-- `_cross_rows`, lines 950-965. `positive` is `sign > 0`: then `first` is the component `c+1` and `second` the
component `c+2` (indices modulo 3), else the other way round. The result at `(c, j)` is
`P[first, second] - P[second, first]`, the first index for the field, the second for the test function. -/
noncomputable def _CellFormPart4._cross_rows (M : ArithModel) (Q : BallMat .complex (3 * nj) (3 * nt))
    (positive : Bool) : BallMat .complex (3 * nj) nt :=
  fun r t =>
    let c := (finProdFinEquiv.symm r).1
    let j := (finProdFinEquiv.symm r).2
    let first : Fin 3 := if positive then c + 1 else c + 2
    let second : Fin 3 := if positive then c + 2 else c + 1
    addC M (compPart Q first second) (negM (compPart Q second first)) j t

/-- What `need` leaves in `row_W`, `row_O`, `row_Or` for the pairs of one batch. -/
structure NeedOut (b nj nt : ℕ) where
  W : Fin b → BallMat .complex (3 * nj) nt
  O : Fin b → BallMat .complex (3 * nj) nt
  Or : Option (Fin b → BallMat .complex (3 * nj) nt)

/-- Lines 945-947: the second product, only with `with_r`. -/
noncomputable def needR (M : ArithModel) (Wr : Option (Fin b → BallMat .complex (3 * nj) q)) (phi : Fin b → BallMat .complex q (3 * nt)) :
    Prog (Option (Fin b → BallMat .complex (3 * nj) (3 * nt)) × Bool) :=
  match Wr with
  | some Wr => arith.MatrixCalls.batch_plain M Wr phi >>= fun r => pure (some r.1, r.2)
  | none => pure (none, false)

/-- Lines 933-937: the rows `low` of the three matrices `rows['phi']`, side by side, as complex balls. -/
noncomputable def testPhi {N : ℕ} (phi : Fin 3 → BallMat k N nt) (low : Fin q → Fin N) :
    BallMat .complex q (3 * nt) :=
  fun a ct => BallOf.toComplex (phi (finProdFinEquiv.symm ct).1 (low a) (finProdFinEquiv.symm ct).2)

/-- `ix_low_q`: the place of the degrees `(j, l)`, `j, l < q1`, among the `Q1 * Q1` degrees. -/
def lowQ {q1 Q1 : ℕ} (h : q1 ≤ Q1) (a : Fin (q1 * q1)) : Fin (Q1 * Q1) :=
  finProdFinEquiv (Fin.castLE h (finProdFinEquiv.symm a).1, Fin.castLE h (finProdFinEquiv.symm a).2)

theorem lowQ_injective {q1 Q1 : ℕ} (h : q1 ≤ Q1) : Function.Injective (lowQ h) := by
  intro a c e
  have := finProdFinEquiv.injective e
  simp only [Prod.mk.injEq] at this
  exact finProdFinEquiv.symm.injective (Prod.ext (Fin.castLE_injective h this.1) (Fin.castLE_injective h this.2))

/-- The exact test functions side by side. -/
def phiMat (Ψ : Fin 3 → Matrix (Fin q) (Fin nt) ℂ) : Matrix (Fin q) (Fin (3 * nt)) ℂ :=
  Matrix.of fun a ct => Ψ (finProdFinEquiv.symm ct).1 a (finProdFinEquiv.symm ct).2

/-- `test_phi` (lines 933-937) encloses the rows `ix_low_q` of the three test functions. -/
theorem testPhi_encloses {N : ℕ} {phi : Fin 3 → BallMat k N nt} {Φ : Fin 3 → Matrix (Fin N) (Fin nt) ℂ}
    (h : ∀ c, EnclosesMat (phi c) (Φ c)) (low : Fin q → Fin N) :
    EnclosesMat (testPhi phi low) (phiMat fun c => (Φ c).submatrix low id) :=
  fun a _ => BallOf.toComplex_encloses (h _ (low a) _)

/-- The block of the component `fc` of `W` (`w = 0`) or `O` (`w = 1`) in the exact `W_rows`. -/
def halfBlock (X : Matrix (Fin (2 * (3 * nj))) (Fin q) ℂ) (w : Fin 2) (fc : Fin 3) : Matrix (Fin nj) (Fin q) ℂ :=
  X.submatrix (fun j => finProdFinEquiv (w, finProdFinEquiv (fc, j))) id

/-- The block of the component `fc` in the exact `O`-half of `W_rows_r`. -/
def compBlock (X : Matrix (Fin (3 * nj)) (Fin q) ℂ) (fc : Fin 3) : Matrix (Fin nj) (Fin q) ℂ :=
  X.submatrix (fun j => finProdFinEquiv (fc, j)) id

/-- The vector product of the field blocks `F` with the test functions `Ψ`:
at `(c, j)` it is `F_{c+1} Ψ_{c+2} - F_{c+2} Ψ_{c+1}`. -/
def rowsCrossMat (F : Fin 3 → Matrix (Fin nj) (Fin q) ℂ) (Ψ : Fin 3 → Matrix (Fin q) (Fin nt) ℂ) :
    Matrix (Fin (3 * nj)) (Fin nt) ℂ :=
  Matrix.of fun r t =>
    let c := (finProdFinEquiv.symm r).1
    let j := (finProdFinEquiv.symm r).2
    (F (c + 1) * Ψ (c + 2)) j t - (F (c + 2) * Ψ (c + 1)) j t

lemma cross_encloses (M : ArithModel) {Q : BallMat .complex (3 * nj) (3 * nt)}
    {F : Fin 3 → Matrix (Fin nj) (Fin q) ℂ} {Ψ : Fin 3 → Matrix (Fin q) (Fin nt) ℂ}
    (h : ∀ fc pc, EnclosesMat (compPart Q fc pc) (F fc * Ψ pc)) :
    EnclosesMat (_CellFormPart4._cross_rows M Q true) (rowsCrossMat F Ψ) ∧
    EnclosesMat (_CellFormPart4._cross_rows M Q false) (-rowsCrossMat F Ψ) := by
  constructor
  · intro r t
    exact addC_encloses M (h _ _) (negM_encloses (h _ _)) (finProdFinEquiv.symm r).2 t
  · intro r t
    have e := addC_encloses M (h ((finProdFinEquiv.symm r).1 + 2) ((finProdFinEquiv.symm r).1 + 1))
      (negM_encloses (h ((finProdFinEquiv.symm r).1 + 1) ((finProdFinEquiv.symm r).1 + 2))) (finProdFinEquiv.symm r).2 t
    have v : (-rowsCrossMat F Ψ) r t =
        (F ((finProdFinEquiv.symm r).1 + 2) * Ψ ((finProdFinEquiv.symm r).1 + 1) +
          -(F ((finProdFinEquiv.symm r).1 + 1) * Ψ ((finProdFinEquiv.symm r).1 + 2))) (finProdFinEquiv.symm r).2 t := by
      simp only [rowsCrossMat, Matrix.neg_apply, Matrix.of_apply, Matrix.add_apply]
      ring
    rw [v]
    exact e

private lemma coeff_product {Pt : Type} (e : Fin nj → Pt → ℂ) (φ : Fin q → Pt → ℂ) (g : Pt → ℂ)
    (F : Matrix (Fin nj) (Fin q) ℂ) (Ψ : Matrix (Fin q) (Fin nt) ℂ)
    (mult : ∀ a x, ∑ j, F j a * e j x = g x * φ a x) (t : Fin nt) (x : Pt) :
    ∑ j, (F * Ψ) j t * e j x = g x * ∑ a, Ψ a t * φ a x := by
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  calc ∑ j, F j a * Ψ a t * e j x = Ψ a t * ∑ j, F j a * e j x := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by rw [mult]; ring

/-- **What `need` computes, as functions.** `e j` are the basis functions of the rows, `φ r` those of the test functions
(all degrees up to `Q`). `F fc` multiplies by `g fc` in coefficients, with nothing cut off (`_row_tables`;
`FieldMultiplier.__call__`, conclusion 2): `g` is `r̂ conj(W_a)` for `row_W`, `r̂ conj(O_a)` for `row_O`, and
`r̂ r conj(O_a)` for `row_Or`. `Φ` is zero outside the degrees up to `q` (page of the geometry: `phi` is filled up with
zeros). `ψ` is test function `t`. Then `rowsCrossMat` holds the coefficients of `g × ψ`, and its negative those of `ψ × g`,
with the vector product in the orthonormal components. So `row_W` is `r̂ (conj W_a × ψ)` and `row_O` is
`r̂ (ψ × conj O_a)`. -/
theorem _CellFormPart4.need.meaning {Pt : Type} {q1 Q1 : ℕ} (hq : q1 ≤ Q1) (e : Fin nj → Pt → ℂ)
    (φ : Fin (Q1 * Q1) → Pt → ℂ) (g : Fin 3 → Pt → ℂ) (F : Fin 3 → Matrix (Fin nj) (Fin (q1 * q1)) ℂ)
    (Φ : Fin 3 → Matrix (Fin (Q1 * Q1)) (Fin nt) ℂ)
    (mult : ∀ fc a x, ∑ j, F fc j a * e j x = g fc x * φ (lowQ hq a) x)
    (filled : ∀ c r t, r ∉ Set.range (lowQ hq) → Φ c r t = 0) (t : Fin nt) (x : Pt) :
    let ψ : Fin 3 → ℂ := fun c => ∑ r, Φ c r t * φ r x
    let Ψ := fun c => (Φ c).submatrix (lowQ hq) id
    (fun c => ∑ j, rowsCrossMat F Ψ (finProdFinEquiv (c, j)) t * e j x) = crossProduct (fun c => g c x) ψ ∧
    (fun c => ∑ j, (-rowsCrossMat F Ψ) (finProdFinEquiv (c, j)) t * e j x) = crossProduct ψ (fun c => g c x) := by
  intro ψ Ψ
  have low : ∀ c, ∑ a, Ψ c a t * φ (lowQ hq a) x = ψ c := by
    intro c
    change ∑ a, Φ c (lowQ hq a) t * φ (lowQ hq a) x = ∑ r, Φ c r t * φ r x
    refine Fintype.sum_of_injective (lowQ hq) (lowQ_injective hq) _ (fun r => Φ c r t * φ r x) (fun r hr => ?_)
      (fun a => rfl)
    rw [filled c r t hr, zero_mul]
  have one : ∀ fc pc, ∑ j, (F fc * Ψ pc) j t * e j x = g fc x * ψ pc := by
    intro fc pc
    rw [coeff_product e (fun a => φ (lowQ hq a)) (g fc) (F fc) (Ψ pc) (mult fc) t x, low]
  have entry : ∀ c, ∑ j, rowsCrossMat F Ψ (finProdFinEquiv (c, j)) t * e j x =
      g (c + 1) x * ψ (c + 2) - g (c + 2) x * ψ (c + 1) := by
    intro c
    simp only [rowsCrossMat, Matrix.of_apply, Equiv.symm_apply_apply, sub_mul, Finset.sum_sub_distrib, one]
  have neg : ∀ c, ∑ j, (-rowsCrossMat F Ψ) (finProdFinEquiv (c, j)) t * e j x =
      -(g (c + 1) x * ψ (c + 2) - g (c + 2) x * ψ (c + 1)) := by
    intro c
    rw [← entry c, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [Matrix.neg_apply, neg_mul]
  constructor
  · funext c
    rw [entry, cross_apply]
    fin_cases c <;> rfl
  · funext c
    rw [neg, cross_apply]
    fin_cases c <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring

/-! ## `_CellFormPart4.rows_against` (lines 973-983) -/

/-- The degrees of one form: the rows of `W_rows` have `jr * jz` degrees, `Ω` has `Q1 * Q1`, `V` has `Q * Q`
(`_row_tables`, lines 862-869: `jr` and `jz` are at least `Q1`). -/
structure Sizes where
  jr : ℕ
  jz : ℕ
  Q1 : ℕ
  Q : ℕ
  Q1_jr : Q1 ≤ jr
  Q1_jz : Q1 ≤ jz
  Q_jr : Q ≤ jr
  Q_jz : Q ≤ jz

/-- All rows of one vector product: three components, all degrees. -/
abbrev Sizes.all (s : Sizes) : ℕ := 3 * (s.jr * s.jz)

/-- The rows of `[Ω; V]`: `3 n_S + 3 n_V`. -/
abbrev Sizes.low (s : Sizes) : ℕ := 3 * (s.Q1 * s.Q1) + 3 * (s.Q * s.Q)

/-- Lines 908-918, `masked_rows`: the places of (component, degree `j < a` in `r`, degree `l < b` in `z`). -/
def lowPlaces {c a e jr jz : ℕ} (ha : a ≤ jr) (he : e ≤ jz) (i : Fin (c * (a * e))) : Fin (c * (jr * jz)) :=
  finProdFinEquiv ((finProdFinEquiv.symm i).1,
    finProdFinEquiv (Fin.castLE ha (finProdFinEquiv.symm (finProdFinEquiv.symm i).2).1,
      Fin.castLE he (finProdFinEquiv.symm (finProdFinEquiv.symm i).2).2))

theorem lowPlaces_apply {c a e jr jz : ℕ} (ha : a ≤ jr) (he : e ≤ jz) (k : Fin c) (j : Fin a) (l : Fin e) :
    lowPlaces ha he (finProdFinEquiv (k, finProdFinEquiv (j, l))) =
      finProdFinEquiv (k, finProdFinEquiv (Fin.castLE ha j, Fin.castLE he l)) := by
  simp only [lowPlaces, Equiv.symm_apply_apply]

/-- Lines 979-980: the rows of `row_W` with degrees `≤ Q`, then those of `row_O` with degrees `≤ Q - 1`. -/
def rowsLow (s : Sizes) {w : ℕ} (rowW rowO : BallMat .complex s.all w) : BallMat .complex s.low w :=
  vcat (pick rowW (lowPlaces s.Q1_jr s.Q1_jz) id) (pick rowO (lowPlaces s.Q_jr s.Q_jz) id)

/-- The exact matrix of these rows. -/
def lowMat (s : Sizes) {w : ℕ} (RW RO : Matrix (Fin s.all) (Fin w) ℂ) : Matrix (Fin s.low) (Fin w) ℂ :=
  vcatM (RW.submatrix (lowPlaces s.Q1_jr s.Q1_jz) id) (RO.submatrix (lowPlaces s.Q_jr s.Q_jz) id)

theorem rowsLow_encloses (s : Sizes) {w : ℕ} {rowW rowO : BallMat .complex s.all w}
    {RW RO : Matrix (Fin s.all) (Fin w) ℂ} (hW : EnclosesMat rowW RW) (hO : EnclosesMat rowO RO) :
    EnclosesMat (rowsLow s rowW rowO) (lowMat s RW RO) :=
  vcat_encloses (pick_encloses hW _ _) (pick_encloses hO _ _)

/-- Coefficients in an orthonormal family: the integral of `conj f g` is the sum over the coefficients of `g`. -/
private lemma integral_pairing {α κ Pt : Type*} [Fintype α] [Fintype κ] [DecidableEq α] [MeasurableSpace Pt]
    (μ : Measure Pt) (E : α → Pt → ℂ) (orth : ∀ i j, ∫ x, star (E i x) * E j x ∂μ = if i = j then 1 else 0)
    (int : ∀ i j, Integrable (fun x => star (E i x) * E j x) μ) (ι : κ → α) (a : α → ℂ) (c : κ → ℂ) :
    Integrable (fun x => star (∑ i, a i * E i x) * ∑ k, c k * E (ι k) x) μ ∧
    ∫ x, star (∑ i, a i * E i x) * (∑ k, c k * E (ι k) x) ∂μ = ∑ k, star (a (ι k)) * c k := by
  have e : (fun x => star (∑ i, a i * E i x) * ∑ k, c k * E (ι k) x) =
      fun x => ∑ i, ∑ k, (star (a i) * c k) * (star (E i x) * E (ι k) x) := by
    funext x
    rw [star_sum, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by rw [star_mul']; ring
  have one : ∀ i k, Integrable (fun x => (star (a i) * c k) * (star (E i x) * E (ι k) x)) μ :=
    fun i k => (int i (ι k)).const_mul _
  have row : ∀ i, Integrable (fun x => ∑ k, (star (a i) * c k) * (star (E i x) * E (ι k) x)) μ :=
    fun i => integrable_finsetSum _ fun k _ => one i k
  rw [e]
  refine ⟨integrable_finsetSum _ fun i _ => row i, ?_⟩
  rw [integral_finsetSum _ fun i _ => row i]
  have inner : ∀ i, ∫ x, (∑ k, (star (a i) * c k) * (star (E i x) * E (ι k) x)) ∂μ =
      ∑ k, if i = ι k then star (a i) * c k else 0 := by
    intro i
    rw [integral_finsetSum _ fun k _ => one i k]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, orth, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_congr rfl fun i _ => inner i, Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => by rw [Finset.sum_ite_eq' Finset.univ (ι k)]; simp

private lemma sum_prod_places {a e : ℕ} (f : Fin (3 * (a * e)) → ℂ) :
    ∑ i, f i = ∑ c : Fin 3, ∑ jl : Fin a × Fin e, f (finProdFinEquiv (c, finProdFinEquiv jl)) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun c _ => (finProdFinEquiv.sum_comp fun x => f (finProdFinEquiv (c, x))).symm

/-- **`R* X` is the integral, and cutting `R` off loses nothing.** `e (j, l)` is orthonormal for the measure `μ` (weight
`r/r̂` on the cell, page of the geometry). `R_W`, `R_O` hold all coefficients of the two rows functions (`r̂` times the
vector product, `need.meaning`), with all degrees. `X` holds the coefficients of `Ω` (degrees `≤ Q`) and of `V` (degrees
`≤ Q - 1`) of a mode. Then the integral of (rows of `u`, all degrees) against (`Ω`, `V`) is `u* (R* X) x` with the cut
`R`. With `r dr dz = r̂ (r/r̂) dr dz` this is the field part of the rows against curl and velocity. -/
theorem _CellFormPart4.rows_against.integral {Pt : Type*} [MeasurableSpace Pt] (μ : Measure Pt) (s : Sizes)
    (e : Fin s.jr × Fin s.jz → Pt → ℂ)
    (orth : ∀ i j, ∫ x, star (e i x) * e j x ∂μ = if i = j then 1 else 0)
    (int : ∀ i j, Integrable (fun x => star (e i x) * e j x) μ) {w c : ℕ}
    (RW RO : Matrix (Fin s.all) (Fin w) ℂ) (Xx : Matrix (Fin s.low) (Fin c) ℂ) (u : Fin w → ℂ) (x : Fin c → ℂ) :
    ∫ pt, ∑ comp : Fin 3,
      (star (∑ jl, (RW *ᵥ u) (finProdFinEquiv (comp, finProdFinEquiv jl)) * e jl pt) *
        (∑ jl : Fin s.Q1 × Fin s.Q1,
          (Xx.submatrix (Fin.castAdd _) id *ᵥ x) (finProdFinEquiv (comp, finProdFinEquiv jl)) *
            e (Fin.castLE s.Q1_jr jl.1, Fin.castLE s.Q1_jz jl.2) pt) +
       star (∑ jl, (RO *ᵥ u) (finProdFinEquiv (comp, finProdFinEquiv jl)) * e jl pt) *
        (∑ jl : Fin s.Q × Fin s.Q,
          (Xx.submatrix (Fin.natAdd _) id *ᵥ x) (finProdFinEquiv (comp, finProdFinEquiv jl)) *
            e (Fin.castLE s.Q_jr jl.1, Fin.castLE s.Q_jz jl.2) pt)) ∂μ =
    star u ⬝ᵥ (((lowMat s RW RO)ᴴ * Xx) *ᵥ x) := by
  have pairW := fun comp : Fin 3 => integral_pairing μ e orth int
    (fun jl : Fin s.Q1 × Fin s.Q1 => (Fin.castLE s.Q1_jr jl.1, Fin.castLE s.Q1_jz jl.2))
    (fun jl => (RW *ᵥ u) (finProdFinEquiv (comp, finProdFinEquiv jl)))
    (fun jl => (Xx.submatrix (Fin.castAdd _) id *ᵥ x) (finProdFinEquiv (comp, finProdFinEquiv jl)))
  have pairO := fun comp : Fin 3 => integral_pairing μ e orth int
    (fun jl : Fin s.Q × Fin s.Q => (Fin.castLE s.Q_jr jl.1, Fin.castLE s.Q_jz jl.2))
    (fun jl => (RO *ᵥ u) (finProdFinEquiv (comp, finProdFinEquiv jl)))
    (fun jl => (Xx.submatrix (Fin.natAdd _) id *ᵥ x) (finProdFinEquiv (comp, finProdFinEquiv jl)))
  rw [integral_finsetSum _ fun comp _ => (pairW comp).1.fun_add (pairO comp).1,
    Finset.sum_congr rfl fun comp _ => by rw [integral_add (pairW comp).1 (pairO comp).1, (pairW comp).2,
      (pairO comp).2], Finset.sum_add_distrib]
  rw [dot_gram]
  unfold dotProduct
  rw [Fin.sum_univ_add, sum_prod_places, sum_prod_places]
  congr 1 <;> refine Finset.sum_congr rfl fun comp _ => Finset.sum_congr rfl fun ⟨j, k⟩ _ => ?_
  · have l : (lowMat s RW RO *ᵥ u) (Fin.castAdd _ (finProdFinEquiv (comp, finProdFinEquiv (j, k)))) =
        (RW *ᵥ u) (finProdFinEquiv (comp, finProdFinEquiv
          (Fin.castLE s.Q1_jr j, Fin.castLE s.Q1_jz k))) := by
      simp only [lowMat, vcatM_castAdd, Matrix.mulVec, dotProduct,
        Matrix.submatrix_apply, id, lowPlaces_apply]
    rw [Pi.star_apply, l]
    rfl
  · have l : (lowMat s RW RO *ᵥ u) (Fin.natAdd _ (finProdFinEquiv (comp, finProdFinEquiv (j, k)))) =
        (RO *ᵥ u) (finProdFinEquiv (comp, finProdFinEquiv
          (Fin.castLE s.Q_jr j, Fin.castLE s.Q_jz k))) := by
      simp only [lowMat, vcatM_natAdd, Matrix.mulVec, dotProduct,
        Matrix.submatrix_apply, id, lowPlaces_apply]
    rw [Pi.star_apply, l]
    rfl

/-! ## Steps of `row_terms` -/

/-- The rows of one row mode against one seen mode: `row_W`, `row_O` of the pair, and `[Ω; V]` of the seen mode (with
`N` unknowns). -/
structure SeenMode (s : Sizes) (R N : ℕ) where
  rowW : BallMat .complex s.all R
  rowO : BallMat .complex s.all R
  OmV : BallMat .complex s.low N

/-- The exact matrices. -/
structure SeenExact (s : Sizes) (R N : ℕ) where
  RW : Matrix (Fin s.all) (Fin R) ℂ
  RO : Matrix (Fin s.all) (Fin R) ℂ
  Ov : Matrix (Fin s.low) (Fin N) ℂ

def SeenMode.Encloses {s : Sizes} {R N : ℕ} (A : SeenMode s R N) (x : SeenExact s R N) : Prop :=
  EnclosesMat A.rowW x.RW ∧ EnclosesMat A.rowO x.RO ∧ EnclosesMat A.OmV x.Ov

/-- `R_ij`: the rows against the curl and the velocity of the seen mode. -/
def SeenExact.cross {s : Sizes} {R N : ℕ} (x : SeenExact s R N) : Matrix (Fin R) (Fin N) ℂ :=
  (lowMat s x.RW x.RO)ᴴ * x.Ov

/-- The sum of a list of ball matrices as lines 1175 and 1217 form it: from the first one on, each sum rounded. -/
noncomputable def sumM (M : ArithModel) {r c : ℕ} (f : Fin m → BallMat .complex r c) : BallMat .complex r c :=
  match List.finRange m with
  | [] => zeroC r c
  | a :: l => l.foldl (fun acc i => addC M acc (f i)) (f a)

theorem sumM_encloses (M : ArithModel) {r c : ℕ} {f : Fin m → BallMat .complex r c}
    {F : Fin m → Matrix (Fin r) (Fin c) ℂ} (h : ∀ a, EnclosesMat (f a) (F a)) :
    EnclosesMat (sumM M f) (∑ a, F a) := by
  have go : ∀ (l : List (Fin m)) (A : BallMat .complex r c) (X : Matrix (Fin r) (Fin c) ℂ), EnclosesMat A X →
      EnclosesMat (l.foldl (fun acc i => addC M acc (f i)) A) (X + (l.map F).sum) := by
    intro l
    induction l with
    | nil => intro A X hA; simpa using hA
    | cons a l ih =>
      intro A X hA
      rw [List.foldl_cons, List.map_cons, List.sum_cons, ← add_assoc]
      exact ih _ _ (addC_encloses M hA (h a))
  rw [Fin.sum_univ_def]
  unfold sumM
  split
  · next e => rw [e]; exact zeroC_encloses r c
  · next a l e =>
    rw [e, List.map_cons, List.sum_cons]
    exact go l _ _ (h a)

lemma foldSteps_spec {ι : Type} {step : BallForm n J d → ι → Prog (BallForm n J d × Bool)}
    {Δ : ι → Form n J d}
    (spec : ∀ S a r, r ∈ step S a → r.2 = false →
      Adds S r.1 (Δ a) ∧ r.1.Fy = S.Fy ∧ r.1.H = S.H ∧ r.1.touched = S.touched) (l : List ι) :
    ∀ start out, out ∈ loopM step l start → out.2 = false →
      start.2 = false ∧ Adds start.1 out.1 (l.map Δ).sum ∧ out.1.Fy = start.1.Fy ∧ out.1.H = start.1.H ∧
        out.1.touched = start.1.touched := by
  induction l with
  | nil =>
    intro start out h fault
    rw [loopM, List.foldlM_nil, Prog.mem_pure] at h
    subst h
    exact ⟨fault, by simpa using Adds.refl out.1, rfl, rfl, rfl⟩
  | cons a l ih =>
    intro start out h fault
    rw [loopM, List.foldlM_cons] at h
    obtain ⟨mid, hmid, rest⟩ := Prog.mem_bind.1 h
    obtain ⟨r, hr, e⟩ := Prog.mem_bind.1 hmid
    rw [Prog.mem_pure] at e
    subst e
    obtain ⟨f0, adds, hy, hh, ht⟩ := ih _ _ rest fault
    simp only [Bool.or_eq_false_iff] at f0
    obtain ⟨one, by1, bh, bt⟩ := spec _ _ _ hr f0.2
    refine ⟨f0.1, ?_, hy.trans by1, hh.trans bh, ht.trans bt⟩
    rw [List.map_cons, List.sum_cons]
    exact one.trans adds

/-! ## `_CellFormPart4.row_terms` (lines 1115-1180) -/

/-- What `row_terms` reads for an own row mode `i` (part B or AB).
* `own`: `g.own`; `partB`: `has_part_B`; `Gamma`, `tau`, `ups`: the multiplier term;
* `closing`: one matrix for each block in `sources`;
* the `m` modes of other blocks that `i` sees, that have a port matrix `w` and are near (lines 1150-1158; own modes are
  passed over, their part is in `tail_terms`; none in part A). `colsW a`: their port columns;
* `near`: the near blocks of `sources`, only if `i` has port rows `rho` (line 1162); `colsU` their columns. -/
structure RowsOwn {n J : ℕ} (P : Places n J) (d : Fin J → ℕ) (s : Sizes) (i : Fin J) where
  own : BallMat .complex (P.r i) (d i + P.z i)
  partB : Bool
  Gamma : BallMat .complex (P.r i) (P.r i)
  tau : ℚ
  ups : ℚ
  G : ℕ
  closing : Fin G → BallMat .complex (P.r i) (P.r i)
  m : ℕ
  N : Fin m → ℕ
  pw : Fin m → ℕ
  seen : ∀ a, SeenMode s (P.r i) (N a)
  w : ∀ a, BallMat .complex (N a) (pw a)
  colsW : ∀ a, Fin (pw a) → Fin n
  nnear : ℕ
  near : Fin nnear → Fin G
  pu : ℕ
  rho : BallMat .complex (P.r i) pu
  colsU : Fin pu → Fin n

structure RowsOwnExact {n J : ℕ} {P : Places n J} {d : Fin J → ℕ} {s : Sizes} {i : Fin J} (A : RowsOwn P d s i) where
  own : Matrix (Fin (P.r i)) (Fin (d i + P.z i)) ℂ
  Gamma : Matrix (Fin (P.r i)) (Fin (P.r i)) ℂ
  closing : Fin A.G → Matrix (Fin (P.r i)) (Fin (P.r i)) ℂ
  seen : ∀ a, SeenExact s (P.r i) (A.N a)
  w : ∀ a, Matrix (Fin (A.N a)) (Fin (A.pw a)) ℂ
  rho : Matrix (Fin (P.r i)) (Fin A.pu) ℂ

section rows

variable {P : Places n J} {s : Sizes} {i : Fin J}

def RowsOwn.Encloses (A : RowsOwn P d s i) (x : RowsOwnExact A) : Prop :=
  EnclosesMat A.own x.own ∧ EnclosesMat A.Gamma x.Gamma ∧ (∀ g, EnclosesMat (A.closing g) (x.closing g)) ∧
  (∀ a, (A.seen a).Encloses (x.seen a)) ∧ (∀ a, EnclosesMat (A.w a) (x.w a)) ∧ EnclosesMat A.rho x.rho

/-- Lines 1129-1133: `-(1/tau + ups) Gamma`, then `-M_ig` for every `g` in `sources`, on the places of `u_i`. -/
noncomputable def multStep (S : BallForm n J d) (A : RowsOwn P d s i) : Prog (BallForm n J d × Bool) :=
  if A.partB then do
    let s0 ← fStep S (P.u i) (P.u i) A.Gamma (-(1 / A.tau + A.ups))
    loopM (fun S' g => fStep S' (P.u i) (P.u i) (A.closing g) (-1)) (List.finRange A.G) s0
  else pure (S, false)

/-- Lines 1163-1166 for one near block: `M_ig rho` at `(u_i, η)` and its adjoint. -/
noncomputable def nearStep (S : BallForm n J d) (A : RowsOwn P d s i) (g : Fin A.nnear) :
    Prog (BallForm n J d × Bool) := do
  let X ← calls.mm (A.closing (A.near g)) A.rho
  let S' ← symIntoStep S (P.u i) A.colsU X.1
  pure (S'.1, X.2 || S'.2)

/-- The exact term of an own row. -/
noncomputable def rowsOwnTerm (A : RowsOwn P d s i) (x : RowsOwnExact A) : Form n J d :=
  rowPairTerm P i i x.own +
  (if A.partB then fTerm (P.u i) (P.u i) (-(1 / A.tau + A.ups)) x.Gamma + ∑ g, fTerm (P.u i) (P.u i) (-1) (x.closing g)
    else 0) +
  ∑ a, symTerm (P.u i) (A.colsW a) 1 ((x.seen a).cross * x.w a) +
  ∑ g, symTerm (P.u i) A.colsU 1 (x.closing (A.near g) * x.rho)

theorem herm_rowsOwnTerm (A : RowsOwn P d s i) (x : RowsOwnExact A) (hG : A.partB = true → x.Gamma.IsHermitian)
    (hM : A.partB = true → ∀ g, (x.closing g).IsHermitian) : Herm (rowsOwnTerm A x) := by
  refine (((herm_rowPairTerm _ _ _ _).add ?_).add (Herm.sum _ fun a _ => herm_symTerm _ _ _ _)).add
    (Herm.sum _ fun g _ => herm_symTerm _ _ _ _)
  split_ifs with h
  · exact (herm_fTerm _ _ (hG h)).add (Herm.sum _ fun g _ => herm_fTerm _ _ (hM h g))
  · exact Herm.zero

/-- The value: the own row, minus the multiplier terms, plus the two port terms. -/
theorem value_rowsOwnTerm (A : RowsOwn P d s i) (x : RowsOwnExact A) (v : Fin n → ℂ) (y : ∀ j, Fin (d j) → ℂ) :
    (rowsOwnTerm A x).value v y =
      2 * (star (v ∘ P.u i) ⬝ᵥ (x.own *ᵥ modeVec P v y i)).re +
      (if A.partB then -((1 / A.tau + A.ups : ℚ) : ℝ) * qf x.Gamma (v ∘ P.u i) - ∑ g, qf (x.closing g) (v ∘ P.u i)
        else 0) +
      ∑ a, 2 * (star (v ∘ P.u i) ⬝ᵥ (((x.seen a).cross * x.w a) *ᵥ (v ∘ A.colsW a))).re +
      ∑ g, 2 * (star (v ∘ P.u i) ⬝ᵥ ((x.closing (A.near g) * x.rho) *ᵥ (v ∘ A.colsU))).re := by
  have sym : ∀ {c : ℕ} (cols : Fin c → Fin n) (Y : Matrix (Fin (P.r i)) (Fin c) ℂ),
      (symTerm (P.u i) cols 1 Y : Form n J d).value v y = 2 * (star (v ∘ P.u i) ⬝ᵥ (Y *ᵥ (v ∘ cols))).re := by
    intro c cols Y
    rw [value_symTerm]; push_cast; ring
  rw [rowsOwnTerm, value_add, value_add, value_add, value_rowPairTerm, value_sum, value_sum]
  simp only [sym]
  congr 3
  split_ifs
  · rw [value_add, value_sum, value_fTerm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun g _ => ?_)
    · simp only [qf]; push_cast; ring
    · rw [value_fTerm]; simp only [qf]; push_cast; ring
  · exact Form.value_zero _ _

/-! ### A row of another block (lines 1167-1180) -/

/-- What `row_terms` reads for a row mode of another block that sees own modes (part AB).
* `R`: the number of its rows (its multipliers are **not** unknowns of this cell);
* `js`: the own modes that it sees; `Mcl`: `closing_inverse(i, own_group)`;
* `sel`: those of `js` with a port matrix, if the two blocks are near, else none; `colsW`: the port columns of the own
  block (the same for all its modes; glue). Without them `pw = 0` and `nsel = 0`;
* `rho`, `colsU`: the port rows of `i` and their columns, if `i` has them and the blocks are near, else `pu = 0`. -/
structure SourceRow {n J : ℕ} (P : Places n J) (d : Fin J → ℕ) (s : Sizes) where
  R : ℕ
  m : ℕ
  js : Fin m → Fin J
  seen : ∀ a, SeenMode s R (d (js a) + P.z (js a))
  Mcl : BallMat .complex R R
  nsel : ℕ
  sel : Fin nsel → Fin m
  pw : ℕ
  w : ∀ b, BallMat .complex (d (js (sel b)) + P.z (js (sel b))) pw
  colsW : Fin pw → Fin n
  pu : ℕ
  rho : BallMat .complex R pu
  colsU : Fin pu → Fin n

structure SourceExact {n J : ℕ} {P : Places n J} {d : Fin J → ℕ} {s : Sizes} (A : SourceRow P d s) where
  seen : ∀ a, SeenExact s A.R (d (A.js a) + P.z (A.js a))
  Mcl : Matrix (Fin A.R) (Fin A.R) ℂ
  w : ∀ b, Matrix (Fin (d (A.js (A.sel b)) + P.z (A.js (A.sel b)))) (Fin A.pw) ℂ
  rho : Matrix (Fin A.R) (Fin A.pu) ℂ

def SourceRow.Encloses (A : SourceRow P d s) (x : SourceExact A) : Prop :=
  (∀ a, (A.seen a).Encloses (x.seen a)) ∧ EnclosesMat A.Mcl x.Mcl ∧ (∀ b, EnclosesMat (A.w b) (x.w b)) ∧
  EnclosesMat A.rho x.rho

/-- The vector `z` of the page:
`Σ_j R_ij T_j - [Σ_j R_ij w_j + M_il rho_i] η`. -/
noncomputable def sourceVec (A : SourceRow P d s) (x : SourceExact A) (v : Fin n → ℂ) (y : ∀ j, Fin (d j) → ℂ) :
    Fin A.R → ℂ :=
  (∑ a, (x.seen a).cross *ᵥ modeVec P v y (A.js a)) -
    ((∑ b, (x.seen (A.sel b)).cross * x.w b) *ᵥ (v ∘ A.colsW) + (x.Mcl * x.rho) *ᵥ (v ∘ A.colsU))

/-- A common list of places for two lists (`np.unique` of line 147), with the positions of each list in it. -/
structure PortUnion {a e : ℕ} (colsW : Fin a → Fin n) (colsU : Fin e → Fin n) where
  c : ℕ
  cols : Fin c → Fin n
  posW : Fin a → Fin c
  posU : Fin e → Fin c
  inj : Function.Injective cols
  atW : ∀ i, cols (posW i) = colsW i
  atU : ∀ i, cols (posU i) = colsU i
  only : ∀ i, cols i ∈ Set.range colsW ∨ cols i ∈ Set.range colsU

theorem PortUnion.nonempty {a e : ℕ} (colsW : Fin a → Fin n) (colsU : Fin e → Fin n) :
    Nonempty (PortUnion colsW colsU) := by
  classical
  let t : Finset (Fin n) := Finset.univ.image colsW ∪ Finset.univ.image colsU
  have hW : ∀ i, colsW i ∈ t := fun i =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hU : ∀ i, colsU i ∈ t := fun i =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  refine ⟨⟨t.card, fun i => (t.equivFin.symm i).1, fun i => t.equivFin ⟨colsW i, hW i⟩,
    fun i => t.equivFin ⟨colsU i, hU i⟩, fun i j h => t.equivFin.symm.injective (Subtype.ext h),
    fun i => by simp, fun i => by simp, fun i => ?_⟩⟩
  rcases Finset.mem_union.1 (t.equivFin.symm i).2 with h | h
  · obtain ⟨k, -, e⟩ := Finset.mem_image.1 h
    exact Or.inl ⟨k, e⟩
  · obtain ⟨k, -, e⟩ := Finset.mem_image.1 h
    exact Or.inr ⟨k, e⟩

/-- Lines 1177-1179 with `merge_columns` (lines 141-153): the port columns `W` and `U`, with sign `-1`, times `L`.
If no place is named twice they stay side by side; otherwise they are first added on the common places. -/
noncomputable def portRest {R a e : ℕ} (L : BallMat .complex R R) (colsW : Fin a → Fin n) (colsU : Fin e → Fin n)
    (W : BallMat .complex R a) (U : BallMat .complex R e) : Prog (PortBalls n R × Bool) :=
  if Function.Injective (Fin.append colsW colsU) then do
    let X ← calls.mm L (negM W)
    let Y ← calls.mm L (negM U)
    pure (⟨a + e, Fin.append colsW colsU, hcat X.1 Y.1⟩, X.2 || Y.2)
  else do
    let t ← Prog.any (α := PortUnion colsW colsU) fun _ => True
    let G1 ← calls.accumulate (zeroC R t.c) id t.posW W 1
    let G2 ← calls.accumulate G1.1 id t.posU U 1
    let X ← calls.mm L (negM G2.1)
    pure (⟨t.c, t.cols, X.1⟩, G1.2 || G2.2 || X.2)

theorem scatter_id_mulVec {r a c : ℕ} (pos : Fin a → Fin c) (X : Matrix (Fin r) (Fin a) ℂ) (w : Fin c → ℂ) :
    scatter id pos X *ᵥ w = X *ᵥ (w ∘ pos) := by
  unfold scatter
  rw [sel_id, Matrix.conjTranspose_one, Matrix.one_mul, ← Matrix.mulVec_mulVec, sel_mulVec]

lemma portRest_spec {R a e : ℕ} {L : BallMat .complex R R} {colsW : Fin a → Fin n} {colsU : Fin e → Fin n}
    {W : BallMat .complex R a} {U : BallMat .complex R e} {out : PortBalls n R × Bool}
    (h : out ∈ portRest L colsW colsU W U) (fault : out.2 = false) (hW : Function.Injective colsW)
    (hU : Function.Injective colsU) {Lx : Matrix (Fin R) (Fin R) ℂ} {Wx : Matrix (Fin R) (Fin a) ℂ}
    {Ux : Matrix (Fin R) (Fin e) ℂ} (eL : EnclosesMat L Lx) (eW : EnclosesMat W Wx) (eU : EnclosesMat U Ux) :
    Function.Injective out.1.cols ∧ (∀ i, out.1.cols i ∈ Set.range colsW ∨ out.1.cols i ∈ Set.range colsU) ∧
    ∃ Z : Matrix (Fin R) (Fin out.1.c) ℂ, EnclosesMat out.1.w Z ∧
      ∀ v : Fin n → ℂ, Z *ᵥ (v ∘ out.1.cols) = -(Lx *ᵥ (Wx *ᵥ (v ∘ colsW) + Ux *ᵥ (v ∘ colsU))) := by
  unfold portRest at h
  split_ifs at h with inj
  · simp only [Prog.mem_bind, Prog.mem_pure] at h
    obtain ⟨X, hX, Y, hY, rfl⟩ := h
    simp only [Bool.or_eq_false_iff] at fault
    refine ⟨inj, fun i => ?_, hcatM (Lx * -Wx) (Lx * -Ux),
      hcat_encloses (hX fault.1 _ _ eL (negM_encloses eW)) (hY fault.2 _ _ eL (negM_encloses eU)), fun v => ?_⟩
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · exact Or.inl ⟨i, (Fin.append_left _ _ _).symm⟩
      · exact Or.inr ⟨i, (Fin.append_right _ _ _).symm⟩
    · have c : v ∘ Fin.append colsW colsU = Fin.append (v ∘ colsW) (v ∘ colsU) := by
        funext k
        refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;> simp
      change hcatM (Lx * -Wx) (Lx * -Ux) *ᵥ (v ∘ Fin.append colsW colsU) = _
      rw [c, hcatM_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.neg_mulVec, Matrix.neg_mulVec,
        Matrix.mulVec_neg, Matrix.mulVec_neg, Matrix.mulVec_add, neg_add]
  · simp only [Prog.mem_bind, Prog.mem_pure, Prog.mem_any] at h
    obtain ⟨t, -, G1, h1, G2, h2, X, hX, rfl⟩ := h
    simp only [Bool.or_eq_false_iff] at fault
    obtain ⟨⟨f1, f2⟩, f3⟩ := fault
    have pW : Function.Injective t.posW := fun i j h => hW (by rw [← t.atW, ← t.atW, h])
    have pU : Function.Injective t.posU := fun i j h => hU (by rw [← t.atU, ← t.atU, h])
    have g1 := (h1 f1 Function.injective_id pW).2 0 Wx (zeroC_encloses _ _) eW
    have g2 := (h2 f2 Function.injective_id pU).2 _ Ux g1 eU
    refine ⟨t.inj, t.only, _, hX f3 _ _ eL (negM_encloses g2), fun v => ?_⟩
    have aW : (v ∘ t.cols) ∘ t.posW = v ∘ colsW := funext fun i => congrArg v (t.atW i)
    have aU : (v ∘ t.cols) ∘ t.posU = v ∘ colsU := funext fun i => congrArg v (t.atU i)
    rw [← Matrix.mulVec_mulVec, Matrix.neg_mulVec, Matrix.mulVec_neg, Rat.cast_one, one_smul, one_smul, zero_add,
      Matrix.add_mulVec, scatter_id_mulVec, scatter_id_mulVec, aW, aU]

lemma portRest_exists [CellCalls.Total] {R a e : ℕ} (L : BallMat .complex R R) (colsW : Fin a → Fin n)
    (colsU : Fin e → Fin n) (W : BallMat .complex R a) (U : BallMat .complex R e) :
    ∃ r, (r, false) ∈ portRest L colsW colsU W U := by
  unfold portRest
  split_ifs
  · obtain ⟨X, hX⟩ := calls.mm.exists_result L (negM W)
    obtain ⟨Y, hY⟩ := calls.mm.exists_result L (negM U)
    exact ⟨_, _, hX, _, hY, rfl⟩
  · obtain ⟨t⟩ := PortUnion.nonempty colsW colsU
    obtain ⟨G1, h1⟩ := calls.accumulate.exists_result (zeroC R t.c) id t.posW W 1
    obtain ⟨G2, h2⟩ := calls.accumulate.exists_result G1 id t.posU U 1
    obtain ⟨X, hX⟩ := calls.mm.exists_result L (negM G2)
    exact ⟨_, t, trivial, _, h1, _, h2, _, hX, rfl⟩

/-- `f = 1 / (1 - eps)`, an exact fraction (line 1180). -/
noncomputable def shareFactor (eps : Float64Val) : Prog ℚ :=
  Prog.any fun f => (f : ℝ) = 1 / (1 - eps.val)

theorem shareFactor_exists {eps : Float64Val} (fin : eps.IsFin) : ∃ f, f ∈ shareFactor eps := by
  obtain ⟨a, e, -, -, h⟩ := (isFloat64_val fin).1
  refine ⟨1 / (1 - (a : ℚ) * (2 : ℚ) ^ e), ?_⟩
  change ((1 / (1 - (a : ℚ) * (2 : ℚ) ^ e) : ℚ) : ℝ) = _
  rw [h]; push_cast; rfl

/-- The two kinds of row modes of `row_terms`. In part A a row mode of another block changes nothing, and so does one
that sees no own mode (lines 1134-1136). -/
inductive RowCase {n J : ℕ} (P : Places n J) (d : Fin J → ℕ) (s : Sizes) where
  | own (i : Fin J) (A : RowsOwn P d s i)
  | other (A : SourceRow P d s)

lemma multStep_spec (good : P.Good) {S : BallForm n J d} {A : RowsOwn P d s i} {x : RowsOwnExact A}
    (h : A.Encloses x) {out : BallForm n J d × Bool} (ran : out ∈ multStep S A) (fault : out.2 = false) :
    Adds S out.1 (if A.partB then fTerm (P.u i) (P.u i) (-(1 / A.tau + A.ups)) x.Gamma +
        ∑ g, fTerm (P.u i) (P.u i) (-1) (x.closing g) else 0) ∧
      out.1.Fy = S.Fy ∧ out.1.H = S.H ∧ out.1.touched = S.touched := by
  unfold multStep at ran
  split_ifs at ran ⊢ with hb
  · obtain ⟨s0, h0, h1⟩ := Prog.mem_bind.1 ran
    have spec : ∀ (S' : BallForm n J d) (g : Fin A.G) r,
        r ∈ fStep S' (P.u i) (P.u i) (A.closing g) (-1) → r.2 = false →
        Adds S' r.1 (fTerm (P.u i) (P.u i) (-1) (x.closing g)) ∧ r.1.Fy = S'.Fy ∧ r.1.H = S'.H ∧
          r.1.touched = S'.touched := by
      intro S' g r hr f
      obtain ⟨a, b1, b2, b3⟩ := fStep_spec (good.u_injective i) (good.u_injective i) hr f
      exact ⟨a _ (h.2.2.1 g), b1, b2, b3⟩
    obtain ⟨f0, adds, y1, h2, t1⟩ := foldSteps_spec spec _ _ _ h1 fault
    obtain ⟨a, b1, b2, b3⟩ := fStep_spec (good.u_injective i) (good.u_injective i) h0 f0
    rw [← Fin.sum_univ_def] at adds
    exact ⟨(a _ h.2.1).trans adds, y1.trans b1, h2.trans b2, t1.trans b3⟩
  · rw [Prog.mem_pure] at ran
    subst ran
    exact ⟨Adds.refl S, rfl, rfl, rfl⟩

/-- **The two halves pair up** (a check of all signs; step 8 of `Common/CellForm.md`). For a positive definite `M`, let
`c` be the exact coupling `Σ_j R_ij T_j` and `e = [Σ_j R_ij w_j + M ρ_i] η`. The leaf of the row adds
`2 Re u* e - u* M u` (and `2 Re u* c` is what the true form has); the leaf of the source subtracts `z* M⁻¹ z` with
`z = c - e`. Together this is at most `2 Re u* c`. -/
theorem _CellFormPart4.row_terms.halves {r : ℕ} (M : Matrix (Fin r) (Fin r) ℂ) (pd : M.PosDef)
    (u c e : Fin r → ℂ) :
    (2 * (star u ⬝ᵥ e).re - qf M u) + -qf M⁻¹ (c - e) ≤ 2 * (star u ⬝ᵥ c).re := by
  have key : ∀ z : Fin r → ℂ, -qf M u - qf M⁻¹ z ≤ 2 * (star u ⬝ᵥ z).re := by
    intro z
    have hM : Mᴴ = M := pd.isHermitian.eq
    have hI : (M⁻¹)ᴴ = M⁻¹ := pd.isHermitian.inv.eq
    have unit : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).1 pd.isUnit
    have nonneg : 0 ≤ qf M (u + M⁻¹ *ᵥ z) := pd.posSemidef.re_dotProduct_nonneg _
    have a : M *ᵥ (M⁻¹ *ᵥ z) = z := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M unit, Matrix.one_mulVec]
    have b : star (M⁻¹ *ᵥ z) ⬝ᵥ (M *ᵥ u) = star z ⬝ᵥ u := by
      rw [Matrix.star_mulVec, hI, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M unit,
        Matrix.one_mulVec]
    have c' : star (M⁻¹ *ᵥ z) ⬝ᵥ z = star z ⬝ᵥ (M⁻¹ *ᵥ z) := by
      rw [Matrix.star_mulVec, hI, ← Matrix.dotProduct_mulVec]
    have flip : (star z ⬝ᵥ u).re = (star u ⬝ᵥ z).re := by
      rw [Matrix.star_dotProduct, Complex.star_def, Complex.conj_re]
    have expand : qf M (u + M⁻¹ *ᵥ z) = qf M u + 2 * (star u ⬝ᵥ z).re + qf M⁻¹ z := by
      unfold qf
      rw [Matrix.mulVec_add, a, star_add, add_dotProduct, dotProduct_add, dotProduct_add, b, c']
      simp only [Complex.add_re, flip]
      ring
    linarith
  have := key (c - e)
  have split : (star u ⬝ᵥ (c - e)).re = (star u ⬝ᵥ c).re - (star u ⬝ᵥ e).re := by
    rw [dotProduct_sub, Complex.sub_re]
  linarith

/-! ## `_CellFormPart4._row_terms_part_B` (lines 1182-1218) -/

/-- The modes of one source block that an own row mode `i` sees, with port matrix and near (lines 1190-1196). `colsW`:
the port columns of that block. -/
structure PortGroup (n : ℕ) (s : Sizes) (R : ℕ) where
  m : ℕ
  N : Fin m → ℕ
  seen : ∀ a, SeenMode s R (N a)
  pw : ℕ
  w : ∀ a, BallMat .complex (N a) pw
  colsW : Fin pw → Fin n

structure PortGroupExact {n : ℕ} {s : Sizes} {R : ℕ} (A : PortGroup n s R) where
  seen : ∀ a, SeenExact s R (A.N a)
  w : ∀ a, Matrix (Fin (A.N a)) (Fin A.pw) ℂ

def PortGroup.Encloses {R : ℕ} (A : PortGroup n s R) (x : PortGroupExact A) : Prop :=
  (∀ a, (A.seen a).Encloses (x.seen a)) ∧ ∀ a, EnclosesMat (A.w a) (x.w a)

/-- `Σ_j R_ij w_j` over the modes of the group. -/
noncomputable def PortGroupExact.sum {R : ℕ} {A : PortGroup n s R} (x : PortGroupExact A) :
    Matrix (Fin R) (Fin A.pw) ℂ := ∑ a, (x.seen a).cross * x.w a

/-- What part B reads for an own row mode: the groups by source block, and, if `i` has port rows `rho`, the closing
matrices of the near blocks (line 1214). -/
structure PartBOwn {n J : ℕ} (P : Places n J) (s : Sizes) (i : Fin J) where
  G : ℕ
  group : Fin G → PortGroup n s (P.r i)
  nnear : ℕ
  closing : Fin nnear → BallMat .complex (P.r i) (P.r i)
  pu : ℕ
  rho : BallMat .complex (P.r i) pu
  colsU : Fin pu → Fin n

structure PartBOwnExact {n J : ℕ} {P : Places n J} {s : Sizes} {i : Fin J} (A : PartBOwn P s i) where
  group : ∀ g, PortGroupExact (A.group g)
  closing : Fin A.nnear → Matrix (Fin (P.r i)) (Fin (P.r i)) ℂ
  rho : Matrix (Fin (P.r i)) (Fin A.pu) ℂ

def PartBOwn.Encloses (A : PartBOwn P s i) (x : PartBOwnExact A) : Prop :=
  (∀ g, (A.group g).Encloses (x.group g)) ∧ (∀ g, EnclosesMat (A.closing g) (x.closing g)) ∧
  EnclosesMat A.rho x.rho

/-- Lines 1214-1218: the sum of the near closing matrices, times `rho`. With no near block nothing happens. -/
noncomputable def closedStep (M : ArithModel) (S : BallForm n J d) (A : PartBOwn P s i) :
    Prog (BallForm n J d × Bool) :=
  if A.nnear = 0 then pure (S, false) else do
    let X ← calls.mm (sumM M A.closing) A.rho
    let S' ← symStep S (P.u i) A.colsU X.1 1
    pure (S'.1, X.2 || S'.2)

noncomputable def partBTerm (A : PartBOwn P s i) (x : PartBOwnExact A) : Form n J d :=
  ∑ g, symTerm (P.u i) (A.group g).colsW 1 (x.group g).sum +
  symTerm (P.u i) A.colsU 1 ((∑ g, x.closing g) * x.rho)

/-- An entry of `pending_sources` (line 1213): the own modes, the columns of `(y, ξ, x)`, two port parts with their
places and factors, and `eps`. `close_sources` subtracts the square of the vector that it stands for. -/
structure Waiting (n J m R total a e : ℕ) where
  srcs : Fin m → Fin J
  Y : BallMat .complex R total
  colsW : Fin a → Fin n
  portW : BallMat .complex R a
  factorW : ℚ
  colsU : Fin e → Fin n
  portU : BallMat .complex R e
  factorU : ℚ
  eps : Float64Val

/-- What part B reads for a row mode of another block: the own modes `js` that it sees (lines 1193-1196), the closing
matrix, the port matrices `w a` (zero balls for a mode without; `pw = 0` if none has one or the blocks are not near),
and the port rows (`pu = 0` if it has none or the blocks are not near). -/
structure PartBSource {n J : ℕ} (P : Places n J) (d : Fin J → ℕ) (s : Sizes) where
  R : ℕ
  m : ℕ
  js : Fin m → Fin J
  seen : ∀ a, SeenMode s R (d (js a) + P.z (js a))
  Mcl : BallMat .complex R R
  pw : ℕ
  w : ∀ a, BallMat .complex (d (js a) + P.z (js a)) pw
  colsW : Fin pw → Fin n
  pu : ℕ
  rho : BallMat .complex R pu
  colsU : Fin pu → Fin n

structure PartBSourceExact {n J : ℕ} {P : Places n J} {d : Fin J → ℕ} {s : Sizes} (A : PartBSource P d s) where
  seen : ∀ a, SeenExact s A.R (d (A.js a) + P.z (A.js a))
  Mcl : Matrix (Fin A.R) (Fin A.R) ℂ
  w : ∀ a, Matrix (Fin (d (A.js a) + P.z (A.js a))) (Fin A.pw) ℂ
  rho : Matrix (Fin A.R) (Fin A.pu) ℂ

def PartBSource.Encloses (A : PartBSource P d s) (x : PartBSourceExact A) : Prop :=
  (∀ a, (A.seen a).Encloses (x.seen a)) ∧ EnclosesMat A.Mcl x.Mcl ∧ (∀ a, EnclosesMat (A.w a) (x.w a)) ∧
  EnclosesMat A.rho x.rho

/-- The same vector `z` as in `row_terms`. -/
noncomputable def partBVec (A : PartBSource P d s) (x : PartBSourceExact A) (v : Fin n → ℂ)
    (y : ∀ j, Fin (d j) → ℂ) : Fin A.R → ℂ :=
  (∑ a, (x.seen a).cross *ᵥ modeVec P v y (A.js a)) -
    ((∑ a, (x.seen a).cross * x.w a) *ᵥ (v ∘ A.colsW) + (x.Mcl * x.rho) *ᵥ (v ∘ A.colsU))

/-- The type of the entry for `A`. -/
abbrev PartBSource.Entry (A : PartBSource P d s) : Type :=
  Waiting n J A.m A.R (∑ a, (d (A.js a) + P.z (A.js a))) A.pw A.pu

/-- The two kinds of row modes of `_row_terms_part_B`. -/
inductive PartBCase {n J : ℕ} (P : Places n J) (d : Fin J → ℕ) (s : Sizes) where
  | own (i : Fin J) (A : PartBOwn P s i)
  | other (A : PartBSource P d s)

/-- The result: the state for an own row, the entry of the waiting list for another one. -/
def PartBCase.Result : PartBCase P d s → Type
  | .own _ _ => BallForm n J d × Bool
  | .other A => Option A.Entry × Bool

lemma value_partBTerm (A : PartBOwn P s i) (x : PartBOwnExact A) (v : Fin n → ℂ)
    (y : ∀ j, Fin (d j) → ℂ) :
    (partBTerm A x : Form n J d).value v y =
      ∑ g, 2 * (star (v ∘ P.u i) ⬝ᵥ ((x.group g).sum *ᵥ (v ∘ (A.group g).colsW))).re +
      2 * (star (v ∘ P.u i) ⬝ᵥ (((∑ g, x.closing g) * x.rho) *ᵥ (v ∘ A.colsU))).re := by
  have sym : ∀ {c : ℕ} (cols : Fin c → Fin n) (Y : Matrix (Fin (P.r i)) (Fin c) ℂ),
      (symTerm (P.u i) cols 1 Y : Form n J d).value v y = 2 * (star (v ∘ P.u i) ⬝ᵥ (Y *ᵥ (v ∘ cols))).re := by
    intro c cols Y
    rw [value_symTerm]; push_cast; ring
  rw [partBTerm, value_add, value_sum]
  simp only [sym]

end rows

end cells.cell_form
