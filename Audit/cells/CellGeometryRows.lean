import Audit.cells.CellGeometryEnergyModel

/-!
# `CellGeometry._own_rows`: model, enclosures, `Gamma`, `yV`, `yZ`; conclusion 5 elsewhere

Page: `cell_geometry.md`, lines 746-798.

The model: the rounded steps on the card, for all sizes. The exact matrices that Arb computes (`R_proj`, `rho`,
`d_r`, `d_z`, the values `e` of the basis at the ends, the change of basis `C`) are arguments.

Here: `CellGeometry._own_rows.arithmetic`: without a report the five results enclose the matrices that the same
formulas give on the exact matrices. Conclusions 2, 3 and 4 of the page (`Gamma`, `yV`, `yZ`), with the integrals, are
`CellGeometry._own_rows.rows` in `CellGeometryRowsInt.lean`. Conclusion 5 (`y0` is the pairing with
`-Δv + ½v + ½(r∂_r+z∂_z)v + ∇p`) is stated there as `CellGeometry._own_rows.Contract` and proved in
`CellGeometryRowsY0Join.lean` (`CellGeometry._own_rows.pairing_y0`), for fields with continuous first derivatives.
-/

open NSOrbit NSOrbit.KitFloat Common arith.backends arith.kernels.balls
open Polynomial (C derivative)
open MeasureTheory
open scoped Matrix Polynomial ComplexConjugate ComplexOrder Kronecker

noncomputable section
namespace cells.cell_geometry

/-! ### Small operations on balls -/

/-- `-x` in `evaluate`. -/
noncomputable def negC {m n : ℕ} (A : BallMat .complex m n) : BallMat .complex m n :=
  fun i j => BallOf.neg (k := .complex) (A i j)

lemma negC_encloses {m n : ℕ} {A : BallMat .complex m n} {X : Matrix (Fin m) (Fin n) ℂ} (h : EnclosesMat A X) :
    EnclosesMat (negC A) (-X) := fun i j => BallOf.neg_encloses (h i j)

/-- A difference in `evaluate`. -/
noncomputable def subC (M : ArithModel) {m n : ℕ} (A B : BallMat .complex m n) : BallMat .complex m n :=
  fun i j => ballSub M (A i j) (B i j)

lemma subC_encloses (M : ArithModel) {m n : ℕ} {A B : BallMat .complex m n} {X Y : Matrix (Fin m) (Fin n) ℂ}
    (hA : EnclosesMat A X) (hB : EnclosesMat B Y) : EnclosesMat (subC M A B) (X - Y) :=
  fun i j => ballSub_encloses M (hA i j) (hB i j)

/-- The exact result of `resize`: the rows `(j, l)` of an `n1 × n2` list, cut off or filled with zeros to
`m1 × m2`. -/
def resizeM {m1 m2 n1 n2 w : ℕ} (X : Matrix (Fin (n1 * n2)) (Fin w) ℂ) : Matrix (Fin (m1 * m2)) (Fin w) ℂ :=
  fun r => if h : (finProdFinEquiv.symm r).1.val < n1 ∧ (finProdFinEquiv.symm r).2.val < n2 then
    X (finProdFinEquiv (⟨_, h.1⟩, ⟨_, h.2⟩)) else 0

def castR {k : Kind} {a b w : ℕ} (h : a = b) (A : BallMat k a w) : BallMat k b w := fun i => A (Fin.cast h.symm i)

def castRM {a b w : ℕ} (h : a = b) (X : Matrix (Fin a) (Fin w) ℂ) : Matrix (Fin b) (Fin w) ℂ :=
  fun i => X (Fin.cast h.symm i)

lemma castR_encloses {a b w : ℕ} (h : a = b) {A : BallMat .complex a w} {X : Matrix (Fin a) (Fin w) ℂ}
    (e : EnclosesMat A X) : EnclosesMat (castR h A) (castRM h X) := fun _ _ => e _ _

/-- `on_r` with any Arb matrix that contains `x`. -/
noncomputable def onR (M : ArithModel) (ar : arith.MatrixCallsLong.Backend) (dispatch : Bool) (smw : ℕ)
    {m n nz w : ℕ} (x : Matrix (Fin m) (Fin n) ℝ) (B : BallMat .complex (n * nz) w) :
    Prog (BallMat .complex (m * nz) w × Bool) := do
  let X ← Prog.any fun X : Fin m → Fin n → Arb => ∀ i j, (X i j).Contains (x i j)
  CellGeometry.on_r M ar dispatch smw X B

noncomputable def onZ (M : ArithModel) (ar : arith.MatrixCallsLong.Backend) (dispatch : Bool) (smw : ℕ)
    {m n jn w : ℕ} (x : Matrix (Fin m) (Fin n) ℝ) (B : BallMat .complex (jn * n) w) :
    Prog (BallMat .complex (jn * m) w × Bool) := do
  let X ← Prog.any fun X : Fin m → Fin n → Arb => ∀ i j, (X i j).Contains (x i j)
  CellGeometry.on_z M ar dispatch smw X B

lemma onR_encloses (M : ArithModel) (ar : arith.MatrixCallsLong.Backend)
    (fits : arith.MatrixCallsLong.BackendFits ar) (dispatch : Bool) (smw : ℕ) {m n nz w : ℕ}
    {x : Matrix (Fin m) (Fin n) ℝ} {B : BallMat .complex (n * nz) w} {Y : Matrix (Fin (n * nz)) (Fin w) ℂ}
    (h : EnclosesMat B Y) {out : BallMat .complex (m * nz) w × Bool} (returned : out ∈ onR M ar dispatch smw x B)
    (no_report : out.2 = false) : EnclosesMat out.1 (actR x Y) := by
  unfold onR at returned
  simp only [Prog.mem_bind] at returned
  obtain ⟨X, hX, run⟩ := returned
  exact CellGeometry.on_r.contract M ar fits dispatch smw hX h run no_report

lemma onZ_encloses (M : ArithModel) (ar : arith.MatrixCallsLong.Backend)
    (fits : arith.MatrixCallsLong.BackendFits ar) (dispatch : Bool) (smw : ℕ) {m n jn w : ℕ}
    {x : Matrix (Fin m) (Fin n) ℝ} {B : BallMat .complex (jn * n) w} {Y : Matrix (Fin (jn * n)) (Fin w) ℂ}
    (h : EnclosesMat B Y) {out : BallMat .complex (jn * m) w × Bool} (returned : out ∈ onZ M ar dispatch smw x B)
    (no_report : out.2 = false) : EnclosesMat out.1 (actZ x Y) := by
  unfold onZ at returned
  simp only [Prog.mem_bind] at returned
  obtain ⟨X, hX, run⟩ := returned
  exact CellGeometry.on_z.contract M ar fits dispatch smw hX h run no_report

/-! ### `resize`, lines 279-286 -/

/-- `CellGeometry.resize` for sizes that differ, which is so in both calls of `_own_rows` (lines 757 and 773): `on_r`
with the table of the corner of `I`, then `on_z`. -/
noncomputable def resizeP (M : ArithModel) (ar : arith.MatrixCallsLong.Backend) (dispatch : Bool) (smw : ℕ)
    {n1 n2 w : ℕ} (m1 m2 : ℕ) (A : BallMat .complex (n1 * n2) w) : Prog (BallMat .complex (m1 * m2) w × Bool) := do
  let R ← onR M ar dispatch smw (eye m1 n1) A
  let Z ← onZ M ar dispatch smw (eye m2 n2) R.1
  pure (Z.1, R.2 || Z.2)

/-- The two corners of `I` cut off or fill up with zeros. -/
lemma resize_exact {m1 m2 n1 n2 w : ℕ} (X : Matrix (Fin (n1 * n2)) (Fin w) ℂ) :
    actZ (eye m2 n2) (actR (eye m1 n1) X) = (resizeM X : Matrix (Fin (m1 * m2)) (Fin w) ℂ) := by
  have one : ∀ (a b : ℕ) (i : Fin a) (f : Fin b → ℂ), (∑ l : Fin b, (eye a b i l : ℂ) * f l) =
      if h : i.val < b then f ⟨i.val, h⟩ else 0 := by
    intro a b i f
    split_ifs with h
    · rw [Finset.sum_eq_single (⟨i.val, h⟩ : Fin b)]
      · simp [eye]
      · intro l _ ne
        have : i.val ≠ l.val := fun e => ne (Fin.ext e.symm)
        simp [eye, this]
      · exact fun no => absurd (Finset.mem_univ _) no
    · refine Finset.sum_eq_zero fun l _ => ?_
      have : i.val ≠ l.val := fun e => h (e ▸ l.isLt)
      simp [eye, this]
  ext r c
  obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective r
  unfold actZ actR resizeM
  simp only [Equiv.symm_apply_apply]
  refine (one m2 n2 i _).trans ?_
  by_cases h2 : i.val < n2
  · rw [dif_pos h2]
    refine (one m1 n1 j _).trans ?_
    by_cases h1 : j.val < n1
    · rw [dif_pos h1, dif_pos ⟨h1, h2⟩]
    · rw [dif_neg h1, dif_neg (fun h => h1 h.1)]
      rfl
  · rw [dif_neg h2, dif_neg (fun h => h2 h.2)]
    rfl

lemma resizeP_encloses (M : ArithModel) (ar : arith.MatrixCallsLong.Backend)
    (fits : arith.MatrixCallsLong.BackendFits ar) (dispatch : Bool) (smw : ℕ) {m1 m2 n1 n2 w : ℕ}
    {A : BallMat .complex (n1 * n2) w} {X : Matrix (Fin (n1 * n2)) (Fin w) ℂ} (h : EnclosesMat A X)
    {out : BallMat .complex (m1 * m2) w × Bool} (returned : out ∈ resizeP M ar dispatch smw m1 m2 A)
    (no_report : out.2 = false) : EnclosesMat out.1 (resizeM X) := by
  unfold resizeP at returned
  simp only [Prog.mem_bind, Prog.mem_pure] at returned
  obtain ⟨R, hR, Z, hZ, rfl⟩ := returned
  simp only [Bool.or_eq_false_iff] at no_report
  have a := onR_encloses M ar fits dispatch smw h hR no_report.1
  have b := onZ_encloses M ar fits dispatch smw a hZ no_report.2
  rwa [resize_exact] at b

/-! ### The model -/

/-- The exact matrices of `_own_rows`. -/
structure RowData (Q q : ℕ) where
  /-- `R_proj`, line 762 (axis only). -/
  Rproj : Matrix (Fin (Q + 1)) (Fin (Q + 1)) ℝ
  /-- `square(rho)`. -/
  rho : Matrix (Fin (Q + 1)) (Fin (Q + 1)) ℝ
  dr : Matrix (Fin (Q + 1)) (Fin (Q + 1)) ℝ
  dz : Matrix (Fin (Q + 1)) (Fin (Q + 1)) ℝ
  /-- The values of the basis at the sides L, R, B, T (with the factor `r` on L, R). -/
  e : Fin 4 → Matrix (Fin (q + 1)) (Fin 1) ℝ
  /-- `block(RB.C, qn, qn)`. -/
  C : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ

/-- The five results and the mark of the fault word. -/
structure OwnRows (Q m w : ℕ) where
  phi : Fin 3 → BallMat .complex ((Q + 1) * (Q + 1)) m
  Gamma : BallMat .complex m m
  y0 : BallMat .complex m w
  yV : BallMat .complex m w
  yZ : BallMat .complex m w
  fault : Bool

/-- `c`, the component of `s` on the side `f`: 0 on the sides L, R, 2 on B, T. -/
def sideC (f : Fin 4) : Fin 3 := if f.val < 2 then 0 else 2

/-- `ε`. -/
def sideSign (f : Fin 4) : ℚ := if f = 0 ∨ f = 2 then -1 else 1

/-- The sides that have a term: all, without L on an axis cell. -/
def sides (axis : Bool) : List (Fin 4) := if axis then [1, 2, 3] else [0, 1, 2, 3]

open Classical in
/-- The trace of one test field on the side `f`, lines 791-793. -/
noncomputable def traceB (M : ArithModel) (ar : arith.MatrixCallsLong.Backend) (dispatch : Bool) (smw : ℕ)
    {Q q m : ℕ} (d : RowData Q q) (f : Fin 4) (phi0 : BallMat .complex ((q + 1) * (q + 1)) m) :
    Prog (BallMat .complex (q + 1) m × Bool) :=
  if f.val < 2 then do
    let t ← onR M ar dispatch smw (d.e f)ᵀ phi0
    pure (castR (one_mul (q + 1)) t.1, t.2)
  else do
    let z ← onZ M ar dispatch smw (d.e f)ᵀ phi0
    let T ← tableOf M d.C
    let P ← mm_real M ar dispatch smw T (castR (mul_one (q + 1)) z.1)
    pure (P.1, z.2 || P.2)

/-- The two terms of one side, lines 794-796: `ε ∫ r φ̄_a s_ac` and `ε ∫ r φ̄_c p`. -/
structure SideTerms (m w : ℕ) where
  t1 : BallMat .complex m w
  t2 : BallMat .complex m w
  fault : Bool

open Classical in
noncomputable def sideB (M : ArithModel) (ar : arith.MatrixCallsLong.Backend) (dispatch : Bool) (smw : ℕ)
    {Q q m w : ℕ} (d : RowData Q q) (f : Fin 4) (phi0 : Fin 3 → BallMat .complex ((q + 1) * (q + 1)) m)
    (face : Fin 4 → Fin 3 → Fin 3 → BallMat .complex (q + 1) w) (pres : Fin 4 → BallMat .complex q w) :
    Prog (SideTerms m w) := do
  let tr ← Prog.each fun a => traceB M ar dispatch smw d f (phi0 a)
  let H1 ← hmC M ar dispatch smw (stackRows fun a => (tr a).1) (stackRows fun a => face f a (sideC f))
  let H2 ← hmC M ar dispatch smw (fun i j => (tr (sideC f)).1 i.castSucc j) (pres f)
  let t1 ← BallBackend.scale M (sideSign f) H1.1
  let t2 ← BallBackend.scale M (sideSign f) H2.1
  pure ⟨t1, t2, decide (∃ a, (tr a).2 = true) || H1.2 || H2.2⟩

/-- `N_k φ`, lines 760-770 (on an axis cell divided by `r`). -/
noncomputable def nphiB (M : ArithModel) (ar : arith.MatrixCallsLong.Backend) (dispatch : Bool) (smw : ℕ) {Q q m : ℕ}
    (k : ℤ) (axis : Bool) (d : RowData Q q) (phi : Fin 3 → BallMat .complex ((Q + 1) * (Q + 1)) m) :
    Prog ((Fin 3 → BallMat .complex ((Q + 1) * (Q + 1)) m) × Bool) :=
  if axis then do
    let P1 ← onR M ar dispatch smw d.Rproj (phi 1)
    let P0 ← onR M ar dispatch smw d.Rproj (phi 0)
    pure (![negC P1.1, P0.1, zeroC _ _], P1.2 || P0.2)
  else do
    let t0 ← BallBackend.scaleC M 0 (k : ℚ) (phi 0)
    let t1 ← BallBackend.scaleC M 0 (k : ℚ) (phi 1)
    let t2 ← BallBackend.scaleC M 0 (k : ℚ) (phi 2)
    pure (![subC M t0 (phi 1), addC M t1 (phi 0), t2], false)

open Classical in
/-- **`_own_rows`**, lines 749-798. `phi0` are the three results of `_tests` (`m` test fields), `V`, `strain`, `face`,
`pres` the fields that `_construct_theta` sets (`w` numbers of a mode). The exact zeros on the side `r = 0` of an axis
cell are not formed. -/
noncomputable def CellGeometry._own_rows (M : ArithModel) (ar : arith.MatrixCallsLong.Backend) (dispatch : Bool)
    (smw : ℕ) {Q q m w : ℕ} (k : ℤ) (axis : Bool) (d : RowData Q q)
    (phi0 : Fin 3 → BallMat .complex ((q + 1) * (q + 1)) m) (V : Fin 3 → BallMat .complex (Q * Q) w)
    (strain : Fin 3 → Fin 3 → BallMat .complex ((Q + 1) * (Q + 1)) w)
    (face : Fin 4 → Fin 3 → Fin 3 → BallMat .complex (q + 1) w) (pres : Fin 4 → BallMat .complex q w) :
    Prog (OwnRows Q m w) := do
  -- 757
  let rs ← Prog.each fun a => resizeP M ar dispatch smw (Q + 1) (Q + 1) (phi0 a)
  let phi : Fin 3 → BallMat .complex ((Q + 1) * (Q + 1)) m := fun a => (rs a).1
  -- 760-770
  let N ← nphiB M ar dispatch smw k axis d phi
  let rp ← Prog.each fun a => onR M ar dispatch smw d.rho (phi a)
  -- 773-774
  let rq ← Prog.each fun a => resizeP M ar dispatch smw Q Q (rp a).1
  let yV ← hmC M ar dispatch smw (stackRows fun a => (rq a).1) (stackRows V)
  let H ← hmC M ar dispatch smw (stackRows fun a => (rp a).1) (stackRows fun a => strain a 2)
  let yZ ← BallBackend.scale M (1 / 2) H.1
  -- 776-779
  let Dr ← Prog.each fun a => onR M ar dispatch smw d.dr (phi a)
  let Dz ← Prog.each fun a => onZ M ar dispatch smw d.dz (rp a).1
  let Y ← hmC M ar dispatch smw
    (stackRows fun ac : Fin (3 * 3) =>
      ![(Dr (finProdFinEquiv.symm ac).1).1, N.1 (finProdFinEquiv.symm ac).1, (Dz (finProdFinEquiv.symm ac).1).1]
        (finProdFinEquiv.symm ac).2)
    (stackRows fun ab : Fin (3 * 3) => strain (finProdFinEquiv.symm ab).1 (finProdFinEquiv.symm ab).2)
  let half ← BallBackend.scale M (1 / 2) yV.1
  -- 781-796
  let E ← Prog.each fun f => sideB M ar dispatch smw d f phi0 face pres
  let y0 := (sides axis).foldl (fun y f => addC M (subC M y (E f).t1) (E f).t2) (addC M Y.1 half)
  let G ← hmC M ar dispatch smw (stackRows phi) (stackRows fun a => (rp a).1)
  pure ⟨phi, G.1, y0, yV.1, yZ,
    decide (∃ a, (rs a).2 = true ∨ (rq a).2 = true) || N.2 || decide (∃ a, (rp a).2 = true) || yV.2 || H.2 || decide (∃ a, (Dr a).2 = true ∨ (Dz a).2 = true) ||
      Y.2 || decide (∃ f, (E f).fault = true) || G.2⟩

/-! ### The exact matrices -/

section Exact

variable {Q q m w : ℕ} (k : ℤ) (axis : Bool) (d : RowData Q q)
  (F : Fin 3 → Matrix (Fin ((q + 1) * (q + 1))) (Fin m) ℂ)

def phiE (a : Fin 3) : Matrix (Fin ((Q + 1) * (Q + 1))) (Fin m) ℂ := resizeM (F a)

/-- `N_k φ`, on an axis cell divided by `r`. -/
noncomputable def nphiE : Fin 3 → Matrix (Fin ((Q + 1) * (Q + 1))) (Fin m) ℂ :=
  if axis then ![-actR d.Rproj (phiE F 1), actR d.Rproj (phiE F 0), 0]
  else ![ik k • phiE F 0 - phiE F 1, ik k • phiE F 1 + phiE F 0, ik k • phiE F 2]

noncomputable def rphiE (a : Fin 3) : Matrix (Fin ((Q + 1) * (Q + 1))) (Fin m) ℂ := actR d.rho (phiE F a)

noncomputable def gammaE : Matrix (Fin m) (Fin m) ℂ :=
  (stackM fun a => phiE (Q := Q) F a)ᴴ * stackM (rphiE d F)

noncomputable def yVE (V : Fin 3 → Matrix (Fin (Q * Q)) (Fin w) ℂ) : Matrix (Fin m) (Fin w) ℂ :=
  (stackM fun a => resizeM (m1 := Q) (m2 := Q) (rphiE d F a))ᴴ * stackM V

noncomputable def yZE (S : Fin 3 → Fin 3 → Matrix (Fin ((Q + 1) * (Q + 1))) (Fin w) ℂ) :
    Matrix (Fin m) (Fin w) ℂ :=
  (1 / 2 : ℂ) • ((stackM (rphiE d F))ᴴ * stackM fun a => S a 2)

noncomputable def traceE (f : Fin 4) (X : Matrix (Fin ((q + 1) * (q + 1))) (Fin m) ℂ) :
    Matrix (Fin (q + 1)) (Fin m) ℂ :=
  if f.val < 2 then castRM (one_mul (q + 1)) (actR (d.e f)ᵀ X)
  else cx d.C * castRM (mul_one (q + 1)) (actZ (d.e f)ᵀ X)

noncomputable def side1E (f : Fin 4) (FS : Fin 4 → Fin 3 → Fin 3 → Matrix (Fin (q + 1)) (Fin w) ℂ) :
    Matrix (Fin m) (Fin w) ℂ :=
  (sideSign f : ℂ) • ((stackM fun a => traceE d f (F a))ᴴ * stackM fun a => FS f a (sideC f))

noncomputable def side2E (f : Fin 4) (P : Fin 4 → Matrix (Fin q) (Fin w) ℂ) : Matrix (Fin m) (Fin w) ℂ :=
  (sideSign f : ℂ) • (((traceE d f (F (sideC f))).submatrix Fin.castSucc id)ᴴ * P f)

noncomputable def y0E (V : Fin 3 → Matrix (Fin (Q * Q)) (Fin w) ℂ)
    (S : Fin 3 → Fin 3 → Matrix (Fin ((Q + 1) * (Q + 1))) (Fin w) ℂ)
    (FS : Fin 4 → Fin 3 → Fin 3 → Matrix (Fin (q + 1)) (Fin w) ℂ) (P : Fin 4 → Matrix (Fin q) (Fin w) ℂ) :
    Matrix (Fin m) (Fin w) ℂ :=
  (sides axis).foldl (fun y f => y - side1E d F f FS + side2E d F f P)
    ((stackM fun ac : Fin (3 * 3) =>
        ![actR d.dr (phiE F (finProdFinEquiv.symm ac).1), nphiE k axis d F (finProdFinEquiv.symm ac).1,
          actZ d.dz (rphiE d F (finProdFinEquiv.symm ac).1)] (finProdFinEquiv.symm ac).2)ᴴ *
      stackM (fun ab : Fin (3 * 3) => S (finProdFinEquiv.symm ab).1 (finProdFinEquiv.symm ab).2) +
      (1 / 2 : ℂ) • yVE d F V)

end Exact

lemma mark_false {ι : Type} (f : ι → Bool) {inst : Decidable (∃ a, f a = true)}
    (h : @decide (∃ a, f a = true) inst = false) : ∀ a, f a = false := fun a =>
  Bool.eq_false_iff.2 fun t => @of_decide_eq_false _ inst h ⟨a, t⟩

section Lemmas

variable (M : ArithModel) (ar : arith.MatrixCallsLong.Backend) (fits : arith.MatrixCallsLong.BackendFits ar)
  (dispatch : Bool) (smw : ℕ) {Q q m w : ℕ}

include fits

lemma nphiB_encloses (k : ℤ) (axis : Bool) (d : RowData Q q)
    {F : Fin 3 → Matrix (Fin ((q + 1) * (q + 1))) (Fin m) ℂ}
    {phi : Fin 3 → BallMat .complex ((Q + 1) * (Q + 1)) m} (ephi : ∀ a, EnclosesMat (phi a) (phiE F a))
    {out : (Fin 3 → BallMat .complex ((Q + 1) * (Q + 1)) m) × Bool}
    (returned : out ∈ nphiB M ar dispatch smw k axis d phi) (no_report : out.2 = false) :
    ∀ a, EnclosesMat (out.1 a) (nphiE k axis d F a) := by
  unfold nphiB at returned
  cases axis with
  | false =>
    simp only [Bool.false_eq_true, if_false, Prog.mem_bind, Prog.mem_pure] at returned
    obtain ⟨t0, h0, t1, h1, t2, h2, rfl⟩ := returned
    intro a
    unfold nphiE
    simp only [Bool.false_eq_true, if_false]
    have e0 := scale_ik M k (ephi 0) h0
    have e1 := scale_ik M k (ephi 1) h1
    have e2 := scale_ik M k (ephi 2) h2
    fin_cases a
    · exact subC_encloses M e0 (ephi 1)
    · exact addC_encloses M e1 (ephi 0)
    · exact e2
  | true =>
    simp only [eq_self_iff_true, if_true, Prog.mem_bind, Prog.mem_pure] at returned
    obtain ⟨P1, h1, P0, h0, rfl⟩ := returned
    simp only [Bool.or_eq_false_iff] at no_report
    have e1 := onR_encloses M ar fits dispatch smw (ephi 1) h1 no_report.1
    have e0 := onR_encloses M ar fits dispatch smw (ephi 0) h0 no_report.2
    intro a
    unfold nphiE
    simp only [eq_self_iff_true, if_true]
    fin_cases a
    · exact negC_encloses e1
    · exact e0
    · exact zeroC_encloses _ _

lemma traceB_encloses (d : RowData Q q) (f : Fin 4) {phi0 : BallMat .complex ((q + 1) * (q + 1)) m}
    {X : Matrix (Fin ((q + 1) * (q + 1))) (Fin m) ℂ} (e0 : EnclosesMat phi0 X)
    {out : BallMat .complex (q + 1) m × Bool} (returned : out ∈ traceB M ar dispatch smw d f phi0)
    (no_report : out.2 = false) : EnclosesMat out.1 (traceE d f X) := by
  unfold traceB at returned
  unfold traceE
  split_ifs at returned ⊢ with side
  -- all sizes are written out: left to unification, they cost more than the limit
  · simp only [Prog.mem_bind, Prog.mem_pure] at returned
    obtain ⟨t, ht, e⟩ := returned
    have no : t.2 = false := by
      rw [e] at no_report
      exact no_report
    have a := onR_encloses M ar fits dispatch smw (m := 1) (n := q + 1) (nz := q + 1) (w := m)
      (x := (d.e f)ᵀ) (B := phi0) (Y := X) e0 ht no
    have b := castR_encloses (a := 1 * (q + 1)) (b := q + 1) (w := m) (one_mul (q + 1)) a
    rw [e]
    exact b
  · simp only [Prog.mem_bind, Prog.mem_pure] at returned
    obtain ⟨z, hz, T, hT, Pr, run, e⟩ := returned
    have no : z.2 = false ∧ Pr.2 = false := by
      rw [e] at no_report
      exact Bool.or_eq_false_iff.1 no_report
    have ez := onZ_encloses M ar fits dispatch smw (m := 1) (n := q + 1) (jn := q + 1) (w := m)
      (x := (d.e f)ᵀ) (B := phi0) (Y := X) e0 hz no.1
    have ec := castR_encloses (a := (q + 1) * 1) (b := q + 1) (w := m) (mul_one (q + 1)) ez
    have p := mm_real.encloses M ar fits dispatch smw run no.2 (tableOf_encloses M hT) ec
    rw [e]
    exact p

lemma sideB_encloses (d : RowData Q q) (f : Fin 4) {phi0 : Fin 3 → BallMat .complex ((q + 1) * (q + 1)) m}
    {F : Fin 3 → Matrix (Fin ((q + 1) * (q + 1))) (Fin m) ℂ} (eF : ∀ a, EnclosesMat (phi0 a) (F a))
    {face : Fin 4 → Fin 3 → Fin 3 → BallMat .complex (q + 1) w}
    {FS : Fin 4 → Fin 3 → Fin 3 → Matrix (Fin (q + 1)) (Fin w) ℂ}
    (eFS : ∀ f a b, EnclosesMat (face f a b) (FS f a b)) {pres : Fin 4 → BallMat .complex q w}
    {P : Fin 4 → Matrix (Fin q) (Fin w) ℂ} (eP : ∀ f, EnclosesMat (pres f) (P f)) {out : SideTerms m w}
    (returned : out ∈ sideB M ar dispatch smw d f phi0 face pres) (no_report : out.fault = false) :
    EnclosesMat out.t1 (side1E d F f FS) ∧ EnclosesMat out.t2 (side2E d F f P) := by
  unfold sideB at returned
  simp only [Prog.mem_bind, Prog.mem_pure, Prog.mem_each] at returned
  obtain ⟨tr, htr, H1, h1, H2, h2, t1, s1, t2, s2, eq⟩ := returned
  rw [eq] at no_report ⊢
  simp only [Bool.or_eq_false_iff] at no_report
  obtain ⟨⟨m0, m1⟩, m2⟩ := no_report
  have etr : ∀ a, EnclosesMat (tr a).1 (traceE d f (F a)) := fun a =>
    traceB_encloses M ar fits dispatch smw d f (eF a) (htr a) (mark_false (fun a => (tr a).2) m0 a)
  have a1 := hmC_encloses M ar fits dispatch smw h1 m1 (stack_encloses etr)
    (stack_encloses fun a => eFS f a (sideC f))
  have a2 := hmC_encloses M ar fits dispatch smw h2 m2
    (X := (traceE d f (F (sideC f))).submatrix Fin.castSucc id) (fun i j => etr _ i.castSucc j) (eP f)
  exact ⟨(BallBackend.scale.contract M H1.1).1 _ t1 s1 _ a1, (BallBackend.scale.contract M H2.1).1 _ t2 s2 _ a2⟩

omit fits in
lemma fold_encloses (d : RowData Q q) (F : Fin 3 → Matrix (Fin ((q + 1) * (q + 1))) (Fin m) ℂ)
    (FS : Fin 4 → Fin 3 → Fin 3 → Matrix (Fin (q + 1)) (Fin w) ℂ) (P : Fin 4 → Matrix (Fin q) (Fin w) ℂ)
    (E : Fin 4 → SideTerms m w)
    (eSide : ∀ f, EnclosesMat (E f).t1 (side1E d F f FS) ∧ EnclosesMat (E f).t2 (side2E d F f P)) :
    ∀ (l : List (Fin 4)) (y : BallMat .complex m w) (Yx : Matrix (Fin m) (Fin w) ℂ), EnclosesMat y Yx →
      EnclosesMat (l.foldl (fun y f => addC M (subC M y (E f).t1) (E f).t2) y)
        (l.foldl (fun y f => y - side1E d F f FS + side2E d F f P) Yx) := by
  intro l
  induction l with
  | nil => intro y Yx h; exact h
  | cons f l ih =>
    intro y Yx h
    exact ih _ _ (addC_encloses M (subC_encloses M h (eSide f).1) (eSide f).2)

end Lemmas

/-- **The enclosures.** Without a report the results enclose the exact matrices. -/
theorem CellGeometry._own_rows.arithmetic (M : ArithModel) (ar : arith.MatrixCallsLong.Backend)
    (fits : arith.MatrixCallsLong.BackendFits ar) (dispatch : Bool) (smw : ℕ) {Q q m w : ℕ} (k : ℤ) (axis : Bool)
    (d : RowData Q q) {phi0 : Fin 3 → BallMat .complex ((q + 1) * (q + 1)) m}
    {F : Fin 3 → Matrix (Fin ((q + 1) * (q + 1))) (Fin m) ℂ} (eF : ∀ a, EnclosesMat (phi0 a) (F a))
    {V : Fin 3 → BallMat .complex (Q * Q) w} {Vx : Fin 3 → Matrix (Fin (Q * Q)) (Fin w) ℂ}
    (eV : ∀ a, EnclosesMat (V a) (Vx a)) {strain : Fin 3 → Fin 3 → BallMat .complex ((Q + 1) * (Q + 1)) w}
    {S : Fin 3 → Fin 3 → Matrix (Fin ((Q + 1) * (Q + 1))) (Fin w) ℂ} (eS : ∀ a b, EnclosesMat (strain a b) (S a b))
    {face : Fin 4 → Fin 3 → Fin 3 → BallMat .complex (q + 1) w}
    {FS : Fin 4 → Fin 3 → Fin 3 → Matrix (Fin (q + 1)) (Fin w) ℂ}
    (eFS : ∀ f a b, EnclosesMat (face f a b) (FS f a b)) {pres : Fin 4 → BallMat .complex q w}
    {P : Fin 4 → Matrix (Fin q) (Fin w) ℂ} (eP : ∀ f, EnclosesMat (pres f) (P f)) {out : OwnRows Q m w}
    (returned : out ∈ CellGeometry._own_rows M ar dispatch smw k axis d phi0 V strain face pres)
    (no_report : out.fault = false) :
    (∀ a, EnclosesMat (out.phi a) (phiE F a)) ∧ EnclosesMat out.Gamma (gammaE d F) ∧
    EnclosesMat out.y0 (y0E k axis d F Vx S FS P) ∧ EnclosesMat out.yV (yVE d F Vx) ∧
    EnclosesMat out.yZ (yZE d F S) := by
  unfold CellGeometry._own_rows at returned
  simp only [Prog.mem_bind, Prog.mem_pure, Prog.mem_each] at returned
  obtain ⟨rs, hrs, N, hN, rp, hrp, rq, hrq, yV, hyV, H, hH, yZ, hyZ, Dr, hDr, Dz, hDz, Y, hY, half, hhalf, E, hE,
    G, hG, rfl⟩ := returned
  simp only [Bool.or_eq_false_iff] at no_report
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨n0, n1⟩, n2⟩, n3⟩, n4⟩, n5⟩, n6⟩, n7⟩, n8⟩ := no_report
  have marks0 : ∀ a, (rs a).2 = false ∧ (rq a).2 = false := fun a => by
    have no := of_decide_eq_false n0
    exact ⟨Bool.eq_false_iff.2 fun h => no ⟨a, Or.inl h⟩, Bool.eq_false_iff.2 fun h => no ⟨a, Or.inr h⟩⟩
  have ephi : ∀ a, EnclosesMat (rs a).1 (phiE F a) := fun a =>
    resizeP_encloses M ar fits dispatch smw (eF a) (hrs a) (marks0 a).1
  have erp : ∀ a, EnclosesMat (rp a).1 (rphiE d F a) := fun a =>
    onR_encloses M ar fits dispatch smw (ephi a) (hrp a) (mark_false (fun a => (rp a).2) n2 a)
  have erq : ∀ a, EnclosesMat (rq a).1 (resizeM (m1 := Q) (m2 := Q) (rphiE d F a)) := fun a =>
    resizeP_encloses M ar fits dispatch smw (erp a) (hrq a) (marks0 a).2
  have eN := nphiB_encloses M ar fits dispatch smw k axis d (F := F) ephi hN n1
  have aV := hmC_encloses M ar fits dispatch smw hyV n3 (stack_encloses erq) (stack_encloses eV)
  have aH := hmC_encloses M ar fits dispatch smw hH n4 (stack_encloses erp) (stack_encloses fun a => eS a 2)
  have half_cast : (((1 / 2 : ℚ)) : ℂ) = 1 / 2 := by norm_num
  have aZ : EnclosesMat yZ (yZE d F S) := by
    have h := (BallBackend.scale.contract M H.1).1 (1 / 2) yZ hyZ _ aH
    rwa [half_cast] at h
  have aHalf : EnclosesMat half ((1 / 2 : ℂ) • yVE d F Vx) := by
    have h := (BallBackend.scale.contract M yV.1).1 (1 / 2) half hhalf _ aV
    rwa [half_cast] at h
  have marks : ∀ a, (Dr a).2 = false ∧ (Dz a).2 = false := fun a => by
    have no := of_decide_eq_false n5
    exact ⟨Bool.eq_false_iff.2 fun h => no ⟨a, Or.inl h⟩, Bool.eq_false_iff.2 fun h => no ⟨a, Or.inr h⟩⟩
  have eDr : ∀ a, EnclosesMat (Dr a).1 (actR d.dr (phiE F a)) := fun a =>
    onR_encloses M ar fits dispatch smw (ephi a) (hDr a) (marks a).1
  have eDz : ∀ a, EnclosesMat (Dz a).1 (actZ d.dz (rphiE d F a)) := fun a =>
    onZ_encloses M ar fits dispatch smw (erp a) (hDz a) (marks a).2
  have eX : ∀ a c, EnclosesMat (![(Dr a).1, N.1 a, (Dz a).1] c)
      (![actR d.dr (phiE F a), nphiE k axis d F a, actZ d.dz (rphiE d F a)] c) := by
    intro a c
    fin_cases c
    · exact eDr a
    · exact eN a
    · exact eDz a
  have aY := hmC_encloses M ar fits dispatch smw hY n6
    (stack_encloses (X := fun ac : Fin (3 * 3) =>
      ![actR d.dr (phiE F (finProdFinEquiv.symm ac).1), nphiE k axis d F (finProdFinEquiv.symm ac).1,
        actZ d.dz (rphiE d F (finProdFinEquiv.symm ac).1)] (finProdFinEquiv.symm ac).2) fun ac => eX _ _)
    (stack_encloses fun ab : Fin (3 * 3) => eS (finProdFinEquiv.symm ab).1 (finProdFinEquiv.symm ab).2)
  have eSide : ∀ f, EnclosesMat (E f).t1 (side1E d F f FS) ∧ EnclosesMat (E f).t2 (side2E d F f P) := fun f =>
    sideB_encloses M ar fits dispatch smw d f eF eFS eP (hE f) (mark_false (fun f => (E f).fault) n7 f)
  have aG := hmC_encloses M ar fits dispatch smw hG n8 (stack_encloses ephi) (stack_encloses erp)
  have a0 := fold_encloses M d F FS P E eSide (sides axis) _ _ (addC_encloses M aY aHalf)
  exact ⟨ephi, aG, a0, aV, aZ⟩

end cells.cell_geometry
end

#print axioms cells.cell_geometry.CellGeometry._own_rows.arithmetic
