import Audit.orbit.cell_grid
import Audit.orbit.tables
import Audit.Common.ProductRules

/-!
# The rule of one cell, with the error `E` that the program computes

`orbit/cell_grid.md`, `CellGrid.weights`: line 297 (the product of the two tables of weights) and line 300
(`E = (E_t + E_x + E_t E_x) (1 + 2^-50)` in doubles). `SignedCellRule.cell_signed` puts together
`radial_weights_on_cell.contract`, `angular_weights_on_cell.contract`, `CellGrid.weights.contract` and the product of
two signed rules: the balls of the output enclose the weights of a signed rule of the cell with error `E`, `E` being the
double of line 300, roundings included. `SignedCellRule.cell_upper` is the same for `signed = 0`.
-/

open MeasureTheory Polynomial NSOrbit NSOrbit.KitFloat Common orbit.tables orbit.cell_grid ProductRules

namespace SignedCellRule

/-- What the theorems take from the test of `ball_on_card` (lines 32-42) for the column `(h, l, r)`: a finite high word
and `|l| <= u |h|`, the product rounded. In addition a finite radius: the program tests `r >= 0` but not that `r` is
finite; a ball with an infinite radius claims nothing. -/
def CardTest (M : ArithModel) (r : RealBall) : Prop :=
  r.hi.IsFin ∧ r.lo.IsFin ∧ r.rad.IsFin ∧ |r.lo.val| ≤ M.rn (u * |r.hi.val|)

/-- A column of `arb_to_ball` that passes the test of `ball_on_card` encloses its number. -/
lemma encloses_of_column (M : ArithModel) {r : RealBall} {x : ℝ} (col : Column r x) (test : CardTest M r) :
    Encloses r x := by
  obtain ⟨hh, hl, hr, low⟩ := test
  exact Encloses.of_rounded_test M hh hl hr low (col.2 hr).2.2.2.1

/-- A signed rule with error `E1` is one with every larger error. -/
lemma signedRule_mono {ι P : Type} [Fintype ι] [MeasurableSpace P] {W : ι → ℝ} {node : ι → P} {μ : Measure P}
    {A : (P → ℂ) → Prop} {E1 E2 : ℝ} (h : SignedRule W node μ A E1) (le : E1 ≤ E2) : SignedRule W node μ A E2 := by
  obtain ⟨e, b, r⟩ := h
  exact ⟨e, fun p => (b p).trans le, r⟩

/-- **The signed rule of a cell with the program's `E`.** `colT`, `Et` and `colX`, `Ex` are the outputs of the two table
functions with `signed = 1`, `(w, E)` that of `CellGrid.weights`. `len1`, `len2`: the test "Gauss rule too short"
(line 292) for the degrees of the two interpolations. `testT`, `testX`: `CardTest`, the test of
`ball_on_card` with a finite radius. -/
theorem cell_signed (M : ArithModel) {a b z v : ℝ} (a0 : 0 ≤ a) (ab : a < b) (b1 : b ≤ 1) (z0 : 0 ≤ z) (zv : z < v)
    (v1 : v ≤ 1) {N1 N2 : ℕ} {y1 c1 : Fin N1 → ℝ} {y2 c2 : Fin N2 → ℝ} (gauss1 : GaussRule01 N1 y1 c1)
    (gauss2 : GaussRule01 N2 y2 c2) (kt ks kd ky kv : ℕ) {L0 rc : ℝ} (L0p : 0 < L0) (rcp : 0 < rc) {n m : ℕ}
    (n1 : 1 ≤ n) (n32 : n ≤ 32) (m1 : 1 ≤ m) (m32 : m ≤ 32)
    (len1 : radialDeg kt ks kd n ≤ 2 * N1 - 1) (len2 : angularDeg ky kv m ≤ 2 * N2 - 1)
    {colT : Fin N1 → RealBall} {Et : Float64Val} {colX : Fin N2 → RealBall} {Ex : Float64Val}
    (callT : (colT, Et) ∈ radial_weights_on_cell M a b y1 c1 kt ks kd L0 rc n true)
    (callX : (colX, Ex) ∈ angular_weights_on_cell M z v y2 c2 ky kv m true)
    (testT : ∀ i, CardTest M (colT i)) (testX : ∀ j, CardTest M (colX j))
    {w : Fin (N1 * N2) → RealBall} {E : Float64Val} (out : (w, E) ∈ CellGrid.weights M colT Et colX Ex)
    (Efin : E.IsFin) :
    ∃ (W : Fin N1 → ℝ) (V : Fin N2 → ℝ),
      (∀ i j, Encloses (w (finProdFinEquiv (i, j))) (W i * V j)) ∧
      SignedRule (fun p : Fin N1 × Fin N2 => W p.1 * V p.2) (fun p => (nodeOn a b y1 p.1, nodeOn z v y2 p.2))
        ((cellMeasure a b (radialVol L0)).prod (volume.restrict (Set.Ioo z v)))
        (ProdAdmC (AdmC a b N1 (radialDeg kt ks kd n) (radialVol L0) (radialOm L0 rc kt ks kd))
          (AdmC z v N2 (angularDeg ky kv m) (fun _ => 1) (angularOm ky kv)) (cellMeasure a b (radialVol L0))
          (volume.restrict (Set.Ioo z v)) (nodeOn a b y1)) E.val := by
  have test : Et.IsFin ∧ Ex.IsFin ∧ 0 ≤ Et.val ∧ 0 ≤ Ex.val := by
    have o := out
    rw [CellGrid.weights_def] at o
    obtain ⟨⟨⟩, t, _⟩ := o
    exact t
  obtain ⟨_, p, e, _, _, _, _, colsT, _, signT⟩ :=
    radial_weights_on_cell.contract M a0 ab b1 gauss1 kt ks kd L0p rcp n1 n32 true colT Et callT
  obtain ⟨_, q, f, _, _, _, _, colsX, _, signX⟩ :=
    angular_weights_on_cell.contract M z0 zv v1 gauss2 ky kv m1 m32 true colX Ex callX
  obtain ⟨_, hT⟩ := signT rfl
  obtain ⟨_, hX⟩ := signX rfl
  obtain ⟨bigT, _, ruleT⟩ := hT test.1
  obtain ⟨bigX, _, ruleX⟩ := hX test.2.1
  have c := CellGrid.weights.contract M colT Et colX Ex (noUF_of_errors bigT bigX) w E out
  obtain ⟨_, enc, _, bound⟩ := c
  refine ⟨exactWeight a b y1 c1 (radialVol L0) (radialOm L0 rc kt ks kd) p 0,
    exactWeight z v y2 c2 (fun _ => 1) (angularOm ky kv) q 0, fun i j => ?_, ?_⟩
  · exact enc i j _ _ (encloses_of_column M (colsT i) (testT i)) (encloses_of_column M (colsX j) (testX j))
  · exact signedRule_mono (signedRule_cells a0 b1 z0 v1 L0p rcp kt ks kd ky kv len1 len2 ruleT ruleX)
      (bound Efin).1

/-- **The upper rule of a cell** (`signed = 0`): the balls of the output enclose positive weights of a rule that bounds
the integral of every admissible `G >= 0` from above. -/
theorem cell_upper (M : ArithModel) {a b z v : ℝ} (a0 : 0 ≤ a) (ab : a < b) (b1 : b ≤ 1) (z0 : 0 ≤ z) (zv : z < v)
    (v1 : v ≤ 1) {N1 N2 : ℕ} {y1 c1 : Fin N1 → ℝ} {y2 c2 : Fin N2 → ℝ} (gauss1 : GaussRule01 N1 y1 c1)
    (gauss2 : GaussRule01 N2 y2 c2) (kt ks kd ky kv : ℕ) {L0 rc : ℝ} (L0p : 0 < L0) (rcp : 0 < rc) {n m : ℕ}
    (n1 : 1 ≤ n) (n32 : n ≤ 32) (m1 : 1 ≤ m) (m32 : m ≤ 32)
    {colT : Fin N1 → RealBall} {Et : Float64Val} {colX : Fin N2 → RealBall} {Ex : Float64Val}
    (callT : (colT, Et) ∈ radial_weights_on_cell M a b y1 c1 kt ks kd L0 rc n false)
    (callX : (colX, Ex) ∈ angular_weights_on_cell M z v y2 c2 ky kv m false)
    (testT : ∀ i, CardTest M (colT i)) (testX : ∀ j, CardTest M (colX j))
    {w : Fin (N1 * N2) → RealBall} {E : Float64Val} (out : (w, E) ∈ CellGrid.weights M colT Et colX Ex) :
    ∃ (W : Fin N1 → ℝ) (V : Fin N2 → ℝ),
      (∀ i j, Encloses (w (finProdFinEquiv (i, j))) (W i * V j)) ∧
      UpperRule (fun p : Fin N1 × Fin N2 => W p.1 * V p.2) (fun p => (nodeOn a b y1 p.1, nodeOn z v y2 p.2))
        ((cellMeasure a b (radialVol L0)).prod (volume.restrict (Set.Ioo z v)))
        (ProdAdm (Adm a b N1 (radialDeg kt ks kd n) (radialVol L0) (radialOm L0 rc kt ks kd))
          (Adm z v N2 (angularDeg ky kv m) (fun _ => 1) (angularOm ky kv))
          (volume.restrict (Set.Ioo z v)) (nodeOn a b y1)) := by
  obtain ⟨_, p, e, _, _, _, _, colsT, plainT, _⟩ :=
    radial_weights_on_cell.contract M a0 ab b1 gauss1 kt ks kd L0p rcp n1 n32 false colT Et callT
  obtain ⟨_, q, f, _, _, _, _, colsX, plainX, _⟩ :=
    angular_weights_on_cell.contract M z0 zv v1 gauss2 ky kv m1 m32 false colX Ex callX
  obtain ⟨Et0, _, _, ruleT⟩ := plainT rfl
  obtain ⟨Ex0, _, _, ruleX⟩ := plainX rfl
  have noUF : Et.val * Ex.val = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ Et.val * Ex.val := by
    left; rw [Et0]; exact zero_mul _
  obtain ⟨_, enc, _, _⟩ := CellGrid.weights.contract M colT Et colX Ex noUF w E out
  have : SFinite (cellMeasure a b (radialVol L0)) := by
    unfold cellMeasure; infer_instance
  refine ⟨exactWeight a b y1 c1 (radialVol L0) (radialOm L0 rc kt ks kd) p e,
    exactWeight z v y2 c2 (fun _ => 1) (angularOm ky kv) q f, fun i j => ?_, upperRule_prod ruleT ruleX⟩
  exact enc i j _ _ (encloses_of_column M (colsT i) (testT i)) (encloses_of_column M (colsX j) (testX j))

end SignedCellRule

#print axioms SignedCellRule.cell_signed
#print axioms SignedCellRule.cell_upper
