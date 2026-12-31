import Audit.Common.CellForm.Data
import Audit.Common.ExteriorForm.Square

/-!
# The setting of `Common/ExteriorForm.md`: the whole form `𝓕`, `𝓠_Ω`, and the hypotheses (E1) to (E9)

The definitions for the outside; the statements of the theorems are in `Statements.lean`. No theorem is proved in this file.

`J_K` is `Common.CellForm.JK`, the same definition as in `CellForm.md`, with the common data (`Globals`) and the data
of the cell (`CellSpec`). The field `U`, the five functions, `S`, `G`, `W`, `O`, the holds, `Ω₁` and `lmax` are common
to all cells; `K`, `J`, `ψ`, `τ`, `∇p` belong to one cell. `Ω` is `outside H₀` of `Square.lean`.

(E9) has nothing to state: `𝓕` has the constant `c` of the hypotheses. That the tests made with a tested `c` hold for
the true one is on the pages of (E6) and (E7).
-/

namespace Common.ExteriorForm

open MeasureTheory Set Matrix
open Common.CellForm
open scoped ComplexConjugate InnerProductSpace

noncomputable section

/-- `𝔻 = {r > 0, z > 0}`. -/
def quadrant : Set Pos := {x | 0 < x.1 ∧ 0 < x.2}

/-- `R = √(r² + z²)`. -/
def bigR (x : Pos) : ℝ := √(x.1 ^ 2 + x.2 ^ 2)

/-- **The whole form `𝓕`**: `𝓠_𝔻(U)`, the rows of all cells, and the holds on `𝔻`. -/
def bigF (G : Globals) {nc : ℕ} (cell : Fin nc → CellSpec) (U : Fld) (P : Profile) : ℝ :=
  Qform G quadrant U P + (∑ i, Rows G (cell i) U P) + Holds G quadrant U

/-- The bounds on `Ω`: `λ°`, `g₀°`, `g₁°`, and `ℓ` (the page's `c_ex/ŝ` is one), the same for all labels. -/
structure Outer where
  lamP : Pos → ℝ
  g0P : Pos → ℝ
  g1P : Pos → ℝ
  ℓ : Pos → ℝ

/-- The integrand of `o_ι^Ω`: `offDens` with all charges 0. -/
def outDens (G : Globals) (D : Outer) (U : Fld) (ι : Label) (x : Pos) : ℝ :=
  offDens G.w D.lamP D.g0P D.g1P D.ℓ 0 0 0 U ι x

/-- `o_ι^Ω`. -/
def oOut (G : Globals) (H₀ : ℝ) (D : Outer) (U : Fld) (ι : Label) : ℝ :=
  ∫ x, outDens G D U ι x ∂muA (outside H₀)

/-! ## The hypotheses -/

/-- (E1): finitely many closed boxes in `r, z ≥ 0` that cover `[0, H₀]²` and overlap in area 0. -/
structure E1 (H₀ : ℝ) {nc : ℕ} (cell : Fin nc → CellSpec) : Prop where
  H₀_pos : 0 < H₀
  box : ∀ i, 0 ≤ (cell i).K.r₁ ∧ (cell i).K.r₁ ≤ (cell i).K.r₂ ∧
    0 ≤ (cell i).K.z₁ ∧ (cell i).K.z₁ ≤ (cell i).K.z₂
  cover : (⋃ i, (cell i).K.set) = Icc 0 H₀ ×ˢ Icc 0 H₀
  disjoint : ∀ i j, i ≠ j → volume ((cell i).K.set ∩ (cell j).K.set) = 0

/-- (E2), `∇p`: square-integrable on each cell. (The rest of (E2) is `Fld.Good`, `Fld.Real`, `Lines`.) -/
def E2gradp (G : Globals) {nc : ℕ} (cell : Fin nc → CellSpec) : Prop :=
  ∀ i, ∀ ι ∈ res G (cell i), MemLp ((cell i).gradp ι) 2 (cell i).K.mu

/-- All components are real. -/
def _root_.Common.CellForm.isRealVec (a : Vec) : Prop := ∀ i, (a i).im = 0
def _root_.Common.CellForm.isRealFam (a : Fam) : Prop := ∀ i, (a i).im = 0

/-- The field is real on `A`. -/
def IsRealField (A : Set Pos) (U : Fld) : Prop :=
  ∀ᵐ p ∂muT A, isRealVec (U.v p) ∧ isRealFam (U.s p) ∧ isRealFam (U.sr p) ∧ isRealFam (U.st p) ∧
    isRealFam (U.sz p)

/-- For each label `(0, l)` and each component `j`, some function equal to `v_j` almost everywhere on `Ω` is
regular on almost every line, with the derivatives `s_{j0}`, `s_{j2}`; for `j = 2` it vanishes on `z = 0`. -/
def Lines (H₀ : ℝ) (U : Fld) : Prop :=
  ∀ l : ℤ, ∀ j : Fin 3, ∃ f : ℝ → ℝ → ℂ,
    (∀ᵐ x ∂muA (outside H₀), f x.1 x.2 = hat U.v (0, l) x j) ∧
    LineRegular H₀ f (fun r z => hat U.s (0, l) (r, z) (j, 0)) (fun r z => hat U.s (0, l) (r, z) (j, 2)) ∧
    (j = 2 → ZeroOnPlane H₀ f (fun r z => hat U.s (0, l) (r, z) (j, 2)))

/-- (E3): the five functions. -/
structure E3 (G : Globals) (H₀ : ℝ) {nc : ℕ} (cell : Fin nc → CellSpec) : Prop where
  meas : ∀ ι, AEStronglyMeasurable (G.w.h0 ι) (muA quadrant) ∧ AEStronglyMeasurable (G.w.e0 ι) (muA quadrant) ∧
    AEStronglyMeasurable (G.w.aω0 ι) (muA quadrant) ∧ AEStronglyMeasurable (G.w.as0 ι) (muA quadrant) ∧
    AEStronglyMeasurable (G.w.av0 ι) (muA quadrant)
  /-- on `Ω`: `h°, e°, a_ω°, a_s°` and `R² a_v°` are bounded, with one bound for all labels -/
  outer : ∃ B : ℝ, ∀ ι, ∀ᵐ x ∂muA (outside H₀), |G.w.h0 ι x| ≤ B ∧ |G.w.e0 ι x| ≤ B ∧ |G.w.aω0 ι x| ≤ B ∧
    |G.w.as0 ι x| ≤ B ∧ bigR x ^ 2 * |G.w.av0 ι x| ≤ B
  inner : ∀ i, G.w.Bounded (cell i).K.set
  /-- the values for `ι` and `−ι` are equal -/
  neg : ∀ ι, ∀ᵐ x ∂muA quadrant, G.w.h0 (-ι) x = G.w.h0 ι x ∧ G.w.e0 (-ι) x = G.w.e0 ι x ∧
    G.w.aω0 (-ι) x = G.w.aω0 ι x ∧ G.w.as0 (-ι) x = G.w.as0 ι x ∧ G.w.av0 (-ι) x = G.w.av0 ι x

/-- (E4): `g_c = 0` and `Ξ_c = 0` on `Ω`. On each cell `Ξ_c` is square-integrable and has only labels that are
resolved on this cell: `Ξ_c` is a stored polynomial of the cell ((H5) of `CellForm.md`). -/
structure E4 (G : Globals) (H₀ : ℝ) {nc : ℕ} (cell : Fin nc → CellSpec) : Prop where
  g_out : ∀ c, ∀ᵐ p ∂muT (outside H₀), G.g c p = 0
  Ξ_out : ∀ c ι, ∀ᵐ x ∂muA (outside H₀), G.Ξ c ι x = 0
  Ξ_cell : ∀ i, XiOk G (cell i)

/-- (E5): the true profile and its bounds. -/
structure E5 (H₀ : ℝ) {nc : ℕ} (cell : Fin nc → CellSpec) (P : Profile) (D : Outer) : Prop where
  meas : P.Meas quadrant
  symm : ∀ᵐ p ∂muT quadrant, (P.S p).IsSymm ∧ (P.G p).trace = 0
  inner : ∀ i, P.Bounded (cell i).K.set
  D_meas : AEStronglyMeasurable D.lamP (muA (outside H₀)) ∧ AEStronglyMeasurable D.g0P (muA (outside H₀)) ∧
    AEStronglyMeasurable D.g1P (muA (outside H₀)) ∧ AEStronglyMeasurable D.ℓ (muA (outside H₀))
  D_sign : ∀ᵐ x ∂muA (outside H₀), 0 ≤ D.g0P x ∧ 0 ≤ D.g1P x ∧ 0 < D.ℓ x
  pointwise : ∀ᵐ p ∂muT (outside H₀),
    (∀ a : Fin 3 → ℝ, a ⬝ᵥ (P.S p *ᵥ a) ≤ D.lamP p.1 * (a ⬝ᵥ a)) ∧
      opNorm (ofRealMat (P.G p - P.G00 p.1)) ≤ D.g1P p.1
  mean : ∀ᵐ x ∂muA (outside H₀), opNorm (ofRealMat (P.G00 x)) ≤ D.g0P x
  /-- `S`, `λ°`, `R g₀°`, `R g₁°`, `g₁° ℓ`, `R² g₁°/ℓ` are bounded on `Ω` -/
  bounded : ∃ B : ℝ, (∀ᵐ p ∂muT (outside H₀), opNorm (ofRealMat (P.S p)) ≤ B) ∧
    ∀ᵐ x ∂muA (outside H₀), |D.lamP x| ≤ B ∧ bigR x * D.g0P x ≤ B ∧ bigR x * D.g1P x ≤ B ∧
      D.g1P x * D.ℓ x ≤ B ∧ bigR x ^ 2 * D.g1P x / D.ℓ x ≤ B

/-- For (a): `b_c` and `g_c` are square-integrable on each cell. -/
def HoldSq (G : Globals) {nc : ℕ} (cell : Fin nc → CellSpec) : Prop :=
  ∀ i c, MemLp (G.b c) 2 (muT (cell i).K.set) ∧ MemLp (G.g c) 2 (muT (cell i).K.set)

/-- `p₁ = (k′ − 1)₊/r` and `p₂ = (k′ − 2)₊/r`, `k′ = m|n|`. -/
def p1 (G : Globals) (ι : Label) (x : Pos) : ℝ := max (|(kOf G.m ι : ℝ)| - 1) 0 / x.1
def p2 (G : Globals) (ι : Label) (x : Pos) : ℝ := max (|(kOf G.m ι : ℝ)| - 2) 0 / x.1

/-- `𝒱 = a_v° − ½κ°g₁°/ℓ`. -/
def calV (G : Globals) (D : Outer) (ι : Label) (x : Pos) : ℝ := G.w.av0 ι x - κo * D.g1P x / D.ℓ x / 2

/-- `𝒜 = a_s° − ½κ°g₁°ℓ + 2 min(a_ω° − λ° + e°p₁², 0) + h°p₂²`. -/
def calA (G : Globals) (D : Outer) (ι : Label) (x : Pos) : ℝ :=
  G.w.as0 ι x - κo * D.g1P x * D.ℓ x / 2 + 2 * min (G.w.aω0 ι x - D.lamP x + G.w.e0 ι x * p1 G ι x ^ 2) 0
    + G.w.h0 ι x * p2 G ι x ^ 2

/-- (E6) for the label `ι`: the test at points. -/
def E6 (G : Globals) (H₀ : ℝ) (D : Outer) (ι : Label) : Prop :=
  ∀ᵐ x ∂muA (outside H₀), 0 ≤ G.w.h0 ι x ∧ 0 ≤ G.w.e0 ι x ∧
    ∃ σ : ℝ, 0 ≤ σ ∧ σ ≤ calA G D ι x ∧ 0 ≤ calV G D ι x + σ * p1 G ι x ^ 2 ∧
      (κo * D.g0P x) ^ 2 ≤ 4 * (calA G D ι x - σ) * (calV G D ι x + σ * p1 G ι x ^ 2)

/-- (E7) for the label `ι` (used for `n = 0`): the numbers `a, b₀, c₀`. -/
def E7 (G : Globals) (H₀ : ℝ) (D : Outer) (ι : Label) : Prop :=
  ∃ a b₀ c₀ : ℝ, 0 ≤ a ∧ 0 ≤ b₀ ∧ 0 ≤ c₀ ∧ b₀ / 2 + c₀ / √2 ≤ a ∧
    ∀ᵐ x ∂muA (outside H₀), 0 ≤ G.w.h0 ι x ∧ 0 ≤ G.w.e0 ι x ∧
      a ≤ G.w.as0 ι x - κo * D.g1P x * D.ℓ x / 2 + 2 * min (G.w.aω0 ι x - D.lamP x) 0 ∧
      -b₀ ≤ bigR x ^ 2 * calV G D ι x ∧ bigR x * κo * D.g0P x ≤ c₀

/-- (E8): no label is forgotten. -/
structure E8 (G : Globals) (H₀ : ℝ) (D : Outer) : Prop where
  six : ∀ ι : Label, ι.1 ≠ 0 ∨ (G.lmax : ℤ) < |ι.2| → E6 G H₀ D ι ∨ E6 G H₀ D (-ι)
  seven : ∀ l : ℤ, |l| ≤ (G.lmax : ℤ) → E7 G H₀ D (0, l) ∨ E7 G H₀ D (0, -l)

end

end Common.ExteriorForm
