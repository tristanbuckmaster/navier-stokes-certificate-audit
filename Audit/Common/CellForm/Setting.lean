import Audit.Common.CellForm.Constants
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The setting of `Common/CellForm.md` and `Common/ExteriorForm.md`, and the exact form `J_K`

The definitions of the two pages stand in `Setting.lean`, `Data.lean` and `Formula.lean`, the statements of the theorems in
`Statements.lean`. No theorem of the pages is proved in this file.

**Positions and angles.** `x = (r, z)` is in `Pos`, `θ = (θ₁, θ₂)` in `Ang`, the torus with total measure 1. `θ₁` runs
once while the angle about the axis runs over `2π/m` (the `m`-fold symmetry), `θ₂` is the time within one period. The
mean over both angles is `∫ … ∂angVol`.

**A field** (`Fld`) is a function on `Pos × Ang`, not a family of labels. The labels come from it by `hat`, the Fourier
coefficient; every sum over labels is over all of `ℤ × ℤ`. The field is given by the five functions `v`, `s`, `sr`, `st`,
`sz`: the field in components along `r, θ, z`, its gradient `s` (columns `∂_r v`, `(∂_θ v + Jv)/r`, `∂_z v`), and the
three directions of `∇s` (`∂_r s`, `(∂_θ s + Js + sJᵀ)/r`, `∂_z s`). **Nothing else is asked of the five functions than
`Fld.Good`**: measurable, square-integrable, and the two relations of `∂_θ` for each label. Divergence 0, that `s` is the
derivative of `v` inside a cell, the values on the axis, that `∇p` is a gradient and that `S`, `G`, `W`, `O` come from one
velocity are not asked: no step of the two pages uses them, except inside (H1), which is a hypothesis about the given
field. So the theorems are true for more tuples than the pages need. To use them, put in the five functions of `U`.

**`J_K`** (`JK`) takes the common data (`Globals`), the data of the cell (`CellSpec`), the field and the true profile.
It contains no model, none of the numbers and matrices of the formula `𝓔_l`, and no projection.
-/

namespace Common.CellForm

open MeasureTheory Set Matrix UnitAddTorus
open scoped ComplexConjugate InnerProductSpace ENNReal

noncomputable section

/-! ## Positions, angles, labels -/

/-- A position `x = (r, z)`: the distance to the axis and the height. -/
abbrev Pos : Type := ℝ × ℝ

/-- Both angles `θ = (θ₁, θ₂)`, each with period 1. -/
abbrev Ang : Type := UnitAddTorus (Fin 2)

/-- The Haar measure of total mass 1 on both angles: `∫ … ∂angVol` is the mean over both angles. -/
def angVol : Measure Ang := Measure.pi fun _ => AddCircle.haarAddCircle

instance : IsProbabilityMeasure angVol := by unfold angVol; infer_instance

/-- A label `ι = (n, l)`. -/
abbrev Label : Type := ℤ × ℤ

/-- `k = n·m`. -/
def kOf (m : ℕ) (ι : Label) : ℤ := ι.1 * (m : ℤ)

/-- The label as a multi-index of the torus. -/
def mode (ι : Label) : Fin 2 → ℤ := ![ι.1, ι.2]

/-- `e_ι(θ)`. -/
def wave (ι : Label) (θ : Ang) : ℂ := mFourier (mode ι) θ

/-- `hat F ι x`: the Fourier coefficient of `F(x, ·)` with label `ι`, the page's part with label `ι`. -/
def hat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (F : Pos × Ang → E) (ι : Label) (x : Pos) : E :=
  mFourierCoeff (fun θ => F (x, θ)) (mode ι)

lemma hat_eq_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (F : Pos × Ang → E) (ι : Label)
    (x : Pos) : hat F ι x = ∫ θ, mFourier (-mode ι) θ • F (x, θ) ∂angVol := rfl

/-- The function with the finitely many parts `A j`, `j ∈ s`. -/
def trig {E : Type*} [AddCommGroup E] [Module ℂ E] (s : Finset Label) (A : Label → Pos → E) (p : Pos × Ang) : E :=
  ∑ j ∈ s, wave j p.2 • A j p.1

/-! ## Vectors -/

/-- The column `j` of a family: the direction `j` (0, 1, 2 for `r, θ, z`). -/
def column (s : Fam) (j : Fin 3) : Vec := WithLp.toLp 2 fun i => s (i, j)

/-- The family with the column `θ` equal to `z` and the other two equal to 0. -/
def colTheta (z : Vec) : Fam := WithLp.toLp 2 fun p => if p.2 = 1 then z p.1 else 0

/-- `a × b`, without conjugation. -/
def vcross (a b : Vec) : Vec := WithLp.toLp 2 (crossProduct a.ofLp b.ofLp)

/-- A real vector read as a complex one. -/
def toVec (w : Fin 3 → ℝ) : Vec := WithLp.toLp 2 fun i => (w i : ℂ)

/-! ## Measures and the cell -/

/-- `r dr dz` on `A`: `∫ f ∂muA A` is the page's `∫_A f`. -/
def muA (A : Set Pos) : Measure Pos := (volume.restrict A).withDensity fun x => ENNReal.ofReal x.1

/-- `r dr dz` on `A` times the mean over both angles. -/
def muT (A : Set Pos) : Measure (Pos × Ang) := (muA A).prod angVol

/-- A cell `K = [r₁, r₂] × [z₁, z₂]`. -/
structure Rect where
  r₁ : ℝ
  r₂ : ℝ
  z₁ : ℝ
  z₂ : ℝ

/-- The closed rectangle. -/
def Rect.set (K : Rect) : Set Pos := Icc K.r₁ K.r₂ ×ˢ Icc K.z₁ K.z₂

/-- `r̂ = r`, but `r̂ = 1` on an axis cell (`r₁ = 0`). -/
def Rect.rhat (K : Rect) (r : ℝ) : ℝ := if K.r₁ = 0 then 1 else r

/-- `r_low`. -/
def Rect.rlow (K : Rect) : ℝ := if K.r₁ = 0 then 1 else K.r₁

/-- `r_up`. -/
def Rect.rup (K : Rect) : ℝ := if K.r₁ = 0 then 1 else K.r₂

/-- `r dr dz` on the cell: `∫_K`. -/
def Rect.mu (K : Rect) : Measure Pos := muA K.set

/-- `(r/r̂) dr dz` on the cell: the measure of `(·,·)`, `‖·‖` and of the projections. -/
def Rect.nu (K : Rect) : Measure Pos := if K.r₁ = 0 then muA K.set else volume.restrict K.set

/-! ## The field -/

/-- The five functions of a field: `v`, `s = ∇U`, and `∂_r s`, `(∂_θ s + Js + sJᵀ)/r`, `∂_z s`. -/
structure Fld where
  v : Pos × Ang → Vec
  s : Pos × Ang → Fam
  sr : Pos × Ang → Fam
  st : Pos × Ang → Fam
  sz : Pos × Ang → Fam

/-- What is asked of a field on a region `A`. -/
structure Fld.Good (m : ℕ) (A : Set Pos) (U : Fld) : Prop where
  v2 : MemLp U.v 2 (muT A)
  s2 : MemLp U.s 2 (muT A)
  sr2 : MemLp U.sr 2 (muT A)
  st2 : MemLp U.st 2 (muT A)
  sz2 : MemLp U.sz 2 (muT A)
  /-- The column `θ` of `s` is `N_k v / r`. -/
  dtheta_v : ∀ ι : Label, ∀ᵐ x ∂muA A, x.1 • column (hat U.s ι x) 1 = Nvec (kOf m ι) (hat U.v ι x)
  /-- The direction `θ` of `∇s` is `N_k s / r`. -/
  dtheta_s : ∀ ι : Label, ∀ᵐ x ∂muA A, x.1 • hat U.st ι x = Nfam (kOf m ι) (hat U.s ι x)

/-- A pair `(s, v)`; the page's triple `(ω, s, v)` with `ω = Cs`. -/
structure Pair (α : Type*) where
  s : α → Fam
  v : α → Vec

instance {α : Type*} : Add (Pair α) := ⟨fun F H => ⟨F.s + H.s, F.v + H.v⟩⟩

instance {α : Type*} : Sub (Pair α) := ⟨fun F H => ⟨F.s - H.s, F.v - H.v⟩⟩

/-- `(s, v)` of a field. -/
def Fld.pair (U : Fld) : Pair (Pos × Ang) := ⟨U.s, U.v⟩

/-- The part with label `ι`. -/
def Pair.hat (F : Pair (Pos × Ang)) (ι : Label) : Pair Pos := ⟨Common.CellForm.hat F.s ι, Common.CellForm.hat F.v ι⟩

/-- Both functions are square-integrable on `A × Ang`. -/
def Pair.Sq (F : Pair (Pos × Ang)) (A : Set Pos) : Prop := MemLp F.s 2 (muT A) ∧ MemLp F.v 2 (muT A)

/-- The function on `Pos × Ang` with the finitely many labels `j ∈ s`. -/
def trigPair (s : Finset Label) (F : Label → Pair Pos) : Pair (Pos × Ang) :=
  ⟨trig s fun j => (F j).s, trig s fun j => (F j).v⟩

/-! ## The five weights and the own terms -/

/-- The five functions `h°`, `e°`, `a_ω°`, `a_s°`, `a_v°` of the position, for each label. -/
structure Weights where
  h0 : Label → Pos → ℝ
  e0 : Label → Pos → ℝ
  aω0 : Label → Pos → ℝ
  as0 : Label → Pos → ℝ
  av0 : Label → Pos → ℝ

/-- The last sentence of (H2): measurable on `A`, with one bound for all labels. -/
def Weights.Bounded (w : Weights) (A : Set Pos) : Prop :=
  ∃ B : ℝ, ∀ ι : Label,
    (AEStronglyMeasurable (w.h0 ι) (muA A) ∧ AEStronglyMeasurable (w.e0 ι) (muA A) ∧
      AEStronglyMeasurable (w.aω0 ι) (muA A) ∧ AEStronglyMeasurable (w.as0 ι) (muA A) ∧
      AEStronglyMeasurable (w.av0 ι) (muA A)) ∧
    ∀ᵐ x ∂muA A, |w.h0 ι x| ≤ B ∧ |w.e0 ι x| ≤ B ∧ |w.aω0 ι x| ≤ B ∧ |w.as0 ι x| ≤ B ∧ |w.av0 ι x| ≤ B

/-- `|∇s_ι|²`. -/
def gradSq (U : Fld) (ι : Label) (x : Pos) : ℝ := ‖hat U.sr ι x‖ ^ 2 + ‖hat U.st ι x‖ ^ 2 + ‖hat U.sz ι x‖ ^ 2

/-- `|∇ω_ι|²`. -/
def gradCurlSq (U : Fld) (ι : Label) (x : Pos) : ℝ :=
  ‖curl (hat U.sr ι x)‖ ^ 2 + ‖curl (hat U.st ι x)‖ ^ 2 + ‖curl (hat U.sz ι x)‖ ^ 2

/-- The integrand of `own_ι`. -/
def ownDens (w : Weights) (U : Fld) (ι : Label) (x : Pos) : ℝ :=
  w.h0 ι x * gradSq U ι x + w.e0 ι x * gradCurlSq U ι x + w.aω0 ι x * ‖curl (hat U.s ι x)‖ ^ 2
    + w.as0 ι x * ‖hat U.s ι x‖ ^ 2 + w.av0 ι x * ‖hat U.v ι x‖ ^ 2

/-- `κ° = √(7/2)`. -/
def κo : ℝ := √(7 / 2)

/-- The integrand of `o_ι`: on a cell with the charges `c₀, c₁, c₂` and a constant `ℓ`, on the outside with the
charges 0 and `ℓ` a function. `lam`, `g0`, `g1` are `λ°`, `g₀°`, `g₁°`. -/
def offDens (w : Weights) (lam g0 g1 ℓ : Pos → ℝ) (c₀ c₁ c₂ : ℝ) (U : Fld) (ι : Label) (x : Pos) : ℝ :=
  w.h0 ι x * gradSq U ι x + w.e0 ι x * gradCurlSq U ι x + (w.aω0 ι x - lam x - c₀) * ‖curl (hat U.s ι x)‖ ^ 2
    + (w.as0 ι x - κo * g1 x * ℓ x / 2 - c₁) * ‖hat U.s ι x‖ ^ 2
    + (w.av0 ι x - κo * g1 x / ℓ x / 2 - c₂) * ‖hat U.v ι x‖ ^ 2
    - κo * g0 x * ‖hat U.s ι x‖ * ‖hat U.v ι x‖

/-! ## The true profile and the model -/

/-- The true profile: `S`, `G = ∇O`, `W`, `O`, real, on `Pos × Ang`. -/
structure Profile where
  S : Pos × Ang → Matrix (Fin 3) (Fin 3) ℝ
  G : Pos × Ang → Matrix (Fin 3) (Fin 3) ℝ
  W : Pos × Ang → Fin 3 → ℝ
  O : Pos × Ang → Fin 3 → ℝ

def Profile.cS (P : Profile) (p : Pos × Ang) : Mat := ofRealMat (P.S p)
def Profile.cG (P : Profile) (p : Pos × Ang) : Mat := ofRealMat (P.G p)
def Profile.cW (P : Profile) (p : Pos × Ang) : Vec := toVec (P.W p)
def Profile.cO (P : Profile) (p : Pos × Ang) : Vec := toVec (P.O p)

/-- `G_(0,0)`, the mean of `G` over both angles. -/
def Profile.G00 (P : Profile) (x : Pos) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => ∫ θ, P.G (x, θ) i j ∂angVol

/-- The true profile is measurable on `A × Ang`. -/
def Profile.Meas (P : Profile) (A : Set Pos) : Prop :=
  AEStronglyMeasurable P.S (muT A) ∧ AEStronglyMeasurable P.G (muT A) ∧
    AEStronglyMeasurable P.W (muT A) ∧ AEStronglyMeasurable P.O (muT A)

/-- The true profile is bounded on `A × Ang`. -/
def Profile.Bounded (P : Profile) (A : Set Pos) : Prop :=
  ∃ B : ℝ, ∀ᵐ p ∂muT A, (∀ i j, |P.S p i j| ≤ B ∧ |P.G p i j| ≤ B) ∧ ∀ i, |P.W p i| ≤ B ∧ |P.O p i| ≤ B

/-- The model: finitely many harmonics `a`, with the parts `S_a`, `G_a`, `W_a`, `O_a`. -/
structure Model where
  harm : Finset Label
  S : Label → Pos → Mat
  G : Label → Pos → Mat
  W : Label → Pos → Vec
  O : Label → Pos → Vec

/-- What the pages say about the model on the cell `A`. The entries need not be polynomials. -/
structure Model.Good (Mo : Model) (A : Set Pos) : Prop where
  neg_mem : ∀ a ∈ Mo.harm, -a ∈ Mo.harm
  cont : ∀ a, ContinuousOn (Mo.S a) A ∧ ContinuousOn (Mo.G a) A ∧ ContinuousOn (Mo.W a) A ∧ ContinuousOn (Mo.O a) A
  symm : ∀ a, ∀ x ∈ A, (Mo.S a x).IsSymm
  /-- the parts for `−a` are the conjugates -/
  conj_neg : ∀ a, ∀ x ∈ A, Mo.S (-a) x = (Mo.S a x).map (starRingEnd ℂ) ∧
    Mo.G (-a) x = (Mo.G a x).map (starRingEnd ℂ) ∧ Mo.W (-a) x = vconj (Mo.W a x) ∧ Mo.O (-a) x = vconj (Mo.O a x)
  /-- the parts of a label that is no harmonic are 0 -/
  zero : ∀ a ∉ Mo.harm, ∀ x, Mo.S a x = 0 ∧ Mo.G a x = 0 ∧ Mo.W a x = 0 ∧ Mo.O a x = 0

/-- The model `S` on `Pos × Ang`. -/
def Model.Sm (Mo : Model) (p : Pos × Ang) : Mat := ∑ a ∈ Mo.harm, wave a p.2 • Mo.S a p.1
def Model.Gm (Mo : Model) (p : Pos × Ang) : Mat := ∑ a ∈ Mo.harm, wave a p.2 • Mo.G a p.1
def Model.Wm (Mo : Model) (p : Pos × Ang) : Vec := ∑ a ∈ Mo.harm, wave a p.2 • Mo.W a p.1
def Model.Om (Mo : Model) (p : Pos × Ang) : Vec := ∑ a ∈ Mo.harm, wave a p.2 • Mo.O a p.1

/-- `δS`, true minus model. -/
def dS (P : Profile) (Mo : Model) (p : Pos × Ang) : Mat := P.cS p - Mo.Sm p
def dG (P : Profile) (Mo : Model) (p : Pos × Ang) : Mat := P.cG p - Mo.Gm p
def dW (P : Profile) (Mo : Model) (p : Pos × Ang) : Vec := P.cW p - Mo.Wm p
def dO (P : Profile) (Mo : Model) (p : Pos × Ang) : Vec := P.cO p - Mo.Om p

/-! ## The potential form -/

/-- `−ω̄^A·Sω^B + ½ s̄^A·𝓛_G v^B + ½ v̄^A·𝓛_Gᵀ s^B` at one point. -/
def potDens (S G : Mat) (sA : Fam) (vA : Vec) (sB : Fam) (vB : Vec) : ℂ :=
  -⟪curl sA, Matrix.toEuclideanLin S (curl sB)⟫_ℂ + (1 / 2 : ℂ) * ⟪sA, Lpot G vB⟫_ℂ
    + (1 / 2 : ℂ) * ⟪vA, LpotT G sB⟫_ℂ

/-- The integral of `Re potDens` over `A × Ang`, for the matrix fields `S`, `G`. -/
def Pform (S G : Pos × Ang → Mat) (A : Set Pos) (F H : Pair (Pos × Ang)) : ℝ :=
  ∫ p, (potDens (S p) (G p) (F.s p) (F.v p) (H.s p) (H.v p)).re ∂muT A

/-- The integrand of `Pform` is integrable. -/
def PInt (S G : Pos × Ang → Mat) (A : Set Pos) (F H : Pair (Pos × Ang)) : Prop :=
  Integrable (fun p => potDens (S p) (G p) (F.s p) (F.v p) (H.s p) (H.v p)) (muT A)

/-- `𝒫_tr`, with the true `S` and `G`. -/
abbrev Ptr (P : Profile) : Set Pos → Pair (Pos × Ang) → Pair (Pos × Ang) → ℝ := Pform P.cS P.cG
/-- `𝒫`, with the model. -/
abbrev Pm (Mo : Model) : Set Pos → Pair (Pos × Ang) → Pair (Pos × Ang) → ℝ := Pform Mo.Sm Mo.Gm
/-- `δ𝒫`. -/
abbrev Pd (P : Profile) (Mo : Model) : Set Pos → Pair (Pos × Ang) → Pair (Pos × Ang) → ℝ := Pform (dS P Mo) (dG P Mo)

/-! ## The exact form of a cell -/

/-- What is common to all cells: `m`, the last block `lmax` (the page's "top"), the five functions, `Ω₁`, the holds
`κ_c, ζ_c, b_c, g_c, Ξ_c` (`c = 0, …, nh − 1`). -/
structure Globals where
  m : ℕ
  lmax : ℕ
  w : Weights
  Om : ℝ
  nh : ℕ
  κ : Fin nh → ℝ
  ζ : Fin nh → ℝ
  b : Fin nh → Pos × Ang → Vec
  g : Fin nh → Pos × Ang → Fam
  Ξ : Fin nh → Label → Pos → Fam

/-- What belongs to one cell: `K`, `J`, the `nt ι` test fields `ψ_{ι,c}`, `τ_ι`, and `∇p_ι`. -/
structure CellSpec where
  K : Rect
  J : ℕ
  nt : Label → ℕ
  ψ : (ι : Label) → Fin (nt ι) → Pos → Vec
  τ : Label → ℝ
  gradp : Label → Pos → Vec

/-- The resolved labels: `|n| ≤ J` and `|l| ≤ lmax`. -/
def res (G : Globals) (C : CellSpec) : Finset Label :=
  Finset.Icc (-(C.J : ℤ)) C.J ×ˢ Finset.Icc (-(G.lmax : ℤ)) G.lmax

/-- The true frequency `ω_ι^tr = Ω₁(2l − n)`. -/
def trueFreq (G : Globals) (ι : Label) : ℝ := G.Om * (2 * (ι.2 : ℝ) - ι.1)

/-- `−Δv_ι + ½v_ι + ½(r∂_r + z∂_z)v_ι + i·freq·v_ι + ∇p_ι`. -/
def linPart (U : Fld) (gp : Pos → Vec) (freq : ℝ) (ι : Label) (x : Pos) : Vec :=
  -(column (hat U.sr ι x) 0 + column (hat U.st ι x) 1 + column (hat U.sz ι x) 2) + (1 / 2 : ℂ) • hat U.v ι x
    + (1 / 2 : ℂ) • ((x.1 : ℂ) • column (hat U.s ι x) 0 + (x.2 : ℂ) • column (hat U.s ι x) 2)
    + (Complex.I * freq) • hat U.v ι x + gp x

/-- `ω × W + O × v`, with the true `W` and `O`. -/
def transport (U : Fld) (P : Profile) (p : Pos × Ang) : Vec :=
  vcross (curl (U.s p)) (P.cW p) + vcross (P.cO p) (U.v p)

/-- The bracket of the row `f_{ι,c}`. -/
def rowDens (G : Globals) (C : CellSpec) (U : Fld) (P : Profile) (ι : Label) (x : Pos) : Vec :=
  linPart U (C.gradp ι) (trueFreq G ι) ι x + hat (transport U P) ι x + ∑ c, (G.κ c : ℂ) • hat (G.b c) ι x

/-- The rows `f_{ι,c} = ∫_K ψ̄_c·(…)`. -/
def rowVec (G : Globals) (C : CellSpec) (U : Fld) (P : Profile) (ι : Label) : Fin (C.nt ι) → ℂ :=
  fun c => ∫ x, ⟪C.ψ ι c x, rowDens G C U P ι x⟫_ℂ ∂C.K.mu

/-- `Γ_ι`, the Gram matrix of the test fields for `∫_K`. -/
def gram (C : CellSpec) (ι : Label) : Matrix (Fin (C.nt ι)) (Fin (C.nt ι)) ℂ :=
  Matrix.of fun c c' => ∫ x, ⟪C.ψ ι c x, C.ψ ι c' x⟫_ℂ ∂C.K.mu

/-- `v* M v` (its real part). -/
def qf {n : Type*} [Fintype n] (M : Matrix n n ℂ) (v : n → ℂ) : ℝ := (star v ⬝ᵥ M *ᵥ v).re

/-- `Σ_{ι resolved} τ_ι f_ι* Γ_ι⁻¹ f_ι`. -/
def Rows (G : Globals) (C : CellSpec) (U : Fld) (P : Profile) : ℝ :=
  ∑ ι ∈ res G C, C.τ ι * qf (gram C ι)⁻¹ (rowVec G C U P ι)

/-- `Re s̄_ι·Σ_c(κ_c g_{c,ι} + 2ζ_c Ξ_{c,ι})`. -/
def holdDens (G : Globals) (U : Fld) (ι : Label) (x : Pos) : ℝ :=
  (⟪hat U.s ι x, ∑ c, ((G.κ c : ℂ) • hat (G.g c) ι x + (2 * (G.ζ c : ℂ)) • G.Ξ c ι x)⟫_ℂ).re

/-- The holds, over all labels. -/
def Holds (G : Globals) (A : Set Pos) (U : Fld) : ℝ := ∑' ι : Label, ∫ x, holdDens G U ι x ∂muA A

/-- `𝓠_A(U)`: the own terms of all labels and `𝒫_tr(U, U)`. -/
def Qform (G : Globals) (A : Set Pos) (U : Fld) (P : Profile) : ℝ :=
  (∑' ι : Label, ∫ x, ownDens G.w U ι x ∂muA A) + Ptr P A U.pair U.pair

/-- **`J_K`**, the exact form of the cell (section 2 of the page). -/
def JK (G : Globals) (C : CellSpec) (U : Fld) (P : Profile) : ℝ :=
  Qform G C.K.set U P + Rows G C U P + Holds G C.K.set U

/-- The sum and the integrals of `Qform` exist (without this Lean would read them as 0). -/
structure QFinite (G : Globals) (A : Set Pos) (U : Fld) (P : Profile) : Prop where
  own_int : ∀ ι, Integrable (ownDens G.w U ι) (muA A)
  own_sum : Summable fun ι : Label => ∫ x, ownDens G.w U ι x ∂muA A
  pot_int : PInt P.cS P.cG A U.pair U.pair

/-- The sum and the integrals of `Holds` exist. -/
structure HoldFinite (G : Globals) (A : Set Pos) (U : Fld) : Prop where
  int : ∀ ι, Integrable (holdDens G U ι) (muA A)
  sum : Summable fun ι : Label => ∫ x, holdDens G U ι x ∂muA A

/-- The integrals of the rows exist. -/
def RowFinite (G : Globals) (C : CellSpec) (U : Fld) (P : Profile) : Prop :=
  ∀ ι ∈ res G C, ∀ c, Integrable (fun x => ⟪C.ψ ι c x, rowDens G C U P ι x⟫_ℂ) C.K.mu

end

end Common.CellForm
