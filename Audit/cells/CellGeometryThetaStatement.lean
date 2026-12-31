import Audit.cells.CellGeometryTheta
import Audit.cells.CellGeometryForms

/-!
# `CellGeometry._construct_theta`: the statement

Page: `cell_geometry.md`, lines 204-268. `CellGeometry._construct_theta.Contract` is the statement, with the
conclusions of the page in the shape in which `_scalar_forms`, `_energies` (`Mode`) and `_own_rows`
(`CellGeometry._own_rows.Contract`) use them.

It is cut into two independent parts. The cut is `ThetaRel`, a list of linear relations between the numbers of one
mode (`ModeNumbers`: coefficients, traces, side moments, corner values):
* `ThetaAnalysis`: the numbers of a mode satisfy `ThetaRel`, and the three matrices that are inverted are invertible
  (polynomials and integrals); `ThetaStream`: a stream function exists;
* `ThetaAlgebra`: if `ThetaRel` holds, the matrices give back the numbers (finite sums); `ThetaFree`, `ThetaBoundary`:
  the vectors `y, ξ` and `x` of a mode exist.
`ThetaIdentities` is conclusion 4, `ThetaUnused` conclusion 6 with the second sentence of conclusion 5.

As in `_energies` and `_own_rows` the fields of a mode have continuous first derivatives (the page: square-integrable
second derivatives of `v`).
-/

open NSOrbit NSOrbit.KitFloat Common arith.backends arith.kernels.balls
open Polynomial (C derivative)
open MeasureTheory
open scoped Matrix Polynomial

noncomputable section
namespace cells.cell_geometry

/-! ### The numbers of a mode -/

/-- `J_ROT`, :21. -/
def Jrot : Fin 3 → Fin 3 → ℤ := ![![0, -1, 0], ![1, 0, 0], ![0, 0, 0]]

/-- `(N_k m)_a` for three numbers. -/
def nNum (k : ℤ) (m : Fin 3 → ℂ) : Fin 3 → ℂ := ![ik k * m 0 - m 1, ik k * m 1 + m 0, ik k * m 2]

/-- The numbers of one mode. Ends: `i = 0, 1` is `r_1, r_2`; `j = 0, 1` is `z_1, z_2`. -/
structure ModeNumbers where
  /-- Coefficients of `v_a` and of `s_ab`. -/
  v : Fin 3 → ℕ → ℕ → ℂ
  s : Fin 3 → Fin 3 → ℕ → ℕ → ℂ
  /-- `∫ c_l v_a dz` for `r = r_i`. -/
  tR : Fin 2 → Fin 3 → ℕ → ℂ
  /-- `∫ L b_l v_a dr` and `∫ W_l v_a dr` for `z = z_j`. -/
  tZ : Fin 2 → Fin 3 → ℕ → ℂ
  mZ : Fin 2 → Fin 3 → ℕ → ℂ
  /-- `∫ c_l s_ab dz` for `r = r_i`, and `∫ r W_l s_ab dr` for `z = z_j`. -/
  fR : Fin 2 → Fin 3 → Fin 3 → ℕ → ℂ
  fZ : Fin 2 → Fin 3 → Fin 3 → ℕ → ℂ
  /-- `v_a` and `ψ` at the corner `(r_i, z_j)`. -/
  co : Fin 2 → Fin 2 → Fin 3 → ℂ
  psi : Fin 2 → Fin 2 → ℂ
  /-- The side moments of the pressure, sides L, R, B, T. -/
  pr : Fin 4 → ℕ → ℂ

/-- The value of a free number. -/
def ModeNumbers.free (τ : ModeNumbers) : FreeKey → ℂ
  | .vel a j l => τ.v a j l
  | .strain a j l => τ.s a 1 j l
  | .trace f a i => ![τ.tR 0 a i, τ.tR 1 a i, τ.tZ 0 a i, τ.tZ 1 a i] f
  | .sr a j l => τ.s a 0 j l
  | .sz a j l => τ.s a 2 j l
  | .sth a j l => τ.s a 1 j l

/-- The value of a number on the boundary. -/
def ModeNumbers.bdry (τ : ModeNumbers) : BdryKey → ℂ
  | .vel f a i => ![τ.tR 0 a i, τ.tR 1 a i, τ.mZ 0 a i, τ.mZ 1 a i] f
  | .grad f c i => ![τ.fR 0 c.succ 0 i, τ.fR 1 c.succ 0 i, τ.fZ 0 c.castSucc 2 i, τ.fZ 1 c.castSucc 2 i] f
  | .pres f i => τ.pr f i
  | .corner j i c => ![τ.co i j 0, τ.co i j 1, τ.co i j 2, τ.psi i j] c

/-- The place exists in the list of `skeleton_layout`. -/
def BdryKey.Valid (q : ℕ) : BdryKey → Prop
  | .vel f _ i => i < nVel q f
  | .grad _ _ i => i < q + 1
  | .pres _ i => i < q
  | .corner _ _ _ => True

/-- The numbers of `x` that conclusion 6 names: the side `r = 0` of an axis cell and its two corners; for `k = 0` the
first moments of `v_0` on the sides `r` and of `v_2` on the sides `z`; for `k ≠ 0` the values `ψ`. -/
def BdryKey.Unused (axis : Bool) (k : ℤ) : BdryKey → Prop
  | .vel f a i => (axis = true ∧ f = 0) ∨ (k = 0 ∧ i = 0 ∧ ((f.val < 2 ∧ a = 0) ∨ (2 ≤ f.val ∧ a = 2)))
  | .grad f _ _ => axis = true ∧ f = 0
  | .pres f _ => axis = true ∧ f = 0
  | .corner _ i c => (axis = true ∧ i = 0) ∨ (k ≠ 0 ∧ c = 3)

/-- The vector `x` holds the numbers of the mode on the boundary, in the order of `skeleton_layout`. Nothing is asked
of the numbers that are not used. -/
def BoundaryNumbers (q : ℕ) (axis : Bool) (k : ℤ) (τ : ModeNumbers) (x : Fin (24 * q + 42) → ℂ) : Prop :=
  ∀ e : BdryKey, e.Valid q → ¬ e.Unused axis k → xAt q x e = τ.bdry e

/-- The entries `y, ξ` of `w` are the coefficients of the mode that `freeKeys` names. -/
def FreeNumbers (Q q xq : ℕ) (axis : Bool) (k : ℤ) (τ : ModeNumbers) (w : Fin (Theta.wd Q q xq axis k) → ℂ) : Prop :=
  ∀ e ∈ freeKeys Q q axis (decide (k = 0)), (freeCol Q q xq axis (decide (k = 0)) e).elim 0 w = τ.free e

/-! ### The relations between the numbers of a mode -/

/-- The relations that the page lists under "Computes", for the numbers of one mode and the tables `d`. -/
structure ThetaRel {Q : ℕ} (d : ThetaData Q) (q : ℕ) (axis : Bool) (k : ℤ) (τ : ModeNumbers) : Prop where
  /-- `∂_r`, tested with `b_j c_l`. -/
  dr_off : axis = false → ∀ (a : Fin 3) (j l : ℕ), j ≤ Q → l < Q →
    τ.s a 0 j l = (d.bHi j : ℂ) * τ.tR 1 a l - (d.bLo j : ℂ) * τ.tR 0 a l - ∑ i : Fin Q, (ent d.D i j : ℂ) * τ.v a i l
  /-- Axis cell: `v_0 = r s_11`, `v_1 = - r s_01`, tested with `r b_j c_l`. -/
  dr_axis0 : axis = true → ∀ j l : ℕ, j ≤ Q → l ≤ Q →
    τ.s 0 0 j l = ((d.bHi j * d.r2 : ℝ) : ℂ) * τ.tR 1 0 l -
      ∑ i : Fin (Q + 1), (ent (1 + d.R * d.D) i j : ℂ) * τ.s 1 1 i l
  dr_axis1 : axis = true → ∀ j l : ℕ, j ≤ Q → l ≤ Q →
    τ.s 1 0 j l = ((d.bHi j * d.r2 : ℝ) : ℂ) * τ.tR 1 1 l +
      ∑ i : Fin (Q + 1), (ent (1 + d.R * d.D) i j : ℂ) * τ.s 0 1 i l
  /-- Axis cell, `v_2`, tested with `r^2 b_j c_l`. -/
  dr_axis2 : axis = true → ∀ j l : ℕ, j < Q → l < Q →
    ∑ m : Fin (Q + 1), (ent d.R j m : ℂ) * τ.s 2 0 m l = ((d.bHi j * d.r2 ^ 2 : ℝ) : ℂ) * τ.tR 1 2 l -
      ∑ i : Fin Q, (ent ((2 : ℝ) • 1 + d.R * d.D) i j : ℂ) * τ.v 2 i l
  /-- `∂_z`, tested with `b_j c_m`. -/
  dz : ∀ (a : Fin 3) (j m : ℕ), j < Q → m ≤ Q →
    τ.s a 2 j m = (d.cHi m : ℂ) * τ.tZ 1 a j - (d.cLo m : ℂ) * τ.tZ 0 a j - ∑ l : Fin Q, (ent d.Dz l m : ℂ) * τ.v a j l
  /-- `r s_a1 = (N_k v)_a`. -/
  polar : ∀ (a : Fin 3) (j l : ℕ), j < Q → l < Q →
    ∑ m : Fin (Q + 1), (ent d.R j m : ℂ) * τ.s a 1 m l = nNum k (fun b => τ.v b j l) a
  s21 : k = 0 → ∀ j l : ℕ, τ.s 2 1 j l = 0
  div : ∀ j l : ℕ, τ.s 0 0 j l + τ.s 1 1 j l + τ.s 2 2 j l = 0
  /-- `L b_i` from the `W_l`. -/
  trace : ∀ (j : Fin 2) (a : Fin 3) (i : Fin Q), i.val < mTheta q axis + 1 →
    τ.tZ j a i = ∑ l : Fin (q + 2), (d.toP q axis i l : ℂ) * τ.mZ j a l
  /-- The first moments for `k = 0`, from `ψ`. -/
  psiR : k = 0 → ∀ i : Fin 2, (axis = true → i = 1) →
    τ.tR i 0 0 = ((d.cHi 0 / d.rEnd i : ℝ) : ℂ) * (τ.psi i 0 - τ.psi i 1)
  psiZ : k = 0 → ∀ j : Fin 2, τ.mZ j 2 0 =
    (d.lead 0 0 : ℂ) * (τ.psi 1 j - (if axis then 0 else τ.psi 0 j)) + (d.lead 0 1 : ℂ) * τ.mZ j 2 1
  /-- The sides `r = r_i`. -/
  sideR_z : ∀ i : Fin 2, (axis = true → i = 1) → ∀ (a : Fin 3) (l : ℕ), l < q + 1 →
    τ.fR i a 2 l = (d.cHi l : ℂ) * τ.co i 1 a - (d.cLo l : ℂ) * τ.co i 0 a -
      ∑ m : Fin (q + 1), (ent d.Dz m l : ℂ) * τ.tR i a m
  sideR_t : ∀ i : Fin 2, (axis = true → i = 1) → ∀ (a : Fin 3) (l : ℕ), l < q + 1 →
    τ.fR i a 1 l = ((1 / d.rEnd i : ℝ) : ℂ) * nNum k (fun b => τ.tR i b l) a
  sideR_div : ∀ i : Fin 2, (axis = true → i = 1) → ∀ l : ℕ, l < q + 1 →
    τ.fR i 0 0 l + τ.fR i 1 1 l + τ.fR i 2 2 l = 0
  /-- The sides `z = z_j`. -/
  sideZ_r : ∀ (j : Fin 2) (a : Fin 3) (l : ℕ), l < q + 1 →
    τ.fZ j a 0 l = ((d.wHi l * d.r2 : ℝ) : ℂ) * τ.co 1 j a -
      (if axis then 0 else ((d.wLo l * d.r1 : ℝ) : ℂ) * τ.co 0 j a) -
      ∑ m : Fin (q + 2), (ent (1 + d.RW * d.DW) m l : ℂ) * τ.mZ j a m
  sideZ_t : ∀ (j : Fin 2) (a : Fin 3) (l : ℕ), l < q + 1 → τ.fZ j a 1 l = nNum k (fun b => τ.mZ j b l) a
  sideZ_div : ∀ (j : Fin 2) (l : ℕ), l < q + 1 → τ.fZ j 0 0 l + τ.fZ j 1 1 l + τ.fZ j 2 2 l = 0

/-- The exact matrices `V`, `S` give the coefficients of the mode on the vector `w`. -/
structure ThetaInterior {Q : ℕ} (d : ThetaData Q) (q xq : ℕ) (axis : Bool) (k : ℤ) (τ : ModeNumbers)
    (w : Fin (Theta.wd Q q xq axis k) → ℂ) : Prop where
  vel : ∀ (a : Fin 3) (j l : Fin Q), (thetaV d q xq axis k a *ᵥ w) (finProdFinEquiv (j, l)) = τ.v a j l
  strain : ∀ (a b : Fin 3) (j l : Fin (Q + 1)),
    (thetaS d q xq axis k a b *ᵥ w) (finProdFinEquiv (j, l)) = τ.s a b j l

/-- `face_strain` and `pres_cols` give the side moments of the mode on the vector `w`. -/
structure ThetaSides {Q : ℕ} (d : ThetaData Q) (q xq : ℕ) (axis : Bool) (k : ℤ) (τ : ModeNumbers)
    (w : Fin (Theta.wd Q q xq axis k) → ℂ) : Prop where
  sideR : ∀ i : Fin 2, (axis = true → i = 1) → ∀ (a b : Fin 3) (l : Fin (q + 1)),
    (thetaFS d q xq axis k (faceR i) a b *ᵥ w) l = τ.fR i a b l
  sideZ : ∀ (j : Fin 2) (a b : Fin 3) (l : Fin (q + 1)),
    (thetaFS d q xq axis k (faceZ j) a b *ᵥ w) l = τ.fZ j a b l
  pres : ∀ f : Fin 4, (axis = true → f ≠ 0) → ∀ l : Fin q, (thetaP Q q xq axis k f *ᵥ w) l = τ.pr f l

/-- The part `x` of a vector `(y, ξ, x)`. -/
def xPart {Q q xq : ℕ} {axis : Bool} {k : ℤ} (w : Fin (Theta.wd Q q xq axis k) → ℂ) : Fin (24 * q + 42) → ℂ :=
  fun i => w (Fin.natAdd (nY Q q xq axis (decide (k = 0)) + nXi Q q xq axis (decide (k = 0))) i)

/-! ### Part 1: finite sums -/

/-- **Part 1.** The relations are enough: the matrices give back the numbers of the mode. The sides need only `x`. -/
def ThetaAlgebra : Prop :=
  ∀ (Q q xq : ℕ) (axis : Bool) (k : ℤ), Sizes Q q → (axis = true → k = 0) →
  ∀ d : ThetaData Q, d.Good q axis → ∀ τ : ModeNumbers, ThetaRel d q axis k τ →
  ∀ w : Fin (Theta.wd Q q xq axis k) → ℂ, BoundaryNumbers q axis k τ (xPart w) →
    ThetaSides d q xq axis k τ w ∧ (FreeNumbers Q q xq axis k τ w → ThetaInterior d q xq axis k τ w)

/-- **Part 1.** The free numbers of a mode fit into one vector `(y, ξ)`. -/
def ThetaFree : Prop :=
  ∀ (Q q xq : ℕ) (axis : Bool) (k : ℤ) (τ : ModeNumbers) (x : Fin (24 * q + 42) → ℂ),
  ∃ yxi : Fin (nY Q q xq axis (decide (k = 0)) + nXi Q q xq axis (decide (k = 0))) → ℂ,
    FreeNumbers Q q xq axis k τ (Fin.append yxi x)

/-- **Part 1.** The boundary numbers of a mode fit into one vector: the places of `skeleton_layout` are different and
fill `24 q + 42` columns. -/
def ThetaBoundary : Prop :=
  ∀ (q : ℕ) (val : BdryKey → ℂ), ∃ x : Fin (24 * q + 42) → ℂ, ∀ e : BdryKey, e.Valid q → xAt q x e = val e

/-- **Conclusion 4**, for the matrices themselves; also the traces of the sides, and the side `r = 0`. -/
def ThetaIdentities : Prop :=
  ∀ (Q q xq : ℕ) (axis : Bool) (k : ℤ) (d : ThetaData Q),
    thetaS d q xq axis k 0 0 + thetaS d q xq axis k 1 1 + thetaS d q xq axis k 2 2 = 0 ∧
    (k = 0 → thetaS d q xq axis k 2 1 = 0) ∧
    (∀ f, thetaFS d q xq axis k f 0 0 + thetaFS d q xq axis k f 1 1 + thetaFS d q xq axis k f 2 2 = 0) ∧
    (axis = true → ∀ a b, thetaFS d q xq axis k 0 a b = 0)

/-- **Part 1, conclusion 6 and the second sentence of conclusion 5.** 1. The side moments and `pres_cols` do not depend
on `y, ξ`. 2. The columns of the numbers that are not used are 0 in `V`, `S`, `face_strain` (so in `Ω`). In `pres_cols`
they are not: on an axis cell `pres_cols` of the side `r = 0` picks its columns, and the callers multiply by `r_1 = 0`.
3. For `k = 0`, `r_1 > 0` the four columns of `ψ` add up to 0. -/
def ThetaUnused : Prop :=
  ∀ (Q q xq : ℕ) (axis : Bool) (k : ℤ), Sizes Q q → (axis = true → k = 0) → ∀ d : ThetaData Q, d.Good q axis →
    (∀ c : Fin (Theta.wd Q q xq axis k), c.val < nY Q q xq axis (decide (k = 0)) + nXi Q q xq axis (decide (k = 0)) →
      (∀ f a b r, thetaFS d q xq axis k f a b r c = 0) ∧ ∀ f r, thetaP Q q xq axis k f r c = 0) ∧
    (∀ e : BdryKey, e.Valid q → e.Unused axis k → ∀ c, xCol Q q xq axis (decide (k = 0)) e = some c →
      (∀ a r, thetaV d q xq axis k a r c = 0) ∧ (∀ a b r, thetaS d q xq axis k a b r c = 0) ∧
      ∀ f a b r, thetaFS d q xq axis k f a b r c = 0) ∧
    (k = 0 → axis = false → ∀ c : Fin 2 → Fin 2 → Fin (Theta.wd Q q xq axis k),
      (∀ j i, xCol Q q xq axis (decide (k = 0)) (.corner j i 3) = some (c j i)) →
      (∀ a r, ∑ j, ∑ i, thetaV d q xq axis k a r (c j i) = 0) ∧
      (∀ a b r, ∑ j, ∑ i, thetaS d q xq axis k a b r (c j i) = 0) ∧
      ∀ f a b r, ∑ j, ∑ i, thetaFS d q xq axis k f a b r (c j i) = 0)

/-! ### Part 2: polynomials and integrals -/

section Mode

variable {r1 r2 z1 z2 : ℝ} {axis : Bool} (B : Bases r1 r2 z1 z2 axis)

/-- `∫ W_j f dr` and `∫ L b_j f dr` on the side `z`. -/
def sideW (f : ℝ × ℝ → ℂ) (z : ℝ) (j : ℕ) : ℂ := ∫ x, (((B.W j).eval x : ℝ) : ℂ) * f (x, z) ∂mu1 r1 r2

def traceZ (f : ℝ × ℝ → ℂ) (z : ℝ) (j : ℕ) : ℂ := ∫ x, (((lw axis * B.b j).eval x : ℝ) : ℂ) * f (x, z) ∂mu1 r1 r2

/-- The numbers of the mode with velocity `U`, gradient `s`, pressure `pr` and stream function `ψ`. -/
def modeNumbers (U : Fin 3 → ℝ × ℝ → ℂ) (s : Fin 3 → Fin 3 → ℝ × ℝ → ℂ) (pr ψ : ℝ × ℝ → ℂ) : ModeNumbers where
  v := fun a => coefM B (U a)
  s := fun a b => coefM B (s a b)
  tR := fun i a => sideR B (U a) (![r1, r2] i)
  tZ := fun j a => traceZ B (U a) (![z1, z2] j)
  mZ := fun j a => sideW B (U a) (![z1, z2] j)
  fR := fun i a b => sideR B (s a b) (![r1, r2] i)
  fZ := fun j a b => sideZ B (s a b) (![z1, z2] j)
  co := fun i j a => U a (![r1, r2] i, ![z1, z2] j)
  psi := fun i j => ψ (![r1, r2] i, ![z1, z2] j)
  pr := ![sideR B pr r1, sideR B pr r2, sideZ B pr z1, sideZ B pr z2]

/-- **A mode**: `U` the velocity, `s` its gradient in cylinder coordinates with the derivatives `sr`, `sz`. All are
continuous, the divergence is 0, and `∫∫ |N_k s|^2 / r` is finite (the part of the second derivatives that is not
in `sr`, `sz`). On an axis cell `polar` with `k = 0` gives `U 0 = U 1 = 0` for `r = 0`. -/
structure ModeFields (r1 r2 z1 z2 : ℝ) (k : ℤ) (U : Fin 3 → ℝ × ℝ → ℂ) (s sr sz : Fin 3 → Fin 3 → ℝ × ℝ → ℂ) :
    Prop where
  vel : ∀ a, C1Field (U a) (s a 0) (s a 2)
  grad : ∀ a b, C1Field (s a b) (sr a b) (sz a b)
  polar : ∀ p : ℝ × ℝ, p.1 ∈ Set.Icc r1 r2 → p.2 ∈ Set.Icc z1 z2 →
    (p.1 : ℂ) * s 0 1 p = ik k * U 0 p - U 1 p ∧ (p.1 : ℂ) * s 1 1 p = ik k * U 1 p + U 0 p ∧
      (p.1 : ℂ) * s 2 1 p = ik k * U 2 p
  div : ∀ p : ℝ × ℝ, p.1 ∈ Set.Icc r1 r2 → p.2 ∈ Set.Icc z1 z2 → s 0 0 p + s 1 1 p + s 2 2 p = 0
  finite : ∀ a b, MemLp (fun p => Nfun k Jrot s a b p / ((Real.sqrt p.1 : ℝ) : ℂ)) 2 (mu2 r1 r2 z1 z2)

/-- `ψ` with `r v_2 = ∂_r ψ`, `r v_0 = - ∂_z ψ`, and `ψ = 0` for `r = 0` (only for `k = 0`). -/
structure IsStream (r1 r2 z1 z2 : ℝ) (axis : Bool) (U : Fin 3 → ℝ × ℝ → ℂ) (ψ : ℝ × ℝ → ℂ) : Prop where
  dr : ∀ p : ℝ × ℝ, p.1 ∈ Set.Icc r1 r2 → p.2 ∈ Set.Icc z1 z2 →
    HasDerivAt (fun t : ℝ => ψ (t, p.2)) ((p.1 : ℂ) * U 2 p) p.1
  dz : ∀ p : ℝ × ℝ, p.1 ∈ Set.Icc r1 r2 → p.2 ∈ Set.Icc z1 z2 →
    HasDerivAt (fun t : ℝ => ψ (p.1, t)) (-((p.1 : ℂ) * U 0 p)) p.2
  zero : axis = true → ∀ z ∈ Set.Icc z1 z2, ψ (r1, z) = 0

end Mode

/-- **Part 2.** The three matrices are invertible, and the numbers of a mode satisfy the relations. `same`: for
`r_1 > 0` the bases `b` and `W` are the same (`IntervalBasis` with the same arguments, :302 and :377; `Bases` alone
allows `W_j = - b_j`, and then `z_face` is wrong). -/
def ThetaAnalysis : Prop :=
  ∀ (r1 r2 z1 z2 : ℝ) (axis : Bool) (B : Bases r1 r2 z1 z2 axis), (axis = false → B.W = B.b) →
  ∀ (Q q : ℕ) (k : ℤ), Sizes Q q → (axis = true → k = 0) →
    (thetaData B Q).Good q axis ∧
    ∀ (U : Fin 3 → ℝ × ℝ → ℂ) (s sr sz : Fin 3 → Fin 3 → ℝ × ℝ → ℂ) (pr ψ : ℝ × ℝ → ℂ),
      ModeFields r1 r2 z1 z2 k U s sr sz → (k = 0 → IsStream r1 r2 z1 z2 axis U ψ) →
      ThetaRel (thetaData B Q) q axis k (modeNumbers B U s pr ψ)

/-- **Part 2.** A stream function exists. -/
def ThetaStream : Prop :=
  ∀ (r1 r2 z1 z2 : ℝ) (axis : Bool), r1 < r2 → z1 < z2 → (axis = true → r1 = 0) →
  ∀ (U : Fin 3 → ℝ × ℝ → ℂ) (s sr sz : Fin 3 → Fin 3 → ℝ × ℝ → ℂ), ModeFields r1 r2 z1 z2 0 U s sr sz →
    ∃ ψ, IsStream r1 r2 z1 z2 axis U ψ

/-! ### The contract -/

/-- **The contract of `_construct_theta`** (`cell_geometry.md`, lines 226-233). `out` is a run without a report on the
tables of the bases of the cell.

The three inverses exist (`Good`). Enclosures (conclusion 2). Conclusions 3 and 5: for each mode and its boundary
numbers `x` there are `y, ξ`, the coefficients that `freeKeys` names, such that on `w = (y, ξ, x)` the matrices give the
coefficients of `v` (degrees `< Q`), `s`, `ω` (degrees `≤ Q`) and the side moments of `s` and of the pressure; `Mode` is
what `_energies` asks for, the rest is what `_own_rows` asks for. Conclusion 4 is `ThetaIdentities` (`thetaOm` is the
curl by definition), conclusion 6 is `ThetaUnused`. -/
def CellGeometry._construct_theta.Contract : Prop :=
  ∀ (M : ArithModel) (ar : arith.MatrixCallsLong.Backend), arith.MatrixCallsLong.BackendFits ar →
  ∀ (dispatch : Bool) (smw : ℕ) (r1 r2 z1 z2 : ℝ) (axis : Bool) (B : Bases r1 r2 z1 z2 axis),
  (axis = false → B.W = B.b) → ∀ (Q q xq : ℕ) (k : ℤ), Sizes Q q → (axis = true → k = 0) →
  let d := thetaData B Q
  let V := thetaV d q xq axis k
  let S := thetaS d q xq axis k
  let Om := thetaOm d q xq axis k
  let FS := thetaFS d q xq axis k
  let P := thetaP Q q xq axis k
  d.Good q axis ∧
  (∀ out ∈ CellGeometry._construct_theta M ar dispatch smw d q xq axis k, out.fault = false →
    (∀ a b, EnclosesMat (out.strain a b) (S a b)) ∧ (∀ a, EnclosesMat (out.vel a) (V a)) ∧
    (∀ a, EnclosesMat (out.omega a) (Om a)) ∧ (∀ f a b, EnclosesMat (out.face_strain f a b) (FS f a b)) ∧
    (∀ f, EnclosesMat (out.pres_cols f) (P f)) ∧
    EnclosesMat out.S (stackM fun ab : Fin (3 * 3) => S (finProdFinEquiv.symm ab).1 (finProdFinEquiv.symm ab).2) ∧
    EnclosesMat out.V (stackM V) ∧ EnclosesMat out.Omega (stackM Om)) ∧
  (∀ (U : Fin 3 → ℝ × ℝ → ℂ) (s sr sz : Fin 3 → Fin 3 → ℝ × ℝ → ℂ) (pr ψ : ℝ × ℝ → ℂ),
    ModeFields r1 r2 z1 z2 k U s sr sz → (k = 0 → IsStream r1 r2 z1 z2 axis U ψ) →
    ∀ x : Fin (24 * q + 42) → ℂ, BoundaryNumbers q axis k (modeNumbers B U s pr ψ) x →
    ∃ yxi : Fin (nY Q q xq axis (decide (k = 0)) + nXi Q q xq axis (decide (k = 0))) → ℂ,
      let w : Fin (Theta.wd Q q xq axis k) → ℂ := Fin.append yxi x
      FreeNumbers Q q xq axis k (modeNumbers B U s pr ψ) w ∧
      Mode B Q q k Jrot S FS Om w s sr sz ∧ (∀ a, V a *ᵥ w = coefV B (U a) Q) ∧
      (axis = false → P 0 *ᵥ w = fun l : Fin q => sideR B pr r1 l) ∧
      (P 1 *ᵥ w = fun l : Fin q => sideR B pr r2 l) ∧ (P 2 *ᵥ w = fun j : Fin q => sideZ B pr z1 j) ∧
      P 3 *ᵥ w = fun j : Fin q => sideZ B pr z2 j)

end cells.cell_geometry
end
