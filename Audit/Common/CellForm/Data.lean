import Audit.Common.CellForm.Setting

/-!
# The numbers and matrices of the formula `𝓔_l`, the projections, and the hypotheses (H1) to (H12)

Definitions for sections 1, 3 and 6 of `Common/CellForm.md`.

**(H11) and (H12) are in the types.** A number or a matrix that belongs to a label is indexed by the label only, never
by a block, so it is "the same in all blocks" by its type. `M i g` is one matrix, used both in amounts 5 and 7 of the
block of `i` and in amount 8 of block `g`. Only `α`, `wS`, `wV` depend on a block, as on the page.

**The unknowns.** `ξ` and `x` of the page play the same part in every amount, so `w = (ξ, x)` is one block. A vector of
unknowns of the label `j` is `T : Fin (ny j) ⊕ Fin (nz j) → ℂ`, its two parts `y` and `w`.

**No `Lp` space** stands in a definition: `‖Pf‖²` is the sum of the squares of the coefficients, and
`‖P_⊥ f‖² = ‖f‖² − ‖Pf‖²`.
-/

namespace Common.CellForm

open MeasureTheory Set Matrix Polynomial UnitAddTorus
open scoped ComplexConjugate InnerProductSpace ComplexOrder

noncomputable section

/-- The orthonormal polynomials: `r i` in `r` for the weight `r/r̂`, `z i` in `z` for the weight 1. -/
structure Bas where
  r : ℕ → ℝ[X]
  z : ℕ → ℝ[X]

/-- The numbers and matrices of one cell that enter `𝓔_l` and the hypotheses, but not `J_K`. -/
structure Num (G : Globals) (C : CellSpec) where
  /-- degrees of the tests and of the matrices -/
  q : ℕ
  Q : ℕ
  bas : Bas
  /-- the table: `e`, `e_ω`, `T_ω`, `T_s`, `T_v` -/
  e : Label → ℝ
  eω : Label → ℝ
  Tω : Label → ℝ
  Ts : Label → ℝ
  Tv : Label → ℝ
  /-- weights of a mode after the charges -/
  aω : Label → ℝ
  aS : Label → ℝ
  aV : Label → ℝ
  /-- tail budgets -/
  Aω : Label → ℝ
  As : Label → ℝ
  Av : Label → ℝ
  avK : Label → ℝ
  βs : Label → ℝ
  βv : Label → ℝ
  /-- `λ_s`, `λ_v` -/
  lamS : Label → ℝ
  lamV : Label → ℝ
  γ : Label → ℝ
  /-- charges on `X` and `υ_ι` (`ups`) -/
  xω : Label → ℝ
  xs : Label → ℝ
  xv : Label → ℝ
  ups : Label → ℝ
  /-- between blocks: `y` and `y^near` of a mode -/
  y0 : Label → ℝ
  y1 : Label → ℝ
  y2 : Label → ℝ
  yn0 : Label → ℝ
  yn1 : Label → ℝ
  yn2 : Label → ℝ
  δf : Label → ℝ
  υf : Label → ℝ
  /-- `Λ_b` of a band label -/
  Λb : Label → ℝ
  /-- shares `α_{s,l}`: target `s`, block `l` -/
  α : Label → ℤ → ℝ
  /-- weights `w_s(a)`, `w_v(a)`: block `l`, harmonic `a` -/
  wS : ℤ → Label → ℝ
  wV : ℤ → Label → ℝ
  near : ℤ → ℤ → Bool
  /-- the free numbers -/
  ℓ : ℝ
  L : ℝ
  υ : ℝ
  υb : ℝ
  γo : ℝ
  γD : ℝ
  β0 : ℝ
  Υ : ℝ
  β' : ℝ
  υL : ℝ
  υH : ℝ
  θB : ℝ
  /-- the long part starts at `N`; `l_b`; `J′` -/
  N : ℕ
  lb : ℕ
  Jh : ℕ
  /-- bounds of the profile: cell numbers and `κ₇` -/
  lam : ℝ
  g0 : ℝ
  g1 : ℝ
  κ7 : ℝ
  /-- `λ°`, `g₀°`, `g₁°` at the point -/
  lamP : Pos → ℝ
  g0P : Pos → ℝ
  g1P : Pos → ℝ
  /-- bounds for each shift `d` -/
  σd : ℕ → ℝ
  γd : ℕ → ℝ
  Sd : ℕ → ℝ
  Gd : ℕ → ℝ
  Wd : ℕ → ℝ
  Od : ℕ → ℝ
  κd : ℕ → ℝ
  /-- bounds of the differences, short part and long part -/
  eS : ℝ
  eG : ℝ
  eW : ℝ
  eO : ℝ
  eS' : ℝ
  eG' : ℝ
  eW' : ℝ
  eO' : ℝ
  /-- errors of the holds -/
  eb : ℝ
  eX : ℝ
  xD : ℝ
  /-- stored speed and its error -/
  a0 : ℝ
  εa : ℝ
  /-- the stored `b_c` and `X_c` (the page's `X_c`; `Ξ_c` is in `Globals`) -/
  bst : Fin G.nh → Label → Pos → Vec
  Xst : Fin G.nh → Label → Pos → Fam
  /-- numbers of the unknowns `y` and `w = (ξ, x)` -/
  ny : Label → ℕ
  nz : Label → ℕ
  /-- `S̃`, `Ṽ`: from `(ỹ, w)` to the coefficients of `s` (degrees `≤ Q`) and of `v` (degrees `≤ Q − 1`) -/
  St : (j : Label) → (Fin (ny j) ⊕ Fin (nz j) → ℂ) →ₗ[ℂ] (Fin (Q + 1) × Fin (Q + 1) → Fam)
  Vt : (j : Label) → (Fin (ny j) ⊕ Fin (nz j) → ℂ) →ₗ[ℂ] (Fin Q × Fin Q → Vec)
  /-- `𝐄`, `𝐄_ω`, `𝐓`, in the unknowns `(ỹ, w)` -/
  Em : (j : Label) → Matrix (Fin (ny j) ⊕ Fin (nz j)) (Fin (ny j) ⊕ Fin (nz j)) ℂ
  Eωm : (j : Label) → Matrix (Fin (ny j) ⊕ Fin (nz j)) (Fin (ny j) ⊕ Fin (nz j)) ℂ
  Tm : (j : Label) → Matrix (Fin (ny j) ⊕ Fin (nz j)) (Fin (ny j) ⊕ Fin (nz j)) ℂ
  /-- the three matrices `y0`, `yV`, `yZ` of `_own_rows`, in the unknowns `(ỹ, w)` -/
  gy0 : (i : Label) → Matrix (Fin (C.nt i)) (Fin (ny i) ⊕ Fin (nz i)) ℂ
  gyV : (i : Label) → Matrix (Fin (C.nt i)) (Fin (ny i) ⊕ Fin (nz i)) ℂ
  gyZ : (i : Label) → Matrix (Fin (C.nt i)) (Fin (ny i) ⊕ Fin (nz i)) ℂ
  /-- free matrices -/
  K0 : (j : Label) → Matrix (Fin (ny j)) (Fin (nz j)) ℂ
  ne : ℕ
  wp : (j : Label) → Matrix (Fin (ny j) ⊕ Fin (nz j)) (Fin ne) ℂ
  ρ : (i : Label) → Matrix (Fin (C.nt i)) (Fin ne) ℂ
  M : (i : Label) → ℤ → Matrix (Fin (C.nt i)) (Fin (C.nt i)) ℂ

/-! ## Sets of labels and blocks -/

/-- The blocks `−lmax, …, lmax`. -/
def Blocks (G : Globals) : Finset ℤ := Finset.Icc (-(G.lmax : ℤ)) G.lmax

/-- `R_l`, the resolved labels of block `l`. -/
def Rset (G : Globals) (C : CellSpec) (l : ℤ) : Finset Label := (res G C).filter fun j => j.2 = l

/-- The row `i` sees a resolved label of block `g`. -/
def Sees (G : Globals) (C : CellSpec) (Mo : Model) (i : Label) (g : ℤ) : Prop := ∃ s ∈ Rset G C g, i - s ∈ Mo.harm

instance (G : Globals) (C : CellSpec) (Mo : Model) (i : Label) (g : ℤ) : Decidable (Sees G C Mo i g) :=
  inferInstanceAs (Decidable (∃ s ∈ Rset G C g, i - s ∈ Mo.harm))

/-- The band labels: not resolved, `|l| ≤ lmax`, and a resolved label plus a harmonic gives it. -/
def band (G : Globals) (C : CellSpec) (Mo : Model) : Finset Label :=
  ((res G C ×ˢ Mo.harm).image fun p => p.1 + p.2).filter fun ι => ι ∉ res G C ∧ |ι.2| ≤ (G.lmax : ℤ)

/-- The off labels, infinitely many: neither resolved nor band. -/
def offSet (G : Globals) (C : CellSpec) (Mo : Model) : Set Label := (↑(res G C ∪ band G C Mo) : Set Label)ᶜ

/-- The shifts `d = |a₂| ≠ 0`. -/
def Shifts (Mo : Model) : Finset ℕ := (Mo.harm.image fun a => a.2.natAbs).erase 0

/-- `D(l)`: the shifts with `|l| + d > lmax`. -/
def Dl (G : Globals) (Mo : Model) (l : ℤ) : Finset ℕ := (Shifts Mo).filter fun d => (G.lmax : ℤ) < |l| + d

/-- The part of `Σ_a e_a F_a` with `a₂ = d`. -/
def partEq {E : Type*} [AddCommGroup E] [Module ℂ E] (Mo : Model) (F : Label → Pos → E) (d : ℕ) (x : Pos) (θ : Ang) :
    E := ∑ a ∈ Mo.harm.filter (fun a => a.2 = (d : ℤ)), wave a θ • F a x

/-- The part of `Σ_a e_a F_a` with `|a₂| = d` (a real field). -/
def partAbs {E : Type*} [AddCommGroup E] [Module ℂ E] (Mo : Model) (F : Label → Pos → E) (d : ℕ) (x : Pos) (θ : Ang) :
    E := ∑ a ∈ Mo.harm.filter (fun a => a.2.natAbs = d), wave a θ • F a x

/-! ## Projections

`P` is `proj … Q`, `P′` is `proj … (Q − 1)`. -/

section Proj

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The coefficient of `f` along `b_i(r) c_k(z)`. -/
def co (K : Rect) (B : Bas) (f : Pos → E) (i k : ℕ) : E :=
  ∫ x, ((B.r i).eval x.1 * (B.z k).eval x.2) • f x ∂K.nu

/-- The projection on the degrees `≤ d` in `r` and in `z`. -/
def proj (K : Rect) (B : Bas) (d : ℕ) (f : Pos → E) (x : Pos) : E :=
  ∑ i ∈ Finset.range (d + 1), ∑ k ∈ Finset.range (d + 1), ((B.r i).eval x.1 * (B.z k).eval x.2) • co K B f i k

/-- `P_⊥ f = f − Pf`. -/
def perp (K : Rect) (B : Bas) (d : ℕ) (f : Pos → E) (x : Pos) : E := f x - proj K B d f x

/-- `‖f‖²` for `(r/r̂) dr dz`. -/
def nsq (K : Rect) (f : Pos → E) : ℝ := ∫ x, ‖f x‖ ^ 2 ∂K.nu

/-- `‖Pf‖²`, the sum of the squares of the coefficients. -/
def psq (K : Rect) (B : Bas) (d : ℕ) (f : Pos → E) : ℝ :=
  ∑ i ∈ Finset.range (d + 1), ∑ k ∈ Finset.range (d + 1), ‖co K B f i k‖ ^ 2

/-- `‖P_⊥ f‖²`. -/
def qsq (K : Rect) (B : Bas) (d : ℕ) (f : Pos → E) : ℝ := nsq K f - psq K B d f

end Proj

/-! ## The unknowns and their polynomials -/

variable {G : Globals} {C : CellSpec}

/-- `(y, w)` of one label. -/
abbrev Unk (N : Num G C) (j : Label) : Type := Fin (N.ny j) ⊕ Fin (N.nz j) → ℂ
/-- The `y` of all labels. -/
abbrev YVec (N : Num G C) : Type := (j : Label) → Fin (N.ny j) → ℂ
/-- The `w = (ξ, x)` of all labels. -/
abbrev WVec (N : Num G C) : Type := (j : Label) → Fin (N.nz j) → ℂ
/-- The multipliers `u_i` of all rows. -/
abbrev UVec (C : CellSpec) : Type := (i : Label) → Fin (C.nt i) → ℂ

/-- `(y, w)` put together. -/
def unk (N : Num G C) (j : Label) (y : Fin (N.ny j) → ℂ) (w : Fin (N.nz j) → ℂ) : Unk N j := Sum.elim y w

/-- From `T = (y, w)` to `(ỹ, w)` with `ỹ = y − K₀w`. -/
def toTilde (N : Num G C) (j : Label) (T : Unk N j) : Unk N j :=
  Sum.elim (T ∘ Sum.inl - N.K0 j *ᵥ (T ∘ Sum.inr)) (T ∘ Sum.inr)

/-- The `y = ỹ + K₀w` of a field with the unknowns `t = (ỹ, w)`. -/
def yof (N : Num G C) (t : (j : Label) → Unk N j) : YVec N :=
  fun j => t j ∘ Sum.inl + N.K0 j *ᵥ (t j ∘ Sum.inr)

/-- The `w` of a field with the unknowns `t = (ỹ, w)`. -/
def wof (N : Num G C) (t : (j : Label) → Unk N j) : WVec N := fun j => t j ∘ Sum.inr

lemma toTilde_unk_of (N : Num G C) (t : (j : Label) → Unk N j) (j : Label) :
    toTilde N j (unk N j (yof N t j) (wof N t j)) = t j := by
  have h1 : unk N j (yof N t j) (wof N t j) ∘ Sum.inl = yof N t j := rfl
  have h2 : unk N j (yof N t j) (wof N t j) ∘ Sum.inr = wof N t j := rfl
  unfold toTilde
  rw [h1, h2]
  unfold yof wof
  rw [add_sub_cancel_right]
  exact Sum.elim_comp_inl_inr (t j)

/-- `s(T)`, the polynomial with the coefficients `S̃(ỹ, w)`. -/
def sT (N : Num G C) (j : Label) (T : Unk N j) (x : Pos) : Fam :=
  ∑ p : Fin (N.Q + 1) × Fin (N.Q + 1), ((N.bas.r p.1).eval x.1 * (N.bas.z p.2).eval x.2) • N.St j (toTilde N j T) p

/-- `v(T)`. -/
def vT (N : Num G C) (j : Label) (T : Unk N j) (x : Pos) : Vec :=
  ∑ p : Fin N.Q × Fin N.Q, ((N.bas.r p.1).eval x.1 * (N.bas.z p.2).eval x.2) • N.Vt j (toTilde N j T) p

/-- `(s(T), v(T))`. -/
def pairT (N : Num G C) (j : Label) (T : Unk N j) : Pair Pos := ⟨sT N j T, vT N j T⟩

/-- `X_j`, the triple of `(0, w_j)`. -/
def Xp (N : Num G C) (w : WVec N) (j : Label) : Pair Pos := pairT N j (unk N j 0 (w j))
/-- `Y_j`, the triple of `(y_j, 0)`. -/
def Yp (N : Num G C) (y : YVec N) (j : Label) : Pair Pos := pairT N j (unk N j (y j) 0)
/-- `T_j`, the triple of `(y_j, w_j)`. -/
def Tp (N : Num G C) (y : YVec N) (w : WVec N) (j : Label) : Pair Pos := pairT N j (unk N j (y j) (w j))
/-- The triple of the port vector `w^p_j η`. -/
def Pp (N : Num G C) (η : Fin N.ne → ℝ) (j : Label) : Pair Pos := pairT N j (N.wp j *ᵥ fun k => (η k : ℂ))

/-! ## The numbers that are formulas -/

/-- `[low]`. -/
def low (N : Num G C) (ι : Label) : ℝ := if |ι.2| ≤ (N.lb : ℤ) then 1 else 0

/-- `3/√8`. -/
def κ9 : ℝ := 3 / √8
/-- `g = (3/√8) e_G`. -/
def gg (N : Num G C) : ℝ := κ9 * N.eG
/-- `g′ = (3/√8) e′_G`. -/
def gg' (N : Num G C) : ℝ := κ9 * N.eG'

/-- `f = 1 + 1/β′` for `|n| > N`, otherwise `β′`. -/
def fLong (N : Num G C) (ι : Label) : ℝ := if (N.N : ℤ) < |ι.1| then 1 + 1 / N.β' else N.β'
/-- `w = υ_L + υ_H` for `|n| > N`, otherwise `υ_H`. -/
def wLong (N : Num G C) (ι : Label) : ℝ := if (N.N : ℤ) < |ι.1| then N.υL + N.υH else N.υH

/-- `H₀(n)` to `H₄(n)` of the long part. Without a long part all are 0, since `1/0 = 0`. -/
def H0 (N : Num G C) (ι : Label) : ℝ := fLong N ι * N.eS'
def H1 (N : Num G C) (ι : Label) : ℝ := fLong N ι * gg' N
def H2n (N : Num G C) (ι : Label) : ℝ := 2 * wLong N ι * N.eW' ^ 2
def H3n (N : Num G C) (ι : Label) : ℝ := 2 * wLong N ι * N.eO' ^ 2
def H4n (N : Num G C) (ι : Label) : ℝ := if (N.N : ℤ) < |ι.1| then 1 / N.υH else 1 / N.υL

/-- `M(c) = max(r_low c, r_up c)`. -/
def Mr (C : CellSpec) (c : ℝ) : ℝ := max (C.K.rlow * c) (C.K.rup * c)

/-- `c(i)` of amount 4, 0 on an axis cell. -/
def topc (C : CellSpec) (i : ℕ) : ℝ := if C.K.r₁ = 0 then 0 else topCoef C.K.r₁ C.K.r₂ i

/-- `𝐀 = max(a_s², (a_s + 2a_ω)²)`. -/
def bigA (N : Num G C) (j : Label) : ℝ := max (N.aS j ^ 2) ((N.aS j + 2 * N.aω j) ^ 2)

/-- `λ_r(j)`, with `s = 1` on an axis cell and 0 otherwise. -/
def lamr (C : CellSpec) (j : ℕ) : ℝ :=
  4 * j * (j + 1 + (if C.K.r₁ = 0 then 1 else 0)) / (C.K.r₂ - C.K.r₁) ^ 2
/-- `λ_z(j)`. -/
def lamz (C : CellSpec) (j : ℕ) : ℝ := 4 * j * (j + 1) / (C.K.z₂ - C.K.z₁) ^ 2

/-- `Λ` of a label. -/
def Lam (N : Num G C) (ι : Label) : ℝ :=
  C.K.rlow * min (lamr C (N.Q + 1)) (lamz C (N.Q + 1)) + max (|(kOf G.m ι : ℝ)| - 2) 0 ^ 2 / C.K.r₂
/-- `Λ_ω` of a label. -/
def LamW (N : Num G C) (ι : Label) : ℝ :=
  C.K.rlow * min (lamr C (N.Q + 1)) (lamz C (N.Q + 1)) + max (|(kOf G.m ι : ℝ)| - 1) 0 ^ 2 / C.K.r₂
/-- `Λ_v`. -/
def LamV (N : Num G C) : ℝ := min (lamr C N.Q) (lamz C N.Q)

/-- The model frequency `ω_ι = a₀ m (2l − n)`. -/
def modelFreq (N : Num G C) (ι : Label) : ℝ := N.a0 * G.m * (2 * (ι.2 : ℝ) - ι.1)

/-- `G_i = y0 + z₁ yZ + iω_i yV`. -/
def rowMat (N : Num G C) (i : Label) : Matrix (Fin (C.nt i)) (Fin (N.ny i) ⊕ Fin (N.nz i)) ℂ :=
  N.gy0 i + (C.K.z₁ : ℂ) • N.gyZ i + (Complex.I * modelFreq N i) • N.gyV i

/-- `a_ω″`, `a_s″`, `a_v″` of (H7). -/
def aω2 (N : Num G C) (ι : Label) : ℝ := N.aω ι - N.eS - H0 N ι
def aS2 (N : Num G C) (ι : Label) : ℝ := N.aS ι - (gg N + H1 N ι) * N.L
def aV2 (N : Num G C) (ι : Label) : ℝ := N.aV ι - (gg N + H1 N ι) / N.ℓ

/-- `a′_ω`, `a′_s`, `a′_v` of (H10). -/
def aω1 (N : Num G C) (ι : Label) : ℝ := N.Tω ι - N.eS - 2 * N.υ * N.eW ^ 2 - H0 N ι - H2n N ι
def aS1 (N : Num G C) (ι : Label) : ℝ := N.Ts ι - (gg N + H1 N ι) * N.L - N.γo * low N ι
def aV1 (N : Num G C) (ι : Label) : ℝ := N.Tv ι - (gg N + H1 N ι) / N.ℓ - 2 * N.υ * N.eO ^ 2 - H3n N ι

/-- `W_band` of (H10), with `k = |n| m`. -/
def Wband (N : Num G C) (b : Label) : ℝ :=
  let k : ℝ := |(kOf G.m b : ℝ)|
  N.e b * (k - 2) ^ 2 / C.K.r₂ ^ 2 + aS1 N b - N.κ7 * N.g1 * N.ℓ / 2
    - 2 * max 0 (N.lam - aω1 N b - N.eω b * (k - 1) ^ 2 / C.K.r₂ ^ 2)
    - N.κ7 * N.g0 * C.K.r₂ / (k - 1)
    - max 0 (N.κ7 * N.g1 / N.ℓ / 2 - aV1 N b) * C.K.r₂ ^ 2 / (k - 1) ^ 2

/-- `B_K`, `Z_K` (a term with the bound 0 is absent, since `x/0 = 0`). -/
def BK (N : Num G C) : ℝ := N.υb * N.eb
def ZK (N : Num G C) : ℝ := N.eX / N.γo + N.xD / N.γD

/-- `(B_K + ¼Z_K)|κ|²`. -/
def holdTail (N : Num G C) : ℝ := (BK N + ZK N / 4) * ∑ c, G.κ c ^ 2

/-! ## The hypotheses -/

/-- A free number whose term is absent if the bound `E` is 0. -/
def FreeFor (c E : ℝ) : Prop := 0 ≤ c ∧ (E ≠ 0 → 0 < c)
/-- The same for a number that serves two bounds. -/
def FreeFor2 (c E E' : ℝ) : Prop := 0 ≤ c ∧ (E ≠ 0 ∨ E' ≠ 0 → 0 < c)

/-- The polynomials in `r` are orthonormal for the weight `r/r̂`, the number `i` of degree `i`. -/
def RBasis (K : Rect) (b : ℕ → ℝ[X]) : Prop :=
  (K.r₁ ≠ 0 → IsOrthonormalSystem K.r₁ K.r₂ b) ∧
    (K.r₁ = 0 → (∀ i, (b i).natDegree = i) ∧ ∀ i j, ip 0 K.r₂ (b i) (X * b j) = if i = j then 1 else 0)

/-- (H1), box and degrees. -/
structure H1box (N : Num G C) : Prop where
  r_nonneg : 0 ≤ C.K.r₁
  r_lt : C.K.r₁ < C.K.r₂
  z_lt : C.K.z₁ < C.K.z₂
  two_le_q : 2 ≤ N.q
  q_add_two : N.q + 2 ≤ N.Q
  axis : C.K.r₁ = 0 → ∀ ι ∈ res G C, kOf G.m ι = 0
  rbasis : RBasis C.K N.bas.r
  zbasis : IsOrthonormalSystem C.K.z₁ C.K.z₂ N.bas.z

/-- (H1) (i): `t_ι` gives `Ps_ι` and `P′v_ι`. -/
structure RepCoeff (N : Num G C) (U : Fld) (t : (j : Label) → Unk N j) : Prop where
  s : ∀ ι ∈ res G C, ∀ p : Fin (N.Q + 1) × Fin (N.Q + 1), co C.K N.bas (hat U.s ι) p.1 p.2 = N.St ι (t ι) p
  v : ∀ ι ∈ res G C, ∀ p : Fin N.Q × Fin N.Q, co C.K N.bas (hat U.v ι) p.1 p.2 = N.Vt ι (t ι) p

/-- (H1) (ii) to (iv): the lower bounds of the energies, for the given field. -/
structure RepEnergy (N : Num G C) (U : Fld) (t : (j : Label) → Unk N j) : Prop where
  grad : ∀ ι ∈ res G C,
    qf (N.Em ι) (t ι) + Lam N ι * qsq C.K N.bas N.Q (hat U.s ι) ≤ ∫ x, gradSq U ι x ∂C.K.mu
  gradCurl : ∀ ι ∈ res G C,
    qf (N.Eωm ι) (t ι) + LamW N ι * qsq C.K N.bas N.Q (fun x => curl (hat U.s ι x))
      ≤ ∫ x, gradCurlSq U ι x ∂C.K.mu
  low : ∀ ι ∈ res G C,
    qsq C.K N.bas (N.Q - 1) (hat U.v ι) ≤ qf (N.Tm ι) (t ι) + qsq C.K N.bas N.Q (hat U.s ι) / LamV N

/-- (H1) (v): the rows `G_i t_i`, with the model frequency. -/
def RepRow (N : Num G C) (U : Fld) (t : (j : Label) → Unk N j) : Prop :=
  ∀ ι ∈ res G C, ∀ c : Fin (C.nt ι),
    ∫ x, ⟪C.ψ ι c x, linPart U (C.gradp ι) (modelFreq N ι) ι x⟫_ℂ ∂C.K.mu = (rowMat N ι *ᵥ t ι) c

/-- (H1) for the given field: the unknowns `t_ι = (ỹ, ξ, x)` of the resolved labels. -/
structure Rep (N : Num G C) (U : Fld) (t : (j : Label) → Unk N j) : Prop where
  coeff : RepCoeff N U t
  energy : RepEnergy N U t
  row : RepRow N U t

/-- (H1), the tests: continuous, `Γ_ι > 0`. -/
structure Tests (G : Globals) (C : CellSpec) : Prop where
  cont : ∀ ι ∈ res G C, ∀ c, ContinuousOn (C.ψ ι c) C.K.set
  posDef : ∀ ι ∈ res G C, (gram C ι).PosDef

/-- (H2) for resolved and band labels. The last sentence of (H2) is `Weights.Bounded`. -/
def H2 (N : Num G C) (Mo : Model) : Prop :=
  ∀ ι ∈ res G C ∪ band G C Mo, ∀ᵐ x ∂C.K.mu,
    (0 < N.e ι ∧ N.e ι ≤ G.w.h0 ι x) ∧ (0 ≤ N.eω ι ∧ N.eω ι ≤ G.w.e0 ι x) ∧ N.Tv ι ≤ G.w.av0 ι x ∧
      ∀ s : Fam, N.Tω ι * ‖curl s‖ ^ 2 + N.Ts ι * ‖s‖ ^ 2 ≤ G.w.aω0 ι x * ‖curl s‖ ^ 2 + G.w.as0 ι x * ‖s‖ ^ 2

/-- (H3), the true field: the cell numbers. -/
structure H3true (N : Num G C) (P : Profile) : Prop where
  g0_nonneg : 0 ≤ N.g0
  g1_nonneg : 0 ≤ N.g1
  kappa : √(7 / 2) ≤ N.κ7
  pointwise : ∀ᵐ p ∂muT C.K.set,
    (P.S p).IsSymm ∧ (∀ a : Fin 3 → ℝ, a ⬝ᵥ (P.S p *ᵥ a) ≤ N.lam * (a ⬝ᵥ a)) ∧ (P.G p).trace = 0 ∧
      opNorm (ofRealMat (P.G p - P.G00 p.1)) ≤ N.g1
  mean : ∀ᵐ x ∂C.K.mu, opNorm (ofRealMat (P.G00 x)) ≤ N.g0

/-- (H3), the bounds at the point, `λ°`, `g₀°`, `g₁°`: measurable and bounded on `K`. -/
structure H3point (N : Num G C) (P : Profile) : Prop where
  meas : AEStronglyMeasurable N.lamP C.K.mu ∧ AEStronglyMeasurable N.g0P C.K.mu ∧
    AEStronglyMeasurable N.g1P C.K.mu
  bounded : ∃ B : ℝ, ∀ᵐ x ∂C.K.mu, |N.lamP x| ≤ B ∧ |N.g0P x| ≤ B ∧ |N.g1P x| ≤ B
  nonneg : ∀ᵐ x ∂C.K.mu, 0 ≤ N.g0P x ∧ 0 ≤ N.g1P x
  pointwise : ∀ᵐ p ∂muT C.K.set,
    (∀ a : Fin 3 → ℝ, a ⬝ᵥ (P.S p *ᵥ a) ≤ N.lamP p.1 * (a ⬝ᵥ a)) ∧
      opNorm (ofRealMat (P.G p - P.G00 p.1)) ≤ N.g1P p.1
  mean : ∀ᵐ x ∂C.K.mu, opNorm (ofRealMat (P.G00 x)) ≤ N.g0P x

/-- (H3), the model, for each shift. -/
def H3shift (N : Num G C) (Mo : Model) : Prop :=
  ∀ d ∈ Shifts Mo,
    (0 ≤ N.σd d ∧ 0 ≤ N.γd d ∧ 0 ≤ N.Sd d ∧ 0 ≤ N.Gd d ∧ 0 ≤ N.Wd d ∧ 0 ≤ N.Od d ∧ 0 ≤ N.κd d) ∧
    (∀ᵐ x ∂C.K.mu, ∀ θ : Ang,
      opNorm (partEq Mo Mo.S d x θ) ≤ N.σd d ∧ opNorm (partEq Mo Mo.G d x θ) ≤ N.γd d ∧
      opNorm (partAbs Mo Mo.S d x θ) ≤ N.Sd d ∧ opNorm (partAbs Mo Mo.G d x θ) ≤ N.Gd d ∧
      ‖partAbs Mo Mo.W d x θ‖ ≤ N.Wd d ∧ ‖partAbs Mo Mo.O d x θ‖ ≤ N.Od d) ∧
    (9 / 2 ≤ N.κd d ^ 2 ∨
      (7 / 2 ≤ N.κd d ^ 2 ∧ ∀ᵐ x ∂C.K.mu, ∀ θ : Ang, (partAbs Mo Mo.G d x θ).trace = 0))

/-- (H4): the differences are a short part and a long part; the long part has only harmonics with `|n′| > 2N`. -/
def H4 (N : Num G C) (P : Profile) (Mo : Model) : Prop :=
  ∃ d1S d2S d1G d2G : Pos × Ang → Mat, ∃ d1W d2W d1O d2O : Pos × Ang → Vec,
    (AEStronglyMeasurable d1S (muT C.K.set) ∧ AEStronglyMeasurable d2S (muT C.K.set) ∧
      AEStronglyMeasurable d1G (muT C.K.set) ∧ AEStronglyMeasurable d2G (muT C.K.set) ∧
      AEStronglyMeasurable d1W (muT C.K.set) ∧ AEStronglyMeasurable d2W (muT C.K.set) ∧
      AEStronglyMeasurable d1O (muT C.K.set) ∧ AEStronglyMeasurable d2O (muT C.K.set)) ∧
    (∀ᵐ p ∂muT C.K.set, dS P Mo p = d1S p + d2S p ∧ dG P Mo p = d1G p + d2G p ∧
      dW P Mo p = d1W p + d2W p ∧ dO P Mo p = d1O p + d2O p) ∧
    (∀ᵐ p ∂muT C.K.set, opNorm (d1S p) ≤ N.eS ∧ opNorm (d1G p) ≤ N.eG ∧ ‖d1W p‖ ≤ N.eW ∧ ‖d1O p‖ ≤ N.eO ∧
      opNorm (d2S p) ≤ N.eS' ∧ opNorm (d2G p) ≤ N.eG' ∧ ‖d2W p‖ ≤ N.eW' ∧ ‖d2O p‖ ≤ N.eO') ∧
    (∀ a : Label, |a.1| ≤ 2 * (N.N : ℤ) → ∀ᵐ x ∂C.K.mu,
      (∀ i j, hat (fun p => d2S p i j) a x = 0) ∧ (∀ i j, hat (fun p => d2G p i j) a x = 0) ∧
        hat d2W a x = 0 ∧ hat d2O a x = 0)

/-- (H5), the holds and their errors. -/
structure H5 (N : Num G C) : Prop where
  b_sq : ∀ c, MemLp (G.b c) 2 (muT C.K.set)
  g_sq : ∀ c, MemLp (G.g c) 2 (muT C.K.set)
  cont : ∀ c ι, ContinuousOn (N.bst c ι) C.K.set ∧ ContinuousOn (N.Xst c ι) C.K.set ∧
    ContinuousOn (G.Ξ c ι) C.K.set
  b_err : (Summable fun ι : Label => ∑ c, ∫ x, ‖hat (G.b c) ι x - N.bst c ι x‖ ^ 2 ∂C.K.mu) ∧
    ∑' ι : Label, ∑ c, ∫ x, ‖hat (G.b c) ι x - N.bst c ι x‖ ^ 2 ∂C.K.mu ≤ N.eb
  g_err : (Summable fun ι : Label => ∑ c, ∫ x, ‖hat (G.g c) ι x - N.Xst c ι x‖ ^ 2 ∂C.K.mu) ∧
    ∑' ι : Label, ∑ c, ∫ x, ‖hat (G.g c) ι x - N.Xst c ι x‖ ^ 2 ∂C.K.mu ≤ N.eX
  g_err_far : ∑' ι : Label,
    (if (N.Jh : ℤ) < |ι.1| then ∑ c, ∫ x, ‖hat (G.g c) ι x - N.Xst c ι x‖ ^ 2 ∂C.K.mu else 0) ≤ N.xD
  Jh_le : N.Jh ≤ C.J
  lb_le : N.lb ≤ G.lmax
  /-- forces and `g_c` have only labels with `|l| ≤ l_b` -/
  support : ∀ c, ∀ ι : Label, (N.lb : ℤ) < |ι.2| → ∀ᵐ x ∂C.K.mu,
    hat (G.b c) ι x = 0 ∧ N.bst c ι x = 0 ∧ hat (G.g c) ι x = 0
  /-- `X_c` and `Ξ_c` have only resolved labels with `|l| ≤ l_b` -/
  stored : ∀ c, ∀ ι : Label, ¬(ι ∈ res G C ∧ |ι.2| ≤ (N.lb : ℤ)) → ∀ᵐ x ∂C.K.mu,
    N.Xst c ι x = 0 ∧ G.Ξ c ι x = 0
  γ_nonneg : ∀ j ∈ res G C, 0 ≤ N.γ j
  γ_pos : ∀ j ∈ res G C, (∃ c, ∃ x ∈ C.K.set, N.Xst c j x ≠ 0 ∨ G.Ξ c j x ≠ 0) → 0 < N.γ j

/-- What `Holds` needs to converge: `Ξ_c` is square-integrable and has only resolved labels. It follows from (H5). -/
def XiOk (G : Globals) (C : CellSpec) : Prop :=
  ∀ c, ∀ ι : Label, MemLp (G.Ξ c ι) 2 C.K.mu ∧ (ι ∉ res G C → ∀ᵐ x ∂C.K.mu, G.Ξ c ι x = 0)

/-- (H6), the three lines for `a`. -/
def H6a (N : Num G C) : Prop :=
  ∀ ι ∈ res G C,
    N.aω ι ≤ N.Tω ι - 2 * N.υ * N.eW ^ 2 - H2n N ι ∧
    N.aS ι ≤ N.Ts ι - N.γo * low N ι ∧
    N.aV ι ≤ N.Tv ι - 2 * N.υ * N.eO ^ 2 - N.υf ι * N.δf ι ^ 2 - H3n N ι

/-- (H6), the three lines for `x` and the line for `υ_ι`. -/
def H6x (N : Num G C) (Mo : Model) : Prop :=
  ∀ ι ∈ res G C,
    2 * N.eS + 2 * H0 N ι + ∑ d ∈ Dl G Mo ι.2, N.β0 * N.Sd d ≤ N.xω ι ∧
    (gg N + H1 N ι) * (N.L + N.ℓ) + ∑ d ∈ Dl G Mo ι.2, N.β0 * N.κd d * N.Gd d * N.ℓ / 2 ≤ N.xs ι ∧
    2 * (gg N + H1 N ι) / N.L + ∑ d ∈ Dl G Mo ι.2, N.β0 * N.κd d * N.Gd d / (2 * N.ℓ) ≤ N.xv ι ∧
    1 / N.υ + 1 / N.υf ι + low N ι / N.υb + H4n N ι + (Dl G Mo ι.2).card / N.Υ ≤ N.ups ι

/-- (H6), the frequency. -/
def H6freq (N : Num G C) : Prop :=
  ∀ ι ∈ res G C, FreeFor (N.υf ι) (N.δf ι) ∧ |G.Om - N.a0 * G.m| ≤ N.εa ∧
    N.εa * |2 * (ι.2 : ℝ) - ι.1| ≤ N.δf ι

structure H6 (N : Num G C) (Mo : Model) : Prop where
  a : H6a N
  x : H6x N Mo
  freq : H6freq N

/-- (H7), the budgets of a resolved label. -/
def H7 (N : Num G C) : Prop :=
  ∀ ι ∈ res G C,
    Mr C (N.lam - aω2 N ι) ≤ N.Aω ι ∧
    Mr C (N.κ7 * (N.g0 + N.g1) * N.ℓ / 2 - aS2 N ι) ≤ N.As ι ∧
    Mr C (N.κ7 * (N.g0 + N.g1) / N.ℓ / 2 - aV2 N ι) ≤ N.Av ι ∧
    max 0 (N.Av ι + N.βv ι + N.lamV ι) ≤ N.avK ι ∧
    N.As ι + 2 * max 0 (Mr C (N.lam - aω2 N ι) - N.eω ι * LamW N ι) + N.βs ι + N.lamS ι + N.γ ι
      + N.avK ι / LamV N ≤ N.e ι * Lam N ι ∧
    0 < N.βs ι ∧ 0 < N.βv ι ∧ 0 < N.lamS ι ∧ 0 < N.lamV ι

/-- (H8), between blocks: the near shifts and the others. The line for `y` is the sum of the two. -/
def H8 (N : Num G C) (Mo : Model) : Prop :=
  (∀ g h, N.near g h = N.near h g) ∧
  ∃ η : ℤ → ℤ → ℝ, (∀ g h, η g h = η h g ∧ 0 < η g h) ∧
    ∀ ι ∈ res G C,
      let near := (Blocks G).filter fun h => (h - ι.2).natAbs ∈ Shifts Mo ∧ N.near ι.2 h = true
      let far := (Blocks G).filter fun h => (h - ι.2).natAbs ∈ Shifts Mo ∧ N.near ι.2 h = false
      ∑ h ∈ near, N.σd (h - ι.2).natAbs ≤ N.yn0 ι ∧
      κ9 * ∑ h ∈ near, N.γd (h - ι.2).natAbs * η ι.2 h ≤ N.yn1 ι ∧
      κ9 * ∑ h ∈ near, N.γd (h - ι.2).natAbs / η ι.2 h ≤ N.yn2 ι ∧
      ∑ h ∈ far, N.σd (h - ι.2).natAbs ≤ N.y0 ι - N.yn0 ι ∧
      κ9 * ∑ h ∈ far, N.γd (h - ι.2).natAbs * η ι.2 h ≤ N.y1 ι - N.yn1 ι ∧
      κ9 * ∑ h ∈ far, N.γd (h - ι.2).natAbs / η ι.2 h ≤ N.y2 ι - N.yn2 ι

/-- (H9), shares. -/
structure H9 (N : Num G C) (Mo : Model) : Prop where
  α_nonneg : ∀ s ∈ res G C ∪ band G C Mo, ∀ l ∈ Blocks G, 0 ≤ N.α s l
  α_sum : ∀ s ∈ res G C ∪ band G C Mo, ∑ l ∈ Blocks G, N.α s l ≤ 1
  α_pos : ∀ s ∈ res G C ∪ band G C Mo, ∀ l ∈ Blocks G, (∃ i ∈ Rset G C l, s - i ∈ Mo.harm) → 0 < N.α s l
  w_pos : ∀ l ∈ Blocks G, ∀ a ∈ Mo.harm, 0 < N.wS l a ∧ 0 < N.wV l a
  /-- the sum over the harmonics of the maximum over the blocks is at most 19/20 -/
  wS_sum : ∀ pick : Label → ℤ, (∀ a, pick a ∈ Blocks G) → ∑ a ∈ Mo.harm, N.wS (pick a) a ≤ 19 / 20
  wV_sum : ∀ pick : Label → ℤ, (∀ a, pick a ∈ Blocks G) → ∑ a ∈ Mo.harm, N.wV (pick a) a ≤ 19 / 20
  θ_pos : 0 < N.θB
  θ_lt : N.θB < 1

/-- (H10), band labels. -/
def H10 (N : Num G C) (Mo : Model) : Prop :=
  ∀ b ∈ band G C Mo, 2 ≤ |kOf G.m b| ∧ 0 < N.Λb b ∧ N.Λb b ≤ Wband N b

/-- (H11), the signs of the free numbers and of the bounds. -/
structure H11 (N : Num G C) : Prop where
  ℓ_pos : 0 < N.ℓ
  β0_pos : 0 < N.β0
  Υ_pos : 0 < N.Υ
  bounds : 0 ≤ N.eS ∧ 0 ≤ N.eG ∧ 0 ≤ N.eW ∧ 0 ≤ N.eO ∧ 0 ≤ N.eS' ∧ 0 ≤ N.eG' ∧ 0 ≤ N.eW' ∧ 0 ≤ N.eO' ∧
    0 ≤ N.eb ∧ 0 ≤ N.eX ∧ 0 ≤ N.xD
  υ : FreeFor2 N.υ N.eW N.eO
  L : FreeFor2 N.L N.eG N.eG'
  β' : FreeFor2 N.β' N.eS' N.eG'
  υL : FreeFor2 N.υL N.eW' N.eO'
  υH : FreeFor2 N.υH N.eW' N.eO'
  υb : FreeFor N.υb N.eb
  γo : FreeFor N.γo N.eX
  γD : FreeFor N.γD N.xD

/-- (H12): `M_{ig}` is Hermitian positive definite wherever it occurs. -/
def H12 (N : Num G C) (Mo : Model) : Prop :=
  ∀ i ∈ res G C, ∀ g ∈ Blocks G, g ≠ i.2 → Sees G C Mo i g → (N.M i g).PosDef

/-- What all steps of the proof share. -/
structure Standing (N : Num G C) (U : Fld) (P : Profile) (Mo : Model) : Prop where
  box : H1box N
  field : Fld.Good G.m C.K.set U
  meas : P.Meas C.K.set
  bdd : P.Bounded C.K.set
  model : Mo.Good C.K.set
  weights : G.w.Bounded C.K.set

/-- All hypotheses of the theorem of section 5. That the true profile is bounded is not among them. -/
structure CellHyps (N : Num G C) (U : Fld) (P : Profile) (Mo : Model) (t : (j : Label) → Unk N j) : Prop where
  field : Fld.Good G.m C.K.set U
  gradp : ∀ ι ∈ res G C, MemLp (C.gradp ι) 2 C.K.mu
  meas : P.Meas C.K.set
  model : Mo.Good C.K.set
  tau : ∀ ι ∈ res G C, 0 < C.τ ι
  box : H1box N
  tests : Tests G C
  rep : Rep N U t
  h2 : H2 N Mo
  weights : G.w.Bounded C.K.set
  h3 : H3true N P
  h3p : H3point N P
  h3s : H3shift N Mo
  h4 : H4 N P Mo
  h5 : H5 N
  h6 : H6 N Mo
  h7 : H7 N
  h8 : H8 N Mo
  h9 : H9 N Mo
  h10 : H10 N Mo
  h11 : H11 N
  h12 : H12 N Mo

end

end Common.CellForm
