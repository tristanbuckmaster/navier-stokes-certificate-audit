import Audit.Common.CellForm.Data

/-!
# The ten amounts of `𝓔_l`, and the pieces in which the proof cuts `J_K`

Definitions for sections 4 and 5 of `Common/CellForm.md`.

Each amount carries its sign, so `calE` is their sum. In `𝓔_l` the arguments `y`, `w = (ξ, x)`, `κ`, `ζ`, `η`, `u`
are free; they are not those of a field. `y`, `w`, `u` are given on all labels, but `𝓔_l` uses them on `R_l` only.
-/

namespace Common.CellForm

open MeasureTheory Set Matrix UnitAddTorus
open scoped ComplexConjugate InnerProductSpace

noncomputable section

variable {G : Globals} {C : CellSpec}

/-! ## Rows: `φ_i`, `W_{is}u_i`, `O_{is}u_i`, `R_{ij}T` -/

/-- The page's `(F, H) = ∫ F̄·H (r/r̂) dr dz`. (`ip` of `Legendre.lean` is the one-variable one.) -/
def ipK {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (K : Rect) (F H : Pos → E) : ℂ :=
  ∫ x, ⟪F x, H x⟫_ℂ ∂K.nu

/-- `φ_i = Σ_c u_{i,c} ψ_{i,c}`. -/
def phi (C : CellSpec) (i : Label) (u : UVec C) (x : Pos) : Vec := ∑ c, u i c • C.ψ i c x

/-- `‖φ_i‖²` for `∫_K`, which is `u_i* Γ_i u_i`. -/
def phiSq (C : CellSpec) (i : Label) (u : UVec C) : ℝ := ∫ x, ‖phi C i u x‖ ^ 2 ∂C.K.mu

/-- `W_{is}u_i = r̂ (conj W_a × φ_i)`, `a = i − s`. -/
def Wu (C : CellSpec) (Mo : Model) (i s : Label) (u : UVec C) (x : Pos) : Vec :=
  C.K.rhat x.1 • vcross (vconj (Mo.W (i - s) x)) (phi C i u x)

/-- `O_{is}u_i = r̂ (φ_i × conj O_a)`, `a = i − s`. -/
def Ou (C : CellSpec) (Mo : Model) (i s : Label) (u : UVec C) (x : Pos) : Vec :=
  C.K.rhat x.1 • vcross (phi C i u x) (vconj (Mo.O (i - s) x))

/-- The vector `R_{ij}T`: component `c` is `(r̂(conj W_a × ψ_c), ω(T)) + (r̂(ψ_c × conj O_a), v(T))`,
`a = i − j`. `F` is the pair `(s(T), v(T))`. -/
def Rvec (C : CellSpec) (Mo : Model) (i j : Label) (F : Pair Pos) : Fin (C.nt i) → ℂ := fun c =>
  ipK C.K (fun x => C.K.rhat x.1 • vcross (vconj (Mo.W (i - j) x)) (C.ψ i c x)) (fun x => curl (F.s x))
    + ipK C.K (fun x => C.K.rhat x.1 • vcross (C.ψ i c x) (vconj (Mo.O (i - j) x))) F.v

/-! ## The potential: `A_a`, `D_a`, `𝒥` -/

/-- `A_a(X) = r̂ (−C* S_a ω_X + ½ 𝓛_a v_X)`. -/
def Aa (C : CellSpec) (Mo : Model) (a : Label) (F : Pair Pos) (x : Pos) : Fam :=
  C.K.rhat x.1 • (-(LinearMap.adjoint curl (Matrix.toEuclideanLin (Mo.S a x) (curl (F.s x))))
    + (1 / 2 : ℂ) • Lpot (Mo.G a x) (F.v x))

/-- `D_a(X) = r̂ 𝓛_aᵀ s_X`. -/
def Da (C : CellSpec) (Mo : Model) (a : Label) (F : Pair Pos) (x : Pos) : Vec :=
  C.K.rhat x.1 • LpotT (Mo.G a x) (F.s x)

/-- `𝒥z`: the column `θ` is `(N_k⁻¹)* z`, the other columns are 0. -/
def Jc (k : ℤ) (z : Vec) : Fam := colTheta (LinearMap.adjoint (NvecInv k) z)

/-- `Π_b` of the block `l`: the sum over `j ∈ R_l` of `A_a(X_j) + ½ r 𝒥D_a(X_j)`, `a = b − j`. -/
def PiB (N : Num G C) (Mo : Model) (l : ℤ) (b : Label) (w : WVec N) (x : Pos) : Fam :=
  ∑ j ∈ Rset G C l, (Aa C Mo (b - j) (Xp N w j) x
    + (1 / 2 : ℂ) • x.1 • Jc (kOf G.m b) (Da C Mo (b - j) (Xp N w j) x))

/-- `𝑹_b` of the block `l`: the sum over `i ∈ R_l` of `C* W_{ib}u_i + r 𝒥 O_{ib}u_i`. -/
def RrB (G : Globals) (C : CellSpec) (Mo : Model) (l : ℤ) (b : Label) (u : UVec C) (x : Pos) : Fam :=
  ∑ i ∈ Rset G C l, (LinearMap.adjoint curl (Wu C Mo i b u x) + x.1 • Jc (kOf G.m b) (Ou C Mo i b u x))

/-! ## The short forms -/

/-- `q[c](A, B) = Re ∫_K (c_ω ω̄_A·ω_B + c_s s̄_A·s_B + c_v v̄_A·v_B)`, `c = (c_ω, c_s, c_v)`; for one label. -/
def qc (K : Rect) (c : ℝ × ℝ × ℝ) (F H : Pair Pos) : ℝ :=
  ∫ x, (c.1 * (⟪curl (F.s x), curl (H.s x)⟫_ℂ).re + c.2.1 * (⟪F.s x, H.s x⟫_ℂ).re
    + c.2.2 * (⟪F.v x, H.v x⟫_ℂ).re) ∂K.mu

/-- `‖s^{top}‖²`: the coefficients of degree exactly `Q` in `r`. -/
def stopSq (N : Num G C) (j : Label) (T : Unk N j) : ℝ :=
  ∑ p : Fin (N.Q + 1) × Fin (N.Q + 1), if p.1.val = N.Q then ‖N.St j (toTilde N j T) p‖ ^ 2 else 0

/-- `‖v^{top}‖²`: the coefficients of degree exactly `Q − 1` in `r`. -/
def vtopSq (N : Num G C) (j : Label) (T : Unk N j) : ℝ :=
  ∑ p : Fin N.Q × Fin N.Q, if p.1.val + 1 = N.Q then ‖N.Vt j (toTilde N j T) p‖ ^ 2 else 0

/-! ## The ten amounts -/

/-- Amount 1, the own terms. -/
def amt1 (N : Num G C) (l : ℤ) (y : YVec N) (w : WVec N) (η : Fin N.ne → ℝ) : ℝ :=
  ∑ j ∈ Rset G C l,
    (qf ((N.e j : ℂ) • N.Em j + (N.eω j : ℂ) • N.Eωm j - (N.avK j : ℂ) • N.Tm j)
        (toTilde N j (unk N j (y j) (w j)))
      + qc C.K (N.aω j, N.aS j, N.aV j) (Xp N w j) (Xp N w j)
      + 2 * qc C.K (N.aω j, N.aS j, N.aV j) (Xp N w j) (Yp N y j)
      - N.Aω j * nsq C.K (fun x => curl ((Yp N y j).s x))
      - N.As j * nsq C.K (Yp N y j).s
      - N.Av j * nsq C.K (Yp N y j).v
      - qc C.K (N.xω j, N.xs j, N.xv j) (Xp N w j) (Xp N w j)
      - qc C.K (N.y0 j, N.y1 j, N.y2 j) (Xp N w j) (Xp N w j)
      - 2 * qc C.K (N.y0 j, N.y1 j, N.y2 j) (Xp N w j) (Yp N y j)
      - 2 * qc C.K (N.y0 j, N.y1 j, N.y2 j) (Yp N y j) (Yp N y j)
      + 2 * qc C.K (N.yn0 j, N.yn1 j, N.yn2 j) (Tp N y w j) (Pp N η j)
      - qc C.K (N.yn0 j, N.yn1 j, N.yn2 j) (Pp N η j) (Pp N η j))

/-- `X_l`, `Y_l`, `T_l`, and the port field of block `l`, as functions on `K × Ang`. -/
def Xl (N : Num G C) (l : ℤ) (w : WVec N) : Pair (Pos × Ang) := trigPair (Rset G C l) (Xp N w)
def Yl (N : Num G C) (l : ℤ) (y : YVec N) : Pair (Pos × Ang) := trigPair (Rset G C l) (Yp N y)
def Tl (N : Num G C) (l : ℤ) (y : YVec N) (w : WVec N) : Pair (Pos × Ang) := trigPair (Rset G C l) (Tp N y w)
def Pl (N : Num G C) (l : ℤ) (η : Fin N.ne → ℝ) : Pair (Pos × Ang) := trigPair (Rset G C l) (Pp N η)

/-- Amount 2, own modes with each other. -/
def amt2 (N : Num G C) (Mo : Model) (l : ℤ) (y : YVec N) (w : WVec N) : ℝ :=
  Pm Mo C.K.set (Xl N l w) (Xl N l w) + 2 * Pm Mo C.K.set (Xl N l w) (Yl N l y)

/-- Amount 3, own modes with the ports of near blocks. -/
def amt3 (N : Num G C) (Mo : Model) (l : ℤ) (y : YVec N) (w : WVec N) (η : Fin N.ne → ℝ) : ℝ :=
  ∑ h ∈ (Blocks G).filter (fun h => h ≠ l ∧ N.near l h = true),
    (2 * Pm Mo C.K.set (Tl N l y w) (Pl N h η) - Pm Mo C.K.set (Pl N l η) (Pl N h η))

/-- Amount 4, the targets that are resolved, with the second sum. -/
def amt4T (N : Num G C) (Mo : Model) (l : ℤ) (w : WVec N) : ℝ :=
  -(∑ j ∈ Rset G C l, ∑ a ∈ Mo.harm,
      if j + a ∈ res G C then
        1 / (N.βs (j + a) * N.wS l a) * qsq C.K N.bas N.Q (Aa C Mo a (Xp N w j))
          + 1 / (4 * N.βv (j + a) * N.wV l a) * qsq C.K N.bas (N.Q - 1) (Da C Mo a (Xp N w j))
      else 0)
  - ∑ j ∈ Rset G C l,
      (20 * bigA N j / N.βs j * topc C (N.Q + 1) * stopSq N j (unk N j 0 (w j))
        + 20 * N.aV j ^ 2 / N.βv j * topc C N.Q * vtopSq N j (unk N j 0 (w j)))

/-- Amount 4, the targets that are band labels. (Off targets cost nothing here.) -/
def amt4B (N : Num G C) (Mo : Model) (l : ℤ) (w : WVec N) : ℝ :=
  -(∑ j ∈ Rset G C l, ∑ a ∈ Mo.harm,
      if j + a ∈ band G C Mo then
        5 / (4 * C.K.rlow * N.θB * N.Λb (j + a) * N.wS l a) * qsq C.K N.bas N.Q (Aa C Mo a (Xp N w j))
          + 5 / (4 * C.K.rlow * N.θB * N.Λb (j + a) * (|(kOf G.m (j + a) : ℝ)| - 1) ^ 2 * N.wV l a)
            * qsq C.K N.bas N.Q (fun x => x.1 • Da C Mo a (Xp N w j) x)
      else 0)

/-- `Σ_i Σ_{g ≠ l, i sees R_g} u_i* M_{ig} u_i`. -/
def amtM (N : Num G C) (Mo : Model) (l : ℤ) (u : UVec C) : ℝ :=
  ∑ i ∈ Rset G C l, ∑ g ∈ (Blocks G).filter (fun g => g ≠ l ∧ Sees G C Mo i g), qf (N.M i g) (u i)

/-- Amount 5, own rows. -/
def amt5 (N : Num G C) (Mo : Model) (l : ℤ) (y : YVec N) (w : WVec N) (u : UVec C) : ℝ :=
  ∑ i ∈ Rset G C l,
    (2 * (star (u i) ⬝ᵥ rowMat N i *ᵥ toTilde N i (unk N i (y i) (w i))).re
      - (1 / C.τ i + N.ups i) * qf (gram C i) (u i))
  - amtM N Mo l u

/-- Amount 6, own rows with own modes, and the tails of the rows. -/
def amt6 (N : Num G C) (Mo : Model) (l : ℤ) (y : YVec N) (w : WVec N) (u : UVec C) : ℝ :=
  (∑ i ∈ Rset G C l, ∑ j ∈ Rset G C l, 2 * (star (u i) ⬝ᵥ Rvec C Mo i j (Tp N y w j)).re)
  - ∑ s ∈ res G C,
      (2 / (N.lamS s * N.α s l) * qsq C.K N.bas N.Q (fun x => ∑ i ∈ Rset G C l, Wu C Mo i s u x)
        + 1 / (N.lamV s * N.α s l) * qsq C.K N.bas (N.Q - 1) (fun x => ∑ i ∈ Rset G C l, Ou C Mo i s u x))

/-- Amount 7, own rows with the ports of near blocks. -/
def amt7 (N : Num G C) (Mo : Model) (l : ℤ) (η : Fin N.ne → ℝ) (u : UVec C) : ℝ :=
  ∑ i ∈ Rset G C l,
    ∑ g ∈ (Blocks G).filter (fun g => g ≠ l ∧ Sees G C Mo i g ∧ N.near l g = true),
      2 * (star (u i) ⬝ᵥ
        ((∑ j ∈ Rset G C g, Rvec C Mo i j (Pp N η j)) + N.M i g *ᵥ (N.ρ i *ᵥ fun k => (η k : ℂ)))).re

/-- `z_i` of amount 8: a row `i` of block `g` against the modes of block `l`. -/
def zRow (N : Num G C) (Mo : Model) (l g : ℤ) (i : Label) (y : YVec N) (w : WVec N) (η : Fin N.ne → ℝ) :
    Fin (C.nt i) → ℂ :=
  (∑ j ∈ Rset G C l, Rvec C Mo i j (Tp N y w j))
  - if N.near g l = true then
      (∑ j ∈ Rset G C l, Rvec C Mo i j (Pp N η j)) + N.M i l *ᵥ (N.ρ i *ᵥ fun k => (η k : ℂ))
    else 0

/-- Amount 8, rows of other blocks with own modes. -/
def amt8 (N : Num G C) (Mo : Model) (l : ℤ) (y : YVec N) (w : WVec N) (η : Fin N.ne → ℝ) : ℝ :=
  -(∑ g ∈ (Blocks G).filter (fun g => g ≠ l), ∑ i ∈ (Rset G C g).filter (fun i => Sees G C Mo i l),
      qf (N.M i l)⁻¹ (zRow N Mo l g i y w η))

/-- Amount 9, the squares of the band. -/
def amt9 (N : Num G C) (Mo : Model) (l : ℤ) (w : WVec N) (u : UVec C) : ℝ :=
  -(∑ b ∈ band G C Mo,
      (1 / (C.K.rlow * N.Λb b * N.α b l)
          * psq C.K N.bas N.Q (fun x => PiB N Mo l b w x + RrB G C Mo l b u x)
        + 1 / (C.K.rlow * N.Λb b * N.α b l * (1 - N.θB))
          * qsq C.K N.bas N.Q (RrB G C Mo l b u)))

/-- `Z_j = Σ_c (½κ_c X_{c,j} + ζ_c Ξ_{c,j})`. -/
def Zj (N : Num G C) (κ ζ : Fin G.nh → ℝ) (j : Label) (x : Pos) : Fam :=
  ∑ c, (((κ c / 2 : ℝ) : ℂ) • N.Xst c j x + (ζ c : ℂ) • G.Ξ c j x)

/-- Amount 10, the holds. -/
def amt10 (N : Num G C) (l : ℤ) (y : YVec N) (w : WVec N) (κ ζ : Fin G.nh → ℝ) (u : UVec C) : ℝ :=
  ∑ j ∈ Rset G C l,
    (2 * (∫ x, ⟪(Tp N y w j).s x, Zj N κ ζ j x⟫_ℂ ∂C.K.mu).re
      - 1 / N.γ j * qsq C.K N.bas N.Q (fun x => C.K.rhat x.1 • Zj N κ ζ j x)
      + 2 * ∑ c, κ c * (∫ x, ⟪phi C j u x, N.bst c j x⟫_ℂ ∂C.K.mu).re)

/-- **`𝓔_l`**, the sum of the ten amounts. -/
def calE (N : Num G C) (Mo : Model) (l : ℤ) (y : YVec N) (w : WVec N) (κ ζ : Fin G.nh → ℝ)
    (η : Fin N.ne → ℝ) (u : UVec C) : ℝ :=
  amt1 N l y w η + amt2 N Mo l y w + amt3 N Mo l y w η + (amt4T N Mo l w + amt4B N Mo l w)
    + amt5 N Mo l y w u + amt6 N Mo l y w u + amt7 N Mo l η u + amt8 N Mo l y w η + amt9 N Mo l w u
    + amt10 N l y w κ ζ u

/-! ## The charges and `o_ι` -/

/-- The label `ι` of a field as a pair. -/
def lab (F : Pair (Pos × Ang)) (ι : Label) : Pair Pos := F.hat ι

/-- `Q[c](F) = ∫_K (c_ω|ω|² + c_s|s|² + c_v|v|²)`. -/
def Qc (K : Rect) (c : ℝ × ℝ × ℝ) (F : Pair Pos) : ℝ := qc K c F F

/-- The charges on `U_ι` (all labels). -/
def chU (N : Num G C) (ι : Label) : ℝ × ℝ × ℝ :=
  (2 * N.υ * N.eW ^ 2 + H2n N ι, 0, 2 * N.υ * N.eO ^ 2 + H3n N ι)

/-- The charges on `𝓡_ι` (all labels). -/
def chR (N : Num G C) (ι : Label) : ℝ × ℝ × ℝ :=
  (N.eS + H0 N ι, (gg N + H1 N ι) * N.L, (gg N + H1 N ι) / N.ℓ)

/-- The charges on `X_j`, from the model errors. -/
def chX1 (N : Num G C) (j : Label) : ℝ × ℝ × ℝ :=
  (2 * N.eS + 2 * H0 N j, (gg N + H1 N j) * (N.L + N.ℓ), 2 * (gg N + H1 N j) / N.L)

/-- The charges on `X_j`, from the off labels. -/
def chX2 (N : Num G C) (Mo : Model) (j : Label) : ℝ × ℝ × ℝ :=
  ∑ d ∈ Dl G Mo j.2, (N.β0 * N.Sd d, N.β0 * N.κd d * N.Gd d * N.ℓ / 2, N.β0 * N.κd d * N.Gd d / (2 * N.ℓ))

/-- The charges on an off label from the matrix part (step 10); 0 for `|l| ≤ lmax`. -/
def chO (N : Num G C) (Mo : Model) (ι : Label) : ℝ × ℝ × ℝ :=
  if (G.lmax : ℤ) < |ι.2| then
    ∑ d ∈ (Shifts Mo).filter (fun d : ℕ => |ι.2| - (d : ℤ) ≤ (G.lmax : ℤ)),
      (N.Sd d / N.β0 + 2 * N.Υ * N.Wd d ^ 2, N.κd d * N.Gd d * N.ℓ / (2 * N.β0),
        N.κd d * N.Gd d / (2 * N.β0 * N.ℓ) + 2 * N.Υ * N.Od d ^ 2)
  else 0

/-- `ch₀, ch₁, ch₂` of the page. -/
def ch (N : Num G C) (Mo : Model) (ι : Label) : ℝ × ℝ × ℝ := chO N Mo ι + chR N ι + chU N ι

/-- The integrand of `o_ι` on the cell: `λ°, g₀°, g₁°` at the point, the charges, `γ_D` on `|l| ≤ l_b`. -/
def oDens (N : Num G C) (Mo : Model) (U : Fld) (ι : Label) (x : Pos) : ℝ :=
  offDens G.w N.lamP N.g0P N.g1P (fun _ => N.ℓ) (ch N Mo ι).1 ((ch N Mo ι).2.1 + N.γD * low N ι)
    (ch N Mo ι).2.2 U ι x

/-- `o_ι(U_ι)`. -/
def oCell (N : Num G C) (Mo : Model) (U : Fld) (ι : Label) : ℝ := ∫ x, oDens N Mo U ι x ∂C.K.mu

/-- `λ|ω|² + ½κ g₁(ℓ|s|² + |v|²/ℓ) + κ g₀|s||v|` at one point. -/
def restDens (lam g0 g1 : Pos → ℝ) (κ ℓ : ℝ) (F : Pair Pos) (x : Pos) : ℝ :=
  lam x * ‖curl (F.s x)‖ ^ 2 + κ * g1 x / 2 * (ℓ * ‖F.s x‖ ^ 2 + ‖F.v x‖ ^ 2 / ℓ)
    + κ * g0 x * ‖F.s x‖ * ‖F.v x‖

/-- Its integral over `K`: what step 4 takes from one label. -/
def restW (K : Rect) (lam g0 g1 : Pos → ℝ) (κ ℓ : ℝ) (F : Pair Pos) : ℝ :=
  ∫ x, restDens lam g0 g1 κ ℓ F x ∂K.mu

/-- `Rest_ι`, with the cell numbers and `κ₇` (resolved and band labels). -/
def restCell (N : Num G C) (F : Pair Pos) : ℝ :=
  restW C.K (fun _ => N.lam) (fun _ => N.g0) (fun _ => N.g1) N.κ7 N.ℓ F

/-- `Rest°_ι`, with the bounds at the point and `κ°` (off labels). -/
def restPoint (N : Num G C) (F : Pair Pos) : ℝ := restW C.K N.lamP N.g0P N.g1P κo N.ℓ F

/-! ## The pieces of the potential -/

/-- `X`, `Y` and `𝓡 = U − X`, as functions on `K × Ang`. -/
def Xf (N : Num G C) (w : WVec N) : Pair (Pos × Ang) := trigPair (res G C) (Xp N w)
def Yf (N : Num G C) (y : YVec N) : Pair (Pos × Ang) := trigPair (res G C) (Yp N y)
def Rf (N : Num G C) (U : Fld) (w : WVec N) : Pair (Pos × Ang) := U.pair - Xf N w

/-- `U_j^⊥`: `s^⊥ = P_⊥ s_j`, `v^⊥ = P′_⊥ v_j`. -/
def perpPair (N : Num G C) (U : Fld) (j : Label) : Pair Pos :=
  ⟨perp C.K N.bas N.Q (hat U.s j), perp C.K N.bas (N.Q - 1) (hat U.v j)⟩

/-- `(s_B, A_a(X)) + ½ (v_B, D_a(X))`. -/
def pterm (C : CellSpec) (Mo : Model) (B : Pair Pos) (a : Label) (F : Pair Pos) : ℂ :=
  ipK C.K B.s (Aa C Mo a F) + (1 / 2 : ℂ) * ipK C.K B.v (Da C Mo a F)

/-- `PT`: the part of `2𝒫(X, 𝓡)` with the tails `U^⊥` of resolved targets. -/
def PT (N : Num G C) (Mo : Model) (U : Fld) (w : WVec N) : ℝ :=
  2 * (∑ j ∈ res G C, ∑ a ∈ Mo.harm,
    if j + a ∈ res G C then pterm C Mo (perpPair N U (j + a)) a (Xp N w j) else 0).re

/-- `PB`: the part with band targets. -/
def PB (N : Num G C) (Mo : Model) (U : Fld) (w : WVec N) : ℝ :=
  2 * (∑ j ∈ res G C, ∑ a ∈ Mo.harm,
    if j + a ∈ band G C Mo then pterm C Mo (lab U.pair (j + a)) a (Xp N w j) else 0).re

/-- `PO`: the part with off targets. -/
def PO (N : Num G C) (Mo : Model) (U : Fld) (w : WVec N) : ℝ :=
  2 * (∑ j ∈ res G C, ∑ a ∈ Mo.harm,
    if j + a ∉ res G C ∧ j + a ∉ band G C Mo then pterm C Mo (lab U.pair (j + a)) a (Xp N w j) else 0).re

/-! ## The pieces of the rows -/

/-- `FR(S) = 2 Re Σ_i Σ_{s ∈ S, i − s ∈ harm} [(W_{is}u_i, ω_s) + (O_{is}u_i, v_s)]`. -/
def FR (G : Globals) (C : CellSpec) (Mo : Model) (S : Label → Prop) [DecidablePred S] (U : Fld) (u : UVec C) : ℝ :=
  2 * (∑ i ∈ res G C, ∑ a ∈ Mo.harm,
    if S (i - a) then
      ipK C.K (Wu C Mo i (i - a) u) (fun x => curl (hat U.s (i - a) x))
        + ipK C.K (Ou C Mo i (i - a) u) (hat U.v (i - a))
    else 0).re

def FRres (G : Globals) (C : CellSpec) (Mo : Model) (U : Fld) (u : UVec C) : ℝ :=
  FR G C Mo (fun s => s ∈ res G C) U u
def FRband (G : Globals) (C : CellSpec) (Mo : Model) (U : Fld) (u : UVec C) : ℝ :=
  FR G C Mo (fun s => s ∈ band G C Mo) U u
def FRoff (G : Globals) (C : CellSpec) (Mo : Model) (U : Fld) (u : UVec C) : ℝ :=
  FR G C Mo (fun s => s ∉ res G C ∧ s ∉ band G C Mo) U u

/-- `ER = 2 Re ∫ φ̄·(ω × δW + δO × v)`, `φ` with the parts `φ_i`. -/
def ER (G : Globals) (C : CellSpec) (P : Profile) (Mo : Model) (U : Fld) (u : UVec C) : ℝ :=
  2 * (∫ p, ⟪trig (res G C) (fun i => phi C i u) p,
    vcross (curl (U.s p)) (dW P Mo p) + vcross (dO P Mo p) (U.v p)⟫_ℂ ∂muT C.K.set).re

/-- `QR = 2 Re Σ_i ∫ φ̄_i·i(ω_i^tr − ω_i) v_i`. -/
def QR (N : Num G C) (U : Fld) (u : UVec C) : ℝ :=
  2 * ∑ i ∈ res G C,
    (∫ x, ⟪phi C i u x, (Complex.I * ((trueFreq G i - modelFreq N i : ℝ) : ℂ)) • hat U.v i x⟫_ℂ ∂C.K.mu).re

/-- `BR = 2 Re Σ_i Σ_c κ_c ∫ φ̄_i·b_{c,i}`. -/
def BR (G : Globals) (C : CellSpec) (u : UVec C) : ℝ :=
  2 * ∑ i ∈ res G C, ∑ c, G.κ c * (∫ x, ⟪phi C i u x, hat (G.b c) i x⟫_ℂ ∂C.K.mu).re

end

end Common.CellForm
