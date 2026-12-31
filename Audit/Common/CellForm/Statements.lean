import Audit.Common.CellForm.Formula

/-!
# The statements of twelve theorems of `Common/CellForm.md`

Each `…_statement` is a `Prop` that says what the theorem `Common.CellForm.<name>` proves. The proofs stand in the files
`Proof….lean` of this folder; `theorem Common.CellForm.<name> : <name>_statement` is the whole claim.

(`constants`, step 1 (a) to (e), has its statement and proof in `Constants.lean`.)

The theorem of the page is `leaves_below_form_statement`. The other eleven cut its proof: each is an inequality or an
identity about the actual pieces of `J_K`.
-/

namespace Common.CellForm

open MeasureTheory Set Matrix
open scoped ComplexConjugate InnerProductSpace

noncomputable section

/-- **Steps 1 (f), (g) and 2.** (a) Parseval over both angles, on any region. On a cell: (b) the sums of `J_K`
converge; (c) identity (1) of step 2; (d) the label formulas for `𝒫(X, ·)` and for two finite families; (e) the
labels of `𝓡 = U − X`, and `2𝒫(X, 𝓡)` cut by the target.

In (c) `S` symmetric is asked, because `Standing` does not contain it. The page has it: `S` is the symmetric part of a
gradient (section 1) and (H3) says so again; `H3true.pointwise` supplies it. Without it (c) is false: take a zero model, a profile
that is 0 except for a constant antisymmetric `S`, and `U`, `X` with `Re ∫ ω_X* S ω_U ≠ 0`. Then `𝒫_tr(U, U)`, `δ𝒫(X, X)` and
`𝒫_tr(𝓡, 𝓡)` are 0, but `δ𝒫(X, 𝓡)` is not. -/
def splitting_statement : Prop :=
  -- (a)
  (∀ A : Set Pos, MeasurableSet A → (∀ x ∈ A, 0 ≤ x.1) →
    ∀ (α : Type) [Fintype α] (F H : Pos × Ang → EuclideanSpace ℂ α), MemLp F 2 (muT A) → MemLp H 2 (muT A) →
      (∀ ι, MemLp (hat F ι) 2 (muA A)) ∧
      HasSum (fun ι : Label => ∫ x, ⟪hat F ι x, hat H ι x⟫_ℂ ∂muA A) (∫ p, ⟪F p, H p⟫_ℂ ∂muT A) ∧
      (Summable fun ι : Label => ∫ x, ‖hat F ι x‖ * ‖hat H ι x‖ ∂muA A) ∧
      ∀ᵐ x ∂muA A, HasSum (fun ι : Label => ⟪hat F ι x, hat H ι x⟫_ℂ)
        (∫ θ, ⟪F (x, θ), H (x, θ)⟫_ℂ ∂angVol)) ∧
  ∀ (G : Globals) (C : CellSpec) (N : Num G C) (U : Fld) (P : Profile) (Mo : Model), Standing N U P Mo →
    (∀ c, MemLp (G.b c) 2 (muT C.K.set)) → (∀ c, MemLp (G.g c) 2 (muT C.K.set)) → XiOk G C →
    -- (b)
    (QFinite G C.K.set U P ∧ HoldFinite G C.K.set U) ∧
    -- (c)
    ((∀ᵐ p ∂muT C.K.set, (P.S p).IsSymm) → ∀ w : WVec N,
      (PInt Mo.Sm Mo.Gm C.K.set (Xf N w) (Xf N w) ∧ PInt Mo.Sm Mo.Gm C.K.set (Xf N w) (Rf N U w) ∧
        PInt (dS P Mo) (dG P Mo) C.K.set (Xf N w) (Xf N w) ∧
        PInt (dS P Mo) (dG P Mo) C.K.set (Xf N w) (Rf N U w) ∧ PInt P.cS P.cG C.K.set (Rf N U w) (Rf N U w)) ∧
      Ptr P C.K.set U.pair U.pair
        = Pm Mo C.K.set (Xf N w) (Xf N w) + 2 * Pm Mo C.K.set (Xf N w) (Rf N U w)
          + Pd P Mo C.K.set (Xf N w) (Xf N w) + 2 * Pd P Mo C.K.set (Xf N w) (Rf N U w)
          + Ptr P C.K.set (Rf N U w) (Rf N U w)) ∧
    -- (d)
    (∀ (w : WVec N) (B : Pair (Pos × Ang)), B.Sq C.K.set →
      PInt Mo.Sm Mo.Gm C.K.set (Xf N w) B ∧
      2 * Pm Mo C.K.set (Xf N w) B
        = 2 * (∑ j ∈ res G C, ∑ a ∈ Mo.harm, pterm C Mo (lab B (j + a)) a (Xp N w j)).re) ∧
    (∀ (s₁ s₂ : Finset Label) (F H : Label → Pair Pos),
      (∀ j, MemLp (F j).s 2 C.K.mu ∧ MemLp (F j).v 2 C.K.mu) →
      (∀ j, MemLp (H j).s 2 C.K.mu ∧ MemLp (H j).v 2 C.K.mu) →
      Pm Mo C.K.set (trigPair s₁ F) (trigPair s₂ H)
        = (∑ i ∈ s₁, ∑ j ∈ s₂, ∫ x, potDens (Mo.S (i - j) x) (Mo.G (i - j) x)
            ((F i).s x) ((F i).v x) ((H j).s x) ((H j).v x) ∂C.K.mu).re) ∧
    -- (e)
    (∀ t : (j : Label) → Unk N j, RepCoeff N U t →
      (∀ j ∈ res G C, ∀ᵐ x ∂C.K.mu,
        hat (Rf N U (wof N t)).s j x = (Yp N (yof N t) j).s x + (perpPair N U j).s x ∧
        hat (Rf N U (wof N t)).v j x = (Yp N (yof N t) j).v x + (perpPair N U j).v x) ∧
      (∀ ι ∉ res G C, ∀ᵐ x ∂C.K.mu,
        hat (Rf N U (wof N t)).s ι x = hat U.s ι x ∧ hat (Rf N U (wof N t)).v ι x = hat U.v ι x) ∧
      2 * Pm Mo C.K.set (Xf N (wof N t)) (Rf N U (wof N t))
        = 2 * Pm Mo C.K.set (Xf N (wof N t)) (Yf N (yof N t))
          + PT N Mo U (wof N t) + PB N Mo U (wof N t) + PO N Mo U (wof N t))

/-- **Step 3.** Each row square lies above its linear form in the multipliers, and the couplings of the rows are
cut by the label (`FR` on resolved, band and off labels), the model errors (`ER`, `QR`) and `b` (`BR`). -/
def rows_statement : Prop :=
  ∀ (G : Globals) (C : CellSpec) (N : Num G C) (U : Fld) (P : Profile) (Mo : Model), Standing N U P Mo →
    Tests G C → (∀ ι ∈ res G C, 0 < C.τ ι) → (∀ ι ∈ res G C, MemLp (C.gradp ι) 2 C.K.mu) →
    (∀ c, MemLp (G.b c) 2 (muT C.K.set)) →
    ∀ t : (j : Label) → Unk N j, RepCoeff N U t → RepRow N U t →
      RowFinite G C U P ∧
      ∀ u : UVec C,
        (∑ i ∈ res G C,
            (2 * (star (u i) ⬝ᵥ rowMat N i *ᵥ toTilde N i (unk N i (yof N t i) (wof N t i))).re
              - 1 / C.τ i * phiSq C i u))
          + FRres G C Mo U u + FRband G C Mo U u + FRoff G C Mo U u + ER G C P Mo U u + QR N U u + BR G C u
          ≤ Rows G C U P ∧
        ∀ i ∈ res G C, ∀ s ∈ res G C,
          ipK C.K (Wu C Mo i s u) (fun x => curl (hat U.s s x)) + ipK C.K (Ou C Mo i s u) (hat U.v s)
            = star (u i) ⬝ᵥ Rvec C Mo i s (Tp N (yof N t) (wof N t) s)
              + (ipK C.K (Wu C Mo i s u) (fun x => curl ((perpPair N U s).s x))
                + ipK C.K (Ou C Mo i s u) (perpPair N U s).v)

/-- **Step 4.** One inequality for the potential of any square-integrable pair `(s, v)`, all labels at once. The cell
numbers are used on resolved and band labels, the bounds at the point on off labels. -/
def remainder_statement : Prop :=
  ∀ (G : Globals) (C : CellSpec) (N : Num G C) (U : Fld) (P : Profile) (Mo : Model), Standing N U P Mo →
    H3true N P → H3point N P → 0 < N.ℓ →
    ∀ R : Pair (Pos × Ang), R.Sq C.K.set →
      PInt P.cS P.cG C.K.set R R ∧
      (∀ ι ∈ res G C ∪ band G C Mo,
        Integrable (restDens (fun _ => N.lam) (fun _ => N.g0) (fun _ => N.g1) N.κ7 N.ℓ (lab R ι)) C.K.mu) ∧
      (∀ ι ∈ offSet G C Mo, Integrable (restDens N.lamP N.g0P N.g1P κo N.ℓ (lab R ι)) C.K.mu) ∧
      (Summable fun ι : offSet G C Mo => restPoint N (lab R ι)) ∧
      -(∑ ι ∈ res G C, restCell N (lab R ι)) - (∑ ι ∈ band G C Mo, restCell N (lab R ι))
          - (∑' ι : offSet G C Mo, restPoint N (lab R ι))
        ≤ Ptr P C.K.set R R

/-- **Steps 0 and 5.** The own terms of a resolved label pay for its tail and leave free squares.
`𝓡_j = Y_j + U_j^⊥`. -/
def own_terms_statement : Prop :=
  ∀ (G : Globals) (C : CellSpec) (N : Num G C) (U : Fld) (P : Profile) (Mo : Model), Standing N U P Mo →
    ∀ t : (j : Label) → Unk N j, RepCoeff N U t → RepEnergy N U t → H2 N Mo → H6a N → H7 N →
    0 < N.ℓ → 0 ≤ N.κ7 → 0 ≤ N.g0 →
    ∀ j ∈ res G C,
      qf ((N.e j : ℂ) • N.Em j + (N.eω j : ℂ) • N.Eωm j - (N.avK j : ℂ) • N.Tm j)
          (toTilde N j (unk N j (yof N t j) (wof N t j)))
        + qc C.K (N.aω j, N.aS j, N.aV j) (Xp N (wof N t) j) (Xp N (wof N t) j)
        + 2 * qc C.K (N.aω j, N.aS j, N.aV j) (Xp N (wof N t) j) (Yp N (yof N t) j)
        + 2 * qc C.K (N.aω j, N.aS j, N.aV j) (Xp N (wof N t) j) (perpPair N U j)
        - N.Aω j * nsq C.K (fun x => curl ((Yp N (yof N t) j).s x))
        - N.As j * nsq C.K (Yp N (yof N t) j).s
        - N.Av j * nsq C.K (Yp N (yof N t) j).v
        + (N.βs j + N.lamS j + N.γ j) * nsq C.K (perpPair N U j).s
        + (N.βv j + N.lamV j) * nsq C.K (perpPair N U j).v
      ≤ (∫ x, ownDens G.w U j x ∂C.K.mu) - Qc C.K (chU N j) (lab U.pair j)
        - N.υf j * N.δf j ^ 2 * (∫ x, ‖hat U.v j x‖ ^ 2 ∂C.K.mu)
        - N.γo * low N j * (∫ x, ‖hat U.s j x‖ ^ 2 ∂C.K.mu)
        - Qc C.K (chR N j) (Yp N (yof N t) j + perpPair N U j)
        - restCell N (Yp N (yof N t) j + perpPair N U j)

/-- **Step 6.** The matrix part against the tails of resolved labels: amount 4, paid by `β_s`, `β_v`. -/
def potential_tails_statement : Prop :=
  ∀ (G : Globals) (C : CellSpec) (N : Num G C) (U : Fld) (P : Profile) (Mo : Model), Standing N U P Mo →
    ∀ t : (j : Label) → Unk N j, RepCoeff N U t → H7 N → H9 N Mo →
      (∑ l ∈ Blocks G, amt4T N Mo l (wof N t))
        - (∑ j ∈ res G C, (N.βs j * nsq C.K (perpPair N U j).s + N.βv j * nsq C.K (perpPair N U j).v))
      ≤ PT N Mo U (wof N t)
        + 2 * ∑ j ∈ res G C, qc C.K (N.aω j, N.aS j, N.aV j) (Xp N (wof N t) j) (perpPair N U j)

/-- **Step 7.** Different blocks: what each block pays for the coupling that no matrix contains. No field is
needed: `y`, `w`, `η` are any vectors. -/
def different_blocks_statement : Prop :=
  ∀ (G : Globals) (C : CellSpec) (N : Num G C) (Mo : Model), H1box N → Mo.Good C.K.set →
    H3shift N Mo → H8 N Mo →
    ∀ (y : YVec N) (w : WVec N) (η : Fin N.ne → ℝ),
      (∑ l ∈ Blocks G, (amt2 N Mo l y w + amt3 N Mo l y w η
        - (∑ j ∈ Rset G C l, qc C.K (N.y0 j, N.y1 j, N.y2 j) (Tp N y w j) (Tp N y w j))
        + 2 * (∑ j ∈ Rset G C l, qc C.K (N.yn0 j, N.yn1 j, N.yn2 j) (Tp N y w j) (Pp N η j))
        - (∑ j ∈ Rset G C l, qc C.K (N.yn0 j, N.yn1 j, N.yn2 j) (Pp N η j) (Pp N η j))
        - (∑ j ∈ Rset G C l, qc C.K (N.y0 j, N.y1 j, N.y2 j) (Yp N y j) (Yp N y j))))
      ≤ Pm Mo C.K.set (Xf N w) (Xf N w) + 2 * Pm Mo C.K.set (Xf N w) (Yf N y)

/-- **Step 8.** The rows of one block against the resolved labels of all blocks: amounts 5 to 8. -/
def rows_and_blocks_statement : Prop :=
  ∀ (G : Globals) (C : CellSpec) (N : Num G C) (U : Fld) (P : Profile) (Mo : Model), Standing N U P Mo →
    Tests G C → ∀ t : (j : Label) → Unk N j, RepCoeff N U t → H7 N → H9 N Mo → H12 N Mo →
    ∀ (η : Fin N.ne → ℝ) (u : UVec C),
      (∑ l ∈ Blocks G, (amt6 N Mo l (yof N t) (wof N t) u + amt7 N Mo l η u
          + amt8 N Mo l (yof N t) (wof N t) η - amtM N Mo l u))
        - (∑ s ∈ res G C, (N.lamS s * nsq C.K (perpPair N U s).s + N.lamV s * nsq C.K (perpPair N U s).v))
      ≤ FRres G C Mo U u

/-- **Step 9.** The band labels, with their own terms, their charges, and their couplings: amounts 4 and 9. -/
def band_labels_statement : Prop :=
  ∀ (G : Globals) (C : CellSpec) (N : Num G C) (U : Fld) (P : Profile) (Mo : Model), Standing N U P Mo →
    Tests G C → H2 N Mo → H9 N Mo → H10 N Mo → 0 < N.ℓ → 0 ≤ N.κ7 → 0 ≤ N.g0 →
    ∀ (w : WVec N) (u : UVec C),
      (∑ l ∈ Blocks G, (amt4B N Mo l w + amt9 N Mo l w u))
      ≤ (∑ b ∈ band G C Mo,
          ((∫ x, ownDens G.w U b x ∂C.K.mu) - Qc C.K (chU N b) (lab U.pair b)
            - N.γo * low N b * (∫ x, ‖hat U.s b x‖ ^ 2 ∂C.K.mu) - Qc C.K (chR N b) (lab U.pair b)
            - restCell N (lab U.pair b)))
        + PB N Mo U w + FRband G C Mo U u

/-- **Step 10.** All other labels, infinitely many: what they and the matrix part pay for their coupling. -/
def off_labels_statement : Prop :=
  ∀ (G : Globals) (C : CellSpec) (N : Num G C) (U : Fld) (P : Profile) (Mo : Model), Standing N U P Mo →
    Tests G C → H3shift N Mo → 0 < N.β0 → 0 < N.Υ → 0 < N.ℓ →
    ∀ (w : WVec N) (u : UVec C),
      (Summable fun ι : offSet G C Mo => Qc C.K (chO N Mo ι) (lab U.pair ι)) ∧
      -(∑ j ∈ res G C, Qc C.K (chX2 N Mo j) (Xp N w j))
          - (∑ i ∈ res G C, (Dl G Mo i.2).card / N.Υ * phiSq C i u)
          - (∑' ι : offSet G C Mo, Qc C.K (chO N Mo ι) (lab U.pair ι))
        ≤ PO N Mo U w + FRoff G C Mo U u

/-- **Step 11.** The true profile in place of its model, also with the long part; the frequency.
`𝓡 = U − X`. -/
def model_errors_statement : Prop :=
  ∀ (G : Globals) (C : CellSpec) (N : Num G C) (U : Fld) (P : Profile) (Mo : Model), Standing N U P Mo →
    H4 N P Mo → Tests G C → FreeFor2 N.L N.eG N.eG' → FreeFor2 N.β' N.eS' N.eG' → FreeFor2 N.υ N.eW N.eO →
    FreeFor2 N.υL N.eW' N.eO' → FreeFor2 N.υH N.eW' N.eO' → H6freq N → 0 < N.ℓ →
    ∀ (w : WVec N) (u : UVec C),
      (Summable fun ι : Label => Qc C.K (chR N ι) (lab (Rf N U w) ι)) ∧
      (Summable fun ι : Label => Qc C.K (chU N ι) (lab U.pair ι)) ∧
      -(∑ j ∈ res G C, Qc C.K (chX1 N j) (Xp N w j))
          - (∑' ι : Label, Qc C.K (chR N ι) (lab (Rf N U w) ι))
          - (∑' ι : Label, Qc C.K (chU N ι) (lab U.pair ι))
          - (∑ i ∈ res G C, N.υf i * N.δf i ^ 2 * (∫ x, ‖hat U.v i x‖ ^ 2 ∂C.K.mu))
          - (∑ i ∈ res G C, (1 / N.υ + 1 / N.υf i + H4n N i) * phiSq C i u)
        ≤ Pd P Mo C.K.set (Xf N w) (Xf N w) + 2 * Pd P Mo C.K.set (Xf N w) (Rf N U w)
          + ER G C P Mo U u + QR N U u

/-- **Step 12.** The holds and their errors: amount 10. -/
def holds_statement : Prop :=
  ∀ (G : Globals) (C : CellSpec) (N : Num G C) (U : Fld) (P : Profile) (Mo : Model), Standing N U P Mo →
    Tests G C → H5 N → FreeFor N.γo N.eX → FreeFor N.γD N.xD → FreeFor N.υb N.eb →
    ∀ t : (j : Label) → Unk N j, RepCoeff N U t → ∀ u : UVec C,
      (Summable fun ι : offSet G C Mo => low N ι * ∫ x, ‖hat U.s ι x‖ ^ 2 ∂C.K.mu) ∧
      (∑ l ∈ Blocks G, amt10 N l (yof N t) (wof N t) G.κ G.ζ u)
          - (∑ j ∈ res G C, N.γ j * nsq C.K (perpPair N U j).s)
          - N.γo * (∑ ι ∈ res G C ∪ band G C Mo, low N ι * ∫ x, ‖hat U.s ι x‖ ^ 2 ∂C.K.mu)
          - N.γD * (∑' ι : offSet G C Mo, low N ι * ∫ x, ‖hat U.s ι x‖ ^ 2 ∂C.K.mu)
          - (∑ i ∈ res G C, low N i / N.υb * phiSq C i u)
          - holdTail N
        ≤ Holds G C.K.set U + BR G C u

/-- **Steps 0 and 13, the theorem of section 5, and the consequence for the leaves.**

(a) the sums and integrals exist; (b) `J_K ≥ Σ_l 𝓔_l + Σ_off o_ι − (B_K + ¼Z_K)|κ|²` for all `u`, with `(y, w)` of
the field; (c) the same with `sup_u 𝓔_l` in each block, the supremum being bounded; (d) leaves without
`frequency_form`: `val l ≤ sup_u inf_y 𝓔_l` may stand in place of `𝓔_l`; (e) with `frequency_form`: a lower bound
`mm l u` of `𝓔_l` for all `y` may stand in place of `𝓔_l`, also with `sup_u mm l u`. -/
def leaves_below_form_statement : Prop :=
  ∀ (G : Globals) (C : CellSpec) (N : Num G C) (U : Fld) (P : Profile) (Mo : Model)
    (t : (j : Label) → Unk N j), CellHyps N U P Mo t →
    let y := yof N t
    let w := wof N t
    let rest := (∑' ι : offSet G C Mo, oCell N Mo U ι) - holdTail N
    -- (a)
    (QFinite G C.K.set U P ∧ HoldFinite G C.K.set U ∧ RowFinite G C U P ∧
      (∀ ι ∈ offSet G C Mo, Integrable (oDens N Mo U ι) C.K.mu) ∧
      Summable (fun ι : offSet G C Mo => oCell N Mo U ι)) ∧
    -- (b)
    (∀ (η : Fin N.ne → ℝ) (u : UVec C),
      (∑ l ∈ Blocks G, calE N Mo l y w G.κ G.ζ η u) + rest ≤ JK G C U P) ∧
    -- (c)
    (∀ η : Fin N.ne → ℝ,
      (∀ l ∈ Blocks G, BddAbove (Set.range fun u => calE N Mo l y w G.κ G.ζ η u)) ∧
      (∑ l ∈ Blocks G, ⨆ u, calE N Mo l y w G.κ G.ζ η u) + rest ≤ JK G C U P) ∧
    -- (d)
    (∀ (η : Fin N.ne → ℝ) (val : ℤ → ℝ),
      (∀ l ∈ Blocks G, ∀ ε > 0, ∃ u, ∀ y' : YVec N, val l - ε ≤ calE N Mo l y' w G.κ G.ζ η u) →
      (∑ l ∈ Blocks G, val l) + rest ≤ JK G C U P) ∧
    -- (e)
    (∀ (η : Fin N.ne → ℝ) (mm : ℤ → UVec C → ℝ),
      (∀ l ∈ Blocks G, ∀ (y' : YVec N) (u : UVec C), mm l u ≤ calE N Mo l y' w G.κ G.ζ η u) →
      (∀ u, (∑ l ∈ Blocks G, mm l u) + rest ≤ JK G C U P) ∧
      (∀ l ∈ Blocks G, BddAbove (Set.range (mm l))) ∧
      (∑ l ∈ Blocks G, ⨆ u, mm l u) + rest ≤ JK G C U P)

end

end Common.CellForm
