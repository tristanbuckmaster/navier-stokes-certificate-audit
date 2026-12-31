import Audit.Common.CellForm.ProofSplitting
import Audit.Common.CellForm.ProofRows
import Audit.Common.CellForm.ProofRemainder
import Audit.Common.CellForm.ProofOwnTerms
import Audit.Common.CellForm.ProofPotentialTails
import Audit.Common.CellForm.ProofDifferentBlocks
import Audit.Common.CellForm.ProofRowsAndBlocks
import Audit.Common.CellForm.ProofBandLabels
import Audit.Common.CellForm.ProofOffLabels
import Audit.Common.CellForm.ProofModelErrors
import Audit.Common.CellForm.ProofHolds

/-!
# Steps 0 and 13: `leaves_below_form`

`theorem Common.CellForm.leaves_below_form : leaves_below_form_statement`.

The eleven theorems of the steps are added. Every charge cancels:

* `β_s`, `λ_s`, `γ` on `‖s^⊥‖²` and `β_v`, `λ_v` on `‖v^⊥‖²`: `own_terms` gives them; `potential_tails`,
  `rows_and_blocks` and `holds` take them.
* `q[a](X, U^⊥)`: `own_terms` gives it, `potential_tails` takes it.
* `FR` on resolved and band labels, `ER`, `QR`, `BR`: `rows` takes them; `rows_and_blocks`, `band_labels`,
  `model_errors`, `holds` give them. `FR` on off labels and `PO`: `off_labels`.
* `x` on `X`: it pays for `chX1` (`model_errors`) and `chX2` (`off_labels`), by the first three lines of (H6) for `x`.
* `υ_ι φ²`: it pays for `1/υ + 1/υ_f + H₄` (`model_errors`), `|D|/Υ` (`off_labels`) and `[low]/υ_b` (`holds`).
* The charges on resolved and band labels of the sums over all labels cancel; what is left on off labels is
  exactly what `o_ι` takes off.
-/

namespace Common.CellForm.Leaves

open MeasureTheory Set Matrix Finset Common.CellForm.Proj Common.CellForm.OwnTerms
open scoped ComplexConjugate InnerProductSpace

noncomputable section

variable {G : Globals} {C : CellSpec} {N : Num G C} {U : Fld} {P : Profile} {Mo : Model}

/-! ## The forms `q[c]` and `Rest` -/

lemma Qc_congr {K : Rect} (c : ℝ × ℝ × ℝ) {F F' : Pair Pos} (hs : F.s =ᵐ[K.mu] F'.s)
    (hv : F.v =ᵐ[K.mu] F'.v) : Qc K c F = Qc K c F' := by
  unfold Qc qc
  refine integral_congr_ae ?_
  filter_upwards [hs, hv] with x h1 h2
  rw [h1, h2]

lemma restDens_congr {K : Rect} (lam g0 g1 : Pos → ℝ) (κ ℓ : ℝ) {F F' : Pair Pos} (hs : F.s =ᵐ[K.mu] F'.s)
    (hv : F.v =ᵐ[K.mu] F'.v) : restDens lam g0 g1 κ ℓ F =ᵐ[K.mu] restDens lam g0 g1 κ ℓ F' := by
  filter_upwards [hs, hv] with x h1 h2
  simp only [restDens, h1, h2]

lemma restW_congr {K : Rect} (lam g0 g1 : Pos → ℝ) (κ ℓ : ℝ) {F F' : Pair Pos} (hs : F.s =ᵐ[K.mu] F'.s)
    (hv : F.v =ᵐ[K.mu] F'.v) : restW K lam g0 g1 κ ℓ F = restW K lam g0 g1 κ ℓ F' :=
  integral_congr_ae (restDens_congr lam g0 g1 κ ℓ hs hv)

lemma Qc_add {K : Rect} (c d : ℝ × ℝ × ℝ) {F : Pair Pos} (hF : L2 K F) :
    Qc K (c + d) F = Qc K c F + Qc K d F := by
  unfold Qc
  simp only [qc_qd]
  rw [← integral_add (integrable_qd c hF hF) (integrable_qd d hF hF)]
  congr 1; funext x
  simp only [qd, Prod.fst_add, Prod.snd_add]
  ring

lemma Qc_mono {K : Rect} {c d : ℝ × ℝ × ℝ} (h1 : c.1 ≤ d.1) (h2 : c.2.1 ≤ d.2.1) (h3 : c.2.2 ≤ d.2.2)
    {F : Pair Pos} (hF : L2 K F) : Qc K c F ≤ Qc K d F := by
  unfold Qc
  simp only [qc_qd]
  refine integral_mono (integrable_qd c hF hF) (integrable_qd d hF hF) fun x => ?_
  simp only [qd_self]
  have a := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖curl (F.s x)‖)
  have b := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖F.s x‖)
  have e := mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖F.v x‖)
  linarith

/-! ## Square-integrability -/

lemma L2_pairT (j : Label) (T : Unk N j) : L2 C.K (pairT N j T) :=
  ⟨Proj.memLp_mu_of_nu (Proj.memLp_sT C.K j T), Proj.memLp_mu_of_nu (Proj.memLp_vT C.K j T)⟩

lemma L2_lab (hU : Fld.Good G.m C.K.set U) (ι : Label) : L2 C.K (lab U.pair ι) :=
  ⟨Pars.memLp_hat hU.s2 ι, Pars.memLp_hat hU.v2 ι⟩

/-! ## Amounts 1, 2, 3 -/

lemma Tp_eq (y : YVec N) (w : WVec N) (j : Label) : Tp N y w j = Xp N w j + Yp N y j := by
  have es : (Tp N y w j).s = (Xp N w j + Yp N y j).s := funext fun x => by
    rw [Proj.Tp_s_eq]; exact add_comm _ _
  have ev : (Tp N y w j).v = (Xp N w j + Yp N y j).v := funext fun x => by
    rw [Proj.Tp_v_eq]; exact add_comm _ _
  show Pair.mk (Tp N y w j).s (Tp N y w j).v = Pair.mk (Xp N w j + Yp N y j).s (Xp N w j + Yp N y j).v
  rw [es, ev]

lemma qc_Tp (c : ℝ × ℝ × ℝ) (y : YVec N) (w : WVec N) (j : Label) :
    qc C.K c (Tp N y w j) (Tp N y w j)
      = qc C.K c (Xp N w j) (Xp N w j) + 2 * qc C.K c (Xp N w j) (Yp N y j)
        + qc C.K c (Yp N y j) (Yp N y j) := by
  rw [Tp_eq]
  exact qc_add_add c (L2_pairT _ _) (L2_pairT _ _)

/-- The terms of amount 1 with neither `x` nor `y` charges. -/
def own1 (N : Num G C) (y : YVec N) (w : WVec N) (j : Label) : ℝ :=
  qf ((N.e j : ℂ) • N.Em j + (N.eω j : ℂ) • N.Eωm j - (N.avK j : ℂ) • N.Tm j) (toTilde N j (unk N j (y j) (w j)))
    + qc C.K (N.aω j, N.aS j, N.aV j) (Xp N w j) (Xp N w j)
    + 2 * qc C.K (N.aω j, N.aS j, N.aV j) (Xp N w j) (Yp N y j)
    - N.Aω j * nsq C.K (fun x => curl ((Yp N y j).s x))
    - N.As j * nsq C.K (Yp N y j).s
    - N.Av j * nsq C.K (Yp N y j).v

lemma block_123 (l : ℤ) (y : YVec N) (w : WVec N) (η : Fin N.ne → ℝ) :
    amt1 N l y w η + amt2 N Mo l y w + amt3 N Mo l y w η
      = (∑ j ∈ Rset G C l, (own1 N y w j - qc C.K (N.xω j, N.xs j, N.xv j) (Xp N w j) (Xp N w j)))
        + (amt2 N Mo l y w + amt3 N Mo l y w η
          - (∑ j ∈ Rset G C l, qc C.K (N.y0 j, N.y1 j, N.y2 j) (Tp N y w j) (Tp N y w j))
          + 2 * (∑ j ∈ Rset G C l, qc C.K (N.yn0 j, N.yn1 j, N.yn2 j) (Tp N y w j) (Pp N η j))
          - (∑ j ∈ Rset G C l, qc C.K (N.yn0 j, N.yn1 j, N.yn2 j) (Pp N η j) (Pp N η j))
          - (∑ j ∈ Rset G C l, qc C.K (N.y0 j, N.y1 j, N.y2 j) (Yp N y j) (Yp N y j))) := by
  have h : amt1 N l y w η = ∑ j ∈ Rset G C l,
      ((own1 N y w j - qc C.K (N.xω j, N.xs j, N.xv j) (Xp N w j) (Xp N w j))
        - qc C.K (N.y0 j, N.y1 j, N.y2 j) (Tp N y w j) (Tp N y w j)
        + 2 * qc C.K (N.yn0 j, N.yn1 j, N.yn2 j) (Tp N y w j) (Pp N η j)
        - qc C.K (N.yn0 j, N.yn1 j, N.yn2 j) (Pp N η j) (Pp N η j)
        - qc C.K (N.y0 j, N.y1 j, N.y2 j) (Yp N y j) (Yp N y j)) := by
    unfold amt1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [qc_Tp]; unfold own1; ring
  rw [h]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-! ## Amount 5 -/

/-- One row of amount 5, without the matrices `M`. -/
def row5 (N : Num G C) (y : YVec N) (w : WVec N) (u : UVec C) (i : Label) : ℝ :=
  2 * (star (u i) ⬝ᵥ rowMat N i *ᵥ toTilde N i (unk N i (y i) (w i))).re
    - (1 / C.τ i + N.ups i) * qf (gram C i) (u i)

lemma amt5_eq (l : ℤ) (y : YVec N) (w : WVec N) (u : UVec C) :
    amt5 N Mo l y w u = (∑ i ∈ Rset G C l, row5 N y w u i) - amtM N Mo l u := rfl

lemma sum_calE (y : YVec N) (w : WVec N) (η : Fin N.ne → ℝ) (u : UVec C) :
    ∑ l ∈ Blocks G, calE N Mo l y w G.κ G.ζ η u
      = (∑ l ∈ Blocks G, (amt1 N l y w η + amt2 N Mo l y w + amt3 N Mo l y w η))
        + (∑ l ∈ Blocks G, amt4T N Mo l w)
        + (∑ l ∈ Blocks G, (amt4B N Mo l w + amt9 N Mo l w u))
        + (∑ i ∈ res G C, row5 N y w u i)
        + (∑ l ∈ Blocks G, (amt6 N Mo l y w u + amt7 N Mo l η u + amt8 N Mo l y w η - amtM N Mo l u))
        + (∑ l ∈ Blocks G, amt10 N l y w G.κ G.ζ u) := by
  rw [DB.sum_res (row5 N y w u)]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold calE
  rw [amt5_eq]
  ring

/-! ## The off labels -/

lemma oDens_eq (ι : Label) (x : Pos) :
    oDens N Mo U ι x
      = ownDens G.w U ι x - restDens N.lamP N.g0P N.g1P κo N.ℓ (lab U.pair ι) x
        - qd (ch N Mo ι) (lab U.pair ι) (lab U.pair ι) x - N.γD * (low N ι * ‖hat U.s ι x‖ ^ 2) := by
  simp only [oDens, offDens, ownDens, restDens, qd_self, lab, Pair.hat, Fld.pair]
  ring

lemma oCell_eq (hU : Fld.Good G.m C.K.set U) (ι : Label) (h1 : Integrable (ownDens G.w U ι) C.K.mu)
    (h2 : Integrable (restDens N.lamP N.g0P N.g1P κo N.ℓ (lab U.pair ι)) C.K.mu) :
    Integrable (oDens N Mo U ι) C.K.mu ∧
      oCell N Mo U ι = (∫ x, ownDens G.w U ι x ∂C.K.mu) - restPoint N (lab U.pair ι)
        - Qc C.K (ch N Mo ι) (lab U.pair ι) - N.γD * (low N ι * ∫ x, ‖hat U.s ι x‖ ^ 2 ∂C.K.mu) := by
  have h3 := integrable_qd (ch N Mo ι) (L2_lab hU ι) (L2_lab hU ι)
  have h4 : Integrable (fun x => N.γD * (low N ι * ‖hat U.s ι x‖ ^ 2)) C.K.mu :=
    ((integrable_sq (L2_lab hU ι).s).const_mul (low N ι)).const_mul N.γD
  have i12 := h1.sub h2
  have i123 := i12.sub h3
  have i := i123.sub h4
  have e : oDens N Mo U ι = fun x => ownDens G.w U ι x - restDens N.lamP N.g0P N.g1P κo N.ℓ (lab U.pair ι) x
      - qd (ch N Mo ι) (lab U.pair ι) (lab U.pair ι) x - N.γD * (low N ι * ‖hat U.s ι x‖ ^ 2) :=
    funext (oDens_eq ι)
  refine ⟨e ▸ i, ?_⟩
  have a : ∫ x, oDens N Mo U ι x ∂C.K.mu
      = (∫ x, ownDens G.w U ι x ∂C.K.mu) - (∫ x, restDens N.lamP N.g0P N.g1P κo N.ℓ (lab U.pair ι) x ∂C.K.mu)
        - (∫ x, qd (ch N Mo ι) (lab U.pair ι) (lab U.pair ι) x ∂C.K.mu)
        - ∫ x, N.γD * (low N ι * ‖hat U.s ι x‖ ^ 2) ∂C.K.mu := by
    have s1 := integral_sub h1 h2
    have s2 := integral_sub i12 h3
    have s3 := integral_sub i123 h4
    simp only [Pi.sub_apply] at s1 s2 s3
    rw [e, s3, s2, s1]
  unfold oCell
  rw [a, integral_const_mul, integral_const_mul]
  rfl

/-- The sum of `o_ι` over the off labels, cut in its parts. `𝓡 = U` on off labels. -/
lemma off_part {t : (j : Label) → Unk N j} (h : CellHyps N U P Mo t) :
    (∀ ι ∈ offSet G C Mo, Integrable (oDens N Mo U ι) C.K.mu) ∧
    Summable (fun ι : offSet G C Mo => oCell N Mo U ι) ∧
    ∑' ι : offSet G C Mo, oCell N Mo U ι
      = (∑' ι : offSet G C Mo, ∫ x, ownDens G.w U ι x ∂C.K.mu)
        - (∑' ι : offSet G C Mo, restPoint N (lab (Rf N U (wof N t)) ι))
        - (∑' ι : offSet G C Mo, Qc C.K (chO N Mo ι) (lab U.pair ι))
        - (∑' ι : offSet G C Mo, Qc C.K (chR N ι) (lab (Rf N U (wof N t)) ι))
        - (∑' ι : offSet G C Mo, Qc C.K (chU N ι) (lab U.pair ι))
        - N.γD * (∑' ι : offSet G C Mo, low N ι * ∫ x, ‖hat U.s ι x‖ ^ 2 ∂C.K.mu) := by
  have st := Alg.standing_of_cellHyps h
  have xi := Alg.XiOk_of_H5 h.h5
  obtain ⟨⟨hQ, _⟩, _, _, _, he⟩ := splitting.2 G C N U P Mo st h.h5.b_sq h.h5.g_sq xi
  obtain ⟨_, hoffR, _⟩ := he t h.rep.coeff
  have hR : (Rf N U (wof N t)).Sq C.K.set :=
    Split.sq_sub ⟨st.field.s2, st.field.v2⟩ (Split.sq_Xf N (wof N t))
  obtain ⟨_, _, hrint, hrsum, _⟩ := remainder G C N U P Mo st h.h3 h.h3p h.h11.ℓ_pos _ hR
  obtain ⟨hOsum, _⟩ := off_labels G C N U P Mo st h.tests h.h3s h.h11.β0_pos h.h11.Υ_pos h.h11.ℓ_pos
    (wof N t) 0
  obtain ⟨hRsum, hUsum, _⟩ := model_errors G C N U P Mo st h.h4 h.tests h.h11.L h.h11.β' h.h11.υ h.h11.υL
    h.h11.υH h.h6.freq h.h11.ℓ_pos (wof N t) 0
  obtain ⟨hlow, _⟩ := holds G C N U P Mo st h.tests h.h5 h.h11.γo h.h11.γD h.h11.υb t h.rep.coeff 0
  have own : Summable fun ι : Label => ∫ x, ownDens G.w U ι x ∂C.K.mu := hQ.own_sum
  -- `𝓡 = U` on off labels
  have eq : ∀ ι : offSet G C Mo,
      (lab (Rf N U (wof N t)) ι).s =ᵐ[C.K.mu] (lab U.pair ι).s ∧
      (lab (Rf N U (wof N t)) ι).v =ᵐ[C.K.mu] (lab U.pair ι).v := by
    intro ι
    have hι : (ι : Label) ∉ res G C := fun hc => ι.2 (by
      rw [Finset.coe_union]; exact Or.inl (Finset.mem_coe.2 hc))
    exact ⟨(hoffR ι hι).mono fun x hx => hx.1, (hoffR ι hι).mono fun x hx => hx.2⟩
  have cell : ∀ ι : offSet G C Mo, Integrable (oDens N Mo U ι) C.K.mu ∧
      oCell N Mo U ι = (∫ x, ownDens G.w U ι x ∂C.K.mu) - restPoint N (lab (Rf N U (wof N t)) ι)
        - Qc C.K (chO N Mo ι) (lab U.pair ι) - Qc C.K (chR N ι) (lab (Rf N U (wof N t)) ι)
        - Qc C.K (chU N ι) (lab U.pair ι)
        - N.γD * (low N ι * ∫ x, ‖hat U.s ι x‖ ^ 2 ∂C.K.mu) := by
    intro ι
    have i2 : Integrable (restDens N.lamP N.g0P N.g1P κo N.ℓ (lab U.pair ι)) C.K.mu :=
      (hrint ι ι.2).congr (restDens_congr _ _ _ _ _ (eq ι).1 (eq ι).2)
    obtain ⟨a, b⟩ := oCell_eq (N := N) (Mo := Mo) st.field (ι : Label) (hQ.own_int ι) i2
    refine ⟨a, ?_⟩
    have er : restPoint N (lab (Rf N U (wof N t)) ι) = restPoint N (lab U.pair ι) :=
      restW_congr _ _ _ _ _ (eq ι).1 (eq ι).2
    rw [b, er, Qc_congr (chR N ι) (eq ι).1 (eq ι).2]
    unfold ch
    rw [Qc_add _ _ (L2_lab st.field _), Qc_add _ _ (L2_lab st.field _)]
    ring
  have s1 := (own.subtype (offSet G C Mo)).hasSum
  have s2 := hrsum.hasSum
  have s3 := hOsum.hasSum
  have s4 := (hRsum.subtype (offSet G C Mo)).hasSum
  have s5 := (hUsum.subtype (offSet G C Mo)).hasSum
  have s6 := hlow.hasSum.mul_left N.γD
  have tot := (((((s1.sub s2).sub s3).sub s4).sub s5).sub s6).congr_fun fun ι => (cell ι).2
  exact ⟨fun ι hι => (cell ⟨ι, hι⟩).1, tot.summable, tot.tsum_eq⟩

/-! ## Step 13: the sum -/

/-- A sum over all labels: resolved, band and off. -/
lemma tsum_cut {f : Label → ℝ} (hf : Summable f) :
    ∑' ι : Label, f ι
      = (∑ ι ∈ res G C, f ι) + (∑ ι ∈ band G C Mo, f ι) + ∑' ι : offSet G C Mo, f ι := by
  have hd : Disjoint (res G C) (band G C Mo) :=
    Finset.disjoint_right.2 fun ι hι => (Finset.mem_filter.1 hι).2.1
  rw [← Finset.sum_union hd]
  exact (hf.sum_add_tsum_compl (s := res G C ∪ band G C Mo)).symm

/-- Conclusion (b) of the theorem. -/
theorem below {t : (j : Label) → Unk N j} (h : CellHyps N U P Mo t) (η : Fin N.ne → ℝ) (u : UVec C) :
    (∑ l ∈ Blocks G, calE N Mo l (yof N t) (wof N t) G.κ G.ζ η u)
      + ((∑' ι : offSet G C Mo, oCell N Mo U ι) - holdTail N) ≤ JK G C U P := by
  have st := Alg.standing_of_cellHyps h
  have xi := Alg.XiOk_of_H5 h.h5
  have hℓ := h.h11.ℓ_pos
  have hκ : 0 ≤ N.κ7 := (Real.sqrt_nonneg _).trans h.h3.kappa
  have hg0 := h.h3.g0_nonneg
  -- the eleven steps
  obtain ⟨⟨hQ, _⟩, hc, _, _, he⟩ := splitting.2 G C N U P Mo st h.h5.b_sq h.h5.g_sq xi
  obtain ⟨hres, hoffR, hPm⟩ := he t h.rep.coeff
  have hPtr := (hc (h.h3.pointwise.mono fun p hp => hp.1) (wof N t)).2
  have hR : (Rf N U (wof N t)).Sq C.K.set :=
    Split.sq_sub ⟨st.field.s2, st.field.v2⟩ (Split.sq_Xf N (wof N t))
  obtain ⟨_, _, _, _, hrem⟩ := remainder G C N U P Mo st h.h3 h.h3p hℓ _ hR
  have hrows := ((rows G C N U P Mo st h.tests h.tau h.gradp h.h5.b_sq t h.rep.coeff h.rep.row).2 u).1
  have hown := fun j hj => own_terms G C N U P Mo st t h.rep.coeff h.rep.energy h.h2 h.h6.a h.h7 hℓ hκ hg0 j hj
  have htails := potential_tails G C N U P Mo st t h.rep.coeff h.h7 h.h9
  have hdiff := different_blocks G C N Mo h.box h.model h.h3s h.h8 (yof N t) (wof N t) η
  have hrb := rows_and_blocks G C N U P Mo st h.tests t h.rep.coeff h.h7 h.h9 h.h12 η u
  have hband := band_labels G C N U P Mo st h.tests h.h2 h.h9 h.h10 hℓ hκ hg0 (wof N t) u
  obtain ⟨_, hoff⟩ := off_labels G C N U P Mo st h.tests h.h3s h.h11.β0_pos h.h11.Υ_pos hℓ (wof N t) u
  obtain ⟨hRsum, hUsum, hmod⟩ := model_errors G C N U P Mo st h.h4 h.tests h.h11.L h.h11.β' h.h11.υ h.h11.υL
    h.h11.υH h.h6.freq hℓ (wof N t) u
  obtain ⟨_, hhold⟩ := holds G C N U P Mo st h.tests h.h5 h.h11.γo h.h11.γD h.h11.υb t h.rep.coeff u
  -- `𝓡` on the resolved and on the band labels
  have eres : ∀ j ∈ res G C,
      Qc C.K (chR N j) (Yp N (yof N t) j + perpPair N U j)
          = Qc C.K (chR N j) (lab (Rf N U (wof N t)) j) ∧
        restCell N (Yp N (yof N t) j + perpPair N U j) = restCell N (lab (Rf N U (wof N t)) j) := by
    intro j hj
    have es : (Yp N (yof N t) j + perpPair N U j).s =ᵐ[C.K.mu] (lab (Rf N U (wof N t)) j).s :=
      (hres j hj).mono fun x hx => hx.1.symm
    have ev : (Yp N (yof N t) j + perpPair N U j).v =ᵐ[C.K.mu] (lab (Rf N U (wof N t)) j).v :=
      (hres j hj).mono fun x hx => hx.2.symm
    exact ⟨Qc_congr _ es ev, restW_congr _ _ _ _ _ es ev⟩
  have eband : ∀ b ∈ band G C Mo,
      Qc C.K (chR N b) (lab U.pair b) = Qc C.K (chR N b) (lab (Rf N U (wof N t)) b) ∧
        restCell N (lab U.pair b) = restCell N (lab (Rf N U (wof N t)) b) := by
    intro b hb
    have hb' : b ∉ res G C := (Finset.mem_filter.1 hb).2.1
    have es : (lab U.pair b).s =ᵐ[C.K.mu] (lab (Rf N U (wof N t)) b).s :=
      (hoffR b hb').mono fun x hx => hx.1.symm
    have ev : (lab U.pair b).v =ᵐ[C.K.mu] (lab (Rf N U (wof N t)) b).v :=
      (hoffR b hb').mono fun x hx => hx.2.symm
    exact ⟨Qc_congr _ es ev, restW_congr _ _ _ _ _ es ev⟩
  -- the terms of the resolved labels, added
  have Hown : (∑ j ∈ res G C, own1 N (yof N t) (wof N t) j)
        + 2 * (∑ j ∈ res G C, qc C.K (N.aω j, N.aS j, N.aV j) (Xp N (wof N t) j) (perpPair N U j))
        + (∑ j ∈ res G C, N.βs j * nsq C.K (perpPair N U j).s)
        + (∑ j ∈ res G C, N.lamS j * nsq C.K (perpPair N U j).s)
        + (∑ j ∈ res G C, N.γ j * nsq C.K (perpPair N U j).s)
        + (∑ j ∈ res G C, N.βv j * nsq C.K (perpPair N U j).v)
        + (∑ j ∈ res G C, N.lamV j * nsq C.K (perpPair N U j).v)
      ≤ (∑ j ∈ res G C, ∫ x, ownDens G.w U j x ∂C.K.mu)
        - (∑ j ∈ res G C, Qc C.K (chU N j) (lab U.pair j))
        - (∑ j ∈ res G C, N.υf j * N.δf j ^ 2 * (∫ x, ‖hat U.v j x‖ ^ 2 ∂C.K.mu))
        - N.γo * (∑ j ∈ res G C, low N j * (∫ x, ‖hat U.s j x‖ ^ 2 ∂C.K.mu))
        - (∑ j ∈ res G C, Qc C.K (chR N j) (lab (Rf N U (wof N t)) j))
        - (∑ j ∈ res G C, restCell N (lab (Rf N U (wof N t)) j)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    have a := hown j hj
    rw [(eres j hj).1, (eres j hj).2] at a
    unfold own1
    linarith
  have Hband : (∑ b ∈ band G C Mo,
          ((∫ x, ownDens G.w U b x ∂C.K.mu) - Qc C.K (chU N b) (lab U.pair b)
            - N.γo * low N b * (∫ x, ‖hat U.s b x‖ ^ 2 ∂C.K.mu) - Qc C.K (chR N b) (lab U.pair b)
            - restCell N (lab U.pair b)))
      = (∑ b ∈ band G C Mo, ∫ x, ownDens G.w U b x ∂C.K.mu)
        - (∑ b ∈ band G C Mo, Qc C.K (chU N b) (lab U.pair b))
        - N.γo * (∑ b ∈ band G C Mo, low N b * (∫ x, ‖hat U.s b x‖ ^ 2 ∂C.K.mu))
        - (∑ b ∈ band G C Mo, Qc C.K (chR N b) (lab (Rf N U (wof N t)) b))
        - (∑ b ∈ band G C Mo, restCell N (lab (Rf N U (wof N t)) b)) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [(eband b hb).1, (eband b hb).2, mul_assoc]
  -- the charges `x` on `X` and `υ_ι` on the multipliers
  have Hx : (∑ j ∈ res G C, Qc C.K (chX1 N j) (Xp N (wof N t) j))
        + (∑ j ∈ res G C, Qc C.K (chX2 N Mo j) (Xp N (wof N t) j))
      ≤ ∑ j ∈ res G C, qc C.K (N.xω j, N.xs j, N.xv j) (Xp N (wof N t) j) (Xp N (wof N t) j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    have hX : L2 C.K (Xp N (wof N t) j) := L2_pairT _ _
    rw [← Qc_add _ _ hX]
    obtain ⟨x1, x2, x3, _⟩ := h.h6.x j hj
    refine Qc_mono (d := (N.xω j, N.xs j, N.xv j)) ?_ ?_ ?_ hX
    · simpa only [chX1, chX2, Prod.fst_add, Prod.fst_sum] using x1
    · simpa only [chX1, chX2, Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum] using x2
    · simpa only [chX1, chX2, Prod.snd_add, Prod.snd_sum] using x3
  have Hups : (∑ i ∈ res G C, (1 / N.υ + 1 / N.υf i + H4n N i) * phiSq C i u)
        + (∑ i ∈ res G C, (Dl G Mo i.2).card / N.Υ * phiSq C i u)
        + (∑ i ∈ res G C, low N i / N.υb * phiSq C i u)
      ≤ ∑ i ∈ res G C, N.ups i * phiSq C i u := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    have pos : 0 ≤ phiSq C i u := integral_nonneg fun _ => sq_nonneg _
    have a := mul_le_mul_of_nonneg_right (h.h6.x i hi).2.2.2 pos
    linarith
  have Hrow : (∑ i ∈ res G C, row5 N (yof N t) (wof N t) u i)
      = (∑ i ∈ res G C,
          (2 * (star (u i) ⬝ᵥ rowMat N i *ᵥ toTilde N i (unk N i (yof N t i) (wof N t i))).re
            - 1 / C.τ i * phiSq C i u))
        - ∑ i ∈ res G C, N.ups i * phiSq C i u := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    unfold row5
    rw [Rows3.gram_phiSq h.tests hi u]
    ring
  -- the sums over all labels, cut in resolved, band and off
  have cutR := tsum_cut (G := G) (C := C) (Mo := Mo) hRsum
  have cutU := tsum_cut (G := G) (C := C) (Mo := Mo) hUsum
  have own : Summable fun ι : Label => ∫ x, ownDens G.w U ι x ∂C.K.mu := hQ.own_sum
  have cutO := tsum_cut (G := G) (C := C) (Mo := Mo) own
  have hd : Disjoint (res G C) (band G C Mo) :=
    Finset.disjoint_right.2 fun ι hι => (Finset.mem_filter.1 hι).2.1
  rw [Finset.sum_union hd] at hhold
  have eJK : JK G C U P = (∑' ι : Label, ∫ x, ownDens G.w U ι x ∂C.K.mu) + Ptr P C.K.set U.pair U.pair
      + Rows G C U P + Holds G C.K.set U := rfl
  have h123 : (∑ l ∈ Blocks G, (amt1 N l (yof N t) (wof N t) η + amt2 N Mo l (yof N t) (wof N t)
        + amt3 N Mo l (yof N t) (wof N t) η))
      ≤ (∑ j ∈ res G C, own1 N (yof N t) (wof N t) j)
        - (∑ j ∈ res G C, qc C.K (N.xω j, N.xs j, N.xv j) (Xp N (wof N t) j) (Xp N (wof N t) j))
        + (Pm Mo C.K.set (Xf N (wof N t)) (Xf N (wof N t))
          + 2 * Pm Mo C.K.set (Xf N (wof N t)) (Yf N (yof N t))) := by
    rw [Finset.sum_congr rfl fun l _ => block_123 (Mo := Mo) l (yof N t) (wof N t) η,
      Finset.sum_add_distrib, ← DB.sum_res, Finset.sum_sub_distrib]
    exact add_le_add le_rfl hdiff
  rw [Finset.sum_add_distrib] at htails hrb
  rw [sum_calE, Hrow, (off_part h).2.2, eJK, hPtr]
  rw [Hband] at hband
  linarith

/-! ## The blocks do not share multipliers -/

/-- `𝓔_l` uses the multipliers of its own block only. -/
lemma calE_congr (l : ℤ) (y : YVec N) (w : WVec N) (κ ζ : Fin G.nh → ℝ) (η : Fin N.ne → ℝ) {u u' : UVec C}
    (h : ∀ i ∈ Rset G C l, u i = u' i) : calE N Mo l y w κ ζ η u = calE N Mo l y w κ ζ η u' := by
  have hphi : ∀ i ∈ Rset G C l, phi C i u = phi C i u' := fun i hi => by
    funext x; unfold phi; rw [h i hi]
  have hW : ∀ i ∈ Rset G C l, ∀ s, Wu C Mo i s u = Wu C Mo i s u' := fun i hi s => by
    funext x; unfold Wu; rw [hphi i hi]
  have hO : ∀ i ∈ Rset G C l, ∀ s, Ou C Mo i s u = Ou C Mo i s u' := fun i hi s => by
    funext x; unfold Ou; rw [hphi i hi]
  have eM : amtM N Mo l u = amtM N Mo l u' :=
    Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun g _ => by rw [h i hi]
  have e5 : amt5 N Mo l y w u = amt5 N Mo l y w u' := by
    have a : (∑ i ∈ Rset G C l, row5 N y w u i) = ∑ i ∈ Rset G C l, row5 N y w u' i :=
      Finset.sum_congr rfl fun i hi => by unfold row5; rw [h i hi]
    rw [amt5_eq, amt5_eq, a, eM]
  have e6 : amt6 N Mo l y w u = amt6 N Mo l y w u' := by
    have p1 : (∑ i ∈ Rset G C l, ∑ j ∈ Rset G C l, 2 * (star (u i) ⬝ᵥ Rvec C Mo i j (Tp N y w j)).re)
        = ∑ i ∈ Rset G C l, ∑ j ∈ Rset G C l, 2 * (star (u' i) ⬝ᵥ Rvec C Mo i j (Tp N y w j)).re :=
      Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ => by rw [h i hi]
    have p2 : (∑ s ∈ res G C,
          (2 / (N.lamS s * N.α s l) * qsq C.K N.bas N.Q (fun x => ∑ i ∈ Rset G C l, Wu C Mo i s u x)
            + 1 / (N.lamV s * N.α s l) * qsq C.K N.bas (N.Q - 1) (fun x => ∑ i ∈ Rset G C l, Ou C Mo i s u x)))
        = ∑ s ∈ res G C,
          (2 / (N.lamS s * N.α s l) * qsq C.K N.bas N.Q (fun x => ∑ i ∈ Rset G C l, Wu C Mo i s u' x)
            + 1 / (N.lamV s * N.α s l)
              * qsq C.K N.bas (N.Q - 1) (fun x => ∑ i ∈ Rset G C l, Ou C Mo i s u' x)) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      have a : (fun x => ∑ i ∈ Rset G C l, Wu C Mo i s u x) = fun x => ∑ i ∈ Rset G C l, Wu C Mo i s u' x :=
        funext fun x => Finset.sum_congr rfl fun i hi => by rw [hW i hi]
      have b : (fun x => ∑ i ∈ Rset G C l, Ou C Mo i s u x) = fun x => ∑ i ∈ Rset G C l, Ou C Mo i s u' x :=
        funext fun x => Finset.sum_congr rfl fun i hi => by rw [hO i hi]
      rw [a, b]
    unfold amt6
    rw [p1, p2]
  have e7 : amt7 N Mo l η u = amt7 N Mo l η u' :=
    Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun g _ => by rw [h i hi]
  have e9 : amt9 N Mo l w u = amt9 N Mo l w u' := by
    have a : ∀ b, RrB G C Mo l b u = RrB G C Mo l b u' := fun b => by
      funext x
      unfold RrB
      exact Finset.sum_congr rfl fun i hi => by rw [hW i hi, hO i hi]
    unfold amt9
    simp only [a]
  have e10 : amt10 N l y w κ ζ u = amt10 N l y w κ ζ u' := by
    unfold amt10
    exact Finset.sum_congr rfl fun j hj => by rw [hphi j hj]
  unfold calE
  rw [e5, e6, e7, e9, e10]

/-- A bound for the sum of functions of separate variables bounds the sum of their suprema. -/
lemma sup_blocks (F : ℤ → UVec C → ℝ) (hloc : ∀ l u u', (∀ i ∈ Rset G C l, u i = u' i) → F l u = F l u')
    (B : ℝ) (hF : ∀ u, ∑ l ∈ Blocks G, F l u ≤ B) :
    (∀ l ∈ Blocks G, BddAbove (Set.range (F l))) ∧ ∑ l ∈ Blocks G, ⨆ u, F l u ≤ B := by
  have hb : ∀ l ∈ Blocks G, BddAbove (Set.range (F l)) := by
    intro l hl
    refine ⟨B - ∑ l' ∈ (Blocks G).erase l, F l' 0, ?_⟩
    rintro _ ⟨u, rfl⟩
    set v : UVec C := fun i => if i.2 = l then u i else 0 with hv
    have e1 : F l v = F l u := hloc l _ _ fun i hi => by
      simp only [hv, if_pos (Finset.mem_filter.1 hi).2]
    have e2 : ∑ l' ∈ (Blocks G).erase l, F l' v = ∑ l' ∈ (Blocks G).erase l, F l' 0 := by
      refine Finset.sum_congr rfl fun l' hl' => hloc l' _ _ fun i hi => ?_
      have : i.2 ≠ l := by
        rw [(Finset.mem_filter.1 hi).2]; exact (Finset.mem_erase.1 hl').1
      simp only [hv, if_neg this, Pi.zero_apply]
    have a := hF v
    rw [← Finset.add_sum_erase _ _ hl, e1, e2] at a
    linarith
  refine ⟨hb, le_of_forall_pos_le_add fun ε hε => ?_⟩
  set δ : ℝ := ε / ((Blocks G).card + 1) with hδ
  have hc : (0 : ℝ) < (Blocks G).card + 1 := by positivity
  have δpos : 0 < δ := div_pos hε hc
  have pick : ∀ l, ∃ u, (⨆ u, F l u) - δ < F l u := fun l => exists_lt_of_lt_ciSup (by linarith)
  choose uf huf using pick
  set V : UVec C := fun i => uf i.2 i with hV
  have e : ∀ l, F l V = F l (uf l) := fun l => hloc l _ _ fun i hi => by
    have a : i.2 = l := (Finset.mem_filter.1 hi).2
    show uf i.2 i = uf l i
    rw [a]
  have s := Finset.sum_le_sum (s := Blocks G) fun l _ => (huf l).le
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at s
  have t : ∑ l ∈ Blocks G, F l (uf l) ≤ B := by
    rw [← Finset.sum_congr rfl fun l _ => e l]
    exact hF V
  have d : ((Blocks G).card : ℝ) * δ ≤ ε := by
    have a : ((Blocks G).card + 1 : ℝ) * δ = ε := by
      rw [hδ]; exact mul_div_cancel₀ _ hc.ne'
    linarith
  linarith

end

end Common.CellForm.Leaves

namespace Common.CellForm

open MeasureTheory Set Matrix Finset Common.CellForm.Leaves

/-- **Steps 0 and 13**, the theorem of section 5 and the consequence for the leaves. -/
theorem leaves_below_form : leaves_below_form_statement := by
  intro G C N U P Mo t h y w rest
  have st := Alg.standing_of_cellHyps h
  have xi := Alg.XiOk_of_H5 h.h5
  obtain ⟨⟨hQ, hH⟩, _⟩ := splitting.2 G C N U P Mo st h.h5.b_sq h.h5.g_sq xi
  have hRow := (rows G C N U P Mo st h.tests h.tau h.gradp h.h5.b_sq t h.rep.coeff h.rep.row).1
  obtain ⟨oint, osum, _⟩ := off_part h
  have b : ∀ (η : Fin N.ne → ℝ) (u : UVec C),
      (∑ l ∈ Blocks G, calE N Mo l y w G.κ G.ζ η u) + rest ≤ JK G C U P := fun η u => below h η u
  have c : ∀ η : Fin N.ne → ℝ,
      (∀ l ∈ Blocks G, BddAbove (Set.range fun u => calE N Mo l y w G.κ G.ζ η u)) ∧
      (∑ l ∈ Blocks G, ⨆ u, calE N Mo l y w G.κ G.ζ η u) + rest ≤ JK G C U P := by
    intro η
    have a := sup_blocks (G := G) (C := C) (fun l u => calE N Mo l y w G.κ G.ζ η u)
      (fun l u u' e => calE_congr l y w G.κ G.ζ η e) (JK G C U P - rest)
      (fun u => le_sub_iff_add_le.2 (b η u))
    exact ⟨a.1, le_sub_iff_add_le.1 a.2⟩
  refine ⟨⟨hQ, hH, hRow, oint, osum⟩, b, c, ?_, ?_⟩
  · intro η val hval
    have le : ∀ l ∈ Blocks G, val l ≤ ⨆ u, calE N Mo l y w G.κ G.ζ η u := by
      intro l hl
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨u, hu⟩ := hval l hl ε hε
      have a := (hu y).trans (le_ciSup ((c η).1 l hl) u)
      linarith
    exact (add_le_add (Finset.sum_le_sum le) le_rfl).trans (c η).2
  · intro η mm hmm
    have bdd : ∀ l ∈ Blocks G, BddAbove (Set.range (mm l)) := by
      intro l hl
      refine ⟨⨆ u, calE N Mo l y w G.κ G.ζ η u, ?_⟩
      rintro _ ⟨u, rfl⟩
      exact (hmm l hl y u).trans (le_ciSup ((c η).1 l hl) u)
    refine ⟨fun u => (add_le_add (Finset.sum_le_sum fun l hl => hmm l hl y u) le_rfl).trans (b η u), bdd, ?_⟩
    have le : ∀ l ∈ Blocks G, (⨆ u, mm l u) ≤ ⨆ u, calE N Mo l y w G.κ G.ζ η u := fun l hl =>
      ciSup_mono ((c η).1 l hl) fun u => hmm l hl y u
    exact (add_le_add (Finset.sum_le_sum le) le_rfl).trans (c η).2

end Common.CellForm

#print axioms Common.CellForm.leaves_below_form
