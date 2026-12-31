import Audit.Common.CellForm.Statements
import Audit.Common.CellForm.ProofBandLabelsCont
import Audit.Common.CellForm.ProofBandLabelsOwn

/-!
# `Common/CellForm.md`, step 9: the band labels

`Common.CellForm.band_labels`. For each band label `b` the own terms minus the charges are at least
`r_low Λ_b ‖s_b‖²`. The couplings with the matrix part and the rows are `2 Re (s_b, Π_b + R_b)`.
Completing the square costs `‖Π_b + R_b‖² / (r_low Λ_b)`, and amounts 4 and 9 pay for this.
-/

namespace Common.CellForm.BandP

open MeasureTheory Set Matrix Finset Common.CellForm.BandCont
open scoped ComplexConjugate InnerProductSpace ENNReal

noncomputable section

variable {G : Globals} {C : CellSpec} {N : Num G C} {U : Fld} {P : Profile} {Mo : Model}

/-- The term of the matrix part that a band label `b` meets, from `j`. -/
def Eb (N : Num G C) (Mo : Model) (w : WVec N) (j b : Label) (x : Pos) : Fam :=
  Aa C Mo (b - j) (Xp N w j) x + (1 / 2 : ℂ) • x.1 • Jc (kOf G.m b) (Da C Mo (b - j) (Xp N w j) x)

/-- The term of the rows that a band label `b` meets, from the row `i`. -/
def Fb (G : Globals) (C : CellSpec) (Mo : Model) (u : UVec C) (i b : Label) (x : Pos) : Fam :=
  LinearMap.adjoint curl (Wu C Mo i b u x) + x.1 • Jc (kOf G.m b) (Ou C Mo i b u x)

lemma cont_rJc (k : ℤ) {f : Pos → Vec} {s : Set Pos} (hf : ContinuousOn f s) :
    ContinuousOn (fun x => x.1 • Jc k (f x)) s :=
  continuous_fst.continuousOn.smul (cont_lin (JcL k) hf)

lemma cont_Eb (hM : Mo.Good C.K.set) (w : WVec N) (j b : Label) : ContinuousOn (Eb N Mo w j b) C.K.set := by
  unfold Eb
  exact (cont_Aa hM _ (Proj.continuous_sT _ _) (Proj.continuous_vT _ _)).add
    ((cont_rJc _ (cont_Da hM _ (Proj.continuous_sT _ _))).const_smul (1 / 2 : ℂ))

lemma cont_Fb (hM : Mo.Good C.K.set) (hT : Tests G C) (u : UVec C) {i : Label} (hi : i ∈ res G C) (b : Label) :
    ContinuousOn (Fb G C Mo u i b) C.K.set := by
  unfold Fb
  exact (cont_lin (LinearMap.adjoint curl) (cont_Wu hM (hT.cont i hi) b u)).add
    (cont_rJc _ (cont_Ou hM (hT.cont i hi) b u))

lemma Eb_zero (hM : Mo.Good C.K.set) (w : WVec N) {j b : Label} (h : b - j ∉ Mo.harm) :
    Eb N Mo w j b = fun _ => 0 := by
  funext x
  simp [Eb, Aa_zero hM h, Da_zero hM h, Jc_zero]

lemma Fb_zero (hM : Mo.Good C.K.set) (u : UVec C) {i b : Label} (h : b - i ∉ Mo.harm) :
    Fb G C Mo u i b = fun _ => 0 := by
  have h' : i - b ∉ Mo.harm := fun hc => h (by simpa using hM.neg_mem _ hc)
  funext x
  simp [Fb, Wu_zero hM h', Ou_zero hM h', Jc_zero]

lemma ipK_zero_right (K : Rect) (F : Pos → Fam) : ipK K F (fun _ => 0) = 0 := by simp [ipK]

lemma ipK_sum_right (K : Rect) {F : Pos → Fam} (hF : MemLp F 2 K.nu) (s : Finset Label) (H : Label → Pos → Fam)
    (hH : ∀ j ∈ s, MemLp (H j) 2 K.nu) :
    ipK K F (fun x => ∑ j ∈ s, H j x) = ∑ j ∈ s, ipK K F (H j) := by
  unfold ipK
  rw [← integral_finsetSum s fun j hj => Proj.integrable_inner hF (hH j hj)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => inner_sum _ _ _)

/-- The couplings of the band labels, as one product for each band label. -/
lemma band_linear (hs : Standing N U P Mo) (hT : Tests G C) (h10 : H10 N Mo) (w : WVec N) (u : UVec C) :
    PB N Mo U w + FRband G C Mo U u
      = ∑ b ∈ band G C Mo, 2 * (ipK C.K (hat U.s b)
          (fun x => (∑ j ∈ res G C, Eb N Mo w j b x) + ∑ i ∈ res G C, Fb G C Mo u i b x)).re := by
  have h0 := hs.box.r_nonneg
  have hUs : ∀ b, MemLp (hat U.s b) 2 C.K.mu := fun b => Pars.memLp_hat hs.field.s2 b
  have hUv : ∀ b, MemLp (hat U.v b) 2 C.K.mu := fun b => Pars.memLp_hat hs.field.v2 b
  have hUsν : ∀ b, MemLp (hat U.s b) 2 C.K.nu := fun b => Proj.memLp_nu_of_mu h0 (hUs b)
  have hac : C.K.nu ≪ C.K.mu := Measure.absolutelyContinuous_of_le_smul (Proj.nu_le_smul_mu h0)
  have mE : ∀ j b, MemLp (Eb N Mo w j b) 2 C.K.nu := fun j b =>
    Proj.memLp_nu_of_continuousOn (cont_Eb hs.model w j b) 2
  have mF : ∀ i ∈ res G C, ∀ b, MemLp (Fb G C Mo u i b) 2 C.K.nu := fun i hi b =>
    Proj.memLp_nu_of_continuousOn (cont_Fb hs.model hT u hi b) 2
  have hid : ∀ b, ∀ᵐ x ∂C.K.nu, x.1 • column (hat U.s b x) 1 = Nvec (kOf G.m b) (hat U.v b x) := fun b =>
    hac.ae_le (hs.field.dtheta_v b)
  have hPB : PB N Mo U w
      = 2 * (∑ b ∈ band G C Mo, ∑ j ∈ res G C, ipK C.K (hat U.s b) (Eb N Mo w j b)).re := by
    have hterm : ∀ j, ∀ b ∈ band G C Mo,
        pterm C Mo (lab U.pair b) (b - j) (Xp N w j) = ipK C.K (hat U.s b) (Eb N Mo w j b) := by
      intro j b hb
      have mA : MemLp (Aa C Mo (b - j) (Xp N w j)) 2 C.K.nu := Proj.memLp_nu_of_continuousOn
        (cont_Aa hs.model _ (Proj.continuous_sT _ _) (Proj.continuous_vT _ _)) 2
      have mD : MemLp (fun x => (1 / 2 : ℂ) • x.1 • Jc (kOf G.m b) (Da C Mo (b - j) (Xp N w j) x)) 2 C.K.nu :=
        Proj.memLp_nu_of_continuousOn
          ((cont_rJc _ (cont_Da hs.model _ (Proj.continuous_sT _ _))).const_smul (1 / 2 : ℂ)) 2
      have e1 : ipK C.K (hat U.v b) (Da C Mo (b - j) (Xp N w j))
          = ipK C.K (hat U.s b) (fun x => x.1 • Jc (kOf G.m b) (Da C Mo (b - j) (Xp N w j) x)) := by
        refine integral_congr_ae ((hid b).mono fun x hx => ?_)
        show ⟪hat U.v b x, Da C Mo (b - j) (Xp N w j) x⟫_ℂ
          = ⟪hat U.s b x, x.1 • Jc (kOf G.m b) (Da C Mo (b - j) (Xp N w j) x)⟫_ℂ
        have h := Alg.inner_eq_inner_Jc (h10 b hb).1 hx (Da C Mo (b - j) (Xp N w j) x)
        rw [← inner_conj_symm, h, inner_conj_symm, Complex.coe_smul]
      have e2 : (1 / 2 : ℂ) * ipK C.K (hat U.s b)
            (fun x => x.1 • Jc (kOf G.m b) (Da C Mo (b - j) (Xp N w j) x))
          = ipK C.K (hat U.s b)
            (fun x => (1 / 2 : ℂ) • x.1 • Jc (kOf G.m b) (Da C Mo (b - j) (Xp N w j) x)) := by
        unfold ipK
        rw [← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun x => (inner_smul_right _ _ _).symm)
      show ipK C.K (hat U.s b) (Aa C Mo (b - j) (Xp N w j))
          + (1 / 2 : ℂ) * ipK C.K (hat U.v b) (Da C Mo (b - j) (Xp N w j)) = _
      rw [e1, e2, ← Proj.ipK_add_right (hUsν b) mA mD]
      rfl
    have hsum : (∑ j ∈ res G C, ∑ a ∈ Mo.harm,
          if j + a ∈ band G C Mo then pterm C Mo (lab U.pair (j + a)) a (Xp N w j) else 0)
        = ∑ j ∈ res G C, ∑ a ∈ Mo.harm,
          if j + a ∈ band G C Mo then ipK C.K (hat U.s (j + a)) (Eb N Mo w j (j + a)) else 0 := by
      refine sum_congr rfl fun j _ => sum_congr rfl fun a _ => ?_
      split_ifs with h
      · rw [← hterm j (j + a) h, add_sub_cancel_left]
      · rfl
    unfold PB
    rw [hsum, reindex_pairs (res G C) (band G C Mo) Mo.harm fun j b => ipK C.K (hat U.s b) (Eb N Mo w j b)]
    intro j b h
    rw [Eb_zero hs.model w h, ipK_zero_right]
  have hFR : FRband G C Mo U u
      = 2 * (∑ b ∈ band G C Mo, ∑ i ∈ res G C, ipK C.K (hat U.s b) (Fb G C Mo u i b)).re := by
    set g : Label → Label → ℂ := fun i b =>
      ipK C.K (Wu C Mo i b u) (fun x => curl (hat U.s b x)) + ipK C.K (Ou C Mo i b u) (hat U.v b) with hg
    have hre : ∀ i ∈ res G C, ∀ b ∈ band G C Mo,
        (g i b).re = (ipK C.K (hat U.s b) (Fb G C Mo u i b)).re := by
      intro i hi b hb
      have mW : MemLp (fun x => LinearMap.adjoint curl (Wu C Mo i b u x)) 2 C.K.nu :=
        Proj.memLp_nu_of_continuousOn (cont_lin (LinearMap.adjoint curl) (cont_Wu hs.model (hT.cont i hi) b u)) 2
      have mO : MemLp (fun x => x.1 • Jc (kOf G.m b) (Ou C Mo i b u x)) 2 C.K.nu :=
        Proj.memLp_nu_of_continuousOn (cont_rJc _ (cont_Ou hs.model (hT.cont i hi) b u)) 2
      have e1 : ipK C.K (Wu C Mo i b u) (fun x => curl (hat U.s b x))
          = ipK C.K (fun x => LinearMap.adjoint curl (Wu C Mo i b u x)) (hat U.s b) :=
        integral_congr_ae (Filter.Eventually.of_forall fun x =>
          (LinearMap.adjoint_inner_left curl (hat U.s b x) (Wu C Mo i b u x)).symm)
      have e2 : ipK C.K (Ou C Mo i b u) (hat U.v b)
          = ipK C.K (fun x => x.1 • Jc (kOf G.m b) (Ou C Mo i b u x)) (hat U.s b) := by
        refine integral_congr_ae ((hid b).mono fun x hx => ?_)
        show ⟪Ou C Mo i b u x, hat U.v b x⟫_ℂ = ⟪x.1 • Jc (kOf G.m b) (Ou C Mo i b u x), hat U.s b x⟫_ℂ
        rw [Alg.inner_eq_inner_Jc (h10 b hb).1 hx (Ou C Mo i b u x), Complex.coe_smul]
      have e3 : g i b = ipK C.K (Fb G C Mo u i b) (hat U.s b) := by
        rw [hg]
        show ipK C.K (Wu C Mo i b u) (fun x => curl (hat U.s b x)) + ipK C.K (Ou C Mo i b u) (hat U.v b) = _
        rw [e1, e2, ← Proj.ipK_add_left mW mO (hUsν b)]
        rfl
      rw [e3, Proj.ipK_re_comm]
    have h1 : FRband G C Mo U u = 2 * (∑ i ∈ res G C, ∑ a ∈ Mo.harm,
        if i - a ∈ band G C Mo then g i (i - a) else 0).re := by
      unfold FRband FR
      congr! 6
    have h2 : (∑ i ∈ res G C, ∑ a ∈ Mo.harm, if i - a ∈ band G C Mo then g i (i - a) else 0)
        = ∑ i ∈ res G C, ∑ a ∈ Mo.harm, if i + a ∈ band G C Mo then g i (i + a) else 0 :=
      sum_congr rfl fun i _ => sum_sub_harm hs.model.neg_mem i fun b => if b ∈ band G C Mo then g i b else 0
    have h3 : (∑ i ∈ res G C, ∑ a ∈ Mo.harm, if i + a ∈ band G C Mo then g i (i + a) else 0).re
        = (∑ i ∈ res G C, ∑ a ∈ Mo.harm,
          if i + a ∈ band G C Mo then ipK C.K (hat U.s (i + a)) (Fb G C Mo u i (i + a)) else 0).re := by
      simp only [Complex.re_sum]
      refine sum_congr rfl fun i hi => sum_congr rfl fun a _ => ?_
      split_ifs with h
      · exact hre i hi _ h
      · rfl
    rw [h1, h2, h3, reindex_pairs (res G C) (band G C Mo) Mo.harm
      fun i b => ipK C.K (hat U.s b) (Fb G C Mo u i b)]
    intro i b h
    rw [Fb_zero hs.model u h, ipK_zero_right]
  rw [hPB, hFR, Complex.re_sum, Complex.re_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  have mPi : MemLp (fun x => ∑ j ∈ res G C, Eb N Mo w j b x) 2 C.K.nu :=
    memLp_finsetSum _ fun j _ => mE j b
  have mR : MemLp (fun x => ∑ i ∈ res G C, Fb G C Mo u i b x) 2 C.K.nu :=
    memLp_finsetSum _ fun i hi => mF i hi b
  rw [Proj.ipK_add_right (hUsν b) mPi mR, ipK_sum_right C.K (hUsν b) _ _ fun j _ => mE j b,
    ipK_sum_right C.K (hUsν b) _ _ fun i hi => mF i hi b, Complex.add_re, mul_add]

/-- The part of amount 4 that belongs to the band label `b`. -/
def T4 (N : Num G C) (Mo : Model) (w : WVec N) (b : Label) : ℝ :=
  ∑ a ∈ Mo.harm, if b - a ∈ res G C then
    5 / (4 * C.K.rlow * N.θB * N.Λb b * N.wS (b - a).2 a)
        * qsq C.K N.bas N.Q (Aa C Mo a (Xp N w (b - a)))
      + 5 / (4 * C.K.rlow * N.θB * N.Λb b * (|(kOf G.m b : ℝ)| - 1) ^ 2 * N.wV (b - a).2 a)
        * qsq C.K N.bas N.Q (fun x => x.1 • Da C Mo a (Xp N w (b - a)) x)
    else 0

/-- The part of amount 9 that belongs to the band label `b`. -/
def T9 (N : Num G C) (Mo : Model) (w : WVec N) (u : UVec C) (b : Label) : ℝ :=
  ∑ l ∈ Blocks G,
    (1 / (C.K.rlow * N.Λb b * N.α b l)
        * psq C.K N.bas N.Q (fun x => PiB N Mo l b w x + RrB G C Mo l b u x)
      + 1 / (C.K.rlow * N.Λb b * N.α b l * (1 - N.θB)) * qsq C.K N.bas N.Q (RrB G C Mo l b u))

lemma res_block {j : Label} (hj : j ∈ res G C) : j.2 ∈ Blocks G := (mem_product.1 hj).2

lemma sum_blocks (f : Label → ℝ) : ∑ l ∈ Blocks G, ∑ j ∈ Rset G C l, f j = ∑ j ∈ res G C, f j :=
  sum_fiberwise_of_maps_to (fun _ hj => res_block hj) f

lemma sum_blocks_fam (f : Label → Fam) : ∑ l ∈ Blocks G, ∑ j ∈ Rset G C l, f j = ∑ j ∈ res G C, f j :=
  sum_fiberwise_of_maps_to (fun _ hj => res_block hj) f

lemma sum_amounts (w : WVec N) (u : UVec C) :
    (∑ l ∈ Blocks G, (amt4B N Mo l w + amt9 N Mo l w u))
      = -(∑ b ∈ band G C Mo, (T4 N Mo w b + T9 N Mo w u b)) := by
  have h4 : ∑ l ∈ Blocks G, amt4B N Mo l w = -(∑ b ∈ band G C Mo, T4 N Mo w b) := by
    unfold amt4B T4
    rw [sum_neg_distrib]
    congr 1
    set T : Label → Label → Label → ℝ := fun j b a =>
      5 / (4 * C.K.rlow * N.θB * N.Λb b * N.wS j.2 a) * qsq C.K N.bas N.Q (Aa C Mo a (Xp N w j))
        + 5 / (4 * C.K.rlow * N.θB * N.Λb b * (|(kOf G.m b : ℝ)| - 1) ^ 2 * N.wV j.2 a)
          * qsq C.K N.bas N.Q (fun x => x.1 • Da C Mo a (Xp N w j) x) with hT
    have h1 : ∀ l ∈ Blocks G, (∑ j ∈ Rset G C l, ∑ a ∈ Mo.harm,
          if j + a ∈ band G C Mo then
            5 / (4 * C.K.rlow * N.θB * N.Λb (j + a) * N.wS l a) * qsq C.K N.bas N.Q (Aa C Mo a (Xp N w j))
              + 5 / (4 * C.K.rlow * N.θB * N.Λb (j + a) * (|(kOf G.m (j + a) : ℝ)| - 1) ^ 2 * N.wV l a)
                * qsq C.K N.bas N.Q (fun x => x.1 • Da C Mo a (Xp N w j) x)
          else 0)
        = ∑ j ∈ Rset G C l, ∑ a ∈ Mo.harm, if j + a ∈ band G C Mo then T j (j + a) a else 0 := by
      intro l _
      refine sum_congr rfl fun j hj => ?_
      have e : j.2 = l := (mem_filter.1 hj).2
      subst e
      rfl
    rw [sum_congr rfl h1, sum_blocks fun j => ∑ a ∈ Mo.harm, if j + a ∈ band G C Mo then T j (j + a) a else 0]
    exact reindex_shift (res G C) (band G C Mo) Mo.harm T
  have h9 : ∑ l ∈ Blocks G, amt9 N Mo l w u = -(∑ b ∈ band G C Mo, T9 N Mo w u b) := by
    unfold amt9 T9
    rw [sum_neg_distrib, sum_comm]
  rw [sum_add_distrib, h4, h9, sum_add_distrib, neg_add]

lemma qsq_zero (K : Rect) (B : Bas) (d : ℕ) : qsq K B d (fun _ => (0 : Fam)) = 0 := by
  simp [qsq, nsq, psq, co]

lemma qsq_zero' (K : Rect) (B : Bas) (d : ℕ) : qsq K B d (fun _ => (0 : Vec)) = 0 := by
  simp [qsq, nsq, psq, co]

/-- The square of `Π_b + R_b` is paid by amounts 4 and 9. -/
lemma band_square (hs : Standing N U P Mo) (hT : Tests G C) (h9 : H9 N Mo) (h10 : H10 N Mo)
    (w : WVec N) (u : UVec C) {b : Label} (hb : b ∈ band G C Mo) :
    nsq C.K (fun x => (∑ j ∈ res G C, Eb N Mo w j b x) + ∑ i ∈ res G C, Fb G C Mo u i b x)
        / (C.K.rlow * N.Λb b)
      ≤ T4 N Mo w b + T9 N Mo w u b := by
  have h0 := hs.box.r_nonneg
  have hB : Proj.CellBasis C.K N.bas := Proj.CellBasis.of_box hs.box
  have hrl : 0 < C.K.rlow := Proj.rlow_pos h0
  obtain ⟨hk, hΛ0, -⟩ := h10 b hb
  have ha : 0 < C.K.rlow * N.Λb b := mul_pos hrl hΛ0
  have hbu : b ∈ res G C ∪ band G C Mo := mem_union_right _ hb
  have mE : ∀ j, MemLp (Eb N Mo w j b) 2 C.K.nu := fun j =>
    Proj.memLp_nu_of_continuousOn (cont_Eb hs.model w j b) 2
  have mF : ∀ i ∈ res G C, MemLp (Fb G C Mo u i b) 2 C.K.nu := fun i hi =>
    Proj.memLp_nu_of_continuousOn (cont_Fb hs.model hT u hi b) 2
  set Pb : Pos → Fam := fun x => ∑ j ∈ res G C, Eb N Mo w j b x with hPb
  set Rb : Pos → Fam := fun x => ∑ i ∈ res G C, Fb G C Mo u i b x with hRb
  have mPb : MemLp Pb 2 C.K.nu := memLp_finsetSum _ fun j _ => mE j
  have mRb : MemLp Rb 2 C.K.nu := memLp_finsetSum _ fun i hi => mF i hi
  have mPi : ∀ l, MemLp (PiB N Mo l b w) 2 C.K.nu := fun l =>
    (memLp_finsetSum (Rset G C l) fun j _ => mE j :
      MemLp (fun x => ∑ j ∈ Rset G C l, Eb N Mo w j b x) 2 C.K.nu)
  have mRr : ∀ l, MemLp (RrB G C Mo l b u) 2 C.K.nu := fun l =>
    (memLp_finsetSum (Rset G C l) fun i hi => mF i (mem_filter.1 hi).1 :
      MemLp (fun x => ∑ i ∈ Rset G C l, Fb G C Mo u i b x) 2 C.K.nu)
  have eR : Rb = fun x => ∑ l ∈ Blocks G, RrB G C Mo l b u x := by
    funext x
    exact (sum_blocks_fam (G := G) (C := C) fun i => Fb G C Mo u i b x).symm
  set Zl : ℤ → Pos → Fam := fun l x => PiB N Mo l b w x + RrB G C Mo l b u x with hZl
  have eZ : (fun x => Pb x + Rb x) = fun x => ∑ l ∈ Blocks G, Zl l x := by
    funext x
    simp only [hZl, sum_add_distrib]
    congr 1
    · exact (sum_blocks_fam (G := G) (C := C) fun j => Eb N Mo w j b x).symm
    · exact congrFun eR x
  have hzero : ∀ l ∈ Blocks G, N.α b l = 0 → ∀ x, Zl l x = 0 := by
    intro l hl hα x
    have hno : ¬∃ i ∈ Rset G C l, b - i ∈ Mo.harm := fun h => (h9.α_pos b hbu l hl h).ne' hα
    have h1 : PiB N Mo l b w x = 0 := by
      show (∑ j ∈ Rset G C l, Eb N Mo w j b x) = 0
      refine sum_eq_zero fun j hj => ?_
      rw [Eb_zero hs.model w fun h => hno ⟨j, hj, h⟩]
    have h2 : RrB G C Mo l b u x = 0 := by
      show (∑ i ∈ Rset G C l, Fb G C Mo u i b x) = 0
      refine sum_eq_zero fun i hi => ?_
      rw [Fb_zero hs.model u fun h => hno ⟨i, hi, h⟩]
    simp only [hZl, h1, h2, add_zero]
  have hpsq : psq C.K N.bas N.Q (fun x => Pb x + Rb x)
      ≤ ∑ l ∈ Blocks G, psq C.K N.bas N.Q (Zl l) / N.α b l := by
    rw [eZ]
    exact Proj.psq_sum_le N.Q (Blocks G) Zl (fun l _ => (mPi l).add (mRr l)) (fun l => N.α b l)
      (fun l hl => h9.α_nonneg b hbu l hl) (h9.α_sum b hbu) hzero
  have hqZ : qsq C.K N.bas N.Q (fun x => Pb x + Rb x)
      ≤ qsq C.K N.bas N.Q Pb / N.θB + qsq C.K N.bas N.Q Rb / (1 - N.θB) :=
    Proj.qsq_add_le hB N.Q mPb mRb h9.θ_pos h9.θ_lt
  have hqR : qsq C.K N.bas N.Q Rb
      ≤ ∑ l ∈ Blocks G, qsq C.K N.bas N.Q (RrB G C Mo l b u) / N.α b l := by
    rw [eR]
    refine Proj.qsq_sum_le hB N.Q (Blocks G) (fun l => RrB G C Mo l b u) (fun l _ => mRr l) (fun l => N.α b l)
      (fun l hl => h9.α_nonneg b hbu l hl) (h9.α_sum b hbu) fun l hl hα x => ?_
    have hno : ¬∃ i ∈ Rset G C l, b - i ∈ Mo.harm := fun h => (h9.α_pos b hbu l hl h).ne' hα
    show (∑ i ∈ Rset G C l, Fb G C Mo u i b x) = 0
    refine sum_eq_zero fun i hi => ?_
    rw [Fb_zero hs.model u fun h => hno ⟨i, hi, h⟩]
  -- the matrix part, split by the harmonics
  have h0mem : (0 : ℤ) ∈ Blocks G := by
    rw [Blocks, Finset.mem_Icc]; omega
  set pick : Label → ℤ := fun a => if b - a ∈ res G C then (b - a).2 else 0 with hpick
  have hpk : ∀ a, pick a ∈ Blocks G := by
    intro a
    simp only [hpick]
    split_ifs with h
    · exact res_block h
    · exact h0mem
  set V : Label → Pos → Fam := fun a x =>
    if b - a ∈ res G C then Aa C Mo a (Xp N w (b - a)) x else 0 with hV
  set W : Label → Pos → Vec := fun a x =>
    if b - a ∈ res G C then x.1 • Da C Mo a (Xp N w (b - a)) x else 0 with hW
  have mV : ∀ a, MemLp (V a) 2 C.K.nu := by
    intro a
    refine Proj.memLp_nu_of_continuousOn ?_ 2
    by_cases h : b - a ∈ res G C
    · simp only [hV, if_pos h]
      exact cont_Aa hs.model _ (Proj.continuous_sT _ _) (Proj.continuous_vT _ _)
    · simp only [hV, if_neg h]; exact continuousOn_const
  have mW : ∀ a, MemLp (W a) 2 C.K.nu := by
    intro a
    refine Proj.memLp_nu_of_continuousOn ?_ 2
    by_cases h : b - a ∈ res G C
    · simp only [hW, if_pos h]
      exact continuous_fst.continuousOn.smul (cont_Da hs.model _ (Proj.continuous_sT _ _))
    · simp only [hW, if_neg h]; exact continuousOn_const
  set L : Vec →L[ℝ] Fam :=
    (LinearMap.toContinuousLinearMap ((1 / 2 : ℂ) • JcL (kOf G.m b))).restrictScalars ℝ with hL
  have mSV : MemLp (fun x => ∑ a ∈ Mo.harm, V a x) 2 C.K.nu := memLp_finsetSum _ fun a _ => mV a
  have mSW : MemLp (fun x => ∑ a ∈ Mo.harm, W a x) 2 C.K.nu := memLp_finsetSum _ fun a _ => mW a
  have mLW : MemLp (fun x => L (∑ a ∈ Mo.harm, W a x)) 2 C.K.nu := L.comp_memLp' mSW
  have eP : Pb = fun x => (∑ a ∈ Mo.harm, V a x) + L (∑ a ∈ Mo.harm, W a x) := by
    funext x
    simp only [hPb, Eb, sum_add_distrib]
    congr 1
    · exact reindex_diff (res G C) Mo.harm b (fun j a => Aa C Mo a (Xp N w j) x)
        (fun j a h => Aa_zero hs.model h _ x)
    · have e := reindex_diff (res G C) Mo.harm b (fun j a => x.1 • Da C Mo a (Xp N w j) x)
        (fun j a h => by rw [Da_zero hs.model h, smul_zero])
      simp only [hW]
      rw [← e, map_sum]
      refine sum_congr rfl fun j _ => ?_
      show (1 / 2 : ℂ) • x.1 • Jc (kOf G.m b) (Da C Mo (b - j) (Xp N w j) x)
        = (1 / 2 : ℂ) • Jc (kOf G.m b) (x.1 • Da C Mo (b - j) (Xp N w j) x)
      rw [Jc_rsmul]
  have hK1 : 0 < |(kOf G.m b : ℝ)| - 1 := by
    have : (2 : ℝ) ≤ |(kOf G.m b : ℝ)| := by exact_mod_cast hk
    linarith
  have hLb : ∀ z : Vec, ‖L z‖ ^ 2 ≤ 1 / (4 * (|(kOf G.m b : ℝ)| - 1) ^ 2) * ‖z‖ ^ 2 := by
    intro z
    have e : L z = (1 / 2 : ℂ) • Jc (kOf G.m b) z := rfl
    have n : ‖L z‖ ≤ 1 / 2 * (‖z‖ / (|(kOf G.m b : ℝ)| - 1)) := by
      rw [e, norm_smul]
      have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [this]
      exact mul_le_mul_of_nonneg_left (Alg.norm_Jc_le hk z) (by norm_num)
    refine (pow_le_pow_left₀ (norm_nonneg _) n 2).trans_eq ?_
    generalize |(kOf G.m b : ℝ)| - 1 = K
    ring
  have hqV : qsq C.K N.bas N.Q (fun x => ∑ a ∈ Mo.harm, V a x)
      ≤ ∑ a ∈ Mo.harm, qsq C.K N.bas N.Q (V a) / N.wS (pick a) a :=
    Proj.qsq_sum_le hB N.Q Mo.harm V (fun a _ => mV a) (fun a => N.wS (pick a) a)
      (fun a ha => (h9.w_pos _ (hpk a) a ha).1.le) ((h9.wS_sum pick hpk).trans (by norm_num))
      (fun a ha h => absurd h (h9.w_pos _ (hpk a) a ha).1.ne')
  have hqW : qsq C.K N.bas N.Q (fun x => ∑ a ∈ Mo.harm, W a x)
      ≤ ∑ a ∈ Mo.harm, qsq C.K N.bas N.Q (W a) / N.wV (pick a) a :=
    Proj.qsq_sum_le hB N.Q Mo.harm W (fun a _ => mW a) (fun a => N.wV (pick a) a)
      (fun a ha => (h9.w_pos _ (hpk a) a ha).2.le) ((h9.wV_sum pick hpk).trans (by norm_num))
      (fun a ha h => absurd h (h9.w_pos _ (hpk a) a ha).2.ne')
  have hqL : qsq C.K N.bas N.Q (fun x => L (∑ a ∈ Mo.harm, W a x))
      ≤ 1 / (4 * (|(kOf G.m b : ℝ)| - 1) ^ 2) * qsq C.K N.bas N.Q (fun x => ∑ a ∈ Mo.harm, W a x) :=
    Proj.qsq_le_of_norm_le hB N.Q L hLb mSW
  have hqP : qsq C.K N.bas N.Q Pb
      ≤ ∑ a ∈ Mo.harm, (5 / 4 * (qsq C.K N.bas N.Q (V a) / N.wS (pick a) a)
        + 5 / (4 * (|(kOf G.m b : ℝ)| - 1) ^ 2) * (qsq C.K N.bas N.Q (W a) / N.wV (pick a) a)) := by
    have h1 := Proj.qsq_add_le hB N.Q mSV mLW (θ := 4 / 5) (by norm_num) (by norm_num)
    rw [← eP] at h1
    have h2 := hqL.trans (mul_le_mul_of_nonneg_left hqW (by positivity))
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    have e : 5 / (4 * (|(kOf G.m b : ℝ)| - 1) ^ 2) * ∑ a ∈ Mo.harm, qsq C.K N.bas N.Q (W a) / N.wV (pick a) a
        = 5 * (1 / (4 * (|(kOf G.m b : ℝ)| - 1) ^ 2)
          * ∑ a ∈ Mo.harm, qsq C.K N.bas N.Q (W a) / N.wV (pick a) a) := by ring
    rw [e]
    have e5 : (1 : ℝ) - 4 / 5 = 1 / 5 := by norm_num
    rw [e5] at h1
    linarith
  have hT4 : qsq C.K N.bas N.Q Pb / N.θB / (C.K.rlow * N.Λb b) ≤ T4 N Mo w b := by
    refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hqP h9.θ_pos.le) ha.le).trans ?_
    rw [sum_div, sum_div]
    refine sum_le_sum fun a _ => le_of_eq ?_
    by_cases h : b - a ∈ res G C
    · have e1 : V a = Aa C Mo a (Xp N w (b - a)) := by funext x; simp only [hV, if_pos h]
      have e2 : W a = fun x => x.1 • Da C Mo a (Xp N w (b - a)) x := by funext x; simp only [hW, if_pos h]
      have e3 : pick a = (b - a).2 := by simp only [hpick, if_pos h]
      rw [if_pos h, e1, e2, e3]
      generalize |(kOf G.m b : ℝ)| - 1 = K
      ring
    · have e1 : V a = fun _ => 0 := by funext x; simp only [hV, if_neg h]
      have e2 : W a = fun _ => 0 := by funext x; simp only [hW, if_neg h]
      rw [if_neg h, e1, e2, qsq_zero, qsq_zero']
      simp
  have hT9 : T9 N Mo w u b
      = (∑ l ∈ Blocks G, psq C.K N.bas N.Q (Zl l) / N.α b l) / (C.K.rlow * N.Λb b)
        + (∑ l ∈ Blocks G, qsq C.K N.bas N.Q (RrB G C Mo l b u) / N.α b l) / (1 - N.θB)
          / (C.K.rlow * N.Λb b) := by
    unfold T9
    rw [sum_add_distrib, sum_div, sum_div, sum_div]
    congr 1
    · refine sum_congr rfl fun l _ => ?_
      simp only [hZl]
      ring
    · refine sum_congr rfl fun l _ => ?_
      generalize 1 - N.θB = t
      ring
  have htot : nsq C.K (fun x => Pb x + Rb x)
      ≤ (∑ l ∈ Blocks G, psq C.K N.bas N.Q (Zl l) / N.α b l)
        + (qsq C.K N.bas N.Q Pb / N.θB
          + (∑ l ∈ Blocks G, qsq C.K N.bas N.Q (RrB G C Mo l b u) / N.α b l) / (1 - N.θB)) := by
    rw [Proj.nsq_eq_psq_add_qsq C.K N.bas N.Q]
    have h1 : 0 ≤ 1 - N.θB := by linarith [h9.θ_lt]
    exact add_le_add hpsq (hqZ.trans (add_le_add le_rfl (div_le_div_of_nonneg_right hqR h1)))
  refine (div_le_div_of_nonneg_right htot ha.le).trans ?_
  rw [add_div, add_div, hT9]
  linarith

end

end Common.CellForm.BandP

namespace Common.CellForm

open MeasureTheory Set Matrix Finset Common.CellForm.BandCont Common.CellForm.BandP
open scoped ComplexConjugate InnerProductSpace ENNReal

/-- **Step 9.** The band labels. -/
theorem band_labels : band_labels_statement := by
  intro G C N U P Mo hs hT h2 h9 h10 _ hκ hg0 w u
  have h0 := hs.box.r_nonneg
  have hrl : 0 < C.K.rlow := Proj.rlow_pos h0
  rw [sum_amounts w u, add_assoc, band_linear hs hT h10 w u, ← sum_add_distrib, ← sum_neg_distrib]
  refine sum_le_sum fun b hb => ?_
  have ha : 0 < C.K.rlow * N.Λb b := mul_pos hrl (h10 b hb).2.1
  have hUs : MemLp (hat U.s b) 2 C.K.nu := Proj.memLp_nu_of_mu h0 (Pars.memLp_hat hs.field.s2 b)
  have mZ : MemLp (fun x => (∑ j ∈ res G C, Eb N Mo w j b x) + ∑ i ∈ res G C, Fb G C Mo u i b x) 2 C.K.nu :=
    (memLp_finsetSum _ fun j _ => Proj.memLp_nu_of_continuousOn (cont_Eb hs.model w j b) 2 :
        MemLp (fun x => ∑ j ∈ res G C, Eb N Mo w j b x) 2 C.K.nu).add
      (memLp_finsetSum _ fun i hi => Proj.memLp_nu_of_continuousOn (cont_Fb hs.model hT u hi b) 2 :
        MemLp (fun x => ∑ i ∈ res G C, Fb G C Mo u i b x) 2 C.K.nu)
  have h1 := band_own hs h2 h10 hκ hg0 hb
  have h3 := Proj.two_re_ipK_ge hUs mZ ha
  have h4 := band_square hs hT h9 h10 w u hb
  linarith

end Common.CellForm

#print axioms Common.CellForm.band_labels
