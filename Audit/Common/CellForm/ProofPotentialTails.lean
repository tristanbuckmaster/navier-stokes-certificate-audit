import Audit.Common.CellForm.Statements
import Audit.Common.CellForm.HelpProjection
import Audit.Common.CellForm.HelpParseval

/-!
# `Common/CellForm.md`, step 6: `potential_tails`

`X` against the tail `U_t^⊥` of a resolved label `t`. All the sources of one target `t` are collected: with
`F = r̂(a_s + a_ω C*C)s_{X_t}`, `F' = r̂ a_v v_{X_t}`, the part with `t` is
`2 Re[(s_t^⊥, F + Σ_a A_a(X_{t−a})) + (v_t^⊥, F' + Σ_a ½D_a(X_{t−a}))]`. The first term has the share 1/20, the
term `a` the share `w(a)` of the block of its source.
-/

namespace Common.CellForm.PotTails

open MeasureTheory Set Matrix Finset Common.CellForm.Proj
open scoped ComplexConjugate InnerProductSpace

noncomputable section

/-! ## The potentials of a polynomial pair are continuous on the cell -/

lemma continuous_Lpot_left (c : Vec) : Continuous fun M : Mat => Lpot M c :=
  LinearMap.continuous_of_finiteDimensional (Lpot.flip c)

lemma continuousOn_Lpot {A : Set Pos} {M : Pos → Mat} {v : Pos → Vec} (hM : ContinuousOn M A)
    (hv : ContinuousOn v A) : ContinuousOn (fun x => Lpot (M x) (v x)) A := by
  have e : (fun x => Lpot (M x) (v x)) = fun x => ∑ i, v x i • Lpot (M x) (EuclideanSpace.single i 1) := by
    funext x
    have hc : v x = ∑ k, v x k • EuclideanSpace.single k (1 : ℂ) := by
      have h := (EuclideanSpace.basisFun (Fin 3) ℂ).sum_repr (v x)
      simpa using h.symm
    conv_lhs => rw [hc]
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => map_smul _ _ _
  rw [e]
  refine continuousOn_finsetSum _ fun i _ => ?_
  exact ((PiLp.continuous_apply 2 _ i).comp_continuousOn hv).smul
    ((continuous_Lpot_left _).comp_continuousOn hM)

lemma continuousOn_LpotT {A : Set Pos} {M : Pos → Mat} {s : Pos → Fam} (hM : ContinuousOn M A)
    (hs : ContinuousOn s A) : ContinuousOn (fun x => LpotT (M x) (s x)) A := by
  have e : (fun x => LpotT (M x) (s x))
      = fun x => WithLp.toLp 2 fun k => ∑ p, Lpot (M x) (EuclideanSpace.single k 1) p * s x p := rfl
  rw [e]
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun k => ?_)
  refine continuousOn_finsetSum _ fun p _ => ?_
  exact ((PiLp.continuous_apply 2 _ p).comp_continuousOn ((continuous_Lpot_left _).comp_continuousOn hM)).mul
    ((PiLp.continuous_apply 2 _ p).comp_continuousOn hs)

lemma continuousOn_mulVec {A : Set Pos} {M : Pos → Mat} {v : Pos → Vec} (hM : ContinuousOn M A)
    (hv : ContinuousOn v A) : ContinuousOn (fun x => Matrix.toEuclideanLin (M x) (v x)) A := by
  have h : Continuous fun p : Mat × Vec => (WithLp.toLp 2 (p.1 *ᵥ p.2.ofLp) : Vec) :=
    (PiLp.continuous_toLp 2 _).comp
      (continuous_fst.matrix_mulVec ((PiLp.continuous_ofLp 2 _).comp continuous_snd))
  exact h.comp_continuousOn (hM.prodMk hv)

lemma continuous_rhat (K : Rect) : Continuous fun x : Pos => K.rhat x.1 := by
  by_cases h : K.r₁ = 0
  · simp only [Rect.rhat, if_pos h]; exact continuous_const
  · simp only [Rect.rhat, if_neg h]; exact continuous_fst

lemma memLp_Aa (C : CellSpec) (Mo : Model) (hMo : Mo.Good C.K.set) (a : Label) {F : Pair Pos}
    (hs : Continuous F.s) (hv : Continuous F.v) : MemLp (Aa C Mo a F) 2 C.K.nu := by
  refine memLp_nu_of_continuousOn ?_ 2
  have h1 : ContinuousOn (fun x => curl (F.s x)) C.K.set := (curlR.continuous.comp hs).continuousOn
  have h2 := adjR.continuous.comp_continuousOn (continuousOn_mulVec (hMo.cont a).1 h1)
  have h3 := continuousOn_Lpot (hMo.cont a).2.1 hv.continuousOn
  exact (continuous_rhat C.K).continuousOn.smul (h2.neg.add (h3.const_smul (1 / 2 : ℂ)))

lemma memLp_Da (C : CellSpec) (Mo : Model) (hMo : Mo.Good C.K.set) (a : Label) {F : Pair Pos}
    (hs : Continuous F.s) : MemLp (Da C Mo a F) 2 C.K.nu :=
  memLp_nu_of_continuousOn ((continuous_rhat C.K).continuousOn.smul
    (continuousOn_LpotT (hMo.cont a).2.1 hs.continuousOn)) 2

/-! ## Pairing, re-indexing, shares -/

lemma ipK_sum_right {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {K : Rect} {F : Pos → E}
    (hF : MemLp F 2 K.nu) {ι : Type*} (s : Finset ι) (H : ι → Pos → E) (hH : ∀ i ∈ s, MemLp (H i) 2 K.nu) :
    ipK K F (fun x => ∑ i ∈ s, H i x) = ∑ i ∈ s, ipK K F (H i) := by
  unfold ipK
  simp only [inner_sum]
  exact integral_finsetSum _ fun i hi => integrable_inner hF (hH i hi)

lemma ipK_half {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] (K : Rect) (F H : Pos → E) :
    ipK K F (fun x => (1 / 2 : ℝ) • H x) = (1 / 2 : ℂ) * ipK K F H := by
  unfold ipK
  simp only [inner_rsmul_right]
  rw [integral_const_mul]
  norm_num

/-- From sources `(j, a)` with the target `j + a` to targets `t` with the source `t − a`. -/
lemma reindex {M : Type*} [AddCommMonoid M] (R H : Finset Label) (f : Label → Label → M) :
    (∑ j ∈ R, ∑ a ∈ H, if j + a ∈ R then f (j + a) a else 0)
      = ∑ t ∈ R, ∑ a ∈ H.filter (fun a => t - a ∈ R), f t a := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun j => j + a) (fun t => t - a) (fun j hj => ?_) (fun t ht => ?_)
    (fun j _ => add_sub_cancel_right j a) (fun t _ => sub_add_cancel t a) (fun j _ => rfl)
  · rw [Finset.mem_filter] at hj ⊢
    exact ⟨hj.2, by rw [add_sub_cancel_right]; exact hj.1⟩
  · rw [Finset.mem_filter] at ht ⊢
    exact ⟨ht.2, by rw [sub_add_cancel]; exact ht.1⟩

lemma res_block {G : Globals} {C : CellSpec} {j : Label} (hj : j ∈ res G C) : j.2 ∈ Blocks G :=
  (Finset.mem_product.1 hj).2

/-- The shares of the sources of one target add up to at most 19/20. -/
lemma share_sum {G : Globals} {C : CellSpec} (H : Finset Label) (w : ℤ → Label → ℝ)
    (hpos : ∀ l ∈ Blocks G, ∀ a ∈ H, 0 < w l a)
    (hsum : ∀ pick : Label → ℤ, (∀ a, pick a ∈ Blocks G) → ∑ a ∈ H, w (pick a) a ≤ 19 / 20) (t : Label) :
    ∑ a ∈ H.filter (fun a => t - a ∈ res G C), w (t - a).2 a ≤ 19 / 20 := by
  set pick : Label → ℤ := fun a => if t - a ∈ res G C then (t - a).2 else 0 with hp
  have h0 : (0 : ℤ) ∈ Blocks G := Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have hmem : ∀ a, pick a ∈ Blocks G := fun a => by
    simp only [hp]
    split
    · exact res_block ‹_›
    · exact h0
  have e : ∑ a ∈ H.filter (fun a => t - a ∈ res G C), w (t - a).2 a
      = ∑ a ∈ H.filter (fun a => t - a ∈ res G C), w (pick a) a :=
    Finset.sum_congr rfl fun a ha => by rw [hp]; simp only [if_pos (Finset.mem_filter.1 ha).2]
  rw [e]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun a ha _ => (hpos _ (hmem a) a ha).le).trans (hsum pick hmem)

/-! ## `q[a](X, U^⊥)` as two pairings -/

lemma qc_eq_ipK {K : Rect} (h0 : 0 ≤ K.r₁) (aω aS aV : ℝ) {X P : Pair Pos}
    (i1 : MemLp (fun x => K.rhat x.1 • abR aS aω (X.s x)) 2 K.nu)
    (i2 : MemLp (fun x => K.rhat x.1 • (aV • X.v x)) 2 K.nu) (ps : MemLp P.s 2 K.nu) (pv : MemLp P.v 2 K.nu) :
    qc K (aω, aS, aV) X P = (ipK K P.s (fun x => K.rhat x.1 • abR aS aω (X.s x))).re
      + (ipK K P.v (fun x => K.rhat x.1 • (aV • X.v x))).re := by
  have j1 : Integrable (fun x => (⟪P.s x, K.rhat x.1 • abR aS aω (X.s x)⟫_ℂ).re) K.nu :=
    Complex.reCLM.integrable_comp (integrable_inner ps i1)
  have j2 : Integrable (fun x => (⟪P.v x, K.rhat x.1 • (aV • X.v x)⟫_ℂ).re) K.nu :=
    Complex.reCLM.integrable_comp (integrable_inner pv i2)
  have e1 : (ipK K P.s (fun x => K.rhat x.1 • abR aS aω (X.s x))).re
      = ∫ x, (⟪P.s x, K.rhat x.1 • abR aS aω (X.s x)⟫_ℂ).re ∂K.nu := (integral_re (integrable_inner ps i1)).symm
  have e2 : (ipK K P.v (fun x => K.rhat x.1 • (aV • X.v x))).re
      = ∫ x, (⟪P.v x, K.rhat x.1 • (aV • X.v x)⟫_ℂ).re ∂K.nu := (integral_re (integrable_inner pv i2)).symm
  rw [e1, e2, ← integral_add j1 j2]
  unfold qc
  rw [integral_mu h0]
  congr 1; funext x
  have s1 : (⟪curl (X.s x), curl (P.s x)⟫_ℂ).re = (⟪curl (P.s x), curl (X.s x)⟫_ℂ).re :=
    inner_re_symm (𝕜 := ℂ) (curl (X.s x)) (curl (P.s x))
  have s2 : (⟪X.s x, P.s x⟫_ℂ).re = (⟪P.s x, X.s x⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) (X.s x) (P.s x)
  have s3 : (⟪X.v x, P.v x⟫_ℂ).re = (⟪P.v x, X.v x⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) (X.v x) (P.v x)
  simp only [smul_eq_mul, s1, s2, s3, abR_apply, rsmul aV, inner_rsmul_right, inner_add_right, inner_smul_right,
    LinearMap.adjoint_inner_right, Complex.re_ofReal_mul, Complex.add_re]
  ring

end

end Common.CellForm.PotTails

namespace Common.CellForm

open MeasureTheory Set Matrix Finset Common.CellForm.Proj Common.CellForm.PotTails
open scoped ComplexConjugate InnerProductSpace

/-- **Step 6.** -/
theorem potential_tails : potential_tails_statement := by
  intro G C N U P Mo hst t hco h7 h9
  have hb : CellBasis C.K N.bas := CellBasis.of_box hst.box
  have h0 : 0 ≤ C.K.r₁ := hst.box.r_nonneg
  have hQ : 1 ≤ N.Q := one_le_Q hst.box
  set w : WVec N := wof N t with hw
  -- what one source pays for one target, and the terms with 20
  set g : Label → Label → ℝ := fun τ a =>
    1 / (N.βs τ * N.wS (τ - a).2 a) * qsq C.K N.bas N.Q (Aa C Mo a (Xp N w (τ - a)))
      + 1 / (4 * N.βv τ * N.wV (τ - a).2 a) * qsq C.K N.bas (N.Q - 1) (Da C Mo a (Xp N w (τ - a))) with hg
  set T : Label → ℝ := fun j =>
    20 * bigA N j / N.βs j * topc C (N.Q + 1) * stopSq N j (unk N j 0 (w j))
      + 20 * N.aV j ^ 2 / N.βv j * topc C N.Q * vtopSq N j (unk N j 0 (w j)) with hT
  -- the sum of amount 4 over the blocks
  have amt : ∑ l ∈ Blocks G, amt4T N Mo l w
      = -(∑ τ ∈ res G C, ∑ a ∈ Mo.harm.filter (fun a => τ - a ∈ res G C), g τ a) - ∑ τ ∈ res G C, T τ := by
    have fib : ∀ f : ℤ → Label → ℝ,
        ∑ l ∈ Blocks G, ∑ j ∈ Rset G C l, f l j = ∑ j ∈ res G C, f j.2 j := by
      intro f
      rw [← Finset.sum_fiberwise_of_maps_to (s := res G C) (t := Blocks G) (g := fun j : Label => j.2)
        (fun j hj => res_block hj) (fun j => f j.2 j)]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j hj => ?_
      rw [(Finset.mem_filter.1 hj).2]
    unfold amt4T
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, fib, fib, ← reindex (res G C) Mo.harm g]
    congr 2
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
    split_ifs
    · simp only [hg, add_sub_cancel_right]
    · rfl
  -- `PT` by targets
  have pt : PT N Mo U w = 2 * ∑ τ ∈ res G C,
      (∑ a ∈ Mo.harm.filter (fun a => τ - a ∈ res G C),
        pterm C Mo (perpPair N U τ) a (Xp N w (τ - a))).re := by
    unfold PT
    rw [← Complex.re_sum, ← reindex (res G C) Mo.harm
      (fun τ a => pterm C Mo (perpPair N U τ) a (Xp N w (τ - a)))]
    simp only [add_sub_cancel_right]
  -- one target
  have key : ∀ τ ∈ res G C,
      -(∑ a ∈ Mo.harm.filter (fun a => τ - a ∈ res G C), g τ a) - T τ
        - (N.βs τ * nsq C.K (perpPair N U τ).s + N.βv τ * nsq C.K (perpPair N U τ).v)
      ≤ 2 * (∑ a ∈ Mo.harm.filter (fun a => τ - a ∈ res G C),
            pterm C Mo (perpPair N U τ) a (Xp N w (τ - a))).re
        + 2 * qc C.K (N.aω τ, N.aS τ, N.aV τ) (Xp N w τ) (perpPair N U τ) := by
    intro τ hτ
    set S := Mo.harm.filter (fun a => τ - a ∈ res G C) with hS
    have hSm : ∀ a ∈ S, a ∈ Mo.harm ∧ τ - a ∈ res G C := fun a ha => Finset.mem_filter.1 ha
    obtain ⟨_, _, _, _, _, hβs, hβv, _, _⟩ := h7 τ hτ
    have nus : MemLp (hat U.s τ) 2 C.K.nu := memLp_nu_of_mu h0 (Pars.memLp_hat hst.field.s2 τ)
    have nuv : MemLp (hat U.v τ) 2 C.K.nu := memLp_nu_of_mu h0 (Pars.memLp_hat hst.field.v2 τ)
    have pns : MemLp (perpPair N U τ).s 2 C.K.nu := memLp_perpPair_s nus
    have pnv : MemLp (perpPair N U τ).v 2 C.K.nu := memLp_perpPair_v nuv
    set F : Pos → Fam := fun x => C.K.rhat x.1 • abR (N.aS τ) (N.aω τ) ((Xp N w τ).s x) with hF
    set F' : Pos → Vec := fun x => C.K.rhat x.1 • (N.aV τ • (Xp N w τ).v x) with hF'
    set A : Label → Pos → Fam := fun a => Aa C Mo a (Xp N w (τ - a)) with hA
    set D : Label → Pos → Vec := fun a x => (1 / 2 : ℝ) • Da C Mo a (Xp N w (τ - a)) x with hD
    have cs : ∀ j, Continuous (Xp N w j).s := fun j => continuous_sT j _
    have cv : ∀ j, Continuous (Xp N w j).v := fun j => continuous_vT j _
    have mF : MemLp F 2 C.K.nu := memLp_nu_of_continuousOn
      ((continuous_rhat C.K).smul ((abR (N.aS τ) (N.aω τ)).continuous.comp (cs τ))).continuousOn 2
    have mF' : MemLp F' 2 C.K.nu := memLp_nu_of_continuousOn
      ((continuous_rhat C.K).smul ((cv τ).const_smul (N.aV τ))).continuousOn 2
    have mA : ∀ a ∈ S, MemLp (A a) 2 C.K.nu := fun a _ => memLp_Aa C Mo hst.model a (cs _) (cv _)
    have mDa : ∀ a, MemLp (Da C Mo a (Xp N w (τ - a))) 2 C.K.nu := fun a => memLp_Da C Mo hst.model a (cs _)
    have mD : ∀ a ∈ S, MemLp (D a) 2 C.K.nu := fun a _ => (mDa a).const_smul (1 / 2 : ℝ)
    have mSA : MemLp (fun x => ∑ a ∈ S, A a x) 2 C.K.nu := memLp_finsetSum S mA
    have mSD : MemLp (fun x => ∑ a ∈ S, D a x) 2 C.K.nu := memLp_finsetSum S mD
    have mGs : MemLp (fun x => F x + ∑ a ∈ S, A a x) 2 C.K.nu := mF.add mSA
    have mGv : MemLp (fun x => F' x + ∑ a ∈ S, D a x) 2 C.K.nu := mF'.add mSD
    -- the pairings
    have c1 := two_re_ipK_perp_ge hb N.Q nus mGs hβs
    have c2 := two_re_ipK_perp_ge hb (N.Q - 1) nuv mGv hβv
    rw [← nsq_perpPair_s (N := N) hb nus] at c1
    rw [← nsq_perpPair_v (N := N) hb nuv] at c2
    change _ ≤ 2 * (ipK C.K (perpPair N U τ).s (fun x => F x + ∑ a ∈ S, A a x)).re at c1
    change _ ≤ 2 * (ipK C.K (perpPair N U τ).v (fun x => F' x + ∑ a ∈ S, D a x)).re at c2
    have eP : ∑ a ∈ S, pterm C Mo (perpPair N U τ) a (Xp N w (τ - a))
        = ipK C.K (perpPair N U τ).s (fun x => ∑ a ∈ S, A a x)
          + ipK C.K (perpPair N U τ).v (fun x => ∑ a ∈ S, D a x) := by
      rw [ipK_sum_right pns S A mA, ipK_sum_right pnv S D mD, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hD]
      simp only [pterm, ipK_half, hA]
    have eq := qc_eq_ipK h0 (N.aω τ) (N.aS τ) (N.aV τ) (X := Xp N w τ) (P := perpPair N U τ) mF mF' pns pnv
    change _ = (ipK C.K (perpPair N U τ).s F).re + (ipK C.K (perpPair N U τ).v F').re at eq
    rw [ipK_add_right pns mF mSA, Complex.add_re] at c1
    rw [ipK_add_right pnv mF' mSD, Complex.add_re] at c2
    -- the shares
    have sS : (1 / 20 : ℝ) + ∑ a ∈ S, N.wS (τ - a).2 a ≤ 1 := by
      have := share_sum (C := C) Mo.harm N.wS (fun l hl a ha => (h9.w_pos l hl a ha).1) h9.wS_sum τ
      rw [← hS] at this
      linarith
    have sV : (1 / 20 : ℝ) + ∑ a ∈ S, N.wV (τ - a).2 a ≤ 1 := by
      have := share_sum (C := C) Mo.harm N.wV (fun l hl a ha => (h9.w_pos l hl a ha).2) h9.wV_sum τ
      rw [← hS] at this
      linarith
    have wpos : ∀ a ∈ S, 0 < N.wS (τ - a).2 a ∧ 0 < N.wV (τ - a).2 a := fun a ha =>
      h9.w_pos _ (res_block (hSm a ha).2) a (hSm a ha).1
    have d1 := qsq_add_sum_le hb N.Q mF S A mA (1 / 20) (fun a => N.wS (τ - a).2 a) (by norm_num)
      (fun a ha => (wpos a ha).1.le) sS (fun a ha h => absurd h (wpos a ha).1.ne')
    have d2 := qsq_add_sum_le hb (N.Q - 1) mF' S D mD (1 / 20) (fun a => N.wV (τ - a).2 a) (by norm_num)
      (fun a ha => (wpos a ha).2.le) sV (fun a ha h => absurd h (wpos a ha).2.ne')
    -- the terms with 20
    have f1 : qsq C.K N.bas N.Q F ≤ bigA N τ * (topc C (N.Q + 1) * stopSq N τ (unk N τ 0 (w τ))) := by
      have e : F = fun x => C.K.rhat x.1 • ((N.aS τ : ℂ) • sT N τ (unk N τ 0 (w τ)) x
          + (N.aω τ : ℂ) • LinearMap.adjoint curl (curl (sT N τ (unk N τ 0 (w τ)) x))) := by
        funext x
        simp only [hF, abR_apply]
        rfl
      rw [e]
      exact qsq_rhat_alpha_beta_le hb (N.aS τ) (N.aω τ) τ _
    have f2 : qsq C.K N.bas (N.Q - 1) F'
        = N.aV τ ^ 2 * (topc C N.Q * vtopSq N τ (unk N τ 0 (w τ))) := by
      have e : F' = fun x => N.aV τ • (C.K.rhat x.1 • vT N τ (unk N τ 0 (w τ)) x) := by
        funext x
        exact smul_comm (C.K.rhat x.1) (N.aV τ) (vT N τ (unk N τ 0 (w τ)) x)
      rw [e, qsq_const_smul hb (N.Q - 1) (N.aV τ) (memLp_rhat_smul h0 (memLp_vT _ τ _)), qsq_rhat_vT hb hQ]
    have f3 : ∀ a, qsq C.K N.bas (N.Q - 1) (D a)
        = (1 / 4) * qsq C.K N.bas (N.Q - 1) (Da C Mo a (Xp N w (τ - a))) := by
      intro a
      rw [hD, qsq_const_smul hb (N.Q - 1) (1 / 2 : ℝ) (mDa a)]
      norm_num
    -- together
    have k1 : qsq C.K N.bas N.Q (fun x => F x + ∑ a ∈ S, A a x) / N.βs τ
        ≤ 20 * bigA N τ / N.βs τ * topc C (N.Q + 1) * stopSq N τ (unk N τ 0 (w τ))
          + ∑ a ∈ S, 1 / (N.βs τ * N.wS (τ - a).2 a) * qsq C.K N.bas N.Q (Aa C Mo a (Xp N w (τ - a))) := by
      have e : (20 * (bigA N τ * (topc C (N.Q + 1) * stopSq N τ (unk N τ 0 (w τ))))
            + ∑ a ∈ S, qsq C.K N.bas N.Q (A a) / N.wS (τ - a).2 a) / N.βs τ
          = 20 * bigA N τ / N.βs τ * topc C (N.Q + 1) * stopSq N τ (unk N τ 0 (w τ))
            + ∑ a ∈ S, 1 / (N.βs τ * N.wS (τ - a).2 a)
                * qsq C.K N.bas N.Q (Aa C Mo a (Xp N w (τ - a))) := by
        rw [add_div, Finset.sum_div]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun a _ => ?_
          rw [hA]
          ring
      rw [← e]
      refine div_le_div_of_nonneg_right (d1.trans (add_le_add ?_ le_rfl)) hβs.le
      linarith
    have k2 : qsq C.K N.bas (N.Q - 1) (fun x => F' x + ∑ a ∈ S, D a x) / N.βv τ
        ≤ 20 * N.aV τ ^ 2 / N.βv τ * topc C N.Q * vtopSq N τ (unk N τ 0 (w τ))
          + ∑ a ∈ S, 1 / (4 * N.βv τ * N.wV (τ - a).2 a)
              * qsq C.K N.bas (N.Q - 1) (Da C Mo a (Xp N w (τ - a))) := by
      have e : (20 * (N.aV τ ^ 2 * (topc C N.Q * vtopSq N τ (unk N τ 0 (w τ))))
            + ∑ a ∈ S, qsq C.K N.bas (N.Q - 1) (D a) / N.wV (τ - a).2 a) / N.βv τ
          = 20 * N.aV τ ^ 2 / N.βv τ * topc C N.Q * vtopSq N τ (unk N τ 0 (w τ))
            + ∑ a ∈ S, 1 / (4 * N.βv τ * N.wV (τ - a).2 a)
                * qsq C.K N.bas (N.Q - 1) (Da C Mo a (Xp N w (τ - a))) := by
        rw [add_div, Finset.sum_div]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun a _ => ?_
          rw [f3]
          ring
      rw [← e]
      refine div_le_div_of_nonneg_right (d2.trans (add_le_add ?_ le_rfl)) hβv.le
      rw [f2]
      linarith
    have eg : ∑ a ∈ S, g τ a
        = (∑ a ∈ S, 1 / (N.βs τ * N.wS (τ - a).2 a) * qsq C.K N.bas N.Q (Aa C Mo a (Xp N w (τ - a))))
          + ∑ a ∈ S, 1 / (4 * N.βv τ * N.wV (τ - a).2 a)
              * qsq C.K N.bas (N.Q - 1) (Da C Mo a (Xp N w (τ - a))) := by
      rw [← Finset.sum_add_distrib]
    have eT : T τ = 20 * bigA N τ / N.βs τ * topc C (N.Q + 1) * stopSq N τ (unk N τ 0 (w τ))
        + 20 * N.aV τ ^ 2 / N.βv τ * topc C N.Q * vtopSq N τ (unk N τ 0 (w τ)) := rfl
    rw [eg, eT, eP, eq, Complex.add_re]
    linarith
  -- the sum over the targets
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib] at hsum
  rw [amt, pt, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact hsum

end Common.CellForm

#print axioms Common.CellForm.potential_tails
