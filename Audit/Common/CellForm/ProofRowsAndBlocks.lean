import Audit.Common.CellForm.Statements
import Audit.Common.CellForm.HelpParseval
import Audit.Common.CellForm.HelpProjection

/-!
# Step 8 of `Common/CellForm.md`: rows against resolved labels

`theorem Common.CellForm.rows_and_blocks : rows_and_blocks_statement`.
-/

namespace Common.CellForm.RB

open MeasureTheory Set Matrix
open scoped ComplexConjugate InnerProductSpace ComplexOrder

noncomputable section

variable {G : Globals} {C : CellSpec}

/-! ## The cross product -/

lemma vcross_zero_left (b : Vec) : vcross 0 b = 0 := by
  unfold vcross; simp

lemma vcross_zero_right (a : Vec) : vcross a 0 = 0 := by
  unfold vcross; simp

lemma vcross_sum_left {ι : Type*} (s : Finset ι) (k : ι → ℂ) (a : ι → Vec) (b : Vec) :
    vcross (∑ c ∈ s, k c • a c) b = ∑ c ∈ s, k c • vcross (a c) b := by
  unfold vcross
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    WithLp.toLp_sum, WithLp.toLp_smul]

lemma vcross_sum_right {ι : Type*} (s : Finset ι) (k : ι → ℂ) (a : Vec) (b : ι → Vec) :
    vcross a (∑ c ∈ s, k c • b c) = ∑ c ∈ s, k c • vcross a (b c) := by
  unfold vcross
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, map_sum, map_smul, WithLp.toLp_sum, WithLp.toLp_smul]

lemma continuous_vcross : Continuous fun q : Vec × Vec => vcross q.1 q.2 := by
  unfold vcross
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  have h1 : ∀ k : Fin 3, Continuous fun q : Vec × Vec => q.1 k := fun k =>
    (PiLp.continuous_apply 2 _ k).comp continuous_fst
  have h2 : ∀ k : Fin 3, Continuous fun q : Vec × Vec => q.2 k := fun k =>
    (PiLp.continuous_apply 2 _ k).comp continuous_snd
  fin_cases i <;> simp only [cross_apply] <;> exact ((h1 _).mul (h2 _)).sub ((h1 _).mul (h2 _))

lemma continuous_vconj : Continuous fun a : Vec => vconj a := by
  unfold vconj
  exact (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => Complex.continuous_conj.comp (PiLp.continuous_apply 2 _ i))

lemma vconj_zero : vconj (0 : Vec) = 0 := by
  unfold vconj
  ext i
  simp

lemma continuous_rhat (K : Rect) : Continuous fun x : Pos => K.rhat x.1 := by
  unfold Rect.rhat
  by_cases h : K.r₁ = 0
  · simp only [if_pos h]; exact continuous_const
  · simp only [if_neg h]; exact continuous_fst

/-! ## `W_{is}u_i`, `O_{is}u_i`, one test field at a time -/

def WA (C : CellSpec) (Mo : Model) (i s : Label) (c : Fin (C.nt i)) (x : Pos) : Vec :=
  C.K.rhat x.1 • vcross (vconj (Mo.W (i - s) x)) (C.ψ i c x)

def OA (C : CellSpec) (Mo : Model) (i s : Label) (c : Fin (C.nt i)) (x : Pos) : Vec :=
  C.K.rhat x.1 • vcross (C.ψ i c x) (vconj (Mo.O (i - s) x))

lemma Wu_eq (Mo : Model) (i s : Label) (u : UVec C) :
    Wu C Mo i s u = fun x => ∑ c, u i c • WA C Mo i s c x := by
  funext x
  unfold Wu phi WA
  rw [vcross_sum_right, Finset.smul_sum]
  exact Finset.sum_congr rfl fun c _ => smul_comm _ _ _

lemma Ou_eq (Mo : Model) (i s : Label) (u : UVec C) :
    Ou C Mo i s u = fun x => ∑ c, u i c • OA C Mo i s c x := by
  funext x
  unfold Ou phi OA
  rw [vcross_sum_left, Finset.smul_sum]
  exact Finset.sum_congr rfl fun c _ => smul_comm _ _ _

lemma contOn_vcross {f g : Pos → Vec} {s : Set Pos} (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x => vcross (f x) (g x)) s :=
  continuous_vcross.comp_continuousOn (f := fun x => (f x, g x)) (hf.prodMk hg)

lemma contOn_vconj {f : Pos → Vec} {s : Set Pos} (hf : ContinuousOn f s) :
    ContinuousOn (fun x => vconj (f x)) s :=
  continuous_vconj.comp_continuousOn (f := f) hf

lemma contOn_rsmul {f : Pos → Vec} (K : Rect) (hf : ContinuousOn f K.set) :
    ContinuousOn (fun x => K.rhat x.1 • f x) K.set :=
  (continuous_rhat K).continuousOn.smul hf

lemma continuousOn_WA {Mo : Model} (hM : Mo.Good C.K.set) (hT : Tests G C) {i : Label} (hi : i ∈ res G C)
    (s : Label) (c : Fin (C.nt i)) : ContinuousOn (WA C Mo i s c) C.K.set :=
  contOn_rsmul C.K (contOn_vcross (contOn_vconj (hM.cont (i - s)).2.2.1) (hT.cont i hi c))

lemma continuousOn_OA {Mo : Model} (hM : Mo.Good C.K.set) (hT : Tests G C) {i : Label} (hi : i ∈ res G C)
    (s : Label) (c : Fin (C.nt i)) : ContinuousOn (OA C Mo i s c) C.K.set :=
  contOn_rsmul C.K (contOn_vcross (hT.cont i hi c) (contOn_vconj (hM.cont (i - s)).2.2.2))

lemma memLp_WA {Mo : Model} (hM : Mo.Good C.K.set) (hT : Tests G C) {i : Label} (hi : i ∈ res G C)
    (s : Label) (c : Fin (C.nt i)) : MemLp (WA C Mo i s c) 2 C.K.nu :=
  Proj.memLp_nu_of_continuousOn (continuousOn_WA hM hT hi s c) 2

lemma memLp_OA {Mo : Model} (hM : Mo.Good C.K.set) (hT : Tests G C) {i : Label} (hi : i ∈ res G C)
    (s : Label) (c : Fin (C.nt i)) : MemLp (OA C Mo i s c) 2 C.K.nu :=
  Proj.memLp_nu_of_continuousOn (continuousOn_OA hM hT hi s c) 2

lemma memLp_Wu {Mo : Model} (hM : Mo.Good C.K.set) (hT : Tests G C) {i : Label} (hi : i ∈ res G C)
    (s : Label) (u : UVec C) : MemLp (Wu C Mo i s u) 2 C.K.nu := by
  rw [Wu_eq]
  exact memLp_finsetSum _ fun c _ => (memLp_WA hM hT hi s c).const_smul (u i c)

lemma memLp_Ou {Mo : Model} (hM : Mo.Good C.K.set) (hT : Tests G C) {i : Label} (hi : i ∈ res G C)
    (s : Label) (u : UVec C) : MemLp (Ou C Mo i s u) 2 C.K.nu := by
  rw [Ou_eq]
  exact memLp_finsetSum _ fun c _ => (memLp_OA hM hT hi s c).const_smul (u i c)

/-! ## A label that is not seen -/

lemma Wu_unseen {Mo : Model} {A : Set Pos} (hM : Mo.Good A) {i s : Label} (h : i - s ∉ Mo.harm) (u : UVec C) :
    Wu C Mo i s u = fun _ => 0 := by
  funext x
  unfold Wu
  rw [(hM.zero _ h x).2.2.1, vconj_zero, vcross_zero_left, smul_zero]

lemma Ou_unseen {Mo : Model} {A : Set Pos} (hM : Mo.Good A) {i s : Label} (h : i - s ∉ Mo.harm) (u : UVec C) :
    Ou C Mo i s u = fun _ => 0 := by
  funext x
  unfold Ou
  rw [(hM.zero _ h x).2.2.2, vconj_zero, vcross_zero_right, smul_zero]

lemma Rvec_unseen {Mo : Model} {A : Set Pos} (hM : Mo.Good A) {i j : Label} (h : i - j ∉ Mo.harm)
    (F : Pair Pos) : Rvec C Mo i j F = 0 := by
  funext c
  unfold Rvec ipK
  simp only [(hM.zero _ h _).2.2.1, (hM.zero _ h _).2.2.2, vconj_zero, vcross_zero_left, vcross_zero_right,
    smul_zero, inner_zero_left, integral_zero, add_zero, Pi.zero_apply]

/-! ## Sums on the left of `(·,·)` -/

lemma ipK_sum_left {ι : Type*} {K : Rect} (s : Finset ι) (F : ι → Pos → Vec) (H : Pos → Vec)
    (hF : ∀ c ∈ s, MemLp (F c) 2 K.nu) (hH : MemLp H 2 K.nu) :
    ipK K (fun x => ∑ c ∈ s, F c x) H = ∑ c ∈ s, ipK K (F c) H := by
  unfold ipK
  simp only [sum_inner]
  exact integral_finsetSum s fun c hc => Proj.integrable_inner (hF c hc) hH

lemma ipK_smul_left {K : Rect} (k : ℂ) (F H : Pos → Vec) :
    ipK K (fun x => k • F x) H = conj k * ipK K F H := by
  unfold ipK
  simp only [inner_smul_left]
  exact integral_const_mul _ _

lemma ipK_zero_left {K : Rect} (H : Pos → Vec) : ipK K (fun _ => (0 : Vec)) H = 0 := by
  unfold ipK
  simp only [inner_zero_left, integral_zero]

/-- `(W u, curl s) + (O u, v) = u* R (s, v)`. -/
lemma pair_eq_Rvec {Mo : Model} (hM : Mo.Good C.K.set) (hT : Tests G C) {i : Label} (hi : i ∈ res G C)
    (s : Label) (u : UVec C) (F : Pair Pos) (hs : MemLp (fun x => curl (F.s x)) 2 C.K.nu)
    (hv : MemLp F.v 2 C.K.nu) :
    ipK C.K (Wu C Mo i s u) (fun x => curl (F.s x)) + ipK C.K (Ou C Mo i s u) F.v
      = star (u i) ⬝ᵥ Rvec C Mo i s F := by
  have e1 : ipK C.K (Wu C Mo i s u) (fun x => curl (F.s x))
      = ∑ c, conj (u i c) * ipK C.K (WA C Mo i s c) (fun x => curl (F.s x)) := by
    rw [Wu_eq, ipK_sum_left Finset.univ (fun c x => u i c • WA C Mo i s c x) _
      (fun c _ => (memLp_WA hM hT hi s c).const_smul (u i c)) hs]
    exact Finset.sum_congr rfl fun c _ => ipK_smul_left _ _ _
  have e2 : ipK C.K (Ou C Mo i s u) F.v = ∑ c, conj (u i c) * ipK C.K (OA C Mo i s c) F.v := by
    rw [Ou_eq, ipK_sum_left Finset.univ (fun c x => u i c • OA C Mo i s c x) _
      (fun c _ => (memLp_OA hM hT hi s c).const_smul (u i c)) hv]
    exact Finset.sum_congr rfl fun c _ => ipK_smul_left _ _ _
  rw [e1, e2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← mul_add]
  rfl

/-! ## The inequality for one positive matrix -/

lemma young_posDef {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ} (hM : M.PosDef) (u z : n → ℂ) :
    -(qf M u + qf M⁻¹ z) ≤ 2 * (star u ⬝ᵥ z).re := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).1 hM.isUnit
  have h0 := hM.posSemidef.dotProduct_mulVec_nonneg (u + M⁻¹ *ᵥ z)
  have hz : M *ᵥ (M⁻¹ *ᵥ z) = z := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have hstar : star (M⁻¹ *ᵥ z) = star z ᵥ* M⁻¹ := by
    rw [star_mulVec, hM.isHermitian.inv.eq]
  have h1 : star (M⁻¹ *ᵥ z) ⬝ᵥ (M *ᵥ u) = star z ⬝ᵥ u := by
    rw [hstar, ← dotProduct_mulVec, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
  have h2 : star (M⁻¹ *ᵥ z) ⬝ᵥ z = star z ⬝ᵥ (M⁻¹ *ᵥ z) := by
    rw [hstar, ← dotProduct_mulVec]
  have h3 : (star z ⬝ᵥ u).re = (star u ⬝ᵥ z).re := by
    have h : star (star u ⬝ᵥ z) = star z ⬝ᵥ u := by rw [star_dotProduct, star_star]
    rw [← h]
    exact Complex.conj_re _
  have e : star (u + M⁻¹ *ᵥ z) ⬝ᵥ (M *ᵥ (u + M⁻¹ *ᵥ z))
      = star u ⬝ᵥ (M *ᵥ u) + star u ⬝ᵥ z + star z ⬝ᵥ u + star z ⬝ᵥ (M⁻¹ *ᵥ z) := by
    rw [star_add, mulVec_add, hz, add_dotProduct, dotProduct_add, dotProduct_add, h1, h2]
    ring
  rw [e] at h0
  have h4 := (Complex.le_def.1 h0).1
  simp only [Complex.zero_re, Complex.add_re] at h4
  rw [h3] at h4
  unfold qf
  linarith

/-! ## The blocks -/

lemma sum_res {β : Type*} [AddCommMonoid β] (f : Label → β) :
    ∑ j ∈ res G C, f j = ∑ g ∈ Blocks G, ∑ j ∈ Rset G C g, f j :=
  (Finset.sum_fiberwise_of_maps_to (fun j hj => by
    unfold res at hj
    exact (Finset.mem_product.1 hj).2) f).symm

lemma Rset_snd {g : ℤ} {j : Label} (hj : j ∈ Rset G C g) : j.2 = g := (Finset.mem_filter.1 hj).2

lemma Rset_res {g : ℤ} {j : Label} (hj : j ∈ Rset G C g) : j ∈ res G C := (Finset.mem_filter.1 hj).1

/-- The sum over the harmonics `a` with `i − a` resolved is a sum over the resolved labels `s`. -/
lemma sum_harm_res {Mo : Model} (i : Label) (f : Label → ℂ) (hf : ∀ s, i - s ∉ Mo.harm → f s = 0) :
    ∑ a ∈ Mo.harm, (if i - a ∈ res G C then f (i - a) else 0) = ∑ s ∈ res G C, f s := by
  rw [← Finset.sum_filter]
  have e : ∑ a ∈ Mo.harm.filter (fun a => i - a ∈ res G C), f (i - a)
      = ∑ s ∈ (res G C).filter (fun s => i - s ∈ Mo.harm), f s := by
    refine Finset.sum_bij' (fun a _ => i - a) (fun s _ => i - s) (fun a ha => ?_) (fun s hs => ?_)
      (fun a _ => sub_sub_cancel _ _) (fun s _ => sub_sub_cancel _ _) (fun a _ => rfl)
    · rw [Finset.mem_filter] at ha ⊢
      exact ⟨ha.2, by rw [sub_sub_cancel]; exact ha.1⟩
    · rw [Finset.mem_filter] at hs ⊢
      exact ⟨hs.2, by rw [sub_sub_cancel]; exact hs.1⟩
  rw [e]
  refine Finset.sum_filter_of_ne fun s _ h => ?_
  by_contra hc
  exact h (hf s hc)

/-! ## The pairs of blocks: amounts 5 (the matrices), 7 and 8 -/

lemma off_blocks (N : Num G C) (Mo : Model) (hM : Mo.Good C.K.set) (h12 : H12 N Mo) (y : YVec N) (w : WVec N)
    (η : Fin N.ne → ℝ) (u : UVec C) :
    ∑ l ∈ Blocks G, (amt7 N Mo l η u + amt8 N Mo l y w η - amtM N Mo l u)
      ≤ ∑ g ∈ Blocks G, ∑ i ∈ Rset G C g, ∑ h ∈ Blocks G,
          (if h ≠ g then 2 * (star (u i) ⬝ᵥ ∑ j ∈ Rset G C h, Rvec C Mo i j (Tp N y w j)).re else 0) := by
  have e7 : ∑ l ∈ Blocks G, amt7 N Mo l η u
      = ∑ g ∈ Blocks G, ∑ i ∈ Rset G C g, ∑ h ∈ Blocks G,
          (if h ≠ g ∧ Sees G C Mo i h ∧ N.near g h = true then
            2 * (star (u i) ⬝ᵥ ((∑ j ∈ Rset G C h, Rvec C Mo i j (Pp N η j))
              + N.M i h *ᵥ (N.ρ i *ᵥ fun k => (η k : ℂ)))).re else 0) := by
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun i _ => ?_
    exact Finset.sum_filter _ _
  have eM : ∑ l ∈ Blocks G, amtM N Mo l u
      = ∑ g ∈ Blocks G, ∑ i ∈ Rset G C g, ∑ h ∈ Blocks G,
          (if h ≠ g ∧ Sees G C Mo i h then qf (N.M i h) (u i) else 0) := by
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun i _ => ?_
    exact Finset.sum_filter _ _
  have e8 : ∑ l ∈ Blocks G, amt8 N Mo l y w η
      = -∑ g ∈ Blocks G, ∑ i ∈ Rset G C g, ∑ h ∈ Blocks G,
          (if h ≠ g ∧ Sees G C Mo i h then qf (N.M i h)⁻¹ (zRow N Mo h g i y w η) else 0) := by
    unfold amt8
    rw [Finset.sum_neg_distrib]
    congr 1
    have e1 : ∀ l ∈ Blocks G,
        ∑ g ∈ (Blocks G).filter (fun g => g ≠ l), ∑ i ∈ (Rset G C g).filter (fun i => Sees G C Mo i l),
            qf (N.M i l)⁻¹ (zRow N Mo l g i y w η)
          = ∑ g ∈ Blocks G, ∑ i ∈ Rset G C g,
              (if l ≠ g ∧ Sees G C Mo i l then qf (N.M i l)⁻¹ (zRow N Mo l g i y w η) else 0) := by
      intro l _
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun g _ => ?_
      by_cases h : g = l
      · subst h
        simp
      · have h' : l ≠ g := Ne.symm h
        rw [if_pos h, Finset.sum_filter]
        exact Finset.sum_congr rfl fun i _ => by simp [h']
    rw [Finset.sum_congr rfl e1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun g _ => Finset.sum_comm
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, e7, e8, eM, ← sub_eq_add_neg]
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun g hg => Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun h hh => ?_
  have hig := Rset_snd hi
  by_cases hhg : h = g
  · subst hhg
    simp
  by_cases hsee : Sees G C Mo i h
  swap
  · have h0 : ∑ j ∈ Rset G C h, Rvec C Mo i j (Tp N y w j) = 0 :=
      Finset.sum_eq_zero fun j hj => Rvec_unseen hM (fun hm => hsee ⟨j, hj, hm⟩) _
    simp [hsee, hhg, h0]
  have hpd : (N.M i h).PosDef := h12 i (Rset_res hi) h hh (by rw [hig]; exact hhg) hsee
  have hz : zRow N Mo h g i y w η = (∑ j ∈ Rset G C h, Rvec C Mo i j (Tp N y w j))
      - (if N.near g h = true then (∑ j ∈ Rset G C h, Rvec C Mo i j (Pp N η j))
          + N.M i h *ᵥ (N.ρ i *ᵥ fun k => (η k : ℂ)) else 0) := rfl
  have key := young_posDef hpd (u i) (zRow N Mo h g i y w η)
  rw [hz] at key ⊢
  rw [if_pos (show h ≠ g from hhg)]
  by_cases hn : N.near g h = true
  · rw [if_pos (⟨hhg, hsee, hn⟩ : h ≠ g ∧ Sees G C Mo i h ∧ N.near g h = true),
      if_pos (⟨hhg, hsee⟩ : h ≠ g ∧ Sees G C Mo i h), if_pos (⟨hhg, hsee⟩ : h ≠ g ∧ Sees G C Mo i h)]
    rw [if_pos hn] at key ⊢
    rw [dotProduct_sub, Complex.sub_re] at key
    linarith
  · rw [if_neg (fun c : h ≠ g ∧ Sees G C Mo i h ∧ N.near g h = true => hn c.2.2),
      if_pos (⟨hhg, hsee⟩ : h ≠ g ∧ Sees G C Mo i h), if_pos (⟨hhg, hsee⟩ : h ≠ g ∧ Sees G C Mo i h)]
    rw [if_neg hn, sub_zero] at key ⊢
    linarith

/-! ## The tails of one resolved label against one block -/

lemma qsq_zero (K : Rect) (B : Bas) (d : ℕ) : qsq K B d (fun _ => (0 : Vec)) = 0 := by
  unfold qsq nsq psq
  simp [Proj.co_zero]

/-- The tails of the rows of block `l` against the label `s`. -/
lemma tail_block (N : Num G C) (Mo : Model) (hbox : H1box N) (hM : Mo.Good C.K.set) (hT : Tests G C)
    (h9 : H9 N Mo) (u : UVec C) {s : Label} (hs : s ∈ res G C) (hls : 0 < N.lamS s) (hlv : 0 < N.lamV s)
    {l : ℤ} (hl : l ∈ Blocks G) (ps : Pos → Fam) (pv : Pos → Vec) (hps : MemLp ps 2 C.K.nu)
    (hpv : MemLp pv 2 C.K.nu) :
    -((2 / (N.lamS s * N.α s l) * qsq C.K N.bas N.Q (fun x => ∑ i ∈ Rset G C l, Wu C Mo i s u x)
          + 1 / (N.lamV s * N.α s l) * qsq C.K N.bas (N.Q - 1) (fun x => ∑ i ∈ Rset G C l, Ou C Mo i s u x))
        + N.α s l * (N.lamS s * nsq C.K (perp C.K N.bas N.Q ps)
          + N.lamV s * nsq C.K (perp C.K N.bas (N.Q - 1) pv)))
      ≤ 2 * (∑ i ∈ Rset G C l,
          (ipK C.K (Wu C Mo i s u) (fun x => curl (perp C.K N.bas N.Q ps x))
            + ipK C.K (Ou C Mo i s u) (perp C.K N.bas (N.Q - 1) pv))).re := by
  have hB := Proj.CellBasis.of_box hbox
  have hsu : s ∈ res G C ∪ band G C Mo := Finset.mem_union_left _ hs
  have hα0 : 0 ≤ N.α s l := h9.α_nonneg s hsu l hl
  have hns : 0 ≤ nsq C.K (perp C.K N.bas N.Q ps) := Proj.nsq_nonneg _ _
  have hnv : 0 ≤ nsq C.K (perp C.K N.bas (N.Q - 1) pv) := Proj.nsq_nonneg _ _
  have hW : MemLp (fun x => ∑ i ∈ Rset G C l, Wu C Mo i s u x) 2 C.K.nu :=
    memLp_finsetSum _ fun i hi => memLp_Wu hM hT (Rset_res hi) s u
  have hO : MemLp (fun x => ∑ i ∈ Rset G C l, Ou C Mo i s u x) 2 C.K.nu :=
    memLp_finsetSum _ fun i hi => memLp_Ou hM hT (Rset_res hi) s u
  have hps' : MemLp (perp C.K N.bas N.Q ps) 2 C.K.nu := Proj.memLp_perp _ _ hps
  have hpv' : MemLp (perp C.K N.bas (N.Q - 1) pv) 2 C.K.nu := Proj.memLp_perp _ _ hpv
  have hc : MemLp (fun x => curl (perp C.K N.bas N.Q ps x)) 2 C.K.nu := Proj.memLp_curl hps'
  have esum : ∑ i ∈ Rset G C l,
        (ipK C.K (Wu C Mo i s u) (fun x => curl (perp C.K N.bas N.Q ps x))
          + ipK C.K (Ou C Mo i s u) (perp C.K N.bas (N.Q - 1) pv))
      = ipK C.K (fun x => ∑ i ∈ Rset G C l, Wu C Mo i s u x) (fun x => curl (perp C.K N.bas N.Q ps x))
        + ipK C.K (fun x => ∑ i ∈ Rset G C l, Ou C Mo i s u x) (perp C.K N.bas (N.Q - 1) pv) := by
    rw [Finset.sum_add_distrib,
      ipK_sum_left _ (fun i => Wu C Mo i s u) _ (fun i hi => memLp_Wu hM hT (Rset_res hi) s u) hc,
      ipK_sum_left _ (fun i => Ou C Mo i s u) _ (fun i hi => memLp_Ou hM hT (Rset_res hi) s u) hpv']
  rw [esum]
  by_cases hex : ∃ i ∈ Rset G C l, s - i ∈ Mo.harm
  · have hα : 0 < N.α s l := h9.α_pos s hsu l hl hex
    -- the rest is orthogonal to the polynomials
    have pW : ipK C.K (fun x => ∑ i ∈ Rset G C l, Wu C Mo i s u x) (fun x => curl (perp C.K N.bas N.Q ps x))
        = ipK C.K (perp C.K N.bas N.Q (fun x => ∑ i ∈ Rset G C l, Wu C Mo i s u x))
            (fun x => curl (perp C.K N.bas N.Q ps x)) := by
      rw [← Proj.perp_curl N.Q hps]
      exact Proj.ipK_perp_right hB N.Q hW (Proj.memLp_curl hps)
    have pO : ipK C.K (fun x => ∑ i ∈ Rset G C l, Ou C Mo i s u x) (perp C.K N.bas (N.Q - 1) pv)
        = ipK C.K (perp C.K N.bas (N.Q - 1) (fun x => ∑ i ∈ Rset G C l, Ou C Mo i s u x))
            (perp C.K N.bas (N.Q - 1) pv) :=
      Proj.ipK_perp_right hB (N.Q - 1) hO hpv
    have a1 : 0 < 2 / (N.lamS s * N.α s l) := div_pos two_pos (mul_pos hls hα)
    have a2 : 0 < 1 / (N.lamV s * N.α s l) := div_pos one_pos (mul_pos hlv hα)
    have b1 := Proj.two_re_ipK_ge (Proj.memLp_perp N.bas N.Q hW) hc a1
    have b2 := Proj.two_re_ipK_ge (Proj.memLp_perp N.bas (N.Q - 1) hO) hpv' a2
    rw [← Proj.qsq_eq hB N.Q hW, ← pW] at b1
    rw [← Proj.qsq_eq hB (N.Q - 1) hO, ← pO] at b2
    have c1 : nsq C.K (fun x => curl (perp C.K N.bas N.Q ps x)) / (2 / (N.lamS s * N.α s l))
        ≤ N.α s l * (N.lamS s * nsq C.K (perp C.K N.bas N.Q ps)) := by
      rw [div_le_iff₀ a1]
      have e : N.α s l * (N.lamS s * nsq C.K (perp C.K N.bas N.Q ps)) * (2 / (N.lamS s * N.α s l))
          = 2 * nsq C.K (perp C.K N.bas N.Q ps) := by
        field_simp
      rw [e]
      exact Proj.nsq_curl_le hps'
    have c2 : nsq C.K (perp C.K N.bas (N.Q - 1) pv) / (1 / (N.lamV s * N.α s l))
        = N.α s l * (N.lamV s * nsq C.K (perp C.K N.bas (N.Q - 1) pv)) := by
      field_simp
    rw [c2] at b2
    rw [Complex.add_re]
    linarith
  · have hu : ∀ i ∈ Rset G C l, i - s ∉ Mo.harm := fun i hi hm =>
      hex ⟨i, hi, by rw [← neg_sub]; exact hM.neg_mem _ hm⟩
    have zW : (fun x => ∑ i ∈ Rset G C l, Wu C Mo i s u x) = fun _ => 0 := by
      funext x
      exact Finset.sum_eq_zero fun i hi => by rw [Wu_unseen hM (hu i hi)]
    have zO : (fun x => ∑ i ∈ Rset G C l, Ou C Mo i s u x) = fun _ => 0 := by
      funext x
      exact Finset.sum_eq_zero fun i hi => by rw [Ou_unseen hM (hu i hi)]
    rw [zW, zO, qsq_zero, qsq_zero, ipK_zero_left, ipK_zero_left, mul_zero, mul_zero, add_zero, add_zero,
      zero_add, Complex.zero_re, mul_zero]
    exact neg_nonpos.2 (mul_nonneg hα0 (add_nonneg (mul_nonneg hls.le hns) (mul_nonneg hlv.le hnv)))

end

end Common.CellForm.RB

namespace Common.CellForm

open MeasureTheory Set Matrix
open scoped ComplexConjugate InnerProductSpace ComplexOrder
open RB

/-- **Step 8.** The rows of one block against the resolved labels of all blocks. -/
theorem rows_and_blocks : rows_and_blocks_statement := by
  intro G C N U P Mo hS hT t ht h7 h9 h12 η u
  have hbox := hS.box
  have hM := hS.model
  have hQ := Proj.one_le_Q hbox
  have hUs : ∀ j, MemLp (hat U.s j) 2 C.K.nu := fun j =>
    Proj.memLp_nu_of_mu hbox.r_nonneg (Pars.memLp_hat hS.field.s2 j)
  have hUv : ∀ j, MemLp (hat U.v j) 2 C.K.nu := fun j =>
    Proj.memLp_nu_of_mu hbox.r_nonneg (Pars.memLp_hat hS.field.v2 j)
  -- the part of the polynomials and the part of the rests
  let main : Label → Label → ℂ := fun i s => star (u i) ⬝ᵥ Rvec C Mo i s (Tp N (yof N t) (wof N t) s)
  let tail : Label → Label → ℂ := fun i s =>
    ipK C.K (Wu C Mo i s u) (fun x => curl ((perpPair N U s).s x))
      + ipK C.K (Ou C Mo i s u) (perpPair N U s).v
  have split : ∀ i ∈ res G C, ∀ s ∈ res G C,
      ipK C.K (Wu C Mo i s u) (fun x => curl (hat U.s s x)) + ipK C.K (Ou C Mo i s u) (hat U.v s)
        = main i s + tail i s := by
    intro i hi s hs
    have m1 : MemLp (fun x => curl ((Tp N (yof N t) (wof N t) s).s x)) 2 C.K.nu :=
      Proj.memLp_curl (Proj.memLp_sT C.K s _)
    have m2 : MemLp (Tp N (yof N t) (wof N t) s).v 2 C.K.nu := Proj.memLp_vT C.K s _
    have m3 : MemLp (fun x => curl ((perpPair N U s).s x)) 2 C.K.nu :=
      Proj.memLp_curl (Proj.memLp_perpPair_s (hUs s))
    have m4 : MemLp (perpPair N U s).v 2 C.K.nu := Proj.memLp_perpPair_v (hUv s)
    have e1 : (fun x => curl (hat U.s s x)) = fun x =>
        curl ((Tp N (yof N t) (wof N t) s).s x) + curl ((perpPair N U s).s x) := by
      funext x
      rw [← map_add, ← Proj.hat_s_eq ht hs x]
    have e2 : hat U.v s = fun x => (Tp N (yof N t) (wof N t) s).v x + (perpPair N U s).v x := by
      funext x
      exact Proj.hat_v_eq hQ ht hs x
    rw [e1, e2, Proj.ipK_add_right (memLp_Wu hM hT hi s u) m1 m3,
      Proj.ipK_add_right (memLp_Ou hM hT hi s u) m2 m4]
    simp only [main, tail]
    rw [← pair_eq_Rvec hM hT hi s u (Tp N (yof N t) (wof N t) s) m1 m2]
    ring
  have eFR : FRres G C Mo U u
      = 2 * (∑ i ∈ res G C, ∑ s ∈ res G C, main i s).re
        + 2 * (∑ i ∈ res G C, ∑ s ∈ res G C, tail i s).re := by
    unfold FRres FR
    rw [← mul_add, ← Complex.add_re, ← Finset.sum_add_distrib]
    refine congrArg (fun z : ℂ => 2 * z.re) (Finset.sum_congr rfl fun i hi => ?_)
    have h := sum_harm_res (G := G) (C := C) (Mo := Mo) i
      (fun s => ipK C.K (Wu C Mo i s u) (fun x => curl (hat U.s s x)) + ipK C.K (Ou C Mo i s u) (hat U.v s))
      (fun s hs => by
        show ipK C.K (Wu C Mo i s u) _ + ipK C.K (Ou C Mo i s u) _ = 0
        rw [Wu_unseen hM hs, Ou_unseen hM hs, ipK_zero_left, ipK_zero_left, add_zero])
    refine h.trans ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s hs => split i hi s hs
  -- the tails
  have htail : -(∑ l ∈ Blocks G, ∑ s ∈ res G C,
        (2 / (N.lamS s * N.α s l) * qsq C.K N.bas N.Q (fun x => ∑ i ∈ Rset G C l, Wu C Mo i s u x)
          + 1 / (N.lamV s * N.α s l) * qsq C.K N.bas (N.Q - 1) (fun x => ∑ i ∈ Rset G C l, Ou C Mo i s u x)))
        - ∑ s ∈ res G C, (N.lamS s * nsq C.K (perpPair N U s).s + N.lamV s * nsq C.K (perpPair N U s).v)
      ≤ 2 * (∑ i ∈ res G C, ∑ s ∈ res G C, tail i s).re := by
    rw [Finset.sum_comm (s := Blocks G), Finset.sum_comm (s := res G C) (t := res G C), ← Finset.sum_neg_distrib,
      ← Finset.sum_sub_distrib, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun s hs => ?_
    have h7s := h7 s hs
    have hls : 0 < N.lamS s := h7s.2.2.2.2.2.2.2.1
    have hlv : 0 < N.lamV s := h7s.2.2.2.2.2.2.2.2
    have hb := Finset.sum_le_sum (s := Blocks G) fun l hl =>
      tail_block N Mo hbox hM hT h9 u hs hls hlv hl (hat U.s s) (hat U.v s) (hUs s) (hUv s)
    have ep : (perpPair N U s).s = perp C.K N.bas N.Q (hat U.s s) := rfl
    have eq : (perpPair N U s).v = perp C.K N.bas (N.Q - 1) (hat U.v s) := rfl
    have et : ∑ i ∈ res G C, tail i s = ∑ l ∈ Blocks G, ∑ i ∈ Rset G C l, tail i s := sum_res _
    rw [et, Complex.re_sum, Finset.mul_sum]
    refine le_trans ?_ hb
    have key : ∀ (A B a : ℤ → ℝ) (k : ℝ), ∑ l ∈ Blocks G, -(A l + B l + a l * k)
        = -(∑ l ∈ Blocks G, (A l + B l)) - (∑ l ∈ Blocks G, a l) * k := by
      intro A B a k
      rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, neg_add, sub_eq_add_neg]
    rw [key, ep, eq]
    have hk : 0 ≤ N.lamS s * nsq C.K (perp C.K N.bas N.Q (hat U.s s))
        + N.lamV s * nsq C.K (perp C.K N.bas (N.Q - 1) (hat U.v s)) :=
      add_nonneg (mul_nonneg hls.le (Proj.nsq_nonneg _ _)) (mul_nonneg hlv.le (Proj.nsq_nonneg _ _))
    have hk1 := mul_le_of_le_one_left hk (h9.α_sum s (Finset.mem_union_left _ hs))
    linarith
  -- the polynomials: own block and the other blocks
  have hmain : 2 * (∑ i ∈ res G C, ∑ s ∈ res G C, main i s).re
      = (∑ l ∈ Blocks G, ∑ i ∈ Rset G C l, ∑ j ∈ Rset G C l,
            2 * (star (u i) ⬝ᵥ Rvec C Mo i j (Tp N (yof N t) (wof N t) j)).re)
        + ∑ g ∈ Blocks G, ∑ i ∈ Rset G C g, ∑ h ∈ Blocks G,
            (if h ≠ g then
              2 * (star (u i) ⬝ᵥ ∑ j ∈ Rset G C h, Rvec C Mo i j (Tp N (yof N t) (wof N t) j)).re else 0) := by
    rw [sum_res (fun i => ∑ s ∈ res G C, main i s), Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    let f : ℤ → ℝ := fun h =>
      2 * (star (u i) ⬝ᵥ ∑ j ∈ Rset G C h, Rvec C Mo i j (Tp N (yof N t) (wof N t) j)).re
    have e1 : ∀ h, ∑ j ∈ Rset G C h, 2 * (main i j).re = f h := fun h => by
      simp only [f, main, dotProduct_sum, Complex.re_sum, Finset.mul_sum]
    have e2 : 2 * (∑ s ∈ res G C, main i s).re = ∑ h ∈ Blocks G, f h := by
      rw [sum_res (fun s => main i s), Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Complex.re_sum, Finset.mul_sum]
      exact e1 h
    have e3 : ∑ h ∈ Blocks G, f h = f g + ∑ h ∈ Blocks G, (if h ≠ g then f h else 0) := by
      have e : ∀ h ∈ Blocks G, f h = (if h = g then f g else 0) + (if h ≠ g then f h else 0) := by
        intro h _
        by_cases hh : h = g
        · subst hh; simp
        · simp [hh]
      rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos hg]
    rw [e2, e3, ← e1 g]
  -- together
  have hoff := off_blocks N Mo hM h12 (yof N t) (wof N t) η u
  have esplit : ∑ l ∈ Blocks G, (amt6 N Mo l (yof N t) (wof N t) u + amt7 N Mo l η u
        + amt8 N Mo l (yof N t) (wof N t) η - amtM N Mo l u)
      = (∑ l ∈ Blocks G, ∑ i ∈ Rset G C l, ∑ j ∈ Rset G C l,
            2 * (star (u i) ⬝ᵥ Rvec C Mo i j (Tp N (yof N t) (wof N t) j)).re)
        - (∑ l ∈ Blocks G, ∑ s ∈ res G C,
            (2 / (N.lamS s * N.α s l) * qsq C.K N.bas N.Q (fun x => ∑ i ∈ Rset G C l, Wu C Mo i s u x)
              + 1 / (N.lamV s * N.α s l) * qsq C.K N.bas (N.Q - 1)
                  (fun x => ∑ i ∈ Rset G C l, Ou C Mo i s u x)))
        + ∑ l ∈ Blocks G,
            (amt7 N Mo l η u + amt8 N Mo l (yof N t) (wof N t) η - amtM N Mo l u) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold amt6
    ring
  rw [esplit, eFR, hmain]
  linarith

end Common.CellForm

#print axioms Common.CellForm.rows_and_blocks
