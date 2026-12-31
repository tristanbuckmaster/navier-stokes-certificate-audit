import Audit.Common.CellForm.ProofDifferentBlocksForm

/-!
# Step 7 of `Common/CellForm.md`: different blocks

`theorem Common.CellForm.different_blocks : different_blocks_statement`.
-/

namespace Common.CellForm.DB

open MeasureTheory Set Matrix UnitAddTorus
open scoped ComplexConjugate InnerProductSpace

noncomputable section

variable {G : Globals} {C : CellSpec}

/-! ## The resolved labels by blocks -/

lemma sum_res (f : Label → ℝ) : ∑ j ∈ res G C, f j = ∑ g ∈ Blocks G, ∑ j ∈ Rset G C g, f j :=
  (Finset.sum_fiberwise_of_maps_to (fun j hj => by
    unfold res at hj
    exact (Finset.mem_product.1 hj).2) f).symm

lemma Rset_snd {g : ℤ} {j : Label} (hj : j ∈ Rset G C g) : j.2 = g := (Finset.mem_filter.1 hj).2

lemma Rset_res {g : ℤ} {j : Label} (hj : j ∈ Rset G C g) : j ∈ res G C := (Finset.mem_filter.1 hj).1

lemma Bf_res {Mo : Model} {K : Rect} (hM : Mo.Good K.set) {F H : Label → Pair Pos} (hF : Cts F) (hH : Cts H) :
    Bf Mo K (res G C) F (res G C) H
      = ∑ g ∈ Blocks G, ∑ h ∈ Blocks G, Bf Mo K (Rset G C g) F (Rset G C h) H := by
  rw [Bf_eq_sum hM _ _ hF hH, sum_res]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [Bf_eq_sum hM _ _ hF hH]
  rw [Finset.sum_comm]
  refine Eq.trans (sum_res _) (Finset.sum_congr rfl fun h _ => ?_)
  rw [Finset.sum_comm]

/-! ## `𝒫` is additive -/

lemma Bf_add_left {Mo : Model} {K : Rect} (hM : Mo.Good K.set) (s t : Finset Label) {F F' H : Label → Pair Pos}
    (hF : Cts F) (hF' : Cts F') (hH : Cts H) :
    Bf Mo K s (fun j => F j + F' j) t H = Bf Mo K s F t H + Bf Mo K s F' t H := by
  have i1 := integrable_pd hM s t hF hH
  have i2 := integrable_pd hM s t hF' hH
  rw [Bf_eq_re hM s t (cts_add hF hF') hH, Bf_eq_re hM s t hF hH, Bf_eq_re hM s t hF' hH,
    ← Complex.add_re, ← integral_add i1 i2]
  refine congrArg Complex.re (integral_congr_ae (ae_of_all _ fun p => ?_))
  show _ = pd Mo (trigPair s F) (trigPair t H) p + pd Mo (trigPair s F') (trigPair t H) p
  unfold pd potDens
  rw [trigPair_add_s, trigPair_add_v]
  simp only [map_add, inner_add_left]
  ring

lemma Bf_add_right {Mo : Model} {K : Rect} (hM : Mo.Good K.set) (s t : Finset Label) {F H H' : Label → Pair Pos}
    (hF : Cts F) (hH : Cts H) (hH' : Cts H') :
    Bf Mo K s F t (fun j => H j + H' j) = Bf Mo K s F t H + Bf Mo K s F t H' := by
  rw [Bf_symm hM, Bf_add_left hM t s hH hH' hF, Bf_symm hM t s H F, Bf_symm hM t s H' F]

/-! ## The charges `Q[c]` -/

/-- The three integrals of one label. -/
def I1 (K : Rect) (F : Pair Pos) : ℝ := ∫ x, ‖curl (F.s x)‖ ^ 2 ∂K.mu
def I2 (K : Rect) (F : Pair Pos) : ℝ := ∫ x, ‖F.s x‖ ^ 2 ∂K.mu
def I3 (K : Rect) (F : Pair Pos) : ℝ := ∫ x, ‖F.v x‖ ^ 2 ∂K.mu

lemma Qc_I {F : Label → Pair Pos} (hF : Cts F) (K : Rect) (j : Label) (c : ℝ × ℝ × ℝ) :
    Qc K c (F j) = c.1 * I1 K (F j) + c.2.1 * I2 K (F j) + c.2.2 * I3 K (F j) :=
  Pars.Qc_eq K c (memLp_cts hF K j).1 (memLp_cts hF K j).2

lemma sum_Qc {F : Label → Pair Pos} (hF : Cts F) (K : Rect) (j : Label) (s : Finset ℤ) (c : ℤ → ℝ × ℝ × ℝ) :
    ∑ h ∈ s, Qc K (c h) (F j) = (∑ h ∈ s, (c h).1) * I1 K (F j) + (∑ h ∈ s, (c h).2.1) * I2 K (F j)
      + (∑ h ∈ s, (c h).2.2) * I3 K (F j) := by
  simp only [Qc_I hF, Finset.sum_add_distrib, Finset.sum_mul]

lemma sum_Qc_le {F : Label → Pair Pos} (hF : Cts F) (K : Rect) (j : Label) (s : Finset ℤ) (c : ℤ → ℝ × ℝ × ℝ)
    {b1 b2 b3 : ℝ} (h1 : ∑ h ∈ s, (c h).1 ≤ b1) (h2 : ∑ h ∈ s, (c h).2.1 ≤ b2) (h3 : ∑ h ∈ s, (c h).2.2 ≤ b3) :
    ∑ h ∈ s, Qc K (c h) (F j) ≤ b1 * I1 K (F j) + b2 * I2 K (F j) + b3 * I3 K (F j) := by
  rw [sum_Qc hF]
  have n1 : 0 ≤ I1 K (F j) := integral_nonneg fun _ => sq_nonneg _
  have n2 : 0 ≤ I2 K (F j) := integral_nonneg fun _ => sq_nonneg _
  have n3 : 0 ≤ I3 K (F j) := integral_nonneg fun _ => sq_nonneg _
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right h1 n1) (mul_le_mul_of_nonneg_right h2 n2))
    (mul_le_mul_of_nonneg_right h3 n3)

lemma integrable_qc (K : Rect) (c : ℝ × ℝ × ℝ) {F H : Label → Pair Pos} (hF : Cts F) (hH : Cts H) (j : Label) :
    Integrable (fun x => c.1 * (⟪curl ((F j).s x), curl ((H j).s x)⟫_ℂ).re
      + c.2.1 * (⟪(F j).s x, (H j).s x⟫_ℂ).re + c.2.2 * (⟪(F j).v x, (H j).v x⟫_ℂ).re) K.mu := by
  have hcurl : Continuous fun s : Fam => curl s := LinearMap.continuous_of_finiteDimensional curl
  refine memLp_one_iff_integrable.1 (Proj.memLp_mu_of_continuousOn (Continuous.continuousOn ?_) 1)
  have h1 : Continuous fun x => (⟪curl ((F j).s x), curl ((H j).s x)⟫_ℂ).re :=
    Complex.continuous_re.comp ((hcurl.comp (hF j).1).inner (hcurl.comp (hH j).1))
  have h2 : Continuous fun x => (⟪(F j).s x, (H j).s x⟫_ℂ).re := Complex.continuous_re.comp ((hF j).1.inner (hH j).1)
  have h3 : Continuous fun x => (⟪(F j).v x, (H j).v x⟫_ℂ).re := Complex.continuous_re.comp ((hF j).2.inner (hH j).2)
  exact ((continuous_const.mul h1).add (continuous_const.mul h2)).add (continuous_const.mul h3)

/-- `Q[c](T − P) = Q[c](T) − 2 q[c](T, P) + Q[c](P)`. -/
lemma Qc_sub (K : Rect) (c : ℝ × ℝ × ℝ) {T P : Label → Pair Pos} (hT : Cts T) (hP : Cts P) (j : Label) :
    Qc K c (T j - P j) = Qc K c (T j) - 2 * qc K c (T j) (P j) + Qc K c (P j) := by
  have i1 := integrable_qc K c hT hT j
  have i2 := (integrable_qc K c hT hP j).const_mul 2
  have i3 := integrable_qc K c hP hP j
  unfold Qc qc
  have i12 := i1.sub i2
  rw [← integral_const_mul, ← integral_sub i1 i2, ← integral_add]
  · refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have key : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (u v : E),
        (⟪u - v, u - v⟫_ℂ).re = (⟪u, u⟫_ℂ).re - 2 * (⟪u, v⟫_ℂ).re + (⟪v, v⟫_ℂ).re := by
      intro E _ _ u v
      have h := norm_sub_sq (𝕜 := ℂ) u v
      have e : ∀ z : E, (⟪z, z⟫_ℂ).re = ‖z‖ ^ 2 := fun z => inner_self_eq_norm_sq (𝕜 := ℂ) z
      rw [e, e, e]
      exact h
    show c.1 * (⟪curl ((T j).s x - (P j).s x), curl ((T j).s x - (P j).s x)⟫_ℂ).re
      + c.2.1 * (⟪(T j).s x - (P j).s x, (T j).s x - (P j).s x⟫_ℂ).re
      + c.2.2 * (⟪(T j).v x - (P j).v x, (T j).v x - (P j).v x⟫_ℂ).re = _
    rw [map_sub, key, key, key]
    ring
  · exact i12
  · exact i3

/-! ## Sums over pairs of blocks -/

lemma sum_ne_near (s : Finset ℤ) (g : ℤ) (near : ℤ → Bool) (b : Bool) (sh : ℤ → Prop) [DecidablePred sh]
    (hsh : ¬ sh g) (f : ℤ → ℝ) :
    ∑ h ∈ s.filter (fun h => h ≠ g ∧ near h = b), (if sh h then f h else 0)
      = ∑ h ∈ s.filter (fun h => sh h ∧ near h = b), f h := by
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun h _ => ?_
  by_cases hh : h = g
  · subst hh
    simp [hsh]
  · by_cases h1 : sh h <;> simp [hh, h1]

lemma sum_swap_half (s : Finset ℤ) (f : ℤ → ℤ → ℝ) : ∑ g ∈ s, ∑ h ∈ s, f g h = ∑ g ∈ s, ∑ h ∈ s, f h g :=
  Finset.sum_comm

/-- The inequality for pairs of blocks, with the numbers of `𝒫` as given. -/
lemma pairs (s : Finset ℤ) (near : ℤ → ℤ → Bool) (hnear : ∀ g h, near g h = near h g)
    (XX XY TT TP PP YY DD F : ℤ → ℤ → ℝ) (Q : ℤ → ℝ)
    (hTT : ∀ g h, TT g h = XX g h + XY g h + XY h g + YY g h)
    (hDD : ∀ g h, DD g h = TT g h - TP g h - TP h g + PP g h)
    (hW : ∀ g h, h ≠ g → -(F g h + F h g) ≤ 2 * ((if near g h then DD g h else TT g h) - YY g h))
    (hQ : ∀ g ∈ s, ∑ h ∈ s.filter (fun h => h ≠ g), F g h ≤ Q g) :
    ∑ l ∈ s, (XX l l + 2 * XY l l + (∑ h ∈ s.filter (fun h => h ≠ l ∧ near l h = true), (2 * TP l h - PP l h))
        - Q l) ≤ ∑ g ∈ s, ∑ h ∈ s, XX g h + 2 * ∑ g ∈ s, ∑ h ∈ s, XY g h := by
  -- the diagonal and the other pairs
  have hA : ∑ g ∈ s, ∑ h ∈ s, XX g h + 2 * ∑ g ∈ s, ∑ h ∈ s, XY g h
      = ∑ l ∈ s, (XX l l + 2 * XY l l) + ∑ g ∈ s, ∑ h ∈ s, (if h ≠ g then TT g h - YY g h else 0) := by
    have e1 : ∑ g ∈ s, ∑ h ∈ s, XX g h + 2 * ∑ g ∈ s, ∑ h ∈ s, XY g h
        = ∑ g ∈ s, ∑ h ∈ s, (XX g h + XY g h + XY h g) := by
      simp only [Finset.sum_add_distrib]
      rw [← sum_swap_half s XY]
      ring
    have e2 : ∀ g ∈ s, ∑ h ∈ s, (XX g h + XY g h + XY h g)
        = (XX g g + 2 * XY g g) + ∑ h ∈ s, (if h ≠ g then TT g h - YY g h else 0) := by
      intro g hg
      have e3 : ∀ h ∈ s, XX g h + XY g h + XY h g
          = (if h = g then XX g g + 2 * XY g g else 0) + (if h ≠ g then TT g h - YY g h else 0) := by
        intro h _
        by_cases hh : h = g
        · subst hh
          rw [if_pos rfl, if_neg (not_not.2 rfl)]
          ring
        · rw [if_neg hh, if_pos hh, hTT]
          ring
      rw [Finset.sum_congr rfl e3, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos hg]
    rw [e1, Finset.sum_congr rfl e2, Finset.sum_add_distrib]
  -- the ports
  have hB : ∀ l, ∑ h ∈ s.filter (fun h => h ≠ l ∧ near l h = true), (2 * TP l h - PP l h)
      = ∑ h ∈ s, (if h ≠ l ∧ near l h = true then 2 * TP l h - PP l h else 0) := fun l => Finset.sum_filter _ _
  have hswap : ∑ g ∈ s, ∑ h ∈ s, (if h ≠ g ∧ near g h = true then TP h g - TP g h else 0) = 0 := by
    have h1 : ∑ g ∈ s, ∑ h ∈ s, (if h ≠ g ∧ near g h = true then TP h g - TP g h else 0)
        = -∑ g ∈ s, ∑ h ∈ s, (if h ≠ g ∧ near g h = true then TP h g - TP g h else 0) := by
      conv_lhs => rw [sum_swap_half]
      simp only [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
      by_cases hh : h = g
      · subst hh
        simp
      · have hh' : g ≠ h := Ne.symm hh
        rw [hnear h g]
        by_cases hn : near g h = true
        · have p1 : g ≠ h ∧ near g h = true := ⟨hh', hn⟩
          have p2 : h ≠ g ∧ near g h = true := ⟨hh, hn⟩
          rw [if_pos p1, if_pos p2]
          ring
        · have n1 : ¬(g ≠ h ∧ near g h = true) := fun c => hn c.2
          have n2 : ¬(h ≠ g ∧ near g h = true) := fun c => hn c.2
          rw [if_neg n1, if_neg n2, neg_zero]
    linarith
  -- the pairs from below
  have hC : -(∑ g ∈ s, ∑ h ∈ s, (if h ≠ g then F g h else 0))
      ≤ ∑ g ∈ s, ∑ h ∈ s, (if h ≠ g then (if near g h then DD g h else TT g h) - YY g h else 0) := by
    have h2 : ∑ g ∈ s, ∑ h ∈ s, -((if h ≠ g then F g h else 0) + (if g ≠ h then F h g else 0))
        ≤ ∑ g ∈ s, ∑ h ∈ s,
          2 * (if h ≠ g then (if near g h then DD g h else TT g h) - YY g h else 0) := by
      refine Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun h _ => ?_
      by_cases hh : h = g
      · subst hh
        simp
      · rw [if_pos hh, if_pos (Ne.symm hh), if_pos hh]
        exact hW g h hh
    have h3 : ∑ g ∈ s, ∑ h ∈ s, (if g ≠ h then F h g else 0)
        = ∑ g ∈ s, ∑ h ∈ s, (if h ≠ g then F g h else 0) :=
      sum_swap_half s fun g h => if g ≠ h then F h g else 0
    simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h2
    rw [h3] at h2
    linarith
  have hD : ∑ g ∈ s, ∑ h ∈ s, (if h ≠ g then F g h else 0) ≤ ∑ g ∈ s, Q g := by
    refine Finset.sum_le_sum fun g hg => ?_
    rw [← Finset.sum_filter]
    exact hQ g hg
  have hE : ∑ g ∈ s, ∑ h ∈ s, (if h ≠ g then TT g h - YY g h else 0)
      - ∑ g ∈ s, ∑ h ∈ s, (if h ≠ g ∧ near g h = true then 2 * TP g h - PP g h else 0)
      = ∑ g ∈ s, ∑ h ∈ s, (if h ≠ g then (if near g h then DD g h else TT g h) - YY g h else 0)
        + ∑ g ∈ s, ∑ h ∈ s, (if h ≠ g ∧ near g h = true then TP h g - TP g h else 0) := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
    by_cases hh : h = g
    · subst hh
      simp
    · by_cases hn : near g h = true
      · have p2 : h ≠ g ∧ near g h = true := ⟨hh, hn⟩
        rw [if_pos hh, if_pos p2, if_pos hh, if_pos p2, if_pos hn, hDD]
        ring
      · have n2 : ¬(h ≠ g ∧ near g h = true) := fun c => hn c.2
        rw [if_pos hh, if_neg n2, if_pos hh, if_neg n2, if_neg hn]
        ring
  simp only [hB]
  rw [hA, Finset.sum_sub_distrib, Finset.sum_add_distrib
    (f := fun l => XX l l + 2 * XY l l)]
  linarith

end

end Common.CellForm.DB

namespace Common.CellForm

open MeasureTheory Set Matrix UnitAddTorus
open scoped ComplexConjugate InnerProductSpace
open DB

/-- **Step 7.** Different blocks. -/
theorem different_blocks : different_blocks_statement := by
  intro G C N Mo _ hM h3 h8 y w η
  obtain ⟨hnear, ηb, hη, h8'⟩ := h8
  -- the families
  have cX : Cts (Xp N w) := fun j => ⟨Proj.continuous_sT j _, Proj.continuous_vT j _⟩
  have cY : Cts (Yp N y) := fun j => ⟨Proj.continuous_sT j _, Proj.continuous_vT j _⟩
  have cT : Cts (Tp N y w) := fun j => ⟨Proj.continuous_sT j _, Proj.continuous_vT j _⟩
  have cP : Cts (Pp N η) := fun j => ⟨Proj.continuous_sT j _, Proj.continuous_vT j _⟩
  have cD : Cts (fun j => Tp N y w j - Pp N η j) :=
    fun j => ⟨(cT j).1.sub (cP j).1, (cT j).2.sub (cP j).2⟩
  have eT : Tp N y w = fun j => Xp N w j + Yp N y j := by
    funext j
    have es : (Tp N y w j).s = (Xp N w j).s + (Yp N y j).s := by
      funext x
      rw [Pi.add_apply, add_comm]
      exact Proj.Tp_s_eq y w j x
    have ev : (Tp N y w j).v = (Xp N w j).v + (Yp N y j).v := by
      funext x
      rw [Pi.add_apply, add_comm]
      exact Proj.Tp_v_eq y w j x
    show (⟨(Tp N y w j).s, (Tp N y w j).v⟩ : Pair Pos)
      = ⟨(Xp N w j).s + (Yp N y j).s, (Xp N w j).v + (Yp N y j).v⟩
    rw [es, ev]
  have eD : Tp N y w = fun j => (Tp N y w j - Pp N η j) + Pp N η j := by
    funext j
    show (⟨(Tp N y w j).s, (Tp N y w j).v⟩ : Pair Pos)
      = ⟨(Tp N y w j).s - (Pp N η j).s + (Pp N η j).s, (Tp N y w j).v - (Pp N η j).v + (Pp N η j).v⟩
    rw [sub_add_cancel, sub_add_cancel]
  -- the numbers of a pair of blocks
  let σg : ℤ → ℤ → ℝ := fun g h => if (g - h).natAbs ∈ Shifts Mo then N.σd (g - h).natAbs else 0
  let γg : ℤ → ℤ → ℝ := fun g h => if (g - h).natAbs ∈ Shifts Mo then N.γd (g - h).natAbs else 0
  let c : ℤ → ℤ → ℝ × ℝ × ℝ := fun g h => (σg g h, κ9 * (γg g h * ηb g h), κ9 * (γg g h / ηb g h))
  have hcsym : ∀ g h, c h g = c g h := fun g h => by
    have e : (h - g).natAbs = (g - h).natAbs := by omega
    simp only [c, σg, γg, e, (hη g h).1]
  -- (5) for the two blocks in either order
  have pair0 : ∀ g h : ℤ, h < g → ∀ F H : Label → Pair Pos, Cts F → Cts H →
      2 * |Bf Mo C.K (Rset G C g) F (Rset G C h) H|
        ≤ (∑ j ∈ Rset G C g, Qc C.K (c g h) (F j)) + ∑ j ∈ Rset G C h, Qc C.K (c g h) (H j) := by
    intro g h hlt F H hF hH
    have en : (((g - h).natAbs : ℕ) : ℤ) = g - h := by omega
    refine Bf_bound hM _ _ hF hH (g := g) (h := h) (fun i hi => Rset_snd hi) (fun j hj => Rset_snd hj)
      (hη g h).2 ?_
    by_cases hsh : (g - h).natAbs ∈ Shifts Mo
    · refine (h3 _ hsh).2.1.mono fun x hx θ => ?_
      have h1 := (hx θ).1
      have h2 := (hx θ).2.1
      unfold partEq at h1 h2
      rw [en] at h1 h2
      simp only [σg, γg, if_pos hsh]
      exact ⟨h1, h2⟩
    · have hf : Mo.harm.filter (fun a => a.2 = g - h) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun a ha e => hsh ?_
        unfold Shifts
        refine Finset.mem_erase.2 ⟨by omega, Finset.mem_image.2 ⟨a, ha, by rw [e]⟩⟩
      refine ae_of_all _ fun x θ => ?_
      rw [hf]
      simp [σg, γg, if_neg hsh, opNorm]
  have pair : ∀ g h : ℤ, h ≠ g → ∀ F H : Label → Pair Pos, Cts F → Cts H →
      2 * |Bf Mo C.K (Rset G C g) F (Rset G C h) H|
        ≤ (∑ j ∈ Rset G C g, Qc C.K (c g h) (F j)) + ∑ j ∈ Rset G C h, Qc C.K (c g h) (H j) := by
    intro g h hne F H hF hH
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact pair0 g h hlt F H hF hH
    · have h1 := pair0 h g hlt H F hH hF
      rw [hcsym g h, Bf_symm hM] at h1
      linarith
  -- what one block pays
  let E : ℤ → ℤ → Label → ℝ := fun g h j =>
    Qc C.K (c g h) (if N.near g h then Tp N y w j - Pp N η j else Tp N y w j) + Qc C.K (c g h) (Yp N y j)
  let Fb : ℤ → ℤ → ℝ := fun g h => ∑ j ∈ Rset G C g, E g h j
  let Qj : Label → ℝ := fun j =>
    Qc C.K (N.y0 j, N.y1 j, N.y2 j) (Tp N y w j)
      - 2 * qc C.K (N.yn0 j, N.yn1 j, N.yn2 j) (Tp N y w j) (Pp N η j)
      + Qc C.K (N.yn0 j, N.yn1 j, N.yn2 j) (Pp N η j) + Qc C.K (N.y0 j, N.y1 j, N.y2 j) (Yp N y j)
  have hQj : ∀ g ∈ Blocks G, ∀ j ∈ Rset G C g, ∑ h ∈ (Blocks G).filter (fun h => h ≠ g), E g h j ≤ Qj j := by
    intro g _ j hj
    have hjg := Rset_snd hj
    have H := h8' j (Rset_res hj)
    simp only [hjg] at H
    obtain ⟨n1, n2, n3, f1, f2, f3⟩ := H
    have hsh0 : ¬ (g - g).natAbs ∈ Shifts Mo := by
      simp [Shifts]
    have hsum : ∀ (b : Bool) (f : ℕ → ℤ → ℝ),
        ∑ h ∈ (Blocks G).filter (fun h => h ≠ g ∧ N.near g h = b),
            (if (g - h).natAbs ∈ Shifts Mo then f (g - h).natAbs h else 0)
          = ∑ h ∈ (Blocks G).filter (fun h => (h - g).natAbs ∈ Shifts Mo ∧ N.near g h = b),
              f (h - g).natAbs h := by
      intro b f
      have e : ∀ h : ℤ, (g - h).natAbs = (h - g).natAbs := fun h => by omega
      simp only [e]
      exact sum_ne_near (Blocks G) g (N.near g) b (fun h => (h - g).natAbs ∈ Shifts Mo)
        (by show ¬(g - g).natAbs ∈ Shifts Mo; exact hsh0) (fun h => f (h - g).natAbs h)
    have s1 : ∀ b : Bool, ∑ h ∈ (Blocks G).filter (fun h => h ≠ g ∧ N.near g h = b), (c g h).1
        = ∑ h ∈ (Blocks G).filter (fun h => (h - g).natAbs ∈ Shifts Mo ∧ N.near g h = b),
            N.σd (h - g).natAbs := fun b => hsum b fun n _ => N.σd n
    have s2 : ∀ b : Bool, ∑ h ∈ (Blocks G).filter (fun h => h ≠ g ∧ N.near g h = b), (c g h).2.1
        = κ9 * ∑ h ∈ (Blocks G).filter (fun h => (h - g).natAbs ∈ Shifts Mo ∧ N.near g h = b),
            N.γd (h - g).natAbs * ηb g h := fun b => by
      rw [← hsum b fun n h => N.γd n * ηb g h, Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      simp only [c, γg, ite_mul, zero_mul]
    have s3 : ∀ b : Bool, ∑ h ∈ (Blocks G).filter (fun h => h ≠ g ∧ N.near g h = b), (c g h).2.2
        = κ9 * ∑ h ∈ (Blocks G).filter (fun h => (h - g).natAbs ∈ Shifts Mo ∧ N.near g h = b),
            N.γd (h - g).natAbs / ηb g h := fun b => by
      rw [← hsum b fun n h => N.γd n / ηb g h, Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      simp only [c, γg, ite_div, zero_div]
    rw [← Finset.sum_filter_add_sum_filter_not ((Blocks G).filter (fun h => h ≠ g)) (fun h => N.near g h = true),
      Finset.filter_filter, Finset.filter_filter]
    simp only [Bool.not_eq_true]
    have en : ∑ h ∈ (Blocks G).filter (fun h => h ≠ g ∧ N.near g h = true), E g h j
        = (∑ h ∈ (Blocks G).filter (fun h => h ≠ g ∧ N.near g h = true),
            Qc C.K (c g h) (Tp N y w j - Pp N η j))
          + ∑ h ∈ (Blocks G).filter (fun h => h ≠ g ∧ N.near g h = true), Qc C.K (c g h) (Yp N y j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun h hh => ?_
      simp only [E, if_pos (Finset.mem_filter.1 hh).2.2]
    have ef : ∑ h ∈ (Blocks G).filter (fun h => h ≠ g ∧ N.near g h = false), E g h j
        = (∑ h ∈ (Blocks G).filter (fun h => h ≠ g ∧ N.near g h = false), Qc C.K (c g h) (Tp N y w j))
          + ∑ h ∈ (Blocks G).filter (fun h => h ≠ g ∧ N.near g h = false), Qc C.K (c g h) (Yp N y j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun h hh => ?_
      simp only [E, (Finset.mem_filter.1 hh).2.2, Bool.false_eq_true, if_false]
    have l1 := sum_Qc_le cD C.K j _ (c g) ((s1 true).trans_le n1)
      ((s2 true).trans_le n2) ((s3 true).trans_le n3)
    have l2 := sum_Qc_le cT C.K j _ (c g) ((s1 false).trans_le f1)
      ((s2 false).trans_le f2) ((s3 false).trans_le f3)
    have l3 := sum_Qc_le cY C.K j _ (c g) ((s1 true).trans_le n1)
      ((s2 true).trans_le n2) ((s3 true).trans_le n3)
    have l4 := sum_Qc_le cY C.K j _ (c g) ((s1 false).trans_le f1)
      ((s2 false).trans_le f2) ((s3 false).trans_le f3)
    have key := Qc_sub C.K (N.yn0 j, N.yn1 j, N.yn2 j) cT cP j
    rw [Qc_I cD] at key
    rw [en, ef]
    simp only [Qj]
    rw [Qc_I cY C.K j, Qc_I cT C.K j (N.y0 j, N.y1 j, N.y2 j)]
    rw [Qc_I cT C.K j (N.yn0 j, N.yn1 j, N.yn2 j)] at key
    dsimp only at key ⊢
    nlinarith [l1, l2, l3, l4, key]
  -- put together
  have main := pairs (Blocks G) N.near hnear
    (fun g h => Bf Mo C.K (Rset G C g) (Xp N w) (Rset G C h) (Xp N w))
    (fun g h => Bf Mo C.K (Rset G C g) (Xp N w) (Rset G C h) (Yp N y))
    (fun g h => Bf Mo C.K (Rset G C g) (Tp N y w) (Rset G C h) (Tp N y w))
    (fun g h => Bf Mo C.K (Rset G C g) (Tp N y w) (Rset G C h) (Pp N η))
    (fun g h => Bf Mo C.K (Rset G C g) (Pp N η) (Rset G C h) (Pp N η))
    (fun g h => Bf Mo C.K (Rset G C g) (Yp N y) (Rset G C h) (Yp N y))
    (fun g h => Bf Mo C.K (Rset G C g) (fun j => Tp N y w j - Pp N η j) (Rset G C h)
      (fun j => Tp N y w j - Pp N η j))
    Fb (fun g => ∑ j ∈ Rset G C g, Qj j)
    (fun g h => by
      have e1 : Bf Mo C.K (Rset G C g) (Tp N y w) (Rset G C h) (Tp N y w)
          = Bf Mo C.K (Rset G C g) (fun j => Xp N w j + Yp N y j) (Rset G C h)
              (fun j => Xp N w j + Yp N y j) := by rw [← eT]
      rw [e1, Bf_add_left hM _ _ cX cY (cts_add cX cY), Bf_add_right hM _ _ cX cX cY,
        Bf_add_right hM _ _ cY cX cY, Bf_symm hM (Rset G C g) (Rset G C h) (Yp N y) (Xp N w)]
      ring)
    (fun g h => by
      have e1 : Bf Mo C.K (Rset G C g) (Tp N y w) (Rset G C h) (Tp N y w)
          = Bf Mo C.K (Rset G C g) (fun j => (Tp N y w j - Pp N η j) + Pp N η j) (Rset G C h)
              (fun j => (Tp N y w j - Pp N η j) + Pp N η j) := by rw [← eD]
      have e2 : ∀ a b : ℤ, Bf Mo C.K (Rset G C a) (Tp N y w) (Rset G C b) (Pp N η)
          = Bf Mo C.K (Rset G C a) (fun j => (Tp N y w j - Pp N η j) + Pp N η j) (Rset G C b) (Pp N η) :=
        fun a b => by rw [← eD]
      rw [e1, e2 g h, e2 h g, Bf_add_left hM _ _ cD cP (cts_add cD cP), Bf_add_right hM _ _ cD cD cP,
        Bf_add_right hM _ _ cP cD cP, Bf_add_left hM _ _ cD cP cP, Bf_add_left hM _ _ cD cP cP,
        Bf_symm hM (Rset G C g) (Rset G C h) (Pp N η) (fun j => Tp N y w j - Pp N η j),
        Bf_symm hM (Rset G C h) (Rset G C g) (Pp N η) (Pp N η)]
      ring)
    (fun g h hne => by
      have hne' : g ≠ h := Ne.symm hne
      have hy := pair g h hne (Yp N y) (Yp N y) cY cY
      have ey : Fb h g = ∑ j ∈ Rset G C h, (Qc C.K (c g h)
          (if N.near g h then Tp N y w j - Pp N η j else Tp N y w j) + Qc C.K (c g h) (Yp N y j)) := by
        simp only [Fb, E, hcsym g h, hnear h g]
      rw [ey]
      simp only [Fb, E, Finset.sum_add_distrib]
      by_cases hn : N.near g h = true
      · simp only [hn, if_true]
        have hd := pair g h hne _ _ cD cD
        have a1 := neg_abs_le (Bf Mo C.K (Rset G C g) (fun j => Tp N y w j - Pp N η j) (Rset G C h)
          (fun j => Tp N y w j - Pp N η j))
        have a2 := le_abs_self (Bf Mo C.K (Rset G C g) (Yp N y) (Rset G C h) (Yp N y))
        linarith
      · simp only [Bool.not_eq_true] at hn
        simp only [hn, Bool.false_eq_true, if_false]
        have ht := pair g h hne _ _ cT cT
        have a1 := neg_abs_le (Bf Mo C.K (Rset G C g) (Tp N y w) (Rset G C h) (Tp N y w))
        have a2 := le_abs_self (Bf Mo C.K (Rset G C g) (Yp N y) (Rset G C h) (Yp N y))
        linarith)
    (fun g hg => by
      have e : ∑ h ∈ (Blocks G).filter (fun h => h ≠ g), Fb g h
          = ∑ j ∈ Rset G C g, ∑ h ∈ (Blocks G).filter (fun h => h ≠ g), E g h j := Finset.sum_comm
      rw [e]
      exact Finset.sum_le_sum fun j hj => hQj g hg j hj)
  have eXX : Pm Mo C.K.set (Xf N w) (Xf N w)
      = ∑ g ∈ Blocks G, ∑ h ∈ Blocks G, Bf Mo C.K (Rset G C g) (Xp N w) (Rset G C h) (Xp N w) :=
    Bf_res hM cX cX
  have eXY : Pm Mo C.K.set (Xf N w) (Yf N y)
      = ∑ g ∈ Blocks G, ∑ h ∈ Blocks G, Bf Mo C.K (Rset G C g) (Xp N w) (Rset G C h) (Yp N y) :=
    Bf_res hM cX cY
  rw [eXX, eXY]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun l _ => ?_)) main
  have e2 : amt2 N Mo l y w = Bf Mo C.K (Rset G C l) (Xp N w) (Rset G C l) (Xp N w)
      + 2 * Bf Mo C.K (Rset G C l) (Xp N w) (Rset G C l) (Yp N y) := rfl
  have e3 : amt3 N Mo l y w η = ∑ h ∈ (Blocks G).filter (fun h => h ≠ l ∧ N.near l h = true),
      (2 * Bf Mo C.K (Rset G C l) (Tp N y w) (Rset G C h) (Pp N η)
        - Bf Mo C.K (Rset G C l) (Pp N η) (Rset G C h) (Pp N η)) := rfl
  have e4 : ∑ j ∈ Rset G C l, Qj j
      = (∑ j ∈ Rset G C l, qc C.K (N.y0 j, N.y1 j, N.y2 j) (Tp N y w j) (Tp N y w j))
        - 2 * (∑ j ∈ Rset G C l, qc C.K (N.yn0 j, N.yn1 j, N.yn2 j) (Tp N y w j) (Pp N η j))
        + (∑ j ∈ Rset G C l, qc C.K (N.yn0 j, N.yn1 j, N.yn2 j) (Pp N η j) (Pp N η j))
        + (∑ j ∈ Rset G C l, qc C.K (N.y0 j, N.y1 j, N.y2 j) (Yp N y j) (Yp N y j)) := by
    simp only [Qj, Qc, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [e2, e3, e4]
  ring

end Common.CellForm

#print axioms Common.CellForm.different_blocks
