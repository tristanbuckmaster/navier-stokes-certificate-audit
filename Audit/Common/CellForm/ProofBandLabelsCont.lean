import Audit.Common.CellForm.HelpProjection
import Audit.Common.CellForm.HelpAlgebra

/-!
# Helpers for `band_labels` and `off_labels`

The functions `A_a`, `D_a`, `W u`, `O u`, `𝒥z` are continuous on the cell and vanish if `a` is no harmonic.
Two ways to change the order of a sum over labels and harmonics.
-/

namespace Common.CellForm.BandCont

open MeasureTheory Set Matrix Finset
open scoped ComplexConjugate InnerProductSpace

noncomputable section

/-! ## Continuity -/

lemma cont_rhat (K : Rect) : Continuous fun x : Pos => K.rhat x.1 := by
  unfold Rect.rhat
  by_cases h : K.r₁ = 0
  · simp only [if_pos h]; exact continuous_const
  · simp only [if_neg h]; exact continuous_fst

section Top

variable {α : Type*} [TopologicalSpace α] {s : Set α}

lemma cont_apply {n : Type*} [Fintype n] {v : α → EuclideanSpace ℂ n} (hv : ContinuousOn v s) (i : n) :
    ContinuousOn (fun x => v x i) s :=
  (PiLp.continuous_apply 2 (fun _ : n => ℂ) i).comp_continuousOn hv

lemma cont_toLp {n : Type*} [Fintype n] {v : α → n → ℂ} (hv : ∀ i, ContinuousOn (fun x => v x i) s) :
    ContinuousOn (fun x => (WithLp.toLp 2 (v x) : EuclideanSpace ℂ n)) s :=
  (PiLp.continuous_toLp 2 (fun _ : n => ℂ)).comp_continuousOn (continuousOn_pi.2 hv)

lemma cont_lin {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (L : E →ₗ[ℂ] F) {v : α → E} (hv : ContinuousOn v s) :
    ContinuousOn (fun x => L (v x)) s :=
  L.continuous_of_finiteDimensional.comp_continuousOn hv

lemma cont_mulVec {M : α → Mat} {v : α → Vec} (hM : ContinuousOn M s) (hv : ContinuousOn v s) :
    ContinuousOn (fun x => Matrix.toEuclideanLin (M x) (v x)) s := by
  have h1 : ContinuousOn (fun x => (v x).ofLp) s := continuousOn_pi.2 fun i => cont_apply hv i
  have h2 : ContinuousOn (fun x => M x *ᵥ (v x).ofLp) s :=
    (continuous_fst.matrix_mulVec continuous_snd).comp_continuousOn (hM.prodMk h1)
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp_continuousOn h2

lemma cont_Lpot {M : α → Mat} {v : α → Vec} (hM : ContinuousOn M s) (hv : ContinuousOn v s) :
    ContinuousOn (fun x => Lpot (M x) (v x)) s := by
  let e : (Vec →ₗ[ℂ] Fam) ≃ₗ[ℂ] (Vec →L[ℂ] Fam) := LinearMap.toContinuousLinearMap
  let Φ : Mat →ₗ[ℂ] (Vec →L[ℂ] Fam) := e.toLinearMap ∘ₗ Lpot
  have hΦ : Continuous Φ := Φ.continuous_of_finiteDimensional
  have h : ContinuousOn (fun x => Φ (M x)) s := hΦ.comp_continuousOn hM
  exact h.clm_apply hv

lemma cont_LpotT {M : α → Mat} {v : α → Fam} (hM : ContinuousOn M s) (hv : ContinuousOn v s) :
    ContinuousOn (fun x => LpotT (M x) (v x)) s := by
  have h : (fun x => LpotT (M x) (v x))
      = fun x => WithLp.toLp 2 fun k => ∑ p, Lpot (M x) (EuclideanSpace.single k 1) p * v x p := rfl
  rw [h]
  refine cont_toLp fun k => continuousOn_finsetSum _ fun p _ => ?_
  exact (cont_apply (cont_Lpot hM continuousOn_const) p).mul (cont_apply hv p)

lemma cont_vcross {a b : α → Vec} (ha : ContinuousOn a s) (hb : ContinuousOn b s) :
    ContinuousOn (fun x => vcross (a x) (b x)) s := by
  refine cont_toLp fun i => ?_
  have a' := fun i => cont_apply ha i
  have b' := fun i => cont_apply hb i
  fin_cases i <;> simp [cross_apply] <;> exact ((a' _).mul (b' _)).sub ((a' _).mul (b' _))

lemma cont_vconj {a : α → Vec} (ha : ContinuousOn a s) : ContinuousOn (fun x => vconj (a x)) s :=
  cont_toLp fun i => Complex.continuous_conj.comp_continuousOn (cont_apply ha i)

end Top

/-! ## `𝒥z` as a linear map -/

/-- `colTheta` as a linear map. -/
def colThetaL : Vec →ₗ[ℂ] Fam where
  toFun := colTheta
  map_add' a b := by
    ext p
    show (if p.2 = 1 then (a + b) p.1 else 0) = (if p.2 = 1 then a p.1 else 0) + (if p.2 = 1 then b p.1 else 0)
    split <;> simp
  map_smul' c a := by
    ext p
    show (if p.2 = 1 then (c • a) p.1 else 0) = c * (if p.2 = 1 then a p.1 else 0)
    split <;> simp

/-- `z ↦ 𝒥z`. -/
def JcL (k : ℤ) : Vec →ₗ[ℂ] Fam := colThetaL ∘ₗ LinearMap.adjoint (NvecInv k)

lemma JcL_apply (k : ℤ) (z : Vec) : JcL k z = Jc k z := rfl

lemma Jc_zero (k : ℤ) : Jc k 0 = 0 := by rw [← JcL_apply, map_zero]

lemma Jc_smul (k : ℤ) (c : ℂ) (z : Vec) : Jc k (c • z) = c • Jc k z := by
  rw [← JcL_apply, map_smul, JcL_apply]

lemma Jc_rsmul (k : ℤ) (r : ℝ) (z : Vec) : Jc k (r • z) = r • Jc k z := by
  rw [← Complex.coe_smul r z, Jc_smul, Complex.coe_smul]

lemma Jc_sum {ι : Type*} (k : ℤ) (s : Finset ι) (z : ι → Vec) : Jc k (∑ i ∈ s, z i) = ∑ i ∈ s, Jc k (z i) := by
  rw [← JcL_apply, map_sum]; rfl

/-! ## The functions on the cell -/

variable {C : CellSpec} {Mo : Model}

lemma cont_Aa (hM : Mo.Good C.K.set) (a : Label) {F : Pair Pos} (hs : Continuous F.s) (hv : Continuous F.v) :
    ContinuousOn (Aa C Mo a F) C.K.set := by
  unfold Aa
  refine (cont_rhat C.K).continuousOn.smul (ContinuousOn.add ?_ ?_)
  · exact (cont_lin (LinearMap.adjoint curl)
      (cont_mulVec (hM.cont a).1 (cont_lin curl hs.continuousOn))).neg
  · exact (cont_Lpot (hM.cont a).2.1 hv.continuousOn).const_smul (1 / 2 : ℂ)

lemma cont_Da (hM : Mo.Good C.K.set) (a : Label) {F : Pair Pos} (hs : Continuous F.s) :
    ContinuousOn (Da C Mo a F) C.K.set := by
  unfold Da
  exact (cont_rhat C.K).continuousOn.smul (cont_LpotT (hM.cont a).2.1 hs.continuousOn)

lemma cont_phi {i : Label} (hψ : ∀ c, ContinuousOn (C.ψ i c) C.K.set) (u : UVec C) :
    ContinuousOn (phi C i u) C.K.set := by
  unfold phi
  exact continuousOn_finsetSum _ fun c _ => (hψ c).const_smul (u i c)

lemma cont_Wu (hM : Mo.Good C.K.set) {i : Label} (hψ : ∀ c, ContinuousOn (C.ψ i c) C.K.set) (s : Label)
    (u : UVec C) : ContinuousOn (Wu C Mo i s u) C.K.set := by
  unfold Wu
  exact (cont_rhat C.K).continuousOn.smul (cont_vcross (cont_vconj (hM.cont _).2.2.1) (cont_phi hψ u))

lemma cont_Ou (hM : Mo.Good C.K.set) {i : Label} (hψ : ∀ c, ContinuousOn (C.ψ i c) C.K.set) (s : Label)
    (u : UVec C) : ContinuousOn (Ou C Mo i s u) C.K.set := by
  unfold Ou
  exact (cont_rhat C.K).continuousOn.smul (cont_vcross (cont_phi hψ u) (cont_vconj (hM.cont _).2.2.2))

lemma Aa_zero (hM : Mo.Good C.K.set) {a : Label} (ha : a ∉ Mo.harm) (F : Pair Pos) (x : Pos) :
    Aa C Mo a F x = 0 := by
  obtain ⟨h1, h2, _, _⟩ := hM.zero a ha x
  simp [Aa, h1, h2]

lemma Da_zero (hM : Mo.Good C.K.set) {a : Label} (ha : a ∉ Mo.harm) (F : Pair Pos) (x : Pos) :
    Da C Mo a F x = 0 := by
  obtain ⟨_, h2, _, _⟩ := hM.zero a ha x
  have h : LpotT (Mo.G a x) (F.s x) = 0 := by
    ext k
    rw [LpotT_apply, h2]
    simp
  simp [Da, h]

lemma vcross_zero_left (b : Vec) : vcross 0 b = 0 := by simp [vcross]

lemma vcross_zero_right (a : Vec) : vcross a 0 = 0 := by simp [vcross]

lemma vconj_zero : vconj (0 : Vec) = 0 := by
  ext i; simp [vconj]

lemma Wu_zero (hM : Mo.Good C.K.set) {i s : Label} (ha : i - s ∉ Mo.harm) (u : UVec C) (x : Pos) :
    Wu C Mo i s u x = 0 := by
  obtain ⟨_, _, h3, _⟩ := hM.zero _ ha x
  simp [Wu, h3, vconj_zero, vcross_zero_left]

lemma Ou_zero (hM : Mo.Good C.K.set) {i s : Label} (ha : i - s ∉ Mo.harm) (u : UVec C) (x : Pos) :
    Ou C Mo i s u x = 0 := by
  obtain ⟨_, _, _, h4⟩ := hM.zero _ ha x
  simp [Ou, h4, vconj_zero, vcross_zero_right]

/-! ## The order of sums -/

section Sums

variable {M : Type*} [AddCommMonoid M]

/-- The pairs `(j, a)` with `j + a ∈ t` are the pairs `(b, a)` with `b − a ∈ s`. -/
lemma reindex_shift (s t harm : Finset Label) (T : Label → Label → Label → M) :
    (∑ j ∈ s, ∑ a ∈ harm, if j + a ∈ t then T j (j + a) a else 0)
      = ∑ b ∈ t, ∑ a ∈ harm, if b - a ∈ s then T (b - a) b a else 0 := by
  rw [Finset.sum_comm, Finset.sum_comm (s := t)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun j => j + a) (fun b => b - a) (fun j hj => ?_) (fun b hb => ?_)
    (fun j _ => add_sub_cancel_right j a) (fun b _ => sub_add_cancel b a) (fun j _ => ?_)
  · rw [Finset.mem_filter] at hj ⊢
    exact ⟨hj.2, by rw [add_sub_cancel_right]; exact hj.1⟩
  · rw [Finset.mem_filter] at hb ⊢
    exact ⟨hb.2, by rw [sub_add_cancel]; exact hb.1⟩
  · rw [add_sub_cancel_right]

/-- A sum over `j ∈ s` of terms of the harmonic `b − j` is a sum over the harmonics. -/
lemma reindex_diff (s harm : Finset Label) (b : Label) (h : Label → Label → M)
    (h0 : ∀ j a, a ∉ harm → h j a = 0) :
    (∑ j ∈ s, h j (b - j)) = ∑ a ∈ harm, if b - a ∈ s then h (b - a) a else 0 := by
  rw [← Finset.sum_filter]
  rw [← Finset.sum_filter_of_ne (s := s) (p := fun j => b - j ∈ harm)
    (fun j _ hj => by by_contra hc; exact hj (h0 _ _ hc))]
  refine Finset.sum_nbij' (fun j => b - j) (fun a => b - a) (fun j hj => ?_) (fun a ha => ?_)
    (fun j _ => sub_sub_cancel b j) (fun a _ => sub_sub_cancel b a) (fun j _ => ?_)
  · rw [Finset.mem_filter] at hj ⊢
    exact ⟨hj.2, by rw [sub_sub_cancel]; exact hj.1⟩
  · rw [Finset.mem_filter] at ha ⊢
    exact ⟨ha.2, by rw [sub_sub_cancel]; exact ha.1⟩
  · rw [sub_sub_cancel]

/-- The two together: each term depends on `j` and on `b = j + a`. -/
lemma reindex_pairs (s t harm : Finset Label) (f : Label → Label → M) (h0 : ∀ j b, b - j ∉ harm → f j b = 0) :
    (∑ j ∈ s, ∑ a ∈ harm, if j + a ∈ t then f j (j + a) else 0) = ∑ b ∈ t, ∑ j ∈ s, f j b := by
  rw [reindex_shift s t harm fun j b _ => f j b]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h := reindex_diff s harm b (fun j a => if a ∈ harm then f j b else 0) (fun j a ha => if_neg ha)
  have e1 : (∑ j ∈ s, if b - j ∈ harm then f j b else 0) = ∑ j ∈ s, f j b := by
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hc
    · rfl
    · exact (h0 j b hc).symm
  rw [← e1, h]
  refine Finset.sum_congr rfl fun a ha => ?_
  simp only [if_pos ha]

/-- The sum over `a` of a function of `i − a` is the sum of the function of `i + a`. -/
lemma sum_sub_harm {harm : Finset Label} (hn : ∀ a ∈ harm, -a ∈ harm) (i : Label) (h : Label → M) :
    (∑ a ∈ harm, h (i - a)) = ∑ a ∈ harm, h (i + a) :=
  Finset.sum_nbij' (fun a => -a) (fun a => -a) (fun a ha => hn a ha) (fun a ha => hn a ha)
    (fun a _ => neg_neg a) (fun a _ => neg_neg a) (fun a _ => by rw [sub_eq_add_neg])

end Sums

end

end Common.CellForm.BandCont
