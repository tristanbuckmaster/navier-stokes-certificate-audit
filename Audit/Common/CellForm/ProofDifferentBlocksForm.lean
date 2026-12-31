import Audit.Common.CellForm.Statements
import Audit.Common.CellForm.HelpParseval
import Audit.Common.CellForm.HelpProjection
import Audit.Common.CellForm.HelpAlgebra

/-!
# Helpers for step 7: the model form `𝒫` on two trigonometric families

`Bf Mo K s F t H` is `𝒫` of the two finite families. It is a double sum over the labels (`Bf_eq_sum`), it is additive
and symmetric, and between two blocks only the harmonics with `a₂ = g − h` enter (`Bf_block`).
-/

namespace Common.CellForm.DB

open MeasureTheory Set Matrix UnitAddTorus
open scoped ComplexConjugate InnerProductSpace

noncomputable section

/-- Both parts of every label are continuous. -/
def Cts (F : Label → Pair Pos) : Prop := ∀ j, Continuous (F j).s ∧ Continuous (F j).v

/-- The integrand of `𝒫` with the model. -/
def pd (Mo : Model) (F H : Pair (Pos × Ang)) (p : Pos × Ang) : ℂ :=
  potDens (Mo.Sm p) (Mo.Gm p) (F.s p) (F.v p) (H.s p) (H.v p)

/-- `𝒫` of two finite families. -/
def Bf (Mo : Model) (K : Rect) (s : Finset Label) (F : Label → Pair Pos) (t : Finset Label) (H : Label → Pair Pos) :
    ℝ := Pm Mo K.set (trigPair s F) (trigPair t H)

/-! ## `potDens` is linear in the matrices and sesquilinear in the vectors -/

lemma LpotT_sum {ι : Type*} (s : Finset ι) (c : ι → ℂ) (G : ι → Mat) (x : Fam) :
    LpotT (∑ a ∈ s, c a • G a) x = ∑ a ∈ s, c a • LpotT (G a) x := by
  ext k
  simp only [LpotT_apply, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, WithLp.ofLp_sum,
    Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun p _ => by ring

lemma potDens_sum_SG {ι : Type*} (s : Finset ι) (c : ι → ℂ) (S G : ι → Mat) (sA : Fam) (vA : Vec) (sB : Fam)
    (vB : Vec) :
    potDens (∑ a ∈ s, c a • S a) (∑ a ∈ s, c a • G a) sA vA sB vB
      = ∑ a ∈ s, c a * potDens (S a) (G a) sA vA sB vB := by
  unfold potDens
  rw [LpotT_sum]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, inner_sum, inner_smul_right,
    mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.mul_sum]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun a _ => by ring
  · exact Finset.sum_congr rfl fun a _ => by ring

lemma potDens_sum_left {ι : Type*} (s : Finset ι) (c : ι → ℂ) (S G : Mat) (a : ι → Fam) (b : ι → Vec) (sB : Fam)
    (vB : Vec) :
    potDens S G (∑ i ∈ s, c i • a i) (∑ i ∈ s, c i • b i) sB vB
      = ∑ i ∈ s, conj (c i) * potDens S G (a i) (b i) sB vB := by
  unfold potDens
  simp only [map_sum, map_smul, sum_inner, inner_smul_left, mul_add, mul_neg, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, Finset.mul_sum]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  · exact Finset.sum_congr rfl fun i _ => by ring

lemma potDens_sum_right {ι : Type*} (s : Finset ι) (c : ι → ℂ) (S G : Mat) (sA : Fam) (vA : Vec) (a : ι → Fam)
    (b : ι → Vec) :
    potDens S G sA vA (∑ i ∈ s, c i • a i) (∑ i ∈ s, c i • b i)
      = ∑ i ∈ s, c i * potDens S G sA vA (a i) (b i) := by
  unfold potDens
  simp only [map_sum, map_smul, inner_sum, inner_smul_right, mul_add, mul_neg, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, Finset.mul_sum]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  · exact Finset.sum_congr rfl fun i _ => by ring

/-! ## One term of the expansion -/

/-- The position part of one term: harmonic `a`, labels `i` and `j`. -/
def tx (Mo : Model) (a : Label) (F H : Label → Pair Pos) (i j : Label) (x : Pos) : ℂ :=
  potDens (Mo.S a x) (Mo.G a x) ((F i).s x) ((F i).v x) ((H j).s x) ((H j).v x)

/-- The angle part of one term. -/
def ta (a i j : Label) (θ : Ang) : ℂ := conj (wave i θ) * (wave a θ * wave j θ)

lemma ta_eq (a i j : Label) (θ : Ang) : ta a i j θ = wave (-i + (a + j)) θ := by
  have h : ∀ u v : Label, wave (u + v) θ = wave u θ * wave v θ := fun u v => by
    have e : mode (u + v) = mode u + mode v := by
      funext k; fin_cases k <;> simp [mode]
    unfold wave
    rw [e, mFourier_add]
  have hn : wave (-i) θ = conj (wave i θ) := by
    have e : mode (-i) = -mode i := by
      funext k; fin_cases k <;> simp [mode]
    unfold wave
    rw [e, mFourier_neg]
  unfold ta
  rw [h, h, hn]

lemma integral_ta {a i j : Label} (h : a + j ≠ i) : ∫ θ, ta a i j θ ∂angVol = 0 := by
  simp only [ta_eq]
  rw [Pars.integral_wave, if_neg]
  intro e
  exact h (neg_add_eq_zero.1 e).symm

lemma integrable_ta (a i j : Label) : Integrable (ta a i j) angVol := by
  have e : ta a i j = fun θ => wave (-i + (a + j)) θ := funext (ta_eq a i j)
  rw [e]
  exact Integrable.of_bound (Pars.continuous_wave _).aestronglyMeasurable 1
    (ae_of_all _ fun θ => (Pars.norm_wave _ θ).le)

/-! ### Continuity, one operation at a time -/

lemma cont_Lpot : Continuous fun q : Mat × Vec => Lpot q.1 q.2 := by
  have e : ∀ q : Mat × Vec, Lpot q.1 q.2 = ∑ k, q.2 k • (Lpot.flip (EuclideanSpace.single k 1)) q.1 := by
    intro q
    have hc : q.2 = ∑ k, q.2 k • EuclideanSpace.single k (1 : ℂ) := by
      have h := (EuclideanSpace.basisFun (Fin 3) ℂ).sum_repr q.2
      simpa using h.symm
    conv_lhs => rw [hc]
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, LinearMap.flip_apply]
  rw [funext e]
  refine continuous_finsetSum _ fun k _ => ?_
  have h1 : Continuous fun q : Mat × Vec => q.2 k := (PiLp.continuous_apply 2 _ k).comp continuous_snd
  have h2 : Continuous fun q : Mat × Vec => (Lpot.flip (EuclideanSpace.single k 1)) q.1 :=
    (LinearMap.continuous_of_finiteDimensional (Lpot.flip (EuclideanSpace.single k 1))).comp continuous_fst
  exact h1.smul h2

lemma cont_LpotT : Continuous fun q : Mat × Fam => LpotT q.1 q.2 := by
  have e : ∀ q : Mat × Fam, LpotT q.1 q.2
      = WithLp.toLp 2 (fun k => ∑ p, (Lpot.flip (EuclideanSpace.single k 1)) q.1 p * q.2 p) := by
    intro q
    ext k
    rw [LpotT_apply]
    rfl
  rw [funext e]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => continuous_finsetSum _ fun p _ => ?_)
  have h1 : Continuous fun q : Mat × Fam => (Lpot.flip (EuclideanSpace.single k 1)) q.1 :=
    (LinearMap.continuous_of_finiteDimensional (Lpot.flip (EuclideanSpace.single k 1))).comp continuous_fst
  have h2 : Continuous fun q : Mat × Fam => q.2 p := (PiLp.continuous_apply 2 _ p).comp continuous_snd
  exact ((PiLp.continuous_apply 2 _ p).comp h1).mul h2

lemma cont_mulMat : Continuous fun q : Mat × Vec => Matrix.toEuclideanLin q.1 q.2 := by
  have e : ∀ q : Mat × Vec, Matrix.toEuclideanLin q.1 q.2 = WithLp.toLp 2 (fun k => ∑ p, q.1 k p * q.2 p) := by
    intro q
    ext k
    rfl
  rw [funext e]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => continuous_finsetSum _ fun p _ => ?_)
  have h1 : Continuous fun q : Mat × Vec => q.1 k p :=
    (continuous_apply p).comp ((continuous_apply k).comp continuous_fst)
  have h2 : Continuous fun q : Mat × Vec => q.2 p := (PiLp.continuous_apply 2 _ p).comp continuous_snd
  exact h1.mul h2

lemma contOn_curl {f : Pos → Fam} {s : Set Pos} (hf : ContinuousOn f s) : ContinuousOn (fun x => curl (f x)) s :=
  (LinearMap.continuous_of_finiteDimensional curl).comp_continuousOn (f := f) hf

lemma contOn_Lpot {G : Pos → Mat} {v : Pos → Vec} {s : Set Pos} (hG : ContinuousOn G s) (hv : ContinuousOn v s) :
    ContinuousOn (fun x => Lpot (G x) (v x)) s :=
  cont_Lpot.comp_continuousOn (f := fun x => (G x, v x)) (hG.prodMk hv)

lemma contOn_LpotT {G : Pos → Mat} {v : Pos → Fam} {s : Set Pos} (hG : ContinuousOn G s) (hv : ContinuousOn v s) :
    ContinuousOn (fun x => LpotT (G x) (v x)) s :=
  cont_LpotT.comp_continuousOn (f := fun x => (G x, v x)) (hG.prodMk hv)

lemma contOn_mulMat {G : Pos → Mat} {v : Pos → Vec} {s : Set Pos} (hG : ContinuousOn G s) (hv : ContinuousOn v s) :
    ContinuousOn (fun x => Matrix.toEuclideanLin (G x) (v x)) s :=
  cont_mulMat.comp_continuousOn (f := fun x => (G x, v x)) (hG.prodMk hv)

lemma contOn_potDens {S G : Pos → Mat} {sA sB : Pos → Fam} {vA vB : Pos → Vec} {s : Set Pos}
    (hS : ContinuousOn S s) (hG : ContinuousOn G s) (hsA : ContinuousOn sA s) (hvA : ContinuousOn vA s)
    (hsB : ContinuousOn sB s) (hvB : ContinuousOn vB s) :
    ContinuousOn (fun x => potDens (S x) (G x) (sA x) (vA x) (sB x) (vB x)) s := by
  have h1 := ContinuousOn.inner (𝕜 := ℂ) (contOn_curl hsA) (contOn_mulMat hS (contOn_curl hsB))
  have h2 := ContinuousOn.inner (𝕜 := ℂ) hsA (contOn_Lpot hG hvB)
  have h3 := ContinuousOn.inner (𝕜 := ℂ) hvA (contOn_LpotT hG hsB)
  have c : ContinuousOn (fun _ : Pos => (1 / 2 : ℂ)) s := continuousOn_const
  exact (h1.neg.add (c.mul h2)).add (c.mul h3)

lemma continuousOn_tx {Mo : Model} {K : Rect} (hM : Mo.Good K.set) (a : Label) {F H : Label → Pair Pos}
    (hF : Cts F) (hH : Cts H) (i j : Label) : ContinuousOn (tx Mo a F H i j) K.set :=
  contOn_potDens (hM.cont a).1 (hM.cont a).2.1 (hF i).1.continuousOn (hF i).2.continuousOn
    (hH j).1.continuousOn (hH j).2.continuousOn

lemma integrable_tx {Mo : Model} {K : Rect} (hM : Mo.Good K.set) (a : Label) {F H : Label → Pair Pos}
    (hF : Cts F) (hH : Cts H) (i j : Label) : Integrable (tx Mo a F H i j) K.mu :=
  memLp_one_iff_integrable.1 (Proj.memLp_mu_of_continuousOn (continuousOn_tx hM a hF hH i j) 1)

lemma integrable_term {Mo : Model} {K : Rect} (hM : Mo.Good K.set) (a : Label) {F H : Label → Pair Pos}
    (hF : Cts F) (hH : Cts H) (i j : Label) :
    Integrable (fun p : Pos × Ang => tx Mo a F H i j p.1 * ta a i j p.2) (muT K.set) :=
  (integrable_tx hM a hF hH i j).mul_prod (integrable_ta a i j)

lemma integral_term (Mo : Model) (K : Rect) (a : Label) (F H : Label → Pair Pos) (i j : Label) :
    ∫ p, tx Mo a F H i j p.1 * ta a i j p.2 ∂muT K.set
      = (∫ x, tx Mo a F H i j x ∂K.mu) * ∫ θ, ta a i j θ ∂angVol :=
  integral_prod_mul (μ := muA K.set) (ν := angVol) (tx Mo a F H i j) (ta a i j)

/-! ## The expansion -/

lemma expand (Mo : Model) (h : Finset Label) (s t : Finset Label) (F H : Label → Pair Pos) (p : Pos × Ang) :
    potDens (∑ a ∈ h, wave a p.2 • Mo.S a p.1) (∑ a ∈ h, wave a p.2 • Mo.G a p.1)
        ((trigPair s F).s p) ((trigPair s F).v p) ((trigPair t H).s p) ((trigPair t H).v p)
      = ∑ a ∈ h, ∑ i ∈ s, ∑ j ∈ t, tx Mo a F H i j p.1 * ta a i j p.2 := by
  rw [potDens_sum_SG]
  refine Finset.sum_congr rfl fun a _ => ?_
  show wave a p.2 * potDens _ _ (∑ i ∈ s, wave i p.2 • (F i).s p.1) (∑ i ∈ s, wave i p.2 • (F i).v p.1)
    (∑ j ∈ t, wave j p.2 • (H j).s p.1) (∑ j ∈ t, wave j p.2 • (H j).v p.1) = _
  rw [potDens_sum_left, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [potDens_sum_right, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold tx ta
  ring

lemma integrable_expand {Mo : Model} {K : Rect} (hM : Mo.Good K.set) (h s t : Finset Label)
    {F H : Label → Pair Pos} (hF : Cts F) (hH : Cts H) :
    Integrable (fun p : Pos × Ang => potDens (∑ a ∈ h, wave a p.2 • Mo.S a p.1) (∑ a ∈ h, wave a p.2 • Mo.G a p.1)
        ((trigPair s F).s p) ((trigPair s F).v p) ((trigPair t H).s p) ((trigPair t H).v p)) (muT K.set) := by
  simp only [expand]
  exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_term hM a hF hH i j

lemma integral_expand {Mo : Model} {K : Rect} (hM : Mo.Good K.set) (h s t : Finset Label)
    {F H : Label → Pair Pos} (hF : Cts F) (hH : Cts H) :
    ∫ p, potDens (∑ a ∈ h, wave a p.2 • Mo.S a p.1) (∑ a ∈ h, wave a p.2 • Mo.G a p.1)
        ((trigPair s F).s p) ((trigPair s F).v p) ((trigPair t H).s p) ((trigPair t H).v p) ∂muT K.set
      = ∑ a ∈ h, ∑ i ∈ s, ∑ j ∈ t, ∫ p, tx Mo a F H i j p.1 * ta a i j p.2 ∂muT K.set := by
  simp only [expand]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      exact integral_finsetSum _ fun j _ => integrable_term hM a hF hH i j
    · exact fun i _ => integrable_finsetSum _ fun j _ => integrable_term hM a hF hH i j
  · exact fun a _ => integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_term hM a hF hH i j

lemma integrable_pd {Mo : Model} {K : Rect} (hM : Mo.Good K.set) (s t : Finset Label)
    {F H : Label → Pair Pos} (hF : Cts F) (hH : Cts H) :
    Integrable (pd Mo (trigPair s F) (trigPair t H)) (muT K.set) :=
  integrable_expand hM Mo.harm s t hF hH

lemma Bf_eq_re {Mo : Model} {K : Rect} (hM : Mo.Good K.set) (s t : Finset Label) {F H : Label → Pair Pos}
    (hF : Cts F) (hH : Cts H) :
    Bf Mo K s F t H = (∫ p, pd Mo (trigPair s F) (trigPair t H) p ∂muT K.set).re :=
  integral_re (integrable_pd hM s t hF hH)

/-- The value of `𝒫` for one pair of labels. -/
def bpair (Mo : Model) (K : Rect) (F H : Label → Pair Pos) (i j : Label) : ℝ :=
  (∑ a ∈ Mo.harm, ∫ p, tx Mo a F H i j p.1 * ta a i j p.2 ∂muT K.set).re

lemma Bf_eq_sum {Mo : Model} {K : Rect} (hM : Mo.Good K.set) (s t : Finset Label) {F H : Label → Pair Pos}
    (hF : Cts F) (hH : Cts H) : Bf Mo K s F t H = ∑ i ∈ s, ∑ j ∈ t, bpair Mo K F H i j := by
  rw [Bf_eq_re hM s t hF hH]
  have h : ∫ p, pd Mo (trigPair s F) (trigPair t H) p ∂muT K.set
      = ∑ i ∈ s, ∑ j ∈ t, ∑ a ∈ Mo.harm, ∫ p, tx Mo a F H i j p.1 * ta a i j p.2 ∂muT K.set := by
    refine Eq.trans (integral_expand hM Mo.harm s t hF hH) ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [h]
  simp only [bpair, Complex.re_sum]

/-! ## Additivity -/

lemma trigPair_add_s (s : Finset Label) (F F' : Label → Pair Pos) (p : Pos × Ang) :
    (trigPair s fun j => F j + F' j).s p = (trigPair s F).s p + (trigPair s F').s p := by
  show ∑ j ∈ s, wave j p.2 • ((F j).s p.1 + (F' j).s p.1)
    = ∑ j ∈ s, wave j p.2 • (F j).s p.1 + ∑ j ∈ s, wave j p.2 • (F' j).s p.1
  simp only [smul_add, Finset.sum_add_distrib]

lemma trigPair_add_v (s : Finset Label) (F F' : Label → Pair Pos) (p : Pos × Ang) :
    (trigPair s fun j => F j + F' j).v p = (trigPair s F).v p + (trigPair s F').v p := by
  show ∑ j ∈ s, wave j p.2 • ((F j).v p.1 + (F' j).v p.1)
    = ∑ j ∈ s, wave j p.2 • (F j).v p.1 + ∑ j ∈ s, wave j p.2 • (F' j).v p.1
  simp only [smul_add, Finset.sum_add_distrib]

lemma cts_add {F F' : Label → Pair Pos} (hF : Cts F) (hF' : Cts F') : Cts fun j => F j + F' j :=
  fun j => ⟨(hF j).1.add (hF' j).1, (hF j).2.add (hF' j).2⟩

/-! ## Symmetry -/

lemma conj_potMat (G : Mat) (c : Fin 3 → ℂ) :
    (potMat G c).map (starRingEnd ℂ) = potMat (G.map (starRingEnd ℂ)) (fun k => conj (c k)) := by
  have hX : ∀ v : Fin 3 → ℂ, (crossMat v).map (starRingEnd ℂ) = crossMat (fun k => conj (v k)) := by
    intro v
    ext i j
    fin_cases i <;> fin_cases j <;> simp [crossMat]
  have hv : (fun k => conj ((G *ᵥ c) k)) = G.map (starRingEnd ℂ) *ᵥ fun k => conj (c k) :=
    funext fun k => RingHom.map_mulVec (starRingEnd ℂ) G c k
  have e1 : (crossMat (G *ᵥ c)).map (starRingEnd ℂ)
      = crossMat (G.map (starRingEnd ℂ) *ᵥ fun k => conj (c k)) := by rw [hX, hv]
  have e2 : (crossMat c * Gᵀ).map (starRingEnd ℂ)
      = crossMat (fun k => conj (c k)) * (G.map (starRingEnd ℂ))ᵀ := by
    rw [Matrix.map_mul, hX, transpose_map]
  have hh : conj (1 / 2 : ℂ) = 1 / 2 := by rw [map_div₀, map_one, map_ofNat]
  ext i j
  have f1 := congrFun (congrFun e1 i) j
  have f2 := congrFun (congrFun e2 i) j
  rw [map_apply] at f1 f2
  unfold potMat
  rw [map_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    smul_eq_mul, map_sub, map_mul, f1, f2, hh]

lemma conj_Lpot {G : Mat} (hG : G.map (starRingEnd ℂ) = G) (c : Vec) (p : Fin 3 × Fin 3) :
    conj (Lpot G c p) = Lpot G (vconj c) p := by
  have h := conj_potMat G c.ofLp
  rw [hG] at h
  exact congrFun (congrFun h p.1) p.2

lemma inner_LpotT {G : Mat} (hG : G.map (starRingEnd ℂ) = G) (v : Vec) (s : Fam) :
    ⟪v, LpotT G s⟫_ℂ = conj ⟪s, Lpot G v⟫_ℂ := by
  rw [inner_conj_symm, PiLp.inner_apply, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_Lpot hG]
  have h := sum_mul_Lpot G (vconj v) s
  exact h.symm

lemma potDens_swap {S G : Mat} (hS : S.IsHermitian) (hG : G.map (starRingEnd ℂ) = G) (sA : Fam) (vA : Vec)
    (sB : Fam) (vB : Vec) : potDens S G sB vB sA vA = conj (potDens S G sA vA sB vB) := by
  have h1 : ⟪curl sB, Matrix.toEuclideanLin S (curl sA)⟫_ℂ
      = conj ⟪curl sA, Matrix.toEuclideanLin S (curl sB)⟫_ℂ := by
    rw [inner_conj_symm]
    exact (Matrix.isSymmetric_toEuclideanLin_iff.2 hS (curl sB) (curl sA)).symm
  have h2 : ⟪sB, Lpot G vA⟫_ℂ = conj ⟪vA, LpotT G sB⟫_ℂ := by
    rw [inner_LpotT hG, Complex.conj_conj]
  unfold potDens
  rw [h1, h2, inner_LpotT hG vB sA]
  have hh : conj (1 / 2 : ℂ) = 1 / 2 := by rw [map_div₀, map_one, map_ofNat]
  rw [map_add, map_add, map_neg, map_mul, map_mul, hh]
  ring

/-- On the cell the model matrices are real, and `S` is symmetric. -/
lemma model_real {Mo : Model} {K : Rect} (hM : Mo.Good K.set) {x : Pos} (hx : x ∈ K.set) (θ : Ang) :
    (Mo.Sm (x, θ)).IsHermitian ∧ (Mo.Gm (x, θ)).map (starRingEnd ℂ) = Mo.Gm (x, θ) := by
  have hw : ∀ a : Label, conj (wave a θ) = wave (-a) θ := fun a => by
    have e : mode (-a) = -mode a := by
      funext k; fin_cases k <;> simp [mode]
    unfold wave
    rw [e, mFourier_neg]
  have real : ∀ M : Label → Pos → Mat, (∀ a, M (-a) x = (M a x).map (starRingEnd ℂ)) →
      (∑ a ∈ Mo.harm, wave a θ • M a x).map (starRingEnd ℂ) = ∑ a ∈ Mo.harm, wave a θ • M a x := by
    intro M hc
    ext i j
    simp only [map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, hw]
    refine Finset.sum_bij' (fun a _ => -a) (fun a _ => -a) (fun a ha => hM.neg_mem a ha)
      (fun a ha => hM.neg_mem a ha) (fun a _ => neg_neg a) (fun a _ => neg_neg a) fun a _ => ?_
    rw [hc a, map_apply]
  have hS := real Mo.S fun a => (hM.conj_neg a x hx).1
  have hG := real Mo.G fun a => (hM.conj_neg a x hx).2.1
  refine ⟨?_, hG⟩
  have hT : (Mo.Sm (x, θ))ᵀ = Mo.Sm (x, θ) := by
    show (∑ a ∈ Mo.harm, wave a θ • Mo.S a x)ᵀ = ∑ a ∈ Mo.harm, wave a θ • Mo.S a x
    rw [transpose_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [transpose_smul, (hM.symm a x hx).eq]
  ext i j
  rw [conjTranspose_apply]
  have h1 : Mo.Sm (x, θ) j i = Mo.Sm (x, θ) i j := by
    conv_lhs => rw [← hT]
    rfl
  rw [h1]
  exact congrFun (congrFun hS i) j

lemma Bf_symm {Mo : Model} {K : Rect} (hM : Mo.Good K.set) (s t : Finset Label) (F H : Label → Pair Pos) :
    Bf Mo K s F t H = Bf Mo K t H s F := by
  unfold Bf Pm Pform
  refine integral_congr_ae ?_
  filter_upwards [Alg.ae_fst_mem K] with p hp
  have h := model_real hM hp p.2
  rw [potDens_swap h.1 h.2 ((trigPair t H).s p) ((trigPair t H).v p), Complex.conj_re]

/-! ## Between two blocks only the harmonics with `a₂ = g − h` enter -/

lemma Bf_block {Mo : Model} {K : Rect} (hM : Mo.Good K.set) (s t : Finset Label) {F H : Label → Pair Pos}
    (hF : Cts F) (hH : Cts H) {g h : ℤ} (hs : ∀ i ∈ s, i.2 = g) (ht : ∀ j ∈ t, j.2 = h) :
    Bf Mo K s F t H = (∫ p, potDens
        (∑ a ∈ Mo.harm.filter (fun a => a.2 = g - h), wave a p.2 • Mo.S a p.1)
        (∑ a ∈ Mo.harm.filter (fun a => a.2 = g - h), wave a p.2 • Mo.G a p.1)
        ((trigPair s F).s p) ((trigPair s F).v p) ((trigPair t H).s p) ((trigPair t H).v p) ∂muT K.set).re := by
  rw [Bf_eq_re hM s t hF hH, integral_expand hM _ s t hF hH]
  refine congrArg Complex.re (Eq.trans (integral_expand hM Mo.harm s t hF hH) ?_)
  refine (Finset.sum_filter_of_ne fun a _ hne => ?_).symm
  by_contra hcon
  refine hne (Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_)
  rw [integral_term, integral_ta, mul_zero]
  intro e
  apply hcon
  have := congrArg Prod.snd e
  rw [Prod.snd_add, hs i hi, ht j hj] at this
  omega

/-! ## The bound of a pair, (5) -/

lemma potDens_le {S G : Mat} {σ γ η : ℝ} (hS : opNorm S ≤ σ) (hG : opNorm G ≤ γ) (hη : 0 < η) (sA : Fam)
    (vA : Vec) (sB : Fam) (vB : Vec) :
    2 * ‖potDens S G sA vA sB vB‖
      ≤ (σ * ‖curl sA‖ ^ 2 + κ9 * (γ * η) * ‖sA‖ ^ 2 + κ9 * (γ / η) * ‖vA‖ ^ 2)
        + (σ * ‖curl sB‖ ^ 2 + κ9 * (γ * η) * ‖sB‖ ^ 2 + κ9 * (γ / η) * ‖vB‖ ^ 2) := by
  have hσ : 0 ≤ σ := (opNorm_nonneg S).trans hS
  have hγ : 0 ≤ γ := (opNorm_nonneg G).trans hG
  have h1 : ‖⟪curl sA, Matrix.toEuclideanLin S (curl sB)⟫_ℂ‖ ≤ ‖curl sA‖ * (σ * ‖curl sB‖) := by
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact (norm_mulVec_le S _).trans (mul_le_mul_of_nonneg_right hS (norm_nonneg _))
  have h2 : ‖⟪sA, Lpot G vB⟫_ℂ‖ ≤ ‖sA‖ * (3 / √2 * γ * ‖vB‖) := by
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact (norm_Lpot_le G _).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hG (by positivity)) (norm_nonneg _))
  have h3 : ‖⟪vA, LpotT G sB⟫_ℂ‖ ≤ ‖vA‖ * (3 / √2 * γ * ‖sB‖) := by
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact (norm_LpotT_le G _).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hG (by positivity)) (norm_nonneg _))
  have h4 : ‖potDens S G sA vA sB vB‖ ≤ ‖curl sA‖ * (σ * ‖curl sB‖) + 1 / 2 * (‖sA‖ * (3 / √2 * γ * ‖vB‖))
      + 1 / 2 * (‖vA‖ * (3 / √2 * γ * ‖sB‖)) := by
    unfold potDens
    have hh : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [norm_neg]; exact h1
    · rw [norm_mul, hh]; exact mul_le_mul_of_nonneg_left h2 (by norm_num)
    · rw [norm_mul, hh]; exact mul_le_mul_of_nonneg_left h3 (by norm_num)
  have hk : κ9 = 3 / √2 / 2 := by
    have h8 : √8 = 2 * √2 := by
      rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    unfold κ9
    rw [h8]
    ring
  have am : ∀ a b : ℝ, 2 * (a * b) ≤ η * a ^ 2 + b ^ 2 / η := fun a b => by
    have h : 0 ≤ (η * a - b) ^ 2 / η := div_nonneg (sq_nonneg _) hη.le
    have e : (η * a - b) ^ 2 / η = η * a ^ 2 + b ^ 2 / η - 2 * (a * b) := by
      field_simp
      ring
    linarith
  have hc : 0 ≤ κ9 * γ := mul_nonneg (by rw [hk]; positivity) hγ
  have m1 := mul_le_mul_of_nonneg_left (am ‖sA‖ ‖vB‖) hc
  have m2 := mul_le_mul_of_nonneg_left (am ‖sB‖ ‖vA‖) hc
  have m3 := mul_le_mul_of_nonneg_left (two_mul_le_add_sq ‖curl sA‖ ‖curl sB‖) hσ
  have e3 : 3 / √2 = 2 * κ9 := by rw [hk]; ring
  rw [e3] at h4
  have e1 : κ9 * (γ * η) * ‖sA‖ ^ 2 + κ9 * (γ / η) * ‖vB‖ ^ 2 = κ9 * γ * (η * ‖sA‖ ^ 2 + ‖vB‖ ^ 2 / η) := by
    ring
  have e2 : κ9 * (γ * η) * ‖sB‖ ^ 2 + κ9 * (γ / η) * ‖vA‖ ^ 2 = κ9 * γ * (η * ‖sB‖ ^ 2 + ‖vA‖ ^ 2 / η) := by
    ring
  linarith

lemma memLp_cts {F : Label → Pair Pos} (hF : Cts F) (K : Rect) (j : Label) :
    MemLp (F j).s 2 K.mu ∧ MemLp (F j).v 2 K.mu :=
  ⟨Proj.memLp_mu_of_continuousOn (hF j).1.continuousOn 2, Proj.memLp_mu_of_continuousOn (hF j).2.continuousOn 2⟩

/-- `∫ (c_ω|ω|² + c_s|s|² + c_v|v|²)` of one family, over `K × Ang`. -/
lemma integral_energy (K : Rect) (c : ℝ × ℝ × ℝ) (s : Finset Label) {F : Label → Pair Pos} (hF : Cts F) :
    Integrable (fun p => c.1 * ‖curl ((trigPair s F).s p)‖ ^ 2 + c.2.1 * ‖(trigPair s F).s p‖ ^ 2
        + c.2.2 * ‖(trigPair s F).v p‖ ^ 2) (muT K.set) ∧
      ∫ p, (c.1 * ‖curl ((trigPair s F).s p)‖ ^ 2 + c.2.1 * ‖(trigPair s F).s p‖ ^ 2
        + c.2.2 * ‖(trigPair s F).v p‖ ^ 2) ∂muT K.set = ∑ j ∈ s, Qc K c (F j) := by
  have hs : MemLp (trigPair s F).s 2 (muT K.set) :=
    Pars.memLp_trig s (fun j => (F j).s) fun j _ => (memLp_cts hF K j).1
  have hv : MemLp (trigPair s F).v 2 (muT K.set) :=
    Pars.memLp_trig s (fun j => (F j).v) fun j _ => (memLp_cts hF K j).2
  have hc : MemLp (fun p => curl ((trigPair s F).s p)) 2 (muT K.set) := Proj.curlR.comp_memLp' hs
  have i1 := ((memLp_two_iff_integrable_sq_norm hc.1).1 hc).const_mul c.1
  have i2 := ((memLp_two_iff_integrable_sq_norm hs.1).1 hs).const_mul c.2.1
  have i3 := ((memLp_two_iff_integrable_sq_norm hv.1).1 hv).const_mul c.2.2
  refine ⟨(i1.add i2).add i3, ?_⟩
  have i12 : Integrable (fun p => c.1 * ‖curl ((trigPair s F).s p)‖ ^ 2 + c.2.1 * ‖(trigPair s F).s p‖ ^ 2)
      (muT K.set) := i1.add i2
  rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
    integral_const_mul]
  exact Pars.integral_trigPair K c s F fun j _ => memLp_cts hF K j

/-- **(5)** for the two blocks `g`, `h`, with the bounds `σ`, `γ` of the harmonics `a₂ = g − h`. -/
lemma Bf_bound {Mo : Model} {K : Rect} (hM : Mo.Good K.set) (s t : Finset Label) {F H : Label → Pair Pos}
    (hF : Cts F) (hH : Cts H) {g h : ℤ} (hs : ∀ i ∈ s, i.2 = g) (ht : ∀ j ∈ t, j.2 = h) {σ γ η : ℝ}
    (hη : 0 < η)
    (hb : ∀ᵐ x ∂K.mu, ∀ θ : Ang,
      opNorm (∑ a ∈ Mo.harm.filter (fun a => a.2 = g - h), wave a θ • Mo.S a x) ≤ σ ∧
      opNorm (∑ a ∈ Mo.harm.filter (fun a => a.2 = g - h), wave a θ • Mo.G a x) ≤ γ) :
    2 * |Bf Mo K s F t H| ≤ (∑ j ∈ s, Qc K (σ, κ9 * (γ * η), κ9 * (γ / η)) (F j))
      + ∑ j ∈ t, Qc K (σ, κ9 * (γ * η), κ9 * (γ / η)) (H j) := by
  have eF := integral_energy K (σ, κ9 * (γ * η), κ9 * (γ / η)) s hF
  have eH := integral_energy K (σ, κ9 * (γ * η), κ9 * (γ / η)) t hH
  rw [← eF.2, ← eH.2, ← integral_add eF.1 eH.1, Bf_block hM s t hF hH hs ht]
  have hi := integrable_expand hM (Mo.harm.filter (fun a => a.2 = g - h)) s t hF hH
  refine (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (norm_integral_le_integral_norm _))
    zero_le_two).trans ?_
  rw [← integral_const_mul]
  refine integral_mono_ae (hi.norm.const_mul 2) (eF.1.add eH.1) ?_
  have hx : ∀ᵐ p ∂muT K.set, ∀ θ : Ang,
      opNorm (∑ a ∈ Mo.harm.filter (fun a => a.2 = g - h), wave a θ • Mo.S a p.1) ≤ σ ∧
      opNorm (∑ a ∈ Mo.harm.filter (fun a => a.2 = g - h), wave a θ • Mo.G a p.1) ≤ γ := by
    have : SFinite (muA K.set) := by unfold muA; infer_instance
    exact Measure.quasiMeasurePreserving_fst.ae hb
  filter_upwards [hx] with p hp
  exact potDens_le (hp p.2).1 (hp p.2).2 hη _ _ _ _

end

end Common.CellForm.DB
