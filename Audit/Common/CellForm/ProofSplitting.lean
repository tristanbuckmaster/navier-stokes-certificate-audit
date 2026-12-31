import Audit.Common.CellForm.Statements
import Audit.Common.CellForm.HelpProjection
import Audit.Common.CellForm.ProofSplittingPot

/-!
# Steps 1 (f), (g) and 2: `splitting`
-/

namespace Common.CellForm

open MeasureTheory Set Matrix Finset UnitAddTorus
open scoped ComplexConjugate InnerProductSpace ENNReal

noncomputable section

namespace Split

/-- The potential integrand of two square-integrable pairs is integrable. -/
lemma pint {S G : Pos × Ang → Mat} {A : Set Pos} (hS : Pot.MatOk (muT A) S) (hG : Pot.MatOk (muT A) G)
    {F H : Pair (Pos × Ang)} (hF : F.Sq A) (hH : H.Sq A) : PInt S G A F H :=
  Pot.integrable_potDens hS hG hF.1 hF.2 hH.1 hH.2

lemma sq_sub {A : Set Pos} {F H : Pair (Pos × Ang)} (hF : F.Sq A) (hH : H.Sq A) : (F - H).Sq A :=
  ⟨hF.1.sub hH.1, hF.2.sub hH.2⟩

lemma sq_pairT {G : Globals} {C : CellSpec} {N : Num G C} (s : Finset Label) (T : (j : Label) → Unk N j) :
    (trigPair s fun j => pairT N j (T j)).Sq C.K.set :=
  Pars.sq_trigPair _ _ _ fun j _ =>
    ⟨Proj.memLp_mu_of_nu (Proj.memLp_sT C.K j (T j)), Proj.memLp_mu_of_nu (Proj.memLp_vT C.K j (T j))⟩

lemma sq_Xf {G : Globals} {C : CellSpec} (N : Num G C) (w : WVec N) : (Xf N w).Sq C.K.set :=
  sq_pairT _ _

lemma sq_Yf {G : Globals} {C : CellSpec} (N : Num G C) (y : YVec N) : (Yf N y).Sq C.K.set :=
  sq_pairT _ _

/-- The Fourier coefficient of a difference. -/
lemma ae_hat_sub {A : Set Pos} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F H : Pos × Ang → E} (hF : MemLp F 2 (muT A)) (hH : MemLp H 2 (muT A)) :
    ∀ᵐ x ∂muA A, ∀ ι : Label, hat (F - H) ι x = hat F ι x - hat H ι x := by
  filter_upwards [Pars.ae_memLp_slice hF, Pars.ae_memLp_slice hH] with x h1 h2 ι
  rw [hat_eq_integral, hat_eq_integral, hat_eq_integral]
  simp only [Pi.sub_apply, smul_sub]
  exact integral_sub (Pars.integrable_wave_smul (h1.integrable one_le_two) _)
    (Pars.integrable_wave_smul (h2.integrable one_le_two) _)

/-- Testing with one wave gives the coefficient. -/
lemma integral_inner_wave {A : Set Pos} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (b : Label) {f : Pos → E} (hf : MemLp f 2 (muA A)) {H : Pos × Ang → E}
    (hH : MemLp H 2 (muT A)) :
    Integrable (fun p => ⟪H p, wave b p.2 • f p.1⟫_ℂ) (muT A) ∧
      ∫ p, ⟪H p, wave b p.2 • f p.1⟫_ℂ ∂muT A = ∫ x, ⟪hat H b x, f x⟫_ℂ ∂muA A := by
  have e : trig {b} (fun _ => f) = fun p : Pos × Ang => wave b p.2 • f p.1 := by
    funext p
    simp [trig]
  have hm : MemLp (fun p : Pos × Ang => wave b p.2 • f p.1) 2 (muT A) := by
    rw [← e]
    exact Pars.memLp_trig {b} (fun _ => f) fun _ _ => hf
  refine ⟨Pars.integrable_inner' hH hm, ?_⟩
  have key := Pars.integral_inner_trig (A := A) {b} (fun _ => f) (H := H) (fun _ _ => hf) hH
  rw [e, Finset.sum_singleton] at key
  have c1 : ∫ p, ⟪H p, wave b p.2 • f p.1⟫_ℂ ∂muT A
      = conj (∫ p, ⟪wave b p.2 • f p.1, H p⟫_ℂ ∂muT A) := by
    rw [← integral_conj]
    exact integral_congr_ae (ae_of_all _ fun p => (inner_conj_symm _ _).symm)
  rw [c1, key, ← integral_conj]
  exact integral_congr_ae (ae_of_all _ fun x => inner_conj_symm _ _)

lemma wave_add (a b : Label) (θ : Ang) : wave (a + b) θ = wave a θ * wave b θ := by
  have e : mode (a + b) = mode a + mode b := by
    funext i
    fin_cases i <;> rfl
  unfold wave
  rw [e, mFourier_add]

section Cell

variable {G : Globals} {C : CellSpec} {N : Num G C} {Mo : Model}

lemma continuousOn_fA (hM : Mo.Good C.K.set) (a : Label) {s : Pos → Fam} {v : Pos → Vec}
    (hs : Continuous s) (hv : Continuous v) :
    ContinuousOn (fun x => -(LinearMap.adjoint curl (Matrix.toEuclideanLin (Mo.S a x) (curl (s x))))
      + (1 / 2 : ℂ) • Lpot (Mo.G a x) (v x)) C.K.set := by
  have hc : Continuous curl := LinearMap.continuous_of_finiteDimensional curl
  have hA : Continuous (LinearMap.adjoint curl) := LinearMap.continuous_of_finiteDimensional _
  have h1 : ContinuousOn (fun x => Matrix.toEuclideanLin (Mo.S a x) (curl (s x))) C.K.set :=
    Pot.contOn_toEuc₂ (hM.cont a).1 (hc.comp hs).continuousOn
  have h2 : ContinuousOn (fun x => Lpot (Mo.G a x) (v x)) C.K.set :=
    Pot.contOn_Lpot₂ (hM.cont a).2.1 hv.continuousOn
  exact (hA.comp_continuousOn h1).neg.add (h2.const_smul (1 / 2 : ℂ))

lemma continuousOn_gD (hM : Mo.Good C.K.set) (a : Label) {s : Pos → Fam} (hs : Continuous s) :
    ContinuousOn (fun x => LpotT (Mo.G a x) (s x)) C.K.set :=
  Pot.contOn_LpotT₂ (hM.cont a).2.1 hs.continuousOn

lemma memLp_Aa (h0 : 0 ≤ C.K.r₁) (hM : Mo.Good C.K.set) (a : Label) (w : WVec N) (j : Label) :
    MemLp (Aa C Mo a (Xp N w j)) 2 C.K.nu :=
  Proj.memLp_rhat_smul h0 (Proj.memLp_nu_of_continuousOn
    (continuousOn_fA hM a (Proj.continuous_sT j _) (Proj.continuous_vT j _)) 2)

lemma memLp_Da (h0 : 0 ≤ C.K.r₁) (hM : Mo.Good C.K.set) (a : Label) (w : WVec N) (j : Label) :
    MemLp (Da C Mo a (Xp N w j)) 2 C.K.nu :=
  Proj.memLp_rhat_smul h0 (Proj.memLp_nu_of_continuousOn
    (continuousOn_gD hM a (Proj.continuous_sT j _)) 2)

/-- One harmonic and one source: the integral against `B` is the page's pairing with the label `j + a`. -/
lemma integral_term (h0 : 0 ≤ C.K.r₁) (hM : Mo.Good C.K.set) (w : WVec N) {B : Pair (Pos × Ang)}
    (hB : B.Sq C.K.set) (j a : Label) :
    Integrable (fun p => wave (j + a) p.2
        * potDens (Mo.S a p.1) (Mo.G a p.1) (B.s p) (B.v p) ((Xp N w j).s p.1) ((Xp N w j).v p.1))
        (muT C.K.set) ∧
      ∫ p, wave (j + a) p.2
          * potDens (Mo.S a p.1) (Mo.G a p.1) (B.s p) (B.v p) ((Xp N w j).s p.1) ((Xp N w j).v p.1)
          ∂muT C.K.set
        = pterm C Mo (lab B (j + a)) a (Xp N w j) := by
  set f : Pos → Fam := fun x =>
    -(LinearMap.adjoint curl (Matrix.toEuclideanLin (Mo.S a x) (curl ((Xp N w j).s x))))
      + (1 / 2 : ℂ) • Lpot (Mo.G a x) ((Xp N w j).v x) with hfdef
  set g : Pos → Vec := fun x => LpotT (Mo.G a x) ((Xp N w j).s x) with hgdef
  have hf : MemLp f 2 (muA C.K.set) := Proj.memLp_mu_of_continuousOn
    (continuousOn_fA hM a (Proj.continuous_sT j _) (Proj.continuous_vT j _)) 2
  have hg : MemLp g 2 (muA C.K.set) := Proj.memLp_mu_of_continuousOn
    (continuousOn_gD hM a (Proj.continuous_sT j _)) 2
  have e : ∀ p : Pos × Ang, wave (j + a) p.2
      * potDens (Mo.S a p.1) (Mo.G a p.1) (B.s p) (B.v p) ((Xp N w j).s p.1) ((Xp N w j).v p.1)
      = ⟪B.s p, wave (j + a) p.2 • f p.1⟫_ℂ + (1 / 2 : ℂ) * ⟪B.v p, wave (j + a) p.2 • g p.1⟫_ℂ := by
    intro p
    have e2 : ⟪curl (B.s p), Matrix.toEuclideanLin (Mo.S a p.1) (curl ((Xp N w j).s p.1))⟫_ℂ
        = ⟪B.s p, LinearMap.adjoint curl (Matrix.toEuclideanLin (Mo.S a p.1)
            (curl ((Xp N w j).s p.1)))⟫_ℂ := (LinearMap.adjoint_inner_right _ _ _).symm
    simp only [hfdef, hgdef, potDens, e2, inner_smul_right, inner_add_right, inner_neg_right]
    ring
  have i1 := integral_inner_wave (A := C.K.set) (j + a) hf hB.1
  have i2 := integral_inner_wave (A := C.K.set) (j + a) hg hB.2
  refine ⟨(i1.1.add (i2.1.const_mul (1 / 2 : ℂ))).congr (ae_of_all _ fun p => (e p).symm), ?_⟩
  rw [integral_congr_ae (ae_of_all _ e), integral_add i1.1 (i2.1.const_mul (1 / 2 : ℂ)),
    integral_const_mul, i1.2, i2.2]
  unfold pterm
  have k1 : ∫ x, ⟪hat B.s (j + a) x, f x⟫_ℂ ∂muA C.K.set
      = ipK C.K (lab B (j + a)).s (Aa C Mo a (Xp N w j)) := Proj.integral_inner_mu h0 _ _
  have k2 : ∫ x, ⟪hat B.v (j + a) x, g x⟫_ℂ ∂muA C.K.set
      = ipK C.K (lab B (j + a)).v (Da C Mo a (Xp N w j)) := Proj.integral_inner_mu h0 _ _
  rw [k1, k2]

/-- (d), the first formula. -/
lemma pm_Xf (h0 : 0 ≤ C.K.r₁) (hM : Mo.Good C.K.set) (w : WVec N) (B : Pair (Pos × Ang))
    (hB : B.Sq C.K.set) :
    2 * Pm Mo C.K.set (Xf N w) B
      = 2 * (∑ j ∈ res G C, ∑ a ∈ Mo.harm, pterm C Mo (lab B (j + a)) a (Xp N w j)).re := by
  have hint : Integrable (fun p => potDens (Mo.Sm p) (Mo.Gm p) (B.s p) (B.v p) ((Xf N w).s p)
      ((Xf N w).v p)) (muT C.K.set) :=
    pint (Pot.matOk_Sm hM) (Pot.matOk_Gm hM) hB (sq_Xf N w)
  have h1 : Pm Mo C.K.set (Xf N w) B
      = ∫ p, (potDens (Mo.Sm p) (Mo.Gm p) (B.s p) (B.v p) ((Xf N w).s p) ((Xf N w).v p)).re
          ∂muT C.K.set := by
    refine integral_congr_ae ?_
    filter_upwards [Alg.ae_fst_mem C.K] with p hp
    have hsw := Pot.potDens_swap (Pot.isSymm_Sm hM hp p.2) (Pot.realM_Sm hM hp p.2)
      (Pot.realM_Gm hM hp p.2) (B.s p) (B.v p) ((Xf N w).s p) ((Xf N w).v p)
    have hsw' := congrArg Complex.re hsw
    rwa [Complex.conj_re] at hsw'
  have h2 : ∫ p, potDens (Mo.Sm p) (Mo.Gm p) (B.s p) (B.v p) ((Xf N w).s p) ((Xf N w).v p)
        ∂muT C.K.set
      = ∑ j ∈ res G C, ∑ a ∈ Mo.harm, pterm C Mo (lab B (j + a)) a (Xp N w j) := by
    have e : ∀ p : Pos × Ang,
        potDens (Mo.Sm p) (Mo.Gm p) (B.s p) (B.v p) ((Xf N w).s p) ((Xf N w).v p)
        = ∑ j ∈ res G C, ∑ a ∈ Mo.harm, wave (j + a) p.2
            * potDens (Mo.S a p.1) (Mo.G a p.1) (B.s p) (B.v p) ((Xp N w j).s p.1) ((Xp N w j).v p.1) := by
      intro p
      have es : (Xf N w).s p = ∑ j ∈ res G C, wave j p.2 • (Xp N w j).s p.1 := rfl
      have ev : (Xf N w).v p = ∑ j ∈ res G C, wave j p.2 • (Xp N w j).v p.1 := rfl
      rw [es, ev, Pot.potDens_sum_right]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Pot.potDens_smul_right, Model.Sm, Model.Gm, Pot.potDens_sum_SG, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Pot.potDens_smul_SG, wave_add]
      ring
    rw [integral_congr_ae (ae_of_all _ e), integral_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun a _ => (integral_term h0 hM w hB j a).1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun a _ => (integral_term h0 hM w hB j a).1]
    exact Finset.sum_congr rfl fun a _ => (integral_term h0 hM w hB j a).2
  have h3 := integral_re hint
  rw [h1, ← h2]
  exact congrArg (2 * ·) h3

/-- (d), the second formula. -/
lemma pm_trigPair (hM : Mo.Good C.K.set) (s₁ s₂ : Finset Label) (F H : Label → Pair Pos)
    (hF : ∀ j, MemLp (F j).s 2 C.K.mu ∧ MemLp (F j).v 2 C.K.mu)
    (hH : ∀ j, MemLp (H j).s 2 C.K.mu ∧ MemLp (H j).v 2 C.K.mu) :
    Pm Mo C.K.set (trigPair s₁ F) (trigPair s₂ H)
      = (∑ i ∈ s₁, ∑ j ∈ s₂, ∫ x, potDens (Mo.S (i - j) x) (Mo.G (i - j) x)
          ((F i).s x) ((F i).v x) ((H j).s x) ((H j).v x) ∂C.K.mu).re := by
  have hFq : (trigPair s₁ F).Sq C.K.set := Pars.sq_trigPair _ _ _ fun j _ => hF j
  have hHq : (trigPair s₂ H).Sq C.K.set := Pars.sq_trigPair _ _ _ fun j _ => hH j
  have hint : Integrable (fun p => potDens (Mo.Sm p) (Mo.Gm p) ((trigPair s₁ F).s p)
      ((trigPair s₁ F).v p) ((trigPair s₂ H).s p) ((trigPair s₂ H).v p)) (muT C.K.set) :=
    pint (Pot.matOk_Sm hM) (Pot.matOk_Gm hM) hFq hHq
  set D : Label → Label → Label → Pos → ℂ := fun a i j x =>
    potDens (Mo.S a x) (Mo.G a x) ((F i).s x) ((F i).v x) ((H j).s x) ((H j).v x) with hD
  have hDint : ∀ a i j, Integrable (D a i j) (muA C.K.set) := fun a i j => by
    have hok : ∀ Φ : Pos → Mat, ContinuousOn Φ C.K.set → Pot.MatOk (muA C.K.set) Φ := by
      intro Φ hΦ
      obtain ⟨B, hB⟩ := Alg.opNorm_sum_wave_bound (K := C.K) {(0 : Label)} (fun _ => Φ) (fun _ => hΦ)
      refine ⟨Pot.aesm_of_contOn_mat hΦ, B, ?_⟩
      have hmem : ∀ᵐ x ∂muA C.K.set, x ∈ C.K.set := Proj.ae_mu_mem C.K
      filter_upwards [hmem] with x hx
      have h := hB x hx 0
      have w1 : wave (0 : Label) (0 : Ang) = 1 := by
        have e0 : mode (0 : Label) = 0 := by
          funext i
          fin_cases i <;> rfl
        unfold wave
        rw [e0, mFourier_zero]
        rfl
      rwa [Finset.sum_singleton, w1, one_smul] at h
    exact Pot.integrable_potDens (hok _ (hM.cont a).1) (hok _ (hM.cont a).2.1) (hF i).1 (hF i).2
      (hH j).1 (hH j).2
  have hwave : ∀ b : Label, Integrable (wave b) angVol := fun b =>
    (Pars.continuous_wave b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hterm : ∀ a i j, Integrable (fun p : Pos × Ang => D a i j p.1 * wave (a + j - i) p.2)
      (muT C.K.set) := fun a i j => (hDint a i j).mul_prod (hwave _)
  have hval : ∀ a i j, ∫ p, D a i j p.1 * wave (a + j - i) p.2 ∂muT C.K.set
      = if a = i - j then ∫ x, D a i j x ∂muA C.K.set else 0 := by
    intro a i j
    unfold muT
    rw [integral_prod_mul (D a i j) (wave (a + j - i)), Pars.integral_wave]
    have hiff : a + j - i = 0 ↔ a = i - j := by
      rw [sub_eq_zero, eq_sub_iff_add_eq]
    by_cases h : a = i - j
    · rw [if_pos h, if_pos (hiff.2 h), mul_one]
    · rw [if_neg h, if_neg (mt hiff.1 h), mul_zero]
  have hsum : ∀ i j, ∑ a ∈ Mo.harm, (if a = i - j then ∫ x, D a i j x ∂muA C.K.set else 0)
      = ∫ x, D (i - j) i j x ∂muA C.K.set := by
    intro i j
    by_cases h : i - j ∈ Mo.harm
    · rw [Finset.sum_eq_single (i - j) (fun a _ ha => if_neg ha) (fun h' => (h' h).elim), if_pos rfl]
    · rw [Finset.sum_eq_zero fun a ha => if_neg fun e => h (by rwa [e] at ha)]
      have z : D (i - j) i j = fun _ => 0 := by
        funext x
        simp only [hD, (hM.zero _ h x).1, (hM.zero _ h x).2.1, Pot.potDens_zero_SG]
      rw [z, integral_zero]
  have e : ∀ p : Pos × Ang,
      potDens (Mo.Sm p) (Mo.Gm p) ((trigPair s₁ F).s p) ((trigPair s₁ F).v p) ((trigPair s₂ H).s p)
        ((trigPair s₂ H).v p)
      = ∑ i ∈ s₁, ∑ j ∈ s₂, ∑ a ∈ Mo.harm, D a i j p.1 * wave (a + j - i) p.2 := by
    intro p
    have e1 : (trigPair s₁ F).s p = ∑ i ∈ s₁, wave i p.2 • (F i).s p.1 := rfl
    have e2 : (trigPair s₁ F).v p = ∑ i ∈ s₁, wave i p.2 • (F i).v p.1 := rfl
    have e3 : (trigPair s₂ H).s p = ∑ j ∈ s₂, wave j p.2 • (H j).s p.1 := rfl
    have e4 : (trigPair s₂ H).v p = ∑ j ∈ s₂, wave j p.2 • (H j).v p.1 := rfl
    rw [e1, e2, e3, e4, Pot.potDens_sum_left]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pot.potDens_sum_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pot.potDens_smul_left, Pot.potDens_smul_right, Model.Sm, Model.Gm, Pot.potDens_sum_SG,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have w : wave (a + j - i) p.2 = conj (wave i p.2) * (wave j p.2 * wave a p.2) := by
      rw [Pot.conj_wave, ← wave_add, ← wave_add]
      congr 1
      abel
    rw [Pot.potDens_smul_SG, w]
    simp only [hD]
    ring
  have h1 : ∫ p, potDens (Mo.Sm p) (Mo.Gm p) ((trigPair s₁ F).s p) ((trigPair s₁ F).v p)
        ((trigPair s₂ H).s p) ((trigPair s₂ H).v p) ∂muT C.K.set
      = ∑ i ∈ s₁, ∑ j ∈ s₂, ∫ x, D (i - j) i j x ∂muA C.K.set := by
    rw [integral_congr_ae (ae_of_all _ e), integral_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun a _ => hterm a i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun a _ => hterm a i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun a _ => hterm a i j]
    simp only [hval]
    exact hsum i j
  have h3 := integral_re hint
  show _ = (∑ i ∈ s₁, ∑ j ∈ s₂, ∫ x, D (i - j) i j x ∂muA C.K.set).re
  rw [← h1]
  exact h3

/-! ### `pterm` -/

lemma pterm_congr {B B' : Pair Pos} (hs : B.s =ᵐ[C.K.nu] B'.s) (hv : B.v =ᵐ[C.K.nu] B'.v) (a : Label)
    (F : Pair Pos) : pterm C Mo B a F = pterm C Mo B' a F := by
  have h1 : ipK C.K B.s (Aa C Mo a F) = ipK C.K B'.s (Aa C Mo a F) :=
    integral_congr_ae (hs.mono fun x hx => by simp only [hx])
  have h2 : ipK C.K B.v (Da C Mo a F) = ipK C.K B'.v (Da C Mo a F) :=
    integral_congr_ae (hv.mono fun x hx => by simp only [hx])
  unfold pterm
  rw [h1, h2]

lemma pterm_zero (a : Label) (F : Pair Pos) : pterm C Mo ⟨fun _ => 0, fun _ => 0⟩ a F = 0 := by
  simp [pterm, ipK]

lemma pterm_add (h0 : 0 ≤ C.K.r₁) (hM : Mo.Good C.K.set) {B B' : Pair Pos}
    (hs : MemLp B.s 2 C.K.nu) (hv : MemLp B.v 2 C.K.nu) (hs' : MemLp B'.s 2 C.K.nu)
    (hv' : MemLp B'.v 2 C.K.nu) (a : Label) (w : WVec N) (j : Label) :
    pterm C Mo ⟨fun x => B.s x + B'.s x, fun x => B.v x + B'.v x⟩ a (Xp N w j)
      = pterm C Mo B a (Xp N w j) + pterm C Mo B' a (Xp N w j) := by
  unfold pterm
  simp only
  rw [Proj.ipK_add_left hs hs' (memLp_Aa h0 hM a w j), Proj.ipK_add_left hv hv' (memLp_Da h0 hM a w j)]
  ring

end Cell

end Split

/-- **Steps 1 (f), (g) and 2.** -/
theorem splitting : splitting_statement := by
  refine ⟨?_, ?_⟩
  · intro A _ _ α _ F H hF hH
    exact ⟨fun ι => Pars.memLp_hat hF ι, Pars.hasSum_integral_inner_hat hF hH,
      Pars.summable_integral_norm_mul_hat hF hH, Pars.ae_hasSum_inner hF hH⟩
  intro G C N U P Mo st _ hg hXi
  have h0 : 0 ≤ C.K.r₁ := st.box.r_nonneg
  have hM := st.model
  have hU : U.pair.Sq C.K.set := ⟨st.field.s2, st.field.v2⟩
  have hR : ∀ w : WVec N, (Rf N U w).Sq C.K.set := fun w => Split.sq_sub hU (Split.sq_Xf N w)
  have cS := Pot.matOk_cS st.meas st.bdd
  have cG := Pot.matOk_cG st.meas st.bdd
  have mS := Pot.matOk_Sm hM
  have mG := Pot.matOk_Gm hM
  have dSok : Pot.MatOk (muT C.K.set) (dS P Mo) := cS.sub mS
  have dGok : Pot.MatOk (muT C.K.set) (dG P Mo) := cG.sub mG
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hint := Pars.intSum_ownDens st.weights st.field.v2 st.field.s2 st.field.sr2 st.field.st2
      st.field.sz2
    exact ⟨⟨hint.1, hint.2, Split.pint cS cG hU hU⟩, Pars.holdFinite_cell G C U st.field.s2 hg hXi⟩
  · intro hS w
    have hX := Split.sq_Xf N w
    have hRw := hR w
    refine ⟨⟨Split.pint mS mG hX hX, Split.pint mS mG hX hRw, Split.pint dSok dGok hX hX,
      Split.pint dSok dGok hX hRw, Split.pint cS cG hRw hRw⟩, ?_⟩
    have i1 : Integrable (fun p => (potDens (P.cS p) (P.cG p) ((Xf N w).s p) ((Xf N w).v p)
        ((Xf N w).s p) ((Xf N w).v p)).re) (muT C.K.set) := (Split.pint cS cG hX hX).re
    have i2 : Integrable (fun p => (potDens (P.cS p) (P.cG p) ((Xf N w).s p) ((Xf N w).v p)
        ((Rf N U w).s p) ((Rf N U w).v p)).re) (muT C.K.set) := (Split.pint cS cG hX hRw).re
    have i3 : Integrable (fun p => (potDens (P.cS p) (P.cG p) ((Rf N U w).s p) ((Rf N U w).v p)
        ((Rf N U w).s p) ((Rf N U w).v p)).re) (muT C.K.set) := (Split.pint cS cG hRw hRw).re
    have main : Ptr P C.K.set U.pair U.pair
        = Ptr P C.K.set (Xf N w) (Xf N w) + 2 * Ptr P C.K.set (Xf N w) (Rf N U w)
          + Ptr P C.K.set (Rf N U w) (Rf N U w) := by
      unfold Ptr Pform
      have j2 := i2.const_mul 2
      have j12 := i1.add j2
      rw [← integral_const_mul]
      refine Eq.trans ?_ ((integral_add j12 i3).trans
        (congrArg (fun t => t + _) (integral_add i1 j2)))
      refine integral_congr_ae ?_
      filter_upwards [hS] with p hp
      have es : U.pair.s p = (Xf N w).s p + (Rf N U w).s p := by
        show U.s p = (Xf N w).s p + (U.s p - (Xf N w).s p)
        abel
      have ev : U.pair.v p = (Xf N w).v p + (Rf N U w).v p := by
        show U.v p = (Xf N w).v p + (U.v p - (Xf N w).v p)
        abel
      have hsw := Pot.potDens_swap (S := P.cS p) (G := P.cG p) (Pot.isSymm_ofRealMat hp)
        (Pot.realM_ofRealMat _) (Pot.realM_ofRealMat _) ((Xf N w).s p) ((Xf N w).v p)
        ((Rf N U w).s p) ((Rf N U w).v p)
      have hsw' := congrArg Complex.re hsw
      rw [Complex.conj_re] at hsw'
      simp only [Pi.add_apply]
      rw [es, ev, Pot.potDens_add_left, Pot.potDens_add_right, Pot.potDens_add_right]
      simp only [Complex.add_re]
      rw [hsw']
      ring
    have split : ∀ F H : Pair (Pos × Ang), F.Sq C.K.set → H.Sq C.K.set →
        Ptr P C.K.set F H = Pm Mo C.K.set F H + Pd P Mo C.K.set F H := by
      intro F H hF hH
      have j1 : Integrable (fun p => (potDens (Mo.Sm p) (Mo.Gm p) (F.s p) (F.v p) (H.s p) (H.v p)).re)
          (muT C.K.set) := (Split.pint mS mG hF hH).re
      have j2 : Integrable (fun p => (potDens (dS P Mo p) (dG P Mo p) (F.s p) (F.v p) (H.s p)
          (H.v p)).re) (muT C.K.set) := (Split.pint dSok dGok hF hH).re
      unfold Ptr Pm Pd Pform
      rw [← integral_add j1 j2]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      have a1 : P.cS p = Mo.Sm p + dS P Mo p := (add_sub_cancel _ _).symm
      have a2 : P.cG p = Mo.Gm p + dG P Mo p := (add_sub_cancel _ _).symm
      simp only
      rw [a1, a2, Pot.potDens_add_SG, Complex.add_re]
    rw [main, split _ _ hX hX, split _ _ hX hRw]
    ring
  · intro w B hB
    exact ⟨Split.pint mS mG (Split.sq_Xf N w) hB, Split.pm_Xf h0 hM w B hB⟩
  · intro s₁ s₂ F H hF hH
    exact Split.pm_trigPair hM s₁ s₂ F H hF hH
  · intro t hrep
    have hQ : 1 ≤ N.Q := Proj.one_le_Q st.box
    have hX := Split.sq_Xf N (wof N t)
    have hRw := hR (wof N t)
    have hsubs := Split.ae_hat_sub (A := C.K.set) st.field.s2 hX.1
    have hsubv := Split.ae_hat_sub (A := C.K.set) st.field.v2 hX.2
    -- the labels of `𝓡`
    have hRs : ∀ᵐ x ∂C.K.mu, ∀ ι : Label,
        hat (Rf N U (wof N t)).s ι x
          = hat U.s ι x - (if ι ∈ res G C then (Xp N (wof N t) ι).s x else 0) ∧
        hat (Rf N U (wof N t)).v ι x
          = hat U.v ι x - (if ι ∈ res G C then (Xp N (wof N t) ι).v x else 0) := by
      filter_upwards [hsubs, hsubv] with x h1 h2 ι
      have a1 : hat (Xf N (wof N t)).s ι x = if ι ∈ res G C then (Xp N (wof N t) ι).s x else 0 :=
        Pars.hat_trig _ _ _ _
      have a2 : hat (Xf N (wof N t)).v ι x = if ι ∈ res G C then (Xp N (wof N t) ι).v x else 0 :=
        Pars.hat_trig _ _ _ _
      exact ⟨(h1 ι).trans (by rw [a1]), (h2 ι).trans (by rw [a2])⟩
    have hin : ∀ j ∈ res G C, ∀ᵐ x ∂C.K.mu,
        hat (Rf N U (wof N t)).s j x = (Yp N (yof N t) j).s x + (perpPair N U j).s x ∧
        hat (Rf N U (wof N t)).v j x = (Yp N (yof N t) j).v x + (perpPair N U j).v x := by
      intro j hj
      filter_upwards [hRs] with x hx
      obtain ⟨a1, a2⟩ := hx j
      rw [a1, a2, if_pos hj, if_pos hj, Proj.hat_s_eq hrep hj, Proj.hat_v_eq hQ hrep hj,
        Proj.Tp_s_eq, Proj.Tp_v_eq]
      constructor <;> abel
    have hout : ∀ ι ∉ res G C, ∀ᵐ x ∂C.K.mu,
        hat (Rf N U (wof N t)).s ι x = hat U.s ι x ∧ hat (Rf N U (wof N t)).v ι x = hat U.v ι x := by
      intro ι hι
      filter_upwards [hRs] with x hx
      obtain ⟨a1, a2⟩ := hx ι
      rw [a1, a2, if_neg hι, if_neg hι, sub_zero, sub_zero]
      exact ⟨rfl, rfl⟩
    refine ⟨hin, hout, ?_⟩
    have hY := Split.sq_Yf N (yof N t)
    rw [Split.pm_Xf h0 hM (wof N t) _ hRw, Split.pm_Xf h0 hM (wof N t) _ hY]
    unfold PT PB PO
    rw [← mul_add, ← mul_add, ← mul_add, ← Complex.add_re, ← Complex.add_re, ← Complex.add_re]
    refine congrArg (fun z : ℂ => 2 * z.re) ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hac : C.K.nu ≪ C.K.mu := Measure.absolutelyContinuous_of_le_smul (Proj.nu_le_smul_mu h0)
    -- the labels of `Y`
    have yin : ∀ b ∈ res G C, lab (Yf N (yof N t)) b = Yp N (yof N t) b := by
      intro b hb
      have a1 : (lab (Yf N (yof N t)) b).s = (Yp N (yof N t) b).s :=
        funext fun x => (Pars.hat_trig _ _ _ _).trans (if_pos hb)
      have a2 : (lab (Yf N (yof N t)) b).v = (Yp N (yof N t) b).v :=
        funext fun x => (Pars.hat_trig _ _ _ _).trans (if_pos hb)
      exact congrArg₂ Pair.mk a1 a2
    have yout : ∀ b ∉ res G C, lab (Yf N (yof N t)) b = ⟨fun _ => 0, fun _ => 0⟩ := by
      intro b hb
      have a1 : (lab (Yf N (yof N t)) b).s = fun _ => 0 :=
        funext fun x => (Pars.hat_trig _ _ _ _).trans (if_neg hb)
      have a2 : (lab (Yf N (yof N t)) b).v = fun _ => 0 :=
        funext fun x => (Pars.hat_trig _ _ _ _).trans (if_neg hb)
      exact congrArg₂ Pair.mk a1 a2
    by_cases hb : j + a ∈ res G C
    · have hnb : j + a ∉ band G C Mo := fun h => (Finset.mem_filter.1 h).2.1 hb
      have hno : ¬(j + a ∉ res G C ∧ j + a ∉ band G C Mo) := fun h => h.1 hb
      rw [if_pos hb, if_neg hnb, if_neg hno, add_zero, add_zero, yin _ hb]
      have hs : MemLp (hat U.s (j + a)) 2 C.K.nu :=
        Proj.memLp_nu_of_mu h0 (Pars.memLp_hat st.field.s2 _)
      have hv : MemLp (hat U.v (j + a)) 2 C.K.nu :=
        Proj.memLp_nu_of_mu h0 (Pars.memLp_hat st.field.v2 _)
      have hsum := Split.pterm_add (Mo := Mo) (B := Yp N (yof N t) (j + a))
        (B' := perpPair N U (j + a)) h0 hM (Proj.memLp_sT C.K _ _) (Proj.memLp_vT C.K _ _)
        (Proj.memLp_perpPair_s hs) (Proj.memLp_perpPair_v hv) a (wof N t) j
      rw [← hsum]
      exact Split.pterm_congr (hac.ae_le ((hin _ hb).mono fun x hx => hx.1))
        (hac.ae_le ((hin _ hb).mono fun x hx => hx.2)) _ _
    · have key : pterm C Mo (lab (Rf N U (wof N t)) (j + a)) a (Xp N (wof N t) j)
          = pterm C Mo (lab U.pair (j + a)) a (Xp N (wof N t) j) :=
        Split.pterm_congr (hac.ae_le ((hout _ hb).mono fun x hx => hx.1))
          (hac.ae_le ((hout _ hb).mono fun x hx => hx.2)) _ _
      rw [key, yout _ hb, Split.pterm_zero, zero_add, if_neg hb, zero_add]
      by_cases hbb : j + a ∈ band G C Mo
      · rw [if_pos hbb, if_neg (fun h => h.2 hbb), add_zero]
      · rw [if_neg hbb, if_pos ⟨hb, hbb⟩, zero_add]

end

end Common.CellForm

#print axioms Common.CellForm.splitting
