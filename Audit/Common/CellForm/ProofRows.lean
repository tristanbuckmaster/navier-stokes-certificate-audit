import Audit.Common.CellForm.ProofRowsBase

/-!
# Step 3: `rows`
-/

namespace Common.CellForm

open MeasureTheory Set Matrix Finset UnitAddTorus
open scoped ComplexConjugate InnerProductSpace ENNReal ComplexOrder

noncomputable section

namespace Rows3

section Cell

variable {G : Globals} {C : CellSpec} {N : Num G C} {Mo : Model} {U : Fld} {P : Profile}

/-! ## `u_i* R_{is} T` -/

lemma ipK_sum_smul_left (K : Rect) {n : ℕ} (c : Fin n → ℂ) (f : Fin n → Pos → Vec) {H : Pos → Vec}
    (hf : ∀ k, MemLp (f k) 2 K.nu) (hH : MemLp H 2 K.nu) :
    ipK K (fun x => ∑ k, c k • f k x) H = ∑ k, conj (c k) * ipK K (f k) H := by
  have hint : ∀ k, Integrable (fun x => conj (c k) * ⟪f k x, H x⟫_ℂ) K.nu := fun k =>
    (Pars.integrable_inner' (hf k) hH).const_mul _
  unfold ipK
  have e : ∀ x, ⟪∑ k, c k • f k x, H x⟫_ℂ = ∑ k, conj (c k) * ⟪f k x, H x⟫_ℂ := fun x => by
    rw [sum_inner]
    exact Finset.sum_congr rfl fun k _ => inner_smul_left _ _ _
  rw [integral_congr_ae (ae_of_all _ e), integral_finsetSum _ fun k _ => hint k]
  exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _

lemma dot_Rvec (ht : Tests G C) (h0 : 0 ≤ C.K.r₁) (hM : Mo.Good C.K.set) {i : Label} (hi : i ∈ res G C)
    (s : Label) (u : UVec C) (F : Pair Pos) (hs : MemLp (fun x => curl (F.s x)) 2 C.K.nu)
    (hv : MemLp F.v 2 C.K.nu) :
    ipK C.K (Wu C Mo i s u) (fun x => curl (F.s x)) + ipK C.K (Ou C Mo i s u) F.v
      = star (u i) ⬝ᵥ Rvec C Mo i s F := by
  have hvc : Continuous (vconj : Vec → Vec) :=
    (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun k => Complex.continuous_conj.comp (PiLp.continuous_apply 2 _ k))
  set f : Fin (C.nt i) → Pos → Vec := fun c x =>
    C.K.rhat x.1 • vcross (vconj (Mo.W (i - s) x)) (C.ψ i c x) with hf
  set g : Fin (C.nt i) → Pos → Vec := fun c x =>
    C.K.rhat x.1 • vcross (C.ψ i c x) (vconj (Mo.O (i - s) x)) with hg
  have mf : ∀ c, MemLp (f c) 2 C.K.nu := fun c =>
    Proj.memLp_rhat_smul h0 (Proj.memLp_nu_of_continuousOn
      (contOn_vcross (hvc.comp_continuousOn (hM.cont _).2.2.1) (ht.cont i hi c)) 2)
  have mg : ∀ c, MemLp (g c) 2 C.K.nu := fun c =>
    Proj.memLp_rhat_smul h0 (Proj.memLp_nu_of_continuousOn
      (contOn_vcross (ht.cont i hi c) (hvc.comp_continuousOn (hM.cont _).2.2.2)) 2)
  have eW : Wu C Mo i s u = fun x => ∑ c, u i c • f c x := by
    funext x
    unfold Wu phi
    rw [vcross_sum_right, Finset.smul_sum]
    exact Finset.sum_congr rfl fun c _ => smul_comm _ _ _
  have eO : Ou C Mo i s u = fun x => ∑ c, u i c • g c x := by
    funext x
    unfold Ou phi
    rw [vcross_sum_left, Finset.smul_sum]
    exact Finset.sum_congr rfl fun c _ => smul_comm _ _ _
  rw [eW, eO, ipK_sum_smul_left C.K (u i) f mf hs, ipK_sum_smul_left C.K (u i) g mg hv,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← mul_add]
  rfl

/-! ## The model part of the transport -/

lemma inner_W (a φ w : Vec) : ⟪φ, vcross w a⟫_ℂ = ⟪vcross (vconj a) φ, w⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_three, vcross, vconj, cross_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_sub, map_mul, Complex.conj_conj]
  ring

lemma inner_O (a φ w : Vec) : ⟪φ, vcross a w⟫_ℂ = ⟪vcross φ (vconj a), w⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_three, vcross, vconj, cross_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_sub, map_mul, Complex.conj_conj]
  ring

/-- `∫ φ̄_i·(the model part)_i` is the sum over the harmonics of the pairings of the rows. -/
lemma model_part (ht : Tests G C) (h0 : 0 ≤ C.K.r₁) (hM : Mo.Good C.K.set)
    (hF : Fld.Good G.m C.K.set U) {i : Label} (hi : i ∈ res G C) (u : UVec C) :
    ∫ x, ⟪phi C i u x, hat (fun p => vcross (curl (U.s p)) (Mo.Wm p) + vcross (Mo.Om p) (U.v p)) i x⟫_ℂ
        ∂C.K.mu
      = ∑ a ∈ Mo.harm, (ipK C.K (Wu C Mo i (i - a) u) (fun x => curl (hat U.s (i - a) x))
          + ipK C.K (Ou C Mo i (i - a) u) (hat U.v (i - a))) := by
  obtain ⟨mW, mO, B, hB⟩ := model_WO hM
  have hT := memLp_tr (U := U) hF.s2 hF.v2 mW mO hB
  have hphi := memLp_phi ht hi u
  set g1 : Label → Pos → Vec := fun a x => vcross (vconj (Mo.W a x)) (phi C i u x) with hg1
  set g2 : Label → Pos → Vec := fun a x => vcross (phi C i u x) (vconj (Mo.O a x)) with hg2
  have hvc : Continuous (vconj : Vec → Vec) :=
    (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun k => Complex.continuous_conj.comp (PiLp.continuous_apply 2 _ k))
  have m1 : ∀ a, MemLp (g1 a) 2 (muA C.K.set) := fun a =>
    Proj.memLp_mu_of_continuousOn
      (contOn_vcross (hvc.comp_continuousOn (hM.cont a).2.2.1) (continuousOn_phi ht hi u)) 2
  have m2 : ∀ a, MemLp (g2 a) 2 (muA C.K.set) := fun a =>
    Proj.memLp_mu_of_continuousOn
      (contOn_vcross (continuousOn_phi ht hi u) (hvc.comp_continuousOn (hM.cont a).2.2.2)) 2
  have hom : MemLp (fun p => curl (U.s p)) 2 (muT C.K.set) := memLp_curl hF.s2
  -- one harmonic
  have one : ∀ a : Label,
      Integrable (fun p : Pos × Ang => ⟪wave (i - a) p.2 • g1 a p.1, curl (U.s p)⟫_ℂ
        + ⟪wave (i - a) p.2 • g2 a p.1, U.v p⟫_ℂ) (muT C.K.set) ∧
      ∫ p, (⟪wave (i - a) p.2 • g1 a p.1, curl (U.s p)⟫_ℂ + ⟪wave (i - a) p.2 • g2 a p.1, U.v p⟫_ℂ)
          ∂muT C.K.set
        = ipK C.K (Wu C Mo i (i - a) u) (fun x => curl (hat U.s (i - a) x))
          + ipK C.K (Ou C Mo i (i - a) u) (hat U.v (i - a)) := by
    intro a
    have e : ∀ g : Pos → Vec, trig {i - a} (fun _ => g) = fun p : Pos × Ang => wave (i - a) p.2 • g p.1 := by
      intro g
      funext p
      simp [trig]
    have k : ∀ (g : Pos → Vec) (H : Pos × Ang → Vec), MemLp g 2 (muA C.K.set) → MemLp H 2 (muT C.K.set) →
        Integrable (fun p : Pos × Ang => ⟪wave (i - a) p.2 • g p.1, H p⟫_ℂ) (muT C.K.set) ∧
        ∫ p, ⟪wave (i - a) p.2 • g p.1, H p⟫_ℂ ∂muT C.K.set
          = ∫ x, ⟪g x, hat H (i - a) x⟫_ℂ ∂muA C.K.set := by
      intro g H hg hH
      have hm : MemLp (fun p : Pos × Ang => wave (i - a) p.2 • g p.1) 2 (muT C.K.set) := by
        rw [← e g]
        exact Pars.memLp_trig {i - a} (fun _ => g) fun _ _ => hg
      refine ⟨Pars.integrable_inner' hm hH, ?_⟩
      have key := Pars.integral_inner_trig (A := C.K.set) {i - a} (fun _ => g) (H := H)
        (fun _ _ => hg) hH
      rwa [e g, Finset.sum_singleton] at key
    have k1 := k _ _ (m1 a) hom
    have k2 := k _ _ (m2 a) hF.v2
    refine ⟨k1.1.add k2.1, ?_⟩
    rw [integral_add k1.1 k2.1, k1.2, k2.2]
    have hc : ∫ x, ⟪g1 a x, hat (fun p => curl (U.s p)) (i - a) x⟫_ℂ ∂muA C.K.set
        = ∫ x, ⟪g1 a x, curl (hat U.s (i - a) x)⟫_ℂ ∂muA C.K.set := by
      refine integral_congr_ae ?_
      filter_upwards [Pars.ae_hat_lin curl hF.s2] with x hx
      rw [hx (i - a)]
    have ea : i - (i - a) = a := sub_sub_cancel i a
    have r1 : ∫ x, ⟪g1 a x, curl (hat U.s (i - a) x)⟫_ℂ ∂muA C.K.set
        = ipK C.K (Wu C Mo i (i - a) u) (fun x => curl (hat U.s (i - a) x)) := by
      have h := Proj.integral_inner_mu (K := C.K) h0 (g1 a) (fun x => curl (hat U.s (i - a) x))
      have h' := Proj.ipK_rsmul C.K (fun x => C.K.rhat x.1) (g1 a) (fun x => curl (hat U.s (i - a) x))
      have eW : Wu C Mo i (i - a) u = fun x => C.K.rhat x.1 • g1 a x := by
        funext x
        simp only [Wu, hg1, ea]
      rw [eW, h']
      exact h
    have r2 : ∫ x, ⟪g2 a x, hat U.v (i - a) x⟫_ℂ ∂muA C.K.set
        = ipK C.K (Ou C Mo i (i - a) u) (hat U.v (i - a)) := by
      have h := Proj.integral_inner_mu (K := C.K) h0 (g2 a) (hat U.v (i - a))
      have h' := Proj.ipK_rsmul C.K (fun x => C.K.rhat x.1) (g2 a) (hat U.v (i - a))
      have eO : Ou C Mo i (i - a) u = fun x => C.K.rhat x.1 • g2 a x := by
        funext x
        simp only [Ou, hg2, ea]
      rw [eO, h']
      exact h
    rw [hc, r1, r2]
  have e0 : trig {i} (fun _ => phi C i u) = fun p : Pos × Ang => wave i p.2 • phi C i u p.1 := by
    funext p
    simp [trig]
  have key := Pars.integral_inner_trig (A := C.K.set) {i} (fun _ => phi C i u)
    (H := fun p => vcross (curl (U.s p)) (Mo.Wm p) + vcross (Mo.Om p) (U.v p)) (fun _ _ => hphi) hT
  rw [e0, Finset.sum_singleton] at key
  have pt : ∀ p : Pos × Ang,
      ⟪wave i p.2 • phi C i u p.1, vcross (curl (U.s p)) (Mo.Wm p) + vcross (Mo.Om p) (U.v p)⟫_ℂ
      = ∑ a ∈ Mo.harm, (⟪wave (i - a) p.2 • g1 a p.1, curl (U.s p)⟫_ℂ
          + ⟪wave (i - a) p.2 • g2 a p.1, U.v p⟫_ℂ) := by
    intro p
    have eW : vcross (curl (U.s p)) (Mo.Wm p)
        = ∑ a ∈ Mo.harm, wave a p.2 • vcross (curl (U.s p)) (Mo.W a p.1) :=
      vcross_sum_right _ _ _ _
    have eO : vcross (Mo.Om p) (U.v p) = ∑ a ∈ Mo.harm, wave a p.2 • vcross (Mo.O a p.1) (U.v p) :=
      vcross_sum_left _ _ _ _
    rw [eW, eO, ← Finset.sum_add_distrib, inner_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have w : conj (wave i p.2) * wave a p.2 = conj (wave (i - a) p.2) := by
      rw [Pot.conj_wave, Pot.conj_wave, ← Split.wave_add]
      congr 1
      abel
    simp only [inner_add_right, inner_smul_right, inner_smul_left, hg1, hg2]
    rw [← inner_W, ← inner_O, ← w]
    ring
  show ∫ x, ⟪phi C i u x, hat (fun p => vcross (curl (U.s p)) (Mo.Wm p) + vcross (Mo.Om p) (U.v p)) i x⟫_ℂ
    ∂muA C.K.set = _
  rw [← key, integral_congr_ae (ae_of_all _ pt), integral_finsetSum _ fun a _ => (one a).1]
  exact Finset.sum_congr rfl fun a _ => (one a).2

lemma memLp_smul_fun {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {f : α → Vec} (c : ℂ) (h : MemLp f 2 μ) :
    MemLp (fun x => c • f x) 2 μ :=
  h.const_smul c

/-- The real part of an integral of four kinds of terms. -/
lemma re_int_four {α m : Type*} {mα : MeasurableSpace α} [Fintype m] {μ : Measure α} {f f1 f2 f3 : α → ℂ}
    (k : m → ℝ) {g : m → α → ℂ} (i1 : Integrable f1 μ) (i2 : Integrable f2 μ) (i3 : Integrable f3 μ)
    (i4 : ∀ c, Integrable (g c) μ) (e : ∀ x, f x = f1 x + f2 x + f3 x + ∑ c, (k c : ℂ) * g c x) :
    (∫ x, f x ∂μ).re = (∫ x, f1 x ∂μ).re + (∫ x, f2 x ∂μ).re + (∫ x, f3 x ∂μ).re
      + ∑ c, k c * (∫ x, g c x ∂μ).re := by
  have j4 : ∀ c, Integrable (fun x => (k c : ℂ) * g c x) μ := fun c => (i4 c).const_mul _
  have j4s : Integrable (fun x => ∑ c, (k c : ℂ) * g c x) μ := integrable_finsetSum _ fun c _ => j4 c
  have j12 : Integrable (fun x => f1 x + f2 x) μ := i1.add i2
  have j123 : Integrable (fun x => f1 x + f2 x + f3 x) μ := j12.add i3
  have h : ∫ x, f x ∂μ = (∫ x, f1 x ∂μ) + (∫ x, f2 x ∂μ) + (∫ x, f3 x ∂μ)
      + ∑ c, (k c : ℂ) * ∫ x, g c x ∂μ := by
    rw [integral_congr_ae (ae_of_all _ e), integral_add j123 j4s, integral_add j12 i3, integral_add i1 i2,
      integral_finsetSum _ fun c _ => j4 c]
    simp only [integral_const_mul]
  rw [h]
  simp only [Complex.add_re, Complex.re_sum, Complex.re_ofReal_mul]

/-- The density of the row, paired with `a`, cut into four kinds of terms. -/
lemma inner_rowDens (a : Vec) (i : Label) (x : Pos) :
    ⟪a, rowDens G C U P i x⟫_ℂ
      = ⟪a, linPart U (C.gradp i) (modelFreq N i) i x⟫_ℂ
        + ⟪a, (Complex.I * ((trueFreq G i - modelFreq N i : ℝ) : ℂ)) • hat U.v i x⟫_ℂ
        + ⟪a, hat (transport U P) i x⟫_ℂ
        + ∑ c, (G.κ c : ℂ) * ⟪a, hat (G.b c) i x⟫_ℂ := by
  have el : linPart U (C.gradp i) (trueFreq G i) i x
      = linPart U (C.gradp i) (modelFreq N i) i x
        + (Complex.I * ((trueFreq G i - modelFreq N i : ℝ) : ℂ)) • hat U.v i x := by
    unfold linPart
    push_cast
    module
  have es : ⟪a, ∑ c, (G.κ c : ℂ) • hat (G.b c) i x⟫_ℂ = ∑ c, (G.κ c : ℂ) * ⟪a, hat (G.b c) i x⟫_ℂ := by
    rw [inner_sum]
    exact Finset.sum_congr rfl fun c _ => inner_smul_right _ _ _
  unfold rowDens
  rw [el, inner_add_right, inner_add_right, inner_add_right, es]

/-- The own part of `u_i* f_i` is the model row. -/
lemma model_row (ht : Tests G C) {i : Label} (hi : i ∈ res G C) (u : UVec C)
    (m1 : MemLp (linPart U (C.gradp i) (modelFreq N i) i) 2 C.K.mu)
    {t : (j : Label) → Unk N j} (hrow : RepRow N U t) :
    ∫ x, ⟪phi C i u x, linPart U (C.gradp i) (modelFreq N i) i x⟫_ℂ ∂C.K.mu
      = star (u i) ⬝ᵥ rowMat N i *ᵥ toTilde N i (unk N i (yof N t i) (wof N t i)) := by
  rw [toTilde_unk_of, ← dot_int ht hi u m1]
  exact congrArg _ (funext fun c => hrow i hi c)

/-- `u_i* f_i`, cut into the own part, the frequency, the transport and `b`. -/
lemma split_row (ht : Tests G C) (hF : Fld.Good G.m C.K.set U) {i : Label} (hgp : MemLp (C.gradp i) 2 C.K.mu)
    (hb : ∀ c, MemLp (G.b c) 2 (muT C.K.set)) (hT : MemLp (transport U P) 2 (muT C.K.set))
    {t : (j : Label) → Unk N j} (hrow : RepRow N U t) (hi : i ∈ res G C) (u : UVec C)
    (hrd : MemLp (rowDens G C U P i) 2 C.K.mu) :
    (star (u i) ⬝ᵥ rowVec G C U P i).re
      = (star (u i) ⬝ᵥ rowMat N i *ᵥ toTilde N i (unk N i (yof N t i) (wof N t i))).re
        + (∫ x, ⟪phi C i u x, (Complex.I * ((trueFreq G i - modelFreq N i : ℝ) : ℂ)) • hat U.v i x⟫_ℂ
            ∂C.K.mu).re
        + (∫ x, ⟪phi C i u x, hat (transport U P) i x⟫_ℂ ∂C.K.mu).re
        + ∑ c, G.κ c * (∫ x, ⟪phi C i u x, hat (G.b c) i x⟫_ℂ ∂C.K.mu).re := by
  have hphi : MemLp (phi C i u) 2 C.K.mu := memLp_phi ht hi u
  have m1 : MemLp (linPart U (C.gradp i) (modelFreq N i) i) 2 C.K.mu :=
    memLp_linPart hF hgp (modelFreq N i) i
  have m2 : MemLp (fun x => (Complex.I * ((trueFreq G i - modelFreq N i : ℝ) : ℂ)) • hat U.v i x) 2
      C.K.mu := memLp_smul_fun _ (Pars.memLp_hat hF.v2 i)
  have m3 : MemLp (hat (transport U P) i) 2 C.K.mu := Pars.memLp_hat hT i
  have m4 : ∀ c, MemLp (hat (G.b c) i) 2 C.K.mu := fun c => Pars.memLp_hat (hb c) i
  have hdot : star (u i) ⬝ᵥ rowVec G C U P i = ∫ x, ⟪phi C i u x, rowDens G C U P i x⟫_ℂ ∂C.K.mu := by
    unfold rowVec
    exact dot_int ht hi u hrd
  rw [hdot, ← model_row ht hi u m1 hrow]
  exact re_int_four G.κ (Pars.integrable_inner' hphi m1) (Pars.integrable_inner' hphi m2)
    (Pars.integrable_inner' hphi m3) (fun c => Pars.integrable_inner' hphi (m4 c))
    (fun x => inner_rowDens (phi C i u x) i x)

/-- The transport part of all rows is `FR` on resolved, band and off labels, and `ER`. -/
lemma transport_sum (ht : Tests G C) (st : Standing N U P Mo) (hT : MemLp (transport U P) 2 (muT C.K.set))
    (u : UVec C) :
    2 * ∑ i ∈ res G C, (∫ x, ⟪phi C i u x, hat (transport U P) i x⟫_ℂ ∂C.K.mu).re
      = FRres G C Mo U u + FRband G C Mo U u + FRoff G C Mo U u + ER G C P Mo U u := by
  have h0 : 0 ≤ C.K.r₁ := st.box.r_nonneg
  have hM := st.model
  have hF := st.field
  obtain ⟨tW, tO, Bt, hBt⟩ := true_WO st.meas st.bdd
  obtain ⟨mW, mO, Bm, hBm⟩ := model_WO hM
  have hTm : MemLp (fun p => vcross (curl (U.s p)) (Mo.Wm p) + vcross (Mo.Om p) (U.v p)) 2
      (muT C.K.set) := memLp_tr hF.s2 hF.v2 mW mO hBm
  have hTd : MemLp (fun p => vcross (curl (U.s p)) (dW P Mo p) + vcross (dO P Mo p) (U.v p)) 2
      (muT C.K.set) := by
    refine memLp_tr (B := Bt + Bm) hF.s2 hF.v2 (tW.sub mW) (tO.sub mO) ?_
    filter_upwards [hBt, hBm] with p h1 h2
    exact ⟨(norm_sub_le _ _).trans (add_le_add h1.1 h2.1),
      (norm_sub_le _ _).trans (add_le_add h1.2 h2.2)⟩
  have hphi : ∀ i ∈ res G C, MemLp (phi C i u) 2 (muA C.K.set) := fun i hi =>
    memLp_phi ht hi u
  have k0 := Pars.integral_inner_trig (A := C.K.set) (res G C) (fun i => phi C i u)
    (H := transport U P) hphi hT
  have k1 := Pars.integral_inner_trig (A := C.K.set) (res G C) (fun i => phi C i u)
    (H := fun p => vcross (curl (U.s p)) (Mo.Wm p) + vcross (Mo.Om p) (U.v p)) hphi hTm
  have k2 := Pars.integral_inner_trig (A := C.K.set) (res G C) (fun i => phi C i u)
    (H := fun p => vcross (curl (U.s p)) (dW P Mo p) + vcross (dO P Mo p) (U.v p)) hphi hTd
  have mt := Pars.memLp_trig (A := C.K.set) (res G C) (fun i => phi C i u) hphi
  have e : ∀ p, ⟪trig (res G C) (fun i => phi C i u) p, transport U P p⟫_ℂ
      = ⟪trig (res G C) (fun i => phi C i u) p,
            vcross (curl (U.s p)) (Mo.Wm p) + vcross (Mo.Om p) (U.v p)⟫_ℂ
        + ⟪trig (res G C) (fun i => phi C i u) p,
            vcross (curl (U.s p)) (dW P Mo p) + vcross (dO P Mo p) (U.v p)⟫_ℂ := by
    intro p
    rw [← inner_add_right]
    refine congrArg _ ?_
    unfold transport dW dO
    simp only [← vB_apply, map_sub, ContinuousLinearMap.sub_apply]
    abel
  have k3 : ∫ p, ⟪trig (res G C) (fun i => phi C i u) p, transport U P p⟫_ℂ ∂muT C.K.set
      = (∫ p, ⟪trig (res G C) (fun i => phi C i u) p,
            vcross (curl (U.s p)) (Mo.Wm p) + vcross (Mo.Om p) (U.v p)⟫_ℂ ∂muT C.K.set)
        + ∫ p, ⟪trig (res G C) (fun i => phi C i u) p,
            vcross (curl (U.s p)) (dW P Mo p) + vcross (dO P Mo p) (U.v p)⟫_ℂ ∂muT C.K.set := by
    rw [integral_congr_ae (ae_of_all _ e)]
    exact integral_add (Pars.integrable_inner' mt hTm) (Pars.integrable_inner' mt hTd)
  have hER : ER G C P Mo U u = 2 * (∫ p, ⟪trig (res G C) (fun i => phi C i u) p,
      vcross (curl (U.s p)) (dW P Mo p) + vcross (dO P Mo p) (U.v p)⟫_ℂ ∂muT C.K.set).re := rfl
  have hsum : ∑ i ∈ res G C, (∫ x, ⟪phi C i u x, hat (transport U P) i x⟫_ℂ ∂C.K.mu).re
      = (∑ i ∈ res G C, ∑ a ∈ Mo.harm,
          (ipK C.K (Wu C Mo i (i - a) u) (fun x => curl (hat U.s (i - a) x))
            + ipK C.K (Ou C Mo i (i - a) u) (hat U.v (i - a)))).re
        + (∫ p, ⟪trig (res G C) (fun i => phi C i u) p,
            vcross (curl (U.s p)) (dW P Mo p) + vcross (dO P Mo p) (U.v p)⟫_ℂ ∂muT C.K.set).re := by
    rw [← Complex.re_sum]
    refine Eq.trans ?_ (Complex.add_re _ _)
    refine congrArg Complex.re ?_
    refine k0.symm.trans (k3.trans (congrArg (fun z => z + _) (k1.trans ?_)))
    exact Finset.sum_congr rfl fun i hi => model_part ht h0 hM hF hi u
  have hFR : (∑ i ∈ res G C, ∑ a ∈ Mo.harm,
        (ipK C.K (Wu C Mo i (i - a) u) (fun x => curl (hat U.s (i - a) x))
          + ipK C.K (Ou C Mo i (i - a) u) (hat U.v (i - a)))).re * 2
      = FRres G C Mo U u + FRband G C Mo U u + FRoff G C Mo U u := by
    unfold FRres FRband FRoff FR
    rw [← mul_add, ← mul_add, ← Complex.add_re, ← Complex.add_re, mul_comm]
    refine congrArg (fun z : ℂ => 2 * z.re) ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hs : i - a ∈ res G C
    · have hnb : i - a ∉ band G C Mo := fun h => (Finset.mem_filter.1 h).2.1 hs
      rw [if_pos hs, if_neg hnb, if_neg (fun h => h.1 hs), add_zero, add_zero]
    · by_cases hbb : i - a ∈ band G C Mo
      · rw [if_neg hs, if_pos hbb, if_neg (fun h => h.2 hbb), zero_add, add_zero]
      · rw [if_neg hs, if_neg hbb, if_pos ⟨hs, hbb⟩, zero_add, zero_add]
  rw [hsum, hER, ← hFR]
  ring

end Cell

end Rows3

/-- **Step 3.** -/
theorem rows : rows_statement := by
  intro G C N U P Mo st ht htau hgp hb t hrep hrow
  have h0 : 0 ≤ C.K.r₁ := st.box.r_nonneg
  have hM := st.model
  have hF := st.field
  have hQ : 1 ≤ N.Q := Proj.one_le_Q st.box
  obtain ⟨tW, tO, Bt, hBt⟩ := Rows3.true_WO st.meas st.bdd
  obtain ⟨mW, mO, Bm, hBm⟩ := Rows3.model_WO hM
  have hT : MemLp (transport U P) 2 (muT C.K.set) := Rows3.memLp_tr hF.s2 hF.v2 tW tO hBt
  have hbh : ∀ ι : Label, ∀ c, MemLp (hat (G.b c) ι) 2 C.K.mu := fun ι c => Pars.memLp_hat (hb c) ι
  have hbsum : ∀ ι : Label, MemLp (fun x => ∑ c, (G.κ c : ℂ) • hat (G.b c) ι x) 2 C.K.mu := fun ι =>
    memLp_finsetSum _ fun c _ => (hbh ι c).const_smul (G.κ c : ℂ)
  have hrd : ∀ ι ∈ res G C, MemLp (rowDens G C U P ι) 2 C.K.mu := fun ι hι =>
    ((Rows3.memLp_linPart hF (hgp ι hι) _ ι).add (Pars.memLp_hat hT ι)).add (hbsum ι)
  refine ⟨fun ι hι c => Pars.integrable_inner' (Rows3.memLp_psi ht hι c) (hrd ι hι), fun u => ⟨?_, ?_⟩⟩
  swap
  · intro i hi s hs
    have es : hat U.s s = fun x => (Tp N (yof N t) (wof N t) s).s x + (perpPair N U s).s x :=
      funext fun x => Proj.hat_s_eq hrep hs x
    have ev : hat U.v s = fun x => (Tp N (yof N t) (wof N t) s).v x + (perpPair N U s).v x :=
      funext fun x => Proj.hat_v_eq hQ hrep hs x
    have mTs : MemLp (Tp N (yof N t) (wof N t) s).s 2 C.K.nu := Proj.memLp_sT C.K _ _
    have mTv : MemLp (Tp N (yof N t) (wof N t) s).v 2 C.K.nu := Proj.memLp_vT C.K _ _
    have mps : MemLp (perpPair N U s).s 2 C.K.nu :=
      Proj.memLp_perpPair_s (Proj.memLp_nu_of_mu h0 (Pars.memLp_hat hF.s2 s))
    have mpv : MemLp (perpPair N U s).v 2 C.K.nu :=
      Proj.memLp_perpPair_v (Proj.memLp_nu_of_mu h0 (Pars.memLp_hat hF.v2 s))
    have mW := Rows3.memLp_Wu ht h0 hM hi s u
    have mO := Rows3.memLp_Ou ht h0 hM hi s u
    have c1 : (fun x => curl (hat U.s s x))
        = fun x => curl ((Tp N (yof N t) (wof N t) s).s x) + curl ((perpPair N U s).s x) := by
      funext x
      rw [es, map_add]
    rw [c1, ev, Proj.ipK_add_right mW (Proj.memLp_curl mTs) (Proj.memLp_curl mps),
      Proj.ipK_add_right mO mTv mpv,
      ← Rows3.dot_Rvec ht h0 hM hi s u _ (Proj.memLp_curl mTs) mTv]
    ring
  -- the inequality
  have sq : ∀ i ∈ res G C,
      2 * (star (u i) ⬝ᵥ rowVec G C U P i).re - 1 / C.τ i * phiSq C i u
        ≤ C.τ i * qf (gram C i)⁻¹ (rowVec G C U P i) := fun i hi => by
    rw [← Rows3.gram_phiSq ht hi u]
    exact Rows3.square (ht.posDef i hi) (htau i hi) _ _
  have split : ∀ i ∈ res G C,
      (star (u i) ⬝ᵥ rowVec G C U P i).re
        = (star (u i) ⬝ᵥ rowMat N i *ᵥ toTilde N i (unk N i (yof N t i) (wof N t i))).re
          + (∫ x, ⟪phi C i u x, (Complex.I * ((trueFreq G i - modelFreq N i : ℝ) : ℂ)) • hat U.v i x⟫_ℂ
              ∂C.K.mu).re
          + (∫ x, ⟪phi C i u x, hat (transport U P) i x⟫_ℂ ∂C.K.mu).re
          + ∑ c, G.κ c * (∫ x, ⟪phi C i u x, hat (G.b c) i x⟫_ℂ ∂C.K.mu).re := fun i hi =>
    Rows3.split_row ht hF (hgp i hi) hb hT hrow hi u (hrd i hi)
  have trans := Rows3.transport_sum ht st hT u
  have total := Finset.sum_le_sum sq
  refine le_trans (le_of_eq ?_) total
  have eQR : QR N U u = 2 * ∑ i ∈ res G C,
      (∫ x, ⟪phi C i u x, (Complex.I * ((trueFreq G i - modelFreq N i : ℝ) : ℂ)) • hat U.v i x⟫_ℂ
        ∂C.K.mu).re := rfl
  have eBR : BR G C u = 2 * ∑ i ∈ res G C, ∑ c,
      G.κ c * (∫ x, ⟪phi C i u x, hat (G.b c) i x⟫_ℂ ∂C.K.mu).re := rfl
  have eL : ∑ i ∈ res G C, (2 * (star (u i) ⬝ᵥ rowVec G C U P i).re - 1 / C.τ i * phiSq C i u)
      = ∑ i ∈ res G C,
          (2 * (star (u i) ⬝ᵥ rowMat N i *ᵥ toTilde N i (unk N i (yof N t i) (wof N t i))).re
            - 1 / C.τ i * phiSq C i u)
        + 2 * (∑ i ∈ res G C,
            (∫ x, ⟪phi C i u x, (Complex.I * ((trueFreq G i - modelFreq N i : ℝ) : ℂ)) • hat U.v i x⟫_ℂ
              ∂C.K.mu).re)
        + 2 * (∑ i ∈ res G C, (∫ x, ⟪phi C i u x, hat (transport U P) i x⟫_ℂ ∂C.K.mu).re)
        + 2 * (∑ i ∈ res G C, ∑ c,
            G.κ c * (∫ x, ⟪phi C i u x, hat (G.b c) i x⟫_ℂ ∂C.K.mu).re) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [split i hi]
    ring
  rw [eL, eQR, eBR, trans]
  ring

end

end Common.CellForm

#print axioms Common.CellForm.rows
