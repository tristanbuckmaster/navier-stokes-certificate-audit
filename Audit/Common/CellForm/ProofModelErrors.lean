import Audit.Common.CellForm.ProofModelErrorsLong

/-!
# `Common.CellForm.model_errors`: step 11 of `Common/CellForm.md`
-/

namespace Common.CellForm.ModelErr

open MeasureTheory Set Matrix Finset UnitAddTorus
open scoped ComplexConjugate InnerProductSpace ENNReal

noncomputable section

/-- A cell of positive width and height has positive mass. -/
lemma muT_ne_zero {K : Rect} (h0 : 0 ≤ K.r₁) (hr : K.r₁ < K.r₂) (hz : K.z₁ < K.z₂) : muT K.set ≠ 0 := by
  intro h
  have h1 : muA K.set = 0 := by
    have e : muT K.set univ = muA K.set univ * angVol univ := by
      unfold muT
      rw [← univ_prod_univ, Measure.prod_prod]
    have e2 : muA K.set univ = 0 := by
      rw [← mul_one (muA K.set univ), ← measure_univ (μ := angVol), ← e, h]
      rfl
    exact Measure.measure_univ_eq_zero.1 e2
  set S : Set Pos := Ioc K.r₁ K.r₂ ×ˢ Icc K.z₁ K.z₂ with hS
  have hSm : MeasurableSet S := measurableSet_Ioc.prod measurableSet_Icc
  have hsub : S ⊆ K.set := prod_mono Ioc_subset_Icc_self Subset.rfl
  have h2 : ∫⁻ x in S, ENNReal.ofReal x.1 = 0 := by
    have h3 : muA K.set S = 0 := by rw [h1]; rfl
    rwa [muA, withDensity_apply _ hSm, Measure.restrict_restrict_of_subset hsub] at h3
  rw [setLIntegral_eq_zero_iff hSm measurable_fst.ennreal_ofReal] at h2
  have h4 : volume S = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 (h2.mono fun x hx hxS => ?_)
    have h5 := ENNReal.ofReal_eq_zero.1 (hx hxS)
    exact absurd (lt_of_le_of_lt h0 hxS.1.1) (not_lt.2 h5)
  rw [hS, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Icc, mul_eq_zero,
    ENNReal.ofReal_eq_zero, ENNReal.ofReal_eq_zero] at h4
  rcases h4 with h4 | h4 <;> linarith

/-- **The long part of the potential**, `X` (finitely many labels) against `H`. -/
lemma long_form {A : Set Pos} [IsFiniteMeasure (muT A)] {DS DG : Pos × Ang → Mat}
    (hS : AEStronglyMeasurable DS (muT A)) (hG : AEStronglyMeasurable DG (muT A))
    (hSe : ∀ i k, MemLp (fun p => DS p i k) 2 (muT A)) (hGe : ∀ i k, MemLp (fun p => DG p i k) 2 (muT A))
    (n : ℕ) (supS : ∀ a : Label, |a.1| ≤ 2 * (n : ℤ) → ∀ᵐ x ∂muA A, ∀ i k, hat (fun p => DS p i k) a x = 0)
    (supG : ∀ a : Label, |a.1| ≤ 2 * (n : ℤ) → ∀ᵐ x ∂muA A, ∀ i k, hat (fun p => DG p i k) a x = 0)
    {eS eG : ℝ} (heS : 0 ≤ eS) (heG : 0 ≤ eG) (bS : ∀ᵐ p ∂muT A, opNorm (DS p) ≤ eS)
    (bG : ∀ᵐ p ∂muT A, opNorm (DG p) ≤ eG) (s0 : Finset Label) (a : Label → Pos → Fam) (b : Label → Pos → Vec)
    (ha : ∀ j ∈ s0, MemLp (a j) 2 (muA A)) (hb : ∀ j ∈ s0, MemLp (b j) 2 (muA A))
    {Hs : Pos × Ang → Fam} {Hv : Pos × Ang → Vec} (hHs : MemLp Hs 2 (muT A)) (hHv : MemLp Hv 2 (muT A))
    {β s t : ℝ} (hβ0 : 0 ≤ β) (hβ : eS ≠ 0 ∨ eG ≠ 0 → 0 < β) (hs : eG ≠ 0 → 0 < s) (ht : eG ≠ 0 → 0 < t)
    (fl : Label → ℝ) (hfl : ∀ ι, fl ι = if (n : ℤ) < |ι.1| then 1 + 1 / β else β) :
    -(eS / 2 * ((∑ j ∈ s0, fl j * ∫ x, ‖curl (a j x)‖ ^ 2 ∂muA A) + ∑' ι, fl ι * qω A Hs ι)
        + κ9 * eG / 2 * (s * (∑ j ∈ s0, fl j * ∫ x, ‖a j x‖ ^ 2 ∂muA A) + 1 / s * ∑' ι, fl ι * qq A Hv ι)
        + κ9 * eG / 2 * (1 / t * (∑ j ∈ s0, fl j * ∫ x, ‖b j x‖ ^ 2 ∂muA A) + t * ∑' ι, fl ι * qq A Hs ι))
      ≤ ∫ p, (potDens (DS p) (DG p) (trig s0 a p) (trig s0 b p) (Hs p) (Hv p)).re ∂muT A := by
  have hk : 0 ≤ 2 * κ9 * eG := by unfold κ9; positivity
  have nz : 2 * κ9 * eG ≠ 0 → eG ≠ 0 := fun h c => h (by rw [c, mul_zero])
  rw [(pot_rep hS hG heS heG bS bG (Pars.memLp_trig s0 a ha) (Pars.memLp_trig s0 b hb) hHs hHv).2]
  have T1 := long_term (A := A) (Matrix.toEuclideanLin (𝕜 := ℂ) (m := Fin 3) (n := Fin 3)).toLinearMap hS hSe n
    supS heS (bS.mono fun p hp v => L1_bound hp v) s0 (fun j x => curl (a j x))
    (fun j hj => Pars.memLp_lin curl (ha j hj)) (r := fun p => curl (Hs p)) (Pars.memLp_lin curl hHs)
    (s := 1) hβ0 (fun h => hβ (Or.inl h)) (fun _ => one_pos) fl hfl
  have T2 := long_term (A := A) Lpot hG hGe n supG hk (bG.mono fun p hp v => L2_bound hp v) s0 a ha
    (r := Hv) hHv (s := s) hβ0 (fun h => hβ (Or.inr (nz h))) (fun h => hs (nz h)) fl hfl
  have T3 := long_term (A := A) LpotTL hG hGe n supG hk (bG.mono fun p hp v => L3_bound hp v) s0 b hb
    (r := Hs) hHs (s := 1 / t) hβ0 (fun h => hβ (Or.inr (nz h))) (fun h => one_div_pos.2 (ht (nz h))) fl hfl
  simp only [LinearEquiv.coe_coe] at T1
  have e1 : (fun p => ⟪LinearMap.adjoint (Matrix.toEuclideanLin (DS p)) (curl (trig s0 a p)), curl (Hs p)⟫_ℂ)
      = fun p => ⟪LinearMap.adjoint (Matrix.toEuclideanLin (DS p)) (trig s0 (fun j x => curl (a j x)) p),
          curl (Hs p)⟫_ℂ := funext fun p => by rw [Pars.lin_trig]
  have e2 : (fun ι => fl ι * qq A (fun p => curl (Hs p)) ι) = fun ι => fl ι * qω A Hs ι :=
    funext fun ι => by rw [qq_curl hHs]
  rw [← e1, e2, div_one, one_mul, one_mul] at T1
  rw [one_div_one_div] at T3
  have u1 := (abs_le.1 T1).2
  have u2 := (abs_le.1 T2).1
  have u3 := (abs_le.1 T3).1
  linear_combination u1 + (1 / 2 : ℝ) * u2 + (1 / 2 : ℝ) * u3

lemma memLp_entry {A : Set Pos} [IsFiniteMeasure (muT A)] {D : Pos × Ang → Mat}
    (hD : AEStronglyMeasurable D (muT A)) {e : ℝ} (b : ∀ᵐ p ∂muT A, opNorm (D p) ≤ e) (i k : Fin 3) :
    MemLp (fun p => D p i k) 2 (muT A) := by
  have c : Continuous fun M : Mat => M i k := by exact continuous_apply_apply i k
  have m : AEStronglyMeasurable (fun p => D p i k) (muT A) := by
    have h := c.comp_aestronglyMeasurable hD
    exact h
  exact MemLp.of_bound m e (b.mono fun _ hp => (Alg.norm_entry_le_opNorm _ _ _).trans hp)

lemma continuous_vconj : Continuous (vconj : Vec → Vec) :=
  (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => Complex.continuous_conj.comp (PiLp.continuous_apply 2 _ i))

/-- A sum over labels with a factor that takes two values. -/
lemma summable_two {g : Label → ℝ} (hg : Summable g) (f : Label → ℝ) (a b : ℝ) (hf : ∀ ι, f ι = a ∨ f ι = b) :
    Summable fun ι => f ι * g ι := by
  refine Summable.of_norm_bounded (hg.norm.mul_left (|a| + |b|)) fun ι => ?_
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rcases hf ι with h | h <;> rw [h, Real.norm_eq_abs] <;> linarith [abs_nonneg a, abs_nonneg b]

lemma bounded_two (c : Label → ℝ × ℝ × ℝ) (a b : ℝ × ℝ × ℝ) (h : ∀ ι, c ι = a ∨ c ι = b) :
    ∃ B : ℝ, ∀ ι, |(c ι).1| ≤ B ∧ |(c ι).2.1| ≤ B ∧ |(c ι).2.2| ≤ B := by
  refine ⟨|a.1| + |a.2.1| + |a.2.2| + (|b.1| + |b.2.1| + |b.2.2|), fun ι => ?_⟩
  have := abs_nonneg a.1
  have := abs_nonneg a.2.1
  have := abs_nonneg a.2.2
  have := abs_nonneg b.1
  have := abs_nonneg b.2.1
  have := abs_nonneg b.2.2
  rcases h ι with h | h <;> rw [h] <;> refine ⟨by linarith, by linarith, by linarith⟩

end

end Common.CellForm.ModelErr

namespace Common.CellForm

open MeasureTheory Set Matrix Finset UnitAddTorus ModelErr
open scoped ComplexConjugate InnerProductSpace ENNReal

theorem model_errors : model_errors_statement := by
  intro G C N U P Mo h h4 htests fL fβ fυ fυL fυH hfreq hℓ w u
  obtain ⟨d1S, d2S, d1G, d2G, d1W, d2W, d1O, d2O, ⟨m1S, m2S, m1G, m2G, m1W, m2W, m1O, m2O⟩, hdec, hbd, hsup⟩ :=
    h4
  have : IsFiniteMeasure (muT C.K.set) := by unfold muT; infer_instance
  have : (ae (muT C.K.set)).NeBot :=
    ae_neBot.2 (muT_ne_zero h.box.r_nonneg h.box.r_lt h.box.z_lt)
  -- the bounds are not negative
  obtain ⟨p0, hp0⟩ := hbd.exists
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hp0
  have heS : 0 ≤ N.eS := (opNorm_nonneg _).trans q1
  have heG : 0 ≤ N.eG := (opNorm_nonneg _).trans q2
  have heS' : 0 ≤ N.eS' := (opNorm_nonneg _).trans q5
  have heG' : 0 ≤ N.eG' := (opNorm_nonneg _).trans q6
  have heW' : 0 ≤ N.eW' := (norm_nonneg _).trans q7
  have heO' : 0 ≤ N.eO' := (norm_nonneg _).trans q8
  have hk9 : 0 < κ9 := by unfold κ9; positivity
  have hg : 0 ≤ gg N := mul_nonneg hk9.le heG
  have hgL : gg N ≠ 0 → 0 < N.L := fun hc => fL.2 (Or.inl fun c => hc (by rw [gg, c, mul_zero]))
  -- the field and its finitely many labels
  have hUs : MemLp U.s 2 (muT C.K.set) := h.field.s2
  have hUv : MemLp U.v 2 (muT C.K.set) := h.field.v2
  set a : Label → Pos → Fam := fun j => (Xp N w j).s with ha_def
  set b : Label → Pos → Vec := fun j => (Xp N w j).v with hb_def
  have ha : ∀ j ∈ res G C, MemLp (a j) 2 (muA C.K.set) := fun j _ =>
    Proj.memLp_mu_of_continuousOn (Proj.continuous_sT (N := N) j (unk N j 0 (w j))).continuousOn 2
  have hb : ∀ j ∈ res G C, MemLp (b j) 2 (muA C.K.set) := fun j _ =>
    Proj.memLp_mu_of_continuousOn (Proj.continuous_vT (N := N) j (unk N j 0 (w j))).continuousOn 2
  have hXs : MemLp (trig (res G C) a) 2 (muT C.K.set) := Pars.memLp_trig _ _ ha
  have hXv : MemLp (trig (res G C) b) 2 (muT C.K.set) := Pars.memLp_trig _ _ hb
  have hRs : MemLp (Rf N U w).s 2 (muT C.K.set) := hUs.sub hXs
  have hRv : MemLp (Rf N U w).v 2 (muT C.K.set) := hUv.sub hXv
  have hR : (Rf N U w).Sq C.K.set := ⟨hRs, hRv⟩
  have hU : U.pair.Sq C.K.set := ⟨hUs, hUv⟩
  -- the summability
  have bR : ∀ ι : Label, chR N ι = chR N ((N.N : ℤ) + 1, 0) ∨ chR N ι = chR N (0, 0) := by
    intro ι
    have h0 : ¬(N.N : ℤ) < |((0, 0) : Label).1| := by simp
    have h1 : (N.N : ℤ) < |(((N.N : ℤ) + 1, 0) : Label).1| :=
      lt_of_lt_of_le (lt_add_one _) (le_abs_self _)
    by_cases hι : (N.N : ℤ) < |ι.1|
    · left; simp only [chR, H0, H1, fLong, if_pos hι, if_pos h1]
    · right; simp only [chR, H0, H1, fLong, if_neg hι, if_neg h0]
  have bU : ∀ ι : Label, chU N ι = chU N ((N.N : ℤ) + 1, 0) ∨ chU N ι = chU N (0, 0) := by
    intro ι
    have h0 : ¬(N.N : ℤ) < |((0, 0) : Label).1| := by simp
    have h1 : (N.N : ℤ) < |(((N.N : ℤ) + 1, 0) : Label).1| :=
      lt_of_lt_of_le (lt_add_one _) (le_abs_self _)
    by_cases hι : (N.N : ℤ) < |ι.1|
    · left; simp only [chU, H2n, H3n, wLong, if_pos hι, if_pos h1]
    · right; simp only [chU, H2n, H3n, wLong, if_neg hι, if_neg h0]
  have SR := Pars.summable_Qc C.K (bounded_two _ _ _ bR) hR
  have SU := Pars.summable_Qc C.K (bounded_two _ _ _ bU) hU
  refine ⟨SR, SU, ?_⟩
  -- the sizes of the labels
  set xω : Label → ℝ := fun j => ∫ x, ‖curl (a j x)‖ ^ 2 ∂muA C.K.set with hxω
  set xs : Label → ℝ := fun j => ∫ x, ‖a j x‖ ^ 2 ∂muA C.K.set with hxs
  set xv : Label → ℝ := fun j => ∫ x, ‖b j x‖ ^ 2 ∂muA C.K.set with hxv
  set rω : Label → ℝ := qω C.K.set (Rf N U w).s with hrω
  set rs : Label → ℝ := qq C.K.set (Rf N U w).s with hrs
  set rv : Label → ℝ := qq C.K.set (Rf N U w).v with hrv
  set uω : Label → ℝ := qω C.K.set U.s with huω
  set uv : Label → ℝ := qq C.K.set U.v with huv
  have Hcurl : ∀ {s : Pos × Ang → Fam}, MemLp s 2 (muT C.K.set) →
      HasSum (qω C.K.set s) (∫ p, ‖curl (s p)‖ ^ 2 ∂muT C.K.set) := by
    intro s hs
    have h1 := hasSum_qq (A := C.K.set) (Pars.memLp_lin curl hs)
    have e : qq C.K.set (fun p => curl (s p)) = qω C.K.set s := funext fun ι => qq_curl hs ι
    rwa [e] at h1
  have Rω := Hcurl hRs
  have Rs := hasSum_qq (A := C.K.set) hRs
  have Rv := hasSum_qq (A := C.K.set) hRv
  have Uω := Hcurl hUs
  have Uv := hasSum_qq (A := C.K.set) hUv
  rw [← hrω] at Rω
  rw [← hrs] at Rs
  rw [← hrv] at Rv
  rw [← huω] at Uω
  rw [← huv] at Uv
  set fl : Label → ℝ := fLong N with hfl_def
  have hfl : ∀ ι, fl ι = if (N.N : ℤ) < |ι.1| then 1 + 1 / N.β' else N.β' := fun ι => rfl
  have two : ∀ ι, fl ι = 1 + 1 / N.β' ∨ fl ι = N.β' := by
    intro ι
    rw [hfl]; split
    · exact Or.inl rfl
    · exact Or.inr rfl
  have FRω := summable_two Rω.summable fl _ _ two
  have FRs := summable_two Rs.summable fl _ _ two
  have FRv := summable_two Rv.summable fl _ _ two
  -- the short part of the potential
  have b1S : ∀ᵐ p ∂muT C.K.set, opNorm (d1S p) ≤ N.eS := hbd.mono fun p hp => hp.1
  have b1G : ∀ᵐ p ∂muT C.K.set, opNorm (d1G p) ≤ N.eG := hbd.mono fun p hp => hp.2.1
  have b2S : ∀ᵐ p ∂muT C.K.set, opNorm (d2S p) ≤ N.eS' := hbd.mono fun p hp => hp.2.2.2.2.1
  have b2G : ∀ᵐ p ∂muT C.K.set, opNorm (d2G p) ≤ N.eG' := hbd.mono fun p hp => hp.2.2.2.2.2.1
  have P1XX := pot_rep (A := C.K.set) m1S m1G heS heG b1S b1G hXs hXv hXs hXv
  have P1XR := pot_rep (A := C.K.set) m1S m1G heS heG b1S b1G hXs hXv hRs hRv
  have P2XX := pot_rep (A := C.K.set) m2S m2G heS' heG' b2S b2G hXs hXv hXs hXv
  have P2XR := pot_rep (A := C.K.set) m2S m2G heS' heG' b2S b2G hXs hXv hRs hRv
  have hsplit : ∀ {Hs : Pos × Ang → Fam} {Hv : Pos × Ang → Vec},
      Integrable (fun p => potDens (d1S p) (d1G p) (trig (res G C) a p) (trig (res G C) b p) (Hs p) (Hv p))
        (muT C.K.set) →
      Integrable (fun p => potDens (d2S p) (d2G p) (trig (res G C) a p) (trig (res G C) b p) (Hs p) (Hv p))
        (muT C.K.set) →
      Pd P Mo C.K.set (Xf N w) ⟨Hs, Hv⟩
        = (∫ p, (potDens (d1S p) (d1G p) (trig (res G C) a p) (trig (res G C) b p) (Hs p) (Hv p)).re
              ∂muT C.K.set)
          + ∫ p, (potDens (d2S p) (d2G p) (trig (res G C) a p) (trig (res G C) b p) (Hs p) (Hv p)).re
              ∂muT C.K.set := by
    intro Hs Hv i1 i2
    have r1 : Integrable (fun p => (potDens (d1S p) (d1G p) (trig (res G C) a p) (trig (res G C) b p)
        (Hs p) (Hv p)).re) (muT C.K.set) := i1.re
    have r2 : Integrable (fun p => (potDens (d2S p) (d2G p) (trig (res G C) a p) (trig (res G C) b p)
        (Hs p) (Hv p)).re) (muT C.K.set) := i2.re
    rw [← integral_add r1 r2]
    refine integral_congr_ae (hdec.mono fun p hp => ?_)
    show (potDens (dS P Mo p) (dG P Mo p) (trig (res G C) a p) (trig (res G C) b p) (Hs p) (Hv p)).re = _
    rw [hp.1, hp.2.1, potDens_add, Complex.add_re]
  have PXX : Pd P Mo C.K.set (Xf N w) (Xf N w) = _ :=
    hsplit (Hs := trig (res G C) a) (Hv := trig (res G C) b) P1XX.1 P2XX.1
  have PXR : Pd P Mo C.K.set (Xf N w) (Rf N U w) = _ :=
    hsplit (Hs := (Rf N U w).s) (Hv := (Rf N U w).v) P1XR.1 P2XR.1
  -- (A)
  have A1 : -(N.eS * (2 * (∑ j ∈ res G C, xω j) + ∑' ι, rω ι)
        + gg N * ((N.L + N.ℓ) * (∑ j ∈ res G C, xs j) + 2 / N.L * (∑ j ∈ res G C, xv j)
          + N.L * (∑' ι, rs ι) + 1 / N.ℓ * ∑' ι, rv ι))
      ≤ (∫ p, (potDens (d1S p) (d1G p) (trig (res G C) a p) (trig (res G C) b p) (trig (res G C) a p)
            (trig (res G C) b p)).re ∂muT C.K.set)
        + 2 * ∫ p, (potDens (d1S p) (d1G p) (trig (res G C) a p) (trig (res G C) b p) ((Rf N U w).s p)
            ((Rf N U w).v p)).re ∂muT C.K.set := by
    have I1 := Pars.integrable_normSq (Pars.memLp_lin curl hXs)
    have I2 := Pars.integrable_normSq (Pars.memLp_lin curl hRs)
    have I3 := Pars.integrable_normSq hXs
    have I4 := Pars.integrable_normSq hXv
    have I5 := Pars.integrable_normSq hRs
    have I6 := Pars.integrable_normSq hRv
    have J1 : Integrable (fun p => 2 * ‖curl (trig (res G C) a p)‖ ^ 2 + ‖curl ((Rf N U w).s p)‖ ^ 2)
        (muT C.K.set) := (I1.const_mul 2).add I2
    have J2 : Integrable (fun p => (N.L + N.ℓ) * ‖trig (res G C) a p‖ ^ 2
        + 2 / N.L * ‖trig (res G C) b p‖ ^ 2) (muT C.K.set) := (I3.const_mul _).add (I4.const_mul _)
    have J3 : Integrable (fun p => (N.L + N.ℓ) * ‖trig (res G C) a p‖ ^ 2
        + 2 / N.L * ‖trig (res G C) b p‖ ^ 2 + N.L * ‖(Rf N U w).s p‖ ^ 2) (muT C.K.set) :=
      J2.add (I5.const_mul _)
    have J4 : Integrable (fun p => (N.L + N.ℓ) * ‖trig (res G C) a p‖ ^ 2
        + 2 / N.L * ‖trig (res G C) b p‖ ^ 2 + N.L * ‖(Rf N U w).s p‖ ^ 2
        + 1 / N.ℓ * ‖(Rf N U w).v p‖ ^ 2) (muT C.K.set) := J3.add (I6.const_mul _)
    have K1 := J1.const_mul N.eS
    have K4 := J4.const_mul (gg N)
    have ibnd : Integrable (fun p =>
        N.eS * (2 * ‖curl (trig (res G C) a p)‖ ^ 2 + ‖curl ((Rf N U w).s p)‖ ^ 2)
        + gg N * ((N.L + N.ℓ) * ‖trig (res G C) a p‖ ^ 2 + 2 / N.L * ‖trig (res G C) b p‖ ^ 2
          + N.L * ‖(Rf N U w).s p‖ ^ 2 + 1 / N.ℓ * ‖(Rf N U w).v p‖ ^ 2)) (muT C.K.set) := K1.add K4
    have val : ∫ p, (N.eS * (2 * ‖curl (trig (res G C) a p)‖ ^ 2 + ‖curl ((Rf N U w).s p)‖ ^ 2)
        + gg N * ((N.L + N.ℓ) * ‖trig (res G C) a p‖ ^ 2 + 2 / N.L * ‖trig (res G C) b p‖ ^ 2
          + N.L * ‖(Rf N U w).s p‖ ^ 2 + 1 / N.ℓ * ‖(Rf N U w).v p‖ ^ 2)) ∂muT C.K.set
        = N.eS * (2 * (∑ j ∈ res G C, xω j) + ∑' ι, rω ι)
          + gg N * ((N.L + N.ℓ) * (∑ j ∈ res G C, xs j) + 2 / N.L * (∑ j ∈ res G C, xv j)
            + N.L * (∑' ι, rs ι) + 1 / N.ℓ * ∑' ι, rv ι) := by
      rw [integral_add K1 K4, integral_const_mul, integral_const_mul, integral_add (I1.const_mul 2) I2,
        integral_add J3 (I6.const_mul _), integral_add J2 (I5.const_mul _),
        integral_add (I3.const_mul _) (I4.const_mul _)]
      simp only [integral_const_mul]
      rw [normSq_curl_trig _ a ha, normSq_trig _ a ha, normSq_trig _ b hb, Rω.tsum_eq, Rs.tsum_eq, Rv.tsum_eq]
    have s1 : Integrable (fun p => (potDens (d1S p) (d1G p) (trig (res G C) a p) (trig (res G C) b p)
        (trig (res G C) a p) (trig (res G C) b p)).re) (muT C.K.set) := P1XX.1.re
    have s2 : Integrable (fun p => (potDens (d1S p) (d1G p) (trig (res G C) a p) (trig (res G C) b p)
        ((Rf N U w).s p) ((Rf N U w).v p)).re) (muT C.K.set) := P1XR.1.re
    have s12 : Integrable (fun p => (potDens (d1S p) (d1G p) (trig (res G C) a p) (trig (res G C) b p)
          (trig (res G C) a p) (trig (res G C) b p)).re
        + 2 * (potDens (d1S p) (d1G p) (trig (res G C) a p) (trig (res G C) b p)
          ((Rf N U w).s p) ((Rf N U w).v p)).re) (muT C.K.set) := s1.add (s2.const_mul 2)
    rw [← val, ← integral_neg, ← integral_const_mul, ← integral_add s1 (s2.const_mul 2)]
    have nbnd : Integrable (fun p =>
        -(N.eS * (2 * ‖curl (trig (res G C) a p)‖ ^ 2 + ‖curl ((Rf N U w).s p)‖ ^ 2)
        + gg N * ((N.L + N.ℓ) * ‖trig (res G C) a p‖ ^ 2 + 2 / N.L * ‖trig (res G C) b p‖ ^ 2
          + N.L * ‖(Rf N U w).s p‖ ^ 2 + 1 / N.ℓ * ‖(Rf N U w).v p‖ ^ 2))) (muT C.K.set) := ibnd.neg
    refine integral_mono_ae nbnd s12 ?_
    filter_upwards [b1S, b1G] with p hS hG
    have l1 := potDens_re_ge heS heG hS hG (trig (res G C) a p) (trig (res G C) b p) (trig (res G C) a p)
      (trig (res G C) b p)
    have l2 := potDens_re_ge heS heG hS hG (trig (res G C) a p) (trig (res G C) b p) ((Rf N U w).s p)
      ((Rf N U w).v p)
    have l3 := short_point (x := ‖curl (trig (res G C) a p)‖) (y := ‖curl ((Rf N U w).s p)‖)
      (s := ‖trig (res G C) a p‖) (s' := ‖(Rf N U w).s p‖) (v := ‖trig (res G C) b p‖)
      (v' := ‖(Rf N U w).v p‖) heS hg hgL hℓ
    have e : κ9 * N.eG = gg N := rfl
    rw [e] at l1 l2
    linarith
  -- (B)
  have hβ0 : 0 ≤ N.β' := fβ.1
  have hβ : N.eS' ≠ 0 ∨ N.eG' ≠ 0 → 0 < N.β' := fβ.2
  have hL' : N.eG' ≠ 0 → 0 < N.L := fun hc => fL.2 (Or.inr hc)
  have sup2S : ∀ c : Label, |c.1| ≤ 2 * (N.N : ℤ) → ∀ᵐ x ∂muA C.K.set, ∀ i k, hat (fun p => d2S p i k) c x = 0 :=
    fun c hc => (hsup c hc).mono fun x hx => hx.1
  have sup2G : ∀ c : Label, |c.1| ≤ 2 * (N.N : ℤ) → ∀ᵐ x ∂muA C.K.set, ∀ i k, hat (fun p => d2G p i k) c x = 0 :=
    fun c hc => (hsup c hc).mono fun x hx => hx.2.1
  have B1 := long_form (A := C.K.set) m2S m2G (memLp_entry m2S b2S) (memLp_entry m2G b2G) N.N sup2S sup2G heS' heG' b2S b2G
    (res G C) a b ha hb hXs hXv (β := N.β') (s := N.L) (t := N.L) hβ0 hβ hL' hL' fl hfl
  have B2 := long_form (A := C.K.set) m2S m2G (memLp_entry m2S b2S) (memLp_entry m2G b2G) N.N sup2S sup2G heS' heG' b2S b2G
    (res G C) a b ha hb hRs hRv (β := N.β') (s := N.ℓ) (t := N.L) hβ0 hβ (fun _ => hℓ) hL' fl hfl
  have off : ∀ ι ∉ res G C, hat (trig (res G C) a) ι = 0 ∧ hat (trig (res G C) b) ι = 0 := by
    intro ι hι
    constructor <;> funext x <;> rw [Pars.hat_trig, if_neg hι] <;> rfl
  have onX : ∀ ι ∈ res G C, hat (trig (res G C) a) ι = a ι ∧ hat (trig (res G C) b) ι = b ι := by
    intro ι hι
    constructor <;> funext x <;> rw [Pars.hat_trig, if_pos hι]
  have Xω : ∑' ι, fl ι * qω C.K.set (trig (res G C) a) ι = ∑ j ∈ res G C, fl j * xω j := by
    rw [tsum_eq_sum (s := res G C) fun ι hι => by simp [qω, (off ι hι).1]]
    exact Finset.sum_congr rfl fun j hj => by simp only [qω, (onX j hj).1, hxω]
  have Xs : ∑' ι, fl ι * qq C.K.set (trig (res G C) a) ι = ∑ j ∈ res G C, fl j * xs j := by
    rw [tsum_eq_sum (s := res G C) fun ι hι => by simp [qq, (off ι hι).1]]
    exact Finset.sum_congr rfl fun j hj => by simp only [qq, (onX j hj).1, hxs]
  have Xv : ∑' ι, fl ι * qq C.K.set (trig (res G C) b) ι = ∑ j ∈ res G C, fl j * xv j := by
    rw [tsum_eq_sum (s := res G C) fun ι hι => by simp [qq, (off ι hι).2]]
    exact Finset.sum_congr rfl fun j hj => by simp only [qq, (onX j hj).2, hxv]
  rw [Xω, Xs, Xv] at B1
  rw [← hrω, ← hrs, ← hrv] at B2
  -- the rows
  set φ : Label → Pos → Vec := fun i => phi C i u with hφ
  have mφ : ∀ j ∈ res G C, MemLp (φ j) 2 (muA C.K.set) := fun j hj =>
    Proj.memLp_mu_of_continuousOn
      (continuousOn_finsetSum _ fun c _ => (htests.cont j hj c).const_smul (u j c)) 2
  set s1 := (res G C).filter fun j => |j.1| ≤ (N.N : ℤ) with hs1
  set s2 := (res G C).filter fun j => ¬|j.1| ≤ (N.N : ℤ) with hs2
  have mφ1 : ∀ j ∈ s1, MemLp (φ j) 2 (muA C.K.set) := fun j hj => mφ j (Finset.mem_filter.1 hj).1
  have mφ2 : ∀ j ∈ s2, MemLp (φ j) 2 (muA C.K.set) := fun j hj => mφ j (Finset.mem_filter.1 hj).1
  have hΦ := Pars.memLp_trig (A := C.K.set) (res G C) φ mφ
  have hΦ1 := Pars.memLp_trig (A := C.K.set) s1 φ mφ1
  have hΦ2 := Pars.memLp_trig (A := C.K.set) s2 φ mφ2
  have nΦ : ∫ p, ‖trig (res G C) φ p‖ ^ 2 ∂muT C.K.set = ∑ i ∈ res G C, phiSq C i u := normSq_trig _ φ mφ
  have nΦ1 : ∫ p, ‖trig s1 φ p‖ ^ 2 ∂muT C.K.set = ∑ i ∈ s1, phiSq C i u := normSq_trig _ φ mφ1
  have nΦ2 : ∫ p, ‖trig s2 φ p‖ ^ 2 ∂muT C.K.set = ∑ i ∈ s2, phiSq C i u := normSq_trig _ φ mφ2
  have pos : ∀ i, 0 ≤ phiSq C i u := fun i => integral_nonneg fun _ => sq_nonneg _
  have hcω := Pars.memLp_lin curl hUs
  have b1W : ∀ᵐ p ∂muT C.K.set, ‖d1W p‖ ≤ N.eW := hbd.mono fun p hp => hp.2.2.1
  have b1O : ∀ᵐ p ∂muT C.K.set, ‖d1O p‖ ≤ N.eO := hbd.mono fun p hp => hp.2.2.2.1
  have b2W : ∀ᵐ p ∂muT C.K.set, ‖d2W p‖ ≤ N.eW' := hbd.mono fun p hp => hp.2.2.2.2.2.2.1
  have b2O : ∀ᵐ p ∂muT C.K.set, ‖d2O p‖ ≤ N.eO' := hbd.mono fun p hp => hp.2.2.2.2.2.2.2
  have nUω : ∫ p, ‖curl (U.s p)‖ ^ 2 ∂muT C.K.set = ∑' ι, uω ι := Uω.tsum_eq.symm
  have nUv : ∫ p, ‖U.v p‖ ^ 2 ∂muT C.K.set = ∑' ι, uv ι := Uv.tsum_eq.symm
  -- (C)
  have C1 := rows_short (A := C.K.set) m1W m1O b1W b1O hΦ hcω hUv fυ.1 fυ.2
  rw [nΦ, nUω, nUv] at C1
  -- (D)
  have D2 := rows_short (A := C.K.set) m2W m2O b2W b2O hΦ2 hcω hUv fυH.1 fυH.2
  rw [nΦ2, nUω, nUv] at D2
  have mW : MemLp d2W 2 (muT C.K.set) := MemLp.of_bound m2W N.eW' b2W
  have mO : MemLp d2O 2 (muT C.K.set) := MemLp.of_bound m2O N.eO' b2O
  have mhW : MemLp (fun p => vcross (vconj (d2W p)) (trig s1 φ p)) 2 (muT C.K.set) := by
    have hm : AEStronglyMeasurable (fun p => vcross (vconj (d2W p)) (trig s1 φ p)) (muT C.K.set) := by
      have hc := continuous_vconj.comp_aestronglyMeasurable m2W
      have h := continuous_vcross.comp_aestronglyMeasurable (hc.prodMk hΦ1.1)
      exact h
    refine MemLp.of_le_mul (c := N.eW') hΦ1 hm ?_
    filter_upwards [b2W] with p hp
    exact (norm_vcross_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_vconj _).trans_le hp) (norm_nonneg _))
  have mhO : MemLp (fun p => vcross (trig s1 φ p) (vconj (d2O p))) 2 (muT C.K.set) := by
    have hm : AEStronglyMeasurable (fun p => vcross (trig s1 φ p) (vconj (d2O p))) (muT C.K.set) := by
      have hc := continuous_vconj.comp_aestronglyMeasurable m2O
      have h := continuous_vcross.comp_aestronglyMeasurable (hΦ1.1.prodMk hc)
      exact h
    refine MemLp.of_le_mul (c := N.eO') hΦ1 hm ?_
    filter_upwards [b2O] with p hp
    rw [mul_comm N.eO']
    exact (norm_vcross_le _ _).trans (mul_le_mul_of_nonneg_left ((norm_vconj _).trans_le hp) (norm_nonneg _))
  have nhW : ∫ p, ‖vcross (vconj (d2W p)) (trig s1 φ p)‖ ^ 2 ∂muT C.K.set
      ≤ N.eW' ^ 2 * ∑ i ∈ s1, phiSq C i u := by
    rw [← nΦ1, ← integral_const_mul]
    refine integral_mono_ae (Pars.integrable_normSq mhW) ((Pars.integrable_normSq hΦ1).const_mul _) ?_
    filter_upwards [b2W] with p hp
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((norm_vcross_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_vconj _).trans_le hp) (norm_nonneg _))) 2
  have nhO : ∫ p, ‖vcross (trig s1 φ p) (vconj (d2O p))‖ ^ 2 ∂muT C.K.set
      ≤ N.eO' ^ 2 * ∑ i ∈ s1, phiSq C i u := by
    rw [← nΦ1, ← integral_const_mul]
    refine integral_mono_ae (Pars.integrable_normSq mhO) ((Pars.integrable_normSq hΦ1).const_mul _) ?_
    filter_upwards [b2O] with p hp
    rw [← mul_pow, mul_comm N.eO']
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((norm_vcross_le _ _).trans (mul_le_mul_of_nonneg_left ((norm_vconj _).trans_le hp) (norm_nonneg _))) 2
  have zW : ∀ ι : Label, |ι.1| ≤ (N.N : ℤ) →
      hat (fun p => vcross (vconj (d2W p)) (trig s1 φ p)) ι =ᵐ[muA C.K.set] 0 := by
    intro ι hι
    have e : (fun p => vcross (vconj (d2W p)) (trig s1 φ p))
        = fun p => ∑ k : Fin 3, conj (d2W p k) • crossL (EuclideanSpace.single k 1) (trig s1 φ p) :=
      funext fun p => vcross_vconj_left _ _
    rw [e]
    refine hat_zero_of_far (fun (k : Fin 3) p => d2W p k)
      (fun k => Pars.memLp_lin (EuclideanSpace.proj (𝕜 := ℂ) k).toLinearMap mW) N.N ?_
      (fun k => crossL (EuclideanSpace.single k 1)) s1 (fun j hj => (Finset.mem_filter.1 hj).2) φ ι hι
    intro c hc
    filter_upwards [hsup c hc, Pars.ae_hat_lin (A := C.K.set) (F := d2W) (LinearMap.id : Vec →ₗ[ℂ] Vec) mW,
      ae_all_iff.2 fun k : Fin 3 => Pars.ae_hat_lin (EuclideanSpace.proj (𝕜 := ℂ) k).toLinearMap mW]
      with x hx _ hk k
    have h1 : hat (fun p => d2W p k) c x = (hat d2W c x) k := hk k c
    rw [h1, hx.2.2.1]
    rfl
  have zO : ∀ ι : Label, |ι.1| ≤ (N.N : ℤ) →
      hat (fun p => vcross (trig s1 φ p) (vconj (d2O p))) ι =ᵐ[muA C.K.set] 0 := by
    intro ι hι
    have e : (fun p => vcross (trig s1 φ p) (vconj (d2O p)))
        = fun p => ∑ k : Fin 3, conj (d2O p k) • crossR (EuclideanSpace.single k 1) (trig s1 φ p) :=
      funext fun p => vcross_vconj_right _ _
    rw [e]
    refine hat_zero_of_far (fun (k : Fin 3) p => d2O p k)
      (fun k => Pars.memLp_lin (EuclideanSpace.proj (𝕜 := ℂ) k).toLinearMap mO) N.N ?_
      (fun k => crossR (EuclideanSpace.single k 1)) s1 (fun j hj => (Finset.mem_filter.1 hj).2) φ ι hι
    intro c hc
    filter_upwards [hsup c hc,
      ae_all_iff.2 fun k : Fin 3 => Pars.ae_hat_lin (EuclideanSpace.proj (𝕜 := ℂ) k).toLinearMap mO] with x hx hk k
    have h1 : hat (fun p => d2O p k) c x = (hat d2O c x) k := hk k c
    rw [h1, hx.2.2.2]
    rfl
  have DW := restr_pair (A := C.K.set) mhW hcω N.N zW heW' fυL.1 (fun hc => fυL.2 (Or.inl hc)) nhW
    (Finset.sum_nonneg fun i _ => pos i)
  have DO := restr_pair (A := C.K.set) mhO hUv N.N zO heO' fυL.1 (fun hc => fυL.2 (Or.inr hc)) nhO
    (Finset.sum_nonneg fun i _ => pos i)
  set far : Label → ℝ := fun ι => if (N.N : ℤ) < |ι.1| then 1 else 0 with hfar
  have farsum : ∀ g : Label → ℝ, (∑' ι : Label, (if (N.N : ℤ) < |ι.1| then g ι else 0)) = ∑' ι, far ι * g ι := by
    intro g
    refine tsum_congr fun ι => ?_
    simp only [hfar]
    split <;> simp
  have eqω : ∀ ι, qq C.K.set (fun p => curl (U.s p)) ι = uω ι := fun ι => qq_curl hUs ι
  rw [farsum] at DW DO
  simp only [eqω] at DW
  rw [← huv] at DO
  -- the two parts of the rows
  have icr1 := cross_memLp (A := C.K.set) m1W m1O b1W b1O hcω hUv
  have icr2 := cross_memLp (A := C.K.set) m2W m2O b2W b2O hcω hUv
  have i1 := Proj.integrable_inner hΦ (icr1.1.add icr1.2)
  have i2 := Proj.integrable_inner hΦ (icr2.1.add icr2.2)
  have i21 := Proj.integrable_inner hΦ1 (icr2.1.add icr2.2)
  have i22 := Proj.integrable_inner hΦ2 (icr2.1.add icr2.2)
  have ER_eq : ER G C P Mo U u
      = 2 * (∫ p, ⟪trig (res G C) φ p, vcross (curl (U.s p)) (d1W p) + vcross (d1O p) (U.v p)⟫_ℂ
            ∂muT C.K.set).re
        + 2 * (∫ p, ⟪trig s2 φ p, vcross (curl (U.s p)) (d2W p) + vcross (d2O p) (U.v p)⟫_ℂ ∂muT C.K.set).re
        + 2 * (∫ p, ⟪vcross (vconj (d2W p)) (trig s1 φ p), curl (U.s p)⟫_ℂ ∂muT C.K.set).re
        + 2 * (∫ p, ⟪vcross (trig s1 φ p) (vconj (d2O p)), U.v p⟫_ℂ ∂muT C.K.set).re := by
    have k1 := Proj.integrable_inner mhW hcω
    have k2 := Proj.integrable_inner mhO hUv
    have e1 : ∫ p, ⟪trig (res G C) φ p,
          vcross (curl (U.s p)) (dW P Mo p) + vcross (dO P Mo p) (U.v p)⟫_ℂ ∂muT C.K.set
        = (∫ p, ⟪trig (res G C) φ p, vcross (curl (U.s p)) (d1W p) + vcross (d1O p) (U.v p)⟫_ℂ ∂muT C.K.set)
          + ∫ p, ⟪trig (res G C) φ p, vcross (curl (U.s p)) (d2W p) + vcross (d2O p) (U.v p)⟫_ℂ
              ∂muT C.K.set := by
      refine Eq.trans ?_ (integral_add i1 i2)
      refine integral_congr_ae (hdec.mono fun p hp => ?_)
      simp only [Pi.add_apply]
      rw [hp.2.2.1, hp.2.2.2, ← inner_add_right, vcross_add_right, vcross_add_left]
      congr 1
      abel
    have e2 : ∫ p, ⟪trig (res G C) φ p, vcross (curl (U.s p)) (d2W p) + vcross (d2O p) (U.v p)⟫_ℂ ∂muT C.K.set
        = (∫ p, ⟪trig s1 φ p, vcross (curl (U.s p)) (d2W p) + vcross (d2O p) (U.v p)⟫_ℂ ∂muT C.K.set)
          + ∫ p, ⟪trig s2 φ p, vcross (curl (U.s p)) (d2W p) + vcross (d2O p) (U.v p)⟫_ℂ ∂muT C.K.set := by
      refine Eq.trans ?_ (integral_add i21 i22)
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      simp only [Pi.add_apply]
      rw [trig_split (res G C) N.N φ p, inner_add_left]
    have e3 : ∫ p, ⟪trig s1 φ p, vcross (curl (U.s p)) (d2W p) + vcross (d2O p) (U.v p)⟫_ℂ ∂muT C.K.set
        = (∫ p, ⟪vcross (vconj (d2W p)) (trig s1 φ p), curl (U.s p)⟫_ℂ ∂muT C.K.set)
          + ∫ p, ⟪vcross (trig s1 φ p) (vconj (d2O p)), U.v p⟫_ℂ ∂muT C.K.set := by
      refine Eq.trans ?_ (integral_add k1 k2)
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      simp only
      rw [inner_add_right, inner_vcross_W, inner_vcross_O]
    unfold ER
    rw [e1, e2, e3, Complex.add_re, Complex.add_re, Complex.add_re]
    ring
  -- (E)
  have E1 : -((∑ i ∈ res G C, N.υf i * N.δf i ^ 2 * uv i) + ∑ i ∈ res G C, 1 / N.υf i * phiSq C i u)
      ≤ QR N U u := by
    unfold QR
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨⟨hυ0, hυ⟩, hOm, hδ⟩ := hfreq i hi
    set Δ : ℝ := trueFreq G i - modelFreq N i with hΔ
    have hΔle : |Δ| ≤ N.δf i := by
      have e : Δ = (G.Om - N.a0 * G.m) * (2 * (i.2 : ℝ) - i.1) := by
        rw [hΔ, trueFreq, modelFreq]; ring
      rw [e, abs_mul]
      exact (mul_le_mul_of_nonneg_right hOm (abs_nonneg _)).trans hδ
    have mv : MemLp (hat U.v i) 2 (muA C.K.set) := Pars.memLp_hat hUv i
    have I1 : Integrable (fun x => ‖φ i x‖ ^ 2) (muA C.K.set) :=
      (memLp_two_iff_integrable_sq_norm (mφ i hi).1).1 (mφ i hi)
    have I2 : Integrable (fun x => ‖hat U.v i x‖ ^ 2) (muA C.K.set) :=
      (memLp_two_iff_integrable_sq_norm mv.1).1 mv
    have m3 : MemLp (fun x => (Complex.I * (Δ : ℂ)) • hat U.v i x) 2 (muA C.K.set) :=
      MemLp.const_smul mv (Complex.I * (Δ : ℂ))
    have i3 := Proj.integrable_inner (mφ i hi) m3
    have r : ∫ x, (⟪φ i x, (Complex.I * (Δ : ℂ)) • hat U.v i x⟫_ℂ).re ∂muA C.K.set
        = (∫ x, ⟪φ i x, (Complex.I * (Δ : ℂ)) • hat U.v i x⟫_ℂ ∂muA C.K.set).re := integral_re i3
    show _ ≤ 2 * (∫ x, ⟪φ i x, (Complex.I * (Δ : ℂ)) • hat U.v i x⟫_ℂ ∂muA C.K.set).re
    rw [← r, ← integral_const_mul]
    have J1 := I1.const_mul (1 / N.υf i)
    have J2 := I2.const_mul (N.υf i * N.δf i ^ 2)
    have J : Integrable (fun x => N.υf i * N.δf i ^ 2 * ‖hat U.v i x‖ ^ 2 + 1 / N.υf i * ‖φ i x‖ ^ 2)
        (muA C.K.set) := J2.add J1
    have val : ∫ x, (N.υf i * N.δf i ^ 2 * ‖hat U.v i x‖ ^ 2 + 1 / N.υf i * ‖φ i x‖ ^ 2) ∂muA C.K.set
        = N.υf i * N.δf i ^ 2 * uv i + 1 / N.υf i * phiSq C i u := by
      rw [integral_add J2 J1, integral_const_mul, integral_const_mul]
      rfl
    rw [← val, ← integral_neg]
    have Jn : Integrable (fun x => -(N.υf i * N.δf i ^ 2 * ‖hat U.v i x‖ ^ 2 + 1 / N.υf i * ‖φ i x‖ ^ 2))
        (muA C.K.set) := J.neg
    have i3r : Integrable (fun x => (⟪φ i x, (Complex.I * (Δ : ℂ)) • hat U.v i x⟫_ℂ).re) (muA C.K.set) := i3.re
    refine integral_mono Jn (i3r.const_mul 2) fun x => ?_
    have h1 : |(⟪φ i x, (Complex.I * (Δ : ℂ)) • hat U.v i x⟫_ℂ).re| ≤ ‖φ i x‖ * (N.δf i * ‖hat U.v i x‖) := by
      refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)))
      rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hΔle (norm_nonneg _)
    have h2 : 2 * (‖φ i x‖ * (N.δf i * ‖hat U.v i x‖))
        ≤ N.υf i * N.δf i ^ 2 * ‖hat U.v i x‖ ^ 2 + 1 / N.υf i * ‖φ i x‖ ^ 2 := by
      rcases eq_or_ne (N.δf i) 0 with hd | hd
      · rw [hd]
        have : 0 ≤ 1 / N.υf i * ‖φ i x‖ ^ 2 := mul_nonneg (one_div_nonneg.2 hυ0) (sq_nonneg _)
        simpa using this
      have up := hυ hd
      have y := young_g (g := 1) (t := 1 / N.υf i) zero_le_one (fun _ => one_div_pos.2 up) ‖φ i x‖
        (N.δf i * ‖hat U.v i x‖)
      have e : (N.δf i * ‖hat U.v i x‖) ^ 2 / (1 / N.υf i) = N.υf i * N.δf i ^ 2 * ‖hat U.v i x‖ ^ 2 := by
        field_simp
      rw [one_mul, one_mul, e, add_comm] at y
      exact y
    have h3 := (abs_le.1 h1).1
    show -(N.υf i * N.δf i ^ 2 * ‖hat U.v i x‖ ^ 2 + 1 / N.υf i * ‖φ i x‖ ^ 2)
      ≤ 2 * (⟪φ i x, (Complex.I * (Δ : ℂ)) • hat U.v i x⟫_ℂ).re
    linarith
  -- the charges, written out
  have QX : ∑ j ∈ res G C, Qc C.K (chX1 N j) (Xp N w j)
      = 2 * N.eS * (∑ j ∈ res G C, xω j) + 2 * N.eS' * (∑ j ∈ res G C, fl j * xω j)
        + gg N * (N.L + N.ℓ) * (∑ j ∈ res G C, xs j) + gg' N * (N.L + N.ℓ) * (∑ j ∈ res G C, fl j * xs j)
        + 2 * gg N / N.L * (∑ j ∈ res G C, xv j) + 2 * gg' N / N.L * (∑ j ∈ res G C, fl j * xv j) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have q : Qc C.K (chX1 N j) (Xp N w j)
        = (chX1 N j).1 * xω j + (chX1 N j).2.1 * xs j + (chX1 N j).2.2 * xv j :=
      Pars.Qc_eq C.K _ (ha j hj) (hb j hj)
    rw [q]
    simp only [chX1, H0, H1, hfl_def]
    ring
  have QR' : ∑' ι : Label, Qc C.K (chR N ι) (lab (Rf N U w) ι)
      = N.eS * (∑' ι, rω ι) + N.eS' * (∑' ι, fl ι * rω ι) + gg N * N.L * (∑' ι, rs ι)
        + gg' N * N.L * (∑' ι, fl ι * rs ι) + gg N / N.ℓ * (∑' ι, rv ι) + gg' N / N.ℓ * ∑' ι, fl ι * rv ι := by
    have H := (((((Rω.summable.hasSum.mul_left N.eS).add (FRω.hasSum.mul_left N.eS')).add
      (Rs.summable.hasSum.mul_left (gg N * N.L))).add (FRs.hasSum.mul_left (gg' N * N.L))).add
      (Rv.summable.hasSum.mul_left (gg N / N.ℓ))).add (FRv.hasSum.mul_left (gg' N / N.ℓ))
    rw [← H.tsum_eq]
    refine tsum_congr fun ι => ?_
    have q : Qc C.K (chR N ι) (lab (Rf N U w) ι)
        = (chR N ι).1 * rω ι + (chR N ι).2.1 * rs ι + (chR N ι).2.2 * rv ι :=
      Pars.Qc_eq C.K _ (F := lab (Rf N U w) ι) (Pars.memLp_hat hRs ι) (Pars.memLp_hat hRv ι)
    rw [q]
    simp only [chR, H0, H1, hfl_def]
    ring
  have twoW : ∀ ι, far ι = 1 ∨ far ι = 0 := by
    intro ι
    simp only [hfar]
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  have FUω := summable_two Uω.summable far _ _ twoW
  have FUv := summable_two Uv.summable far _ _ twoW
  have QU : ∑' ι : Label, Qc C.K (chU N ι) (lab U.pair ι)
      = 2 * N.υ * N.eW ^ 2 * (∑' ι, uω ι) + 2 * N.υ * N.eO ^ 2 * (∑' ι, uv ι)
        + 2 * N.υH * N.eW' ^ 2 * (∑' ι, uω ι) + 2 * N.υL * N.eW' ^ 2 * (∑' ι, far ι * uω ι)
        + 2 * N.υH * N.eO' ^ 2 * (∑' ι, uv ι) + 2 * N.υL * N.eO' ^ 2 * ∑' ι, far ι * uv ι := by
    have H := (((((Uω.summable.hasSum.mul_left (2 * N.υ * N.eW ^ 2)).add
      (Uv.summable.hasSum.mul_left (2 * N.υ * N.eO ^ 2))).add
      (Uω.summable.hasSum.mul_left (2 * N.υH * N.eW' ^ 2))).add
      (FUω.hasSum.mul_left (2 * N.υL * N.eW' ^ 2))).add
      (Uv.summable.hasSum.mul_left (2 * N.υH * N.eO' ^ 2))).add (FUv.hasSum.mul_left (2 * N.υL * N.eO' ^ 2))
    rw [← H.tsum_eq]
    refine tsum_congr fun ι => ?_
    have q : Qc C.K (chU N ι) (lab U.pair ι)
        = (chU N ι).1 * uω ι + (chU N ι).2.1 * qq C.K.set U.s ι + (chU N ι).2.2 * uv ι :=
      Pars.Qc_eq C.K _ (F := lab U.pair ι) (Pars.memLp_hat hUs ι) (Pars.memLp_hat hUv ι)
    rw [q]
    have e : wLong N ι = N.υH + N.υL * far ι := by
      simp only [wLong, hfar]
      split <;> ring
    simp only [chU, H2n, H3n, e]
    ring
  have QP : ∑ i ∈ res G C, (1 / N.υ + 1 / N.υf i + H4n N i) * phiSq C i u
      = 1 / N.υ * (∑ i ∈ res G C, phiSq C i u) + (∑ i ∈ res G C, 1 / N.υf i * phiSq C i u)
        + 1 / N.υL * (∑ i ∈ s1, phiSq C i u) + 1 / N.υH * ∑ i ∈ s2, phiSq C i u := by
    have e : ∑ i ∈ res G C, H4n N i * phiSq C i u
        = 1 / N.υL * (∑ i ∈ s1, phiSq C i u) + 1 / N.υH * ∑ i ∈ s2, phiSq C i u := by
      rw [← Finset.sum_filter_add_sum_filter_not (res G C) (fun j => |j.1| ≤ (N.N : ℤ))
        (fun i => H4n N i * phiSq C i u), Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [H4n, if_neg (not_lt.2 (Finset.mem_filter.1 hi).2)]
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [H4n, if_pos (not_le.1 (Finset.mem_filter.1 hi).2)]
    simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum] at e ⊢
    rw [e]
    ring
  have QV : ∑ i ∈ res G C, N.υf i * N.δf i ^ 2 * (∫ x, ‖hat U.v i x‖ ^ 2 ∂C.K.mu)
      = ∑ i ∈ res G C, N.υf i * N.δf i ^ 2 * uv i := rfl
  -- the sum
  have DWa := neg_abs_le
    (∫ p, ⟪vcross (vconj (d2W p)) (trig s1 φ p), curl (U.s p)⟫_ℂ ∂muT C.K.set).re
  have DOa := neg_abs_le
    (∫ p, ⟪vcross (trig s1 φ p) (vconj (d2O p)), U.v p⟫_ℂ ∂muT C.K.set).re
  have eW : (∑ i ∈ s1, phiSq C i u) / (2 * N.υL) = 1 / N.υL * (∑ i ∈ s1, phiSq C i u) / 2 := by ring
  have eH : gg' N = κ9 * N.eG' := rfl
  rw [QX, QR', QU, QP, QV, PXX, PXR, ER_eq]
  rw [eH]
  linear_combination A1 + B1 + 2 * B2 + C1 + D2 + DW + DO + 2 * DWa + 2 * DOa + E1

end Common.CellForm

#print axioms Common.CellForm.model_errors
