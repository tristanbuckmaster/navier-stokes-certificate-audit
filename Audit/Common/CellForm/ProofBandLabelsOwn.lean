import Audit.Common.CellForm.Statements
import Audit.Common.CellForm.HelpProjection
import Audit.Common.CellForm.HelpAlgebra
import Audit.Common.CellForm.HelpParseval
import Audit.Common.CellForm.ProofBandLabelsCont

/-!
# Helpers for `band_labels`: the own terms of one band label

The own terms minus the charges are at least `r_low Λ_b ‖s_b‖²`.
-/

namespace Common.CellForm.BandP

open MeasureTheory Set Matrix Finset Common.CellForm.BandCont
open scoped ComplexConjugate InnerProductSpace ENNReal

noncomputable section

/-- The inequality of step 9 at one point, in real numbers. -/
lemma band_point {e eω Tω Ts Tv h e0 aω as av cω cs cv γl lam g0 g1 κ ℓ s o vv gs gc K r Λ : ℝ}
    (he : 0 ≤ e) (heh : e ≤ h) (heω : 0 ≤ eω) (he0 : eω ≤ e0) (hav : Tv ≤ av)
    (hw : Tω * o ^ 2 + Ts * s ^ 2 ≤ aω * o ^ 2 + as * s ^ 2)
    (hK : 2 ≤ K) (hr : 0 < r) (hgs : (K - 2) ^ 2 * s ^ 2 ≤ r ^ 2 * gs) (hgc : (K - 1) ^ 2 * o ^ 2 ≤ r ^ 2 * gc)
    (hv : (K - 1) * vv ≤ r * s) (ho : o ^ 2 ≤ 2 * s ^ 2) (hs : 0 ≤ s) (hvv : 0 ≤ vv) (hκg : 0 ≤ κ * g0)
    (hΛ : Λ ≤ e * (K - 2) ^ 2 / r ^ 2 + (Ts - cs - γl) - κ * g1 * ℓ / 2
      - 2 * max 0 (lam - (Tω - cω) - eω * (K - 1) ^ 2 / r ^ 2) - κ * g0 * r / (K - 1)
      - max 0 (κ * g1 / ℓ / 2 - (Tv - cv)) * r ^ 2 / (K - 1) ^ 2) :
    Λ * s ^ 2 ≤ (h * gs + e0 * gc + aω * o ^ 2 + as * s ^ 2 + av * vv ^ 2)
      - (cω * o ^ 2 + cs * s ^ 2 + cv * vv ^ 2) - γl * s ^ 2
      - (lam * o ^ 2 + κ * g1 / 2 * (ℓ * s ^ 2 + vv ^ 2 / ℓ) + κ * g0 * s * vv) := by
  have hK1 : 0 < K - 1 := by linarith
  have hr2 : 0 < r ^ 2 := by positivity
  have a1 : (K - 2) ^ 2 / r ^ 2 * s ^ 2 ≤ gs := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hr2]; linarith
  have a2 : (K - 1) ^ 2 / r ^ 2 * o ^ 2 ≤ gc := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hr2]; linarith
  have t1 : e * ((K - 2) ^ 2 / r ^ 2 * s ^ 2) ≤ h * gs := mul_le_mul heh a1 (by positivity) (he.trans heh)
  have t2 : eω * ((K - 1) ^ 2 / r ^ 2 * o ^ 2) ≤ e0 * gc := mul_le_mul he0 a2 (by positivity) (heω.trans he0)
  have a3 : vv ≤ r * s / (K - 1) := by rw [le_div_iff₀ hK1]; linarith
  have a4 : vv ^ 2 ≤ (r * s / (K - 1)) ^ 2 := pow_le_pow_left₀ hvv a3 2
  have t9 := mul_le_mul_of_nonneg_right hΛ (sq_nonneg s)
  have M0 : 0 ≤ max 0 (lam - (Tω - cω) - eω * (K - 1) ^ 2 / r ^ 2) := le_max_left _ _
  have M1 : lam - (Tω - cω) - eω * (K - 1) ^ 2 / r ^ 2
      ≤ max 0 (lam - (Tω - cω) - eω * (K - 1) ^ 2 / r ^ 2) := le_max_right _ _
  have N0 : 0 ≤ max 0 (κ * g1 / ℓ / 2 - (Tv - cv)) := le_max_left _ _
  have N1 : κ * g1 / ℓ / 2 - (Tv - cv) ≤ max 0 (κ * g1 / ℓ / 2 - (Tv - cv)) := le_max_right _ _
  generalize max 0 (lam - (Tω - cω) - eω * (K - 1) ^ 2 / r ^ 2) = M at M0 M1 t9
  generalize hN : max 0 (κ * g1 / ℓ / 2 - (Tv - cv)) = M' at N0 N1 t9
  have t3 : M * o ^ 2 ≤ M * (2 * s ^ 2) := mul_le_mul_of_nonneg_left ho M0
  have t4 := mul_le_mul_of_nonneg_right M1 (sq_nonneg o)
  have t5 : M' * vv ^ 2 ≤ M' * (r * s / (K - 1)) ^ 2 := mul_le_mul_of_nonneg_left a4 N0
  have t6 := mul_le_mul_of_nonneg_right N1 (sq_nonneg vv)
  have t7 : κ * g0 * s * vv ≤ κ * g0 * s * (r * s / (K - 1)) :=
    mul_le_mul_of_nonneg_left a3 (mul_nonneg hκg hs)
  have t8 : Tv * vv ^ 2 ≤ av * vv ^ 2 := mul_le_mul_of_nonneg_right hav (sq_nonneg _)
  have e1 : κ * g1 / 2 * (ℓ * s ^ 2 + vv ^ 2 / ℓ) = κ * g1 * ℓ / 2 * s ^ 2 + κ * g1 / ℓ / 2 * vv ^ 2 := by ring
  have f1 : e * (K - 2) ^ 2 / r ^ 2 * s ^ 2 = e * ((K - 2) ^ 2 / r ^ 2 * s ^ 2) := by ring
  have f2 : eω * (K - 1) ^ 2 / r ^ 2 * o ^ 2 = eω * ((K - 1) ^ 2 / r ^ 2 * o ^ 2) := by ring
  have f3 : M' * r ^ 2 / (K - 1) ^ 2 * s ^ 2 = M' * (r * s / (K - 1)) ^ 2 := by
    rw [div_pow]; ring
  have f4 : κ * g0 * r / (K - 1) * s ^ 2 = κ * g0 * s * (r * s / (K - 1)) := by ring
  have t10 : Λ * s ^ 2 ≤ e * ((K - 2) ^ 2 / r ^ 2 * s ^ 2) + (Ts - cs - γl) * s ^ 2 - κ * g1 * ℓ / 2 * s ^ 2
      - 2 * M * s ^ 2 - κ * g0 * s * (r * s / (K - 1)) - M' * (r * s / (K - 1)) ^ 2 := by
    refine t9.trans_eq ?_
    rw [← f1, ← f3, ← f4]; ring
  have t11 : (lam - (Tω - cω)) * o ^ 2 - eω * ((K - 1) ^ 2 / r ^ 2 * o ^ 2) ≤ M * o ^ 2 := by
    refine le_trans (le_of_eq ?_) t4
    rw [← f2]; ring
  rw [e1]
  linarith

variable {G : Globals} {C : CellSpec} {N : Num G C} {U : Fld} {P : Profile} {Mo : Model}

/-- The own terms of one band label, minus its charges, are at least `r_low Λ_b ‖s_b‖²`. -/
lemma band_own (hs : Standing N U P Mo) (h2 : H2 N Mo) (h10 : H10 N Mo) (hκ : 0 ≤ N.κ7) (hg0 : 0 ≤ N.g0)
    {b : Label} (hb : b ∈ band G C Mo) :
    C.K.rlow * N.Λb b * nsq C.K (hat U.s b)
      ≤ (∫ x, ownDens G.w U b x ∂C.K.mu) - Qc C.K (chU N b) (lab U.pair b)
        - N.γo * low N b * (∫ x, ‖hat U.s b x‖ ^ 2 ∂C.K.mu) - Qc C.K (chR N b) (lab U.pair b)
        - restCell N (lab U.pair b) := by
  have h0 := hs.box.r_nonneg
  have hr2 : 0 < C.K.r₂ := lt_of_le_of_lt h0 hs.box.r_lt
  obtain ⟨hk, hΛ0, hΛ⟩ := h10 b hb
  have hUs : MemLp (hat U.s b) 2 C.K.mu := Pars.memLp_hat hs.field.s2 b
  have hUv : MemLp (hat U.v b) 2 C.K.mu := Pars.memLp_hat hs.field.v2 b
  have hUsν : MemLp (hat U.s b) 2 C.K.nu := Proj.memLp_nu_of_mu h0 hUs
  have mcurl : MemLp (fun x => curl (hat U.s b x)) 2 C.K.mu := Pars.memLp_lin curl hUs
  have iown : Integrable (ownDens G.w U b) C.K.mu :=
    (Pars.intSum_ownDens hs.weights hs.field.v2 hs.field.s2 hs.field.sr2 hs.field.st2 hs.field.sz2).1 b
  have io : Integrable (fun x => ‖curl (hat U.s b x)‖ ^ 2) C.K.mu :=
    (memLp_two_iff_integrable_sq_norm mcurl.1).1 mcurl
  have is : Integrable (fun x => ‖hat U.s b x‖ ^ 2) C.K.mu := (memLp_two_iff_integrable_sq_norm hUs.1).1 hUs
  have iv : Integrable (fun x => ‖hat U.v b x‖ ^ 2) C.K.mu := (memLp_two_iff_integrable_sq_norm hUv.1).1 hUv
  have isv : Integrable (fun x => ‖hat U.s b x‖ * ‖hat U.v b x‖) C.K.mu := Pars.integrable_norm_mul hUs hUv
  have irest : Integrable (restDens (fun _ => N.lam) (fun _ => N.g0) (fun _ => N.g1) N.κ7 N.ℓ (lab U.pair b))
      C.K.mu := by
    have h : Integrable (fun x => N.lam * ‖curl (hat U.s b x)‖ ^ 2
        + N.κ7 * N.g1 / 2 * (N.ℓ * ‖hat U.s b x‖ ^ 2 + ‖hat U.v b x‖ ^ 2 / N.ℓ)
        + N.κ7 * N.g0 * (‖hat U.s b x‖ * ‖hat U.v b x‖)) C.K.mu :=
      ((io.const_mul _).add (((is.const_mul _).add (iv.div_const _)).const_mul _)).add (isv.const_mul _)
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    show _ = N.lam * ‖curl (hat U.s b x)‖ ^ 2
        + N.κ7 * N.g1 / 2 * (N.ℓ * ‖hat U.s b x‖ ^ 2 + ‖hat U.v b x‖ ^ 2 / N.ℓ)
        + N.κ7 * N.g0 * ‖hat U.s b x‖ * ‖hat U.v b x‖
    ring
  set cω := (chU N b).1 + (chR N b).1 with hcω
  set cs := (chR N b).2.1 with hcs
  set cv := (chU N b).2.2 + (chR N b).2.2 with hcv
  have e1 : aω1 N b = N.Tω b - cω := by simp only [hcω, aω1, chU, chR]; ring
  have e2 : aS1 N b = N.Ts b - cs - N.γo * low N b := by simp only [hcs, aS1, chR]
  have e3 : aV1 N b = N.Tv b - cv := by simp only [hcv, aV1, chU, chR]; ring
  have hpt : ∀ᵐ x ∂C.K.mu, N.Λb b * ‖hat U.s b x‖ ^ 2
      ≤ ownDens G.w U b x
        - (cω * ‖curl (hat U.s b x)‖ ^ 2 + cs * ‖hat U.s b x‖ ^ 2 + cv * ‖hat U.v b x‖ ^ 2)
        - N.γo * low N b * ‖hat U.s b x‖ ^ 2
        - restDens (fun _ => N.lam) (fun _ => N.g0) (fun _ => N.g1) N.κ7 N.ℓ (lab U.pair b) x := by
    filter_upwards [h2 b (mem_union_right _ hb), Proj.ae_mu_mem C.K, hs.field.dtheta_v b,
      hs.field.dtheta_s b] with x hw hx hdv hds
    obtain ⟨⟨he, heh⟩, ⟨heω, he0⟩, hav, hws⟩ := hw
    have hx0 : 0 ≤ x.1 := h0.trans hx.1.1
    have hx2 : x.1 ≤ C.K.r₂ := hx.1.2
    have hK : (2 : ℝ) ≤ |(kOf G.m b : ℝ)| := by exact_mod_cast hk
    have hgs : (|(kOf G.m b : ℝ)| - 2) ^ 2 * ‖hat U.s b x‖ ^ 2 ≤ C.K.r₂ ^ 2 * gradSq U b x := by
      have n := norm_Nfam_ge (kOf G.m b) (hat U.s b x)
      rw [max_eq_left (by linarith), ← hds, norm_smul, Real.norm_of_nonneg hx0] at n
      have n' := n.trans (mul_le_mul_of_nonneg_right hx2 (norm_nonneg _))
      have n2 := pow_le_pow_left₀ (mul_nonneg (by linarith) (norm_nonneg _)) n' 2
      rw [mul_pow, mul_pow] at n2
      refine n2.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
      unfold gradSq
      nlinarith [sq_nonneg ‖hat U.sr b x‖, sq_nonneg ‖hat U.sz b x‖]
    have hgc : (|(kOf G.m b : ℝ)| - 1) ^ 2 * ‖curl (hat U.s b x)‖ ^ 2 ≤ C.K.r₂ ^ 2 * gradCurlSq U b x := by
      have n := norm_Nvec_ge (kOf G.m b) (curl (hat U.s b x))
      rw [← Alg.curl_Nfam, ← hds, LinearMap.map_smul_of_tower, norm_smul, Real.norm_of_nonneg hx0] at n
      have n' := n.trans (mul_le_mul_of_nonneg_right hx2 (norm_nonneg _))
      have n2 := pow_le_pow_left₀ (mul_nonneg (by linarith) (norm_nonneg _)) n' 2
      rw [mul_pow, mul_pow] at n2
      refine n2.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
      unfold gradCurlSq
      nlinarith [sq_nonneg ‖curl (hat U.sr b x)‖, sq_nonneg ‖curl (hat U.sz b x)‖]
    have hv : (|(kOf G.m b : ℝ)| - 1) * ‖hat U.v b x‖ ≤ C.K.r₂ * ‖hat U.s b x‖ := by
      have n := Alg.norm_le_of_dtheta hdv
      rw [abs_of_nonneg hx0] at n
      exact n.trans (mul_le_mul_of_nonneg_right hx2 (norm_nonneg _))
    have hW := hΛ
    unfold Wband at hW
    simp only [e1, e2, e3] at hW
    exact band_point (h := G.w.h0 b x) (e0 := G.w.e0 b x) (aω := G.w.aω0 b x) (as := G.w.as0 b x)
      (av := G.w.av0 b x) (gs := gradSq U b x) (gc := gradCurlSq U b x) he.le heh heω he0 hav
      (hws (hat U.s b x)) hK hr2 hgs hgc hv (norm_curl_sq_le _) (norm_nonneg _) (norm_nonneg _)
      (mul_nonneg hκ hg0) hW
  have j1 : Integrable (fun x => cω * ‖curl (hat U.s b x)‖ ^ 2 + cs * ‖hat U.s b x‖ ^ 2) C.K.mu :=
    (io.const_mul cω).add (is.const_mul cs)
  have j2 : Integrable (fun x => cω * ‖curl (hat U.s b x)‖ ^ 2 + cs * ‖hat U.s b x‖ ^ 2
      + cv * ‖hat U.v b x‖ ^ 2) C.K.mu := j1.add (iv.const_mul cv)
  have j3 : Integrable (fun x => ownDens G.w U b x - (cω * ‖curl (hat U.s b x)‖ ^ 2 + cs * ‖hat U.s b x‖ ^ 2
      + cv * ‖hat U.v b x‖ ^ 2)) C.K.mu := iown.sub j2
  have j4 : Integrable (fun x => ownDens G.w U b x - (cω * ‖curl (hat U.s b x)‖ ^ 2 + cs * ‖hat U.s b x‖ ^ 2
      + cv * ‖hat U.v b x‖ ^ 2) - N.γo * low N b * ‖hat U.s b x‖ ^ 2) C.K.mu := j3.sub (is.const_mul _)
  have j5 : Integrable (fun x => ownDens G.w U b x - (cω * ‖curl (hat U.s b x)‖ ^ 2 + cs * ‖hat U.s b x‖ ^ 2
      + cv * ‖hat U.v b x‖ ^ 2) - N.γo * low N b * ‖hat U.s b x‖ ^ 2
      - restDens (fun _ => N.lam) (fun _ => N.g0) (fun _ => N.g1) N.κ7 N.ℓ (lab U.pair b) x) C.K.mu :=
    j4.sub irest
  have hint := integral_mono_ae (is.const_mul (N.Λb b)) j5 hpt
  rw [integral_sub j4 irest, integral_sub j3 (is.const_mul _), integral_sub iown j2,
    integral_add j1 (iv.const_mul cv), integral_add (io.const_mul cω) (is.const_mul cs)] at hint
  simp only [integral_const_mul] at hint
  have qU : Qc C.K (chU N b) (lab U.pair b)
      = (chU N b).1 * (∫ x, ‖curl (hat U.s b x)‖ ^ 2 ∂C.K.mu) + (chU N b).2.1 * (∫ x, ‖hat U.s b x‖ ^ 2 ∂C.K.mu)
        + (chU N b).2.2 * (∫ x, ‖hat U.v b x‖ ^ 2 ∂C.K.mu) := Pars.Qc_eq C.K (chU N b) hUs hUv
  have qR : Qc C.K (chR N b) (lab U.pair b)
      = (chR N b).1 * (∫ x, ‖curl (hat U.s b x)‖ ^ 2 ∂C.K.mu) + (chR N b).2.1 * (∫ x, ‖hat U.s b x‖ ^ 2 ∂C.K.mu)
        + (chR N b).2.2 * (∫ x, ‖hat U.v b x‖ ^ 2 ∂C.K.mu) := Pars.Qc_eq C.K (chR N b) hUs hUv
  have z : (chU N b).2.1 = 0 := rfl
  have hrest : restCell N (lab U.pair b)
      = ∫ x, restDens (fun _ => N.lam) (fun _ => N.g0) (fun _ => N.g1) N.κ7 N.ℓ (lab U.pair b) x ∂C.K.mu := rfl
  have hlow := mul_le_mul_of_nonneg_left (Proj.rlow_mul_nsq_le h0 hUsν) hΛ0.le
  rw [qU, qR, z, hrest]
  have ew : C.K.rlow * N.Λb b * nsq C.K (hat U.s b) = N.Λb b * (C.K.rlow * nsq C.K (hat U.s b)) := by ring
  rw [ew]
  refine hlow.trans (hint.trans_eq ?_)
  rw [hcω, hcv]
  ring

end

end Common.CellForm.BandP
