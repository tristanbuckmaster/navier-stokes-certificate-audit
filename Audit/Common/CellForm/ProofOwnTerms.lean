import Audit.Common.CellForm.Statements
import Audit.Common.CellForm.HelpProjection
import Audit.Common.CellForm.HelpParseval

/-!
# `Common/CellForm.md`, steps 0 and 5: `own_terms`

The own terms of a resolved label `j` pay for its charges and for the rest `Y_j + U_j^⊥`.

Order of the proof. `own_lower`: (H2) and the line for `a` of (H6) turn the own terms, minus the charges on the whole
`U_j`, into the two gradient energies and `q[a](U_j, U_j)`. Then `U_j = X_j + R` with `R = Y_j + U_j^⊥`.
`rest_lower` bounds what is charged to `R`. `budget` is the last line, with pure numbers.
-/

namespace Common.CellForm.OwnTerms

open MeasureTheory Set Matrix Finset Common.CellForm.Proj
open scoped ComplexConjugate InnerProductSpace ENNReal

noncomputable section

/-! ## The cell has positive measure -/

lemma mu_ne_zero (K : Rect) (h0 : 0 ≤ K.r₁) (hr : K.r₁ < K.r₂) (hz : K.z₁ < K.z₂) : K.mu ≠ 0 := by
  intro h
  unfold Rect.mu muA at h
  rw [withDensity_eq_zero_iff (measurable_fst.ennreal_ofReal.aemeasurable)] at h
  have h1 : ∀ᵐ x ∂volume.restrict K.set, x.1 ≤ 0 := h.mono fun x hx => by
    simpa [ENNReal.ofReal_eq_zero] using hx
  have h2 : (volume.restrict K.set) (Ioo K.r₁ K.r₂ ×ˢ Ioo K.z₁ K.z₂) = 0 := by
    rw [ae_iff] at h1
    refine measure_mono_null (fun x hx => ?_) h1
    exact not_le.2 (h0.trans_lt hx.1.1)
  have h3 : Ioo K.r₁ K.r₂ ×ˢ Ioo K.z₁ K.z₂ ⊆ K.set := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  rw [Measure.restrict_eq_self _ h3, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
    Real.volume_Ioo, mul_eq_zero, ENNReal.ofReal_eq_zero, ENNReal.ofReal_eq_zero] at h2
  rcases h2 with h2 | h2 <;> linarith

/-! ## `q[c]` as an integral, and its bilinearity -/

/-- The integrand of `q[c](F, H)`. -/
def qd (c : ℝ × ℝ × ℝ) (F H : Pair Pos) (x : Pos) : ℝ :=
  c.1 * (⟪curl (F.s x), curl (H.s x)⟫_ℂ).re + c.2.1 * (⟪F.s x, H.s x⟫_ℂ).re
    + c.2.2 * (⟪F.v x, H.v x⟫_ℂ).re

/-- Both functions of the pair are square-integrable for `∫_K`. -/
structure L2 (K : Rect) (F : Pair Pos) : Prop where
  s : MemLp F.s 2 K.mu
  v : MemLp F.v 2 K.mu

lemma L2.add {K : Rect} {F H : Pair Pos} (hF : L2 K F) (hH : L2 K H) : L2 K (F + H) :=
  ⟨MemLp.add hF.s hH.s, MemLp.add hF.v hH.v⟩

lemma integrable_re_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {μ : Measure Pos}
    {f g : Pos → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : Integrable (fun x => (⟪f x, g x⟫_ℂ).re) μ :=
  Complex.reCLM.integrable_comp (integrable_inner hf hg)

lemma integrable_sq {E : Type*} [NormedAddCommGroup E] {μ : Measure Pos} {f : Pos → E} (hf : MemLp f 2 μ) :
    Integrable (fun x => ‖f x‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm hf.1).1 hf

lemma integrable_qd {K : Rect} (c : ℝ × ℝ × ℝ) {F H : Pair Pos} (hF : L2 K F) (hH : L2 K H) :
    Integrable (qd c F H) K.mu :=
  (((integrable_re_inner (memLp_curl hF.s) (memLp_curl hH.s)).const_mul c.1).add
    ((integrable_re_inner hF.s hH.s).const_mul c.2.1)).add ((integrable_re_inner hF.v hH.v).const_mul c.2.2)

lemma qc_qd (K : Rect) (c : ℝ × ℝ × ℝ) (F H : Pair Pos) : qc K c F H = ∫ x, qd c F H x ∂K.mu := rfl

lemma qd_self (c : ℝ × ℝ × ℝ) (F : Pair Pos) (x : Pos) :
    qd c F F x = c.1 * ‖curl (F.s x)‖ ^ 2 + c.2.1 * ‖F.s x‖ ^ 2 + c.2.2 * ‖F.v x‖ ^ 2 :=
  Common.CellForm.Pars.qc_self_integrand c F x

lemma re_inner_add_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (a b : E) :
    (⟪a + b, a + b⟫_ℂ).re = (⟪a, a⟫_ℂ).re + 2 * (⟪a, b⟫_ℂ).re + (⟪b, b⟫_ℂ).re := by
  have h : (⟪b, a⟫_ℂ).re = (⟪a, b⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) b a
  rw [inner_add_left, inner_add_right, inner_add_right]
  simp only [Complex.add_re]
  rw [h]; ring

lemma qc_add_add {K : Rect} (c : ℝ × ℝ × ℝ) {F H : Pair Pos} (hF : L2 K F) (hH : L2 K H) :
    qc K c (F + H) (F + H) = qc K c F F + 2 * qc K c F H + qc K c H H := by
  have i1 := integrable_qd c hF hF
  have i2 := (integrable_qd c hF hH).const_mul 2
  have i3 := integrable_qd c hH hH
  have i12 : Integrable (fun x => qd c F F x + 2 * qd c F H x) K.mu := i1.add i2
  simp only [qc_qd]
  rw [← integral_const_mul, ← integral_add i1 i2, ← integral_add i12 i3]
  congr 1; funext x
  have es : (F + H).s x = F.s x + H.s x := rfl
  have ev : (F + H).v x = F.v x + H.v x := rfl
  simp only [qd, es, ev, map_add, re_inner_add_add]
  ring

lemma qc_add_right {K : Rect} (c : ℝ × ℝ × ℝ) {F H J : Pair Pos} (hF : L2 K F) (hH : L2 K H) (hJ : L2 K J) :
    qc K c F (H + J) = qc K c F H + qc K c F J := by
  simp only [qc_qd]
  rw [← integral_add (integrable_qd c hF hH) (integrable_qd c hF hJ)]
  congr 1; funext x
  have es : (H + J).s x = H.s x + J.s x := rfl
  have ev : (H + J).v x = H.v x + J.v x := rfl
  simp only [qd, es, ev, map_add, inner_add_right, Complex.add_re]
  ring

/-! ## What is charged to the rest -/

/-- `q[a](R, R) − Q[d](R) − Rest(R)` is at least minus three weighted squares. Any signs, but `κg₀ ≥ 0`. -/
lemma rest_lower {K : Rect} {R : Pair Pos} (hR : L2 K R) (a d : ℝ × ℝ × ℝ) (lam g0 g1 κ ℓ : ℝ) (hℓ : 0 < ℓ)
    (hκ : 0 ≤ κ * g0) :
    -((∫ x, (lam - (a.1 - d.1)) * ‖curl (R.s x)‖ ^ 2 ∂K.mu)
        + (∫ x, (κ * (g0 + g1) * ℓ / 2 - (a.2.1 - d.2.1)) * ‖R.s x‖ ^ 2 ∂K.mu)
        + (∫ x, (κ * (g0 + g1) / ℓ / 2 - (a.2.2 - d.2.2)) * ‖R.v x‖ ^ 2 ∂K.mu))
      ≤ qc K a R R - Qc K d R - restW K (fun _ => lam) (fun _ => g0) (fun _ => g1) κ ℓ R := by
  have hc : MemLp (fun x => curl (R.s x)) 2 K.mu := memLp_curl hR.s
  have j1 : Integrable (fun x => (lam - (a.1 - d.1)) * ‖curl (R.s x)‖ ^ 2) K.mu := (integrable_sq hc).const_mul _
  have j2 : Integrable (fun x => (κ * (g0 + g1) * ℓ / 2 - (a.2.1 - d.2.1)) * ‖R.s x‖ ^ 2) K.mu :=
    (integrable_sq hR.s).const_mul _
  have j3 : Integrable (fun x => (κ * (g0 + g1) / ℓ / 2 - (a.2.2 - d.2.2)) * ‖R.v x‖ ^ 2) K.mu :=
    (integrable_sq hR.v).const_mul _
  have hsv : Integrable (fun x => ‖R.s x‖ * ‖R.v x‖) K.mu := hR.s.norm.integrable_mul hR.v.norm
  have hrest : Integrable (restDens (fun _ => lam) (fun _ => g0) (fun _ => g1) κ ℓ R) K.mu := by
    have h := (((integrable_sq hc).const_mul lam).add
      ((((integrable_sq hR.s).const_mul ℓ).add ((integrable_sq hR.v).div_const ℓ)).const_mul (κ * g1 / 2))).add
      (hsv.const_mul (κ * g0))
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [restDens, Pi.add_apply]
    ring
  have iA := integrable_qd a hR hR
  have iD := integrable_qd d hR hR
  have iAD : Integrable (fun x => qd a R R x - qd d R R x) K.mu := iA.sub iD
  have i : Integrable (fun x => qd a R R x - qd d R R x
      - restDens (fun _ => lam) (fun _ => g0) (fun _ => g1) κ ℓ R x) K.mu := iAD.sub hrest
  have j12 : Integrable (fun x => (lam - (a.1 - d.1)) * ‖curl (R.s x)‖ ^ 2
      + (κ * (g0 + g1) * ℓ / 2 - (a.2.1 - d.2.1)) * ‖R.s x‖ ^ 2) K.mu := j1.add j2
  have j : Integrable (fun x => (lam - (a.1 - d.1)) * ‖curl (R.s x)‖ ^ 2
      + (κ * (g0 + g1) * ℓ / 2 - (a.2.1 - d.2.1)) * ‖R.s x‖ ^ 2
      + (κ * (g0 + g1) / ℓ / 2 - (a.2.2 - d.2.2)) * ‖R.v x‖ ^ 2) K.mu := j12.add j3
  unfold Qc restW
  rw [qc_qd, qc_qd, ← integral_sub iA iD, ← integral_sub iAD hrest, ← integral_add j1 j2,
    ← integral_add j12 j3, ← integral_neg]
  refine integral_mono j.neg i fun x => ?_
  simp only [qd_self, restDens]
  set p := ‖curl (R.s x)‖
  set s := ‖R.s x‖
  set v := ‖R.v x‖
  have hy : 2 * (s * v) ≤ ℓ * s ^ 2 + v ^ 2 / ℓ := by
    have e : ℓ * s ^ 2 + v ^ 2 / ℓ - 2 * (s * v) = (ℓ * s - v) ^ 2 / ℓ := by
      field_simp
      ring
    have h0 : 0 ≤ (ℓ * s - v) ^ 2 / ℓ := by positivity
    linarith
  have h1 : κ * g0 * (2 * (s * v)) ≤ κ * g0 * (ℓ * s ^ 2 + v ^ 2 / ℓ) := mul_le_mul_of_nonneg_left hy hκ
  have e : (a.1 * p ^ 2 + a.2.1 * s ^ 2 + a.2.2 * v ^ 2 - (d.1 * p ^ 2 + d.2.1 * s ^ 2 + d.2.2 * v ^ 2)
        - (lam * p ^ 2 + κ * g1 / 2 * (ℓ * s ^ 2 + v ^ 2 / ℓ) + κ * g0 * s * v))
      - -((lam - (a.1 - d.1)) * p ^ 2 + (κ * (g0 + g1) * ℓ / 2 - (a.2.1 - d.2.1)) * s ^ 2
        + (κ * (g0 + g1) / ℓ / 2 - (a.2.2 - d.2.2)) * v ^ 2)
      = (κ * g0 * (ℓ * s ^ 2 + v ^ 2 / ℓ) - κ * g0 * (2 * (s * v))) / 2 := by
    ring
  linarith

/-! ## The last line, with pure numbers -/

lemma qf_comb {n : Type*} [Fintype n] (M₁ M₂ M₃ : Matrix n n ℂ) (a b c : ℝ) (v : n → ℂ) :
    qf ((a : ℂ) • M₁ + (b : ℂ) • M₂ - (c : ℂ) • M₃) v = a * qf M₁ v + b * qf M₂ v - c * qf M₃ v := by
  unfold qf
  simp only [sub_mulVec, add_mulVec, smul_mulVec, dotProduct_sub, dotProduct_add, dotProduct_smul,
    smul_eq_mul, Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul]

/-- The display with `𝓣` and (4). `S, V, W` are `‖s^⊥‖², ‖v^⊥‖², ‖ω^⊥‖²`. -/
lemma budget {e eω qE qW qT S V W Lm LmW LmV Mω Ms Mv Aω As Av avK βs βv ls lv γ Yω Ys Yv : ℝ}
    (hS : 0 ≤ S) (hV : 0 ≤ V) (hW : 0 ≤ W) (hWS : W ≤ 2 * S) (hYω : 0 ≤ Yω) (hYs : 0 ≤ Ys) (hYv : 0 ≤ Yv)
    (hω : Mω ≤ Aω) (hs : Ms ≤ As) (hv : Mv ≤ Av) (hK : max 0 (Av + βv + lv) ≤ avK)
    (hlast : As + 2 * max 0 (Mω - eω * LmW) + βs + ls + γ + avK / LmV ≤ e * Lm)
    (hlow : V ≤ qT + S / LmV) :
    e * qE + eω * qW - avK * qT - Aω * Yω - As * Ys - Av * Yv + (βs + ls + γ) * S + (βv + lv) * V
      ≤ e * (qE + Lm * S) + eω * (qW + LmW * W) - (Mω * (Yω + W) + Ms * (Ys + S) + Mv * (Yv + V)) := by
  have hK0 : 0 ≤ avK := le_trans (le_max_left _ _) hK
  have hK1 : Av + βv + lv ≤ avK := le_trans (le_max_right _ _) hK
  have h1 := mul_le_mul_of_nonneg_right hω hYω
  have h2 := mul_le_mul_of_nonneg_right hs hYs
  have h3 := mul_le_mul_of_nonneg_right hv hYv
  have h4 := mul_le_mul_of_nonneg_right hs hS
  have h5 := mul_le_mul_of_nonneg_right hv hV
  have h6 : (Mω - eω * LmW) * W ≤ max 0 (Mω - eω * LmW) * (2 * S) :=
    le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hW)
      (mul_le_mul_of_nonneg_left hWS (le_max_left _ _))
  have h7 := mul_le_mul_of_nonneg_left hlow hK0
  have e7 : avK * (qT + S / LmV) = avK * qT + avK / LmV * S := by ring
  have h8 := mul_le_mul_of_nonneg_right hK1 hV
  have h9 := mul_le_mul_of_nonneg_right hlast hS
  linarith

end

end Common.CellForm.OwnTerms

namespace Common.CellForm

open MeasureTheory Set Matrix Finset Common.CellForm.Proj Common.CellForm.OwnTerms
open scoped ComplexConjugate InnerProductSpace

/-- **Steps 0 and 5.** -/
theorem own_terms : own_terms_statement := by
  intro G C N U P Mo hst t hco hen h2 h6 h7 hℓ hκ hg0 j hj
  have hb : CellBasis C.K N.bas := CellBasis.of_box hst.box
  have h0 : 0 ≤ C.K.r₁ := hst.box.r_nonneg
  have hQ : 1 ≤ N.Q := one_le_Q hst.box
  -- the functions of the field
  have ms : MemLp (hat U.s j) 2 C.K.mu := Pars.memLp_hat hst.field.s2 j
  have mv : MemLp (hat U.v j) 2 C.K.mu := Pars.memLp_hat hst.field.v2 j
  have msr : MemLp (hat U.sr j) 2 C.K.mu := Pars.memLp_hat hst.field.sr2 j
  have mst : MemLp (hat U.st j) 2 C.K.mu := Pars.memLp_hat hst.field.st2 j
  have msz : MemLp (hat U.sz j) 2 C.K.mu := Pars.memLp_hat hst.field.sz2 j
  have nus : MemLp (hat U.s j) 2 C.K.nu := memLp_nu_of_mu h0 ms
  have nuv : MemLp (hat U.v j) 2 C.K.nu := memLp_nu_of_mu h0 mv
  have iown : Integrable (ownDens G.w U j) C.K.mu :=
    (Pars.intSum_ownDens hst.weights hst.field.v2 hst.field.s2 hst.field.sr2 hst.field.st2 hst.field.sz2).1 j
  have igrad : Integrable (gradSq U j) C.K.mu :=
    ((integrable_sq msr).add (integrable_sq mst)).add (integrable_sq msz)
  have igradc : Integrable (gradCurlSq U j) C.K.mu :=
    ((integrable_sq (memLp_curl msr)).add (integrable_sq (memLp_curl mst))).add (integrable_sq (memLp_curl msz))
  -- the pairs `X_j`, `Y_j`, `U_j^⊥`
  set X : Pair Pos := Xp N (wof N t) j with hXd
  set Y : Pair Pos := Yp N (yof N t) j with hYd
  set Pp' : Pair Pos := perpPair N U j with hPd
  have lX : L2 C.K X := ⟨memLp_mu_of_nu (memLp_sT _ j _), memLp_mu_of_nu (memLp_vT _ j _)⟩
  have lY : L2 C.K Y := ⟨memLp_mu_of_nu (memLp_sT _ j _), memLp_mu_of_nu (memLp_vT _ j _)⟩
  have pns : MemLp Pp'.s 2 C.K.nu := memLp_perpPair_s nus
  have pnv : MemLp Pp'.v 2 C.K.nu := memLp_perpPair_v nuv
  have lP : L2 C.K Pp' := ⟨memLp_mu_of_nu pns, memLp_mu_of_nu pnv⟩
  have lR : L2 C.K (Y + Pp') := lY.add lP
  have hU : lab U.pair j = X + (Y + Pp') := by
    have es : hat U.s j = fun x => X.s x + (Y.s x + Pp'.s x) := by
      funext x
      rw [hat_s_eq hco hj x, Tp_s_eq, ← hXd, ← hYd, ← hPd]
      abel
    have ev : hat U.v j = fun x => X.v x + (Y.v x + Pp'.v x) := by
      funext x
      rw [hat_v_eq hQ hco hj x, Tp_v_eq, ← hXd, ← hYd, ← hPd]
      abel
    show (⟨hat U.s j, hat U.v j⟩ : Pair Pos) = ⟨_, _⟩
    rw [es, ev]
    rfl
  have lU : L2 C.K (lab U.pair j) := ⟨ms, mv⟩
  -- the weights
  have h2j := h2 j (Finset.mem_union_left _ hj)
  have : (ae C.K.mu).NeBot := ae_neBot.2 (mu_ne_zero C.K h0 hst.box.r_lt hst.box.z_lt)
  obtain ⟨x0, hx0⟩ := h2j.exists
  have he : 0 ≤ N.e j := hx0.1.1.le
  have heω : 0 ≤ N.eω j := hx0.2.1.1
  obtain ⟨h6ω, h6s, h6v⟩ := h6 j hj
  set a : ℝ × ℝ × ℝ := (N.aω j, N.aS j, N.aV j) with ha
  -- step 0 and the charges on `U_j`
  have own_lower : N.e j * (∫ x, gradSq U j x ∂C.K.mu) + N.eω j * (∫ x, gradCurlSq U j x ∂C.K.mu)
        + qc C.K a (lab U.pair j) (lab U.pair j)
      ≤ (∫ x, ownDens G.w U j x ∂C.K.mu) - Qc C.K (chU N j) (lab U.pair j)
        - N.υf j * N.δf j ^ 2 * (∫ x, ‖hat U.v j x‖ ^ 2 ∂C.K.mu)
        - N.γo * low N j * (∫ x, ‖hat U.s j x‖ ^ 2 ∂C.K.mu) := by
    have k1 : Integrable (fun x => N.e j * gradSq U j x) C.K.mu := igrad.const_mul _
    have k2 : Integrable (fun x => N.eω j * gradCurlSq U j x) C.K.mu := igradc.const_mul _
    have k3 := integrable_qd a lU lU
    have k4 := integrable_qd (chU N j) lU lU
    have k5 : Integrable (fun x => N.υf j * N.δf j ^ 2 * ‖hat U.v j x‖ ^ 2) C.K.mu := (integrable_sq mv).const_mul _
    have k6 : Integrable (fun x => N.γo * low N j * ‖hat U.s j x‖ ^ 2) C.K.mu := (integrable_sq ms).const_mul _
    have k12 : Integrable (fun x => N.e j * gradSq U j x + N.eω j * gradCurlSq U j x) C.K.mu := k1.add k2
    have k123 : Integrable (fun x => N.e j * gradSq U j x + N.eω j * gradCurlSq U j x
        + qd a (lab U.pair j) (lab U.pair j) x) C.K.mu := k12.add k3
    have m1 : Integrable (fun x => ownDens G.w U j x - qd (chU N j) (lab U.pair j) (lab U.pair j) x) C.K.mu :=
      iown.sub k4
    have m2 : Integrable (fun x => ownDens G.w U j x - qd (chU N j) (lab U.pair j) (lab U.pair j) x
        - N.υf j * N.δf j ^ 2 * ‖hat U.v j x‖ ^ 2) C.K.mu := m1.sub k5
    have m3 : Integrable (fun x => ownDens G.w U j x - qd (chU N j) (lab U.pair j) (lab U.pair j) x
        - N.υf j * N.δf j ^ 2 * ‖hat U.v j x‖ ^ 2 - N.γo * low N j * ‖hat U.s j x‖ ^ 2) C.K.mu := m2.sub k6
    unfold Qc
    rw [qc_qd, qc_qd, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_const_mul, ← integral_add k1 k2, ← integral_add k12 k3, ← integral_sub iown k4,
      ← integral_sub m1 k5, ← integral_sub m2 k6]
    refine integral_mono_ae k123 m3 (h2j.mono fun x hx => ?_)
    obtain ⟨⟨_, hh⟩, ⟨_, he0⟩, hav, hs⟩ := hx
    have g1 : 0 ≤ gradSq U j x := by unfold gradSq; positivity
    have g2 : 0 ≤ gradCurlSq U j x := by unfold gradCurlSq; positivity
    have es : (lab U.pair j).s x = hat U.s j x := rfl
    have ev : (lab U.pair j).v x = hat U.v j x := rfl
    have q1 := mul_le_mul_of_nonneg_right hh g1
    have q2 := mul_le_mul_of_nonneg_right he0 g2
    have q3 := hs (hat U.s j x)
    have q4 := mul_le_mul_of_nonneg_right hav (sq_nonneg ‖hat U.v j x‖)
    have q5 := mul_le_mul_of_nonneg_right h6ω (sq_nonneg ‖curl (hat U.s j x)‖)
    have q6 := mul_le_mul_of_nonneg_right h6s (sq_nonneg ‖hat U.s j x‖)
    have q7 := mul_le_mul_of_nonneg_right h6v (sq_nonneg ‖hat U.v j x‖)
    simp only [ownDens, qd_self, es, ev, ha, chU]
    linarith
  -- the split `U_j = X_j + (Y_j + U_j^⊥)`
  have split : qc C.K a (lab U.pair j) (lab U.pair j)
      = qc C.K a X X + 2 * qc C.K a X Y + 2 * qc C.K a X Pp' + qc C.K a (Y + Pp') (Y + Pp') := by
    rw [hU, qc_add_add a lX lR, qc_add_right a lX lY lP]
    ring
  have hrest := rest_lower lR a (chR N j) N.lam N.g0 N.g1 N.κ7 N.ℓ hℓ (mul_nonneg hκ hg0)
  have eω2 : a.1 - (chR N j).1 = aω2 N j := by simp only [ha, chR, aω2]; ring
  have es2 : a.2.1 - (chR N j).2.1 = aS2 N j := rfl
  have ev2 : a.2.2 - (chR N j).2.2 = aV2 N j := rfl
  rw [eω2, es2, ev2] at hrest
  change _ ≤ qc C.K a (Y + Pp') (Y + Pp') - Qc C.K (chR N j) (Y + Pp') - restCell N (Y + Pp') at hrest
  -- the three weighted squares, and Pythagoras
  have nRs : MemLp (Y + Pp').s 2 C.K.nu := memLp_nu_of_mu h0 lR.s
  have nRv : MemLp (Y + Pp').v 2 C.K.nu := memLp_nu_of_mu h0 lR.v
  have b1 := integral_mul_norm_sq_mu_le (C := C) h0 (memLp_curl nRs) (N.lam - aω2 N j)
  have b2 := integral_mul_norm_sq_mu_le (C := C) h0 nRs (N.κ7 * (N.g0 + N.g1) * N.ℓ / 2 - aS2 N j)
  have b3 := integral_mul_norm_sq_mu_le (C := C) h0 nRv (N.κ7 * (N.g0 + N.g1) / N.ℓ / 2 - aV2 N j)
  have p1 : nsq C.K (fun x => curl ((Y + Pp').s x))
      = nsq C.K (fun x => curl (Y.s x)) + nsq C.K (fun x => curl (Pp'.s x)) := by
    have e : (fun x => curl ((Y + Pp').s x)) = fun x => curl (Y.s x) + curl (Pp'.s x) := by
      funext x
      exact map_add curl (Y.s x) (Pp'.s x)
    rw [e]
    exact nsq_curl_sT_add_perp hb nus _
  have p2 : nsq C.K (Y + Pp').s = nsq C.K Y.s + nsq C.K Pp'.s := nsq_sT_add_perp hb nus _
  have p3 : nsq C.K (Y + Pp').v = nsq C.K Y.v + nsq C.K Pp'.v := nsq_vT_add_perp hb nuv _
  rw [p1] at b1
  rw [p2] at b2
  rw [p3] at b3
  -- the energies of (H1)
  have eS : nsq C.K Pp'.s = qsq C.K N.bas N.Q (hat U.s j) := nsq_perpPair_s hb nus
  have eV : nsq C.K Pp'.v = qsq C.K N.bas (N.Q - 1) (hat U.v j) := nsq_perpPair_v hb nuv
  have eW : nsq C.K (fun x => curl (Pp'.s x)) = qsq C.K N.bas N.Q (fun x => curl (hat U.s j x)) := by
    rw [qsq_eq hb N.Q (memLp_curl nus), perp_curl N.Q nus]
    rfl
  have E1 := mul_le_mul_of_nonneg_left (hen.grad j hj) he
  have E2 := mul_le_mul_of_nonneg_left (hen.gradCurl j hj) heω
  have E3 := hen.low j hj
  rw [← eS] at E1
  rw [← eW] at E2
  rw [← eS, ← eV] at E3
  have hWS : nsq C.K (fun x => curl (Pp'.s x)) ≤ 2 * nsq C.K Pp'.s := nsq_curl_le pns
  -- (H7)
  obtain ⟨hAω, hAs, hAv, hK, hlast, _⟩ := h7 j hj
  have fin := budget (qE := qf (N.Em j) (t j)) (qW := qf (N.Eωm j) (t j)) (qT := qf (N.Tm j) (t j))
    (nsq_nonneg C.K Pp'.s) (nsq_nonneg C.K Pp'.v) (nsq_nonneg C.K (fun x => curl (Pp'.s x))) hWS
    (nsq_nonneg C.K (fun x => curl (Y.s x))) (nsq_nonneg C.K Y.s) (nsq_nonneg C.K Y.v)
    hAω hAs hAv hK hlast E3
  rw [toTilde_unk_of, qf_comb]
  linarith

end Common.CellForm

#print axioms Common.CellForm.own_terms
