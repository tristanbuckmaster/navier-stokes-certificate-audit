import Audit.Common.CellForm.Statements
import Audit.Common.CellForm.HelpParseval
import Audit.Common.CellForm.HelpProjection

/-!
# `Common.CellForm.holds`: step 12 of `Common/CellForm.md`, the holds and their errors

`Σκ g + 2Σζ Ξ = 2Z + Σκ (g − X)`. The part `2Z` lives on resolved labels and gives amount 10 with `γ_j`. The errors
`g − X` (all labels) and `b − b_stored` (rows) are paid by `γ_o`, `γ_D`, `υ_b`, `B_K` and `Z_K`.
-/

namespace Common.CellForm.HoldsP

open MeasureTheory Set Matrix Finset
open scoped ComplexConjugate InnerProductSpace ENNReal

noncomputable section

/-- Young under the integral: `−(a‖U‖² + k/(4a)) ≤ Re ∫⟪U, d⟫` if `‖d‖² ≤ k`. For `a = 0` this needs `d = 0`. -/
lemma young_int {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {μ : Measure Pos} {U d : Pos → E}
    (hU : MemLp U 2 μ) (hd : MemLp d 2 μ) {a k : ℝ} (ha : 0 ≤ a) (hk : ∫ x, ‖d x‖ ^ 2 ∂μ ≤ k)
    (h0 : a = 0 → ∫ x, ‖d x‖ ^ 2 ∂μ ≤ 0) :
    -(a * (∫ x, ‖U x‖ ^ 2 ∂μ) + k / (4 * a)) ≤ (∫ x, ⟪U x, d x⟫_ℂ ∂μ).re := by
  have iU : Integrable (fun x => ‖U x‖ ^ 2) μ := (memLp_two_iff_integrable_sq_norm hU.1).1 hU
  have id' : Integrable (fun x => ‖d x‖ ^ 2) μ := (memLp_two_iff_integrable_sq_norm hd.1).1 hd
  have k0 : 0 ≤ k := (integral_nonneg fun x => sq_nonneg _).trans hk
  rcases eq_or_lt_of_le ha with e | ap
  · have z : (fun x => ‖d x‖ ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) id').1
        (le_antisymm (h0 e.symm) (integral_nonneg fun x => sq_nonneg _))
    have z' : ∫ x, ⟪U x, d x⟫_ℂ ∂μ = 0 := by
      refine integral_eq_zero_of_ae (z.mono fun x hx => ?_)
      have : d x = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hx)
      simp [this]
    rw [z', ← e]
    simp
  have i := Proj.integrable_inner hU hd
  have r : ∫ x, (⟪U x, d x⟫_ℂ).re ∂μ = (∫ x, ⟪U x, d x⟫_ℂ ∂μ).re := integral_re i
  have j1 := iU.const_mul a
  have j2 := id'.div_const (4 * a)
  have j : Integrable (fun x => a * ‖U x‖ ^ 2 + ‖d x‖ ^ 2 / (4 * a)) μ := j1.add j2
  have jn : Integrable (fun x => -(a * ‖U x‖ ^ 2 + ‖d x‖ ^ 2 / (4 * a))) μ := j.neg
  have ir : Integrable (fun x => (⟪U x, d x⟫_ℂ).re) μ := i.re
  have m : ∫ x, -(a * ‖U x‖ ^ 2 + ‖d x‖ ^ 2 / (4 * a)) ∂μ ≤ ∫ x, (⟪U x, d x⟫_ℂ).re ∂μ := by
    refine integral_mono jn ir fun x => ?_
    have h := Proj.neg_le_two_re_inner (U x) (d x) (a := 2 * a) (by positivity)
    have e : 2 * a * ‖U x‖ ^ 2 + ‖d x‖ ^ 2 / (2 * a) = 2 * (a * ‖U x‖ ^ 2 + ‖d x‖ ^ 2 / (4 * a)) := by
      field_simp
      ring
    show -(a * ‖U x‖ ^ 2 + ‖d x‖ ^ 2 / (4 * a)) ≤ (⟪U x, d x⟫_ℂ).re
    linarith
  rw [r, integral_neg, integral_add j1 j2, integral_const_mul, integral_div] at m
  have : (∫ x, ‖d x‖ ^ 2 ∂μ) / (4 * a) ≤ k / (4 * a) :=
    div_le_div_of_nonneg_right hk (by positivity)
  linarith

/-- Cauchy–Schwarz for `Σ_c κ_c v_c`. -/
lemma norm_sum_smul_sq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ} (κ : Fin n → ℝ)
    (v : Fin n → E) : ‖∑ c, (κ c : ℂ) • v c‖ ^ 2 ≤ (∑ c, κ c ^ 2) * ∑ c, ‖v c‖ ^ 2 := by
  have h1 : ‖∑ c, (κ c : ℂ) • v c‖ ≤ ∑ c, |κ c| * ‖v c‖ := by
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun c _ => ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_
  simp only [sq_abs]

lemma memLp_sum_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {μ : Measure Pos} {n : ℕ}
    (κ : Fin n → ℝ) (v : Fin n → Pos → E) (hv : ∀ c, MemLp (v c) 2 μ) :
    MemLp (fun x => ∑ c, (κ c : ℂ) • v c x) 2 μ :=
  memLp_finsetSum _ fun c _ => (hv c).const_smul (κ c : ℂ)

lemma integral_normSq_sum_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {μ : Measure Pos}
    {n : ℕ} (κ : Fin n → ℝ) (v : Fin n → Pos → E) (hv : ∀ c, MemLp (v c) 2 μ) :
    ∫ x, ‖∑ c, (κ c : ℂ) • v c x‖ ^ 2 ∂μ ≤ (∑ c, κ c ^ 2) * ∑ c, ∫ x, ‖v c x‖ ^ 2 ∂μ := by
  have i : ∀ c, Integrable (fun x => ‖v c x‖ ^ 2) μ := fun c =>
    (memLp_two_iff_integrable_sq_norm (hv c).1).1 (hv c)
  have m := memLp_sum_smul κ v hv
  rw [← integral_finsetSum _ fun c _ => i c, ← integral_const_mul]
  exact integral_mono ((memLp_two_iff_integrable_sq_norm m.1).1 m)
    ((integrable_finsetSum _ fun c _ => i c).const_mul _) fun x => norm_sum_smul_sq_le κ fun c => v c x

end

end Common.CellForm.HoldsP

namespace Common.CellForm

open MeasureTheory Set Matrix Finset HoldsP
open scoped ComplexConjugate InnerProductSpace ENNReal

theorem holds : holds_statement := by
  intro G C N U P Mo h htests h5 fγo fγD fυb t ht u
  have box := h.box
  have hB := Proj.CellBasis.of_box box
  have hUs : MemLp U.s 2 (muT C.K.set) := h.field.s2
  have mU : ∀ ι, MemLp (hat U.s ι) 2 C.K.mu := fun ι => Pars.memLp_hat hUs ι
  set q : Label → ℝ := fun ι => ∫ x, ‖hat U.s ι x‖ ^ 2 ∂C.K.mu with hq
  have q0 : ∀ ι, 0 ≤ q ι := fun ι => integral_nonneg fun _ => sq_nonneg _
  have qs : Summable q := Pars.summable_integral_normSq_hat hUs
  have low0 : ∀ ι, 0 ≤ low N ι := fun ι => by unfold low; split <;> norm_num
  have low1 : ∀ ι, low N ι ≤ 1 := fun ι => by unfold low; split <;> norm_num
  have lqs : Summable fun ι => low N ι * q ι :=
    Summable.of_nonneg_of_le (fun ι => mul_nonneg (low0 ι) (q0 ι))
      (fun ι => mul_le_of_le_one_left (q0 ι) (low1 ι)) qs
  refine ⟨lqs.subtype _, ?_⟩
  -- the stored polynomials and `Z`
  have mX : ∀ c ι, MemLp (N.Xst c ι) 2 C.K.mu := fun c ι =>
    Proj.memLp_mu_of_continuousOn (h5.cont c ι).2.1 2
  have cZ : ∀ j, ContinuousOn (Zj N G.κ G.ζ j) C.K.set := by
    intro j
    have h1 : ∀ c, ContinuousOn (fun x => (((G.κ c / 2 : ℝ) : ℂ)) • N.Xst c j x) C.K.set := fun c =>
      ContinuousOn.const_smul (h5.cont c j).2.1 (((G.κ c / 2 : ℝ) : ℂ))
    have h2 : ∀ c, ContinuousOn (fun x => (G.ζ c : ℂ) • G.Ξ c j x) C.K.set := fun c =>
      ContinuousOn.const_smul (h5.cont c j).2.2 (G.ζ c : ℂ)
    show ContinuousOn (fun x => ∑ c, ((((G.κ c / 2 : ℝ) : ℂ)) • N.Xst c j x + (G.ζ c : ℂ) • G.Ξ c j x))
      C.K.set
    exact continuousOn_finsetSum Finset.univ fun c _ => (h1 c).add (h2 c)
  have mZ : ∀ j, MemLp (Zj N G.κ G.ζ j) 2 C.K.mu := fun j => Proj.memLp_mu_of_continuousOn (cZ j) 2
  set κ2 : ℝ := ∑ c, G.κ c ^ 2 with hκ2
  have κ20 : 0 ≤ κ2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- the errors of `g`
  set δ : Label → Pos → Fam := fun ι x => ∑ c, (G.κ c : ℂ) • (hat (G.g c) ι x - N.Xst c ι x) with hδ
  have mg : ∀ c ι, MemLp (fun x => hat (G.g c) ι x - N.Xst c ι x) 2 C.K.mu := fun c ι =>
    (Pars.memLp_hat (h5.g_sq c) ι).sub (mX c ι)
  have mδ : ∀ ι, MemLp (δ ι) 2 C.K.mu := fun ι => memLp_sum_smul _ _ fun c => mg c ι
  set e : Label → ℝ := fun ι => ∑ c, ∫ x, ‖hat (G.g c) ι x - N.Xst c ι x‖ ^ 2 ∂C.K.mu with he
  have e0 : ∀ ι, 0 ≤ e ι := fun ι => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have es : Summable e := h5.g_err.1
  have eX : ∑' ι, e ι ≤ N.eX := h5.g_err.2
  have nδ : ∀ ι, ∫ x, ‖δ ι x‖ ^ 2 ∂C.K.mu ≤ κ2 * e ι := fun ι =>
    integral_normSq_sum_smul_le _ _ fun c => mg c ι
  set efar : Label → ℝ := fun ι => if (N.Jh : ℤ) < |ι.1| then e ι else 0 with hefar
  have efar0 : ∀ ι, 0 ≤ efar ι := fun ι => by
    simp only [hefar]; split
    · exact e0 ι
    · exact le_rfl
  have efar_le : ∀ ι, efar ι ≤ e ι := fun ι => by
    simp only [hefar]; split
    · exact le_rfl
    · exact e0 ι
  have efars : Summable efar := Summable.of_nonneg_of_le efar0 efar_le es
  have xD : ∑' ι, efar ι ≤ N.xD := h5.g_err_far
  -- what the signs give
  have eX0 : 0 ≤ N.eX := (tsum_nonneg e0).trans eX
  have xD0 : 0 ≤ N.xD := (tsum_nonneg efar0).trans xD
  have γo0 : 0 ≤ N.γo := fγo.1
  have γD0 : 0 ≤ N.γD := fγD.1
  -- the two parts of `Holds`
  set A : Label → ℝ := fun ι => (∫ x, ⟪hat U.s ι x, Zj N G.κ G.ζ ι x⟫_ℂ ∂C.K.mu).re with hA
  set B : Label → ℝ := fun ι => (∫ x, ⟪hat U.s ι x, δ ι x⟫_ℂ ∂C.K.mu).re with hBdef
  have dens : ∀ ι, ∫ x, holdDens G U ι x ∂muA C.K.set = 2 * A ι + B ι := by
    intro ι
    have pt : ∀ x, holdDens G U ι x
        = 2 * (⟪hat U.s ι x, Zj N G.κ G.ζ ι x⟫_ℂ).re + (⟪hat U.s ι x, δ ι x⟫_ℂ).re := by
      intro x
      have s : ∑ c, ((G.κ c : ℂ) • hat (G.g c) ι x + (2 * (G.ζ c : ℂ)) • G.Ξ c ι x)
          = (2 : ℂ) • Zj N G.κ G.ζ ι x + δ ι x := by
        simp only [Zj, hδ, Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        push_cast
        module
      have h2 : ∀ z : ℂ, (2 * z).re = 2 * z.re := fun z => by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
      unfold holdDens
      rw [s, inner_add_right, inner_smul_right, Complex.add_re, h2]
    have i1 := Proj.integrable_inner (mU ι) (mZ ι)
    have i2 := Proj.integrable_inner (mU ι) (mδ ι)
    have r1 : ∫ x, (⟪hat U.s ι x, Zj N G.κ G.ζ ι x⟫_ℂ).re ∂C.K.mu = A ι := integral_re i1
    have r2 : ∫ x, (⟪hat U.s ι x, δ ι x⟫_ℂ).re ∂C.K.mu = B ι := integral_re i2
    have j1 : Integrable (fun x => (⟪hat U.s ι x, Zj N G.κ G.ζ ι x⟫_ℂ).re) C.K.mu := i1.re
    have j2 : Integrable (fun x => (⟪hat U.s ι x, δ ι x⟫_ℂ).re) C.K.mu := i2.re
    show ∫ x, holdDens G U ι x ∂C.K.mu = _
    rw [integral_congr_ae (ae_of_all _ pt), integral_add (j1.const_mul 2) j2, integral_const_mul, r1, r2]
  have Zoff : ∀ ι ∉ res G C, ∀ᵐ x ∂C.K.mu, Zj N G.κ G.ζ ι x = 0 := by
    intro ι hι
    have h1 : ∀ᵐ x ∂C.K.mu, ∀ c, N.Xst c ι x = 0 ∧ G.Ξ c ι x = 0 :=
      ae_all_iff.2 fun c => h5.stored c ι fun hc => hι hc.1
    filter_upwards [h1] with x hx
    exact Finset.sum_eq_zero fun c _ => by rw [(hx c).1, (hx c).2, smul_zero, smul_zero, add_zero]
  have Aoff : ∀ ι ∉ res G C, A ι = 0 := by
    intro ι hι
    have : ∫ x, ⟪hat U.s ι x, Zj N G.κ G.ζ ι x⟫_ℂ ∂C.K.mu = 0 :=
      integral_eq_zero_of_ae ((Zoff ι hι).mono fun x hx => by simp [hx])
    simp only [hA, this, Complex.zero_re]
  have Asum : Summable fun ι => 2 * A ι :=
    summable_of_ne_finset_zero (s := res G C) fun ι hι => by rw [Aoff ι hι, mul_zero]
  have Bsum : Summable B := by
    refine Summable.of_norm_bounded ((qs.add (es.mul_left κ2)).div_const 2) fun ι => ?_
    rw [Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ?_
    have iU : Integrable (fun x => ‖hat U.s ι x‖ ^ 2) C.K.mu :=
      (memLp_two_iff_integrable_sq_norm (mU ι).1).1 (mU ι)
    have id' : Integrable (fun x => ‖δ ι x‖ ^ 2) C.K.mu := (memLp_two_iff_integrable_sq_norm (mδ ι).1).1 (mδ ι)
    have j : Integrable (fun x => (‖hat U.s ι x‖ ^ 2 + ‖δ ι x‖ ^ 2) / 2) C.K.mu := (iU.add id').div_const 2
    refine (norm_integral_le_of_norm_le j (ae_of_all _ fun x => ?_)).trans ?_
    · refine (norm_inner_le_norm _ _).trans ?_
      nlinarith [sq_nonneg (‖hat U.s ι x‖ - ‖δ ι x‖)]
    · rw [integral_div, integral_add iU id']
      exact div_le_div_of_nonneg_right (add_le_add le_rfl (nδ ι)) zero_le_two
  have Hsum : Holds G C.K.set U = (∑ j ∈ res G C, 2 * A j) + ∑' ι, B ι := by
    unfold Holds
    rw [tsum_congr dens, Asum.tsum_add Bsum,
      tsum_eq_sum (s := res G C) (f := fun ι => 2 * A ι) fun ι hι => by rw [Aoff ι hι, mul_zero]]
  -- resolved labels: `Z` against the polynomial and against the rest
  have resolved : ∀ j ∈ res G C,
      2 * (∫ x, ⟪(Tp N (yof N t) (wof N t) j).s x, Zj N G.κ G.ζ j x⟫_ℂ ∂C.K.mu).re
        - 1 / N.γ j * qsq C.K N.bas N.Q (fun x => C.K.rhat x.1 • Zj N G.κ G.ζ j x)
        - N.γ j * nsq C.K (perpPair N U j).s ≤ 2 * A j := by
    intro j hj
    have mT : MemLp (Tp N (yof N t) (wof N t) j).s 2 C.K.mu :=
      Proj.memLp_mu_of_nu (Proj.memLp_sT C.K j _)
    have mUnu : MemLp (hat U.s j) 2 C.K.nu := Proj.memLp_nu_of_mu box.r_nonneg (mU j)
    have mP : MemLp (perpPair N U j).s 2 C.K.nu := Proj.memLp_perpPair_s mUnu
    have mPmu : MemLp (perpPair N U j).s 2 C.K.mu := Proj.memLp_mu_of_nu mP
    have mrZ : MemLp (fun x => C.K.rhat x.1 • Zj N G.κ G.ζ j x) 2 C.K.nu :=
      Proj.memLp_rhat_smul box.r_nonneg (Proj.memLp_nu_of_mu box.r_nonneg (mZ j))
    have hsplit : A j = (∫ x, ⟪(Tp N (yof N t) (wof N t) j).s x, Zj N G.κ G.ζ j x⟫_ℂ ∂C.K.mu).re
        + (ipK C.K (perpPair N U j).s (fun x => C.K.rhat x.1 • Zj N G.κ G.ζ j x)).re := by
      rw [← Proj.integral_inner_mu box.r_nonneg, ← Complex.add_re,
        ← integral_add (Proj.integrable_inner mT (mZ j)) (Proj.integrable_inner mPmu (mZ j))]
      simp only [hA]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only
      rw [Proj.hat_s_eq ht hj x, inner_add_left]
    rcases eq_or_lt_of_le (h5.γ_nonneg j hj) with g0 | gp
    · have z : ∀ x ∈ C.K.set, Zj N G.κ G.ζ j x = 0 := by
        intro x hx
        refine Finset.sum_eq_zero fun c _ => ?_
        have h1 : N.Xst c j x = 0 ∧ G.Ξ c j x = 0 := by
          by_contra hc
          exact (h5.γ_pos j hj ⟨c, x, hx, not_and_or.1 hc⟩).ne g0
        rw [h1.1, h1.2, smul_zero, smul_zero, add_zero]
      have z' : ipK C.K (perpPair N U j).s (fun x => C.K.rhat x.1 • Zj N G.κ G.ζ j x) = 0 := by
        refine integral_eq_zero_of_ae ((Proj.ae_nu_mem C.K).mono fun x hx => ?_)
        simp [z x hx]
      rw [hsplit, z', ← g0]
      simp
    · have h1 := Proj.two_re_ipK_ge mP (Proj.memLp_perp N.bas N.Q mrZ) gp
      rw [← Proj.qsq_eq hB N.Q mrZ] at h1
      have h2 : ipK C.K (perpPair N U j).s (fun x => C.K.rhat x.1 • Zj N G.κ G.ζ j x)
          = ipK C.K (perpPair N U j).s
              (perp C.K N.bas N.Q fun x => C.K.rhat x.1 • Zj N G.κ G.ζ j x) :=
        Proj.ipK_perp_left hB N.Q mUnu mrZ
      rw [← h2] at h1
      rw [hsplit, one_div_mul_eq_div]
      linarith
  -- the errors of `g`
  set S : Finset Label := res G C ∪ band G C Mo with hS
  set M : Label → ℝ := fun ι => if ι ∈ S then N.γo * (low N ι * q ι) + κ2 / (4 * N.γo) * e ι
    else N.γD * (low N ι * q ι) + κ2 / (4 * N.γD) * efar ι with hM
  have cγo : 0 ≤ κ2 / (4 * N.γo) := div_nonneg κ20 (by positivity)
  have cγD : 0 ≤ κ2 / (4 * N.γD) := div_nonneg κ20 (by positivity)
  have M0 : ∀ ι, 0 ≤ M ι := by
    intro ι
    have lq := mul_nonneg (low0 ι) (q0 ι)
    simp only [hM]
    split
    · exact add_nonneg (mul_nonneg γo0 lq) (mul_nonneg cγo (e0 ι))
    · exact add_nonneg (mul_nonneg γD0 lq) (mul_nonneg cγD (efar0 ι))
  have Ms : Summable M := by
    refine Summable.of_nonneg_of_le M0 (fun ι => ?_)
      ((lqs.mul_left (N.γo + N.γD)).add (es.mul_left (κ2 / (4 * N.γo) + κ2 / (4 * N.γD))))
    have lq := mul_nonneg (low0 ι) (q0 ι)
    have h1 := mul_nonneg γo0 lq
    have h2 := mul_nonneg γD0 lq
    have h3 := mul_nonneg cγo (e0 ι)
    have h4 := mul_nonneg cγD (e0 ι)
    have h5' := mul_le_mul_of_nonneg_left (efar_le ι) cγD
    simp only [hM]
    split <;> linarith
  have BM : ∀ ι, -M ι ≤ B ι := by
    intro ι
    by_cases hl : (N.lb : ℤ) < |ι.2|
    · have z : ∀ᵐ x ∂C.K.mu, δ ι x = 0 := by
        have h1 : ∀ᵐ x ∂C.K.mu, ∀ c, hat (G.g c) ι x = 0 ∧ N.Xst c ι x = 0 := by
          refine ae_all_iff.2 fun c => ?_
          filter_upwards [h5.support c ι hl, h5.stored c ι fun hc => (not_le.2 hl) hc.2] with x h1 h2
          exact ⟨h1.2.2, h2.1⟩
        filter_upwards [h1] with x hx
        exact Finset.sum_eq_zero fun c _ => by rw [(hx c).1, (hx c).2, sub_zero, smul_zero]
      have : ∫ x, ⟪hat U.s ι x, δ ι x⟫_ℂ ∂C.K.mu = 0 :=
        integral_eq_zero_of_ae (z.mono fun x hx => by simp [hx])
      have hB0 : B ι = 0 := by simp only [hBdef, this, Complex.zero_re]
      rw [hB0]
      exact neg_nonpos.2 (M0 ι)
    have l1 : low N ι = 1 := if_pos (not_lt.1 hl)
    simp only [hM]
    split
    · rename_i hι
      have z : N.γo = 0 → ∫ x, ‖δ ι x‖ ^ 2 ∂C.K.mu ≤ 0 := by
        intro g0
        have h1 : N.eX = 0 := by
          by_contra hc
          exact (fγo.2 hc).ne' g0
        have h2 : e ι ≤ 0 := h1 ▸ (es.le_tsum ι fun j _ => e0 j).trans eX
        have h3 : e ι = 0 := le_antisymm h2 (e0 ι)
        have h4 := nδ ι
        rwa [h3, mul_zero] at h4
      have y := young_int (mU ι) (mδ ι) γo0 (nδ ι) z
      have r : κ2 * e ι / (4 * N.γo) = κ2 / (4 * N.γo) * e ι := by ring
      rw [l1, one_mul, ← r]
      exact y
    · rename_i hι
      have far : (N.Jh : ℤ) < |ι.1| := by
        have h1 : ι ∉ res G C := fun c => hι (Finset.mem_union_left _ c)
        have h2 : |ι.2| ≤ (G.lmax : ℤ) := (not_lt.1 hl).trans (by exact_mod_cast h5.lb_le)
        have h3 : (C.J : ℤ) < |ι.1| := by
          by_contra hc
          refine h1 ?_
          simp only [res, Finset.mem_product, Finset.mem_Icc]
          exact ⟨abs_le.1 (not_lt.1 hc), abs_le.1 h2⟩
        exact lt_of_le_of_lt (by exact_mod_cast h5.Jh_le) h3
      have ef : efar ι = e ι := if_pos far
      have z : N.γD = 0 → ∫ x, ‖δ ι x‖ ^ 2 ∂C.K.mu ≤ 0 := by
        intro g0
        have h1 : N.xD = 0 := by
          by_contra hc
          exact (fγD.2 hc).ne' g0
        have h2 : efar ι ≤ 0 := h1 ▸ (efars.le_tsum ι fun j _ => efar0 j).trans xD
        have h3 : e ι = 0 := le_antisymm (ef ▸ h2) (e0 ι)
        have h4 := nδ ι
        rwa [h3, mul_zero] at h4
      have y := young_int (mU ι) (mδ ι) γD0 (nδ ι) z
      have r : κ2 * e ι / (4 * N.γD) = κ2 / (4 * N.γD) * efar ι := by rw [ef]; ring
      rw [l1, one_mul, ← r]
      exact y
  have Berr : -(N.γo * (∑ ι ∈ res G C ∪ band G C Mo, low N ι * ∫ x, ‖hat U.s ι x‖ ^ 2 ∂C.K.mu))
      - N.γD * (∑' ι : offSet G C Mo, low N ι * ∫ x, ‖hat U.s ι x‖ ^ 2 ∂C.K.mu)
      - ZK N / 4 * κ2 ≤ ∑' ι, B ι := by
    have h1 : -(∑' ι, M ι) ≤ ∑' ι, B ι := by
      rw [← tsum_neg]
      exact Ms.neg.tsum_le_tsum BM Bsum
    have h2 := Ms.sum_add_tsum_subtype_compl S
    have h3 : ∑ ι ∈ S, M ι = N.γo * (∑ ι ∈ S, low N ι * q ι) + κ2 / (4 * N.γo) * ∑ ι ∈ S, e ι := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ι hι => if_pos hι
    have h4 : (∑' ι : {ι // ι ∉ S}, M ι)
        = N.γD * (∑' ι : {ι // ι ∉ S}, low N ι * q ι) + κ2 / (4 * N.γD) * ∑' ι : {ι // ι ∉ S}, efar ι := by
      have a1 : Summable fun ι : {ι // ι ∉ S} => low N ι * q ι := lqs.subtype _
      have a2 : Summable fun ι : {ι // ι ∉ S} => efar ι := efars.subtype _
      rw [← tsum_mul_left, ← tsum_mul_left, ← (a1.mul_left _).tsum_add (a2.mul_left _)]
      exact tsum_congr fun ι => if_neg ι.2
    have h5' : ∑ ι ∈ S, e ι ≤ N.eX := (es.sum_le_tsum S fun j _ => e0 j).trans eX
    have h6 : (∑' ι : {ι // ι ∉ S}, efar ι) ≤ N.xD :=
      (tsum_comp_le_tsum_of_inj efars efar0 Subtype.val_injective).trans xD
    have h7 := mul_le_mul_of_nonneg_left h5' cγo
    have h8 := mul_le_mul_of_nonneg_left h6 cγD
    have z : ZK N / 4 * κ2 = κ2 / (4 * N.γo) * N.eX + κ2 / (4 * N.γD) * N.xD := by
      unfold ZK; ring
    have off : (∑' ι : offSet G C Mo, low N ι * ∫ x, ‖hat U.s ι x‖ ^ 2 ∂C.K.mu)
        = ∑' ι : {ι // ι ∉ S}, low N ι * q ι := rfl
    rw [off, z]
    change -(N.γo * (∑ ι ∈ S, low N ι * q ι)) - _ - _ ≤ _
    linarith
  -- the errors of `b`
  set eb : Label → ℝ := fun ι => ∑ c, ∫ x, ‖hat (G.b c) ι x - N.bst c ι x‖ ^ 2 ∂C.K.mu with heb
  have eb0 : ∀ ι, 0 ≤ eb ι := fun ι => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have ebs : Summable eb := h5.b_err.1
  have ebt : ∑' ι, eb ι ≤ N.eb := h5.b_err.2
  have υb0 : 0 ≤ N.υb := fυb.1
  have rows : ∀ i ∈ res G C,
      2 * (∑ c, G.κ c * (∫ x, ⟪phi C i u x, N.bst c i x⟫_ℂ ∂C.K.mu).re)
        - low N i / N.υb * phiSq C i u - N.υb * κ2 * eb i
      ≤ 2 * ∑ c, G.κ c * (∫ x, ⟪phi C i u x, hat (G.b c) i x⟫_ℂ ∂C.K.mu).re := by
    intro i hi
    have mφ : MemLp (phi C i u) 2 C.K.mu :=
      Proj.memLp_mu_of_continuousOn
        (continuousOn_finsetSum _ fun c _ => (htests.cont i hi c).const_smul (u i c)) 2
    have mbs : ∀ c, MemLp (N.bst c i) 2 C.K.mu := fun c => Proj.memLp_mu_of_continuousOn (h5.cont c i).1 2
    have mb : ∀ c, MemLp (hat (G.b c) i) 2 C.K.mu := fun c => Pars.memLp_hat (h5.b_sq c) i
    have md : ∀ c, MemLp (fun x => hat (G.b c) i x - N.bst c i x) 2 C.K.mu := fun c => (mb c).sub (mbs c)
    set d : Pos → Vec := fun x => ∑ c, (G.κ c : ℂ) • (hat (G.b c) i x - N.bst c i x) with hd
    have mdd : MemLp d 2 C.K.mu := memLp_sum_smul _ _ md
    have nd : ∫ x, ‖d x‖ ^ 2 ∂C.K.mu ≤ κ2 * eb i := integral_normSq_sum_smul_le _ _ md
    have diff : (∫ x, ⟪phi C i u x, d x⟫_ℂ ∂C.K.mu).re
        = (∑ c, G.κ c * (∫ x, ⟪phi C i u x, hat (G.b c) i x⟫_ℂ ∂C.K.mu).re)
          - ∑ c, G.κ c * (∫ x, ⟪phi C i u x, N.bst c i x⟫_ℂ ∂C.K.mu).re := by
      have ic : ∀ c, Integrable
          (fun x => (G.κ c : ℂ) * ⟪phi C i u x, hat (G.b c) i x - N.bst c i x⟫_ℂ) C.K.mu := fun c =>
        (Proj.integrable_inner mφ (md c)).const_mul _
      have e1 : ∫ x, ⟪phi C i u x, d x⟫_ℂ ∂C.K.mu
          = ∑ c, (G.κ c : ℂ) * ((∫ x, ⟪phi C i u x, hat (G.b c) i x⟫_ℂ ∂C.K.mu)
              - ∫ x, ⟪phi C i u x, N.bst c i x⟫_ℂ ∂C.K.mu) := by
        have e2 : (fun x => ⟪phi C i u x, d x⟫_ℂ)
            = fun x => ∑ c, (G.κ c : ℂ) * ⟪phi C i u x, hat (G.b c) i x - N.bst c i x⟫_ℂ := by
          funext x
          simp only [hd, inner_sum, inner_smul_right]
        rw [e2, integral_finsetSum _ fun c _ => ic c]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [integral_const_mul, ← integral_sub (Proj.integrable_inner mφ (mb c))
          (Proj.integrable_inner mφ (mbs c))]
        simp only [inner_sub_right]
      rw [e1, Complex.re_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Complex.re_ofReal_mul, Complex.sub_re, mul_sub]
    have key : -(low N i / N.υb * phiSq C i u + N.υb * κ2 * eb i)
        ≤ 2 * (∫ x, ⟪phi C i u x, d x⟫_ℂ ∂C.K.mu).re := by
      by_cases hl : (N.lb : ℤ) < |i.2|
      · have z : ∀ᵐ x ∂C.K.mu, d x = 0 := by
          have h1 : ∀ᵐ x ∂C.K.mu, ∀ c, hat (G.b c) i x = 0 ∧ N.bst c i x = 0 := by
            refine ae_all_iff.2 fun c => ?_
            filter_upwards [h5.support c i hl] with x h1
            exact ⟨h1.1, h1.2.1⟩
          filter_upwards [h1] with x hx
          exact Finset.sum_eq_zero fun c _ => by rw [(hx c).1, (hx c).2, sub_zero, smul_zero]
        have z' : ∫ x, ⟪phi C i u x, d x⟫_ℂ ∂C.K.mu = 0 :=
          integral_eq_zero_of_ae (z.mono fun x hx => by simp [hx])
        have l0 : low N i = 0 := if_neg (not_le.2 hl)
        rw [z', l0, Complex.zero_re, mul_zero, zero_div, zero_mul, zero_add]
        exact neg_nonpos.2 (mul_nonneg (mul_nonneg υb0 κ20) (eb0 i))
      have l1 : low N i = 1 := if_pos (not_lt.1 hl)
      have a0 : 0 ≤ 1 / (2 * N.υb) := one_div_nonneg.2 (by positivity)
      have z : 1 / (2 * N.υb) = 0 → ∫ x, ‖d x‖ ^ 2 ∂C.K.mu ≤ 0 := by
        intro g0
        have g1 : N.υb = 0 := by
          rw [one_div, inv_eq_zero] at g0
          linarith
        have h1 : N.eb = 0 := by
          by_contra hc
          exact (fυb.2 hc).ne' g1
        have h2 : eb i ≤ 0 := h1 ▸ (ebs.le_tsum i fun j _ => eb0 j).trans ebt
        have h3 : eb i = 0 := le_antisymm h2 (eb0 i)
        rwa [h3, mul_zero] at nd
      have y := young_int mφ mdd a0 nd z
      have r1 : κ2 * eb i / (4 * (1 / (2 * N.υb))) = N.υb * κ2 * eb i / 2 := by
        rcases eq_or_ne N.υb 0 with g | g
        · rw [g]; simp
        · field_simp
          ring
      have r2 : 1 / (2 * N.υb) * (∫ x, ‖phi C i u x‖ ^ 2 ∂C.K.mu) = 1 / N.υb * phiSq C i u / 2 := by
        unfold phiSq; ring
      rw [r1, r2] at y
      rw [l1]
      linarith
    rw [diff] at key
    linarith
  have BRb : (∑ i ∈ res G C, 2 * (∑ c, G.κ c * (∫ x, ⟪phi C i u x, N.bst c i x⟫_ℂ ∂C.K.mu).re))
      - (∑ i ∈ res G C, low N i / N.υb * phiSq C i u) - BK N * κ2 ≤ BR G C u := by
    have h1 := Finset.sum_le_sum rows
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum (res G C) eb] at h1
    have h2 : ∑ i ∈ res G C, eb i ≤ N.eb := (ebs.sum_le_tsum _ fun j _ => eb0 j).trans ebt
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg υb0 κ20)
    have h4 : BR G C u
        = ∑ i ∈ res G C, 2 * ∑ c, G.κ c * (∫ x, ⟪phi C i u x, hat (G.b c) i x⟫_ℂ ∂C.K.mu).re := by
      unfold BR
      rw [Finset.mul_sum]
    have h5'' : BK N * κ2 = N.υb * κ2 * N.eb := by unfold BK; ring
    rw [h4, h5'']
    linarith
  -- the sum of amount 10 over the blocks
  have blocks : (∑ l ∈ Blocks G, amt10 N l (yof N t) (wof N t) G.κ G.ζ u)
      = (∑ j ∈ res G C, (2 * (∫ x, ⟪(Tp N (yof N t) (wof N t) j).s x, Zj N G.κ G.ζ j x⟫_ℂ ∂C.K.mu).re
          - 1 / N.γ j * qsq C.K N.bas N.Q (fun x => C.K.rhat x.1 • Zj N G.κ G.ζ j x)))
        + ∑ i ∈ res G C, 2 * (∑ c, G.κ c * (∫ x, ⟪phi C i u x, N.bst c i x⟫_ℂ ∂C.K.mu).re) := by
    have maps : ∀ j ∈ res G C, j.2 ∈ Blocks G := by
      intro j hj
      simp only [res, Finset.mem_product] at hj
      exact hj.2
    rw [← Finset.sum_add_distrib,
      ← Finset.sum_fiberwise_of_maps_to (g := fun j : Label => j.2) (t := Blocks G) maps]
    rfl
  have res2 := Finset.sum_le_sum resolved
  rw [Finset.sum_sub_distrib] at res2
  have ht' : holdTail N = BK N * κ2 + ZK N / 4 * κ2 := by
    unfold holdTail; rw [← hκ2]; ring
  rw [blocks, Hsum, ht']
  linarith

end Common.CellForm

#print axioms Common.CellForm.holds
