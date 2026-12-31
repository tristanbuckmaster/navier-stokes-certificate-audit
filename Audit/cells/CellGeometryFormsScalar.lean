import Audit.cells.CellGeometryIneqF

/-!
# `CellGeometry._scalar_forms`: model, the two inequalities, contract

Page: `cell_geometry.md`, lines 569-640. The theorem is `CellGeometry._scalar_forms.contract`.

The model: the rounded steps on the card (`table`, `kron`, `add_into`, `mm`, `hm`, `evaluate`), for all sizes. The
exact matrices that Arb computes from the tables of the bases are `scalarData`; `G_theta` is any Arb matrix that
contains the exact one (assumption (D)).

The tables are defined from bases of polynomials (`Bases`): orthonormality is the only property that is assumed. The
entries of line `IntervalBasis.__init__` are then the integrals that they are.

ONE RESTRICTION against the page: the first inequality is proved for a function `f` with continuous first derivatives.
The page has all `f` with square-integrable first derivatives (weight `r`); the step from the one to the other
(density) is not here. The second inequality is proved for every `g` with `∫∫ |g|^2 / r` finite, as on the page.
-/

open NSOrbit NSOrbit.KitFloat Common arith.backends arith.kernels.balls
open Polynomial (C derivative)
open MeasureTheory
open scoped Matrix Polynomial ComplexConjugate ComplexOrder Kronecker

namespace cells.cell_geometry

namespace Bases

variable {r1 r2 z1 z2 : ℝ} {axis : Bool} (B : Bases r1 r2 z1 z2 axis) {Q q : ℕ}
  {f fr fz : ℝ × ℝ → ℂ}

include B

/-! #### The second inequality -/

/-- **The second inequality of `_scalar_forms`**, for every `g` with `∫∫ |g|^2 / r` finite and every cut `N`. -/
theorem inequality_g (sz : Sizes Q q) (g : ℝ × ℝ → ℂ)
    (hg : MemLp (fun p => g p / ((Real.sqrt p.1 : ℝ) : ℂ)) 2 (mu2 r1 r2 z1 z2)) (N : ℕ) (hN : Q + 1 ≤ N) :
    (∑ l : Fin (Q + 1), Cells.qf (cx (GthetaM (scalarData B Q q) axis)) (fun j => coefM B g j l)) +
      (if axis then 0 else r2⁻¹ * tailSum N Q (fun j l => ‖coefM B g j l‖ ^ 2)) ≤
    ∫ p, ‖g p‖ ^ 2 / p.1 ∂mu2 r1 r2 z1 z2 := by
  have hr := B.hb.lt
  have hz := B.hc.lt
  have r0 := B.r1_nonneg
  have r2pos : 0 < r2 := lt_of_le_of_lt r0 hr
  set d := scalarData B Q q with hd
  set G : ℝ × ℝ → ℂ := fun p => g p / ((Real.sqrt p.1 : ℝ) : ℂ) with hG
  have ae : ∀ᵐ p ∂mu2 r1 r2 z1 z2, (0 < p.1 ∧ p.1 ∈ Set.Icc r1 r2) ∧ p.2 ∈ Set.Icc z1 z2 := by
    have one : ∀ᵐ x ∂mu1 r1 r2, x ≠ r1 := ae_restrict_of_ae (Measure.ae_ne volume r1)
    have fst : ∀ᵐ p ∂mu2 r1 r2 z1 z2, p.1 ≠ r1 :=
      (Measure.quasiMeasurePreserving_fst (μ := mu1 r1 r2) (ν := mu1 z1 z2)).ae one
    refine ((ae_rect r1 r2 z1 z2).and fst).mono fun p hp => ?_
    refine ⟨⟨lt_of_le_of_lt r0 (lt_of_le_of_ne hp.1.1.1 (Ne.symm hp.2)), hp.1.1⟩, hp.1.2⟩
  have back : ∀ᵐ p ∂mu2 r1 r2 z1 z2, g p = ((Real.sqrt p.1 : ℝ) : ℂ) * G p := ae.mono fun p hp => by
    have s : ((Real.sqrt p.1 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 hp.1.1).ne'
    exact (mul_div_cancel₀ (g p) s).symm
  have rhs : ∫ p, ‖g p‖ ^ 2 / p.1 ∂mu2 r1 r2 z1 z2 = ∫ p, ‖G p‖ ^ 2 ∂mu2 r1 r2 z1 z2 := by
    refine integral_congr_ae (ae.mono fun p hp => ?_)
    simp only [hG, norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs,
      Real.sq_sqrt hp.1.1.le]
  -- a bounded factor keeps `G` square-integrable
  have mul_bdd : ∀ φ : ℝ → ℝ, Continuous φ →
      MemLp (fun p : ℝ × ℝ => ((φ p.1 : ℝ) : ℂ) * G p) 2 (mu2 r1 r2 z1 z2) := by
    intro φ cφ
    obtain ⟨C0, hC⟩ := (isCompact_Icc (a := r1) (b := r2)).exists_bound_of_continuousOn cφ.continuousOn
    have m : AEStronglyMeasurable (fun p : ℝ × ℝ => ((φ p.1 : ℝ) : ℂ)) (mu2 r1 r2 z1 z2) :=
      (Complex.continuous_ofReal.comp (cφ.comp continuous_fst)).aestronglyMeasurable
    refine MemLp.of_le_mul (c := C0) hg (m.mul hg.1) (ae.mono fun p hp => ?_)
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (hC p.1 hp.1.2) (norm_nonneg _)
  have mg : MemLp g 2 (mu2 r1 r2 z1 z2) :=
    (mul_bdd _ Real.continuous_sqrt).ae_eq (back.mono fun p hp => hp.symm)
  set co := coefV B g (Q + 1) with hco
  have rows : (∑ l : Fin (Q + 1), Cells.qf (cx (GthetaM d axis)) (fun j => coefM B g j l)) =
      Cells.qf (cx (kronE (GthetaM d axis) (1 : Matrix (Fin (Q + 1)) (Fin (Q + 1)) ℝ))) co := by
    rw [qf_kron_one]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [hco, coefV_apply]
  rw [rows, rhs]
  by_cases ha : axis = true
  · subst ha
    rw [if_pos rfl, add_zero]
    have r10 := B.on_axis rfl
    set α : Fin (Q + 1) → ℝ → ℝ := fun i x => Real.sqrt x * (x * (B.b i).eval x) with hα
    set γ : Fin (Q + 1) → ℝ → ℝ := fun l y => (B.c l).eval y with hγ
    have cα : ∀ i, Continuous (α i) := fun i =>
      Real.continuous_sqrt.mul (continuous_id.mul (B.b i).continuous)
    have cγ : ∀ l, Continuous (γ l) := fun l => (B.c l).continuous
    have eA : ∀ i j, d.gRsq i j = ∫ x, α i x * α j x ∂mu1 r1 r2 := by
      intro i j
      rw [hd, B.Rsq_data rfl, ip, int_mu1 hr.le]
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le hr.le] at hx
      have s := Real.mul_self_sqrt (r0.trans hx.1)
      simp only [hα, trp, eq_self_iff_true, if_true, Polynomial.eval_mul, Polynomial.eval_X]
      linear_combination (-(x * (B.b i).eval x * (x * (B.b j).eval x))) * s
    have eB : ∀ i j : Fin (Q + 1), (1 : Matrix (Fin (Q + 1)) (Fin (Q + 1)) ℝ) i j =
        ∫ y, γ i y * γ j y ∂mu1 z1 z2 := by
      intro i j
      rw [int_mu1 hz.le, Matrix.one_apply]
      have o := B.hc.orth i j
      simp only [ip, one_mul, Fin.val_inj] at o
      rw [← o]
      refine intervalIntegral.integral_congr fun y _ => ?_
      simp [hγ]
    have pd := B.gRsq_pos (Q := Q) (q := q) rfl
    have bes := tensor_bessel α γ cα cγ G hg d.gRsq 1 eA eB
      (cx (kronE d.gRsq⁻¹ (1 : Matrix (Fin (Q + 1)) (Fin (Q + 1)) ℝ)) *ᵥ co) co
      (fun i l => by
        rw [hco, coefV_apply, coefM, mom]
        refine integral_congr_ae (back.mono fun p hp => ?_)
        dsimp only
        rw [hp]
        simp only [hα, hγ, lw, eq_self_iff_true, if_true, Polynomial.eval_mul, Polynomial.eval_X, Complex.ofReal_mul]
        ring)
      (by
        rw [Matrix.mulVec_mulVec, ← cx_mul, kronE_mul,
          Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 pd.isUnit), one_mul, kronE_one, cx_one,
          Matrix.one_mulVec])
    rw [re_star_swap] at bes
    refine le_trans (le_of_eq ?_) bes
    simp only [GthetaM, eq_self_iff_true, if_true]
    rfl
  · rw [Bool.not_eq_true] at ha
    subst ha
    rw [if_neg (by simp)]
    have one : lw false = 1 := lw_false rfl
    have r1pos := B.off_axis rfl
    -- the part `1` of the weight: all coefficients
    have P1 : ∑ j ∈ Finset.range N, ∑ l ∈ Finset.range N, ‖coefM B g j l‖ ^ 2 ≤
        ∫ p, ‖g p‖ ^ 2 ∂mu2 r1 r2 z1 z2 := by
      have eI : ∀ (n : ℕ) (s t : ℝ) (p : ℕ → ℝ[X]), s ≤ t → OrthoBasis s t 1 p → ∀ i j : Fin n,
          (1 : Matrix (Fin n) (Fin n) ℝ) i j = ∫ x, (p i).eval x * (p j).eval x ∂mu1 s t := by
        intro n s t p st o i j
        rw [int_mu1 st, Matrix.one_apply]
        have o' := o.orth i j
        simp only [ip, one_mul, Fin.val_inj] at o'
        rw [← o']
        refine intervalIntegral.integral_congr fun y _ => ?_
        simp
      have hb1 : OrthoBasis r1 r2 1 B.b := one ▸ B.hb
      have bes := tensor_bessel (r1 := r1) (r2 := r2) (z1 := z1) (z2 := z2) (fun i : Fin N => fun x => (B.b i).eval x)
        (fun l : Fin N => fun y => (B.c l).eval y) (fun i => (B.b i).continuous) (fun l => (B.c l).continuous)
        g mg 1 1 (eI N r1 r2 B.b hr.le hb1) (eI N z1 z2 B.c hz.le B.hc) (coefV B g N) (coefV B g N)
        (fun i l => by
          rw [coefV_apply, coefM, mom, one, one_mul])
        (by rw [kronE_one, cx_one, Matrix.one_mulVec])
      have e : (star (coefV B g N) ⬝ᵥ coefV B g N).re = ∑ k, ‖coefV B g N k‖ ^ 2 := by
        rw [dotProduct, Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Pi.star_apply, ← starRingEnd_apply, Complex.conj_mul']
        norm_cast
      rw [e, show (∑ k, ‖coefV B g N k‖ ^ 2) =
          ∑ j ∈ Finset.range N, ∑ l ∈ Finset.range N, ‖coefM B g j l‖ ^ 2 from
        sum_pairs N fun j l => ‖coefM B g j l‖ ^ 2] at bes
      exact bes
    -- the part `(r_2 - r) / r`
    set φ : ℝ → ℝ := fun x => Real.sqrt (r2 - x) with hφ
    have cφ : Continuous φ := Real.continuous_sqrt.comp (continuous_const.sub continuous_id)
    set G2 : ℝ × ℝ → ℂ := fun p => ((φ p.1 : ℝ) : ℂ) * G p with hG2
    have P2 : Cells.qf (cx (kronE (quadM d.gW d.gA) (1 : Matrix (Fin (Q + 1)) (Fin (Q + 1)) ℝ))) co ≤
        ∫ p, ‖G2 p‖ ^ 2 ∂mu2 r1 r2 z1 z2 := by
      set α : Fin Q → ℝ → ℝ := fun i x => φ x * (Real.sqrt x * (B.b i).eval x) with hα
      set γ : Fin (Q + 1) → ℝ → ℝ := fun l y => (B.c l).eval y with hγ
      have cα : ∀ i, Continuous (α i) := fun i => cφ.mul (Real.continuous_sqrt.mul (B.b i).continuous)
      have cγ : ∀ l, Continuous (γ l) := fun l => (B.c l).continuous
      have sq : ∀ x ∈ Set.Icc r1 r2, φ x * φ x = r2 - x ∧ Real.sqrt x * Real.sqrt x = x := fun x hx =>
        ⟨Real.mul_self_sqrt (sub_nonneg.2 hx.2), Real.mul_self_sqrt (r0.trans hx.1)⟩
      have eA : ∀ i j, d.gA i j = ∫ x, α i x * α j x ∂mu1 r1 r2 := by
        intro i j
        rw [hd, B.gA_eq, one, one_mul, ip, int_mu1 hr.le]
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [Set.uIcc_of_le hr.le] at hx
        obtain ⟨s1, s2⟩ := sq x hx
        simp only [hα, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        linear_combination (-((B.b i).eval x * (B.b j).eval x * (Real.sqrt x * Real.sqrt x))) * s1 -
          ((B.b i).eval x * (B.b j).eval x * (r2 - x)) * s2
      have eB : ∀ i j : Fin (Q + 1), (1 : Matrix (Fin (Q + 1)) (Fin (Q + 1)) ℝ) i j =
          ∫ y, γ i y * γ j y ∂mu1 z1 z2 := by
        intro i j
        rw [int_mu1 hz.le, Matrix.one_apply]
        have o := B.hc.orth i j
        simp only [ip, one_mul, Fin.val_inj] at o
        rw [← o]
        refine intervalIntegral.integral_congr fun y _ => ?_
        simp [hγ]
      have pd := B.gA_pos (Q := Q) (q := q) rfl
      set v := cx (kronE d.gW (1 : Matrix (Fin (Q + 1)) (Fin (Q + 1)) ℝ)) *ᵥ co with hv
      have bes := tensor_bessel α γ cα cγ G2 (mul_bdd φ cφ) d.gA 1 eA eB
        (cx (kronE d.gA⁻¹ (1 : Matrix (Fin (Q + 1)) (Fin (Q + 1)) ℝ)) *ᵥ v) v
        (fun i l => by
          have hi := i.isLt
          have deg : ((C r2 - Polynomial.X) * B.b i).natDegree < Q + 1 :=
            (mul_natDeg (C_X_natDegree _) (B.hb.natDeg _).le).trans_lt (by omega)
          have rp := rep B.hb ((C r2 - Polynomial.X) * B.b i) deg (fun j => d.gW i j) fun j => B.gW_eq i j
          have m := mom_rep (z1 := z1) (z2 := z2) (lw false) _ (B.c l) _ _ rp mg
          rw [one, one_mul] at m
          have lhs : v (finProdFinEquiv (i, l)) =
              mom r1 r2 z1 z2 ((C r2 - Polynomial.X) * B.b i) (B.c l) g := by
            rw [m, hv, kronE_one_mulVec]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hco, coefV_apply, coefM, one]
          rw [lhs, mom]
          refine integral_congr_ae ((ae.and back).mono fun p hp => ?_)
          obtain ⟨s1, s2⟩ := sq p.1 hp.1.1.2
          have s1c : ((φ p.1 : ℝ) : ℂ) * ((φ p.1 : ℝ) : ℂ) = (r2 : ℂ) - (p.1 : ℂ) := by
            exact_mod_cast s1
          dsimp only
          rw [hp.2]
          simp only [hG2, hα, hγ, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
            Complex.ofReal_mul, Complex.ofReal_sub]
          linear_combination (-((((B.b i).eval p.1 : ℝ) : ℂ) * (((B.c l).eval p.2 : ℝ) : ℂ) *
            ((Real.sqrt p.1 : ℝ) : ℂ) * G p)) * s1c)
        (by
          rw [Matrix.mulVec_mulVec, ← cx_mul, kronE_mul,
            Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 pd.isUnit), one_mul, kronE_one, cx_one,
            Matrix.one_mulVec])
      rw [re_star_swap] at bes
      refine le_trans (le_of_eq ?_) bes
      change _ = Cells.qf (cx (kronE d.gA⁻¹ (1 : Matrix (Fin (Q + 1)) (Fin (Q + 1)) ℝ))) v
      rw [hv, ← qf_real_pull]
      have q1 := quad_kron d.gW (1 : Matrix (Fin (Q + 1)) (Fin (Q + 1)) ℝ) d.gA 1
      rw [inv_one, quadM_one] at q1
      rw [q1]
    -- `∫ |G|^2 = (1 / r_2) (∫ |g|^2 + ∫ |G2|^2)`
    have total : ∫ p, ‖G p‖ ^ 2 ∂mu2 r1 r2 z1 z2 =
        r2⁻¹ * (∫ p, ‖g p‖ ^ 2 ∂mu2 r1 r2 z1 z2 + ∫ p, ‖G2 p‖ ^ 2 ∂mu2 r1 r2 z1 z2) := by
      have i1 : Integrable (fun p => ‖g p‖ ^ 2) (mu2 r1 r2 z1 z2) := (memLp_two_iff_integrable_sq_norm mg.1).1 mg
      have i2 : Integrable (fun p => ‖G2 p‖ ^ 2) (mu2 r1 r2 z1 z2) :=
        (memLp_two_iff_integrable_sq_norm (mul_bdd φ cφ).1).1 (mul_bdd φ cφ)
      rw [← integral_add i1 i2, ← integral_const_mul]
      refine integral_congr_ae ((ae.and back).mono fun p hp => ?_)
      have a1 := Real.sq_sqrt hp.1.1.1.le
      have a2 : φ p.1 ^ 2 = r2 - p.1 := Real.sq_sqrt (sub_nonneg.2 hp.1.1.2.2)
      dsimp only
      rw [hp.2]
      simp only [hG2, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, a1, a2]
      rw [eq_inv_mul_iff_mul_eq₀ r2pos.ne']
      ring
    have whole : Cells.qf (cx (kronE (GthetaM d false) (1 : Matrix (Fin (Q + 1)) (Fin (Q + 1)) ℝ))) co =
        r2⁻¹ * ((∑ j ∈ Finset.range (Q + 1), ∑ l ∈ Finset.range (Q + 1), ‖coefM B g j l‖ ^ 2) +
          Cells.qf (cx (kronE (quadM d.gW d.gA) (1 : Matrix (Fin (Q + 1)) (Fin (Q + 1)) ℝ))) co) := by
      have r2e : d.gR2 = r2 := rfl
      have e : kronE (GthetaM d false) (1 : Matrix (Fin (Q + 1)) (Fin (Q + 1)) ℝ) =
          r2⁻¹ • (1 + kronE (quadM d.gW d.gA) (1 : Matrix (Fin (Q + 1)) (Fin (Q + 1)) ℝ)) := by
        rw [← kronE_one (Q + 1) (Q + 1)]
        ext I J
        simp only [GthetaM, Bool.false_eq_true, if_false, Gtheta, r2e, kronE, Matrix.smul_apply,
          Matrix.add_apply, smul_eq_mul]
        ring
      have smul : ∀ (c : ℝ) (A : Matrix (Fin ((Q + 1) * (Q + 1))) (Fin ((Q + 1) * (Q + 1))) ℝ),
          Cells.qf (cx (c • A)) co = c * Cells.qf (cx A) co := by
        intro c A
        have : cx (c • A) = (c : ℂ) • cx A := by
          ext i j
          simp [cx]
        rw [this]
        simp [Cells.qf, Matrix.smul_mulVec, dotProduct_smul]
      have one' : Cells.qf (cx (1 : Matrix (Fin ((Q + 1) * (Q + 1))) (Fin ((Q + 1) * (Q + 1))) ℝ)) co =
          ∑ j ∈ Finset.range (Q + 1), ∑ l ∈ Finset.range (Q + 1), ‖coefM B g j l‖ ^ 2 := by
        rw [← sum_pairs (Q + 1) fun j l => ‖coefM B g j l‖ ^ 2]
        refine (qf_diag _ (fun _ => 1) co fun k => ?_).trans (Finset.sum_congr rfl fun k _ => ?_)
        · rw [cx_one, Matrix.one_mulVec, Complex.ofReal_one, one_mul]
        · rw [one_mul]
          rfl
      rw [e, smul, cx_add, qf_add, one']
    rw [whole, total]
    have split := sum_split hN fun j l => ‖coefM B g j l‖ ^ 2
    have inv0 : 0 ≤ r2⁻¹ := inv_nonneg.2 r2pos.le
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ inv0
    linarith

end Bases

/-! ### The contract -/

/-- The rows and columns of `M` for the side `r = r1` are zero on an axis cell. -/
lemma Mmat_axis_rows {r1 r2 z1 z2 : ℝ} (B : Bases r1 r2 z1 z2 true) (Q q : ℕ) (sz : Sizes Q q)
    (k : Fin ((Q + 1) * (Q + 1) + (1 * (q + 1) + 1 * (q + 1) + 2 * (q + 1))))
    (lo : (Q + 1) * (Q + 1) ≤ k.val) (hi : k.val < (Q + 1) * (Q + 1) + (q + 1)) (k' : Fin _) :
    Mmat (scalarData B Q q) true k k' = 0 ∧ Mmat (scalarData B Q q) true k' k = 0 := by
  have jlt : k.val - (Q + 1) * (Q + 1) < 1 * (q + 1) := by omega
  obtain ⟨j, hj⟩ : ∃ j : Fin (1 * (q + 1)), j.val = k.val - (Q + 1) * (Q + 1) := ⟨⟨_, jlt⟩, rfl⟩
  have kj : Fin.cast (size_eq (Q + 1) (q + 1)) k =
      Fin.castAdd (2 * (q + 1)) (Fin.castAdd (1 * (q + 1)) (Fin.natAdd ((Q + 1) * (Q + 1)) j)) := by
    apply Fin.ext
    simp [hj]
    omega
  have zlo : (scalarData B Q q).lo = 0 := Matrix.ext fun _ _ => rfl
  have cR : ∀ r, byR (scalarData B Q q) r (Fin.cast (size_eq (Q + 1) (q + 1)) k) = 0 := by
    intro r
    rw [kj]
    unfold byR hcatR
    simp only [Matrix.of_apply, Fin.addCases_left, Fin.addCases_right]
    rw [zlo]
    simp [kronE]
  have cZ : ∀ r, byZ (scalarData B Q q) r (Fin.cast (size_eq (Q + 1) (q + 1)) k) = 0 := by
    intro r
    have jb : j.val < 2 * (q + 1) := by have := j.isLt; omega
    have e : Fin.cast (widthz (Q + 1) (q + 1)).symm (Fin.cast (size_eq (Q + 1) (q + 1)) k) =
        Fin.castAdd ((q + 1) * 1) (Fin.castAdd ((q + 1) * 1)
          (Fin.natAdd ((Q + 1) * (Q + 1)) (⟨j.val, jb⟩ : Fin (2 * (q + 1))))) := by
      rw [kj]
      apply Fin.ext
      simp
    unfold byZ castM
    simp only [Matrix.submatrix_apply, id_eq, e]
    unfold hcatR
    simp only [Matrix.of_apply, Fin.addCases_left, Fin.addCases_right, Matrix.zero_apply]
  have sel : ∀ a, selM ((Q + 1) * (Q + 1)) (1 * (q + 1) + 1 * (q + 1) + 2 * (q + 1)) a k = 0 := by
    intro a
    have : k ≠ Fin.castAdd (1 * (q + 1) + 1 * (q + 1) + 2 * (q + 1)) a := fun e => by
      have h := congrArg Fin.val e
      simp at h
      have := a.isLt
      omega
    simp [selM, this]
  have col : ∀ k', Mmat (scalarData B Q q) true k' k = 0 := by
    intro k'
    have t1 : embedM (e := 1 * (q + 1) + 1 * (q + 1) + 2 * (q + 1)) (Gmat (scalarData B Q q) true) k' k = 0 := by
      unfold embedM
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun a _ => by rw [sel, mul_zero]
    have t2 : ∀ {m : ℕ} (Y : Matrix (Fin m) (Fin (width (Q + 1) (q + 1))) ℝ) (K : Matrix (Fin m) (Fin m) ℝ),
        (∀ r, Y r (Fin.cast (size_eq (Q + 1) (q + 1)) k) = 0) →
        (Yᵀ * (K * Y)).submatrix (Fin.cast (size_eq (Q + 1) (q + 1))) (Fin.cast (size_eq (Q + 1) (q + 1))) k' k
          = 0 := by
      intro m Y K z
      rw [Matrix.submatrix_apply, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun a _ => ?_
      have : (K * Y) a (Fin.cast (size_eq (Q + 1) (q + 1)) k) = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun b _ => by rw [z, mul_zero]
      rw [this, mul_zero]
    unfold Mmat
    rw [Matrix.add_apply, Matrix.add_apply, t1, t2 _ _ cR, t2 _ _ cZ, add_zero, add_zero]
  refine ⟨?_, col k'⟩
  have herm := (Mmat_posSemidef (scalarData B Q q) true (B.good sz)).1
  have sym := congrFun (congrFun herm.eq k') k
  rw [Matrix.conjTranspose_apply, star_trivial, col] at sym
  exact sym

/-- **Contract of `CellGeometry._scalar_forms`.** `scalarData B Q q` are the exact matrices that Arb computes from the
tables of the bases `B`. A run without a report gives balls that enclose `M` and Arb numbers that contain `G`. `M` is
symmetric and `>= 0`, `G` is symmetric and `> 0`, on an axis cell the rows and columns of `M` for the side `r = r1`
are zero, and the two inequalities of the page hold, for every cut `N` of the sums `Σ'`. The first one for `f` with
continuous first derivatives only (the page asks only for square-integrable ones). -/
theorem CellGeometry._scalar_forms.contract (M : ArithModel) (ar : arith.MatrixCallsLong.Backend)
    (fits : arith.MatrixCallsLong.BackendFits ar) (dispatch : Bool) (smw : ℕ) {r1 r2 z1 z2 : ℝ} {axis : Bool}
    (B : Bases r1 r2 z1 z2 axis) {Q q : ℕ} (sz : Sizes Q q)
    {out : BallMat .real ((Q + 1) * (Q + 1) + (1 * (q + 1) + 1 * (q + 1) + 2 * (q + 1)))
        ((Q + 1) * (Q + 1) + (1 * (q + 1) + 1 * (q + 1) + 2 * (q + 1))) ×
      (Fin (Q + 1) → Fin (Q + 1) → Arb) × Bool}
    (returned : out ∈ CellGeometry._scalar_forms M ar dispatch smw (scalarData B Q q) axis)
    (no_report : out.2.2 = false) :
    let Mx := Mmat (scalarData B Q q) axis
    let Gx := GthetaM (scalarData B Q q) axis
    (EnclosesMat out.1 (cx Mx) ∧ ∀ i j, (out.2.1 i j).Contains (Gx i j)) ∧
    ((cx Mx).PosSemidef ∧ Gx.PosDef) ∧
    (axis = true → ∀ k k', (Q + 1) * (Q + 1) ≤ k.val → k.val < (Q + 1) * (Q + 1) + (q + 1) →
      Mx k k' = 0 ∧ Mx k' k = 0) ∧
    (∀ f fr fz : ℝ × ℝ → ℂ, C1Field f fr fz → ∀ N, Q + 1 ≤ N →
      Cells.qf (cx Mx) (xf B f Q q) + rlow axis r1 * tailSum N Q (fun j l =>
          (lamv axis (kof r1 r2) j + lamv false (kof z1 z2) l) * ‖coefM B f j l‖ ^ 2) ≤
        en r1 r2 z1 z2 Polynomial.X 1 fr + en r1 r2 z1 z2 Polynomial.X 1 fz) ∧
    (∀ g : ℝ × ℝ → ℂ, MemLp (fun p => g p / ((Real.sqrt p.1 : ℝ) : ℂ)) 2 (mu2 r1 r2 z1 z2) → ∀ N, Q + 1 ≤ N →
      (∑ l : Fin (Q + 1), Cells.qf (cx Gx) (fun j => coefM B g j l)) +
          (if axis then 0 else r2⁻¹ * tailSum N Q (fun j l => ‖coefM B g j l‖ ^ 2)) ≤
        ∫ p, ‖g p‖ ^ 2 / p.1 ∂mu2 r1 r2 z1 z2) := by
  intro Mx Gx
  refine ⟨CellGeometry._scalar_forms.arithmetic M ar fits dispatch smw _ axis returned no_report,
    ⟨cx_posSemidef (Mmat_posSemidef _ _ (B.good sz)), B.Gtheta_pos⟩, ?_,
    fun f fr fz h N hN => B.inequality_f sz h N hN, fun g hg N hN => B.inequality_g sz g hg N hN⟩
  intro on k k' lo hi
  subst on
  exact Mmat_axis_rows B Q q sz k lo hi k'

/-! ### There is a run -/

/-- All matrices zero, `Q' = 1`, `q' = 1`. -/
def zeroData : ScalarData 1 1 0 1 where
  lr := 0
  lz := 0
  b1 := 0
  A1 := 0
  b2 := 0
  A2 := 0
  b3 := 0
  A3 := 0
  b := 0
  lo := 0
  hi := 0
  Mr := 0
  Pq := 0
  rho := 0
  DX := 0
  Cz := 0
  zlo := 0
  zhi := 0
  rhoq := 0
  gR2 := 0
  gW := 0
  gA := 0
  gRsq := 0

/-- The model has a run without a report (shown on zero matrices: `table` is known to have a result only for numbers
that are exact doubles). -/
theorem CellGeometry._scalar_forms.exists_result (M : ArithModel) (ar : arith.MatrixCallsLong.Backend) :
    ∃ out, out ∈ CellGeometry._scalar_forms M ar true 400000000 zeroData false ∧ out.2.2 = false := by
  have s0 : ∀ {m n : ℕ} {x : Matrix (Fin m) (Fin n) ℝ}, x = 0 → Small 100 x := fun h i j =>
    ⟨0, by norm_num, by simp [h]⟩
  have s1 : ∀ {n : ℕ}, Small 100 (1 : Matrix (Fin n) (Fin n) ℝ) := fun {n} i j => by
    by_cases h : i = j
    · exact ⟨1, by norm_num, by rw [h, Matrix.one_apply_eq, Int.cast_one]⟩
    · exact ⟨0, by norm_num, by rw [Matrix.one_apply_ne h, Int.cast_zero]⟩
  have dr : Matrix.diagonal (zeroData.lr) = 0 := by simp [zeroData]
  have dz : Matrix.diagonal (zeroData.lz) = 0 := by simp [zeroData]
  have q1 : quadM zeroData.b1 zeroData.A1 = 0 := by simp [quadM, zeroData]
  have q2 : quadM zeroData.b2 zeroData.A2 = 0 := by simp [quadM, zeroData]
  have q3 : quadM zeroData.b3 zeroData.A3 = 0 := by simp [quadM, zeroData]
  obtain ⟨G1, h1⟩ := kronT_exists M (s0 dr) s1
  obtain ⟨G2, h2⟩ := kronT_exists M s1 (s0 dz)
  obtain ⟨G3, h3⟩ := kronT_exists M (s0 q1) s1
  obtain ⟨G4, h4⟩ := kronT_exists M (s0 q2) (s0 q3)
  obtain ⟨B1, b1⟩ := kronT_exists M (x := -zeroData.b) (y := zeroData.Pq) (s0 (by simp [zeroData])) (s0 rfl)
  obtain ⟨B2, b2⟩ := kronT_exists M (x := zeroData.lo) (y := (1 : Matrix (Fin 1) (Fin 1) ℝ)) (s0 rfl) s1
  obtain ⟨B3, b3⟩ := kronT_exists M (x := zeroData.hi) (y := (1 : Matrix (Fin 1) (Fin 1) ℝ)) (s0 rfl) s1
  obtain ⟨C1, c1⟩ := kronT_exists M (x := -zeroData.rho) (y := zeroData.DX) (s0 (by simp [zeroData])) (s0 rfl)
  obtain ⟨C3, c3⟩ := kronT_exists M (x := zeroData.Cz) (y := zeroData.zlo) (s0 rfl) (s0 rfl)
  obtain ⟨C4, c4⟩ := kronT_exists M (x := zeroData.Cz) (y := zeroData.zhi) (s0 rfl) (s0 rfl)
  obtain ⟨Kr, kr⟩ := kronT_exists M (x := zeroData.Mr⁻¹) (y := (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (s0 (by simp [zeroData])) s1
  obtain ⟨Kz, kz⟩ := kronT_exists M (x := zeroData.rhoq⁻¹) (y := (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (s0 (by simp [zeroData])) s1
  obtain ⟨Pr, pr⟩ := mm_real.exists_result M ar true 400000000 Kr
    (hcat (hcat (hcat B1 B2) B3) (zeroB (1 * 1) (2 * 1))) (Or.inl (by norm_num [arith.MatrixCalls.isC]))
    (fun h => absurd h (by norm_num [width]))
  obtain ⟨Pz, pz⟩ := mm_real.exists_result M ar true 400000000 Kz
    (castC (widthz 1 1) (hcat (hcat (hcat C1 (zeroB (1 * 1) (2 * 1))) C3) C4)) (Or.inl (by norm_num [arith.MatrixCalls.isC]))
    (fun h => absurd h (by norm_num [width]))
  have hmr : ∀ (A B : BallMat .real (1 * 1) (width 1 1)), ∃ H, (H, false) ∈ hmR M ar true 400000000 A B := by
    intro A B
    have short : arith.MatrixCalls.hm_short true 400000000 (1 * 1) (width 1 1) (width 1 1) := by
      unfold arith.MatrixCalls.hm_short
      rw [if_pos rfl]
      exact Or.inl ⟨by norm_num, by norm_num [width]⟩
    exact hm_exists M ar true 400000000 (k₁ := .real) (k₂ := .real) A B short (by norm_num [width])
  obtain ⟨Hr, hr⟩ := hmr (hcat (hcat (hcat B1 B2) B3) (zeroB (1 * 1) (2 * 1))) Pr
  obtain ⟨Hz, hz⟩ := hmr (castC (widthz 1 1) (hcat (hcat (hcat C1 (zeroB (1 * 1) (2 * 1))) C3) C4)) Pz
  have gt : (fun i j => (⟨GthetaM zeroData false i j, 0, le_rfl⟩ : Arb)) ∈
      (Prog.any fun Gt : Fin 1 → Fin 1 → Arb => ∀ i j, (Gt i j).Contains (GthetaM zeroData false i j)) := by
    intro i j
    change |GthetaM zeroData false i j - GthetaM zeroData false i j| ≤ (0 : ℝ)
    rw [sub_self, abs_zero]
  unfold CellGeometry._scalar_forms
  simp only [Prog.mem_bind, Prog.mem_pure]
  exact ⟨_, ⟨G1, h1, G2, h2, G3, h3, G4, h4, B1, b1, B2, b2, B3, b3, C1, c1, C3, c3, C4, c4, Kr, kr, Kz, kz,
    (Pr, false), pr, (Pz, false), pz, (Hr, false), hr, (Hz, false), hz, _, gt, rfl⟩, rfl⟩

/-- The data of the contract exist: bases on a cell off the axis and on a cell on the axis, sizes that the program
allows, and a backend that fits. NOT shown: a run without report on `scalarData B Q q` itself (`exists_result` is on
the zero matrices). -/
example : Nonempty (Bases 1 2 0 1 false) ∧ Nonempty (Bases 0 1 0 1 true) ∧ Sizes 4 2 ∧
    ∃ ar : arith.MatrixCallsLong.Backend, arith.MatrixCallsLong.BackendFits ar := by
  refine ⟨Bases.exists_ (by norm_num) (by norm_num) (fun h => by cases h) (fun _ => by norm_num),
    Bases.exists_ (by norm_num) (by norm_num) (fun _ => rfl) (fun h => by cases h), ⟨by norm_num, by norm_num⟩, ?_⟩
  obtain ⟨S, _, h⟩ := arith.MatrixCallsLong.BackendFits.exists_backend true
  exact ⟨S, h⟩

end cells.cell_geometry

#print axioms cells.cell_geometry.CellGeometry._scalar_forms.contract
#print axioms cells.cell_geometry.CellGeometry._scalar_forms.exists_result
