import Audit.cells.CellGeometryFields

/-!
# `CellGeometry._scalar_forms`: the first inequality
-/

open NSOrbit NSOrbit.KitFloat Common arith.backends arith.kernels.balls
open Polynomial (C derivative)
open MeasureTheory
open scoped Matrix Polynomial ComplexConjugate ComplexOrder Kronecker

namespace cells.cell_geometry

/-- `r_low`. -/
noncomputable def rlow (axis : Bool) (r1 : ℝ) : ℝ := if axis then 1 else r1

namespace Bases

variable {r1 r2 z1 z2 : ℝ} {axis : Bool} (B : Bases r1 r2 z1 z2 axis) {Q q : ℕ}
  {f fr fz : ℝ × ℝ → ℂ}

include B

/-- **(a) in `r`.** Bessel's inequality for the tests `b_j' c_l`, weight `L (1 - x^2)`. -/
lemma boundA_r (h : C1Field f fr fz) (N : ℕ) :
    ∑ j ∈ Finset.range N, ∑ l ∈ Finset.range N, lamv axis (kof r1 r2) j * ‖coefM B f j l‖ ^ 2 ≤
      en r1 r2 z1 z2 (lw axis * legS (kof r1 r2) (cof r1 r2)) 1 fr := by
  have hr := B.hb.lt
  have hz := B.hc.lt
  set w := lw axis * legS (kof r1 r2) (cof r1 r2) with hw
  set a : Fin (N * N) → ℂ := coefV B f N with ha
  set v : Fin (N * N) → ℂ := fun k => (lamv axis (kof r1 r2) (finProdFinEquiv.symm k).1.val : ℂ) * a k with hv
  have side : ∀ t, w.eval t = 0 → ∀ P : ℝ[X], (w * P).eval t = 0 := fun t e P => by
    rw [Polynomial.eval_mul, e, zero_mul]
  have w1 : w.eval r1 = 0 := by rw [hw, Polynomial.eval_mul, legS_left hr, mul_zero]
  have w2 : w.eval r2 = 0 := by rw [hw, Polynomial.eval_mul, legS_right hr, mul_zero]
  have mf : MemLp f 2 (mu2 r1 r2 z1 z2) := memLp_rect h.cf
  have key := tensor_weighted hr.le hz.le w 1
    (fun x hx => by
      rw [hw, Polynomial.eval_mul]
      exact mul_nonneg (B.lw_nonneg x hx) (legS_bounds hr hx).1)
    (fun _ _ => by simp) (fun i : Fin N => derivative (B.b i)) (fun l : Fin N => B.c l) h.cr a v
    (fun i l => by
      have ibp := mom_ibp_r (z1 := z1) (z2 := z2) hr.le (w * derivative (B.b i)) (1 * B.c l) h.cf h.cr h.dr
      rw [ibp]
      simp only [side r1 w1, side r2 w2, Complex.ofReal_zero, zero_mul, sub_self, mul_zero, integral_zero,
        zero_sub, one_mul]
      rw [hw, B.hb.deriv_sigma B.on_axis, mom_neg_left, neg_neg]
      have e : (lamv axis (kof r1 r2) i • (lw axis * B.b i)) =
          ∑ _k : Fin 1, lamv axis (kof r1 r2) i • (lw axis * B.b i) := by rw [Fin.sum_univ_one]
      rw [e, mom_sum_left _ _ _ _ mf, Fin.sum_univ_one]
      simp only [hv, ha, coefV, Equiv.symm_apply_apply, coefM])
    (by
      have e1 : gramI r1 r2 w (fun i : Fin N => derivative (B.b i)) =
          Matrix.diagonal fun i : Fin N => lamv axis (kof r1 r2) i := by
        ext i j
        simp only [gramI, Matrix.of_apply, hw, B.hb.orth_deriv B.on_axis, Matrix.diagonal_apply, Fin.val_inj]
      rw [e1, gram_orth B.hc]
      funext k
      obtain ⟨⟨i, l⟩, rfl⟩ := finProdFinEquiv.surjective k
      rw [kronE_one_mulVec, Finset.sum_eq_single i]
      · rw [Matrix.diagonal_apply_eq]
        simp only [hv, Equiv.symm_apply_apply]
      · intro j _ hj
        rw [Matrix.diagonal_apply_ne _ (Ne.symm hj), Complex.ofReal_zero, zero_mul]
      · exact fun h => absurd (Finset.mem_univ _) h)
  refine le_trans (le_of_eq ?_) key
  have e : (star a ⬝ᵥ v).re = ∑ k, lamv axis (kof r1 r2) (finProdFinEquiv.symm k).1.val * ‖a k‖ ^ 2 := by
    rw [dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hv, Pi.star_apply, ← starRingEnd_apply]
    rw [mul_left_comm, Complex.conj_mul', Complex.re_ofReal_mul]
    norm_cast
  rw [e, ← sum_pairs N fun j l => lamv axis (kof r1 r2) j * ‖coefM B f j l‖ ^ 2]
  rfl

/-- **(a) in `z`.** -/
lemma boundA_z (h : C1Field f fr fz) (N : ℕ) :
    ∑ j ∈ Finset.range N, ∑ l ∈ Finset.range N, lamv false (kof z1 z2) l * ‖coefM B f j l‖ ^ 2 ≤
      en r1 r2 z1 z2 (lw axis) (legS (kof z1 z2) (cof z1 z2)) fz := by
  have hr := B.hb.lt
  have hz := B.hc.lt
  set w := legS (kof z1 z2) (cof z1 z2) with hw
  set a : Fin (N * N) → ℂ := coefV B f N with ha
  set v : Fin (N * N) → ℂ := fun k => (lamv false (kof z1 z2) (finProdFinEquiv.symm k).2.val : ℂ) * a k with hv
  have w1 : w.eval z1 = 0 := legS_left hz
  have w2 : w.eval z2 = 0 := legS_right hz
  have mf : MemLp f 2 (mu2 r1 r2 z1 z2) := memLp_rect h.cf
  have hc1 : OrthoBasis z1 z2 (lw false) B.c := B.hc
  have key := tensor_weighted hr.le hz.le (lw axis) w B.lw_nonneg
    (fun y hy => (legS_bounds hz hy).1) (fun i : Fin N => B.b i) (fun l : Fin N => derivative (B.c l)) h.cz a v
    (fun i l => by
      have ibp := mom_ibp_z (r1 := r1) (r2 := r2) hz.le (lw axis * B.b i) (w * derivative (B.c l)) h.cf h.cz h.dz
      rw [ibp]
      simp only [Polynomial.eval_mul, w1, w2, zero_mul, Complex.ofReal_zero, sub_self, mul_zero,
        integral_zero, zero_sub]
      have d := hc1.deriv_sigma (fun e => by simp at e) l
      have one : lw false = 1 := rfl
      rw [one, one_mul, one_mul] at d
      rw [hw, d, mom_neg_right, neg_neg]
      have e : (lamv false (kof z1 z2) l • B.c l) = ∑ _k : Fin 1, lamv false (kof z1 z2) l • B.c l := by
        rw [Fin.sum_univ_one]
      rw [e, mom_sum_right _ _ _ _ mf, Fin.sum_univ_one]
      simp only [hv, ha, coefV, Equiv.symm_apply_apply, coefM])
    (by
      have e1 : gramI z1 z2 w (fun i : Fin N => derivative (B.c i)) =
          Matrix.diagonal fun i : Fin N => lamv false (kof z1 z2) i := by
        ext i j
        have o := hc1.orth_deriv (fun e => by simp at e) i.val j.val
        have one : lw false = 1 := rfl
        rw [one, one_mul] at o
        simp only [gramI, Matrix.of_apply, hw, o, Matrix.diagonal_apply, Fin.val_inj]
      rw [e1, gram_orth B.hb]
      funext k
      obtain ⟨⟨i, l⟩, rfl⟩ := finProdFinEquiv.surjective k
      rw [kronE_oneL_mulVec, Finset.sum_eq_single l]
      · rw [Matrix.diagonal_apply_eq]
        simp only [hv, Equiv.symm_apply_apply]
      · intro j _ hj
        rw [Matrix.diagonal_apply_ne _ (Ne.symm hj), Complex.ofReal_zero, zero_mul]
      · exact fun h => absurd (Finset.mem_univ _) h)
  refine le_trans (le_of_eq ?_) key
  have e : (star a ⬝ᵥ v).re = ∑ k, lamv false (kof z1 z2) (finProdFinEquiv.symm k).2.val * ‖a k‖ ^ 2 := by
    rw [dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hv, Pi.star_apply, ← starRingEnd_apply]
    rw [mul_left_comm, Complex.conj_mul', Complex.re_ofReal_mul]
    norm_cast
  rw [e, ← sum_pairs N fun j l => lamv false (kof z1 z2) l * ‖coefM B f j l‖ ^ 2]
  rfl

/-- **(b).** -/
lemma boundB (h : C1Field f fr fz) (off : axis = false) :
    Cells.qf (cx (kronE (quadM (scalarData B Q q).b1 (scalarData B Q q).A1)
        (1 : Matrix (Fin (Q + 1)) (Fin (Q + 1)) ℝ))) (coefV B f (Q + 1)) ≤
      en r1 r2 z1 z2 ((Polynomial.X - C r1) * legS (kof r1 r2) (cof r1 r2)) 1 fr := by
  have hr := B.hb.lt
  have hz := B.hc.lt
  set d := scalarData B Q q with hd
  set w := (Polynomial.X - C r1) * legS (kof r1 r2) (cof r1 r2) with hw
  set co := coefV B f (Q + 1) with hco
  have w1 : w.eval r1 = 0 := by rw [hw, Polynomial.eval_mul, legS_left hr, mul_zero]
  have w2 : w.eval r2 = 0 := by rw [hw, Polynomial.eval_mul, legS_right hr, mul_zero]
  have mf : MemLp f 2 (mu2 r1 r2 z1 z2) := memLp_rect h.cf
  have one : lw axis = 1 := lw_false off
  have key := tensor_inv hr.le hz.le w 1
    (fun x hx => by
      rw [hw, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact mul_nonneg (sub_nonneg.2 hx.1) (legS_bounds hr hx).1)
    (fun _ _ => by simp) (fun i : Fin (Q - 1) => B.b i) (fun l : Fin (Q + 1) => B.c l) h.cr
    (-(cx (kronE d.b1 (1 : Matrix (Fin (Q + 1)) (Fin (Q + 1)) ℝ)) *ᵥ co))
    (fun i l => by
      have hi := i.isLt
      have ibp := mom_ibp_r (z1 := z1) (z2 := z2) hr.le (w * B.b i) (1 * B.c l) h.cf h.cr h.dr
      rw [ibp]
      simp only [Polynomial.eval_mul, w1, w2, zero_mul, Complex.ofReal_zero, sub_self, mul_zero,
        integral_zero, zero_sub, one_mul]
      have deg : (derivative (w * B.b i)).natDegree < Q + 1 := by
        have h1 : (w * B.b i).natDegree ≤ 1 + 2 + i.val :=
          mul_natDeg (mul_natDeg (X_C_natDegree _) (legS_natDegree _ _)) (B.hb.natDeg _).le
        exact (deriv_natDeg h1).trans_lt (by omega)
      have rp := rep B.hb (derivative (w * B.b i)) deg (fun j => d.b1 i j) fun j => B.b1_eq i j
      have m := mom_rep (z1 := z1) (z2 := z2) (lw axis) _ (B.c l) _ _ rp mf
      rw [one, one_mul] at m
      rw [m, Pi.neg_apply, kronE_one_mulVec]
      refine congrArg Neg.neg (Finset.sum_congr rfl fun j _ => ?_)
      rw [hco, coefV_apply, coefM, one, one_mul])
    (G1 := d.A1) (G2 := 1) (B.A1_gram off).symm (gram_orth B.hc _) (B.A1_pos off) Matrix.PosDef.one
  refine le_trans (le_of_eq ?_) key
  rw [qf_neg_vec, ← qf_real_pull, quad_kron, quadM_one]

/-- **(c).** -/
lemma boundC (h : C1Field f fr fz) (off : axis = false) :
    Cells.qf (cx (kronE (quadM (scalarData B Q q).b2 (scalarData B Q q).A2)
        (quadM (scalarData B Q q).b3 (scalarData B Q q).A3))) (coefV B f (Q + 1)) ≤
      en r1 r2 z1 z2 (Polynomial.X - C r1) (legS (kof z1 z2) (cof z1 z2)) fz := by
  have hr := B.hb.lt
  have hz := B.hc.lt
  set d := scalarData B Q q with hd
  set w := legS (kof z1 z2) (cof z1 z2) with hw
  set co := coefV B f (Q + 1) with hco
  have w1 : w.eval z1 = 0 := legS_left hz
  have w2 : w.eval z2 = 0 := legS_right hz
  have mf : MemLp f 2 (mu2 r1 r2 z1 z2) := memLp_rect h.cf
  have one : lw axis = 1 := lw_false off
  have key := tensor_inv hr.le hz.le (Polynomial.X - C r1) w
    (fun x hx => by
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact sub_nonneg.2 hx.1)
    (fun y hy => (legS_bounds hz hy).1) (fun i : Fin Q => B.b i) (fun l : Fin Q => B.c l) h.cz
    (-(cx (kronE d.b2 d.b3) *ᵥ co))
    (fun i m => by
      have hi := i.isLt
      have hm := m.isLt
      have ibp := mom_ibp_z (r1 := r1) (r2 := r2) hz.le ((Polynomial.X - C r1) * B.b i) (w * B.c m)
        h.cf h.cz h.dz
      rw [ibp]
      simp only [Polynomial.eval_mul, w1, w2, zero_mul, Complex.ofReal_zero, sub_self, mul_zero,
        integral_zero, zero_sub]
      have degr : ((Polynomial.X - C r1) * B.b i).natDegree < Q + 1 :=
        (mul_natDeg (X_C_natDegree _) (B.hb.natDeg _).le).trans_lt (by omega)
      have degz : (derivative (w * B.c m)).natDegree < Q + 1 :=
        (deriv_natDeg (mul_natDeg (legS_natDegree _ _) (B.hc.natDeg _).le)).trans_lt (by omega)
      have rr := rep B.hb ((Polynomial.X - C r1) * B.b i) degr (fun j => d.b2 i j) fun j => B.b2_eq i j
      have rz := rep B.hc (derivative (w * B.c m)) degz (fun j => d.b3 m j) fun j => B.b3_eq m j
      have m1 := mom_rep (z1 := z1) (z2 := z2) (lw axis) _ (derivative (w * B.c m)) _ _ rr mf
      rw [one, one_mul] at m1
      rw [m1, Pi.neg_apply, kronE_mulVec]
      refine congrArg Neg.neg (Finset.sum_congr rfl fun j _ => ?_)
      rw [one_mul, mom_rep_right _ _ _ _ rz mf, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [hco, coefV_apply, coefM, one, one_mul, mul_assoc])
    (G1 := d.A2) (G2 := d.A3) (B.A2_gram off).symm B.A3_gram.symm (B.A2_pos off) B.A3_pos
  refine le_trans (le_of_eq ?_) key
  rw [qf_neg_vec, ← qf_real_pull, quad_kron]

/-- **(d).** -/
lemma boundD (sz : Sizes Q q) (h : C1Field f fr fz) :
    Cells.qf (cx (kronE (scalarData B Q q).Mr⁻¹ (1 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)))
        (cx (byR (scalarData B Q q)) *ᵥ xw (coefV B f (Q + 1)) (fun l => sideR B f r1 l)
          (fun l => sideR B f r2 l) (fun j => sideZ B f z1 j) (fun j => sideZ B f z2 j)) ≤
      en r1 r2 z1 z2 Polynomial.X 1 (fun p => (((xr r1 r2).eval p.1 : ℝ) : ℂ) * fr p) := by
  have hr := B.hb.lt
  have hz := B.hc.lt
  have gap := sz.gap
  set d := scalarData B Q q with hd
  set co := coefV B f (Q + 1) with hco
  have mf : MemLp f 2 (mu2 r1 r2 z1 z2) := memLp_rect h.cf
  have cF : Continuous fun p : ℝ × ℝ => (((xr r1 r2).eval p.1 : ℝ) : ℂ) * fr p :=
    (Complex.continuous_ofReal.comp ((xr r1 r2).continuous.comp continuous_fst)).mul h.cr
  have key := tensor_inv hr.le hz.le Polynomial.X 1
    (fun x hx => by
      rw [Polynomial.eval_X]
      exact B.r1_nonneg.trans hx.1)
    (fun _ _ => by simp) (fun i : Fin Q => trp axis B.b i) (fun l : Fin (q + 1) => B.c l) cF
    (cx (byR d) *ᵥ xw co (fun l => sideR B f r1 l) (fun l => sideR B f r2 l) (fun j => sideZ B f z1 j)
      (fun j => sideZ B f z2 j))
    (fun i l => by
      have hi := i.isLt
      have hl := l.isLt
      -- the moment of `x f_r`
      have e0 : mom r1 r2 z1 z2 (Polynomial.X * trp axis B.b i) (1 * B.c l)
            (fun p => (((xr r1 r2).eval p.1 : ℝ) : ℂ) * fr p) =
          mom r1 r2 z1 z2 (Polynomial.X * xr r1 r2 * trp axis B.b i) (B.c l) fr := by
        unfold mom
        refine integral_congr_ae (ae_of_all _ fun p => ?_)
        simp only [Polynomial.eval_mul, one_mul, Complex.ofReal_mul]
        ring
      have ibp := mom_ibp_r (z1 := z1) (z2 := z2) hr.le (Polynomial.X * xr r1 r2 * trp axis B.b i) (B.c l)
        h.cf h.cr h.dr
      have x2 : (xr r1 r2).eval r2 = 1 := by
        have := sub_ne_zero.2 hr.ne'
        simp only [xr, kof, cof, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        field_simp
        ring
      have x1 : (xr r1 r2).eval r1 = -1 := by
        have := sub_ne_zero.2 hr.ne'
        simp only [xr, kof, cof, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        field_simp
        ring
      have v2 : (Polynomial.X * xr r1 r2 * trp axis B.b i).eval r2 = d.hi i 0 := by
        simp only [hd, scalarData, Matrix.of_apply, Polynomial.eval_mul, Polynomial.eval_X, x2, mul_one, trp]
        cases axis
        · simp only [Bool.false_eq_true, if_false]
          ring
        · simp only [if_true, Polynomial.eval_mul, Polynomial.eval_X]
          ring
      have v1 : (Polynomial.X * xr r1 r2 * trp axis B.b i).eval r1 = -d.lo i 0 := by
        simp only [hd, scalarData, Matrix.of_apply, Polynomial.eval_mul, Polynomial.eval_X, x1, trp]
        by_cases ha : axis = true
        swap
        · rw [Bool.not_eq_true] at ha
          subst ha
          simp only [Bool.false_eq_true, if_false]
          ring
        · subst ha
          simp only [if_true, B.on_axis rfl, zero_mul, neg_zero]
      have edge : (∫ y, (((B.c l).eval y : ℝ) : ℂ) *
            ((((Polynomial.X * xr r1 r2 * trp axis B.b i).eval r2 : ℝ) : ℂ) * f (r2, y) -
              (((Polynomial.X * xr r1 r2 * trp axis B.b i).eval r1 : ℝ) : ℂ) * f (r1, y)) ∂mu1 z1 z2) =
          (d.hi i 0 : ℂ) * sideR B f r2 l + (d.lo i 0 : ℂ) * sideR B f r1 l := by
        have int : ∀ t : ℝ, Integrable (fun y => (((B.c l).eval y : ℝ) : ℂ) * f (t, y)) (mu1 z1 z2) := fun t =>
          Continuous.integrableOn_Icc ((Complex.continuous_ofReal.comp (B.c l).continuous).mul
            (h.cf.comp (continuous_const.prodMk continuous_id)))
        unfold sideR
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_add ((int r2).const_mul _) ((int r1).const_mul _)]
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        dsimp only
        rw [v1, v2, Complex.ofReal_neg]
        ring
      have deg : (Pb axis r1 r2 B.b i).natDegree < Q + 1 := (B.Pb_natDegree i).trans_lt (by omega)
      have rp := rep B.hb (Pb axis r1 r2 B.b i) deg (fun j => d.b i j) fun j => B.b_eq i j
      have m := mom_rep (z1 := z1) (z2 := z2) (lw axis) _ (B.c l) _ _ rp mf
      have kl : (cx (kronE d.lo (1 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)) *ᵥ
            fun k : Fin (1 * (q + 1)) => sideR B f r1 (Fin.cast (one_mul (q + 1)) k).val)
            (finProdFinEquiv (i, l)) = (d.lo i 0 : ℂ) * sideR B f r1 l.val :=
        kron_col d.lo (fun j : Fin (q + 1) => sideR B f r1 j.val) i l
      have kr : (cx (kronE d.hi (1 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)) *ᵥ
            fun k : Fin (1 * (q + 1)) => sideR B f r2 (Fin.cast (one_mul (q + 1)) k).val)
            (finProdFinEquiv (i, l)) = (d.hi i 0 : ℂ) * sideR B f r2 l.val :=
        kron_col d.hi (fun j : Fin (q + 1) => sideR B f r2 j.val) i l
      rw [e0, ibp, edge, deriv_Pb, m, byR_mulVec, Pi.add_apply, Pi.add_apply]
      erw [kl, kr]
      rw [kronE_mulVec]
      have Pq : ∀ (s : Fin (q + 1)) (t : Fin (Q + 1)), d.Pq s t = if s.val = t.val then 1 else 0 := by
        intro s t
        have hs := s.isLt
        have ht := t.isLt
        simp only [hd, scalarData, corner, ent]
        rw [dif_pos ⟨by omega, by omega⟩]
        simp [Matrix.one_apply, Fin.ext_iff]
      have first : ∀ j : Fin (Q + 1),
          ∑ t : Fin (Q + 1), (((-d.b) i j : ℝ) : ℂ) * (d.Pq l t : ℂ) * co (finProdFinEquiv (j, t)) =
            -((d.b i j : ℂ) * mom r1 r2 z1 z2 (lw axis * B.b j) (B.c l) f) := by
        intro j
        rw [Finset.sum_eq_single (⟨l, by omega⟩ : Fin (Q + 1))]
        · rw [Pq, if_pos rfl, hco, coefV_apply, coefM]
          simp
        · intro t _ ht
          rw [Pq, if_neg fun e => ht (Fin.ext e.symm), Complex.ofReal_zero, mul_zero, zero_mul]
        · exact fun h => absurd (Finset.mem_univ _) h
      simp only [first, Finset.sum_neg_distrib]
      ring)
    (G1 := d.Mr) (G2 := 1) B.Mr_gram.symm (gram_orth B.hc _) B.Mr_pos Matrix.PosDef.one
  refine le_trans (le_of_eq ?_) key
  rw [inv_one]

/-- **(e).** -/
lemma boundE (sz : Sizes Q q) (h : C1Field f fr fz) :
    Cells.qf (cx (kronE (scalarData B Q q).rhoq⁻¹ (1 : Matrix (Fin (Q + 1)) (Fin (Q + 1)) ℝ)))
        (cx (byZ (scalarData B Q q)) *ᵥ xw (coefV B f (Q + 1)) (fun l => sideR B f r1 l)
          (fun l => sideR B f r2 l) (fun j => sideZ B f z1 j) (fun j => sideZ B f z2 j)) ≤
      en r1 r2 z1 z2 Polynomial.X 1 (fun p => (((xr z1 z2).eval p.2 : ℝ) : ℂ) * fz p) := by
  have hr := B.hb.lt
  have hz := B.hc.lt
  have gap := sz.gap
  set d := scalarData B Q q with hd
  set co := coefV B f (Q + 1) with hco
  have mf : MemLp f 2 (mu2 r1 r2 z1 z2) := memLp_rect h.cf
  have cF : Continuous fun p : ℝ × ℝ => (((xr z1 z2).eval p.2 : ℝ) : ℂ) * fz p :=
    (Complex.continuous_ofReal.comp ((xr z1 z2).continuous.comp continuous_snd)).mul h.cz
  have key := tensor_inv hr.le hz.le Polynomial.X 1
    (fun x hx => by
      rw [Polynomial.eval_X]
      exact B.r1_nonneg.trans hx.1)
    (fun _ _ => by simp) (fun i : Fin (q + 1) => B.b i) (fun l : Fin (Q + 1) => B.c l) cF
    (cx (byZ d) *ᵥ xw co (fun l => sideR B f r1 l) (fun l => sideR B f r2 l) (fun j => sideZ B f z1 j)
      (fun j => sideZ B f z2 j))
    (fun i m => by
      have hi := i.isLt
      have hm := m.isLt
      have e0 : mom r1 r2 z1 z2 (Polynomial.X * B.b i) (1 * B.c m)
            (fun p => (((xr z1 z2).eval p.2 : ℝ) : ℂ) * fz p) =
          mom r1 r2 z1 z2 (Polynomial.X * B.b i) (xr z1 z2 * B.c m) fz := by
        unfold mom
        refine integral_congr_ae (ae_of_all _ fun p => ?_)
        simp only [Polynomial.eval_mul, one_mul, Complex.ofReal_mul]
        ring
      have ibp := mom_ibp_z (r1 := r1) (r2 := r2) hz.le (Polynomial.X * B.b i) (xr z1 z2 * B.c m)
        h.cf h.cz h.dz
      have x2 : (xr z1 z2).eval z2 = 1 := by
        have := sub_ne_zero.2 hz.ne'
        simp only [xr, kof, cof, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        field_simp
        ring
      have x1 : (xr z1 z2).eval z1 = -1 := by
        have := sub_ne_zero.2 hz.ne'
        simp only [xr, kof, cof, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        field_simp
        ring
      -- `b_i = Σ_j C_ji W_j`
      have degW : (B.b i).natDegree < q + 1 := by rw [B.hb.natDeg]; exact hi
      have rW := rep B.hW (B.b i) degW (fun j => d.Cz i j) fun j => B.Cz_eq sz i j
      have trace : ∀ t : ℝ, (∫ x, (((Polynomial.X * B.b i).eval x : ℝ) : ℂ) * f (x, t) ∂mu1 r1 r2) =
          ∑ j, (d.Cz i j : ℂ) * sideZ B f t j := by
        intro t
        have int : ∀ j : ℕ, Integrable (fun x => (((Polynomial.X * B.W j).eval x : ℝ) : ℂ) * f (x, t))
            (mu1 r1 r2) := fun j =>
          Continuous.integrableOn_Icc ((Complex.continuous_ofReal.comp
            (Polynomial.X * B.W j).continuous).mul (h.cf.comp (continuous_id.prodMk continuous_const)))
        unfold sideZ
        simp_rw [← integral_const_mul]
        rw [← integral_finsetSum _ fun (j : Fin (q + 1)) _ => (int j.val).const_mul ((d.Cz i j : ℝ) : ℂ)]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        dsimp only
        conv_lhs => rw [rW]
        simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_finsetSum, Polynomial.eval_smul,
          smul_eq_mul, Finset.mul_sum, Finset.sum_mul, Complex.ofReal_sum, Complex.ofReal_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
      have edge : (∫ x, (((Polynomial.X * B.b i).eval x : ℝ) : ℂ) *
            ((((xr z1 z2 * B.c m).eval z2 : ℝ) : ℂ) * f (x, z2) -
              (((xr z1 z2 * B.c m).eval z1 : ℝ) : ℂ) * f (x, z1)) ∂mu1 r1 r2) =
          (d.zhi m 0 : ℂ) * (∑ j, (d.Cz i j : ℂ) * sideZ B f z2 j) +
          (d.zlo m 0 : ℂ) * (∑ j, (d.Cz i j : ℂ) * sideZ B f z1 j) := by
        have int : ∀ t : ℝ, Integrable (fun x => (((Polynomial.X * B.b i).eval x : ℝ) : ℂ) * f (x, t))
            (mu1 r1 r2) := fun t =>
          Continuous.integrableOn_Icc ((Complex.continuous_ofReal.comp
            (Polynomial.X * B.b i).continuous).mul (h.cf.comp (continuous_id.prodMk continuous_const)))
        rw [← trace, ← trace, ← integral_const_mul, ← integral_const_mul,
          ← integral_add ((int z2).const_mul _) ((int z1).const_mul _)]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        dsimp only
        have vz2 : (xr z1 z2 * B.c m).eval z2 = d.zhi m 0 := by
          simp only [hd, scalarData, Matrix.of_apply, Polynomial.eval_mul, x2, one_mul]
        have vz1 : (xr z1 z2 * B.c m).eval z1 = -d.zlo m 0 := by
          simp only [hd, scalarData, Matrix.of_apply, Polynomial.eval_mul, x1, neg_one_mul]
        rw [vz1, vz2, Complex.ofReal_neg]
        ring
      have degr : (Prho axis B.b i).natDegree < Q + 1 := (B.Prho_natDegree i).trans_lt (by omega)
      have degz : (derivative (xr z1 z2 * B.c m)).natDegree < Q + 1 :=
        (deriv_natDeg (mul_natDeg (xr_natDegree _ _) (B.hc.natDeg _).le)).trans_lt (by omega)
      have rr := rep B.hb (Prho axis B.b i) degr (fun j => d.rho i j) fun j => B.rho_eq sz i j
      have rz := rep B.hc (derivative (xr z1 z2 * B.c m)) degz (fun j => d.DX m j) fun j => B.DX_eq m j
      have m1 := mom_rep (z1 := z1) (z2 := z2) (lw axis) _ (derivative (xr z1 z2 * B.c m)) _ _ rr mf
      rw [lw_Prho] at m1
      have kb : (cx (kronE d.Cz d.zlo) *ᵥ fun k : Fin ((q + 1) * 1) => sideZ B f z1 (Fin.cast (mul_one (q + 1)) k).val)
            (finProdFinEquiv (i, m)) = (d.zlo m 0 : ℂ) * ∑ t : Fin (q + 1), (d.Cz i t : ℂ) * sideZ B f z1 t.val :=
        kron_row d.Cz d.zlo (fun j : Fin (q + 1) => sideZ B f z1 j.val) i m
      have kt : (cx (kronE d.Cz d.zhi) *ᵥ fun k : Fin ((q + 1) * 1) => sideZ B f z2 (Fin.cast (mul_one (q + 1)) k).val)
            (finProdFinEquiv (i, m)) = (d.zhi m 0 : ℂ) * ∑ t : Fin (q + 1), (d.Cz i t : ℂ) * sideZ B f z2 t.val :=
        kron_row d.Cz d.zhi (fun j : Fin (q + 1) => sideZ B f z2 j.val) i m
      rw [e0, ibp, edge, m1, byZ_mulVec, Pi.add_apply, Pi.add_apply]
      erw [kb, kt]
      rw [kronE_mulVec]
      have first : ∀ j : Fin (Q + 1),
          ∑ t : Fin (Q + 1), (((-d.rho) i j : ℝ) : ℂ) * (d.DX m t : ℂ) * co (finProdFinEquiv (j, t)) =
            -((d.rho i j : ℂ) *
              mom r1 r2 z1 z2 (lw axis * B.b j) (derivative (xr z1 z2 * B.c m)) f) := by
        intro j
        rw [mom_rep_right _ _ _ _ rz mf, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [hco, coefV_apply, coefM]
        simp only [Matrix.neg_apply, Complex.ofReal_neg]
        ring
      simp only [first, Finset.sum_neg_distrib]
      ring)
    (G1 := d.rhoq) (G2 := 1) (B.rhoq_gram sz).symm (gram_orth B.hc _) (B.rhoq_pos sz) Matrix.PosDef.one
  refine le_trans (le_of_eq ?_) key
  rw [inv_one]

/-! #### The parts of the weight -/

lemma split_r (h : C1Field f fr fz) :
    en r1 r2 z1 z2 Polynomial.X 1 fr =
      rlow axis r1 * en r1 r2 z1 z2 (lw axis * legS (kof r1 r2) (cof r1 r2)) 1 fr +
      (if axis then 0 else en r1 r2 z1 z2 ((Polynomial.X - C r1) * legS (kof r1 r2) (cof r1 r2)) 1 fr) +
      en r1 r2 z1 z2 Polynomial.X 1 (fun p => (((xr r1 r2).eval p.1 : ℝ) : ℂ) * fr p) := by
  have int : ∀ (w1 : ℝ[X]) (F : ℝ × ℝ → ℂ), Continuous F →
      Integrable (fun p => w1.eval p.1 * (1 : ℝ[X]).eval p.2 * ‖F p‖ ^ 2) (mu2 r1 r2 z1 z2) := fun w1 F cF =>
    integrable_rect (((w1.continuous.comp continuous_fst).mul
      ((1 : ℝ[X]).continuous.comp continuous_snd)).mul (cF.norm.pow 2))
  have cF : Continuous fun p : ℝ × ℝ => (((xr r1 r2).eval p.1 : ℝ) : ℂ) * fr p :=
    (Complex.continuous_ofReal.comp ((xr r1 r2).continuous.comp continuous_fst)).mul h.cr
  unfold en rlow
  cases axis
  · simp only [Bool.false_eq_true, if_false]
    have i1 := (int (lw false * legS (kof r1 r2) (cof r1 r2)) fr h.cr).const_mul r1
    have i2 := int ((Polynomial.X - C r1) * legS (kof r1 r2) (cof r1 r2)) fr h.cr
    have i3 := int Polynomial.X _ cF
    have i12 : Integrable (fun p => r1 * ((lw false * legS (kof r1 r2) (cof r1 r2)).eval p.1 *
        (1 : ℝ[X]).eval p.2 * ‖fr p‖ ^ 2) + ((Polynomial.X - C r1) * legS (kof r1 r2) (cof r1 r2)).eval p.1 *
        (1 : ℝ[X]).eval p.2 * ‖fr p‖ ^ 2) (mu2 r1 r2 z1 z2) := i1.add i2
    rw [← integral_const_mul, ← integral_add i1 i2, ← integral_add i12 i3]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [lw, Bool.false_eq_true, if_false, one_mul, legS_xr, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_X, Polynomial.eval_C]
    ring
  · simp only [if_true, one_mul, add_zero]
    have i1 := int (lw true * legS (kof r1 r2) (cof r1 r2)) fr h.cr
    have i3 := int Polynomial.X _ cF
    rw [← integral_add i1 i3]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [lw, if_true, legS_xr, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
    ring

lemma split_z (h : C1Field f fr fz) :
    en r1 r2 z1 z2 Polynomial.X 1 fz =
      rlow axis r1 * en r1 r2 z1 z2 (lw axis) (legS (kof z1 z2) (cof z1 z2)) fz +
      (if axis then 0 else en r1 r2 z1 z2 (Polynomial.X - C r1) (legS (kof z1 z2) (cof z1 z2)) fz) +
      en r1 r2 z1 z2 Polynomial.X 1 (fun p => (((xr z1 z2).eval p.2 : ℝ) : ℂ) * fz p) := by
  have int : ∀ (w1 w2 : ℝ[X]) (F : ℝ × ℝ → ℂ), Continuous F →
      Integrable (fun p => w1.eval p.1 * w2.eval p.2 * ‖F p‖ ^ 2) (mu2 r1 r2 z1 z2) := fun w1 w2 F cF =>
    integrable_rect (((w1.continuous.comp continuous_fst).mul
      (w2.continuous.comp continuous_snd)).mul (cF.norm.pow 2))
  have cF : Continuous fun p : ℝ × ℝ => (((xr z1 z2).eval p.2 : ℝ) : ℂ) * fz p :=
    (Complex.continuous_ofReal.comp ((xr z1 z2).continuous.comp continuous_snd)).mul h.cz
  unfold en rlow
  cases axis
  · simp only [Bool.false_eq_true, if_false]
    have i1 := (int (lw false) (legS (kof z1 z2) (cof z1 z2)) fz h.cz).const_mul r1
    have i2 := int (Polynomial.X - C r1) (legS (kof z1 z2) (cof z1 z2)) fz h.cz
    have i3 := int Polynomial.X 1 _ cF
    have i12 : Integrable (fun p => r1 * ((lw false).eval p.1 * (legS (kof z1 z2) (cof z1 z2)).eval p.2 *
        ‖fz p‖ ^ 2) + (Polynomial.X - C r1).eval p.1 * (legS (kof z1 z2) (cof z1 z2)).eval p.2 * ‖fz p‖ ^ 2)
        (mu2 r1 r2 z1 z2) := i1.add i2
    rw [← integral_const_mul, ← integral_add i1 i2, ← integral_add i12 i3]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [lw, Bool.false_eq_true, if_false, legS_xr, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_X, Polynomial.eval_C]
    ring
  · simp only [if_true, one_mul, add_zero]
    have i1 := int (lw true) (legS (kof z1 z2) (cof z1 z2)) fz h.cz
    have i3 := int Polynomial.X 1 _ cF
    rw [← integral_add i1 i3]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [lw, if_true, legS_xr, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
    ring

/-- **The first inequality of `_scalar_forms`**, for every cut `N` of the sum `Σ'`. -/
theorem inequality_f (sz : Sizes Q q) (h : C1Field f fr fz) (N : ℕ) (hN : Q + 1 ≤ N) :
    Cells.qf (cx (Mmat (scalarData B Q q) axis)) (xf B f Q q) +
      rlow axis r1 * tailSum N Q (fun j l =>
        (lamv axis (kof r1 r2) j + lamv false (kof z1 z2) l) * ‖coefM B f j l‖ ^ 2) ≤
    en r1 r2 z1 z2 Polynomial.X 1 fr + en r1 r2 z1 z2 Polynomial.X 1 fz := by
  set d := scalarData B Q q with hd
  set co := coefV B f (Q + 1) with hco
  set g : ℕ → ℕ → ℝ := fun j l =>
    (lamv axis (kof r1 r2) j + lamv false (kof z1 z2) l) * ‖coefM B f j l‖ ^ 2 with hg
  have low : 0 ≤ rlow axis r1 := by
    have := B.r1_nonneg
    unfold rlow
    split_ifs <;> linarith
  have a1 := B.boundA_r h N
  have a2 := B.boundA_z h N
  have A : rlow axis r1 * ((∑ j ∈ Finset.range (Q + 1), ∑ l ∈ Finset.range (Q + 1), g j l) + tailSum N Q g) ≤
      rlow axis r1 * (en r1 r2 z1 z2 (lw axis * legS (kof r1 r2) (cof r1 r2)) 1 fr +
        en r1 r2 z1 z2 (lw axis) (legS (kof z1 z2) (cof z1 z2)) fz) := by
    refine mul_le_mul_of_nonneg_left ?_ low
    rw [← sum_split hN]
    have e : ∑ j ∈ Finset.range N, ∑ l ∈ Finset.range N, g j l =
        (∑ j ∈ Finset.range N, ∑ l ∈ Finset.range N, lamv axis (kof r1 r2) j * ‖coefM B f j l‖ ^ 2) +
        ∑ j ∈ Finset.range N, ∑ l ∈ Finset.range N, lamv false (kof z1 z2) l * ‖coefM B f j l‖ ^ 2 := by
      simp only [hg, add_mul, Finset.sum_add_distrib]
    rw [e]
    exact add_le_add a1 a2
  -- the form of `G`
  have G12 : Cells.qf (cx (kronE (Matrix.diagonal d.lr) (1 : Matrix (Fin (Q + 1)) (Fin (Q + 1)) ℝ))) co +
      Cells.qf (cx (kronE (1 : Matrix (Fin (Q + 1)) (Fin (Q + 1)) ℝ) (Matrix.diagonal d.lz))) co =
      rlow axis r1 * ∑ j ∈ Finset.range (Q + 1), ∑ l ∈ Finset.range (Q + 1), g j l := by
    have d1 : Cells.qf (cx (kronE (Matrix.diagonal d.lr) (1 : Matrix (Fin (Q + 1)) (Fin (Q + 1)) ℝ))) co =
        ∑ k, d.lr (finProdFinEquiv.symm k).1 * ‖co k‖ ^ 2 := by
      refine qf_diag _ _ _ fun k => ?_
      obtain ⟨⟨i, l⟩, rfl⟩ := finProdFinEquiv.surjective k
      rw [kronE_one_mulVec, Finset.sum_eq_single i]
      · rw [Matrix.diagonal_apply_eq, Equiv.symm_apply_apply]
      · intro j _ hj
        rw [Matrix.diagonal_apply_ne _ (Ne.symm hj), Complex.ofReal_zero, zero_mul]
      · exact fun h => absurd (Finset.mem_univ _) h
    have d2 : Cells.qf (cx (kronE (1 : Matrix (Fin (Q + 1)) (Fin (Q + 1)) ℝ) (Matrix.diagonal d.lz))) co =
        ∑ k, d.lz (finProdFinEquiv.symm k).2 * ‖co k‖ ^ 2 := by
      refine qf_diag _ _ _ fun k => ?_
      obtain ⟨⟨i, l⟩, rfl⟩ := finProdFinEquiv.surjective k
      rw [kronE_oneL_mulVec, Finset.sum_eq_single l]
      · rw [Matrix.diagonal_apply_eq, Equiv.symm_apply_apply]
      · intro j _ hj
        rw [Matrix.diagonal_apply_ne _ (Ne.symm hj), Complex.ofReal_zero, zero_mul]
      · exact fun h => absurd (Finset.mem_univ _) h
    rw [d1, d2, ← Finset.sum_add_distrib, ← sum_pairs (Q + 1) g, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hd, scalarData, hg, hco, coefV, rlow]
    ring
  have G34 : axis = false →
      Cells.qf (cx (kronE (quadM d.b1 d.A1) (1 : Matrix (Fin (Q + 1)) (Fin (Q + 1)) ℝ))) co ≤
        en r1 r2 z1 z2 ((Polynomial.X - C r1) * legS (kof r1 r2) (cof r1 r2)) 1 fr ∧
      Cells.qf (cx (kronE (quadM d.b2 d.A2) (quadM d.b3 d.A3))) co ≤
        en r1 r2 z1 z2 (Polynomial.X - C r1) (legS (kof z1 z2) (cof z1 z2)) fz :=
    fun off => ⟨B.boundB h off, B.boundC h off⟩
  have D := B.boundD sz h
  have E := B.boundE sz h
  have form : Cells.qf (cx (Mmat d axis)) (xf B f Q q) = Cells.qf (cx (Gmat d axis)) co +
      Cells.qf (cx (kronE d.Mr⁻¹ (1 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)))
        (cx (byR d) *ᵥ xw co (fun l => sideR B f r1 l) (fun l => sideR B f r2 l) (fun j => sideZ B f z1 j)
          (fun j => sideZ B f z2 j)) +
      Cells.qf (cx (kronE d.rhoq⁻¹ (1 : Matrix (Fin (Q + 1)) (Fin (Q + 1)) ℝ)))
        (cx (byZ d) *ᵥ xw co (fun l => sideR B f r1 l) (fun l => sideR B f r2 l) (fun j => sideZ B f z1 j)
          (fun j => sideZ B f z2 j)) := Mmat_qf d axis co _ _ _ _
  rw [form, B.split_r h, B.split_z h]
  rw [mul_add, mul_add] at A
  unfold Gmat
  by_cases ha : axis = true
  · subst ha
    simp only [if_true, add_zero] at A D E ⊢
    rw [cx_add, qf_add, G12]
    linarith
  · rw [Bool.not_eq_true] at ha
    subst ha
    have g34 := G34 rfl
    simp only [Bool.false_eq_true, if_false] at A D E ⊢
    rw [cx_add, cx_add, cx_add, qf_add, qf_add, qf_add, G12]
    linarith [g34.1, g34.2]

end Bases

end cells.cell_geometry
