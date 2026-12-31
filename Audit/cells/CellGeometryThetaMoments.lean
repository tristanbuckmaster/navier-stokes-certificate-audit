import Audit.cells.CellGeometryThetaTables

/-!
# `CellGeometry._construct_theta`: the relations inside the cell

Page: `cell_geometry.md`, lines 204-268 ("Computes": derivative in `r`, derivative in `z`, `r s_a1 = N_k v`,
divergence 0). Each lemma is one field of `ThetaRel` for the numbers of a mode.
-/

open NSOrbit NSOrbit.KitFloat Common arith.backends arith.kernels.balls
open Polynomial (C derivative)
open MeasureTheory
open scoped Matrix Polynomial

noncomputable section
namespace cells.cell_geometry

/-! ### Integrals and the numbers `N_k` -/

/-- `∫ g N_k F = N_k ∫ g F`. -/
lemma integral_nNum {α : Type*} [MeasurableSpace α] {μ : Measure α} (k : ℤ) (g : α → ℂ) (F : Fin 3 → α → ℂ)
    (hF : ∀ b, Integrable (fun x => g x * F b x) μ) (a : Fin 3) :
    ∫ x, g x * nNum k (fun b => F b x) a ∂μ = nNum k (fun b => ∫ x, g x * F b x ∂μ) a := by
  fin_cases a
  · show ∫ x, g x * (ik k * F 0 x - F 1 x) ∂μ = ik k * ∫ x, g x * F 0 x ∂μ - ∫ x, g x * F 1 x ∂μ
    rw [← integral_const_mul, ← integral_sub ((hF 0).const_mul _) (hF 1)]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  · show ∫ x, g x * (ik k * F 1 x + F 0 x) ∂μ = ik k * ∫ x, g x * F 1 x ∂μ + ∫ x, g x * F 0 x ∂μ
    rw [← integral_const_mul, ← integral_add ((hF 1).const_mul _) (hF 0)]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  · show ∫ x, g x * (ik k * F 2 x) ∂μ = ik k * ∫ x, g x * F 2 x ∂μ
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)

section Mom

variable {r1 r2 z1 z2 : ℝ}

lemma mom_congr (P R : ℝ[X]) {f g : ℝ × ℝ → ℂ}
    (h : ∀ p : ℝ × ℝ, p.1 ∈ Set.Icc r1 r2 → p.2 ∈ Set.Icc z1 z2 → f p = g p) :
    mom r1 r2 z1 z2 P R f = mom r1 r2 z1 z2 P R g := by
  unfold mom
  refine integral_congr_ae ((ae_rect r1 r2 z1 z2).mono fun p hp => ?_)
  dsimp only
  rw [h p hp.1 hp.2]

lemma mom_nNum (k : ℤ) (P R : ℝ[X]) {F : Fin 3 → ℝ × ℝ → ℂ} (hF : ∀ b, Continuous (F b)) (a : Fin 3) :
    mom r1 r2 z1 z2 P R (fun p => nNum k (fun b => F b p) a) =
      nNum k (fun b => mom r1 r2 z1 z2 P R (F b)) a :=
  integral_nNum k _ F (fun b => mom_int P R (memLp_rect (hF b))) a

/-- `r` moves from the field to the test function. -/
lemma mom_X_mul (P R : ℝ[X]) (f : ℝ × ℝ → ℂ) :
    mom r1 r2 z1 z2 (Polynomial.X * P) R f = mom r1 r2 z1 z2 P R (fun p => (p.1 : ℂ) * f p) := by
  unfold mom
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [Polynomial.eval_mul, Polynomial.eval_X, Complex.ofReal_mul]
  ring

lemma mom_neg_fun (P R : ℝ[X]) (f : ℝ × ℝ → ℂ) :
    mom r1 r2 z1 z2 P R (fun p => -f p) = -mom r1 r2 z1 z2 P R f := by
  unfold mom
  rw [← integral_neg]
  exact integral_congr_ae (ae_of_all _ fun p => by ring)

/-- The boundary term of an integration by parts in `r`. -/
lemma ibp_r_boundary (P R : ℝ[X]) {f : ℝ × ℝ → ℂ} (cf : Continuous f) :
    (∫ y, ((R.eval y : ℝ) : ℂ) * (((P.eval r2 : ℝ) : ℂ) * f (r2, y) - ((P.eval r1 : ℝ) : ℂ) * f (r1, y))
        ∂mu1 z1 z2) =
      ((P.eval r2 : ℝ) : ℂ) * (∫ y, ((R.eval y : ℝ) : ℂ) * f (r2, y) ∂mu1 z1 z2) -
        ((P.eval r1 : ℝ) : ℂ) * ∫ y, ((R.eval y : ℝ) : ℂ) * f (r1, y) ∂mu1 z1 z2 := by
  have i : ∀ t : ℝ, Integrable (fun y => ((R.eval y : ℝ) : ℂ) * f (t, y)) (mu1 z1 z2) := fun t =>
    Continuous.integrableOn_Icc ((Complex.continuous_ofReal.comp R.continuous).mul
      (cf.comp (continuous_const.prodMk continuous_id)))
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub ((i r2).const_mul _) ((i r1).const_mul _)]
  exact integral_congr_ae (ae_of_all _ fun p => by ring)

lemma ibp_z_boundary (P R : ℝ[X]) {f : ℝ × ℝ → ℂ} (cf : Continuous f) :
    (∫ x, ((P.eval x : ℝ) : ℂ) * (((R.eval z2 : ℝ) : ℂ) * f (x, z2) - ((R.eval z1 : ℝ) : ℂ) * f (x, z1))
        ∂mu1 r1 r2) =
      ((R.eval z2 : ℝ) : ℂ) * (∫ x, ((P.eval x : ℝ) : ℂ) * f (x, z2) ∂mu1 r1 r2) -
        ((R.eval z1 : ℝ) : ℂ) * ∫ x, ((P.eval x : ℝ) : ℂ) * f (x, z1) ∂mu1 r1 r2 := by
  have i : ∀ t : ℝ, Integrable (fun x => ((P.eval x : ℝ) : ℂ) * f (x, t)) (mu1 r1 r2) := fun t =>
    Continuous.integrableOn_Icc ((Complex.continuous_ofReal.comp P.continuous).mul
      (cf.comp (continuous_id.prodMk continuous_const)))
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub ((i z2).const_mul _) ((i z1).const_mul _)]
  exact integral_congr_ae (ae_of_all _ fun p => by ring)

end Mom

/-! ### The relations -/

section Inside

variable {r1 r2 z1 z2 : ℝ} {axis : Bool} (B : Bases r1 r2 z1 z2 axis) {Q q : ℕ} {k : ℤ}
  {U : Fin 3 → ℝ × ℝ → ℂ} {s sr sz : Fin 3 → Fin 3 → ℝ × ℝ → ℂ} (hm : ModeFields r1 r2 z1 z2 k U s sr sz)

/-- A test function `L V` with `V` of degree `< n`. -/
lemma mom_expand {n : ℕ} (L V R : ℝ[X]) (deg : V.natDegree < n) (c : Fin n → ℝ)
    (hc : ∀ i : Fin n, c i = ip r1 r2 (lw axis) (B.b i) V) {f : ℝ × ℝ → ℂ} (hf : Continuous f) :
    mom r1 r2 z1 z2 (L * V) R f = ∑ i, (c i : ℂ) * mom r1 r2 z1 z2 (L * B.b i) R f :=
  mom_rep L V R c (fun i : Fin n => B.b i) (rep B.hb V deg c hc) (memLp_rect hf)

include hm

lemma rel_dr_off (B : Bases r1 r2 z1 z2 false) (sz' : Sizes Q q) (a : Fin 3) (j l : ℕ) (hj : j ≤ Q) :
    coefM B (s a 0) j l = (((B.b j).eval r2 : ℝ) : ℂ) * sideR B (U a) r2 l - (((B.b j).eval r1 : ℝ) : ℂ) * sideR B (U a) r1 l -
      ∑ i : Fin Q, (ent (thetaData B Q).D i j : ℂ) * coefM B (U a) i l := by
  have := sz'.gap
  have h := hm.vel a
  have L1 : lw false = 1 := rfl
  unfold coefM sideR
  simp only [L1, one_mul]
  rw [mom_ibp_r B.hb.lt.le (B.b j) (B.c l) h.cf h.cr h.dr, ibp_r_boundary _ _ h.cf]
  have deg : (derivative (B.b j)).natDegree < Q :=
    lt_of_le_of_lt ((Polynomial.natDegree_derivative_le _).trans (by rw [B.hb.natDeg])) (by omega)
  have ex := mom_expand B (z1 := z1) (z2 := z2) 1 (derivative (B.b j)) (B.c l) deg
    (fun i => ent (thetaData B Q).D i j)
    (fun i => by
      have := i.isLt
      exact ent_D B (by omega) (by omega)) h.cf
  simp only [one_mul] at ex
  rw [ex]

/-- `v_0 = r s_11`, `v_1 = - r s_01` for `k = 0`. -/
lemma vel_of_k0 (k0 : k = 0) (p : ℝ × ℝ) (h1 : p.1 ∈ Set.Icc r1 r2) (h2 : p.2 ∈ Set.Icc z1 z2) :
    U 0 p = (p.1 : ℂ) * s 1 1 p ∧ U 1 p = -((p.1 : ℂ) * s 0 1 p) := by
  obtain ⟨a, b, -⟩ := hm.polar p h1 h2
  have i0 : ik k = 0 := by
    unfold ik
    rw [k0, Int.cast_zero, mul_zero]
  rw [i0, zero_mul, zero_add] at b
  rw [i0, zero_mul, zero_sub] at a
  exact ⟨b.symm, by rw [a, neg_neg]⟩

/-- The test function `r b_j` on an axis cell. -/
lemma axis_ibp (B : Bases r1 r2 z1 z2 true) (sz' : Sizes Q q) (a : Fin 3) (j l : ℕ) (hj : j ≤ Q) :
    coefM B (s a 0) j l = (((B.b j).eval r2 * r2 : ℝ) : ℂ) * sideR B (U a) r2 l -
      ∑ i : Fin (Q + 1), (ent (1 + (thetaData B Q).R * (thetaData B Q).D) i j : ℂ) *
        mom r1 r2 z1 z2 (B.b i) (B.c l) (U a) := by
  have := sz'.gap
  have h := hm.vel a
  have L1 : lw true = Polynomial.X := rfl
  have r0 : r1 = 0 := B.on_axis rfl
  unfold coefM sideR
  rw [L1, mom_ibp_r B.hb.lt.le (Polynomial.X * B.b j) (B.c l) h.cf h.cr h.dr, ibp_r_boundary _ _ h.cf]
  have e1 : (Polynomial.X * B.b j).eval r1 = 0 := by
    rw [Polynomial.eval_mul, Polynomial.eval_X]
    exact mul_eq_zero_of_left r0 _
  have e2 : (Polynomial.X * B.b j).eval r2 = (B.b j).eval r2 * r2 := by
    rw [Polynomial.eval_mul, Polynomial.eval_X, mul_comm]
  have d : derivative (Polynomial.X * B.b j) = B.b j + Polynomial.X * derivative (B.b j) := by
    rw [Polynomial.derivative_mul, Polynomial.derivative_X, one_mul]
  have deg : (derivative (Polynomial.X * B.b j)).natDegree < Q + 1 :=
    lt_of_le_of_lt ((Polynomial.natDegree_derivative_le _).trans
      (Nat.sub_le_sub_right (mul_natDeg X_natDeg (B.hb.natDeg j).le) 1)) (by omega)
  have ex := mom_expand B (z1 := z1) (z2 := z2) 1 (derivative (Polynomial.X * B.b j)) (B.c l) deg
    (fun i => ent (1 + (thetaData B Q).R * (thetaData B Q).D) i j)
    (fun i => by
      have := i.isLt
      rw [d]
      exact ent_one_add_RD B (by omega) (by omega)) h.cf
  simp only [one_mul] at ex
  rw [e1, e2, ex, Complex.ofReal_zero, zero_mul, sub_zero]

lemma rel_dr_axis0 (B : Bases r1 r2 z1 z2 true) (sz' : Sizes Q q) (k0 : k = 0) (j l : ℕ) (hj : j ≤ Q) :
    coefM B (s 0 0) j l = (((B.b j).eval r2 * r2 : ℝ) : ℂ) * sideR B (U 0) r2 l -
      ∑ i : Fin (Q + 1), (ent (1 + (thetaData B Q).R * (thetaData B Q).D) i j : ℂ) * coefM B (s 1 1) i l := by
  rw [axis_ibp hm B sz' 0 j l hj]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold coefM
  rw [show lw true = Polynomial.X from rfl, mom_X_mul]
  congr 1
  exact mom_congr _ _ fun p h1 h2 => (vel_of_k0 hm k0 p h1 h2).1

lemma rel_dr_axis1 (B : Bases r1 r2 z1 z2 true) (sz' : Sizes Q q) (k0 : k = 0) (j l : ℕ) (hj : j ≤ Q) :
    coefM B (s 1 0) j l = (((B.b j).eval r2 * r2 : ℝ) : ℂ) * sideR B (U 1) r2 l +
      ∑ i : Fin (Q + 1), (ent (1 + (thetaData B Q).R * (thetaData B Q).D) i j : ℂ) * coefM B (s 0 1) i l := by
  rw [axis_ibp hm B sz' 1 j l hj, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_neg]
  congr 1
  unfold coefM
  rw [show lw true = Polynomial.X from rfl, mom_X_mul, neg_eq_iff_eq_neg, ← mom_neg_fun]
  exact mom_congr _ _ fun p h1 h2 => (vel_of_k0 hm k0 p h1 h2).2

lemma rel_dr_axis2 (B : Bases r1 r2 z1 z2 true) (sz' : Sizes Q q) (j l : ℕ) (hj : j < Q) :
    ∑ m : Fin (Q + 1), (ent (thetaData B Q).R j m : ℂ) * coefM B (s 2 0) m l =
      (((B.b j).eval r2 * r2 ^ 2 : ℝ) : ℂ) * sideR B (U 2) r2 l -
      ∑ i : Fin Q, (ent ((2 : ℝ) • 1 + (thetaData B Q).R * (thetaData B Q).D) i j : ℂ) * coefM B (U 2) i l := by
  have := sz'.gap
  have h := hm.vel 2
  have L1 : lw true = Polynomial.X := rfl
  have r0 : r1 = 0 := B.on_axis rfl
  have degX : (Polynomial.X * B.b j).natDegree < Q + 1 :=
    lt_of_le_of_lt (mul_natDeg X_natDeg (B.hb.natDeg j).le) (by omega)
  have lhs : ∑ m : Fin (Q + 1), (ent (thetaData B Q).R j m : ℂ) * coefM B (s 2 0) m l =
      mom r1 r2 z1 z2 (Polynomial.X * (Polynomial.X * B.b j)) (B.c l) (s 2 0) := by
    have ex := mom_expand B (z1 := z1) (z2 := z2) Polynomial.X (Polynomial.X * B.b j) (B.c l) degX
      (fun m => ent (thetaData B Q).R j m)
      (fun m => by
        have := m.isLt
        rw [ent_R_symm B (by omega) (by omega), ent_R B (by omega) (by omega)]) (hm.grad 2 0).cf
    rw [ex]
    rfl
  rw [lhs, mom_ibp_r B.hb.lt.le _ (B.c l) h.cf h.cr h.dr, ibp_r_boundary _ _ h.cf]
  have e1 : (Polynomial.X * (Polynomial.X * B.b j)).eval r1 = 0 := by
    rw [Polynomial.eval_mul, Polynomial.eval_X]
    exact mul_eq_zero_of_left r0 _
  have e2 : (Polynomial.X * (Polynomial.X * B.b j)).eval r2 = (B.b j).eval r2 * r2 ^ 2 := by
    simp only [Polynomial.eval_mul, Polynomial.eval_X]
    ring
  have d : derivative (Polynomial.X * (Polynomial.X * B.b j)) =
      Polynomial.X * ((2 : ℝ) • B.b j + Polynomial.X * derivative (B.b j)) := by
    rw [Polynomial.derivative_mul, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul, one_mul,
      Polynomial.smul_eq_C_mul, map_ofNat]
    ring
  have deg : ((2 : ℝ) • B.b j + Polynomial.X * derivative (B.b j)).natDegree < Q := by
    refine lt_of_le_of_lt ?_ hj
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_smul_le _ _).trans
      (B.hb.natDeg j).le) ?_)
    rcases Nat.eq_zero_or_pos j with e | e
    · rw [Polynomial.derivative_of_natDegree_zero (by rw [B.hb.natDeg]; exact e), mul_zero,
        Polynomial.natDegree_zero]
      exact Nat.zero_le _
    · exact (mul_natDeg X_natDeg (deriv_natDeg (B.hb.natDeg j).le)).trans (by omega)
  have ex := mom_expand B (z1 := z1) (z2 := z2) Polynomial.X _ (B.c l) deg
    (fun i => ent ((2 : ℝ) • 1 + (thetaData B Q).R * (thetaData B Q).D) i j)
    (fun i => by
      have := i.isLt
      exact ent_smul_add_RD B 2 (by omega) (by omega)) h.cf
  rw [e1, e2, d, ex, Complex.ofReal_zero, zero_mul, sub_zero]
  rfl

lemma rel_dz (sz' : Sizes Q q) (a : Fin 3) (j m : ℕ) (hm' : m ≤ Q) :
    coefM B (s a 2) j m = (((B.c m).eval z2 : ℝ) : ℂ) * traceZ B (U a) z2 j - (((B.c m).eval z1 : ℝ) : ℂ) * traceZ B (U a) z1 j -
      ∑ l : Fin Q, (ent (thetaData B Q).Dz l m : ℂ) * coefM B (U a) j l := by
  have := sz'.gap
  have h := hm.vel a
  have zlt := B.hc.lt
  unfold coefM traceZ
  rw [mom_ibp_z zlt.le _ (B.c m) h.cf h.cz h.dz, ibp_z_boundary _ _ h.cf]
  have deg : (derivative (B.c m)).natDegree < Q :=
    lt_of_le_of_lt ((Polynomial.natDegree_derivative_le _).trans (by rw [B.hc.natDeg])) (by omega)
  have ex := mom_rep_right (r1 := r1) (r2 := r2) (z1 := z1) (z2 := z2) (lw axis * B.b j) (derivative (B.c m))
    (fun l : Fin Q => ent (thetaData B Q).Dz l m) (fun l : Fin Q => B.c l)
    (rep B.hc _ deg _ fun l => by
      have := l.isLt
      exact ent_Dz B (by omega) (by omega)) (memLp_rect h.cf)
  rw [ex]

lemma rel_polar (sz' : Sizes Q q) (a : Fin 3) (j l : ℕ) (hj : j < Q) :
    ∑ m : Fin (Q + 1), (ent (thetaData B Q).R j m : ℂ) * coefM B (s a 1) m l =
      nNum k (fun b => coefM B (U b) j l) a := by
  have := sz'.gap
  have degX : (Polynomial.X * B.b j).natDegree < Q + 1 :=
    lt_of_le_of_lt (mul_natDeg X_natDeg (B.hb.natDeg j).le) (by omega)
  have lhs : ∑ m : Fin (Q + 1), (ent (thetaData B Q).R j m : ℂ) * coefM B (s a 1) m l =
      mom r1 r2 z1 z2 (lw axis * (Polynomial.X * B.b j)) (B.c l) (s a 1) := by
    have ex := mom_expand B (z1 := z1) (z2 := z2) (lw axis) (Polynomial.X * B.b j) (B.c l) degX
      (fun m => ent (thetaData B Q).R j m)
      (fun m => by
        have := m.isLt
        rw [ent_R_symm B (by omega) (by omega), ent_R B (by omega) (by omega)]) (hm.grad a 1).cf
    rw [ex]
    rfl
  rw [lhs, mul_left_comm, mom_X_mul]
  have pt : mom r1 r2 z1 z2 (lw axis * B.b j) (B.c l) (fun p => (p.1 : ℂ) * s a 1 p) =
      mom r1 r2 z1 z2 (lw axis * B.b j) (B.c l) (fun p => nNum k (fun b => U b p) a) := by
    refine mom_congr _ _ fun p h1 h2 => ?_
    obtain ⟨p0, p1, p2⟩ := hm.polar p h1 h2
    fin_cases a
    · exact p0
    · exact p1
    · exact p2
  rw [pt, mom_nNum k _ _ fun b => (hm.vel b).cf]
  rfl

lemma rel_s21 (B : Bases r1 r2 z1 z2 axis) (k0 : k = 0) (j l : ℕ) : coefM B (s 2 1) j l = 0 := by
  unfold coefM mom
  refine integral_eq_zero_of_ae ?_
  have ne : ∀ᵐ p ∂mu2 r1 r2 z1 z2, p.1 ≠ 0 := by
    refine Measure.quasiMeasurePreserving_fst.ae (p := fun x : ℝ => x ≠ 0) ?_
    refine ae_restrict_of_ae ?_
    simp [ae_iff, measure_singleton]
  refine ((ae_rect r1 r2 z1 z2).and ne).mono fun p hp => ?_
  have h := (hm.polar p hp.1.1 hp.1.2).2.2
  have i0 : ik k = 0 := by
    unfold ik
    rw [k0, Int.cast_zero, mul_zero]
  rw [i0, zero_mul] at h
  have : s 2 1 p = 0 := (mul_eq_zero.1 h).resolve_left (Complex.ofReal_ne_zero.2 hp.2)
  simp only [this, mul_zero, Pi.zero_apply]

lemma rel_div (B : Bases r1 r2 z1 z2 axis) (j l : ℕ) :
    coefM B (s 0 0) j l + coefM B (s 1 1) j l + coefM B (s 2 2) j l = 0 := by
  have c : ∀ a b, Continuous (s a b) := fun a b => (hm.grad a b).cf
  unfold coefM
  rw [← mom_add _ _ (c 0 0) (c 1 1), ← mom_add _ _ ((c 0 0).fun_add (c 1 1)) (c 2 2)]
  rw [mom_congr (g := fun _ => 0) _ _ fun p h1 h2 => hm.div p h1 h2]
  unfold mom
  simp

end Inside

end cells.cell_geometry
end
