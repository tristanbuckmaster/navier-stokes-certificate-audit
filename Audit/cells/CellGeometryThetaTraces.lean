import Audit.cells.CellGeometryThetaMoments

/-!
# `CellGeometry._construct_theta`: the traces, the first moments, the relations of the sides

Page: `cell_geometry.md`, lines 204-268 ("Computes": traces, first moments for `k = 0`, sides).
-/

open NSOrbit NSOrbit.KitFloat Common arith.backends arith.kernels.balls
open Polynomial (C derivative)
open MeasureTheory
open scoped Matrix Polynomial

noncomputable section
namespace cells.cell_geometry

/-! ### Integrals on one interval -/

section One

variable {a b : ℝ}

lemma int_poly_mul (P : ℝ[X]) {f : ℝ → ℂ} (hf : Continuous f) :
    Integrable (fun x => ((P.eval x : ℝ) : ℂ) * f x) (mu1 a b) :=
  Continuous.integrableOn_Icc ((Complex.continuous_ofReal.comp P.continuous).mul hf)

/-- A test polynomial by its coefficients. -/
lemma int_rep {n : ℕ} (V : ℝ[X]) (c : Fin n → ℝ) (p : Fin n → ℝ[X]) (hV : V = ∑ i, c i • p i) {f : ℝ → ℂ}
    (hf : Continuous f) :
    ∫ x, ((V.eval x : ℝ) : ℂ) * f x ∂mu1 a b = ∑ i, (c i : ℂ) * ∫ x, (((p i).eval x : ℝ) : ℂ) * f x ∂mu1 a b := by
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ fun i _ => (int_poly_mul (p i) hf).const_mul _]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [hV, Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul, Complex.ofReal_sum,
    Complex.ofReal_mul, Finset.sum_mul, mul_assoc]

/-- Integration by parts against a polynomial. -/
lemma int_ibp (hab : a ≤ b) (P : ℝ[X]) {f f' : ℝ → ℂ} (cf : Continuous f) (cf' : Continuous f')
    (df : ∀ x, HasDerivAt f (f' x) x) :
    ∫ x, ((P.eval x : ℝ) : ℂ) * f' x ∂mu1 a b =
      ((P.eval b : ℝ) : ℂ) * f b - ((P.eval a : ℝ) : ℂ) * f a -
        ∫ x, (((derivative P).eval x : ℝ) : ℂ) * f x ∂mu1 a b := by
  rw [int_mu1 hab, int_mu1 hab]
  exact intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b)
    (u := fun x => ((P.eval x : ℝ) : ℂ)) (v := f) (u' := fun x => (((derivative P).eval x : ℝ) : ℂ)) (v' := f')
    (fun x _ => (P.hasDerivAt x).ofReal_comp) (fun x _ => df x)
    ((Complex.continuous_ofReal.comp (derivative P).continuous).intervalIntegrable _ _)
    (cf'.intervalIntegrable _ _)

lemma int_congr1 {f g : ℝ → ℂ} (h : ∀ x ∈ Set.Icc a b, f x = g x) :
    ∫ x, f x ∂mu1 a b = ∫ x, g x ∂mu1 a b :=
  integral_congr_ae ((ae_restrict_mem measurableSet_Icc).mono h)

end One

lemma cont_r {f : ℝ × ℝ → ℂ} (cf : Continuous f) (z : ℝ) : Continuous fun x : ℝ => f (x, z) :=
  cf.comp (continuous_id.prodMk continuous_const)

lemma cont_z {f : ℝ × ℝ → ℂ} (cf : Continuous f) (r : ℝ) : Continuous fun y : ℝ => f (r, y) :=
  cf.comp (continuous_const.prodMk continuous_id)

section Sides

variable {r1 r2 z1 z2 : ℝ} {axis : Bool} (B : Bases r1 r2 z1 z2 axis) {Q q : ℕ} {k : ℤ}
  {U : Fin 3 → ℝ × ℝ → ℂ} {s sr sz : Fin 3 → Fin 3 → ℝ × ℝ → ℂ} {ψ : ℝ × ℝ → ℂ}
  (hm : ModeFields r1 r2 z1 z2 k U s sr sz)

include hm

/-- The sides `r`: `r_end` is inside `[r1, r2]`, and it is positive where it is used. -/
lemma rEnd_facts (i : Fin 2) (hi : axis = true → i = 1) (Q : ℕ) :
    (![r1, r2] i : ℝ) = (thetaData B Q).rEnd i ∧ (thetaData B Q).rEnd i ∈ Set.Icc r1 r2 ∧
      0 < (thetaData B Q).rEnd i := by
  have lt := B.hb.lt
  have h0 := B.r1_nonneg
  fin_cases i
  · refine ⟨rfl, ⟨le_rfl, lt.le⟩, ?_⟩
    change 0 < r1
    cases h : axis
    · exact B.off_axis h
    · exact absurd (hi h) (by decide)
  · exact ⟨rfl, ⟨lt.le, le_rfl⟩, lt_of_le_of_lt h0 lt⟩

lemma rel_sideR_z (i : Fin 2) (a : Fin 3) (l : ℕ) (hl : l < q + 1) (sz' : Sizes Q q) :
    sideR B (s a 2) (![r1, r2] i) l =
      (((B.c l).eval z2 : ℝ) : ℂ) * U a (![r1, r2] i, z2) - (((B.c l).eval z1 : ℝ) : ℂ) * U a (![r1, r2] i, z1) -
        ∑ m : Fin (q + 1), (ent (thetaData B Q).Dz m l : ℂ) * sideR B (U a) (![r1, r2] i) m := by
  have := sz'.gap
  have h := hm.vel a
  generalize (![r1, r2] i : ℝ) = r
  unfold sideR
  rw [int_ibp B.hc.lt.le (B.c l) (cont_z h.cf r) (cont_z h.cz r) (fun y => h.dz r y)]
  have deg : (derivative (B.c l)).natDegree < q + 1 :=
    lt_of_le_of_lt ((Polynomial.natDegree_derivative_le _).trans (by rw [B.hc.natDeg])) (by omega)
  rw [int_rep (derivative (B.c l)) (fun m : Fin (q + 1) => ent (thetaData B Q).Dz m l)
    (fun m : Fin (q + 1) => B.c m) (rep B.hc _ deg _ fun m => by
      have := m.isLt
      exact ent_Dz B (by omega) (by omega)) (cont_z h.cf r)]

lemma rel_sideR_t (i : Fin 2) (hi : axis = true → i = 1) (a : Fin 3) (l : ℕ) (Q : ℕ) :
    sideR B (s a 1) (![r1, r2] i) l =
      ((1 / (thetaData B Q).rEnd i : ℝ) : ℂ) * nNum k (fun b => sideR B (U b) (![r1, r2] i) l) a := by
  obtain ⟨e, mem, pos⟩ := rEnd_facts B hm i hi Q
  rw [e]
  generalize (thetaData B Q).rEnd i = r at mem pos ⊢
  unfold sideR
  rw [← integral_nNum k _ (fun b y => U b (r, y)) (fun b => int_poly_mul _ (cont_z (hm.vel b).cf r)) a,
    ← integral_const_mul]
  refine int_congr1 fun y hy => ?_
  obtain ⟨p0, p1, p2⟩ := hm.polar (r, y) mem hy
  have eq : (r : ℂ) * s a 1 (r, y) = nNum k (fun b => U b (r, y)) a := by
    fin_cases a
    · exact p0
    · exact p1
    · exact p2
  have r0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 pos.ne'
  rw [← eq]
  push_cast
  field_simp

lemma rel_sideR_div (i : Fin 2) (hi : axis = true → i = 1) (l : ℕ) :
    sideR B (s 0 0) (![r1, r2] i) l + sideR B (s 1 1) (![r1, r2] i) l + sideR B (s 2 2) (![r1, r2] i) l = 0 := by
  obtain ⟨e, mem, -⟩ := rEnd_facts B hm i hi 0
  rw [e]
  generalize (thetaData B 0).rEnd i = r at mem ⊢
  unfold sideR
  have int : ∀ a, Integrable (fun y => (((B.c l).eval y : ℝ) : ℂ) * s a a (r, y)) (mu1 z1 z2) := fun a =>
    int_poly_mul _ (cont_z (hm.grad a a).cf r)
  rw [← integral_add (int 0) (int 1), ← integral_add ((int 0).fun_add (int 1)) (int 2)]
  refine integral_eq_zero_of_ae ((ae_restrict_mem measurableSet_Icc).mono fun y hy => ?_)
  simp only [Pi.zero_apply, ← mul_add, hm.div (r, y) mem hy, mul_zero]

lemma rel_sideZ_r (j : Fin 2) (a : Fin 3) (l : ℕ) (hl : l < q + 1) (sz' : Sizes Q q) :
    sideZ B (s a 0) (![z1, z2] j) l =
      (((B.W l).eval r2 * r2 : ℝ) : ℂ) * U a (r2, ![z1, z2] j) -
      (if axis then 0 else (((B.W l).eval r1 * r1 : ℝ) : ℂ) * U a (r1, ![z1, z2] j)) -
      ∑ m : Fin (q + 2), (ent (1 + (thetaData B Q).RW * (thetaData B Q).DW) m l : ℂ) *
        sideW B (U a) (![z1, z2] j) m := by
  have := sz'.gap
  have h := hm.vel a
  generalize (![z1, z2] j : ℝ) = z
  unfold sideZ sideW
  rw [int_ibp B.hb.lt.le (Polynomial.X * B.W l) (cont_r h.cf z) (cont_r h.cr z) (fun x => h.dr x z)]
  have d : derivative (Polynomial.X * B.W l) = B.W l + Polynomial.X * derivative (B.W l) := by
    rw [Polynomial.derivative_mul, Polynomial.derivative_X, one_mul]
  have deg : (derivative (Polynomial.X * B.W l)).natDegree < q + 2 :=
    lt_of_le_of_lt ((Polynomial.natDegree_derivative_le _).trans
      (Nat.sub_le_sub_right (mul_natDeg X_natDeg (B.hW.natDeg l).le) 1)) (by omega)
  have ex := int_rep (a := r1) (b := r2) (derivative (Polynomial.X * B.W l))
    (fun m : Fin (q + 2) => ent (1 + (thetaData B Q).RW * (thetaData B Q).DW) m l)
    (fun m : Fin (q + 2) => B.W m) (rep B.hW _ deg _ fun m => by
      have := m.isLt
      rw [d]
      exact ent_one_add_RDW B (by omega) (by omega)) (cont_r h.cf z)
  rw [ex]
  have e2 : (Polynomial.X * B.W l).eval r2 = (B.W l).eval r2 * r2 := by
    rw [Polynomial.eval_mul, Polynomial.eval_X, mul_comm]
  have e1 : (Polynomial.X * B.W l).eval r1 = (B.W l).eval r1 * r1 := by
    rw [Polynomial.eval_mul, Polynomial.eval_X, mul_comm]
  rw [e1, e2]
  congr 2
  split_ifs with ax
  · exact mul_eq_zero_of_left (Complex.ofReal_eq_zero.2 (mul_eq_zero_of_right _ (B.on_axis ax))) _
  · rfl

lemma rel_sideZ_t (j : Fin 2) (a : Fin 3) (l : ℕ) :
    sideZ B (s a 1) (![z1, z2] j) l = nNum k (fun b => sideW B (U b) (![z1, z2] j) l) a := by
  have zmem : (![z1, z2] j : ℝ) ∈ Set.Icc z1 z2 := by
    have lt := B.hc.lt
    fin_cases j
    · exact ⟨le_rfl, lt.le⟩
    · exact ⟨lt.le, le_rfl⟩
  generalize (![z1, z2] j : ℝ) = z at zmem ⊢
  unfold sideZ sideW
  rw [← integral_nNum k _ (fun b x => U b (x, z)) (fun b => int_poly_mul _ (cont_r (hm.vel b).cf z)) a]
  refine int_congr1 fun x hx => ?_
  obtain ⟨p0, p1, p2⟩ := hm.polar (x, z) hx zmem
  have eq : (x : ℂ) * s a 1 (x, z) = nNum k (fun b => U b (x, z)) a := by
    fin_cases a
    · exact p0
    · exact p1
    · exact p2
  rw [← eq, Polynomial.eval_mul, Polynomial.eval_X, Complex.ofReal_mul]
  ring

lemma rel_sideZ_div (j : Fin 2) (l : ℕ) :
    sideZ B (s 0 0) (![z1, z2] j) l + sideZ B (s 1 1) (![z1, z2] j) l + sideZ B (s 2 2) (![z1, z2] j) l = 0 := by
  have zmem : (![z1, z2] j : ℝ) ∈ Set.Icc z1 z2 := by
    have lt := B.hc.lt
    fin_cases j
    · exact ⟨le_rfl, lt.le⟩
    · exact ⟨lt.le, le_rfl⟩
  generalize (![z1, z2] j : ℝ) = z at zmem ⊢
  unfold sideZ
  have int : ∀ a, Integrable (fun x => (((Polynomial.X * B.W l).eval x : ℝ) : ℂ) * s a a (x, z)) (mu1 r1 r2) :=
    fun a => int_poly_mul _ (cont_r (hm.grad a a).cf z)
  rw [← integral_add (int 0) (int 1), ← integral_add ((int 0).fun_add (int 1)) (int 2)]
  refine integral_eq_zero_of_ae ((ae_restrict_mem measurableSet_Icc).mono fun x hx => ?_)
  simp only [Pi.zero_apply, ← mul_add, hm.div (x, z) hx zmem, mul_zero]

/-! ### The traces on the sides `z` -/

/-- Off the axis `b = W`. -/
lemma rel_trace_off (B : Bases r1 r2 z1 z2 false) (same : B.W = B.b) (sz' : Sizes Q q) (z : ℝ) (a : Fin 3)
    (i : Fin Q) (hi : i.val < q + 1 + 1) :
    traceZ B (U a) z i = ∑ l : Fin (q + 2), (((thetaData B Q).toP q false i l : ℝ) : ℂ) * sideW B (U a) z l := by
  have e : (thetaData B Q).toP q false = eye Q (q + 2) := rfl
  rw [e, Finset.sum_eq_single (⟨i.val, by omega⟩ : Fin (q + 2))]
  · unfold eye traceZ sideW
    rw [if_pos rfl, Complex.ofReal_one, one_mul, same, show lw false = 1 from rfl, one_mul]
  · intro t _ ht
    unfold eye
    rw [if_neg fun h => ht (Fin.ext h.symm), Complex.ofReal_zero, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- On an axis cell `r b_i` is a combination of the `W_l`. -/
lemma rel_trace_axis (B : Bases r1 r2 z1 z2 true) (sz' : Sizes Q q) (z : ℝ) (a : Fin 3) (i : Fin Q)
    (hi : i.val < q + 1) :
    traceZ B (U a) z i = ∑ l : Fin (q + 2), (((thetaData B Q).toP q true i l : ℝ) : ℂ) * sideW B (U a) z l := by
  have gap := sz'.gap
  have entry : ∀ l : Fin (q + 2), (thetaData B Q).toP q true i l =
      ip r1 r2 1 (B.W l) (Polynomial.X * B.b i) := by
    intro l
    have hl := l.isLt
    have e : (thetaData B Q).toP q true =
        eye Q (q + 1) * (corner ((thetaData B Q).RW * (thetaData B Q).Cm) (q + 2) (q + 1))ᵀ := rfl
    rw [e, Matrix.mul_apply, Finset.sum_eq_single (⟨i.val, hi⟩ : Fin (q + 1))]
    · unfold eye
      rw [if_pos rfl, one_mul]
      exact ent_RWCm B (by omega) (by omega) (by omega)
    · intro t _ ht
      unfold eye
      rw [if_neg fun h => ht (Fin.ext h.symm), zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  have deg : (Polynomial.X * B.b i).natDegree < q + 2 :=
    lt_of_le_of_lt (mul_natDeg X_natDeg (B.hb.natDeg i).le) (by omega)
  unfold traceZ sideW
  have ex := int_rep (a := r1) (b := r2) (Polynomial.X * B.b i)
    (fun l : Fin (q + 2) => ip r1 r2 1 (B.W l) (Polynomial.X * B.b i))
    (fun l : Fin (q + 2) => B.W l) (rep B.hW _ deg _ fun _ => rfl) (cont_r (hm.vel a).cf z)
  rw [show lw true = Polynomial.X from rfl, ex]
  exact Finset.sum_congr rfl fun l _ => by rw [entry]

/-! ### The first moments for `k = 0` -/

lemma rel_psiR (hψ : IsStream r1 r2 z1 z2 axis U ψ) (i : Fin 2) (hi : axis = true → i = 1) (Q : ℕ) :
    sideR B (U 0) (![r1, r2] i) 0 =
      (((B.c 0).eval z2 / (thetaData B Q).rEnd i : ℝ) : ℂ) * (ψ (![r1, r2] i, z1) - ψ (![r1, r2] i, z2)) := by
  obtain ⟨e, mem, pos⟩ := rEnd_facts B hm i hi Q
  rw [e]
  generalize (thetaData B Q).rEnd i = r at mem pos ⊢
  have zlt := B.hc.lt
  have c := cont_z (hm.vel 0).cf r
  have ftc : ∫ y in z1..z2, -((r : ℂ) * U 0 (r, y)) = ψ (r, z2) - ψ (r, z1) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => ψ (r, t)) (fun y hy => ?_)
      ((continuous_const.mul c).neg.intervalIntegrable _ _)
    rw [Set.uIcc_of_le zlt.le] at hy
    exact hψ.dz (r, y) mem hy
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, ← int_mu1 zlt.le] at ftc
  unfold sideR
  have const : ∫ y, (((B.c 0).eval y : ℝ) : ℂ) * U 0 (r, y) ∂mu1 z1 z2 =
      (((B.c 0).eval z2 : ℝ) : ℂ) * ∫ y, U 0 (r, y) ∂mu1 z1 z2 := by
    rw [← integral_const_mul]
    exact int_congr1 fun y _ => by rw [c_const B y, c_const B z2]
  rw [const]
  have r0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 pos.ne'
  have : ψ (r, z1) - ψ (r, z2) = (r : ℂ) * ∫ y, U 0 (r, y) ∂mu1 z1 z2 := by
    linear_combination ftc
  rw [this]
  push_cast
  field_simp

/-- `r = ρ_0 W_0 + ρ_1 W_1` with `ρ_0 ≠ 0`. -/
lemma rhoW_facts (sz' : Sizes Q q) :
    (thetaData B Q).rhoW 0 ≠ 0 ∧
      Polynomial.X = (thetaData B Q).rhoW 0 • B.W 0 + (thetaData B Q).rhoW 1 • B.W 1 := by
  have := sz'.gap
  have lt := B.hW.lt
  have h0 := B.r1_nonneg
  set w : ℝ := (B.W 0).coeff 0 with hw
  have W0 : B.W 0 = Polynomial.C w := Polynomial.eq_C_of_natDegree_eq_zero (B.hW.natDeg 0)
  have w0 : w ≠ 0 := by
    intro e
    refine orth_ne_zero B.hW 0 ?_
    rw [W0, e, map_zero]
  have ev : (thetaData B Q).wHi 0 = w := by
    show (B.W 0).eval r2 = w
    rw [W0, Polynomial.eval_C]
  have rho : ∀ i < 2, (thetaData B Q).rhoW i = ip r1 r2 1 (B.W i) (Polynomial.X * B.W 0) * (1 / w) := by
    intro i hi
    unfold ThetaData.rhoW
    rw [ent_RW B (by omega) (by omega), ev]
  constructor
  · rw [rho 0 (by omega)]
    have val : ip r1 r2 1 (B.W 0) (Polynomial.X * B.W 0) = w * w * ∫ x in r1..r2, x := by
      rw [ip_one_eq, ← intervalIntegral.integral_const_mul, W0]
      refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
      ring
    rw [val, integral_id]
    have pos : 0 < (r2 ^ 2 - r1 ^ 2) / 2 := by
      have : r1 ^ 2 < r2 ^ 2 := by nlinarith
      linarith
    exact mul_ne_zero (mul_ne_zero (mul_self_ne_zero.2 w0) pos.ne') (one_div_ne_zero w0)
  · have deg : (Polynomial.X * B.W 0).natDegree < 2 :=
      lt_of_le_of_lt (mul_natDeg X_natDeg (B.hW.natDeg 0).le) (by omega)
    have ex := B.hW.expandL (n := 2) (Polynomial.X * B.W 0) deg
    rw [Fin.sum_univ_two] at ex
    rw [rho 0 (by omega), rho 1 (by omega)]
    have h : Polynomial.X * B.W 0 = Polynomial.C w * Polynomial.X := by rw [W0, mul_comm]
    have key : (Polynomial.X : ℝ[X]) = (1 / w) • (Polynomial.X * B.W 0) := by
      rw [h, Polynomial.smul_eq_C_mul, ← mul_assoc, ← map_mul, one_div_mul_cancel w0, map_one, one_mul]
    conv_lhs => rw [key, ex]
    rw [smul_add, smul_smul, smul_smul, mul_comm (1 / w), mul_comm (1 / w)]
    rfl

lemma rel_psiZ (hψ : IsStream r1 r2 z1 z2 axis U ψ) (sz' : Sizes Q q) (j : Fin 2) :
    sideW B (U 2) (![z1, z2] j) 0 =
      ((thetaData B Q).lead 0 0 : ℂ) * (ψ (r2, ![z1, z2] j) - (if axis then 0 else ψ (r1, ![z1, z2] j))) +
      ((thetaData B Q).lead 0 1 : ℂ) * sideW B (U 2) (![z1, z2] j) 1 := by
  have zmem : (![z1, z2] j : ℝ) ∈ Set.Icc z1 z2 := by
    have lt := B.hc.lt
    fin_cases j
    · exact ⟨le_rfl, lt.le⟩
    · exact ⟨lt.le, le_rfl⟩
  generalize (![z1, z2] j : ℝ) = z at zmem ⊢
  have rlt := B.hb.lt
  have c := cont_r (hm.vel 2).cf z
  have ftc : ∫ x in r1..r2, (x : ℂ) * U 2 (x, z) = ψ (r2, z) - ψ (r1, z) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => ψ (t, z)) (fun x hx => ?_)
      ((Complex.continuous_ofReal.mul c).intervalIntegrable _ _)
    rw [Set.uIcc_of_le rlt.le] at hx
    exact hψ.dr (x, z) hx zmem
  have low : (if axis then 0 else ψ (r1, z)) = ψ (r1, z) := by
    cases ax : axis
    · rfl
    · rw [if_pos rfl, hψ.zero ax z zmem]
  rw [low, ← ftc, ← int_mu1 rlt.le]
  obtain ⟨r0, ex⟩ := rhoW_facts B hm sz'
  have split : ∫ x, (x : ℂ) * U 2 (x, z) ∂mu1 r1 r2 =
      ((thetaData B Q).rhoW 0 : ℂ) * sideW B (U 2) z 0 + ((thetaData B Q).rhoW 1 : ℂ) * sideW B (U 2) z 1 := by
    have h := int_rep (a := r1) (b := r2) Polynomial.X
      ![(thetaData B Q).rhoW 0, (thetaData B Q).rhoW 1] ![B.W 0, B.W 1]
      (by rw [Fin.sum_univ_two]; exact ex) c
    simp only [Polynomial.eval_X, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    exact h
  have l0 : (thetaData B Q).lead 0 0 = 1 / (thetaData B Q).rhoW 0 := rfl
  have l1 : (thetaData B Q).lead 0 1 = -(thetaData B Q).rhoW 1 / (thetaData B Q).rhoW 0 := rfl
  have r0' : ((thetaData B Q).rhoW 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 r0
  rw [split, l0, l1]
  push_cast
  field_simp
  ring

end Sides

end cells.cell_geometry
end
