import Audit.cells.CellGeometryThetaStatement
import Audit.cells.CellGeometryThetaPoly
import Audit.cells.CellGeometryThetaPoly2

/-!
# `CellGeometry._construct_theta`: the entries of the tables as integrals, and the three inverses

Page: `cell_geometry.md`, lines 204-268 ("Assumes": three matrices are invertible). `thetaData_good`.
-/

open NSOrbit NSOrbit.KitFloat Common arith.backends arith.kernels.balls
open Polynomial (C derivative)
open MeasureTheory
open scoped Matrix Polynomial

noncomputable section
namespace cells.cell_geometry

lemma ent_mT {a b : ℝ} {w : ℝ[X]} {p : ℕ → ℝ[X]} {T : ℝ[X] →ₗ[ℝ] ℝ[X]} {N i j : ℕ} (hi : i < N) (hj : j < N) :
    ent (mT a b w p T N) i j = ip a b w (p i) (T (p j)) := by
  unfold ent
  rw [dif_pos ⟨hi, hj⟩]
  rfl

lemma ent_of_col {a b : ℝ} {w : ℝ[X]} {p : ℕ → ℝ[X]} {N i j : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} {P : ℝ[X]}
    (hi : i < N) (hj : j < N) (h : Col a b w p A ⟨j, hj⟩ P) : ent A i j = ip a b w (p i) P := by
  unfold ent
  rw [dif_pos ⟨hi, hj⟩]
  exact h ⟨i, hi⟩

/-- The coefficients of `X P'` for the basis `p`: the product of the two tables. -/
lemma col_XD {a b : ℝ} {w : ℝ[X]} {p : ℕ → ℝ[X]} (h : OrthoBasis a b w p) {N : ℕ} (j : Fin N) :
    Col a b w p (mT a b w p (LinearMap.mulLeft ℝ Polynomial.X) N * mT a b w p derivative N) j
      (Polynomial.X * derivative (p j)) := by
  have deg : (derivative (p j)).natDegree < N :=
    lt_of_le_of_lt ((Polynomial.natDegree_derivative_le _).trans (by rw [h.natDeg]; omega)) j.isLt
  exact col_mul h (LinearMap.mulLeft ℝ Polynomial.X) (col_mT derivative j) deg

/-- A polynomial of degree `< n` in the basis, with the coefficients in the order `⟨p i, V⟩`. -/
lemma OrthoBasis.expandL {a b : ℝ} {w : ℝ[X]} {p : ℕ → ℝ[X]} (h : OrthoBasis a b w p) {n : ℕ} (V : ℝ[X])
    (deg : V.natDegree < n) : V = ∑ i : Fin n, ip a b w (p i) V • p i :=
  rep h V deg (fun i => ip a b w (p i) V) fun _ => rfl

lemma ip_eq_integral (a b : ℝ) (w P Q : ℝ[X]) : ip a b w P Q = ∫ x in a..b, (w * P * Q).eval x := rfl

lemma ip_one_eq (a b : ℝ) (P Q : ℝ[X]) : ip a b 1 P Q = ∫ x in a..b, P.eval x * Q.eval x := by
  rw [ip_eq_integral]
  simp only [one_mul, Polynomial.eval_mul]

section Tables

variable {r1 r2 z1 z2 : ℝ} {axis : Bool} (B : Bases r1 r2 z1 z2 axis) {Q q : ℕ}

lemma ent_R {i j : ℕ} (hi : i < Q + 4) (hj : j < Q + 4) :
    ent (thetaData B Q).R i j = ip r1 r2 (lw axis) (B.b i) (Polynomial.X * B.b j) :=
  ent_mT hi hj

lemma ent_R_symm {i j : ℕ} (hi : i < Q + 4) (hj : j < Q + 4) :
    ent (thetaData B Q).R i j = ent (thetaData B Q).R j i := by
  rw [ent_R B hi hj, ent_R B hj hi]
  unfold ip
  congr 1
  ring

lemma ent_D {i j : ℕ} (hi : i < Q + 4) (hj : j < Q + 4) :
    ent (thetaData B Q).D i j = ip r1 r2 (lw axis) (B.b i) (derivative (B.b j)) :=
  ent_mT hi hj

lemma ent_Dz {i j : ℕ} (hi : i < Q + 4) (hj : j < Q + 4) :
    ent (thetaData B Q).Dz i j = ip z1 z2 1 (B.c i) (derivative (B.c j)) :=
  ent_mT hi hj

lemma ent_DW {i j : ℕ} (hi : i < Q + 4) (hj : j < Q + 4) :
    ent (thetaData B Q).DW i j = ip r1 r2 1 (B.W i) (derivative (B.W j)) :=
  ent_mT hi hj

lemma ent_RW {i j : ℕ} (hi : i < Q + 4) (hj : j < Q + 4) :
    ent (thetaData B Q).RW i j = ip r1 r2 1 (B.W i) (Polynomial.X * B.W j) :=
  ent_mT hi hj

lemma ent_RD {i j : ℕ} (hi : i < Q + 4) (hj : j < Q + 4) :
    ent ((thetaData B Q).R * (thetaData B Q).D) i j =
      ip r1 r2 (lw axis) (B.b i) (Polynomial.X * derivative (B.b j)) :=
  ent_of_col hi hj (col_XD B.hb ⟨j, hj⟩)

/-- `(a + R D)_ij` is the coefficient of `b_i` in `a b_j + X b_j'`. -/
lemma ent_smul_add_RD (a : ℝ) {i j : ℕ} (hi : i < Q + 4) (hj : j < Q + 4) :
    ent (a • 1 + (thetaData B Q).R * (thetaData B Q).D) i j =
      ip r1 r2 (lw axis) (B.b i) (a • B.b j + Polynomial.X * derivative (B.b j)) :=
  ent_of_col hi hj (col_add (col_smul a (col_one B.hb ⟨j, hj⟩)) (col_XD B.hb ⟨j, hj⟩))

lemma ent_one_add_RD {i j : ℕ} (hi : i < Q + 4) (hj : j < Q + 4) :
    ent (1 + (thetaData B Q).R * (thetaData B Q).D) i j =
      ip r1 r2 (lw axis) (B.b i) (B.b j + Polynomial.X * derivative (B.b j)) := by
  have h := ent_smul_add_RD B 1 hi hj
  rwa [one_smul, one_smul] at h

lemma ent_one_add_RDW {i j : ℕ} (hi : i < Q + 4) (hj : j < Q + 4) :
    ent (1 + (thetaData B Q).RW * (thetaData B Q).DW) i j =
      ip r1 r2 1 (B.W i) (B.W j + Polynomial.X * derivative (B.W j)) :=
  ent_of_col hi hj (col_add (col_one B.hW ⟨j, hj⟩) (col_XD B.hW ⟨j, hj⟩))

/-- `RW Cm` holds the coefficients of `r b_i` in the basis `W`. -/
lemma ent_RWCm {i j : ℕ} (hi : i < Q + 4) (hj : j < Q + 4) (deg : j < Q + 4) :
    ent ((thetaData B Q).RW * (thetaData B Q).Cm) i j = ip r1 r2 1 (B.W i) (Polynomial.X * B.b j) := by
  refine ent_of_col hi hj ?_
  have hC : Col r1 r2 1 B.W (thetaData B Q).Cm ⟨j, hj⟩ (B.b j) := fun _ => rfl
  exact col_mul B.hW (LinearMap.mulLeft ℝ Polynomial.X) hC (by rw [B.hb.natDeg]; exact deg)

lemma c_const (l : ℝ) : (B.c 0).eval l = (B.c 0).coeff 0 := by
  have h := Polynomial.eq_C_of_natDegree_eq_zero (B.hc.natDeg 0)
  conv_lhs => rw [h]
  rw [Polynomial.eval_C]

lemma W_const (l : ℝ) : (B.W 0).eval l = (B.W 0).coeff 0 := by
  have h := Polynomial.eq_C_of_natDegree_eq_zero (B.hW.natDeg 0)
  conv_lhs => rw [h]
  rw [Polynomial.eval_C]

lemma orth_ne_zero {a b : ℝ} {w : ℝ[X]} {p : ℕ → ℝ[X]} (h : OrthoBasis a b w p) (j : ℕ) : p j ≠ 0 := by
  intro e
  have := h.degree j
  rw [e, Polynomial.degree_zero] at this
  exact WithBot.bot_ne_coe this

lemma detR (sz : Sizes Q q) : IsUnit (thetaData B Q).Rsq.det := by
  have e : (thetaData B Q).Rsq = gramI r1 r2 (lw axis * Polynomial.X) (fun i : Fin Q => B.b i) := by
    ext i j
    have hi := i.isLt
    have hj := j.isLt
    show ent (thetaData B Q).R i j = _
    rw [ent_R B (by omega) (by omega)]
    exact ip_weight _ _ _
  rw [e, ← Matrix.isUnit_iff_isUnit_det]
  have pos : ∀ x ∈ Set.Ioo r1 r2, 0 < (lw axis * Polynomial.X).eval x := by
    intro x hx
    have x0 : 0 < x := lt_of_le_of_lt B.r1_nonneg hx.1
    rw [Polynomial.eval_mul, Polynomial.eval_X]
    refine mul_pos ?_ x0
    unfold lw
    split_ifs
    · rwa [Polynomial.eval_X]
    · simp
  refine (gramI_posDef B.hb.lt (lw axis * Polynomial.X) _ ?_ pos ?_).isUnit
  · intro x hx
    rw [Polynomial.eval_mul, Polynomial.eval_X]
    exact mul_nonneg (lw_eval_nonneg B.r1_nonneg hx.1) (B.r1_nonneg.trans hx.1)
  · intro c hc
    exact B.hb.indep (fun i : Fin Q => (i : ℕ)) Fin.val_injective c hc

lemma detDz : IsUnit (thetaData B Q).DzSq.det := by
  have h := (poly.triangular z1 z2 1 B.c B.hc.degree
    (fun i j => by
      have := B.hc.orth i j
      rwa [ip_eq_integral] at this) Q).1
  have e : (thetaData B Q).DzSq =
      Matrix.of fun i l : Fin Q => ∫ x in z1..z2, (1 * B.c l * derivative (B.c ((i : ℕ) + 1))).eval x := by
    ext i l
    have hi := i.isLt
    have hl := l.isLt
    show ent (thetaData B Q).Dz l (i + 1) = _
    rw [ent_Dz B (by omega) (by omega)]
    rfl
  rw [e]
  exact h

lemma detF_axis (sz : Sizes Q q) (B : Bases r1 r2 z1 z2 true) :
    IsUnit ((thetaData B Q).Fsq q true).det := by
  have h := (poly.triangular r1 r2 (lw true) B.b B.hb.degree
    (fun i j => by
      have := B.hb.orth i j
      rwa [ip_eq_integral] at this) q).2
  have e : (thetaData B Q).Fsq q true = -(Matrix.of fun i l : Fin q =>
      ∫ x in r1..r2, (lw true * B.b ((l : ℕ) + 1) * (Polynomial.X * derivative (B.b ((i : ℕ) + 1)))).eval x) := by
    ext i m
    have hi : i.val < q := i.isLt
    have hm : m.val < q := m.isLt
    have := sz.gap
    show (thetaData B Q).FN true (i.val + 1) (m.val + 1) = _
    unfold ThetaData.FN
    rw [if_pos rfl, ent_RD B (by omega) (by omega)]
    rfl
  rw [e, Matrix.det_neg]
  exact (IsUnit.pow _ isUnit_one.neg).mul h

lemma detF_off (sz : Sizes Q q) (B : Bases r1 r2 z1 z2 false) :
    IsUnit ((thetaData B Q).Fsq q false).det := by
  have gap := sz.gap
  have r0 : 0 < r1 := B.off_axis rfl
  have orth : ∀ i j, ∫ x in r1..r2, (B.b i).eval x * (B.b j).eval x = if i = j then 1 else 0 := by
    intro i j
    have h := B.hb.orth i j
    rwa [show lw false = 1 from rfl, ip_one_eq] at h
  have dne : (derivative (B.b (q + 1))).eval 0 ≠ 0 := by
    refine poly.derivNe r1 r2 B.hb.lt (q + 1) (B.b (q + 1)) (by omega) (B.hb.natDeg _) (fun s hs => ?_) 0 r0.le
    have low : s.degree < ((q + 1 : ℕ) : WithBot ℕ) :=
      Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast hs)
    have h := B.hb.ip_low low
    rw [show lw false = 1 from rfl, ip_comm, ip_one_eq] at h
    exact h
  rw [isUnit_iff_ne_zero]
  intro det0
  obtain ⟨y, y0, hy⟩ := Matrix.exists_vecMul_eq_zero_iff.2 det0
  refine y0 (poly.eulerKernel r1 r2 r0 B.hb.lt B.b B.hb.degree orth q dne y fun m hm => ?_)
  have entry : ∀ i : Fin (q + 1), (thetaData B Q).Fsq q false i ⟨m, by show m < q + 1; omega⟩ =
      ∫ x in r1..r2, ((B.b ((i : ℕ) + 1)).eval x - x * (derivative (B.b ((i : ℕ) + 1))).eval x) *
        (B.b m).eval x := by
    intro i
    have hi := i.isLt
    show (thetaData B Q).FN false (i.val + 1) (m + 0) = _
    unfold ThetaData.FN
    rw [if_neg Bool.false_ne_true]
    simp only [Nat.add_zero]
    set P : ℝ[X] := derivative (B.b (i.val + 1)) with hP
    have degP : P.natDegree < Q :=
      lt_of_le_of_lt ((Polynomial.natDegree_derivative_le _).trans (by rw [B.hb.natDeg])) (by omega)
    have sum : ∑ k : Fin Q, ent (thetaData B Q).D k (i.val + 1) * ent (thetaData B Q).R k m =
        ip r1 r2 (lw false) (B.b m) (Polynomial.X * P) := by
      have ex := B.hb.expandL P degP
      have e1 : ip r1 r2 (lw false) P (Polynomial.X * B.b m) =
          ∑ k : Fin Q, ip r1 r2 (lw false) (B.b k) P * ip r1 r2 (lw false) (B.b k) (Polynomial.X * B.b m) := by
        conv_lhs => rw [ex]
        rw [ip_sum_left]
      have e2 : ip r1 r2 (lw false) P (Polynomial.X * B.b m) =
          ip r1 r2 (lw false) (B.b m) (Polynomial.X * P) := by
        unfold ip
        congr 1
        ring
      rw [← e2, e1]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk := k.isLt
      rw [ent_D B (by omega) (by omega), ent_R B (by omega) (by omega)]
    rw [sum]
    have delta : (if i.val + 1 = m then (1 : ℝ) else 0) = ip r1 r2 (lw false) (B.b m) (B.b (i.val + 1)) := by
      rw [B.hb.orth]
      by_cases h : i.val + 1 = m
      · rw [if_pos h, if_pos h.symm]
      · rw [if_neg h, if_neg (Ne.symm h)]
    rw [delta, ← ip_sub_right, show lw false = 1 from rfl, ip_comm, ip_one_eq]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
  have h := congrFun hy ⟨m, by show m < q + 1; omega⟩
  simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at h
  exact (Finset.sum_congr rfl fun i _ => by rw [entry]).symm.trans h

/-- **The three inverses exist**, `c_0` is a constant that is not 0. -/
theorem thetaData_good (sz : Sizes Q q) : (thetaData B Q).Good q axis := by
  have c0ne : (B.c 0).coeff 0 ≠ 0 := by
    intro e
    refine orth_ne_zero B.hc 0 ?_
    rw [Polynomial.eq_C_of_natDegree_eq_zero (B.hc.natDeg 0), e, map_zero]
  refine ⟨detR B sz, ?_, detDz B, ?_, ?_, ?_, B.on_axis⟩
  · cases axis
    · exact detF_off sz B
    · exact detF_axis sz B
  · show (B.c 0).eval z1 = (B.c 0).eval z2
    rw [c_const, c_const]
  · show (B.c 0).eval z2 ≠ 0
    rw [c_const]
    exact c0ne
  · intro l
    by_cases hl : l < Q + 4
    · rw [ent_Dz B hl (by omega), Polynomial.derivative_of_natDegree_zero (B.hc.natDeg 0)]
      unfold ip
      rw [mul_zero, map_zero]
    · unfold ent
      rw [dif_neg fun h => hl h.1]

end Tables

end cells.cell_geometry
end

#print axioms cells.cell_geometry.thetaData_good
