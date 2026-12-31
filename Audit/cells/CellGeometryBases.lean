import Audit.cells.CellGeometryScalarModel

/-!
# `CellGeometry._scalar_forms`: the bases, the exact matrices, their definiteness
-/

open NSOrbit NSOrbit.KitFloat Common arith.backends arith.kernels.balls
open Polynomial (C derivative)
open MeasureTheory
open scoped Matrix Polynomial ComplexConjugate ComplexOrder Kronecker

namespace cells.cell_geometry

/-! ### The bases and their tables -/

/-- The bases of a cell `[r1, r2] × [z1, z2]`. `b` is the basis of `R` (weight `r` on an axis cell, else 1), `W` that
of `Rw`, `c` that of `Z`. Orthonormality is all that is assumed about them; they exist (`Bases.exists_`). -/
structure Bases (r1 r2 z1 z2 : ℝ) (axis : Bool) where
  b : ℕ → ℝ[X]
  W : ℕ → ℝ[X]
  c : ℕ → ℝ[X]
  hb : OrthoBasis r1 r2 (lw axis) b
  hW : OrthoBasis r1 r2 1 W
  hc : OrthoBasis z1 z2 1 c
  on_axis : axis = true → r1 = 0
  off_axis : axis = false → 0 < r1

lemma Bases.r1_nonneg {r1 r2 z1 z2 : ℝ} {axis : Bool} (B : Bases r1 r2 z1 z2 axis) : 0 ≤ r1 := by
  cases h : axis
  · exact (B.off_axis h).le
  · exact (B.on_axis h).ge

theorem Bases.exists_ {r1 r2 z1 z2 : ℝ} {axis : Bool} (hr : r1 < r2) (hz : z1 < z2) (on : axis = true → r1 = 0)
    (off : axis = false → 0 < r1) : Nonempty (Bases r1 r2 z1 z2 axis) := by
  have r0 : 0 ≤ r1 := by
    cases h : axis
    · exact (off h).le
    · exact (on h).ge
  have one : ∀ a b : ℝ, a < b → ∃ p, OrthoBasis a b 1 p := fun a b h =>
    exists_orthoBasis h 1 (fun _ _ => by simp) (fun _ _ => by simp)
  obtain ⟨b, hb⟩ := exists_orthoBasis hr (lw axis) (fun x hx => lw_eval_nonneg r0 hx.1) fun x hx => by
    unfold lw
    split_ifs
    · rw [Polynomial.eval_X]
      exact lt_of_le_of_lt r0 hx.1
    · simp
  obtain ⟨W, hW⟩ := one r1 r2 hr
  obtain ⟨c, hc⟩ := one z1 z2 hz
  exact ⟨⟨b, W, c, hb, hW, hc, on, off⟩⟩

/-- `x = (2r - a - b) / (b - a)`. -/
noncomputable def xr (a b : ℝ) : ℝ[X] := C (kof a b) * Polynomial.X - C (cof a b)

/-- The matrix of an operator in a basis, `N × N`. -/
noncomputable def mT (a b : ℝ) (w : ℝ[X]) (p : ℕ → ℝ[X]) (T : ℝ[X] →ₗ[ℝ] ℝ[X]) (N : ℕ) :
    Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j => ip a b w (p i) (T (p j))

/-- `block(table, m, n)` of line 578 for `scalarData`: `N = Q + 4`. -/
noncomputable def scalarData {r1 r2 z1 z2 : ℝ} {axis : Bool} (B : Bases r1 r2 z1 z2 axis) (Q q : ℕ) :
    ScalarData (Q + 1) Q (Q - 1) (q + 1) :=
  let N := Q + 4
  let D := mT r1 r2 (lw axis) B.b derivative N
  let X := mT r1 r2 (lw axis) B.b (LinearMap.mulLeft ℝ (xr r1 r2)) N
  let R : Matrix (Fin N) (Fin N) ℝ := ((r1 + r2) / 2) • 1 + ((r2 - r1) / 2) • X
  let Cm : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j => ip r1 r2 1 (B.W i) (B.b j)
  let Dz := mT z1 z2 1 B.c derivative N
  let Xz := mT z1 z2 1 B.c (LinearMap.mulLeft ℝ (xr z1 z2)) N
  let S := 1 - X * X
  let Sz := 1 - Xz * Xz
  let W := R - r1 • (1 : Matrix (Fin N) (Fin N) ℝ)
  let rho : Matrix (Fin N) (Fin N) ℝ := if axis then 1 else R
  let W2 := r2 • (1 : Matrix (Fin N) (Fin N) ℝ) - R
  { lr := fun j => lamv axis (kof r1 r2) j * (if axis then 1 else r1)
    lz := fun l => lamv false (kof z1 z2) l * (if axis then 1 else r1)
    b1 := (corner (D * W * S) (Q + 1) (Q - 1))ᵀ
    A1 := corner (W * S) (Q - 1) (Q - 1)
    b2 := (corner W (Q + 1) Q)ᵀ
    A2 := corner W Q Q
    b3 := (corner (Dz * Sz) (Q + 1) Q)ᵀ
    A3 := corner Sz Q Q
    b := if axis then (corner (X * ((2 : ℝ) • 1 + R * D) + (2 / (r2 - r1)) • R) (Q + 1) Q)ᵀ
      else (corner (D * R * X) (Q + 1) Q)ᵀ
    lo := Matrix.of fun i _ => if axis then 0 else (B.b i).eval r1 * r1
    hi := Matrix.of fun i _ => (B.b i).eval r2 * (if axis then r2 ^ 2 else r2)
    Mr := if axis then corner (R * R) Q Q else corner R Q Q
    Pq := corner (1 : Matrix (Fin N) (Fin N) ℝ) (q + 1) (Q + 1)
    rho := (corner rho (Q + 1) (q + 1))ᵀ
    DX := (corner (Dz * Xz) (Q + 1) (Q + 1))ᵀ
    Cz := (corner Cm (q + 1) (q + 1))ᵀ
    zlo := Matrix.of fun j _ => (B.c j).eval z1
    zhi := Matrix.of fun j _ => (B.c j).eval z2
    rhoq := corner rho (q + 1) (q + 1)
    gR2 := r2
    gW := (corner W2 (Q + 1) Q)ᵀ
    gA := corner (R * W2) Q Q
    gRsq := corner (R * R) (Q + 1) (Q + 1) }

/-! #### Columns of tables -/

section Col

variable {a b : ℝ} {w : ℝ[X]} {p : ℕ → ℝ[X]} {N : ℕ}

lemma ip_add_right (P Q R : ℝ[X]) : ip a b w P (Q + R) = ip a b w P Q + ip a b w P R := by
  unfold ip
  rw [mul_add, map_add]

lemma ip_smul_right (c : ℝ) (P Q : ℝ[X]) : ip a b w P (c • Q) = c * ip a b w P Q := by
  rw [ip_comm, ip_smul_left, ip_comm]

lemma ip_sub_right (P Q R : ℝ[X]) : ip a b w P (Q - R) = ip a b w P Q - ip a b w P R := by
  unfold ip
  rw [mul_sub, map_sub]

lemma ip_weight (V P R : ℝ[X]) : ip a b w P (V * R) = ip a b (w * V) P R := by
  unfold ip
  congr 1
  ring

/-- Column `j` of `A` holds the coefficients of `P`. -/
def Col (a b : ℝ) (w : ℝ[X]) (p : ℕ → ℝ[X]) {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (j : Fin N) (P : ℝ[X]) :
    Prop := ∀ i : Fin N, A i j = ip a b w (p i) P

lemma col_mT (T : ℝ[X] →ₗ[ℝ] ℝ[X]) (j : Fin N) : Col a b w p (mT a b w p T N) j (T (p j)) := fun _ => rfl

lemma col_one (h : OrthoBasis a b w p) (j : Fin N) : Col a b w p (1 : Matrix (Fin N) (Fin N) ℝ) j (p j) := by
  intro i
  rw [h.orth, Matrix.one_apply]
  simp only [Fin.val_inj]

lemma col_mul (h : OrthoBasis a b w p) (T : ℝ[X] →ₗ[ℝ] ℝ[X]) {B : Matrix (Fin N) (Fin N) ℝ} {j : Fin N}
    {P : ℝ[X]} (hB : Col a b w p B j P) (deg : P.natDegree < N) :
    Col a b w p (mT a b w p T N * B) j (T P) := by
  intro i
  have e := h.expandF N P (Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast deg))
  conv_rhs => rw [e, map_sum]
  simp only [map_smul]
  rw [ip_comm a b w (p i), ip_sum_left, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hB k, ip_comm a b w P, mul_comm]
  simp only [mT, Matrix.of_apply]
  rw [ip_comm a b w (p i)]

lemma col_add {A B : Matrix (Fin N) (Fin N) ℝ} {j : Fin N} {P Q : ℝ[X]} (hA : Col a b w p A j P)
    (hB : Col a b w p B j Q) : Col a b w p (A + B) j (P + Q) := fun i => by
  rw [Matrix.add_apply, hA, hB, ip_add_right]

lemma col_sub {A B : Matrix (Fin N) (Fin N) ℝ} {j : Fin N} {P Q : ℝ[X]} (hA : Col a b w p A j P)
    (hB : Col a b w p B j Q) : Col a b w p (A - B) j (P - Q) := fun i => by
  rw [Matrix.sub_apply, hA, hB, ip_sub_right]

lemma col_smul (c : ℝ) {A : Matrix (Fin N) (Fin N) ℝ} {j : Fin N} {P : ℝ[X]} (hA : Col a b w p A j P) :
    Col a b w p (c • A) j (c • P) := fun i => by
  rw [Matrix.smul_apply, hA, ip_smul_right, smul_eq_mul]

lemma corner_col {A : Matrix (Fin N) (Fin N) ℝ} {m n : ℕ} (i : Fin m) (j : Fin n) (hi : i.val < N)
    (hj : j.val < N) {P : ℝ[X]} (h : Col a b w p A ⟨j, hj⟩ P) : corner A m n i j = ip a b w (p i) P := by
  unfold corner ent
  rw [dif_pos ⟨hi, hj⟩]
  exact h ⟨i, hi⟩

/-- A polynomial of degree `< n` from its coefficients. -/
lemma rep (h : OrthoBasis a b w p) {n : ℕ} (P : ℝ[X]) (deg : P.natDegree < n) (c : Fin n → ℝ)
    (hc : ∀ j, c j = ip a b w (p j) P) : P = ∑ j, c j • p j := by
  conv_lhs => rw [h.expandF n P (Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast deg))]
  exact Finset.sum_congr rfl fun j _ => by rw [hc, ip_comm]

end Col

/-! #### The entries of `scalarData` -/

lemma xr_natDegree (a b : ℝ) : (xr a b).natDegree ≤ 1 := by
  unfold xr
  compute_degree

lemma legS_xr (a b : ℝ) : legS (kof a b) (cof a b) = 1 - xr a b * xr a b := rfl

lemma legS_natDegree (k c : ℝ) : (legS k c).natDegree ≤ 2 := by
  unfold legS
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
  have h : (C k * Polynomial.X - C c : ℝ[X]).natDegree ≤ 1 := by compute_degree
  exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add h h)

lemma mul_natDeg {P R : ℝ[X]} {m n : ℕ} (hP : P.natDegree ≤ m) (hR : R.natDegree ≤ n) :
    (P * R).natDegree ≤ m + n := Polynomial.natDegree_mul_le.trans (Nat.add_le_add hP hR)

lemma X_C_natDegree (c : ℝ) : (Polynomial.X - C c : ℝ[X]).natDegree ≤ 1 := by compute_degree

lemma C_X_natDegree (c : ℝ) : (C c - Polynomial.X : ℝ[X]).natDegree ≤ 1 := by compute_degree

lemma X_natDeg : (Polynomial.X : ℝ[X]).natDegree ≤ 1 := Polynomial.natDegree_X_le

lemma deriv_natDeg {P : ℝ[X]} {n : ℕ} (h : P.natDegree ≤ n) : (derivative P).natDegree ≤ n - 1 :=
  (Polynomial.natDegree_derivative_le P).trans (Nat.sub_le_sub_right h 1)

/-- The test functions `p_i` of the form (d): `r b_i` on an axis cell, else `b_i`. -/
noncomputable def trp (axis : Bool) (b : ℕ → ℝ[X]) (i : ℕ) : ℝ[X] := if axis then Polynomial.X * b i else b i

/-- The matrix `b` of (d) is that of `Pb i = (r x p_i)' / L`. -/
noncomputable def Pb (axis : Bool) (r1 r2 : ℝ) (b : ℕ → ℝ[X]) (i : ℕ) : ℝ[X] :=
  if axis then xr r1 r2 * ((2 : ℝ) • b i + Polynomial.X * derivative (b i)) + (2 / (r2 - r1)) • (Polynomial.X * b i)
  else derivative (Polynomial.X * (xr r1 r2 * b i))

/-- `(r / L) b_i`. -/
noncomputable def Prho (axis : Bool) (b : ℕ → ℝ[X]) (i : ℕ) : ℝ[X] := if axis then b i else Polynomial.X * b i

lemma lw_Prho (axis : Bool) (b : ℕ → ℝ[X]) (i : ℕ) : lw axis * Prho axis b i = Polynomial.X * b i := by
  cases axis <;> simp [lw, Prho]

lemma deriv_Pb (axis : Bool) (r1 r2 : ℝ) (b : ℕ → ℝ[X]) (i : ℕ) :
    derivative (Polynomial.X * xr r1 r2 * trp axis b i) = lw axis * Pb axis r1 r2 b i := by
  cases axis
  · simp only [trp, Pb, lw, Bool.false_eq_true, if_false, one_mul, mul_assoc]
  · have k : (2 / (r2 - r1) : ℝ) = kof r1 r2 := rfl
    have dx : derivative (xr r1 r2) = C (kof r1 r2) := by
      unfold xr
      simp
    simp only [trp, Pb, lw, if_true, k, Polynomial.smul_eq_C_mul, Polynomial.derivative_mul,
      Polynomial.derivative_X, dx, map_ofNat]
    ring

namespace Bases

variable {r1 r2 z1 z2 : ℝ} {axis : Bool} (B : Bases r1 r2 z1 z2 axis) (Q q : ℕ)

lemma Pb_natDegree (i : ℕ) : (Pb axis r1 r2 B.b i).natDegree ≤ i + 1 := by
  have bd : (B.b i).natDegree ≤ i := (B.hb.natDeg i).le
  unfold Pb
  split_ifs
  · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · have inner : ((2 : ℝ) • B.b i + Polynomial.X * derivative (B.b i)).natDegree ≤ i := by
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_smul_le _ _).trans bd) ?_)
        rcases Nat.eq_zero_or_pos i with e | e
        · have : derivative (B.b i) = 0 :=
            Polynomial.derivative_of_natDegree_zero (by rw [B.hb.natDeg]; exact e)
          simp [this]
        · exact (mul_natDeg X_natDeg (deriv_natDeg bd)).trans (by omega)
      exact (mul_natDeg (xr_natDegree _ _) inner).trans (by omega)
    · exact (Polynomial.natDegree_smul_le _ _).trans ((mul_natDeg X_natDeg bd).trans (by omega))
  · exact (deriv_natDeg (mul_natDeg X_natDeg (mul_natDeg (xr_natDegree _ _) bd))).trans (by omega)

lemma Prho_natDegree (i : ℕ) : (Prho axis B.b i).natDegree ≤ i + 1 := by
  have bd : (B.b i).natDegree ≤ i := (B.hb.natDeg i).le
  unfold Prho
  split_ifs
  · omega
  · exact (mul_natDeg X_natDeg bd).trans (by omega)

/-- `R`, the matrix of multiplication by `r`. -/
lemma R_eq (N : ℕ) : (((r1 + r2) / 2) • 1 + ((r2 - r1) / 2) •
      mT r1 r2 (lw axis) B.b (LinearMap.mulLeft ℝ (xr r1 r2)) N : Matrix (Fin N) (Fin N) ℝ) =
    mT r1 r2 (lw axis) B.b (LinearMap.mulLeft ℝ Polynomial.X) N := by
  ext i j
  have h := sub_ne_zero.2 B.hb.lt.ne'
  have e : (Polynomial.X : ℝ[X]) * B.b j = ((r1 + r2) / 2) • B.b j + ((r2 - r1) / 2) • (xr r1 r2 * B.b j) := by
    have x : (Polynomial.X : ℝ[X]) = C ((r1 + r2) / 2) + C ((r2 - r1) / 2) * xr r1 r2 := by
      refine Polynomial.funext fun t => ?_
      simp only [xr, kof, cof, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_sub]
      field_simp
      ring
    conv_lhs => rw [x]
    simp only [Polynomial.smul_eq_C_mul]
    ring
  have one := col_one (N := N) B.hb j i
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, one, mT, Matrix.of_apply, LinearMap.mulLeft_apply]
  rw [e, ip_add_right, ip_smul_right, ip_smul_right]

end Bases

/-- The sizes of the program: `q >= 2`, `Q >= q + 2` (test :299). -/
structure Sizes (Q q : ℕ) : Prop where
  two : 2 ≤ q
  gap : q + 2 ≤ Q

namespace Bases

variable {r1 r2 z1 z2 : ℝ} {axis : Bool} (B : Bases r1 r2 z1 z2 axis) {Q q : ℕ}

lemma col_X {N : ℕ} (j : Fin N) :
    Col r1 r2 (lw axis) B.b (mT r1 r2 (lw axis) B.b (LinearMap.mulLeft ℝ (xr r1 r2)) N) j (xr r1 r2 * B.b j) :=
  col_mT _ j

lemma col_S {N : ℕ} (j : Fin N) (h : j.val + 1 < N) :
    Col r1 r2 (lw axis) B.b (1 - mT r1 r2 (lw axis) B.b (LinearMap.mulLeft ℝ (xr r1 r2)) N *
      mT r1 r2 (lw axis) B.b (LinearMap.mulLeft ℝ (xr r1 r2)) N) j (legS (kof r1 r2) (cof r1 r2) * B.b j) := by
  have xx := col_mul B.hb (LinearMap.mulLeft ℝ (xr r1 r2)) (B.col_X j)
    ((mul_natDeg (xr_natDegree _ _) (B.hb.natDeg _).le).trans_lt (by omega))
  have h' := col_sub (col_one B.hb j) xx
  have e : legS (kof r1 r2) (cof r1 r2) * B.b j = B.b j - xr r1 r2 * (xr r1 r2 * B.b j) := by
    rw [legS_xr]
    ring
  rw [e]
  exact h'

lemma col_W {N : ℕ} (j : Fin N) :
    Col r1 r2 (lw axis) B.b (mT r1 r2 (lw axis) B.b (LinearMap.mulLeft ℝ Polynomial.X) N - r1 • 1) j
      ((Polynomial.X - C r1) * B.b j) := by
  have h := col_sub (col_mT (a := r1) (b := r2) (w := lw axis) (p := B.b) (LinearMap.mulLeft ℝ Polynomial.X) j)
    (col_smul r1 (col_one B.hb j))
  have e : (Polynomial.X - C r1) * B.b j = Polynomial.X * B.b j - r1 • B.b j := by
    rw [Polynomial.smul_eq_C_mul]
    ring
  rw [e]
  exact h

lemma col_W2 {N : ℕ} (j : Fin N) :
    Col r1 r2 (lw axis) B.b (r2 • 1 - mT r1 r2 (lw axis) B.b (LinearMap.mulLeft ℝ Polynomial.X) N) j
      ((C r2 - Polynomial.X) * B.b j) := by
  have h := col_sub (col_smul r2 (col_one (N := N) B.hb j))
    (col_mT (a := r1) (b := r2) (w := lw axis) (p := B.b) (LinearMap.mulLeft ℝ Polynomial.X) j)
  have e : (C r2 - Polynomial.X) * B.b j = r2 • B.b j - Polynomial.X * B.b j := by
    rw [Polynomial.smul_eq_C_mul]
    ring
  rw [e]
  exact h

lemma lw_false (h : axis = false) : lw axis = 1 := by rw [h]; rfl

lemma b1_eq (i : Fin (Q - 1)) (j : Fin (Q + 1)) :
    (scalarData B Q q).b1 i j =
      ip r1 r2 (lw axis) (B.b j) (derivative ((Polynomial.X - C r1) * legS (kof r1 r2) (cof r1 r2) * B.b i)) := by
  have hi := i.isLt
  have hj := j.isLt
  simp only [scalarData, Matrix.transpose_apply, B.R_eq]
  refine corner_col j i (by omega) (by omega) ?_
  rw [Matrix.mul_assoc]
  have W : (mT r1 r2 (lw axis) B.b (LinearMap.mulLeft ℝ Polynomial.X) (Q + 4) - r1 • 1) =
      mT r1 r2 (lw axis) B.b (LinearMap.mulLeft ℝ (Polynomial.X - C r1)) (Q + 4) := by
    ext a c
    exact B.col_W c a
  rw [W]
  have S := B.col_S (N := Q + 4) ⟨i, by omega⟩ (by (try simp); omega)
  have WS := col_mul B.hb (LinearMap.mulLeft ℝ (Polynomial.X - C r1)) S
    ((mul_natDeg (legS_natDegree _ _) (B.hb.natDeg _).le).trans_lt (by (try simp); omega))
  have d := col_mul B.hb derivative WS
    ((mul_natDeg (X_C_natDegree _) (mul_natDeg (legS_natDegree _ _) (B.hb.natDeg _).le)).trans_lt
      (by (try simp); omega))
  rw [mul_assoc]
  exact d

lemma A1_eq (i j : Fin (Q - 1)) :
    (scalarData B Q q).A1 i j =
      ip r1 r2 (lw axis * ((Polynomial.X - C r1) * legS (kof r1 r2) (cof r1 r2))) (B.b i) (B.b j) := by
  have hi := i.isLt
  have hj := j.isLt
  simp only [scalarData, B.R_eq]
  refine (corner_col (a := r1) (b := r2) (w := lw axis) (p := B.b) i j (by omega) (by omega)
    (P := (Polynomial.X - C r1) * (legS (kof r1 r2) (cof r1 r2) * B.b j)) ?_).trans ?_
  · have W : (mT r1 r2 (lw axis) B.b (LinearMap.mulLeft ℝ Polynomial.X) (Q + 4) - r1 • 1) =
        mT r1 r2 (lw axis) B.b (LinearMap.mulLeft ℝ (Polynomial.X - C r1)) (Q + 4) := by
      ext a c
      exact B.col_W c a
    rw [W]
    have S := B.col_S (N := Q + 4) ⟨j, by omega⟩ (by (try simp); omega)
    exact col_mul B.hb (LinearMap.mulLeft ℝ (Polynomial.X - C r1)) S
      ((mul_natDeg (legS_natDegree _ _) (B.hb.natDeg _).le).trans_lt (by (try simp); omega))
  · rw [← mul_assoc, ip_weight]

lemma W_entry {m n : ℕ} (i : Fin m) (j : Fin n) (hi : i.val < Q + 4) (hj : j.val < Q + 4) :
    corner (mT r1 r2 (lw axis) B.b (LinearMap.mulLeft ℝ Polynomial.X) (Q + 4) - r1 • 1) m n i j =
      ip r1 r2 (lw axis) (B.b i) ((Polynomial.X - C r1) * B.b j) :=
  corner_col i j hi hj (B.col_W _)

lemma b2_eq (i : Fin Q) (j : Fin (Q + 1)) :
    (scalarData B Q q).b2 i j = ip r1 r2 (lw axis) (B.b j) ((Polynomial.X - C r1) * B.b i) := by
  have hi := i.isLt
  have hj := j.isLt
  simp only [scalarData, Matrix.transpose_apply, B.R_eq]
  exact B.W_entry j i (by omega) (by omega)

lemma A2_eq (i j : Fin Q) :
    (scalarData B Q q).A2 i j = ip r1 r2 (lw axis * (Polynomial.X - C r1)) (B.b i) (B.b j) := by
  have hi := i.isLt
  have hj := j.isLt
  simp only [scalarData, B.R_eq]
  rw [B.W_entry i j (by omega) (by omega), ip_weight]

/-! In `z` the basis has weight 1: the same lemmas, for the basis `c`. -/

lemma col_Sz {N : ℕ} (j : Fin N) (h : j.val + 1 < N) :
    Col z1 z2 1 B.c (1 - mT z1 z2 1 B.c (LinearMap.mulLeft ℝ (xr z1 z2)) N *
      mT z1 z2 1 B.c (LinearMap.mulLeft ℝ (xr z1 z2)) N) j (legS (kof z1 z2) (cof z1 z2) * B.c j) := by
  have xx := col_mul B.hc (LinearMap.mulLeft ℝ (xr z1 z2)) (col_mT (LinearMap.mulLeft ℝ (xr z1 z2)) j)
    ((mul_natDeg (xr_natDegree _ _) (B.hc.natDeg _).le).trans_lt (by omega))
  have h' := col_sub (col_one B.hc j) xx
  have e : legS (kof z1 z2) (cof z1 z2) * B.c j = B.c j - xr z1 z2 * (xr z1 z2 * B.c j) := by
    rw [legS_xr]
    ring
  rw [e]
  exact h'

lemma b3_eq (i : Fin Q) (j : Fin (Q + 1)) :
    (scalarData B Q q).b3 i j = ip z1 z2 1 (B.c j) (derivative (legS (kof z1 z2) (cof z1 z2) * B.c i)) := by
  have hi := i.isLt
  have hj := j.isLt
  simp only [scalarData, Matrix.transpose_apply]
  refine corner_col j i (by omega) (by omega) ?_
  exact col_mul B.hc derivative (B.col_Sz (N := Q + 4) ⟨i, by omega⟩ (by (try simp); omega))
    ((mul_natDeg (legS_natDegree _ _) (B.hc.natDeg _).le).trans_lt (by (try simp); omega))

lemma A3_eq (i j : Fin Q) :
    (scalarData B Q q).A3 i j = ip z1 z2 (1 * legS (kof z1 z2) (cof z1 z2)) (B.c i) (B.c j) := by
  have hi := i.isLt
  have hj := j.isLt
  simp only [scalarData]
  rw [← ip_weight]
  exact corner_col i j (by omega) (by omega) (B.col_Sz (N := Q + 4) ⟨j, by omega⟩ (by (try simp); omega))

lemma b_eq (i : Fin Q) (j : Fin (Q + 1)) :
    (scalarData B Q q).b i j = ip r1 r2 (lw axis) (B.b j) (Pb axis r1 r2 B.b i) := by
  have hi := i.isLt
  have hj := j.isLt
  have bd : (B.b i).natDegree ≤ i.val := (B.hb.natDeg _).le
  have dd : (derivative (B.b i)).natDegree < Q + 4 := (deriv_natDeg bd).trans_lt (by omega)
  have h2 : ((2 : ℝ) • B.b i + Polynomial.X * derivative (B.b i)).natDegree < Q + 4 := by
    refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt
      (lt_of_le_of_lt ((Polynomial.natDegree_smul_le _ _).trans bd) (by omega))
      (lt_of_le_of_lt (mul_natDeg X_natDeg (deriv_natDeg bd)) (by omega)))
  have xb : (xr r1 r2 * B.b i).natDegree < Q + 4 :=
    (mul_natDeg (xr_natDegree _ _) bd).trans_lt (by omega)
  have Xxb : (Polynomial.X * (xr r1 r2 * B.b i)).natDegree < Q + 4 :=
    (mul_natDeg X_natDeg (mul_natDeg (xr_natDegree _ _) bd)).trans_lt (by omega)
  have key : ∀ (A : Matrix (Fin (Q + 4)) (Fin (Q + 4)) ℝ),
      Col r1 r2 (lw axis) B.b A ⟨i, by omega⟩ (Pb axis r1 r2 B.b i) →
      corner A (Q + 1) Q j i = ip r1 r2 (lw axis) (B.b j) (Pb axis r1 r2 B.b i) := fun A h =>
    corner_col j i (by omega) (by omega) h
  cases axis with
  | false =>
    simp only [scalarData, Bool.false_eq_true, if_false, Matrix.transpose_apply, B.R_eq]
    refine key _ ?_
    rw [Matrix.mul_assoc]
    have x := B.col_X (N := Q + 4) ⟨i, by omega⟩
    have rx := col_mul B.hb (LinearMap.mulLeft ℝ Polynomial.X) x xb
    have d := col_mul B.hb derivative rx Xxb
    simpa only [Pb, Bool.false_eq_true, if_false, LinearMap.mulLeft_apply] using d
  | true =>
    simp only [scalarData, if_true, Matrix.transpose_apply, B.R_eq]
    refine key _ ?_
    have d := col_mT (a := r1) (b := r2) (w := lw true) (p := B.b) (N := Q + 4) derivative ⟨i, by omega⟩
    have rd := col_mul B.hb (LinearMap.mulLeft ℝ Polynomial.X) d dd
    have s := col_add (col_smul (2 : ℝ) (col_one B.hb ⟨i, by omega⟩)) rd
    have xs := col_mul B.hb (LinearMap.mulLeft ℝ (xr r1 r2)) s h2
    have r := col_smul (2 / (r2 - r1))
      (col_mT (a := r1) (b := r2) (w := lw true) (p := B.b) (LinearMap.mulLeft ℝ Polynomial.X)
        (⟨i, by omega⟩ : Fin (Q + 4)))
    have t := col_add xs r
    simpa only [Pb, if_true, LinearMap.mulLeft_apply] using t

lemma rho_eq (sz : Sizes Q q) (m : Fin (q + 1)) (i : Fin (Q + 1)) :
    (scalarData B Q q).rho m i = ip r1 r2 (lw axis) (B.b i) (Prho axis B.b m) := by
  have hi := i.isLt
  have hm := m.isLt
  have gap := sz.gap
  simp only [scalarData, Matrix.transpose_apply, B.R_eq]
  refine corner_col i m (by omega) (by omega) ?_
  cases axis
  · simp only [Bool.false_eq_true, if_false, Prho]
    exact col_mT _ _
  · simp only [if_true, Prho]
    exact col_one B.hb _

lemma rhoq_eq (sz : Sizes Q q) (i j : Fin (q + 1)) :
    (scalarData B Q q).rhoq i j = ip r1 r2 Polynomial.X (B.b i) (B.b j) := by
  have hi := i.isLt
  have hj := j.isLt
  have gap := sz.gap
  have e : (scalarData B Q q).rhoq i j = ip r1 r2 (lw axis) (B.b i) (Prho axis B.b j) := by
    simp only [scalarData, B.R_eq]
    refine corner_col i j (by omega) (by omega) ?_
    cases axis
    · simp only [Bool.false_eq_true, if_false, Prho]
      exact col_mT _ _
    · simp only [if_true, Prho]
      exact col_one B.hb _
  rw [e]
  unfold ip
  congr 1
  linear_combination (B.b i) * lw_Prho axis B.b j

lemma Rsq_eq {m : ℕ} (h : axis = true) (hm : m ≤ Q + 4) (i j : Fin m) :
    corner (mT r1 r2 (lw axis) B.b (LinearMap.mulLeft ℝ Polynomial.X) (Q + 4) *
        mT r1 r2 (lw axis) B.b (LinearMap.mulLeft ℝ Polynomial.X) (Q + 4)) m m i j =
      ip r1 r2 Polynomial.X (trp axis B.b i) (trp axis B.b j) ∨ Q + 3 ≤ j.val := by
  have hi := i.isLt
  have hj := j.isLt
  by_cases c : j.val + 1 < Q + 4
  · left
    have t := col_mul B.hb (LinearMap.mulLeft ℝ Polynomial.X)
      (col_mT (a := r1) (b := r2) (w := lw axis) (p := B.b) (LinearMap.mulLeft ℝ Polynomial.X)
        (⟨j, by omega⟩ : Fin (Q + 4)))
      ((mul_natDeg X_natDeg (B.hb.natDeg _).le).trans_lt (by (try simp); omega))
    refine (corner_col i j (by omega) (by omega) t).trans ?_
    subst h
    simp only [LinearMap.mulLeft_apply, trp, if_true, lw]
    unfold ip
    congr 1
    ring
  · exact Or.inr (by omega)

lemma Mr_eq (i j : Fin Q) :
    (scalarData B Q q).Mr i j = ip r1 r2 Polynomial.X (trp axis B.b i) (trp axis B.b j) := by
  have hi := i.isLt
  have hj := j.isLt
  by_cases h : axis = true
  swap
  · rw [Bool.not_eq_true] at h
    subst h
    simp only [scalarData, Bool.false_eq_true, if_false, B.R_eq]
    refine (corner_col i j (by omega) (by omega) (col_mT _ _)).trans ?_
    simp only [LinearMap.mulLeft_apply, trp, Bool.false_eq_true, if_false, lw]
    unfold ip
    congr 1
    ring
  · subst h
    simp only [scalarData, if_true, B.R_eq]
    exact (B.Rsq_eq (m := Q) rfl (by omega) i j).resolve_right (by omega)

lemma Rsq_data (h : axis = true) (i j : Fin (Q + 1)) :
    (scalarData B Q q).gRsq i j = ip r1 r2 Polynomial.X (trp axis B.b i) (trp axis B.b j) := by
  have hj := j.isLt
  simp only [scalarData, B.R_eq]
  exact (B.Rsq_eq (m := Q + 1) h (by omega) i j).resolve_right (by omega)

lemma DX_eq (m n : Fin (Q + 1)) :
    (scalarData B Q q).DX m n = ip z1 z2 1 (B.c n) (derivative (xr z1 z2 * B.c m)) := by
  have hm := m.isLt
  have hn := n.isLt
  simp only [scalarData, Matrix.transpose_apply]
  refine corner_col n m (by omega) (by omega) ?_
  exact col_mul B.hc derivative (col_mT (LinearMap.mulLeft ℝ (xr z1 z2)) ⟨m, by omega⟩)
    ((mul_natDeg (xr_natDegree _ _) (B.hc.natDeg _).le).trans_lt (by (try simp); omega))

lemma Cz_eq (sz : Sizes Q q) (i j : Fin (q + 1)) : (scalarData B Q q).Cz i j = ip r1 r2 1 (B.W j) (B.b i) := by
  have hi := i.isLt
  have hj := j.isLt
  have gap := sz.gap
  simp only [scalarData, Matrix.transpose_apply, corner, ent]
  rw [dif_pos ⟨by omega, by omega⟩]
  rfl

lemma gW_eq (i : Fin Q) (j : Fin (Q + 1)) :
    (scalarData B Q q).gW i j = ip r1 r2 (lw axis) (B.b j) ((C r2 - Polynomial.X) * B.b i) := by
  have hi := i.isLt
  have hj := j.isLt
  simp only [scalarData, Matrix.transpose_apply, B.R_eq]
  exact corner_col j i (by omega) (by omega) (B.col_W2 _)

lemma gA_eq (i j : Fin Q) :
    (scalarData B Q q).gA i j =
      ip r1 r2 (lw axis * (Polynomial.X * (C r2 - Polynomial.X))) (B.b i) (B.b j) := by
  have hi := i.isLt
  have hj := j.isLt
  simp only [scalarData, B.R_eq]
  refine (corner_col i j (by omega) (by omega)
    (col_mul B.hb (LinearMap.mulLeft ℝ Polynomial.X) (B.col_W2 ⟨j, by omega⟩)
      ((mul_natDeg (C_X_natDegree _) (B.hb.natDeg _).le).trans_lt (by (try simp); omega)))).trans ?_
  rw [LinearMap.mulLeft_apply, ← mul_assoc, ip_weight]

/-! #### The Gram matrices are positive definite -/

include B in
lemma X_pos {x : ℝ} (hx : x ∈ Set.Ioo r1 r2) : 0 < x := lt_of_le_of_lt B.r1_nonneg hx.1

lemma A1_gram (h : axis = false) : (scalarData B Q q).A1 =
    gramI r1 r2 ((Polynomial.X - C r1) * legS (kof r1 r2) (cof r1 r2)) (fun i : Fin (Q - 1) => B.b i) := by
  ext i j
  rw [B.A1_eq, lw_false h, one_mul]
  rfl

lemma A2_gram (h : axis = false) :
    (scalarData B Q q).A2 = gramI r1 r2 (Polynomial.X - C r1) (fun i : Fin Q => B.b i) := by
  ext i j
  rw [B.A2_eq, lw_false h, one_mul]
  rfl

lemma A3_gram : (scalarData B Q q).A3 = gramI z1 z2 (legS (kof z1 z2) (cof z1 z2)) (fun i : Fin Q => B.c i) := by
  ext i j
  rw [B.A3_eq, one_mul]
  rfl

lemma Mr_gram : (scalarData B Q q).Mr = gramI r1 r2 Polynomial.X (fun i : Fin Q => trp axis B.b i) := by
  ext i j
  exact B.Mr_eq i j

lemma rhoq_gram (sz : Sizes Q q) :
    (scalarData B Q q).rhoq = gramI r1 r2 Polynomial.X (fun i : Fin (q + 1) => B.b i) := by
  ext i j
  exact B.rhoq_eq sz i j

lemma A1_pos (h : axis = false) : (scalarData B Q q).A1.PosDef := by
  rw [B.A1_gram h]
  refine gramI_posDef B.hb.lt _ _ (fun x hx => ?_) (fun x hx => ?_) fun c hc =>
    B.hb.indep _ Fin.val_injective c hc
  · rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact mul_nonneg (sub_nonneg.2 hx.1) (legS_bounds B.hb.lt hx).1
  · rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact mul_pos (sub_pos.2 hx.1) (legS_pos B.hb.lt hx)

lemma A2_pos (h : axis = false) : (scalarData B Q q).A2.PosDef := by
  rw [B.A2_gram h]
  refine gramI_posDef B.hb.lt _ _ (fun x hx => ?_) (fun x hx => ?_) fun c hc =>
    B.hb.indep _ Fin.val_injective c hc
  · rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact sub_nonneg.2 hx.1
  · rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact sub_pos.2 hx.1

lemma A3_pos : (scalarData B Q q).A3.PosDef := by
  rw [B.A3_gram]
  exact gramI_posDef B.hc.lt _ _ (fun x hx => (legS_bounds B.hc.lt hx).1) (fun x hx => legS_pos B.hc.lt hx)
    fun c hc => B.hc.indep _ Fin.val_injective c hc

lemma trp_indep {n : ℕ} (c : Fin n → ℝ) (hc : ∑ i, c i • trp axis B.b i = 0) : c = 0 := by
  refine B.hb.indep _ Fin.val_injective c ?_
  by_cases h : axis = true
  swap
  · rw [Bool.not_eq_true] at h
    simpa only [h, trp, Bool.false_eq_true, if_false] using hc
  · have e : ∑ i, c i • trp axis B.b i = Polynomial.X * ∑ i, c i • B.b i.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [h, trp, if_true, mul_smul_comm]
    rw [e] at hc
    exact (mul_eq_zero.1 hc).resolve_left Polynomial.X_ne_zero

lemma Mr_pos : (scalarData B Q q).Mr.PosDef := by
  rw [B.Mr_gram]
  refine gramI_posDef B.hb.lt _ _ (fun x hx => ?_) (fun x hx => ?_) fun c hc => B.trp_indep c hc
  · rw [Polynomial.eval_X]
    exact B.r1_nonneg.trans hx.1
  · rw [Polynomial.eval_X]
    exact B.X_pos hx

lemma rhoq_pos (sz : Sizes Q q) : (scalarData B Q q).rhoq.PosDef := by
  rw [B.rhoq_gram sz]
  refine gramI_posDef B.hb.lt _ _ (fun x hx => ?_) (fun x hx => ?_) fun c hc =>
    B.hb.indep _ Fin.val_injective c hc
  · rw [Polynomial.eval_X]
    exact B.r1_nonneg.trans hx.1
  · rw [Polynomial.eval_X]
    exact B.X_pos hx

lemma good (sz : Sizes Q q) : (scalarData B Q q).Good axis := by
  have rn := B.r1_nonneg
  have low : 0 ≤ (if axis = true then (1 : ℝ) else r1) := by split_ifs <;> linarith
  exact ⟨fun j => mul_nonneg (lamv_nonneg _ _ _) low, fun l => mul_nonneg (lamv_nonneg _ _ _) low,
    B.A1_pos, B.A2_pos, fun _ => B.A3_pos, B.Mr_pos, B.rhoq_pos sz⟩

lemma gA_gram (h : axis = false) : (scalarData B Q q).gA =
    gramI r1 r2 (Polynomial.X * (C r2 - Polynomial.X)) (fun i : Fin Q => B.b i) := by
  ext i j
  rw [B.gA_eq, lw_false h, one_mul]
  rfl

lemma gA_pos (h : axis = false) : (scalarData B Q q).gA.PosDef := by
  rw [B.gA_gram h]
  refine gramI_posDef B.hb.lt _ _ (fun x hx => ?_) (fun x hx => ?_) fun c hc =>
    B.hb.indep _ Fin.val_injective c hc
  · rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact mul_nonneg (B.r1_nonneg.trans hx.1) (sub_nonneg.2 hx.2)
  · rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact mul_pos (B.X_pos hx) (sub_pos.2 hx.2)

lemma gRsq_gram (h : axis = true) :
    (scalarData B Q q).gRsq = gramI r1 r2 Polynomial.X (fun i : Fin (Q + 1) => trp axis B.b i) := by
  ext i j
  exact B.Rsq_data h i j

lemma gRsq_pos (h : axis = true) : (scalarData B Q q).gRsq.PosDef := by
  rw [B.gRsq_gram h]
  refine gramI_posDef B.hb.lt _ _ (fun x hx => ?_) (fun x hx => ?_) fun c hc => B.trp_indep c hc
  · rw [Polynomial.eval_X]
    exact B.r1_nonneg.trans hx.1
  · rw [Polynomial.eval_X]
    exact B.X_pos hx

/-- **`G` is positive definite** (so also symmetric). -/
lemma Gtheta_pos : (GthetaM (scalarData B Q q) axis).PosDef := by
  unfold GthetaM
  by_cases h : axis = true
  swap
  · rw [Bool.not_eq_true] at h
    subst h
    rw [if_neg (by simp)]
    have r2pos : 0 < r2 := lt_of_le_of_lt B.r1_nonneg B.hb.lt
    exact (Matrix.PosDef.one.add_posSemidef (quadM_posSemidef _ (B.gA_pos rfl))).smul (inv_pos.2 r2pos)
  · subst h
    rw [if_pos rfl]
    exact (B.gRsq_pos rfl).inv

end Bases

end cells.cell_geometry
