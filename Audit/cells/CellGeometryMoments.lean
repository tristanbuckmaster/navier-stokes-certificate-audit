import Audit.cells.CellGeometryBases

/-!
# `CellGeometry._scalar_forms`: moments of a field, the form of `M`
-/

open NSOrbit NSOrbit.KitFloat Common arith.backends arith.kernels.balls
open Polynomial (C derivative)
open MeasureTheory
open scoped Matrix Polynomial ComplexConjugate ComplexOrder Kronecker

namespace cells.cell_geometry

/-! ### Forms -/

/-- `Gram(P, w1) ⊗ Gram(Q, w2)` inverted bounds the weighted energy. -/
lemma tensor_inv {r1 r2 z1 z2 : ℝ} (hr : r1 ≤ r2) (hz : z1 ≤ z2) (w1 w2 : ℝ[X])
    (n1 : ∀ x ∈ Set.Icc r1 r2, 0 ≤ w1.eval x) (n2 : ∀ y ∈ Set.Icc z1 z2, 0 ≤ w2.eval y) {m n : ℕ}
    (P : Fin m → ℝ[X]) (Q : Fin n → ℝ[X]) {F : ℝ × ℝ → ℂ} (hF : Continuous F) (v : Fin (m * n) → ℂ)
    (hv : ∀ i l, v (finProdFinEquiv (i, l)) = mom r1 r2 z1 z2 (w1 * P i) (w2 * Q l) F)
    {G1 : Matrix (Fin m) (Fin m) ℝ} {G2 : Matrix (Fin n) (Fin n) ℝ} (e1 : gramI r1 r2 w1 P = G1)
    (e2 : gramI z1 z2 w2 Q = G2) (p1 : G1.PosDef) (p2 : G2.PosDef) :
    Cells.qf (cx (kronE G1⁻¹ G2⁻¹)) v ≤ en r1 r2 z1 z2 w1 w2 F := by
  refine tensor_qf hr hz w1 w2 n1 n2 P Q hF v hv _ ?_
  rw [e1, e2, kronE_mul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 p1.isUnit),
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 p2.isUnit), kronE_one]

lemma gram_orth {a b : ℝ} {w : ℝ[X]} {p : ℕ → ℝ[X]} (h : OrthoBasis a b w p) (n : ℕ) :
    gramI a b w (fun i : Fin n => p i) = 1 := by
  ext i j
  simp only [gramI, Matrix.of_apply, h.orth, Matrix.one_apply, Fin.val_inj]

lemma qf_real_pull {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (K : Matrix (Fin m) (Fin m) ℝ) (x : Fin n → ℂ) :
    Cells.qf (cx (Bᵀ * K * B)) x = Cells.qf (cx K) (cx B *ᵥ x) := by
  rw [cx_mul, cx_mul, cx_transpose, qf_pull]

lemma transpose_kronE {m n p q : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin p) (Fin q) ℝ) :
    (kronE A B)ᵀ = kronE Aᵀ Bᵀ := rfl

lemma quad_kron {m n p q : ℕ} (a : Matrix (Fin m) (Fin n) ℝ) (b : Matrix (Fin p) (Fin q) ℝ)
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin p) (Fin p) ℝ) :
    (kronE a b)ᵀ * kronE A⁻¹ B⁻¹ * kronE a b = kronE (quadM a A) (quadM b B) := by
  rw [transpose_kronE, kronE_mul, kronE_mul]
  rfl

lemma quadM_one (n : ℕ) : quadM (1 : Matrix (Fin n) (Fin n) ℝ) 1 = 1 := by
  simp [quadM]

lemma qf_kron_one {m n : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (v : Fin (m * n) → ℂ) :
    Cells.qf (cx (kronE K (1 : Matrix (Fin n) (Fin n) ℝ))) v =
      ∑ l : Fin n, Cells.qf (cx K) (fun j => v (finProdFinEquiv (j, l))) := by
  unfold Cells.qf dotProduct
  rw [sum_fpe, Finset.sum_comm, Complex.re_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.star_apply, kronE_one_mulVec]
  rfl

lemma qf_diag {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℝ) (x : Fin n → ℂ)
    (h : ∀ k, (A *ᵥ x) k = (d k : ℂ) * x k) : Cells.qf A x = ∑ k, d k * ‖x k‖ ^ 2 := by
  unfold Cells.qf dotProduct
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [h, Pi.star_apply, ← starRingEnd_apply]
  rw [mul_left_comm, Complex.conj_mul', Complex.re_ofReal_mul]
  norm_cast

lemma sum_pairs (n : ℕ) (g : ℕ → ℕ → ℝ) :
    ∑ k : Fin (n * n), g (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 =
      ∑ j ∈ Finset.range n, ∑ l ∈ Finset.range n, g j l := by
  rw [sum_fpe]
  simp only [Equiv.symm_apply_apply]
  rw [← Fin.sum_univ_eq_sum_range (fun j => ∑ l ∈ Finset.range n, g j l) n]
  exact Finset.sum_congr rfl fun j _ => Fin.sum_univ_eq_sum_range (fun l => g j l) n

/-- `Σ'`, cut off at `N`: the pairs `(j, l)` with `j, l < N` and `j > Q` or `l > Q`. -/
noncomputable def tailSum (N Q : ℕ) (g : ℕ → ℕ → ℝ) : ℝ :=
  ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => Q < p.1 ∨ Q < p.2), g p.1 p.2

lemma sum_split {N Q : ℕ} (h : Q + 1 ≤ N) (g : ℕ → ℕ → ℝ) :
    ∑ j ∈ Finset.range N, ∑ l ∈ Finset.range N, g j l =
      (∑ j ∈ Finset.range (Q + 1), ∑ l ∈ Finset.range (Q + 1), g j l) + tailSum N Q g := by
  unfold tailSum
  rw [← Finset.sum_product' (Finset.range N), ← Finset.sum_product' (Finset.range (Q + 1)),
    ← Finset.sum_filter_add_sum_filter_not (Finset.range N ×ˢ Finset.range N) (fun p => Q < p.1 ∨ Q < p.2),
    add_comm]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext p
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, not_or, not_lt]
  omega

/-! ### The moments of a field -/

/-- `f_jl`. -/
noncomputable def coefM {r1 r2 z1 z2 : ℝ} {axis : Bool} (B : Bases r1 r2 z1 z2 axis) (f : ℝ × ℝ → ℂ)
    (j l : ℕ) : ℂ := mom r1 r2 z1 z2 (lw axis * B.b j) (B.c l) f

/-- `∫ c_l f dz` on the side `r`. -/
noncomputable def sideR {r1 r2 z1 z2 : ℝ} {axis : Bool} (B : Bases r1 r2 z1 z2 axis) (f : ℝ × ℝ → ℂ)
    (r : ℝ) (l : ℕ) : ℂ := ∫ y, (((B.c l).eval y : ℝ) : ℂ) * f (r, y) ∂mu1 z1 z2

/-- `∫ r W_j f dr` on the side `z`. -/
noncomputable def sideZ {r1 r2 z1 z2 : ℝ} {axis : Bool} (B : Bases r1 r2 z1 z2 axis) (f : ℝ × ℝ → ℂ)
    (z : ℝ) (j : ℕ) : ℂ := ∫ x, (((Polynomial.X * B.W j).eval x : ℝ) : ℂ) * f (x, z) ∂mu1 r1 r2

/-- The coefficients of degrees `< n`, as a vector. -/
noncomputable def coefV {r1 r2 z1 z2 : ℝ} {axis : Bool} (B : Bases r1 r2 z1 z2 axis) (f : ℝ × ℝ → ℂ)
    (n : ℕ) : Fin (n * n) → ℂ :=
  fun k => coefM B f (finProdFinEquiv.symm k).1.val (finProdFinEquiv.symm k).2.val

lemma coefV_apply {r1 r2 z1 z2 : ℝ} {axis : Bool} (B : Bases r1 r2 z1 z2 axis) (f : ℝ × ℝ → ℂ) {n : ℕ}
    (j l : Fin n) : coefV B f n (finProdFinEquiv (j, l)) = coefM B f j l := by
  simp [coefV]

/-- The five blocks `(f_jl), F_L, F_R, F_B, F_T`, in the order of the program. -/
def xw {α : Type*} {n nq : ℕ} (co : Fin (n * n) → α) (FL FR FB FT : Fin nq → α) : Fin (width n nq) → α :=
  Fin.addCases (Fin.addCases (Fin.addCases co fun i => FL (Fin.cast (one_mul nq) i))
    fun i => FR (Fin.cast (one_mul nq) i))
    fun i => Fin.addCases FB FT (Fin.cast (two_mul nq) i)

/-- `x_f`. -/
noncomputable def xf {r1 r2 z1 z2 : ℝ} {axis : Bool} (B : Bases r1 r2 z1 z2 axis) (f : ℝ × ℝ → ℂ)
    (Q q : ℕ) : Fin ((Q + 1) * (Q + 1) + (1 * (q + 1) + 1 * (q + 1) + 2 * (q + 1))) → ℂ :=
  fun k => xw (coefV B f (Q + 1)) (fun l => sideR B f r1 l) (fun l => sideR B f r2 l)
    (fun j => sideZ B f z1 j) (fun j => sideZ B f z2 j) (Fin.cast (size_eq (Q + 1) (q + 1)) k)

lemma byR_mulVec {n p p' nq : ℕ} (d : ScalarData n p p' nq) (co : Fin (n * n) → ℂ) (FL FR FB FT : Fin nq → ℂ) :
    cx (byR d) *ᵥ xw co FL FR FB FT =
      cx (kronE (-d.b) d.Pq) *ᵥ co +
      cx (kronE d.lo (1 : Matrix (Fin nq) (Fin nq) ℝ)) *ᵥ (fun i => FL (Fin.cast (one_mul nq) i)) +
      cx (kronE d.hi (1 : Matrix (Fin nq) (Fin nq) ℝ)) *ᵥ (fun i => FR (Fin.cast (one_mul nq) i)) := by
  unfold byR
  rw [hcat_mulVec, hcat_mulVec, hcat_mulVec, cx_zero_mulVec, add_zero]
  simp only [xw, Fin.addCases_left, Fin.addCases_right]

lemma kron_col {p nq : ℕ} (lo : Matrix (Fin p) (Fin 1) ℝ) (F : Fin nq → ℂ) (i : Fin p) (l : Fin nq) :
    (cx (kronE lo (1 : Matrix (Fin nq) (Fin nq) ℝ)) *ᵥ fun k => F (Fin.cast (one_mul nq) k))
      (finProdFinEquiv (i, l)) = (lo i 0 : ℂ) * F l := by
  rw [kronE_mulVec, Fin.sum_univ_one, Finset.sum_eq_single l]
  · have e : Fin.cast (one_mul nq) (finProdFinEquiv ((0 : Fin 1), l)) = l := by
      apply Fin.ext
      simp [finProdFinEquiv]
    rw [e, Matrix.one_apply_eq, Complex.ofReal_one, mul_one]
  · intro t _ ht
    rw [Matrix.one_apply_ne (Ne.symm ht), Complex.ofReal_zero, mul_zero, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

lemma kron_row {p n nq : ℕ} (Cz : Matrix (Fin p) (Fin nq) ℝ) (v : Matrix (Fin n) (Fin 1) ℝ) (F : Fin nq → ℂ)
    (i : Fin p) (m : Fin n) :
    (cx (kronE Cz v) *ᵥ fun k => F (Fin.cast (mul_one nq) k)) (finProdFinEquiv (i, m)) =
      (v m 0 : ℂ) * ∑ t, (Cz i t : ℂ) * F t := by
  rw [kronE_mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have e : Fin.cast (mul_one nq) (finProdFinEquiv (t, (0 : Fin 1))) = t := by
    apply Fin.ext
    simp [finProdFinEquiv]
  rw [Fin.sum_univ_one, e]
  ring

lemma byZ_mulVec {n p p' nq : ℕ} (d : ScalarData n p p' nq) (co : Fin (n * n) → ℂ) (FL FR FB FT : Fin nq → ℂ) :
    cx (byZ d) *ᵥ xw co FL FR FB FT =
      cx (kronE (-d.rho) d.DX) *ᵥ co +
      cx (kronE d.Cz d.zlo) *ᵥ (fun k => FB (Fin.cast (mul_one nq) k)) +
      cx (kronE d.Cz d.zhi) *ᵥ (fun k => FT (Fin.cast (mul_one nq) k)) := by
  set y : Fin (n * n + 2 * nq + nq * 1 + nq * 1) → ℂ := fun k => xw co FL FR FB FT (Fin.cast (widthz n nq) k)
    with hy
  have cast : cx (byZ d) *ᵥ xw co FL FR FB FT =
      cx (hcatR (hcatR (hcatR (kronE (-d.rho) d.DX) (0 : Matrix (Fin (nq * n)) (Fin (2 * nq)) ℝ))
        (kronE d.Cz d.zlo)) (kronE d.Cz d.zhi)) *ᵥ y := by
    funext i
    unfold Matrix.mulVec dotProduct
    refine (Fintype.sum_equiv (finCongr (widthz n nq)) _ _ fun k => ?_).symm
    simp [hy, byZ, castM, cx]
  have p1 : (fun j => y (Fin.castAdd (nq * 1) (Fin.castAdd (nq * 1) (Fin.castAdd (2 * nq) j)))) = co := by
    funext j
    have e : Fin.cast (widthz n nq) (Fin.castAdd (nq * 1) (Fin.castAdd (nq * 1) (Fin.castAdd (2 * nq) j))) =
        Fin.castAdd (2 * nq) (Fin.castAdd (1 * nq) (Fin.castAdd (1 * nq) j)) := by
      apply Fin.ext
      simp
    simp only [hy, e, xw, Fin.addCases_left]
  have p3 : (fun j => y (Fin.castAdd (nq * 1) (Fin.natAdd (n * n + 2 * nq) j))) =
      fun k => FB (Fin.cast (mul_one nq) k) := by
    funext j
    have hj : j.val < nq := lt_of_lt_of_eq j.isLt (mul_one nq)
    have e : Fin.cast (widthz n nq) (Fin.castAdd (nq * 1) (Fin.natAdd (n * n + 2 * nq) j)) =
        Fin.natAdd (n * n + 1 * nq + 1 * nq)
          (Fin.cast (two_mul nq).symm (Fin.castAdd nq (Fin.cast (mul_one nq) j))) := by
      apply Fin.ext
      simp
      omega
    simp only [hy, e, xw, Fin.addCases_right]
    have e2 : Fin.cast (two_mul nq) (Fin.cast (two_mul nq).symm (Fin.castAdd nq (Fin.cast (mul_one nq) j))) =
        Fin.castAdd nq (Fin.cast (mul_one nq) j) := Fin.ext rfl
    rw [e2, Fin.addCases_left]
  have p4 : (fun j => y (Fin.natAdd (n * n + 2 * nq + nq * 1) j)) = fun k => FT (Fin.cast (mul_one nq) k) := by
    funext j
    have hj : j.val < nq := lt_of_lt_of_eq j.isLt (mul_one nq)
    have e : Fin.cast (widthz n nq) (Fin.natAdd (n * n + 2 * nq + nq * 1) j) =
        Fin.natAdd (n * n + 1 * nq + 1 * nq)
          (Fin.cast (two_mul nq).symm (Fin.natAdd nq (Fin.cast (mul_one nq) j))) := by
      apply Fin.ext
      simp
      omega
    simp only [hy, e, xw, Fin.addCases_right]
    have e2 : Fin.cast (two_mul nq) (Fin.cast (two_mul nq).symm (Fin.natAdd nq (Fin.cast (mul_one nq) j))) =
        Fin.natAdd nq (Fin.cast (mul_one nq) j) := Fin.ext rfl
    rw [e2, Fin.addCases_right]
  rw [cast, hcat_mulVec, hcat_mulVec, hcat_mulVec, cx_zero_mulVec, add_zero, p1, p3, p4]

/-- The form of `Mmat` on the five blocks. -/
lemma Mmat_qf {n p p' nq : ℕ} (d : ScalarData n p p' nq) (axis : Bool) (co : Fin (n * n) → ℂ)
    (FL FR FB FT : Fin nq → ℂ) :
    Cells.qf (cx (Mmat d axis)) (fun k => xw co FL FR FB FT (Fin.cast (size_eq n nq) k)) =
      Cells.qf (cx (Gmat d axis)) co +
      Cells.qf (cx (kronE d.Mr⁻¹ (1 : Matrix (Fin nq) (Fin nq) ℝ))) (cx (byR d) *ᵥ xw co FL FR FB FT) +
      Cells.qf (cx (kronE d.rhoq⁻¹ (1 : Matrix (Fin n) (Fin n) ℝ))) (cx (byZ d) *ᵥ xw co FL FR FB FT) := by
  set x : Fin (n * n + (1 * nq + 1 * nq + 2 * nq)) → ℂ := fun k => xw co FL FR FB FT (Fin.cast (size_eq n nq) k)
    with hx
  have sub : ∀ A : Matrix (Fin (width n nq)) (Fin (width n nq)) ℝ,
      Cells.qf (cx (A.submatrix (Fin.cast (size_eq n nq)) (Fin.cast (size_eq n nq)))) x =
        Cells.qf (cx A) (xw co FL FR FB FT) := by
    intro A
    unfold Cells.qf dotProduct Matrix.mulVec dotProduct
    congr 1
    refine Fintype.sum_equiv (finCongr (size_eq n nq)) _ _ fun i => ?_
    refine congrArg₂ (· * ·) (by simp [hx]) ?_
    exact Fintype.sum_equiv (finCongr (size_eq n nq)) _ _ fun k => by simp [hx, cx]
  have sel : cx (selM (n * n) (1 * nq + 1 * nq + 2 * nq)) *ᵥ x = co := by
    funext i
    have e : Fin.cast (size_eq n nq) (Fin.castAdd (1 * nq + 1 * nq + 2 * nq) i) =
        Fin.castAdd (2 * nq) (Fin.castAdd (1 * nq) (Fin.castAdd (1 * nq) i)) := by
      apply Fin.ext
      simp
    unfold Matrix.mulVec dotProduct
    rw [Finset.sum_eq_single (Fin.castAdd (1 * nq + 1 * nq + 2 * nq) i)]
    · simp only [cx_apply, selM, Matrix.of_apply, if_true, Complex.ofReal_one, one_mul, hx, e, xw,
        Fin.addCases_left]
    · intro k _ hk
      simp only [cx_apply, selM, Matrix.of_apply, if_neg hk, Complex.ofReal_zero, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  unfold Mmat
  rw [cx_add, cx_add, qf_add, qf_add, sub, sub]
  unfold embedM
  rw [qf_real_pull, sel, ← Matrix.mul_assoc, ← Matrix.mul_assoc, qf_real_pull, qf_real_pull]

end cells.cell_geometry
