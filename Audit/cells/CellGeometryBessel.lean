import Audit.cells.CellGeometryEnergyModel
import Audit.cells.CellGeometryFields

/-!
`CellGeometry._energies`, conclusion 3 (`cell_geometry.md`): Bessel's inequality for the derivative, for one velocity
component, and the top coefficients. The contract is in `CellGeometryForms.lean`.
-/

open NSOrbit NSOrbit.KitFloat Common arith.backends arith.kernels.balls
open Polynomial (C derivative)
open MeasureTheory
open scoped Matrix Polynomial ComplexConjugate ComplexOrder Kronecker

noncomputable section
namespace cells.cell_geometry

/-! ### Conclusion 3: Bessel's inequality for the derivative -/

/-- `(L (1 - x^2) p)'` is `L` times a polynomial of degree `<= deg p + 1`. -/
lemma sigma_deriv {axis : Bool} {a b : ℝ} (h : a < b) (on : axis = true → a = 0) (p : ℝ[X]) (i : ℕ)
    (hp : p.natDegree ≤ i) :
    ∃ R : ℝ[X], R.natDegree ≤ i + 1 ∧
      derivative (lw axis * legS (kof a b) (cof a b) * p) = lw axis * R := by
  cases axis with
  | false =>
    refine ⟨derivative (legS (kof a b) (cof a b) * p), ?_, by simp [lw]⟩
    exact (deriv_natDeg (mul_natDeg (legS_natDegree _ _) hp)).trans (by omega)
  | true =>
    set k := kof a b with hk
    have k0 : k ≠ 0 := kof_ne h
    set T : ℝ[X] := C (k ^ 2) * (C (2 / k) - Polynomial.X) with hT
    have factor : legS k (cof a b) = Polynomial.X * T := by
      refine Polynomial.funext fun x => ?_
      simp only [hT, legS_eval, cof_axis h (on rfl), Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_sub]
      field_simp
      ring
    have dT : T.natDegree ≤ 1 := by
      rw [hT]
      exact (Polynomial.natDegree_C_mul_le _ _).trans (C_X_natDegree _)
    have dTp : (T * p).natDegree ≤ i + 1 := (mul_natDeg dT hp).trans (by omega)
    refine ⟨(2 : ℝ) • (T * p) + Polynomial.X * derivative (T * p), ?_, ?_⟩
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_smul_le _ _).trans dTp) ?_)
      exact (mul_natDeg X_natDeg (deriv_natDeg dTp)).trans (by omega)
    · have e : lw true * legS k (cof a b) * p = Polynomial.X ^ 2 * (T * p) := by
        rw [factor]
        simp only [lw, if_true]
        ring
      rw [e, Polynomial.derivative_mul, Polynomial.derivative_X_pow]
      simp only [lw, if_true, Polynomial.smul_eq_C_mul, Nat.cast_ofNat, map_ofNat]
      ring

/-- `e_ji`: the coefficients of `(1 - x^2) p_j'`. -/
noncomputable def ec (axis : Bool) (a b : ℝ) (p : ℕ → ℝ[X]) (j i : ℕ) : ℝ :=
  ip a b (lw axis) (p i) (legS (kof a b) (cof a b) * derivative (p j))

section Deriv

variable {axis : Bool} {a b : ℝ} {p : ℕ → ℝ[X]}

lemma ec_low (h : OrthoBasis a b (lw axis) p) (on : axis = true → a = 0) {i j : ℕ} (ij : i + 1 < j) :
    ec axis a b p j i = 0 := by
  obtain ⟨R, dR, hR⟩ := sigma_deriv h.lt on (p i) i (h.natDeg i).le
  have d := pint_deriv a b (lw axis * legS (kof a b) (cof a b) * p i * p j)
  rw [Polynomial.derivative_mul, map_add, hR] at d
  simp only [Polynomial.eval_mul, legS_left h.lt, legS_right h.lt, mul_zero, zero_mul, sub_self] at d
  have zero : pint a b (lw axis * R * p j) = 0 := by
    have : ip a b (lw axis) R (p j) = 0 :=
      h.ip_low (Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast (show R.natDegree < j by omega)))
    exact this
  unfold ec
  rw [ip_weight]
  unfold ip
  linarith

lemma ec_parseval (h : OrthoBasis a b (lw axis) p) (on : axis = true → a = 0)
    (nn : ∀ x ∈ Set.Icc a b, 0 ≤ (lw axis).eval x) (Q N : ℕ) (hQ : 1 ≤ Q) (y : ℕ → ℝ) :
    ∑ i ∈ Finset.range (N + 1), (∑ j ∈ Finset.Ico Q N, ec axis a b p j i * y j) ^ 2 ≤
      ∑ j ∈ Finset.Ico Q N, lamv axis (kof a b) j * y j ^ 2 := by
  set S := legS (kof a b) (cof a b) with hS
  set J := Finset.Ico Q N with hJ
  set D : ℝ[X] := ∑ j ∈ J, y j • derivative (p j) with hD
  set P : ℝ[X] := ∑ j ∈ J, y j • (S * derivative (p j)) with hP
  have PD : P = S * D := by
    rw [hP, hD, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => (mul_smul_comm _ _ _).symm
  have deg : P.natDegree ≤ N := by
    rw [hP]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    have hj' := Finset.mem_Ico.1 hj
    refine (Polynomial.natDegree_smul_le _ _).trans ?_
    exact (mul_natDeg (legS_natDegree _ _) (deriv_natDeg (h.natDeg j).le)).trans (by omega)
  have coef : ∀ i, ip a b (lw axis) P (p i) = ∑ j ∈ J, ec axis a b p j i * y j := by
    intro i
    rw [hP, ip_sum_left]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ec, ip_comm, mul_comm]
  have parseval : ip a b (lw axis) P P = ∑ i ∈ Finset.range (N + 1), (ip a b (lw axis) P (p i)) ^ 2 := by
    have e := h.expand (N + 1) P (Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le deg))
    have key : ip a b (lw axis) (∑ i ∈ Finset.range (N + 1), ip a b (lw axis) P (p i) • p i) P =
        ∑ i ∈ Finset.range (N + 1), (ip a b (lw axis) P (p i)) ^ 2 := by
      rw [ip_sum_left]
      exact Finset.sum_congr rfl fun i _ => by rw [ip_comm a b _ (p i), sq]
    rwa [← e] at key
  have mono : ip a b (lw axis) P P ≤ ip a b (lw axis * S) D D := by
    refine intervalIntegral.integral_mono_on h.lt.le ((Polynomial.continuous _).intervalIntegrable _ _)
      ((Polynomial.continuous _).intervalIntegrable _ _) fun x hx => ?_
    have s := legS_bounds h.lt hx
    rw [← hS] at s
    rw [PD]
    simp only [Polynomial.eval_mul]
    have w := nn x hx
    have t : 0 ≤ (lw axis).eval x * S.eval x * (D.eval x * D.eval x) :=
      mul_nonneg (mul_nonneg w s.1) (mul_self_nonneg _)
    nlinarith [mul_nonneg t (sub_nonneg.2 s.2)]
  have diag : ip a b (lw axis * S) D D = ∑ j ∈ J, lamv axis (kof a b) j * y j ^ 2 := by
    have o : ∀ m j, ip a b (lw axis * S) (derivative (p m)) (derivative (p j)) =
        if m = j then lamv axis (kof a b) m else 0 := fun m j => h.orth_deriv on m j
    have inner : ∀ j ∈ J, ip a b (lw axis * S) (derivative (p j)) D = y j * lamv axis (kof a b) j := by
      intro j hj
      rw [ip_comm, hD, ip_sum_left]
      simp only [o, mul_ite, mul_zero]
      rw [Finset.sum_ite_eq' J j fun m => y m * lamv axis (kof a b) m, if_pos hj]
    have key : ip a b (lw axis * S) (∑ j ∈ J, y j • derivative (p j)) D =
        ∑ j ∈ J, lamv axis (kof a b) j * y j ^ 2 := by
      rw [ip_sum_left]
      exact Finset.sum_congr rfl fun j hj => by rw [inner j hj]; ring
    rwa [← hD] at key
  calc ∑ i ∈ Finset.range (N + 1), (∑ j ∈ J, ec axis a b p j i * y j) ^ 2
      = ∑ i ∈ Finset.range (N + 1), (ip a b (lw axis) P (p i)) ^ 2 :=
        Finset.sum_congr rfl fun i _ => by rw [coef]
    _ = ip a b (lw axis) P P := parseval.symm
    _ ≤ ip a b (lw axis * S) D D := mono
    _ = _ := diag

/-- If `lambda_j v_j = Σ_i e_ji s_i` for `Q <= j < N`, then `Σ_j lambda_j |v_j|^2 <= Σ_{i >= Q-1} |s_i|^2`. -/
lemma bessel_deriv (h : OrthoBasis a b (lw axis) p) (on : axis = true → a = 0)
    (nn : ∀ x ∈ Set.Icc a b, 0 ≤ (lw axis).eval x) (Q N : ℕ) (hQ : 1 ≤ Q) (v s : ℕ → ℂ)
    (id : ∀ j ∈ Finset.Ico Q N, (lamv axis (kof a b) j : ℂ) * v j =
      ∑ i ∈ Finset.range (N + 1), (ec axis a b p j i : ℂ) * s i) :
    ∑ j ∈ Finset.Ico Q N, lamv axis (kof a b) j * ‖v j‖ ^ 2 ≤ ∑ i ∈ Finset.Ico (Q - 1) (N + 1), ‖s i‖ ^ 2 := by
  set J := Finset.Ico Q N with hJ
  set I := Finset.Ico (Q - 1) (N + 1) with hI
  set X := ∑ j ∈ J, lamv axis (kof a b) j * ‖v j‖ ^ 2 with hX
  set Y := ∑ i ∈ I, ‖s i‖ ^ 2 with hY
  set t : ℕ → ℂ := fun i => ∑ j ∈ J, (ec axis a b p j i : ℂ) * v j with ht
  have X0 : 0 ≤ X := Finset.sum_nonneg fun j _ => mul_nonneg (lamv_nonneg _ _ _) (sq_nonneg _)
  have Y0 : 0 ≤ Y := Finset.sum_nonneg fun i _ => sq_nonneg _
  have sub : I ⊆ Finset.range (N + 1) := fun i hi =>
    Finset.mem_range.2 (Finset.mem_Ico.1 hi).2
  have tzero : ∀ i ∈ Finset.range (N + 1), i ∉ I → t i = 0 := by
    intro i hi ni
    have : i + 1 < Q := by
      rw [hI, Finset.mem_Ico] at ni
      have := Finset.mem_range.1 hi
      omega
    refine Finset.sum_eq_zero fun j hj => ?_
    have := (Finset.mem_Ico.1 hj).1
    rw [ec_low h on (show i + 1 < j by omega), Complex.ofReal_zero, zero_mul]
  have e1 : X = (∑ i ∈ I, conj (t i) * s i).re := by
    have a1 : X = (∑ j ∈ J, conj (v j) * ((lamv axis (kof a b) j : ℂ) * v j)).re := by
      rw [hX, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_left_comm, Complex.conj_mul', Complex.re_ofReal_mul]
      norm_cast
    have a2 : (∑ j ∈ J, conj (v j) * ((lamv axis (kof a b) j : ℂ) * v j)) =
        ∑ i ∈ Finset.range (N + 1), conj (t i) * s i := by
      have step : ∀ j ∈ J, conj (v j) * ((lamv axis (kof a b) j : ℂ) * v j) =
          ∑ i ∈ Finset.range (N + 1), conj (v j) * ((ec axis a b p j i : ℂ) * s i) := fun j hj => by
        rw [id j hj, Finset.mul_sum]
      rw [Finset.sum_congr rfl step, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [ht, map_sum, map_mul, Complex.conj_ofReal, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [a1, a2]
    congr 1
    exact (Finset.sum_subset sub fun i hi ni => by rw [tzero i hi ni, map_zero, zero_mul]).symm
  have e2 : ∑ i ∈ I, ‖t i‖ ^ 2 ≤ X := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg sub fun i _ _ => sq_nonneg _).trans ?_
    have re := ec_parseval h on nn Q N hQ fun j => (v j).re
    have im := ec_parseval h on nn Q N hQ fun j => (v j).im
    have split : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    have tre : ∀ i, (t i).re = ∑ j ∈ J, ec axis a b p j i * (v j).re := fun i => by
      simp only [ht, Complex.re_sum, Complex.re_ofReal_mul]
    have tim : ∀ i, (t i).im = ∑ j ∈ J, ec axis a b p j i * (v j).im := fun i => by
      simp only [ht, Complex.im_sum, Complex.im_ofReal_mul]
    have l : ∑ i ∈ Finset.range (N + 1), ‖t i‖ ^ 2 =
        (∑ i ∈ Finset.range (N + 1), (∑ j ∈ J, ec axis a b p j i * (v j).re) ^ 2) +
        ∑ i ∈ Finset.range (N + 1), (∑ j ∈ J, ec axis a b p j i * (v j).im) ^ 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [split, tre, tim]
    have r : X = (∑ j ∈ J, lamv axis (kof a b) j * (v j).re ^ 2) +
        ∑ j ∈ J, lamv axis (kof a b) j * (v j).im ^ 2 := by
      rw [hX, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [split, mul_add]
    rw [l, r]
    exact add_le_add re im
  have cs : X ≤ Real.sqrt X * Real.sqrt Y := by
    have step1 : X ≤ ∑ i ∈ I, ‖t i‖ * ‖s i‖ := by
      conv_lhs => rw [e1]
      refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans (le_of_eq ?_))
      exact Finset.sum_congr rfl fun i _ => by rw [norm_mul, Complex.norm_conj]
    refine step1.trans ((Real.sum_mul_le_sqrt_mul_sqrt I _ _).trans ?_)
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt e2) (Real.sqrt_nonneg _)
  have sx := Real.mul_self_sqrt X0
  have sy := Real.mul_self_sqrt Y0
  have x0 := Real.sqrt_nonneg X
  have y0 := Real.sqrt_nonneg Y
  rcases eq_or_lt_of_le x0 with z | pos
  · have : X = 0 := by rw [← sx, ← z, mul_zero]
    rw [this]
    exact Y0
  · have le : Real.sqrt X ≤ Real.sqrt Y := le_of_mul_le_mul_left (sx.le.trans cs) pos
    calc X = Real.sqrt X * Real.sqrt X := sx.symm
      _ ≤ Real.sqrt Y * Real.sqrt Y := mul_le_mul le le x0 y0
      _ = Y := sy

end Deriv

/-! ### The split of the sum of conclusion 3 -/

lemma sum_high (Q N : ℕ) (g : ℕ → ℕ → ℝ) (h : Q ≤ N) :
    ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => Q ≤ p.1 ∨ Q ≤ p.2), g p.1 p.2 =
      (∑ l ∈ Finset.range N, ∑ j ∈ Finset.Ico Q N, g j l) +
        ∑ j ∈ Finset.range Q, ∑ l ∈ Finset.Ico Q N, g j l := by
  have e : (Finset.range N ×ˢ Finset.range N).filter (fun p => Q ≤ p.1 ∨ Q ≤ p.2) =
      (Finset.Ico Q N ×ˢ Finset.range N) ∪ (Finset.range Q ×ˢ Finset.Ico Q N) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have d : Disjoint (Finset.Ico Q N ×ˢ Finset.range N) (Finset.range Q ×ˢ Finset.Ico Q N) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at h1 h2
    omega
  rw [e, Finset.sum_union d, Finset.sum_product_right' (Finset.Ico Q N), Finset.sum_product' (Finset.range Q)]

lemma sum_top (Q N : ℕ) (g : ℕ → ℕ → ℝ) (nn : ∀ j l, 0 ≤ g j l) (A C' : Finset ℕ)
    (B' : Finset (ℕ × ℕ)) (sub : A ×ˢ C' ⊆ B' ∪ (Finset.range N ×ˢ Finset.range N).filter (fun p => Q < p.1 ∨ Q < p.2))
    (dis : Disjoint B' ((Finset.range N ×ˢ Finset.range N).filter (fun p => Q < p.1 ∨ Q < p.2))) :
    ∑ p ∈ A ×ˢ C', g p.1 p.2 ≤ (∑ p ∈ B', g p.1 p.2) + tailSum N Q g := by
  unfold tailSum
  rw [← Finset.sum_union dis]
  exact Finset.sum_le_sum_of_subset_of_nonneg sub fun p _ _ => nn _ _

namespace Bases

variable {r1 r2 z1 z2 : ℝ} {axis : Bool} (B : Bases r1 r2 z1 z2 axis) {f fr fz : ℝ × ℝ → ℂ}

include B

/-- `lambda_j f_jl = Σ_i e_ji (∂_r f)_il`. -/
lemma coef_r (h : C1Field f fr fz) (N j l : ℕ) (hj : j < N) :
    (lamv axis (kof r1 r2) j : ℂ) * coefM B f j l =
      ∑ i ∈ Finset.range (N + 1), (ec axis r1 r2 B.b j i : ℂ) * coefM B fr i l := by
  have hr := B.hb.lt
  have mf : MemLp f 2 (mu2 r1 r2 z1 z2) := memLp_rect h.cf
  have mr : MemLp fr 2 (mu2 r1 r2 z1 z2) := memLp_rect h.cr
  set w := lw axis * legS (kof r1 r2) (cof r1 r2) with hw
  have w1 : w.eval r1 = 0 := by rw [hw, Polynomial.eval_mul, legS_left hr, mul_zero]
  have w2 : w.eval r2 = 0 := by rw [hw, Polynomial.eval_mul, legS_right hr, mul_zero]
  have ibp := mom_ibp_r (z1 := z1) (z2 := z2) hr.le (w * derivative (B.b j)) (B.c l) h.cf h.cr h.dr
  have left : mom r1 r2 z1 z2 (w * derivative (B.b j)) (B.c l) fr =
      (lamv axis (kof r1 r2) j : ℂ) * coefM B f j l := by
    rw [ibp]
    have s : ∀ t, w.eval t = 0 → (w * derivative (B.b j)).eval t = 0 := fun t e => by
      rw [Polynomial.eval_mul, e, zero_mul]
    simp only [s r1 w1, s r2 w2, Complex.ofReal_zero, zero_mul, sub_self, mul_zero, integral_zero, zero_sub]
    rw [hw, B.hb.deriv_sigma B.on_axis, mom_neg_left, neg_neg]
    have e : (lamv axis (kof r1 r2) j • (lw axis * B.b j)) =
        ∑ _k : Fin 1, lamv axis (kof r1 r2) j • (lw axis * B.b j) := by rw [Fin.sum_univ_one]
    rw [e, mom_sum_left _ _ _ _ mf, Fin.sum_univ_one]
    try rfl
  have deg : (legS (kof r1 r2) (cof r1 r2) * derivative (B.b j)).natDegree < N + 1 := by
    rcases Nat.eq_zero_or_pos j with e | e
    · have z : derivative (B.b j) = 0 := Polynomial.derivative_of_natDegree_zero ((B.hb.natDeg j).trans e)
      rw [z, mul_zero, Polynomial.natDegree_zero]
      omega
    · exact (mul_natDeg (legS_natDegree _ _) (deriv_natDeg (B.hb.natDeg j).le)).trans_lt (by omega)
  have rp := rep B.hb _ deg (fun i : Fin (N + 1) => ec axis r1 r2 B.b j i) fun _ => rfl
  have m := mom_rep (z1 := z1) (z2 := z2) (lw axis) _ (B.c l) _ _ rp mr
  rw [← left, hw, mul_assoc, m]
  exact Fin.sum_univ_eq_sum_range (fun i => (ec axis r1 r2 B.b j i : ℂ) * coefM B fr i l) (N + 1)

/-- `mu_l f_jl = Σ_m e_lm (∂_z f)_jm`. -/
lemma coef_z (h : C1Field f fr fz) (N j l : ℕ) (hl : l < N) :
    (lamv false (kof z1 z2) l : ℂ) * coefM B f j l =
      ∑ m ∈ Finset.range (N + 1), (ec false z1 z2 B.c l m : ℂ) * coefM B fz j m := by
  have hz := B.hc.lt
  have mf : MemLp f 2 (mu2 r1 r2 z1 z2) := memLp_rect h.cf
  have mz : MemLp fz 2 (mu2 r1 r2 z1 z2) := memLp_rect h.cz
  have hc1 : OrthoBasis z1 z2 (lw false) B.c := B.hc
  set w := legS (kof z1 z2) (cof z1 z2) with hw
  have w1 : w.eval z1 = 0 := legS_left hz
  have w2 : w.eval z2 = 0 := legS_right hz
  have ibp := mom_ibp_z (r1 := r1) (r2 := r2) hz.le (lw axis * B.b j) (w * derivative (B.c l)) h.cf h.cz h.dz
  have left : mom r1 r2 z1 z2 (lw axis * B.b j) (w * derivative (B.c l)) fz =
      (lamv false (kof z1 z2) l : ℂ) * coefM B f j l := by
    rw [ibp]
    have s : ∀ t, w.eval t = 0 → (w * derivative (B.c l)).eval t = 0 := fun t e => by
      rw [Polynomial.eval_mul, e, zero_mul]
    simp only [s z1 w1, s z2 w2, Complex.ofReal_zero, zero_mul, sub_self, mul_zero, integral_zero, zero_sub]
    have d := hc1.deriv_sigma (fun e => by simp at e) l
    have one : lw false = 1 := rfl
    rw [one, one_mul, one_mul] at d
    rw [hw, d, mom_neg_right, neg_neg]
    have e : (lamv false (kof z1 z2) l • B.c l) = ∑ _k : Fin 1, lamv false (kof z1 z2) l • B.c l := by
      rw [Fin.sum_univ_one]
    rw [e, mom_sum_right _ _ _ _ mf, Fin.sum_univ_one]
    try rfl
  have deg : (w * derivative (B.c l)).natDegree < N + 1 := by
    rcases Nat.eq_zero_or_pos l with e | e
    · have z : derivative (B.c l) = 0 := Polynomial.derivative_of_natDegree_zero ((B.hc.natDeg l).trans e)
      rw [z, mul_zero, Polynomial.natDegree_zero]
      omega
    · exact (mul_natDeg (legS_natDegree _ _) (deriv_natDeg (B.hc.natDeg l).le)).trans_lt (by omega)
  have rp := rep hc1 _ deg (fun m : Fin (N + 1) => ec false z1 z2 B.c l m) fun _ => by
    unfold ec
    rfl
  have m := mom_rep_right (z1 := z1) (z2 := z2) (lw axis * B.b j) _ _ _ rp mz
  rw [← left, m]
  exact Fin.sum_univ_eq_sum_range (fun m => (ec false z1 z2 B.c l m : ℂ) * coefM B fz j m) (N + 1)

/-- **Conclusion 3 for one velocity component** `u` with `∂_r u = s0`, `∂_z u = s2`. -/
lemma velocity {Q : ℕ} (hQ : 1 ≤ Q) {u s0 s2 : ℝ × ℝ → ℂ} (h : C1Field u s0 s2) (N : ℕ) (hN : Q + 1 ≤ N) :
    ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => Q ≤ p.1 ∨ Q ≤ p.2), ‖coefM B u p.1 p.2‖ ^ 2 ≤
      (lamv axis (kof r1 r2) Q)⁻¹ *
          ((∑ i ∈ Finset.Ico (Q - 1) (Q + 1), ∑ l ∈ Finset.range (Q + 1), ‖coefM B s0 i l‖ ^ 2) +
            tailSum (N + 1) Q (fun j l => ‖coefM B s0 j l‖ ^ 2)) +
      (lamv false (kof z1 z2) Q)⁻¹ *
          ((∑ j ∈ Finset.range Q, ∑ m ∈ Finset.Ico (Q - 1) (Q + 1), ‖coefM B s2 j m‖ ^ 2) +
            tailSum (N + 1) Q (fun j l => ‖coefM B s2 j l‖ ^ 2)) := by
  have hr := B.hb.lt
  have hz := B.hc.lt
  have kr : kof r1 r2 ≠ 0 := kof_ne hr
  have kz : kof z1 z2 ≠ 0 := kof_ne hz
  have pos : ∀ (ax : Bool) (k : ℝ), k ≠ 0 → 0 < lamv ax k Q := by
    intro ax k k0
    have q0 : (0 : ℝ) < Q := by exact_mod_cast hQ
    have e : (0 : ℝ) ≤ if ax = true then (1 : ℝ) else 0 := by split_ifs <;> norm_num
    unfold lamv
    have : 0 < k ^ 2 := by positivity
    exact mul_pos (mul_pos q0 (by linarith)) this
  have mono : ∀ (ax : Bool) (k : ℝ) (j : ℕ), Q ≤ j → lamv ax k Q ≤ lamv ax k j := by
    intro ax k j hj
    have c : (Q : ℝ) ≤ j := by exact_mod_cast hj
    have e : (0 : ℝ) ≤ if ax = true then (1 : ℝ) else 0 := by split_ifs <;> norm_num
    unfold lamv
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact mul_le_mul c (by linarith) (by positivity) (by positivity)
  have lamQ := pos axis _ kr
  have muQ := pos false _ kz
  set g0 : ℕ → ℕ → ℝ := fun j l => ‖coefM B s0 j l‖ ^ 2 with hg0
  set g2 : ℕ → ℕ → ℝ := fun j l => ‖coefM B s2 j l‖ ^ 2 with hg2
  -- the rows `j >= Q`
  have R : ∑ l ∈ Finset.range N, ∑ j ∈ Finset.Ico Q N, ‖coefM B u j l‖ ^ 2 ≤
      (lamv axis (kof r1 r2) Q)⁻¹ * ∑ i ∈ Finset.Ico (Q - 1) (N + 1), ∑ l ∈ Finset.range N, g0 i l := by
    rw [Finset.sum_comm (s := Finset.Ico (Q - 1) (N + 1)), Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    have bd := bessel_deriv B.hb B.on_axis B.lw_nonneg Q N hQ (fun j => coefM B u j l) (fun i => coefM B s0 i l)
      fun j hj => B.coef_r h N j l (Finset.mem_Ico.1 hj).2
    rw [le_inv_mul_iff₀ lamQ, Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun j hj => ?_) bd
    exact mul_le_mul_of_nonneg_right (mono axis _ j (Finset.mem_Ico.1 hj).1) (sq_nonneg _)
  -- the rows `j < Q`, `l >= Q`
  have Z : ∑ j ∈ Finset.range Q, ∑ l ∈ Finset.Ico Q N, ‖coefM B u j l‖ ^ 2 ≤
      (lamv false (kof z1 z2) Q)⁻¹ * ∑ j ∈ Finset.range Q, ∑ m ∈ Finset.Ico (Q - 1) (N + 1), g2 j m := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hc1 : OrthoBasis z1 z2 (lw false) B.c := B.hc
    have bd := bessel_deriv hc1 (fun e => by simp at e) (fun _ _ => by simp [lw]) Q N hQ
      (fun l => coefM B u j l) (fun m => coefM B s2 j m) fun l hl => B.coef_z h N j l (Finset.mem_Ico.1 hl).2
    rw [le_inv_mul_iff₀ muQ, Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun l hl => ?_) bd
    exact mul_le_mul_of_nonneg_right (mono false _ l (Finset.mem_Ico.1 hl).1) (sq_nonneg _)
  have T0 : ∑ i ∈ Finset.Ico (Q - 1) (N + 1), ∑ l ∈ Finset.range N, g0 i l ≤
      (∑ i ∈ Finset.Ico (Q - 1) (Q + 1), ∑ l ∈ Finset.range (Q + 1), g0 i l) + tailSum (N + 1) Q g0 := by
    rw [← Finset.sum_product' (Finset.Ico (Q - 1) (N + 1)),
      ← Finset.sum_product' (Finset.Ico (Q - 1) (Q + 1))]
    refine sum_top Q (N + 1) g0 (fun _ _ => sq_nonneg _) _ _ _ (fun p hp => ?_) ?_
    · simp only [Finset.mem_product, Finset.mem_Ico, Finset.mem_range, Finset.mem_union, Finset.mem_filter] at hp ⊢
      omega
    · rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [Finset.mem_product, Finset.mem_Ico, Finset.mem_range, Finset.mem_filter] at h1 h2
      omega
  have T2 : ∑ j ∈ Finset.range Q, ∑ m ∈ Finset.Ico (Q - 1) (N + 1), g2 j m ≤
      (∑ j ∈ Finset.range Q, ∑ m ∈ Finset.Ico (Q - 1) (Q + 1), g2 j m) + tailSum (N + 1) Q g2 := by
    rw [← Finset.sum_product' (Finset.range Q), ← Finset.sum_product' (Finset.range Q)]
    refine sum_top Q (N + 1) g2 (fun _ _ => sq_nonneg _) _ _ _ (fun p hp => ?_) ?_
    · simp only [Finset.mem_product, Finset.mem_Ico, Finset.mem_range, Finset.mem_union, Finset.mem_filter] at hp ⊢
      omega
    · rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [Finset.mem_product, Finset.mem_Ico, Finset.mem_range, Finset.mem_filter] at h1 h2
      omega
  rw [sum_high Q N (fun j l => ‖coefM B u j l‖ ^ 2) (by omega)]
  refine add_le_add (R.trans ?_) (Z.trans ?_)
  · exact mul_le_mul_of_nonneg_left T0 (inv_nonneg.2 lamQ.le)
  · exact mul_le_mul_of_nonneg_left T2 (inv_nonneg.2 muQ.le)

end Bases

/-- The top coefficients are those of the fields. -/
lemma topR_sum {r1 r2 z1 z2 : ℝ} {axis : Bool} (B : Bases r1 r2 z1 z2 axis) {Q w : ℕ} (hQ : 1 ≤ Q)
    (S : Fin 3 → Fin 3 → Matrix (Fin ((Q + 1) * (Q + 1))) (Fin w) ℂ) (v : Fin w → ℂ)
    (F : Fin 3 → Fin 3 → ℝ × ℝ → ℂ) (coef : ∀ a b, S a b *ᵥ v = coefV B (F a b) (Q + 1)) (a : Fin 3) :
    ∑ r, ‖(topR hQ S a *ᵥ v) r‖ ^ 2 =
      ∑ i ∈ Finset.Ico (Q - 1) (Q + 1), ∑ l ∈ Finset.range (Q + 1), ‖coefM B (F a 0) i l‖ ^ 2 := by
  have entry : ∀ (i : Fin 2) (l : Fin (Q + 1)), (topR hQ S a *ᵥ v) (finProdFinEquiv (i, l)) =
      coefM B (F a 0) (Q - 1 + i.val) l.val := by
    intro i l
    have hi := i.isLt
    have e : (topR hQ S a *ᵥ v) (finProdFinEquiv (i, l)) =
        (S a 0 *ᵥ v) (finProdFinEquiv ((⟨Q - 1 + i.val, by omega⟩ : Fin (Q + 1)), l)) := by
      unfold Matrix.mulVec dotProduct
      simp only [topR, Matrix.of_apply, Equiv.symm_apply_apply]
    rw [e, coef, coefV_apply]
  rw [sum_fpe, Finset.sum_Ico_eq_sum_range]
  have two : Q + 1 - (Q - 1) = 2 := by omega
  rw [two, ← Fin.sum_univ_eq_sum_range (fun i => ∑ l ∈ Finset.range (Q + 1), ‖coefM B (F a 0) (Q - 1 + i) l‖ ^ 2)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun l _ => by rw [entry]

lemma topZ_sum {r1 r2 z1 z2 : ℝ} {axis : Bool} (B : Bases r1 r2 z1 z2 axis) {Q w : ℕ} (hQ : 1 ≤ Q)
    (S : Fin 3 → Fin 3 → Matrix (Fin ((Q + 1) * (Q + 1))) (Fin w) ℂ) (v : Fin w → ℂ)
    (F : Fin 3 → Fin 3 → ℝ × ℝ → ℂ) (coef : ∀ a b, S a b *ᵥ v = coefV B (F a b) (Q + 1)) (a : Fin 3) :
    ∑ r, ‖(topZ hQ S a *ᵥ v) r‖ ^ 2 =
      ∑ j ∈ Finset.range Q, ∑ m ∈ Finset.Ico (Q - 1) (Q + 1), ‖coefM B (F a 2) j m‖ ^ 2 := by
  have entry : ∀ (j : Fin Q) (m : Fin 2), (topZ hQ S a *ᵥ v) (finProdFinEquiv (j, m)) =
      coefM B (F a 2) j.val (Q - 1 + m.val) := by
    intro j m
    have hm := m.isLt
    have e : (topZ hQ S a *ᵥ v) (finProdFinEquiv (j, m)) =
        (S a 2 *ᵥ v) (finProdFinEquiv (j.castSucc, (⟨Q - 1 + m.val, by omega⟩ : Fin (Q + 1)))) := by
      unfold Matrix.mulVec dotProduct
      simp only [topZ, Matrix.of_apply, Equiv.symm_apply_apply]
    rw [e, coef, coefV_apply]
    try rfl
  rw [sum_fpe, ← Fin.sum_univ_eq_sum_range
    (fun j => ∑ m ∈ Finset.Ico (Q - 1) (Q + 1), ‖coefM B (F a 2) j m‖ ^ 2)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_Ico_eq_sum_range]
  have two : Q + 1 - (Q - 1) = 2 := by omega
  rw [two, ← Fin.sum_univ_eq_sum_range (fun m => ‖coefM B (F a 2) j (Q - 1 + m)‖ ^ 2)]
  exact Finset.sum_congr rfl fun m _ => by rw [entry]

end cells.cell_geometry
end

#print axioms cells.cell_geometry.Bases.velocity
