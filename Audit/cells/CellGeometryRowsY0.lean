import Audit.cells.CellGeometryRowsInt
import Audit.cells.CellGeometryGreen


/-!
`CellGeometry._own_rows` (`cell_geometry.md`, lines 746-798), for conclusion 5: the fields that the blocks of rows of
`y0` stand for (`∂_r φ + r φ/2`, `N_k φ` also on an axis cell, `∂_z φ + z φ/2`), and the traces of the test fields on
the sides.
-/

open NSOrbit NSOrbit.KitFloat Common arith.backends arith.kernels.balls
open Polynomial (C derivative)
open MeasureTheory
open scoped Matrix Polynomial ComplexConjugate ComplexOrder Kronecker

namespace cells.cell_geometry

section Y0

variable {r1 r2 z1 z2 : ℝ} {axis : Bool} (B : Bases r1 r2 z1 z2 axis) {Q q m w : ℕ}

/-- The field with the coefficients `E` in the basis, with the weight of the basis. -/
noncomputable def synF (E : Fin (Q + 1) → Fin (Q + 1) → ℂ) : ℝ × ℝ → ℂ :=
  fun p => ∑ J : Fin (Q + 1), ∑ L : Fin (Q + 1),
    E J L * ((((lw axis * B.b J).eval p.1 * (B.c L).eval p.2 : ℝ)) : ℂ)

lemma synF_cont (E : Fin (Q + 1) → Fin (Q + 1) → ℂ) : Continuous (synF B E) := by
  unfold synF
  exact continuous_finsetSum _ fun J _ => continuous_finsetSum _ fun L _ =>
    continuous_const.mul (cont_poly2 _ _)

/-- A sum of conjugated coefficients against the coefficients of `U` is an integral. -/
lemma pair_syn (E : Fin (Q + 1) → Fin (Q + 1) → ℂ) {U : ℝ × ℝ → ℂ} (hU : MemLp U 2 (mu2 r1 r2 z1 z2)) :
    ∑ J : Fin (Q + 1), ∑ L : Fin (Q + 1), conj (E J L) * coefM B U J L =
      ∫ p, conj (synF B E p) * U p ∂mu2 r1 r2 z1 z2 := by
  have int : ∀ J L : Fin (Q + 1), Integrable (fun p => conj (E J L) *
      ((((lw axis * B.b J).eval p.1 * (B.c L).eval p.2 : ℝ) : ℂ) * U p)) (mu2 r1 r2 z1 z2) :=
    fun J L => (mom_int _ _ hU).const_mul _
  have e : ∀ p, conj (synF B E p) * U p = ∑ J : Fin (Q + 1), ∑ L : Fin (Q + 1), conj (E J L) *
      ((((lw axis * B.b J).eval p.1 * (B.c L).eval p.2 : ℝ) : ℂ) * U p) := by
    intro p
    simp only [synF, map_sum, map_mul, Complex.conj_ofReal, Finset.sum_mul]
    exact Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun L _ => by ring
  rw [integral_congr_ae (ae_of_all _ e),
    integral_finsetSum _ fun J _ => integrable_finsetSum _ fun L _ => int J L]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [integral_finsetSum _ fun L _ => int J L]
  exact Finset.sum_congr rfl fun L _ => by rw [integral_const_mul]; rfl

/-- A block `Y` of rows applied to the coefficients of `U`. -/
lemma block_pair (Y : Matrix (Fin ((Q + 1) * (Q + 1))) (Fin m) ℂ)
    (S : Matrix (Fin ((Q + 1) * (Q + 1))) (Fin w) ℂ) (x : Fin w → ℂ) {U : ℝ × ℝ → ℂ}
    (hU : MemLp U 2 (mu2 r1 r2 z1 z2)) (coef : S *ᵥ x = coefV B U (Q + 1)) (i : Fin m) :
    ((Yᴴ * S) *ᵥ x) i =
      ∫ p, conj (synF B (fun J L => Y (finProdFinEquiv (J, L)) i) p) * U p ∂mu2 r1 r2 z1 z2 := by
  rw [← Matrix.mulVec_mulVec, coef, ← pair_syn B _ hU]
  change ∑ r, Yᴴ i r * coefV B U (Q + 1) r = _
  rw [sum_fpe]
  refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun L _ => ?_
  rw [Matrix.conjTranspose_apply, coefV_apply, starRingEnd_apply]

/-- `Σ_J ∫ r b_J D · b_J`, times the weight of the basis, is `r D`. -/
lemma rep_X (sz : Sizes Q q) {D : ℝ[X]} (hD : D.natDegree ≤ q + 1) :
    lw axis * ∑ J : Fin (Q + 1), ip r1 r2 Polynomial.X (B.b J) D • B.b J = Polynomial.X * D := by
  have hb := B.hb
  have gap := sz.gap
  by_cases ax : axis = true
  · have lx : lw axis = Polynomial.X := by rw [ax]; rfl
    have h := rep hb D (n := Q + 1) (by omega) (fun J => ip r1 r2 Polynomial.X (B.b J) D)
      (fun J => by rw [lx])
    rw [← h, lx]
  · have l1 : lw axis = 1 := by
      rw [Bool.not_eq_true] at ax
      rw [ax]
      rfl
    have deg : (Polynomial.X * D).natDegree < Q + 1 :=
      (mul_natDeg X_natDeg hD).trans_lt (by omega)
    have h := rep hb (Polynomial.X * D) (n := Q + 1) deg (fun J => ip r1 r2 Polynomial.X (B.b J) D)
      (fun J => by rw [l1, ip_weight, one_mul])
    rw [← h, l1, one_mul]

lemma rep_one {a b : ℝ} {p : ℕ → ℝ[X]} (h : OrthoBasis a b 1 p) {n : ℕ} {D : ℝ[X]} (hD : D.natDegree < n) :
    ∑ J : Fin n, ip a b 1 (p J) D • p J = D :=
  (rep h D hD _ fun _ => rfl).symm

lemma rep_X_eval (sz : Sizes Q q) {D : ℝ[X]} (hD : D.natDegree ≤ q + 1) (x : ℝ) :
    ∑ J : Fin (Q + 1), (ip r1 r2 Polynomial.X (B.b J) D : ℂ) * (((lw axis * B.b J).eval x : ℝ) : ℂ) =
      (((Polynomial.X * D).eval x : ℝ) : ℂ) := by
  rw [← rep_X B sz hD, Finset.mul_sum, Polynomial.eval_finsetSum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [mul_smul_comm, Polynomial.eval_smul, smul_eq_mul, Complex.ofReal_mul]

lemma rep_one_eval {a b : ℝ} {p : ℕ → ℝ[X]} (h : OrthoBasis a b 1 p) {n : ℕ} {D : ℝ[X]} (hD : D.natDegree < n)
    (x : ℝ) : ∑ J : Fin n, (ip a b 1 (p J) D : ℂ) * (((p J).eval x : ℝ) : ℂ) = ((D.eval x : ℝ) : ℂ) := by
  conv_rhs => rw [← rep_one h hD]
  rw [Polynomial.eval_finsetSum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Polynomial.eval_smul, smul_eq_mul, Complex.ofReal_mul]

/-! ### The test field and its derivatives -/

/-- A field of degree `<= q` in each variable, from polynomials `P` in `r` and `R` in `z`. -/
noncomputable def tpF (F : Matrix (Fin ((q + 1) * (q + 1))) (Fin m) ℂ) (i : Fin m) (P R : ℕ → ℝ[X]) :
    ℝ × ℝ → ℂ :=
  fun p => ∑ j : Fin (q + 1), ∑ l : Fin (q + 1),
    F (finProdFinEquiv (j, l)) i * ((((P j).eval p.1 * (R l).eval p.2 : ℝ)) : ℂ)

lemma phiF_tp (F : Matrix (Fin ((q + 1) * (q + 1))) (Fin m) ℂ) (i : Fin m) : phiF B F i = tpF F i B.b B.c :=
  rfl

lemma tpF_cont (F : Matrix (Fin ((q + 1) * (q + 1))) (Fin m) ℂ) (i : Fin m) (P R : ℕ → ℝ[X]) :
    Continuous (tpF F i P R) := by
  unfold tpF
  exact continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun l _ =>
    continuous_const.mul (cont_poly2 _ _)

lemma tpF_smooth (F : Matrix (Fin ((q + 1) * (q + 1))) (Fin m) ℂ) (i : Fin m) :
    RectGreen.Smooth (phiF B F i) (tpF F i (fun j => derivative (B.b j)) B.c)
      (tpF F i B.b (fun l => derivative (B.c l))) := by
  refine ⟨phiF_cont B F i, tpF_cont _ _ _ _, tpF_cont _ _ _ _, fun x y => ?_, fun x y => ?_⟩
  · simp only [phiF, tpF]
    refine HasDerivAt.fun_sum fun j _ => HasDerivAt.fun_sum fun l _ => ?_
    exact (((B.b j).hasDerivAt x).mul_const ((B.c l).eval y)).ofReal_comp.const_mul _
  · simp only [phiF, tpF]
    refine HasDerivAt.fun_sum fun j _ => HasDerivAt.fun_sum fun l _ => ?_
    exact (((B.c l).hasDerivAt y).const_mul ((B.b j).eval x)).ofReal_comp.const_mul _

/-! ### The blocks of rows -/

lemma sum_extend (sz : Sizes Q q) (g : ℕ → ℂ) (zero : ∀ j, q + 1 ≤ j → g j = 0) :
    ∑ j : Fin (Q + 1), g j = ∑ j : Fin (q + 1), g j := by
  have := sz.gap
  exact sum_fin_le (by omega) g zero

lemma sum4 {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] (f : α → β → γ → δ → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  have h := Finset.sum_comm (s := (Finset.univ : Finset (α × β))) (t := (Finset.univ : Finset (γ × δ)))
    (f := fun x y => f x.1 x.2 y.1 y.2)
  simpa only [Fintype.sum_prod_type] using h

/-- Coefficients that separate in the two variables give a field that separates. -/
lemma syn_sep (F : Matrix (Fin ((q + 1) * (q + 1))) (Fin m) ℂ) (i : Fin m)
    (E : Fin (Q + 1) → Fin (Q + 1) → ℂ) (α β : Fin (Q + 1) → Fin (q + 1) → ℂ) (P R : ℕ → ℝ[X])
    (hE : ∀ J L, E J L = ∑ j : Fin (q + 1), ∑ l : Fin (q + 1), F (finProdFinEquiv (j, l)) i * (α J j * β L l))
    (p : ℝ × ℝ)
    (hP : ∀ j : Fin (q + 1), ∑ J : Fin (Q + 1), α J j * (((lw axis * B.b J).eval p.1 : ℝ) : ℂ) =
      (((P j).eval p.1 : ℝ) : ℂ))
    (hR : ∀ l : Fin (q + 1), ∑ L : Fin (Q + 1), β L l * (((B.c L).eval p.2 : ℝ) : ℂ) =
      (((R l).eval p.2 : ℝ) : ℂ)) :
    synF B E p = tpF F i P R p := by
  have e : ∀ J L : Fin (Q + 1), E J L * ((((lw axis * B.b J).eval p.1 * (B.c L).eval p.2 : ℝ)) : ℂ) =
      ∑ j : Fin (q + 1), ∑ l : Fin (q + 1), F (finProdFinEquiv (j, l)) i *
        ((α J j * (((lw axis * B.b J).eval p.1 : ℝ) : ℂ)) * (β L l * (((B.c L).eval p.2 : ℝ) : ℂ))) := by
    intro J L
    rw [hE, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Complex.ofReal_mul]
    ring
  unfold synF tpF
  simp only [e]
  rw [sum4]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [← Finset.mul_sum]
  rw [← Finset.sum_mul, hP, hR, Complex.ofReal_mul]

lemma delta_sum (sz : Sizes Q q) (j : Fin (q + 1)) (g : ℕ → ℂ) :
    ∑ J : Fin (Q + 1), (if J.val = j.val then 1 else 0) * g J = g j := by
  have := sz.gap
  have hj := j.isLt
  rw [Finset.sum_eq_single (⟨j.val, by omega⟩ : Fin (Q + 1))]
  · simp
  · intro J _ h
    rw [if_neg (fun e => h (Fin.ext e)), zero_mul]
  · simp

lemma phiN_delta (F : Matrix (Fin ((q + 1) * (q + 1))) (Fin m) ℂ) (J L : ℕ) (i : Fin m) :
    phiN F J L i = ∑ j : Fin (q + 1), ∑ l : Fin (q + 1), F (finProdFinEquiv (j, l)) i *
      ((if J = j.val then 1 else 0) * (if L = l.val then 1 else 0)) := by
  by_cases h : J < q + 1 ∧ L < q + 1
  · rw [Finset.sum_eq_single (⟨J, h.1⟩ : Fin (q + 1)), Finset.sum_eq_single (⟨L, h.2⟩ : Fin (q + 1))]
    · simp [phiN, h]
    · intro l _ ne
      rw [if_neg (show L ≠ l.val from fun e => ne (Fin.ext e.symm)), mul_zero, mul_zero]
    · simp
    · intro j _ ne
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [if_neg (show J ≠ j.val from fun e => ne (Fin.ext e.symm)), zero_mul, mul_zero]
    · simp
  · unfold phiN
    rw [dif_neg h]
    symm
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun l _ => ?_
    have hj := j.isLt
    have hl := l.isLt
    by_cases e : J = j.val
    · rw [if_neg (show L ≠ l.val by omega), mul_zero, mul_zero]
    · rw [if_neg e, zero_mul, mul_zero]

/-- The field of `φ` itself, with the weight of the basis. -/
lemma syn_phi (sz : Sizes Q q) (F : Fin 3 → Matrix (Fin ((q + 1) * (q + 1))) (Fin m) ℂ) (a : Fin 3) (i : Fin m)
    (p : ℝ × ℝ) : synF B (fun J L => phiE (Q := Q) F a (finProdFinEquiv (J, L)) i) p =
      (((lw axis).eval p.1 : ℝ) : ℂ) * phiF B (F a) i p := by
  rw [syn_sep B (F a) i _ (fun J j => if J.val = j.val then 1 else 0) (fun L l => if L.val = l.val then 1 else 0)
    (fun j => lw axis * B.b j) B.c (fun J L => by rw [phiE_apply, phiN_delta]) p
    (fun j => delta_sum sz j fun J => (((lw axis * B.b J).eval p.1 : ℝ) : ℂ))
    (fun l => delta_sum sz l fun L => (((B.c L).eval p.2 : ℝ) : ℂ))]
  simp only [phiF, tpF, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  rw [Polynomial.eval_mul]
  push_cast
  ring

/-- The block of `∂_r φ + (r/2) φ`. -/
lemma syn_dr (sz : Sizes Q q) (d : RowData Q q)
    (hd : ∀ (J j : Fin (Q + 1)), d.dr J j = ip r1 r2 Polynomial.X (B.b J)
      (derivative (B.b j) + (1 / 2 : ℝ) • (Polynomial.X * B.b j)))
    (F : Fin 3 → Matrix (Fin ((q + 1) * (q + 1))) (Fin m) ℂ) (a : Fin 3) (i : Fin m) (p : ℝ × ℝ) :
    synF B (fun J L => actR d.dr (phiE (Q := Q) F a) (finProdFinEquiv (J, L)) i) p =
      (p.1 : ℂ) * (tpF (F a) i (fun j => derivative (B.b j)) B.c p + (p.1 : ℂ) / 2 * phiF B (F a) i p) := by
  set D : ℕ → ℝ[X] := fun j => derivative (B.b j) + (1 / 2 : ℝ) • (Polynomial.X * B.b j) with hD
  have gap := sz.gap
  have deg : ∀ j : Fin (q + 1), (D j).natDegree ≤ q + 1 := by
    intro j
    have hj := j.isLt
    have n := B.hb.natDeg j
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · have h := Polynomial.natDegree_derivative_le (B.b j)
      omega
    · have h := Polynomial.natDegree_smul_le (1 / 2 : ℝ) (Polynomial.X * B.b j)
      have h' : (Polynomial.X * B.b j).natDegree ≤ 1 + (j : ℕ) := mul_natDeg X_natDeg n.le
      omega
  have E : ∀ J L : Fin (Q + 1), actR d.dr (phiE (Q := Q) F a) (finProdFinEquiv (J, L)) i =
      ∑ j : Fin (q + 1), ∑ l : Fin (q + 1), F a (finProdFinEquiv (j, l)) i *
        ((ip r1 r2 Polynomial.X (B.b J) (D j) : ℂ) * (if L.val = l.val then 1 else 0)) := by
    intro J L
    unfold actR
    simp only [Equiv.symm_apply_apply, phiE_apply, hd]
    rw [sum_extend sz (fun j => (ip r1 r2 Polynomial.X (B.b J) (D j) : ℂ) * phiN (F a) j L i)
      fun j hj => by rw [phiN_high_left _ hj, mul_zero]]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h : phiN (F a) j L i = ∑ l : Fin (q + 1), F a (finProdFinEquiv (j, l)) i *
        (if L.val = l.val then 1 else 0) := by
      rw [phiN_delta, Finset.sum_eq_single j]
      · simp
      · intro j' _ ne
        refine Finset.sum_eq_zero fun l _ => ?_
        rw [if_neg (show j.val ≠ j'.val from fun e => ne (Fin.ext e.symm)), zero_mul, mul_zero]
      · simp
    rw [h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [syn_sep B (F a) i _ (fun J j => (ip r1 r2 Polynomial.X (B.b J) (D j) : ℂ))
    (fun L l => if L.val = l.val then 1 else 0) (fun j => Polynomial.X * D j) B.c E p
    (fun j => rep_X_eval B sz (deg j) p.1)
    (fun l => delta_sum sz l fun L => (((B.c L).eval p.2 : ℝ) : ℂ))]
  simp only [phiF, tpF, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [hD, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_smul, Polynomial.eval_X, smul_eq_mul]
  push_cast
  ring

/-- The block of `∂_z φ + ((z - z1)/2) φ`. -/
lemma syn_dz (sz : Sizes Q q) (d : RowData Q q) (hrho : d.rho = rhoM B Q)
    (hd : ∀ (L l : Fin (Q + 1)), d.dz L l = ip z1 z2 1 (B.c L)
      (derivative (B.c l) + (1 / 2 : ℝ) • ((Polynomial.X - C z1) * B.c l)))
    (F : Fin 3 → Matrix (Fin ((q + 1) * (q + 1))) (Fin m) ℂ) (a : Fin 3) (i : Fin m) (p : ℝ × ℝ) :
    synF B (fun J L => actZ d.dz (rphiE (Q := Q) d F a) (finProdFinEquiv (J, L)) i) p =
      (p.1 : ℂ) * (tpF (F a) i B.b (fun l => derivative (B.c l)) p +
        ((p.2 - z1 : ℝ) : ℂ) / 2 * phiF B (F a) i p) := by
  set D : ℕ → ℝ[X] := fun l => derivative (B.c l) + (1 / 2 : ℝ) • ((Polynomial.X - C z1) * B.c l) with hD
  have gap := sz.gap
  have deg : ∀ l : Fin (q + 1), (D l).natDegree < Q + 1 := by
    intro l
    have hl := l.isLt
    have n := B.hc.natDeg l
    have le : (D l).natDegree ≤ q + 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · have h := Polynomial.natDegree_derivative_le (B.c l)
        omega
      · have h := Polynomial.natDegree_smul_le (1 / 2 : ℝ) ((Polynomial.X - C z1) * B.c l)
        have h' : ((Polynomial.X - C z1) * B.c l).natDegree ≤ 1 + (l : ℕ) :=
          mul_natDeg (Polynomial.natDegree_X_sub_C_le z1) n.le
        omega
    omega
  have dX : ∀ j : Fin (q + 1), (B.b j).natDegree ≤ q + 1 := by
    intro j
    have hj := j.isLt
    rw [B.hb.natDeg]
    omega
  have E : ∀ J L : Fin (Q + 1), actZ d.dz (rphiE (Q := Q) d F a) (finProdFinEquiv (J, L)) i =
      ∑ j : Fin (q + 1), ∑ l : Fin (q + 1), F a (finProdFinEquiv (j, l)) i *
        ((ip r1 r2 Polynomial.X (B.b J) (B.b j) : ℂ) * (ip z1 z2 1 (B.c L) (D l) : ℂ)) := by
    intro J L
    unfold actZ
    simp only [Equiv.symm_apply_apply, rphiE_apply B d hrho sz, hd]
    rw [sum_extend sz (fun l => (ip z1 z2 1 (B.c L) (D l) : ℂ) *
        ∑ j : Fin (q + 1), (ip r1 r2 Polynomial.X (B.b J) (B.b j) : ℂ) * phiN (F a) j l i)
      fun l hl => by
        rw [Finset.sum_eq_zero fun j _ => by rw [phiN_high_right _ _ hl, mul_zero], mul_zero]]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [phiN_fin]
    ring
  rw [syn_sep B (F a) i _ (fun J j => (ip r1 r2 Polynomial.X (B.b J) (B.b j) : ℂ))
    (fun L l => (ip z1 z2 1 (B.c L) (D l) : ℂ)) (fun j => Polynomial.X * B.b j) D E p
    (fun j => rep_X_eval B sz (dX j) p.1)
    (fun l => rep_one_eval B.hc (deg l) p.2)]
  simp only [phiF, tpF, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [hD, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_smul,
    Polynomial.eval_X, Polynomial.eval_C, smul_eq_mul]
  push_cast
  ring

/-! ### The least squares matrix on an axis cell -/

/-- The quotient by `r` that `R_proj` returns. -/
lemma syn_axis (ax : axis = true) (sz : Sizes Q q) (F : Fin 3 → Matrix (Fin ((q + 1) * (q + 1))) (Fin m) ℂ)
    (a : Fin 3) (i : Fin m) (g : ℕ → ℕ → ℂ)
    (hg : ∀ p : ℝ × ℝ, phiF B (F a) i p = (p.1 : ℂ) * ∑ j ∈ Finset.range Q, ∑ l ∈ Finset.range (q + 1),
      g j l * (((B.b j).eval p.1 * (B.c l).eval p.2 : ℝ) : ℂ)) (p : ℝ × ℝ) :
    synF B (fun J L => actR (rowData B Q q).Rproj (phiE (Q := Q) F a) (finProdFinEquiv (J, L)) i) p =
      phiF B (F a) i p := by
  have gap := sz.gap
  have lx : lw axis = Polynomial.X := by rw [ax]; rfl
  set R0 : Matrix (Fin (Q + 1)) (Fin Q) ℝ := Matrix.of fun i j => ip r1 r2 (lw axis) (B.b i) (Polynomial.X * B.b j)
    with hR0
  set I0 : Matrix (Fin (Q + 1)) (Fin Q) ℝ := Matrix.of fun i j => if i.val = j.val then 1 else 0 with hI0
  have hP : (rowData B Q q).Rproj = I0 * (R0ᵀ * R0)⁻¹ * R0ᵀ := rfl
  -- the columns of `R0` are independent
  have inj : Function.Injective R0.mulVec := by
    intro u v huv
    have z : R0 *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    set V : ℝ[X] := ∑ j : Fin Q, (u - v) j • B.b j with hV
    have degV : V.natDegree < Q := by
      have h : V.natDegree ≤ Q - 1 := by
        rw [hV]
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
        refine (Polynomial.natDegree_smul_le _ _).trans ?_
        rw [B.hb.natDeg]
        have := j.isLt
        omega
      omega
    have XV : Polynomial.X * V = 0 := by
      have deg : (Polynomial.X * V).natDegree < Q + 1 :=
        (mul_natDeg X_natDeg le_rfl).trans_lt (by omega)
      have h := rep B.hb (Polynomial.X * V) deg 0 fun J => by
        have hz := congrFun z J
        simp only [Matrix.mulVec, dotProduct, hR0, Matrix.of_apply, Pi.zero_apply] at hz ⊢
        rw [ip_comm, hV, Finset.mul_sum]
        simp only [mul_smul_comm]
        rw [ip_sum_left]
        rw [← hz]
        exact Finset.sum_congr rfl fun j _ => by rw [ip_comm, mul_comm]
      simpa using h
    have V0 : V = 0 := (mul_eq_zero.1 XV).resolve_left Polynomial.X_ne_zero
    have c := B.hb.indep _ Fin.val_injective (u - v) V0
    funext j
    have := congrFun c j
    simpa [sub_eq_zero] using this
  have unit : IsUnit (R0ᵀ * R0) := by
    have h := Matrix.PosDef.conjTranspose_mul_self R0 inj
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
    exact h.isUnit
  have PR : (rowData B Q q).Rproj * R0 = I0 := by
    rw [hP, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 unit), Matrix.mul_one]
  -- the coefficients of `φ` are `R0` applied to those of the quotient
  have coefφ : ∀ (J : ℕ) (L : ℕ), L < q + 1 → phiN (F a) J L i =
      ∑ j : Fin Q, (ip r1 r2 (lw axis) (B.b J) (Polynomial.X * B.b j) : ℂ) * g j L := by
    intro J L hL
    rw [← coefM_phiF B (F a) i J L]
    have e : ∀ p : ℝ × ℝ, (((lw axis * B.b J).eval p.1 * (B.c L).eval p.2 : ℝ) : ℂ) * phiF B (F a) i p =
        ∑ j ∈ Finset.range Q, ∑ l ∈ Finset.range (q + 1), g j l *
          ((((lw axis * B.b J).eval p.1 * (B.c L).eval p.2 : ℝ) : ℂ) *
            ((((Polynomial.X * B.b j).eval p.1 * (B.c l).eval p.2 : ℝ)) : ℂ)) := by
      intro p
      rw [hg, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_X]
      push_cast
      ring
    have int : ∀ j l : ℕ, Integrable (fun p : ℝ × ℝ => g j l *
        ((((lw axis * B.b J).eval p.1 * (B.c L).eval p.2 : ℝ) : ℂ) *
          ((((Polynomial.X * B.b j).eval p.1 * (B.c l).eval p.2 : ℝ)) : ℂ))) (mu2 r1 r2 z1 z2) :=
      fun j l => (mom_int _ _ (memLp_rect (cont_poly2 _ _))).const_mul _
    have orth : ∀ j l : ℕ, mom r1 r2 z1 z2 (lw axis * B.b J) (B.c L)
        (fun p => ((((Polynomial.X * B.b j).eval p.1 * (B.c l).eval p.2 : ℝ)) : ℂ)) =
        (ip r1 r2 (lw axis) (B.b J) (Polynomial.X * B.b j) : ℂ) * (if L = l then 1 else 0) := by
      intro j l
      have c : pint z1 z2 (B.c L * B.c l) = if L = l then 1 else 0 := by
        have h : ip z1 z2 1 (B.c L) (B.c l) = if L = l then 1 else 0 := B.hc.orth L l
        unfold ip at h
        rwa [one_mul] at h
      rw [mom_prod B.hb.lt.le B.hc.lt.le, c, Complex.ofReal_mul]
      unfold ip
      split_ifs <;> simp
    have m : coefM B (phiF B (F a) i) J L = ∑ j ∈ Finset.range Q, ∑ l ∈ Finset.range (q + 1), g j l *
        mom r1 r2 z1 z2 (lw axis * B.b J) (B.c L)
          (fun p => ((((Polynomial.X * B.b j).eval p.1 * (B.c l).eval p.2 : ℝ)) : ℂ)) := by
      unfold coefM
      conv_lhs => unfold mom
      rw [integral_congr_ae (ae_of_all _ e),
        integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => int j l]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_finsetSum _ fun l _ => int j l]
      exact Finset.sum_congr rfl fun l _ => by rw [integral_const_mul]; rfl
    rw [m, Fin.sum_univ_eq_sum_range (fun j => (ip r1 r2 (lw axis) (B.b J) (Polynomial.X * B.b j) : ℂ) * g j L)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [orth]
    rw [Finset.sum_eq_single L]
    · rw [if_pos rfl]; ring
    · intro l _ ne
      rw [if_neg (Ne.symm ne), mul_zero, mul_zero]
    · intro h
      exact absurd (Finset.mem_range.2 hL) h
  have E : ∀ J L : Fin (Q + 1), actR (rowData B Q q).Rproj (phiE (Q := Q) F a) (finProdFinEquiv (J, L)) i =
      if h : J.val < Q then (if L.val < q + 1 then g J L else 0) else 0 := by
    intro J L
    unfold actR
    simp only [Equiv.symm_apply_apply, phiE_apply]
    by_cases hL : L.val < q + 1
    · simp only [coefφ _ _ hL]
      have h : ∀ j : Fin Q, ∑ J' : Fin (Q + 1), ((rowData B Q q).Rproj J J' : ℂ) *
          (ip r1 r2 (lw axis) (B.b J') (Polynomial.X * B.b j) : ℂ) = (I0 J j : ℂ) := by
        intro j
        have h := congrFun (congrFun PR J) j
        rw [Matrix.mul_apply] at h
        rw [← h, Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun J' _ => by rw [Complex.ofReal_mul]; rfl
      simp only [Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, h, hI0, Matrix.of_apply, if_pos hL]
      split_ifs with hJ
      · rw [Finset.sum_eq_single (⟨J.val, hJ⟩ : Fin Q)]
        · simp
        · intro j _ ne
          rw [if_neg (show J.val ≠ j.val from fun e => ne (Fin.ext e.symm))]
          simp
        · simp
      · refine Finset.sum_eq_zero fun j _ => ?_
        rw [if_neg (show J.val ≠ j.val by have := j.isLt; omega)]
        simp
    · rw [Finset.sum_eq_zero fun J' _ => by rw [phiN_high_right _ _ (by omega), mul_zero]]
      simp [hL]
  rw [hg]
  unfold synF
  simp only [E]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_last, lt_irrefl, dite_false, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_castSucc,
    Fin.is_lt, dite_true]
  rw [← Fin.sum_univ_eq_sum_range (fun j => ∑ l ∈ Finset.range (q + 1),
    g j l * (((B.b j).eval p.1 * (B.c l).eval p.2 : ℝ) : ℂ)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun l => g J l * (((B.b J).eval p.1 * (B.c l).eval p.2 : ℝ) : ℂ)),
    Finset.mul_sum]
  have h := sum_extend sz (fun L => (if L < q + 1 then g J L else 0) *
      ((((lw axis * B.b J).eval p.1 * (B.c L).eval p.2 : ℝ)) : ℂ))
    fun L hL => by rw [if_neg (by omega), zero_mul]
  rw [h]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [if_pos l.isLt, lx, Polynomial.eval_mul, Polynomial.eval_X]
  push_cast
  ring

/-! ### The traces on the sides -/

lemma ip_low {a b : ℝ} {p : ℕ → ℝ[X]} (h : OrthoBasis a b 1 p) {n : ℕ} {D : ℝ[X]} (hD : D.natDegree < n) :
    ip a b 1 (p n) D = 0 := by
  conv_lhs => rw [← rep_one h hD]
  rw [ip_comm, ip_sum_left]
  refine Finset.sum_eq_zero fun J _ => ?_
  rw [h.orth, if_neg (show J.val ≠ n by have := J.isLt; omega), mul_zero]

lemma traceE_r {f : Fin 4} (hf : f.val < 2) (d : RowData Q q) (X : Matrix (Fin ((q + 1) * (q + 1))) (Fin m) ℂ)
    (l : Fin (q + 1)) (i : Fin m) :
    traceE d f X l i = ∑ j : Fin (q + 1), (d.e f j 0 : ℂ) * X (finProdFinEquiv (j, l)) i := by
  have h : finProdFinEquiv.symm (Fin.cast (one_mul (q + 1)).symm l) = ((0 : Fin 1), l) := by
    rw [Equiv.symm_apply_eq]
    ext
    simp
  unfold traceE
  rw [if_pos hf]
  change actR (d.e f)ᵀ X (Fin.cast (one_mul (q + 1)).symm l) i = _
  unfold actR
  simp only [h, Matrix.transpose_apply]

lemma traceE_z {f : Fin 4} (hf : ¬ f.val < 2) (d : RowData Q q) (X : Matrix (Fin ((q + 1) * (q + 1))) (Fin m) ℂ)
    (J : Fin (q + 1)) (i : Fin m) :
    traceE d f X J i = ∑ j : Fin (q + 1), (d.C J j : ℂ) *
      ∑ l : Fin (q + 1), (d.e f l 0 : ℂ) * X (finProdFinEquiv (j, l)) i := by
  have h : ∀ j : Fin (q + 1), finProdFinEquiv.symm (Fin.cast (mul_one (q + 1)).symm j) = (j, (0 : Fin 1)) := by
    intro j
    rw [Equiv.symm_apply_eq]
    ext
    simp
  unfold traceE
  rw [if_neg hf, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  change actZ (d.e f)ᵀ X (Fin.cast (mul_one (q + 1)).symm j) i = _
  unfold actZ
  simp only [h, Matrix.transpose_apply]

/-- The trace on an `r`-side is `r φ`. -/
lemma side_r {f : Fin 4} (hf : f.val < 2) (d : RowData Q q) (r : ℝ)
    (he : ∀ j : Fin (q + 1), d.e f j 0 = r * (B.b j).eval r)
    (X : Matrix (Fin ((q + 1) * (q + 1))) (Fin m) ℂ) (i : Fin m) (y : ℝ) :
    ∑ l : Fin (q + 1), traceE d f X l i * (((B.c l).eval y : ℝ) : ℂ) = (r : ℂ) * phiF B X i (r, y) := by
  simp only [traceE_r hf, he, phiF, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  push_cast
  ring

/-- The trace on a `z`-side, written in the basis `W`, is `φ`. -/
lemma side_z {f : Fin 4} (hf : ¬ f.val < 2) (d : RowData Q q) (z : ℝ)
    (he : ∀ l : Fin (q + 1), d.e f l 0 = (B.c l).eval z)
    (hC : ∀ J j : Fin (q + 1), d.C J j = ip r1 r2 1 (B.W J) (B.b j))
    (X : Matrix (Fin ((q + 1) * (q + 1))) (Fin m) ℂ) (i : Fin m) (x : ℝ) :
    ∑ J : Fin (q + 1), traceE d f X J i * (((Polynomial.X * B.W J).eval x : ℝ) : ℂ) =
      (x : ℂ) * phiF B X i (x, z) := by
  have rep : ∀ j : Fin (q + 1), ∑ J : Fin (q + 1), (d.C J j : ℂ) * (((B.W J).eval x : ℝ) : ℂ) =
      (((B.b j).eval x : ℝ) : ℂ) := by
    intro j
    simp only [hC]
    refine rep_one_eval B.hW ?_ x
    rw [B.hb.natDeg]
    exact j.isLt
  have e : ∀ J : Fin (q + 1), traceE d f X J i * (((Polynomial.X * B.W J).eval x : ℝ) : ℂ) =
      ∑ j : Fin (q + 1), (x : ℂ) * ((d.C J j : ℂ) * (((B.W J).eval x : ℝ) : ℂ)) *
        ∑ l : Fin (q + 1), (((B.c l).eval z : ℝ) : ℂ) * X (finProdFinEquiv (j, l)) i := by
    intro J
    rw [traceE_z hf, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [he, Polynomial.eval_mul, Polynomial.eval_X, Complex.ofReal_mul]
    ring
  simp only [e, phiF]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum, rep j, mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Complex.ofReal_mul]
  ring

/-- A sum over moments `∫ k_l s` against coefficients `T` is the integral against `Σ T_l k_l`. -/
lemma moment_pair {n : ℕ} {μ : Measure ℝ} (T : Fin n → ℂ) (k : Fin n → ℝ → ℝ) (s G : ℝ → ℂ)
    (int : ∀ l, Integrable (fun y => ((k l y : ℝ) : ℂ) * s y) μ)
    (hG : ∀ y, ∑ l, T l * ((k l y : ℝ) : ℂ) = G y) :
    ∑ l, conj (T l) * ∫ y, ((k l y : ℝ) : ℂ) * s y ∂μ = ∫ y, conj (G y) * s y ∂μ := by
  have e : ∀ y, conj (G y) * s y = ∑ l, conj (T l) * (((k l y : ℝ) : ℂ) * s y) := by
    intro y
    rw [← hG, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, Complex.conj_ofReal]
    ring
  rw [integral_congr_ae (ae_of_all _ e), integral_finsetSum _ fun l _ => (int l).const_mul _]
  exact Finset.sum_congr rfl fun l _ => (integral_const_mul _ _).symm

end Y0

end cells.cell_geometry
