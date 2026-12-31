import Audit.cells.CellGeometryRows
import Audit.cells.CellGeometryFields

/-!
`CellGeometry._own_rows` (`cell_geometry.md`, lines 746-798): conclusions 2, 3 and 4 (`Gamma`, `yV`, `yZ`) with the
integrals, and the statement of conclusion 5 (`y0`), `CellGeometry._own_rows.Contract`. Its proof is
`CellGeometry._own_rows.pairing_y0` in `CellGeometryRowsY0Join.lean`.
-/

open NSOrbit NSOrbit.KitFloat Common arith.backends arith.kernels.balls
open Polynomial (C derivative)
open MeasureTheory
open scoped Matrix Polynomial ComplexConjugate ComplexOrder Kronecker

noncomputable section
namespace cells.cell_geometry

/-! ### `Gamma`, `yV`, `yZ` against the integrals -/

section Conclusions

variable {r1 r2 z1 z2 : ℝ} {axis : Bool} (B : Bases r1 r2 z1 z2 axis) {Q q m w : ℕ}

/-- The matrix of multiplication by `r`: `square(rho)` of line 758 (on an axis cell the unit matrix). -/
noncomputable def rhoM (Q : ℕ) : Matrix (Fin (Q + 1)) (Fin (Q + 1)) ℝ :=
  gramI r1 r2 Polynomial.X (fun i : Fin (Q + 1) => B.b i)

/-- The test field `φ_i`, component `a`, with the coefficients `F a`. -/
noncomputable def phiF (F : Matrix (Fin ((q + 1) * (q + 1))) (Fin m) ℂ) (i : Fin m) : ℝ × ℝ → ℂ :=
  fun p => ∑ j : Fin (q + 1), ∑ l : Fin (q + 1),
    F (finProdFinEquiv (j, l)) i * (((B.b j).eval p.1 * (B.c l).eval p.2 : ℝ) : ℂ)

/-- The coefficients of `φ_i` with natural numbers as indices, filled up with zeros. -/
def phiN (F : Matrix (Fin ((q + 1) * (q + 1))) (Fin m) ℂ) (j l : ℕ) (i : Fin m) : ℂ :=
  if h : j < q + 1 ∧ l < q + 1 then F (finProdFinEquiv (⟨j, h.1⟩, ⟨l, h.2⟩)) i else 0

lemma sum_fin_le {β : Type*} [AddCommMonoid β] {a b : ℕ} (h : a ≤ b) (g : ℕ → β) (zero : ∀ j, a ≤ j → g j = 0) :
    ∑ j : Fin b, g j = ∑ j : Fin a, g j := by
  rw [Fin.sum_univ_eq_sum_range g b, Fin.sum_univ_eq_sum_range g a]
  exact (Finset.sum_subset (Finset.range_mono h) fun j _ hj => zero j (by simpa using hj)).symm

lemma phiN_fin (F : Matrix (Fin ((q + 1) * (q + 1))) (Fin m) ℂ) (j l : Fin (q + 1)) (i : Fin m) :
    phiN F j l i = F (finProdFinEquiv (j, l)) i := by
  unfold phiN
  rw [dif_pos ⟨j.isLt, l.isLt⟩]

lemma phiN_high_left (F : Matrix (Fin ((q + 1) * (q + 1))) (Fin m) ℂ) {j : ℕ} (hj : q + 1 ≤ j) (l : ℕ)
    (i : Fin m) : phiN F j l i = 0 := by
  unfold phiN
  rw [dif_neg (fun h => by omega)]

lemma phiN_high_right (F : Matrix (Fin ((q + 1) * (q + 1))) (Fin m) ℂ) (j : ℕ) {l : ℕ} (hl : q + 1 ≤ l)
    (i : Fin m) : phiN F j l i = 0 := by
  unfold phiN
  rw [dif_neg (fun h => by omega)]

lemma phiE_apply (F : Fin 3 → Matrix (Fin ((q + 1) * (q + 1))) (Fin m) ℂ) (a : Fin 3) (J L : Fin (Q + 1))
    (i : Fin m) : phiE (Q := Q) F a (finProdFinEquiv (J, L)) i = phiN (F a) J L i := by
  unfold phiE resizeM phiN
  simp only [Equiv.symm_apply_apply]
  split_ifs <;> rfl

lemma rphiE_apply (d : RowData Q q) (hrho : d.rho = rhoM B Q) (sz : Sizes Q q)
    (F : Fin 3 → Matrix (Fin ((q + 1) * (q + 1))) (Fin m) ℂ) (a : Fin 3) (J L : Fin (Q + 1)) (i : Fin m) :
    rphiE d F a (finProdFinEquiv (J, L)) i =
      ∑ j' : Fin (q + 1), (ip r1 r2 Polynomial.X (B.b J) (B.b j') : ℂ) * phiN (F a) j' L i := by
  have h : rphiE d F a (finProdFinEquiv (J, L)) i =
      ∑ j' : Fin (Q + 1), (ip r1 r2 Polynomial.X (B.b J) (B.b j') : ℂ) * phiN (F a) j' L i := by
    unfold rphiE actR
    simp only [Equiv.symm_apply_apply, phiE_apply, hrho, rhoM, gramI, Matrix.of_apply]
  rw [h]
  have := sz.gap
  exact sum_fin_le (by omega) (fun j' => (ip r1 r2 Polynomial.X (B.b J) (B.b j') : ℂ) * phiN (F a) j' L i)
    fun j' hj => by rw [phiN_high_left _ hj, mul_zero]

/-- `X b_j'` in the basis of `R`, for `j' <= q`. -/
lemma mom_X {Q q : ℕ} (sz : Sizes Q q) {n : ℕ} (hn : q + 2 ≤ n) (j' : Fin (q + 1)) (l : ℕ) {U : ℝ × ℝ → ℂ}
    (hU : MemLp U 2 (mu2 r1 r2 z1 z2)) :
    mom r1 r2 z1 z2 (Polynomial.X * B.b j') (B.c l) U =
      ∑ J : Fin n, (ip r1 r2 Polynomial.X (B.b J) (B.b j') : ℂ) * coefM B U J l := by
  have key : ∃ V : ℝ[X], Polynomial.X * B.b j' = lw axis * V ∧
      V = ∑ J : Fin n, ip r1 r2 Polynomial.X (B.b J) (B.b j') • B.b J := by
    have hj := j'.isLt
    have hb := B.hb
    by_cases ax : axis = true
    · have lx : lw axis = Polynomial.X := by rw [ax]; rfl
      refine ⟨B.b j', by rw [lx], ?_⟩
      have deg : (B.b j').natDegree < n := by rw [hb.natDeg]; omega
      exact rep hb _ deg _ fun J => by rw [lx]
    · have l1 : lw axis = 1 := by
        rw [Bool.not_eq_true] at ax
        rw [ax]
        try rfl
      refine ⟨Polynomial.X * B.b j', by rw [l1, one_mul], ?_⟩
      have deg : (Polynomial.X * B.b j').natDegree < n :=
        (mul_natDeg X_natDeg (hb.natDeg j').le).trans_lt (by omega)
      exact rep hb _ deg _ fun J => by rw [l1, ip_weight, one_mul]
  obtain ⟨V, e, hV⟩ := key
  rw [e]
  exact mom_rep (lw axis) V (B.c l) _ _ hV hU

/-- **The pairing of a test field with any square-integrable `U`.** -/
lemma pairing (d : RowData Q q) (hrho : d.rho = rhoM B Q) (sz : Sizes Q q)
    (F : Fin 3 → Matrix (Fin ((q + 1) * (q + 1))) (Fin m) ℂ) (a : Fin 3) (i : Fin m) {n : ℕ} (hn : q + 2 ≤ n)
    (hnQ : n ≤ Q + 1) {U : ℝ × ℝ → ℂ} (hU : MemLp U 2 (mu2 r1 r2 z1 z2)) :
    ∑ J : Fin n, ∑ L : Fin n,
        conj (rphiE d F a (finProdFinEquiv (Fin.castLE hnQ J, Fin.castLE hnQ L)) i) * coefM B U J L =
      ∫ p, (p.1 : ℂ) * conj (phiF B (F a) i p) * U p ∂mu2 r1 r2 z1 z2 := by
  have rhs : ∫ p, (p.1 : ℂ) * conj (phiF B (F a) i p) * U p ∂mu2 r1 r2 z1 z2 =
      ∑ j : Fin (q + 1), ∑ l : Fin (q + 1),
        conj (F a (finProdFinEquiv (j, l)) i) * mom r1 r2 z1 z2 (Polynomial.X * B.b j) (B.c l) U := by
    have e : ∀ p : ℝ × ℝ, (p.1 : ℂ) * conj (phiF B (F a) i p) * U p =
        ∑ j : Fin (q + 1), ∑ l : Fin (q + 1), conj (F a (finProdFinEquiv (j, l)) i) *
          ((((Polynomial.X * B.b j).eval p.1 * (B.c l).eval p.2 : ℝ) : ℂ) * U p) := by
      intro p
      simp only [phiF, map_sum, map_mul, Complex.conj_ofReal, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_X]
      push_cast
      ring
    have int : ∀ (j l : Fin (q + 1)), Integrable (fun p => conj (F a (finProdFinEquiv (j, l)) i) *
        ((((Polynomial.X * B.b j).eval p.1 * (B.c l).eval p.2 : ℝ) : ℂ) * U p)) (mu2 r1 r2 z1 z2) :=
      fun j l => (mom_int _ _ hU).const_mul _
    rw [integral_congr_ae (ae_of_all _ e),
      integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => int j l]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun l _ => int j l]
    exact Finset.sum_congr rfl fun l _ => by rw [integral_const_mul]; try rfl
  have lhs : ∀ J : Fin n, ∑ L : Fin n,
      conj (rphiE d F a (finProdFinEquiv (Fin.castLE hnQ J, Fin.castLE hnQ L)) i) * coefM B U J L =
      ∑ l : Fin (q + 1), ∑ j' : Fin (q + 1), (ip r1 r2 Polynomial.X (B.b J) (B.b j') : ℂ) *
        conj (F a (finProdFinEquiv (j', l)) i) * coefM B U J l := by
    intro J
    have e : ∀ L : Fin n, conj (rphiE d F a (finProdFinEquiv (Fin.castLE hnQ J, Fin.castLE hnQ L)) i) *
        coefM B U J L = ∑ j' : Fin (q + 1), (ip r1 r2 Polynomial.X (B.b J) (B.b j') : ℂ) *
          conj (phiN (F a) j' L i) * coefM B U J L := by
      intro L
      rw [rphiE_apply B d hrho sz]
      simp only [Fin.val_castLE, map_sum, map_mul, Complex.conj_ofReal, Finset.sum_mul]
    simp only [e]
    rw [sum_fin_le (show q + 1 ≤ n by omega) (fun L => ∑ j' : Fin (q + 1),
        (ip r1 r2 Polynomial.X (B.b J) (B.b j') : ℂ) * conj (phiN (F a) j' L i) * coefM B U J L)
        fun L hL => Finset.sum_eq_zero fun j' _ => by
          rw [phiN_high_right _ _ hL, map_zero, mul_zero, zero_mul]]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j' _ => by rw [phiN_fin]
  rw [rhs]
  simp only [lhs]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [mom_X B sz hn j' l hU, Finset.mul_sum]
  exact Finset.sum_congr rfl fun J _ => by ring

lemma mom_prod (hr : r1 ≤ r2) (hz : z1 ≤ z2) (P R A C' : ℝ[X]) :
    mom r1 r2 z1 z2 P R (fun p => ((A.eval p.1 * C'.eval p.2 : ℝ) : ℂ)) =
      ((pint r1 r2 (P * A) * pint z1 z2 (R * C') : ℝ) : ℂ) := by
  have e : ∀ p : ℝ × ℝ, ((P.eval p.1 * R.eval p.2 : ℝ) : ℂ) * ((A.eval p.1 * C'.eval p.2 : ℝ) : ℂ) =
      (((P * A).eval p.1 * (R * C').eval p.2 : ℝ) : ℂ) := fun p => by
    simp only [Polynomial.eval_mul]
    push_cast
    ring
  unfold mom
  rw [integral_congr_ae (ae_of_all _ e), integral_complex_ofReal,
    integral_prod_mul (fun x => (P * A).eval x) (fun y => (R * C').eval y), int_mu1 hr, int_mu1 hz]
  try rfl

lemma phiF_cont (F : Matrix (Fin ((q + 1) * (q + 1))) (Fin m) ℂ) (i : Fin m) : Continuous (phiF B F i) := by
  unfold phiF
  exact continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun l _ =>
    continuous_const.mul (cont_poly2 _ _)

/-- The coefficients of `φ_i`. -/
lemma coefM_phiF (F : Matrix (Fin ((q + 1) * (q + 1))) (Fin m) ℂ) (i : Fin m) (j l : ℕ) :
    coefM B (phiF B F i) j l = phiN F j l i := by
  have int : ∀ (j' l' : Fin (q + 1)), Integrable (fun p : ℝ × ℝ => F (finProdFinEquiv (j', l')) i *
      ((((lw axis * B.b j).eval p.1 * (B.c l).eval p.2 : ℝ) : ℂ) *
        (((B.b j').eval p.1 * (B.c l').eval p.2 : ℝ) : ℂ))) (mu2 r1 r2 z1 z2) :=
    fun j' l' => (mom_int _ _ (memLp_rect (cont_poly2 _ _))).const_mul _
  have e : coefM B (phiF B F i) j l = ∑ j' : Fin (q + 1), ∑ l' : Fin (q + 1),
      F (finProdFinEquiv (j', l')) i * mom r1 r2 z1 z2 (lw axis * B.b j) (B.c l)
        (fun p => (((B.b j').eval p.1 * (B.c l').eval p.2 : ℝ) : ℂ)) := by
    have e : ∀ p : ℝ × ℝ, (((lw axis * B.b j).eval p.1 * (B.c l).eval p.2 : ℝ) : ℂ) * phiF B F i p =
        ∑ j' : Fin (q + 1), ∑ l' : Fin (q + 1), F (finProdFinEquiv (j', l')) i *
          ((((lw axis * B.b j).eval p.1 * (B.c l).eval p.2 : ℝ) : ℂ) *
            (((B.b j').eval p.1 * (B.c l').eval p.2 : ℝ) : ℂ)) := by
      intro p
      simp only [phiF, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun l' _ => by ring
    unfold coefM
    conv_lhs => unfold mom
    rw [integral_congr_ae (ae_of_all _ e),
      integral_finsetSum _ fun j' _ => integrable_finsetSum _ fun l' _ => int j' l']
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [integral_finsetSum _ fun l' _ => int j' l']
    exact Finset.sum_congr rfl fun l' _ => by rw [integral_const_mul]; try rfl
  have orth : ∀ (j' l' : Fin (q + 1)), mom r1 r2 z1 z2 (lw axis * B.b j) (B.c l)
      (fun p => (((B.b j').eval p.1 * (B.c l').eval p.2 : ℝ) : ℂ)) =
      (if j = j'.val then 1 else 0) * (if l = l'.val then 1 else 0) := by
    intro j' l'
    have a : pint r1 r2 (lw axis * B.b j * B.b j') = if j = j'.val then 1 else 0 := B.hb.orth j j'
    have c : pint z1 z2 (B.c l * B.c l') = if l = l'.val then 1 else 0 := by
      have h : ip z1 z2 1 (B.c l) (B.c l') = if l = l'.val then 1 else 0 := B.hc.orth l l'
      unfold ip at h
      rwa [one_mul] at h
    rw [mom_prod B.hb.lt.le B.hc.lt.le, a, c]
    split_ifs <;> simp
  rw [e]
  simp only [orth]
  by_cases h : j < q + 1 ∧ l < q + 1
  · rw [Finset.sum_eq_single (⟨j, h.1⟩ : Fin (q + 1)), Finset.sum_eq_single (⟨l, h.2⟩ : Fin (q + 1))]
    · simp [phiN, h]
    · intro l' _ ne
      rw [if_neg (show l ≠ l'.val from fun e => ne (Fin.ext e.symm)), mul_zero, mul_zero]
    · simp
    · intro j' _ ne
      refine Finset.sum_eq_zero fun l' _ => ?_
      rw [if_neg (show j ≠ j'.val from fun e => ne (Fin.ext e.symm)), zero_mul, mul_zero]
    · simp
  · have z : phiN F j l i = 0 := by
      unfold phiN
      rw [dif_neg h]
    rw [z]
    refine Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun l' _ => ?_
    have := j'.isLt
    have := l'.isLt
    by_cases e1 : j = j'.val
    · rw [if_neg (show l ≠ l'.val from fun e2 => h ⟨by omega, by omega⟩), mul_zero, mul_zero]
    · rw [if_neg e1, zero_mul, mul_zero]

/-- **Conclusions 2, 3 and 4 of `_own_rows`.** For the exact matrix of `r` and test coefficients `F` whose columns are
independent: `Gamma` is the matrix of `∫∫ r conj(φ_i)·φ_k`, Hermitian and positive definite; `yV·w` is `∫∫ r
conj(φ_i)·v` if `V·w` are the coefficients of `v` of degrees `< Q`; `yZ·w` is `½ ∫∫ r conj(φ_i)·∂_z v` if the rows
`s_a2` of `S·w` are the coefficients of `∂_z v_a` of degrees `<= Q`. -/
theorem CellGeometry._own_rows.rows (d : RowData Q q) (hrho : d.rho = rhoM B Q) (sz : Sizes Q q)
    (F : Fin 3 → Matrix (Fin ((q + 1) * (q + 1))) (Fin m) ℂ) (indep : ∀ y, (∀ a, F a *ᵥ y = 0) → y = 0) :
    (gammaE d F).PosDef ∧
    (∀ i k, gammaE d F i k =
      ∑ a, ∫ p, (p.1 : ℂ) * conj (phiF B (F a) i p) * phiF B (F a) k p ∂mu2 r1 r2 z1 z2) ∧
    (∀ (V : Fin 3 → Matrix (Fin (Q * Q)) (Fin w) ℂ) (x : Fin w → ℂ) (U : Fin 3 → ℝ × ℝ → ℂ),
      (∀ a, MemLp (U a) 2 (mu2 r1 r2 z1 z2)) → (∀ a, V a *ᵥ x = coefV B (U a) Q) →
      ∀ i, (yVE d F V *ᵥ x) i = ∑ a, ∫ p, (p.1 : ℂ) * conj (phiF B (F a) i p) * U a p ∂mu2 r1 r2 z1 z2) ∧
    (∀ (S : Fin 3 → Fin 3 → Matrix (Fin ((Q + 1) * (Q + 1))) (Fin w) ℂ) (x : Fin w → ℂ)
      (DZ : Fin 3 → ℝ × ℝ → ℂ), (∀ a, MemLp (DZ a) 2 (mu2 r1 r2 z1 z2)) →
      (∀ a, S a 2 *ᵥ x = coefV B (DZ a) (Q + 1)) →
      ∀ i, (yZE d F S *ᵥ x) i =
        1 / 2 * ∑ a, ∫ p, (p.1 : ℂ) * conj (phiF B (F a) i p) * DZ a p ∂mu2 r1 r2 z1 z2) := by
  have gap := sz.gap
  -- the matrix of `r` on all rows
  set K : Matrix (Fin ((Q + 1) * (Q + 1))) (Fin ((Q + 1) * (Q + 1))) ℂ :=
    cx (kronE d.rho (1 : Matrix (Fin (Q + 1)) (Fin (Q + 1)) ℝ)) with hK
  have rhoPD : d.rho.PosDef := by
    rw [hrho]
    refine gramI_posDef B.hb.lt _ _ (fun x hx => ?_) (fun x hx => ?_) fun c hc => ?_
    · rw [Polynomial.eval_X]; exact le_trans B.r1_nonneg hx.1
    · rw [Polynomial.eval_X]; exact lt_of_le_of_lt B.r1_nonneg hx.1
    · exact B.hb.indep _ Fin.val_injective c hc
  have KPD : K.PosDef := by
    have c1 : (cx d.rho).PosDef :=
      (cx_posSemidef rhoPD.posSemidef).posDef_iff_isUnit.2 (rhoPD.isUnit.map Complex.ofRealHom.mapMatrix)
    have e : K = (Matrix.kronecker (cx d.rho) (1 : Matrix (Fin (Q + 1)) (Fin (Q + 1)) ℂ)).submatrix
        finProdFinEquiv.symm finProdFinEquiv.symm := by
      ext I J
      have one : ∀ a b : Fin (Q + 1), (((1 : Matrix (Fin (Q + 1)) (Fin (Q + 1)) ℝ) a b : ℝ) : ℂ) =
          (1 : Matrix (Fin (Q + 1)) (Fin (Q + 1)) ℂ) a b := fun a b => by
        rw [Matrix.one_apply, Matrix.one_apply]
        split_ifs <;> simp
      change K I J = cx d.rho (finProdFinEquiv.symm I).1 (finProdFinEquiv.symm J).1 *
        (1 : Matrix (Fin (Q + 1)) (Fin (Q + 1)) ℂ) (finProdFinEquiv.symm I).2 (finProdFinEquiv.symm J).2
      rw [hK, ← one, cx_apply, cx_apply]
      exact Complex.ofReal_mul _ _
    rw [e]
    exact (c1.kronecker Matrix.PosDef.one).submatrix finProdFinEquiv.symm.injective
  have rK : ∀ a, rphiE d F a = K * phiE F a := by
    intro a
    ext r c
    obtain ⟨⟨J, L⟩, rfl⟩ := finProdFinEquiv.surjective r
    have h := kronE_one_mulVec d.rho (fun t => phiE (Q := Q) F a t c) J L
    change _ = (K *ᵥ fun t => phiE (Q := Q) F a t c) (finProdFinEquiv (J, L))
    rw [hK, h]
    unfold rphiE actR
    simp only [Equiv.symm_apply_apply]
  have G1 : gammaE d F = ∑ a, (phiE (Q := Q) F a)ᴴ * K * phiE F a := by
    unfold gammaE
    rw [stack_gram]
    exact Finset.sum_congr rfl fun a _ => by
      rw [rK]
      exact (Matrix.mul_assoc ((phiE (Q := Q) F a)ᴴ) K (phiE (Q := Q) F a)).symm
  have G2 : gammaE d F = ∑ a, (rphiE d F a)ᴴ * phiE (Q := Q) F a := by
    rw [G1]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [rK]
    have t : (K * phiE (Q := Q) F a)ᴴ = (phiE (Q := Q) F a)ᴴ * K :=
      (Matrix.conjTranspose_mul K (phiE (Q := Q) F a)).trans
        (congrArg (fun A : Matrix (Fin ((Q + 1) * (Q + 1))) (Fin ((Q + 1) * (Q + 1))) ℂ =>
          (phiE (Q := Q) F a)ᴴ * A) KPD.1.eq)
    exact congrArg (fun A : Matrix (Fin m) (Fin ((Q + 1) * (Q + 1))) ℂ => A * phiE (Q := Q) F a) t.symm
  have psd : ∀ a, ((phiE (Q := Q) F a)ᴴ * K * phiE F a).PosSemidef := fun a =>
    KPD.posSemidef.conjTranspose_mul_mul_same _
  refine ⟨?_, fun i k => ?_, fun V x U hU coef i => ?_, fun S x DZ hD coef i => ?_⟩
  · rw [G1]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.posSemidef_sum _ fun a _ => psd a).1 fun y hy => ?_
    have form : ∀ a, star y ⬝ᵥ (((phiE (Q := Q) F a)ᴴ * K * phiE F a) *ᵥ y) =
        star (phiE (Q := Q) F a *ᵥ y) ⬝ᵥ (K *ᵥ (phiE (Q := Q) F a *ᵥ y)) := by
      intro a
      have h1 := Matrix.mulVec_mulVec (phiE (Q := Q) F a *ᵥ y) ((phiE (Q := Q) F a)ᴴ) K
      have h2 := Matrix.mulVec_mulVec y ((phiE (Q := Q) F a)ᴴ * K) (phiE (Q := Q) F a)
      refine (congrArg (fun v : Fin m → ℂ => star y ⬝ᵥ v) (h1.trans h2).symm).trans ?_
      refine (Matrix.dotProduct_mulVec _ _ _).trans ?_
      exact congrArg (fun v : Fin ((Q + 1) * (Q + 1)) → ℂ => v ⬝ᵥ (K *ᵥ (phiE (Q := Q) F a *ᵥ y)))
        (Matrix.star_mulVec (phiE (Q := Q) F a) y).symm
    have nonzero : ∃ a, phiE (Q := Q) F a *ᵥ y ≠ 0 := by
      by_contra no
      refine hy (indep y fun a => ?_)
      have z : phiE (Q := Q) F a *ᵥ y = 0 := by
        by_contra ne
        exact no ⟨a, ne⟩
      funext t
      obtain ⟨⟨j, l⟩, rfl⟩ := finProdFinEquiv.surjective t
      have h := congrFun z (finProdFinEquiv
        (Fin.castLE (show q + 1 ≤ Q + 1 by omega) j, Fin.castLE (show q + 1 ≤ Q + 1 by omega) l))
      have row : ∀ c, phiE (Q := Q) F a (finProdFinEquiv
          (Fin.castLE (show q + 1 ≤ Q + 1 by omega) j, Fin.castLE (show q + 1 ≤ Q + 1 by omega) l)) c =
          F a (finProdFinEquiv (j, l)) c := fun c => by
        rw [phiE_apply, Fin.val_castLE, Fin.val_castLE, phiN_fin]
      simp only [Matrix.mulVec, dotProduct, row, Pi.zero_apply] at h ⊢
      exact h
    obtain ⟨a, ha⟩ := nonzero
    rw [Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_pos' (fun b _ => (psd b).dotProduct_mulVec_nonneg y) ⟨a, Finset.mem_univ _, ?_⟩
    rw [form]
    exact KPD.dotProduct_mulVec_pos ha
  · rw [G2, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← pairing B d hrho sz F a i (n := Q + 1) (by omega) le_rfl (memLp_rect (phiF_cont B (F a) k)),
      Matrix.mul_apply, sum_fpe]
    refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun L _ => ?_
    rw [Matrix.conjTranspose_apply, phiE_apply, coefM_phiF]
    simp only [Fin.castLE_refl, starRingEnd_apply]
  · unfold yVE
    rw [stack_gram, Matrix.sum_mulVec, Finset.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← pairing B d hrho sz F a i (n := Q) (by omega) (Nat.le_succ Q) (hU a), ← Matrix.mulVec_mulVec, coef]
    change ∑ r, (resizeM (m1 := Q) (m2 := Q) (rphiE d F a))ᴴ i r * coefV B (U a) Q r = _
    rw [sum_fpe]
    refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun L _ => ?_
    have row : resizeM (m1 := Q) (m2 := Q) (rphiE d F a) (finProdFinEquiv (J, L)) i =
        rphiE d F a (finProdFinEquiv (Fin.castLE (Nat.le_succ Q) J, Fin.castLE (Nat.le_succ Q) L)) i := by
      have c : J.val < Q + 1 ∧ L.val < Q + 1 := ⟨by omega, by omega⟩
      unfold resizeM
      simp only [Equiv.symm_apply_apply]
      rw [dif_pos c]
      try rfl
    rw [Matrix.conjTranspose_apply, row, coefV_apply, starRingEnd_apply]
  · unfold yZE
    rw [stack_gram, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.sum_mulVec, Finset.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← pairing B d hrho sz F a i (n := Q + 1) (by omega) le_rfl (hD a), ← Matrix.mulVec_mulVec, coef]
    change ∑ r, (rphiE d F a)ᴴ i r * coefV B (DZ a) (Q + 1) r = _
    rw [sum_fpe]
    refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun L _ => ?_
    rw [Matrix.conjTranspose_apply, coefV_apply]
    simp only [Fin.castLE_refl, starRingEnd_apply]

/-- The hypotheses of `rows` can hold together: one test field. -/
example : ∃ (B : Bases 0 1 0 1 true) (d : RowData 4 2) (_ : d.rho = rhoM B 4) (_ : Sizes 4 2)
    (F : Fin 3 → Matrix (Fin ((2 + 1) * (2 + 1))) (Fin 1) ℂ), ∀ y, (∀ a, F a *ᵥ y = 0) → y = 0 := by
  obtain ⟨B⟩ := Bases.exists_ (r1 := 0) (r2 := 1) (z1 := 0) (z2 := 1) (axis := true) one_pos one_pos
    (fun _ => rfl) (fun h => by cases h)
  refine ⟨B, ⟨0, rhoM B 4, 0, 0, fun _ => 0, 0⟩, rfl, ⟨le_rfl, le_rfl⟩, fun _ => Matrix.of fun _ _ => 1,
    fun y h => ?_⟩
  funext t
  have z := congrFun (h 0) (finProdFinEquiv ((0 : Fin (2 + 1)), (0 : Fin (2 + 1))))
  simp [Matrix.mulVec, dotProduct] at z
  rw [Subsingleton.elim t 0, z, Pi.zero_apply]

end Conclusions

/-! ### Conclusion 5: the statement -/

/-- The exact matrices of `_own_rows` for the bases `B`, as integrals. `R0` is the matrix of multiplication by `r`
from degrees `< Q` to degrees `<= Q`. -/
noncomputable def rowData {r1 r2 z1 z2 : ℝ} {axis : Bool} (B : Bases r1 r2 z1 z2 axis) (Q q : ℕ) : RowData Q q :=
  let R0 : Matrix (Fin (Q + 1)) (Fin Q) ℝ := Matrix.of fun i j => ip r1 r2 (lw axis) (B.b i) (Polynomial.X * B.b j)
  let I0 : Matrix (Fin (Q + 1)) (Fin Q) ℝ := Matrix.of fun i j => if i.val = j.val then 1 else 0
  { Rproj := I0 * (R0ᵀ * R0)⁻¹ * R0ᵀ
    rho := rhoM B Q
    dr := Matrix.of fun i j => ip r1 r2 Polynomial.X (B.b i)
      (derivative (B.b j) + (1 / 2 : ℝ) • (Polynomial.X * B.b j))
    dz := Matrix.of fun i j => ip z1 z2 1 (B.c i)
      (derivative (B.c j) + (1 / 2 : ℝ) • ((Polynomial.X - C z1) * B.c j))
    e := ![Matrix.of fun j _ => r1 * (B.b j).eval r1, Matrix.of fun j _ => r2 * (B.b j).eval r2,
      Matrix.of fun j _ => (B.c j).eval z1, Matrix.of fun j _ => (B.c j).eval z2]
    C := Matrix.of fun j i => ip r1 r2 1 (B.W j) (B.b i) }

/-- **Conclusion 5 of `_own_rows`**, proved in `CellGeometryRowsY0Join.lean` (`pairing_y0`). `U` is the velocity of a mode, `s` its gradient in cylindrical
coordinates (`s_a1 = (N_k v)_a / r`), `p` the pressure; `V`, `S`, `FS`, `P` give their coefficients and side moments
(`_construct_theta`, conclusions 3 and 5). The test coefficients `F` satisfy conclusion 1 of `_tests` (the divergence
is zero; on an axis cell `φ_0`, `φ_1` are `r` times polynomials of degree `< Q`) and have the degrees that the page
uses under "Computes" (`φ_0` of degree `< q` in `z`, `φ_2` of degree `< q` in `r`; without this the pressure
moments of degrees `< q` are not enough). Then `y0·w` is the pairing of `φ_i`
with `-Δv + ½v + ½(r∂_r + (z - z1)∂_z)v + ∇p`, written after the multiplication by `r`. -/
def CellGeometry._own_rows.Contract : Prop :=
  ∀ (r1 r2 z1 z2 : ℝ) (axis : Bool) (B : Bases r1 r2 z1 z2 axis) (Q q m w : ℕ) (k : ℤ), Sizes Q q →
  (axis = true → k = 0) →
  ∀ (F : Fin 3 → Matrix (Fin ((q + 1) * (q + 1))) (Fin m) ℂ),
  (∀ (i : Fin m) (p : ℝ × ℝ), p.1 ∈ Set.Icc r1 r2 → p.2 ∈ Set.Icc z1 z2 →
    deriv (fun x : ℝ => (x : ℂ) * phiF B (F 0) i (x, p.2)) p.1 + ik k * phiF B (F 1) i p +
      (p.1 : ℂ) * deriv (fun y : ℝ => phiF B (F 2) i (p.1, y)) p.2 = 0) →
  (axis = true → ∀ a : Fin 3, a ≠ 2 → ∀ i, ∃ g : ℕ → ℕ → ℂ, ∀ p : ℝ × ℝ,
    phiF B (F a) i p = (p.1 : ℂ) * ∑ j ∈ Finset.range Q, ∑ l ∈ Finset.range (q + 1),
      g j l * (((B.b j).eval p.1 * (B.c l).eval p.2 : ℝ) : ℂ)) →
  (∀ j i, F 0 (finProdFinEquiv (j, Fin.last q)) i = 0) → (∀ l i, F 2 (finProdFinEquiv (Fin.last q, l)) i = 0) →
  ∀ (U : Fin 3 → ℝ × ℝ → ℂ) (s sr sz : Fin 3 → Fin 3 → ℝ × ℝ → ℂ) (pr prr prz : ℝ × ℝ → ℂ),
  (∀ a, C1Field (U a) (s a 0) (s a 2)) → (∀ a b, C1Field (s a b) (sr a b) (sz a b)) → C1Field pr prr prz →
  ∀ (V : Fin 3 → Matrix (Fin (Q * Q)) (Fin w) ℂ)
    (S : Fin 3 → Fin 3 → Matrix (Fin ((Q + 1) * (Q + 1))) (Fin w) ℂ)
    (FS : Fin 4 → Fin 3 → Fin 3 → Matrix (Fin (q + 1)) (Fin w) ℂ) (P : Fin 4 → Matrix (Fin q) (Fin w) ℂ)
    (x : Fin w → ℂ),
  (∀ a, V a *ᵥ x = coefV B (U a) Q) → (∀ a b, S a b *ᵥ x = coefV B (s a b) (Q + 1)) →
  (axis = false → ∀ a b, FS 0 a b *ᵥ x = fun l : Fin (q + 1) => sideR B (s a b) r1 l) →
  (∀ a b, FS 1 a b *ᵥ x = fun l : Fin (q + 1) => sideR B (s a b) r2 l) →
  (∀ a b, FS 2 a b *ᵥ x = fun j : Fin (q + 1) => sideZ B (s a b) z1 j) →
  (∀ a b, FS 3 a b *ᵥ x = fun j : Fin (q + 1) => sideZ B (s a b) z2 j) →
  (axis = false → P 0 *ᵥ x = fun l : Fin q => sideR B pr r1 l) → (P 1 *ᵥ x = fun l : Fin q => sideR B pr r2 l) →
  (P 2 *ᵥ x = fun j : Fin q => sideZ B pr z1 j) → (P 3 *ᵥ x = fun j : Fin q => sideZ B pr z2 j) →
  ∀ i, (y0E k axis (rowData B Q q) F V S FS P *ᵥ x) i =
    ∑ a : Fin 3, ∫ p, conj (phiF B (F a) i p) *
      (-(s a 0 p + (p.1 : ℂ) * sr a 0 p) -
        (![ik k * s 0 1 p - s 1 1 p, ik k * s 1 1 p + s 0 1 p, ik k * s 2 1 p] a) -
        (p.1 : ℂ) * sz a 2 p +
        (p.1 : ℂ) * (1 / 2 * U a p + 1 / 2 * ((p.1 : ℂ) * s a 0 p + ((p.2 - z1 : ℝ) : ℂ) * s a 2 p)) +
        ![(p.1 : ℂ) * prr p, ik k * pr p, (p.1 : ℂ) * prz p] a) ∂mu2 r1 r2 z1 z2

end cells.cell_geometry
end

#print axioms cells.cell_geometry.CellGeometry._own_rows.rows
