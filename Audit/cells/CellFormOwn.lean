import Audit.cells.CellFormFrame
import Audit.cells.field_products
import Mathlib.Data.Nat.Choose.Central

/-!
# `cells/cell_form.py`: helpers of the functions that form the own terms of a cell

Page: `cell_form.md`. The frame is in `CellFormFrame.lean`, the functions and their contracts are in `cell_form.lean`.
Here is what those of `lg_tables`, `_prepare_modes`, `_own_terms`, `xk_constant` and `_xk_diagonal` use and what does
not depend on a function of `cells/cell_form.py`; also the facts on the exact matrices (integrals, Legendre
polynomials, tail rows).
-/

open NSOrbit NSOrbit.KitFloat Common Cells arith.backends
open scoped Matrix

namespace cells.cell_form

/- The calls into `arith/` and `band_closing.py`: see the head of `CellFormFrame.lean`. -/
variable [CellCalls]

open NSOrbit NSOrbit.KitFloat Common Cells arith.backends

open scoped Matrix

variable {n J m p q : ℕ} {d : Fin J → ℕ} {k k₁ k₂ k₃ : Kind}

/-! ## The fixed tables -/

/-- The sign of the permutation `(i, j, k)` (`LEVI_CIVITA`). -/
def eps : Fin 3 → Fin 3 → Fin 3 → ℤ :=
  ![![![0, 0, 0], ![0, 0, 1], ![0, -1, 0]], ![![0, 0, -1], ![0, 0, 0], ![1, 0, 0]],
    ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]]]

theorem eps_swap : ∀ i j k, eps i j k = -eps i k j := by decide

/-- The entry `(a, b)` of a 3×3 matrix is number `3 a + b`. -/
def split3 (s : Fin 9) : Fin 3 × Fin 3 := (finProdFinEquiv (m := 3) (n := 3)).symm s

/-- `CURL` (`cells/field_products.py:88`): in row `i`, column `3 a + b` (component `a`, direction `b`), `eps i b a`. -/
def curlZ (i : Fin 3) (s : Fin 9) : ℤ := eps i (split3 s).2 (split3 s).1

noncomputable def curlMat : Matrix (Fin 3) (Fin 9) ℂ := Matrix.of fun i s => (curlZ i s : ℂ)

private lemma sum_single_sub (a b : Fin 9) (x : Fin 9 → ℂ) (c : Fin 9 → ℤ)
    (hc : ∀ s, c s = (Pi.single a 1 : Fin 9 → ℤ) s - (Pi.single b 1 : Fin 9 → ℤ) s) :
    ∑ s, (c s : ℂ) * x s = x a - x b := by
  simp only [hc, Pi.single_apply]
  push_cast
  simp [sub_mul, Finset.sum_sub_distrib, ite_mul]

/-- The curl of the page: `ω0 = s21 - s12`, `ω1 = s02 - s20`, `ω2 = s10 - s01` (with `s_ab` number `3 a + b`). -/
theorem curlMat_mulVec (s : Fin 9 → ℂ) : curlMat *ᵥ s = ![s 7 - s 5, s 2 - s 6, s 3 - s 1] := by
  have h0 : ∀ t, curlZ 0 t = (Pi.single 7 1 : Fin 9 → ℤ) t - (Pi.single 5 1 : Fin 9 → ℤ) t := by decide
  have h1 : ∀ t, curlZ 1 t = (Pi.single 2 1 : Fin 9 → ℤ) t - (Pi.single 6 1 : Fin 9 → ℤ) t := by decide
  have h2 : ∀ t, curlZ 2 t = (Pi.single 3 1 : Fin 9 → ℤ) t - (Pi.single 1 1 : Fin 9 → ℤ) t := by decide
  funext i
  fin_cases i
  · exact sum_single_sub 7 5 s _ h0
  · exact sum_single_sub 2 6 s _ h1
  · exact sum_single_sub 3 1 s _ h2

/-- `C C* = 2`. -/
theorem curlMat_mul_adjoint : curlMat * curlMatᴴ = (2 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  have h : ∀ i j : Fin 3, ∑ s : Fin 9, curlZ i s * curlZ j s = if i = j then 2 else 0 := by decide
  ext i j
  have e : ∑ s : Fin 9, (curlZ i s : ℂ) * (curlZ j s : ℂ) = if i = j then 2 else 0 := by
    have := congrArg (fun z : ℤ => (z : ℂ)) (h i j)
    push_cast at this
    exact this
  simp only [Matrix.mul_apply, curlMat, Matrix.conjTranspose_apply, Matrix.of_apply, star_intCast,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [e]
  split_ifs <;> simp

/-- The number `k / 2` as a stored number (all entries of the fixed tables are of this form). -/
noncomputable def halfNum (k : ℤ) : Float64Val :=
  open Classical in if h : IsFloat64 ((k : ℝ) / 2) then .finite ((k : ℝ) / 2) h else float64Zero

theorem halfNum_val {k : ℤ} (hk : |k| ≤ 2 ^ 53 - 1) : (halfNum k).val = (k : ℝ) / 2 := by
  have h : IsFloat64 ((k : ℝ) / 2) := by
    have := isFloat64_dyadic (m := k) (e := -1) hk (by norm_num) (by norm_num)
    rwa [zpow_neg_one, ← div_eq_mul_inv] at this
  unfold halfNum
  rw [dif_pos h]
  rfl

/-- A table of such numbers, as balls (`data`), encloses the exact table. -/
theorem data_half (K : Fin m → Fin q → ℤ) (hK : ∀ i j, |K i j| ≤ 2 ^ 53 - 1) :
    EnclosesMat (k := .real) (BallBackend.data (k := .real) (fun i j => halfNum (K i j) : Arr .real m q))
      (Matrix.of fun i j => (K i j : ℂ) / 2) := by
  have h := (BallBackend.data.contract (k := .real) (fun i j => halfNum (K i j) : Arr .real m q)).2.1
  have e : Arr.exact (k := .real) (fun i j => halfNum (K i j) : Arr .real m q) =
      Matrix.of fun i j => (K i j : ℂ) / 2 := by
    funext i j
    change (((halfNum (K i j)).val : ℝ) : ℂ) = (K i j : ℂ) / 2
    rw [halfNum_val (hK i j)]
    push_cast; rfl
  rwa [e] at h

/-- `CURL` on the card. -/
noncomputable def curlArr : Arr .real 3 9 := fun i s => halfNum (2 * curlZ i s)

theorem curlArr_encloses : EnclosesMat (k := .real) (BallBackend.data (k := .real) curlArr) curlMat := by
  have b : ∀ (i : Fin 3) (s : Fin 9), |2 * curlZ i s| ≤ 4 := by decide
  have h := data_half (fun i s => 2 * curlZ i s) fun i s => (b i s).trans (by norm_num)
  have e : (Matrix.of fun (i : Fin 3) (s : Fin 9) => ((2 * curlZ i s : ℤ) : ℂ) / 2) = curlMat := by
    funext i s
    simp only [curlMat, Matrix.of_apply]
    push_cast; ring
  rwa [e] at h

/-! ### The table of `L_G c = [G c]_x - 1/2 [c]_x G^T` -/

/-- `_cross_matrix(u)` of `cells/field_products.py:64-70`. -/
def crossZ (u : Fin 3 → ℤ) : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun row col => ∑ k, eps row col k * u k

/-- The unit matrix number `g`. -/
def unitZ (g : Fin 9) : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun a b => if (a, b) = split3 g then 1 else 0

/-- Twice `LG_TABLE[g, c, s]` (`cells/field_products.py:73-85`). -/
def lg2 (g : Fin 9) (c : Fin 3) (s : Fin 9) : ℤ :=
  (-(2 : ℤ) • crossZ (unitZ g *ᵥ Pi.single c 1) + crossZ (Pi.single c 1) * (unitZ g)ᵀ) (split3 s).1 (split3 s).2

theorem lg2_le : ∀ g c s, |lg2 g c s| ≤ 4 := by decide

/-- `LG_TABLE[g, c, s]`. -/
noncomputable def lgT (g : Fin 9) (c : Fin 3) (s : Fin 9) : ℂ := (lg2 g c s : ℂ) / 2

/-- The matrix of `b ↦ a × b`. -/
noncomputable def crossMat (a : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i k => ∑ j, (eps i j k : ℂ) * a j

/-- `L_G e_c = [G e_c]_x - 1/2 [e_c]_x G^T`, the definition of the page. -/
noncomputable def LG (G : Matrix (Fin 3) (Fin 3) ℂ) (c : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ :=
  crossMat (G *ᵥ Pi.single c 1) - (1 / 2 : ℂ) • (crossMat (Pi.single c 1) * Gᵀ)

private noncomputable def unitC (g : Fin 9) : Matrix (Fin 3) (Fin 3) ℂ := (unitZ g).map (Int.castRingHom ℂ)

private lemma crossMat_cast (u : Fin 3 → ℤ) :
    crossMat (fun j => (u j : ℂ)) = -(crossZ u).map (Int.castRingHom ℂ) := by
  ext i k
  simp only [crossMat, crossZ, Matrix.of_apply, Matrix.neg_apply, Matrix.map_apply, eq_intCast, Int.cast_sum,
    Int.cast_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eps_swap i j k]
  push_cast; ring

private lemma lgT_unit (g : Fin 9) (c : Fin 3) (s : Fin 9) : LG (unitC g) c (split3 s).1 (split3 s).2 = lgT g c s := by
  have e2 : (Pi.single c 1 : Fin 3 → ℂ) = fun j => (((Pi.single c 1 : Fin 3 → ℤ) j : ℤ) : ℂ) := by
    funext j; simp [Pi.single_apply]
  have e1 : unitC g *ᵥ (Pi.single c 1) = fun j => (((unitZ g *ᵥ Pi.single c 1) j : ℤ) : ℂ) := by
    funext j
    rw [e2]
    simp [unitC, Matrix.mulVec, dotProduct]
  unfold LG
  rw [e1, e2, crossMat_cast, crossMat_cast]
  simp only [lgT, lg2, unitC, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.map_apply,
    Matrix.mul_apply, Matrix.add_apply, Matrix.transpose_apply, eq_intCast, smul_eq_mul, Int.cast_add, Int.cast_mul,
    Int.cast_neg, Int.cast_ofNat, Int.cast_sum, neg_mul, Finset.sum_neg_distrib]
  ring

private lemma crossMat_sum (a : Fin 9 → ℂ) (v : Fin 9 → Fin 3 → ℂ) :
    crossMat (∑ g, a g • v g) = ∑ g, a g • crossMat (v g) := by
  ext i k
  simp only [crossMat, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun j _ => by ring

private lemma LG_sum (a : Fin 9 → ℂ) (E : Fin 9 → Matrix (Fin 3) (Fin 3) ℂ) (c : Fin 3) :
    LG (∑ g, a g • E g) c = ∑ g, a g • LG (E g) c := by
  unfold LG
  rw [Matrix.sum_mulVec]
  simp only [Matrix.smul_mulVec]
  rw [crossMat_sum, Matrix.transpose_sum]
  simp only [Matrix.transpose_smul, Matrix.mul_sum, Matrix.mul_smul, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [smul_sub, smul_comm]

/-- **The identity behind the table:** `Σ_g LG_TABLE[g, c, s] G_g` is the entry `s` of `L_G e_c`. -/
theorem lg_identity (G : Matrix (Fin 3) (Fin 3) ℂ) (c : Fin 3) (s : Fin 9) :
    ∑ g, lgT g c s * G (split3 g).1 (split3 g).2 = LG G c (split3 s).1 (split3 s).2 := by
  have dec : G = ∑ g : Fin 9, G (split3 g).1 (split3 g).2 • unitC g := by
    ext a b
    rw [Matrix.sum_apply, Finset.sum_eq_single (finProdFinEquiv (a, b) : Fin 9)]
    · have e : split3 (finProdFinEquiv (a, b) : Fin 9) = (a, b) := finProdFinEquiv.symm_apply_apply (a, b)
      simp [unitC, unitZ, e]
    · intro g _ hg
      have : (a, b) ≠ split3 g := by
        intro h
        apply hg
        rw [h]
        exact ((finProdFinEquiv (m := 3) (n := 3)).apply_symm_apply g).symm
      simp [unitC, unitZ, this]
    · simp
  conv_rhs => rw [dec, LG_sum]
  rw [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Matrix.smul_apply, lgT_unit, smul_eq_mul, mul_comm]

/-! ## `_CellFormPart2.lg_tables` (lines 263-275, with `curl_combine`, lines 257-261) -/

/-- `(Q+1)^2`, the number of basis functions of degree `≤ Q`. -/
abbrev nS (Q : ℕ) : ℕ := (Q + 1) * (Q + 1)

/-- `Q^2`, the number of basis functions of degree `< Q`. -/
abbrev nV (Q : ℕ) : ℕ := Q * Q

/-- `ix_low_v`: the place `j (Q+1) + l` of the function number `j Q + l` of degree `< Q`. -/
def lowv (Q : ℕ) (t : Fin (nV Q)) : Fin (nS Q) :=
  finProdFinEquiv ((finProdFinEquiv.symm t).1.castSucc, (finProdFinEquiv.symm t).2.castSucc)

/-- The table of line 271 as a matrix: row `3 s + c`, column `g`. -/
noncomputable def lgArr : Arr .real (9 * 3) 9 :=
  fun sc g => halfNum (lg2 g (finProdFinEquiv.symm sc).2 (finProdFinEquiv.symm sc).1)

noncomputable def lgMat : Matrix (Fin (9 * 3)) (Fin 9) ℂ :=
  Matrix.of fun sc g => lgT g (finProdFinEquiv.symm sc).2 (finProdFinEquiv.symm sc).1

theorem lgArr_encloses : EnclosesMat (k := .real) (BallBackend.data (k := .real) lgArr) lgMat :=
  data_half (fun (sc : Fin (9 * 3)) g => lg2 g (finProdFinEquiv.symm sc).2 (finProdFinEquiv.symm sc).1)
    fun _ _ => (lg2_le _ _ _).trans (by norm_num)

/-- Nine matrices, each written as one row. -/
def flat9 {N M : ℕ} (B : Fin 9 → BallMat k N M) : BallMat k 9 (N * M) :=
  fun g z => B g (finProdFinEquiv.symm z).1 (finProdFinEquiv.symm z).2

def flat9M {N M : ℕ} (X : Fin 9 → Matrix (Fin N) (Fin M) ℂ) : Matrix (Fin 9) (Fin (N * M)) ℂ :=
  Matrix.of fun g z => X g (finProdFinEquiv.symm z).1 (finProdFinEquiv.symm z).2

theorem flat9_encloses {N M : ℕ} {B : Fin 9 → BallMat k N M} {X : Fin 9 → Matrix (Fin N) (Fin M) ℂ}
    (h : ∀ g, EnclosesMat (B g) (X g)) : EnclosesMat (flat9 B) (flat9M X) := fun g _ => h g _ _

/-- `Σ_g LG_TABLE[g, c, s] m_g(p, q)`: the exact entry `((s, c), (p, q))` of the product. -/
noncomputable def lgExact {N M : ℕ} (mG : Fin 9 → Matrix (Fin N) (Fin M) ℂ) (s : Fin 9) (c : Fin 3) (a : Fin N)
    (b : Fin M) : ℂ := ∑ g, lgT g c s * mG g a b

lemma lg_product {N M : ℕ} (mG : Fin 9 → Matrix (Fin N) (Fin M) ℂ) (s : Fin 9) (c : Fin 3) (a : Fin N)
    (b : Fin M) : (lgMat * flat9M mG) (finProdFinEquiv (s, c)) (finProdFinEquiv (a, b)) = lgExact mG s c a b := by
  simp only [Matrix.mul_apply, lgMat, flat9M, lgExact, Matrix.of_apply, Equiv.symm_apply_apply]

/-- The exact `low`: row `(s, p)`, column `(c, q)` with `q` of degree `< Q`. -/
noncomputable def lgLow (Q : ℕ) (mG : Fin 9 → Matrix (Fin (nS Q)) (Fin (nS Q)) ℂ) :
    Matrix (Fin (9 * nS Q)) (Fin (3 * nV Q)) ℂ :=
  Matrix.of fun r cc => lgExact mG (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm cc).1 (finProdFinEquiv.symm r).2
    (lowv Q (finProdFinEquiv.symm cc).2)

/-- The exact `full`: row `(c, p)`, column `(s, q)`. No conjugate. -/
noncomputable def lgFull (Q : ℕ) (mG : Fin 9 → Matrix (Fin (nS Q)) (Fin (nS Q)) ℂ) :
    Matrix (Fin (3 * nS Q)) (Fin (9 * nS Q)) ℂ :=
  Matrix.of fun r cc => lgExact mG (finProdFinEquiv.symm cc).1 (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2
    (finProdFinEquiv.symm cc).2

open cells.field_products in
/-- **The identity with the integrals.** `cellIntegral f P Qz b cz x ... g j l j' l'` is the integral that the
contract of `FieldMultiplier.__call__` (conclusion 1) puts into the entry `((j, l), (j', l'))` of the output `g`.
The same combination with `LG_TABLE` is the integral of the entry `s` of `L_G e_c`, `G` the field with entries
`G_ab = f_(3a+b)`. So `lg_tables` of these outputs encloses `M(s, c; p, q)` of the page. -/
theorem _CellFormPart2.lg_tables.integrals {deg : ℕ} (f : Fin 9 → Fin (deg + 1) → Fin (deg + 1) → NumOf k)
    (P Qz b cz : ℕ → Polynomial ℝ) (x : ℕ) (r1 r2 z1 z2 : ℝ) (c : Fin 3) (s : Fin 9) (j l j' l' : ℕ) :
    ∑ g, lgT g c s * cellIntegral f P Qz b cz x r1 r2 z1 z2 g j l j' l' =
      ∫ r in r1..r2, ∫ z in z1..z2, ((r ^ (1 + x) : ℝ) : ℂ) *
        LG (Matrix.of fun a a' => fieldValue f P Qz (finProdFinEquiv (a, a') : Fin 9) r z) c (split3 s).1
          (split3 s).2 * (((b j).eval r : ℝ) : ℂ) * (((cz l).eval z : ℝ) : ℂ) * (((b j').eval r : ℝ) : ℂ) *
        (((cz l').eval z : ℝ) : ℂ) := by
  obtain ⟨F, hF⟩ : ∃ F : Fin 9 → ℝ → ℝ → ℂ, F = fun g r z => ((r ^ (1 + x) : ℝ) : ℂ) * fieldValue f P Qz g r z *
    (((b j).eval r : ℝ) : ℂ) * (((cz l).eval z : ℝ) : ℂ) * (((b j').eval r : ℝ) : ℂ) *
    (((cz l').eval z : ℝ) : ℂ) := ⟨_, rfl⟩
  have cf : ∀ g, Continuous fun w : ℝ × ℝ => fieldValue f P Qz g w.1 w.2 := fun g => by
    unfold fieldValue
    refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun c' _ => ?_
    exact (continuous_const.mul (Complex.continuous_ofReal.comp ((P a.val).continuous.comp continuous_fst))).mul
      (Complex.continuous_ofReal.comp ((Qz c'.val).continuous.comp continuous_snd))
  have cont : ∀ g, Continuous (Function.uncurry (F g)) := fun g => by
    have cr : ∀ q : Polynomial ℝ, Continuous fun w : ℝ × ℝ => ((q.eval w.1 : ℝ) : ℂ) := fun q =>
      Complex.continuous_ofReal.comp (q.continuous.comp continuous_fst)
    have cz' : ∀ q : Polynomial ℝ, Continuous fun w : ℝ × ℝ => ((q.eval w.2 : ℝ) : ℂ) := fun q =>
      Complex.continuous_ofReal.comp (q.continuous.comp continuous_snd)
    have cx : Continuous fun w : ℝ × ℝ => ((w.1 ^ (1 + x) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_fst.pow _)
    have e : Function.uncurry (F g) = fun w : ℝ × ℝ => ((w.1 ^ (1 + x) : ℝ) : ℂ) * fieldValue f P Qz g w.1 w.2 *
        (((b j).eval w.1 : ℝ) : ℂ) * (((cz l).eval w.2 : ℝ) : ℂ) * (((b j').eval w.1 : ℝ) : ℂ) *
        (((cz l').eval w.2 : ℝ) : ℂ) := by
      rw [hF]; rfl
    rw [e]
    exact ((((cx.mul (cf g)).mul (cr (b j))).mul (cz' (cz l))).mul (cr (b j'))).mul (cz' (cz l'))
  have contz : ∀ g r, Continuous (F g r) := fun g r => (cont g).uncurry_left r
  have inner : ∀ g, Continuous fun r => ∫ z in z1..z2, F g r z := fun g =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (cont g) z1 z2
  have left : ∑ g, lgT g c s * cellIntegral f P Qz b cz x r1 r2 z1 z2 g j l j' l' =
      ∫ r in r1..r2, ∫ z in z1..z2, ∑ g, lgT g c s * F g r z := by
    have e1 : ∀ g, lgT g c s * cellIntegral f P Qz b cz x r1 r2 z1 z2 g j l j' l' =
        ∫ r in r1..r2, lgT g c s * ∫ z in z1..z2, F g r z := fun g => by
      rw [intervalIntegral.integral_const_mul, hF]; rfl
    have ii : ∀ g ∈ Finset.univ, IntervalIntegrable (fun r => lgT g c s * ∫ z in z1..z2, F g r z)
        MeasureTheory.volume r1 r2 := fun g _ => by
      exact (continuous_const.mul (inner g)).intervalIntegrable _ _
    rw [Finset.sum_congr rfl fun g _ => e1 g, ← intervalIntegral.integral_finsetSum ii]
    refine intervalIntegral.integral_congr fun r _ => ?_
    rw [intervalIntegral.integral_finsetSum fun g _ => by
      exact (continuous_const.mul (contz g r)).intervalIntegrable _ _]
    exact Finset.sum_congr rfl fun g _ => (intervalIntegral.integral_const_mul _ _).symm
  rw [left]
  refine intervalIntegral.integral_congr fun r _ => intervalIntegral.integral_congr fun z _ => ?_
  have key := lg_identity (Matrix.of fun a a' => fieldValue f P Qz (finProdFinEquiv (a, a') : Fin 9) r z) c s
  have back : ∀ g : Fin 9, (finProdFinEquiv ((split3 g).1, (split3 g).2) : Fin 9) = g := fun g =>
    (finProdFinEquiv (m := 3) (n := 3)).apply_symm_apply g
  simp only [Matrix.of_apply, back] at key
  rw [← key]
  simp only [hF, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun g _ => by ring

/-! ## `_CellFormPart2._prepare_modes` (lines 391-396) -/

/-- `(C ⊗ I) X`: row `(i, p)` is `Σ_e CURL[i, e] X[(e, p)]`. -/
noncomputable def curlRows {N c : ℕ} (X : Matrix (Fin (9 * N)) (Fin c) ℂ) : Matrix (Fin (3 * N)) (Fin c) ℂ :=
  Matrix.of fun r col => ∑ e : Fin 9, curlMat (finProdFinEquiv.symm r).1 e *
    X (finProdFinEquiv (e, (finProdFinEquiv.symm r).2)) col

theorem curlRows_mul {N c c' : ℕ} (X : Matrix (Fin (9 * N)) (Fin c) ℂ) (T : Matrix (Fin c) (Fin c') ℂ) :
    curlRows (X * T) = curlRows X * T := by
  ext r col
  simp only [curlRows, Matrix.of_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The columns of `y` are not changed by the substitution. -/
theorem shiftMat_ycols {b z : ℕ} (X : Matrix (Fin m) (Fin (b + z)) ℂ) (K : Matrix (Fin b) (Fin z) ℂ) :
    (X * shiftMat K).submatrix id (Fin.castAdd z) = X.submatrix id (Fin.castAdd z) := by
  rw [mul_shiftMat]
  ext i j
  simp [hcatM]

/-- The four matrices of a mode: strain, velocity, vorticity, and the vorticity above the velocity. -/
structure Prepared (b z N NV : ℕ) where
  S : BallMat .complex (9 * N) (b + z)
  V : BallMat .complex (3 * NV) (b + z)
  Om : BallMat .complex (3 * N) (b + z)
  OmV : BallMat .complex (3 * N + 3 * NV) (b + z)

section own_terms

/-! ## `_CellFormPart2._own_terms` (lines 409-450) -/

/-- The part of the form that is made: `'AB'`, `'A'` or `'B'`. -/
inductive Part | AB | A | B
  deriving DecidableEq

/-- `has_part_A`. -/
def Part.hasA : Part → Bool
  | .AB => true
  | .A => true
  | .B => false

/-- `has_part_B`. -/
def Part.hasB : Part → Bool
  | .AB => true
  | .A => false
  | .B => true

/-- The numbers of one mode, exact values of the doubles, and `z1 = box[2]`. `yport` is `y_port`, `x` the triple
`(x_om, x_s, x_v)`, if the mode has them. -/
structure OwnNums where
  e : ℚ
  eom : ℚ
  avK : ℚ
  aom : ℚ
  as_ : ℚ
  av : ℚ
  yom : ℚ
  ys : ℚ
  yv : ℚ
  omega : ℚ
  z1 : ℚ
  yport : Option (ℚ × ℚ × ℚ)
  x : Option (ℚ × ℚ × ℚ)

/-- The switches that the function reads: the part, a store, groups, `n_ports ≠ 0`, whether the mode has a port matrix, `has_rows`,
`frequency_form`. -/
structure OwnFlags where
  part : Part
  stored : Bool
  groups : Bool
  ports : Bool
  portw : Bool
  rows : Bool
  freq : Bool

/-- Line 434. -/
def OwnFlags.crossed (f : OwnFlags) (n : OwnNums) : Bool :=
  f.groups && f.part.hasB && (f.ports || decide (n.yom ≠ 0) || decide (n.ys ≠ 0) || decide (n.yv ≠ 0))

/-- The balls of the geometry that the function reads. -/
structure OwnGeo (kE kW kT k1 k2 k3 ky kz kv : Kind) (b z r : ℕ) where
  E : BallMat kE (b + z) (b + z)
  Ew : BallMat kW (b + z) (b + z)
  Et : BallMat kT (b + z) (b + z)
  gOm : BallMat k1 (b + z) (b + z)
  gS : BallMat k2 (b + z) (b + z)
  gV : BallMat k3 (b + z) (b + z)
  y0 : BallMat ky r (b + z)
  yZ : BallMat kz r (b + z)
  yV : BallMat kv r (b + z)

/-- The exact matrices of the geometry (`cell_geometry.md`). -/
structure OwnX (b z r : ℕ) where
  E : Matrix (Fin (b + z)) (Fin (b + z)) ℂ
  Ew : Matrix (Fin (b + z)) (Fin (b + z)) ℂ
  Et : Matrix (Fin (b + z)) (Fin (b + z)) ℂ
  gOm : Matrix (Fin (b + z)) (Fin (b + z)) ℂ
  gS : Matrix (Fin (b + z)) (Fin (b + z)) ℂ
  gV : Matrix (Fin (b + z)) (Fin (b + z)) ℂ
  y0 : Matrix (Fin r) (Fin (b + z)) ℂ
  yZ : Matrix (Fin r) (Fin (b + z)) ℂ
  yV : Matrix (Fin r) (Fin (b + z)) ℂ

variable {kE kW kT kg1 kg2 kg3 ky kz kv : Kind} {b z r : ℕ}

def OwnGeo.Encloses (g : OwnGeo kE kW kT kg1 kg2 kg3 ky kz kv b z r) (X : OwnX b z r) : Prop :=
  EnclosesMat g.E X.E ∧ EnclosesMat g.Ew X.Ew ∧ EnclosesMat g.Et X.Et ∧ EnclosesMat g.gOm X.gOm ∧
    EnclosesMat g.gS X.gS ∧ EnclosesMat g.gV X.gV ∧ EnclosesMat g.y0 X.y0 ∧ EnclosesMat g.yZ X.yZ ∧
    EnclosesMat g.yV X.yV

/-- The three weighted ball matrices added up; `minus` if the third one is taken away (the term with `a_vK`). -/
noncomputable def _CellFormPart2._own_terms.combine (M : ArithModel) (minus : Bool) (w1 w2 w3 : ℚ)
    (A : BallMat k₁ p q) (B : BallMat k₂ p q) (C : BallMat k₃ p q) :
    Prog (BallMat (Kind.join (Kind.join k₁ k₂) k₃) p q) := do
  let a ← calls.scale w1 A
  let b ← calls.scale w2 B
  let c ← calls.scale w3 C
  pure (addM M (addM M a b) (if minus then negM c else c))

/-- With a store the three matrices are transformed first (they are what the store keeps), else the sum. -/
noncomputable def _CellFormPart2._own_terms.weighted (M : ArithModel) (T : Substitution b z) (stored minus : Bool)
    (w1 w2 w3 : ℚ) (A : BallMat k₁ (b + z) (b + z)) (B : BallMat k₂ (b + z) (b + z))
    (C : BallMat k₃ (b + z) (b + z)) : Prog (BallMat .complex (b + z) (b + z) × Bool) :=
  if stored then do
    let a ← T.two_sided A
    let b' ← T.two_sided B
    let c ← T.two_sided C
    let s ← _CellFormPart2._own_terms.combine M minus w1 w2 w3 a.1 b'.1 c.1
    pure (s, a.2 || b'.2 || c.2)
  else do
    let s ← _CellFormPart2._own_terms.combine M minus w1 w2 w3 A B C
    T.two_sided s

/-- `w1 X + w2 Y ± w3 Z`. -/
noncomputable def comb (minus : Bool) (w1 w2 w3 : ℚ) (X Y Z : Matrix (Fin p) (Fin q) ℂ) : Matrix (Fin p) (Fin q) ℂ :=
  (w1 : ℂ) • X + (w2 : ℂ) • Y + (if minus then -((w3 : ℂ) • Z) else (w3 : ℂ) • Z)

/-- `T* X T`. -/
noncomputable def formT (T X : Matrix (Fin p) (Fin p) ℂ) : Matrix (Fin p) (Fin p) ℂ := Tᴴ * X * T

theorem formT_comb (minus : Bool) (w1 w2 w3 : ℚ) (T X Y Z : Matrix (Fin p) (Fin p) ℂ) :
    formT T (comb minus w1 w2 w3 X Y Z) = comb minus w1 w2 w3 (formT T X) (formT T Y) (formT T Z) := by
  cases minus <;>
    simp [formT, comb, Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul,
      Matrix.smul_mul]

/-- The value of `T* X T` on `(y, x)` is that of `X` on `(y - K x, x)`. -/
theorem qf_formT_shift {b z : ℕ} (K : Matrix (Fin b) (Fin z) ℂ) (X : Matrix (Fin (b + z)) (Fin (b + z)) ℂ)
    (y : Fin b → ℂ) (x : Fin z → ℂ) :
    qf (formT (shiftMat K) X) (Fin.append y x) = qf X (Fin.append (y - K *ᵥ x) x) := by
  unfold qf formT
  rw [Matrix.mul_assoc, dot_gram, ← Matrix.mulVec_mulVec, shiftMat_mulVec]

lemma combine_spec {M : ArithModel} {minus : Bool} {w1 w2 w3 : ℚ} {A : BallMat k₁ p q} {B : BallMat k₂ p q}
    {C : BallMat k₃ p q} {out} (h : out ∈ _CellFormPart2._own_terms.combine M minus w1 w2 w3 A B C)
    {X Y Z : Matrix (Fin p) (Fin q) ℂ} (hA : EnclosesMat A X) (hB : EnclosesMat B Y) (hC : EnclosesMat C Z) :
    EnclosesMat out (comb minus w1 w2 w3 X Y Z) := by
  simp only [_CellFormPart2._own_terms.combine, Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨a, ha, b', hb, c, hc, rfl⟩ := h
  refine addM_encloses M (addM_encloses M (ha X hA) (hb Y hB)) ?_
  cases minus
  · exact hc Z hC
  · exact negM_encloses (hc Z hC)

/-- A field that is made only if `c` holds, else "none". -/
def optM {α : Type} (c : Bool) (f : Prog (α × Bool)) : Prog (Option α × Bool) :=
  if c then f >>= fun x => pure (some x.1, x.2) else pure (none, false)

/-- `o` is an enclosure of `Y` if `c` holds, else there is nothing. -/
def Has (c : Bool) (o : Option (BallMat k m q)) (Y : Matrix (Fin m) (Fin q) ℂ) : Prop :=
  if c then ∃ A, o = some A ∧ EnclosesMat A Y else o = none

lemma optM_spec {α : Type} {c : Bool} {f : Prog (α × Bool)} {out} (h : out ∈ optM c f)
    (fault : out.2 = false) : (c = true → ∃ x, out.1 = some x ∧ (x, false) ∈ f) ∧ (c = false → out.1 = none) := by
  unfold optM at h
  cases c with
  | false =>
    rw [if_neg (by decide), Prog.mem_pure] at h
    subst h
    exact ⟨fun h => (Bool.noConfusion h), fun _ => rfl⟩
  | true =>
    rw [if_pos rfl] at h
    obtain ⟨x, hx, e⟩ := Prog.mem_bind.1 h
    rw [Prog.mem_pure] at e
    subst e
    refine ⟨fun _ => ⟨x.1, rfl, ?_⟩, fun h => (Bool.noConfusion h)⟩
    have : x = (x.1, false) := Prod.ext rfl fault
    rwa [this] at hx

lemma optM_has {c : Bool} {f : Prog (BallMat k m q × Bool)} {out} (h : out ∈ optM c f)
    (fault : out.2 = false) {Y : Matrix (Fin m) (Fin q) ℂ} (hf : ∀ x, x ∈ f → x.2 = false → EnclosesMat x.1 Y) :
    Has c out.1 Y := by
  obtain ⟨h1, h2⟩ := optM_spec h fault
  unfold Has
  cases c with
  | false => exact h2 rfl
  | true =>
    obtain ⟨x, e, hx⟩ := h1 rfl
    exact ⟨x, e, hf _ hx rfl⟩

lemma optM_exists {α : Type} (c : Bool) {f : Prog (α × Bool)} (h : ∃ x, x ∈ f ∧ x.2 = false) :
    ∃ out, out ∈ optM c f ∧ out.2 = false := by
  unfold optM
  cases c with
  | false => exact ⟨(none, false), rfl, rfl⟩
  | true =>
    obtain ⟨x, hx, fx⟩ := h
    exact ⟨(some x.1, x.2), Prog.mem_bind.2 ⟨x, hx, rfl⟩, fx⟩

/-- Lines 444-450: the row of the frequency, with `frequency_form`. -/
noncomputable def _CellFormPart2._own_terms.freq_step (freq : Bool) (rowV : BallMat .complex r (b + z)) :
    Prog (Option (BallMat .complex r (b + z))) :=
  if freq then calls.scaleC Complex.I rowV >>= fun s => pure (some s) else pure none

/-- Line 447: `own` in the three parts. -/
noncomputable def _CellFormPart2._own_terms.own_step (M : ArithModel) (part : Part) (omega : ℚ)
    (row0 rowV t : BallMat .complex r (b + z)) : Prog (BallMat .complex r (b + z)) :=
  match part with
  | .AB => pure (addC M row0 t)
  | .A => pure row0
  | .B => calls.scaleC (Complex.I * (omega : ℂ)) rowV

/-- Lines 442-450: the rows with multipliers, and the part of the frequency. -/
noncomputable def _CellFormPart2._own_terms.rows_step (M : ArithModel) (f : OwnFlags) (n : OwnNums)
    (T : Substitution b z) (g : OwnGeo kE kW kT kg1 kg2 kg3 ky kz kv b z r) :
    Prog ((BallMat .complex r (b + z) × Option (BallMat .complex r (b + z))) × Bool) := do
  let sz ← calls.scale n.z1 g.yZ
  let row0 ← T.shift (addM M g.y0 sz)
  let rowV ← T.shift g.yV
  let t ← calls.scaleC (Complex.I * (n.omega : ℂ)) rowV.1
  let fr ← _CellFormPart2._own_terms.freq_step f.freq rowV.1
  let own ← _CellFormPart2._own_terms.own_step M f.part n.omega row0.1 rowV.1 t
  pure ((own, fr), row0.2 || rowV.2)

/-- What `own` stands for in the three parts. -/
noncomputable def ownExact (part : Part) (n : OwnNums) (T : Matrix (Fin (b + z)) (Fin (b + z)) ℂ) (X : OwnX b z r) :
    Matrix (Fin r) (Fin (b + z)) ℂ :=
  match part with
  | .AB => (X.y0 + (n.z1 : ℂ) • X.yZ) * T + (Complex.I * (n.omega : ℂ)) • (X.yV * T)
  | .A => (X.y0 + (n.z1 : ℂ) • X.yZ) * T
  | .B => (Complex.I * (n.omega : ℂ)) • (X.yV * T)

/-- The parts `A` and `B` of the rows add up to the whole. -/
theorem ownExact_parts (n : OwnNums) (T : Matrix (Fin (b + z)) (Fin (b + z)) ℂ) (X : OwnX b z r) :
    ownExact .AB n T X = ownExact .A n T X + ownExact .B n T X := rfl

/-- The outputs: `energy[i]`, `pot`, `yg`, `yg_port`, `xpot`, `own`, `own_row_freq[i]`. -/
structure OwnOut (b z r : ℕ) where
  energy : Option (BallMat .complex (b + z) (b + z))
  pot : Option (BallMat .complex (b + z) (b + z))
  yg : Option (BallMat .complex (b + z) (b + z))
  yg_port : Option (BallMat .complex (b + z) (b + z))
  xpot : Option (BallMat .complex (b + z) (b + z))
  own : Option (BallMat .complex r (b + z))
  row_freq : Option (BallMat .complex r (b + z))

end own_terms

section xk_constant

variable (P : Places n J)

/-! ## `_CellFormPart2.xk_constant` (lines 457-490) -/

/-- `A = max(a_s^2, (a_s + 2 a_om)^2)`, line 477. -/
def curlA (a_s a_om : ℚ) : ℚ := max (a_s ^ 2) ((a_s + 2 * a_om) ^ 2)

/-- `r_step(k)`, lines 469-473: `h^2/4 * k^2/(4k^2 - 1)`, and 0 on a cell at the axis. -/
def rstep (axis : Bool) (h : ℚ) (k : ℕ) : ℚ := if axis then 0 else h ^ 2 / 4 * ((k : ℚ) ^ 2 / (4 * (k : ℚ) ^ 2 - 1))

theorem rstep_nonneg (axis : Bool) (h : ℚ) (k : ℕ) : 0 ≤ rstep axis h k := by
  unfold rstep
  split_ifs
  · exact le_rfl
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have : (1 : ℚ) ≤ k := by exact_mod_cast hk
  exact mul_nonneg (by positivity) (div_nonneg (sq_nonneg _) (by nlinarith))

/-- The rows of `S` with degree `Q` in `r`: `a (Q+1)^2 + Q (Q+1) + l`. -/
def topS (Q : ℕ) (t : Fin (9 * (Q + 1))) : Fin (9 * nS Q) :=
  finProdFinEquiv ((finProdFinEquiv.symm t).1, finProdFinEquiv (Fin.last Q, (finProdFinEquiv.symm t).2))

/-- The rows of `V` with degree `Q - 1` in `r`: `a Q^2 + (Q-1) Q + l`. -/
def topV (Q : ℕ) (t : Fin (3 * Q)) : Fin (3 * nV Q) :=
  finProdFinEquiv ((finProdFinEquiv.symm t).1, finProdFinEquiv
    (⟨Q - 1, by have := (finProdFinEquiv.symm t).2.isLt; omega⟩, (finProdFinEquiv.symm t).2))

/-- The numbers that the function reads, exact. `h = r2 - r1` (the difference of the doubles is exact,
`cells/suprema.py:199-201`), `axis` is `r1 = 0`. -/
structure XkNums where
  a_s : ℚ
  a_om : ℚ
  a_v : ℚ
  beta_s : ℚ
  beta_v : ℚ
  h : ℚ
  axis : Bool

/-- `20 A c(Q+1) / beta_s`. -/
def XkNums.fs (p : XkNums) (Q : ℕ) : ℚ := 20 * curlA p.a_s p.a_om * rstep p.axis p.h (Q + 1) / p.beta_s

/-- `20 a_v^2 c(Q) / beta_v`. -/
def XkNums.fv (p : XkNums) (Q : ℕ) : ℚ := 20 * p.a_v ^ 2 * rstep p.axis p.h Q / p.beta_v

/-- The exact rows of degree `Q`, columns of `(ξ, x)`. -/
def xsX (j : Fin J) (Q : ℕ) (Sx : Matrix (Fin (9 * nS Q)) (Fin (d j + P.z j)) ℂ) :
    Matrix (Fin (9 * (Q + 1))) (Fin (P.z j)) ℂ := Sx.submatrix (topS Q) (Fin.natAdd (d j))

def xvX (j : Fin J) (Q : ℕ) (Vx : Matrix (Fin (3 * nV Q)) (Fin (d j + P.z j)) ℂ) :
    Matrix (Fin (3 * Q)) (Fin (P.z j)) ℂ := Vx.submatrix (topV Q) (Fin.natAdd (d j))

/-- The exact term of `xk_constant`. -/
noncomputable def xkTerm (j : Fin J) (Q : ℕ) (p : XkNums) (Sx : Matrix (Fin (9 * nS Q)) (Fin (d j + P.z j)) ℂ)
    (Vx : Matrix (Fin (3 * nV Q)) (Fin (d j + P.z j)) ℂ) : Form n J d :=
  gramTerm (P.x j) (p.fs Q) (xsX P j Q Sx) + gramTerm (P.x j) (p.fv Q) (xvX P j Q Vx)

theorem herm_xkTerm (j : Fin J) (Q : ℕ) (p : XkNums) (Sx : Matrix (Fin (9 * nS Q)) (Fin (d j + P.z j)) ℂ)
    (Vx : Matrix (Fin (3 * nV Q)) (Fin (d j + P.z j)) ℂ) : Herm (xkTerm P j Q p Sx Vx) :=
  (herm_gramTerm _ _ _).add (herm_gramTerm _ _ _)

theorem value_xkTerm (j : Fin J) (Q : ℕ) (p : XkNums) (Sx : Matrix (Fin (9 * nS Q)) (Fin (d j + P.z j)) ℂ)
    (Vx : Matrix (Fin (3 * nV Q)) (Fin (d j + P.z j)) ℂ) (v : Fin n → ℂ) (y : ∀ j, Fin (d j) → ℂ) :
    (xkTerm P j Q p Sx Vx).value v y =
      -((p.fs Q : ℝ) * sq (xsX P j Q Sx *ᵥ (v ∘ P.x j)) + (p.fv Q : ℝ) * sq (xvX P j Q Vx *ᵥ (v ∘ P.x j))) := by
  rw [xkTerm, value_add, value_gramTerm, value_gramTerm]
  ring

end xk_constant

section legendre

open Polynomial

/-! ### What the term of `xk_constant` bounds: the factor `c(k)` and the curl -/

/-- The Legendre polynomial of degree `N`, orthonormal on `[r1, r2]` for the weight 1. -/
noncomputable def legPoly (r1 r2 : ℝ) (N : ℕ) : ℝ[X] :=
  C (Real.sqrt ((2 * N + 1) / (r2 - r1))) * ((shiftedLegendre N).map (Int.castRingHom ℝ)).comp
    (C (-(1 / (r2 - r1))) * X + C (r2 / (r2 - r1)))

/-- It is the polynomial `onBasis` of `Common/Cells.lean`. -/
theorem legPoly_eval {r1 r2 : ℝ} (h : r1 < r2) (N : ℕ) (x : ℝ) :
    (legPoly r1 r2 N).eval x = Cells.onBasis r1 r2 N x := by
  have hh : r2 - r1 ≠ 0 := sub_ne_zero.2 h.ne'
  unfold legPoly Cells.onBasis Cells.legendre
  rw [eval_mul, eval_C, eval_comp, aeval_def, eval_map]
  have arg : (C (-(1 / (r2 - r1))) * X + C (r2 / (r2 - r1))).eval x = (1 - (2 * x - r1 - r2) / (r2 - r1)) / 2 := by
    simp only [eval_add, eval_mul, eval_C, eval_X]
    field_simp
    ring
  rw [arg]
  rfl

private lemma legPoly_data {r1 r2 : ℝ} (h : r1 < r2) (N : ℕ) :
    (legPoly r1 r2 N).natDegree = N ∧
      (legPoly r1 r2 N).leadingCoeff = Real.sqrt ((2 * N + 1) / (r2 - r1)) * N.centralBinom / (r2 - r1) ^ N := by
  have hh : 0 < r2 - r1 := sub_pos.2 h
  have ha : -(1 / (r2 - r1)) ≠ 0 := neg_ne_zero.2 (one_div_ne_zero hh.ne')
  have inj : Function.Injective (Int.castRingHom ℝ) := Int.cast_injective
  have s : Real.sqrt ((2 * N + 1) / (r2 - r1)) ≠ 0 := (Real.sqrt_pos.2 (div_pos (by positivity) hh)).ne'
  have qd := natDegree_linear (b := r2 / (r2 - r1)) ha
  have pd : ((shiftedLegendre N).map (Int.castRingHom ℝ)).natDegree = N := by
    rw [natDegree_map_eq_of_injective inj, natDegree_shiftedLegendre]
  refine ⟨?_, ?_⟩
  · unfold legPoly
    rw [natDegree_C_mul s, natDegree_comp, pd, qd, mul_one]
  · unfold legPoly
    rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_comp (by rw [qd]; exact one_ne_zero),
      leadingCoeff_linear ha, pd, leadingCoeff_map_of_injective inj, leadingCoeff, natDegree_shiftedLegendre,
      coeff_shiftedLegendre, Nat.choose_self, Nat.centralBinom_eq_two_mul_choose, two_mul]
    have e : ((-1 : ℝ) ^ N) * (-(1 / (r2 - r1))) ^ N = 1 / (r2 - r1) ^ N := by
      rw [← mul_pow, neg_one_mul, neg_neg, div_pow, one_pow]
    simp only [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast, Nat.cast_one,
      mul_one]
    rw [div_eq_mul_one_div (_ * _), ← e]
    ring

private lemma legPoly_lead_ne {r1 r2 : ℝ} (h : r1 < r2) (N : ℕ) : (legPoly r1 r2 N).leadingCoeff ≠ 0 := by
  have hh : 0 < r2 - r1 := sub_pos.2 h
  rw [(legPoly_data h N).2]
  have s : 0 < Real.sqrt ((2 * N + 1) / (r2 - r1)) := Real.sqrt_pos.2 (div_pos (by positivity) hh)
  have c : (0 : ℝ) < N.centralBinom := by exact_mod_cast N.centralBinom_pos
  exact (div_pos (mul_pos s c) (pow_pos hh _)).ne'

/-- `c(N+1) = h^2/4 (N+1)^2 / (4 (N+1)^2 - 1)`. -/
noncomputable def cstep (h : ℝ) (N : ℕ) : ℝ := h ^ 2 / 4 * (((N : ℝ) + 1) ^ 2 / (4 * ((N : ℝ) + 1) ^ 2 - 1))

theorem cstep_eq_rstep (h : ℚ) (N : ℕ) : cstep h N = (rstep false h (N + 1) : ℝ) := by
  unfold cstep rstep
  rw [if_neg (by decide)]
  push_cast; rfl

private lemma sqrt_cstep {h : ℝ} (hh : 0 ≤ h) (N : ℕ) :
    Real.sqrt (cstep h N) =
      h / 2 * (((N : ℝ) + 1) / (Real.sqrt (2 * N + 1) * Real.sqrt (2 * N + 3))) := by
  have a := Real.sq_sqrt (show (0 : ℝ) ≤ 2 * N + 1 by positivity)
  have b := Real.sq_sqrt (show (0 : ℝ) ≤ 2 * N + 3 by positivity)
  have e : cstep h N = (h / 2 * (((N : ℝ) + 1) / (Real.sqrt (2 * N + 1) * Real.sqrt (2 * N + 3)))) ^ 2 := by
    unfold cstep
    rw [mul_pow, div_pow (((N : ℝ) + 1)), mul_pow (Real.sqrt _), a, b]
    congr 1
    · ring
    · congr 1; ring
  rw [e, Real.sqrt_sq]
  exact mul_nonneg (by linarith) (div_nonneg (by positivity)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

/-- The leading coefficients: `sqrt(c(N+1)) lead(b_(N+1)) = lead(b_N)`. -/
private lemma legPoly_ratio {r1 r2 : ℝ} (h : r1 < r2) (N : ℕ) :
    Real.sqrt (cstep (r2 - r1) N) * (legPoly r1 r2 (N + 1)).leadingCoeff = (legPoly r1 r2 N).leadingCoeff := by
  have hh : 0 < r2 - r1 := sub_pos.2 h
  rw [sqrt_cstep hh.le, (legPoly_data h _).2, (legPoly_data h _).2]
  have cb : ((N + 1).centralBinom : ℝ) = 2 * (2 * N + 1) * N.centralBinom / (N + 1) := by
    rw [eq_div_iff (by positivity), mul_comm]
    exact_mod_cast Nat.succ_mul_centralBinom_succ N
  have e3 : (2 * ((N + 1 : ℕ) : ℝ) + 1) = 2 * N + 3 := by push_cast; ring
  rw [e3, cb, Real.sqrt_div' _ hh.le, Real.sqrt_div' _ hh.le, pow_succ]
  have a := Real.sq_sqrt (show (0 : ℝ) ≤ 2 * N + 1 by positivity)
  have a0 : 0 < Real.sqrt (2 * N + 1) := Real.sqrt_pos.2 (by positivity)
  have b0 : 0 < Real.sqrt (2 * N + 3) := Real.sqrt_pos.2 (by positivity)
  have w0 : 0 < Real.sqrt (r2 - r1) := Real.sqrt_pos.2 hh
  have n0 : (0 : ℝ) < N + 1 := by positivity
  generalize Real.sqrt (2 * N + 1) = sa at a a0 ⊢
  generalize Real.sqrt (2 * N + 3) = sb at b0 ⊢
  generalize Real.sqrt (r2 - r1) = w at w0 ⊢
  rw [← a]
  have : (r2 - r1) ^ N ≠ 0 := (pow_pos hh _).ne'
  field_simp

/-- `x b_N = sqrt(c(N+1)) b_(N+1) + (degree ≤ N)`. -/
private lemma legPoly_shift {r1 r2 : ℝ} (h : r1 < r2) (N : ℕ) :
    (X * legPoly r1 r2 N - C (Real.sqrt (cstep (r2 - r1) N)) * legPoly r1 r2 (N + 1)).natDegree ≤ N := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro m hm
  have d0 := (legPoly_data h N).1
  have d1 := (legPoly_data h (N + 1)).1
  rw [coeff_sub, coeff_C_mul]
  rcases (Nat.succ_le_of_lt hm).eq_or_lt with e | e
  · subst e
    rw [Nat.succ_eq_add_one, coeff_X_mul]
    have l0 : (legPoly r1 r2 N).coeff N = (legPoly r1 r2 N).leadingCoeff := by rw [leadingCoeff, d0]
    have l1 : (legPoly r1 r2 (N + 1)).coeff (N + 1) = (legPoly r1 r2 (N + 1)).leadingCoeff := by
      rw [leadingCoeff, d1]
    rw [l0, l1, legPoly_ratio h, sub_self]
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [coeff_X_mul, coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega), mul_zero,
      sub_zero]

private lemma integrable_eval (g : ℝ[X]) (r1 r2 : ℝ) :
    IntervalIntegrable (fun x => g.eval x) MeasureTheory.volume r1 r2 := g.continuous.intervalIntegrable _ _

/-- The orthonormality of the Legendre polynomials up to degree `M` (classical; a named library fact). -/
def LegOrtho (r1 r2 : ℝ) (M : ℕ) : Prop :=
  ∀ i ≤ M, ∀ j ≤ M, (∫ x in r1..r2, (legPoly r1 r2 i * legPoly r1 r2 j).eval x) = if i = j then 1 else 0

private lemma orth_low {r1 r2 : ℝ} (h : r1 < r2) {M k : ℕ} (orth : LegOrtho r1 r2 M) (hk : k ≤ M) :
    ∀ N < k, ∀ g : ℝ[X], g.natDegree ≤ N → (∫ x in r1..r2, (g * legPoly r1 r2 k).eval x) = 0 := by
  have step : ∀ (N : ℕ), N < k → ∀ (g : ℝ[X]) (t : ℝ), (∫ x in r1..r2, ((g - C t * legPoly r1 r2 N) *
      legPoly r1 r2 k).eval x) = 0 → (∫ x in r1..r2, (g * legPoly r1 r2 k).eval x) = 0 := by
    intro N hN g t h0
    have e : ∀ x, (g * legPoly r1 r2 k).eval x = ((g - C t * legPoly r1 r2 N) * legPoly r1 r2 k).eval x +
        t * (legPoly r1 r2 N * legPoly r1 r2 k).eval x := fun x => by
      simp only [eval_mul, eval_sub, eval_C]; ring
    simp_rw [e]
    rw [intervalIntegral.integral_add (integrable_eval _ _ _) ((integrable_eval _ _ _).const_mul t),
      intervalIntegral.integral_const_mul, h0, orth N (by omega) k hk, if_neg hN.ne, mul_zero, add_zero]
  have top : ∀ (N : ℕ) (g : ℝ[X]), g.natDegree ≤ N →
      (g - C (g.coeff N / (legPoly r1 r2 N).leadingCoeff) * legPoly r1 r2 N).coeff N = 0 := by
    intro N g _
    have l : (legPoly r1 r2 N).coeff N = (legPoly r1 r2 N).leadingCoeff := by
      rw [leadingCoeff, (legPoly_data h N).1]
    rw [coeff_sub, coeff_C_mul, l, div_mul_cancel₀ _ (legPoly_lead_ne h N), sub_self]
  have low : ∀ (N : ℕ) (g : ℝ[X]), g.natDegree ≤ N → ∀ m, N < m →
      (g - C (g.coeff N / (legPoly r1 r2 N).leadingCoeff) * legPoly r1 r2 N).coeff m = 0 := by
    intro N g hg m hm
    have z1 : g.coeff m = 0 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hg hm)
    have z2 : (legPoly r1 r2 N).coeff m = 0 :=
      coeff_eq_zero_of_natDegree_lt (by rw [(legPoly_data h N).1]; exact hm)
    rw [coeff_sub, coeff_C_mul, z1, z2, mul_zero, sub_zero]
  intro N
  induction N with
  | zero =>
    intro hN g hg
    refine step 0 hN g (g.coeff 0 / (legPoly r1 r2 0).leadingCoeff) ?_
    have z : g - C (g.coeff 0 / (legPoly r1 r2 0).leadingCoeff) * legPoly r1 r2 0 = 0 := by
      ext m
      rw [coeff_zero]
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact top 0 g hg
      · exact low 0 g hg m hm
    simp [z]
  | succ N ih =>
    intro hN g hg
    refine step (N + 1) hN g (g.coeff (N + 1) / (legPoly r1 r2 (N + 1)).leadingCoeff) (ih (by omega) _ ?_)
    rw [natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rcases (Nat.succ_le_of_lt hm).eq_or_lt with e | e
    · subst e; exact top (N + 1) g hg
    · exact low (N + 1) g hg m e

/-- `∫ x b_j b_k`: the entry `(k, j)` of the multiplication by `r`. -/
noncomputable def mom (r1 r2 : ℝ) (k j : ℕ) : ℝ := ∫ x in r1..r2, x * (legPoly r1 r2 j).eval x * (legPoly r1 r2 k).eval x

private lemma mom_high {r1 r2 : ℝ} (h : r1 < r2) {M N k j : ℕ} (orth : LegOrtho r1 r2 M) (hNM : N + 1 ≤ M)
    (hk : N < k) (hkM : k ≤ M) (hj : j ≤ N) :
    mom r1 r2 k j = if j = N ∧ k = N + 1 then Real.sqrt (cstep (r2 - r1) N) else 0 := by
  have e : mom r1 r2 k j = ∫ x in r1..r2, ((X * legPoly r1 r2 j) * legPoly r1 r2 k).eval x := by
    unfold mom; simp only [eval_mul, eval_X]
  rw [e]
  rcases hj.eq_or_lt with rfl | hj
  · set κ := Real.sqrt (cstep (r2 - r1) j) with hκ
    have split : ∀ x, ((X * legPoly r1 r2 j) * legPoly r1 r2 k).eval x =
        ((X * legPoly r1 r2 j - C κ * legPoly r1 r2 (j + 1)) * legPoly r1 r2 k).eval x +
          κ * (legPoly r1 r2 (j + 1) * legPoly r1 r2 k).eval x := fun x => by
      simp only [eval_mul, eval_sub, eval_C]; ring
    simp_rw [split]
    rw [intervalIntegral.integral_add (integrable_eval _ _ _) ((integrable_eval _ _ _).const_mul κ),
      intervalIntegral.integral_const_mul, orth_low h orth hkM j hk _ (legPoly_shift h j),
      orth (j + 1) hNM k hkM, zero_add]
    by_cases hk1 : k = j + 1
    · subst hk1; simp
    · rw [if_neg (Ne.symm hk1), mul_zero, if_neg]
      exact fun c => hk1 c.2
  · rw [if_neg (fun c => hj.ne c.1)]
    refine orth_low h orth hkM N hk _ ?_
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X, (legPoly_data h j).1]
    omega

/-- The square of the coefficients of degrees `N < k ≤ M` of `r u`, `u = Σ_(j ≤ N) α_j b_j`: the norm of
`(1 - P_N) (r u)`. -/
noncomputable def tailSq (r1 r2 : ℝ) (N M : ℕ) (α : Fin (N + 1) → ℂ) : ℝ :=
  ∑ k ∈ Finset.Ioc N M, Complex.normSq (∑ j : Fin (N + 1), (mom r1 r2 k j : ℂ) * α j)

/-- **The factor `c(N+1)`:** `‖(1 - P_N)(r u)‖^2 = c(N+1) |top coefficient of u|^2`. -/
theorem tailSq_eq {r1 r2 : ℝ} (h : r1 < r2) {M N : ℕ} (orth : LegOrtho r1 r2 M) (hNM : N + 1 ≤ M)
    (α : Fin (N + 1) → ℂ) : tailSq r1 r2 N M α = cstep (r2 - r1) N * Complex.normSq (α (Fin.last N)) := by
  have inner : ∀ k ∈ Finset.Ioc N M, (∑ j : Fin (N + 1), (mom r1 r2 k j : ℂ) * α j) =
      if k = N + 1 then (Real.sqrt (cstep (r2 - r1) N) : ℂ) * α (Fin.last N) else 0 := by
    intro k hk
    rw [Finset.mem_Ioc] at hk
    rw [Finset.sum_eq_single (Fin.last N)]
    · rw [mom_high h orth hNM hk.1 hk.2 (by simp), Fin.val_last]
      by_cases hk1 : k = N + 1
      · rw [if_pos ⟨rfl, hk1⟩, if_pos hk1]
      · rw [if_neg (fun c => hk1 c.2), if_neg hk1, Complex.ofReal_zero, zero_mul]
    · intro j _ hj
      have : (j : ℕ) ≠ N := fun c => hj (Fin.ext (by simpa using c))
      rw [mom_high h orth hNM hk.1 hk.2 (by omega), if_neg (fun c => this c.1), Complex.ofReal_zero, zero_mul]
    · simp
  have c0 : 0 ≤ cstep (r2 - r1) N := by
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    exact mul_nonneg (by positivity) (div_nonneg (sq_nonneg _) (by nlinarith))
  unfold tailSq
  rw [Finset.sum_congr rfl fun k hk => by rw [inner k hk], Finset.sum_eq_single (N + 1)]
  · rw [if_pos rfl, Complex.normSq_mul, Complex.normSq_ofReal, Real.mul_self_sqrt c0]
  · intro k _ hk; rw [if_neg hk, map_zero]
  · intro hk
    exact absurd (Finset.mem_Ioc.2 ⟨Nat.lt_succ_self N, hNM⟩) hk

end legendre

/-- `|(a + b C*C) s|^2 ≤ max(a^2, (a + 2b)^2) |s|^2`: `C*C` has the eigenvalues 0 and 2. -/
theorem curl_bound (a b : ℝ) (u : Fin 9 → ℂ) :
    sq ((a : ℂ) • u + (b : ℂ) • (curlMatᴴ *ᵥ (curlMat *ᵥ u))) ≤ max (a ^ 2) ((a + 2 * b) ^ 2) * sq u := by
  set w := curlMat *ᵥ u with hw
  set z := curlMatᴴ *ᵥ w with hz
  have uz : (star u ⬝ᵥ z).re = sq w := by
    rw [hz, dot_conjTranspose, ← hw, Complex.star_def, Complex.conj_re, re_dot_self]
  have zz : sq z = 2 * sq w := by
    rw [← re_dot_self z, hz, ← dot_gram, Matrix.conjTranspose_conjTranspose, curlMat_mul_adjoint,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, re_dot_self]
  have cross : ∀ s t : ℝ, (star ((s : ℂ) • u) ⬝ᵥ ((t : ℂ) • z)).re = s * t * sq w := by
    intro s t
    rw [star_smul, smul_dotProduct, dotProduct_smul, Complex.star_def, Complex.conj_ofReal, smul_eq_mul,
      smul_eq_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul, uz]
    ring
  have wle : sq w ≤ 2 * sq u := by
    have h0 := sq_nonneg' (((2 : ℝ) : ℂ) • u + ((-1 : ℝ) : ℂ) • z)
    rw [sq_add, sq_rsmul, sq_rsmul, cross, zz] at h0
    nlinarith
  have w0 := sq_nonneg' w
  have u0 := sq_nonneg' u
  rw [sq_add, sq_rsmul, sq_rsmul, cross, zz]
  have m1 := le_max_left (a ^ 2) ((a + 2 * b) ^ 2)
  have m2 := le_max_right (a ^ 2) ((a + 2 * b) ^ 2)
  rcases le_total 0 (2 * a * b + 2 * b ^ 2) with s | s
  · have := mul_le_mul_of_nonneg_left wle s
    nlinarith [mul_le_mul_of_nonneg_right m2 u0]
  · have := mul_nonpos_of_nonpos_of_nonneg s w0
    nlinarith [mul_le_mul_of_nonneg_right m1 u0]

private lemma sum_split {β : Type} [AddCommMonoid β] {a b : ℕ} (f : Fin (a * b) → β) :
    ∑ t, f t = ∑ i : Fin a, ∑ j : Fin b, f (finProdFinEquiv (i, j)) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]

/-- **What `xk_constant` subtracts is at least what the page asks for.** Off the axis, with `h = r2 - r1`,
`Q = m + 1`, `M ≥ Q + 1`: `S x` and `V x` are the coefficients of the strain and the velocity of the `x`-part,
`(e, (j, l))` for entry `e`, degree `j` in `r`, degree `l` in `z`. Then
`20 A c(Q+1)/beta_s |top S x|^2 + 20 a_v^2 c(Q)/beta_v |top V x|^2` is at least
`(20/beta_s) ‖(1 - P_Q) r (a_s + a_om C*C) s‖^2 + (20/beta_v) a_v^2 ‖(1 - P_(Q-1)) r v‖^2`.
The norms are sums over the entries and the degrees in `z` of `tailSq`. On the axis `r` is replaced by 1 and both
sides are 0. -/
theorem _CellFormPart2.xk_constant.tail_bound (p : XkNums) (m M : ℕ) {r1 r2 : ℝ} (lt : r1 < r2)
    (off : p.axis = false) (hh : (p.h : ℝ) = r2 - r1) (bs : 0 < p.beta_s) (bv : 0 < p.beta_v)
    (orth : LegOrtho r1 r2 M) (hM : m + 2 ≤ M) (s : Fin (9 * nS (m + 1)) → ℂ) (w : Fin (3 * nV (m + 1)) → ℂ) :
    (20 / p.beta_s : ℝ) * (∑ e : Fin 9, ∑ l : Fin (m + 1 + 1), tailSq r1 r2 (m + 1) M fun j =>
        (p.a_s : ℂ) * s (finProdFinEquiv (e, finProdFinEquiv (j, l))) +
          (p.a_om : ℂ) * (curlMatᴴ *ᵥ (curlMat *ᵥ fun e' => s (finProdFinEquiv (e', finProdFinEquiv (j, l))))) e) +
      (20 / p.beta_v : ℝ) * (p.a_v : ℝ) ^ 2 * (∑ c : Fin 3, ∑ l : Fin (m + 1), tailSq r1 r2 m M fun j =>
        w (finProdFinEquiv (c, finProdFinEquiv (j, l)))) ≤
    (p.fs (m + 1) : ℝ) * sq (s ∘ topS (m + 1)) + (p.fv (m + 1) : ℝ) * sq (w ∘ topV (m + 1)) := by
  have cs : ∀ N, cstep (r2 - r1) N = (rstep p.axis p.h (N + 1) : ℝ) := fun N => by
    rw [← hh, cstep_eq_rstep, off]
  set u : Fin (m + 1 + 1) → Fin 9 → ℂ := fun l e => s (finProdFinEquiv (e, finProdFinEquiv (Fin.last (m + 1), l)))
    with hu
  have S1 : (∑ e : Fin 9, ∑ l : Fin (m + 1 + 1), tailSq r1 r2 (m + 1) M fun j =>
        (p.a_s : ℂ) * s (finProdFinEquiv (e, finProdFinEquiv (j, l))) +
          (p.a_om : ℂ) * (curlMatᴴ *ᵥ (curlMat *ᵥ fun e' => s (finProdFinEquiv (e', finProdFinEquiv (j, l))))) e) =
      cstep (r2 - r1) (m + 1) * ∑ l, sq (((p.a_s : ℝ) : ℂ) • u l + ((p.a_om : ℝ) : ℂ) • (curlMatᴴ *ᵥ (curlMat *ᵥ u l))) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold sq
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [tailSq_eq lt orth (by omega)]
    simp [hu, Complex.ofReal_ratCast]
  have S2 : (∑ e, sq (u e)) = sq (s ∘ topS (m + 1)) := by
    unfold sq topS
    rw [sum_split (a := 9) (b := m + 1 + 1), Finset.sum_comm (s := Finset.univ (α := Fin 9))]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun e _ => by
      simp only [hu, Function.comp, Equiv.symm_apply_apply]
  have V : (∑ c : Fin 3, ∑ l : Fin (m + 1), tailSq r1 r2 m M fun j =>
      w (finProdFinEquiv (c, finProdFinEquiv (j, l)))) = cstep (r2 - r1) m * sq (w ∘ topV (m + 1)) := by
    unfold sq topV
    rw [sum_split (a := 3) (b := m + 1), Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [tailSq_eq lt orth (by omega)]
    simp only [Function.comp, Equiv.symm_apply_apply]
    rfl
  have bound : (∑ l, sq (((p.a_s : ℝ) : ℂ) • u l + ((p.a_om : ℝ) : ℂ) • (curlMatᴴ *ᵥ (curlMat *ᵥ u l)))) ≤
      (curlA p.a_s p.a_om : ℝ) * sq (s ∘ topS (m + 1)) := by
    rw [← S2, Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    have := curl_bound (p.a_s : ℝ) (p.a_om : ℝ) (u l)
    have e : (curlA p.a_s p.a_om : ℝ) = max ((p.a_s : ℝ) ^ 2) (((p.a_s : ℝ) + 2 * (p.a_om : ℝ)) ^ 2) := by
      unfold curlA
      rw [Rat.cast_max]
      push_cast; rfl
    rw [e]
    exact this
  have c0 : 0 ≤ cstep (r2 - r1) (m + 1) := by rw [cs]; exact_mod_cast rstep_nonneg _ _ _
  have b0 : (0 : ℝ) < p.beta_s := by exact_mod_cast bs
  have b1 : (0 : ℝ) < p.beta_v := by exact_mod_cast bv
  rw [S1, V]
  have first := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bound c0)
    (le_of_lt (div_pos (by norm_num : (0 : ℝ) < 20) b0))
  refine add_le_add (first.trans (le_of_eq ?_)) (le_of_eq ?_)
  · rw [cs]; unfold XkNums.fs; push_cast; ring
  · rw [cs]; unfold XkNums.fv; push_cast; ring

/-! ## `_CellFormPart3._xk_diagonal` (lines 692-853) -/

/-! ### Line 811-812: the coefficients rounded upwards -/

/-- The fraction rounded to a double, times the double `1 + 2^-51`, rounded (lines 811-812). -/
noncomputable def rounded_up (M : ArithModel) (c : ℚ) : Float64Val :=
  M.mul_rn (lit M (c : ℝ)) (lit M (1 + 2 ^ (-51 : ℤ)))

/-- The exact number that the ball of `rounded_up` is taken to enclose: its value, or `c` if it is not finite. -/
noncomputable def ctil (M : ArithModel) (c : ℚ) : ℝ :=
  open Classical in if (rounded_up M c).IsFin then (rounded_up M c).val else (c : ℝ)

private lemma factor_float : IsFloat64 (1 + 2 ^ (-51 : ℤ)) := by
  have e : (1 + 2 ^ (-51 : ℤ) : ℝ) = ((2 ^ 51 + 1 : ℤ) : ℝ) * 2 ^ (-51 : ℤ) := by
    norm_num
  rw [e]
  exact isFloat64_dyadic (by norm_num) (by norm_num) (by norm_num)

private lemma rounded_eq (M : ArithModel) (c : ℚ) (fin : (lit M (c : ℝ)).IsFin) :
    rounded_up M c = roundRNVal M.rn M.rn_mem (M.rn c * (1 + 2 ^ (-51 : ℤ))) := by
  have l1 : lit M (1 + 2 ^ (-51 : ℤ)) = Float64Val.finite (1 + 2 ^ (-51 : ℤ)) factor_float := by
    unfold lit roundRNVal
    have e := rn_of_isFloat64 M factor_float
    rw [dif_pos (by rw [e]; exact factor_float.2)]
    congr 1
  have l0 : ∃ h, lit M (c : ℝ) = Float64Val.finite (M.rn c) h := by
    unfold lit roundRNVal at fin ⊢
    split_ifs at fin ⊢ with h1 h2
    · exact ⟨⟨M.rn_mem _, h1⟩, rfl⟩
    · exact fin.elim
    · exact fin.elim
  obtain ⟨_, e0⟩ := l0
  unfold rounded_up
  rw [e0, l1, M.mul_rn_eq]
  rfl

/-- The product of line 812 is at least `c`, for `c = 0` or `c ≥ 2^-1023`. -/
theorem rn_up (M : ArithModel) {c : ℝ} (h : c = 0 ∨ 2 ^ (-1023 : ℤ) ≤ c) :
    c ≤ M.rn (M.rn c * (1 + 2 ^ (-51 : ℤ))) := by
  rcases h with rfl | h
  · rw [rn_zero, zero_mul, rn_zero]
  have c0 : 0 < c := lt_of_lt_of_le (by positivity) h
  have u4 : (2 ^ (-51 : ℤ) : ℝ) = 4 * u := by
    rw [u_eq, show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  have up := u_pos
  have u1 : u ≤ 1 / 10 := u_le.trans (by norm_num)
  by_cases big : (2 : ℝ) ^ (-1022 : ℤ) ≤ c
  · have r1 := rn_ge_of_normal M big
    have r2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ M.rn c :=
      le_rn_of_le M (isFloat64Unbounded_zpow (by norm_num)) big
    have r0 : 0 ≤ M.rn c := rn_nonneg M c0.le
    have y : (2 : ℝ) ^ (-1022 : ℤ) ≤ M.rn c * (1 + 2 ^ (-51 : ℤ)) := by
      refine r2.trans (le_mul_of_one_le_right r0 ?_)
      exact le_add_of_nonneg_right (by positivity)
    refine le_trans ?_ (rn_ge_of_normal M y)
    rw [u4]
    have a : c * ((1 - u) * (1 - u) * (1 + 4 * u)) ≤ (1 - u) * (M.rn c * (1 + 4 * u)) := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right r1 (by linarith : (0 : ℝ) ≤ 1 + 4 * u))
        (by linarith : (0 : ℝ) ≤ 1 - u)
      nlinarith [this]
    refine le_trans ?_ a
    refine le_mul_of_one_le_right c0.le ?_
    nlinarith [mul_pos up up, mul_nonneg (mul_nonneg up.le up.le) up.le]
  · rw [not_le] at big
    set η := etaMin with hη
    have η0 : 0 < η := etaMin_pos
    have e1022 : (2 : ℝ) ^ (-1022 : ℤ) = 2 ^ 52 * η := by
      rw [hη, etaMin_eq, show (2 : ℝ) ^ 52 = 2 ^ (52 : ℤ) by norm_num, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num
    have e1023 : (2 : ℝ) ^ (-1023 : ℤ) = 2 ^ 51 * η := by
      rw [hη, etaMin_eq, show (2 : ℝ) ^ 51 = 2 ^ (51 : ℤ) by norm_num, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num
    have half : |M.rn c - c| ≤ η / 2 := by
      set t := round (c / η) with ht
      have near : |c / η - t| ≤ 1 / 2 := abs_sub_round _
      have q0 : 0 ≤ c / η := (div_pos c0 η0).le
      have qlt : c / η < 2 ^ 52 := by rw [div_lt_iff₀ η0, ← e1022]; exact big
      have t_le : |t| ≤ 2 ^ 53 - 1 := by
        rw [abs_le] at near
        have a : (t : ℝ) ≤ 2 ^ 52 + 1 := by linarith [near.1]
        have b : (-1 : ℝ) ≤ t := by linarith [near.2]
        have a' : t ≤ 2 ^ 52 + 1 := by exact_mod_cast a
        have b' : (-1 : ℤ) ≤ t := by exact_mod_cast b
        rw [abs_le]; constructor <;> omega
      have flt : IsFloat64Unbounded ((t : ℝ) * η) := by
        rw [hη, etaMin_eq]
        exact isFloat64Unbounded_dyadic t_le le_rfl
      refine (M.rn_nearest c _ flt).trans ?_
      have e : (t : ℝ) * η - c = -((c / η - t) * η) := by field_simp; ring
      rw [e, abs_neg, abs_mul, abs_of_pos η0]
      calc |c / η - t| * η ≤ 1 / 2 * η := mul_le_mul_of_nonneg_right near η0.le
        _ = η / 2 := by ring
    obtain ⟨M', hM'⟩ := exists_int_mul_etaMin (M.rn_mem c)
    rw [← hη] at hM'
    rw [abs_le] at half
    have low : (2 ^ 51 : ℤ) ≤ M' := by
      have h1 : (2 ^ 51 - 1 / 2 : ℝ) * η ≤ (M' : ℝ) * η := by
        rw [← hM']
        have : 2 ^ 51 * η ≤ c := e1023 ▸ h
        linarith [half.1]
      have h2 := le_of_mul_le_mul_right h1 η0
      have h3 : ((2 ^ 51 - 1 : ℤ) : ℝ) < (M' : ℝ) := by push_cast; linarith
      have h4 : (2 ^ 51 - 1 : ℤ) < M' := by exact_mod_cast h3
      omega
    have high : M' ≤ 2 ^ 52 := by
      have h1 : M.rn c ≤ 2 ^ (-1022 : ℤ) := rn_le_of_le M (isFloat64Unbounded_zpow (by norm_num)) big.le
      rw [hM', e1022] at h1
      have h2 := le_of_mul_le_mul_right h1 η0
      exact_mod_cast h2
    have next : IsFloat64Unbounded (((M' + 1 : ℤ) : ℝ) * η) := by
      rw [hη, etaMin_eq]
      refine isFloat64Unbounded_dyadic ?_ le_rfl
      rw [abs_le]; constructor <;> omega
    have le : ((M' + 1 : ℤ) : ℝ) * η ≤ M.rn c * (1 + 2 ^ (-51 : ℤ)) := by
      have big' : (1 : ℝ) ≤ (M' : ℝ) * 2 ^ (-51 : ℤ) := by
        have : (2 ^ 51 : ℝ) ≤ (M' : ℝ) := by exact_mod_cast low
        calc (1 : ℝ) = 2 ^ 51 * 2 ^ (-51 : ℤ) := by
              rw [show (2 : ℝ) ^ 51 = 2 ^ (51 : ℤ) by norm_num, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
          _ ≤ _ := mul_le_mul_of_nonneg_right this (by positivity)
      rw [hM']
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right big' η0.le]
    have last : c ≤ ((M' + 1 : ℤ) : ℝ) * η := by
      have e : ((M' + 1 : ℤ) : ℝ) * η = (M' : ℝ) * η + η := by push_cast; ring
      have h1 := half.1
      have h2 : M.rn c = (M' : ℝ) * η := hM'
      rw [e, ← h2]
      linarith
    exact last.trans (le_rn_of_le M next le)

theorem ctil_zero (M : ArithModel) : ctil M 0 = 0 := by
  have z : (lit M ((0 : ℚ) : ℝ)).IsFin := by
    rw [Rat.cast_zero]; exact (lit_val M (by rw [abs_zero]; exact omegaMax_nonneg)).1
  have e : rounded_up M 0 = roundRNVal M.rn M.rn_mem 0 := by
    rw [rounded_eq M 0 z, Rat.cast_zero, rn_zero, zero_mul]
  have fin : (roundRNVal M.rn M.rn_mem 0).IsFin := by
    rw [roundRNVal_isFin_iff, rn_zero, abs_zero]; exact omegaMax_nonneg
  unfold ctil
  rw [e, if_pos fin, roundRNVal_val M fin, rn_zero]

/-- `c ≤ c̃`: the coefficient is not rounded downwards. -/
theorem le_ctil (M : ArithModel) {c : ℚ} (h : c = 0 ∨ (2 : ℝ) ^ (-1023 : ℤ) ≤ (c : ℝ)) :
    (c : ℝ) ≤ ctil M c := by
  unfold ctil
  split_ifs with f
  · have fin : (lit M (c : ℝ)).IsFin := by
      unfold rounded_up at f
      rw [M.mul_rn_eq] at f
      cases e : lit M (c : ℝ) with
      | finite x hx => trivial
      | _ =>
        rw [e] at f
        cases e2 : lit M (1 + 2 ^ (-51 : ℤ)) <;> rw [e2] at f <;> simp only [ieeeMul] at f <;>
          (try split_ifs at f) <;> exact f.elim
    rw [rounded_eq M c fin] at f ⊢
    rw [roundRNVal_val M f]
    exact rn_up M (h.imp (fun h => by rw [h, Rat.cast_zero]) id)
  · exact le_rfl

/-- The ball that `data` makes of the rounded coefficient encloses `c̃` (also if the product overflows). -/
theorem point_rounded (M : ArithModel) {c : ℚ} (fin : (lit M (c : ℝ)).IsFin) (c0 : 0 ≤ c) :
    (BallOf.point (k := .real) (rounded_up M c)).Encloses (ctil M c : ℂ) := by
  unfold ctil
  split_ifs with f
  · exact BallOf.point_encloses (k := .real) (rounded_up M c)
  · have c0' : (0 : ℝ) ≤ c := by exact_mod_cast c0
    have y0 : 0 ≤ M.rn c * (1 + 2 ^ (-51 : ℤ)) := mul_nonneg (rn_nonneg M c0') (by positivity)
    have inf : rounded_up M c = .posInf := by
      rw [rounded_eq M c fin] at f ⊢
      unfold roundRNVal at f ⊢
      split_ifs at f ⊢ with h1 h2
      · exact absurd trivial f
      · rfl
      · have : M.rn c * (1 + 2 ^ (-51 : ℤ)) = 0 := le_antisymm (not_lt.1 h2) y0
        rw [this, rn_zero, abs_zero] at h1
        exact absurd omegaMax_nonneg h1
    rw [inf]
    refine ⟨⟨nonNegOrInf_zero, ?_⟩, by simp⟩
    change NSOrbit.Rnd1b.WideValidReal ⟨.posInf, float64Zero, float64Zero⟩ (((c : ℝ) : ℂ)).re
    rw [Complex.ofReal_re]
    unfold float64Zero
    exact ⟨le_rfl, by simpa using c0'⟩

/-! ### Lines 770-787: the factors -/

/-- What `j + alpha` is: a mode of the form, a band mode `(n, Lam_s, Lam_v)` (`none` is "Lam_v is None"), or
neither. -/
inductive Target
  | mode (beta_s beta_v : ℚ)
  | band (n : ℤ) (LamS : ℚ) (LamV : Option ℚ)
  | neither

/-- `factors`, lines 770-787: `(c1, c2, c3)` with `eta = 1/4` and `f = 1/(r_low theta_B)`. -/
def factors (r_low theta : ℚ) (m : ℤ) (ws wv : ℚ) : Target → ℚ × ℚ × ℚ
  | .mode bs bv => (1 / (bs * ws), 1 / (4 * bv * wv), 0)
  | .neither => (0, 0, 0)
  | .band n Ls none =>
      (1 / (r_low * theta) * (1 + 1 / 4) / (Ls * ws), 0,
        1 / (r_low * theta) * (1 + 1 / (1 / 4)) / (4 * Ls * ((|n * m| : ℤ) - 1 : ℚ) ^ 2 * wv))
  | .band _ Ls (some Lv) => (1 / (r_low * theta) / (Ls * ws), 1 / (r_low * theta) / (4 * Lv * wv), 0)

/-- The second row of the table of the page: both factors are `5/4`. -/
theorem factors_none (r_low theta : ℚ) (m n : ℤ) (ws wv Ls : ℚ) :
    factors r_low theta m ws wv (.band n Ls none) =
      (5 / (4 * r_low * theta * Ls * ws), 0, 5 / (4 * r_low * theta * Ls * ((|n * m| : ℤ) - 1 : ℚ) ^ 2 * wv)) := by
  simp only [factors]
  generalize (((|n * m| : ℤ) : ℚ) - 1) = a
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · ring
  · ring

/-- The numbers of the target are positive; `|k| ≥ 2` where `Lam_v` is "none". -/
def Target.Pos (m : ℤ) : Target → Prop
  | .mode bs bv => 0 < bs ∧ 0 < bv
  | .band n Ls Lv => 0 < Ls ∧ (Lv = none → 2 ≤ |n * m|) ∧ ∀ x ∈ Lv, 0 < x
  | .neither => True

theorem factors_nonneg {r_low theta : ℚ} {m : ℤ} {ws wv : ℚ} {t : Target} (hr : 0 < r_low) (ht : 0 < theta)
    (h1 : 0 < ws) (h2 : 0 < wv) (pos : t.Pos m) :
    0 ≤ (factors r_low theta m ws wv t).1 ∧ 0 ≤ (factors r_low theta m ws wv t).2.1 ∧
      0 ≤ (factors r_low theta m ws wv t).2.2 := by
  cases t with
  | mode bs bv =>
    obtain ⟨b1, b2⟩ := pos
    exact ⟨by simp only [factors]; positivity, by simp only [factors]; positivity, le_rfl⟩
  | neither => exact ⟨le_rfl, le_rfl, le_rfl⟩
  | band n Ls Lv =>
    obtain ⟨l1, _, l3⟩ := pos
    cases Lv with
    | none => exact ⟨by simp only [factors]; positivity, le_rfl, by simp only [factors]; positivity⟩
    | some x =>
      have := l3 x rfl
      exact ⟨by simp only [factors]; positivity, by simp only [factors]; positivity, le_rfl⟩

/-! ### Lines 716-738: the Gram matrices of the tails -/

/-- The places `(j, l)` of the output degrees with `j ≥ N` or `l ≥ N`. -/
def tail (kr kz N : ℕ) : Finset (Fin (kr * kz)) :=
  Finset.univ.filter fun p => N ≤ ((finProdFinEquiv.symm p).1 : ℕ) ∨ N ≤ ((finProdFinEquiv.symm p).2 : ℕ)

/-- The places of `tail` in their order (lines 704-705). -/
def tailMap (kr kz N : ℕ) : Fin (tail kr kz N).card → Fin (kr * kz) := (tail kr kz N).orderEmbOfFin rfl

/-- These are all places of `tail`, each once: cutting to them applies `1 - P`. -/
theorem tailMap_spec (kr kz N : ℕ) :
    Function.Injective (tailMap kr kz N) ∧ Set.range (tailMap kr kz N) = tail kr kz N :=
  ⟨((tail kr kz N).orderEmbOfFin rfl).injective, Finset.range_orderEmbOfFin _ _⟩

/-- The outputs of `mult` for one harmonic: of `S` and of `G` with `x = 0`, and of `G` with `x = 1`. -/
structure Tails (k : Kind) (nf N : ℕ) where
  s : Fin 9 → BallMat k nf N
  g0 : Fin 9 → BallMat k nf N
  g1 : Fin 9 → BallMat k nf N

structure TailsX (nf N : ℕ) where
  s : Fin 9 → Matrix (Fin nf) (Fin N) ℂ
  g0 : Fin 9 → Matrix (Fin nf) (Fin N) ℂ
  g1 : Fin 9 → Matrix (Fin nf) (Fin N) ℂ

def Tails.Encloses {nf N : ℕ} (I : Tails k nf N) (X : TailsX nf N) : Prop :=
  (∀ g, EnclosesMat (I.s g) (X.s g)) ∧ (∀ g, EnclosesMat (I.g0 g) (X.g0 g)) ∧ (∀ g, EnclosesMat (I.g1 g) (X.g1 g))

/-- `curl_squared`: row `(s, t)`, column `(a, b)`, the number `CURL[a, s] CURL[b, t]`. -/
noncomputable def curlSqArr : Arr .real (9 * 9) 9 := fun st ab =>
  halfNum (2 * (curlZ (split3 ab).1 (finProdFinEquiv.symm st).1 * curlZ (split3 ab).2 (finProdFinEquiv.symm st).2))

noncomputable def curlSqMat : Matrix (Fin (9 * 9)) (Fin 9) ℂ := Matrix.of fun st ab =>
  (curlZ (split3 ab).1 (finProdFinEquiv.symm st).1 : ℂ) * (curlZ (split3 ab).2 (finProdFinEquiv.symm st).2 : ℂ)

private lemma curlSqArr_encloses : EnclosesMat (k := .real) (BallBackend.data (k := .real) curlSqArr) curlSqMat := by
  have b : ∀ (i : Fin 3) (s : Fin 9), |curlZ i s| ≤ 1 := by decide
  have h := data_half (fun (st : Fin (9 * 9)) (ab : Fin 9) =>
    2 * (curlZ (split3 ab).1 (finProdFinEquiv.symm st).1 * curlZ (split3 ab).2 (finProdFinEquiv.symm st).2))
    fun st ab => by
      rw [abs_mul, abs_mul]
      have := mul_le_mul (b (split3 ab).1 (finProdFinEquiv.symm st).1) (b (split3 ab).2 (finProdFinEquiv.symm st).2)
        (abs_nonneg _) zero_le_one
      have e : |(2 : ℤ)| = 2 := rfl
      rw [e]
      omega
  have e : (Matrix.of fun (st : Fin (9 * 9)) (ab : Fin 9) => ((2 * (curlZ (split3 ab).1 (finProdFinEquiv.symm st).1 *
      curlZ (split3 ab).2 (finProdFinEquiv.symm st).2) : ℤ) : ℂ) / 2) = curlSqMat := by
    funext st ab
    simp only [curlSqMat, Matrix.of_apply]
    push_cast; ring
  rwa [e] at h

/-- The exact `C = curl_squared S_a`, rows `(s, p)` with `p` in the tail, columns `(t, q)`. -/
noncomputable def cX {nf N t : ℕ} (ts : Fin t → Fin nf) (mS : Fin 9 → Matrix (Fin nf) (Fin N) ℂ) :
    Matrix (Fin (9 * t)) (Fin (9 * N)) ℂ :=
  Matrix.of fun r cc => ∑ g : Fin 9,
    ((curlZ (split3 g).1 (finProdFinEquiv.symm r).1 : ℂ) * (curlZ (split3 g).2 (finProdFinEquiv.symm cc).1 : ℂ)) *
      mS g (ts (finProdFinEquiv.symm r).2) (finProdFinEquiv.symm cc).2

/-- The entry `((s, p), (t, q))` of `C` is that of `C* S_a C`. -/
theorem cX_triple {nf N t : ℕ} (ts : Fin t → Fin nf) (mS : Fin 9 → Matrix (Fin nf) (Fin N) ℂ) (s s' : Fin 9)
    (i : Fin t) (q : Fin N) :
    cX ts mS (finProdFinEquiv (s, i)) (finProdFinEquiv (s', q)) =
      ∑ a : Fin 3, ∑ b : Fin 3, curlMatᴴ s a * mS (finProdFinEquiv (a, b) : Fin 9) (ts i) q * curlMat b s' := by
  have e : ∀ f : Fin 9 → ℂ, ∑ g, f g = ∑ a : Fin 3, ∑ b : Fin 3, f (finProdFinEquiv (a, b) : Fin 9) :=
    fun f => sum_split (a := 3) (b := 3) f
  simp only [cX, Matrix.of_apply, Equiv.symm_apply_apply]
  rw [e]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have g : split3 (finProdFinEquiv (a, b) : Fin 9) = (a, b) := finProdFinEquiv.symm_apply_apply (a, b)
  simp only [g, curlMat, Matrix.conjTranspose_apply, Matrix.of_apply, star_intCast]
  ring

/-- The exact `L_G` with the tail places and the low places: rows `(s, p)`, columns `(c, q)`. -/
noncomputable def lvX (Q : ℕ) {nf t : ℕ} (ts : Fin t → Fin nf) (mG : Fin 9 → Matrix (Fin nf) (Fin (nS Q)) ℂ) :
    Matrix (Fin (9 * t)) (Fin (3 * nV Q)) ℂ :=
  Matrix.of fun r cc => lgExact mG (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm cc).1
    (ts (finProdFinEquiv.symm r).2) (lowv Q (finProdFinEquiv.symm cc).2)

/-- `A_s = [-C* S_a C, 1/2 L_G]`. -/
noncomputable def asX (Q : ℕ) {nf t : ℕ} (ts : Fin t → Fin nf) (mS mG : Fin 9 → Matrix (Fin nf) (Fin (nS Q)) ℂ) :
    Matrix (Fin (9 * t)) (Fin (9 * nS Q + 3 * nV Q)) ℂ := hcatM (-(cX ts mS)) ((1 / 2 : ℂ) • lvX Q ts mG)

/-- `L_G^T` (no conjugate), rows `(c, p)`, columns `(s, q)`: the matrices `A_v` and `Y`. -/
noncomputable def ltX {nf N t : ℕ} (ts : Fin t → Fin nf) (mG : Fin 9 → Matrix (Fin nf) (Fin N) ℂ) :
    Matrix (Fin (3 * t)) (Fin (9 * N)) ℂ :=
  Matrix.of fun r cc => lgExact mG (finProdFinEquiv.symm cc).1 (finProdFinEquiv.symm r).1
    (ts (finProdFinEquiv.symm r).2) (finProdFinEquiv.symm cc).2

private lemma star_lgExact {N M : ℕ} (mG : Fin 9 → Matrix (Fin N) (Fin M) ℂ) (s : Fin 9) (c : Fin 3) (a : Fin N)
    (b : Fin M) : lgExact (fun g => conjM (mG g)) s c a b = star (lgExact mG s c a b) := by
  unfold lgExact
  rw [star_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  have : star (lgT g c s) = lgT g c s := by
    unfold lgT
    rw [star_div₀, star_intCast, star_ofNat]
  rw [star_mul', this]
  rfl

theorem asX_conj (Q : ℕ) {nf t : ℕ} (ts : Fin t → Fin nf) (mS mG : Fin 9 → Matrix (Fin nf) (Fin (nS Q)) ℂ) :
    asX Q ts (fun g => conjM (mS g)) (fun g => conjM (mG g)) = conjM (asX Q ts mS mG) := by
  ext r cc
  refine Fin.addCases (fun a => ?_) (fun b => ?_) cc
  · have : cX ts (fun g => conjM (mS g)) r a = star (cX ts mS r a) := by
      simp only [cX, Matrix.of_apply, star_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      simp only [conjM, Matrix.map_apply, star_mul', star_intCast]
    simp only [asX, hcatM, conjM, Matrix.of_apply, Matrix.map_apply, Fin.append_left, Matrix.neg_apply, star_neg]
    exact congrArg Neg.neg this
  · simp only [asX, hcatM, conjM, Matrix.of_apply, Matrix.map_apply, Fin.append_right, Matrix.smul_apply,
      smul_eq_mul, star_mul']
    have half : star (1 / 2 : ℂ) = 1 / 2 := by rw [star_div₀, star_one, star_ofNat]
    rw [half]
    congr 1
    exact star_lgExact _ _ _ _ _

theorem ltX_conj {nf N t : ℕ} (ts : Fin t → Fin nf) (mG : Fin 9 → Matrix (Fin nf) (Fin N) ℂ) :
    ltX ts (fun g => conjM (mG g)) = conjM (ltX ts mG) := by
  ext r cc
  exact star_lgExact _ _ _ _ _

/-- The three Gram matrices of one harmonic, `(A_s* A_s, A_v* A_v, Y* Y)`. -/
structure Grams (nv ns : ℕ) where
  s : BallMat .complex ns ns
  v : BallMat .complex nv nv
  y : BallMat .complex nv nv

/-- Lines 735-737: `Y* Y`, if a target of the second row of the table can occur. -/
noncomputable def _CellFormPart3._xk_diagonal.y_step (Q : ℕ) {nf tS : ℕ} (flag : Bool) (ts : Fin tS → Fin nf)
    (g1 : Fin 9 → BallMat k nf (nS Q)) : Prog (BallMat .complex (9 * nS Q) (9 * nS Q) × Bool) :=
  if flag then do
    let L1 ← calls.mm (BallBackend.data (k := .real) lgArr) (flat9 g1)
    let Y : BallMat (Kind.join .real k) (3 * tS) (9 * nS Q) := fun r cc =>
      L1.1 (finProdFinEquiv ((finProdFinEquiv.symm cc).1, (finProdFinEquiv.symm r).1))
        (finProdFinEquiv (ts (finProdFinEquiv.symm r).2, (finProdFinEquiv.symm cc).2))
    let G ← calls.hm (toC Y) (toC Y)
    pure (G.1, L1.2 || G.2)
  else pure ((fun _ _ => BallOf.unknown .complex), false)

/-- `tail_gram_matrices` on the card, lines 716-738. `flag` is `has_s_only_band`. -/
noncomputable def _CellFormPart3._xk_diagonal.tail_gram_matrices (Q : ℕ) {nf tS tV : ℕ} (flag : Bool)
    (ts : Fin tS → Fin nf) (tv : Fin tV → Fin nf) (I : Tails k nf (nS Q)) :
    Prog (Grams (9 * nS Q) (9 * nS Q + 3 * nV Q) × Bool) := do
  let C ← calls.mm (BallBackend.data (k := .real) curlSqArr)
    (fun (g : Fin 9) (c : Fin (tS * nS Q)) => I.s g (ts (finProdFinEquiv.symm c).1) (finProdFinEquiv.symm c).2)
  let Cv : BallMat (Kind.join .real k) (9 * tS) (9 * nS Q) := fun r cc =>
    C.1 (finProdFinEquiv ((finProdFinEquiv.symm r).1, (finProdFinEquiv.symm cc).1))
      (finProdFinEquiv ((finProdFinEquiv.symm r).2, (finProdFinEquiv.symm cc).2))
  let L0 ← calls.mm (BallBackend.data (k := .real) lgArr) (flat9 I.g0)
  let Lv : BallMat (Kind.join .real k) (9 * tS) (3 * nV Q) := fun r cc =>
    L0.1 (finProdFinEquiv ((finProdFinEquiv.symm r).1, (finProdFinEquiv.symm cc).1))
      (finProdFinEquiv (ts (finProdFinEquiv.symm r).2, lowv Q (finProdFinEquiv.symm cc).2))
  let half ← calls.scale (1 / 2) Lv
  let A := hcat (toC (negM Cv)) (toC half)
  let Av : BallMat (Kind.join .real k) (3 * tV) (9 * nS Q) := fun r cc =>
    L0.1 (finProdFinEquiv ((finProdFinEquiv.symm cc).1, (finProdFinEquiv.symm r).1))
      (finProdFinEquiv (tv (finProdFinEquiv.symm r).2, (finProdFinEquiv.symm cc).2))
  let Gs ← calls.hm A A
  let Gv ← calls.hm (toC Av) (toC Av)
  let Gy ← _CellFormPart3._xk_diagonal.y_step Q flag ts I.g1
  pure (⟨Gs.1, Gv.1, Gy.1⟩, C.2 || L0.2 || Gs.2 || Gv.2 || Gy.2)

lemma tail_grams_spec {Q nf tS tV : ℕ} {flag : Bool} {ts : Fin tS → Fin nf} {tv : Fin tV → Fin nf}
    {I : Tails k nf (nS Q)} {X : TailsX nf (nS Q)} (hI : I.Encloses X) {out}
    (h : out ∈ _CellFormPart3._xk_diagonal.tail_gram_matrices Q flag ts tv I) (fault : out.2 = false) :
    EnclosesMat out.1.s ((asX Q ts X.s X.g0)ᴴ * asX Q ts X.s X.g0) ∧
      EnclosesMat out.1.v ((ltX tv X.g0)ᴴ * ltX tv X.g0) ∧
      (flag = true → EnclosesMat out.1.y ((ltX ts X.g1)ᴴ * ltX ts X.g1)) := by
  simp only [_CellFormPart3._xk_diagonal.tail_gram_matrices, Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨C, hC, L0, hL0, half, hhalf, Gs, hGs, Gv, hGv, Gy, hGy, rfl⟩ := h
  simp only [Bool.or_eq_false_iff] at fault
  obtain ⟨⟨⟨⟨f1, f2⟩, f3⟩, f4⟩, f5⟩ := fault
  obtain ⟨hs, h0, h1⟩ := hI
  have eC := hC f1 _ (Matrix.of fun (g : Fin 9) (c : Fin (tS * nS Q)) =>
    X.s g (ts (finProdFinEquiv.symm c).1) (finProdFinEquiv.symm c).2) curlSqArr_encloses (fun g _ => hs g _ _)
  have eC' : EnclosesMat (k := Kind.join .real k) (fun (r : Fin (9 * tS)) (cc : Fin (9 * nS Q)) =>
      C.1 (finProdFinEquiv ((finProdFinEquiv.symm r).1, (finProdFinEquiv.symm cc).1))
        (finProdFinEquiv ((finProdFinEquiv.symm r).2, (finProdFinEquiv.symm cc).2))) (cX ts X.s) := by
    intro r cc
    have := eC (finProdFinEquiv ((finProdFinEquiv.symm r).1, (finProdFinEquiv.symm cc).1))
      (finProdFinEquiv ((finProdFinEquiv.symm r).2, (finProdFinEquiv.symm cc).2))
    simpa only [Matrix.mul_apply, curlSqMat, cX, Matrix.of_apply, Equiv.symm_apply_apply] using this
  have eL := hL0 f2 _ _ lgArr_encloses (flat9_encloses h0)
  have eLv : EnclosesMat (k := Kind.join .real k) (fun (r : Fin (9 * tS)) (cc : Fin (3 * nV Q)) =>
      L0.1 (finProdFinEquiv ((finProdFinEquiv.symm r).1, (finProdFinEquiv.symm cc).1))
        (finProdFinEquiv (ts (finProdFinEquiv.symm r).2, lowv Q (finProdFinEquiv.symm cc).2))) (lvX Q ts X.g0) := by
    intro r cc
    have := eL (finProdFinEquiv ((finProdFinEquiv.symm r).1, (finProdFinEquiv.symm cc).1))
      (finProdFinEquiv (ts (finProdFinEquiv.symm r).2, lowv Q (finProdFinEquiv.symm cc).2))
    rwa [lg_product] at this
  have ehalf := hhalf _ eLv
  have two : ((1 / 2 : ℚ) : ℂ) = 1 / 2 := by push_cast; ring
  rw [two] at ehalf
  have eA := hcat_encloses (toC_encloses (negM_encloses eC')) (toC_encloses ehalf)
  have eAv : EnclosesMat (k := Kind.join .real k) (fun (r : Fin (3 * tV)) (cc : Fin (9 * nS Q)) =>
      L0.1 (finProdFinEquiv ((finProdFinEquiv.symm cc).1, (finProdFinEquiv.symm r).1))
        (finProdFinEquiv (tv (finProdFinEquiv.symm r).2, (finProdFinEquiv.symm cc).2))) (ltX tv X.g0) := by
    intro r cc
    have := eL (finProdFinEquiv ((finProdFinEquiv.symm cc).1, (finProdFinEquiv.symm r).1))
      (finProdFinEquiv (tv (finProdFinEquiv.symm r).2, (finProdFinEquiv.symm cc).2))
    rwa [lg_product] at this
  refine ⟨hGs f3 _ _ eA eA, hGv f4 _ _ (toC_encloses eAv) (toC_encloses eAv), fun hf => ?_⟩
  unfold _CellFormPart3._xk_diagonal.y_step at hGy
  rw [if_pos hf] at hGy
  simp only [Prog.mem_bind, Prog.mem_pure] at hGy
  obtain ⟨L1, hL1, G, hG, rfl⟩ := hGy
  simp only [Bool.or_eq_false_iff] at f5
  have eL1 := hL1 f5.1 _ _ lgArr_encloses (flat9_encloses h1)
  have eY : EnclosesMat (k := Kind.join .real k) (fun (r : Fin (3 * tS)) (cc : Fin (9 * nS Q)) =>
      L1.1 (finProdFinEquiv ((finProdFinEquiv.symm cc).1, (finProdFinEquiv.symm r).1))
        (finProdFinEquiv (ts (finProdFinEquiv.symm r).2, (finProdFinEquiv.symm cc).2))) (ltX ts X.g1) := by
    intro r cc
    have := eL1 (finProdFinEquiv ((finProdFinEquiv.symm cc).1, (finProdFinEquiv.symm r).1))
      (finProdFinEquiv (ts (finProdFinEquiv.symm r).2, (finProdFinEquiv.symm cc).2))
    rwa [lg_product] at this
  exact hG f5.2 _ _ (toC_encloses eY) (toC_encloses eY)

lemma tail_grams_exists [CellCalls.Total] (Q : ℕ) {nf tS tV : ℕ} (flag : Bool) (ts : Fin tS → Fin nf) (tv : Fin tV → Fin nf)
    (I : Tails k nf (nS Q)) :
    ∃ out, out ∈ _CellFormPart3._xk_diagonal.tail_gram_matrices Q flag ts tv I ∧ out.2 = false := by
  unfold _CellFormPart3._xk_diagonal.tail_gram_matrices
  obtain ⟨C, hC⟩ := calls.mm.exists_result (BallBackend.data (k := .real) curlSqArr)
    (fun (g : Fin 9) (c : Fin (tS * nS Q)) => I.s g (ts (finProdFinEquiv.symm c).1) (finProdFinEquiv.symm c).2)
  obtain ⟨L0, hL0⟩ := calls.mm.exists_result (BallBackend.data (k := .real) lgArr) (flat9 I.g0)
  obtain ⟨half, hhalf⟩ := calls.scale.exists_result (1 / 2) (m := 9 * tS) (n := 3 * nV Q)
    (fun r cc => L0 (finProdFinEquiv ((finProdFinEquiv.symm r).1, (finProdFinEquiv.symm cc).1))
      (finProdFinEquiv (ts (finProdFinEquiv.symm r).2, lowv Q (finProdFinEquiv.symm cc).2)))
  set A := hcat (toC (negM fun (r : Fin (9 * tS)) (cc : Fin (9 * nS Q)) =>
    C (finProdFinEquiv ((finProdFinEquiv.symm r).1, (finProdFinEquiv.symm cc).1))
      (finProdFinEquiv ((finProdFinEquiv.symm r).2, (finProdFinEquiv.symm cc).2)))) (toC half) with hA
  obtain ⟨Gs, hGs⟩ := calls.hm.exists_result A A
  set Av := toC (fun (r : Fin (3 * tV)) (cc : Fin (9 * nS Q)) =>
    L0 (finProdFinEquiv ((finProdFinEquiv.symm cc).1, (finProdFinEquiv.symm r).1))
      (finProdFinEquiv (tv (finProdFinEquiv.symm r).2, (finProdFinEquiv.symm cc).2))) with hAv
  obtain ⟨Gv, hGv⟩ := calls.hm.exists_result Av Av
  have hGy : ∃ Gy, (Gy, false) ∈ _CellFormPart3._xk_diagonal.y_step Q flag ts I.g1 := by
    unfold _CellFormPart3._xk_diagonal.y_step
    cases flag
    · exact ⟨_, rfl⟩
    · obtain ⟨L1, hL1⟩ := calls.mm.exists_result (BallBackend.data (k := .real) lgArr) (flat9 I.g1)
      set Y := toC (fun (r : Fin (3 * tS)) (cc : Fin (9 * nS Q)) =>
        L1 (finProdFinEquiv ((finProdFinEquiv.symm cc).1, (finProdFinEquiv.symm r).1))
          (finProdFinEquiv (ts (finProdFinEquiv.symm r).2, (finProdFinEquiv.symm cc).2))) with hY
      obtain ⟨G, hG⟩ := calls.hm.exists_result Y Y
      exact ⟨G, Prog.mem_bind.2 ⟨(L1, false), hL1, Prog.mem_bind.2 ⟨(G, false), hG, rfl⟩⟩⟩
  obtain ⟨Gy, hGy⟩ := hGy
  exact ⟨(⟨Gs, Gv, Gy⟩, false), ⟨(C, false), hC, (L0, false), hL0, half, hhalf, (Gs, false), hGs, (Gv, false), hGv,
    (Gy, false), hGy, rfl⟩, rfl⟩

/-! ### Lines 819-837: the harmonics and their conjugates, packet by packet -/

/-- A label not before `(0, 0)` in the order of pairs. -/
def lexNonneg (a : ℤ × ℤ) : Prop := 0 < a.1 ∨ (a.1 = 0 ∧ 0 ≤ a.2)

local instance : DecidablePred lexNonneg := fun a => by unfold lexNonneg; infer_instance

variable {h : ℕ}

/-- `upper`, line 740. -/
def upper (α : Fin h → ℤ × ℤ) : List (Fin h) := (List.finRange h).filter fun a => decide (lexNonneg (α a))

/-- A packet with the conjugates of its harmonics other than `(0, 0)` (lines 825-827). -/
def withNeg (α : Fin h → ℤ × ℤ) (neg : Fin h → Fin h) (P : List (Fin h)) : List (Fin h) :=
  P ++ (P.filter fun b => decide (α b ≠ 0)).map neg

private lemma withNeg_flatten (α : Fin h → ℤ × ℤ) (neg : Fin h → Fin h) (packets : List (List (Fin h))) :
    (packets.map (withNeg α neg)).flatten.Perm (withNeg α neg packets.flatten) := by
  induction packets with
  | nil => exact List.Perm.refl _
  | cons P ps ih =>
    simp only [List.map_cons, List.flatten_cons]
    refine (ih.append_left _).trans ?_
    unfold withNeg
    rw [List.filter_append, List.map_append, List.append_assoc, List.append_assoc]
    refine List.Perm.append_left _ ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm

/-- **Each harmonic comes in exactly one packet, and no other one comes** (the page, "The harmonic -a"): the packets
cut `upper` into pieces, and with `a` the list has `-a`. -/
theorem packets_cover (α : Fin h → ℤ × ℤ) (neg : Fin h → Fin h) (inj : Function.Injective α)
    (hneg : ∀ a, α (neg a) = -α a) (packets : List (List (Fin h))) (hp : packets.flatten.Perm (upper α)) :
    (packets.map (withNeg α neg)).flatten.Perm (List.finRange h) := by
  refine (withNeg_flatten α neg packets).trans ?_
  have P2 : (withNeg α neg packets.flatten).Perm (withNeg α neg (upper α)) :=
    hp.append ((hp.filter _).map _)
  refine P2.trans ?_
  have neg_inj : Function.Injective neg := fun a b e => inj (by
    have := congrArg α e
    rw [hneg, hneg] at this
    exact neg_injective this)
  have flip : ∀ a, α a ≠ 0 → lexNonneg (α a) → ¬ lexNonneg (-α a) := by
    intro a ne p q
    apply ne
    unfold lexNonneg at p q
    simp only [Prod.fst_neg, Prod.snd_neg] at q
    refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_zero, Prod.snd_zero] <;> omega
  unfold withNeg upper
  refine (List.perm_ext_iff_of_nodup ?_ (List.nodup_finRange h)).2 fun a => ?_
  · refine List.Nodup.append ((List.nodup_finRange h).filter _)
      (((List.nodup_finRange h).filter _ |>.filter _).map neg_inj) ?_
    intro a ha hb
    obtain ⟨t, ht, e⟩ := List.mem_map.1 hb
    subst e
    have h1 := (List.mem_filter.1 ha).2
    have h2 := List.mem_filter.1 ht
    have h3 := (List.mem_filter.1 h2.1).2
    rw [decide_eq_true_eq] at h1 h3
    rw [hneg] at h1
    exact flip t (of_decide_eq_true h2.2) h3 h1
  · simp only [List.mem_append, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, iff_true,
      List.mem_map]
    by_cases p : lexNonneg (α a)
    · exact Or.inl p
    refine Or.inr ⟨neg a, ⟨?_, ?_⟩, inj (by rw [hneg, hneg, neg_neg])⟩
    · rw [hneg]
      unfold lexNonneg at p ⊢
      simp only [Prod.fst_neg, Prod.snd_neg]
      omega
    · rw [hneg]
      intro c
      apply p
      rw [neg_eq_zero] at c
      rw [c]
      exact Or.inr ⟨rfl, le_rfl⟩

def conjGrams {nv ns : ℕ} (G : Grams nv ns) : Grams nv ns := ⟨conjB G.s, conjB G.v, conjB G.y⟩

/-- The entries of one packet: the computed Gram matrices, then the conjugates (lines 821-827). -/
def entries {nv ns : ℕ} (α : Fin h → ℤ × ℤ) (neg : Fin h → Fin h) (g : Fin h → Grams nv ns) (P : List (Fin h)) :
    List (Fin h × Grams nv ns) :=
  P.map (fun b => (b, g b)) ++ (P.filter fun b => decide (α b ≠ 0)).map fun b => (neg b, conjGrams (g b))

lemma entries_fst {nv ns : ℕ} (α : Fin h → ℤ × ℤ) (neg : Fin h → Fin h) (g : Fin h → Grams nv ns)
    (P : List (Fin h)) : (entries α neg g P).map Prod.fst = withNeg α neg P := by
  unfold entries withNeg
  rw [List.map_append, List.map_map, List.map_map]
  congr 1
  exact List.map_id _

/-- Each matrix written as one row. -/
def rowsOf {L r : ℕ} (G : Fin L → BallMat .complex r r) : BallMat .complex L (r * r) :=
  fun i uv => G i (finProdFinEquiv.symm uv).1 (finProdFinEquiv.symm uv).2

/-- Lines 832-835: the product for `X_v`, with the rows of `Y* Y` below if `has_s_only_band`. -/
noncomputable def _CellFormPart3._xk_diagonal.v_step (M : ArithModel) (flag : Bool) {nv ns : ℕ}
    (c : Fin J → Fin h → ℚ × ℚ × ℚ) (L : List (Fin h × Grams nv ns)) :
    Prog (BallMat .complex J (nv * nv) × Bool) :=
  if flag then
    calls.mm
      (BallBackend.data (k := .real) (fun j => Fin.append (fun i : Fin L.length => rounded_up M (c j (L[i]).1).2.1)
        (fun i : Fin L.length => rounded_up M (c j (L[i]).1).2.2) : Arr .real J (L.length + L.length)))
      (vcat (rowsOf fun i => (L[i]).2.v) (rowsOf fun i => (L[i]).2.y))
  else
    calls.mm
      (BallBackend.data (k := .real) (fun j (i : Fin L.length) => rounded_up M (c j (L[i]).1).2.1 :
        Arr .real J L.length))
      (rowsOf fun i => (L[i]).2.v)

/-- One round of the loop over `upper` in packets (lines 819-837): `X_s` and `X_v` get the sum of the coefficients,
rounded upwards, times the rows of the Gram matrices. -/
noncomputable def _CellFormPart3._xk_diagonal.packet (M : ArithModel) (flag : Bool) {nv ns : ℕ}
    (c : Fin J → Fin h → ℚ × ℚ × ℚ) (L : List (Fin h × Grams nv ns))
    (X : BallMat .complex J (ns * ns) × BallMat .complex J (nv * nv)) :
    Prog ((BallMat .complex J (ns * ns) × BallMat .complex J (nv * nv)) × Bool) := do
  Prog.require (∀ j, ∀ e ∈ L, (lit M ((c j e.1).1 : ℝ)).IsFin ∧ (lit M ((c j e.1).2.1 : ℝ)).IsFin ∧
    (lit M ((c j e.1).2.2 : ℝ)).IsFin)
  let P1 ← calls.mm
    (BallBackend.data (k := .real) (fun j (i : Fin L.length) => rounded_up M (c j (L[i]).1).1 :
      Arr .real J L.length))
    (rowsOf fun i => (L[i]).2.s)
  let Xs ← calls.accumulate X.1 id id P1.1 1
  let P2 ← _CellFormPart3._xk_diagonal.v_step M flag c L
  let Xv ← calls.accumulate X.2 id id P2.1 1
  pure ((Xs.1, Xv.1), P1.2 || Xs.2 || P2.2 || Xv.2)

/-- `Σ_(a ∈ l) c̃1(j, a) G1(a)`, as rows. -/
noncomputable def sumS (M : ArithModel) {ns : ℕ} (c : Fin J → Fin h → ℚ × ℚ × ℚ)
    (G1 : Fin h → Matrix (Fin ns) (Fin ns) ℂ) (l : List (Fin h)) : Matrix (Fin J) (Fin (ns * ns)) ℂ :=
  Matrix.of fun j uv => (l.map fun a => (ctil M (c j a).1 : ℂ) *
    G1 a (finProdFinEquiv.symm uv).1 (finProdFinEquiv.symm uv).2).sum

/-- `Σ_(a ∈ l) c̃2(j, a) G2(a) + c̃3(j, a) G3(a)`, as rows. -/
noncomputable def sumV (M : ArithModel) {nv : ℕ} (c : Fin J → Fin h → ℚ × ℚ × ℚ)
    (G2 G3 : Fin h → Matrix (Fin nv) (Fin nv) ℂ) (l : List (Fin h)) : Matrix (Fin J) (Fin (nv * nv)) ℂ :=
  Matrix.of fun j uv => (l.map fun a => (ctil M (c j a).2.1 : ℂ) *
      G2 a (finProdFinEquiv.symm uv).1 (finProdFinEquiv.symm uv).2 +
    (ctil M (c j a).2.2 : ℂ) * G3 a (finProdFinEquiv.symm uv).1 (finProdFinEquiv.symm uv).2).sum

lemma sumS_append (M : ArithModel) {ns : ℕ} (c : Fin J → Fin h → ℚ × ℚ × ℚ)
    (G1 : Fin h → Matrix (Fin ns) (Fin ns) ℂ) (l l' : List (Fin h)) :
    sumS M c G1 (l ++ l') = sumS M c G1 l + sumS M c G1 l' := by
  ext j uv
  simp [sumS, List.sum_append]

lemma sumV_append (M : ArithModel) {nv : ℕ} (c : Fin J → Fin h → ℚ × ℚ × ℚ)
    (G2 G3 : Fin h → Matrix (Fin nv) (Fin nv) ℂ) (l l' : List (Fin h)) :
    sumV M c G2 G3 (l ++ l') = sumV M c G2 G3 l + sumV M c G2 G3 l' := by
  ext j uv
  simp [sumV, List.sum_append]

private lemma append_vcat_mul {a r r' s : ℕ} (f : Fin a → Fin r → ℂ) (g : Fin a → Fin r' → ℂ)
    (X : Matrix (Fin r) (Fin s) ℂ) (Y : Matrix (Fin r') (Fin s) ℂ) :
    (Matrix.of fun j => Fin.append (α := ℂ) (f j) (g j)) * vcatM X Y = Matrix.of f * X + Matrix.of g * Y := by
  ext j uv
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_add]
  have l : ∀ i, vcatM X Y (Fin.castAdd r' i) = X i := fun i => Fin.append_left (α := Fin s → ℂ) X Y i
  have r : ∀ i, vcatM X Y (Fin.natAdd _ i) = Y i := fun i => Fin.append_right (α := Fin s → ℂ) X Y i
  simp only [Matrix.of_apply, Fin.append_left, Fin.append_right, l, r]

private lemma coeff_encloses (M : ArithModel) {a b : ℕ} (f : Fin a → Fin b → ℚ)
    (fin : ∀ i j, (lit M (f i j : ℝ)).IsFin) (pos : ∀ i j, 0 ≤ f i j) :
    EnclosesMat (k := .real) (BallBackend.data (k := .real) (fun i j => rounded_up M (f i j) : Arr .real a b))
      (Matrix.of fun i j => (ctil M (f i j) : ℂ)) := by
  intro i j
  rw [(BallBackend.data.contract (k := .real) (fun i j => rounded_up M (f i j) : Arr .real a b)).1]
  exact point_rounded M (fin i j) (pos i j)

lemma packet_spec {M : ArithModel} {flag : Bool} {nv ns : ℕ} {c : Fin J → Fin h → ℚ × ℚ × ℚ}
    (pos : ∀ j a, 0 ≤ (c j a).1 ∧ 0 ≤ (c j a).2.1 ∧ 0 ≤ (c j a).2.2)
    (only : flag = false → ∀ j a, (c j a).2.2 = 0) {L : List (Fin h × Grams nv ns)}
    {G1 : Fin h → Matrix (Fin ns) (Fin ns) ℂ} {G2 G3 : Fin h → Matrix (Fin nv) (Fin nv) ℂ}
    (hL : ∀ e ∈ L, EnclosesMat e.2.s (G1 e.1) ∧ EnclosesMat e.2.v (G2 e.1) ∧
      (flag = true → EnclosesMat e.2.y (G3 e.1)))
    {X : BallMat .complex J (ns * ns) × BallMat .complex J (nv * nv)} {out}
    (ran : out ∈ _CellFormPart3._xk_diagonal.packet M flag c L X) (fault : out.2 = false)
    {T1 : Matrix (Fin J) (Fin (ns * ns)) ℂ} {T2 : Matrix (Fin J) (Fin (nv * nv)) ℂ} (h1 : EnclosesMat X.1 T1)
    (h2 : EnclosesMat X.2 T2) :
    EnclosesMat out.1.1 (T1 + sumS M c G1 (L.map Prod.fst)) ∧
      EnclosesMat out.1.2 (T2 + sumV M c G2 G3 (L.map Prod.fst)) ∧
      ∀ j, ∀ a ∈ L.map Prod.fst, (lit M ((c j a).1 : ℝ)).IsFin ∧ (lit M ((c j a).2.1 : ℝ)).IsFin ∧
        (lit M ((c j a).2.2 : ℝ)).IsFin := by
  simp only [_CellFormPart3._xk_diagonal.packet, Prog.mem_bind, Prog.mem_pure, Prog.mem_require] at ran
  obtain ⟨_, fin, P1, hP1, Xs, hXs, P2, hP2, Xv, hXv, rfl⟩ := ran
  simp only [Bool.or_eq_false_iff] at fault
  obtain ⟨⟨⟨f1, f2⟩, f3⟩, f4⟩ := fault
  have mem : ∀ i : Fin L.length, L[i] ∈ L := fun i => List.getElem_mem _
  have finL : ∀ j (i : Fin L.length), (lit M ((c j (L[i]).1).1 : ℝ)).IsFin ∧
      (lit M ((c j (L[i]).1).2.1 : ℝ)).IsFin ∧ (lit M ((c j (L[i]).1).2.2 : ℝ)).IsFin :=
    fun j i => fin j _ (mem i)
  have sum_list : ∀ g : Fin h × Grams nv ns → ℂ, ∑ i : Fin L.length, g L[i] = (L.map g).sum :=
    fun g => Fin.sum_univ_fun_getElem L g
  refine ⟨?_, ?_, fun j a ha => ?_⟩
  rotate_left 2
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
    exact fin j e he
  · have C := coeff_encloses M (fun j (i : Fin L.length) => (c j (L[i]).1).1) (fun j i => (finL j i).1)
      (fun j i => (pos _ _).1)
    have R : EnclosesMat (rowsOf fun i : Fin L.length => (L[i]).2.s)
        (Matrix.of fun i uv => G1 (L[i]).1 (finProdFinEquiv.symm uv).1 (finProdFinEquiv.symm uv).2) :=
      fun i uv => (hL _ (mem i)).1 _ _
    have P := hP1 f1 _ _ C R
    have acc := (hXs f2 Function.injective_id Function.injective_id).2 _ _ h1 P
    rw [scatter_id, Rat.cast_one, one_smul] at acc
    have e : (Matrix.of fun j (i : Fin L.length) => (ctil M (c j (L[i]).1).1 : ℂ)) *
        (Matrix.of fun i uv => G1 (L[i]).1 (finProdFinEquiv.symm uv).1 (finProdFinEquiv.symm uv).2) =
        sumS M c G1 (L.map Prod.fst) := by
      ext j uv
      simp only [Matrix.mul_apply, Matrix.of_apply, sumS, List.map_map]
      exact sum_list fun e => (ctil M (c j e.1).1 : ℂ) * G1 e.1 (finProdFinEquiv.symm uv).1
        (finProdFinEquiv.symm uv).2
    convert acc using 2
    exact e.symm
  · have P : EnclosesMat P2.1 (sumV M c G2 G3 (L.map Prod.fst)) := by
      have R2 : EnclosesMat (rowsOf fun i : Fin L.length => (L[i]).2.v)
          (Matrix.of fun i uv => G2 (L[i]).1 (finProdFinEquiv.symm uv).1 (finProdFinEquiv.symm uv).2) :=
        fun i uv => (hL _ (mem i)).2.1 _ _
      unfold _CellFormPart3._xk_diagonal.v_step at hP2
      cases flag with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hP2
        have C := coeff_encloses M (fun j (i : Fin L.length) => (c j (L[i]).1).2.1) (fun j i => (finL j i).2.1)
          (fun j i => (pos _ _).2.1)
        have e : (Matrix.of fun j (i : Fin L.length) => (ctil M (c j (L[i]).1).2.1 : ℂ)) *
            (Matrix.of fun i uv => G2 (L[i]).1 (finProdFinEquiv.symm uv).1 (finProdFinEquiv.symm uv).2) =
            sumV M c G2 G3 (L.map Prod.fst) := by
          ext j uv
          have z : ∀ a, (ctil M (c j a).2.2 : ℂ) = 0 := fun a => by
            rw [only rfl j a, ctil_zero, Complex.ofReal_zero]
          simp only [Matrix.mul_apply, Matrix.of_apply, sumV, List.map_map, z, zero_mul, add_zero]
          exact sum_list fun e => (ctil M (c j e.1).2.1 : ℂ) * G2 e.1 (finProdFinEquiv.symm uv).1
            (finProdFinEquiv.symm uv).2
        have := CellCalls.mm_ok _ _ _ hP2 f3 _ _ C R2
        exact e ▸ this
      | true =>
        simp only [↓reduceIte] at hP2
        have R3 : EnclosesMat (rowsOf fun i : Fin L.length => (L[i]).2.y)
            (Matrix.of fun i uv => G3 (L[i]).1 (finProdFinEquiv.symm uv).1 (finProdFinEquiv.symm uv).2) :=
          fun i uv => (hL _ (mem i)).2.2 rfl _ _
        have C : EnclosesMat (k := .real)
            (BallBackend.data (k := .real) (fun j => Fin.append
              (fun i : Fin L.length => rounded_up M (c j (L[i]).1).2.1)
              (fun i : Fin L.length => rounded_up M (c j (L[i]).1).2.2) : Arr .real J (L.length + L.length)))
            (Matrix.of fun j => Fin.append (fun i : Fin L.length => (ctil M (c j (L[i]).1).2.1 : ℂ))
              (fun i : Fin L.length => (ctil M (c j (L[i]).1).2.2 : ℂ))) := by
          intro j i
          rw [(BallBackend.data.contract (k := .real) (fun j => Fin.append
              (fun i : Fin L.length => rounded_up M (c j (L[i]).1).2.1)
              (fun i : Fin L.length => rounded_up M (c j (L[i]).1).2.2) : Arr .real J (L.length + L.length))).1]
          refine Fin.addCases (fun a => ?_) (fun a => ?_) i
          · simp only [Matrix.of_apply, Fin.append_left]
            erw [Fin.append_left]
            exact point_rounded M (finL j a).2.1 (pos _ _).2.1
          · simp only [Matrix.of_apply, Fin.append_right]
            erw [Fin.append_right]
            exact point_rounded M (finL j a).2.2 (pos _ _).2.2
        have := CellCalls.mm_ok _ _ _ hP2 f3 _ _ C (vcat_encloses R2 R3)
        have e : (Matrix.of fun j => Fin.append (fun i : Fin L.length => (ctil M (c j (L[i]).1).2.1 : ℂ))
              (fun i : Fin L.length => (ctil M (c j (L[i]).1).2.2 : ℂ))) *
            vcatM (Matrix.of fun i uv => G2 (L[i]).1 (finProdFinEquiv.symm uv).1 (finProdFinEquiv.symm uv).2)
              (Matrix.of fun i uv => G3 (L[i]).1 (finProdFinEquiv.symm uv).1 (finProdFinEquiv.symm uv).2) =
            sumV M c G2 G3 (L.map Prod.fst) := by
          refine (append_vcat_mul (fun j (i : Fin L.length) => (ctil M (c j (L[i]).1).2.1 : ℂ))
            (fun j (i : Fin L.length) => (ctil M (c j (L[i]).1).2.2 : ℂ))
            (Matrix.of fun i uv => G2 (L[i]).1 (finProdFinEquiv.symm uv).1 (finProdFinEquiv.symm uv).2)
            (Matrix.of fun i uv => G3 (L[i]).1 (finProdFinEquiv.symm uv).1 (finProdFinEquiv.symm uv).2)).trans ?_
          ext j uv
          simp only [Matrix.add_apply, Matrix.mul_apply, sumV, List.map_map, Matrix.of_apply]
          rw [← Finset.sum_add_distrib]
          exact sum_list fun e => (ctil M (c j e.1).2.1 : ℂ) * G2 e.1 (finProdFinEquiv.symm uv).1
              (finProdFinEquiv.symm uv).2 +
            (ctil M (c j e.1).2.2 : ℂ) * G3 e.1 (finProdFinEquiv.symm uv).1 (finProdFinEquiv.symm uv).2
        exact e ▸ this
    have acc := (hXv f4 Function.injective_id Function.injective_id).2 _ _ h2 P
    rwa [scatter_id, Rat.cast_one, one_smul] at acc

lemma packet_exists [CellCalls.Total] (M : ArithModel) (flag : Bool) {nv ns : ℕ} (c : Fin J → Fin h → ℚ × ℚ × ℚ)
    (L : List (Fin h × Grams nv ns)) (X : BallMat .complex J (ns * ns) × BallMat .complex J (nv * nv))
    (fin : ∀ j a, (lit M ((c j a).1 : ℝ)).IsFin ∧ (lit M ((c j a).2.1 : ℝ)).IsFin ∧
      (lit M ((c j a).2.2 : ℝ)).IsFin) :
    ∃ out, out ∈ _CellFormPart3._xk_diagonal.packet M flag c L X ∧ out.2 = false := by
  unfold _CellFormPart3._xk_diagonal.packet
  obtain ⟨P1, hP1⟩ := calls.mm.exists_result
    (BallBackend.data (k := .real) (fun j (i : Fin L.length) => rounded_up M (c j (L[i]).1).1 :
      Arr .real J L.length)) (rowsOf fun i => (L[i]).2.s)
  obtain ⟨Xs, hXs⟩ := calls.accumulate.exists_result X.1 id id P1 1
  have hP2 : ∃ P2, (P2, false) ∈ _CellFormPart3._xk_diagonal.v_step M flag c L := by
    unfold _CellFormPart3._xk_diagonal.v_step
    cases flag
    · exact calls.mm.exists_result
        (BallBackend.data (k := .real) (fun j (i : Fin L.length) => rounded_up M (c j (L[i]).1).2.1 :
          Arr .real J L.length)) (rowsOf fun i => (L[i]).2.v)
    · exact calls.mm.exists_result
        (BallBackend.data (k := .real) (fun j => Fin.append (fun i : Fin L.length => rounded_up M (c j (L[i]).1).2.1)
          (fun i : Fin L.length => rounded_up M (c j (L[i]).1).2.2) : Arr .real J (L.length + L.length)))
        (vcat (rowsOf fun i => (L[i]).2.v) (rowsOf fun i => (L[i]).2.y))
  obtain ⟨P2, hP2⟩ := hP2
  obtain ⟨Xv, hXv⟩ := calls.accumulate.exists_result X.2 id id P2 1
  exact ⟨((Xs, Xv), false), ⟨(), fun j e _ => fin j e.1, (P1, false), hP1, (Xs, false), hXs, (P2, false), hP2,
    (Xv, false), hXv, rfl⟩, rfl⟩

/-! ### Lines 839-853: `U* X U` and what `F` gets -/

/-- `gram_on_Ux`, lines 842-850. -/
noncomputable def _CellFormPart3._xk_diagonal.gram_on_Ux {b z a c : ℕ} (Xs : BallMat .complex J ((a + c) * (a + c)))
    (Xv : BallMat .complex J (a * a)) (j : Fin J) (S : BallMat .complex a (b + z)) (V : BallMat .complex c (b + z)) :
    Prog (BallMat .complex z z × Bool) := do
  let X : BallMat .complex (a + c) (a + c) := fun u v => Xs j (finProdFinEquiv (u, v))
  let W : BallMat .complex a a := fun u v => Xv j (finProdFinEquiv (u, v))
  let X' ← calls.accumulate X (Fin.castAdd c) (Fin.castAdd c) W 1
  let Ux := vcat (pick S id (Fin.natAdd b)) (pick V id (Fin.natAdd b))
  let XU ← calls.mm X'.1 Ux
  let G ← calls.hm Ux XU.1
  pure (G.1, X'.2 || XU.2 || G.2)

/-- The row `j` of `X_s` read as a square matrix. -/
def unflat {r : ℕ} (D : Matrix (Fin J) (Fin (r * r)) ℂ) (j : Fin J) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun u v => D j (finProdFinEquiv (u, v))

/-- `U = [S; V]`, the columns of `(ξ, x)`. -/
def uX {b z a c : ℕ} (Sx : Matrix (Fin a) (Fin (b + z)) ℂ) (Vx : Matrix (Fin c) (Fin (b + z)) ℂ) :
    Matrix (Fin (a + c)) (Fin z) ℂ := vcatM (Sx.submatrix id (Fin.natAdd b)) (Vx.submatrix id (Fin.natAdd b))

lemma gram_on_Ux_spec {b z a c : ℕ} {Xs : BallMat .complex J ((a + c) * (a + c))}
    {Xv : BallMat .complex J (a * a)} {j : Fin J} {S : BallMat .complex a (b + z)} {V : BallMat .complex c (b + z)}
    {out} (h : out ∈ _CellFormPart3._xk_diagonal.gram_on_Ux Xs Xv j S V) (fault : out.2 = false)
    {Ds : Matrix (Fin J) (Fin ((a + c) * (a + c))) ℂ} {Dv : Matrix (Fin J) (Fin (a * a)) ℂ}
    {Sx : Matrix (Fin a) (Fin (b + z)) ℂ} {Vx : Matrix (Fin c) (Fin (b + z)) ℂ} (hs : EnclosesMat Xs Ds)
    (hv : EnclosesMat Xv Dv) (hS : EnclosesMat S Sx) (hV : EnclosesMat V Vx) :
    EnclosesMat out.1 ((uX Sx Vx)ᴴ * ((unflat Ds j + scatter (Fin.castAdd c) (Fin.castAdd c) (unflat Dv j)) *
      uX Sx Vx)) := by
  simp only [_CellFormPart3._xk_diagonal.gram_on_Ux, Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨X', hX', XU, hXU, G, hG, rfl⟩ := h
  simp only [Bool.or_eq_false_iff] at fault
  obtain ⟨⟨f1, f2⟩, f3⟩ := fault
  have inj := Fin.castAdd_injective a c
  have acc := (hX' f1 inj inj).2 (unflat Ds j) (unflat Dv j) (fun u v => hs j (finProdFinEquiv (u, v)))
    (fun u v => hv j (finProdFinEquiv (u, v)))
  rw [Rat.cast_one, one_smul] at acc
  have eU := vcat_encloses (pick_encloses hS id (Fin.natAdd b)) (pick_encloses hV id (Fin.natAdd b))
  exact hG f3 _ _ eU (hXU f2 _ _ acc eU)

lemma gram_on_Ux_exists [CellCalls.Total] {b z a c : ℕ} (Xs : BallMat .complex J ((a + c) * (a + c)))
    (Xv : BallMat .complex J (a * a)) (j : Fin J) (S : BallMat .complex a (b + z)) (V : BallMat .complex c (b + z)) :
    ∃ out, out ∈ _CellFormPart3._xk_diagonal.gram_on_Ux Xs Xv j S V ∧ out.2 = false := by
  obtain ⟨X', hX'⟩ := calls.accumulate.exists_result (fun u v => Xs j (finProdFinEquiv (u, v))) (Fin.castAdd c)
    (Fin.castAdd c) (fun (u v : Fin a) => Xv j (finProdFinEquiv (u, v))) 1
  obtain ⟨XU, hXU⟩ := calls.mm.exists_result X' (vcat (pick S id (Fin.natAdd b)) (pick V id (Fin.natAdd b)))
  obtain ⟨G, hG⟩ := calls.hm.exists_result (vcat (pick S id (Fin.natAdd b)) (pick V id (Fin.natAdd b))) XU
  exact ⟨_, ⟨(X', false), hX', (XU, false), hXU, (G, false), hG, rfl⟩, rfl⟩

/-- Lines 840-850: from the store, or formed. -/
noncomputable def _CellFormPart3._xk_diagonal.g_step {b z a c : ℕ} (stored : Option (BallMat .complex z z))
    (Xs : BallMat .complex J ((a + c) * (a + c))) (Xv : BallMat .complex J (a * a)) (j : Fin J)
    (S : BallMat .complex a (b + z)) (V : BallMat .complex c (b + z)) : Prog (BallMat .complex z z × Bool) :=
  match stored with
  | some G => pure (G, false)
  | none => _CellFormPart3._xk_diagonal.gram_on_Ux Xs Xv j S V

/-- The term of one mode: `-E` at the places of `(ξ_j, x_j)`, and in part AB the term of `xk_constant`. -/
noncomputable def modeTerm (P : Places n J) (part : Part) (j : Fin J) (Q : ℕ)
    (E : Matrix (Fin (P.z j)) (Fin (P.z j)) ℂ) (num : XkNums)
    (Sx : Matrix (Fin (9 * nS Q)) (Fin (d j + P.z j)) ℂ) (Vx : Matrix (Fin (3 * nV Q)) (Fin (d j + P.z j)) ℂ) :
    Form n J d :=
  fTerm (P.x j) (P.x j) (-1) E + match part with
    | .AB => xkTerm P j Q num Sx Vx
    | _ => 0

/-! ### The whole function -/

/-- `kr kz` of line 699. -/
abbrev nF (Q deg : ℕ) : ℕ := (Q + deg + 3) * (Q + deg + 1)

/-- A table of weights: fractions `(k + 1) / 2^30` (line 750). -/
def Weights (w : Fin h → ℚ) : Prop := ∀ a, ∃ k : ℕ, w a = (k + 1) / 2 ^ 30

theorem Weights.pos {w : Fin h → ℚ} (hw : Weights w) (a : Fin h) : 0 < w a := by
  obtain ⟨k, e⟩ := hw a
  rw [e]; positivity

/-- What the function returns: the form, and `self.w_alpha` (not set in part B). -/
structure XkOut (n J : ℕ) (d : Fin J → ℕ) (h : ℕ) where
  state : BallForm n J d
  w : Option ((Fin h → ℚ) × (Fin h → ℚ))

/-- The coefficients of the rows that are formed: `factors` for an own mode that is not in the store (lines 790-795,
814), else nothing is converted (taken as 0 here; these rows are not read). -/
def coeff (own : Fin J → Bool) {β : Fin J → Type} (stored : ∀ j, Option (β j)) (r_low theta : ℚ) (m : ℤ)
    (tgt : Fin J → Fin h → Target) (ws wv : Fin h → ℚ) (j : Fin J) (a : Fin h) : ℚ × ℚ × ℚ :=
  if own j && (stored j).isNone then factors r_low theta m (ws a) (wv a) (tgt j a) else (0, 0, 0)

section exact

variable (Q deg : ℕ) (X : Fin h → TailsX (nF Q deg) (nS Q))

/-- `A_s(a)`, `A_v(a)`, `Y(a)`. -/
noncomputable def asA (a : Fin h) :=
  asX Q (tailMap (Q + deg + 3) (Q + deg + 1) (Q + 1)) (X a).s (X a).g0

noncomputable def avA (a : Fin h) := ltX (tailMap (Q + deg + 3) (Q + deg + 1) Q) (X a).g0

noncomputable def yA (a : Fin h) := ltX (tailMap (Q + deg + 3) (Q + deg + 1) (Q + 1)) (X a).g1

/-- `E = U* (Σ_a c̃1 A_s* A_s + [Σ_a c̃2 A_v* A_v + c̃3 Y* Y, 0; 0, 0]) U`. -/
noncomputable def xkE (M : ArithModel) {z b : ℕ} (c : Fin h → ℚ × ℚ × ℚ)
    (Sx : Matrix (Fin (9 * nS Q)) (Fin (b + z)) ℂ) (Vx : Matrix (Fin (3 * nV Q)) (Fin (b + z)) ℂ) :
    Matrix (Fin z) (Fin z) ℂ :=
  (uX Sx Vx)ᴴ * (((∑ a, (ctil M (c a).1 : ℂ) • ((asA Q deg X a)ᴴ * asA Q deg X a)) +
    scatter (Fin.castAdd (3 * nV Q)) (Fin.castAdd (3 * nV Q))
      (∑ a, ((ctil M (c a).2.1 : ℂ) • ((avA Q deg X a)ᴴ * avA Q deg X a) +
        (ctil M (c a).2.2 : ℂ) • ((yA Q deg X a)ᴴ * yA Q deg X a)))) * uX Sx Vx)

/-- `Σ_a (c1 |A_s(a) (s, v)|^2 + c2 |A_v(a) s|^2 + c3 |Y(a) s|^2)`, with `(s, v) = U x`, `s = S x`. -/
noncomputable def lossSum {z b : ℕ} (c1 c2 c3 : Fin h → ℝ) (Sx : Matrix (Fin (9 * nS Q)) (Fin (b + z)) ℂ)
    (Vx : Matrix (Fin (3 * nV Q)) (Fin (b + z)) ℂ) (x : Fin z → ℂ) : ℝ :=
  ∑ a, (c1 a * sq (asA Q deg X a *ᵥ (uX Sx Vx *ᵥ x)) +
    c2 a * sq (avA Q deg X a *ᵥ (Sx.submatrix id (Fin.natAdd b) *ᵥ x)) +
    c3 a * sq (yA Q deg X a *ᵥ (Sx.submatrix id (Fin.natAdd b) *ᵥ x)))

/-- The quadratic form of `E` is the sum of squares with the coefficients `c̃`. -/
theorem qf_xkE (M : ArithModel) {z b : ℕ} (c : Fin h → ℚ × ℚ × ℚ) (Sx : Matrix (Fin (9 * nS Q)) (Fin (b + z)) ℂ)
    (Vx : Matrix (Fin (3 * nV Q)) (Fin (b + z)) ℂ) (x : Fin z → ℂ) :
    qf (xkE Q deg X M c Sx Vx) x =
      lossSum Q deg X (fun a => ctil M (c a).1) (fun a => ctil M (c a).2.1) (fun a => ctil M (c a).2.2) Sx Vx x := by
  have conj : ∀ (A : Matrix (Fin (9 * nS Q + 3 * nV Q)) (Fin (9 * nS Q + 3 * nV Q)) ℂ),
      qf ((uX Sx Vx)ᴴ * (A * uX Sx Vx)) x = qf A (uX Sx Vx *ᵥ x) := by
    intro A
    unfold qf
    rw [dot_gram, ← Matrix.mulVec_mulVec]
  have first : (uX Sx Vx *ᵥ x) ∘ Fin.castAdd (3 * nV Q) = Sx.submatrix id (Fin.natAdd b) *ᵥ x := by
    funext i
    rw [uX, vcatM_mulVec, Function.comp, Fin.append_left]
  unfold xkE lossSum
  rw [conj, qf_add', qf_scatter, first, qf_sum', qf_sum', ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [qf_add', qf_rsmul, qf_rsmul, qf_rsmul, qf_gram, qf_gram, qf_gram]
  ring

theorem xkE_herm (M : ArithModel) {z b : ℕ} (c : Fin h → ℚ × ℚ × ℚ) (Sx : Matrix (Fin (9 * nS Q)) (Fin (b + z)) ℂ)
    (Vx : Matrix (Fin (3 * nV Q)) (Fin (b + z)) ℂ) : (xkE Q deg X M c Sx Vx).IsHermitian := by
  have gram : ∀ (r : ℝ) {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℂ), ((r : ℂ) • (Aᴴ * A)).IsHermitian := by
    intro r p q A
    exact herm_smul (Matrix.isHermitian_conjTranspose_mul_self A) (by rw [Complex.star_def, Complex.conj_ofReal])
  have sum : ∀ {p : ℕ} (f : Fin h → Matrix (Fin p) (Fin p) ℂ), (∀ a, (f a).IsHermitian) → (∑ a, f a).IsHermitian :=
    fun f hf => Finset.sum_induction f Matrix.IsHermitian (fun _ _ => Matrix.IsHermitian.add)
      Matrix.isHermitian_zero fun a _ => hf a
  have mid : ((∑ a, (ctil M (c a).1 : ℂ) • ((asA Q deg X a)ᴴ * asA Q deg X a)) +
      scatter (Fin.castAdd (3 * nV Q)) (Fin.castAdd (3 * nV Q))
        (∑ a, ((ctil M (c a).2.1 : ℂ) • ((avA Q deg X a)ᴴ * avA Q deg X a) +
          (ctil M (c a).2.2 : ℂ) • ((yA Q deg X a)ᴴ * yA Q deg X a)))).IsHermitian := by
    refine (sum _ fun a => gram _ _).add ?_
    change (scatter _ _ _)ᴴ = scatter _ _ _
    rw [scatter_adjoint, (sum _ fun a => (gram _ _).add (gram _ _)).eq]
  unfold xkE
  change (_)ᴴ = _
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, mid.eq,
    Matrix.mul_assoc]

end exact

lemma sum_map_filter_ite {β : Type} [AddCommMonoid β] {γ : Type} (p : γ → Bool) (f : γ → β) (l : List γ) :
    ((l.filter p).map f).sum = (l.map fun a => if p a then f a else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => cases e : p a <;> simp [e, ih]

lemma list_sum_perm {β : Type} [AddCommMonoid β] {l : List (Fin h)} (hl : l.Perm (List.finRange h))
    (f : Fin h → β) : (l.map f).sum = ∑ a, f a := by
  rw [Fin.sum_univ_def]
  exact (hl.map f).sum_eq

/-- What `xk_constant` adds to the value of the mode `j`, only in part AB. -/
noncomputable def xkPart (P : Places n J) (part : Part) (j : Fin J) (Q : ℕ) (num : XkNums)
    (Sx : Matrix (Fin (9 * nS Q)) (Fin (d j + P.z j)) ℂ) (Vx : Matrix (Fin (3 * nV Q)) (Fin (d j + P.z j)) ℂ)
    (v : Fin n → ℂ) (y : ∀ j, Fin (d j) → ℂ) : ℝ :=
  match part with
  | .AB => (xkTerm P j Q num Sx Vx).value v y
  | _ => 0

/-! ### The coefficient matrices of the tails are those of the functions of the page

`‖·‖` of the page is the norm of the coefficients in the orthonormal basis `e_p`. Here: nothing is cut off, so the
outputs of `mult` are all coefficients; with them the matrices `asX`, `ltX` over **all** places give the coefficients of
`r̂ r^x (-C* S C s + 1/2 L_G v)` and `r̂ r^x L_G^T s`; and `A_s`, `A_v`, `Y` are their rows at the places of the tail. -/

open cells.field_products in
/-- **Nothing is cut off** at the output degrees of line 699: for a weight of degree at most `1 + x` (`x ≤ 1`), field
degree `d`, and input degrees at most `Q`, the numbers of conclusion 1 of `FieldMultiplier.__call__` are all the
coefficients of `w f_i b_j' c_l'`. -/
theorem _CellFormPart3._xk_diagonal.nothing_cut_off {k : Kind} {Q deg x : ℕ} (hx : x ≤ 1)
    {mm_r : cells.field_products.RealProduct k ((Q + deg + 3) * (Q + 1)) (deg + 1) (9 * (deg + 1))}
    {mm_z : cells.field_products.RealProduct k ((Q + deg + 1) * (Q + 1)) (deg + 1) ((Q + deg + 3) * (Q + 1) * 9)}
    (mm_r_encloses : ProductEncloses mm_r) (mm_z_encloses : ProductEncloses mm_z)
    {on_r : BallMat .real ((Q + deg + 3) * (Q + 1)) (deg + 1)}
    {on_z : BallMat .real ((Q + deg + 1) * (Q + 1)) (deg + 1)}
    {f : Fin 9 → Fin (deg + 1) → Fin (deg + 1) → NumOf k} {r1 r2 z1 z2 : ℝ} {L w : Polynomial ℝ}
    {P Qz b cz : ℕ → Polynomial ℝ} (weight : L * w = Polynomial.X ^ (1 + x))
    (on_r_encloses : ∀ (j : Fin (Q + deg + 3)) (j' : Fin (Q + 1)) (a : Fin (deg + 1)),
      (on_r (finProdFinEquiv (j, j')) a).Encloses
        ((∫ r in r1..r2, (L * w * P a.val * b j.val * b j'.val).eval r : ℝ) : ℂ))
    (on_z_encloses : ∀ (l : Fin (Q + deg + 1)) (l' : Fin (Q + 1)) (c : Fin (deg + 1)),
      (on_z (finProdFinEquiv (l, l')) c).Encloses ((∫ z in z1..z2, (Qz c.val * cz l.val * cz l'.val).eval z : ℝ) : ℂ))
    {out : Fin 9 → BallMat k (nF Q deg) (nS Q)}
    (ran : (out, false) ∈ FieldMultiplier.__call__ mm_r mm_z on_r on_z f)
    (bdeg : ∀ j < Q + deg + 3, (b j).degree = j) (cdeg : ∀ l < Q + deg + 1, (cz l).degree = l)
    (borth : ∀ j < Q + deg + 3, ∀ m < Q + deg + 3, (∫ r in r1..r2, (L * b j * b m).eval r) = if j = m then 1 else 0)
    (corth : ∀ l < Q + deg + 1, ∀ m < Q + deg + 1, (∫ z in z1..z2, (cz l * cz m).eval z) = if l = m then 1 else 0)
    (Pdeg : ∀ a ≤ deg, (P a).natDegree ≤ a) (Qdeg : ∀ a ≤ deg, (Qz a).natDegree ≤ a)
    (wdeg : w.natDegree ≤ 1 + x) (i : Fin 9) (j' l' : Fin (Q + 1)) (r z : ℝ) :
    ((w.eval r : ℝ) : ℂ) * fieldValue f P Qz i r z * (((b j'.val).eval r : ℝ) : ℂ) *
        (((cz l'.val).eval z : ℝ) : ℂ) =
      ∑ j : Fin (Q + deg + 3), ∑ l : Fin (Q + deg + 1),
        cellIntegral f P Qz b cz x r1 r2 z1 z2 i j.val l.val j'.val l'.val *
          (((b j.val).eval r : ℝ) : ℂ) * (((cz l.val).eval z : ℝ) : ℂ) := by
  have h := (FieldMultiplier.__call__.contract (x := x) (b := b) (cz := cz) mm_r_encloses mm_z_encloses weight
    on_r_encloses on_z_encloses ran).2 bdeg cdeg borth corth Pdeg Qdeg
  have a := j'.isLt
  have c := l'.isLt
  exact h i j' l' (by omega) (by omega) r z

private lemma expand_sum {nf N : ℕ} (m : Fin 9 → Matrix (Fin nf) (Fin N) ℂ) (κ F : Fin 9 → ℂ) (e : Fin nf → ℂ)
    (φ : Fin N → ℂ) (wr : ℂ) (h : ∀ g q, ∑ p, m g p q * e p = wr * F g * φ q) (q : Fin N) :
    ∑ p, (∑ g, κ g * m g p q) * e p = wr * (∑ g, κ g * F g) * φ q := by
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, h]
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun g _ => by ring

private lemma sum_mulVec_mul {nf c : ℕ} (A : Fin nf → Fin c → ℂ) (σ : Fin c → ℂ) (e : Fin nf → ℂ) :
    ∑ p, (∑ q, A p q * σ q) * e p = ∑ q, (∑ p, A p q * e p) * σ q := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by ring

private lemma lg_field (F : Fin 9 → ℂ) (c : Fin 3) (s : Fin 9) :
    ∑ g, lgT g c s * F g =
      LG (Matrix.of fun a a' => F (finProdFinEquiv (a, a') : Fin 9)) c (split3 s).1 (split3 s).2 := by
  rw [← lg_identity]
  refine Finset.sum_congr rfl fun g _ => ?_
  have back : (finProdFinEquiv ((split3 g).1, (split3 g).2) : Fin 9) = g :=
    (finProdFinEquiv (m := 3) (n := 3)).apply_symm_apply g
  simp only [Matrix.of_apply, back]

/-- **`A_s` is made of `r̂ r^x (-C* S C s + 1/2 L_G v)`**, at one point: `e` are the basis values at the places of the
output, `φ` those of the input degrees, `wr` the weight, `FS`, `FG` the entries of `S` and `G`. `σ`, `ν` are any
coefficients of `s` and `v`. The entry `(s, t)` of `C* S C` is `Σ_ab (C*)_sa S_ab C_bt`. -/
theorem _CellFormPart3._xk_diagonal.asX_function (Q : ℕ) {nf : ℕ} (e : Fin nf → ℂ) (φ : Fin (nS Q) → ℂ) (wr : ℂ)
    (FS FG : Fin 9 → ℂ) (mS mG : Fin 9 → Matrix (Fin nf) (Fin (nS Q)) ℂ)
    (hS : ∀ g q, ∑ p, mS g p q * e p = wr * FS g * φ q) (hG : ∀ g q, ∑ p, mG g p q * e p = wr * FG g * φ q)
    (σ : Fin (9 * nS Q) → ℂ) (ν : Fin (3 * nV Q) → ℂ) (s : Fin 9) :
    ∑ p, (asX Q id mS mG *ᵥ Fin.append σ ν) (finProdFinEquiv (s, p)) * e p =
      wr * (-(∑ t : Fin 9, ∑ q, (∑ a : Fin 3, ∑ b : Fin 3,
                curlMatᴴ s a * FS (finProdFinEquiv (a, b) : Fin 9) * curlMat b t) *
              (σ (finProdFinEquiv (t, q)) * φ q)) +
        1 / 2 * ∑ c : Fin 3, ∑ q, LG (Matrix.of fun a a' => FG (finProdFinEquiv (a, a') : Fin 9)) c (split3 s).1
            (split3 s).2 * (ν (finProdFinEquiv (c, q)) * φ (lowv Q q))) := by
  have row : ∀ p, (asX Q id mS mG *ᵥ Fin.append σ ν) (finProdFinEquiv (s, p)) =
      (∑ cc, (-(cX id mS (finProdFinEquiv (s, p)) cc)) * σ cc) +
        ∑ cc, (1 / 2 * lvX Q id mG (finProdFinEquiv (s, p)) cc) * ν cc := by
    intro p
    simp only [Matrix.mulVec, dotProduct]
    rw [Fin.sum_univ_add]
    simp only [asX, hcatM, Matrix.of_apply, Fin.append_left, Fin.append_right, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul]
  simp_rw [row, add_mul]
  rw [Finset.sum_add_distrib, sum_mulVec_mul (fun p cc => -(cX id mS (finProdFinEquiv (s, p)) cc)) σ e,
    sum_mulVec_mul (fun p cc => 1 / 2 * lvX Q id mG (finProdFinEquiv (s, p)) cc) ν e, sum_split (a := 9) (b := nS Q),
    sum_split (a := 3) (b := nV Q), mul_add]
  have S_col : ∀ t q, ∑ p, -(cX id mS (finProdFinEquiv (s, p)) (finProdFinEquiv (t, q))) * e p =
      -(wr * (∑ a : Fin 3, ∑ b : Fin 3, curlMatᴴ s a * FS (finProdFinEquiv (a, b) : Fin 9) * curlMat b t) * φ q) := by
    intro t q
    have k := expand_sum mS (fun g => (curlZ (split3 g).1 s : ℂ) * (curlZ (split3 g).2 t : ℂ)) FS e φ wr hS q
    have c : ∀ p, cX id mS (finProdFinEquiv (s, p)) (finProdFinEquiv (t, q)) =
        ∑ g, ((curlZ (split3 g).1 s : ℂ) * (curlZ (split3 g).2 t : ℂ)) * mS g p q := by
      intro p
      simp only [cX, Matrix.of_apply, Equiv.symm_apply_apply, id]
    simp_rw [c, neg_mul]
    rw [Finset.sum_neg_distrib, k]
    congr 3
    rw [sum_split (a := 3) (b := 3)]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have g : split3 (finProdFinEquiv (a, b) : Fin 9) = (a, b) := finProdFinEquiv.symm_apply_apply (a, b)
    simp only [g, curlMat, Matrix.conjTranspose_apply, Matrix.of_apply, star_intCast]
    ring
  have G_col : ∀ c q, ∑ p, (1 / 2 * lvX Q id mG (finProdFinEquiv (s, p)) (finProdFinEquiv (c, q))) * e p =
      1 / 2 * (wr * LG (Matrix.of fun a a' => FG (finProdFinEquiv (a, a') : Fin 9)) c (split3 s).1 (split3 s).2 *
        φ (lowv Q q)) := by
    intro c q
    have k := expand_sum mG (fun g => lgT g c s) FG e φ wr hG (lowv Q q)
    have l : ∀ p, lvX Q id mG (finProdFinEquiv (s, p)) (finProdFinEquiv (c, q)) =
        ∑ g, lgT g c s * mG g p (lowv Q q) := by
      intro p
      simp only [lvX, lgExact, Matrix.of_apply, Equiv.symm_apply_apply, id]
    simp_rw [l, mul_assoc]
    rw [← Finset.mul_sum, k, lg_field, mul_assoc]
  simp_rw [S_col, G_col]
  congr 1
  · simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib, neg_mul, mul_neg]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => by ring
  · rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by ring

/-- **`A_v` and `Y` are made of `r̂ r^x L_G^T s`** (no conjugate, no factor 1/2): component `c` is `Σ_t (L_G e_c)_t s_t`.
`A_v` with `x = 0`, `Y` with `x = 1`. -/
theorem _CellFormPart3._xk_diagonal.ltX_function (Q : ℕ) {nf : ℕ} (e : Fin nf → ℂ) (φ : Fin (nS Q) → ℂ) (wr : ℂ)
    (FG : Fin 9 → ℂ) (mG : Fin 9 → Matrix (Fin nf) (Fin (nS Q)) ℂ)
    (hG : ∀ g q, ∑ p, mG g p q * e p = wr * FG g * φ q) (σ : Fin (9 * nS Q) → ℂ) (c : Fin 3) :
    ∑ p, (ltX id mG *ᵥ σ) (finProdFinEquiv (c, p)) * e p =
      wr * ∑ t : Fin 9, ∑ q, LG (Matrix.of fun a a' => FG (finProdFinEquiv (a, a') : Fin 9)) c (split3 t).1
        (split3 t).2 * (σ (finProdFinEquiv (t, q)) * φ q) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_mulVec_mul, sum_split (a := 9) (b := nS Q), Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have k := expand_sum mG (fun g => lgT g c t) FG e φ wr hG q
  have l : ∀ p, ltX id mG (finProdFinEquiv (c, p)) (finProdFinEquiv (t, q)) = ∑ g, lgT g c t * mG g p q := by
    intro p
    simp only [ltX, lgExact, Matrix.of_apply, Equiv.symm_apply_apply, id]
  simp_rw [l]
  rw [k, lg_field]
  ring

/-- **`A_s`, `A_v`, `Y` are the rows of these matrices at the places of the tail** (`tailMap_spec`): that is `1 - P_Q`,
for `A_v` `1 - P_(Q-1)`. -/
theorem _CellFormPart3._xk_diagonal.tail_rows (Q deg : ℕ) (X : Fin h → TailsX (nF Q deg) (nS Q)) (a : Fin h) :
    (∀ x s i, (asA Q deg X a *ᵥ x) (finProdFinEquiv (s, i)) =
      (asX Q id (X a).s (X a).g0 *ᵥ x) (finProdFinEquiv (s, tailMap (Q + deg + 3) (Q + deg + 1) (Q + 1) i))) ∧
    (∀ x c i, (avA Q deg X a *ᵥ x) (finProdFinEquiv (c, i)) =
      (ltX id (X a).g0 *ᵥ x) (finProdFinEquiv (c, tailMap (Q + deg + 3) (Q + deg + 1) Q i))) ∧
    (∀ x c i, (yA Q deg X a *ᵥ x) (finProdFinEquiv (c, i)) =
      (ltX id (X a).g1 *ᵥ x) (finProdFinEquiv (c, tailMap (Q + deg + 3) (Q + deg + 1) (Q + 1) i))) := by
  refine ⟨fun x s i => ?_, fun x c i => ?_, fun x c i => ?_⟩
  · simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun cc _ => ?_
    congr 1
    refine Fin.addCases (fun t => ?_) (fun t => ?_) cc <;>
      simp only [asA, asX, hcatM, Matrix.of_apply, Fin.append_left, Fin.append_right, Matrix.neg_apply,
        Matrix.smul_apply, cX, lvX, Equiv.symm_apply_apply, id]
  · simp only [Matrix.mulVec, dotProduct, avA, ltX, Matrix.of_apply, Equiv.symm_apply_apply, id]
  · simp only [Matrix.mulVec, dotProduct, yA, ltX, Matrix.of_apply, Equiv.symm_apply_apply, id]

/-! ## Added by the second reader

The second reader's own work, read since by a further reader: one corollary of `lg_tables`, small cases worked by
hand, and examples that the hypotheses can hold together. -/

/-! ### `lg_tables` with the integrals of the page -/

/-- `M(s, c; p, q)` of the page: `∫∫ r^(1+x) (L_G e_c)_s phi_p phi_q`, `G` the field with `G_ab = f_(3a+b)`,
`phi_(j,l) = b_j cz_l`. -/
noncomputable def lgIntegral {k : Kind} {deg Q : ℕ} (f : Fin 9 → Fin (deg + 1) → Fin (deg + 1) → NumOf k)
    (P Qz b cz : ℕ → Polynomial ℝ) (x : ℕ) (r1 r2 z1 z2 : ℝ) (s : Fin 9) (c : Fin 3) (p q : Fin (nS Q)) : ℂ :=
  ∫ r in r1..r2, ∫ z in z1..z2, ((r ^ (1 + x) : ℝ) : ℂ) *
    LG (Matrix.of fun a a' => cells.field_products.fieldValue f P Qz (finProdFinEquiv (a, a') : Fin 9) r z) c
      (split3 s).1 (split3 s).2 *
    (((b (finProdFinEquiv.symm p).1).eval r : ℝ) : ℂ) * (((cz (finProdFinEquiv.symm p).2).eval z : ℝ) : ℂ) *
    (((b (finProdFinEquiv.symm q).1).eval r : ℝ) : ℂ) * (((cz (finProdFinEquiv.symm q).2).eval z : ℝ) : ℂ)

/-! ### Small cases by hand -/

/-- `L_G c = [G c]_x - 1/2 [c]_x G^T` for `G = 1` is `1/2 [c]_x`: the diagonal places of the fixed table (twice). -/
example : ∀ (c : Fin 3) (s : Fin 9), lg2 0 c s + lg2 4 c s + lg2 8 c s = eps (split3 s).1 c (split3 s).2 := by decide

/-- `G = E_01` (place 1), not symmetric, so the transpose counts: `L_G e_1 = [e_0]_x` and `L_G e_0` has the one
entry `-1/2` at `(2, 0)`. -/
example : (∀ s : Fin 9, lg2 1 1 s = if s = 5 then -2 else if s = 7 then 2 else 0) ∧
    ∀ s : Fin 9, lg2 1 0 s = if s = 6 then -1 else 0 := by decide

/-- `_own_terms` with 1x1 blocks: `K = 3`, `E = (1 2; 2 5)`, `E_top = (0 0; 0 1)`, `e = 1`, `e_om = 0`, `a_vK = 1`.
The value of `energy` at `y = 0`, `x = 1` is that of `E - E_top = (1 2; 2 4)` at `(-3, 1)`: `9 - 12 + 4 = 1`. -/
example : qf (formT (shiftMat (!![3] : Matrix (Fin 1) (Fin 1) ℂ))
    (comb true 1 0 1 (!![1, 2; 2, 5] : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℂ) 0 !![0, 0; 0, 1]))
    (Fin.append ![0] ![1]) = 1 := by
  rw [qf_formT_shift]
  have v : (Fin.append (![0] - (!![3] : Matrix (Fin 1) (Fin 1) ℂ) *ᵥ ![1]) ![1] : Fin (1 + 1) → ℂ) = ![-3, 1] := by
    funext i
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;> rw [Subsingleton.elim a 0]
    · rw [Fin.append_left]; simp
    · rw [Fin.append_right]; rfl
  rw [v]
  simp [comb, qf, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  norm_num

/-- `xk_constant`: `Q = 1`, `h = 2`, `a_s = a_om = 1`, `a_v = 2`, `beta_s = 3`, `beta_v = 5`. Then `A = 9`,
`c(2) = 4/15`, `c(1) = 1/3`: the factors are `20 · 9 · (4/15) / 3 = 16` and `20 · 4 · (1/3) / 5 = 16/3`; on the axis 0. -/
example : (⟨1, 1, 2, 3, 5, 2, false⟩ : XkNums).fs 1 = 16 ∧ (⟨1, 1, 2, 3, 5, 2, false⟩ : XkNums).fv 1 = 16 / 3 ∧
    (⟨1, 1, 2, 3, 5, 2, true⟩ : XkNums).fs 1 = 0 ∧ (⟨1, 1, 2, 3, 5, 2, true⟩ : XkNums).fv 1 = 0 := by
  norm_num [XkNums.fs, XkNums.fv, curlA, rstep, max_def]

/-- `_xk_diagonal`, the factors: `r_low = 1/2`, `theta = 1/4`, `m = 3`, `w = (1/3, 1/5)`. A band mode `n = 1` with
`Lam_s = 7`: without `Lam_v` it is `f (5/4) / (7/3) = 30/7` and `f · 5 / (4 · 7 · 4 / 5) = 25/14`, `f = 8`; with
`Lam_v = 3` it is `24/7` and `10/3`. A mode with `beta = (2, 3)`: `3/2` and `5/12`. -/
example : factors (1 / 2) (1 / 4) 3 (1 / 3) (1 / 5) (.band 1 7 none) = (30 / 7, 0, 25 / 14) ∧
    factors (1 / 2) (1 / 4) 3 (1 / 3) (1 / 5) (.band 1 7 (some 3)) = (24 / 7, 10 / 3, 0) ∧
    factors (1 / 2) (1 / 4) 3 (1 / 3) (1 / 5) (.mode 2 3) = (3 / 2, 5 / 12, 0) := by
  norm_num [factors]

section examples

open Polynomial

/-! ### The hypotheses can hold together -/

private lemma int_poly4 (s a b c e g : ℝ) (f : ℝ → ℝ)
    (hf : ∀ x, f x = s * (a + b * x + c * x ^ 2 + e * x ^ 3 + g * x ^ 4)) :
    (∫ x in (0 : ℝ)..1, f x) = s * (a + b / 2 + c / 3 + e / 4 + g / 5) := by
  have i : ∀ (t : ℝ) (n : ℕ), IntervalIntegrable (fun x : ℝ => t * x ^ n) MeasureTheory.volume 0 1 := fun t n =>
    (continuous_const.mul (continuous_pow n)).intervalIntegrable _ _
  have e' : f = fun x => s * (a * x ^ 0 + b * x ^ 1 + c * x ^ 2 + e * x ^ 3 + g * x ^ 4) := by
    funext x; rw [hf]; ring
  rw [e', intervalIntegral.integral_const_mul]
  congr 1
  rw [intervalIntegral.integral_add ((((i a 0).add (i b 1)).add (i c 2)).add (i e 3)) (i g 4),
    intervalIntegral.integral_add (((i a 0).add (i b 1)).add (i c 2)) (i e 3),
    intervalIntegral.integral_add ((i a 0).add (i b 1)) (i c 2), intervalIntegral.integral_add (i a 0) (i b 1)]
  simp only [intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  try ring

/-- The classical fact that `tail_bound` takes as a hypothesis is true in a case that it covers (`[0, 1]`, up to
degree 2). -/
theorem legOrtho_example : LegOrtho 0 1 2 := by
  have h0 : shiftedLegendre 0 = 1 := by simp [shiftedLegendre]
  have h1 : shiftedLegendre 1 = 1 - 2 * X := by
    simp [shiftedLegendre, Finset.sum_range_succ]; ring
  have h2 : shiftedLegendre 2 = 1 - 6 * X + 6 * X ^ 2 := by
    simp [shiftedLegendre, Finset.sum_range_succ, Nat.choose]; ring
  have e0 : ∀ x, (legPoly 0 1 0).eval x = 1 := by
    intro x
    unfold legPoly; rw [h0]
    simp [eval_comp]
  have e1 : ∀ x, (legPoly 0 1 1).eval x = Real.sqrt 3 * (2 * x - 1) := by
    intro x
    have s : ((2 * ((1 : ℕ) : ℝ) + 1) / (1 - 0)) = 3 := by norm_num
    unfold legPoly; rw [h1, s]
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_one, Polynomial.map_ofNat, Polynomial.map_X,
      eval_mul, eval_C, eval_comp, eval_sub, eval_add, eval_one, eval_ofNat, eval_X]
    ring
  have e2 : ∀ x, (legPoly 0 1 2).eval x = Real.sqrt 5 * (6 * x ^ 2 - 6 * x + 1) := by
    intro x
    have s : ((2 * ((2 : ℕ) : ℝ) + 1) / (1 - 0)) = 5 := by norm_num
    unfold legPoly; rw [h2, s]
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one,
      Polynomial.map_ofNat, Polynomial.map_X, eval_mul, eval_C, eval_comp, eval_sub, eval_add, eval_pow, eval_one,
      eval_ofNat, eval_X]
    ring
  have s3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have s5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  intro i hi j hj
  interval_cases i <;> interval_cases j
  · rw [int_poly4 1 1 0 0 0 0 _ (fun x => by simp only [eval_mul, e0]; ring)]; norm_num
  · rw [int_poly4 (Real.sqrt 3) (-1) 2 0 0 0 _ (fun x => by simp only [eval_mul, e0, e1]; ring)]; norm_num
  · rw [int_poly4 (Real.sqrt 5) 1 (-6) 6 0 0 _ (fun x => by simp only [eval_mul, e0, e2]; ring)]; norm_num
  · rw [int_poly4 (Real.sqrt 3) (-1) 2 0 0 0 _ (fun x => by simp only [eval_mul, e0, e1]; ring)]; norm_num
  · rw [int_poly4 (Real.sqrt 3 * Real.sqrt 3) 1 (-4) 4 0 0 _ (fun x => by simp only [eval_mul, e1]; ring), s3]
    norm_num
  · rw [int_poly4 (Real.sqrt 3 * Real.sqrt 5) (-1) 8 (-18) 12 0 _ (fun x => by simp only [eval_mul, e1, e2]; ring)]
    norm_num
  · rw [int_poly4 (Real.sqrt 5) 1 (-6) 6 0 0 _ (fun x => by simp only [eval_mul, e0, e2]; ring)]; norm_num
  · rw [int_poly4 (Real.sqrt 3 * Real.sqrt 5) (-1) 8 (-18) 12 0 _ (fun x => by simp only [eval_mul, e1, e2]; ring)]
    norm_num
  · rw [int_poly4 (Real.sqrt 5 * Real.sqrt 5) 1 (-12) 48 (-72) 36 _ (fun x => by simp only [eval_mul, e2]; ring), s5]
    norm_num

/-- `xk_constant.tail_bound`. -/
example (s : Fin (9 * nS (0 + 1)) → ℂ) (w : Fin (3 * nV (0 + 1)) → ℂ) :=
  _CellFormPart2.xk_constant.tail_bound ⟨1, 1, 1, 1, 1, 1, false⟩ 0 2 (r1 := 0) (r2 := 1) one_pos rfl (by norm_num)
    one_pos one_pos legOrtho_example le_rfl s w

end examples

end cells.cell_form
