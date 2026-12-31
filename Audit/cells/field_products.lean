import Audit.Common.BallMatrix
import Audit.arith.backends

/-!
# `cells/field_products.py`: `FieldMultiplier.__call__` (lines 48-61)

Page: `field_products.md`. Only this function is here.

What the statements take from others:
* **`ar.mm`** for a real table and a factor of kind `k`: `realMM`, which is `BallBackend.mm` of `Audit/arith/backends.lean`
  for one backend object. `FieldMultiplier.__call__` takes the two products as parameters; `productEncloses_mm` says
  that `realMM` has the property `ProductEncloses` that the contract asks of them, and `contract_backend` is the contract
  for the program's own call. It assumes `BackendFits S`: the tables of moduli of the object fit (only the long way reads
  them; supplier: the maker of `ar`, `ModuliPlan.__init__`, `device_struct`). The short way is modelled with the
  switch value `summation = 'two_pass'` (the default).
* **What the existence statements do not say.** In the model of the short way the mark is off if both factors pass the
  test of the low words (`_check_normalised`), and it is left open otherwise. So `realMM.exists_result` and
  `exists_backend` show a run of the model with the mark off also for factors on which the program reports. That the
  program's factors pass the test (tables of `table_of`, stored data, a result of the first product with finite radii)
  is by reading.

And as visible hypotheses:
* **The tables** `table_of(triple_table(...))` of `_tables` (lines 41-46): `on_r`, `on_z` enclose the integrals that
  `field_products.md`, `triple_table`, concludes (it has no Lean). The weight `w` chosen in line 44 satisfies
  `L w = r^(1+x)`.
* **The bases** (`IntervalBasis`, `cells/cell_geometry.md`), for conclusion 2 only: `b j` and `cz l` have degree `j` and
  `l`, they are orthonormal (for the weight `L` and for 1), and `P a`, `Q a` (the Legendre polynomials of the models,
  `p_a` on `[r1, r2]` and on `[z1, z2]`) have degree at most `a`. The page takes `cz` on `[0, H]`; here it is the same
  basis moved by `z1`.

The store `self.tables` only returns the tables of an earlier call again.
-/

open NSOrbit NSOrbit.KitFloat Common arith.backends
open scoped Matrix Polynomial
open Polynomial (C X)

namespace cells.field_products

/-- One call of `ar.mm` with a real left factor (a table) and a right factor of kind `k`: the product and the mark in
the fault word. -/
abbrev RealProduct (k : Kind) (m l n : ℕ) := BallMat .real m l → BallMat k l n → Prog (BallMat k m n × Bool)

/-- `arith/backends.md`, `BallBackend.mm`, conclusion 1: without a report the result encloses the product. -/
def ProductEncloses {k : Kind} {m l n : ℕ} (mm : RealProduct k m l n) : Prop :=
  ∀ A B P, (P, false) ∈ mm A B → ∀ X Y, EnclosesMat A X → EnclosesMat B Y → EnclosesMat P (X * Y)

/-- `ar.mm` of the one backend object `S`, `dispatch`, `smw` for a real left factor and a right factor of kind `k`. -/
noncomputable def realMM (M : ArithModel) (S : arith.MatrixCallsLong.Backend) (dispatch : Bool) (smw : ℕ) {m l n : ℕ} :
    (k : Kind) → RealProduct k m l n
  | .real => fun A B => BallBackend.mm M S dispatch smw (k₁ := .real) (k₂ := .real) A B
  | .complex => fun A B => BallBackend.mm M S dispatch smw (k₁ := .real) (k₂ := .complex) A B

/-- It encloses the product, for all sizes. -/
theorem productEncloses_mm (M : ArithModel) (S : arith.MatrixCallsLong.Backend)
    (fits : arith.MatrixCallsLong.BackendFits S) (dispatch : Bool) (smw : ℕ) (k : Kind) (m l n : ℕ) :
    ProductEncloses (realMM M S dispatch smw k : RealProduct k m l n) := by
  cases k <;> intro A B P h X Y hX hY <;>
    exact (BallBackend.mm.contract M S fits dispatch smw A B h rfl X Y hX hY).1

/-- On the short way the model has a run of `ar.mm` with the mark off (see the head of the file: nothing is said here
about the test of the low words). `mm_short .real k` is the test of `mm` for a real left factor: at most 160 terms, or
the `smw` test. `direct` is what the one-pass sum asks for more than 2000000 columns. -/
theorem realMM.exists_result (M : ArithModel) (S : arith.MatrixCallsLong.Backend) (dispatch : Bool) (smw : ℕ) (k : Kind)
    {m l n : ℕ} (A : BallMat .real m l) (B : BallMat k l n) (short : arith.MatrixCalls.mm_short .real k dispatch smw m l n)
    (direct : 2000000 < n → l < 2048 ∧ m < 262144) : ∃ P, (P, false) ∈ realMM M S dispatch smw k A B := by
  cases k <;> exact arith.MatrixCalls.exists_mm M dispatch smw _ A B short direct

/-- `FieldMultiplier.__call__`, lines 53-61, after the tables `on_r`, `on_z` are there. `f i a c` is the coefficient
of `p_a(r) p_c(z)` in the `i`-th function; `terms = d + 1`. Rows of a table: `j n_in + j'`.

Line 55: `f.transpose(0, 1).reshape(terms, -1)` has row `a` and column `i terms + c`. Line 56: the view is
`u.reshape(-1, terms).t()`, with row `c` and column `(j n_in + j') n_f + i`. Lines 58-59: the entry
`(i, j jz + l, j' n_in + l')` of the result is the entry `(l n_in + l', (j n_in + j') n_f + i)` of `both`. -/
noncomputable irreducible_def FieldMultiplier.__call__ {k : Kind} {n_f n_in jr jz d : ℕ}
    (mm_r : RealProduct k (jr * n_in) (d + 1) (n_f * (d + 1)))
    (mm_z : RealProduct k (jz * n_in) (d + 1) (jr * n_in * n_f))
    (on_r : BallMat .real (jr * n_in) (d + 1)) (on_z : BallMat .real (jz * n_in) (d + 1))
    (f : Fin n_f → Fin (d + 1) → Fin (d + 1) → NumOf k) :
    Prog ((Fin n_f → BallMat k (jr * jz) (n_in * n_in)) × Bool) := do
  let by_r ← mm_r on_r (BallBackend.data fun a ic => f (finProdFinEquiv.symm ic).1 a (finProdFinEquiv.symm ic).2)
  let both ← mm_z on_z fun c col =>
    by_r.1 (finProdFinEquiv.symm col).1 (finProdFinEquiv ((finProdFinEquiv.symm col).2, c))
  return (fun i jl jl' =>
    both.1 (finProdFinEquiv ((finProdFinEquiv.symm jl).2, (finProdFinEquiv.symm jl').2))
      (finProdFinEquiv (finProdFinEquiv ((finProdFinEquiv.symm jl).1, (finProdFinEquiv.symm jl').1), i)),
    by_r.2 || both.2)

theorem FieldMultiplier.__call__.exists_result {k : Kind} {n_f n_in jr jz d : ℕ}
    {mm_r : RealProduct k (jr * n_in) (d + 1) (n_f * (d + 1))}
    {mm_z : RealProduct k (jz * n_in) (d + 1) (jr * n_in * n_f)}
    (hr : ∀ A B, ∃ P, P ∈ mm_r A B) (hz : ∀ A B, ∃ P, P ∈ mm_z A B)
    (on_r : BallMat .real (jr * n_in) (d + 1)) (on_z : BallMat .real (jz * n_in) (d + 1))
    (f : Fin n_f → Fin (d + 1) → Fin (d + 1) → NumOf k) :
    ∃ out, out ∈ FieldMultiplier.__call__ mm_r mm_z on_r on_z f := by
  rw [FieldMultiplier.__call___def]
  exact Prog.exists_bind (hr _ _) fun _ _ => Prog.exists_bind (hz _ _) fun _ _ => Prog.exists_pure _

/-! ### The expansion in an orthonormal basis of polynomials -/

private lemma span_of_degree (b : ℕ → ℝ[X]) : ∀ (N : ℕ), (∀ k < N, (b k).degree = k) → ∀ g : ℝ[X],
    g.degree < N → ∃ α : ℕ → ℝ, g = ∑ k ∈ Finset.range N, C (α k) * b k := by
  intro N
  induction N with
  | zero =>
    intro _ g hg
    refine ⟨0, ?_⟩
    rw [Finset.sum_range_zero]
    rw [Polynomial.degree_lt_iff_coeff_zero] at hg
    ext m
    rw [hg m (Nat.zero_le m), Polynomial.coeff_zero]
  | succ N ih =>
    intro deg g hg
    have bN := deg N (Nat.lt_succ_self N)
    have lc : (b N).coeff N ≠ 0 := Polynomial.coeff_ne_zero_of_eq_degree bN
    set t := g.coeff N / (b N).coeff N with ht
    have h : (g - C t * b N).degree < N := by
      rw [Polynomial.degree_lt_iff_coeff_zero] at hg ⊢
      intro m hm
      rcases hm.eq_or_lt with rfl | hm
      · rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, ht, div_mul_cancel₀ _ lc, sub_self]
      · have z : (b N).coeff m = 0 :=
          Polynomial.coeff_eq_zero_of_degree_lt (by rw [bN]; exact_mod_cast hm)
        rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, z, hg m hm, mul_zero, sub_zero]
    obtain ⟨α, hα⟩ := ih (fun k hk => deg k (by omega)) _ h
    refine ⟨Function.update α N t, ?_⟩
    have same : ∑ k ∈ Finset.range N, C (Function.update α N t k) * b k =
        ∑ k ∈ Finset.range N, C (α k) * b k :=
      Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.mem_range.1 hk).ne]
    rw [Finset.sum_range_succ, Function.update_self, same, ← hα]
    ring

private lemma expand (L : ℝ[X]) (b : ℕ → ℝ[X]) (N : ℕ) (s t : ℝ) (deg : ∀ k < N, (b k).degree = k)
    (orth : ∀ j < N, ∀ k < N, (∫ r in s..t, (L * b j * b k).eval r) = if j = k then 1 else 0)
    (g : ℝ[X]) (hg : g.degree < N) (r : ℝ) :
    g.eval r = ∑ k : Fin N, (∫ y in s..t, (L * g * b k.val).eval y) * (b k.val).eval r := by
  obtain ⟨α, hα⟩ := span_of_degree b N deg g hg
  have coeff : ∀ j < N, (∫ y in s..t, (L * g * b j).eval y) = α j := by
    intro j hj
    have e : ∀ y, (L * g * b j).eval y = ∑ k ∈ Finset.range N, α k * (L * b k * b j).eval y := by
      intro y
      conv_lhs => rw [hα]
      simp only [Polynomial.eval_mul, Polynomial.eval_finsetSum, Polynomial.eval_C, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp_rw [e]
    rw [intervalIntegral.integral_finsetSum fun k _ =>
      (by fun_prop : Continuous fun y => α k * (L * b k * b j).eval y).intervalIntegrable _ _]
    simp_rw [intervalIntegral.integral_const_mul]
    rw [Finset.sum_eq_single j]
    · rw [orth j hj j hj, if_pos rfl, mul_one]
    · intro k hk hkj
      rw [orth k (Finset.mem_range.1 hk) j hj, if_neg hkj, mul_zero]
    · exact fun h => absurd (Finset.mem_range.2 hj) h
  conv_lhs => rw [hα]
  rw [Polynomial.eval_finsetSum, Finset.sum_range]
  exact Finset.sum_congr rfl fun k _ => by rw [coeff k.val k.isLt, Polynomial.eval_mul, Polynomial.eval_C]

/-! ### The contract -/

private lemma iterated {n m : ℕ} (s t s' t' : ℝ) (g : Fin n → Fin m → ℂ) (R : Fin n → ℝ → ℝ) (Z : Fin m → ℝ → ℝ)
    (hR : ∀ a, Continuous (R a)) (hZ : ∀ c, Continuous (Z c)) :
    (∫ r in s..t, ∫ z in s'..t', ∑ a, ∑ c, g a c * (R a r : ℂ) * (Z c z : ℂ)) =
      ∑ a, ∑ c, g a c * ((∫ r in s..t, R a r : ℝ) : ℂ) * ((∫ z in s'..t', Z c z : ℝ) : ℂ) := by
  have inner : ∀ r, (∫ z in s'..t', ∑ a, ∑ c, g a c * (R a r : ℂ) * (Z c z : ℂ)) =
      ∑ a, ∑ c, g a c * (R a r : ℂ) * ((∫ z in s'..t', Z c z : ℝ) : ℂ) := by
    intro r
    rw [intervalIntegral.integral_finsetSum fun a _ => (by fun_prop :
      Continuous fun z => ∑ c, g a c * (R a r : ℂ) * (Z c z : ℂ)).intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [intervalIntegral.integral_finsetSum fun c _ => (by fun_prop :
      Continuous fun z => g a c * (R a r : ℂ) * (Z c z : ℂ)).intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  simp_rw [inner]
  rw [intervalIntegral.integral_finsetSum fun a _ => (by fun_prop :
    Continuous fun r => ∑ c, g a c * (R a r : ℂ) * ((∫ z in s'..t', Z c z : ℝ) : ℂ)).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [intervalIntegral.integral_finsetSum fun c _ => (by fun_prop :
    Continuous fun r => g a c * (R a r : ℂ) * ((∫ z in s'..t', Z c z : ℝ) : ℂ)).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]

private lemma sum_order {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] (g : α → β → γ → δ → ℂ) :
    ∑ a, ∑ c, ∑ j, ∑ l, g a c j l = ∑ j, ∑ l, ∑ c, ∑ a, g a c j l := by
  calc ∑ a, ∑ c, ∑ j, ∑ l, g a c j l = ∑ p : α × β, ∑ q : γ × δ, g p.1 p.2 q.1 q.2 := by
        simp only [Fintype.sum_prod_type]
    _ = ∑ q : γ × δ, ∑ p : α × β, g p.1 p.2 q.1 q.2 := Finset.sum_comm
    _ = ∑ j, ∑ l, ∑ a, ∑ c, g a c j l := by simp only [Fintype.sum_prod_type]
    _ = _ := Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => Finset.sum_comm

/-- The function `f_i(r, z) = sum_{a,c} f_{iac} p_a(r) p_c(z)`. -/
noncomputable def fieldValue {k : Kind} {n_f d : ℕ} (f : Fin n_f → Fin (d + 1) → Fin (d + 1) → NumOf k)
    (P Q : ℕ → ℝ[X]) (i : Fin n_f) (r z : ℝ) : ℂ :=
  ∑ a, ∑ c, (f i a c).val * (((P a.val).eval r : ℝ) : ℂ) * (((Q c.val).eval z : ℝ) : ℂ)

/-- The integral of `field_products.md`, conclusion 1:
`∫∫ r^(1+x) f_i b_j c_l b_j' c_l' dr dz` over the cell. -/
noncomputable def cellIntegral {k : Kind} {n_f d : ℕ} (f : Fin n_f → Fin (d + 1) → Fin (d + 1) → NumOf k)
    (P Q b cz : ℕ → ℝ[X]) (x : ℕ) (r1 r2 z1 z2 : ℝ) (i : Fin n_f) (j l j' l' : ℕ) : ℂ :=
  ∫ r in r1..r2, ∫ z in z1..z2, ((r ^ (1 + x) : ℝ) : ℂ) * fieldValue f P Q i r z * (((b j).eval r : ℝ) : ℂ) *
    (((cz l).eval z : ℝ) : ℂ) * (((b j').eval r : ℝ) : ℂ) * (((cz l').eval z : ℝ) : ℂ)

/-- **`FieldMultiplier.__call__`.** Without a report:
1. the entry `(i, j jz + l, j' n_in + l')` encloses `∫∫ r^(1+x) f_i b_j c_l b_j' c_l' dr dz`;
2. if nothing is cut off (`deg w + d + j' < jr` and `d + l' < jz`), these numbers are the coefficients of the function
   `w f_i b_j' c_l'` (with `w = rhat r^x`) in the basis `b_j c_l`.
(3, no complex conjugate, is in the form of the integral.) -/
theorem FieldMultiplier.__call__.contract {k : Kind} {n_f n_in jr jz d : ℕ}
    {mm_r : RealProduct k (jr * n_in) (d + 1) (n_f * (d + 1))}
    {mm_z : RealProduct k (jz * n_in) (d + 1) (jr * n_in * n_f)}
    (mm_r_encloses : ProductEncloses mm_r) (mm_z_encloses : ProductEncloses mm_z)
    {on_r : BallMat .real (jr * n_in) (d + 1)} {on_z : BallMat .real (jz * n_in) (d + 1)}
    {f : Fin n_f → Fin (d + 1) → Fin (d + 1) → NumOf k}
    {r1 r2 z1 z2 : ℝ} {x : ℕ} {L w : ℝ[X]} {P Q b cz : ℕ → ℝ[X]} (weight : L * w = X ^ (1 + x))
    (on_r_encloses : ∀ (j : Fin jr) (j' : Fin n_in) (a : Fin (d + 1)), (on_r (finProdFinEquiv (j, j')) a).Encloses
      ((∫ r in r1..r2, (L * w * P a.val * b j.val * b j'.val).eval r : ℝ) : ℂ))
    (on_z_encloses : ∀ (l : Fin jz) (l' : Fin n_in) (c : Fin (d + 1)), (on_z (finProdFinEquiv (l, l')) c).Encloses
      ((∫ z in z1..z2, (Q c.val * cz l.val * cz l'.val).eval z : ℝ) : ℂ))
    {out : Fin n_f → BallMat k (jr * jz) (n_in * n_in)}
    (ran : (out, false) ∈ FieldMultiplier.__call__ mm_r mm_z on_r on_z f) :
    (∀ i (j : Fin jr) (l : Fin jz) (j' l' : Fin n_in),
      (out i (finProdFinEquiv (j, l)) (finProdFinEquiv (j', l'))).Encloses
        (cellIntegral f P Q b cz x r1 r2 z1 z2 i j.val l.val j'.val l'.val)) ∧
    ((∀ j < jr, (b j).degree = j) → (∀ l < jz, (cz l).degree = l) →
      (∀ j < jr, ∀ m < jr, (∫ r in r1..r2, (L * b j * b m).eval r) = if j = m then 1 else 0) →
      (∀ l < jz, ∀ m < jz, (∫ z in z1..z2, (cz l * cz m).eval z) = if l = m then 1 else 0) →
      (∀ a ≤ d, (P a).natDegree ≤ a) → (∀ a ≤ d, (Q a).natDegree ≤ a) →
      ∀ i (j' l' : Fin n_in), w.natDegree + d + j'.val < jr → d + l'.val < jz → ∀ r z,
        ((w.eval r : ℝ) : ℂ) * fieldValue f P Q i r z * (((b j'.val).eval r : ℝ) : ℂ) *
            (((cz l'.val).eval z : ℝ) : ℂ) =
          ∑ j : Fin jr, ∑ l : Fin jz, cellIntegral f P Q b cz x r1 r2 z1 z2 i j.val l.val j'.val l'.val *
            (((b j.val).eval r : ℝ) : ℂ) * (((cz l.val).eval z : ℝ) : ℂ)) := by
  set Tr : Fin jr → Fin n_in → Fin (d + 1) → ℝ := fun j j' a =>
    ∫ r in r1..r2, (L * w * P a.val * b j.val * b j'.val).eval r with hTr
  set Tz : Fin jz → Fin n_in → Fin (d + 1) → ℝ := fun l l' c =>
    ∫ z in z1..z2, (Q c.val * cz l.val * cz l'.val).eval z with hTz
  -- the integral is the sum that the two products compute
  have value : ∀ i (j : Fin jr) (l : Fin jz) (j' l' : Fin n_in),
      cellIntegral f P Q b cz x r1 r2 z1 z2 i j.val l.val j'.val l'.val =
        ∑ c, (Tz l l' c : ℂ) * ∑ a, (Tr j j' a : ℂ) * (f i a c).val := by
    intro i j l j' l'
    have integrand : ∀ r z : ℝ, ((r ^ (1 + x) : ℝ) : ℂ) * fieldValue f P Q i r z * (((b j.val).eval r : ℝ) : ℂ) *
        (((cz l.val).eval z : ℝ) : ℂ) * (((b j'.val).eval r : ℝ) : ℂ) * (((cz l'.val).eval z : ℝ) : ℂ) =
        ∑ a : Fin (d + 1), ∑ c : Fin (d + 1), (f i a c).val *
          (((L * w * P a.val * b j.val * b j'.val).eval r : ℝ) : ℂ) *
          (((Q c.val * cz l.val * cz l'.val).eval z : ℝ) : ℂ) := by
      intro r z
      unfold fieldValue
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
      rw [weight]
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
      push_cast
      ring
    unfold cellIntegral
    simp_rw [integrand]
    rw [iterated r1 r2 z1 z2 (fun a c => (f i a c).val)
      (fun a r => (L * w * P a.val * b j.val * b j'.val).eval r)
      (fun c z => (Q c.val * cz l.val * cz l'.val).eval z) (fun _ => by fun_prop) (fun _ => by fun_prop),
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by simp only [hTr, hTz]; ring
  constructor
  · intro i j l j' l'
    rw [FieldMultiplier.__call___def] at ran
    simp only [Prog.mem_bind, Prog.mem_pure, Prod.mk.injEq] at ran
    obtain ⟨by_r, hby, both, hboth, rfl, fault⟩ := ran
    obtain ⟨f1, f2⟩ := Bool.or_eq_false_iff.1 fault.symm
    have first := mm_r_encloses _ _ by_r.1 (by rw [← f1]; exact hby)
      (fun jj a => (Tr (finProdFinEquiv.symm jj).1 (finProdFinEquiv.symm jj).2 a : ℂ)) _
      (fun jj a => by
        have h := on_r_encloses (finProdFinEquiv.symm jj).1 (finProdFinEquiv.symm jj).2 a
        rwa [Prod.mk.eta, Equiv.apply_symm_apply] at h)
      (BallBackend.data.contract _).2.1
    have second := mm_z_encloses _ _ both.1 (by rw [← f2]; exact hboth)
      (fun ll c => (Tz (finProdFinEquiv.symm ll).1 (finProdFinEquiv.symm ll).2 c : ℂ)) _
      (fun ll c => by
        have h := on_z_encloses (finProdFinEquiv.symm ll).1 (finProdFinEquiv.symm ll).2 c
        rwa [Prod.mk.eta, Equiv.apply_symm_apply] at h)
      (fun c col => first (finProdFinEquiv.symm col).1 (finProdFinEquiv ((finProdFinEquiv.symm col).2, c)))
    have h := second (finProdFinEquiv (l, l')) (finProdFinEquiv (finProdFinEquiv (j, j'), i))
    dsimp only
    simp only [Equiv.symm_apply_apply]
    rw [value]
    refine Eq.subst (motive := fun y => (both.1 (finProdFinEquiv (l, l'))
      (finProdFinEquiv (finProdFinEquiv (j, j'), i))).Encloses y) ?_ h
    refine Matrix.mul_apply.trans (Finset.sum_congr rfl fun c _ => ?_)
    refine (congrArg₂ (· * ·) rfl Matrix.mul_apply).trans ?_
    simp only [Arr.exact, Equiv.symm_apply_apply]
  · intro bdeg cdeg borth corth Pdeg Qdeg i j' l' hr hz r z
    have inr : ∀ a : Fin (d + 1), w.eval r * (P a.val).eval r * (b j'.val).eval r =
        ∑ j : Fin jr, Tr j j' a * (b j.val).eval r := by
      intro a
      have j'lt : j'.val < jr := by omega
      have deg : (w * P a.val * b j'.val).degree < jr := by
        have h1 := Polynomial.natDegree_mul_le (p := w * P a.val) (q := b j'.val)
        have h2 := Polynomial.natDegree_mul_le (p := w) (q := P a.val)
        have h3 := Pdeg a.val (by omega)
        have h4 := Polynomial.natDegree_eq_of_degree_eq_some (bdeg _ j'lt)
        have a_le := a.isLt
        exact Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast (by omega :
          (w * P a.val * b j'.val).natDegree < jr))
      have h := expand L b jr r1 r2 bdeg borth _ deg r
      simp only [Polynomial.eval_mul] at h
      rw [h]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      simp only [hTr]
      refine intervalIntegral.integral_congr fun y _ => ?_
      simp only [Polynomial.eval_mul]
      ring
    have inz : ∀ c : Fin (d + 1), (Q c.val).eval z * (cz l'.val).eval z =
        ∑ l : Fin jz, Tz l l' c * (cz l.val).eval z := by
      intro c
      have l'lt : l'.val < jz := by omega
      have deg : (Q c.val * cz l'.val).degree < jz := by
        have h1 := Polynomial.natDegree_mul_le (p := Q c.val) (q := cz l'.val)
        have h3 := Qdeg c.val (by omega)
        have h4 := Polynomial.natDegree_eq_of_degree_eq_some (cdeg _ l'lt)
        have c_le := c.isLt
        exact Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast (by omega :
          (Q c.val * cz l'.val).natDegree < jz))
      have h := expand 1 cz jz z1 z2 cdeg (by simpa using corth) _ deg z
      simp only [Polynomial.eval_mul, Polynomial.eval_one, one_mul] at h
      rw [h]
      refine Finset.sum_congr rfl fun l _ => ?_
      congr 1
      simp only [hTz]
      refine intervalIntegral.integral_congr fun y _ => ?_
      simp only [Polynomial.eval_mul]
      ring
    have start : ((w.eval r : ℝ) : ℂ) * fieldValue f P Q i r z * (((b j'.val).eval r : ℝ) : ℂ) *
          (((cz l'.val).eval z : ℝ) : ℂ) =
        ∑ a : Fin (d + 1), ∑ c : Fin (d + 1), ∑ j : Fin jr, ∑ l : Fin jz,
          (Tz l l' c : ℂ) * ((Tr j j' a : ℂ) * (f i a c).val) * (((b j.val).eval r : ℝ) : ℂ) *
            (((cz l.val).eval z : ℝ) : ℂ) := by
      unfold fieldValue
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
      have e1 := congrArg (fun y : ℝ => (y : ℂ)) (inr a)
      have e2 := congrArg (fun y : ℝ => (y : ℂ)) (inz c)
      simp only [Complex.ofReal_mul, Complex.ofReal_sum] at e1 e2
      calc ((w.eval r : ℝ) : ℂ) * ((f i a c).val * (((P a.val).eval r : ℝ) : ℂ) * (((Q c.val).eval z : ℝ) : ℂ)) *
              (((b j'.val).eval r : ℝ) : ℂ) * (((cz l'.val).eval z : ℝ) : ℂ)
          = (f i a c).val * (((w.eval r : ℝ) : ℂ) * (((P a.val).eval r : ℝ) : ℂ) * (((b j'.val).eval r : ℝ) : ℂ)) *
              ((((Q c.val).eval z : ℝ) : ℂ) * (((cz l'.val).eval z : ℝ) : ℂ)) := by ring
        _ = _ := by
          rw [e1, e2, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by ring
    rw [start, sum_order]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    rw [value]
    simp only [Finset.mul_sum, Finset.sum_mul]

/-- **`FieldMultiplier.__call__` with the program's `ar.mm`**, one backend object for both products. The conclusions of
`FieldMultiplier.__call__.contract`, without the hypotheses on the products. -/
theorem FieldMultiplier.__call__.contract_backend (M : ArithModel) (S : arith.MatrixCallsLong.Backend)
    (fits : arith.MatrixCallsLong.BackendFits S) (dispatch : Bool) (smw : ℕ) {k : Kind} {n_f n_in jr jz d : ℕ}
    {on_r : BallMat .real (jr * n_in) (d + 1)} {on_z : BallMat .real (jz * n_in) (d + 1)}
    {f : Fin n_f → Fin (d + 1) → Fin (d + 1) → NumOf k}
    {r1 r2 z1 z2 : ℝ} {x : ℕ} {L w : ℝ[X]} {P Q b cz : ℕ → ℝ[X]} (weight : L * w = X ^ (1 + x))
    (on_r_encloses : ∀ (j : Fin jr) (j' : Fin n_in) (a : Fin (d + 1)), (on_r (finProdFinEquiv (j, j')) a).Encloses
      ((∫ r in r1..r2, (L * w * P a.val * b j.val * b j'.val).eval r : ℝ) : ℂ))
    (on_z_encloses : ∀ (l : Fin jz) (l' : Fin n_in) (c : Fin (d + 1)), (on_z (finProdFinEquiv (l, l')) c).Encloses
      ((∫ z in z1..z2, (Q c.val * cz l.val * cz l'.val).eval z : ℝ) : ℂ))
    {out : Fin n_f → BallMat k (jr * jz) (n_in * n_in)}
    (ran : (out, false) ∈
      FieldMultiplier.__call__ (realMM M S dispatch smw k) (realMM M S dispatch smw k) on_r on_z f) :
    (∀ i (j : Fin jr) (l : Fin jz) (j' l' : Fin n_in),
      (out i (finProdFinEquiv (j, l)) (finProdFinEquiv (j', l'))).Encloses
        (cellIntegral f P Q b cz x r1 r2 z1 z2 i j.val l.val j'.val l'.val)) ∧
    ((∀ j < jr, (b j).degree = j) → (∀ l < jz, (cz l).degree = l) →
      (∀ j < jr, ∀ m < jr, (∫ r in r1..r2, (L * b j * b m).eval r) = if j = m then 1 else 0) →
      (∀ l < jz, ∀ m < jz, (∫ z in z1..z2, (cz l * cz m).eval z) = if l = m then 1 else 0) →
      (∀ a ≤ d, (P a).natDegree ≤ a) → (∀ a ≤ d, (Q a).natDegree ≤ a) →
      ∀ i (j' l' : Fin n_in), w.natDegree + d + j'.val < jr → d + l'.val < jz → ∀ r z,
        ((w.eval r : ℝ) : ℂ) * fieldValue f P Q i r z * (((b j'.val).eval r : ℝ) : ℂ) *
            (((cz l'.val).eval z : ℝ) : ℂ) =
          ∑ j : Fin jr, ∑ l : Fin jz, cellIntegral f P Q b cz x r1 r2 z1 z2 i j.val l.val j'.val l'.val *
            (((b j.val).eval r : ℝ) : ℂ) * (((cz l.val).eval z : ℝ) : ℂ)) :=
  FieldMultiplier.__call__.contract (productEncloses_mm M S fits dispatch smw k _ _ _)
    (productEncloses_mm M S fits dispatch smw k _ _ _) weight on_r_encloses on_z_encloses ran

/-- On the short way the model of the program's call has a run with the mark off (see the head of the file: nothing is
said here about the test of the low words). Both products have `d + 1` terms. -/
theorem FieldMultiplier.__call__.exists_backend (M : ArithModel) (S : arith.MatrixCallsLong.Backend) (dispatch : Bool)
    (smw : ℕ) {k : Kind} {n_f n_in jr jz d : ℕ}
    (on_r : BallMat .real (jr * n_in) (d + 1)) (on_z : BallMat .real (jz * n_in) (d + 1))
    (f : Fin n_f → Fin (d + 1) → Fin (d + 1) → NumOf k)
    (short_r : arith.MatrixCalls.mm_short .real k dispatch smw (jr * n_in) (d + 1) (n_f * (d + 1)))
    (short_z : arith.MatrixCalls.mm_short .real k dispatch smw (jz * n_in) (d + 1) (jr * n_in * n_f))
    (direct_r : 2000000 < n_f * (d + 1) → d + 1 < 2048 ∧ jr * n_in < 262144)
    (direct_z : 2000000 < jr * n_in * n_f → d + 1 < 2048 ∧ jz * n_in < 262144) :
    ∃ out, (out, false) ∈
      FieldMultiplier.__call__ (realMM M S dispatch smw k) (realMM M S dispatch smw k) on_r on_z f := by
  obtain ⟨P, hP⟩ := realMM.exists_result M S dispatch smw k on_r
    (BallBackend.data fun a ic => f (finProdFinEquiv.symm ic).1 a (finProdFinEquiv.symm ic).2) short_r direct_r
  obtain ⟨R, hR⟩ := realMM.exists_result M S dispatch smw k on_z
    (fun c col => P (finProdFinEquiv.symm col).1 (finProdFinEquiv ((finProdFinEquiv.symm col).2, c))) short_z direct_z
  rw [FieldMultiplier.__call___def]
  simp only [Prog.mem_bind, Prog.mem_pure, Prod.mk.injEq]
  exact ⟨_, (P, false), hP, (R, false), hR, rfl, rfl⟩

/-- One function with all coefficients 0, of degree 0 (for the example). -/
noncomputable def zeroField : Fin 1 → Fin (0 + 1) → Fin (0 + 1) → NumOf .real := fun _ _ _ => float64Zero

/-- The assumptions can hold together and a result without a report exists: one entry of each, `d = 0`, the cell
`[1, 2] x [0, 1]` with `L = 1`, `w = r`, tables that claim nothing, every backend object. -/
theorem FieldMultiplier.__call__.exists_example (M : ArithModel) (S : arith.MatrixCallsLong.Backend) (dispatch : Bool)
    (smw : ℕ) :
    ∃ (on_r on_z : BallMat .real (1 * 1) (0 + 1)) (out : Fin 1 → BallMat .real (1 * 1) (1 * 1)),
      ((1 : ℝ[X]) * X = X ^ (1 + 0)) ∧
      (∀ (j j' : Fin 1) (a : Fin (0 + 1)), (on_r (finProdFinEquiv (j, j')) a).Encloses
        ((∫ r in (1 : ℝ)..2, ((1 : ℝ[X]) * X * 1 * 1 * 1).eval r : ℝ) : ℂ)) ∧
      (∀ (l l' : Fin 1) (c : Fin (0 + 1)), (on_z (finProdFinEquiv (l, l')) c).Encloses
        ((∫ z in (0 : ℝ)..1, ((1 : ℝ[X]) * 1 * 1).eval z : ℝ) : ℂ)) ∧
      ((∫ r in (1 : ℝ)..2, ((1 : ℝ[X]) * 1 * 1).eval r) = 1) ∧
      ((∫ z in (0 : ℝ)..1, ((1 : ℝ[X]) * 1).eval z) = 1) ∧
      (out, false) ∈ FieldMultiplier.__call__ (k := .real) (n_f := 1) (n_in := 1) (jr := 1) (jz := 1) (d := 0)
        (realMM M S dispatch smw .real) (realMM M S dispatch smw .real) on_r on_z zeroField := by
  have any : ∀ y : ℝ, (BallOf.unknown .real).Encloses (y : ℂ) := fun y =>
    BallOf.unknown_encloses .real fun _ => by simp
  have short : ∀ n : ℕ, arith.MatrixCalls.mm_short .real .real dispatch smw (1 * 1) (0 + 1) n :=
    fun _ => Or.inl (by simp [arith.MatrixCalls.isC])
  obtain ⟨out, ho⟩ := FieldMultiplier.__call__.exists_backend M S dispatch smw (k := .real) (n_f := 1) (n_in := 1)
    (jr := 1) (jz := 1) (d := 0) (fun _ _ => .unknown .real) (fun _ _ => .unknown .real) zeroField (short _) (short _)
    (fun h => absurd h (by omega)) (fun h => absurd h (by omega))
  exact ⟨_, _, out, by simp, fun _ _ _ => any _, fun _ _ _ => any _, by norm_num, by norm_num, ho⟩

end cells.field_products

#print axioms cells.field_products.FieldMultiplier.__call__.contract
#print axioms cells.field_products.FieldMultiplier.__call__.exists_result
#print axioms cells.field_products.FieldMultiplier.__call__.exists_example
#print axioms cells.field_products.productEncloses_mm
#print axioms cells.field_products.realMM.exists_result
#print axioms cells.field_products.FieldMultiplier.__call__.contract_backend
#print axioms cells.field_products.FieldMultiplier.__call__.exists_backend
