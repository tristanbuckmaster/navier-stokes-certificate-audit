import Audit.cells.cell_geometry
import Audit.Common.GramProjection

/-!
# The test fields lie in the space of the projection (point DF7)

Page `defect/projected_stage.md`, "The rows of the count lie in the spaces of the projections"; program
`cells/cell_geometry.py`, `CellGeometry._tests` (lines 699-738), whose columns are the coefficients `b_i(r) c_m(z)`.

`space q k`: the fields `(f0, f1, f2)` on the plane with polynomial components of degrees `(q, q-1)`, `(q, q)`,
`(q-1, q)` in `(r, z)` and divergence 0 with the factor `e^(i k phi)` (the space of `P_{K,(n,l)}`, `k = n m`, page
`defect/projected.md`). `column_mem`: every column that satisfies `TestProps` (conclusion of
`CellGeometry._tests.contract`) lies in it. `rows_below_projection`: for any linear map `emb` of this space into a
Hilbert space (the classes in `L^2` of the cell with the weight `r`), `f* G^-1 f <= |P H|^2` with `P` the projection on
the closure of its image. `rows_below_e3`: the sum with weights, which is what (e3) of `final.md` bounds.
-/

open cells.cell_geometry Polynomial
open scoped Matrix InnerProductSpace ComplexConjugate

namespace TestSpace

/-- A polynomial in `r` and `z` with `nr` and `nz` coefficients. -/
def PolyField (nr nz : ℕ) (f : ℝ → ℝ → ℂ) : Prop :=
  ∃ a : ℕ → ℕ → ℂ, ∀ r z : ℝ, f r z = ∑ x ∈ Finset.range nr, ∑ y ∈ Finset.range nz,
    a x y * (r : ℂ) ^ x * (z : ℂ) ^ y

lemma PolyField.zero (nr nz : ℕ) : PolyField nr nz 0 := ⟨0, fun r z => by simp⟩

lemma PolyField.add {nr nz : ℕ} {f g : ℝ → ℝ → ℂ} (hf : PolyField nr nz f) (hg : PolyField nr nz g) :
    PolyField nr nz (f + g) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨a + b, fun r z => ?_⟩
  simp only [Pi.add_apply, ha, hb, add_mul, Finset.sum_add_distrib]

lemma PolyField.smul {nr nz : ℕ} {f : ℝ → ℝ → ℂ} (c : ℂ) (hf : PolyField nr nz f) : PolyField nr nz (c • f) := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨c • a, fun r z => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, ha, Finset.mul_sum, mul_assoc]

/-- The space of `P_{K,(n,l)}`, `k = n m`. -/
def space (q : ℕ) (k : ℤ) : Submodule ℂ (Fin 3 → ℝ → ℝ → ℂ) where
  carrier := {f | PolyField (q + 1) q (f 0) ∧ PolyField (q + 1) (q + 1) (f 1) ∧ PolyField q (q + 1) (f 2) ∧
    DivFree k (f 0) (f 1) (f 2)}
  zero_mem' := by
    refine ⟨PolyField.zero _ _, PolyField.zero _ _, PolyField.zero _ _, fun r z _ => ⟨0, 0, ?_, ?_, by simp⟩⟩
    · simpa using hasDerivAt_const r (0 : ℂ)
    · simpa using hasDerivAt_const z (0 : ℂ)
  add_mem' := by
    rintro f g ⟨f0, f1, f2, fd⟩ ⟨g0, g1, g2, gd⟩
    refine ⟨f0.add g0, f1.add g1, f2.add g2, fun r z hr => ?_⟩
    obtain ⟨d0, d2, h0, h2, e⟩ := fd r z hr
    obtain ⟨d0', d2', h0', h2', e'⟩ := gd r z hr
    refine ⟨d0 + d0', d2 + d2', ?_, h2.add h2', ?_⟩
    · have := h0.add h0'
      refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
      simp only [Pi.add_apply, mul_add]
    · simp only [Pi.add_apply]
      linear_combination e + e'
  smul_mem' := by
    rintro c f ⟨f0, f1, f2, fd⟩
    refine ⟨f0.smul c, f1.smul c, f2.smul c, fun r z hr => ?_⟩
    obtain ⟨d0, d2, h0, h2, e⟩ := fd r z hr
    refine ⟨c * d0, c * d2, ?_, h2.const_mul c, ?_⟩
    · refine (h0.const_mul c).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    · simp only [Pi.smul_apply, smul_eq_mul]
      linear_combination c * e

/-- A combination of `b_i(r) c_m(z)`, `b_i`, `c_m` of degree `i`, `m`, whose coefficients are 0 from `nr`, `nz` on. -/
lemma field_poly {b c : ℕ → ℝ[X]} {q nr nz : ℕ} (hnr : nr ≤ q + 1) (hnz : nz ≤ q + 1)
    (degb : ∀ i < q + 1, (b i).natDegree = i) (degc : ∀ m < q + 1, (c m).natDegree = m)
    (v : Fin ((q + 1) * (q + 1)) → ℂ)
    (zero : ∀ i m : Fin (q + 1), nr ≤ i.val ∨ nz ≤ m.val → v (finProdFinEquiv (i, m)) = 0) :
    PolyField nr nz (field b c v) := by
  refine ⟨fun x y => ∑ i : Fin (q + 1), ∑ m : Fin (q + 1),
    v (finProdFinEquiv (i, m)) * (((b i).coeff x : ℝ) : ℂ) * (((c m).coeff y : ℝ) : ℂ), fun r z => ?_⟩
  have term : ∀ i m : Fin (q + 1),
      v (finProdFinEquiv (i, m)) * ((((b i).eval r * (c m).eval z : ℝ)) : ℂ) =
        ∑ x ∈ Finset.range nr, ∑ y ∈ Finset.range nz,
          v (finProdFinEquiv (i, m)) * (((b i).coeff x : ℝ) : ℂ) * (((c m).coeff y : ℝ) : ℂ) *
            (r : ℂ) ^ x * (z : ℂ) ^ y := by
    intro i m
    by_cases h : nr ≤ i.val ∨ nz ≤ m.val
    · rw [zero i m h]; simp
    push Not at h
    have eb : (b i).eval r = ∑ x ∈ Finset.range nr, (b i).coeff x * r ^ x :=
      eval_eq_sum_range' (by rw [degb i i.isLt]; exact h.1) r
    have ec : (c m).eval z = ∑ y ∈ Finset.range nz, (c m).coeff y * z ^ y :=
      eval_eq_sum_range' (by rw [degc m m.isLt]; exact h.2) z
    rw [eb, ec]
    push_cast
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  unfold field
  simp only [term, Finset.sum_mul]
  have swap : ∀ F : Fin (q + 1) → Fin (q + 1) → ℕ → ℕ → ℂ,
      ∑ i, ∑ m, ∑ x ∈ Finset.range nr, ∑ y ∈ Finset.range nz, F i m x y =
        ∑ x ∈ Finset.range nr, ∑ y ∈ Finset.range nz, ∑ i, ∑ m, F i m x y := by
    intro F
    have inner : ∀ i, ∑ m, ∑ x ∈ Finset.range nr, ∑ y ∈ Finset.range nz, F i m x y =
        ∑ x ∈ Finset.range nr, ∑ y ∈ Finset.range nz, ∑ m, F i m x y := fun i => by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
    rw [Finset.sum_congr rfl fun i _ => inner i, Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
  exact swap _

/-- **The test fields lie in the space.** `F0, F1, F2` are exact matrices of coefficients of `_tests`. -/
theorem column_mem {N : ℕ} {b c : ℕ → ℝ[X]} {R D RZ Dz : Matrix (Fin N) (Fin N) ℝ} (hb : IsBasis b R D)
    (hc : IsBasis c RZ Dz) {q : ℕ} (size : q + 2 ≤ N) {k : ℤ} {t : ℕ}
    {F0 F1 F2 : Matrix (Fin ((q + 1) * (q + 1))) (Fin t) ℂ} (h : TestProps b c q k F0 F1 F2) (s : Fin t) :
    ![field b c (nr := q + 1) (nz := q + 1) (fun I => F0 I s), field b c (nr := q + 1) (nz := q + 1) (fun I => F1 I s),
      field b c (nr := q + 1) (nz := q + 1) (fun I => F2 I s)] ∈ space q k := by
  have degb : ∀ i < q + 1, (b i).natDegree = i := fun i hi =>
    natDegree_eq_of_degree_eq_some (hb.degree i (by omega))
  have degc : ∀ i < q + 1, (c i).natDegree = i := fun i hi =>
    natDegree_eq_of_degree_eq_some (hc.degree i (by omega))
  obtain ⟨dv, z0, z2, -⟩ := h
  change PolyField (q + 1) q (field b c (nr := q + 1) (nz := q + 1) (fun I => F0 I s)) ∧
    PolyField (q + 1) (q + 1) (field b c (nr := q + 1) (nz := q + 1) (fun I => F1 I s)) ∧
    PolyField q (q + 1) (field b c (nr := q + 1) (nz := q + 1) (fun I => F2 I s)) ∧
    DivFree k (field b c (nr := q + 1) (nz := q + 1) (fun I => F0 I s))
      (field b c (nr := q + 1) (nz := q + 1) (fun I => F1 I s))
      (field b c (nr := q + 1) (nz := q + 1) (fun I => F2 I s))
  refine ⟨?_, ?_, ?_, dv s⟩
  · refine field_poly le_rfl (Nat.le_succ q) degb degc _ fun i m h => ?_
    have hm : m = Fin.last q := by
      apply Fin.ext
      have := i.isLt; have := m.isLt
      simp only [Fin.val_last]; omega
    rw [hm]; exact z0 i s
  · refine field_poly le_rfl le_rfl degb degc _ fun i m h => ?_
    have := i.isLt; have := m.isLt; omega
  · refine field_poly (Nat.le_succ q) le_rfl degb degc _ fun i m h => ?_
    have hi : i = Fin.last q := by
      apply Fin.ext
      have := i.isLt; have := m.isLt
      simp only [Fin.val_last]; omega
    rw [hi]; exact z2 m s

/-- **The rows are below the projection.** `psi` fields of the space, `emb` the map into the Hilbert space, `G` their
Gram matrix, `f` their pairings with `H`. -/
theorem rows_below_projection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {q : ℕ} {k : ℤ} (emb : space q k →ₗ[ℂ] E) {ι : Type*} [Fintype ι] [DecidableEq ι] (ψ : ι → space q k) (H : E)
    (G : Matrix ι ι ℂ) (hG : ∀ c d, G c d = ⟪emb (ψ c), emb (ψ d)⟫_ℂ) (inv : IsUnit G.det)
    (f : ι → ℂ) (hf : ∀ c, f c = ⟪emb (ψ c), H⟫_ℂ) :
    (star f ⬝ᵥ (G⁻¹ *ᵥ f)).re ≤ ‖(LinearMap.range emb).topologicalClosure.starProjection H‖ ^ 2 := by
  have : CompleteSpace (LinearMap.range emb).topologicalClosure :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  exact (Common.GramProjection.gram_le_projection (LinearMap.range emb).topologicalClosure (fun c => emb (ψ c))
    (fun c => Submodule.le_topologicalClosure _ (LinearMap.mem_range_self emb (ψ c))) H G hG inv f hf).2.2

/-- The step to (e3): with weights `wt >= 0`, the sum of the rows is below the sum of the squares of the projections,
which `e3` of `final.lean` takes as `sum wt pD^2`. -/
theorem rows_below_e3 {ι : Type*} [Fintype ι] (wt row pD : ι → ℝ) (w0 : ∀ i, 0 ≤ wt i) (le : ∀ i, row i ≤ pD i ^ 2) :
    √(∑ i, wt i * row i) ≤ √(∑ i, wt i * pD i ^ 2) :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le i) (w0 i))

/-- The space is not trivial for `k = 0`: the field `(0, 1, 0)` is in it. -/
example : (![0, fun _ _ => 1, 0] : Fin 3 → ℝ → ℝ → ℂ) ∈ space 2 0 := by
  refine ⟨PolyField.zero _ _, ⟨fun x y => if x = 0 ∧ y = 0 then 1 else 0, fun r z => ?_⟩, PolyField.zero _ _,
    fun r z _ => ⟨0, 0, ?_, ?_, by simp⟩⟩
  · simp [Finset.sum_range_succ]
  · simpa using hasDerivAt_const r (0 : ℂ)
  · simpa using hasDerivAt_const z (0 : ℂ)

end TestSpace

#print axioms TestSpace.column_mem
#print axioms TestSpace.rows_below_projection
#print axioms TestSpace.rows_below_e3
