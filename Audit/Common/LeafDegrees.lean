import Audit.Common.DegreeCount

/-!
# The leaf table of the degree count, the symbols that are not jets

`bounds/traced_modes.py`, `NODE_DEGREES` (lines 32-39), used by `bounds/cell_polynomials.md`, `counted_degrees`. A tuple
of the program is `(n_t, p_t, p_s, p_d, n_x, p_q)`; `DegreeCount.Tup` has `k = 2 p_q` in the last place. Here each of
the six tuples holds (`DegreeCount.Holds`) for the function whose node values `TileGrid` (`bounds/traced_modes.py`, lines 252-264) takes:
`r = L0 t/(1-t)`, `chi = r^2/(r^2 + r_c^2)`, `K = beta chi`, `K1 = 2 beta chi (1-chi)`,
`K2 = 4 beta (1 - 2 chi) chi (1-chi)`, with `d(t) = L0^2 t^2 + r_c^2 (1-t)^2`.

Not here: the tuples of the jets.
-/

open Polynomial DegreeCount

namespace LeafDegrees

variable (L0 rc β : ℝ)

/-- The denominator `d`. -/
noncomputable def d : ℝ[X] := C (L0 ^ 2) * X ^ 2 + C (rc ^ 2) * (1 - X) ^ 2

lemma d_eval (t : ℝ) : (d L0 rc).eval t = L0 ^ 2 * t ^ 2 + rc ^ 2 * (1 - t) ^ 2 := by
  simp [d]

lemma d_natDegree : (d L0 rc).natDegree ≤ 2 := by
  have a : (1 - X : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
  refine (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by simp))
    ((natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans (by omega))))

lemma d_ne_zero (hrc : rc ≠ 0) (t : ℝ) (t1 : t < 1) : (d L0 rc).eval t ≠ 0 := by
  rw [d_eval]
  have : 0 < rc ^ 2 * (1 - t) ^ 2 := by
    have : 0 < 1 - t := by linarith
    positivity
  have := mul_nonneg (sq_nonneg L0) (sq_nonneg t)
  intro h; linarith

noncomputable def r (t : ℝ) : ℝ := L0 * t / (1 - t)

noncomputable def chi (t : ℝ) : ℝ := r L0 t ^ 2 / (r L0 t ^ 2 + rc ^ 2)

noncomputable def chic (t : ℝ) : ℝ := rc ^ 2 / (r L0 t ^ 2 + rc ^ 2)

private lemma chis (hrc : rc ≠ 0) (t : ℝ) (t1 : t < 1) :
    chi L0 rc t = L0 ^ 2 * t ^ 2 / (d L0 rc).eval t ∧ chic L0 rc t = rc ^ 2 * (1 - t) ^ 2 / (d L0 rc).eval t := by
  have s : (1 : ℝ) - t ≠ 0 := by
    have : (0 : ℝ) < 1 - t := by linarith
    exact this.ne'
  have e : r L0 t ^ 2 + rc ^ 2 = (d L0 rc).eval t / (1 - t) ^ 2 := by
    rw [d_eval]; unfold r; field_simp
  have dn := d_ne_zero L0 rc hrc t t1
  unfold chi chic
  rw [e]
  unfold r
  constructor <;> field_simp

/-- `x`: `(0, 0, 0, 0, 1, 0)`. -/
theorem holds_x : Holds (d L0 rc) ⟨0, 0, 0, 0, 1, 0⟩ (fun _ x => (x : ℂ)) := by
  refine ⟨_, mono_mem (nt := 0) (nx := 1) 1 (a := 0) (b := 1) (by simp) (by simp), fun t x _ _ _ _ => ?_⟩
  simp [front]

/-- `q = 1 - x^2`: `(0, 0, 0, 0, 0, 1)`. -/
theorem holds_q : Holds (d L0 rc) ⟨0, 0, 0, 0, 0, 2⟩ (fun _ x => ((1 - x ^ 2 : ℝ) : ℂ)) := by
  refine ⟨_, mono_mem (nt := 0) (nx := 0) 1 (a := 0) (b := 0) (by simp) (by simp), fun t x _ _ x0 x1 => ?_⟩
  have s := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - x ^ 2 by
    have := mul_pos (show 0 < 1 - x by linarith) (show 0 < 1 + x by linarith)
    linarith [show (1 - x) * (1 + x) = 1 - x ^ 2 by ring])
  have f : front (d L0 rc) ⟨0, 0, 0, 0, 0, 2⟩ t x = 1 - x ^ 2 := by
    simp only [front, zpow_zero, neg_zero, one_mul]
    exact_mod_cast s
  rw [f]; simp

/-- `r`: `(0, 1, -1, 0, 0, 0)`. -/
theorem holds_r : Holds (d L0 rc) ⟨0, 1, -1, 0, 0, 0⟩ (fun t _ => (r L0 t : ℂ)) := by
  refine ⟨_, mono_mem (nt := 0) (nx := 0) (L0 : ℂ) (a := 0) (b := 0) (by simp) (by simp), fun t x _ _ _ _ => ?_⟩
  have f : front (d L0 rc) ⟨0, 1, -1, 0, 0, 0⟩ t x = t * (1 - t)⁻¹ := by
    simp [front]
  rw [f]
  simp only [r, pow_zero, mul_one]
  push_cast
  ring

/-- `K = beta chi`: `(0, 2, 0, 1, 0, 0)`. -/
theorem holds_K (hrc : rc ≠ 0) : Holds (d L0 rc) ⟨0, 2, 0, 1, 0, 0⟩ (fun t _ => ((β * chi L0 rc t : ℝ) : ℂ)) := by
  refine ⟨_, mono_mem (nt := 0) (nx := 0) ((β * L0 ^ 2 : ℝ) : ℂ) (a := 0) (b := 0) (by simp) (by simp),
    fun t x _ t1 _ _ => ?_⟩
  have f : front (d L0 rc) ⟨0, 2, 0, 1, 0, 0⟩ t x = t ^ 2 * ((d L0 rc).eval t)⁻¹ := by
    simp [front, zpow_ofNat]
  dsimp only
  rw [f, (chis L0 rc hrc t t1).1]
  simp only [pow_zero, mul_one]
  push_cast
  ring

/-- `K1 = 2 beta chi (1 - chi)`: `(0, 2, 2, 2, 0, 0)`. -/
theorem holds_K1 (hrc : rc ≠ 0) :
    Holds (d L0 rc) ⟨0, 2, 2, 2, 0, 0⟩ (fun t _ => ((β * 2 * chi L0 rc t * chic L0 rc t : ℝ) : ℂ)) := by
  refine ⟨_, mono_mem (nt := 0) (nx := 0) ((β * 2 * L0 ^ 2 * rc ^ 2 : ℝ) : ℂ) (a := 0) (b := 0) (by simp) (by simp),
    fun t x _ t1 _ _ => ?_⟩
  have f : front (d L0 rc) ⟨0, 2, 2, 2, 0, 0⟩ t x = t ^ 2 * (1 - t) ^ 2 * (((d L0 rc).eval t) ^ 2)⁻¹ := by
    simp [front, zpow_ofNat, zpow_neg]
  dsimp only
  rw [f, (chis L0 rc hrc t t1).1, (chis L0 rc hrc t t1).2]
  simp only [pow_zero, mul_one]
  push_cast
  ring

/-- `K2 = 4 beta (chi' - chi) chi chi'` with `chi' = 1 - chi`: `(2, 2, 2, 3, 0, 0)`. -/
theorem holds_K2 (hrc : rc ≠ 0) :
    Holds (d L0 rc) ⟨2, 2, 2, 3, 0, 0⟩
      (fun t _ => ((β * 4 * (chic L0 rc t - chi L0 rc t) * chic L0 rc t * chi L0 rc t : ℝ) : ℂ)) := by
  set A : ℝ := β * 4 * L0 ^ 2 * rc ^ 2 with hA
  have m : ∀ (c : ℝ) (a : ℕ), a ≤ 2 → (fun t x : ℝ => (c : ℂ) * (t : ℂ) ^ a * (x : ℂ) ^ 0) ∈ V 2 0 :=
    fun c a ha => mono_mem _ (by exact_mod_cast ha) (by simp)
  have P := Submodule.add_mem _ (Submodule.add_mem _ (m (A * rc ^ 2) 0 (by omega))
    (m (-(2 * A * rc ^ 2)) 1 (by omega))) (m (A * (rc ^ 2 - L0 ^ 2)) 2 le_rfl)
  refine ⟨_, P, fun t x _ t1 _ _ => ?_⟩
  have f : front (d L0 rc) ⟨2, 2, 2, 3, 0, 0⟩ t x = t ^ 2 * (1 - t) ^ 2 * (((d L0 rc).eval t) ^ 3)⁻¹ := by
    simp [front, zpow_ofNat, zpow_neg]
  dsimp only
  rw [f, (chis L0 rc hrc t t1).1, (chis L0 rc hrc t t1).2]
  simp only [Pi.add_apply, pow_zero, mul_one, hA]
  push_cast
  ring

end LeafDegrees

#print axioms LeafDegrees.holds_K2
#print axioms LeafDegrees.holds_q
