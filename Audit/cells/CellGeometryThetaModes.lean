import Audit.cells.CellGeometryThetaSteps

/-!
# `CellGeometry._construct_theta`: the branch `k ≠ 0`

Page: `cell_geometry.md`, lines 204-268. If `ThetaRel` holds, the expressions `Theta.fieldsModes` give `v_a`, `s_ab`.
-/

open NSOrbit NSOrbit.KitFloat Common arith.backends arith.kernels.balls
open scoped Matrix

noncomputable section
namespace cells.cell_geometry

section Modes

variable {Q q xq : ℕ} {axis : Bool} {k : ℤ} (d : ThetaData Q) (τ : ModeNumbers)
  (w : Fin (Theta.wd Q q xq axis k) → ℂ)

/-- `times_r`. -/
lemma val_timesR (e : Theta.E Q q xq axis k ((Q + 1) * (Q + 1))) (j l : Fin Q) :
    (Theta.timesR d e).val w (finProdFinEquiv (j, l)) =
      ∑ m : Fin (Q + 1), (ent d.R j m : ℂ) * e.val w (finProdFinEquiv (m, l.castSucc)) := by
  unfold Theta.timesR
  rw [val_onR]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hl := l.isLt
  rw [val_resize, dif_pos ⟨m.isLt, by omega⟩]
  rfl

/-- **The interior for `k ≠ 0`.** -/
lemma modes_interior (hk : k ≠ 0) (hax : axis = false) (sz : Sizes Q q) (hR : IsUnit d.Rsq.det)
    (rel : ThetaRel d q axis k τ) (bd : BoundaryNumbers q axis k τ (xPart w))
    (fr : FreeNumbers Q q xq axis k τ w) :
    (∀ (a : Fin 3) (j l : Fin Q),
      ((Theta.fieldsModes d q xq axis k).v a).val w (finProdFinEquiv (j, l)) = τ.v a j l) ∧
    (∀ (a b : Fin 3) (j l : Fin (Q + 1)),
      ((Theta.fieldsModes d q xq axis k).s a b).val w (finProdFinEquiv (j, l)) = τ.s a b j l) := by
  have k0 : decide (k = 0) = false := decide_eq_false hk
  have no : ¬(axis = true) := by simp [hax]
  have hik : (⟨((0 : ℚ) : ℝ), (((k : ℚ)) : ℝ)⟩ : ℂ) = ik k := by
    apply Complex.ext <;> simp [ik]
  have hinv : (⟨((0 : ℚ) : ℝ), ((-1 / (k : ℚ) : ℚ) : ℝ)⟩ : ℂ) * ik k = 1 := by
    have : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    apply Complex.ext
    · simp [ik]
      field_simp
    · simp [ik]
  set v0 : Theta.E Q q xq axis k (Q * Q) := Theta.varT q xq axis k (.vel 0) with hv0
  set v2 : Theta.E Q q xq axis k (Q * Q) := Theta.varT q xq axis k (.vel 2) with hv2
  set s00 := Theta.strainR d q xq axis k 0 v0 (.zero _) with hs00
  set s22 := Theta.strainZ d q xq axis k 2 v2 with hs22
  set s11 : Theta.E Q q xq axis k ((Q + 1) * (Q + 1)) := .sub (.neg s00) s22 with hs11
  set v1 : Theta.E Q q xq axis k (Q * Q) := .scale 0 (-1 / (k : ℚ)) (.sub (Theta.timesR d s11) v0) with hv1
  have e0 : ∀ j l : Fin Q, v0.val w (finProdFinEquiv (j, l)) = τ.v 0 j l := fun j l => by
    rw [hv0, val_varT_ok τ w fr]
    · rfl
    · exact ⟨k0, Or.inl rfl, j.isLt, l.isLt⟩
  have e2 : ∀ j l : Fin Q, v2.val w (finProdFinEquiv (j, l)) = τ.v 2 j l := fun j l => by
    rw [hv2, val_varT_ok τ w fr]
    · rfl
    · exact ⟨k0, Or.inr rfl, j.isLt, l.isLt⟩
  have e00 : ∀ j l : Fin (Q + 1), s00.val w (finProdFinEquiv (j, l)) = τ.s 0 0 j l := fun j l =>
    val_strainR d τ w rel bd fr hR 0 v0 _ (fun _ => e0) (fun h => absurd h no) (fun h => absurd h no) j l
  have e22 : ∀ j l : Fin (Q + 1), s22.val w (finProdFinEquiv (j, l)) = τ.s 2 2 j l := fun j l =>
    val_strainZ d τ w rel bd fr sz 2 (Or.inl hk) v2 e2 j l
  have e11 : ∀ j l : Fin (Q + 1), s11.val w (finProdFinEquiv (j, l)) = τ.s 1 1 j l := fun j l => by
    change -(s00.val w (finProdFinEquiv (j, l))) - s22.val w (finProdFinEquiv (j, l)) = _
    rw [e00, e22]
    linear_combination -(rel.div j l)
  have e1 : ∀ j l : Fin Q, v1.val w (finProdFinEquiv (j, l)) = τ.v 1 j l := fun j l => by
    change (⟨((0 : ℚ) : ℝ), ((-1 / (k : ℚ) : ℚ) : ℝ)⟩ : ℂ) *
      ((Theta.timesR d s11).val w (finProdFinEquiv (j, l)) - v0.val w (finProdFinEquiv (j, l))) = _
    have p : ∑ m : Fin (Q + 1), (ent d.R j m : ℂ) * τ.s 1 1 m l = ik k * τ.v 1 j l + τ.v 0 j l :=
      rel.polar 1 j l j.isLt l.isLt
    rw [val_timesR, e0]
    simp only [e11, Fin.val_castSucc]
    rw [p, add_sub_cancel_right, ← mul_assoc, hinv, one_mul]
  have solve : ∀ (a : Fin 3) (ha : a ≠ 1) (rhs : Theta.E Q q xq axis k (Q * Q)),
      (∀ m b : Fin Q, rhs.val w (finProdFinEquiv (m, b)) =
        ∑ m' : Fin (Q + 1), (ent d.R m m' : ℂ) * τ.s a 1 m' b) →
      ∀ j l : Fin (Q + 1), (Theta.solveR d q xq axis k rhs (.sth a)).val w (finProdFinEquiv (j, l)) =
        τ.s a 1 j l := by
    intro a ha rhs h j l
    refine val_solveR d w hR rhs _ (fun j l => τ.s a 1 j l) h (fun j l => ?_) j l
    have hj := j.isLt
    have hl := l.isLt
    split_ifs with hc
    · rw [val_varT_ok τ w fr]
      · rfl
      · exact ⟨k0, ha, hj, hl, fun h => by omega⟩
    · refine val_varT_no w _ _ _ fun h' => hc ?_
      by_cases hq : j.val < Q
      · have := h'.2.2.2.2 hq
        exact Or.inr (by omega)
      · exact Or.inl (by omega)
  have z0 : ∀ j l : Fin (Q + 1), (Theta.strainZ d q xq axis k 0 v0).val w (finProdFinEquiv (j, l)) =
      τ.s 0 2 j l := fun j l => val_strainZ d τ w rel bd fr sz 0 (Or.inl hk) v0 e0 j l
  have z1 : ∀ j l : Fin (Q + 1), (Theta.strainZ d q xq axis k 1 v1).val w (finProdFinEquiv (j, l)) =
      τ.s 1 2 j l := fun j l => val_strainZ d τ w rel bd fr sz 1 (Or.inl hk) v1 e1 j l
  have r1 : ∀ j l : Fin (Q + 1), (Theta.strainR d q xq axis k 1 v1 (.zero _)).val w (finProdFinEquiv (j, l)) =
      τ.s 1 0 j l := fun j l =>
    val_strainR d τ w rel bd fr hR 1 v1 _ (fun _ => e1) (fun h => absurd h no) (fun h => absurd h no) j l
  have r2 : ∀ j l : Fin (Q + 1), (Theta.strainR d q xq axis k 2 v2 (.zero _)).val w (finProdFinEquiv (j, l)) =
      τ.s 2 0 j l := fun j l =>
    val_strainR d τ w rel bd fr hR 2 v2 _ (fun _ => e2) (fun h => absurd h no) (fun h => absurd h no) j l
  have s01 : ∀ j l : Fin (Q + 1),
      (Theta.solveR d q xq axis k (.sub (.scale 0 k v0) v1) (.sth 0)).val w (finProdFinEquiv (j, l)) =
        τ.s 0 1 j l := by
    refine solve 0 (by decide) _ fun m b => ?_
    change (⟨((0 : ℚ) : ℝ), (((k : ℚ)) : ℝ)⟩ : ℂ) * v0.val w (finProdFinEquiv (m, b)) -
      v1.val w (finProdFinEquiv (m, b)) = _
    rw [hik, e0, e1]
    exact (rel.polar 0 m b m.isLt b.isLt).symm
  have s21 : ∀ j l : Fin (Q + 1),
      (Theta.solveR d q xq axis k (.scale 0 k v2) (.sth 2)).val w (finProdFinEquiv (j, l)) = τ.s 2 1 j l := by
    refine solve 2 (by decide) _ fun m b => ?_
    change (⟨((0 : ℚ) : ℝ), (((k : ℚ)) : ℝ)⟩ : ℂ) * v2.val w (finProdFinEquiv (m, b)) = _
    rw [hik, e2]
    exact (rel.polar 2 m b m.isLt b.isLt).symm
  have fin3 : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  refine ⟨fun a j l => ?_, fun a b j l => ?_⟩
  · rcases fin3 a with rfl | rfl | rfl
    · exact e0 j l
    · exact e1 j l
    · exact e2 j l
  · rcases fin3 a with rfl | rfl | rfl <;> rcases fin3 b with rfl | rfl | rfl
    · exact e00 j l
    · exact s01 j l
    · exact z0 j l
    · exact r1 j l
    · exact e11 j l
    · exact z1 j l
    · exact r2 j l
    · exact s21 j l
    · exact e22 j l

end Modes

end cells.cell_geometry
end
