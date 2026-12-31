import Audit.cells.CellGeometryThetaZero

/-!
# `CellGeometry._construct_theta`: the sides, and the matrices give back the numbers of a mode

Page: `cell_geometry.md`, lines 204-268. `thetaAlgebra` is `ThetaAlgebra`: if `ThetaRel` holds, `face_strain` and
`pres_cols` give the side moments on every vector with the boundary numbers of the mode, and `V`, `S` give the
coefficients if the free entries are those of the mode.
-/

open NSOrbit NSOrbit.KitFloat Common arith.backends arith.kernels.balls
open scoped Matrix

noncomputable section
namespace cells.cell_geometry

section Sides

variable {Q q xq : ℕ} {axis : Bool} {k : ℤ} (d : ThetaData Q) (τ : ModeNumbers)
  (w : Fin (Theta.wd Q q xq axis k) → ℂ) (rel : ThetaRel d q axis k τ)
  (bd : BoundaryNumbers q axis k τ (xPart w))

lemma val_actCol {n : ℕ} (v : ℕ → ℝ) (e : MExp (Theta.wd Q q xq axis k) 1) (l : Fin n) :
    (MExp.act (colV v n) e).val w l = (v l : ℂ) * e.val w 0 := by
  change ∑ s : Fin 1, (v l : ℂ) * e.val w s = _
  rw [Fin.sum_univ_one]

include bd

/-- A given derivative on a side. -/
lemma val_grad (f : Fin 4) (hf : ¬(axis = true ∧ f = 0)) (c : Fin 2) (l : Fin (q + 1)) :
    (Theta.xVar q xq axis k fun l => .grad f c l : Theta.E Q q xq axis k (q + 1)).val w l =
      τ.bdry (.grad f c l) :=
  val_xVar τ w bd _ _ l.isLt hf

include rel

/-- **The side moments on `r = r_i`.** -/
lemma val_sideR (i : Fin 2) (hi : axis = true → i = 1) (a b : Fin 3) (l : Fin (q + 1)) :
    (Theta.sideR' d q xq axis k i a b).val w l = τ.fR i a b l := by
  have h0 : ¬(axis = true ∧ i = 0) := fun h => by
    have := hi h.1
    rw [h.2] at this
    exact absurd this (by decide)
  have hl := l.isLt
  set m1 : Fin 3 → Theta.E Q q xq axis k (q + 1) := fun a =>
    .act ((1 / d.rEnd i) • (1 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)) (Theta.nOf k (Theta.momR d q xq axis k i) a)
    with hm1
  set m2 : Fin 3 → Theta.E Q q xq axis k (q + 1) := fun a =>
    .sub (.sub (.act (colV d.cHi (q + 1)) (Theta.corn q xq axis k i 1 a.castSucc))
      (.act (colV d.cLo (q + 1)) (Theta.corn q xq axis k i 0 a.castSucc)))
      (.act (d.DzSide q) (Theta.momR d q xq axis k i a)) with hm2
  have e1 : ∀ a, (m1 a).val w l = τ.fR i a 1 l := by
    intro a
    have hmom : (fun b => (Theta.momR d q xq axis k i b).val w l) = fun b => τ.tR i b l := by
      funext b
      exact val_momR d τ w rel bd i h0 b l
    change ∑ s, ((((1 / d.rEnd i) • (1 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)) l s : ℝ) : ℂ) *
      (Theta.nOf k (Theta.momR d q xq axis k i) a).val w s = _
    rw [Finset.sum_eq_single l]
    · rw [val_nOf, hmom, rel.sideR_t i hi a l hl, Matrix.smul_apply, Matrix.one_apply_eq]
      simp
    · intro c _ hc
      rw [Matrix.smul_apply, Matrix.one_apply_ne (Ne.symm hc)]
      simp
    · simp
  have e2 : ∀ a, (m2 a).val w l = τ.fR i a 2 l := by
    intro a
    have ha : a.castSucc ≠ 3 := by
      intro h
      have h' := congrArg Fin.val h
      have := a.isLt
      simp at h'
      omega
    have hco : ∀ j : Fin 2, τ.bdry (.corner j i a.castSucc) = τ.co i j a := by
      intro j
      fin_cases a <;> rfl
    change (MExp.act (colV d.cHi (q + 1)) (Theta.corn q xq axis k i 1 a.castSucc)).val w l -
        (MExp.act (colV d.cLo (q + 1)) (Theta.corn q xq axis k i 0 a.castSucc)).val w l -
        ∑ s : Fin (q + 1), (d.DzSide q l s : ℂ) * (Theta.momR d q xq axis k i a).val w s = _
    have dz : ∀ s : Fin (q + 1), d.DzSide q l s = ent d.Dz s l := fun _ => rfl
    rw [val_actCol, val_actCol, val_corn τ w bd _ _ _ (Or.inl ha), val_corn τ w bd _ _ _ (Or.inl ha),
      if_neg h0, if_neg h0, hco, hco, rel.sideR_z i hi a l hl]
    simp only [dz, val_momR d τ w rel bd i h0]
  have hface : faceR i ≠ 0 ∨ i = 0 := by
    fin_cases i
    · exact Or.inr rfl
    · exact Or.inl (by decide)
  have hf : ¬(axis = true ∧ faceR i = 0) := fun h => hface.elim (fun h' => h' h.2) (fun h' => h0 ⟨h.1, h'⟩)
  have eg : ∀ c : Fin 2, (Theta.xVar q xq axis k fun l => .grad (faceR i) c l :
      Theta.E Q q xq axis k (q + 1)).val w l = τ.fR i c.succ 0 l := by
    intro c
    rw [val_grad τ w bd _ hf]
    fin_cases i <;> rfl
  have e00 : (MExp.sub (.neg (m1 1)) (m2 2)).val w l = τ.fR i 0 0 l := by
    change -((m1 1).val w l) - (m2 2).val w l = _
    rw [e1, e2]
    linear_combination -(rel.sideR_div i hi l hl)
  have shape : Theta.sideR' d q xq axis k i =
      ![![.sub (.neg (m1 1)) (m2 2), m1 0, m2 0],
        ![Theta.xVar q xq axis k fun l => .grad (faceR i) 0 l, m1 1, m2 1],
        ![Theta.xVar q xq axis k fun l => .grad (faceR i) 1 l, m1 2, m2 2]] := by
    unfold Theta.sideR'
    rw [if_neg h0]
  have fin3 : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  rw [shape]
  rcases fin3 a with rfl | rfl | rfl <;> rcases fin3 b with rfl | rfl | rfl
  · exact e00
  · exact e1 0
  · exact e2 0
  · exact eg 0
  · exact e1 1
  · exact e2 1
  · exact eg 1
  · exact e1 2
  · exact e2 2

/-- **The side moments on `z = z_j`.** -/
lemma val_sideZ (j : Fin 2) (a b : Fin 3) (l : Fin (q + 1)) :
    (Theta.sideZ' d q xq axis k j a b).val w l = τ.fZ j a b l := by
  have hl := l.isLt
  have erm : ∀ a, (Theta.radial d q xq axis k j a).val w l = τ.fZ j a 0 l := by
    intro a
    have ha : a.castSucc ≠ 3 := by
      intro h
      have h' := congrArg Fin.val h
      have := a.isLt
      simp at h'
      omega
    have hco : ∀ i : Fin 2, τ.bdry (.corner j i a.castSucc) = τ.co i j a := by
      intro i
      fin_cases a <;> rfl
    change (MExp.act (colV (fun i => d.wHi i * d.r2) (q + 1)) (Theta.corn q xq axis k 1 j a.castSucc)).val w l -
        (MExp.act (colV (fun i => d.wLo i * d.r1) (q + 1)) (Theta.corn q xq axis k 0 j a.castSucc)).val w l -
        ∑ s : Fin (q + 2), (d.IRDW q l s : ℂ) * (Theta.momZ d q xq axis k j a).val w s = _
    have ird : ∀ s : Fin (q + 2), d.IRDW q l s = ent (1 + d.RW * d.DW) s l := fun _ => rfl
    have h1 : ¬(axis = true ∧ (1 : Fin 2) = 0) := by simp
    rw [val_actCol, val_actCol, val_corn τ w bd _ _ _ (Or.inl ha), val_corn τ w bd _ _ _ (Or.inl ha),
      if_neg h1, hco, hco, rel.sideZ_r j a l hl]
    simp only [ird, val_momZ d τ w rel bd]
    cases axis <;> simp
  have en : ∀ a, (MExp.rows (fun l : Fin (q + 1) => l.castSucc)
      (Theta.nOf k (Theta.momZ d q xq axis k j) a)).val w l = τ.fZ j a 1 l := by
    intro a
    change (Theta.nOf k (Theta.momZ d q xq axis k j) a).val w l.castSucc = _
    have hmom : (fun b => (Theta.momZ d q xq axis k j b).val w l.castSucc) = fun b => τ.mZ j b l := by
      funext b
      rw [val_momZ d τ w rel bd]
      rfl
    rw [val_nOf, hmom, rel.sideZ_t j a l hl]
  have hf : ¬(axis = true ∧ faceZ j = 0) := fun h => by
    have := congrArg Fin.val h.2
    rw [faceZ_val] at this
    simp at this
  have eg : ∀ c : Fin 2, (Theta.xVar q xq axis k fun i => .grad (faceZ j) c i :
      Theta.E Q q xq axis k (q + 1)).val w l = τ.fZ j c.castSucc 2 l := by
    intro c
    rw [val_grad τ w bd _ hf]
    fin_cases j <;> rfl
  have e22 : (MExp.sub (.neg (Theta.radial d q xq axis k j 0)) (MExp.rows (fun l : Fin (q + 1) => l.castSucc)
      (Theta.nOf k (Theta.momZ d q xq axis k j) 1))).val w l = τ.fZ j 2 2 l := by
    change -((Theta.radial d q xq axis k j 0).val w l) - (MExp.rows (fun l : Fin (q + 1) => l.castSucc)
      (Theta.nOf k (Theta.momZ d q xq axis k j) 1)).val w l = _
    rw [erm, en]
    linear_combination -(rel.sideZ_div j l hl)
  have fin3 : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  rcases fin3 a with rfl | rfl | rfl <;> rcases fin3 b with rfl | rfl | rfl
  · exact erm 0
  · exact en 0
  · exact eg 0
  · exact erm 1
  · exact en 1
  · exact eg 1
  · exact erm 2
  · exact en 2
  · exact e22

end Sides

/-- **The matrices give back the numbers of a mode.** -/
theorem thetaAlgebra : ThetaAlgebra := by
  intro Q q xq axis k sz hk d good τ rel w bd
  have face : (∀ i : Fin 2, Theta.faceStrain d q xq axis k (faceR i) = Theta.sideR' d q xq axis k i) ∧
      ∀ j : Fin 2, Theta.faceStrain d q xq axis k (faceZ j) = Theta.sideZ' d q xq axis k j := by
    constructor <;> intro i <;> fin_cases i <;> rfl
  refine ⟨⟨fun i hi a b l => ?_, fun j a b l => ?_, fun f hf l => ?_⟩, fun fr => ?_⟩
  · unfold thetaFS
    rw [MExp.exact_mulVec, face.1]
    exact val_sideR d τ w rel bd i hi a b l
  · unfold thetaFS
    rw [MExp.exact_mulVec, face.2]
    exact val_sideZ d τ w rel bd j a b l
  · unfold thetaP
    rw [MExp.exact_mulVec]
    refine (val_xVar τ w bd (fun i => .pres f i) l l.isLt (fun h => hf h.1 h.2)).trans ?_
    rfl
  · have int : (∀ (a : Fin 3) (j l : Fin Q),
        ((Theta.fields d q xq axis k).v a).val w (finProdFinEquiv (j, l)) = τ.v a j l) ∧
        (∀ (a b : Fin 3) (j l : Fin (Q + 1)),
          ((Theta.fields d q xq axis k).s a b).val w (finProdFinEquiv (j, l)) = τ.s a b j l) := by
      unfold Theta.fields
      split_ifs with h0
      · exact zero_interior d τ w h0 sz good rel bd fr
      · have hax : axis = false := by
          cases ha : axis
          · rfl
          · exact absurd (hk ha) h0
        exact modes_interior d τ w h0 hax sz good.detR rel bd fr
    refine ⟨fun a j l => ?_, fun a b j l => ?_⟩
    · unfold thetaV
      rw [MExp.exact_mulVec]
      exact int.1 a j l
    · unfold thetaS
      rw [MExp.exact_mulVec]
      exact int.2 a b j l

end cells.cell_geometry
end

#print axioms cells.cell_geometry.thetaAlgebra
