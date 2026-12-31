import Audit.cells.CellGeometryThetaKeys

/-!
# `CellGeometry._construct_theta`: what the building blocks give on the vector of a mode

Page: `cell_geometry.md`, lines 204-268. The values `MExp.val` of the steps `corner`, `moment`, `z_face`, `r_face`,
`strain_r`, `strain_z`, `solve_r`.
-/

open NSOrbit NSOrbit.KitFloat Common arith.backends arith.kernels.balls
open scoped Matrix

noncomputable section
namespace cells.cell_geometry

/-! ### Shapes -/

section Shapes

variable {w : ℕ} (V : Fin w → ℂ)

lemma sum_eye {m n : ℕ} (i : Fin m) (f : Fin n → ℂ) :
    ∑ a, ((eye m n i a : ℝ) : ℂ) * f a = if h : i.val < n then f ⟨i.val, h⟩ else 0 := by
  unfold eye
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i.val, h⟩]
    · simp
    · intro b _ hb
      rw [if_neg (fun e => hb (Fin.ext e.symm))]
      simp
    · simp
  · refine Finset.sum_eq_zero fun a _ => ?_
    have := a.isLt
    rw [if_neg (by omega)]
    simp

lemma val_onR {m n nz : ℕ} (x : Matrix (Fin m) (Fin n) ℝ) (e : MExp w (n * nz)) (j : Fin m) (l : Fin nz) :
    (MExp.onR x e).val V (finProdFinEquiv (j, l)) = ∑ a, (x j a : ℂ) * e.val V (finProdFinEquiv (a, l)) := by
  simp only [MExp.val, Equiv.symm_apply_apply]

lemma val_onZ {m n jn : ℕ} (x : Matrix (Fin m) (Fin n) ℝ) (e : MExp w (jn * n)) (j : Fin jn) (l : Fin m) :
    (MExp.onZ x e).val V (finProdFinEquiv (j, l)) = ∑ a, (x l a : ℂ) * e.val V (finProdFinEquiv (j, a)) := by
  simp only [MExp.val, Equiv.symm_apply_apply]

lemma val_asR {n : ℕ} (e : MExp w n) (i : Fin 1) (l : Fin n) :
    (Theta.asR e).val V (finProdFinEquiv (i, l)) = e.val V l := by
  change e.val V _ = e.val V l
  congr 1
  apply Fin.ext
  have := i.isLt
  simp [finProdFinEquiv, show i.val = 0 by omega]

lemma val_asZ {n : ℕ} (e : MExp w n) (j : Fin n) (i : Fin 1) :
    (Theta.asZ e).val V (finProdFinEquiv (j, i)) = e.val V j := by
  change e.val V _ = e.val V j
  congr 1
  apply Fin.ext
  have := i.isLt
  simp [finProdFinEquiv, show i.val = 0 by omega]

lemma val_colR {m n : ℕ} (v : ℕ → ℝ) (e : MExp w n) (j : Fin m) (l : Fin n) :
    (MExp.onR (colV v m) (Theta.asR e)).val V (finProdFinEquiv (j, l)) = (v j : ℂ) * e.val V l := by
  rw [val_onR, Fin.sum_univ_one, val_asR]
  rfl

lemma val_colZ {m n : ℕ} (v : ℕ → ℝ) (e : MExp w n) (j : Fin n) (l : Fin m) :
    (MExp.onZ (colV v m) (Theta.asZ e)).val V (finProdFinEquiv (j, l)) = (v l : ℂ) * e.val V j := by
  rw [val_onZ, Fin.sum_univ_one, val_asZ]
  rfl

lemma val_resize {n1 n2 : ℕ} (m1 m2 : ℕ) (e : MExp w (n1 * n2)) (j : Fin m1) (l : Fin m2) :
    (Theta.resize m1 m2 e).val V (finProdFinEquiv (j, l)) =
      if h : j.val < n1 ∧ l.val < n2 then e.val V (finProdFinEquiv (⟨j.val, h.1⟩, ⟨l.val, h.2⟩)) else 0 := by
  unfold Theta.resize
  rw [val_onZ]
  simp only [val_onR]
  rw [sum_eye]
  by_cases h2 : l.val < n2
  · rw [dif_pos h2, sum_eye]
    by_cases h1 : j.val < n1
    · rw [dif_pos h1, dif_pos ⟨h1, h2⟩]
    · rw [dif_neg h1, dif_neg (fun h => h1 h.1)]
  · rw [dif_neg h2, dif_neg (fun h => h2 h.2)]

/-- `(N_k m)_a` of expressions. -/
lemma val_nOf (k : ℤ) {n : ℕ} (m : Fin 3 → MExp w n) (a : Fin 3) (i : Fin n) :
    (Theta.nOf k m a).val V i = nNum k (fun b => (m b).val V i) a := by
  have hk : (⟨0, (k : ℝ)⟩ : ℂ) = ik k := by
    apply Complex.ext <;> simp [ik]
  fin_cases a <;> simp [Theta.nOf, nNum, MExp.val, hk, sub_eq_add_neg]

end Shapes

/-! ### The building blocks -/

section Blocks

variable {Q q xq : ℕ} {axis : Bool} {k : ℤ} (d : ThetaData Q) (τ : ModeNumbers)
  (w : Fin (Theta.wd Q q xq axis k) → ℂ)

lemma val_xVar (bd : BoundaryNumbers q axis k τ (xPart w)) {n : ℕ} (key : ℕ → BdryKey) (i : Fin n)
    (hv : (key i).Valid q) (hu : ¬(key i).Unused axis k) :
    (Theta.xVar q xq axis k key : Theta.E Q q xq axis k n).val w i = τ.bdry (key i) := by
  change (xCol Q q xq axis (decide (k = 0)) (key i)).elim 0 w = _
  rw [xCol_elim]
  exact bd _ hv hu

lemma val_free (fr : FreeNumbers Q q xq axis k τ w) (e : FreeKey) :
    (freeCol Q q xq axis (decide (k = 0)) e).elim 0 w =
      if e ∈ freeKeys Q q axis (decide (k = 0)) then τ.free e else 0 := by
  split_ifs with h
  · exact fr e h
  · unfold freeCol
    rw [if_neg h]
    rfl

lemma val_varL_ok (fr : FreeNumbers Q q xq axis k τ w) {n : ℕ} (key : ℕ → FreeKey) (i : Fin n)
    (h : KeyOk Q q axis (decide (k = 0)) (key i)) :
    (Theta.varL q xq axis k key : Theta.E Q q xq axis k n).val w i = τ.free (key i) := by
  change (freeCol Q q xq axis (decide (k = 0)) (key i)).elim 0 w = _
  rw [val_free τ w fr, if_pos ((mem_freeKeys ..).2 h)]

lemma val_varL_no {n : ℕ} (key : ℕ → FreeKey) (i : Fin n) (h : ¬KeyOk Q q axis (decide (k = 0)) (key i)) :
    (Theta.varL q xq axis k key : Theta.E Q q xq axis k n).val w i = 0 := by
  change (freeCol Q q xq axis (decide (k = 0)) (key i)).elim 0 w = _
  rw [freeCol_none h]
  rfl

lemma val_varT_ok (fr : FreeNumbers Q q xq axis k τ w) {n n' : ℕ} (key : ℕ → ℕ → FreeKey) (j : Fin n) (l : Fin n')
    (h : KeyOk Q q axis (decide (k = 0)) (key j l)) :
    (Theta.varT q xq axis k key : Theta.E Q q xq axis k (n * n')).val w (finProdFinEquiv (j, l)) =
      τ.free (key j l) := by
  change (freeCol Q q xq axis (decide (k = 0)) _).elim 0 w = _
  simp only [Equiv.symm_apply_apply]
  rw [val_free τ w fr, if_pos ((mem_freeKeys ..).2 h)]

lemma val_varT_no {n n' : ℕ} (key : ℕ → ℕ → FreeKey) (j : Fin n) (l : Fin n')
    (h : ¬KeyOk Q q axis (decide (k = 0)) (key j l)) :
    (Theta.varT q xq axis k key : Theta.E Q q xq axis k (n * n')).val w (finProdFinEquiv (j, l)) = 0 := by
  change (freeCol Q q xq axis (decide (k = 0)) _).elim 0 w = _
  simp only [Equiv.symm_apply_apply]
  rw [freeCol_none h]
  rfl

lemma val_corn (bd : BoundaryNumbers q axis k τ (xPart w)) (i j : Fin 2) (c : Fin 4) (h : c ≠ 3 ∨ k = 0)
    (t : Fin 1) :
    (Theta.corn q xq axis k i j c : Theta.E Q q xq axis k 1).val w t =
      if axis = true ∧ i = 0 then 0 else τ.bdry (.corner j i c) := by
  unfold Theta.corn
  split_ifs with ha
  · rfl
  · refine val_xVar τ w bd _ _ trivial ?_
    rintro (hu | ⟨hk, hc⟩)
    · exact ha hu
    · rcases h with h | h
      · exact h hc
      · exact hk h

lemma faceR_val (i : Fin 2) : (faceR i).val = i.val := by
  fin_cases i <;> rfl

lemma faceZ_val (j : Fin 2) : (faceZ j).val = j.val + 2 := by
  fin_cases j <;> rfl

/-- The numbers of `x` on a side `r` that is used. -/
lemma val_velR (bd : BoundaryNumbers q axis k τ (xPart w)) (i : Fin 2) (hi : ¬(axis = true ∧ i = 0)) (a : Fin 3)
    (l : Fin (q + 1)) (h : ¬(k = 0 ∧ l.val = 0 ∧ a = 0)) :
    (Theta.xVar q xq axis k fun l => .vel (faceR i) a l : Theta.E Q q xq axis k (q + 1)).val w l = τ.tR i a l := by
  have hf := faceR_val i
  have hi2 := i.isLt
  rw [val_xVar τ w bd]
  · fin_cases i <;> rfl
  · change l.val < nVel q (faceR i)
    unfold nVel
    rw [if_pos (by omega)]
    exact l.isLt
  · rintro (⟨ha, h0⟩ | ⟨hk, hl, (⟨-, h0⟩ | ⟨h2, -⟩)⟩)
    · exact hi ⟨ha, Fin.ext (by rw [← hf, h0]; rfl)⟩
    · exact h ⟨hk, hl, h0⟩
    · omega

lemma val_velZ (bd : BoundaryNumbers q axis k τ (xPart w)) (j : Fin 2) (a : Fin 3)
    (l : Fin (q + 2)) (h : ¬(k = 0 ∧ l.val = 0 ∧ a = 2)) :
    (Theta.xVar q xq axis k fun l => .vel (faceZ j) a l : Theta.E Q q xq axis k (q + 2)).val w l = τ.mZ j a l := by
  have hf := faceZ_val j
  rw [val_xVar τ w bd]
  · fin_cases j <;> rfl
  · change l.val < nVel q (faceZ j)
    unfold nVel
    rw [if_neg (by omega)]
    exact l.isLt
  · rintro (⟨-, h0⟩ | ⟨hk, hl, (⟨h2, -⟩ | ⟨-, h0⟩)⟩)
    · have : (faceZ j).val = 0 := by rw [h0]; rfl
      omega
    · omega
    · exact h ⟨hk, hl, h0⟩

variable (rel : ThetaRel d q axis k τ) (bd : BoundaryNumbers q axis k τ (xPart w))
include rel bd

/-- `moment[f][a]` on a side `r` that is used: `∫ c_l v_a dz`. -/
lemma val_momR (i : Fin 2) (hi : ¬(axis = true ∧ i = 0)) (a : Fin 3) (l : Fin (q + 1)) :
    (Theta.momR d q xq axis k i a).val w l = τ.tR i a l := by
  unfold Theta.momR
  simp only
  split_ifs with h
  · obtain ⟨hk, ha, -⟩ := h
    subst ha
    change (Fin.addCases _ _ : Fin (1 + q) → ℂ) (Fin.cast (Nat.add_comm q 1) l) = _
    obtain ⟨l', hl'⟩ : ∃ l', Fin.cast (Nat.add_comm q 1) l = l' := ⟨_, rfl⟩
    have hv : l.val = l'.val := by rw [← hl']; rfl
    rw [hl', hv]
    clear hl' hv
    induction l' using Fin.addCases with
    | left t =>
      simp only [Fin.addCases_left]
      change ∑ s : Fin 1, ((d.cHi 0 / d.rEnd i : ℝ) : ℂ) *
        ((Theta.corn q xq axis k i 0 3 : Theta.E Q q xq axis k 1).val w s -
          (Theta.corn q xq axis k i 1 3 : Theta.E Q q xq axis k 1).val w s) = τ.tR i 0 (Fin.castAdd q t).val
      have ht : (Fin.castAdd q t).val = 0 := by
        have := t.isLt
        simp only [Fin.val_castAdd]
        omega
      rw [Fin.sum_univ_one, val_corn τ w bd _ _ _ (Or.inr hk), val_corn τ w bd _ _ _ (Or.inr hk), if_neg hi,
        if_neg hi, ht, rel.psiR hk i]
      · rfl
      · intro ha
        have : i ≠ 0 := fun h0 => hi ⟨ha, h0⟩
        omega
    | right t =>
      simp only [Fin.addCases_right]
      change (Theta.xVar q xq axis k fun l => .vel (faceR i) 0 l : Theta.E Q q xq axis k (q + 1)).val w t.succ =
        τ.tR i 0 (Fin.natAdd 1 t).val
      rw [val_velR τ w bd i hi 0 t.succ (by simp)]
      congr 1
      simp [Nat.add_comm]
  · exact val_velR τ w bd i hi a l (fun h' => h ⟨h'.1, h'.2.2, hi⟩)

/-- `moment[f][a]` on a side `z`: `∫ W_l v_a dr`. -/
lemma val_momZ (j : Fin 2) (a : Fin 3) (l : Fin (q + 2)) :
    (Theta.momZ d q xq axis k j a).val w l = τ.mZ j a l := by
  unfold Theta.momZ
  simp only
  split_ifs with h
  · obtain ⟨hk, ha⟩ := h
    subst ha
    change (Fin.addCases _ _ : Fin (1 + (q + 1)) → ℂ) (Fin.cast (Nat.add_comm (q + 1) 1) l) = _
    obtain ⟨l', hl'⟩ : ∃ l', Fin.cast (Nat.add_comm (q + 1) 1) l = l' := ⟨_, rfl⟩
    have hv : l.val = l'.val := by rw [← hl']; rfl
    rw [hl', hv]
    clear hl' hv
    induction l' using Fin.addCases with
    | left t =>
      simp only [Fin.addCases_left]
      have ht : (Fin.castAdd (q + 1) t).val = 0 := by
        have := t.isLt
        simp only [Fin.val_castAdd]
        omega
      rw [ht, rel.psiZ hk j]
      change ∑ s : Fin (1 + 1), (d.lead t s : ℂ) * (Fin.addCases (motive := fun _ => ℂ)
        (fun u => (Theta.corn q xq axis k 1 j 3 : Theta.E Q q xq axis k 1).val w u -
          (Theta.corn q xq axis k 0 j 3 : Theta.E Q q xq axis k 1).val w u)
        (fun _ : Fin 1 => (Theta.xVar q xq axis k fun l => .vel (faceZ j) 2 l :
          Theta.E Q q xq axis k (q + 2)).val w 1) s) = _
      rw [Fin.sum_univ_add, Fin.sum_univ_one, Fin.sum_univ_one, Fin.addCases_left, Fin.addCases_right]
      have h1 : ((1 : Fin (q + 2)) : ℕ) = 1 := rfl
      rw [val_corn τ w bd _ _ _ (Or.inr hk), val_corn τ w bd _ _ _ (Or.inr hk),
        val_velZ τ w bd j 2 1 (by simp [h1]), if_neg (by simp), h1]
      have h0 : d.lead t (Fin.castAdd 1 0) = d.lead 0 0 := rfl
      have h0' : d.lead t (Fin.natAdd 1 0) = d.lead 0 1 := rfl
      rw [h0, h0']
      cases axis <;> simp [ModeNumbers.bdry]
    | right t =>
      simp only [Fin.addCases_right]
      change (Theta.xVar q xq axis k fun l => .vel (faceZ j) 2 l : Theta.E Q q xq axis k (q + 2)).val w t.succ =
        τ.mZ j 2 (Fin.natAdd 1 t).val
      rw [val_velZ τ w bd j 2 t.succ (by simp)]
      congr 1
      simp [Nat.add_comm]
  · exact val_velZ τ w bd j a l (fun h' => h ⟨h'.1, h'.2.2⟩)

/-- `r_face`. -/
lemma val_rFace (fr : FreeNumbers Q q xq axis k τ w) (i : Fin 2) (hi : ¬(axis = true ∧ i = 0)) (a : Fin 3) (n : ℕ)
    (hn : n ≤ if axis = true ∧ a.val < 2 then Q + 1 else Q) (l : Fin n) :
    (Theta.rFace d q xq axis k i a n).val w l = τ.tR i a l := by
  have hf := faceR_val i
  have hi2 := i.isLt
  change (∑ s, ((eye n (q + 1) l s : ℝ) : ℂ) * (Theta.momR d q xq axis k i a).val w s) +
    (Theta.varL q xq axis k fun l => .trace (faceR i) a l : Theta.E Q q xq axis k n).val w l = _
  rw [sum_eye]
  by_cases h : l.val < q + 1
  · rw [dif_pos h, val_momR d τ w rel bd i hi, val_varL_no, add_zero]
    rintro (⟨-, -, -, h'⟩ | ⟨h', -⟩)
    · omega
    · omega
  · rw [dif_neg h, val_varL_ok τ w fr, zero_add]
    · fin_cases i <;> rfl
    · left
      refine ⟨by omega, fun ha => ?_, lt_of_lt_of_le l.isLt hn, by omega⟩
      have : i = 1 := by
        have : i ≠ 0 := fun h0 => hi ⟨ha, h0⟩
        omega
      subst this
      rfl

/-- `z_face`: `∫ L b_i v_a dr`; for `k = 0` the numbers of `v_2` above `mTheta` on the side `z_2` are not set. -/
lemma val_zFace (sz : Sizes Q q) (fr : FreeNumbers Q q xq axis k τ w) (j : Fin 2) (a : Fin 3) (i : Fin Q) :
    (Theta.zFace d q xq axis k j a).val w i =
      if k = 0 ∧ a = 2 ∧ j = 1 ∧ mTheta q axis + 1 ≤ i.val then 0 else τ.tZ j a i := by
  have hf := faceZ_val j
  have hj := j.isLt
  have j3 : faceZ j = 3 ↔ j = 1 := by
    fin_cases j <;> decide
  change (∑ s, ((d.toP q axis i s : ℝ) : ℂ) * (Theta.momZ d q xq axis k j a).val w s) +
    (Theta.varL q xq axis k fun i => .trace (faceZ j) a i : Theta.E Q q xq axis k Q).val w i = _
  simp only [val_momZ d τ w rel bd]
  by_cases h : i.val < mTheta q axis + 1
  · rw [val_varL_no, add_zero, ← rel.trace j a i h, if_neg (by omega)]
    rintro (⟨h', -⟩ | ⟨-, -, h', -⟩)
    · omega
    · omega
  · have zero : ∀ s, d.toP q axis i s = 0 := by
      intro s
      unfold ThetaData.toP
      unfold mTheta at h
      cases axis
      · simp only [Bool.false_eq_true, if_false] at h ⊢
        unfold eye
        have := s.isLt
        rw [if_neg (by omega)]
      · simp only [if_true] at h ⊢
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun t _ => ?_
        have := t.isLt
        unfold eye
        rw [if_neg (by omega), zero_mul]
    simp only [zero, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, zero_add]
    split_ifs with hc
    · refine val_varL_no w _ _ ?_
      rintro (⟨h', -⟩ | ⟨-, -, -, h'⟩)
      · omega
      · exact h' ⟨by simp [hc.1], hc.2.1, j3.2 hc.2.2.1⟩
    · rw [val_varL_ok τ w fr]
      · fin_cases j <;> rfl
      · right
        refine ⟨by omega, i.isLt, by omega, fun h' => hc ?_⟩
        exact ⟨by simpa using h'.1, h'.2.1, j3.1 h'.2.2, by omega⟩

end Blocks

/-! ### `solve_r`, `strain_r`, `strain_z` -/

section Solves

variable {Q q xq : ℕ} {axis : Bool} {k : ℤ} (d : ThetaData Q) (τ : ModeNumbers)
  (w : Fin (Theta.wd Q q xq axis k) → ℂ)

/-- `solve_r`: `s` from `R s` and from its last row and column. -/
lemma val_solveR (hR : IsUnit d.Rsq.det) (rhs : Theta.E Q q xq axis k (Q * Q)) (key : ℕ → ℕ → FreeKey)
    (s : ℕ → ℕ → ℂ)
    (hrhs : ∀ m b : Fin Q, rhs.val w (finProdFinEquiv (m, b)) = ∑ m' : Fin (Q + 1), (ent d.R m m' : ℂ) * s m' b)
    (hextra : ∀ j l : Fin (Q + 1),
      (Theta.varT q xq axis k key : Theta.E Q q xq axis k ((Q + 1) * (Q + 1))).val w (finProdFinEquiv (j, l)) =
        if j.val = Q ∨ l.val = Q then s j l else 0) (j l : Fin (Q + 1)) :
    (Theta.solveR d q xq axis k rhs key).val w (finProdFinEquiv (j, l)) = s j l := by
  have key1 := ThetaLinear.solveFill Q d.Rsq hR (fun j => ent d.R j Q) s
    (fun m b => rhs.val w (finProdFinEquiv (m, b)))
    (fun j l => by
      rw [hrhs, Fin.sum_univ_castSucc]
      rfl)
    (fun j l => (Theta.varT q xq axis k key : Theta.E Q q xq axis k ((Q + 1) * (Q + 1))).val w
      (finProdFinEquiv (j, l))) hextra d.fillQ
    (fun j m => by
      unfold ThetaData.fillQ
      rw [Matrix.of_apply]
      rfl) j l
  rw [← key1]
  unfold Theta.solveR
  simp only [MExp.val]
  simp only [Equiv.symm_apply_apply]
  congr 1
  congr 1
  · change (Theta.resize (Q + 1) (Q + 1) (MExp.onR d.padInv rhs)).val w (finProdFinEquiv (j, l)) = _
    rw [val_resize]
    have hj := j.isLt
    have pad : ∀ m : Fin Q, ((d.padInv j m : ℝ) : ℂ) =
        ∑ i : Fin Q, (if j.val = i.val then (1 : ℂ) else 0) * ((d.Rsq⁻¹ i m : ℝ) : ℂ) := by
      intro m
      unfold ThetaData.padInv
      rw [Matrix.mul_apply]
      push_cast
      exact Finset.sum_congr rfl fun i _ => by
        unfold eye
        split_ifs <;> simp
    by_cases hl : l.val < Q
    · rw [dif_pos ⟨hj, hl⟩, val_onR]
      symm
      rw [Finset.sum_eq_single (⟨l.val, hl⟩ : Fin Q)]
      · rw [if_pos rfl, one_mul]
        exact Finset.sum_congr rfl fun m _ => by rw [pad]
      · intro b _ hb
        rw [if_neg (fun e => hb (Fin.ext e.symm)), zero_mul]
      · simp
    · rw [dif_neg (fun h => hl h.2)]
      refine (Finset.sum_eq_zero fun b _ => ?_).symm
      have := b.isLt
      rw [if_neg (by omega), zero_mul]
  · refine Finset.sum_congr rfl fun b _ => ?_
    have e : ((ThetaData.restQ Q l b : ℝ) : ℂ) =
        (if l = b then (1 : ℂ) else 0) - (if l.val = Q ∧ b.val = Q then 1 else 0) := by
      unfold ThetaData.restQ ThetaData.cornerQ
      rw [Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply]
      split_ifs <;> simp
    rw [e]
  · refine Finset.sum_congr rfl fun b _ => ?_
    have e : ((ThetaData.cornerQ Q l b : ℝ) : ℂ) = (if l.val = Q ∧ b.val = Q then (1 : ℂ) else 0) := by
      unfold ThetaData.cornerQ
      rw [Matrix.of_apply]
      split_ifs <;> simp
    rw [e]

variable (rel : ThetaRel d q axis k τ) (bd : BoundaryNumbers q axis k τ (xPart w))
  (fr : FreeNumbers Q q xq axis k τ w)
include rel bd fr

/-- `strain_r` gives `s_a0 = ∂_r v_a`. -/
lemma val_strainR (hR : IsUnit d.Rsq.det) (a : Fin 3) (va : Theta.E Q q xq axis k (Q * Q))
    (sigma : Theta.E Q q xq axis k ((Q + 1) * (Q + 1)))
    (hva : ¬(axis = true ∧ a.val < 2) → ∀ j l : Fin Q, va.val w (finProdFinEquiv (j, l)) = τ.v a j l)
    (h0 : axis = true → a = 0 → ∀ i l : Fin (Q + 1), sigma.val w (finProdFinEquiv (i, l)) = τ.s 1 1 i l)
    (h1 : axis = true → a = 1 → ∀ i l : Fin (Q + 1), sigma.val w (finProdFinEquiv (i, l)) = -τ.s 0 1 i l)
    (j l : Fin (Q + 1)) :
    (Theta.strainR d q xq axis k a va sigma).val w (finProdFinEquiv (j, l)) = τ.s a 0 j l := by
  have h01 : ¬(axis = true ∧ (1 : Fin 2) = 0) := by simp
  have fin3 : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  have hj := j.isLt
  have hl := l.isLt
  unfold Theta.strainR
  split_ifs with hax ha2
  · -- axis cell, a = 0, 1
    change (MExp.onR (colV (fun j => d.bHi j * d.r2) (Q + 1)) (Theta.asR (Theta.rFace d q xq axis k 1 a
      (Q + 1)))).val w (finProdFinEquiv (j, l)) - (MExp.onR d.IRD sigma).val w (finProdFinEquiv (j, l)) = _
    have ird : ∀ i : Fin (Q + 1), d.IRD j i = ent (1 + d.R * d.D) i j := fun _ => rfl
    rw [val_colR, val_rFace d τ w rel bd fr 1 h01 a (Q + 1) (by rw [if_pos ⟨hax, ha2⟩]), val_onR]
    simp only [ird]
    rcases fin3 a with rfl | rfl | rfl
    · simp only [h0 hax rfl]
      rw [rel.dr_axis0 hax j l (by omega) (by omega)]
    · simp only [h1 hax rfl, mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add]
      rw [rel.dr_axis1 hax j l (by omega) (by omega)]
    · exact absurd ha2 (by decide)
  · -- axis cell, a = 2
    have a2 : a = 2 := by
      rcases fin3 a with rfl | rfl | rfl
      · exact absurd (by decide) ha2
      · exact absurd (by decide) ha2
      · rfl
    subst a2
    refine val_solveR d w hR _ _ (fun j l => τ.s 2 0 j l) (fun m b => ?_) (fun j l => ?_) j l
    · change (MExp.onR (colV (fun j => d.bHi j * d.r2 ^ 2) Q) (Theta.asR (Theta.rFace d q xq axis k 1 2
        Q))).val w (finProdFinEquiv (m, b)) - (MExp.onR d.IIRD va).val w (finProdFinEquiv (m, b)) = _
      have iird : ∀ i : Fin Q, d.IIRD m i = ent ((2 : ℝ) • 1 + d.R * d.D) i m := fun _ => rfl
      rw [val_colR, val_rFace d τ w rel bd fr 1 h01 2 Q (by rw [if_neg (fun h => ha2 h.2)]), val_onR,
        rel.dr_axis2 hax m b m.isLt b.isLt]
      simp only [iird, hva (fun h => ha2 h.2)]
    · have hj := j.isLt
      have hl := l.isLt
      split_ifs with h
      · rw [val_varT_ok τ w fr]
        · rfl
        · refine ⟨fun h' => ha2 h'.2, hj, hl, fun hlt => ⟨hax, ?_⟩⟩
          omega
      · refine val_varT_no w _ _ _ fun h' => h ?_
        by_cases hq : l.val < Q
        · exact Or.inl (h'.2.2.2 hq).2
        · exact Or.inr (by omega)
  · -- off the axis
    have hax' : axis = false := by simpa using hax
    change (Theta.resize (Q + 1) (Q + 1) (MExp.sub (MExp.sub
        (MExp.onR (colV d.bHi (Q + 1)) (Theta.asR (Theta.rFace d q xq axis k 1 a Q)))
        (MExp.onR (colV d.bLo (Q + 1)) (Theta.asR (Theta.rFace d q xq axis k 0 a Q))))
        (MExp.onR d.Dadj va))).val w (finProdFinEquiv (j, l)) +
      (Theta.varT q xq axis k (.sr a) : Theta.E Q q xq axis k ((Q + 1) * (Q + 1))).val w
        (finProdFinEquiv (j, l)) = _
    have h00 : ¬(axis = true ∧ (0 : Fin 2) = 0) := by simp [hax']
    have whole : ¬(axis = true ∧ a.val < 2) := by simp [hax']
    rw [val_resize]
    by_cases hq : l.val < Q
    · rw [dif_pos ⟨hj, hq⟩, val_varT_no, add_zero]
      · set m : Fin Q := ⟨l.val, hq⟩ with hm
        change (MExp.onR (colV d.bHi (Q + 1)) (Theta.asR (Theta.rFace d q xq axis k 1 a Q))).val w
            (finProdFinEquiv (j, m)) -
          (MExp.onR (colV d.bLo (Q + 1)) (Theta.asR (Theta.rFace d q xq axis k 0 a Q))).val w
            (finProdFinEquiv (j, m)) - (MExp.onR d.Dadj va).val w (finProdFinEquiv (j, m)) = _
        have da : ∀ i : Fin Q, d.Dadj j i = ent d.D i j := fun _ => rfl
        rw [val_colR, val_colR, val_rFace d τ w rel bd fr 1 h01 a Q (by rw [if_neg whole]),
          val_rFace d τ w rel bd fr 0 h00 a Q (by rw [if_neg whole]), val_onR]
        simp only [da, hva whole]
        rw [rel.dr_off hax' a j l (by omega) hq]
      · intro h'
        exact hax (h'.2.2.2 hq).1
    · rw [dif_neg (fun h => hq h.2), zero_add, val_varT_ok τ w fr]
      · rfl
      · exact ⟨whole, hj, hl, fun h => absurd h hq⟩

/-- `strain_z` gives `s_a2 = ∂_z v_a`. -/
lemma val_strainZ (sz : Sizes Q q) (a : Fin 3) (ha : k ≠ 0 ∨ a ≠ 2) (va : Theta.E Q q xq axis k (Q * Q))
    (hva : ∀ j l : Fin Q, va.val w (finProdFinEquiv (j, l)) = τ.v a j l) (j m : Fin (Q + 1)) :
    (Theta.strainZ d q xq axis k a va).val w (finProdFinEquiv (j, m)) = τ.s a 2 j m := by
  have hj := j.isLt
  have hm := m.isLt
  have no : ¬(k = 0 ∧ a = 2) := fun h => ha.elim (fun h' => h' h.1) (fun h' => h' h.2)
  change (Theta.resize (Q + 1) (Q + 1) (MExp.sub (MExp.sub
      (MExp.onZ (colV d.cHi (Q + 1)) (Theta.asZ (Theta.zFace d q xq axis k 1 a)))
      (MExp.onZ (colV d.cLo (Q + 1)) (Theta.asZ (Theta.zFace d q xq axis k 0 a))))
      (MExp.onZ d.DzAdj va))).val w (finProdFinEquiv (j, m)) +
    (Theta.varT q xq axis k (.sz a) : Theta.E Q q xq axis k ((Q + 1) * (Q + 1))).val w
      (finProdFinEquiv (j, m)) = _
  rw [val_resize]
  by_cases hq : j.val < Q
  · rw [dif_pos ⟨hq, hm⟩, val_varT_no, add_zero]
    · set i : Fin Q := ⟨j.val, hq⟩ with hi
      change (MExp.onZ (colV d.cHi (Q + 1)) (Theta.asZ (Theta.zFace d q xq axis k 1 a))).val w
          (finProdFinEquiv (i, m)) -
        (MExp.onZ (colV d.cLo (Q + 1)) (Theta.asZ (Theta.zFace d q xq axis k 0 a))).val w
          (finProdFinEquiv (i, m)) - (MExp.onZ d.DzAdj va).val w (finProdFinEquiv (i, m)) = _
      have da : ∀ l : Fin Q, d.DzAdj m l = ent d.Dz l m := fun _ => rfl
      rw [val_colZ, val_colZ, val_zFace d τ w rel bd sz fr, val_zFace d τ w rel bd sz fr,
        if_neg (fun h => no ⟨h.1, h.2.1⟩), if_neg (fun h => no ⟨h.1, h.2.1⟩), val_onZ]
      simp only [da, hva]
      rw [rel.dz a j m hq (by omega)]
    · intro h'
      exact absurd h'.2.2.2 (by omega)
  · rw [dif_neg (fun h => hq h.1), zero_add, val_varT_ok τ w fr]
    · rfl
    · exact ⟨fun h => no ⟨by simpa using h.1, h.2⟩, hj, hm, by omega⟩

end Solves

end cells.cell_geometry
end
