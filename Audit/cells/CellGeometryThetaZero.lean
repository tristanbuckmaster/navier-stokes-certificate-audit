import Audit.cells.CellGeometryThetaModes

/-!
# `CellGeometry._construct_theta`: the branch `k = 0`, both kinds of cells

Page: `cell_geometry.md`, lines 204-268. If `ThetaRel` holds, the expressions `Theta.fieldsZero` give `v_a`, `s_ab`.
-/

open NSOrbit NSOrbit.KitFloat Common arith.backends arith.kernels.balls
open scoped Matrix

noncomputable section
namespace cells.cell_geometry

section Zero

variable {Q q xq : ℕ} {axis : Bool} {k : ℤ} (d : ThetaData Q) (τ : ModeNumbers)
  (w : Fin (Theta.wd Q q xq axis k) → ℂ)

/-- The index `0` of the second place. -/
lemma val_lowest {n nl : ℕ} (e : MExp (Theta.wd Q q xq axis k) (n * (nl + 1))) (j : Fin n) :
    (Theta.lowest e).val w j = e.val w (finProdFinEquiv (j, 0)) := rfl

/-- `act(into_l0, x)`: `x` in the first column, from the row `firstCol` on. -/
lemma val_into (x : Theta.E Q q xq axis k (mTheta q axis)) (j l : Fin (Q + 1)) :
    (MExp.act (ThetaData.into Q q axis) x).val w (finProdFinEquiv (j, l)) =
      ∑ i : Fin (mTheta q axis), if l.val = 0 ∧ j.val = i.val + ThetaData.firstCol axis then x.val w i else 0 := by
  change ∑ i, ((ThetaData.into Q q axis (finProdFinEquiv (j, l)) i : ℝ) : ℂ) * x.val w i = _
  refine Finset.sum_congr rfl fun i _ => ?_
  have hl := l.isLt
  have hv : (finProdFinEquiv (j, l)).val = l.val + (Q + 1) * j.val := rfl
  have iff : (finProdFinEquiv (j, l)).val = (i.val + ThetaData.firstCol axis) * (Q + 1) ↔
      l.val = 0 ∧ j.val = i.val + ThetaData.firstCol axis := by
    rw [hv]
    constructor
    · intro h
      have h' : l.val + (Q + 1) * j.val = 0 + (Q + 1) * (i.val + ThetaData.firstCol axis) := by
        rw [h, Nat.zero_add, Nat.mul_comm]
      have m := congrArg (· % (Q + 1)) h'
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl, Nat.zero_mod] at m
      refine ⟨m, ?_⟩
      rw [m] at h'
      exact Nat.eq_of_mul_eq_mul_left (n := Q + 1) (by omega) (by omega)
    · rintro ⟨h0, hj⟩
      rw [h0, hj, Nat.zero_add, Nat.mul_comm]
  unfold ThetaData.into
  rw [Matrix.of_apply]
  by_cases h : l.val = 0 ∧ j.val = i.val + ThetaData.firstCol axis
  · rw [if_pos (iff.2 h), if_pos h]
    simp
  · rw [if_neg (mt iff.1 h), if_neg h]
    simp

/-- `act(solve_F, u)`. -/
lemma val_solveF (u : Theta.E Q q xq axis k (mTheta q axis + 1)) (j : Fin (mTheta q axis)) :
    (MExp.act (d.solveF q axis) u).val w j =
      ∑ i : Fin (mTheta q axis), (((-(d.Fsq q axis)⁻¹) j i : ℝ) : ℂ) * u.val w i.succ := by
  change ∑ c, ((d.solveF q axis j c : ℝ) : ℂ) * u.val w c = _
  unfold ThetaData.solveF
  simp only [Matrix.mul_apply, Matrix.of_apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i.succ]
  · simp
  · intro c _ hc
    rw [if_neg (fun h => hc (Fin.ext (by simpa using h)))]
    simp
  · simp

variable (hk : k = 0) (sz : Sizes Q q) (good : d.Good q axis) (rel : ThetaRel d q axis k τ)
  (bd : BoundaryNumbers q axis k τ (xPart w)) (fr : FreeNumbers Q q xq axis k τ w)
include hk sz good rel bd fr

/-- `dz_low` is the first column of `s_22`. -/
lemma val_dzLow (s : Fin (mTheta q axis + 1)) (hs : s.val < Q) :
    (Theta.dzLow d q xq axis k).val w s = τ.s 2 2 s 0 := by
  have hs' := s.isLt
  change ∑ i : Fin Q, (((d.cHi 0 • eye (mTheta q axis + 1) Q) s i : ℝ) : ℂ) *
    ((Theta.zFace d q xq axis k 1 2).val w i - (Theta.zFace d q xq axis k 0 2).val w i) = _
  simp only [Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc]
  rw [← Finset.mul_sum, sum_eye, dif_pos hs, val_zFace d τ w rel bd sz fr, val_zFace d τ w rel bd sz fr,
    if_neg (by rintro ⟨-, -, -, h⟩; simp only at h; omega),
    if_neg (by rintro ⟨-, -, h, -⟩; exact absurd h (by decide))]
  rw [rel.dz 2 s 0 hs (Nat.zero_le _), good.c0]
  simp only [good.dc0, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, sub_zero]
  ring

/-- The first column of `s_11` solves the equations `flux + dz = - F s_11`. -/
lemma zero_eq (s : Fin (mTheta q axis + 1)) :
    ∑ c : Fin (Q + 1), (d.F q axis s c : ℂ) * τ.s 1 1 c 0 +
      ((Theta.flux d q xq axis k).val w s + (Theta.dzLow d q xq axis k).val w s) = 0 := by
  have hs' := s.isLt
  have hq : mTheta q axis + 1 ≤ Q := by
    have := sz.two
    have := sz.gap
    unfold mTheta
    split <;> omega
  have hs : s.val < Q := by omega
  rw [val_dzLow d τ w hk sz good rel bd fr s hs]
  have h01 : ¬(axis = true ∧ (1 : Fin 2) = 0) := by simp
  have first : ∀ (i : Fin 2), ¬(axis = true ∧ i = 0) → ∀ t : Fin 1,
      (MExp.rows (fun _ : Fin 1 => (0 : Fin (q + 1))) (Theta.momR d q xq axis k i 0)).val w t = τ.tR i 0 0 :=
    fun i hi t => val_momR d τ w rel bd i hi 0 0
  have dv := rel.div s 0
  have hF : ∀ c : Fin (Q + 1), d.F q axis s c = d.FN axis s c := fun c => rfl
  simp only [hF]
  unfold ThetaData.FN Theta.flux
  by_cases hax : axis = true
  swap
  · -- off the axis
    obtain rfl : axis = false := by simpa using hax
    have h00 : ¬(false = true ∧ (0 : Fin 2) = 0) := by simp
    simp only [Bool.false_eq_true, if_false]
    change _ + ((∑ t : Fin 1, (d.bHi s : ℂ) *
        (MExp.rows (fun _ : Fin 1 => (0 : Fin (q + 1))) (Theta.momR d q xq false k 1 0)).val w t) -
      (∑ t : Fin 1, (d.bLo s : ℂ) *
        (MExp.rows (fun _ : Fin 1 => (0 : Fin (q + 1))) (Theta.momR d q xq false k 0 0)).val w t) +
      τ.s 2 2 s 0) = 0
    rw [Fin.sum_univ_one, Fin.sum_univ_one, first 1 h01, first 0 h00]
    have dr := rel.dr_off rfl 0 s 0 (by omega) (by omega)
    have pol : ∀ i : Fin Q, τ.v 0 i 0 = ∑ m : Fin (Q + 1), (ent d.R i m : ℂ) * τ.s 1 1 m 0 := by
      intro i
      have p : ∑ m : Fin (Q + 1), (ent d.R i m : ℂ) * τ.s 1 1 m 0 = ik k * τ.v 1 i 0 + τ.v 0 i 0 :=
        rel.polar 1 i 0 i.isLt (by omega)
      rw [p, hk]
      simp [ik]
    have delta : ∑ c : Fin (Q + 1), (if s.val = c.val then (1 : ℂ) else 0) * τ.s 1 1 c 0 = τ.s 1 1 s 0 := by
      rw [Finset.sum_eq_single (⟨s.val, by omega⟩ : Fin (Q + 1))]
      · simp
      · intro c _ hc
        rw [if_neg (fun h => hc (Fin.ext h.symm)), zero_mul]
      · simp
    have swap : ∑ c : Fin (Q + 1), (∑ i : Fin Q, (ent d.D i s : ℂ) * (ent d.R i c : ℂ)) * τ.s 1 1 c 0 =
        ∑ i : Fin Q, (ent d.D i s : ℂ) * τ.v 0 i 0 := by
      simp only [pol, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    have lhs : ∑ c : Fin (Q + 1), (((if s.val = c.val then (1 : ℝ) else 0) -
          ∑ i : Fin Q, ent d.D i s * ent d.R i c : ℝ) : ℂ) * τ.s 1 1 c 0 =
        τ.s 1 1 s 0 - ∑ i : Fin Q, (ent d.D i s : ℂ) * τ.v 0 i 0 := by
      push_cast
      simp only [sub_mul, Finset.sum_sub_distrib, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero]
      rw [delta, swap]
    rw [lhs]
    linear_combination dv - dr
  · -- axis cell
    subst hax
    simp only [if_true]
    change _ + ((∑ t : Fin 1, ((d.bHi s * d.r2 : ℝ) : ℂ) *
        (MExp.rows (fun _ : Fin 1 => (0 : Fin (q + 1))) (Theta.momR d q xq true k 1 0)).val w t) +
      τ.s 2 2 s 0) = 0
    rw [Fin.sum_univ_one, first 1 h01]
    have dr := rel.dr_axis0 rfl s 0 (by omega) (Nat.zero_le _)
    have delta : ∑ c : Fin (Q + 1), (ent (1 + d.R * d.D) c s : ℂ) * τ.s 1 1 c 0 =
        τ.s 1 1 s 0 + ∑ c : Fin (Q + 1), (ent (d.R * d.D) c s : ℂ) * τ.s 1 1 c 0 := by
      have hs4 : s.val < Q + 4 := by omega
      have e : ∀ c : Fin (Q + 1), (ent (1 + d.R * d.D) c s : ℂ) =
          (if s.val = c.val then (1 : ℂ) else 0) + (ent (d.R * d.D) c s : ℂ) := by
        intro c
        have hc4 : c.val < Q + 4 := by omega
        unfold ent
        rw [dif_pos ⟨hc4, hs4⟩, dif_pos ⟨hc4, hs4⟩, Matrix.add_apply, Matrix.one_apply]
        push_cast
        congr 1
        by_cases h : s.val = c.val
        · rw [if_pos h, if_pos (Fin.ext h.symm)]
          simp
        · rw [if_neg h, if_neg (fun h' => h (Fin.mk.inj h').symm)]
          simp
      simp only [e, add_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single (⟨s.val, by omega⟩ : Fin (Q + 1))]
      · simp
      · intro c _ hc
        rw [if_neg (fun h => hc (Fin.ext h.symm)), zero_mul]
      · simp
    have neg : ∑ c : Fin (Q + 1), (((-ent (d.R * d.D) c s : ℝ)) : ℂ) * τ.s 1 1 c 0 =
        -∑ c : Fin (Q + 1), (ent (d.R * d.D) c s : ℂ) * τ.s 1 1 c 0 := by
      push_cast
      simp only [neg_mul, Finset.sum_neg_distrib]
    rw [neg]
    rw [delta] at dr
    linear_combination dv - dr

/-- **`T1 = s_11`.** -/
lemma val_t1 (j l : Fin (Q + 1)) :
    (Theta.t1 d q xq axis k).val w (finProdFinEquiv (j, l)) = τ.s 1 1 j l := by
  have k0 : decide (k = 0) = true := decide_eq_true hk
  have hq : mTheta q axis + ThetaData.firstCol axis ≤ Q + 1 := by
    have := sz.two
    have := sz.gap
    unfold mTheta ThetaData.firstCol
    split <;> omega
  set T0 : Theta.E Q q xq axis k ((Q + 1) * (Q + 1)) := Theta.varT q xq axis k (.strain 1) with hT0
  have fixed : ∀ j l : ℕ, (l = 0 ∧ (if axis = true then 1 ≤ j ∧ j ≤ q else j ≤ q)) ↔
      (l = 0 ∧ ∃ i < mTheta q axis, j = i + ThetaData.firstCol axis) := by
    intro j l
    refine and_congr_right fun _ => ?_
    unfold mTheta ThetaData.firstCol
    cases axis
    · simp only [Bool.false_eq_true, if_false, Nat.add_zero]
      exact ⟨fun h => ⟨j, by omega, rfl⟩, fun ⟨i, h, e⟩ => by omega⟩
    · simp only [if_true]
      exact ⟨fun h => ⟨j - 1, by omega, by omega⟩, fun ⟨i, h, e⟩ => by omega⟩
  have T0_free : ∀ j l : Fin (Q + 1),
      ¬(l.val = 0 ∧ ∃ i < mTheta q axis, j.val = i + ThetaData.firstCol axis) →
      T0.val w (finProdFinEquiv (j, l)) = τ.s 1 1 j l := by
    intro j l h
    rw [hT0, val_varT_ok τ w fr]
    · rfl
    · exact ⟨k0, Or.inr rfl, j.isLt, l.isLt, fun _ => mt (fixed _ _).1 h⟩
  have T0_fixed : ∀ i : Fin (mTheta q axis), ∀ h : i.val + ThetaData.firstCol axis < Q + 1,
      T0.val w (finProdFinEquiv (⟨_, h⟩, 0)) = 0 := by
    intro i h
    rw [hT0]
    refine val_varT_no w _ _ _ fun h' => ?_
    exact h'.2.2.2.2 rfl ((fixed _ _).2 ⟨rfl, i, i.isLt, rfl⟩)
  set u : Theta.E Q q xq axis k (mTheta q axis + 1) :=
    .add (.add (.act (d.F q axis) (Theta.lowest T0)) (Theta.flux d q xq axis k)) (Theta.dzLow d q xq axis k)
    with hu
  change T0.val w (finProdFinEquiv (j, l)) +
    (MExp.act (ThetaData.into Q q axis) (.act (d.solveF q axis) u)).val w (finProdFinEquiv (j, l)) = _
  rw [val_into]
  simp only [val_solveF]
  -- the block solve
  have kap : ∀ i : Fin (mTheta q axis), i.val + ThetaData.firstCol axis < Q + 1 := fun i => by
    have := i.isLt
    omega
  set κ : Fin (mTheta q axis) → Fin (Q + 1) := fun i => ⟨i.val + ThetaData.firstCol axis, kap i⟩ with hκ
  have κinj : Function.Injective κ := by
    intro a b h
    have := Fin.mk.inj h
    exact Fin.ext (by omega)
  have sol : ∀ m : Fin (mTheta q axis), τ.s 1 1 (κ m).val 0 =
      ∑ i : Fin (mTheta q axis), (((-(d.Fsq q axis)⁻¹) m i : ℝ) : ℂ) * u.val w i.succ := by
    intro m
    have h := ThetaLinear.blockSolve (mTheta q axis) (Q + 1) (mTheta q axis + 1) (d.F q axis) Fin.succ κ κinj
      good.detF (fun c => τ.s 1 1 c.val 0) (fun c => T0.val w (finProdFinEquiv (c, 0)))
      (fun s => (Theta.flux d q xq axis k).val w s + (Theta.dzLow d q xq axis k).val w s)
      (fun c hc => by
        refine T0_free c 0 fun h => ?_
        obtain ⟨-, i, hi, e⟩ := h
        exact hc ⟨i, hi⟩ (Fin.ext e))
      (fun i => T0_fixed i (kap i))
      (fun s => zero_eq d τ w hk sz good rel bd fr s) m
    rw [h]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    change _ = ((∑ c : Fin (Q + 1), (d.F q axis i.succ c : ℂ) * T0.val w (finProdFinEquiv (c, 0))) +
      (Theta.flux d q xq axis k).val w i.succ) + (Theta.dzLow d q xq axis k).val w i.succ
    rw [add_assoc]
  by_cases h : l.val = 0 ∧ ∃ i < mTheta q axis, j.val = i + ThetaData.firstCol axis
  · obtain ⟨hl, i, hi, hj⟩ := h
    have ej : j = κ ⟨i, hi⟩ := Fin.ext hj
    have el : l = 0 := Fin.ext hl
    rw [Finset.sum_eq_single (⟨i, hi⟩ : Fin (mTheta q axis))]
    · rw [if_pos ⟨hl, hj⟩, ej, el, T0_fixed ⟨i, hi⟩ (kap _), zero_add]
      exact (sol _).symm
    · intro b _ hb
      rw [if_neg]
      intro h'
      exact hb (Fin.ext (by simp only; omega))
    · simp
  · rw [T0_free j l h, Finset.sum_eq_zero, add_zero]
    intro i _
    rw [if_neg]
    intro h'
    exact h ⟨h'.1, i, i.isLt, h'.2⟩

/-- `top_face`: `∫ L b_j v_2 dr` for `z = z_2`. -/
lemma val_topFace (s22 : Theta.E Q q xq axis k ((Q + 1) * (Q + 1)))
    (h22 : ∀ j l : Fin (Q + 1), s22.val w (finProdFinEquiv (j, l)) = τ.s 2 2 j l) (j : Fin Q) :
    (Theta.topFace d q xq axis k s22).val w j = τ.tZ 1 2 j := by
  have hj := j.isLt
  have high : ∀ (n : ℕ) (f : Fin n → ℂ), ∑ b, ((ThetaData.high Q q axis n j b : ℝ) : ℂ) * f b =
      if h : mTheta q axis + 1 ≤ j.val ∧ j.val < n then f ⟨j.val, h.2⟩ else 0 := by
    intro n f
    split_ifs with h
    · rw [Finset.sum_eq_single (⟨j.val, h.2⟩ : Fin n)]
      · unfold ThetaData.high
        rw [Matrix.of_apply, if_pos ⟨rfl, h.1⟩]
        simp
      · intro b _ hb
        unfold ThetaData.high
        rw [Matrix.of_apply, if_neg (fun e => hb (Fin.ext e.1.symm))]
        simp
      · simp
    · refine Finset.sum_eq_zero fun b _ => ?_
      unfold ThetaData.high
      have := b.isLt
      rw [Matrix.of_apply, if_neg (fun e => h ⟨e.2, by omega⟩)]
      simp
  change (Theta.zFace d q xq axis k 1 2).val w j +
    (∑ b : Fin (Q + 1), ((((1 / d.cHi 0) • ThetaData.high Q q axis (Q + 1)) j b : ℝ) : ℂ) *
      (Theta.lowest s22).val w b) +
    (∑ b : Fin Q, ((ThetaData.high Q q axis Q j b : ℝ) : ℂ) * (Theta.zFace d q xq axis k 0 2).val w b) = _
  simp only [Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc]
  rw [← Finset.mul_sum, high, high]
  simp only [val_lowest, h22, val_zFace d τ w rel bd sz fr]
  have z10 : ¬(k = 0 ∧ (2 : Fin 3) = 2 ∧ (0 : Fin 2) = 1 ∧ mTheta q axis + 1 ≤ j.val) :=
    fun h => absurd h.2.2.1 (by decide)
  by_cases h : mTheta q axis + 1 ≤ j.val
  · rw [if_pos ⟨hk, trivial, trivial, h⟩, dif_pos ⟨h, by omega⟩, dif_pos ⟨h, hj⟩,
      if_neg (fun h' : k = 0 ∧ True ∧ (0 : Fin 2) = 1 ∧ mTheta q axis + 1 ≤ j.val => absurd h'.2.2.1 (by decide))]
    have dz := rel.dz 2 j 0 hj (Nat.zero_le _)
    simp only [good.dc0, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, sub_zero, good.c0] at dz
    have c0 : (d.cHi 0 : ℂ) ≠ 0 := by exact_mod_cast good.c0_ne
    simp only [Fin.val_zero]
    rw [dz, zero_add]
    push_cast
    field_simp
    ring
  · rw [if_neg (fun h' => h h'.2.2.2), dif_neg (fun h' => h h'.1), dif_neg (fun h' => h h'.1), mul_zero, add_zero,
      add_zero]

/-- **The interior for `k = 0`.** -/
lemma zero_interior :
    (∀ (a : Fin 3) (j l : Fin Q),
      ((Theta.fieldsZero d q xq axis k).v a).val w (finProdFinEquiv (j, l)) = τ.v a j l) ∧
    (∀ (a b : Fin 3) (j l : Fin (Q + 1)),
      ((Theta.fieldsZero d q xq axis k).s a b).val w (finProdFinEquiv (j, l)) = τ.s a b j l) := by
  have k0 : decide (k = 0) = true := decide_eq_true hk
  have ik0 : ik k = 0 := by
    rw [hk]
    simp [ik]
  have hR := good.detR
  set s01 : Theta.E Q q xq axis k ((Q + 1) * (Q + 1)) := Theta.varT q xq axis k (.strain 0) with hs01
  set v1 : Theta.E Q q xq axis k (Q * Q) := .neg (Theta.timesR d s01) with hv1
  set s11 := Theta.t1 d q xq axis k with hs11
  set v0 := Theta.timesR d s11 with hv0
  set s00 := Theta.strainR d q xq axis k 0 v0 s11 with hs00
  set s22 : Theta.E Q q xq axis k ((Q + 1) * (Q + 1)) := .sub (.neg s00) s11 with hs22
  set v2 : Theta.E Q q xq axis k (Q * Q) := .onZ d.DzInv
    (.sub (.sub (.onZ (colV d.cHi (Q + 1)) (Theta.asZ (Theta.topFace d q xq axis k s22)))
      (.onZ (colV d.cLo (Q + 1)) (Theta.asZ (Theta.zFace d q xq axis k 0 2)))) (Theta.resize Q (Q + 1) s22))
    with hv2
  have e01 : ∀ j l : Fin (Q + 1), s01.val w (finProdFinEquiv (j, l)) = τ.s 0 1 j l := fun j l => by
    rw [hs01, val_varT_ok τ w fr]
    · rfl
    · exact ⟨k0, Or.inl rfl, j.isLt, l.isLt, fun h => absurd h (by decide)⟩
  have e1 : ∀ j l : Fin Q, v1.val w (finProdFinEquiv (j, l)) = τ.v 1 j l := fun j l => by
    change -((Theta.timesR d s01).val w (finProdFinEquiv (j, l))) = _
    have p : ∑ m : Fin (Q + 1), (ent d.R j m : ℂ) * τ.s 0 1 m l = ik k * τ.v 0 j l - τ.v 1 j l :=
      rel.polar 0 j l j.isLt l.isLt
    rw [val_timesR]
    simp only [e01, Fin.val_castSucc]
    rw [p, ik0]
    ring
  have e11 : ∀ j l : Fin (Q + 1), s11.val w (finProdFinEquiv (j, l)) = τ.s 1 1 j l := fun j l =>
    val_t1 d τ w hk sz good rel bd fr j l
  have e0 : ∀ j l : Fin Q, v0.val w (finProdFinEquiv (j, l)) = τ.v 0 j l := fun j l => by
    have p : ∑ m : Fin (Q + 1), (ent d.R j m : ℂ) * τ.s 1 1 m l = ik k * τ.v 1 j l + τ.v 0 j l :=
      rel.polar 1 j l j.isLt l.isLt
    rw [hv0, val_timesR]
    simp only [e11, Fin.val_castSucc]
    rw [p, ik0]
    ring
  have e00 : ∀ j l : Fin (Q + 1), s00.val w (finProdFinEquiv (j, l)) = τ.s 0 0 j l := fun j l =>
    val_strainR d τ w rel bd fr hR 0 v0 s11 (fun _ => e0) (fun _ _ => e11) (fun _ h => absurd h (by decide)) j l
  have e22 : ∀ j l : Fin (Q + 1), s22.val w (finProdFinEquiv (j, l)) = τ.s 2 2 j l := fun j l => by
    change -(s00.val w (finProdFinEquiv (j, l))) - s11.val w (finProdFinEquiv (j, l)) = _
    rw [e00, e11]
    linear_combination -(rel.div j l)
  have e2 : ∀ j l : Fin Q, v2.val w (finProdFinEquiv (j, l)) = τ.v 2 j l := by
    intro j l
    set X : Theta.E Q q xq axis k (Q * (Q + 1)) :=
      .sub (.sub (.onZ (colV d.cHi (Q + 1)) (Theta.asZ (Theta.topFace d q xq axis k s22)))
        (.onZ (colV d.cLo (Q + 1)) (Theta.asZ (Theta.zFace d q xq axis k 0 2)))) (Theta.resize Q (Q + 1) s22)
      with hX
    have hj := j.isLt
    have eX : ∀ m : Fin (Q + 1), X.val w (finProdFinEquiv (j, m)) =
        ∑ l' : Fin Q, (ent d.Dz l' m : ℂ) * τ.v 2 j l' := by
      intro m
      have hm := m.isLt
      change (MExp.onZ (colV d.cHi (Q + 1)) (Theta.asZ (Theta.topFace d q xq axis k s22))).val w
          (finProdFinEquiv (j, m)) -
        (MExp.onZ (colV d.cLo (Q + 1)) (Theta.asZ (Theta.zFace d q xq axis k 0 2))).val w
          (finProdFinEquiv (j, m)) - (Theta.resize Q (Q + 1) s22).val w (finProdFinEquiv (j, m)) = _
      rw [val_colZ, val_colZ, val_topFace d τ w hk sz good rel bd fr s22 e22, val_zFace d τ w rel bd sz fr,
        if_neg (fun h => absurd h.2.2.1 (by decide)), val_resize, dif_pos ⟨by omega, hm⟩, e22]
      have dz := rel.dz 2 j m hj (by omega)
      simp only at dz ⊢
      rw [dz]
      ring
    change (MExp.onZ d.DzInv X).val w (finProdFinEquiv (j, l)) = _
    rw [val_onZ]
    have inv : ∀ m : Fin (Q + 1), ((d.DzInv l m : ℝ) : ℂ) =
        ∑ i : Fin Q, ((d.DzSq⁻¹ l i : ℝ) : ℂ) * (if m.val = i.val + 1 then (1 : ℂ) else 0) := by
      intro m
      unfold ThetaData.DzInv
      rw [Matrix.mul_apply]
      push_cast
      exact Finset.sum_congr rfl fun i _ => by
        rw [Matrix.of_apply]
        split_ifs <;> simp
    have pick : ∑ m : Fin (Q + 1), ((d.DzInv l m : ℝ) : ℂ) * X.val w (finProdFinEquiv (j, m)) =
        ∑ i : Fin Q, ((d.DzSq⁻¹ l i : ℝ) : ℂ) * X.val w (finProdFinEquiv (j, i.succ)) := by
      simp only [inv, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i.succ]
      · simp
      · intro c _ hc
        rw [if_neg (fun h => hc (Fin.ext (by simpa using h)))]
        simp
      · simp
    rw [pick]
    have solve := ThetaLinear.cornerSolve Q d.DzSq good.detDz (fun _ => 0) (fun l' => τ.v 2 j l')
      (fun i => X.val w (finProdFinEquiv (j, i.succ))) 0 (fun i => by
        rw [eX, mul_zero, add_zero]
        rfl) l
    simp only [mul_zero, sub_zero] at solve
    exact solve.symm
  have z0 : ∀ j l : Fin (Q + 1), (Theta.strainZ d q xq axis k 0 v0).val w (finProdFinEquiv (j, l)) =
      τ.s 0 2 j l := fun j l => val_strainZ d τ w rel bd fr sz 0 (Or.inr (by decide)) v0 e0 j l
  have z1 : ∀ j l : Fin (Q + 1), (Theta.strainZ d q xq axis k 1 v1).val w (finProdFinEquiv (j, l)) =
      τ.s 1 2 j l := fun j l => val_strainZ d τ w rel bd fr sz 1 (Or.inr (by decide)) v1 e1 j l
  have r1 : ∀ j l : Fin (Q + 1), (Theta.strainR d q xq axis k 1 v1 (.neg s01)).val w (finProdFinEquiv (j, l)) =
      τ.s 1 0 j l := fun j l =>
    val_strainR d τ w rel bd fr hR 1 v1 (MExp.neg s01) (fun _ => e1) (fun _ h => absurd h (by decide))
      (fun _ _ i l => congrArg Neg.neg (e01 i l)) j l
  have r2 : ∀ j l : Fin (Q + 1), (Theta.strainR d q xq axis k 2 v2 (.zero _)).val w (finProdFinEquiv (j, l)) =
      τ.s 2 0 j l := fun j l =>
    val_strainR d τ w rel bd fr hR 2 v2 _ (fun _ => e2) (fun _ h => absurd h (by decide))
      (fun _ h => absurd h (by decide)) j l
  have s21 : ∀ j l : Fin (Q + 1), (MExp.zero ((Q + 1) * (Q + 1)) : Theta.E Q q xq axis k _).val w
      (finProdFinEquiv (j, l)) = τ.s 2 1 j l := fun j l => by
    rw [rel.s21 hk]
    rfl
  have fin3 : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  refine ⟨fun a j l => ?_, fun a b j l => ?_⟩
  · rcases fin3 a with rfl | rfl | rfl
    · exact e0 j l
    · exact e1 j l
    · exact e2 j l
  · rcases fin3 a with rfl | rfl | rfl <;> rcases fin3 b with rfl | rfl | rfl
    · exact e00 j l
    · exact e01 j l
    · exact z0 j l
    · exact r1 j l
    · exact e11 j l
    · exact z1 j l
    · exact r2 j l
    · exact s21 j l
    · exact e22 j l

end Zero

end cells.cell_geometry
end
