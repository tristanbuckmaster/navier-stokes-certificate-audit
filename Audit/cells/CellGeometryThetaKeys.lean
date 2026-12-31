import Audit.cells.CellGeometryThetaStatement
import Audit.cells.CellGeometryThetaLinear

/-!
# `CellGeometry._construct_theta`: the places of the numbers in the vector `(y, ξ, x)`

Page: `cell_geometry.md`, lines 204-268. `ThetaFree`, `ThetaBoundary`; which keys are free; what a selector gives.
-/

open NSOrbit NSOrbit.KitFloat Common arith.backends arith.kernels.balls
open scoped Matrix

noncomputable section
namespace cells.cell_geometry

/-! ### Which numbers are free -/

/-- The condition under which a key stands in `freeKeys`. -/
def KeyOk (Q q : ℕ) (axis k0 : Bool) : FreeKey → Prop
  | .vel a j l => k0 = false ∧ (a = 0 ∨ a = 2) ∧ j < Q ∧ l < Q
  | .strain a j l => k0 = true ∧ (a = 0 ∨ a = 1) ∧ j < Q + 1 ∧ l < Q + 1 ∧
      (a = 1 → ¬(l = 0 ∧ (if axis then 1 ≤ j ∧ j ≤ q else j ≤ q)))
  | .trace f a i => (f.val < 2 ∧ (axis = true → f = 1) ∧ i < (if axis = true ∧ a.val < 2 then Q + 1 else Q) ∧ q < i) ∨
      (2 ≤ f.val ∧ i < Q ∧ mTheta q axis + 1 ≤ i ∧ ¬(k0 = true ∧ a = 2 ∧ f = 3))
  | .sr a j l => ¬(axis = true ∧ a.val < 2) ∧ j < Q + 1 ∧ l < Q + 1 ∧ (l < Q → axis = true ∧ j = Q)
  | .sz a j l => ¬(k0 = true ∧ a = 2) ∧ j < Q + 1 ∧ l < Q + 1 ∧ Q ≤ j
  | .sth a j l => k0 = false ∧ a ≠ 1 ∧ j < Q + 1 ∧ l < Q + 1 ∧ (j < Q → Q ≤ l)

lemma mem_freeTable {nj nl : ℕ} {fixed : ℕ → ℕ → Bool} {key : ℕ → ℕ → FreeKey} {e : FreeKey} :
    e ∈ freeTable nj nl fixed key ↔ ∃ j < nj, ∃ l < nl, fixed j l = false ∧ key j l = e := by
  simp only [freeTable, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, Bool.not_eq_true',
    and_assoc]

/-- The keys of one component `a` after the first block. -/
private def partKeys (Q q : ℕ) (axis k0 : Bool) (a : Fin 3) : List FreeKey :=
  let whole : Bool := axis && decide (a.val < 2)
  ((if axis then [1] else [0, 1] : List (Fin 4)).flatMap fun f =>
      freeTable 1 (if whole then Q + 1 else Q) (fun _ l => decide (l ≤ q)) fun _ l => .trace f a l) ++
    (([2, 3] : List (Fin 4)).flatMap fun f =>
      freeTable Q 1 (fun j _ => decide (j < mTheta q axis + 1) || (k0 && a == 2 && f == 3)) fun j _ => .trace f a j) ++
    (if whole then [] else
      freeTable (Q + 1) (Q + 1) (fun j l => decide (l < Q) && !(axis && j == Q)) (.sr a)) ++
    (if k0 && a == 2 then [] else freeTable (Q + 1) (Q + 1) (fun j _ => decide (j < Q)) (.sz a)) ++
    (if !k0 && !(a == 1) then freeTable (Q + 1) (Q + 1) (fun j l => decide (j < Q) && decide (l < Q)) (.sth a)
      else [])

private def firstKeys (Q q : ℕ) (axis k0 : Bool) : List FreeKey :=
  if k0 then
    freeTable (Q + 1) (Q + 1) (fun j l => l == 0 && (if axis then decide (1 ≤ j ∧ j ≤ q) else decide (j ≤ q)))
        (.strain 1) ++
      freeTable (Q + 1) (Q + 1) (fun _ _ => false) (.strain 0)
  else freeTable Q Q (fun _ _ => false) (.vel 0) ++ freeTable Q Q (fun _ _ => false) (.vel 2)

private lemma freeKeys_split (Q q : ℕ) (axis k0 : Bool) (e : FreeKey) :
    e ∈ freeKeys Q q axis k0 ↔ e ∈ firstKeys Q q axis k0 ∨ ∃ a, e ∈ partKeys Q q axis k0 a := by
  change e ∈ firstKeys Q q axis k0 ++ (List.finRange 3).flatMap (partKeys Q q axis k0) ↔ _
  rw [List.mem_append, List.mem_flatMap]
  simp only [List.mem_finRange, true_and]

private lemma mem_firstKeys (Q q : ℕ) (axis k0 : Bool) (e : FreeKey) :
    e ∈ firstKeys Q q axis k0 ↔
      (k0 = false ∧ ∃ a : Fin 3, (a = 0 ∨ a = 2) ∧ ∃ j < Q, ∃ l < Q, FreeKey.vel a j l = e) ∨
      (k0 = true ∧ ∃ a : Fin 3, (a = 0 ∨ a = 1) ∧ ∃ j < Q + 1, ∃ l < Q + 1,
        (a = 1 → ¬(l = 0 ∧ (if axis then 1 ≤ j ∧ j ≤ q else j ≤ q))) ∧ FreeKey.strain a j l = e) := by
  unfold firstKeys
  cases k0
  · simp only [Bool.false_eq_true, if_false, List.mem_append, mem_freeTable, true_and, false_and, or_false]
    constructor
    · rintro (⟨j, hj, l, hl, h⟩ | ⟨j, hj, l, hl, h⟩)
      · exact ⟨0, Or.inl rfl, j, hj, l, hl, h⟩
      · exact ⟨2, Or.inr rfl, j, hj, l, hl, h⟩
    · rintro ⟨a, rfl | rfl, j, hj, l, hl, h⟩
      · exact Or.inl ⟨j, hj, l, hl, h⟩
      · exact Or.inr ⟨j, hj, l, hl, h⟩
  · simp only [if_true, List.mem_append, mem_freeTable, Bool.true_eq_false, false_and, false_or, true_and]
    have fixed : ∀ j l : ℕ, (l == 0 && (if axis then decide (1 ≤ j ∧ j ≤ q) else decide (j ≤ q))) = false ↔
        ¬(l = 0 ∧ (if axis then 1 ≤ j ∧ j ≤ q else j ≤ q)) := by
      intro j l
      rw [← Bool.not_eq_true]
      cases axis <;> simp
    constructor
    · rintro (⟨j, hj, l, hl, hf, h⟩ | ⟨j, hj, l, hl, h⟩)
      · exact ⟨1, Or.inr rfl, j, hj, l, hl, fun _ => (fixed j l).1 hf, h⟩
      · exact ⟨0, Or.inl rfl, j, hj, l, hl, fun h' => absurd h' (by decide), h⟩
    · rintro ⟨a, rfl | rfl, j, hj, l, hl, hf, h⟩
      · exact Or.inr ⟨j, hj, l, hl, h⟩
      · exact Or.inl ⟨j, hj, l, hl, (fixed j l).2 (hf rfl), h⟩

private lemma mem_partKeys (Q q : ℕ) (axis k0 : Bool) (a : Fin 3) (e : FreeKey) :
    e ∈ partKeys Q q axis k0 a ↔
      (∃ f : Fin 4, f.val < 2 ∧ (axis = true → f = 1) ∧
          ∃ i < (if axis = true ∧ a.val < 2 then Q + 1 else Q), q < i ∧ FreeKey.trace f a i = e) ∨
      (∃ f : Fin 4, 2 ≤ f.val ∧ ∃ i < Q, mTheta q axis + 1 ≤ i ∧ ¬(k0 = true ∧ a = 2 ∧ f = 3) ∧
          FreeKey.trace f a i = e) ∨
      (¬(axis = true ∧ a.val < 2) ∧ ∃ j < Q + 1, ∃ l < Q + 1, (l < Q → axis = true ∧ j = Q) ∧ FreeKey.sr a j l = e) ∨
      (¬(k0 = true ∧ a = 2) ∧ ∃ j < Q + 1, ∃ l < Q + 1, Q ≤ j ∧ FreeKey.sz a j l = e) ∨
      (k0 = false ∧ a ≠ 1 ∧ ∃ j < Q + 1, ∃ l < Q + 1, (j < Q → Q ≤ l) ∧ FreeKey.sth a j l = e) := by
  have whole : (axis && decide (a.val < 2)) = true ↔ axis = true ∧ a.val < 2 := by simp
  have fin4 : ∀ f : Fin 4, f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 := by decide
  unfold partKeys
  simp only [List.mem_append, or_assoc]
  refine or_congr ?_ (or_congr ?_ (or_congr ?_ (or_congr ?_ ?_)))
  · have hw : (if (axis && decide (a.val < 2)) = true then Q + 1 else Q) =
        if axis = true ∧ a.val < 2 then Q + 1 else Q := by simp only [whole]
    rw [List.mem_flatMap, hw]
    have hl : ∀ f : Fin 4, f ∈ (if axis then [1] else [0, 1] : List (Fin 4)) ↔
        f.val < 2 ∧ (axis = true → f = 1) := by
      intro f
      rcases fin4 f with rfl | rfl | rfl | rfl <;> cases axis <;> simp
    simp only [hl, mem_freeTable, and_assoc]
    refine exists_congr fun f => and_congr_right fun _ => and_congr_right fun _ => ?_
    constructor
    · rintro ⟨-, -, l, hl, hf, h⟩
      exact ⟨l, hl, by simpa using hf, h⟩
    · rintro ⟨l, hl, hf, h⟩
      exact ⟨0, Nat.one_pos, l, hl, by simpa using hf, h⟩
  · rw [List.mem_flatMap]
    have hl : ∀ f : Fin 4, f ∈ ([2, 3] : List (Fin 4)) ↔ 2 ≤ f.val := by
      intro f
      rcases fin4 f with rfl | rfl | rfl | rfl <;> simp
    have fixed : ∀ (j : ℕ) (f : Fin 4), (decide (j < mTheta q axis + 1) || (k0 && a == 2 && f == 3)) = false ↔
        mTheta q axis + 1 ≤ j ∧ ¬(k0 = true ∧ a = 2 ∧ f = 3) := by
      intro j f
      rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt, ← Bool.not_eq_true]
      simp [and_assoc]
    simp only [hl, mem_freeTable, fixed, and_assoc]
    refine exists_congr fun f => and_congr_right fun _ => exists_congr fun i => and_congr_right fun _ => ?_
    constructor
    · rintro ⟨-, -, h⟩
      exact h
    · intro h
      exact ⟨0, Nat.one_pos, h⟩
  · have fixed : ∀ j l : ℕ, (decide (l < Q) && !(axis && j == Q)) = false ↔ (l < Q → axis = true ∧ j = Q) := by
      intro j l
      cases axis <;> simp
    by_cases h : axis = true ∧ a.val < 2
    · rw [if_pos (whole.2 h)]
      simp only [List.not_mem_nil, false_iff]
      exact fun h' => h'.1 h
    · rw [if_neg (mt whole.1 h)]
      simp only [mem_freeTable, fixed, h, not_false_eq_true, true_and]
  · have hb : (k0 && a == 2) = true ↔ k0 = true ∧ a = 2 := by simp
    have fixed : ∀ j : ℕ, decide (j < Q) = false ↔ Q ≤ j := by simp
    by_cases h : k0 = true ∧ a = 2
    · rw [if_pos (hb.2 h)]
      simp only [List.not_mem_nil, false_iff]
      exact fun h' => h'.1 h
    · rw [if_neg (mt hb.1 h)]
      simp only [mem_freeTable, fixed, h, not_false_eq_true, true_and]
  · have hb : (!k0 && !(a == 1)) = true ↔ k0 = false ∧ a ≠ 1 := by simp
    have fixed : ∀ j l : ℕ, (decide (j < Q) && decide (l < Q)) = false ↔ (j < Q → Q ≤ l) := by
      intro j l
      simp
    by_cases h : k0 = false ∧ a ≠ 1
    · rw [if_pos (hb.2 h)]
      simp only [mem_freeTable, fixed, h.1, h.2, ne_eq, not_false_eq_true, true_and]
    · rw [if_neg (mt hb.1 h)]
      simp only [List.not_mem_nil, false_iff]
      exact fun h' => h ⟨h'.1, h'.2.1⟩

lemma mem_freeKeys (Q q : ℕ) (axis k0 : Bool) (e : FreeKey) :
    e ∈ freeKeys Q q axis k0 ↔ KeyOk Q q axis k0 e := by
  rw [freeKeys_split, mem_firstKeys]
  simp only [mem_partKeys]
  cases e with
  | vel a j l =>
    simp only [KeyOk, FreeKey.vel.injEq, reduceCtorEq, and_false, exists_false, or_false]
    constructor
    · rintro ⟨hk, a', ha, j', hj, l', hl, rfl, rfl, rfl⟩
      exact ⟨hk, ha, hj, hl⟩
    · rintro ⟨hk, ha, hj, hl⟩
      exact ⟨hk, a, ha, j, hj, l, hl, rfl, rfl, rfl⟩
  | strain a j l =>
    simp only [KeyOk, FreeKey.strain.injEq, reduceCtorEq, and_false, exists_false, false_or, or_false]
    constructor
    · rintro ⟨hk, a', ha, j', hj, l', hl, hf, rfl, rfl, rfl⟩
      exact ⟨hk, ha, hj, hl, hf⟩
    · rintro ⟨hk, ha, hj, hl, hf⟩
      exact ⟨hk, a, ha, j, hj, l, hl, hf, rfl, rfl, rfl⟩
  | trace f a i =>
    simp only [KeyOk, FreeKey.trace.injEq, reduceCtorEq, and_false, exists_false, false_or, or_false]
    rw [exists_or]
    refine or_congr ?_ ?_
    · constructor
      · rintro ⟨a', f', h2, hax, i', hi, hq, rfl, rfl, rfl⟩
        exact ⟨h2, hax, hi, hq⟩
      · rintro ⟨h2, hax, hi, hq⟩
        exact ⟨a, f, h2, hax, i, hi, hq, rfl, rfl, rfl⟩
    · constructor
      · rintro ⟨a', f', h2, i', hi, hm, hn, rfl, rfl, rfl⟩
        exact ⟨h2, hi, hm, hn⟩
      · rintro ⟨h2, hi, hm, hn⟩
        exact ⟨a, f, h2, i, hi, hm, hn, rfl, rfl, rfl⟩
  | sr a j l =>
    simp only [KeyOk, FreeKey.sr.injEq, reduceCtorEq, and_false, exists_false, false_or, or_false]
    constructor
    · rintro ⟨a', hw, j', hj, l', hl, hf, rfl, rfl, rfl⟩
      exact ⟨hw, hj, hl, hf⟩
    · rintro ⟨hw, hj, hl, hf⟩
      exact ⟨a, hw, j, hj, l, hl, hf, rfl, rfl, rfl⟩
  | sz a j l =>
    simp only [KeyOk, FreeKey.sz.injEq, reduceCtorEq, and_false, exists_false, false_or, or_false]
    constructor
    · rintro ⟨a', hw, j', hj, l', hl, hf, rfl, rfl, rfl⟩
      exact ⟨hw, hj, hl, hf⟩
    · rintro ⟨hw, hj, hl, hf⟩
      exact ⟨a, hw, j, hj, l, hl, hf, rfl, rfl, rfl⟩
  | sth a j l =>
    simp only [KeyOk, FreeKey.sth.injEq, reduceCtorEq, and_false, exists_false, false_or]
    constructor
    · rintro ⟨a', hk, ha, j', hj, l', hl, hf, rfl, rfl, rfl⟩
      exact ⟨hk, ha, hj, hl, hf⟩
    · rintro ⟨hk, ha, hj, hl, hf⟩
      exact ⟨a, hk, ha, j, hj, l, hl, hf, rfl, rfl, rfl⟩

/-! ### The columns -/

section Columns

variable {Q q xq : ℕ} {axis k0 : Bool}

lemma freeCol_index_lt {e : FreeKey} (he : e ∈ freeKeys Q q axis k0) :
    (if e.isXi q xq then nY Q q xq axis k0 + (xiKeys Q q xq axis k0).idxOf e
      else (yKeys Q q xq axis k0).idxOf e) < nY Q q xq axis k0 + nXi Q q xq axis k0 := by
  split_ifs with h
  · have : e ∈ xiKeys Q q xq axis k0 := List.mem_filter.2 ⟨he, h⟩
    have := List.idxOf_lt_length_iff.2 this
    unfold nXi
    omega
  · have : e ∈ yKeys Q q xq axis k0 := List.mem_filter.2 ⟨he, by simpa using h⟩
    have := List.idxOf_lt_length_iff.2 this
    unfold nY
    omega

/-- A column of a free number is one of the columns `y`, `ξ`. -/
lemma freeCol_lt {e : FreeKey} {c : Fin (nVars Q q xq axis k0)} (h : freeCol Q q xq axis k0 e = some c) :
    c.val < nY Q q xq axis k0 + nXi Q q xq axis k0 := by
  unfold freeCol at h
  split_ifs at h with he hx
  all_goals
    unfold colOf at h
    split_ifs at h with hc
    cases h
    have := freeCol_index_lt (xq := xq) he
    simp_all

lemma freeCol_none {e : FreeKey} (h : ¬KeyOk Q q axis k0 e) : freeCol Q q xq axis k0 e = none := by
  unfold freeCol
  rw [if_neg (by rwa [mem_freeKeys])]

lemma xCol_val {e : BdryKey} {c : Fin (nVars Q q xq axis k0)} (h : xCol Q q xq axis k0 e = some c) :
    c.val = nY Q q xq axis k0 + nXi Q q xq axis k0 + posX q e := by
  unfold xCol colOf at h
  split_ifs at h
  cases h
  rfl

/-- The selector of `x_var` reads the part `x` of the vector. -/
lemma xCol_elim (w : Fin (nVars Q q xq axis k0) → ℂ) (e : BdryKey) :
    (xCol Q q xq axis k0 e).elim 0 w =
      xAt q (fun i => w (Fin.natAdd (nY Q q xq axis k0 + nXi Q q xq axis k0) i)) e := by
  unfold xAt xCol colOf
  by_cases h : posX q e < 24 * q + 42
  · rw [dif_pos h, dif_pos (by unfold nVars; omega)]
    rfl
  · rw [dif_neg h, dif_neg (by unfold nVars; omega)]
    rfl

end Columns

/-! ### The places of `x` -/

/-- The numbering of the neutral lemma. -/
def slotOf : BdryKey → ThetaLinear.Slot
  | .vel f a i => .A f a i
  | .grad f c i => .B f c i
  | .pres f i => .C f i
  | .corner j i c => .D j i c

lemma pos_slotOf (q : ℕ) (e : BdryKey) : ThetaLinear.pos q (slotOf e) = posX q e := by
  cases e <;> rfl

lemma ok_slotOf {q : ℕ} {e : BdryKey} (h : e.Valid q) : (slotOf e).Ok q := by
  cases e <;> exact h

lemma slotOf_injective : Function.Injective slotOf := by
  intro a b h
  cases a <;> cases b <;> simp_all [slotOf]

/-- The places of the valid keys are different. -/
lemma posX_inj {q : ℕ} {e e' : BdryKey} (he : e.Valid q) (he' : e'.Valid q) (h : posX q e = posX q e') : e = e' :=
  slotOf_injective (ThetaLinear.place_inj q _ _ (ok_slotOf he) (ok_slotOf he') (by rw [pos_slotOf, pos_slotOf, h]))

lemma posX_lt {q : ℕ} {e : BdryKey} (he : e.Valid q) : posX q e < 24 * q + 42 := by
  rw [← pos_slotOf]
  exact ThetaLinear.place_lt q _ (ok_slotOf he)

theorem thetaBoundary : ThetaBoundary := by
  intro q val
  have : Nonempty BdryKey := ⟨.pres 0 0⟩
  obtain ⟨x, hx⟩ := ThetaLinear.place_fill q fun s => val (Function.invFun slotOf s)
  refine ⟨x, fun e he => ?_⟩
  obtain ⟨h, hv⟩ := hx (slotOf e) (ok_slotOf he)
  rw [Function.leftInverse_invFun slotOf_injective e] at hv
  unfold xAt colOf
  rw [dif_pos (posX_lt he)]
  simp only [pos_slotOf] at hv
  exact hv

theorem thetaFree : ThetaFree := by
  intro Q q xq axis k τ x
  obtain ⟨y, hy⟩ := ThetaLinear.splitNumbers FreeKey (freeKeys Q q axis (decide (k = 0)))
    (fun e => e.isXi q xq) τ.free
  refine ⟨y, fun e he => ?_⟩
  obtain ⟨h, hv⟩ := hy e he
  unfold freeCol
  rw [if_pos he]
  unfold colOf
  have h' : (if e.isXi q xq then nY Q q xq axis (decide (k = 0)) + (xiKeys Q q xq axis (decide (k = 0))).idxOf e
      else (yKeys Q q xq axis (decide (k = 0))).idxOf e) <
      nY Q q xq axis (decide (k = 0)) + nXi Q q xq axis (decide (k = 0)) := h
  rw [dif_pos (show _ < nVars Q q xq axis (decide (k = 0)) by unfold nVars; omega)]
  change Fin.append y x (Fin.castAdd (24 * q + 42) ⟨_, h'⟩) = τ.free e
  rw [Fin.append_left]
  exact hv

end cells.cell_geometry
end

#print axioms cells.cell_geometry.thetaFree
#print axioms cells.cell_geometry.thetaBoundary
#print axioms cells.cell_geometry.mem_freeKeys
