import Audit.cells.CellFormFrame

/-!
# `cells/cell_form.py`: the steps with `add_into`, and which steps write `H`

Page: `cell_form.md`, sections `_CellFormPart3._own_and_cross_potentials`, `_CellFormPart4._hold_columns` and
`_CellFormPart4.row_terms`. The frame is in `CellFormFrame.lean`.

`intoStep`, `symIntoStep` and `fyIntoStep` call `calls.add_into`, where the program calls `ar.add_into`: a block of `F`
(lines 646, 1096), a block of `F` and its adjoint (lines 615-616, 1089-1090, 1102-1103, 1160-1161, 1165-1166), columns
of one `F j` (line 1092). The other lemmas say that a step on `F` or on one `F j` leaves every `H j` as it was.
-/

open NSOrbit NSOrbit.KitFloat Common Cells arith.backends
open scoped Matrix

namespace cells.cell_form

variable [CellCalls]
variable {n J p q : ℕ} {d : Fin J → ℕ} {k : Kind}

/-! ## The steps with `add_into` -/

/-- Adds `X` to the block `(a, b)` of `F` by `add_into` (lines 646, 1096). -/
noncomputable def intoStep (S : BallForm n J d) (a : Fin p → Fin n) (b : Fin q → Fin n) (X : BallMat k p q) :
    Prog (BallForm n J d × Bool) := do
  let F ← calls.add_into S.F a b X
  pure ({ S with F := F.1 }, F.2)

theorem intoStep.exists_result [CellCalls.Total] (S : BallForm n J d) (a : Fin p → Fin n) (b : Fin q → Fin n)
    (X : BallMat k p q) : ∃ S', (S', false) ∈ intoStep S a b X := by
  obtain ⟨F, hF⟩ := calls.add_into.exists_result S.F a b X
  exact ⟨{ S with F := F }, (F, false), hF, rfl⟩

theorem intoStep_spec {S : BallForm n J d} {a : Fin p → Fin n} {b : Fin q → Fin n} {X : BallMat k p q}
    (ha : Function.Injective a) (hb : Function.Injective b) {out : BallForm n J d × Bool}
    (h : out ∈ intoStep S a b X) (fault : out.2 = false) :
    (∀ Y, EnclosesMat X Y → Adds S out.1 (fTerm a b 1 Y)) ∧
      out.1.Fy = S.Fy ∧ out.1.H = S.H ∧ out.1.touched = S.touched := by
  simp only [intoStep, Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨⟨F, g⟩, hF, rfl⟩ := h
  refine ⟨fun Y hX E hE => ?_, rfl, rfl, rfl⟩
  have e := (hF fault ha hb).2 E.F Y hE.1 hX
  exact ⟨e, fun j => by simpa [fTerm, Form.onlyF] using hE.2.1 j,
    fun j => by simpa [fTerm, Form.onlyF] using hE.2.2 j⟩

/-- Adds `X` to the block `(a, b)` of `F`, then `X*` to the block `(b, a)`, both by `add_into` (as at
lines 615-616). -/
noncomputable def symIntoStep (S : BallForm n J d) (a : Fin p → Fin n) (b : Fin q → Fin n) (X : BallMat k p q) :
    Prog (BallForm n J d × Bool) := do
  let F1 ← calls.add_into S.F a b X
  let F2 ← calls.add_into F1.1 b a (BallBackend.adjoint X)
  pure ({ S with F := F2.1 }, F1.2 || F2.2)

theorem symIntoStep.exists_result [CellCalls.Total] (S : BallForm n J d) (a : Fin p → Fin n) (b : Fin q → Fin n)
    (X : BallMat k p q) : ∃ S', (S', false) ∈ symIntoStep S a b X := by
  obtain ⟨F1, h1⟩ := calls.add_into.exists_result S.F a b X
  obtain ⟨F2, h2⟩ := calls.add_into.exists_result F1 b a (BallBackend.adjoint X)
  exact ⟨{ S with F := F2 }, (F1, false), h1, (F2, false), h2, rfl⟩

theorem symIntoStep_spec {S : BallForm n J d} {a : Fin p → Fin n} {b : Fin q → Fin n} {X : BallMat k p q}
    (ha : Function.Injective a) (hb : Function.Injective b) {out : BallForm n J d × Bool}
    (h : out ∈ symIntoStep S a b X) (fault : out.2 = false) :
    (∀ Y, EnclosesMat X Y → Adds S out.1 (symTerm a b 1 Y)) ∧
      out.1.Fy = S.Fy ∧ out.1.H = S.H ∧ out.1.touched = S.touched := by
  simp only [symIntoStep, Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨⟨F1, f1⟩, h1, ⟨F2, f2⟩, h2, rfl⟩ := h
  simp only [Bool.or_eq_false_iff] at fault
  refine ⟨fun Y hX E hE => ?_, rfl, rfl, rfl⟩
  have e1 := (h1 fault.1 ha hb).2 E.F Y hE.1 hX
  have e2 := (h2 fault.2 hb ha).2 _ Yᴴ e1 ((BallBackend.adjoint.contract X).1 Y hX)
  have key : (((1 : ℚ) : ℂ) • scatter a b Y)ᴴ = ((1 : ℚ) : ℂ) • scatter b a Yᴴ := by
    rw [Matrix.conjTranspose_smul, scatter_adjoint, star_ratCast]
  refine ⟨?_, fun j => ?_, fun j => ?_⟩
  · change EnclosesMat F2 (E.F + (((1 : ℚ) : ℂ) • scatter a b Y + (((1 : ℚ) : ℂ) • scatter a b Y)ᴴ))
    rw [key, ← add_assoc]; exact e2
  · change EnclosesMat (S.Fy j) (E.Fy j + 0); rw [add_zero]; exact hE.2.1 j
  · change EnclosesMat (S.H j) (E.H j + 0); rw [add_zero]; exact hE.2.2 j

/-- Adds `X` to the columns `a` of `F j` by `add_into` (line 1092). -/
noncomputable def fyIntoStep (S : BallForm n J d) (j : Fin J) (a : Fin q → Fin n) (X : BallMat k (d j) q) :
    Prog (BallForm n J d × Bool) := do
  let G ← calls.add_into (S.Fy j) id a X
  pure ({ S with Fy := Function.update S.Fy j G.1 }, G.2)

theorem fyIntoStep.exists_result [CellCalls.Total] (S : BallForm n J d) (j : Fin J) (a : Fin q → Fin n)
    (X : BallMat k (d j) q) : ∃ S', (S', false) ∈ fyIntoStep S j a X := by
  obtain ⟨G, hG⟩ := calls.add_into.exists_result (S.Fy j) id a X
  exact ⟨{ S with Fy := Function.update S.Fy j G }, (G, false), hG, rfl⟩

theorem fyIntoStep_spec {S : BallForm n J d} {j : Fin J} {a : Fin q → Fin n} {X : BallMat k (d j) q}
    (ha : Function.Injective a) {out : BallForm n J d × Bool} (h : out ∈ fyIntoStep S j a X) (fault : out.2 = false) :
    (∀ Y, EnclosesMat X Y → Adds S out.1 (fyTerm j a 1 Y)) ∧
      out.1.F = S.F ∧ out.1.H = S.H ∧ out.1.touched = S.touched ∧
      ∀ i c, (i = j → c ∉ Set.range a) → ∀ r, out.1.Fy i r c = S.Fy i r c := by
  simp only [fyIntoStep, Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨⟨G, g⟩, hG, rfl⟩ := h
  have acc := hG fault Function.injective_id ha
  refine ⟨fun Y hX E hE => ?_, rfl, rfl, rfl, fun i c hc r => ?_⟩
  · refine ⟨?_, fun i => ?_, fun i => ?_⟩
    · change EnclosesMat S.F (E.F + 0); rw [add_zero]; exact hE.1
    · change EnclosesMat (Function.update S.Fy j G i)
        (E.Fy i + Pi.single (M := fun i => Matrix (Fin (d i)) (Fin n) ℂ) j (((1 : ℚ) : ℂ) • scatter id a Y) i)
      rcases eq_or_ne i j with rfl | hij
      · rw [Function.update_self, Pi.single_eq_same]; exact acc.2 _ Y (hE.2.1 i) hX
      · rw [Function.update_of_ne hij, Pi.single_eq_of_ne hij, add_zero]; exact hE.2.1 i
    · change EnclosesMat (S.H i) (E.H i + 0); rw [add_zero]; exact hE.2.2 i
  · change Function.update S.Fy j G i r c = S.Fy i r c
    rcases eq_or_ne i j with rfl | hij
    · rw [Function.update_self]; exact acc.1 r c (Or.inr (hc rfl))
    · rw [Function.update_of_ne hij]

/-! ## Which steps write `H` -/

theorem intoStep_H {S : BallForm n J d} {a : Fin p → Fin n} {b : Fin q → Fin n} {X : BallMat k p q}
    {out : BallForm n J d × Bool} (h : out ∈ intoStep S a b X) : out.1.H = S.H := by
  simp only [intoStep, Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨F, -, rfl⟩ := h
  rfl

theorem symIntoStep_H {S : BallForm n J d} {a : Fin p → Fin n} {b : Fin q → Fin n} {X : BallMat k p q}
    {out : BallForm n J d × Bool} (h : out ∈ symIntoStep S a b X) : out.1.H = S.H := by
  simp only [symIntoStep, Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨F1, -, F2, -, rfl⟩ := h
  rfl

theorem fStep_H {S : BallForm n J d} {a : Fin p → Fin n} {b : Fin q → Fin n} {X : BallMat k p q} {f : ℚ}
    {out : BallForm n J d × Bool} (h : out ∈ fStep S a b X f) : out.1.H = S.H := by
  simp only [fStep, Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨F, -, rfl⟩ := h
  rfl

theorem symStep_H {S : BallForm n J d} {a : Fin p → Fin n} {b : Fin q → Fin n} {X : BallMat k p q} {f : ℚ}
    {out : BallForm n J d × Bool} (h : out ∈ symStep S a b X f) : out.1.H = S.H := by
  simp only [symStep, Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨F1, -, F2, -, rfl⟩ := h
  rfl

theorem fyStep_H {S : BallForm n J d} {j : Fin J} {a : Fin q → Fin n} {X : BallMat k (d j) q} {f : ℚ}
    {out : BallForm n J d × Bool} (h : out ∈ fyStep S j a X f) : out.1.H = S.H := by
  simp only [fyStep, Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨G, -, rfl⟩ := h
  rfl

end cells.cell_form

#print axioms cells.cell_form.intoStep_spec
#print axioms cells.cell_form.symIntoStep_spec
#print axioms cells.cell_form.intoStep.exists_result
#print axioms cells.cell_form.symIntoStep.exists_result
#print axioms cells.cell_form.fyIntoStep_spec
#print axioms cells.cell_form.fyIntoStep.exists_result
