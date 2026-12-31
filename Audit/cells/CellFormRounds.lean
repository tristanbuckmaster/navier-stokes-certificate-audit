import Audit.cells.cell_form

/-!
# `cells/cell_form.py`: the rounds of `_own_and_cross_potentials` chained

Page: `cell_form.md`, section `_CellFormPart3._own_and_cross_potentials`.

`_own_and_cross_potentials.contract` (`cell_form.lean`) is one round of the loop, for one own mode `i`. It assumes that
`H i` holds exact zeros and it concludes that no other `H j` changes. So it can be used again for the next own mode.
Here this is done for a whole list of own modes without repeats (the program takes each own mode once, in rising
order). Which modes and harmonics stand in the lists of a round is still not modelled.
-/

open NSOrbit NSOrbit.KitFloat Common Cells arith.backends
open scoped Matrix

namespace cells.cell_form

variable [CellCalls]
variable {n J : ℕ} {d : Fin J → ℕ}

/-- The inputs of the round of the mode `i`: the arguments of `_own_and_cross_potentials` without the state and the
part. -/
structure Round (P : Places n J) (r1 r2 r3 : ℕ) (i : Fin J) where
  own : OwnBalls (d i) (d i + P.z i)
  Aom : ℚ
  As : ℚ
  Av : ℚ
  Q : ℕ
  num : XkNums
  Sm : BallMat .complex (9 * nS Q) (d i + P.z i)
  Vm : BallMat .complex (3 * nV Q) (d i + P.z i)
  g : ModeBalls r1 r2 r3 (d i + P.z i)
  nbrs : List (Σ c, Nbr n r1 r2 r3 c)
  owns : List (OwnNbr P d r1 r2 r3)
  ports : Option (PortBalls n (d i + P.z i) × BallMat .complex (d i + P.z i) (d i + P.z i))

/-- The exact matrices behind the inputs of a round. -/
structure RoundExact {P : Places n J} {r1 r2 r3 : ℕ} {i : Fin J} (R : Round (d := d) P r1 r2 r3 i) where
  E : OwnExact (d i) (d i + P.z i)
  Sx : Matrix (Fin (9 * nS R.Q)) (Fin (d i + P.z i)) ℂ
  Vx : Matrix (Fin (3 * nV R.Q)) (Fin (d i + P.z i)) ℂ
  G : ModeExact r1 r2 r3 (d i + P.z i)
  ex : ∀ N : Σ c, Nbr n r1 r2 r3 c, NbrExact r1 r2 r3 N.2.e N.1
  oex : ∀ c : OwnNbr P d r1 r2 r3, OwnNbrExact P d r1 r2 r3 c.j
  Wex : ∀ o : PortBalls n (d i + P.z i), Matrix (Fin (d i + P.z i)) (Fin o.c) ℂ
  Yp : Matrix (Fin (d i + P.z i)) (Fin (d i + P.z i)) ℂ

/-- The assumptions of `.contract` on the inputs of a round (all but the one on `H i`). -/
structure Round.Holds {P : Places n J} {r1 r2 r3 : ℕ} {i : Fin J} (R : Round (d := d) P r1 r2 r3 i)
    (X : RoundExact R) : Prop where
  own : R.own.Encloses X.E
  herm : X.E.Herm
  S : EnclosesMat R.Sm X.Sx
  V : EnclosesMat R.Vm X.Vx
  g : R.g.Encloses X.G
  nbrs : ∀ N ∈ R.nbrs, N.2.Encloses (X.ex N) ∧ Function.Injective N.2.cols
  owns : ∀ c ∈ R.owns, c.Encloses (X.oex c)
  ports : ∀ o, R.ports = some o → Function.Injective o.1.cols ∧ EnclosesMat o.1.w (X.Wex o.1) ∧
    EnclosesMat o.2 X.Yp ∧ X.Yp.IsHermitian

/-- The round of the mode `i` on the state `S`. -/
noncomputable def Round.run {P : Places n J} {r1 r2 r3 : ℕ} {i : Fin J} (M : ArithModel) (part : Part)
    (R : Round (d := d) P r1 r2 r3 i) (S : BallForm n J d) : Prog (BallForm n J d × Bool) :=
  _CellFormPart3._own_and_cross_potentials M P S i part R.own R.Aom R.As R.Av R.Q R.num R.Sm R.Vm R.g R.nbrs R.owns
    R.ports

/-- The term of `.contract` for this round. -/
noncomputable def Round.term {P : Places n J} {r1 r2 r3 : ℕ} {i : Fin J} (part : Part)
    (R : Round (d := d) P r1 r2 r3 i) (X : RoundExact R) : Form n J d :=
  ownAndCrossTerm P i part X.E R.Aom R.As R.Av (xkTerm P i R.Q R.num X.Sx X.Vx) X.G R.nbrs X.ex R.owns X.oex R.ports
    X.Wex X.Yp

/-- **The rounds of `_own_and_cross_potentials` over a list of own modes without repeats**, without a report: the balls
then enclose `E` plus the sum of the terms of the rounds, this sum is Hermitian, and `H j` is unchanged for every `j`
that is not in the list. Assumes: at the start `H i` holds exact zeros for every mode `i` of the list (they are "none",
line 1330), and the inputs of each round are as in `.contract`. -/
theorem _CellFormPart3._own_and_cross_potentials.rounds (M : ArithModel) (P : Places n J) (hP : P.Good) (part : Part)
    {r1 r2 r3 : ℕ} (R : ∀ i, Round (d := d) P r1 r2 r3 i) (X : ∀ i, RoundExact (R i)) (l : List (Fin J))
    (nodup : l.Nodup) (S : BallForm n J d)
    (zero : ∀ i ∈ l, S.H i = fun _ _ => BallOf.point (k := .complex) (float64Zero, float64Zero))
    (holds : ∀ i ∈ l, (R i).Holds (X i)) {out : BallForm n J d × Bool}
    (h : out ∈ loopM (fun T i => (R i).run M part T) l (S, false)) (fault : out.2 = false) :
    Adds S out.1 (l.map fun i => (R i).term part (X i)).sum ∧
    Herm (l.map fun i => (R i).term part (X i)).sum ∧
    ∀ j, j ∉ l → out.1.H j = S.H j := by
  have marks : ∀ (l : List (Fin J)) (s out : BallForm n J d × Bool),
      out ∈ loopM (fun T i => (R i).run M part T) l s → out.2 = false → s.2 = false := by
    intro l
    induction l with
    | nil =>
      intro s out h f
      have e : out = s := h
      rw [← e]; exact f
    | cons x l ih =>
      intro s out h f
      simp only [loopM, List.foldlM_cons, Prog.mem_bind, Prog.mem_pure] at h
      obtain ⟨t, ⟨r, -, rfl⟩, rest⟩ := h
      have a := ih _ out rest f
      simp only [Bool.or_eq_false_iff] at a
      exact a.1
  induction l generalizing S with
  | nil =>
    have e : out = (S, false) := h
    rw [e]
    exact ⟨by simpa using Adds.refl S, by simpa using Herm.zero, fun _ _ => rfl⟩
  | cons x l ih =>
    simp only [loopM, List.foldlM_cons, Prog.mem_bind, Prog.mem_pure] at h
    obtain ⟨t, ⟨r, hr, rfl⟩, rest⟩ := h
    have f0 : r.2 = false := by simpa using marks l _ out rest fault
    obtain ⟨notin, nodup'⟩ := List.nodup_cons.1 nodup
    have e := holds x (by simp)
    obtain ⟨a, herm, -, -, -, -, keep, -⟩ := _CellFormPart3._own_and_cross_potentials.contract M P hP S x part
      (R x).own (R x).Aom (R x).As (R x).Av (R x).Q (R x).num (R x).Sm (R x).Vm (R x).g (R x).nbrs (R x).owns
      (R x).ports (zero x (by simp)) e.own e.herm e.S e.V e.g (X x).ex e.nbrs (X x).oex e.owns (X x).Wex (X x).Yp
      e.ports hr f0
    have rest' : out ∈ loopM (fun T i => (R i).run M part T) l (r.1, false) := by
      have start := rest
      rw [f0] at start
      exact start
    have zero' : ∀ i ∈ l, r.1.H i = fun _ _ => BallOf.point (k := .complex) (float64Zero, float64Zero) := by
      intro i hi
      rw [keep i (fun c => notin (c ▸ hi))]
      exact zero i (List.mem_cons_of_mem _ hi)
    obtain ⟨a', herm', keep'⟩ := ih nodup' r.1 zero' (fun i hi => holds i (List.mem_cons_of_mem _ hi)) rest'
    refine ⟨?_, ?_, fun j hj => ?_⟩
    · rw [List.map_cons, List.sum_cons]; exact a.trans a'
    · rw [List.map_cons, List.sum_cons]; exact herm.add herm'
    · rw [List.mem_cons, not_or] at hj
      rw [keep' j hj.2, keep j hj.1]

/-- There is a result without a report. -/
theorem _CellFormPart3._own_and_cross_potentials.rounds_exists [CellCalls.Total] (M : ArithModel) (P : Places n J)
    (part : Part) {r1 r2 r3 : ℕ} (R : ∀ i, Round (d := d) P r1 r2 r3 i) (l : List (Fin J)) (S : BallForm n J d) :
    ∃ out, out ∈ loopM (fun T i => (R i).run M part T) l (S, false) ∧ out.2 = false :=
  loop_exists l (fun T i _ => _CellFormPart3._own_and_cross_potentials.exists_result M P T i part (R i).own (R i).Aom
    (R i).As (R i).Av (R i).Q (R i).num (R i).Sm (R i).Vm (R i).g (R i).nbrs (R i).owns (R i).ports) S

/-- The assumptions of `.rounds` can hold together: all own modes, part B, exact matrices 0 in balls of any size, the
state of zeros, no neighbour, no port. -/
example [CellCalls.Total] (M : ArithModel) (P : Places n J) (hP : P.Good) (Q : ℕ) (num : XkNums) :
    ∃ (R : ∀ i, Round (d := d) P 0 0 0 i) (out : BallForm n J d × Bool) (Δ : Form n J d),
      out ∈ loopM (fun T i => (R i).run M .B T) (List.finRange J) (zeroState n J d, false) ∧ out.2 = false ∧
      Adds (zeroState n J d) out.1 Δ ∧ Herm Δ := by
  let u : ∀ a b : ℕ, BallMat .complex a b := fun _ _ _ _ => .unknown .complex
  have hu : ∀ (a b : ℕ) (X : Matrix (Fin a) (Fin b) ℂ), EnclosesMat (u a b) X := fun _ _ _ _ _ =>
    BallOf.unknown_encloses .complex (fun h => by cases h)
  let R : ∀ i, Round (d := d) P 0 0 0 i := fun i =>
    ⟨⟨u _ _, u _ _, none, none, u _ _, u _ _, u _ _⟩, 0, 0, 0, Q, num, u _ _, u _ _,
      ⟨fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩, [], [], none⟩
  let X : ∀ i, RoundExact (R i) := fun i =>
    ⟨⟨0, 0, 0, 0, 0, 0, 0⟩, 0, 0, ⟨0, 0, 0⟩,
      fun N => ⟨0, 0, ⟨0, 0, 0⟩, 0⟩, fun c => ⟨0, 0, 0, 0⟩, fun _ => 0, 0⟩
  have holds : ∀ i, (R i).Holds (X i) := fun i =>
    { own := ⟨hu _ _ _, hu _ _ _, fun A e => (Option.some_ne_none A e.symm).elim, fun _ => rfl,
        fun A e => (Option.some_ne_none A e.symm).elim, fun _ => rfl, hu _ _ _, hu _ _ _, hu _ _ _⟩
      herm := ⟨Matrix.isHermitian_zero, Matrix.isHermitian_zero, Matrix.isHermitian_zero, Matrix.isHermitian_zero,
        Matrix.isHermitian_zero, Matrix.isHermitian_zero, Matrix.isHermitian_zero⟩
      S := hu _ _ _
      V := hu _ _ _
      g := ⟨fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩
      nbrs := fun N h => (List.not_mem_nil h).elim
      owns := fun c h => (List.not_mem_nil h).elim
      ports := fun o h => (Option.some_ne_none o h.symm).elim }
  obtain ⟨out, h, f⟩ := _CellFormPart3._own_and_cross_potentials.rounds_exists M P .B R (List.finRange J)
    (zeroState n J d)
  obtain ⟨a, herm, -⟩ := _CellFormPart3._own_and_cross_potentials.rounds M P hP .B R X (List.finRange J)
    (List.nodup_finRange J) (zeroState n J d) (fun _ _ => rfl) (fun i _ => holds i) h f
  exact ⟨R, out, _, h, f, a, herm⟩

end cells.cell_form

#print axioms cells.cell_form._CellFormPart3._own_and_cross_potentials.rounds
#print axioms cells.cell_form._CellFormPart3._own_and_cross_potentials.rounds_exists
