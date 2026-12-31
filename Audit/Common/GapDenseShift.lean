import Audit.Common.SweepLinkAbs

/-!
# `add_to_diagonal` in `eliminate_front_dense`: a model of the wrapper, and `Shifts`

`arith/front.py:49-54` with the sign `-1`, written here by hand: the wrapper starts `fk_diag_add` on the `n - n0`
diagonal entries. `shift n0 n d` is what `eliminate_front_dense` does with it: at `n0 = 0` with one number
(`factor.py:1209`), else with the list of the losses (`factor.py:1297`).

The kernel does not touch the imaginary words, so the new diagonal entry has small low words only if the imaginary
words of the old one are 0; `Shifts` (`FactorAux.lean`) asks no more.

Proved:
* `shift_spec`: what the model does;
* `shift_shifts`: `Shifts` for the model, real and complex.

Assumed inside the model: the memory layout (`ShiftFits`): diagonal words and list at different addresses.
Not proved: that the model is the program.
-/

open NSOrbit NSOrbit.KitFloat Common
open elimination.factor
open arith.kernels.front_kernels
open arith.kernels.exact_arith
open arith.kernels.balls (Memory)
open Common.SweepLink (word isCx)

namespace Common.GapDense

/-- Where the two words of the diagonal entries and the list lie, and what is in the memory before the call. -/
structure ShiftLayout where
  hi : ℤ
  lo : ℤ
  ld : ℤ
  p : ℤ
  before : Memory

open Classical in
/-- Line 1209 gives one number (`delta`), line 1297 a list (`sur[k:]`). -/
noncomputable def shiftList (n0 n : ℕ) (d : ℕ → Float64Val) (l : ShiftLayout) : Option ℤ :=
  if n0 = 0 ∧ ∀ i < n, d i = d 0 then none else some l.p

/-- The memory holds the two words of the diagonal entries `[n0, n0 + m)` and the list; the addresses differ. -/
structure ShiftFits {k : Kind} (n0 m : ℕ) (d : ℕ → Float64Val) (V : ℕ × ℕ → PairOf k) (v : Option ℤ)
    (l : ShiftLayout) : Prop where
  his : ∀ i < m, l.before (l.hi + i * l.ld) = word (V (n0 + i, n0 + i)).hi 0
  los : ∀ i < m, l.before (l.lo + i * l.ld) = word (V (n0 + i, n0 + i)).lo 0
  list : ∀ p, v = some p → ∀ i < m, l.before (p + i) = d (n0 + i)
  distinct : ∀ i < m, ∀ j < m, (i : ℤ) * l.ld = j * l.ld → i = j
  arrays : ∀ i < m, ∀ j < m, l.hi + i * l.ld ≠ l.lo + j * l.ld
  apart : ∀ p, v = some p → ∀ i < m, ∀ j < m, p + i ≠ l.hi + j * l.ld ∧ p + i ≠ l.lo + j * l.ld

/-- The number with the real word `a` and the imaginary word of `x`. -/
def setRe : {k : Kind} → NumOf k → Float64Val → NumOf k
  | .real, _, a => (a : Float64Val)
  | .complex, x, a => ((a, (x : ComplexF).2) : ComplexF)

/-- The pair with the real words `h`, `l`. -/
def setReals {k : Kind} (v : PairOf k) (h l : Float64Val) : PairOf k := ⟨setRe v.hi h, setRe v.lo l⟩

/-- `add_to_diagonal(h[n0:, n0:], l[n0:, n0:], d, -1.0)`. -/
noncomputable def shift (M : ArithModel) {k : Kind} (n0 n : ℕ) (d : ℕ → Float64Val) (V : ℕ × ℕ → PairOf k) :
    Prog (ℕ × ℕ → PairOf k) := do
  let l ← Prog.any fun l : ShiftLayout => ShiftFits n0 (n - n0) d V (shiftList n0 n d l) l
  let after ← diag_add_kernel M l.hi l.lo l.ld (n - n0) (shiftList n0 n d l) (d n0) float64One.neg
    ((n - n0 + 127) / 128) l.before
  pure fun p => if p.1 = p.2 ∧ n0 ≤ p.1 ∧ p.1 < n then
    setReals (V p) (after (l.hi + ((p.1 - n0 : ℕ) : ℤ) * l.ld)) (after (l.lo + ((p.1 - n0 : ℕ) : ℤ) * l.ld)) else V p

lemma imZero_setReals {k : Kind} (v : PairOf k) (h l : Float64Val) : ImZero (setReals v h l) ↔ ImZero v := by
  cases k with
  | real => exact Iff.rfl
  | complex => exact Iff.rfl

/-- The new pair from the new real words `h`, `l` of a finite result: what `Shifts` asks, `Low` only if the imaginary
words are 0. -/
private lemma entry_spec {k : Kind} (v : PairOf k) (h l : Float64Val) (d : ℝ)
    (kern : l.IsFin → (word v.hi 0).IsFin ∧ (word v.lo 0).IsFin ∧ h.IsFin ∧
      h.val + l.val ≤ (word v.hi 0).val + (word v.lo 0).val - d ∧ |l.val| ≤ u * |h.val|)
    (fin : (setReals v h l).IsFin) :
    v.IsFin ∧ (∃ t : ℝ, d ≤ t ∧ (setReals v h l).val = v.val - t) ∧ (ImZero v → (setReals v h l).Low u) := by
  cases k with
  | real =>
    have lf : l.IsFin := fin.2
    obtain ⟨a, b, c, le, low⟩ := kern lf
    refine ⟨⟨a, b⟩, ⟨(word v.hi 0).val + (word v.lo 0).val - (h.val + l.val), by linarith, ?_⟩,
      fun _ _ => ⟨lf, low⟩⟩
    change ((h.val : ℝ) : ℂ) + ((l.val : ℝ) : ℂ) =
      (((Float64Val.val v.hi : ℝ) : ℂ) + ((Float64Val.val v.lo : ℝ) : ℂ)) -
        ((Float64Val.val v.hi + Float64Val.val v.lo - (h.val + l.val) : ℝ) : ℂ)
    push_cast; ring
  | complex =>
    have lf : l.IsFin := fin.2.1
    obtain ⟨a, b, c, le, low⟩ := kern lf
    have hi2 : ((v.hi : ComplexF).2).IsFin := fin.1.2
    have lo2 : ((v.lo : ComplexF).2).IsFin := fin.2.2
    refine ⟨⟨⟨a, hi2⟩, ⟨b, lo2⟩⟩, ⟨(word v.hi 0).val + (word v.lo 0).val - (h.val + l.val), by linarith, ?_⟩,
      fun iz => ?_⟩
    · change ComplexF.val (h, (v.hi : ComplexF).2) + ComplexF.val (l, (v.lo : ComplexF).2) =
        (ComplexF.val (v.hi : ComplexF) + ComplexF.val (v.lo : ComplexF)) -
          (((v.hi : ComplexF).1.val + (v.lo : ComplexF).1.val - (h.val + l.val) : ℝ) : ℂ)
      apply Complex.ext
      · simp [ComplexF.val]
        try ring
      · simp [ComplexF.val]
    · obtain ⟨z1, z2⟩ := iz
      refine ⟨fun _ => ⟨lf, low⟩, fun _ => ?_⟩
      change ((v.lo : ComplexF).2).IsFin ∧ |((v.lo : ComplexF).2).val| ≤ u * |((v.hi : ComplexF).2).val|
      rw [z1, z2]
      refine ⟨trivial, ?_⟩
      rw [val_float64Zero, abs_zero, mul_zero]

/-- **What the model of `add_to_diagonal` does.** -/
theorem shift_spec (M : ArithModel) {k : Kind} (n0 n : ℕ) (d : ℕ → Float64Val) (V W : ℕ × ℕ → PairOf k)
    (out : W ∈ shift M n0 n d V) :
    (∀ p, ¬ (p.1 = p.2 ∧ n0 ≤ p.1 ∧ p.1 < n) → W p = V p) ∧
    ∀ i, n0 ≤ i → i < n → (ImZero (W (i, i)) ↔ ImZero (V (i, i))) ∧
      ((W (i, i)).IsFin → (V (i, i)).IsFin ∧ (∃ t : ℝ, (d i).val ≤ t ∧ (W (i, i)).val = (V (i, i)).val - t) ∧
        (ImZero (V (i, i)) → (W (i, i)).Low u)) := by
  unfold shift at out
  obtain ⟨l, hl, after, ha, e⟩ := out
  have eW := Prog.mem_pure.1 e
  subst eW
  refine ⟨fun p h => if_neg h, fun i h0 hi => ?_⟩
  have cond : (i, i).1 = (i, i).2 ∧ n0 ≤ (i, i).1 ∧ (i, i).1 < n := ⟨rfl, h0, hi⟩
  dsimp only
  rw [if_pos ⟨rfl, h0, hi⟩]
  refine ⟨imZero_setReals _ _ _, fun fin => ?_⟩
  set q := i - n0 with hq
  have qm : q < n - n0 := by omega
  have iq : n0 + q = i := by omega
  have con := (diag_add_kernel.contract M l.hi l.lo l.ld (n - n0) (shiftList n0 n d l) (d n0) float64One.neg
    ((n - n0 + 127) / 128) l.before after (by omega) hl.distinct hl.arrays hl.apart (Or.inr rfl) ha).2 q qm
  have val : ((shiftList n0 n d l).elim (d n0) fun p => l.before (p + q)) = d i := by
    have list := hl.list
    unfold shiftList at list ⊢
    split
    · rename_i h
      change d n0 = d i
      rw [h.1, h.2 i hi]
    · rename_i h
      change l.before (l.p + q) = d i
      rw [if_neg h] at list
      rw [list l.p rfl q qm, iq]
  refine entry_spec (V (i, i)) _ _ _ (fun lf => ?_) fin
  obtain ⟨a, b, -, c, -, le, low, -⟩ := con.1 lf
  rw [val] at le
  have eh := hl.his q qm
  have el := hl.los q qm
  rw [iq] at eh el
  rw [eh] at a le
  rw [el] at b le
  have one : (float64One.neg).val = -1 := by simp [float64One, Float64Val.neg, Float64Val.val]
  rw [one] at le
  exact ⟨a, b, c, by linarith, low⟩

/-- **`Shifts`** (the hypothesis `hshift`) for the model, real and complex. -/
theorem shift_shifts (M : ArithModel) (k : Kind) : Shifts (shift M (k := k)) := by
  intro n0 n d V W out
  obtain ⟨keep, diag⟩ := shift_spec M n0 n d V W out
  exact ⟨keep, fun i h0 hi => ⟨((diag i h0 hi).1).2, (diag i h0 hi).2⟩⟩

/-- The hypotheses of `shift_spec` hold together and the call returns, for data that are not 0. -/
theorem shift_example (M : ArithModel) :
    ∃ W, W ∈ shift M (k := .real) 0 1 (fun _ => float64One) (fun _ => ⟨float64One, float64Zero⟩) := by
  set d : ℕ → Float64Val := fun _ => float64One with hd
  set l : ShiftLayout := ⟨0, 1, 0, 2, fun a => if a = 0 then float64One else float64Zero⟩ with hl
  have noList : shiftList 0 1 d l = none := by
    unfold shiftList
    exact if_pos ⟨rfl, fun _ _ => rfl⟩
  have fits : ShiftFits (k := .real) 0 (1 - 0) d (fun _ => ⟨float64One, float64Zero⟩) (shiftList 0 1 d l) l := by
    rw [noList]
    refine ⟨fun i _ => ?_, fun i _ => ?_, fun p h => (by cases h), fun i hi j hj _ => by omega, fun i _ j _ => ?_,
      fun p h => (by cases h)⟩
    · have a0 : l.hi + (i : ℤ) * l.ld = 0 := by simp [hl]
      rw [a0]
      rfl
    · have a1 : l.lo + (i : ℤ) * l.ld = 1 := by simp [hl]
      rw [a1]
      rfl
    · change (0 : ℤ) + (i : ℤ) * 0 ≠ 1 + (j : ℤ) * 0
      omega
  obtain ⟨after, ha⟩ := diag_add_kernel.exists_result M l.hi l.lo l.ld (1 - 0) (shiftList 0 1 d l) (d 0)
    float64One.neg ((1 - 0 + 127) / 128) l.before
  unfold shift
  exact ⟨_, l, fits, after, ha, rfl⟩

end Common.GapDense

#print axioms Common.GapDense.shift_spec
#print axioms Common.GapDense.shift_shifts
#print axioms Common.GapDense.shift_example
