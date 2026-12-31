import Audit.orbit.BandJoin
import Audit.adjoint.adjoint_defect

/-!
# `adjoint/adjoint_defect.py`: `amplitudes` on the slots of `evaluate_batch`

Page: `adjoint_defect.md`, `amplitudes`. `amplitudes.contract` assumes that the balls of `slot_values` enclose the slots
and that their radii have the floor `2^-1000`. Both are conclusions of `evaluate_batch` with `band_apply` and
`band_kernel` (`orbit/BandJoin.lean`). What remains assumed: the compiled kernel (`KernelContract`), and that a place
where no piece is written belongs to a value that is exactly 0 (`plan_slots`, no Lean). Which ball of the batch is
written into which place is the parameter `place`.
-/

open NSOrbit NSOrbit.KitFloat Common arith.balls orbit.defect_program

namespace adjoint.adjoint_defect

theorem amplitudes.batch_contract (M : ArithModel) {β S O ι : Type} {α : β → Type} {G F : β → ℕ} {Nt Nx C : ℕ}
    {nx dx : β → ℕ} {nt dt : ∀ b, α b → ℕ}
    (Ax : ∀ b, BandArgs (nx b) (dx b) Nx (F b * C) (G b)) (tx : ∀ b, Fin (nx b))
    (Tx : ∀ b, Fin (nx b) → Fin (dx b) → Fin Nx → ℝ) (ηx ex : β → ℝ)
    (At : ∀ b a, BandArgs (nt b a) (dt b a) Nt (Nx * C) (F b)) (tt : ∀ b a, Fin (nt b a))
    (Tt : ∀ b a, Fin (nt b a) → Fin (dt b a) → Fin Nt → ℝ) (ηt et : ∀ b, α b → ℝ)
    (fits_x : ∀ b, TableFits M (Ax b) (Tx b) (ηx b) (ex b))
    (fits_t : ∀ b a, TableFits M (At b a) (Tt b a) (ηt b a) (et b a))
    (kernel : ((Σ b, α b) → ComplexBall) → (S → RealBall) → Prog (O → ComplexBall))
    (f : O → ((Σ b, α b) → ℂ) → (S → ℝ) → ℂ) (compiled : KernelContract kernel f)
    (coef : ∀ b, Fin (G b) → Fin (F b) × Fin C → ComplexF) (finite : ∀ b l ic, (coef b l ic).IsFin)
    (sym : Fin Nt → Fin Nx → Fin C → S → RealBall) (sv : Fin Nt → Fin Nx → Fin C → S → ℝ)
    (symbols : ∀ ν j c s, Encloses (sym ν j c s) (sv ν j c s)) {out : Fin Nt → Fin Nx → Fin C → O → ComplexBall}
    (ran : out ∈ evaluate_batch (fun b => bandOf M (Ax b) (tx b) finProdFinEquiv)
      (fun b a => bandOf M (At b a) (tt b a) finProdFinEquiv) kernel coef sym)
    (place : ι → Option (Fin Nt × Fin Nx × Fin C × O)) {z : ι → ℂ}
    (written : ∀ i p, place i = some p → z i = f p.2.2.2 (exact_jet (fun b => bandMatrix (Ax b) (Tx b) (tx b)) (fun b a => bandMatrix (At b a) (Tt b a) (tt b a)) coef
      p.1 p.2.1 p.2.2.1) (sv p.1 p.2.1 p.2.2.1))
    (missing : ∀ i, place i = none → z i = 0) {mid : ι → ComplexF} {rad : ι → Float64Val}
    (result : (mid, rad) ∈ amplitudes M (fun i => (place i).map fun p => out p.1 p.2.1 p.2.2.1 p.2.2.2)) :
    (∀ i, NonNegOrInf (rad i)) ∧
    (∀ i, (mid i).IsFin → (rad i).IsFin → ‖z i - (mid i).val‖ ≤ (rad i).val) ∧
    (∀ i, place i = none → mid i = (float64Zero, float64Zero) ∧ rad i = float64Zero) ∧
    (∀ i p, place i = some p → (rad i).IsFin → (2 : ℝ) ^ (-1000 : ℤ) ≤ (rad i).val) := by
  have B := evaluate_batch.band_contract M Ax tx Tx ηx ex At tt Tt ηt et fits_x fits_t kernel f compiled coef finite sym sv symbols ran
  have all := amplitudes.contract M (vals := fun i => (place i).map fun p => out p.1 p.2.1 p.2.2.1 p.2.2.2) (z := z)
    (fun i b h => by
      obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [written i p hp]
      exact (B _ _ _ _).1)
    (fun i h => missing i (Option.map_eq_none_iff.1 h))
    (fun i b h => by
      obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.1 h
      exact (B _ _ _ _).2)
    result
  refine ⟨all.1, all.2.1, fun i h => all.2.2.1 i (by simp [h]), fun i p h => all.2.2.2.1 i _ (by simp [h]; rfl)⟩

end adjoint.adjoint_defect

#print axioms adjoint.adjoint_defect.amplitudes.batch_contract
