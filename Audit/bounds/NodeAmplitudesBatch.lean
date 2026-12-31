import Audit.orbit.BandJoin
import Audit.bounds.cell_polynomials

/-!
# `bounds/cell_polynomials.py`: `node_amplitudes` on the balls of `band_apply` and the kernel

Page: `cell_polynomials.md`. `node_amplitudes.contract` assumes that the ball of the kernel encloses the exact amplitude
and has the floor `2^-1000`; `mode_on_box.contract` assumes the two facts that follow for `H` and `R`. The kernel ball
is what two calls of `band_apply` and the compiled kernel give, as in `evaluate_batch`, so these are conclusions of
`orbit/BandJoin.lean`. What remains assumed: the compiled kernel (`KernelContract`, `FusedKernel.run`), and that a ball
without a low word has two zeros there.
-/

open NSOrbit NSOrbit.KitFloat Common arith.balls orbit.defect_program

namespace bounds.cell_polynomials

theorem node_amplitudes.batch_contract (M : ArithModel) {β S O : Type} {α : β → Type} {G F : β → ℕ} {Nt Nx C : ℕ}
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
    (ν : Fin Nt) (j : Fin Nx) (c : Fin C) (o : O) {hasLow : Bool}
    (noLow : hasLow = false → (out ν j c o).lo = float64Zero ∧ (out ν j c o).ilo = float64Zero)
    {R : Float64Val} (returned : R ∈ node_amplitudes M hasLow (out ν j c o)) :
    NonNegOrInf R ∧ (R.IsFin → (2 : ℝ) ^ (-1000 : ℤ) ≤ R.val) ∧
    ((out ν j c o).hi.IsFin → (out ν j c o).ihi.IsFin → R.IsFin →
      ‖f o (exact_jet (fun b => bandMatrix (Ax b) (Tx b) (tx b)) (fun b a => bandMatrix (At b a) (Tt b a) (tt b a)) coef ν j c)
        (sv ν j c) - ⟨(out ν j c o).hi.val, (out ν j c o).ihi.val⟩‖ ≤ R.val) := by
  have B := evaluate_batch.band_contract M Ax tx Tx ηx ex At tt Tt ηt et fits_x fits_t kernel f compiled coef finite sym sv symbols ran ν j c o
  exact node_amplitudes.contract M B.1 B.2 noLow returned

/-- The hypotheses `ball` and `floor` of `mode_on_box.contract`, for the nodes `(r, s)` of one cell: `point` says which
ball of the batch belongs to a node, `H` are its high words and `R` what `node_amplitudes` returns for it. -/
theorem mode_on_box.ball_of_batch (M : ArithModel) {β S O : Type} {α : β → Type} {G F : β → ℕ} {Nt Nx C : ℕ}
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
    {N K : ℕ} (point : Fin N → Fin K → Fin Nt × Fin Nx × Fin C × O) {hasLow : Bool}
    (noLow : hasLow = false → ∀ ν j c o, (out ν j c o).lo = float64Zero ∧ (out ν j c o).ilo = float64Zero)
    {H : Fin N → Fin K → ComplexF} {R : Fin N → Fin K → Float64Val} {A : Fin N → Fin K → ℂ}
    (words : ∀ r s, H r s = ((out (point r s).1 (point r s).2.1 (point r s).2.2.1 (point r s).2.2.2).hi,
      (out (point r s).1 (point r s).2.1 (point r s).2.2.1 (point r s).2.2.2).ihi))
    (radii : ∀ r s, R r s ∈ node_amplitudes M hasLow
      (out (point r s).1 (point r s).2.1 (point r s).2.2.1 (point r s).2.2.2))
    (exact_ : ∀ r s, A r s = f (point r s).2.2.2 (exact_jet (fun b => bandMatrix (Ax b) (Tx b) (tx b)) (fun b a => bandMatrix (At b a) (Tt b a) (tt b a)) coef
      (point r s).1 (point r s).2.1 (point r s).2.2.1) (sv (point r s).1 (point r s).2.1 (point r s).2.2.1)) :
    (∀ r s, (H r s).IsFin → (R r s).IsFin → ‖A r s - (H r s).val‖ ≤ (R r s).val) ∧
    (∀ r s, NonNegOrInf (R r s) ∧ ((R r s).IsFin → (2 : ℝ) ^ (-1000 : ℤ) ≤ (R r s).val)) := by
  have all := fun r s => node_amplitudes.batch_contract M Ax tx Tx ηx ex At tt Tt ηt et fits_x fits_t kernel f compiled coef finite sym sv symbols ran (point r s).1 (point r s).2.1
    (point r s).2.2.1 (point r s).2.2.2 (fun h => noLow h _ _ _ _) (radii r s)
  refine ⟨fun r s hH hR => ?_, fun r s => ⟨(all r s).1, (all r s).2.1⟩⟩
  rw [words r s] at hH ⊢
  rw [exact_ r s]
  exact (all r s).2.2 hH.1 hH.2 hR

end bounds.cell_polynomials

#print axioms bounds.cell_polynomials.node_amplitudes.batch_contract
#print axioms bounds.cell_polynomials.mode_on_box.ball_of_batch
