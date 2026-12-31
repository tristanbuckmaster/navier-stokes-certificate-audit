import Audit.arith.band_apply_run
import Audit.orbit.defect_program

/-!
# `orbit/defect_program.py`: `evaluate_batch` with `band_apply`

Pages: `defect_program.md`, `balls.md`. `evaluate_batch.contract` takes `band_apply` as a hypothesis (`BandContract`).
Here `band_apply` is `arith.balls.band_apply_run` (which launches `band_kernel`), and the hypothesis is a theorem. What
remains a hypothesis is the compiled kernel (`KernelContract`: `FusedKernel.run`, which has no Lean).
-/

open NSOrbit NSOrbit.KitFloat Common arith.balls

namespace orbit.defect_program

/-- What `BandTable.__init__` and the makers of a table give (page `balls.md`): the constants and the accuracy. `T` are
the exact entries (table, `k`, node). -/
structure TableFits {ntab d N K G : ℕ} (M : ArithModel) (A : BandArgs ntab d N K G) (T : Fin ntab → Fin d → Fin N → ℝ)
    (η₀ e : ℝ) : Prop where
  kappa_fin : A.kappa.IsFin
  kappa0 : 0 ≤ A.kappa.val
  eta0 : NonNegOrInf A.eta
  accuracy : A.eta.IsFin → (1 + 2 * u) * η₀ + e ≤ M.rn (A.eta.val * (1 + (2 : ℝ) ^ (-50 : ℤ)))
  η₀_nonneg : 0 ≤ η₀
  e_nonneg : 0 ≤ e
  table : ∀ t k i, (A.th t k i).IsFin ∧ (A.tl t k i).IsFin ∧ |(A.tl t k i).val| ≤ 2 * u * |(A.th t k i).val| ∧
    |(A.tl t k i).val| ≤ u * |(A.th t k i).val| + e ∧
    |T t k i - (A.th t k i).val - (A.tl t k i).val| ≤ A.kappa.val * |(A.th t k i).val| + η₀

/-- `band_apply` of one table as a function of the coefficients: the table number `t` of the result, the other index
numbered by `num`. The field `coeffs` of `A` is not used. -/
noncomputable def bandOf {ntab d N K G : ℕ} {κ : Type} (M : ArithModel) (A : BandArgs ntab d N K G) (t : Fin ntab)
    (num : κ ≃ Fin K) (X : Fin G → κ → ComplexBall) : Prog (Fin N → κ → ComplexBall) := do
  let out ← band_apply_run M { A with coeffs := fun p j => X p (num.symm j) }
  pure fun i k => out t i (num k)

/-- The band table as a full matrix: row `i` has the entries `T t k i` in the columns `first i + k`. -/
noncomputable def bandMatrix {ntab d N K G : ℕ} (A : BandArgs ntab d N K G) (T : Fin ntab → Fin d → Fin N → ℝ)
    (t : Fin ntab) : Fin N → Fin G → ℝ :=
  fun i q => ∑ k : Fin d, if A.first i + k.val = q.val then T t k i else 0

/-- **The hypothesis on `band_apply` holds** for `bandOf`. -/
theorem bandContract {ntab d N K G : ℕ} {κ : Type} (M : ArithModel) (A : BandArgs ntab d N K G)
    {T : Fin ntab → Fin d → Fin N → ℝ} {η₀ e : ℝ} (fits : TableFits M A T η₀ e) (t : Fin ntab) (num : κ ≃ Fin K) :
    BandContract (bandOf M A t num) (bandMatrix (G := G) A T t) := by
  refine ⟨fun X Y enc out ran i k => ?_⟩
  unfold bandOf at ran
  simp only [Prog.mem_bind, Prog.mem_pure] at ran
  obtain ⟨o, ho, rfl⟩ := ran
  have F : BandFits M { A with coeffs := fun p j => X p (num.symm j) } T η₀ e (fun p j => Y p (num.symm j)) :=
    ⟨fits.kappa_fin, fits.kappa0, fits.eta0, fits.accuracy, fits.η₀_nonneg, fits.e_nonneg, fits.table,
      fun p j => enc p _⟩
  obtain ⟨sizes, h1, h2, -⟩ := band_apply_run.contract M _ F ho t i (num k)
  refine ⟨?_, h2⟩
  have eq : (∑ q : Fin G, ((bandMatrix (G := G) A T t i q : ℝ) : ℂ) * Y q k) =
      ∑ n : Fin d, (T t n i : ℂ) * Y ⟨A.first i + n.val, sizes n⟩ (num.symm (num k)) := by
    rw [num.symm_apply_apply]
    unfold bandMatrix
    simp only [Complex.ofReal_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_eq_single (⟨A.first i + n.val, sizes n⟩ : Fin G)]
    · rw [if_pos rfl]
    · intro q _ hq
      rw [if_neg (fun h => hq (Fin.ext h.symm)), Complex.ofReal_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [eq]
  exact h1

/-- **`evaluate_batch` with `band_apply` and `band_kernel`** (conclusions 2 and 3 of the page). For each order `b` in x
a table `Ax b` with exact entries `Tx b`, for each row in t a table `At b a` with exact entries `Tt b a`; `tx`, `tt`
say which of the tables of the call is taken. The only contract assumed is that of the compiled kernel. -/
theorem evaluate_batch.band_contract (M : ArithModel) {β S O : Type} {α : β → Type} {G F : β → ℕ} {Nt Nx C : ℕ}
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
      (fun b a => bandOf M (At b a) (tt b a) finProdFinEquiv) kernel coef sym) :
    ∀ ν j c o,
      EnclosesC (out ν j c o) (f o (exact_jet (fun b => bandMatrix (Ax b) (Tx b) (tx b))
        (fun b a => bandMatrix (At b a) (Tt b a) (tt b a)) coef ν j c) (sv ν j c)) ∧ Floored (out ν j c o).rad :=
  evaluate_batch.contract β S O α G F Nt Nx C _ _ kernel coef sym _ _ f sv
    (fun b => bandContract M (Ax b) (fits_x b) (tx b) _) (fun b a => bandContract M (At b a) (fits_t b a) (tt b a) _)
    compiled finite symbols out ran

end orbit.defect_program

#print axioms orbit.defect_program.bandContract
#print axioms orbit.defect_program.evaluate_batch.band_contract
