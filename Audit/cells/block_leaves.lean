import Audit.Common.Cells
import Audit.cells.elimination

/-!
# `cells/block_leaves.py`, `CellLeaves.run`, lines 422-432

Only the step for an uncoupled leaf is modelled: one batch, from the matrix `X` of `FrequencyForm.blocks` and the map
`T` to the pairs of `batch_from_ball`. The map `T` is the one of line 416, when the hold columns have been treated.
The three called functions are parameters. What is used of each one is a hypothesis of the contract.
-/

open NSOrbit Common
open arith.kernels.balls (EnclosesLow enclosesLow_of_encloses)
open scoped Matrix

namespace cells.block_leaves

variable {nb a b : ℕ}

/-- A product of two batches of ball matrices, with the fault bit of `short_product_batch`. -/
abbrev BatchMul (nb m k n : ℕ) :=
  (Fin nb → BallMat .complex m k) → (Fin nb → BallMat .complex k n) → Prog ((Fin nb → BallMat .complex m n) × Bool)

/-- What is used of `short_product_batch` without adjoint: no fault, then the result encloses the product. The left
factor need only enclose in the weaker sense. -/
def PlainProduct {m k n : ℕ} (mul : BatchMul nb m k n) : Prop :=
  ∀ A B P, (P, false) ∈ mul A B → ∀ (X : Fin nb → Matrix (Fin m) (Fin k) ℂ) (Y : Fin nb → Matrix (Fin k) (Fin n) ℂ),
    (∀ z i j, EnclosesLow (A z i j) (X z i j)) → (∀ z, EnclosesMat (B z) (Y z)) → ∀ z, EnclosesMat (P z) (X z * Y z)

/-- What is used of `short_product_batch` with adjoint: the left factor is transposed and conjugated. -/
def AdjointProduct {m k n : ℕ}
    (mul : (Fin nb → BallMat .complex k m) → (Fin nb → BallMat .complex k n) →
      Prog ((Fin nb → BallMat .complex m n) × Bool)) : Prop :=
  ∀ A B P, (P, false) ∈ mul A B → ∀ (X : Fin nb → Matrix (Fin k) (Fin m) ℂ) (Y : Fin nb → Matrix (Fin k) (Fin n) ℂ),
    (∀ z, EnclosesMat (A z) (X z)) → (∀ z, EnclosesMat (B z) (Y z)) → ∀ z, EnclosesMat (P z) ((X z)ᴴ * Y z)

/-- The real map as a complex matrix. -/
noncomputable def cmap (T : Fin a → Fin b → ℝ) : Matrix (Fin a) (Fin b) ℂ := Matrix.of fun r c => (T r c : ℂ)

/-- Lines 422-432 of `CellLeaves.run`. `Tb` is the ball map of line 430 as a complex ball matrix, if the map has
balls. The second result says whether a product set the fault bit, which line 435 tests. -/
noncomputable def CellLeaves.run (hermitian_ball : BallMat .complex a a → BallMat .complex a a)
    (short_product_batch : BatchMul nb a a b)
    (short_product_batch_adjoint : (Fin nb → BallMat .complex a b) → (Fin nb → BallMat .complex a b) →
      Prog ((Fin nb → BallMat .complex b b) × Bool))
    (batch_from_ball : (Fin nb → BallMat .complex b b) → Prog (Fin nb → PairMat .complex b b))
    (X : Fin nb → BallMat .complex a a) (T : Fin a → Fin b → ℝ) (Tb : Option (BallMat .complex a b)) :
    Prog ((Fin nb → PairMat .complex b b) × Bool) :=
  match Tb with
  | none => do
      -- line 424
      Prog.require ((∀ c, ∑ r, T r c = 1) ∧ ∀ r c, T r c = 0 ∨ T r c = 1)
      -- line 423: `argmax` of each column
      let p ← Prog.any fun p : Fin b → Fin a => ∀ c, T (p c) c = 1
      -- line 426
      let out ← batch_from_ball fun z i j => hermitian_ball (X z) (p i) (p j)
      pure (out, false)
  | some B => do
      -- line 431
      let inner ← short_product_batch (fun z => hermitian_ball (X z)) (fun _ => B)
      let outer ← short_product_batch_adjoint (fun _ => B) inner.1
      let out ← batch_from_ball outer.1
      pure (out, inner.2 || outer.2)

/-- A selection has one 1 in each column, at the place `p c`. -/
lemma selection_entry {T : Fin a → Fin b → ℝ} (sum : ∀ c, ∑ r, T r c = 1) (bit : ∀ r c, T r c = 0 ∨ T r c = 1)
    (p : Fin b → Fin a) (hp : ∀ c, T (p c) c = 1) (r : Fin a) (c : Fin b) : T r c = if r = p c then 1 else 0 := by
  split
  next h => rw [h, hp c]
  next h =>
    rcases bit r c with z | o
    · exact z
    exfalso
    have nn : ∀ r', 0 ≤ T r' c := fun r' => by
      rcases bit r' c with e | e <;> rw [e]
      norm_num
    have two : ∑ r' ∈ ({r, p c} : Finset (Fin a)), T r' c ≤ ∑ r', T r' c :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun r' _ _ => nn r'
    rw [Finset.sum_pair h, o, hp c, sum c] at two
    norm_num at two

/-- With a selection, `T^H Y T` picks rows and columns of `Y`. -/
lemma selection_product {T : Fin a → Fin b → ℝ} (p : Fin b → Fin a)
    (entry : ∀ r c, T r c = if r = p c then 1 else 0) (Y : Matrix (Fin a) (Fin a) ℂ) (i j : Fin b) :
    ((cmap T)ᴴ * Y * cmap T) i j = Y (p i) (p j) := by
  have e : ∀ r c, cmap T r c = if r = p c then 1 else 0 := by
    intro r c
    simp only [cmap, Matrix.of_apply, entry r c]
    split <;> simp
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, e]
  simp [apply_ite (star : ℂ → ℂ), ite_mul, mul_ite, Finset.sum_ite_eq', Finset.mem_univ]

/-- The form of `R^H Y R` at `v` is the form of `Y` at `R v`. -/
lemma qf_congr (R : Matrix (Fin a) (Fin b) ℂ) (Y : Matrix (Fin a) (Fin a) ℂ) (v : Fin b → ℂ) :
    Cells.qf (Rᴴ * Y * R) v = Cells.qf Y (R *ᵥ v) := by
  unfold Cells.qf
  rw [Matrix.star_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (star v)]

/-- **`CellLeaves.run`, the step for an uncoupled leaf** (`block_leaves.md`). For each member `z` the lower triangle of
`X z` encloses that of a Hermitian `Y z`. If no product set the fault bit and the lower triangle of the pair is finite,
the form of the pair at `v` is at most the form of `Y z` at `T v`, with the exact real map `T`. Named hypotheses:
`hermitian_ball` (`elimination.md`), `short_product_batch` (`arith/balls.md`), `batch_from_ball` (`elimination.md`), and
that the ball map encloses `T` (`cells/skeleton_maps.py:95-164`; columns added at `cells/block_leaves.py:410-416`).
`X z` need only enclose in the weaker sense, as the second way of `blocks` leaves it: below the diagonal, and on the
diagonal with the imaginary words 0. All four calls are filled in by `contract_calls` (`block_leavesCalls.lean`). -/
theorem CellLeaves.run.contract (hermitian_ball : BallMat .complex a a → BallMat .complex a a)
    (short_product_batch : BatchMul nb a a b)
    (short_product_batch_adjoint : (Fin nb → BallMat .complex a b) → (Fin nb → BallMat .complex a b) →
      Prog ((Fin nb → BallMat .complex b b) × Bool))
    (batch_from_ball : (Fin nb → BallMat .complex b b) → Prog (Fin nb → PairMat .complex b b))
    (hermitian_ball_encloses : ∀ (B : BallMat .complex a a) (H : Matrix (Fin a) (Fin a) ℂ), H.IsHermitian →
      (∀ i j, j < i → EnclosesLow (B i j) (H i j)) → (∀ i, EnclosesLow (elimination.zeroImag (B i i)) (H i i)) →
      (∀ i j, EnclosesLow (hermitian_ball B i j) (H i j)) ∧
        ∀ i, EnclosesLow (elimination.zeroImag (hermitian_ball B i i)) (H i i))
    (plain : PlainProduct short_product_batch) (adjoint : AdjointProduct short_product_batch_adjoint)
    (from_ball : ∀ (B : Fin nb → BallMat .complex b b) (H : Fin nb → Matrix (Fin b) (Fin b) ℂ),
      (∀ z, (H z).IsHermitian) → (∀ z i j, j < i → EnclosesLow (B z i j) (H z i j)) →
      (∀ z i, EnclosesLow (elimination.zeroImag (B z i i)) (H z i i)) →
      ∀ out ∈ batch_from_ball B, ∀ z, (out z).LowerFin → ∀ v, Cells.qf (out z).herm v ≤ Cells.qf (H z) v)
    {X : Fin nb → BallMat .complex a a} {T : Fin a → Fin b → ℝ} {Tb : Option (BallMat .complex a b)}
    (map : ∀ B, Tb = some B → EnclosesMat B (cmap T))
    {Y : Fin nb → Matrix (Fin a) (Fin a) ℂ} (Y_hermitian : ∀ z, (Y z).IsHermitian)
    (X_below : ∀ z i j, j < i → EnclosesLow (X z i j) (Y z i j))
    (X_diag : ∀ z i, EnclosesLow (elimination.zeroImag (X z i i)) (Y z i i))
    {out : Fin nb → PairMat .complex b b}
    (h : (out, false) ∈ CellLeaves.run hermitian_ball short_product_batch short_product_batch_adjoint batch_from_ball
      X T Tb) :
    ∀ z, (out z).LowerFin → ∀ v : Fin b → ℂ, Cells.qf (out z).herm v ≤ Cells.qf (Y z) (cmap T *ᵥ v) := by
  have full := fun z => hermitian_ball_encloses _ _ (Y_hermitian z) (X_below z) (X_diag z)
  have herm : ∀ z, ((cmap T)ᴴ * Y z * cmap T).IsHermitian := fun z =>
    Matrix.isHermitian_conjTranspose_mul_mul _ (Y_hermitian z)
  intro z fin v
  rw [← qf_congr]
  cases Tb with
  | none =>
    simp only [CellLeaves.run, Prog.mem_bind, Prog.mem_require, Prog.mem_any, Prog.mem_pure] at h
    obtain ⟨-, sel, p, hp, o, ho, e⟩ := h
    obtain ⟨rfl, -⟩ := Prod.mk.inj e
    have entry := selection_entry sel.1 sel.2 p hp
    refine from_ball _ (fun z => (cmap T)ᴴ * Y z * cmap T) herm (fun z i j _ => ?_) (fun z i => ?_) _ ho z fin v
    · rw [selection_product p entry]
      exact (full z).1 (p i) (p j)
    · rw [selection_product p entry]
      exact (full z).2 (p i)
  | some B =>
    simp only [CellLeaves.run, Prog.mem_bind, Prog.mem_pure] at h
    obtain ⟨inner, hi, outer, houter, o, ho, e⟩ := h
    obtain ⟨rfl, flags⟩ := Prod.mk.inj e
    obtain ⟨f1, f2⟩ := Bool.or_eq_false_iff.1 flags.symm
    have hi' : (inner.1, false) ∈ short_product_batch (fun z => hermitian_ball (X z)) (fun _ => B) := by
      rw [← f1]; exact hi
    have ho' : (outer.1, false) ∈ short_product_batch_adjoint (fun _ => B) inner.1 := by
      rw [← f2]; exact houter
    have E1 := plain _ _ _ hi' Y (fun _ => cmap T) (fun z => (full z).1) (fun _ => map B rfl)
    have E2 := adjoint _ _ _ ho' (fun _ => cmap T) (fun z => Y z * cmap T) (fun _ => map B rfl) E1
    have E3 : ∀ z, EnclosesMat (outer.1 z) ((cmap T)ᴴ * Y z * cmap T) := fun z i j => by
      rw [Matrix.mul_assoc]
      exact E2 z i j
    exact from_ball _ (fun z => (cmap T)ᴴ * Y z * cmap T) herm (fun z i j _ => enclosesLow_of_encloses (E3 z i j))
      (fun z i => elimination.zeroImag_low_of_encloses (E3 z i i)
        (Complex.conj_eq_iff_im.1 ((herm z).apply i i))) _ ho z fin v

/-- The hypotheses of the contract can all hold at once: balls that know nothing around the matrix 0, products that know
nothing, pairs that claim nothing. -/
theorem CellLeaves.run.exists_example (T : Fin a → Fin b → ℝ) :
    ∃ (hermitian_ball : BallMat .complex a a → BallMat .complex a a) (spb : BatchMul nb a a b)
      (spa : (Fin nb → BallMat .complex a b) → (Fin nb → BallMat .complex a b) →
        Prog ((Fin nb → BallMat .complex b b) × Bool))
      (bfb : (Fin nb → BallMat .complex b b) → Prog (Fin nb → PairMat .complex b b))
      (X : Fin nb → BallMat .complex a a) (Tb : BallMat .complex a b) (Y : Fin nb → Matrix (Fin a) (Fin a) ℂ),
      (∀ (B : BallMat .complex a a) (H : Matrix (Fin a) (Fin a) ℂ), H.IsHermitian →
        (∀ i j, j < i → EnclosesLow (B i j) (H i j)) → (∀ i, EnclosesLow (elimination.zeroImag (B i i)) (H i i)) →
        (∀ i j, EnclosesLow (hermitian_ball B i j) (H i j)) ∧
          ∀ i, EnclosesLow (elimination.zeroImag (hermitian_ball B i i)) (H i i)) ∧
      PlainProduct spb ∧ AdjointProduct spa ∧
      (∀ (B : Fin nb → BallMat .complex b b) (H : Fin nb → Matrix (Fin b) (Fin b) ℂ),
        (∀ z, (H z).IsHermitian) → (∀ z i j, j < i → EnclosesLow (B z i j) (H z i j)) →
        (∀ z i, EnclosesLow (elimination.zeroImag (B z i i)) (H z i i)) →
        ∀ out ∈ bfb B, ∀ z, (out z).LowerFin → ∀ v, Cells.qf (out z).herm v ≤ Cells.qf (H z) v) ∧
      (∀ B, some Tb = some B → EnclosesMat B (cmap T)) ∧ (∀ z, (Y z).IsHermitian) ∧
      (∀ z i j, j < i → EnclosesLow (X z i j) (Y z i j)) ∧
      (∀ z i, EnclosesLow (elimination.zeroImag (X z i i)) (Y z i i)) ∧
      ∃ out, (out, false) ∈ CellLeaves.run hermitian_ball spb spa bfb X T (some Tb) := by
  have any : ∀ z : ℂ, (BallOf.unknown .complex).Encloses z := fun z => BallOf.unknown_encloses .complex (by simp)
  let zero : NumOf .complex := ((float64Zero, float64Zero) : ComplexF)
  let bad : NumOf .complex := ((Float64Val.nan, float64Zero) : ComplexF)
  have zi : ∀ z : ℂ, EnclosesLow (elimination.zeroImag (BallOf.unknown .complex)) z := fun _ =>
    ⟨(enclosesLow_of_encloses (any 0)).1, fun h => absurd h (BallOf.not_isFin_unknown .complex)⟩
  refine ⟨fun _ _ _ => BallOf.unknown .complex, fun _ _ => pure (fun _ _ _ => BallOf.unknown .complex, false),
    fun _ _ => pure (fun _ _ _ => BallOf.unknown .complex, false), fun _ => pure (fun _ _ _ => ⟨bad, zero⟩),
    fun _ _ _ => BallOf.unknown .complex, fun _ _ => BallOf.unknown .complex, fun _ => 0,
    fun _ _ _ _ _ => ⟨fun _ _ => enclosesLow_of_encloses (any _), fun _ => zi _⟩, ?_, ?_, ?_, fun B h i j => ?_,
    fun _ => Matrix.isHermitian_zero, fun _ _ _ _ => enclosesLow_of_encloses (any _), fun _ _ => zi _, ?_⟩
  · intro A B P hP X Y _ _ z i j
    rw [Prog.mem_pure, Prod.mk.injEq] at hP
    rw [hP.1]; exact any _
  · intro A B P hP X Y _ _ z i j
    rw [Prog.mem_pure, Prod.mk.injEq] at hP
    rw [hP.1]; exact any _
  · intro B H _ _ _ out hout z fin v
    rw [Prog.mem_pure] at hout
    cases b with
    | zero =>
      have e : v = 0 := funext fun i => i.elim0
      rw [e]; simp [Cells.qf]
    | succ n =>
      have := fin 0 0 le_rfl
      rw [hout] at this
      exact absurd this.1.1 (by simp [bad, Float64Val.IsFin])
  · rw [← Option.some.inj h]; exact any _
  · refine ⟨fun _ _ _ => ⟨bad, zero⟩, ?_⟩
    simp only [CellLeaves.run, Prog.mem_bind, Prog.mem_pure]
    exact ⟨_, rfl, _, rfl, _, rfl, rfl⟩

end cells.block_leaves
