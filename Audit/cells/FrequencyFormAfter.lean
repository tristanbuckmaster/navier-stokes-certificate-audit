import Audit.cells.FrequencyFormSum
import Audit.cells.FrequencyFormBlock

/-!
# `FrequencyForm`: `block` after `__init__`, the product of `inverse_factor`, one more example

* `FrequencyForm.block.after_init`: the whole chain of the page for `block`. For every `z` there is a `u` with
  `z* P z <= q_ω(z, u, y)` for every `y`, after the loop of `__init__`, the pieces of the coupled cell and `block`.
* A result without a report exists for the batched product that `blocks` hands to `inverse_factor`.
* The hypotheses on the data of `FrequencyForm.blocks.sum_after_init` can hold together.

No run of the loop, of `block` or of `blocks` is shown here.
-/

open NSOrbit NSOrbit.KitFloat Common Assume arith.backends arith.kernels.balls
open scoped Matrix ComplexOrder

namespace cells.elimination

/-! ### `block` after `__init__` -/

/-- **`__init__`, the pieces of a coupled cell, then `block`.** The assumptions on the data are those of
`__init__.contract`. `ω p` is the frequency of the mode `p`; `block` repeats it over the rows of the mode.
`n < 2^22` is a memory bound.

Conclusion: the `H p` are positive definite, and if the lower triangle of the result is finite, then for every `z`
there is a `u` such that `z* P z` is at most `q_ω(z, u, y)` for every `y`. So `z* P z <= sup_u inf_y q_ω`.

Examples of hypotheses: `FrequencyForm.__init__.exists_example` (the data) and `FrequencyForm.block.exists_backends`. -/
theorem FrequencyForm.block.after_init (M : ArithModel) (Lb : ArithLibsV5) (hO : OutsideFactsV5 M Lb)
    (clampNaN : Float64Val) (hL6 : clampNaN = .nan) (frexpExp : ℝ → ℤ)
    (hFrexp : ∀ v : ℝ, 0 < v → v < 2 ^ frexpExp v) (hL11 : ∀ v : ℝ, 0 < v → (2 : ℝ) ^ (frexpExp v - 1) ≤ v)
    (ar : arith.MatrixCallsLong.Backend) (fits : arith.MatrixCallsLong.BackendFits ar) (dispatch : Bool) (smw : ℕ)
    (keepLow : Bool) (B1 B2 : arith.MatrixCallsLong.Backend) (fits1 : arith.MatrixCallsLong.BackendFits B1)
    (fits2 : arith.MatrixCallsLong.BackendFits B2)
    (n nu nm : ℕ) (size : n + nu + 256 < 2 ^ 32) (small : n < 2 ^ 22)
    (m : Fin nm → FrequencyForm.Mode (n + nu) nu) (mo : Fin nu → Fin nm)
    (F : BallMat .complex (n + nu) (n + nu)) (F0 : Matrix (Fin (n + nu)) (Fin (n + nu)) ℂ)
    (H : ∀ p, Matrix (Fin (m p).b) (Fin (m p).b) ℂ) (G : ∀ p, Matrix (Fin (m p).b) (Fin (n + nu)) ℂ)
    (V1 : ∀ p, Matrix (Fin (m p).τ) (Fin (m p).b) ℂ) (V2 : ∀ p, Matrix (Fin (m p).τ) (Fin (m p).κ) ℂ)
    (order : ∀ p, (m p).b ≤ 2 ^ 20) (mono : ∀ p, StrictMono (m p).ii) (it : ∀ p, Function.Injective (m p).t)
    (ix : ∀ p, Function.Injective (m p).x) (hmo : ∀ p a, mo ((m p).t a) = p)
    (F0h : F0.IsHermitian) (eF : ∀ i j, j ≤ i → (F i j).Encloses (F0 i j))
    (Hh : ∀ p, (H p).IsHermitian) (eH : ∀ p i j, j ≤ i → ((m p).H i j).Encloses (H p i j))
    (eG : ∀ p, EnclosesMat (m p).G (G p)) (zero : ∀ p i j, j ∉ Set.range (m p).ii → G p i j = 0)
    (eY1 : ∀ p, EnclosesMat (m p).Y1 (V1 p)) (eY2 : ∀ p, EnclosesMat (m p).Y2 (V2 p))
    (s : FrequencyForm.State (n + nu) nu) (run : s ∈ FrequencyForm.__init__ M ar dispatch smw keepLow m F)
    (nofault : s.fault = false)
    (Pc : FrequencyForm.Coupled n nu) (hPc : Pc ∈ FrequencyForm.__init__.coupled M Lb clampNaN frexpExp s)
    (ω : Fin nm → ℚ) (P : PairMat .complex n n)
    (brun : (P, false) ∈ FrequencyForm.block M Lb clampNaN frexpExp B1 B2 Pc.Bx Pc.Ut Pc.Cxt Pc.D0 Pc.Cu Pc.CuH
      Pc.C2 (fun i => ω (mo i)))
    (Pfin : P.LowerFin) :
    (∀ p, (H p).PosDef) ∧
    ∀ z : Fin n → ℂ, ∃ u : Fin nu → ℂ, ∀ y : ∀ p, Fin (m p).b → ℂ,
      Cells.qf P.herm z
        ≤ Cells.qf F0 (Fin.append z u) + ∑ p, (Cells.qf (H p) (y p)
            + 2 * (star (y p) ⬝ᵥ (G p *ᵥ Fin.append z u)).re
            + 2 * (ω p : ℝ) * (star (fun a => Fin.append z u (Fin.natAdd n ((m p).t a))) ⬝ᵥ
                (V1 p *ᵥ y p + V2 p *ᵥ fun a => Fin.append z u ((m p).x a))).re) := by
  obtain ⟨pd, L, f, f1, ineq, eFz, eC1, eC2, C2sep, pieces⟩ := FrequencyForm.__init__.contract M Lb hO clampNaN hL6
    frexpExp hFrexp hL11 ar fits dispatch smw keepLow n nu nm size m mo F F0 H G V1 V2 order mono it ix hmo F0h eF Hh eH
    eG zero eY1 eY2 s run nofault
  obtain ⟨hBx, eUt, eD0, eCxt, eCu, eCuH, eC2'⟩ := pieces Pc hPc
  set Fm := Fz F0 G L f with hFm
  set Cm := C1x m G V1 V2 L f with hCm
  set Em := C2x m V1 L f with hEm
  have gram_herm : ∀ p, ((L p * G p)ᴴ * (L p * G p)).IsHermitian := fun p =>
    Matrix.isHermitian_conjTranspose_mul_self _
  have Fmh : Fm.IsHermitian := by
    rw [hFm]
    unfold Fz
    refine F0h.sub ?_
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.conjTranspose_smul, (gram_herm p).eq, Complex.star_def, Complex.conj_ofReal]
  have H0h : Em.IsHermitian := by
    rw [hEm]
    exact (FrequencyForm.__init__.C2_posSemidef m V1 L f fun p => le_trans zero_le_one (f1 p)).isHermitian
  have blockH : ∀ i j, Em i j ≠ 0 → ω (mo i) = ω (mo j) := fun i j h =>
    congrArg ω (by
      by_contra ne
      exact h (C2sep i j ne))
  have below := FrequencyForm.block.contract M Lb hO clampNaN hL6 frexpExp hFrexp hL11 B1 B2 fits1 fits2 n nu small
    Pc.Bx Pc.Ut Pc.Cxt Pc.D0 Pc.Cu Pc.CuH Pc.C2 (fun i => ω (mo i))
    (Fm.submatrix (Fin.castAdd nu) (Fin.castAdd nu)) (Fm.submatrix (Fin.natAdd n) (Fin.castAdd nu))
    (Cm.submatrix id (Fin.castAdd nu)) (Fm.submatrix (Fin.natAdd n) (Fin.natAdd n))
    (Cm.submatrix id (Fin.natAdd n)) Em (Fmh.submatrix _) H0h blockH hBx eUt eCxt eD0 eCu eCuH eC2' P brun Pfin
  refine ⟨pd, fun z => ?_⟩
  obtain ⟨u, hu⟩ := below z
  refine ⟨u, fun y => hu.trans ?_⟩
  have e := FrequencyForm.form_eq_blocks Fmh Cm Em (fun r => (ω (mo r) : ℝ)) z u
  refine le_trans (le_of_eq e.symm) ?_
  exact ineq (fun p => (ω p : ℝ)) (Fin.append z u) y

/-! ### `short_product_batch` has a result without a report -/

private lemma any_mat {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) :
    EnclosesMat (k := .complex) (fun _ _ => BallOf.unknown .complex) X :=
  fun _ _ => BallOf.unknown_encloses .complex fun h => by cases h

theorem batch_mul.exists_result (M : ArithModel) {nb n : ℕ} (A B : Fin nb → BallMat .complex n n)
    (size : n < 2 ^ 20) (count : nb < 65536) : ∃ P, (P, false) ∈ batch_mul M A B :=
  arith.MatrixCalls.batch_plain.exists_result M A B size count (by omega)

/-! ### The data of `blocks.sum_after_init` -/

/-- The hypotheses of `blocks.sum_after_init` on the data can hold together: two modes, one hold unknown, and for
each mode one unknown `ξ` and one row. `F0` is 1 on the two `ξ` and -1 on the two rows, so `D = 1` and the `ξξ`
block is 1. Nothing is said here about the runs. -/
theorem FrequencyForm.blocks.after_init_exists_example :
    ∃ (m : Fin 2 → FrequencyForm.Mode (3 + 2) 2) (mo : Fin 2 → Fin 2) (F : BallMat .complex (3 + 2) (3 + 2))
      (F0 : Matrix (Fin (3 + 2)) (Fin (3 + 2)) ℂ) (x : Fin 2 → Fin (1 + 1) → Fin 3) (Hold : Fin 3 → Prop),
      (∀ p, (m p).b ≤ 2 ^ 20) ∧ (∀ p, StrictMono (m p).ii) ∧ (∀ p, Function.Injective (m p).t) ∧
      (∀ p, Function.Injective (m p).x) ∧ (∀ p a, mo ((m p).t a) = p) ∧ F0.IsHermitian ∧
      (∀ i j, j ≤ i → (F i j).Encloses (F0 i j)) ∧
      (∀ p, (1 : Matrix (Fin (m p).b) (Fin (m p).b) ℂ).IsHermitian) ∧
      (∀ p i j, j ≤ i → ((m p).H i j).Encloses ((1 : Matrix (Fin (m p).b) (Fin (m p).b) ℂ) i j)) ∧
      (∀ p, EnclosesMat (m p).G 0) ∧
      (∀ p i j, j ∉ Set.range (m p).ii → (0 : Matrix (Fin (m p).b) (Fin (3 + 2)) ℂ) i j = 0) ∧
      (∀ p, EnclosesMat (m p).Y1 0) ∧ (∀ p, EnclosesMat (m p).Y2 0) ∧
      FrequencyForm.Shares (a := fun _ => 1 + 1) (τ := fun p => (m p).τ) x (fun p => (m p).t) Hold ∧
      (∀ p, StrictMono (x p)) ∧ (∀ p, StrictMono (m p).t) ∧
      (∀ p (i : Fin (1 + 1)), (1 + 1) - 1 ≤ i.val ↔ Hold (x p i)) ∧
      (∀ p a, ∃ i, ¬ Hold (x p i) ∧ (m p).x a = Fin.castAdd 2 (x p i)) ∧
      (∀ p q, p ≠ q → ∀ k l, FrequencyForm.Own (a := fun _ => 1 + 1) (τ := fun p => (m p).τ) x
          (fun p => (m p).t) Hold p k →
        FrequencyForm.Own (a := fun _ => 1 + 1) (τ := fun p => (m p).τ) x (fun p => (m p).t) Hold q l → F0 k l = 0) ∧
      (∀ p q, p ≠ q → ∀ i k, FrequencyForm.Own (a := fun _ => 1 + 1) (τ := fun p => (m p).τ) x
          (fun p => (m p).t) Hold q k → (0 : Matrix (Fin (m p).b) (Fin (3 + 2)) ℂ) i k = 0) := by
  let U : ∀ a b : ℕ, BallMat .complex a b := fun _ _ _ _ => BallOf.unknown .complex
  let m : Fin 2 → FrequencyForm.Mode (3 + 2) 2 := fun p =>
    ⟨1, 1, 1, 1, fun _ => 0, fun _ => p, fun _ => Fin.castAdd 2 (Fin.castSucc p), U _ _, U _ _, U _ _, U _ _⟩
  let d : Fin (3 + 2) → ℝ := fun k => if k.val < 2 then 1 else if k.val = 2 then 0 else -1
  let x : Fin 2 → Fin (1 + 1) → Fin 3 := ![![0, 2], ![1, 2]]
  have own_place : ∀ p k, FrequencyForm.Own (a := fun _ => 1 + 1) (τ := fun p => (m p).τ) x (fun p => (m p).t)
      (fun k => k = 2) p k → k.val = p.val ∨ k.val = 3 + p.val := by
    intro p k h
    rcases h with ⟨i, hi, e⟩ | ⟨b, e⟩
    · left
      rw [e, Fin.val_castAdd]
      revert hi
      fin_cases p <;> fin_cases i <;> simp [x]
    · right
      rw [e, Fin.val_natAdd]
  refine ⟨m, id, U _ _, Matrix.diagonal (fun k => (d k : ℂ)), x, fun k => k = 2, fun _ => by norm_num [m],
    fun _ a b h => ?_, fun _ => Function.injective_of_subsingleton (α := Fin 1) _,
    fun _ => Function.injective_of_subsingleton (α := Fin 1) _, fun _ _ => rfl, ?_,
    fun i j _ => any_mat _ i j, fun _ => Matrix.isHermitian_one, fun _ i j _ => any_mat _ i j,
    fun _ => any_mat _, fun _ _ _ _ => rfl, fun _ => any_mat _, fun _ => any_mat _, ⟨?_, ?_, ?_, ?_⟩,
    ?_, fun _ a b h => ?_, ?_, ?_, ?_, fun _ _ _ _ _ _ => rfl⟩
  · exact absurd h (by rw [Subsingleton.elim (α := Fin 1) a b]; exact lt_irrefl _)
  · unfold Matrix.IsHermitian
    rw [Matrix.diagonal_conjTranspose]
    exact congrArg _ (funext fun _ => Complex.conj_ofReal _)
  · intro p
    fin_cases p <;> intro i j <;> fin_cases i <;> fin_cases j <;> simp [x]
  · refine ⟨fun a b h => ?_, fun r => ?_⟩
    · obtain ⟨p, i⟩ := a
      obtain ⟨q, j⟩ := b
      have e : p = q := h
      subst e
      rw [Subsingleton.elim (α := Fin 1) i j]
    · exact ⟨⟨r, (0 : Fin 1)⟩, rfl⟩
  · intro p k hk
    subst hk
    fin_cases p <;> exact ⟨(1 : Fin 2), rfl⟩
  · intro k hk
    have h01 : k = 0 ∨ k = 1 := by
      fin_cases k
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd rfl hk
    rcases h01 with rfl | rfl
    · refine ⟨0, ⟨(0 : Fin 2), rfl⟩, fun p ⟨i, hi⟩ => ?_⟩
      fin_cases p
      · rfl
      · fin_cases i <;> simp [x] at hi
    · refine ⟨1, ⟨(0 : Fin 2), rfl⟩, fun p ⟨i, hi⟩ => ?_⟩
      fin_cases p
      · fin_cases i <;> simp [x] at hi
      · rfl
  · intro p
    fin_cases p <;> intro i j h <;> fin_cases i <;> fin_cases j <;> simp [x] at h ⊢
  · exact absurd h (by rw [Subsingleton.elim (α := Fin 1) a b]; exact lt_irrefl _)
  · intro p i
    fin_cases p <;> fin_cases i <;> simp [x]
  · intro p a
    refine ⟨(0 : Fin 2), ?_, ?_⟩
    · fin_cases p <;> simp [x]
    · fin_cases p <;> rfl
  · intro p q ne k l hk hl
    refine Matrix.diagonal_apply_ne _ fun e => ne (Fin.ext ?_)
    have a := own_place p k hk
    have b := own_place q l hl
    have := congrArg Fin.val e
    have := p.isLt
    have := q.isLt
    omega

end cells.elimination

#print axioms cells.elimination.FrequencyForm.block.after_init
#print axioms cells.elimination.batch_mul.exists_result
#print axioms cells.elimination.FrequencyForm.blocks.after_init_exists_example
