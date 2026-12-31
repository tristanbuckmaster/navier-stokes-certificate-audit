import Audit.cells.FrequencyFormProofs
import Audit.cells.FrequencyFormInit

/-!
# `FrequencyForm`: the sum of the member forms, and `blocks` summed over the modes

* `__init__`, conclusion 4: `FrequencyForm.sum_of_member_forms`. The form `M(ω)` of the whole cell is exactly the sum
  of the member forms. `FrequencyForm.form_eq_blocks` says that `M(ω)` is the form on the left side of
  `__init__.contract`.
* `blocks`, the sum over the modes of conclusion 2: `FrequencyForm.blocks.sum_over_modes`, and after the loop of
  `__init__` with one batch of one member for each mode: `FrequencyForm.blocks.sum_after_init`.

The second sentence of conclusion 2 of the page reads `inf_ξ sup_u inf_y q_ω`. Here it is: for every `z` there is a
`u` such that the sum of the `T` of the modes is at most `q_ω(z, u, y)` for every `y`.
-/

open NSOrbit NSOrbit.KitFloat Common Assume arith.backends arith.kernels.balls
open scoped Matrix ComplexOrder

namespace cells.elimination

/-! ### The unknowns and the rows shared out among the modes -/

/-- Mode `p` has the unknowns `x p` of `z` and the rows `t p` of `u`. Every row belongs to one mode. Every hold unknown
(`Hold`) belongs to every mode, every other unknown to exactly one. -/
structure FrequencyForm.Shares {n nu nm : ℕ} {a τ : Fin nm → ℕ} (x : ∀ p, Fin (a p) → Fin n)
    (t : ∀ p, Fin (τ p) → Fin nu) (Hold : Fin n → Prop) : Prop where
  x_injective : ∀ p, Function.Injective (x p)
  rows : Function.Bijective (fun r : Σ p, Fin (τ p) => t r.1 r.2)
  hold : ∀ p k, Hold k → k ∈ Set.range (x p)
  one : ∀ k, ¬ Hold k → ∃! p, k ∈ Set.range (x p)

/-- A place of `(z, u)` that belongs to mode `p` alone: an unknown of the mode that is not a hold unknown, or a row. -/
def FrequencyForm.Own {n nu nm : ℕ} {a τ : Fin nm → ℕ} (x : ∀ p, Fin (a p) → Fin n)
    (t : ∀ p, Fin (τ p) → Fin nu) (Hold : Fin n → Prop) (p : Fin nm) (k : Fin (n + nu)) : Prop :=
  (∃ i, ¬ Hold (x p i) ∧ k = Fin.castAdd nu (x p i)) ∨ ∃ b, k = Fin.natAdd n (t p b)

/-- The arrays of an uncoupled cell have no entry between two modes. -/
structure FrequencyForm.Separated {n nu nm : ℕ} {a τ : Fin nm → ℕ} (x : ∀ p, Fin (a p) → Fin n)
    (t : ∀ p, Fin (τ p) → Fin nu) (Hold : Fin n → Prop) (Fz : Matrix (Fin (n + nu)) (Fin (n + nu)) ℂ)
    (C1 : Matrix (Fin nu) (Fin (n + nu)) ℂ) (C2 : Matrix (Fin nu) (Fin nu) ℂ) : Prop where
  F : ∀ p q, p ≠ q → ∀ k l, FrequencyForm.Own x t Hold p k → FrequencyForm.Own x t Hold q l → Fz k l = 0
  C1 : ∀ p q, p ≠ q → ∀ b k, FrequencyForm.Own x t Hold q k → C1 (t p b) k = 0
  C2 : ∀ p q, p ≠ q → ∀ b c, C2 (t p b) (t q c) = 0

/-! ### The matrices of the form and of the members -/

/-- `B(ω) = F_uz + ω C_z`, with the frequency of the mode of each row. -/
noncomputable def FrequencyForm.Bω {n nu : ℕ} (Fz : Matrix (Fin (n + nu)) (Fin (n + nu)) ℂ)
    (C1 : Matrix (Fin nu) (Fin (n + nu)) ℂ) (w : Fin nu → ℝ) : Matrix (Fin nu) (Fin n) ℂ :=
  Fz.submatrix (Fin.natAdd n) (Fin.castAdd nu)
    + Matrix.diagonal (fun r => (w r : ℂ)) * C1.submatrix id (Fin.castAdd nu)

/-- `D(ω) = ω C_2 ω - F_uu - ω C_u - C_u* ω`. -/
noncomputable def FrequencyForm.Dω {n nu : ℕ} (Fz : Matrix (Fin (n + nu)) (Fin (n + nu)) ℂ)
    (C1 : Matrix (Fin nu) (Fin (n + nu)) ℂ) (C2 : Matrix (Fin nu) (Fin nu) ℂ) (w : Fin nu → ℝ) :
    Matrix (Fin nu) (Fin nu) ℂ :=
  Matrix.diagonal (fun r => (w r : ℂ)) * C2 * Matrix.diagonal (fun r => (w r : ℂ))
    - Fz.submatrix (Fin.natAdd n) (Fin.natAdd n)
    - Matrix.diagonal (fun r => (w r : ℂ)) * C1.submatrix id (Fin.natAdd n)
    - (C1.submatrix id (Fin.natAdd n))ᴴ * Matrix.diagonal (fun r => (w r : ℂ))

/-- The block `A` of a member; the block of the hold unknowns stands only in the owner. -/
noncomputable def FrequencyForm.memberA {n nu a : ℕ} (Fz : Matrix (Fin (n + nu)) (Fin (n + nu)) ℂ)
    (x : Fin a → Fin n) (Hold : Fin n → Prop) (owner : Prop) [Decidable owner] [DecidablePred Hold] :
    Matrix (Fin a) (Fin a) ℂ :=
  Matrix.of fun i j => if ¬ owner ∧ Hold (x i) ∧ Hold (x j) then 0
    else Fz (Fin.castAdd nu (x i)) (Fin.castAdd nu (x j))

/-- `F_uz + ω C_z` of a member. -/
noncomputable def FrequencyForm.memberB {n nu a τ : ℕ} (Fz : Matrix (Fin (n + nu)) (Fin (n + nu)) ℂ)
    (C1 : Matrix (Fin nu) (Fin (n + nu)) ℂ) (x : Fin a → Fin n) (t : Fin τ → Fin nu) (w : ℝ) :
    Matrix (Fin τ) (Fin a) ℂ :=
  Fz.submatrix (Fin.natAdd n ∘ t) (Fin.castAdd nu ∘ x) + (w : ℂ) • C1.submatrix t (Fin.castAdd nu ∘ x)

/-- `ω² C_2 - F_uu - ω (C_u + C_u*)` of a member. -/
noncomputable def FrequencyForm.memberD {n nu τ : ℕ} (Fz : Matrix (Fin (n + nu)) (Fin (n + nu)) ℂ)
    (C1 : Matrix (Fin nu) (Fin (n + nu)) ℂ) (C2 : Matrix (Fin nu) (Fin nu) ℂ) (t : Fin τ → Fin nu) (w : ℝ) :
    Matrix (Fin τ) (Fin τ) ℂ :=
  (w : ℂ) ^ 2 • C2.submatrix t t - Fz.submatrix (Fin.natAdd n ∘ t) (Fin.natAdd n ∘ t)
    - (w : ℂ) • (C1.submatrix t (Fin.natAdd n ∘ t) + (C1.submatrix t (Fin.natAdd n ∘ t))ᴴ)

/-! ### Sums -/

private lemma sum_places {a n : ℕ} {x : Fin a → Fin n} (hx : Function.Injective x) (f : Fin n → ℂ)
    [DecidablePred (· ∈ Set.range x)] : ∑ i, f (x i) = ∑ k, if k ∈ Set.range x then f k else 0 := by
  rw [← Finset.sum_filter]
  have e : Finset.univ.filter (fun k => k ∈ Set.range x) = Finset.univ.image x := by
    ext k
    simp
  rw [e, Finset.sum_image (fun i _ j _ h => hx h)]

private lemma sum_rows {nu nm : ℕ} {τ : Fin nm → ℕ} {t : ∀ p, Fin (τ p) → Fin nu}
    (h : Function.Bijective (fun r : Σ p, Fin (τ p) => t r.1 r.2)) (f : Fin nu → ℂ) :
    ∑ r, f r = ∑ p, ∑ b, f (t p b) := by
  rw [← Fintype.sum_sigma' (f := fun p b => f (t p b))]
  exact (Fintype.sum_bijective _ h _ _ fun _ => rfl).symm

private lemma form_sum {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) (u : Fin m → ℂ) (z : Fin n → ℂ) :
    star u ⬝ᵥ (M *ᵥ z) = ∑ i, ∑ j, star (u i) * M i j * z j := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc]

section Sum

variable {n nu nm : ℕ} {a τ : Fin nm → ℕ} {x : ∀ p, Fin (a p) → Fin n} {t : ∀ p, Fin (τ p) → Fin nu}
  {Hold : Fin n → Prop} {Fz : Matrix (Fin (n + nu)) (Fin (n + nu)) ℂ} {C1 : Matrix (Fin nu) (Fin (n + nu)) ℂ}
  {C2 : Matrix (Fin nu) (Fin nu) ℂ}

private lemma sum_A [DecidablePred Hold] (sh : FrequencyForm.Shares x t Hold) (sep : FrequencyForm.Separated x t Hold Fz C1 C2)
    (o : Fin nm) (z : Fin n → ℂ) :
    star z ⬝ᵥ (Fz.submatrix (Fin.castAdd nu) (Fin.castAdd nu) *ᵥ z)
      = ∑ p, star (z ∘ x p) ⬝ᵥ (FrequencyForm.memberA Fz (x p) Hold (p = o) *ᵥ (z ∘ x p)) := by
  classical
  set A := Fz.submatrix (Fin.castAdd nu) (Fin.castAdd nu) with hA
  set g : Fin nm → Fin n → Fin n → ℂ := fun p k l =>
    star (z k) * (if ¬ p = o ∧ Hold k ∧ Hold l then 0 else A k l) * z l with hg
  have member : ∀ p, star (z ∘ x p) ⬝ᵥ (FrequencyForm.memberA Fz (x p) Hold (p = o) *ᵥ (z ∘ x p))
      = ∑ k, ∑ l, if k ∈ Set.range (x p) then (if l ∈ Set.range (x p) then g p k l else 0) else 0 := by
    intro p
    rw [form_sum]
    have inner : ∀ k, (∑ j, g p k (x p j)) = ∑ l, if l ∈ Set.range (x p) then g p k l else 0 :=
      fun k => sum_places (sh.x_injective p) (g p k)
    change (∑ i, ∑ j, g p (x p i) (x p j)) = _
    rw [sum_places (sh.x_injective p) (fun k => ∑ j, g p k (x p j))]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k ∈ Set.range (x p)
    · simp only [if_pos hk]
      exact inner k
    · simp only [if_neg hk, Finset.sum_const_zero]
  rw [form_sum, Finset.sum_congr rfl fun p _ => member p]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  symm
  have own : ∀ p k, ¬ Hold k → k ∈ Set.range (x p) → FrequencyForm.Own x t Hold p (Fin.castAdd nu k) := by
    intro p k hk ⟨i, hi⟩
    exact Or.inl ⟨i, hi ▸ hk, hi ▸ rfl⟩
  have single : ∀ q, k ∈ Set.range (x q) → l ∈ Set.range (x q) → g q k l = star (z k) * A k l * z l →
      (∀ p, p ≠ q → k ∉ Set.range (x p) ∨ l ∉ Set.range (x p) ∨ g p k l = 0) →
      (∑ p, if k ∈ Set.range (x p) then (if l ∈ Set.range (x p) then g p k l else 0) else 0)
        = star (z k) * A k l * z l := by
    intro q hk hl val rest
    rw [Finset.sum_eq_single q]
    · rw [if_pos hk, if_pos hl, val]
    · intro p _ hp
      rcases rest p hp with h | h | h
      · rw [if_neg h]
      · rw [if_neg h, ite_self]
      · rw [h, ite_self, ite_self]
    · exact fun h => absurd (Finset.mem_univ q) h
  by_cases hk : Hold k
  · by_cases hl : Hold l
    · refine single o (sh.hold o k hk) (sh.hold o l hl) ?_ fun p hp => Or.inr (Or.inr ?_)
      · simp [hg]
      · simp only [hg]
        rw [if_pos ⟨hp, hk, hl⟩, mul_zero, zero_mul]
    · obtain ⟨q, hq, uniq⟩ := sh.one l hl
      refine single q (sh.hold q k hk) hq ?_ fun p hp => Or.inr (Or.inl fun h => hp (uniq p h))
      simp only [hg, hl, and_false, if_false]
  · obtain ⟨q, hq, uniq⟩ := sh.one k hk
    by_cases hl : l ∈ Set.range (x q)
    · refine single q hq hl ?_ fun p hp => Or.inl fun h => hp (uniq p h)
      simp only [hg, hk, false_and, and_false, if_false]
    · have zero : A k l = 0 := by
        have hl' : ¬ Hold l := fun h => hl (sh.hold q l h)
        obtain ⟨q', hq', -⟩ := sh.one l hl'
        have ne : q ≠ q' := fun e => hl (e ▸ hq')
        exact sep.F q q' ne _ _ (own q k hk hq) (own q' l hl' hq')
      rw [zero, mul_zero, zero_mul]
      refine Finset.sum_eq_zero fun p _ => ?_
      by_cases hp : k ∈ Set.range (x p)
      · have : p = q := uniq p hp
        subst this
        rw [if_pos hp, if_neg hl]
      · rw [if_neg hp]

private lemma sum_B (sh : FrequencyForm.Shares x t Hold) (sep : FrequencyForm.Separated x t Hold Fz C1 C2)
    (ω : Fin nm → ℝ) (mo : Fin nu → Fin nm) (hmo : ∀ p b, mo (t p b) = p) (z : Fin n → ℂ) (u : Fin nu → ℂ) :
    star u ⬝ᵥ (FrequencyForm.Bω Fz C1 (fun r => ω (mo r)) *ᵥ z)
      = ∑ p, star (u ∘ t p) ⬝ᵥ (FrequencyForm.memberB Fz C1 (x p) (t p) (ω p) *ᵥ (z ∘ x p)) := by
  classical
  set B := FrequencyForm.Bω Fz C1 (fun r => ω (mo r)) with hB
  have Bval : ∀ r k, B r k = Fz (Fin.natAdd n r) (Fin.castAdd nu k)
      + (ω (mo r) : ℂ) * C1 r (Fin.castAdd nu k) := by
    intro r k
    rw [hB]
    unfold FrequencyForm.Bω
    rw [Matrix.add_apply, Matrix.diagonal_mul]
    rfl
  rw [show star u ⬝ᵥ (B *ᵥ z) = ∑ r, star (u r) * ∑ k, B r k * z k from rfl,
    sum_rows sh.rows (fun r => star (u r) * ∑ k, B r k * z k)]
  refine Finset.sum_congr rfl fun p _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  have e : ∀ i, FrequencyForm.memberB Fz C1 (x p) (t p) (ω p) b i = B (t p b) (x p i) := by
    intro i
    rw [Bval, hmo]
    rfl
  show star (u (t p b)) * ∑ k, B (t p b) k * z k
    = star (u (t p b)) * ∑ i, FrequencyForm.memberB Fz C1 (x p) (t p) (ω p) b i * z (x p i)
  congr 1
  simp only [e]
  rw [sum_places (sh.x_injective p) (fun k => B (t p b) k * z k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with hk
  · rfl
  · have hH : ¬ Hold k := fun h => hk (sh.hold p k h)
    obtain ⟨q, ⟨i, hi⟩, -⟩ := sh.one k hH
    have ne : p ≠ q := fun e => hk (e ▸ ⟨i, hi⟩)
    have own : FrequencyForm.Own x t Hold q (Fin.castAdd nu k) := Or.inl ⟨i, hi ▸ hH, hi ▸ rfl⟩
    have z1 : Fz (Fin.natAdd n (t p b)) (Fin.castAdd nu k) = 0 := sep.F p q ne _ _ (Or.inr ⟨b, rfl⟩) own
    rw [Bval, z1, sep.C1 p q ne b _ own, mul_zero, add_zero, zero_mul]

private lemma sum_D (sh : FrequencyForm.Shares x t Hold) (sep : FrequencyForm.Separated x t Hold Fz C1 C2)
    (ω : Fin nm → ℝ) (mo : Fin nu → Fin nm) (hmo : ∀ p b, mo (t p b) = p) (u : Fin nu → ℂ) :
    star u ⬝ᵥ (FrequencyForm.Dω Fz C1 C2 (fun r => ω (mo r)) *ᵥ u)
      = ∑ p, star (u ∘ t p) ⬝ᵥ (FrequencyForm.memberD Fz C1 C2 (t p) (ω p) *ᵥ (u ∘ t p)) := by
  set D := FrequencyForm.Dω Fz C1 C2 (fun r => ω (mo r)) with hD
  have Dval : ∀ r s, D r s = (ω (mo r) : ℂ) * C2 r s * (ω (mo s) : ℂ) - Fz (Fin.natAdd n r) (Fin.natAdd n s)
      - (ω (mo r) : ℂ) * C1 r (Fin.natAdd n s) - star (C1 s (Fin.natAdd n r)) * (ω (mo s) : ℂ) := by
    intro r s
    rw [hD]
    unfold FrequencyForm.Dω
    simp only [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rfl
  have cross : ∀ p q, p ≠ q → ∀ b c, D (t p b) (t q c) = 0 := by
    intro p q ne b c
    have rowp : FrequencyForm.Own x t Hold p (Fin.natAdd n (t p b)) := Or.inr ⟨b, rfl⟩
    have rowq : FrequencyForm.Own x t Hold q (Fin.natAdd n (t q c)) := Or.inr ⟨c, rfl⟩
    rw [Dval, sep.C2 p q ne, sep.F p q ne _ _ rowp rowq, sep.C1 p q ne b _ rowq,
      sep.C1 q p ne.symm c _ rowp]
    simp
  rw [show star u ⬝ᵥ (D *ᵥ u) = ∑ r, star (u r) * ∑ s, D r s * u s from rfl,
    sum_rows sh.rows (fun r => star (u r) * ∑ s, D r s * u s)]
  refine Finset.sum_congr rfl fun p _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  have e : ∀ c, FrequencyForm.memberD Fz C1 C2 (t p) (ω p) b c = D (t p b) (t p c) := by
    intro c
    rw [Dval, hmo, hmo]
    unfold FrequencyForm.memberD
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.conjTranspose_apply,
      Matrix.submatrix_apply, Function.comp_apply, smul_eq_mul]
    ring
  show star (u (t p b)) * ∑ s, D (t p b) s * u s
    = star (u (t p b)) * ∑ c, FrequencyForm.memberD Fz C1 C2 (t p) (ω p) b c * u (t p c)
  congr 1
  simp only [e]
  rw [sum_rows sh.rows (fun s => D (t p b) s * u s), Finset.sum_eq_single p]
  · intro q _ hq
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [cross p q hq.symm, zero_mul]
  · exact fun h => absurd (Finset.mem_univ p) h

/-- **`__init__`, conclusion 4.** `w* M(ω) w`, with the blocks `A`, `B(ω)`, `-D(ω)` of the whole cell, is exactly the
sum of the member forms. `ω p` is the frequency of mode `p`, `mo` the mode of a row, `o` the owner of the block of the
hold unknowns. -/
theorem FrequencyForm.sum_of_member_forms [DecidablePred Hold] (sh : FrequencyForm.Shares x t Hold)
    (sep : FrequencyForm.Separated x t Hold Fz C1 C2) (o : Fin nm) (ω : Fin nm → ℝ) (mo : Fin nu → Fin nm)
    (hmo : ∀ p b, mo (t p b) = p) (z : Fin n → ℂ) (u : Fin nu → ℂ) :
    Cells.qf (Fz.submatrix (Fin.castAdd nu) (Fin.castAdd nu)) z
        + 2 * (star u ⬝ᵥ (FrequencyForm.Bω Fz C1 (fun r => ω (mo r)) *ᵥ z)).re
        - Cells.qf (FrequencyForm.Dω Fz C1 C2 (fun r => ω (mo r))) u
      = ∑ p, (Cells.qf (FrequencyForm.memberA Fz (x p) Hold (p = o)) (z ∘ x p)
          + 2 * (star (u ∘ t p) ⬝ᵥ (FrequencyForm.memberB Fz C1 (x p) (t p) (ω p) *ᵥ (z ∘ x p))).re
          - Cells.qf (FrequencyForm.memberD Fz C1 C2 (t p) (ω p)) (u ∘ t p)) := by
  unfold Cells.qf
  rw [sum_A sh sep o z, sum_B sh sep ω mo hmo z u, sum_D sh sep ω mo hmo u, Complex.re_sum, Complex.re_sum,
    Complex.re_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]

end Sum

/-! ### The form of `__init__.contract` is `M(ω)` -/

private lemma star_cross {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) (u : Fin m → ℂ) (z : Fin n → ℂ) :
    star z ⬝ᵥ (Mᴴ *ᵥ u) = star (star u ⬝ᵥ (M *ᵥ z)) := by
  rw [Matrix.star_dotProduct, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec]

private lemma mulVec_append {m n nu : ℕ} (M : Matrix (Fin m) (Fin (n + nu)) ℂ) (z : Fin n → ℂ) (u : Fin nu → ℂ) :
    M *ᵥ Fin.append z u = M.submatrix id (Fin.castAdd nu) *ᵥ z + M.submatrix id (Fin.natAdd n) *ᵥ u := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, Fin.append_left, Fin.append_right, Pi.add_apply,
    Matrix.submatrix_apply, id_eq]

private lemma dot_append {n nu : ℕ} (z a : Fin n → ℂ) (u b : Fin nu → ℂ) :
    star (Fin.append z u) ⬝ᵥ Fin.append a b = star z ⬝ᵥ a + star u ⬝ᵥ b := by
  simp only [dotProduct, Fin.sum_univ_add, Pi.star_apply, Fin.append_left, Fin.append_right]

/-- With `w = (z, u)`, the left side of `__init__.contract` is `z* A z + 2 Re u* B(ω) z - u* D(ω) u`. -/
theorem FrequencyForm.form_eq_blocks {n nu : ℕ} {Fz : Matrix (Fin (n + nu)) (Fin (n + nu)) ℂ}
    (hF : Fz.IsHermitian) (C1 : Matrix (Fin nu) (Fin (n + nu)) ℂ) (C2 : Matrix (Fin nu) (Fin nu) ℂ)
    (ω : Fin nu → ℝ) (z : Fin n → ℂ) (u : Fin nu → ℂ) :
    Cells.qf Fz (Fin.append z u)
      + 2 * (star (fun i => Fin.append z u (Fin.natAdd n i)) ⬝ᵥ
          (Matrix.diagonal (fun i => (ω i : ℂ)) *ᵥ (C1 *ᵥ Fin.append z u))).re
      - Cells.qf C2 (fun i => (ω i : ℂ) * Fin.append z u (Fin.natAdd n i))
    = Cells.qf (Fz.submatrix (Fin.castAdd nu) (Fin.castAdd nu)) z
      + 2 * (star u ⬝ᵥ (FrequencyForm.Bω Fz C1 ω *ᵥ z)).re - Cells.qf (FrequencyForm.Dω Fz C1 C2 ω) u := by
  set Om : Matrix (Fin nu) (Fin nu) ℂ := Matrix.diagonal (fun i => (ω i : ℂ)) with hOm
  have OmH : Omᴴ = Om := by
    rw [hOm, Matrix.diagonal_conjTranspose]
    exact congrArg _ (funext fun i => Complex.conj_ofReal _)
  set A := Fz.submatrix (Fin.castAdd nu) (Fin.castAdd nu) with hA
  set U := Fz.submatrix (Fin.natAdd n) (Fin.castAdd nu) with hU
  set Fu := Fz.submatrix (Fin.natAdd n) (Fin.natAdd n) with hFu
  set Cz := C1.submatrix id (Fin.castAdd nu) with hCz
  set Cu := C1.submatrix id (Fin.natAdd n) with hCu
  have e1 : (fun i => Fin.append z u (Fin.natAdd n i)) = u := funext fun i => Fin.append_right _ _ _
  have e2 : (fun i => (ω i : ℂ) * Fin.append z u (Fin.natAdd n i)) = Om *ᵥ u := by
    funext i
    rw [Fin.append_right, hOm, Matrix.mulVec_diagonal]
  have UH : Fz.submatrix (Fin.castAdd nu) (Fin.natAdd n) = Uᴴ := by
    ext i j
    exact (hF.apply _ _).symm
  have Fw : Fz *ᵥ Fin.append z u = Fin.append (A *ᵥ z + Uᴴ *ᵥ u) (U *ᵥ z + Fu *ᵥ u) := by
    funext k
    rw [mulVec_append]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · rw [Fin.append_left, ← UH]
      rfl
    · rw [Fin.append_right]
      rfl
  have qF : Cells.qf Fz (Fin.append z u) = Cells.qf A z + 2 * (star u ⬝ᵥ (U *ᵥ z)).re + Cells.qf Fu u := by
    unfold Cells.qf
    rw [Fw, dot_append, dotProduct_add, dotProduct_add, star_cross]
    simp only [Complex.add_re, Complex.star_def, Complex.conj_re]
    ring
  have qC : Cells.qf C2 (Om *ᵥ u) = Cells.qf (Om * C2 * Om) u := by
    unfold Cells.qf
    rw [Matrix.star_mulVec, OmH, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc]
  have qD : Cells.qf (FrequencyForm.Dω Fz C1 C2 ω) u
      = Cells.qf (Om * C2 * Om) u - Cells.qf Fu u - 2 * (star u ⬝ᵥ ((Om * Cu) *ᵥ u)).re := by
    have e : Cuᴴ * Om = (Om * Cu)ᴴ := by rw [Matrix.conjTranspose_mul, OmH]
    have e' : FrequencyForm.Dω Fz C1 C2 ω = Om * C2 * Om - Fu - Om * Cu - Cuᴴ * Om := rfl
    unfold Cells.qf
    rw [e', Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.sub_mulVec, dotProduct_sub, dotProduct_sub,
      dotProduct_sub, e, star_cross]
    simp only [Complex.sub_re, Complex.star_def, Complex.conj_re]
    ring
  have qB : (star u ⬝ᵥ (FrequencyForm.Bω Fz C1 ω *ᵥ z)).re
      = (star u ⬝ᵥ (U *ᵥ z)).re + (star u ⬝ᵥ ((Om * Cz) *ᵥ z)).re := by
    have e' : FrequencyForm.Bω Fz C1 ω = U + Om * Cz := rfl
    rw [e', Matrix.add_mulVec, dotProduct_add, Complex.add_re]
  have qM : (star u ⬝ᵥ (Om *ᵥ (C1 *ᵥ Fin.append z u))).re
      = (star u ⬝ᵥ ((Om * Cz) *ᵥ z)).re + (star u ⬝ᵥ ((Om * Cu) *ᵥ u)).re := by
    rw [mulVec_append, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, dotProduct_add,
      Complex.add_re]
  rw [e1, e2, qF, qC, qD, qB, qM]
  ring

/-! ### `blocks`, summed over the modes -/

/-- **`blocks`, conclusion 2, the sum over the modes.** `T p` is the matrix of the mode `p`. If each mode has the
conclusions of `blocks` (`blocks.contract` gives them from the pieces), then for every `z` there is a `u` with
`Σ_p (x,κ)_p* T_p (x,κ)_p ≤ z* A z + 2 Re u* B(ω) z - u* D(ω) u`. The places `(x,κ)_p` are the last `r p` unknowns of
the mode; the first `kx p` are its `ξ`. -/
theorem FrequencyForm.blocks.sum_over_modes {n nu nm : ℕ} {kx r τ : Fin nm → ℕ}
    {x : ∀ p, Fin (kx p + r p) → Fin n} {t : ∀ p, Fin (τ p) → Fin nu} {Hold : Fin n → Prop} [DecidablePred Hold]
    {Fz : Matrix (Fin (n + nu)) (Fin (n + nu)) ℂ} {C1 : Matrix (Fin nu) (Fin (n + nu)) ℂ}
    {C2 : Matrix (Fin nu) (Fin nu) ℂ} (sh : FrequencyForm.Shares x t Hold)
    (sep : FrequencyForm.Separated x t Hold Fz C1 C2) (o : Fin nm) (ω : Fin nm → ℝ) (mo : Fin nu → Fin nm)
    (hmo : ∀ p b, mo (t p b) = p) (S : ∀ p, BallMat .complex (r p) (r p)) (first : Fin nm → Bool)
    (claims : ∀ p, FrequencyForm.blocks.Claim (kx := kx p) (r := r p) (nu := τ p)
      (FrequencyForm.memberA Fz (x p) Hold (p = o)) (FrequencyForm.memberB Fz C1 (x p) (t p) (ω p))
      (FrequencyForm.memberD Fz C1 C2 (t p) (ω p)) (S p) (first p)) :
    ∃ T : ∀ p, Matrix (Fin (r p)) (Fin (r p)) ℂ,
      (∀ p, (T p).IsHermitian ∧ ∀ i j, j ≤ i → EnclosesLow (S p i j) (T p i j)) ∧
      ∀ z : Fin n → ℂ, ∃ u : Fin nu → ℂ,
        ∑ p, Cells.qf (T p) (fun i => z (x p (Fin.natAdd (kx p) i)))
          ≤ Cells.qf (Fz.submatrix (Fin.castAdd nu) (Fin.castAdd nu)) z
            + 2 * (star u ⬝ᵥ (FrequencyForm.Bω Fz C1 (fun r => ω (mo r)) *ᵥ z)).re
            - Cells.qf (FrequencyForm.Dω Fz C1 C2 (fun r => ω (mo r))) u := by
  choose _ _ T hT hE _ _ low using claims
  refine ⟨T, fun p => ⟨hT p, hE p⟩, fun z => ?_⟩
  have one : ∀ p, ∃ u : Fin (τ p) → ℂ,
      Cells.qf (T p) (fun i => z (x p (Fin.natAdd (kx p) i)))
        ≤ Cells.qf (FrequencyForm.memberA Fz (x p) Hold (p = o)) (z ∘ x p)
          + 2 * (star u ⬝ᵥ (FrequencyForm.memberB Fz C1 (x p) (t p) (ω p) *ᵥ (z ∘ x p))).re
          - Cells.qf (FrequencyForm.memberD Fz C1 C2 (t p) (ω p)) u := by
    intro p
    have h := low p (fun i => z (x p (Fin.castAdd (r p) i))) (fun i => z (x p (Fin.natAdd (kx p) i)))
    have e : Fin.append (fun i => z (x p (Fin.castAdd (r p) i))) (fun i => z (x p (Fin.natAdd (kx p) i)))
        = z ∘ x p := Fin.append_castAdd_natAdd (f := z ∘ x p)
    rwa [e] at h
  choose U hU using one
  let σ := Equiv.ofBijective (fun r : Σ p, Fin (τ p) => t r.1 r.2) sh.rows
  refine ⟨fun r => U (σ.symm r).1 (σ.symm r).2, ?_⟩
  have restrict : ∀ p, (fun r => U (σ.symm r).1 (σ.symm r).2) ∘ t p = U p := by
    intro p
    funext b
    have e : σ.symm (t p b) = ⟨p, b⟩ := σ.symm_apply_apply ⟨p, b⟩
    show U (σ.symm (t p b)).1 (σ.symm (t p b)).2 = U p b
    rw [e]
  rw [FrequencyForm.sum_of_member_forms sh sep o ω mo hmo z]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [restrict p]
  exact hU p

/-- A `ξ` of one mode is no `(x, κ)` of any mode, so the left side of `sum_over_modes` does not depend on the `ξ`:
it is below the infimum over the `ξ`. -/
theorem FrequencyForm.blocks.xi_free {n nu nm : ℕ} {kx r τ : Fin nm → ℕ} {x : ∀ p, Fin (kx p + r p) → Fin n}
    {t : ∀ p, Fin (τ p) → Fin nu} {Hold : Fin n → Prop} (sh : FrequencyForm.Shares x t Hold)
    (xi : ∀ p i, ¬ Hold (x p (Fin.castAdd (r p) i))) (p q : Fin nm) (i : Fin (kx q)) (j : Fin (r p)) :
    x q (Fin.castAdd (r q) i) ≠ x p (Fin.natAdd (kx p) j) := by
  intro e
  obtain ⟨m, -, uniq⟩ := sh.one _ (xi q i)
  have hq := uniq q ⟨_, rfl⟩
  have hp := uniq p ⟨_, e.symm⟩
  have pq : p = q := hp.trans hq.symm
  subst pq
  have h := congrArg Fin.val (sh.x_injective p e)
  simp only [Fin.val_castAdd, Fin.val_natAdd] at h
  omega

/-! ### After the loop of `__init__` -/

/-- **`__init__`, the loop, then `blocks`, summed.** For an uncoupled cell: the mode `p` has the unknowns `x p`
(first `kx p` of them `ξ`; the last `n_cols` of them the hold unknowns) and the rows `(m p).t`. `F0` has no entry
between two modes (`assemble`, conclusion 5), and `G p` none in the columns that belong to another mode (test of line
402). The columns `(m p).x` of `V''` are unknowns of the mode `p`. Each mode goes through `blocks` in a batch of one
member (a larger batch gives the same conclusions member by member, `blocks.contract`).

Conclusion: the `H p` are positive definite, and for the `T` of the modes: for every `z` there is a `u` such that the
sum is at most `q_ω(z, u, y)` for every `y`. -/
theorem FrequencyForm.blocks.sum_after_init (M : ArithModel) (Lb : ArithLibsV5) (hO : OutsideFactsV5 M Lb)
    (clampNaN : Float64Val) (hL6 : clampNaN = .nan) (frexpExp : ℝ → ℤ)
    (hFrexp : ∀ v : ℝ, 0 < v → v < 2 ^ frexpExp v) (hL11 : ∀ v : ℝ, 0 < v → (2 : ℝ) ^ (frexpExp v - 1) ≤ v)
    (ar : arith.MatrixCallsLong.Backend) (fits : arith.MatrixCallsLong.BackendFits ar) (dispatch : Bool) (smw : ℕ)
    (keepLow : Bool) (n nu nm : ℕ) (size : n + nu + 256 < 2 ^ 32)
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
    -- the uncoupled cell
    (kx r : Fin nm → ℕ) (x : ∀ p, Fin (kx p + r p) → Fin n) (n_cols : ℕ) (Hold : Fin n → Prop) [DecidablePred Hold]
    (sh : FrequencyForm.Shares x (fun p => (m p).t) Hold)
    (xmono : ∀ p, StrictMono (x p)) (tmono : ∀ p, StrictMono (m p).t)
    (hpos : ∀ p i, (kx p + r p) - n_cols ≤ i.val ↔ Hold (x p i))
    (own : ∀ p a, ∃ i, ¬ Hold (x p i) ∧ (m p).x a = Fin.castAdd nu (x p i))
    (F0sep : ∀ p q, p ≠ q → ∀ k l, FrequencyForm.Own x (fun p => (m p).t) Hold p k →
      FrequencyForm.Own x (fun p => (m p).t) Hold q l → F0 k l = 0)
    (Gsep : ∀ p q, p ≠ q → ∀ i k, FrequencyForm.Own x (fun p => (m p).t) Hold q k → G p i k = 0)
    (o : Fin nm) (sizes : ∀ p, kx p + r p + 256 < 2 ^ 32 ∧ kx p ≤ 2 ^ 20 ∧ (m p).τ ≤ 2 ^ 20)
    -- the runs of `blocks`
    (ω : Fin nm → ℚ) (S : ∀ p, Fin 1 → BallMat .complex (r p) (r p)) (first : Fin nm → Fin 1 → Bool)
    (runs : ∀ p, let P := FrequencyForm.__init__.member s (x p) (m p).t n_cols (decide (p = o))
      (S p, first p, false) ∈ FrequencyForm.blocks M Lb clampNaN frexpExp ar dispatch smw (fun _ => P.A)
        (fun _ => P.U) (fun _ => P.Cx) (fun _ => P.D0) (fun _ => P.Cu) (fun _ => P.CuH) (fun _ => P.C2)
        (fun _ => ω p)) :
    (∀ p, (H p).PosDef) ∧
    ∃ (L : ∀ p, Matrix (Fin (m p).b) (Fin (m p).b) ℂ) (f : Fin nm → ℝ) (T : ∀ p, Matrix (Fin (r p)) (Fin (r p)) ℂ),
      (∀ p, (T p).IsHermitian ∧ ∀ i j, j ≤ i → EnclosesLow (S p 0 i j) (T p i j)) ∧
      ∀ z : Fin n → ℂ, ∃ u : Fin nu → ℂ, ∀ y : ∀ p, Fin (m p).b → ℂ,
        ∑ p, Cells.qf (T p) (fun i => z (x p (Fin.natAdd (kx p) i)))
          ≤ Cells.qf F0 (Fin.append z u) + ∑ p, (Cells.qf (H p) (y p)
              + 2 * (star (y p) ⬝ᵥ (G p *ᵥ Fin.append z u)).re
              + 2 * (ω p : ℝ) * (star (fun a => Fin.append z u (Fin.natAdd n ((m p).t a))) ⬝ᵥ
                  (V1 p *ᵥ y p + V2 p *ᵥ fun a => Fin.append z u ((m p).x a))).re) := by
  obtain ⟨pd, L, f, f1, ineq, eFz, eC1, eC2, C2sep, -⟩ := FrequencyForm.__init__.contract M Lb hO clampNaN hL6
    frexpExp hFrexp hL11 ar fits dispatch smw keepLow n nu nm size m mo F F0 H G V1 V2 order mono it ix hmo F0h eF Hh eH
    eG zero eY1 eY2 s run nofault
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
  have LG : ∀ p q, p ≠ q → ∀ j k, FrequencyForm.Own x (fun p => (m p).t) Hold q k → (L p * G p) j k = 0 := by
    intro p q ne j k hk
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [Gsep p q ne i k hk, mul_zero]
  have sep : FrequencyForm.Separated x (fun p => (m p).t) Hold Fm Cm Em := by
    refine ⟨fun q q' ne k l hk hl => ?_, fun q q' ne b k hk => ?_, fun q q' ne b c => ?_⟩
    · rw [hFm]
      unfold Fz
      rw [Matrix.sub_apply, F0sep q q' ne k l hk hl, Matrix.sum_apply, zero_sub, neg_eq_zero]
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [Matrix.smul_apply, Matrix.mul_apply, Finset.sum_eq_zero, smul_zero]
      intro j _
      by_cases h : p = q
      · rw [LG p q' (h ▸ ne) j l hl, mul_zero]
      · rw [Matrix.conjTranspose_apply, LG p q h j k hk, star_zero, zero_mul]
    · rw [hCm]
      unfold C1x
      rw [Matrix.sum_apply]
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun a _ => ?_
      unfold atRows
      rw [Matrix.of_apply]
      split_ifs with h
      · have pq : q = p := by
          have := congrArg mo h
          rwa [hmo, hmo] at this
        subst pq
        have z1 : ((L q * (V1 q)ᴴ)ᴴ * (L q * G q)) a k = 0 := by
          rw [Matrix.mul_apply]
          exact Finset.sum_eq_zero fun j _ => by rw [LG q q' ne j k hk, mul_zero]
        have z2 : (V2 q * (Matrix.of fun (i : Fin (n + nu)) a => if i = (m q).x a then (1 : ℂ) else 0)ᵀ) a k = 0 := by
          rw [Matrix.mul_apply]
          refine Finset.sum_eq_zero fun c _ => ?_
          rw [Matrix.transpose_apply, Matrix.of_apply, if_neg, mul_zero]
          intro e
          obtain ⟨i, hi, ei⟩ := own q c
          rw [ei] at e
          rcases hk with ⟨i', hi', e'⟩ | ⟨b', e'⟩
          · have same : x q' i' = x q i := Fin.castAdd_injective n nu (e'.symm.trans e)
            obtain ⟨w, -, uniq⟩ := sh.one _ hi
            exact ne ((uniq q ⟨i, rfl⟩).trans (uniq q' ⟨i', same⟩).symm)
          · have := congrArg Fin.val (e'.symm.trans e)
            simp only [Fin.val_natAdd, Fin.val_castAdd] at this
            have := (x q i).isLt
            omega
        rw [Matrix.sub_apply, z2, Matrix.smul_apply, z1, smul_zero, sub_zero, mul_zero]
      · rw [zero_mul]
    · refine C2sep _ _ ?_
      rw [hmo, hmo]
      exact ne
  have claims : ∀ p, FrequencyForm.blocks.Claim (kx := kx p) (r := r p) (nu := (m p).τ)
      (FrequencyForm.memberA Fm (x p) Hold (p = o)) (FrequencyForm.memberB Fm Cm (x p) (m p).t (ω p : ℝ))
      (FrequencyForm.memberD Fm Cm Em (m p).t (ω p : ℝ)) (S p 0) (first p 0) := by
    intro p
    obtain ⟨eA, eU, eD0, eCx, eCu, eCuH, eC2'⟩ := FrequencyForm.__init__.member_contract n nu (kx p + r p) (m p).τ
      n_cols s (x p) (m p).t (decide (p = o)) Fm Cm Em (xmono p) (tmono p) Fmh eFz eC1 eC2
    have eA' : EnclosesMat (k := .complex) (FrequencyForm.__init__.member s (x p) (m p).t n_cols (decide (p = o))).A
        (FrequencyForm.memberA Fm (x p) Hold (p = o)) := by
      have e : FrequencyForm.memberA Fm (x p) Hold (p = o) = Matrix.of fun i j =>
          if decide (p = o) = false ∧ kx p + r p - n_cols ≤ i.val ∧ kx p + r p - n_cols ≤ j.val then 0
          else Fm (Fin.castAdd nu (x p i)) (Fin.castAdd nu (x p j)) := by
        ext i j
        unfold FrequencyForm.memberA
        simp only [Matrix.of_apply, hpos p, decide_eq_false_iff_not]
      rw [e]
      exact eA
    have A0h : (FrequencyForm.memberA Fm (x p) Hold (p = o)).IsHermitian := by
      refine Matrix.IsHermitian.ext fun i j => ?_
      unfold FrequencyForm.memberA
      simp only [Matrix.of_apply]
      by_cases h : ¬ p = o ∧ Hold (x p i) ∧ Hold (x p j)
      · rw [if_pos h, if_pos ⟨h.1, h.2.2, h.2.1⟩, star_zero]
      · rw [if_neg h, if_neg (fun h' => h ⟨h'.1, h'.2.2, h'.2.1⟩)]
        exact Fmh.apply _ _
    have F0m : (Fm.submatrix (Fin.natAdd n ∘ (m p).t) (Fin.natAdd n ∘ (m p).t)).IsHermitian := Fmh.submatrix _
    have H0m : (Em.submatrix (m p).t (m p).t).IsHermitian := by
      refine (FrequencyForm.__init__.C2_posSemidef m V1 L f fun p => le_trans zero_le_one (f1 p)).1.submatrix _
    have h := FrequencyForm.blocks.contract M Lb hO clampNaN hL6 frexpExp hFrexp hL11 ar fits dispatch smw 1 (kx p)
      (r p) (m p).τ (sizes p).1 (sizes p).2.1 (sizes p).2.2 _ _ _ _ _ _ _ (fun _ => ω p)
      (fun _ => FrequencyForm.memberA Fm (x p) Hold (p = o))
      (fun _ => Fm.submatrix (Fin.natAdd n ∘ (m p).t) (Fin.castAdd nu ∘ x p))
      (fun _ => Cm.submatrix (m p).t (Fin.castAdd nu ∘ x p))
      (fun _ => Fm.submatrix (Fin.natAdd n ∘ (m p).t) (Fin.natAdd n ∘ (m p).t))
      (fun _ => Cm.submatrix (m p).t (Fin.natAdd n ∘ (m p).t)) (fun _ => Em.submatrix (m p).t (m p).t)
      (fun _ => A0h) (fun _ => F0m) (fun _ => H0m) (fun _ => eA') (fun _ => eU) (fun _ => eCx) (fun _ => eD0)
      (fun _ => eCu) (fun _ => eCuH) (fun _ => eC2') (S p) (first p) (runs p) 0
    exact h
  obtain ⟨T, hT, hz⟩ := FrequencyForm.blocks.sum_over_modes sh sep o (fun p => (ω p : ℝ)) mo hmo (fun p => S p 0)
    (fun p => first p 0) claims
  refine ⟨pd, L, f, T, hT, fun z => ?_⟩
  obtain ⟨u, hu⟩ := hz z
  refine ⟨u, fun y => hu.trans ?_⟩
  rw [← FrequencyForm.form_eq_blocks Fmh Cm Em (fun r => (ω (mo r) : ℝ)) z u]
  exact ineq (fun p => (ω p : ℝ)) (Fin.append z u) y

/-- The hypotheses on the shares and on the absence of entries between modes can hold: two modes, one hold unknown,
one own unknown and one row for each. -/
theorem FrequencyForm.shares_exists_example :
    ∃ (x : Fin 2 → Fin 2 → Fin 3) (t : Fin 2 → Fin 1 → Fin 2) (Hold : Fin 3 → Prop),
      FrequencyForm.Shares (a := fun _ => 2) (τ := fun _ => 1) x t Hold ∧
      FrequencyForm.Separated (a := fun _ => 2) (τ := fun _ => 1) x t Hold 0 0 0 ∧ (∀ p, StrictMono (x p)) := by
  refine ⟨![![0, 2], ![1, 2]], ![![0], ![1]], fun k => k = 2, ⟨?_, ?_, ?_, ?_⟩,
    ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩, ?_⟩
  · intro p
    fin_cases p <;> intro i j <;> fin_cases i <;> fin_cases j <;> simp
  · refine ⟨fun ⟨p, b⟩ ⟨q, c⟩ h => ?_, fun r => ?_⟩
    · have e : p = q := by
        fin_cases p <;> fin_cases q <;> fin_cases b <;> fin_cases c <;> simp at h ⊢
      subst e
      rw [Subsingleton.elim b c]
    · fin_cases r
      · exact ⟨⟨0, 0⟩, rfl⟩
      · exact ⟨⟨1, 0⟩, rfl⟩
  · intro p k hk
    subst hk
    fin_cases p <;> exact ⟨1, rfl⟩
  · intro k hk
    have h01 : k = 0 ∨ k = 1 := by
      fin_cases k
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd rfl hk
    rcases h01 with rfl | rfl
    · refine ⟨0, ⟨0, rfl⟩, fun p ⟨i, hi⟩ => ?_⟩
      fin_cases p
      · rfl
      · fin_cases i <;> simp at hi
    · refine ⟨1, ⟨0, rfl⟩, fun p ⟨i, hi⟩ => ?_⟩
      fin_cases p
      · fin_cases i <;> simp at hi
      · rfl
  · intro p
    fin_cases p <;> intro i j h <;> fin_cases i <;> fin_cases j <;> simp at h ⊢

end cells.elimination

#print axioms cells.elimination.FrequencyForm.sum_of_member_forms
#print axioms cells.elimination.FrequencyForm.form_eq_blocks
#print axioms cells.elimination.FrequencyForm.blocks.sum_over_modes
#print axioms cells.elimination.FrequencyForm.blocks.xi_free
#print axioms cells.elimination.FrequencyForm.blocks.sum_after_init
#print axioms cells.elimination.FrequencyForm.shares_exists_example
