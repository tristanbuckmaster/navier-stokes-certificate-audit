import Audit.Common.Cells
import Audit.Common.Prog

/-!
# Helpers for `Closings.close_sources` (`cells/BandTerms.lean`)

A list cut into pieces; two loop rules for a loop that changes one matrix for each mode; the value of a cell form
after a closing.
-/

open Common
open scoped Matrix ComplexOrder

namespace cells.band_closing

/-! ### A list cut into pieces of a given length -/

/-- `l[0:per]`, `l[per:2 per]`, ... : the pieces of `l` of length `per`, the last one maybe shorter. -/
def pieces {α : Type} (per : ℕ) (l : List α) : List (List α) :=
  (List.range ((l.length + per - 1) / per)).map fun t => (l.drop (t * per)).take per

private lemma pieces_take {α : Type} (per : ℕ) (l : List α) (k : ℕ) :
    ((List.range k).map fun t => (l.drop (t * per)).take per).flatten = l.take (k * per) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, ih, Nat.succ_mul, List.take_add]
    simp

/-- The pieces, one after the other, are the list. -/
theorem pieces_flatten {α : Type} {per : ℕ} (hp : 0 < per) (l : List α) : (pieces per l).flatten = l := by
  unfold pieces
  rw [pieces_take]
  refine List.take_of_length_le ?_
  have h := Nat.lt_div_mul_add (a := l.length + per - 1) hp
  omega

/-- Each piece has at least one and at most `per` entries. -/
theorem pieces_length {α : Type} {per : ℕ} (hp : 0 < per) (l : List α) :
    ∀ g ∈ pieces per l, 0 < g.length ∧ g.length ≤ per := by
  intro g hg
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hg
  rw [List.mem_range] at ht
  have h1 := (Nat.le_div_iff_mul_le hp).1 (Nat.succ_le_of_lt ht)
  rw [Nat.succ_mul] at h1
  rw [List.length_take, List.length_drop]
  omega

/-! ### Loops that change one matrix for each mode -/

/-- A loop over `l` that replaces the matrix at `key i` by the result of a call, and collects the marks. With
different keys every call sees the matrix from before the loop. -/
theorem foldlM_update {ι κ : Type} [DecidableEq κ] {V : κ → Type} (key : ι → κ)
    (op : ∀ i, V (key i) → Prog (V (key i) × Bool)) :
    ∀ (l : List ι), (l.map key).Nodup → ∀ (s out : (∀ k, V k) × Bool),
      out ∈ l.foldlM (fun s i => op i (s.1 (key i)) >>= fun a => pure (Function.update s.1 (key i) a.1, s.2 || a.2)) s →
      out.2 = false →
      s.2 = false ∧ (∀ k, k ∉ l.map key → out.1 k = s.1 k) ∧
        ∀ i ∈ l, ∃ a, a ∈ op i (s.1 (key i)) ∧ a.2 = false ∧ out.1 (key i) = a.1 := by
  intro l
  induction l with
  | nil =>
    intro _ s out h hf
    rw [List.foldlM_nil, Prog.mem_pure] at h
    subst h
    exact ⟨hf, fun _ _ => rfl, fun _ h => by cases h⟩
  | cons x l ih =>
    intro nd s out h hf
    rw [List.map_cons, List.nodup_cons] at nd
    rw [List.foldlM_cons] at h
    obtain ⟨t, ht, h⟩ := Prog.mem_bind.1 h
    obtain ⟨a, ha, ht⟩ := Prog.mem_bind.1 ht
    rw [Prog.mem_pure] at ht
    subst ht
    obtain ⟨hb, keep, each⟩ := ih nd.2 _ _ h hf
    obtain ⟨s0, a0⟩ := Bool.or_eq_false_iff.1 hb
    refine ⟨s0, fun k hk => ?_, fun i hi => ?_⟩
    · rw [List.map_cons, List.mem_cons, not_or] at hk
      rw [keep k hk.2]
      exact Function.update_of_ne hk.1 _ _
    · rcases List.mem_cons.1 hi with rfl | hi
      · refine ⟨a, ha, a0, ?_⟩
        rw [keep _ nd.1]
        exact Function.update_self _ _ _
      · have ne : key i ≠ key x := fun e => nd.1 (e ▸ List.mem_map_of_mem hi)
        obtain ⟨b, hb, b0, eb⟩ := each i hi
        have e : Function.update s.1 (key x) a.1 (key i) = s.1 (key i) := Function.update_of_ne ne _ _
        exact ⟨b, e ▸ hb, b0, eb⟩

/-- A loop over groups of modes. If each step changes only the matrices of its group, and each of them in the way
`Q`, then the loop changes each matrix once in the way `Q`, when no mode stands twice in the groups. -/
theorem foldlM_groups {κ : Type} {V : κ → Type} (step : (∀ k, V k) × Bool → List κ → Prog ((∀ k, V k) × Bool))
    (Q : ∀ k, V k → V k → Prop)
    (hstep : ∀ (s : (∀ k, V k) × Bool) (g : List κ) (t : (∀ k, V k) × Bool), g.Nodup → t ∈ step s g →
      t.2 = false → s.2 = false ∧ (∀ k, k ∉ g → t.1 k = s.1 k) ∧ ∀ k ∈ g, Q k (s.1 k) (t.1 k)) :
    ∀ (gs : List (List κ)), gs.flatten.Nodup → ∀ (s out : (∀ k, V k) × Bool), out ∈ gs.foldlM step s →
      out.2 = false →
      s.2 = false ∧ (∀ k, k ∉ gs.flatten → out.1 k = s.1 k) ∧ ∀ k ∈ gs.flatten, Q k (s.1 k) (out.1 k) := by
  intro gs
  induction gs with
  | nil =>
    intro _ s out h hf
    rw [List.foldlM_nil, Prog.mem_pure] at h
    subst h
    exact ⟨hf, fun _ _ => rfl, fun _ h => by cases h⟩
  | cons g gs ih =>
    intro nd s out h hf
    rw [List.flatten_cons] at nd
    obtain ⟨ndg, ndr, dis⟩ := List.nodup_append.1 nd
    rw [List.foldlM_cons] at h
    obtain ⟨t, ht, h⟩ := Prog.mem_bind.1 h
    obtain ⟨tf, keep, each⟩ := ih ndr _ _ h hf
    obtain ⟨sf, keep', each'⟩ := hstep s g t ndg ht tf
    refine ⟨sf, fun k hk => ?_, fun k hk => ?_⟩
    · rw [List.flatten_cons, List.mem_append, not_or] at hk
      rw [keep k hk.2, keep' k hk.1]
    · rw [List.flatten_cons, List.mem_append] at hk
      rcases hk with hk | hk
      · rw [keep k fun c => dis k hk k c rfl]
        exact each' k hk
      · have e := keep' k fun c => dis k c k hk rfl
        rw [← e]
        exact each k hk

/-! ### The value of a cell form after a closing -/

section Value
variable {n N R J : ℕ} {d : Fin J → ℕ}

/-- `v* (A* B) u = (A v)* (B u)`. -/
private lemma dot_adj {m p : ℕ} (A : Matrix (Fin R) (Fin m) ℂ) (B : Matrix (Fin R) (Fin p) ℂ) (a : Fin m → ℂ)
    (b : Fin p → ℂ) : star a ⬝ᵥ ((Aᴴ * B) *ᵥ b) = star (A *ᵥ a) ⬝ᵥ (B *ᵥ b) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec]

private lemma dot_scatter {m p : ℕ} (a : Fin m → Fin n) (b : Fin p → Fin n) (X : Matrix (Fin m) (Fin p) ℂ)
    (u v : Fin n → ℂ) : star u ⬝ᵥ (Cells.scatter a b X *ᵥ v) = star (u ∘ a) ⬝ᵥ (X *ᵥ (v ∘ b)) := by
  unfold Cells.scatter
  rw [Matrix.mul_assoc, dot_adj, ← Matrix.mulVec_mulVec, Cells.sel_mulVec, Cells.sel_mulVec]

private lemma dot_scatter_rows {m p : ℕ} (b : Fin p → Fin n) (X : Matrix (Fin m) (Fin p) ℂ) (u : Fin m → ℂ)
    (v : Fin n → ℂ) : star u ⬝ᵥ (Cells.scatter id b X *ᵥ v) = star u ⬝ᵥ (X *ᵥ (v ∘ b)) := by
  have e : (Cells.sel (id : Fin m → Fin m))ᴴ = 1 := by
    have : Cells.sel (id : Fin m → Fin m) = 1 := by
      unfold Cells.sel
      exact Matrix.submatrix_id_id _
    rw [this, Matrix.conjTranspose_one]
  unfold Cells.scatter
  rw [e, Matrix.one_mul, ← Matrix.mulVec_mulVec, Cells.sel_mulVec]

private lemma dot_self (z : Fin R → ℂ) : (star z ⬝ᵥ z).re = ∑ r, Complex.normSq (z r) := by
  unfold dotProduct
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

private lemma dot_diag (z : Fin R → ℂ) (w : Fin R → ℝ) :
    (star z ⬝ᵥ (Matrix.diagonal (fun r => ((w r : ℝ) : ℂ)) *ᵥ z)).re = ∑ r, w r * Complex.normSq (z r) := by
  unfold dotProduct
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have e : star (z r) * (((w r : ℝ) : ℂ) * z r) = ((w r * Complex.normSq (z r) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self, Complex.star_def]
    ring
  rw [Matrix.mulVec_diagonal, Pi.star_apply, e, Complex.ofReal_re]

/-- The form after a closing: `F - f C* C` at the places `col`, `F_j - f Y_j* C`, `H_j - f Y_j* W_j Y_j`. -/
noncomputable def closedForm (E : Cells.Form n J d) (C : Matrix (Fin R) (Fin N) ℂ)
    (Y : ∀ j, Matrix (Fin R) (Fin (d j)) ℂ) (w : Fin R → Fin J → ℝ) (col : Fin N → Fin n) (f : ℝ) :
    Cells.Form n J d :=
  ⟨E.F - (f : ℂ) • Cells.scatter col col (Cᴴ * C),
    fun j => E.Fy j - (f : ℂ) • Cells.scatter id col ((Y j)ᴴ * C),
    fun j => E.H j - (f : ℂ) • ((Y j)ᴴ * Matrix.diagonal (fun r => ((w r j : ℝ) : ℂ)) * Y j)⟩

/-- Its value: the old value less `f` times
`Σ_r (|(C v)_r|² + 2 Re Σ_j conj((Y_j y_j)_r) (C v)_r + Σ_j w_rj |(Y_j y_j)_r|²)`. -/
theorem closedForm_value (E : Cells.Form n J d) (C : Matrix (Fin R) (Fin N) ℂ)
    (Y : ∀ j, Matrix (Fin R) (Fin (d j)) ℂ) (w : Fin R → Fin J → ℝ) (col : Fin N → Fin n) (f : ℝ)
    (v : Fin n → ℂ) (y : ∀ j, Fin (d j) → ℂ) :
    (closedForm E C Y w col f).value v y = E.value v y -
      f * ∑ r, (Complex.normSq ((C *ᵥ (v ∘ col)) r) +
        2 * (∑ j, star ((Y j *ᵥ y j) r) * (C *ᵥ (v ∘ col)) r).re +
        ∑ j, w r j * Complex.normSq ((Y j *ᵥ y j) r)) := by
  have less : ∀ {m p : ℕ} (A B : Matrix (Fin m) (Fin p) ℂ) (a : Fin m → ℂ) (b : Fin p → ℂ),
      (star a ⬝ᵥ ((A - (f : ℂ) • B) *ᵥ b)).re = (star a ⬝ᵥ (A *ᵥ b)).re - f * (star a ⬝ᵥ (B *ᵥ b)).re := by
    intro m p A B a b
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, Complex.sub_re, smul_eq_mul,
      Complex.re_ofReal_mul]
  have hF : (star v ⬝ᵥ (Cells.scatter col col (Cᴴ * C) *ᵥ v)).re =
      ∑ r, Complex.normSq ((C *ᵥ (v ∘ col)) r) := by
    rw [dot_scatter, dot_adj, dot_self]
  have hFy : ∀ j, (star (y j) ⬝ᵥ (Cells.scatter id col ((Y j)ᴴ * C) *ᵥ v)).re =
      ∑ r, (star ((Y j *ᵥ y j) r) * (C *ᵥ (v ∘ col)) r).re := by
    intro j
    rw [dot_scatter_rows, dot_adj]
    unfold dotProduct
    rw [Complex.re_sum]
    rfl
  have hH : ∀ j, (star (y j) ⬝ᵥ (((Y j)ᴴ * Matrix.diagonal (fun r => ((w r j : ℝ) : ℂ)) * Y j) *ᵥ y j)).re =
      ∑ r, w r j * Complex.normSq ((Y j *ᵥ y j) r) := by
    intro j
    rw [Matrix.mul_assoc, dot_adj, ← Matrix.mulVec_mulVec, dot_diag (Y j *ᵥ y j) fun r => w r j]
  have rows : ∑ r, (Complex.normSq ((C *ᵥ (v ∘ col)) r) +
        2 * (∑ j, star ((Y j *ᵥ y j) r) * (C *ᵥ (v ∘ col)) r).re +
        ∑ j, w r j * Complex.normSq ((Y j *ᵥ y j) r)) =
      ∑ r, Complex.normSq ((C *ᵥ (v ∘ col)) r) +
        ∑ j, (2 * ∑ r, (star ((Y j *ᵥ y j) r) * (C *ᵥ (v ∘ col)) r).re +
          ∑ r, w r j * Complex.normSq ((Y j *ᵥ y j) r)) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, add_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 2
    · simp only [Complex.re_sum]
      rw [Finset.sum_comm, Finset.mul_sum]
    · rw [Finset.sum_comm]
  unfold closedForm Cells.Form.value Cells.qf
  simp only [less]
  rw [rows, hF]
  simp only [hFy, hH]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  have split : ∀ a b : Fin J → ℝ, ∀ a' b' : Fin J → ℝ,
      ∑ j, (2 * (a j - f * a' j) + (b j - f * b' j)) = ∑ j, (2 * a j + b j) - ∑ j, f * (2 * a' j + b' j) := by
    intro a b a' b'
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [split, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- A Hermitian `F` stays Hermitian, and a Hermitian `H_j` too. -/
theorem closedForm_hermitian (E : Cells.Form n J d) (C : Matrix (Fin R) (Fin N) ℂ)
    (Y : ∀ j, Matrix (Fin R) (Fin (d j)) ℂ) (w : Fin R → Fin J → ℝ) (col : Fin N → Fin n) (f : ℝ) :
    (E.F.IsHermitian → (closedForm E C Y w col f).F.IsHermitian) ∧
      ∀ j, (E.H j).IsHermitian → ((closedForm E C Y w col f).H j).IsHermitian := by
  have real : ∀ {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ), A.IsHermitian → ((f : ℂ) • A).IsHermitian := by
    intro m A hA
    change ((f : ℂ) • A)ᴴ = (f : ℂ) • A
    rw [Matrix.conjTranspose_smul, hA.eq, Complex.star_def, Complex.conj_ofReal]
  refine ⟨fun h => h.sub (real _ ?_), fun j h => h.sub (real _ ?_)⟩
  · unfold Cells.scatter
    exact Matrix.isHermitian_conjTranspose_mul_mul _ (Matrix.isHermitian_conjTranspose_mul_self C)
  · refine Matrix.isHermitian_conjTranspose_mul_mul _ (Matrix.isHermitian_diagonal_of_self_adjoint _ ?_)
    exact funext fun r => by rw [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]

end Value

#print axioms cells.band_closing.pieces_flatten
#print axioms cells.band_closing.pieces_length
#print axioms cells.band_closing.foldlM_update
#print axioms cells.band_closing.foldlM_groups
#print axioms cells.band_closing.closedForm_value
#print axioms cells.band_closing.closedForm_hermitian

end cells.band_closing
