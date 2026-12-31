import Audit.Common.Cells
import Audit.Common.Assumptions
import Audit.arith.residue_product

/-!
# `elimination/stored_forms.py`: sums of products modulo p, and stored forms below a matrix

Page: `stored_forms.md`. Here: `_residue_tile`, `ResidueSum.accumulate`, `_pack_form`, `form_from_pieces`, each as
`LEAN_SCOPE.md` asks for it: ONE STEP (the sums modulo p, resp. the losses and the form not above the matrix).

One lemma, `form_below`, carries both stored forms.
-/

open NSOrbit NSOrbit.KitFloat Common
open NSOrbit.Rnd2aDefs (residueLaunch residueSum)
open scoped BigOperators Int Matrix ComplexOrder

namespace elimination.stored_forms

/-! ## `_residue_tile`, lines 306-339 -/

/-- `_residue_tile`, ONE STEP (lines 322-333 and 336-338), for one channel and one entry: `a`, `b` are the remainders of
the row of the first and of the row of the second factor, `K` the padded inner length, `old` the byte of the buffer if
`ADD`. The blocks of `TK = 128`, the 32-bit sum, the quotient by the upper half of a product and the additions modulo
`p` are `residueLaunch` of the supporting files. The numbering of the tiles (lines 313-318) is the one of
`arith.residue_product.tile_pos`. -/
noncomputable def _residue_tile (p : ℕ) (a b : ℕ → ℤ) (K : ℕ) (old : Option ℕ) : ℕ :=
  residueLaunch p old ((List.range ((K + 127) / 128 * 128)).map fun k => (a k, b k))

private lemma sum_range_terms (a b : ℕ → ℤ) (K : ℕ) :
    (((List.range K).map fun k => (a k, b k)).map fun t => t.1 * t.2).sum = ∑ k ∈ Finset.range K, a k * b k := by
  rw [List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  rfl

private lemma bytes_terms {a b : ℕ → ℤ} {K : ℕ} (ha : ∀ k, -128 ≤ a k ∧ a k ≤ 127) (hb : ∀ k, -128 ≤ b k ∧ b k ≤ 127) :
    ∀ t ∈ (List.range K).map fun k => (a k, b k), |t.1| ≤ 128 ∧ |t.2| ≤ 128 := by
  intro t ht
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 ht
  exact ⟨abs_le.2 ⟨(ha k).1, by have := (ha k).2; omega⟩, abs_le.2 ⟨(hb k).1, by have := (hb k).2; omega⟩⟩

/-- Page, `_residue_tile`, the step. Assumes: `2 ≤ p ≤ 256` (table); `K` a multiple of 128 and at most 130944
(test line 360 with `accumulate`); signed bytes; with `ADD` the old byte is below `p`. Concludes: the new byte is in
`0 .. p-1` and congruent to the sum of the products plus the old byte. (That the 32-bit sum and the 64-bit positions
of Triton are exact is OPEN on the page, `Assumptions.md` section 8, L13.) -/
theorem _residue_tile.contract {p : ℕ} (p_range : 2 ≤ p ∧ p ≤ 256) {a b : ℕ → ℤ} {K : ℕ}
    (length : 128 ∣ K ∧ K ≤ 130944) (bytes_a : ∀ k, -128 ≤ a k ∧ a k ≤ 127) (bytes_b : ∀ k, -128 ≤ b k ∧ b k ≤ 127)
    {old : Option ℕ} (old_small : ∀ x, old = some x → x < p) :
    _residue_tile p a b K old < p ∧
      (_residue_tile p a b K old : ℤ) ≡ (∑ k ∈ Finset.range K, a k * b k) + (old.getD 0 : ℕ) [ZMOD p] := by
  have len : (K + 127) / 128 * 128 = K := by
    obtain ⟨d, hd⟩ := length.1; omega
  have spec := LapRnd106Main.residueLaunch_spec p_range.1 p_range.2 old old_small
    ((List.range K).map fun k => (a k, b k)) (by simpa using length.2) (bytes_terms bytes_a bytes_b)
  dsimp only at spec
  unfold _residue_tile
  rw [len]
  refine ⟨spec.1, ?_⟩
  convert spec.2 using 1
  rw [sum_range_terms, add_comm]

/-- The assumptions of `_residue_tile.contract` can hold together. -/
example := _residue_tile.contract (p := 7) ⟨by norm_num, by norm_num⟩ (a := fun _ => 1) (b := fun _ => -1) (K := 128)
  ⟨by norm_num, by norm_num⟩ (fun _ => ⟨by norm_num, by norm_num⟩) (fun _ => ⟨by norm_num, by norm_num⟩)
  (old := some 3) (fun x h => by cases h; norm_num)

/-! ## `ResidueSum.accumulate`, lines 358-372 -/

/-- `ResidueSum.accumulate`, ONE STEP (lines 366-372, option `ADD = not first`), for one channel and one entry: the byte
of the object before the call is `bytes`, `a`, `b` are the remainders of this chunk. -/
noncomputable def ResidueSum.accumulate (p : ℕ) (a b : ℕ → ℤ) (K : ℕ) (first : Bool) (bytes : ℕ) : ℕ :=
  _residue_tile p a b K (if first then none else some bytes)

/-- Page, `ResidueSum.accumulate`, the step. The calls for the chunks `q = 0, .., J-1`, with `first` for chunk 0 only
(callers, `factor.py:812, 939, 1057`). With `tile_lim` an entry below the limit of its row lies in a tile that is
computed in every call (the limits are the same in all calls, page), and only such entries are meant. Assumes for every chunk: padded length a multiple of 128 and at most 131056
(test line 360), signed bytes. Concludes: whatever the object held before, the byte is in `0 .. p-1` and congruent to
the sum over all chunks and positions. -/
theorem ResidueSum.accumulate.contract {p : ℕ} (p_range : 2 ≤ p ∧ p ≤ 256) {a b : ℕ → ℕ → ℤ} {K : ℕ → ℕ} {J : ℕ}
    (J0 : 0 < J) (length : ∀ q < J, 128 ∣ K q ∧ K q ≤ 131056) (bytes_a : ∀ q k, -128 ≤ a q k ∧ a q k ≤ 127)
    (bytes_b : ∀ q k, -128 ≤ b q k ∧ b q k ≤ 127) (before : ℕ) :
    let out := (List.range J).foldl (fun x q => ResidueSum.accumulate p (a q) (b q) (K q) (decide (q = 0)) x) before
    out < p ∧ (out : ℤ) ≡ (∑ q ∈ Finset.range J, ∑ k ∈ Finset.range (K q), a q k * b q k) [ZMOD p] := by
  intro out
  have step : ∀ n, 0 < n → n ≤ J →
      let x := (List.range n).foldl (fun x q => ResidueSum.accumulate p (a q) (b q) (K q) (decide (q = 0)) x) before
      x < p ∧ (x : ℤ) ≡ (∑ q ∈ Finset.range n, ∑ k ∈ Finset.range (K q), a q k * b q k) [ZMOD p] := by
    intro n n0
    induction n with
    | zero => omega
    | succ n ih =>
      intro le
      have short : 128 ∣ K n ∧ K n ≤ 130944 := by
        obtain ⟨⟨d, hd⟩, top⟩ := length n (by omega)
        exact ⟨⟨d, hd⟩, by omega⟩
      dsimp only
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ]
      unfold ResidueSum.accumulate at ih ⊢
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h
        have c := _residue_tile.contract p_range short (bytes_a 0) (bytes_b 0) (old := none) (by simp)
        simpa using c
      · obtain ⟨small, cong⟩ := ih h (by omega)
        rw [decide_eq_false h.ne', if_neg Bool.false_ne_true]
        have c := _residue_tile.contract p_range short (bytes_a n) (bytes_b n)
          (old := some ((List.range n).foldl
            (fun x q => _residue_tile p (a q) (b q) (K q) (if decide (q = 0) = true then none else some x)) before))
          (fun x e => by cases e; exact small)
        refine ⟨c.1, c.2.trans ?_⟩
        rw [Option.getD_some, add_comm]
        exact cong.add_right _
  exact step J J0 le_rfl

/-- The assumptions of `ResidueSum.accumulate.contract` can hold together. -/
example := ResidueSum.accumulate.contract (p := 7) ⟨by norm_num, by norm_num⟩ (a := fun _ _ => 1) (b := fun _ _ => -1)
  (K := fun _ => 128) (J := 2) (by norm_num) (fun _ _ => ⟨by norm_num, by norm_num⟩)
  (fun _ _ => ⟨by norm_num, by norm_num⟩) (fun _ _ => ⟨by norm_num, by norm_num⟩) 99

/-- Page, `ResidueSum.accumulate`, "as follows, mod p": what the three channels of a complex product add up. `a + ib` is
a row of the first factor, `N + i N'` the exact sum of the products. The two parts write the second factor differently.
Kind 1 (`j² ≡ -1`): `c + id` is the row BEFORE the conjugation, `N + i N' = Σ (a+ib)(c-id)`; the channels add up
`(a+jb)(c-jd)` and `(a-jb)(c+jd)`, which are `N + jN'` and `N - jN'`. Kind 2: `c + id` is the row AFTER the
conjugation, `N + i N' = Σ (a+ib)(c+id)`; the channels add up `ac`, `bd`, `(a+b)(c+d)`, and `N`, `N'` are two
differences. -/
theorem ResidueSum.accumulate.kinds {ι : Type*} (s : Finset ι) (a b c d : ι → ℤ) :
    (∀ (p j : ℤ), j ^ 2 ≡ -1 [ZMOD p] →
      (∑ k ∈ s, (a k + j * b k) * (c k - j * d k) ≡
          (∑ k ∈ s, (a k * c k + b k * d k)) + j * (∑ k ∈ s, (b k * c k - a k * d k)) [ZMOD p]) ∧
      (∑ k ∈ s, (a k - j * b k) * (c k + j * d k) ≡
          (∑ k ∈ s, (a k * c k + b k * d k)) - j * (∑ k ∈ s, (b k * c k - a k * d k)) [ZMOD p])) ∧
    ((∑ k ∈ s, a k * c k) - (∑ k ∈ s, b k * d k) = ∑ k ∈ s, (a k * c k - b k * d k)) ∧
    ((∑ k ∈ s, (a k + b k) * (c k + d k)) - (∑ k ∈ s, a k * c k) - (∑ k ∈ s, b k * d k)
      = ∑ k ∈ s, (a k * d k + b k * c k)) := by
  refine ⟨fun p j hj => ?_, by rw [← Finset.sum_sub_distrib], ?_⟩
  · have key : ∀ x y : ℤ, x - j ^ 2 * y ≡ x + y [ZMOD p] := fun x y => by
      have h := (hj.mul_right y).sub_left x
      simpa [sub_neg_eq_add] using h
    constructor
    · have e : ∑ k ∈ s, (a k + j * b k) * (c k - j * d k) =
          ((∑ k ∈ s, a k * c k) + j * (∑ k ∈ s, (b k * c k - a k * d k))) - j ^ 2 * (∑ k ∈ s, b k * d k) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [e, Finset.sum_add_distrib, add_right_comm]
      exact key _ _
    · have e : ∑ k ∈ s, (a k - j * b k) * (c k + j * d k) =
          ((∑ k ∈ s, a k * c k) - j * (∑ k ∈ s, (b k * c k - a k * d k))) - j ^ 2 * (∑ k ∈ s, b k * d k) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [e, Finset.sum_add_distrib, add_sub_right_comm]
      exact key _ _
  · rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring

/-! ## Stored forms below a matrix -/

private lemma two_powers {a b c : ℤ} (ha : a + 1 ≤ c) (hb : b + 1 ≤ c) : (2 : ℝ) ^ a + 2 ^ b ≤ 2 ^ c := by
  have h : ∀ x : ℤ, x + 1 ≤ c → (2 : ℝ) ^ x ≤ 2 ^ (c - 1) := fun x hx =>
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have e : (2 : ℝ) ^ c = 2 ^ (c - 1) + 2 ^ (c - 1) := by
    conv_lhs => rw [show c = c - 1 + 1 by ring]
    rw [zpow_add_one₀ two_ne_zero]; ring
  rw [e]
  exact add_le_add (h a ha) (h b hb)

/-- A Hermitian `E` is at most the diagonal of its row sums. -/
private lemma psd_diagonal_sub {n : ℕ} (t : Fin n → ℝ) (E : Matrix (Fin n) (Fin n) ℂ) (hE : E.IsHermitian)
    (rows : ∀ i, ∑ j, ‖E i j‖ ≤ t i) : (Matrix.diagonal (fun i => (t i : ℂ)) - E).PosSemidef := by
  have hD : (Matrix.diagonal fun i => (t i : ℂ)).IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun i => Complex.conj_ofReal _)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hD.sub hE) fun x => ?_
  have sym : ∀ i j, ‖E i j‖ = ‖E j i‖ := fun i j => by rw [← hE.apply i j, norm_star]
  set q := star x ⬝ᵥ ((Matrix.diagonal (fun i => (t i : ℂ)) - E) *ᵥ x) with hq
  have real : (q.re : ℂ) = q := by
    have h := (hD.sub hE).im_star_dotProduct_mulVec_self x
    exact Complex.ext (by simp) (by simpa using h.symm)
  have split : q = (∑ i, (t i : ℂ) * (‖x i‖ : ℂ) ^ 2) - ∑ i, ∑ j, star (x i) * E i j * x j := by
    rw [hq, Matrix.sub_mulVec, dotProduct_sub]
    congr 1
    · unfold dotProduct
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mulVec_diagonal, Pi.star_apply, ← Complex.conj_mul', starRingEnd_apply]
      ring
    · unfold dotProduct Matrix.mulVec dotProduct
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.star_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
  have bound : (∑ i, ∑ j, star (x i) * E i j * x j).re ≤ ∑ i, t i * ‖x i‖ ^ 2 := by
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    calc ∑ i, ‖∑ j, star (x i) * E i j * x j‖
        ≤ ∑ i, ∑ j, (‖E i j‖ * ‖x i‖ ^ 2 / 2 + ‖E i j‖ * ‖x j‖ ^ 2 / 2) := by
          refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [norm_mul, norm_mul, norm_star]
          nlinarith [mul_nonneg (norm_nonneg (E i j)) (sq_nonneg (‖x i‖ - ‖x j‖))]
      _ = (∑ i, ∑ j, ‖E i j‖ * ‖x i‖ ^ 2 / 2) + ∑ i, ∑ j, ‖E i j‖ * ‖x j‖ ^ 2 / 2 := by
          simp only [Finset.sum_add_distrib]
      _ = (∑ i, ∑ j, ‖E i j‖ * ‖x i‖ ^ 2 / 2) + ∑ i, ∑ j, ‖E i j‖ * ‖x i‖ ^ 2 / 2 := by
          congr 1
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [sym]
      _ = ∑ i, (∑ j, ‖E i j‖) * ‖x i‖ ^ 2 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ i, t i * ‖x i‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (rows i) (sq_nonneg _)
  rw [← real, Complex.zero_le_real, split, Complex.sub_re, sub_nonneg]
  refine bound.trans_eq ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- The lemma of both stored forms. `S` with `e = f + d` is not above `F (A - diag Λ) F`, `F = diag (2^f)`, if every entry
of `herm (2^-92 N)` is within `c` of the entry of `diag (2^-d) A diag (2^-d)`, and `s_i ≥ Λ_i 4^(-d_i) + n c`. -/
private lemma form_below {n : ℕ} (S : Cells.StoredForm n) (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (f d : Fin n → ℤ) (e_eq : ∀ i, S.e i = f i + d i) (Λ : Fin n → ℝ) (c : ℝ)
    (err : ∀ i j, ‖Cells.herm (fun i j => (2 : ℂ) ^ (-92 : ℤ) * ⟨(S.N i j).1, (S.N i j).2⟩) i j
      - (2 : ℂ) ^ (-d i) * (2 : ℂ) ^ (-d j) * A i j‖ ≤ c)
    (loss : ∀ i, Λ i * 2 ^ (-d i) * 2 ^ (-d i) + n * c ≤ (S.loss i).val) :
    (Matrix.diagonal (fun i => (2 : ℂ) ^ f i) * (A - Matrix.diagonal fun i => (Λ i : ℂ))
      * Matrix.diagonal (fun i => (2 : ℂ) ^ f i) - S.value).PosSemidef := by
  set M : Matrix (Fin n) (Fin n) ℂ :=
    Cells.herm (fun i j => (2 : ℂ) ^ (-92 : ℤ) * ⟨(S.N i j).1, (S.N i j).2⟩) with hM
  set E : Matrix (Fin n) (Fin n) ℂ := fun i j => M i j - (2 : ℂ) ^ (-d i) * (2 : ℂ) ^ (-d j) * A i j with hE
  set t : Fin n → ℝ := fun i => (S.loss i).val - Λ i * 2 ^ (-d i) * 2 ^ (-d i) with ht
  have two : ∀ k : ℤ, star ((2 : ℂ) ^ k) = (2 : ℂ) ^ k := fun k => by
    rw [show ((2 : ℂ) ^ k) = (((2 : ℝ) ^ k : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.conj_ofReal _
  have herE : E.IsHermitian := by
    refine Matrix.IsHermitian.ext fun i j => ?_
    have hm := (Cells.herm_isHermitian
      (fun i j => (2 : ℂ) ^ (-92 : ℤ) * ⟨(S.N i j).1, (S.N i j).2⟩)).apply i j
    rw [← hM] at hm
    simp only [hE, star_sub, star_mul', two, hm, hA.apply i j]
    ring
  have rows : ∀ i, ∑ j, ‖E i j‖ ≤ t i := fun i => by
    have h : ∑ j, ‖E i j‖ ≤ n * c := by
      refine (Finset.sum_le_sum fun j _ => err i j).trans_eq ?_
      simp
    have := loss i
    simp only [ht]
    linarith
  have base := psd_diagonal_sub t E herE rows
  set D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun i => (2 : ℂ) ^ S.e i with hD
  have herD : Dᴴ = D := by
    rw [hD, Matrix.diagonal_conjTranspose]
    exact congrArg Matrix.diagonal (funext fun i => two _)
  have result := base.conjTranspose_mul_mul_same D
  rw [herD] at result
  have value : S.value = D * (M - Matrix.diagonal fun i => ((S.loss i).val : ℂ)) * D := rfl
  have eq : Matrix.diagonal (fun i => (2 : ℂ) ^ f i) * (A - Matrix.diagonal fun i => (Λ i : ℂ))
      * Matrix.diagonal (fun i => (2 : ℂ) ^ f i) - S.value
      = D * (Matrix.diagonal (fun i => (t i : ℂ)) - E) * D := by
    ext i j
    have sh : ∀ k : Fin n, (2 : ℂ) ^ S.e k * (2 : ℂ) ^ (-d k) = (2 : ℂ) ^ f k := fun k => by
      rw [← zpow_add₀ two_ne_zero, e_eq]; congr 1; ring
    have tc : ∀ k : Fin n, (t k : ℂ) = ((S.loss k).val : ℂ) - (Λ k : ℂ) * (2 : ℂ) ^ (-d k) * (2 : ℂ) ^ (-d k) :=
      fun k => by simp only [ht]; push_cast; rfl
    have Eij : E i j = M i j - (2 : ℂ) ^ (-d i) * (2 : ℂ) ^ (-d j) * A i j := rfl
    rw [value, Matrix.sub_apply]
    simp only [hD, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.sub_apply]
    rw [Eij]
    rcases eq_or_ne i j with h | h
    · subst h
      simp only [Matrix.diagonal_apply_eq]
      rw [tc, ← sh i]
      ring
    · simp only [Matrix.diagonal_apply_ne _ h]
      rw [← sh i, ← sh j]
      ring
  rw [eq]
  exact result

/-- The entries of the Hermitian difference from those of the lower triangle. -/
private lemma herm_err {n : ℕ} (N : Fin n → Fin n → ℂ) (B : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℝ) (c : ℝ)
    (low : ∀ i j, j < i → ‖N i j - (w i : ℂ) * (w j : ℂ) * B i j‖ ≤ c)
    (diag : ∀ i, |(N i i).re - w i * w i * (B i i).re| ≤ c) (i j : Fin n) :
    ‖Cells.herm N i j - (w i : ℂ) * (w j : ℂ) * Cells.herm B i j‖ ≤ c := by
  unfold Cells.herm
  rcases lt_trichotomy j i with h | h | h
  · simp only [if_pos h]; exact low i j h
  · subst h
    simp only [lt_irrefl, if_false]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real]
    exact diag j
  · simp only [if_neg h.not_gt, if_pos h]
    have e : star (N j i) - (w i : ℂ) * (w j : ℂ) * star (B j i) = star (N j i - (w j : ℂ) * (w i : ℂ) * B j i) := by
      simp only [star_sub, star_mul', Complex.star_def, Complex.conj_ofReal]
      ring
    rw [e, norm_star]
    exact low j i h

/-- A stored number within 1 of `x 2^92`, where `x` is within `δ` of `y`. -/
private lemma part_err (N : ℤ) (x y δ : ℝ) (h1 : |(N : ℝ) - x * 2 ^ (92 : ℤ)| ≤ 1) (h2 : |x - y| ≤ δ) :
    |2 ^ (-92 : ℤ) * (N : ℝ) - y| ≤ 2 ^ (-92 : ℤ) + δ := by
  have e : 2 ^ (-92 : ℤ) * (N : ℝ) - y = 2 ^ (-92 : ℤ) * ((N : ℝ) - x * 2 ^ (92 : ℤ)) + (x - y) := by
    have c : (2 : ℝ) ^ (-92 : ℤ) * 2 ^ (92 : ℤ) = 1 := by rw [← zpow_add₀ two_ne_zero]; norm_num
    linear_combination x * c
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ h2)
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-92 : ℤ))]
  exact mul_le_of_le_one_right (by positivity) h1

/-- One entry from its parts: a real matrix has no imaginary part, so the factor is `cx + 1`. -/
private lemma stored_entry (k : Kind) (cx : Bool) (cx_eq : cx = true ↔ k = .complex) (q : PairOf k) (N : ℤ × ℤ)
    (w η : ℝ) (imN : k = .real → N.2 = 0) (re : |2 ^ (-92 : ℤ) * (N.1 : ℝ) - w * q.val.re| ≤ η)
    (im : |2 ^ (-92 : ℤ) * (N.2 : ℝ) - w * q.val.im| ≤ η) :
    ‖(2 : ℂ) ^ (-92 : ℤ) * (⟨N.1, N.2⟩ : ℂ) - (w : ℂ) * q.val‖ ≤ (cx.toNat + 1 : ℕ) * η := by
  set z := (2 : ℂ) ^ (-92 : ℤ) * (⟨N.1, N.2⟩ : ℂ) - (w : ℂ) * q.val with hz
  have two : (2 : ℂ) ^ (-92 : ℤ) = (((2 : ℝ) ^ (-92 : ℤ) : ℝ) : ℂ) := by push_cast; rfl
  have zre : z.re = 2 ^ (-92 : ℤ) * (N.1 : ℝ) - w * q.val.re := by
    rw [hz, two, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  have zim : z.im = 2 ^ (-92 : ℤ) * (N.2 : ℝ) - w * q.val.im := by
    rw [hz, two, Complex.sub_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul]
  refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
  cases hk : cx
  · have kr : k = .real := by
      cases hk' : k
      · rfl
      · rw [cx_eq.2 hk'] at hk; exact absurd hk (by simp)
    have him : q.val.im = 0 := by
      subst kr
      simp [PairOf.val, NumOf.val]
    have z0 : z.im = 0 := by rw [zim, imN kr, him]; simp
    rw [z0, abs_zero, add_zero, zre]
    simpa using re
  · have : ((true.toNat + 1 : ℕ) : ℝ) = 2 := by norm_num
    rw [this, two_mul, zre, zim]
    exact add_le_add re im

/-- From the entries of the lower triangle to the Hermitian matrices, in the form that `form_below` asks for. -/
private lemma stored_err {k : Kind} {n : ℕ} (H : PairMat k n n) (d : Fin n → ℤ) (c : ℝ) (N : Fin n → Fin n → ℤ × ℤ)
    (entry : ∀ i j, j ≤ i → ‖(2 : ℂ) ^ (-92 : ℤ) * (⟨(N i j).1, (N i j).2⟩ : ℂ)
      - ((2 ^ (-d i) * 2 ^ (-d j) : ℝ) : ℂ) * (H i j).val‖ ≤ c) (i j : Fin n) :
    ‖Cells.herm (fun i j => (2 : ℂ) ^ (-92 : ℤ) * ⟨(N i j).1, (N i j).2⟩) i j
      - (2 : ℂ) ^ (-d i) * (2 : ℂ) ^ (-d j) * H.herm i j‖ ≤ c := by
  have cast : ∀ a : ℤ, (2 : ℂ) ^ a = (((2 : ℝ) ^ a : ℝ) : ℂ) := fun a => by push_cast; rfl
  rw [cast (-d i), cast (-d j)]
  refine herm_err _ H.exact (fun i => 2 ^ (-d i)) c (fun i j h => ?_) (fun i => ?_) i j
  · rw [← Complex.ofReal_mul]; exact entry i j h.le
  · have h := entry i i le_rfl
    refine le_trans (le_of_eq_of_le ?_ (Complex.abs_re_le_norm _)) h
    rw [Complex.sub_re, Complex.re_ofReal_mul]
    rfl

/-! ## `_pack_form`, lines 447-524 -/

/-- `SUM_FACTOR = 1 + 2^-30` (`arith/front.py:22`), an exact 64-bit number. -/
noncomputable def SUM_FACTOR : Float64Val :=
  .finite (1 + (2 : ℝ) ^ (-30 : ℤ)) (by
    have e : (1 : ℝ) + 2 ^ (-30 : ℤ) = ((2 ^ 30 + 1 : ℤ) : ℝ) * 2 ^ (-30 : ℤ) := by push_cast; norm_num
    rw [e]; exact isFloat64_dyadic (by norm_num) (by norm_num) (by norm_num))

/-- `UNDERFLOW_FLOOR = 2^-900`. -/
noncomputable def UNDERFLOW_FLOOR : Float64Val := .finite ((2 : ℝ) ^ (-900 : ℤ)) (isFloat64_zpow (by norm_num) (by norm_num))

/-- The number `g = n (cx+1) 2^-92` of lines 489 and 804, a 64-bit number while `n (cx+1) < 2^53`. -/
noncomputable def grid (M : ArithModel) (cx : Bool) (n : ℕ) : Float64Val :=
  lit M ((n * (cx.toNat + 1) : ℕ) * 2 ^ (-92 : ℤ))

private lemma grid_spec (M : ArithModel) (cx : Bool) {n : ℕ} (small : n * (cx.toNat + 1) < 2 ^ 53) :
    (grid M cx n).IsFin ∧ (grid M cx n).val = (n * (cx.toNat + 1) : ℕ) * 2 ^ (-92 : ℤ) ∧
      (grid M cx n).val ≤ 2 ^ (-39 : ℤ) := by
  set m := n * (cx.toNat + 1) with hm
  have rep : IsFloat64 ((m : ℝ) * 2 ^ (-92 : ℤ)) := by
    have h : |(m : ℤ)| ≤ 2 ^ 53 - 1 := by
      rw [abs_of_nonneg (Int.natCast_nonneg _)]
      have : (m : ℤ) < 2 ^ 53 := by exact_mod_cast small
      omega
    simpa using isFloat64_dyadic (e := -92) h (by norm_num) (by norm_num)
  have l := lit_val M (x := (m : ℝ) * 2 ^ (-92 : ℤ)) ((le_abs_self _).trans rep.2 |> fun _ => rep.2)
  unfold grid
  rw [← hm]
  refine ⟨l.1, l.2.trans (rn_of_isFloat64 M rep), ?_⟩
  rw [l.2, rn_of_isFloat64 M rep]
  have : (m : ℝ) ≤ 2 ^ (53 : ℤ) := by exact_mod_cast small.le
  calc (m : ℝ) * 2 ^ (-92 : ℤ) ≤ 2 ^ (53 : ℤ) * 2 ^ (-92 : ℤ) := mul_le_mul_of_nonneg_right this (by positivity)
    _ = 2 ^ (-39 : ℤ) := by rw [← zpow_add₀ two_ne_zero]; norm_num

/-- `_pack_form`, ONE STEP, the loss of one row: lines 483-484 (`inv2 = exact_pow2(-2 d_i)`; only if the matrix was
scaled and losses are given) and lines 489-490. -/
noncomputable def _pack_form (M : ArithModel) (cx : Bool) (n : ℕ) (scaled : Bool) (inv2 : Float64Val)
    (sur : Option Float64Val) : Float64Val :=
  let sur := if scaled then sur.map fun s => M.add_rn (M.mul_rn (M.mul_rn s inv2) SUM_FACTOR) UNDERFLOW_FLOOR else sur
  M.mul_rn (M.add_rn (sur.getD float64Zero) (M.mul_rn (grid M cx n) float64One)) SUM_FACTOR

/-- `s = RN(RN(λ + g) σ)` with `g ≥ 2^-92`: if `s` is finite then so is `λ`, and `s ≥ (1 + 2^-31)(λ + g)`. -/
private lemma last_step (M : ArithModel) {lam g : Float64Val} (hg : g.IsFin) (g0 : (2 : ℝ) ^ (-92 : ℤ) ≤ g.val)
    (lam0 : lam.IsFin → 0 ≤ lam.val)
    (fin : (M.mul_rn (M.add_rn lam g) SUM_FACTOR).IsFin) :
    lam.IsFin ∧ (1 + 2 ^ (-31 : ℤ)) * (lam.val + g.val) ≤ (M.mul_rn (M.add_rn lam g) SUM_FACTOR).val := by
  have sf := (mul_rn_isFin_args M fin).1
  have lf := (add_rn_isFin_args M sf).1
  have l0 := lam0 lf
  have gpos : (0 : ℝ) ≤ g.val := le_trans (by positivity) g0
  have S0 : 0 ≤ lam.val + g.val := add_nonneg l0 gpos
  have low : (1 - u) * (lam.val + g.val) ≤ (M.add_rn lam g).val := by
    rw [add_rn_val M sf]
    exact rn_add_ge M (isFloat64Unbounded_val lf) (isFloat64Unbounded_val hg) S0
  have u0 := one_sub_u_nonneg
  have t0 : 0 ≤ (M.add_rn lam g).val := le_trans (mul_nonneg u0 S0) low
  have sig : SUM_FACTOR.val = 1 + 2 ^ (-30 : ℤ) := rfl
  have sig0 : (0 : ℝ) ≤ 1 + 2 ^ (-30 : ℤ) := by positivity
  have k : (1 : ℝ) + 2 ^ (-31 : ℤ) ≤ (1 - u) ^ 2 * (1 + 2 ^ (-30 : ℤ)) := by rw [u_eq]; norm_num
  have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ (M.add_rn lam g).val * SUM_FACTOR.val := by
    have tlow : (2 : ℝ) ^ (-93 : ℤ) ≤ (M.add_rn lam g).val := by
      refine le_trans ?_ low
      have h2 : (2 : ℝ) ^ (-92 : ℤ) ≤ lam.val + g.val := le_trans g0 (le_add_of_nonneg_left l0)
      have h3 : (1 : ℝ) / 2 ≤ 1 - u := by rw [u_eq]; norm_num
      calc (2 : ℝ) ^ (-93 : ℤ) = 1 / 2 * 2 ^ (-92 : ℤ) := by norm_num
        _ ≤ (1 - u) * (lam.val + g.val) := mul_le_mul h3 h2 (by positivity) u0
    rw [sig]
    calc (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-93 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      _ ≤ (M.add_rn lam g).val := tlow
      _ ≤ (M.add_rn lam g).val * (1 + 2 ^ (-30 : ℤ)) :=
          le_mul_of_one_le_right t0 (le_add_of_nonneg_right (by positivity))
  refine ⟨lf, ?_⟩
  rw [mul_rn_val M fin]
  refine le_trans ?_ (rn_ge_of_normal M normal)
  rw [sig]
  calc (1 + 2 ^ (-31 : ℤ)) * (lam.val + g.val)
      ≤ (1 - u) ^ 2 * (1 + 2 ^ (-30 : ℤ)) * (lam.val + g.val) := mul_le_mul_of_nonneg_right k S0
    _ = (1 - u) * ((1 - u) * (lam.val + g.val) * (1 + 2 ^ (-30 : ℤ))) := by ring
    _ ≤ (1 - u) * ((M.add_rn lam g).val * (1 + 2 ^ (-30 : ℤ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right low sig0) u0

/-- Line 484: the rescaled loss `RN(RN(RN(λ i2) σ) + 2^-900)` is not below `λ i2`, also if the product underflows. -/
private lemma rescaled_ge (M : ArithModel) {lam inv2 : Float64Val}
    (lam0 : lam.IsFin → 0 ≤ lam.val) (i0 : 0 ≤ inv2.val)
    (fin : (M.add_rn (M.mul_rn (M.mul_rn lam inv2) SUM_FACTOR) UNDERFLOW_FLOOR).IsFin) :
    lam.IsFin ∧ lam.val * inv2.val ≤ (M.add_rn (M.mul_rn (M.mul_rn lam inv2) SUM_FACTOR) UNDERFLOW_FLOOR).val := by
  have bf := (add_rn_isFin_args M fin).1
  have af := (mul_rn_isFin_args M bf).1
  have lf := (mul_rn_isFin_args M af).1
  have l0 := lam0 lf
  refine ⟨lf, ?_⟩
  have x0 : 0 ≤ lam.val * inv2.val := mul_nonneg l0 i0
  set x := lam.val * inv2.val with hx
  set a := M.mul_rn lam inv2 with ha
  set b := M.mul_rn a SUM_FACTOR with hb
  have a_val : a.val = M.rn x := by rw [ha, mul_rn_val M af]
  have a0 : 0 ≤ a.val := by rw [a_val]; exact rn_nonneg M x0
  have sig : SUM_FACTOR.val = 1 + 2 ^ (-30 : ℤ) := rfl
  have as0 : 0 ≤ a.val * SUM_FACTOR.val := by rw [sig]; exact mul_nonneg a0 (by positivity)
  have b_val : b.val = M.rn (a.val * SUM_FACTOR.val) := by rw [hb, mul_rn_val M bf]
  have b0 : 0 ≤ b.val := by rw [b_val]; exact rn_nonneg M as0
  have fl : UNDERFLOW_FLOOR.val = 2 ^ (-900 : ℤ) := rfl
  have fl0 : (0 : ℝ) ≤ UNDERFLOW_FLOOR.val := by rw [fl]; positivity
  have c_val : (M.add_rn b UNDERFLOW_FLOOR).val = M.rn (b.val + UNDERFLOW_FLOOR.val) := add_rn_val M fin
  rw [c_val]
  by_cases big : (2 : ℝ) ^ (-1000 : ℤ) ≤ x
  · have u0 := one_sub_u_nonneg
    have xn : (2 : ℝ) ^ (-1022 : ℤ) ≤ x := le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) big
    have h1 : (1 - u) * x ≤ a.val := by rw [a_val]; exact rn_ge_of_normal M xn
    have h1' : (2 : ℝ) ^ (-1022 : ℤ) ≤ a.val * SUM_FACTOR.val := by
      have h2 : (1 : ℝ) / 2 ≤ 1 - u := by rw [u_eq]; norm_num
      have h3 : (2 : ℝ) ^ (-1001 : ℤ) ≤ a.val := by
        refine le_trans ?_ h1
        calc (2 : ℝ) ^ (-1001 : ℤ) = 1 / 2 * 2 ^ (-1000 : ℤ) := by
              rw [show (-1000 : ℤ) = -1001 + 1 by norm_num, zpow_add_one₀ two_ne_zero]; ring
          _ ≤ (1 - u) * x := mul_le_mul h2 big (by positivity) u0
      rw [sig]
      calc (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-1001 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        _ ≤ a.val := h3
        _ ≤ a.val * (1 + 2 ^ (-30 : ℤ)) := le_mul_of_one_le_right a0 (le_add_of_nonneg_right (by positivity))
    have h4 : (1 - u) * (a.val * SUM_FACTOR.val) ≤ b.val := by rw [b_val]; exact rn_ge_of_normal M h1'
    have h5 : (1 - u) * (b.val + UNDERFLOW_FLOOR.val) ≤ M.rn (b.val + UNDERFLOW_FLOOR.val) :=
      rn_add_ge M (isFloat64Unbounded_val bf) (isFloat64Unbounded_val trivial) (add_nonneg b0 fl0)
    have k : (1 : ℝ) ≤ (1 - u) ^ 3 * (1 + 2 ^ (-30 : ℤ)) := by rw [u_eq]; norm_num
    calc x ≤ (1 - u) ^ 3 * (1 + 2 ^ (-30 : ℤ)) * x := le_mul_of_one_le_left x0 k
      _ = (1 - u) * ((1 - u) * (((1 - u) * x) * SUM_FACTOR.val)) := by rw [sig]; ring
      _ ≤ (1 - u) * ((1 - u) * (a.val * SUM_FACTOR.val)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 ?_) u0) u0
          rw [sig]; positivity
      _ ≤ (1 - u) * b.val := mul_le_mul_of_nonneg_left h4 u0
      _ ≤ (1 - u) * (b.val + UNDERFLOW_FLOOR.val) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right fl0) u0
      _ ≤ M.rn (b.val + UNDERFLOW_FLOOR.val) := h5
  · push Not at big
    have h6 : UNDERFLOW_FLOOR.val ≤ M.rn (b.val + UNDERFLOW_FLOOR.val) :=
      le_rn_of_le M (isFloat64Unbounded_val trivial) (le_add_of_nonneg_left b0)
    refine le_trans big.le (le_trans ?_ h6)
    rw [fl]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- Page, `_pack_form`, the step (conclusions 1, 2 and 4). `A` is the Hermitian matrix of the lower triangle of the
input pairs `H + L`, `f` the given exponents (0 if not given), `λ` the given losses (0 if not given), `d` the exponents
added here. `scaled` is the test of line 481.

Visible hypotheses, each with its supplier:
* `d_up`: with `e` given the added exponents are `≥ 0` (lines 468, 480: `_candidate_units` only raises);
* `scale`: `scale_pow2` (`front.md`, and `kernels/front_kernels.md`; glue, no Lean of the Python function): without
  report `2 |d_i| ≤ 900`, and each part of each word of the lower triangle is scaled exactly or loses at most
  `2^-1075`, so each part of `hi + lo` loses at most `2^-1074`;
* `inv`: `exact_pow2` (`arith/residue_product.py:546`): it returns `2^(-2 d_i)` exactly;
* `pack`: `pack_rows` (`elimination/kernels/factor.md`): each part of `N` is within 1 of the scaled pair times `2^92`;
  for a real matrix no imaginary part is stored;
* `small`: `n (cx+1) < 2^53` (memory, page);
* `lam0`: `λ_i ≥ 0` or not a number (caller, `numeric.py:341`).

Concludes: without a given loss all `s_i` are finite; if all losses `s_i` are finite, then
`S ≤ F (A - diag (λ + slack)) F` with `slack = 2^-1073` if `e` is given and 0 else; without a given loss `0 < s_i ≤ g (1 + 2^-29)`; in general `s_i > λ_i 4^(-d_i)`. -/
theorem _pack_form.contract (M : ArithModel) (k : Kind) (cx : Bool) (cx_eq : cx = true ↔ k = .complex) {n : ℕ}
    (H : PairMat k n n) (ids : Fin n → ℕ) (f : Option (Fin n → ℤ)) (d : Fin n → ℤ) (scaled : Bool)
    (scaled_eq : scaled = true ↔ f = none ∨ ∃ i, d i ≠ 0) (H' : PairMat k n n) (inv2 : Fin n → Float64Val)
    (sur : Option (Fin n → Float64Val)) (N : Fin n → Fin n → ℤ × ℤ)
    (small : n * (cx.toNat + 1) < 2 ^ 53)
    (lam0 : ∀ lam ∈ sur, ∀ i, (lam i).IsFin → 0 ≤ (lam i).val)
    (d_up : f.isSome → ∀ i, 0 ≤ d i)
    (unscaled : scaled = false → H' = H)
    (scale : scaled = true → (∀ i, |2 * d i| ≤ 900) ∧ ∀ i j, j ≤ i →
      |(H' i j).val.re - (H i j).val.re * 2 ^ (-d i) * 2 ^ (-d j)| ≤ 2 ^ (-1074 : ℤ) ∧
      |(H' i j).val.im - (H i j).val.im * 2 ^ (-d i) * 2 ^ (-d j)| ≤ 2 ^ (-1074 : ℤ))
    (inv : scaled = true → ∀ i, (inv2 i).IsFin ∧ (inv2 i).val = 2 ^ (-d i) * 2 ^ (-d i))
    (pack : ∀ i j, j ≤ i → |((N i j).1 : ℝ) - (H' i j).val.re * 2 ^ (92 : ℤ)| ≤ 1 ∧
      |((N i j).2 : ℝ) - (H' i j).val.im * 2 ^ (92 : ℤ)| ≤ 1 ∧ (k = .real → (N i j).2 = 0)) :
    let s := fun i => _pack_form M cx n scaled (inv2 i) (sur.map fun lam => lam i)
    let lam : Fin n → ℝ := fun i => match sur with | some l => (l i).val | none => 0
    let fe : Fin n → ℤ := fun i => match f with | some f => f i | none => 0
    let S : Cells.StoredForm n := ⟨ids, N, fun i => fe i + d i, s⟩
    let F : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun i => (2 : ℂ) ^ fe i
    let slack : ℝ := if f.isSome then 2 ^ (-1073 : ℤ) else 0
    (sur = none → ∀ i, (s i).IsFin) ∧
    ((∀ i, (s i).IsFin) →
      (F * (H.herm - Matrix.diagonal fun i => ((lam i + slack : ℝ) : ℂ)) * F - S.value).PosSemidef ∧
      (∀ i, sur = none → 0 < (s i).val ∧
        (s i).val ≤ (n * (cx.toNat + 1) : ℕ) * 2 ^ (-92 : ℤ) * (1 + 2 ^ (-29 : ℤ))) ∧
      (∀ i, sur.isSome → lam i * (2 ^ (-d i) * 2 ^ (-d i)) < (s i).val)) := by
  intro s lam fe S F slack
  set m := n * (cx.toNat + 1) with hm
  have finite : sur = none → ∀ i, (s i).IsFin := by
    intro none_given i
    obtain ⟨gf, gv, gtop⟩ := grid_spec M cx small
    have grep : IsFloat64 (grid M cx n).val := by
      rw [gv, ← hm]
      have h : |(m : ℤ)| ≤ 2 ^ 53 - 1 := by
        rw [abs_of_nonneg (Int.natCast_nonneg _)]
        have : (m : ℤ) < 2 ^ 53 := by exact_mod_cast small
        omega
      simpa using isFloat64_dyadic (e := -92) h (by norm_num) (by norm_num)
    have g0 : 0 ≤ (grid M cx n).val := by rw [gv]; positivity
    have one : (grid M cx n).val * float64One.val = (grid M cx n).val := by rw [val_float64One, mul_one]
    have gmul : (M.mul_rn (grid M cx n) float64One).IsFin := (mul_rn_isFin_iff M).2
      ⟨gf, trivial, by rw [one, rn_of_isFloat64 M grep]; exact grep.2⟩
    have gval : (M.mul_rn (grid M cx n) float64One).val = (grid M cx n).val := by
      rw [mul_rn_val M gmul, one, rn_of_isFloat64 M grep]
    have sumv : float64Zero.val + (M.mul_rn (grid M cx n) float64One).val = (grid M cx n).val := by
      rw [val_float64Zero, zero_add, gval]
    have af : (M.add_rn float64Zero (M.mul_rn (grid M cx n) float64One)).IsFin := (add_rn_isFin_iff M).2
      ⟨isFin_float64Zero, gmul, by rw [sumv, rn_of_isFloat64 M grep]; exact grep.2⟩
    have av : (M.add_rn float64Zero (M.mul_rn (grid M cx n) float64One)).val = (grid M cx n).val := by
      rw [add_rn_val M af, sumv, rn_of_isFloat64 M grep]
    have prod : (grid M cx n).val * SUM_FACTOR.val ≤ 2 ^ (-38 : ℤ) := by
      have sig : SUM_FACTOR.val ≤ 2 := by
        change (1 : ℝ) + 2 ^ (-30 : ℤ) ≤ 2
        norm_num
      have sig0 : 0 ≤ SUM_FACTOR.val := by
        change (0 : ℝ) ≤ 1 + 2 ^ (-30 : ℤ)
        positivity
      refine (mul_le_mul gtop sig sig0 (by positivity)).trans (le_of_eq ?_)
      norm_num
    have prod0 : 0 ≤ (grid M cx n).val * SUM_FACTOR.val :=
      mul_nonneg g0 (show (0 : ℝ) ≤ 1 + 2 ^ (-30 : ℤ) by positivity)
    have value : s i = M.mul_rn (M.add_rn float64Zero (M.mul_rn (grid M cx n) float64One)) SUM_FACTOR := by
      simp only [s, _pack_form, none_given, Option.map_none, ite_self, Option.getD_none]
    rw [value]
    refine (mul_rn_isFin_iff M).2 ⟨af, trivial, ?_⟩
    rw [av, abs_of_nonneg (rn_nonneg M prod0)]
    exact (rn_le_of_le M (isFloat64Unbounded_zpow (by norm_num)) prod).trans
      (two_zpow_le_omegaMax (by norm_num))
  refine ⟨finite, fun fins => ?_⟩
  have key : ∀ i : Fin n, 0 < (s i).val ∧ (sur = none → (s i).val ≤ (m : ℝ) * 2 ^ (-92 : ℤ) * (1 + 2 ^ (-29 : ℤ))) ∧
      (sur.isSome → lam i * (2 ^ (-d i) * 2 ^ (-d i)) < (s i).val) ∧
      (lam i + slack) * 2 ^ (-d i) * 2 ^ (-d i) + m * (2 ^ (-92 : ℤ) + 2 ^ (-1074 : ℤ)) ≤ (s i).val := by
    intro i
    have m1 : 1 ≤ m := by
      have : 0 < n := Fin.pos i
      have : 0 < cx.toNat + 1 := by omega
      exact Nat.mul_pos ‹0 < n› this
    have mR : (1 : ℝ) ≤ m := by exact_mod_cast m1
    have m0 : (0 : ℝ) < m := by linarith
    obtain ⟨gf, gv, gtop⟩ := grid_spec M cx small
    rw [← hm] at gv
    have grep : IsFloat64 (grid M cx n).val := by
      rw [gv]
      have h : |(m : ℤ)| ≤ 2 ^ 53 - 1 := by
        rw [abs_of_nonneg (Int.natCast_nonneg _)]
        have : (m : ℤ) < 2 ^ 53 := by exact_mod_cast small
        omega
      simpa using isFloat64_dyadic (e := -92) h (by norm_num) (by norm_num)
    have one : (grid M cx n).val * float64One.val = (grid M cx n).val := by rw [val_float64One, mul_one]
    have gmul : (M.mul_rn (grid M cx n) float64One).IsFin := (mul_rn_isFin_iff M).2
      ⟨gf, trivial, by rw [one, rn_of_isFloat64 M grep]; exact grep.2⟩
    have gval : (M.mul_rn (grid M cx n) float64One).val = m * 2 ^ (-92 : ℤ) := by
      rw [mul_rn_val M gmul, one, rn_of_isFloat64 M grep, gv]
    set w := M.mul_rn (grid M cx n) float64One with hw
    have w0 : (2 : ℝ) ^ (-92 : ℤ) ≤ w.val := by
      rw [gval]; exact le_mul_of_one_le_left (by positivity) mR
    have gap : (m : ℝ) * 2 ^ (-1074 : ℤ) + 2 ^ (-1073 : ℤ) ≤ 2 ^ (-31 : ℤ) * w.val := by
      rw [gval]
      have h1 : (2 : ℝ) ^ (-1073 : ℤ) ≤ m * 2 ^ (-1073 : ℤ) := le_mul_of_one_le_left (by positivity) mR
      have h2 : (2 : ℝ) ^ (-1074 : ℤ) + 2 ^ (-1073 : ℤ) ≤ 2 ^ (-31 : ℤ) * 2 ^ (-92 : ℤ) := by
        rw [← zpow_add₀ two_ne_zero]; exact two_powers (by norm_num) (by norm_num)
      have h3 := mul_le_mul_of_nonneg_left h2 m0.le
      nlinarith [h1, h3]
    have slack0 : 0 ≤ slack := by simp only [slack]; split <;> positivity
    have slack_top : slack * (2 ^ (-d i) * 2 ^ (-d i)) ≤ 2 ^ (-1073 : ℤ) := by
      by_cases hf : f.isSome
      · have d0 := d_up hf i
        have h1 : (2 : ℝ) ^ (-d i) ≤ 1 := by
          calc (2 : ℝ) ^ (-d i) ≤ 2 ^ (0 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
            _ = 1 := zpow_zero _
        have h2 : (2 : ℝ) ^ (-d i) * 2 ^ (-d i) ≤ 1 := mul_le_one₀ h1 (by positivity) h1
        simp only [slack, if_pos hf]
        exact mul_le_of_le_one_right (by positivity) h2
      · simp only [slack, if_neg hf, zero_mul]; positivity
    set lam' : Float64Val := (if scaled then (sur.map fun l => l i).map fun x =>
        M.add_rn (M.mul_rn (M.mul_rn x (inv2 i)) SUM_FACTOR) UNDERFLOW_FLOOR
      else sur.map fun l => l i).getD float64Zero with hlam'
    have sval : s i = M.mul_rn (M.add_rn lam' w) SUM_FACTOR := rfl
    have fin := fins i
    rw [sval] at fin ⊢
    have lam'0 : lam'.IsFin → 0 ≤ lam'.val := by
      intro h
      rcases hs : sur with _ | l
      · have e : lam' = float64Zero := by simp [hlam', hs]
        rw [e, val_float64Zero]
      · cases hc : scaled
        · have e : lam' = l i := by simp [hlam', hs, hc]
          rw [e] at h ⊢
          exact lam0 l (by simp [hs]) i h
        · have e : lam' = M.add_rn (M.mul_rn (M.mul_rn (l i) (inv2 i)) SUM_FACTOR) UNDERFLOW_FLOOR := by
            simp [hlam', hs, hc]
          rw [e] at h ⊢
          have i0 : 0 ≤ (inv2 i).val := by rw [(inv hc i).2]; positivity
          obtain ⟨lf, le⟩ := rescaled_ge M (lam0 l (by simp [hs]) i) i0 h
          exact le_trans (mul_nonneg (lam0 l (by simp [hs]) i lf) i0) le
    obtain ⟨lf, low⟩ := last_step M (lam := lam') (g := w) gmul w0 lam'0 fin
    have l'0 := lam'0 lf
    have wpos : 0 < w.val := lt_of_lt_of_le (by positivity) w0
    -- the loss that is left after the rescaling
    have kept : lam i * (2 ^ (-d i) * 2 ^ (-d i)) ≤ lam'.val := by
      rcases hs : sur with _ | l
      · simp only [lam, hs, zero_mul]; exact l'0
      · have e1 : lam i = (l i).val := by simp [lam, hs]
        rw [e1]
        cases hc : scaled
        · have e : lam' = l i := by simp [hlam', hs, hc]
          have d0 : d i = 0 := by
            by_contra h
            have := scaled_eq.2 (Or.inr ⟨i, h⟩)
            rw [hc] at this; exact Bool.false_ne_true this
          rw [e, d0]; simp
        · have e : lam' = M.add_rn (M.mul_rn (M.mul_rn (l i) (inv2 i)) SUM_FACTOR) UNDERFLOW_FLOOR := by
            simp [hlam', hs, hc]
          have i0 : 0 ≤ (inv2 i).val := by rw [(inv hc i).2]; positivity
          rw [e] at lf ⊢
          rw [← (inv hc i).2]
          exact (rescaled_ge M (lam0 l (by simp [hs]) i) i0 lf).2
    set sv := (M.mul_rn (M.add_rn lam' w) SUM_FACTOR).val
    have low' : lam'.val + w.val + 2 ^ (-31 : ℤ) * w.val ≤ sv := by
      refine le_trans ?_ low
      have h1 : 0 ≤ (2 : ℝ) ^ (-31 : ℤ) * lam'.val := mul_nonneg (by positivity) l'0
      nlinarith [h1]
    have pos31 : (0 : ℝ) < 2 ^ (-31 : ℤ) * w.val := mul_pos (by positivity) wpos
    refine ⟨by linarith, fun h => ?_, fun _ => by linarith, ?_⟩
    · have e : lam' = float64Zero := by simp [hlam', h]
      have sf := (mul_rn_isFin_args M fin).1
      have tval : (M.add_rn lam' w).val = w.val := by
        rw [add_rn_val M sf, e, val_float64Zero, zero_add]
        rw [gval]
        exact rn_of_isFloat64 M (gv ▸ grep)
      have sig : SUM_FACTOR.val = 1 + 2 ^ (-30 : ℤ) := rfl
      have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ (M.add_rn lam' w).val * SUM_FACTOR.val := by
        rw [tval, sig]
        calc (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-92 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
          _ ≤ w.val := w0
          _ ≤ w.val * (1 + 2 ^ (-30 : ℤ)) := le_mul_of_one_le_right wpos.le (le_add_of_nonneg_right (by positivity))
      have top : sv ≤ (1 + u) * (w.val * (1 + 2 ^ (-30 : ℤ))) := by
        simp only [sv]
        rw [mul_rn_val M fin]
        refine le_trans (rn_le_of_normal M normal) ?_
        rw [tval, sig]
      have k : (1 + u) * (1 + 2 ^ (-30 : ℤ)) ≤ 1 + 2 ^ (-29 : ℤ) := by rw [u_eq]; norm_num
      calc sv ≤ (1 + u) * (w.val * (1 + 2 ^ (-30 : ℤ))) := top
        _ = w.val * ((1 + u) * (1 + 2 ^ (-30 : ℤ))) := by ring
        _ ≤ w.val * (1 + 2 ^ (-29 : ℤ)) := mul_le_mul_of_nonneg_left k wpos.le
        _ = (m : ℝ) * 2 ^ (-92 : ℤ) * (1 + 2 ^ (-29 : ℤ)) := by rw [gval]
    · have e1 : (lam i + slack) * 2 ^ (-d i) * 2 ^ (-d i)
          = lam i * (2 ^ (-d i) * 2 ^ (-d i)) + slack * (2 ^ (-d i) * 2 ^ (-d i)) := by ring
      have e2 : (m : ℝ) * (2 ^ (-92 : ℤ) + 2 ^ (-1074 : ℤ)) = w.val + m * 2 ^ (-1074 : ℤ) := by rw [gval]; ring
      rw [e1, e2]
      linarith
  refine ⟨?_, fun i h => ⟨(key i).1, (key i).2.1 h⟩, fun i => (key i).2.2.1⟩
  have parts : ∀ i j, j ≤ i →
      |(H' i j).val.re - (H i j).val.re * 2 ^ (-d i) * 2 ^ (-d j)| ≤ 2 ^ (-1074 : ℤ) ∧
      |(H' i j).val.im - (H i j).val.im * 2 ^ (-d i) * 2 ^ (-d j)| ≤ 2 ^ (-1074 : ℤ) := by
    intro i j h
    cases hc : scaled
    · have d0 : ∀ i, d i = 0 := fun i => by
        by_contra h
        have := scaled_eq.2 (Or.inr ⟨i, h⟩)
        rw [hc] at this; exact Bool.false_ne_true this
      rw [unscaled hc, d0 i, d0 j]
      simp only [neg_zero, zpow_zero, mul_one, sub_self, abs_zero]
      exact ⟨by positivity, by positivity⟩
    · exact (scale hc).2 i j h
  set c : ℝ := (cx.toNat + 1 : ℕ) * (2 ^ (-92 : ℤ) + 2 ^ (-1074 : ℤ)) with hc
  have entry : ∀ i j, j ≤ i → ‖(2 : ℂ) ^ (-92 : ℤ) * (⟨(N i j).1, (N i j).2⟩ : ℂ)
      - ((2 ^ (-d i) * 2 ^ (-d j) : ℝ) : ℂ) * (H i j).val‖ ≤ c := by
    intro i j h
    obtain ⟨p1, p2, p3⟩ := pack i j h
    obtain ⟨q1, q2⟩ := parts i j h
    refine stored_entry k cx cx_eq (H i j) _ _ _ p3 (part_err _ _ _ _ p1 ?_) (part_err _ _ _ _ p2 ?_)
    · refine le_of_eq_of_le (congrArg abs ?_) q1; ring
    · refine le_of_eq_of_le (congrArg abs ?_) q2; ring
  have err := stored_err H d c N entry
  refine form_below S H.herm H.herm_isHermitian fe d (fun _ => rfl) (fun i => lam i + slack) c err (fun i => ?_)
  refine le_of_eq_of_le ?_ (key i).2.2.2
  rw [hc, hm]
  push_cast
  ring

/-- The assumptions of `_pack_form.contract` can hold together: one real row, matrix 0, `e = 0`, loss 0. -/
example (M : ArithModel) := _pack_form.contract M .real false (by simp) (n := 1)
  (fun _ _ => ⟨float64Zero, float64Zero⟩) (fun _ => 0) (some fun _ => 0) (fun _ => 0) false (by simp)
  (fun _ _ => ⟨float64Zero, float64Zero⟩) (fun _ => float64One) (some fun _ => float64Zero) (fun _ _ => (0, 0))
  (by norm_num) (fun lam h i _ => by cases h; exact le_of_eq val_float64Zero.symm) (fun _ _ => le_rfl)
  (fun _ => rfl) (by simp) (by simp) (fun i j _ => by simp [PairOf.val, NumOf.val, val_float64Zero])

/-! ## `form_from_pieces`, lines 709-860 -/

/-- `form_from_pieces`, ONE STEP, the loss of one row. `cards` are, card by card, the losses that the pieces of this
card give for the row, in the order of the loop (line 749); `P` is the number of pieces. Lines 750-753: the sum on each
card, `reduce_sum` over the cards (a sum in an order that is not fixed) and the factor `1 + (P + G + 2) 2^-51`. -/
noncomputable def form_from_pieces.losses (M : ArithModel) {G : ℕ} (P : ℕ) (cards : Fin G → List Float64Val) :
    Prog Float64Val :=
  (Assume.torch.sum M fun g => (cards g).foldl M.add_rn float64Zero) >>= fun t =>
    pure (M.mul_rn t (lit M (1 + (P + G + 2 : ℕ) * 2 ^ (-51 : ℤ))))

/-- `form_from_pieces`, lines 801 and 804: the stored loss `s` of one row, from `Λ'` and
`inv2 = exact_pow2(-2 e)`. -/
noncomputable def form_from_pieces.stored (M : ArithModel) (cx : Bool) (n : ℕ) (lam inv2 : Float64Val) : Float64Val :=
  M.mul_rn (M.add_rn (M.add_rn (grid M cx n) (M.mul_rn lam inv2)) UNDERFLOW_FLOOR) SUM_FACTOR

/-- Line 804 with `g = m 2^-92`: if `s` is finite, it is not below `g + Λ' i2 + m 2^-1074`. -/
private lemma stored_ge (M : ArithModel) {lam inv2 g : Float64Val} (gf : g.IsFin) {m : ℕ} (m1 : 1 ≤ m)
    (gm : g.val = m * 2 ^ (-92 : ℤ)) (l0 : 0 ≤ lam.val) (i0 : 0 ≤ inv2.val)
    (fin : (M.mul_rn (M.add_rn (M.add_rn g (M.mul_rn lam inv2)) UNDERFLOW_FLOOR) SUM_FACTOR).IsFin) :
    lam.val * inv2.val + g.val + m * 2 ^ (-1074 : ℤ)
      ≤ (M.mul_rn (M.add_rn (M.add_rn g (M.mul_rn lam inv2)) UNDERFLOW_FLOOR) SUM_FACTOR).val := by
  have cf := (mul_rn_isFin_args M fin).1
  have bf := (add_rn_isFin_args M cf).1
  have af := (add_rn_isFin_args M bf).2
  have mR : (1 : ℝ) ≤ m := by exact_mod_cast m1
  have u0 := one_sub_u_nonneg
  have x0 : 0 ≤ lam.val * inv2.val := mul_nonneg l0 i0
  set x := lam.val * inv2.val with hx
  set a := M.mul_rn lam inv2 with ha
  set b := M.add_rn g a with hb
  set c := M.add_rn b UNDERFLOW_FLOOR with hc
  have a_val : a.val = M.rn x := by rw [ha, mul_rn_val M af]
  have a0 : 0 ≤ a.val := by rw [a_val]; exact rn_nonneg M x0
  have g92 : (2 : ℝ) ^ (-92 : ℤ) ≤ g.val := by rw [gm]; exact le_mul_of_one_le_left (by positivity) mR
  have g0 : 0 ≤ g.val := le_trans (by positivity) g92
  have h2 : (1 : ℝ) / 2 ≤ 1 - u := by rw [u_eq]; norm_num
  have b_low : (1 - u) * (g.val + a.val) ≤ b.val := by
    rw [hb, add_rn_val M bf]
    exact rn_add_ge M (isFloat64Unbounded_val gf) (isFloat64Unbounded_val af) (add_nonneg g0 a0)
  have b0 : 0 ≤ b.val := le_trans (mul_nonneg u0 (add_nonneg g0 a0)) b_low
  have fl : UNDERFLOW_FLOOR.val = 2 ^ (-900 : ℤ) := rfl
  have fl0 : (0 : ℝ) ≤ UNDERFLOW_FLOOR.val := by rw [fl]; positivity
  have c_low : (1 - u) * b.val ≤ c.val := by
    refine le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right fl0) u0) ?_
    rw [hc, add_rn_val M cf]
    exact rn_add_ge M (isFloat64Unbounded_val bf) (isFloat64Unbounded_val trivial) (add_nonneg b0 fl0)
  have c0 : 0 ≤ c.val := le_trans (mul_nonneg u0 b0) c_low
  have sig : SUM_FACTOR.val = 1 + 2 ^ (-30 : ℤ) := rfl
  have sig0 : (0 : ℝ) ≤ 1 + 2 ^ (-30 : ℤ) := by positivity
  have c_big : (2 : ℝ) ^ (-94 : ℤ) ≤ c.val := by
    refine le_trans ?_ c_low
    have h3 : (2 : ℝ) ^ (-93 : ℤ) ≤ b.val := by
      refine le_trans ?_ b_low
      calc (2 : ℝ) ^ (-93 : ℤ) = 1 / 2 * 2 ^ (-92 : ℤ) := by norm_num
        _ ≤ (1 - u) * (g.val + a.val) := mul_le_mul h2 (le_trans g92 (le_add_of_nonneg_right a0)) (by positivity) u0
    calc (2 : ℝ) ^ (-94 : ℤ) = 1 / 2 * 2 ^ (-93 : ℤ) := by norm_num
      _ ≤ (1 - u) * b.val := mul_le_mul h2 h3 (by positivity) u0
  have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ c.val * SUM_FACTOR.val := by
    rw [sig]
    calc (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-94 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      _ ≤ c.val := c_big
      _ ≤ c.val * (1 + 2 ^ (-30 : ℤ)) := le_mul_of_one_le_right c0 (le_add_of_nonneg_right (by positivity))
  have s_low : (1 - u) ^ 3 * (1 + 2 ^ (-30 : ℤ)) * (g.val + a.val) ≤ (M.mul_rn c SUM_FACTOR).val := by
    rw [mul_rn_val M fin]
    refine le_trans ?_ (rn_ge_of_normal M normal)
    rw [sig]
    calc (1 - u) ^ 3 * (1 + 2 ^ (-30 : ℤ)) * (g.val + a.val)
        = (1 - u) * (((1 - u) * ((1 - u) * (g.val + a.val))) * (1 + 2 ^ (-30 : ℤ))) := by ring
      _ ≤ (1 - u) * (c.val * (1 + 2 ^ (-30 : ℤ))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ sig0) u0
          exact le_trans (mul_le_mul_of_nonneg_left b_low u0) c_low
  have gap : (m : ℝ) * 2 ^ (-1074 : ℤ) + 2 ^ (-1000 : ℤ) ≤ 2 ^ (-31 : ℤ) * g.val := by
    rw [gm]
    have h1 : (2 : ℝ) ^ (-1000 : ℤ) ≤ m * 2 ^ (-1000 : ℤ) := le_mul_of_one_le_left (by positivity) mR
    have h3 : (2 : ℝ) ^ (-1074 : ℤ) + 2 ^ (-1000 : ℤ) ≤ 2 ^ (-31 : ℤ) * 2 ^ (-92 : ℤ) := by
      rw [← zpow_add₀ two_ne_zero]; exact two_powers (by norm_num) (by norm_num)
    have h4 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ m by positivity)
    nlinarith [h1, h4]
  have p31 : (0 : ℝ) ≤ 2 ^ (-31 : ℤ) := by positivity
  by_cases big : (2 : ℝ) ^ (-1000 : ℤ) ≤ x
  · have xn : (2 : ℝ) ^ (-1022 : ℤ) ≤ x := le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) big
    have h1 : (1 - u) * x ≤ a.val := by rw [a_val]; exact rn_ge_of_normal M xn
    have k : (1 : ℝ) + 2 ^ (-31 : ℤ) ≤ (1 - u) ^ 4 * (1 + 2 ^ (-30 : ℤ)) := by rw [u_eq]; norm_num
    have h3 : (1 - u) * (g.val + x) ≤ g.val + a.val := by
      have h4 : (1 - u) * g.val ≤ g.val := mul_le_of_le_one_left g0 one_sub_u_le_one
      linarith
    have h5 : (1 + 2 ^ (-31 : ℤ)) * (g.val + x) ≤ (M.mul_rn c SUM_FACTOR).val := by
      refine le_trans ?_ s_low
      calc (1 + 2 ^ (-31 : ℤ)) * (g.val + x)
          ≤ (1 - u) ^ 4 * (1 + 2 ^ (-30 : ℤ)) * (g.val + x) := mul_le_mul_of_nonneg_right k (add_nonneg g0 x0)
        _ = (1 - u) ^ 3 * (1 + 2 ^ (-30 : ℤ)) * ((1 - u) * (g.val + x)) := by ring
        _ ≤ (1 - u) ^ 3 * (1 + 2 ^ (-30 : ℤ)) * (g.val + a.val) :=
            mul_le_mul_of_nonneg_left h3 (mul_nonneg (pow_nonneg u0 _) sig0)
    have h6 : (0 : ℝ) ≤ 2 ^ (-31 : ℤ) * x := mul_nonneg p31 x0
    have h7 : (0 : ℝ) ≤ 2 ^ (-1000 : ℤ) := by positivity
    nlinarith [h5, h6, h7, gap]
  · push Not at big
    have k : (1 : ℝ) + 2 ^ (-31 : ℤ) ≤ (1 - u) ^ 3 * (1 + 2 ^ (-30 : ℤ)) := by rw [u_eq]; norm_num
    have h5 : (1 + 2 ^ (-31 : ℤ)) * g.val ≤ (M.mul_rn c SUM_FACTOR).val := by
      refine le_trans ?_ s_low
      exact mul_le_mul k (le_add_of_nonneg_right a0) g0 (mul_nonneg (pow_nonneg u0 _) sig0)
    nlinarith [h5, gap, big]

theorem form_from_pieces.exists_losses (M : ArithModel) {G : ℕ} (P : ℕ) (cards : Fin G → List Float64Val) :
    ∃ r, r ∈ form_from_pieces.losses M P cards :=
  Prog.exists_bind (Assume.torch.exists_sum M _) fun _ _ => Prog.exists_pure _

/-- A rounded sum from left to right of numbers `≥ 0` with a result below `2^-1022` is exact. -/
private lemma fold_small (M : ArithModel) (l : List Float64Val) (nn : ∀ v ∈ l, NonNegOrInf v) :
    NonNegOrInf (l.foldl M.add_rn float64Zero) ∧
    ((l.foldl M.add_rn float64Zero).IsFin → (l.foldl M.add_rn float64Zero).val < 2 ^ (-1022 : ℤ) →
      (l.foldl M.add_rn float64Zero).val = (l.map Float64Val.val).sum) := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨nonNegOrInf_zero, fun _ _ => by simp [val_float64Zero]⟩
  | append_singleton l y ih =>
    have h := ih fun v hv => nn v (List.mem_append_left _ hv)
    have hy := nn y (by simp)
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    refine ⟨nonNegOrInf_add_rn M h.1 hy, fun fin small => ?_⟩
    have args := add_rn_isFin_args M fin
    have p0 := h.1.2 args.1
    have y0 := hy.2 args.2
    have e := Common.add_rn_small M fin p0 y0 small
    rw [e, h.2 args.1 (by linarith)]

/-- Page, `form_from_pieces`, the loss `Λ'` (lines 750-753). `cards g` are the numbers added for the row on card `g`.
Assumes: each is `≥ 0` (test 748; `+∞` passes); together at most `2 P` of them (glue: each piece gives at most one
vector for the rows and one for the columns); `P + G + 2 ≤ 2^50` (memory). Concludes: `Λ'` is never negative; if it is
finite, all added numbers are, and it is not below their exact sum `Λ`. -/
theorem form_from_pieces.losses_contract (M : ArithModel) {G P : ℕ} (small : P + G + 2 ≤ 2 ^ 50)
    {cards : Fin G → List Float64Val} (entries : ∀ g, ∀ v ∈ cards g, NonNegOrInf v)
    (count : ∑ g, (cards g).length ≤ 2 * P) {lam : Float64Val} (run : lam ∈ form_from_pieces.losses M P cards) :
    NonNegOrInf lam ∧
    (lam.IsFin → (∀ g, ∀ v ∈ cards g, v.IsFin) ∧ ∑ g, ((cards g).map Float64Val.val).sum ≤ lam.val) := by
  obtain ⟨t, ht, rfl⟩ := Prog.mem_bind.1 run
  set c : Fin G → Float64Val := fun g => (cards g).foldl M.add_rn float64Zero with hcdef
  have cn : ∀ g, NonNegOrInf (c g) := fun g => (fold_small M (cards g) (entries g)).1
  obtain ⟨tn, tlow⟩ := Assume.torch.sum_lower M ht cn
  set K : ℕ := P + G + 2 with hK
  have Frep : IsFloat64 (1 + (K : ℕ) * 2 ^ (-51 : ℤ)) := by
    have e : (1 : ℝ) + (K : ℕ) * 2 ^ (-51 : ℤ) = ((2 ^ 51 + (K : ℤ) : ℤ) : ℝ) * 2 ^ (-51 : ℤ) := by
      have c1 : (2 : ℝ) ^ (51 : ℕ) * 2 ^ (-51 : ℤ) = 1 := by norm_num
      push_cast
      linear_combination -c1
    rw [e]
    refine isFloat64_dyadic ?_ (by norm_num) (by norm_num)
    rw [abs_of_nonneg (by positivity)]
    have : (K : ℤ) ≤ 2 ^ 50 := by exact_mod_cast small
    omega
  set F : Float64Val := lit M (1 + (K : ℕ) * 2 ^ (-51 : ℤ)) with hF
  have Fs := lit_val M (x := 1 + (K : ℕ) * 2 ^ (-51 : ℤ)) Frep.2
  have Fval : F.val = 1 + (K : ℕ) * 2 ^ (-51 : ℤ) := Fs.2.trans (rn_of_isFloat64 M Frep)
  have F1 : 1 ≤ F.val := by rw [Fval]; exact le_add_of_nonneg_right (by positivity)
  have F0 : 0 ≤ F.val := le_trans zero_le_one F1
  have Fn : NonNegOrInf F := nonNegOrInf_of_fin Fs.1 F0
  refine ⟨nonNegOrInf_mul_rn M tn Fn, fun fin => ?_⟩
  have tf := (mul_rn_isFin_args M fin).1
  have t0 := tn.2 tf
  obtain ⟨cf, low⟩ := tlow tf
  have each : ∀ g, (∀ v ∈ cards g, v.IsFin) := fun g v hv =>
    (foldl_add_rn_isFin_args M (cards g) id float64Zero (cf g)).2 v hv
  refine ⟨each, ?_⟩
  set X : Fin G → ℝ := fun g => ((cards g).map Float64Val.val).sum with hX
  change ∑ g, X g ≤ (M.mul_rn t F).val
  have X0 : ∀ g, 0 ≤ X g := fun g => List.sum_nonneg fun x hx => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
    exact (entries g v hv).2 (each g v hv)
  have S0 : 0 ≤ ∑ g, X g := Finset.sum_nonneg fun g _ => X0 g
  have u0 := one_sub_u_nonneg
  rw [mul_rn_val M fin]
  have p0 : 0 ≤ t.val * F.val := mul_nonneg t0 F0
  by_cases big : (2 : ℝ) ^ (-1022 : ℤ) ≤ t.val * F.val
  · refine le_trans ?_ (rn_ge_of_normal M big)
    set L := ∑ g, (cards g).length with hL
    have card : ∀ g, (1 - u) ^ L * X g ≤ (c g).val := by
      intro g
      have b := (foldl_add_rn_bounds M (cards g) id float64Zero (cf g) (le_of_eq val_float64Zero.symm)
        (fun v hv => (entries g v hv).2 (each g v hv))).1
      rw [val_float64Zero, zero_add] at b
      refine le_trans (mul_le_mul_of_nonneg_right (one_sub_u_pow_anti ?_) (X0 g)) b
      exact Finset.single_le_sum (f := fun g => (cards g).length) (fun _ _ => Nat.zero_le _) (Finset.mem_univ g)
    have sum : (1 - u) ^ L * ∑ g, X g ≤ ∑ g, (c g).val := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun g _ => card g
    have tlow' : (1 - u) ^ (G - 1) * ((1 - u) ^ L * ∑ g, X g) ≤ t.val :=
      le_trans (mul_le_mul_of_nonneg_left sum (pow_nonneg u0 _)) low
    have G0 : 0 < G := by
      rcases Nat.eq_zero_or_pos G with h | h
      · exfalso
        subst h
        have : t.val = 0 := by
          rcases ht with ⟨T, hp, -⟩ | ⟨-, rfl⟩
          · exfalso
            have h1 := hp.length_eq
            rw [List.length_ofFn] at h1
            have h2 : ∀ T : OutsideFactsV2.SumTree, 0 < T.leafVals.length := by
              intro T
              induction T with
              | leaf v => simp [OutsideFactsV2.SumTree.leafVals]
              | add a b iha _ => simp [OutsideFactsV2.SumTree.leafVals]; omega
            have := h2 T
            omega
          · exact val_float64Zero
        rw [this, zero_mul] at big
        exact absurd big (not_le.2 (by positivity))
      · exact h
    have total : (1 - u) ^ (G + 2 * P) * ∑ g, X g ≤ (1 - u) * t.val := by
      have h1 : (1 - u) ^ (G + L) * ∑ g, X g ≤ (1 - u) * t.val := by
        have e : G + L = (G - 1) + L + 1 := by omega
        rw [e, pow_succ', pow_add, mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_left tlow' u0
      refine le_trans (mul_le_mul_of_nonneg_right (one_sub_u_pow_anti ?_) S0) h1
      omega
    have factor : 1 ≤ (1 - u) ^ (G + 2 * P) * F.val := by
      have bern : 1 - ((G + 2 * P : ℕ) : ℝ) * u ≤ (1 - u) ^ (G + 2 * P) := by
        have := one_add_mul_le_pow (a := -u) (by have : u ≤ 1 := by rw [u_eq]; norm_num
                                                 linarith) (G + 2 * P)
        simpa [sub_eq_add_neg, mul_neg] using this
      have n2 : ((G + 2 * P : ℕ) : ℝ) ≤ 2 * K := by
        have : G + 2 * P ≤ 2 * K := by omega
        exact_mod_cast this
      have Ku : (K : ℝ) * u ≤ 1 / 8 := by
        have : (K : ℝ) ≤ 2 ^ 50 := by exact_mod_cast small
        rw [u_eq]
        calc (K : ℝ) * 2 ^ (-53 : ℤ) ≤ 2 ^ 50 * 2 ^ (-53 : ℤ) := mul_le_mul_of_nonneg_right this (by positivity)
          _ = 1 / 8 := by norm_num
      have Fu : F.val = 1 + 4 * (K * u) := by
        rw [Fval, u_eq, show (-51 : ℤ) = -53 + 2 by norm_num, zpow_add₀ two_ne_zero]; norm_num; ring
      have K0 : (0 : ℝ) ≤ K * u := mul_nonneg (Nat.cast_nonneg _) u_pos.le
      have h1 : 1 - 2 * (K * u) ≤ (1 - u) ^ (G + 2 * P) := by
        refine le_trans ?_ bern
        have := mul_le_mul_of_nonneg_right n2 u_pos.le
        linarith
      calc (1 : ℝ) ≤ (1 - 2 * (K * u)) * (1 + 4 * (K * u)) := by nlinarith
        _ ≤ (1 - u) ^ (G + 2 * P) * F.val := by
            rw [Fu]; exact mul_le_mul_of_nonneg_right h1 (by linarith)
    calc ∑ g, X g ≤ ((1 - u) ^ (G + 2 * P) * F.val) * ∑ g, X g := le_mul_of_one_le_left S0 factor
      _ = ((1 - u) ^ (G + 2 * P) * ∑ g, X g) * F.val := by ring
      _ ≤ ((1 - u) * t.val) * F.val := mul_le_mul_of_nonneg_right total F0
      _ = (1 - u) * (t.val * F.val) := by ring
  · push Not at big
    have small_t : t.val < 2 ^ (-1022 : ℤ) := lt_of_le_of_lt (le_mul_of_one_le_right t0 F1) big
    have exact_sum := Assume.torch.sum_small M ht cn tf small_t
    have each_exact : ∀ g, (c g).val = X g := by
      intro g
      refine (fold_small M (cards g) (entries g)).2 (cf g) ?_
      have le : (c g).val ≤ t.val := by
        rw [← exact_sum]
        exact Finset.single_le_sum (f := fun g => (c g).val) (fun g _ => (cn g).2 (cf g)) (Finset.mem_univ g)
      exact lt_of_le_of_lt le small_t
    have e : ∑ g, X g = t.val := by
      rw [← exact_sum]; exact Finset.sum_congr rfl fun g _ => (each_exact g).symm
    rw [e]
    exact le_rn_of_le M (isFloat64Unbounded_val tf) (le_mul_of_one_le_right t0 F1)

/-- Page, `form_from_pieces`, the step (conclusions 1 and 2). One row and column order is used for all: that sorting the
unknowns only exchanges places (and conjugates) is glue. `H` holds the pairs of the pieces and 0 where no piece lies,
so `B = H.herm`. `Λ_i` is the exact sum of the losses given for row `i`.

Visible hypotheses, each with its supplier:
* `entries`, `count`, `small`: see `losses_contract`;
* `run`: `Λ'_i` is a result of lines 750-753;
* `inv`: `exact_pow2(-2 e_i)` (line 801): never negative, and exact in each row with a loss (there
  `-404 ≤ e_i ≤ 496`, by the test of `form_pack_piece`);
* `pack`: `pack_piece` (`elimination/kernels/factor.md`): without report each part of `N` is within 1 of the pair
  times `2^(92 - e_i - e_j)`; where no piece lies, `H = 0` and `N = 0`; for a real matrix no imaginary part is stored;
* `fins`: the test of line 805.

Concludes: the added numbers are finite and `Λ' ≥ Λ`; the losses `s_i` are above 0; `S ≤ B - diag Λ`. -/
theorem form_from_pieces.contract (M : ArithModel) (k : Kind) (cx : Bool) (cx_eq : cx = true ↔ k = .complex)
    {n G P : ℕ} (small : P + G + 2 ≤ 2 ^ 50) (small_n : n * (cx.toNat + 1) < 2 ^ 53)
    (cards : Fin n → Fin G → List Float64Val) (entries : ∀ i g, ∀ v ∈ cards i g, NonNegOrInf v)
    (count : ∀ i, ∑ g, (cards i g).length ≤ 2 * P) (lam : Fin n → Float64Val)
    (run : ∀ i, lam i ∈ form_from_pieces.losses M P (cards i))
    (H : PairMat k n n) (ids : Fin n → ℕ) (e : Fin n → ℤ) (inv2 : Fin n → Float64Val) (N : Fin n → Fin n → ℤ × ℤ)
    (inv : ∀ i, (inv2 i).IsFin → 0 ≤ (inv2 i).val ∧
      ((lam i).val ≠ 0 → (inv2 i).val = 2 ^ (-e i) * 2 ^ (-e i)))
    (pack : ∀ i j, j ≤ i → |((N i j).1 : ℝ) - (H i j).val.re * (2 ^ (-e i) * 2 ^ (-e j)) * 2 ^ (92 : ℤ)| ≤ 1 ∧
      |((N i j).2 : ℝ) - (H i j).val.im * (2 ^ (-e i) * 2 ^ (-e j)) * 2 ^ (92 : ℤ)| ≤ 1 ∧
      (k = .real → (N i j).2 = 0)) :
    let s := fun i => form_from_pieces.stored M cx n (lam i) (inv2 i)
    let S : Cells.StoredForm n := ⟨ids, N, e, s⟩
    let Λ : Fin n → ℝ := fun i => ∑ g, ((cards i g).map Float64Val.val).sum
    (∀ i, (s i).IsFin) →
      (∀ i, (∀ g, ∀ v ∈ cards i g, v.IsFin) ∧ Λ i ≤ (lam i).val) ∧
      (∀ i, 0 < (s i).val) ∧
      (H.herm - (Matrix.diagonal fun i => (Λ i : ℂ)) - S.value).PosSemidef := by
  intro s S Λ fins
  set m := n * (cx.toNat + 1) with hm
  have key : ∀ i, (∀ g, ∀ v ∈ cards i g, v.IsFin) ∧ Λ i ≤ (lam i).val ∧ 0 < (s i).val ∧
      Λ i * 2 ^ (-e i) * 2 ^ (-e i) + m * (2 ^ (-92 : ℤ) + 2 ^ (-1074 : ℤ)) ≤ (s i).val := by
    intro i
    have m1 : 1 ≤ m := by
      have : 0 < n := Fin.pos i
      exact Nat.mul_pos this (by omega)
    have mR : (1 : ℝ) ≤ m := by exact_mod_cast m1
    have m0 : (0 : ℝ) < m := by linarith
    obtain ⟨gf, gv, -⟩ := grid_spec M cx small_n
    rw [← hm] at gv
    have fin := fins i
    have cf := (mul_rn_isFin_args M fin).1
    have bf := (add_rn_isFin_args M cf).1
    have af := (add_rn_isFin_args M bf).2
    have lf := (mul_rn_isFin_args M af).1
    have if2 := (mul_rn_isFin_args M af).2
    obtain ⟨ln, sum⟩ := form_from_pieces.losses_contract M small (entries i) (count i) (run i)
    obtain ⟨each, le⟩ := sum lf
    have l0 := ln.2 lf
    obtain ⟨i0, exact_inv⟩ := inv i if2
    have Λ0 : 0 ≤ Λ i := Finset.sum_nonneg fun g _ => List.sum_nonneg fun x hx => by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
      exact (entries i g v hv).2 (each g v hv)
    have low := stored_ge M gf m1 gv l0 i0 fin
    have paid : Λ i * (2 ^ (-e i) * 2 ^ (-e i)) ≤ (lam i).val * (inv2 i).val := by
      by_cases z : (lam i).val = 0
      · have : Λ i = 0 := le_antisymm (z ▸ le) Λ0
        rw [this, zero_mul]
        exact mul_nonneg l0 i0
      · rw [exact_inv z]
        exact mul_le_mul_of_nonneg_right le (by positivity)
    have x0 : 0 ≤ (lam i).val * (inv2 i).val := mul_nonneg l0 i0
    have gpos : 0 < (grid M cx n).val := by rw [gv]; exact mul_pos m0 (by positivity)
    have tail : (0 : ℝ) ≤ m * 2 ^ (-1074 : ℤ) := by positivity
    have low' : (lam i).val * (inv2 i).val + (grid M cx n).val + m * 2 ^ (-1074 : ℤ) ≤ (s i).val := low
    refine ⟨each, le, by linarith, ?_⟩
    have e1 : Λ i * 2 ^ (-e i) * 2 ^ (-e i) = Λ i * (2 ^ (-e i) * 2 ^ (-e i)) := by ring
    have e2 : (m : ℝ) * (2 ^ (-92 : ℤ) + 2 ^ (-1074 : ℤ)) = (grid M cx n).val + m * 2 ^ (-1074 : ℤ) := by
      rw [gv]; ring
    rw [e1, e2]
    linarith
  refine ⟨fun i => ⟨(key i).1, (key i).2.1⟩, fun i => (key i).2.2.1, ?_⟩
  set c : ℝ := (cx.toNat + 1 : ℕ) * (2 ^ (-92 : ℤ) + 2 ^ (-1074 : ℤ)) with hc
  have entry : ∀ i j, j ≤ i → ‖(2 : ℂ) ^ (-92 : ℤ) * (⟨(N i j).1, (N i j).2⟩ : ℂ)
      - ((2 ^ (-e i) * 2 ^ (-e j) : ℝ) : ℂ) * (H i j).val‖ ≤ c := by
    intro i j h
    obtain ⟨p1, p2, p3⟩ := pack i j h
    have z : ∀ x y : ℝ, |x * y - y * x| ≤ 2 ^ (-1074 : ℤ) := fun x y => by
      rw [mul_comm, sub_self, abs_zero]; positivity
    exact stored_entry k cx cx_eq (H i j) _ _ _ p3 (part_err _ _ _ _ p1 (z _ _)) (part_err _ _ _ _ p2 (z _ _))
  have err := stored_err H e c N entry
  have zero : ∀ i, ((0 : Fin n → ℤ) i) + e i = e i := fun i => by simp
  have below := form_below S H.herm H.herm_isHermitian 0 e (fun i => (zero i).symm) Λ c err (fun i => by
    refine le_of_eq_of_le ?_ (key i).2.2.2
    rw [hc, hm]; push_cast; ring)
  have one : (Matrix.diagonal fun i : Fin n => (2 : ℂ) ^ ((0 : Fin n → ℤ) i)) = 1 := by
    simp
  rw [one, Matrix.one_mul, Matrix.mul_one] at below
  exact below

/-- The assumptions of `form_from_pieces.contract` can hold together: one real row, no loss, matrix 0. -/
example (M : ArithModel) : True := by
  obtain ⟨r, hr⟩ := form_from_pieces.exists_losses M (G := 1) 1 (fun _ => [])
  have := form_from_pieces.contract M .real false (by simp) (n := 1) (G := 1) (P := 1) (by norm_num) (by norm_num)
    (fun _ _ => []) (by simp) (by simp) (fun _ => r) (fun _ => hr) (fun _ _ => ⟨float64Zero, float64Zero⟩)
    (fun _ => 0) (fun _ => 0) (fun _ => float64One) (fun _ _ => (0, 0))
    (fun _ _ => ⟨by rw [val_float64One]; norm_num, fun _ => by rw [val_float64One]; norm_num⟩)
    (fun i j _ => by simp [PairOf.val, NumOf.val, val_float64Zero])
  trivial

end elimination.stored_forms

#print axioms elimination.stored_forms._residue_tile.contract
#print axioms elimination.stored_forms.ResidueSum.accumulate.contract
#print axioms elimination.stored_forms.ResidueSum.accumulate.kinds
#print axioms elimination.stored_forms._pack_form.contract
#print axioms elimination.stored_forms.form_from_pieces.losses_contract
#print axioms elimination.stored_forms.form_from_pieces.contract
