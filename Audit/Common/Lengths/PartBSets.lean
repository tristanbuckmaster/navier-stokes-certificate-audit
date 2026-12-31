import Audit.Common.Lengths.Parts

/-!
# Part B: the rules for sizes, for sets of balls, with round numbers

The rules of `BallSizesTree.lean` for any order of the operands, with all slack in one factor `1001/1000` and one term
`10^-100`; and the balls `ζ` of the rows `c` (`ZSet`): at most `14·10^43` (page `Common/Lengths.md`, section 5).
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd1b Common arith.kernels.balls orbit.tables
open private bnd_addSwap bnd_mulSwap from Audit.Common.Lengths.KeysOrder

open Common.Lengths.Order

namespace Common.Lengths.PartB

variable (M : ArithModel) (kl : Bool) (C : Cell)

lemma grow_le' : grow ≤ 1001 / 1000 := grow_le.trans (by norm_num)

/-- A product, in either order. -/
lemma set_mul {k₁ k₂ : Kind} {S : Set (BallOf k₁)} {T : Set (BallOf k₂)} {A B Y : ℝ} (ha : SBnd S A)
    (hb : SBnd T B) (A0 : 0 ≤ A) (B0 : 0 ≤ B) (A1 : A ≤ 10 ^ 100) (B1 : B ≤ 10 ^ 100)
    (h : 1001 / 1000 * (A * B) + 1 / 10 ^ 100 ≤ Y) : SBnd (AnyOrder.mul M S T) Y := by
  have p4 := P400_ge
  have le : (10 : ℝ) ^ 100 ≤ P400 := le_trans (by norm_num) p4
  have gs : grow * (A * B) ≤ 1001 / 1000 * (A * B) := mul_le_mul_of_nonneg_right grow_le' (mul_nonneg A0 B0)
  have t : tiny * (1 + A + B) ≤ 1 / 10 ^ 201 * 10 ^ 101 := by
    refine mul_le_mul tiny_le ?_ (by linarith) (by positivity)
    exact le_trans (show 1 + A + B ≤ 1 + 10 ^ 100 + 10 ^ 100 by linarith) (by norm_num)
  have e : (1 : ℝ) / 10 ^ 201 * 10 ^ 101 ≤ 1 / 10 ^ 100 := by norm_num
  have le' : grow * (A * B) + tiny * (1 + A + B) ≤ Y := by linarith
  rintro r ⟨u, hu, v, hv, rfl | rfl⟩
  · exact (Common.Lengths.bnd_mul M (ha u hu) (hb v hv) (A1.trans le) (B1.trans le)).mono le'
  · exact (bnd_mulSwap M (ha u hu) (hb v hv) (A1.trans le) (B1.trans le)).mono le'

/-- A sum, in either order. -/
lemma set_add {k₁ k₂ : Kind} {S : Set (BallOf k₁)} {T : Set (BallOf k₂)} {A B Y : ℝ} (ha : SBnd S A)
    (hb : SBnd T B) (A0 : 0 ≤ A) (B0 : 0 ≤ B) (A1 : A ≤ 10 ^ 100) (B1 : B ≤ 10 ^ 100)
    (h : 1001 / 1000 * (A + B) + 1 / 10 ^ 100 ≤ Y) : SBnd (AnyOrder.add M S T) Y := by
  have p9 := P900_ge
  have le : A + B ≤ P900 := le_trans (le_trans (add_le_add A1 B1) (by norm_num)) p9
  have gs : grow * (A + B) ≤ 1001 / 1000 * (A + B) := mul_le_mul_of_nonneg_right grow_le' (add_nonneg A0 B0)
  have t : tiny ≤ 1 / 10 ^ 100 := tiny_le.trans (by norm_num)
  have le' : grow * (A + B) + tiny ≤ Y := by linarith
  rintro r ⟨u, hu, v, hv, rfl | rfl⟩
  · exact (Common.Lengths.bnd_add M (ha u hu) (hb v hv) le).mono le'
  · exact (bnd_addSwap M (ha u hu) (hb v hv) le).mono le'

lemma set_neg {k : Kind} {S : Set (BallOf k)} {A : ℝ} (h : SBnd S A) : SBnd (AnyOrder.neg S) A := by
  rintro r ⟨u, hu, rfl⟩
  exact Common.Lengths.bnd_neg (h u hu)

lemma set_union {k : Kind} {S T : Set (BallOf k)} {A : ℝ} (hs : SBnd S A) (ht : SBnd T A) : SBnd (S ∪ T) A := by
  rintro r (h | h)
  · exact hs r h
  · exact ht r h

/-! ### The balls `ζ` -/

/-- The node balls `q = 1 - x²`. -/
lemma q_size : SBnd (k := .real) (QSet M C) (104 / 100) := by
  rintro x ⟨it, ix, K, H, rfl⟩
  have f := C.x_facts ix
  have h : |1 - C.x ix ^ 2| ≤ 1 := by
    rw [abs_of_pos f.2.2.1]
    linarith [sq_nonneg (C.x ix)]
  refine H.node.q.size h ?_
  have t : (1 : ℝ) / 10 ^ 190 ≤ 1 / 10 ^ 3 := by norm_num
  linarith

lemma weight_size (weight : WeightStatement) :
    SBnd (k := .real) (WeightSet M C) (2 * 10 ^ 17 / (1 - C.a) ^ 3) := weight M C

lemma inv_cube : 0 ≤ 2 * 10 ^ 17 / (1 - C.a) ^ 3 ∧ 2 * 10 ^ 17 / (1 - C.a) ^ 3 ≤ 2 * 10 ^ 32 ∧
    1 ≤ 1 / (1 - C.a) ^ 3 := by
  have s := width_pos C
  have a1 : 0 < 1 - C.a := lt_of_lt_of_le (by norm_num) s.1
  have s3 : 0 < (1 - C.a) ^ 3 := pow_pos a1 _
  have h : (1 / 10 ^ 5 : ℝ) ^ 3 ≤ (1 - C.a) ^ 3 := pow_le_pow_left₀ (by norm_num) s.1 3
  refine ⟨div_nonneg (by norm_num) s3.le, ?_, ?_⟩
  · rw [div_le_iff₀ s3]
    exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left h (by norm_num))
  · rw [le_div_iff₀ s3, one_mul]
    exact pow_le_one₀ a1.le s.2

/-- **The balls `ζ`** (`orbit/box.py:507-511`, `:860-863`): amplitude `3·10^26 s^3`, times the multiplicity, times the
weight `2·10^17 s^-3`, perhaps times `q`. -/
lemma z_size (weight : WeightStatement) : SBnd (k := .complex) (ZSet M kl C) (14 * 10 ^ 43) := by
  have s := width_pos C
  have a1 : 0 < 1 - C.a := lt_of_lt_of_le (by norm_num) s.1
  have s3 : 0 < (1 - C.a) ^ 3 := pow_pos a1 _
  have s31 : (1 - C.a) ^ 3 ≤ 1 := pow_le_one₀ a1.le s.2
  set σ := (1 - C.a) ^ 3 with hσ
  -- the amplitudes of the adjoint
  have A : SBnd (k := .complex) {x : BallOf .complex | ∃ i, (x : ComplexBall) ∈ AmpSet M kl C .vel 2 i}
      (3 * 10 ^ 26 * σ) := by
    rintro x ⟨i, hx⟩
    exact amp_size M kl C .vel le_rfl i x hx
  have Mu : SBnd (k := .real) (MultSet M) (203 / 100) := by
    have t : (1 : ℝ) / 10 ^ 100 ≤ 1 / 10 ^ 3 := by norm_num
    rintro x (rfl | rfl)
    · exact Bnd.mono (k := .real) (numBall_size M (x := 1) (X := 1) (by norm_num) (by norm_num)) (by linarith)
    · exact Bnd.mono (k := .real) (numBall_size M (x := 2) (X := 2) (by norm_num) (by norm_num)) (by linarith)
  have A0 : 0 ≤ 3 * 10 ^ 26 * σ := mul_nonneg (by norm_num) s3.le
  have A1 : 3 * 10 ^ 26 * σ ≤ 3 * 10 ^ 26 := mul_le_of_le_one_right (by norm_num) s31
  have tn : (1 : ℝ) / 10 ^ 100 ≤ 1 := by norm_num
  -- times the multiplicity
  have AM : SBnd (k := .complex)
      (AnyOrder.mul M {x : BallOf .complex | ∃ i, (x : ComplexBall) ∈ AmpSet M kl C .vel 2 i} (MultSet M))
      (61 / 10 * 10 ^ 26 * σ + 1 / 10 ^ 100) := by
    refine set_mul M A Mu A0 (by norm_num) (A1.trans (by norm_num)) (by norm_num) ?_
    have h : 1001 / 1000 * (3 * 10 ^ 26 * σ * (203 / 100)) = (1001 / 1000 * (3 * 10 ^ 26) * (203 / 100)) * σ := by
      ring
    rw [h]
    exact add_le_add (mul_le_mul_of_nonneg_right (by norm_num) s3.le) le_rfl
  -- the weight, perhaps times q
  obtain ⟨W0, W1, -⟩ := inv_cube C
  set W := 2 * 10 ^ 17 / (1 - C.a) ^ 3 with hW
  have WQ : SBnd (k := .real) (WeightSet M C ∪ mulR M (WeightSet M C) (QSet M C)) (1045 / 1000 * W) := by
    have W2 : 10 ^ 17 ≤ W := by
      rw [hW, ← hσ, le_div_iff₀ s3]
      exact le_trans (mul_le_of_le_one_right (by norm_num) s31) (by norm_num)
    refine set_union (SBnd.mono (k := .real) (weight_size M C weight) (by linarith)) ?_
    refine set_mul M (k₁ := .real) (k₂ := .real) (weight_size M C weight) (q_size M C) W0 (by norm_num)
      (W1.trans (by norm_num)) (by norm_num) ?_
    have t : (1 : ℝ) / 10 ^ 100 ≤ 1 := by norm_num
    linarith
  have AM0 : 0 ≤ 61 / 10 * 10 ^ 26 * σ + 1 / 10 ^ 100 :=
    add_nonneg (mul_nonneg (by norm_num) s3.le) (by positivity)
  have AM1 : 61 / 10 * 10 ^ 26 * σ + 1 / 10 ^ 100 ≤ 10 ^ 100 := by
    have h := mul_le_of_le_one_right (show (0 : ℝ) ≤ 61 / 10 * 10 ^ 26 by norm_num) s31
    exact le_trans (add_le_add h tn) (by norm_num)
  refine set_mul M (k₁ := .complex) (k₂ := .real) AM WQ AM0 (mul_nonneg (by norm_num) W0) AM1
    ((mul_le_mul_of_nonneg_left W1 (by norm_num)).trans (by norm_num)) ?_
  have cancel : σ * W = 2 * 10 ^ 17 := by
    rw [hW, ← hσ, mul_div_cancel₀ _ s3.ne']
  have small : 1 / 10 ^ 100 * W ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left W1 (show (0 : ℝ) ≤ 1 / 10 ^ 100 by positivity)
    exact h.trans (by norm_num)
  have e : 1001 / 1000 * ((61 / 10 * 10 ^ 26 * σ + 1 / 10 ^ 100) * (1045 / 1000 * W))
      = (1001 / 1000 * (61 / 10 * 10 ^ 26) * (1045 / 1000)) * (σ * W)
        + (1001 / 1000 * (1045 / 1000)) * (1 / 10 ^ 100 * W) := by ring
  rw [e, cancel]
  have h2 := mul_le_mul_of_nonneg_left small (show (0 : ℝ) ≤ 1001 / 1000 * (1045 / 1000) by norm_num)
  have c : (1001 / 1000 * (61 / 10 * 10 ^ 26) * (1045 / 1000)) * (2 * 10 ^ 17) + 1001 / 1000 * (1045 / 1000) + 1 / 10 ^ 100
      ≤ (14 * 10 ^ 43 : ℝ) := by norm_num
  linarith

end Common.Lengths.PartB
