import Audit.holds.EnclosuresCellExists

/-!
# `holds/enclosures.py`, `HoldErrors.cell`: the assumptions can hold together

Helper file of `enclosures.lean`. `p = 4`, one mode, one hold, half widths and scales 1, the block of true
coefficients 0, and the exact table of the basis functions of both orders in Legendre coefficients, each entry stored
as the nearest double. That a call of `cell` on this input passes the range monitor (`NoEvents`) is in
`EnclosuresCellCall.lean`.
-/

open NSOrbit NSOrbit.KitFloat Common Assume Polynomial
open NSOrbit.OutsideFactsV3 (IsMatmulRealResult)
open holds.enclosures.celltree
open holds.fields (torch_quotient legP basis vertex vertex_rows bubble jacobi)

namespace holds.enclosures.table

/-! ## The exact table for `p = 4` -/

/-- Order `nl = 2`: the columns are two vertex functions at `-1`, the bubble `(1 - x^2)^2`, two vertex functions at
`+1`, and zeros. The first index is the degree. -/
noncomputable def X0 : Matrix (Fin 6) (Fin 6) ℝ :=
  !![1/2, 1/6, 8/15, 1/2, -1/6, 0;
     -3/5, -1/10, 0, 3/5, -1/10, 0;
     0, -1/6, -16/21, 0, 1/6, 0;
     1/10, 1/10, 0, -1/10, 1/10, 0;
     0, 0, 8/35, 0, 0, 0;
     0, 0, 0, 0, 0, 0]

/-- Order `nl = 3`: six vertex functions. -/
noncomputable def X1 : Matrix (Fin 6) (Fin 6) ℝ :=
  !![1/2, 1/5, 1/30, 1/2, -1/5, 1/30;
     -9/14, -1/7, -1/70, 9/14, -1/7, 1/70;
     0, -3/14, -1/21, 0, 3/14, -1/21;
     1/6, 1/6, 1/45, -1/6, 1/6, -1/45;
     0, 1/70, 1/70, 0, -1/70, 1/70;
     -1/42, -1/42, -1/126, 1/42, -1/42, 1/126]

noncomputable def X : Fin 2 → Matrix (Fin (4 + 2)) (Fin (4 + 2)) ℝ := ![X0, X1]

/-- The coefficients of the vertex functions in `1, x, x^2, ...`. -/
noncomputable def W2 : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ :=
  !![1/2, 1/4, 1/2, -1/4;
     -3/4, -1/4, 3/4, -1/4;
     0, -1/4, 0, 1/4;
     1/4, 1/4, -1/4, 1/4]

noncomputable def W3 : Matrix (Fin (2 * 3)) (Fin (2 * 3)) ℝ :=
  !![1/2, 5/16, 1/16, 1/2, -5/16, 1/16;
     -15/16, -7/16, -1/16, 15/16, -7/16, 1/16;
     0, -3/8, -1/8, 0, 3/8, -1/8;
     5/8, 5/8, 1/8, -5/8, 5/8, -1/8;
     0, 1/16, 1/16, 0, -1/16, 1/16;
     -3/16, -3/16, -1/16, 3/16, -3/16, 1/16]

lemma rows2 : vertex_rows 2 * W2 = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [vertex_rows, W2, Fin.sum_univ_succ, Nat.descFactorial] <;> norm_num

lemma rows3 : vertex_rows 3 * W3 = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [vertex_rows, W3, Fin.sum_univ_succ, Nat.descFactorial] <;> norm_num

/-! ## The Legendre polynomials up to degree 5 -/

lemma L2 (x : ℝ) : Cells.legendre 2 x = (3 * x ^ 2 - 1) / 2 := by
  have h := holds.fields.legendre_rec 0 x
  norm_num [Cells.legendre_one, holds.fields.legendre_zero] at h
  linear_combination h / 2

lemma L3 (x : ℝ) : Cells.legendre 3 x = (5 * x ^ 3 - 3 * x) / 2 := by
  have h := holds.fields.legendre_rec 1 x
  norm_num [Cells.legendre_one, L2] at h
  linear_combination h / 3

lemma L4 (x : ℝ) : Cells.legendre 4 x = (35 * x ^ 4 - 30 * x ^ 2 + 3) / 8 := by
  have h := holds.fields.legendre_rec 2 x
  norm_num [L2, L3] at h
  linear_combination h / 4

lemma L5 (x : ℝ) : Cells.legendre 5 x = (63 * x ^ 5 - 70 * x ^ 3 + 15 * x) / 8 := by
  have h := holds.fields.legendre_rec 3 x
  norm_num [L3, L4] at h
  linear_combination h / 5

/-- The six terms of a column, evaluated. -/
lemma column_eval (c : Fin (4 + 2) → ℝ) (x : ℝ) :
    (∑ i : Fin (4 + 2), C (c i) * legP i.val).eval x
      = c 0 + c 1 * x + c 2 * ((3 * x ^ 2 - 1) / 2) + c 3 * ((5 * x ^ 3 - 3 * x) / 2)
        + c 4 * ((35 * x ^ 4 - 30 * x ^ 2 + 3) / 8) + c 5 * ((63 * x ^ 5 - 70 * x ^ 3 + 15 * x) / 8) := by
  have e : (∑ i : Fin (4 + 2), C (c i) * legP i.val).eval x = ∑ i : Fin 6, c i * Cells.legendre i.val x := by
    rw [eval_finsetSum]
    exact Finset.sum_congr rfl fun i _ => by rw [eval_mul, eval_C, holds.fields.legP_eval]
  rw [e, Fin.sum_univ_six]
  change c 0 * Cells.legendre 0 x + c 1 * Cells.legendre 1 x + c 2 * Cells.legendre 2 x
    + c 3 * Cells.legendre 3 x + c 4 * Cells.legendre 4 x + c 5 * Cells.legendre 5 x = _
  rw [holds.fields.legendre_zero, Cells.legendre_one, L2, L3, L4, L5, mul_one]

lemma vertex2_eval (col : Fin (2 * 2)) (x : ℝ) :
    (vertex W2 col).eval x = W2 0 col + W2 1 col * x + W2 2 col * x ^ 2 + W2 3 col * x ^ 3 := by
  unfold vertex
  rw [eval_finsetSum]
  change (∑ j : Fin 4, (C (W2 j col) * Polynomial.X ^ j.val : ℝ[X]).eval x) = _
  rw [Fin.sum_univ_four]
  simp only [eval_mul, eval_C, eval_pow, eval_X, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, mul_one]
  rfl

lemma vertex3_eval (col : Fin (2 * 3)) (x : ℝ) :
    (vertex W3 col).eval x = W3 0 col + W3 1 col * x + W3 2 col * x ^ 2 + W3 3 col * x ^ 3 + W3 4 col * x ^ 4
      + W3 5 col * x ^ 5 := by
  unfold vertex
  rw [eval_finsetSum]
  change (∑ j : Fin 6, (C (W3 j col) * Polynomial.X ^ j.val : ℝ[X]).eval x) = _
  rw [Fin.sum_univ_six]
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  change W3 0 col * x ^ 0 + W3 1 col * x ^ 1 + W3 2 col * x ^ 2 + W3 3 col * x ^ 3 + W3 4 col * x ^ 4
    + W3 5 col * x ^ 5 = _
  rw [pow_zero, pow_one, mul_one]

lemma bubble_one (x : ℝ) : (bubble 2 0 1).eval x = (1 - x ^ 2) ^ 2 := by
  simp [bubble, jacobi]

lemma fin6_cases : ∀ j : Fin (4 + 2), j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by decide

lemma table2 (j : Fin (4 + 2)) (hj : j.val < 4 + 2 - 1) :
    basis 2 4 W2 (fun _ => 1) j.val = ∑ i : Fin (4 + 2), C (X0 i j) * legP i.val := by
  refine Polynomial.funext fun x => ?_
  rw [column_eval (fun i => X0 i j)]
  obtain rfl | rfl | rfl | rfl | rfl | rfl := fin6_cases j
  · rw [show basis 2 4 W2 (fun _ => 1) (0 : Fin (4 + 2)).val = vertex W2 ⟨0, by norm_num⟩ from rfl, vertex2_eval]
    change (1/2 : ℝ) + (-3/4) * x + 0 * x ^ 2 + (1/4) * x ^ 3
      = 1/2 + (-3/5) * x + 0 * ((3 * x ^ 2 - 1) / 2) + (1/10) * ((5 * x ^ 3 - 3 * x) / 2)
        + 0 * ((35 * x ^ 4 - 30 * x ^ 2 + 3) / 8) + 0 * ((63 * x ^ 5 - 70 * x ^ 3 + 15 * x) / 8)
    ring
  · rw [show basis 2 4 W2 (fun _ => 1) (1 : Fin (4 + 2)).val = vertex W2 ⟨1, by norm_num⟩ from rfl, vertex2_eval]
    change (1/4 : ℝ) + (-1/4) * x + (-1/4) * x ^ 2 + (1/4) * x ^ 3
      = 1/6 + (-1/10) * x + (-1/6) * ((3 * x ^ 2 - 1) / 2) + (1/10) * ((5 * x ^ 3 - 3 * x) / 2)
        + 0 * ((35 * x ^ 4 - 30 * x ^ 2 + 3) / 8) + 0 * ((63 * x ^ 5 - 70 * x ^ 3 + 15 * x) / 8)
    ring
  · rw [show basis 2 4 W2 (fun _ => 1) (2 : Fin (4 + 2)).val = bubble 2 0 1 from rfl, bubble_one]
    change (1 - x ^ 2) ^ 2
      = 8/15 + 0 * x + (-16/21) * ((3 * x ^ 2 - 1) / 2) + 0 * ((5 * x ^ 3 - 3 * x) / 2)
        + (8/35) * ((35 * x ^ 4 - 30 * x ^ 2 + 3) / 8) + 0 * ((63 * x ^ 5 - 70 * x ^ 3 + 15 * x) / 8)
    ring
  · rw [show basis 2 4 W2 (fun _ => 1) (3 : Fin (4 + 2)).val = vertex W2 ⟨2, by norm_num⟩ from rfl, vertex2_eval]
    change (1/2 : ℝ) + (3/4) * x + 0 * x ^ 2 + (-1/4) * x ^ 3
      = 1/2 + (3/5) * x + 0 * ((3 * x ^ 2 - 1) / 2) + (-1/10) * ((5 * x ^ 3 - 3 * x) / 2)
        + 0 * ((35 * x ^ 4 - 30 * x ^ 2 + 3) / 8) + 0 * ((63 * x ^ 5 - 70 * x ^ 3 + 15 * x) / 8)
    ring
  · rw [show basis 2 4 W2 (fun _ => 1) (4 : Fin (4 + 2)).val = vertex W2 ⟨3, by norm_num⟩ from rfl, vertex2_eval]
    change (-1/4 : ℝ) + (-1/4) * x + (1/4) * x ^ 2 + (1/4) * x ^ 3
      = -1/6 + (-1/10) * x + (1/6) * ((3 * x ^ 2 - 1) / 2) + (1/10) * ((5 * x ^ 3 - 3 * x) / 2)
        + 0 * ((35 * x ^ 4 - 30 * x ^ 2 + 3) / 8) + 0 * ((63 * x ^ 5 - 70 * x ^ 3 + 15 * x) / 8)
    ring
  · exact absurd hj (by decide)

lemma table3 (j : Fin (4 + 2)) :
    basis 3 4 W3 (fun _ => 1) j.val = ∑ i : Fin (4 + 2), C (X1 i j) * legP i.val := by
  refine Polynomial.funext fun x => ?_
  rw [column_eval (fun i => X1 i j)]
  obtain rfl | rfl | rfl | rfl | rfl | rfl := fin6_cases j
  · rw [show basis 3 4 W3 (fun _ => 1) (0 : Fin (4 + 2)).val = vertex W3 ⟨0, by norm_num⟩ from rfl, vertex3_eval]
    change (1/2 : ℝ) + (-15/16) * x + 0 * x ^ 2 + (5/8) * x ^ 3 + 0 * x ^ 4 + (-3/16) * x ^ 5
      = 1/2 + (-9/14) * x + 0 * ((3 * x ^ 2 - 1) / 2) + (1/6) * ((5 * x ^ 3 - 3 * x) / 2)
        + 0 * ((35 * x ^ 4 - 30 * x ^ 2 + 3) / 8) + (-1/42) * ((63 * x ^ 5 - 70 * x ^ 3 + 15 * x) / 8)
    ring
  · rw [show basis 3 4 W3 (fun _ => 1) (1 : Fin (4 + 2)).val = vertex W3 ⟨1, by norm_num⟩ from rfl, vertex3_eval]
    change (5/16 : ℝ) + (-7/16) * x + (-3/8) * x ^ 2 + (5/8) * x ^ 3 + (1/16) * x ^ 4 + (-3/16) * x ^ 5
      = 1/5 + (-1/7) * x + (-3/14) * ((3 * x ^ 2 - 1) / 2) + (1/6) * ((5 * x ^ 3 - 3 * x) / 2)
        + (1/70) * ((35 * x ^ 4 - 30 * x ^ 2 + 3) / 8) + (-1/42) * ((63 * x ^ 5 - 70 * x ^ 3 + 15 * x) / 8)
    ring
  · rw [show basis 3 4 W3 (fun _ => 1) (2 : Fin (4 + 2)).val = vertex W3 ⟨2, by norm_num⟩ from rfl, vertex3_eval]
    change (1/16 : ℝ) + (-1/16) * x + (-1/8) * x ^ 2 + (1/8) * x ^ 3 + (1/16) * x ^ 4 + (-1/16) * x ^ 5
      = 1/30 + (-1/70) * x + (-1/21) * ((3 * x ^ 2 - 1) / 2) + (1/45) * ((5 * x ^ 3 - 3 * x) / 2)
        + (1/70) * ((35 * x ^ 4 - 30 * x ^ 2 + 3) / 8) + (-1/126) * ((63 * x ^ 5 - 70 * x ^ 3 + 15 * x) / 8)
    ring
  · rw [show basis 3 4 W3 (fun _ => 1) (3 : Fin (4 + 2)).val = vertex W3 ⟨3, by norm_num⟩ from rfl, vertex3_eval]
    change (1/2 : ℝ) + (15/16) * x + 0 * x ^ 2 + (-5/8) * x ^ 3 + 0 * x ^ 4 + (3/16) * x ^ 5
      = 1/2 + (9/14) * x + 0 * ((3 * x ^ 2 - 1) / 2) + (-1/6) * ((5 * x ^ 3 - 3 * x) / 2)
        + 0 * ((35 * x ^ 4 - 30 * x ^ 2 + 3) / 8) + (1/42) * ((63 * x ^ 5 - 70 * x ^ 3 + 15 * x) / 8)
    ring
  · rw [show basis 3 4 W3 (fun _ => 1) (4 : Fin (4 + 2)).val = vertex W3 ⟨4, by norm_num⟩ from rfl, vertex3_eval]
    change (-5/16 : ℝ) + (-7/16) * x + (3/8) * x ^ 2 + (5/8) * x ^ 3 + (-1/16) * x ^ 4 + (-3/16) * x ^ 5
      = -1/5 + (-1/7) * x + (3/14) * ((3 * x ^ 2 - 1) / 2) + (1/6) * ((5 * x ^ 3 - 3 * x) / 2)
        + (-1/70) * ((35 * x ^ 4 - 30 * x ^ 2 + 3) / 8) + (-1/42) * ((63 * x ^ 5 - 70 * x ^ 3 + 15 * x) / 8)
    ring
  · rw [show basis 3 4 W3 (fun _ => 1) (5 : Fin (4 + 2)).val = vertex W3 ⟨5, by norm_num⟩ from rfl, vertex3_eval]
    change (1/16 : ℝ) + (1/16) * x + (-1/8) * x ^ 2 + (-1/8) * x ^ 3 + (1/16) * x ^ 4 + (1/16) * x ^ 5
      = 1/30 + (1/70) * x + (-1/21) * ((3 * x ^ 2 - 1) / 2) + (-1/45) * ((5 * x ^ 3 - 3 * x) / 2)
        + (1/70) * ((35 * x ^ 4 - 30 * x ^ 2 + 3) / 8) + (1/126) * ((63 * x ^ 5 - 70 * x ^ 3 + 15 * x) / 8)
    ring

/-- Each entry is 0 or between `1/200` and 1. -/
lemma sizes (o : Fin 2) (r m : Fin (4 + 2)) : X o r m = 0 ∨ (1 / 200 ≤ |X o r m| ∧ |X o r m| ≤ 1) := by
  fin_cases o <;> fin_cases r <;> fin_cases m <;> norm_num [X, X0, X1, abs_of_nonneg, abs_of_nonpos]

/-! ## The arguments -/

open Classical in
noncomputable def A (M : ArithModel) : CellArgs 4 1 1 :=
  ⟨fun o r m => if X o r m = 0 then float64Zero else lit M (X o r m),
    fun r c => lit M (derivativeExact 4 r c), fun _ => float64One, fun _ _ => float64One,
    fun _ _ _ _ _ => (float64Zero, float64Zero), fun _ => true⟩

def H : Fin 2 → ℝ := fun _ => 1

lemma derivative_nat (M : ArithModel) (r c : Fin (4 + 2)) :
    (lit M (derivativeExact 4 r c)).IsFin ∧ (lit M (derivativeExact 4 r c)).val = derivativeExact 4 r c := by
  have : ∃ n : ℕ, n ≤ 2000 ∧ derivativeExact 4 r c = n := by
    unfold derivativeExact
    split_ifs
    · exact ⟨2 * r.val + 1, by omega, by push_cast; ring⟩
    · exact ⟨0, by omega, by simp⟩
  obtain ⟨n, hn, e⟩ := this
  rw [e]
  exact holds.fields.lit_nat M hn

lemma table_entry (M : ArithModel) (o : Fin 2) (r m : Fin (4 + 2)) :
    ((A M).hermite o r m).IsFin ∧ |((A M).hermite o r m).val - X o r m| ≤ 2 * u * |X o r m| ∧
      (X o r m = 0 → (A M).hermite o r m = float64Zero) ∧
      (((A M).hermite o r m).val = 0 ∨ 1 / 10 ^ 20 < |((A M).hermite o r m).val|) := by
  have hu : u ≤ 1 / 10 ^ 15 := u_le
  have hu0 := u_nonneg
  by_cases z : X o r m = 0
  · have e : (A M).hermite o r m = float64Zero := if_pos z
    rw [e, z]
    refine ⟨isFin_float64Zero, ?_, fun _ => rfl, Or.inl val_float64Zero⟩
    rw [val_float64Zero, sub_self, abs_zero, mul_zero]
  · have e : (A M).hermite o r m = lit M (X o r m) := if_neg z
    obtain ⟨lo, hi⟩ := (sizes o r m).resolve_left z
    obtain ⟨f, v⟩ := lit_val M (x := X o r m) (hi.trans one_le_omegaMax)
    have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ |X o r m| :=
      le_trans (le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1022 : ℤ) ≤ -8)) (by norm_num)) lo
    have err := rn_rel_err_of_ge M normal
    have half : |X o r m| / 2 ≤ |M.rn (X o r m)| := by
      have h1 := abs_sub_abs_le_abs_sub (X o r m) (M.rn (X o r m))
      rw [abs_sub_comm] at h1
      have h2 : u * |X o r m| ≤ 1 / 2 * |X o r m| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      linarith
    rw [e, v]
    refine ⟨f, err.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)), fun h => absurd h z,
      Or.inr (lt_of_lt_of_le ?_ half)⟩
    exact lt_of_lt_of_le (by norm_num : (1 : ℝ) / 10 ^ 20 < 1 / 200 / 2) (by linarith)

theorem facts (M : ArithModel) : CellFacts M (A M) X H := by
  have hu0 := u_nonneg
  have s1 : (2 : ℝ) ^ (-60 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ one_le_two (by norm_num)
  have s4 : (2 : ℝ) ^ (-400 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ one_le_two (by norm_num)
  have b4 : (1 : ℝ) ≤ 2 ^ (400 : ℤ) := one_le_zpow₀ one_le_two (by norm_num)
  have q : ∀ side e : Fin 2, H side / ((A M).scale side e).val = 1 := fun _ _ => by
    change (1 : ℝ) / float64One.val = 1
    rw [val_float64One, div_one]
  refine
    { p_lo := le_rfl
      p_hi := by norm_num
      holds_le := by norm_num
      H_range := fun _ => ⟨s1, le_rfl⟩
      ratio := fun side e => by rw [q]; exact ⟨s4, b4⟩
      half_fin := fun _ => isFin_float64One
      half_err := fun _ => ?_
      scale_fin := fun _ _ => ⟨isFin_float64One, ?_⟩
      derivative_exact := fun r c => derivative_nat M r c
      table_err := fun o r m => ⟨(table_entry M o r m).1, (table_entry M o r m).2.1, (table_entry M o r m).2.2.1⟩
      table_size := fun o r m => (table_entry M o r m).2.2.2
      table_basis := fun o => ?_
      table_zero := fun o r j hj => ?_
      coefficients := fun _ _ _ _ _ => ⟨⟨isFin_float64Zero, isFin_float64Zero⟩, ?_⟩ }
  · change |float64One.val - 1| ≤ u * 1
    rw [val_float64One, sub_self, abs_zero, mul_one]; exact hu0
  · change (0 : ℝ) < float64One.val
    rw [val_float64One]; exact one_pos
  · have one : (fun n : ℕ => ((fun _ : ℕ => float64One) n).val) = fun _ => (1 : ℝ) := by
      funext _; exact val_float64One
    obtain rfl | rfl : o = 0 ∨ o = 1 := by omega
    · refine ⟨W2, fun _ => float64One, rows2, fun j hj => ?_⟩
      rw [one]
      exact table2 j hj
    · refine ⟨W3, fun _ => float64One, rows3, fun j _ => ?_⟩
      rw [one]
      exact table3 j
  · have j5 : j = 5 ∧ o = 0 := by
      have h1 := j.isLt
      have h2 := o.isLt
      have : j.val = 5 ∧ o.val = 0 := by omega
      exact ⟨Fin.ext this.1, Fin.ext this.2⟩
    obtain ⟨rfl, rfl⟩ := j5
    change X0 r 5 = 0
    fin_cases r <;> rfl
  · have z : ComplexF.val ((float64Zero, float64Zero) : ComplexF) = 0 := by
      apply Complex.ext <;> rfl
    change ‖ComplexF.val ((float64Zero, float64Zero) : ComplexF)‖ ≤ 10 ^ 21
    rw [z, norm_zero]; positivity

end holds.enclosures.table

namespace holds.enclosures

/-- The assumptions of `HoldErrors.cell.Contract` can hold together. -/
theorem HoldErrors.cell.exists_facts (M : ArithModel) : ∃ (A : CellArgs 4 1 1)
    (X : Fin 2 → Matrix (Fin (4 + 2)) (Fin (4 + 2)) ℝ) (H : Fin 2 → ℝ), CellFacts M A X H :=
  ⟨_, _, _, table.facts M⟩

end holds.enclosures

#print axioms holds.enclosures.HoldErrors.cell.exists_facts
#print axioms holds.enclosures.majorants_and_values_exists
#print axioms holds.enclosures.derivatives_exists
