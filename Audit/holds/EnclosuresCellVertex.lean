import Audit.holds.EnclosuresCellSupport
import Audit.holds.EnclosuresCellTable

/-!
# `holds/enclosures.py`, `HoldErrors.cell`: every entry of a scaled table is finite

Helper file of `enclosures.lean`. A column of a vertex function is the same polynomial for every `p`, so its Legendre
coefficients are those of the example with `p = 4`: at most 1 in modulus. A column of a bubble is multiplied by 1.
So the product of lines 297-299 cannot overflow. This is needed because nothing is assumed of a result of a matrix
product if a factor is not finite.
-/

open NSOrbit NSOrbit.KitFloat Common Assume Polynomial
open holds.enclosures.celltree
open holds.enclosures.table (X0 X1 W2 W3 rows2 rows3 table2 table3 sizes)
open holds.fields (legP basis vertex vertex_rows)

namespace holds.enclosures.cellproof

/-- The vertex functions of the order 2 in Legendre coefficients. -/
lemma vertex_two {W : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ} (hW : vertex_rows 2 * W = 1) (col : Fin (2 * 2)) :
    ∃ a : Fin (4 + 2) → ℝ, (∀ i, |a i| ≤ 1) ∧ vertex W col = ∑ i : Fin (4 + 2), C (a i) * legP i.val := by
  have e : W = W2 := by
    calc W = (W2 * vertex_rows 2) * W := by rw [mul_eq_one_comm.1 rows2, Matrix.one_mul]
      _ = W2 := by rw [Matrix.mul_assoc, hW, Matrix.mul_one]
  have c4 := col.isLt
  set j : Fin (4 + 2) := ⟨if col.val < 2 then col.val else col.val + 1, by split_ifs <;> omega⟩ with hj
  have jv : j.val = if col.val < 2 then col.val else col.val + 1 := rfl
  have jl : j.val < 4 + 2 - 1 := by rw [jv]; split_ifs <;> omega
  refine ⟨fun i => X0 i j, fun i => show |X0 i j| ≤ 1 from ?_, ?_⟩
  · have h : X0 i j = 0 ∨ (1 / 200 ≤ |X0 i j| ∧ |X0 i j| ≤ 1) := sizes 0 i j
    rcases h with h | h
    · rw [h, abs_zero]; exact zero_le_one
    · exact h.2
  · rw [← table2 j jl, e]
    unfold basis
    by_cases h : col.val < 2
    · have ej : j.val = col.val := by rw [jv, if_pos h]
      rw [dif_pos (by omega : j.val < 2)]
      exact congrArg _ (Fin.ext ej.symm)
    · have ej : j.val = col.val + 1 := by rw [jv, if_neg h]
      rw [dif_neg (by omega), if_neg (by omega), dif_pos (by omega : j.val - (4 - 1) + 2 < 2 * 2)]
      exact congrArg _ (Fin.ext (show col.val = j.val - (4 - 1) + 2 by omega))

/-- The vertex functions of the order 3 in Legendre coefficients. -/
lemma vertex_three {W : Matrix (Fin (2 * 3)) (Fin (2 * 3)) ℝ} (hW : vertex_rows 3 * W = 1) (col : Fin (2 * 3)) :
    ∃ a : Fin (4 + 2) → ℝ, (∀ i, |a i| ≤ 1) ∧ vertex W col = ∑ i : Fin (4 + 2), C (a i) * legP i.val := by
  have e : W = W3 := by
    calc W = (W3 * vertex_rows 3) * W := by rw [mul_eq_one_comm.1 rows3, Matrix.one_mul]
      _ = W3 := by rw [Matrix.mul_assoc, hW, Matrix.mul_one]
  have c6 := col.isLt
  set j : Fin (4 + 2) := ⟨col.val, by omega⟩ with hj
  have jv : j.val = col.val := rfl
  refine ⟨fun i => X1 i j, fun i => show |X1 i j| ≤ 1 from ?_, ?_⟩
  · have h : X1 i j = 0 ∨ (1 / 200 ≤ |X1 i j| ∧ |X1 i j| ≤ 1) := sizes 1 i j
    rcases h with h | h
    · rw [h, abs_zero]; exact zero_le_one
    · exact h.2
  · rw [← table3 j, e]
    unfold basis
    by_cases h : col.val < 3
    · rw [dif_pos (by omega : j.val < 3)]
    · rw [dif_neg (by omega), if_neg (by omega), dif_pos (by omega : j.val - (4 - 1) + 3 < 2 * 3)]
      exact congrArg _ (Fin.ext (show col.val = j.val - (4 - 1) + 3 by omega))

variable {M : ArithModel} {p K k : ℕ} {A : CellArgs p K k} {X : Fin 2 → Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
  {H : Fin 2 → ℝ}

/-- The exact table in a column of a vertex function is at most 1 in modulus. -/
lemma vertex_bound (facts : CellFacts M A X H) (o : Fin 2) (r m : Fin (p + 2))
    (hm : m.val < 2 + o.val ∨ p - 1 ≤ m.val) : |X o r m| ≤ 1 := by
  have p4 := facts.p_lo
  have o2 := o.isLt
  have mp := m.isLt
  by_cases hl : m.val < p + (2 + o.val) - 1
  swap
  · rw [facts.table_zero o r m (not_lt.1 hl), abs_zero]; exact zero_le_one
  obtain ⟨W, c, hW, hb⟩ := facts.table_basis o
  have e := hb m hl
  have v : ∃ a : Fin (4 + 2) → ℝ, (∀ i, |a i| ≤ 1) ∧
      basis (2 + o.val) p W (fun n => (c n).val) m.val = ∑ i : Fin (4 + 2), C (a i) * legP i.val := by
    set col : Fin (2 * (2 + o.val)) :=
      ⟨if m.val < 2 + o.val then m.val else m.val - (p - 1) + (2 + o.val), by split_ifs <;> omega⟩ with hcol
    have cv : col.val = if m.val < 2 + o.val then m.val else m.val - (p - 1) + (2 + o.val) := rfl
    have bv : basis (2 + o.val) p W (fun n => (c n).val) m.val = vertex W col := by
      unfold basis
      by_cases h : m.val < 2 + o.val
      · rw [dif_pos h]
        exact congrArg _ (Fin.ext (show m.val = col.val by rw [cv, if_pos h]))
      · rw [dif_neg h, if_neg (by omega), dif_pos (by omega : m.val - (p - 1) + (2 + o.val) < 2 * (2 + o.val))]
        exact congrArg _ (Fin.ext (show m.val - (p - 1) + (2 + o.val) = col.val by rw [cv, if_neg h]))
    rw [bv]
    clear_value col
    clear cv bv hcol e
    obtain rfl | rfl : o = 0 ∨ o = 1 := by omega
    · exact vertex_two hW col
    · exact vertex_three hW col
  obtain ⟨a, a1, av⟩ := v
  set b : ℕ → ℝ := fun i =>
    (if h : i < p + 2 then X o ⟨i, h⟩ m else 0) - (if h : i < 4 + 2 then a ⟨i, h⟩ else 0) with hbdef
  have six : 4 + 2 ≤ p + 2 := by omega
  have s1 : ∑ i ∈ Finset.range (p + 2), C (if h : i < p + 2 then X o ⟨i, h⟩ m else 0) * legP i
      = ∑ i : Fin (p + 2), C (X o i m) * legP i.val := by
    rw [Finset.sum_range]
    exact Finset.sum_congr rfl fun i _ => by rw [dif_pos i.isLt]
  have s2 : ∑ i ∈ Finset.range (p + 2), C (if h : i < 4 + 2 then a ⟨i, h⟩ else 0) * legP i
      = ∑ i : Fin (4 + 2), C (a i) * legP i.val := by
    rw [← Finset.sum_subset (Finset.range_mono six) (fun i _ hi => by
      rw [dif_neg (by simpa using hi), C_0, zero_mul]), Finset.sum_range]
    exact Finset.sum_congr rfl fun i _ => by rw [dif_pos i.isLt]
  have zero : ∑ i ∈ Finset.range (p + 2), C (b i) * legP i = 0 := by
    simp only [hbdef, C_sub, sub_mul, Finset.sum_sub_distrib]
    rw [s1, s2, ← e, av, sub_self]
  have br := legP_indep (p + 2) b zero r.val r.isLt
  simp only [hbdef, dif_pos r.isLt] at br
  rw [sub_eq_zero.1 br]
  split_ifs
  · exact a1 _
  · rw [abs_zero]; exact zero_le_one

/-- Every entry of a scaled table is finite. -/
lemma table_fin (facts : CellFacts M A X H) {o side : Fin 2} {T : Fin (p + 2) → Fin (p + 2) → Float64Val}
    (h : T ∈ scaled M A o side) (r m : Fin (p + 2)) : (T r m).IsFin := by
  have hu : u ≤ 1 / 10 ^ 15 := u_le
  have hu0 := u_nonneg
  obtain ⟨c, hc, e⟩ := scaled_entry M h r m
  obtain ⟨cf, cerr, _, _⟩ := factor M facts hc
  obtain ⟨hf, herr, _⟩ := facts.table_err o r m
  rw [e, mul_rn_finite M hf cf]
  refine (roundRNVal_isFin_iff M).2 ?_
  unfold FactorOf at hc
  unfold kappa at cerr
  rcases hcol : column p o m.val with _ | (_ | ⟨s, n⟩)
  · simp only [hcol] at hc
    rw [Prog.mem_pure] at hc
    rw [hc, val_float64One, mul_one, rn_of_unbounded M (isFloat64Unbounded_val hf)]
    exact abs_val_le_omegaMax hf
  · simp only [hcol] at hc
    rw [Prog.mem_pure] at hc
    rw [hc, val_float64Zero, mul_zero, rn_zero, abs_zero]
    exact omegaMax_nonneg
  · simp only [hcol] at cerr
    have n2 := column_exp hcol
    have vc : m.val < 2 + o.val ∨ p - 1 ≤ m.val := by
      unfold column at hcol
      split_ifs at hcol with h1 h2 h3
      · exact Or.inr h1.1
      · exact Or.inl h2
      all_goals simp at hcol
    have x1 := vertex_bound facts o r m vc
    have t2 : |(A.hermite o r m).val| ≤ 2 := by
      have h1 := abs_sub_abs_le_abs_sub (A.hermite o r m).val (X o r m)
      have h2 : 2 * u * |X o r m| ≤ 1 / 2 * 1 :=
        mul_le_mul (by linarith) x1 (abs_nonneg _) (by norm_num)
      linarith
    obtain ⟨r1, r2⟩ := facts.ratio side s
    set t := H side / (A.scale side s).val with ht
    have t0 : 0 ≤ t := (zpow_nonneg zero_le_two _).trans r1
    have tn : t ^ n ≤ 2 ^ (800 : ℤ) := by
      have h1 : (1 : ℝ) ≤ 2 ^ (400 : ℤ) := one_le_zpow₀ one_le_two (by norm_num)
      have h3 : ((2 : ℝ) ^ (400 : ℤ)) ^ 2 = 2 ^ (800 : ℤ) := by
        rw [sq, ← zpow_add₀ two_ne_zero]; norm_num
      rw [← h3]
      exact (pow_le_pow_left₀ t0 r2 n).trans (pow_le_pow_right₀ h1 n2)
    have cb : |c.val| ≤ 2 * 2 ^ (800 : ℤ) := by
      have tp : 0 ≤ t ^ n := pow_nonneg t0 n
      have h1 := abs_sub_abs_le_abs_sub c.val (t ^ n)
      rw [abs_of_nonneg tp] at h1
      have h2 : 13 * u * t ^ n ≤ 1 * t ^ n := mul_le_mul_of_nonneg_right (by linarith) tp
      linarith
    have big : |(A.hermite o r m).val * c.val| ≤ 2 ^ (802 : ℤ) := by
      rw [abs_mul, show (802 : ℤ) = 1 + (1 + 800) by norm_num, zpow_add₀ two_ne_zero (1 : ℤ),
        zpow_add₀ two_ne_zero (1 : ℤ), zpow_one]
      exact mul_le_mul t2 cb (abs_nonneg _) zero_le_two
    exact abs_rn_le_omegaMax M (big.trans (two_zpow_le_omegaMax (by norm_num)))

end holds.enclosures.cellproof
