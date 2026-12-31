import Audit.holds.EnclosuresCellEntries

/-!
# `holds/enclosures.py`, `HoldErrors.cell`: the zeros of the tables

Helper file of `enclosures.lean`. One line of a table has at most 28 entries that are not 0. This comes from the
fact `table_basis`: at most 6 columns are vertex functions, and a bubble is an even or an odd polynomial.
-/

open NSOrbit NSOrbit.KitFloat Common Assume Polynomial
open holds.fields (legP basis vertex vertex_rows bubble jacobi)

namespace holds.enclosures.cellproof

lemma legP_neg (n : ℕ) : (legP n).comp (-X) = C ((-1 : ℝ) ^ n) * legP n := by
  refine Polynomial.funext fun x => ?_
  rw [eval_comp, eval_neg, eval_X, eval_mul, eval_C, holds.fields.legP_eval, holds.fields.legP_eval]
  unfold Cells.legendre
  have e : (1 : ℝ) - ((1 : ℝ) - -x) / 2 = (1 - x) / 2 := by ring
  rw [shiftedLegendre_eval_symm n (((1 : ℝ) - -x) / 2), e]

lemma jacobi_neg (a k : ℕ) : (jacobi a k).comp (-X) = C ((-1 : ℝ) ^ k) * jacobi a k := by
  refine Polynomial.funext fun x => ?_
  rw [eval_comp, eval_neg, eval_X, eval_mul, eval_C]
  unfold jacobi
  simp only [eval_mul, eval_C, eval_finsetSum, eval_pow, eval_add, eval_sub, eval_X, eval_one]
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_range_reflect (fun i => (-1 : ℝ) ^ k *
    ((((k + a).choose i : ℝ) * ((k + a).choose (k - i) : ℝ)) * (x + 1) ^ i * (x - 1) ^ (k - i))) (k + 1)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have e1 : k + 1 - 1 - i = k - i := by omega
  have e2 : k - (k - i) = i := by omega
  simp only [e1, e2]
  have h1 : -x + 1 = (-1) * (x - 1) := by ring
  have h2 : -x - 1 = (-1) * (x + 1) := by ring
  have h3 : (-1 : ℝ) ^ k = (-1) ^ i * (-1) ^ (k - i) := by rw [← pow_add]; congr 1; omega
  rw [h1, h2, mul_pow, mul_pow, h3]
  ring

lemma bubble_neg (nl k : ℕ) (c : ℝ) : (bubble nl k c).comp (-X) = C ((-1 : ℝ) ^ k) * bubble nl k c := by
  unfold bubble
  rw [mul_comp, mul_comp, jacobi_neg, C_comp, pow_comp, sub_comp, one_comp, pow_comp, X_comp, neg_sq]
  ring

/-- The Legendre polynomials are independent. -/
lemma legP_indep (n : ℕ) (a : ℕ → ℝ) (h : ∑ i ∈ Finset.range n, C (a i) * legP i = 0) : ∀ i < n, a i = 0 := by
  induction n with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ n ih =>
    have top : a n = 0 := by
      have h' := congrArg (fun q : ℝ[X] => q.coeff n) h
      simp only [finsetSum_coeff, coeff_zero, coeff_C_mul] at h'
      rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add] at h'
      · exact (mul_eq_zero.1 h').resolve_right (holds.fields.legP_coeff_ne n)
      · intro i hi
        rw [coeff_eq_zero_of_natDegree_lt (by
          rw [holds.fields.legP_natDegree]; exact Finset.mem_range.1 hi), mul_zero]
    rw [Finset.sum_range_succ, top, C_0, zero_mul, add_zero] at h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with w | w
    · exact ih h i w
    · rw [w]; exact top

/-- An even or odd polynomial has only Legendre coefficients of its own parity. -/
lemma parity {n k : ℕ} (a : Fin n → ℝ) (q : ℝ[X]) (hq : q = ∑ i : Fin n, C (a i) * legP i.val)
    (hn : q.comp (-X) = C ((-1 : ℝ) ^ k) * q) (i : Fin n) (hi : a i ≠ 0) : (i.val + k) % 2 = 0 := by
  have z : ∑ j : Fin n, C (((-1 : ℝ) ^ j.val - (-1) ^ k) * a j) * legP j.val = 0 := by
    have h1 : q.comp (-X) = ∑ j : Fin n, C ((-1 : ℝ) ^ j.val * a j) * legP j.val := by
      rw [hq, sum_comp]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comp, C_comp, legP_neg, C_mul]
      ring
    have h2 : C ((-1 : ℝ) ^ k) * q = ∑ j : Fin n, C ((-1 : ℝ) ^ k * a j) * legP j.val := by
      rw [hq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [C_mul, mul_assoc]
    have h3 := h1.symm.trans (hn.trans h2)
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h3
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h3
    rw [sub_mul, C_sub, sub_mul]
  set b : ℕ → ℝ := fun j => if h : j < n then ((-1 : ℝ) ^ j - (-1) ^ k) * a ⟨j, h⟩ else 0 with hb
  have zb : ∑ j ∈ Finset.range n, C (b j) * legP j = 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => C (b j) * legP j) n]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) z
    rw [hb]
    simp only [dif_pos j.isLt, Fin.eta]
  have w := legP_indep n b zb i.val i.isLt
  rw [hb] at w
  simp only [dif_pos i.isLt, Fin.eta] at w
  have e : (-1 : ℝ) ^ i.val = (-1) ^ k := sub_eq_zero.1 ((mul_eq_zero.1 w).resolve_right hi)
  by_contra odd
  have : (-1 : ℝ) ^ (i.val + k) = -1 := Odd.neg_one_pow (Nat.odd_iff.2 (by omega))
  rw [pow_add, e, ← mul_pow] at this
  norm_num at this

/-- One line of a table has at most 28 entries that are not 0. -/
lemma table_card (M : ArithModel) {p K k : ℕ} {A : CellArgs p K k}
    {X : Fin 2 → Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ} {H : Fin 2 → ℝ} (facts : CellFacts M A X H) (o : Fin 2)
    (r : Fin (p + 2)) : (Finset.univ.filter fun m => X o r m ≠ 0).card ≤ 28 := by
  have p4 := facts.p_lo
  have p47 := facts.p_hi
  have o2 := o.isLt
  obtain ⟨W, c, hW, hb⟩ := facts.table_basis o
  have low : ∀ m : Fin (p + 2), X o r m ≠ 0 → m.val < p + (2 + o.val) - 1 := by
    intro m h
    by_contra w
    exact h (facts.table_zero o r m (not_lt.1 w))
  have par : ∀ m : Fin (p + 2), X o r m ≠ 0 → 2 + o.val ≤ m.val → m.val < p - 1 →
      (r.val + (m.val - (2 + o.val))) % 2 = 0 := by
    intro m h h1 h2
    have e := hb m (low m h)
    have bub : basis (2 + o.val) p W (fun n => (c n).val) m.val
        = bubble (2 + o.val) (m.val - (2 + o.val)) ((c (m.val - (2 + o.val))).val) := by
      unfold basis
      rw [dif_neg (by omega), if_pos h2]
    exact parity (fun i => X o i m) _ e (by rw [bub]; exact bubble_neg _ _ _) r h
  refine (Finset.card_le_card_of_injOn (fun m : Fin (p + 2) => if m.val < 2 + o.val then m.val
      else if p - 1 ≤ m.val then 3 + (m.val - (p - 1)) else 6 + (m.val - (2 + o.val)) / 2)
    (t := Finset.range 28) (fun m hm => ?_) (fun a ha b hb' h => ?_)).trans (Finset.card_range _).le
  · have w := (Finset.mem_filter.1 hm).2
    have := low m w
    refine Finset.mem_range.2 ?_
    dsimp only
    split_ifs <;> omega
  · have wa := (Finset.mem_filter.1 ha).2
    have wb := (Finset.mem_filter.1 hb').2
    have la := low a wa
    have lb := low b wb
    refine Fin.ext ?_
    dsimp only at h
    by_cases a1 : a.val < 2 + o.val <;> by_cases b1 : b.val < 2 + o.val <;>
      by_cases a2 : p - 1 ≤ a.val <;> by_cases b2 : p - 1 ≤ b.val <;>
      simp only [a1, b1, a2, b2, if_true, if_false] at h <;> try omega
    all_goals
      have pa := par a wa (by omega) (by omega)
      have pb := par b wb (by omega) (by omega)
      omega

end holds.enclosures.cellproof
