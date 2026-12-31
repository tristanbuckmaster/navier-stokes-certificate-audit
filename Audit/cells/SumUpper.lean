import NSOrbit.Proofs.KitFloat
import NSOrbit.Proofs.LapRnd219Aux2

/-!
# An upper bound for a Python `sum` of numbers that are not negative

For the sums over the shifts in `cells/suprema_stage.py` (`charges_table`, lines 75-79) and `cells/leaf_data.py`
(`_mode`, lines 362-365). The proofs of `charges_table.contract` and
`CellBlock._mode.contract` need each such sum to be at most `10^305`. No line tests a sum. The rerun (`checks/underflow.py`, `checks/underflow_stage.py:42`) tests each product and
quotient inside a term: all are below `10^300`. So each term is below `10^301`, and `pySum_le_1e305` gives the bound of
the sum for at most 2000 terms. In Lean the test of the rerun is part of `FloatExpr.InRange` (`Noted`), which the two
contracts assume; `noted_le`, `mul_le`, `div_le`, `add_le` read the size from it. Not in Lean: that the rerun makes the
same terms as the stages.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd3a NSOrbit.LapRnd219Aux1
open scoped Classical

namespace cells.sum_upper

/-- One rounded addition of two numbers that are not negative grows by at most `1 + u`. -/
private lemma rn_add_le (M : ArithModel) {a b : ℝ} (ha : IsFloat64Unbounded a) (hb : IsFloat64Unbounded b) :
    M.rn (a + b) ≤ a + b + u * |a + b| := by
  have h := (abs_le.1 (NSOrbit.LapRnd219Aux1.rn_add_rel_err M ha hb)).2
  linarith only [h]

private lemma plain_fold (M : ArithModel) (L : ArithLibsV5) :
    ∀ (xs : List FloatExpr) (s : FloatExpr) (S : ℝ) (k : ℕ), 0 ≤ S → 0 ≤ (s.eval M L).val →
      (s.eval M L).val ≤ (1 + u) ^ k * S → (∀ x ∈ xs, 0 ≤ (x.eval M L).val) →
      (xs.foldl (fun a x => a + x) s).InRange M L →
      ((xs.foldl (fun a x => a + x) s).eval M L).val ≤
        (1 + u) ^ (k + xs.length) * (S + (xs.map fun x => (x.eval M L).val).sum)
  | [], s, S, k, _, _, h, _, _ => by simpa using h
  | x :: xs, s, S, k, S0, s0, h, h0, inr => by
    have first : ∀ (ys : List FloatExpr) (a : FloatExpr),
        (ys.foldl (fun a x => a + x) a).InRange M L → a.InRange M L := by
      intro ys
      induction ys with
      | nil => intro a t; exact t
      | cons y ys ih => intro a t; exact (ih (a + y) t).1
    have one : (s + x).InRange M L := first xs (s + x) inr
    have sf := NSOrbit.LapRnd219Aux1.eval_isFin_of_inRange one.1
    have xf := NSOrbit.LapRnd219Aux1.eval_isFin_of_inRange one.2.1
    have fin : (M.add_rn (s.eval M L) (x.eval M L)).IsFin := one.2.2
    have x0 : 0 ≤ (x.eval M L).val := h0 x (List.mem_cons_self ..)
    have val : ((s + x).eval M L).val = M.rn ((s.eval M L).val + (x.eval M L).val) :=
      NSOrbit.LapRnd219Aux1.add_rn_val M fin
    have u0 := u_nonneg
    have one_u : (1 : ℝ) ≤ 1 + u := by linarith only [u0]
    have v0 : 0 ≤ ((s + x).eval M L).val := by
      rw [val]; exact NSOrbit.LapRnd219Aux1.rn_nonneg M (add_nonneg s0 x0)
    have v1 : ((s + x).eval M L).val ≤ (1 + u) ^ (k + 1) * (S + (x.eval M L).val) := by
      rw [val]
      have r := rn_add_le M (isFloat64Unbounded_val sf) (isFloat64Unbounded_val xf)
      rw [abs_of_nonneg (add_nonneg s0 x0)] at r
      have grow : (s.eval M L).val + (x.eval M L).val ≤ (1 + u) ^ k * (S + (x.eval M L).val) := by
        rw [mul_add]
        exact add_le_add h (le_mul_of_one_le_left x0 (one_le_pow₀ one_u))
      have times := mul_le_mul_of_nonneg_right grow (le_trans zero_le_one one_u)
      rw [pow_succ]
      nlinarith only [r, times]
    have rest := plain_fold M L xs (s + x) (S + (x.eval M L).val) (k + 1) (add_nonneg S0 x0) v0 v1
      (fun y hy => h0 y (List.mem_cons_of_mem _ hy)) inr
    simp only [List.foldl_cons, List.length_cons, List.map_cons, List.sum_cons]
    rw [show k + (xs.length + 1) = k + 1 + xs.length by omega,
      show S + ((x.eval M L).val + (xs.map fun x => (x.eval M L).val).sum) =
        S + (x.eval M L).val + (xs.map fun x => (x.eval M L).val).sum by ring]
    exact rest

private lemma zero_val (M : ArithModel) (L : ArithLibsV5) : ((0 : FloatExpr).eval M L).val = 0 := by
  change (toFloat M ((0 : ℕ) : ℝ)).val = 0
  rw [Nat.cast_zero, NSOrbit.LapRnd219Aux1.toFloat_val_exact M RoundingBallsAux.isFloat64_zero]

private lemma pow_small {n : ℕ} (h : n ≤ 2000) : (1 + u) ^ n ≤ 1001 / 1000 := by
  have u0 := u_nonneg
  have nu : (n : ℝ) * u ≤ 1 / 10 ^ 6 := by
    have c : (n : ℝ) ≤ 2000 := by exact_mod_cast h
    refine (mul_le_mul_of_nonneg_right c u0).trans ?_
    rw [u_eq]; norm_num
  have nu0 : 0 ≤ (n : ℝ) * u := mul_nonneg (Nat.cast_nonneg _) u0
  have e : (1 + u) ^ n ≤ Real.exp ((n : ℝ) * u) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith only [u0]) (by linarith only [Real.add_one_le_exp u]) n
  have b := Real.exp_bound_div_one_sub_of_interval nu0 (lt_of_le_of_lt nu (by norm_num))
  refine e.trans (b.trans ?_)
  rw [div_le_iff₀ (by linarith only [nu])]
  linarith only [nu]

/-- A Python sum of at most 2000 numbers that are not negative is at most `1.001` times their exact sum. -/
theorem pySum_le (M : ArithModel) (L : ArithLibsV5) (cs : Bool) (xs : List FloatExpr) (few : xs.length ≤ 2000)
    (h0 : ∀ x ∈ xs, 0 ≤ (x.eval M L).val) (inr : (pySum cs xs).InRange M L) :
    ((pySum cs xs).eval M L).val ≤ 1001 / 1000 * (xs.map fun x => (x.eval M L).val).sum := by
  have S0 : 0 ≤ (xs.map fun x => (x.eval M L).val).sum := by
    refine List.sum_nonneg fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact h0 x hx
  have u0 := u_nonneg
  have z := zero_val M L
  cases cs with
  | false =>
    have t := plain_fold M L xs 0 0 0 le_rfl (by rw [z]) (by rw [z, mul_zero]) h0 inr
    rw [zero_add, zero_add] at t
    exact t.trans (mul_le_mul_of_nonneg_right (pow_small few) S0)
  | true =>
    set st := xs.foldl sumStep (0, 0) with hst
    have inr' : (sumCompensated xs).InRange M L := inr
    have cin : st.2.InRange M L := inr'.1
    have branch := inr'.2
    have sin : st.1.InRange M L := by
      split_ifs at branch with t
      · exact branch.1
      · exact branch
    have inv := NSOrbit.LapRnd219Aux2.sumCompensated_fold_inv M L xs (0, 0) 0 0 (by omega) le_rfl
      (by change 0 ≤ ((0 : FloatExpr).eval M L).val; rw [z])
      (by change ((0 : FloatExpr).eval M L).val ≤ 2 * 0; rw [z, mul_zero])
      (by change |((0 : FloatExpr).eval M L).val| ≤ _; rw [z]; simp)
      (by change |((0 : FloatExpr).eval M L).val + ((0 : FloatExpr).eval M L).val - 0| ≤ _; rw [z]; simp)
      h0 sin cin
    simp only [zero_add] at inv
    have err : |(st.1.eval M L).val + (st.2.eval M L).val - (xs.map fun x => (x.eval M L).val).sum| ≤
        4 * (xs.length : ℝ) ^ 2 * u ^ 2 * (xs.map fun x => (x.eval M L).val).sum := inv.2.2.2
    set S := (xs.map fun x => (x.eval M L).val).sum with hS
    have n2 : 4 * (xs.length : ℝ) ^ 2 * u ^ 2 ≤ 1 / 10 ^ 6 := by
      have c : (xs.length : ℝ) ≤ 2000 := by exact_mod_cast few
      have c2 : (xs.length : ℝ) ^ 2 ≤ 2000 ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) c 2
      have m := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c2 (show (0 : ℝ) ≤ 4 by norm_num))
        (sq_nonneg u)
      refine m.trans ?_
      rw [u_eq]; norm_num
    have err' := err.trans (mul_le_mul_of_nonneg_right n2 S0)
    have top : |(st.1.eval M L).val + (st.2.eval M L).val| ≤ (1 + 1 / 10 ^ 6) * S := by
      have a := abs_sub_abs_le_abs_sub ((st.1.eval M L).val + (st.2.eval M L).val) S
      rw [abs_of_nonneg S0] at a
      linarith only [a, err']
    have u1 : u ≤ 1 / 10 ^ 6 := by rw [u_eq]; norm_num
    change (if truthy (st.2.eval M L) then M.add_rn (st.1.eval M L) (st.2.eval M L) else st.1.eval M L).val ≤ _
    split_ifs with t
    · have fin : (M.add_rn (st.1.eval M L) (st.2.eval M L)).IsFin := by
        rw [if_pos t] at branch; exact branch.2.2
      rw [NSOrbit.LapRnd219Aux1.add_rn_val M fin]
      have r := rn_add_le M
        (isFloat64Unbounded_val (NSOrbit.LapRnd219Aux1.eval_isFin_of_inRange sin))
        (isFloat64Unbounded_val (NSOrbit.LapRnd219Aux1.eval_isFin_of_inRange cin))
      have a := le_abs_self ((st.1.eval M L).val + (st.2.eval M L).val)
      have m := mul_le_mul u1 top (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 6)
      linarith only [r, a, m, top, S0]
    · have c0 : (st.2.eval M L).val = 0 := by
        by_contra ne
        exact t ((NSOrbit.LapRnd219Aux1.truthy_iff_ne_zero
          (NSOrbit.LapRnd219Aux1.eval_isFin_of_inRange cin)).2 ne)
      rw [c0, add_zero] at top
      have a := le_abs_self (st.1.eval M L).val
      linarith only [a, top, S0]

/-- The form in which the two contracts ask: at most 2000 terms, each between 0 and `10^301`, give a sum of at most
`10^305`. The hypotheses hold for the empty list. -/
theorem pySum_le_1e305 (M : ArithModel) (L : ArithLibsV5) (cs : Bool) {α : Type} (term : α → FloatExpr)
    (l : List α) (few : l.length ≤ 2000)
    (size : ∀ x ∈ l, 0 ≤ ((term x).eval M L).val ∧ ((term x).eval M L).val ≤ 10 ^ 301)
    (inr : (pySum cs (l.map term)).InRange M L) : ((pySum cs (l.map term)).eval M L).val ≤ 10 ^ 305 := by
  have h := pySum_le M L cs (l.map term) (by rwa [List.length_map]) (fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact (size y hy).1) inr
  have s : ((l.map term).map fun x => (x.eval M L).val).sum ≤ (l.length : ℝ) * 10 ^ 301 := by
    rw [List.map_map]
    have t := List.sum_le_card_nsmul (l.map ((fun x : FloatExpr => (x.eval M L).val) ∘ term)) ((10 : ℝ) ^ 301)
      (fun y hy => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
        exact (size x hx).2)
    rwa [List.length_map, nsmul_eq_mul] at t
  have c : (l.length : ℝ) ≤ 2000 := by exact_mod_cast few
  have P : (0 : ℝ) ≤ 10 ^ 301 := by positivity
  have s' := s.trans (mul_le_mul_of_nonneg_right c P)
  have e : (10 : ℝ) ^ 305 = 10000 * 10 ^ 301 := by
    rw [show (305 : ℕ) = 4 + 301 from rfl, pow_add]; norm_num
  refine h.trans ?_
  rw [e]
  generalize (10 : ℝ) ^ 301 = X at P s' ⊢
  linarith only [s', P]

/-! ### The sizes of the terms, from the range test -/

lemma to_301 : (2 : ℝ) * 10 ^ 300 ≤ 10 ^ 301 := by
  rw [pow_succ (10 : ℝ) 300, mul_comm ((10 : ℝ) ^ 300)]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-- A product or quotient that the range test has noted is below the double nearest to `10^300`. -/
lemma noted_le (M : ArithModel) {v : Float64Val} {P : Prop} (h : Noted M v P) : v.val ≤ 2 * 10 ^ 300 := by
  have big : (10 : ℝ) ^ 300 ≤ 2 ^ (997 : ℤ) := by
    rw [show (997 : ℤ) = ((250 + 250 + 250 + 247 : ℕ) : ℤ) from rfl, zpow_natCast, show (300 : ℕ) = 150 + 150 from rfl,
      pow_add, pow_add, pow_add, pow_add]
    norm_num
  have top : (2 : ℝ) ^ (997 : ℤ) ≤ 2 * 10 ^ 300 := by
    rw [show (997 : ℤ) = ((250 + 250 + 250 + 247 : ℕ) : ℤ) from rfl, zpow_natCast, show (300 : ℕ) = 150 + 150 from rfl,
      pow_add, pow_add, pow_add, pow_add]
    norm_num
  have hf := RoundingBallsAux.isFloat64_zpow 997 (by norm_num) (by norm_num)
  have le : M.rn (10 ^ 300) ≤ 2 ^ (997 : ℤ) := rn_le_of_le M hf.1 big
  have ab : |M.rn (10 ^ 300)| ≤ omegaMax := by
    rw [abs_of_nonneg (NSOrbit.LapRnd219Aux1.rn_nonneg M (by positivity))]
    exact le.trans ((le_abs_self _).trans hf.2)
  have f : (toFloat M (10 ^ 300)).IsFin := (roundRNVal_isFin_iff M).2 ab
  have tv : (toFloat M (10 ^ 300)).val = M.rn (10 ^ 300) := roundRNVal_val M f
  obtain ⟨fv, lt, -⟩ := h
  obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin fv
  obtain ⟨y, hy, e⟩ := exists_finite_of_isFin f
  rw [e] at lt tv
  change |x| < y at lt
  change y = M.rn (10 ^ 300) at tv
  exact ((le_abs_self x).trans lt.le).trans (tv.le.trans (le.trans top))

lemma mul_le (M : ArithModel) (L : ArithLibsV5) {a b : FloatExpr} (h : (a * b).InRange M L) :
    ((a * b).eval M L).val ≤ 2 * 10 ^ 300 := noted_le M h.2.2

lemma div_le (M : ArithModel) (L : ArithLibsV5) {a b : FloatExpr} (h : (a / b).InRange M L) :
    ((a / b).eval M L).val ≤ 2 * 10 ^ 300 := noted_le M h.2.2

lemma add_le (M : ArithModel) (L : ArithLibsV5) {a b : FloatExpr} (h : (a + b).InRange M L)
    (ha : (a.eval M L).val ≤ 2 * 10 ^ 300) (hb : (b.eval M L).val ≤ 2 * 10 ^ 300) :
    ((a + b).eval M L).val ≤ 10 ^ 301 := by
  have val : ((a + b).eval M L).val = M.rn ((a.eval M L).val + (b.eval M L).val) :=
    NSOrbit.LapRnd219Aux1.add_rn_val M h.2.2
  have big : (4 : ℝ) * 10 ^ 300 ≤ 2 ^ (999 : ℤ) := by
    rw [show (999 : ℤ) = ((250 + 250 + 250 + 249 : ℕ) : ℤ) from rfl, zpow_natCast, show (300 : ℕ) = 150 + 150 from rfl,
      pow_add, pow_add, pow_add, pow_add]
    norm_num
  have top : (2 : ℝ) ^ (999 : ℤ) ≤ 10 ^ 301 := by
    rw [show (999 : ℤ) = ((250 + 250 + 250 + 249 : ℕ) : ℤ) from rfl, zpow_natCast, show (301 : ℕ) = 150 + 151 from rfl,
      pow_add, pow_add, pow_add, pow_add]
    norm_num
  have hf := RoundingBallsAux.isFloat64_zpow 999 (by norm_num) (by norm_num)
  have sum : (a.eval M L).val + (b.eval M L).val ≤ 4 * 10 ^ 300 := (add_le_add ha hb).trans (le_of_eq (by ring))
  rw [val]
  exact (rn_le_of_le M hf.1 (sum.trans big)).trans top

end cells.sum_upper

#print axioms cells.sum_upper.pySum_le
#print axioms cells.sum_upper.pySum_le_1e305
