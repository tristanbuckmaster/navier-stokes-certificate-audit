import Audit.cells.budgets
import Audit.cells.leaf_setup
import NSOrbit.Proofs.Rnd218Main
import NSOrbit.Proofs.OutsideV5WitnessMain

/-!
# `cells/charges.py`: the charges of the model errors

Page: `charges.md`. Here: `upward`, `below`, `tail_perp`, `RemainderCharges.field_constants`,
`RemainderCharges._row_numbers` (one step, line 298), `RemainderCharges.long_harmonic_terms`,
`RemainderCharges.band_charges`, `RemainderCharges.deactivated_charges` and `RemainderCharges.mode_charges`
(`lower_weight` is `shade_down`, which the two callers in the leaves and in the side conditions pass, and whose formula
the rerun repeats).

`M` is the rounded arithmetic. `L` is the library: here only the powers `**` of Python's C library matter (the squares
of the bounds, and the root of 8 in `KAPPA_9`). `OutsideFactsV5 M L` is the supporting files' list of what such a library does
(relative error at most `8 u` for a power; `Assumptions.md`, section 5, gives `2 u` for a square). The bounds of a
cell, `CellBounds`, and the chosen weights, `FreeNumbers`, are the records of the supporting statements.

The three host functions with long formulas are the expression trees of the supporting definitions
(`NSOrbit.Rnd3a.longHarmonicTerms`, `tailPerp`, `bandCharges`, `deactivatedCharges`): one node for each operation of
the program, in its order. The contracts of `band_charges`, `deactivated_charges`
and `mode_charges` rest on lemmas of the supporting files.
`long_harmonic_terms` is proved here from the sizes of its inputs, without a hypothesis on the rerun.

A hypothesis `in_range` says: no product, quotient or square of the call underflows or overflows, and no sum
overflows. Supplier: the rerun, `checks/underflow.py:104-171`, a later test (`charges.md`, "The rerun").

`upward` and `below` are proved directly: the supporting theorems for them ask that the products be in the
normal range and below `10^300`, and the page does not ask this.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd3a Common cells.budgets

namespace cells.charges

/-! ### `upward` -/

open Classical in
/-- `upward`, lines 43-45. `RAISE` (line 25) is the number `UP`. -/
noncomputable def upward (M : ArithModel) (v : Float64Val) : Float64Val :=
  M.add_rn (M.mul_rn v (UP M)) (if truthy v then lit M (1 / 10 ^ 300) else float64Zero)

lemma toFloat_zero (M : ArithModel) : toFloat M ((0 : ℕ) : ℝ) = float64Zero := by
  rw [Nat.cast_zero]
  exact roundRNVal_eq_self M isFloat64_zero

/-- The definition is the formula of the supporting statements. -/
lemma old_upward (M : ArithModel) (L : ArithLibsV5) (X : FloatExpr) :
    (NSOrbit.Rnd3a.upward X).eval M L = upward M (X.eval M L) := by
  have h300 : ((OfScientific.ofScientific 1 true 300 : ℚ) : ℝ) = 1 / 10 ^ 300 := by
    rw [Rat.cast_ofScientific, Lean.Grind.LawfulOfScientific.ofScientific_def]
    simp
  change M.add_rn (M.mul_rn (X.eval M L) (NSOrbit.Rnd3a.UP.eval M L))
    (@ite Float64Val (truthy (X.eval M L)) (Classical.propDecidable _)
      (toFloat M ((OfScientific.ofScientific 1 true 300 : ℚ) : ℝ)) (toFloat M ((0 : ℕ) : ℝ))) = _
  rw [old_UP, h300, toFloat_zero]
  rfl

private lemma h300 (M : ArithModel) : (lit M (1 / 10 ^ 300)).IsFin ∧ (1 - u) * (1 / 10 ^ 300) ≤ (lit M (1 / 10 ^ 300)).val ∧
    0 < (lit M (1 / 10 ^ 300)).val := by
  obtain ⟨a, b, -, c⟩ := lit_pos M (x := 1 / 10 ^ 300) le_rfl
    (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))
  exact ⟨a, b, c⟩

lemma upward_zero (M : ArithModel) : upward M float64Zero = float64Zero := by
  have t : ¬ truthy float64Zero := fun h => h rfl
  unfold upward
  rw [if_neg t, mul_rn_zero_left M (UP_val M).1]
  exact add_rn_zero_zero M

private lemma upward_finite (M : ArithModel) {v : Float64Val} (hv : v.IsFin) (v0 : 0 ≤ v.val) :
    upward M v = .posInf ∨
      ((upward M v).IsFin ∧ (1 + 9000 * u) * v.val ≤ (upward M v).val) := by
  rcases v0.eq_or_lt with z | pos
  · right
    have : v = float64Zero := eq_of_isFin_val hv isFin_float64Zero (by rw [← z, val_float64Zero])
    subst this
    rw [upward_zero]
    exact ⟨isFin_float64Zero, by rw [val_float64Zero, mul_zero]⟩
  have hu := u_nonneg
  obtain ⟨Uf, Uv⟩ := UP_val M
  obtain ⟨hf, hlo, h0⟩ := h300 M
  have t : truthy v := by
    obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin hv
    exact ne_of_gt pos
  have e : upward M v = M.add_rn (M.mul_rn v (UP M)) (lit M (1 / 10 ^ 300)) := by
    unfold upward; rw [if_pos t]
  have U1 : (1 : ℝ) ≤ 1 + 9008 * u := by linarith
  have x0 : 0 ≤ v.val * (UP M).val := by rw [Uv]; exact mul_nonneg v0 (zero_le_one.trans U1)
  have m : M.mul_rn v (UP M) = .posInf ∨
      ((M.mul_rn v (UP M)).IsFin ∧ (M.mul_rn v (UP M)).val = M.rn (v.val * (1 + 9008 * u))) := by
    rw [mul_rn_finite M hv Uf]
    rcases rn_or_top M (le_trans (neg_nonpos.2 omegaMax_nonneg) x0) with h | ⟨a, b⟩
    · exact Or.inl h
    · exact Or.inr ⟨a, by rw [b, Uv]⟩
  rcases m with m | ⟨mf, mv⟩
  · left
    rw [e, m, add_top_left M (Or.inl hf)]
  have V := isFloat64Unbounded_val hv
  have vm : v.val ≤ (M.mul_rn v (UP M)).val := by
    rw [mv]; exact le_rn_of_le M V (le_mul_of_one_le_right v0 U1)
  have s0 : 0 ≤ (M.mul_rn v (UP M)).val + (lit M (1 / 10 ^ 300)).val := add_nonneg (v0.trans vm) h0.le
  rw [e, add_rn_finite M mf hf]
  rcases rn_or_top M (le_trans (neg_nonpos.2 omegaMax_nonneg) s0) with h | ⟨rf, rv⟩
  · exact Or.inl h
  refine Or.inr ⟨rf, ?_⟩
  rw [rv]
  have r1 := rn_add_ge M (isFloat64Unbounded_val mf) (isFloat64Unbounded_val hf) s0
  refine le_trans ?_ r1
  by_cases big : (2 : ℝ) ^ (-1000 : ℤ) ≤ v.val
  · have n : (2 : ℝ) ^ (-1022 : ℤ) ≤ v.val * (1 + 9008 * u) :=
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans (big.trans (le_mul_of_one_le_right v0 U1))
    have m1 : (1 - u) * (v.val * (1 + 9008 * u)) ≤ (M.mul_rn v (UP M)).val := by
      rw [mv]; exact rn_ge_of_normal M n
    have m2 : (1 - u) * (v.val * (1 + 9008 * u)) ≤ (M.mul_rn v (UP M)).val + (lit M (1 / 10 ^ 300)).val := by
      linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left m2 one_sub_u_nonneg)
    have k : 1 + 9000 * u ≤ (1 - u) * ((1 - u) * (1 + 9008 * u)) := by unfold u; norm_num
    have := mul_le_mul_of_nonneg_right k v0
    linarith
  · have small : v.val ≤ 1 / 10 ^ 300 := by
      refine (not_le.1 big).le.trans ?_
      have h : (10 : ℝ) ^ 300 ≤ 2 ^ 1000 := by
        calc (10 : ℝ) ^ 300 = (10 ^ 3) ^ 100 := by rw [← pow_mul]
          _ ≤ (2 ^ 10) ^ 100 := pow_le_pow_left₀ (by positivity) (by norm_num) _
          _ = 2 ^ 1000 := by rw [← pow_mul]
      rw [show (2 : ℝ) ^ (-1000 : ℤ) = 1 / 2 ^ 1000 by rw [zpow_neg, one_div]; norm_cast]
      exact one_div_le_one_div_of_le (by positivity) h
    have p : (0 : ℝ) ≤ 1 / 10 ^ 300 := by positivity
    have m2 : v.val + (1 - u) * (1 / 10 ^ 300) ≤ (M.mul_rn v (UP M)).val + (lit M (1 / 10 ^ 300)).val :=
      add_le_add vm hlo
    refine le_trans ?_ (mul_le_mul_of_nonneg_left m2 one_sub_u_nonneg)
    have k : 9001 * u ≤ (1 - u) * (1 - u) := by unfold u; norm_num
    have a := mul_le_mul_of_nonneg_left small (show 0 ≤ 9001 * u by positivity)
    have b := mul_le_mul_of_nonneg_right k p
    nlinarith

theorem upward.contract (M : ArithModel) (v : Float64Val) (nonneg : NonNegOrInf v) :
    (v = float64Zero → upward M v = float64Zero) ∧
    (v.IsFin → upward M v = .posInf ∨ ((upward M v).IsFin ∧ (1 + 9000 * u) * v.val ≤ (upward M v).val)) ∧
    (∀ (k : ℕ) (v₀ : ℝ), k ≤ 5000 → 0 ≤ v₀ → v.IsFin → (1 - u) ^ k * v₀ ≤ v.val →
      upward M v = .posInf ∨ ((upward M v).IsFin ∧ (1 + 3900 * u) * v₀ ≤ (upward M v).val ∧ v₀ ≤ (upward M v).val)) ∧
    (v = .posInf → upward M v = .posInf) ∧
    (v = .nan → upward M v = .nan) := by
  obtain ⟨Uf, Uv⟩ := UP_val M
  have hu := u_nonneg
  refine ⟨fun h => h ▸ upward_zero M, fun h => upward_finite M h (nonneg.2 h), ?_, ?_, ?_⟩
  · intro k v₀ hk h0 hv count
    refine (upward_finite M hv (nonneg.2 hv)).imp_right fun ⟨rf, r⟩ => ?_
    have bern : 1 - (k : ℝ) * u ≤ (1 - u) ^ k := by
      have h := one_add_mul_le_pow (a := -u) (by linarith [u_lt_one]) k
      rw [← sub_eq_add_neg] at h
      linarith
    have k5 : (k : ℝ) ≤ 5000 := by exact_mod_cast hk
    have low : 1 - 5000 * u ≤ (1 - u) ^ k :=
      le_trans (by have := mul_le_mul_of_nonneg_right k5 hu; linarith) bern
    have c : 1 + 3900 * u ≤ (1 + 9000 * u) * (1 - 5000 * u) := by unfold u; norm_num
    have a : (1 + 3900 * u) * v₀ ≤ (upward M v).val := by
      refine le_trans (mul_le_mul_of_nonneg_right c h0) (le_trans ?_ r)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right low h0).trans count) (by positivity)
    refine ⟨rf, a, le_trans (le_mul_of_one_le_left h0 (by linarith)) a⟩
  · rintro rfl
    have t : truthy (.posInf : Float64Val) := trivial
    obtain ⟨hf, -, -⟩ := h300 M
    have m : M.mul_rn .posInf (UP M) = .posInf := by
      rw [M.mul_rn_eq]
      obtain ⟨x, hx, e⟩ := exists_finite_of_isFin Uf
      have x0 : 0 < x := by
        have h : (UP M).val = x := by rw [e]; rfl
        linarith
      rw [e]
      simp [ieeeMul, x0.ne', x0]
    unfold upward
    rw [if_pos t, m, add_top_left M (Or.inl hf)]
  · rintro rfl
    have m : M.mul_rn .nan (UP M) = .nan := by
      rw [M.mul_rn_eq]
      obtain ⟨x, hx, e⟩ := exists_finite_of_isFin Uf
      rw [e]; rfl
    unfold upward
    rw [m]
    exact add_rn_nan_left M

/-! ### `below` -/

/-- `below`, lines 48-50. -/
noncomputable def below (M : ArithModel) (a b : Float64Val) : Float64Val :=
  M.sub_rn (M.sub_rn a (M.mul_rn b (UP M))) (M.mul_rn (lit M (1 / 10 ^ 13)) (M.add_rn a.abs b.abs))

/-- The definition is the formula of the supporting statements. -/
lemma old_below (M : ArithModel) (L : ArithLibsV5) (A B : FloatExpr) :
    (NSOrbit.Rnd3a.below A B).eval M L = below M (A.eval M L) (B.eval M L) := by
  have h13 : ((OfScientific.ofScientific 1 true 13 : ℚ) : ℝ) = 1 / 10 ^ 13 := by norm_num
  change M.sub_rn (M.sub_rn (A.eval M L) (M.mul_rn (B.eval M L) (NSOrbit.Rnd3a.UP.eval M L)))
    (M.mul_rn (toFloat M ((OfScientific.ofScientific 1 true 13 : ℚ) : ℝ))
      (M.add_rn (A.eval M L).abs (B.eval M L).abs)) = _
  rw [old_UP, h13]
  rfl

private lemma sub_negInf (M : ArithModel) {x : Float64Val} (hx : x.IsFin ∨ x = .posInf) :
    M.sub_rn .negInf x = .negInf := by
  rw [M.sub_rn_eq]
  rcases x with ⟨y, hy⟩ | _ | _ | _ <;> first | rfl | simp [Float64Val.IsFin] at hx

private lemma sub_fin_top (M : ArithModel) {a : Float64Val} (ha : a.IsFin) : M.sub_rn a .posInf = .negInf := by
  rw [M.sub_rn_eq]
  obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin ha
  rfl

/-- `b₀` is the exact charge: `b` is within `k` roundings of it. For `b = 0` take `k = 0`, `b₀ = 0`. -/
theorem below.contract (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) (b0 : 0 ≤ b.val)
    (normal : b.val = 0 ∨ 2 ^ (-1022 : ℤ) ≤ b.val)
    {k : ℕ} {b₀ : ℝ} (hk : k ≤ 5000) (b₀0 : 0 ≤ b₀) (count : (1 - u) ^ k * b₀ ≤ b.val) :
    below M a b = .negInf ∨ ((below M a b).IsFin ∧ (below M a b).val ≤ a.val - b₀) := by
  have hu := u_nonneg
  obtain ⟨Uf, Uv⟩ := UP_val M
  obtain ⟨cf, clo, chi, c0⟩ := lit_pos M (x := 1 / 10 ^ 13)
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))
  have aa : a.abs.IsFin := isFin_abs_iff.2 ha
  have ab : b.abs.IsFin := isFin_abs_iff.2 hb
  have av : b.abs.val = b.val := by rw [val_abs, abs_of_nonneg b0]
  have U0 : (0 : ℝ) ≤ 1 + 9008 * u := by positivity
  have U1 : (1 : ℝ) ≤ 1 + 9008 * u := by linarith
  have bU : 0 ≤ b.val * (UP M).val := by rw [Uv]; exact mul_nonneg b0 U0
  have S0 : 0 ≤ |a.val| + b.val := add_nonneg (abs_nonneg _) b0
  have sx : M.add_rn a.abs b.abs = roundRNVal M.rn M.rn_mem (|a.val| + b.val) := by
    rw [add_rn_finite M aa ab, val_abs, av]
  have mul_c : M.mul_rn (lit M (1 / 10 ^ 13)) .posInf = .posInf := mul_pos_top M cf c0
  -- the product of `b` and `RAISE`
  have m : M.mul_rn b (UP M) = .posInf ∨
      ((M.mul_rn b (UP M)).IsFin ∧ (M.mul_rn b (UP M)).val = M.rn (b.val * (1 + 9008 * u))) := by
    rw [mul_rn_finite M hb Uf]
    rcases rn_or_top M (le_trans (neg_nonpos.2 omegaMax_nonneg) bU) with h | ⟨p, q⟩
    · exact Or.inl h
    · exact Or.inr ⟨p, by rw [q, Uv]⟩
  -- the small term: `1e-13` times the sum of the two sizes
  have c1 : (lit M (1 / 10 ^ 13)).val ≤ 1 := chi.trans (by unfold u; norm_num)
  have t : M.mul_rn (lit M (1 / 10 ^ 13)) (M.add_rn a.abs b.abs) = .posInf ∨
      ((M.mul_rn (lit M (1 / 10 ^ 13)) (M.add_rn a.abs b.abs)).IsFin ∧
        (M.mul_rn (lit M (1 / 10 ^ 13)) (M.add_rn a.abs b.abs)).val =
          M.rn ((lit M (1 / 10 ^ 13)).val * M.rn (|a.val| + b.val))) := by
    rcases rn_or_top M (le_trans (neg_nonpos.2 omegaMax_nonneg) S0) with h | ⟨p, q⟩
    · exact Or.inl (by rw [sx, h, mul_c])
    · rw [← sx] at p q
      have T0 : 0 ≤ M.rn (|a.val| + b.val) := NSOrbit.KitFloat.rn_nonneg M S0
      have Tom : M.rn (|a.val| + b.val) ≤ omegaMax := q ▸ (abs_le.1 (abs_val_le_omegaMax p)).2
      have x0 : 0 ≤ (lit M (1 / 10 ^ 13)).val * (M.add_rn a.abs b.abs).val := by
        rw [q]; exact mul_nonneg c0.le T0
      have xom : (lit M (1 / 10 ^ 13)).val * (M.add_rn a.abs b.abs).val ≤ omegaMax := by
        rw [q]; exact (mul_le_of_le_one_left T0 c1).trans Tom
      rw [mul_rn_finite M cf p]
      have f := (roundRNVal_isFin_iff M).2 (abs_rn_le_omegaMax M (by rw [abs_of_nonneg x0]; exact xom))
      exact Or.inr ⟨f, by rw [roundRNVal_val M f, q]⟩
  rcases m with m | ⟨mf, mv⟩
  · left
    unfold below
    rw [m, sub_fin_top M ha]
    exact sub_negInf M (t.symm.imp_left And.left)
  have P0 : 0 ≤ M.rn (b.val * (1 + 9008 * u)) := NSOrbit.KitFloat.rn_nonneg M (mul_nonneg b0 U0)
  have dom : a.val - (M.mul_rn b (UP M)).val ≤ omegaMax := by
    have h := (abs_le.1 (abs_val_le_omegaMax ha)).2
    rw [mv]; linarith
  have d : M.sub_rn a (M.mul_rn b (UP M)) = .negInf ∨
      ((M.sub_rn a (M.mul_rn b (UP M))).IsFin ∧
        (M.sub_rn a (M.mul_rn b (UP M))).val = M.rn (a.val - M.rn (b.val * (1 + 9008 * u)))) := by
    rw [sub_rn_finite M ha mf]
    rcases rn_or_bot M dom with h | ⟨p, q⟩
    · exact Or.inl h
    · exact Or.inr ⟨p, by rw [q, mv]⟩
  rcases d with d | ⟨df, dv⟩
  · left
    unfold below
    rw [d]
    exact sub_negInf M (t.symm.imp_left And.left)
  rcases t with t | ⟨tf, tv⟩
  · left
    unfold below
    rw [t, sub_fin_top M df]
  have T0 : 0 ≤ M.rn ((lit M (1 / 10 ^ 13)).val * M.rn (|a.val| + b.val)) :=
    NSOrbit.KitFloat.rn_nonneg M (mul_nonneg c0.le (NSOrbit.KitFloat.rn_nonneg M S0))
  have rom : (M.sub_rn a (M.mul_rn b (UP M))).val -
      (M.mul_rn (lit M (1 / 10 ^ 13)) (M.add_rn a.abs b.abs)).val ≤ omegaMax := by
    have h := (abs_le.1 (abs_val_le_omegaMax df)).2
    rw [tv]; linarith
  unfold below
  rw [sub_rn_finite M df tf]
  rcases rn_or_bot M rom with h | ⟨rf, rv⟩
  · exact Or.inl h
  refine Or.inr ⟨rf, ?_⟩
  rw [rv, dv, tv]
  have A := isFloat64Unbounded_val ha
  set c := (lit M (1 / 10 ^ 13)).val with hc
  set P := M.rn (b.val * (1 + 9008 * u)) with hP
  set S := M.rn (|a.val| + b.val) with hS
  set C := M.rn (c * S) with hC
  set D := M.rn (a.val - P) with hD
  have Df : IsFloat64Unbounded D := M.rn_mem _
  have Cf : IsFloat64Unbounded C := M.rn_mem _
  rcases normal with z | big
  · -- `b = 0`: the charge is 0
    have P00 : P = 0 := by rw [hP, z, zero_mul, rn_zero]
    have Da : D = a.val := by rw [hD, P00, sub_zero]; exact rn_of_unbounded M A
    have b00 : b₀ = 0 := by
      refine le_antisymm ?_ b₀0
      rw [z] at count
      exact nonpos_of_mul_nonpos_right count (pow_pos one_sub_u_pos k)
    rw [b00, sub_zero, ← Da]
    exact rn_le_of_le M Df (by linarith)
  · have s0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |a.val| + b.val := big.trans (le_add_of_nonneg_left (abs_nonneg _))
    have P1 : (1 - u) * (b.val * (1 + 9008 * u)) ≤ P :=
      rn_ge_of_normal M (big.trans (le_mul_of_one_le_right b0 U1))
    have P2 : P ≤ (1 + u) * (b.val * (1 + 9008 * u)) :=
      rn_le_of_normal M (big.trans (le_mul_of_one_le_right b0 U1))
    have S1 : (1 - u) * (|a.val| + b.val) ≤ S := by
      have h := rn_add_ge M (isFloat64Unbounded_abs A) (isFloat64Unbounded_val hb) S0
      exact h
    have C1 : (1 - u) * (c * S) - etaMin / 2 ≤ C := rn_ge M (mul_nonneg c0.le (NSOrbit.KitFloat.rn_nonneg M S0))
    have e4 : etaMin / 2 ≤ u * (|a.val| + b.val) := by
      rw [etaMin_half_eq_u_mul]; exact mul_le_mul_of_nonneg_left s0 hu
    have cl : 900 * u ≤ c := le_trans (by unfold u; norm_num) clo
    have C2 : 890 * u * (|a.val| + b.val) ≤ (1 - u) * C := by
      have h1 := mul_le_mul cl S1 (mul_nonneg one_sub_u_nonneg S0) c0.le
      have h2 := mul_le_mul_of_nonneg_left h1 one_sub_u_nonneg
      have h3 : (1 - u) * (900 * u * ((1 - u) * (|a.val| + b.val))) - u * (|a.val| + b.val) ≤ C := by linarith
      have h4 := mul_le_mul_of_nonneg_left h3 one_sub_u_nonneg
      have k : 890 ≤ (1 - u) * ((1 - u) * ((1 - u) * 900) - 1) := by unfold u; norm_num
      have h5 := mul_le_mul_of_nonneg_right k (mul_nonneg hu S0)
      nlinarith
    have e1 : |D - (a.val - P)| ≤ u * |a.val - P| := by
      have h := rn_add_err M A (isFloat64Unbounded_neg (M.rn_mem (b.val * (1 + 9008 * u))))
      rwa [← sub_eq_add_neg] at h
    have e2 : |M.rn (D - C) - (D - C)| ≤ u * |D - C| := by
      have h := rn_add_err M Df (isFloat64Unbounded_neg Cf)
      rwa [← sub_eq_add_neg] at h
    have aP : |a.val - P| ≤ 2 * (|a.val| + b.val) := by
      have h1 := abs_sub a.val P
      rw [abs_of_nonneg P0] at h1
      have k : (1 + u) * (1 + 9008 * u) ≤ 2 := by unfold u; norm_num
      have h2 := mul_le_mul_of_nonneg_left k b0
      have h3 := abs_nonneg a.val
      linarith
    have Dabs : |D| ≤ 3 * (|a.val| + b.val) := by
      have h1 := abs_sub_abs_le_abs_sub D (a.val - P)
      have u1 : u ≤ 1 / 2 := by unfold u; norm_num
      have h2 := mul_le_mul u1 aP (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      linarith
    have DC : |D - C| ≤ |D| + C := by
      have h := abs_sub D C
      rwa [abs_of_nonneg T0] at h
    have key : M.rn (D - C) ≤ a.val - P := by
      have h1 := (abs_le.1 e2).2
      have h2 := (abs_le.1 e1).2
      have h3 := mul_le_mul_of_nonneg_left (DC.trans (add_le_add Dabs le_rfl)) hu
      have h4 := mul_le_mul_of_nonneg_left aP hu
      have h5 := mul_nonneg hu S0
      linarith
    have Pb : b₀ ≤ P := by
      have bern : 1 - (k : ℝ) * u ≤ (1 - u) ^ k := by
        have h := one_add_mul_le_pow (a := -u) (by linarith [u_lt_one]) k
        rw [← sub_eq_add_neg] at h
        linarith
      have k5 : (k : ℝ) ≤ 5000 := by exact_mod_cast hk
      have low : 1 - 5000 * u ≤ (1 - u) ^ k :=
        le_trans (by have := mul_le_mul_of_nonneg_right k5 hu; linarith) bern
      have q : 1 ≤ (1 - 5000 * u) * ((1 - u) * (1 + 9008 * u)) := by unfold u; norm_num
      have h1 := (mul_le_mul_of_nonneg_right low b₀0).trans count
      have h2 := mul_le_mul_of_nonneg_right q b₀0
      have h3 : 0 ≤ (1 - u) * (1 + 9008 * u) := mul_nonneg one_sub_u_nonneg U0
      have h4 := mul_le_mul_of_nonneg_left h1 h3
      nlinarith
    linarith

/-! ### `tail_perp` -/

/-- `tail_perp`, lines 68-74. `x` holds the bounds of the cell, `f` the chosen weights. -/
noncomputable def tail_perp (M : ArithModel) (L : ArithLibsV5) (x : CellBounds) (f : FreeNumbers) :
    Float64Val × Float64Val × Float64Val :=
  ((tailPerp x f).1.eval M L, (tailPerp x f).2.1.eval M L, (tailPerp x f).2.2.eval M L)

lemma zero_div (M : ArithModel) {b : Float64Val} (hb : b.IsFin) (b0 : b.val ≠ 0) :
    M.div_rn float64Zero b = float64Zero := by
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin hb
  have h : M.div_rn (.finite 0 isFloat64_zero) (.finite y hy) = roundRNVal M.rn M.rn_mem (0 / y) :=
    M.div_rn_fin 0 isFloat64_zero y hy b0
  refine h.trans ?_
  rw [_root_.zero_div]
  exact roundRNVal_eq_self M isFloat64_zero

private lemma mul_zero_right (M : ArithModel) {a : Float64Val} (ha : a.IsFin) :
    M.mul_rn a float64Zero = float64Zero := by
  have h : IsFloat64 (a.val * float64Zero.val) := by
    rw [val_float64Zero, mul_zero]; exact isFloat64_zero
  rw [mul_rn_of_exact M ha isFin_float64Zero h]
  exact eq_of_isFin_val trivial isFin_float64Zero (show a.val * float64Zero.val = float64Zero.val by
    rw [val_float64Zero, mul_zero])

lemma sq_zero (M : ArithModel) (L : ArithLibsV5) (hL : OutsideFactsV5 M L) :
    (FloatExpr.sq (FloatExpr.held float64Zero)).eval M L = float64Zero := by
  have h := (hL.out10_lib_funcs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pySite 0 2 (Or.inr (by norm_num))
    (by norm_num)).1 (by norm_num)
  change toFloat M (L.powIntHost pySite 0 2) = float64Zero
  rw [h]
  exact roundRNVal_eq_self M isFloat64_zero

/-- `0 / b = 0` for every `b` that passes the test `b > 0`, also `b = +oo`. -/
lemma zero_div_pos (M : ArithModel) {b : Float64Val} (hb : flt float64Zero b) :
    M.div_rn float64Zero b = float64Zero := by
  rcases b with ⟨y, hy⟩ | _ | _ | _
  · exact zero_div M (b := .finite y hy) trivial (ne_of_gt (show (0 : ℝ) < y from hb))
  · exact M.div_rn_fin_posInf 0 isFloat64_zero
  · exact False.elim hb
  · exact False.elim hb

/-- The three tail entries vanish if the four bounds `p` are 0, the three `beta` are positive and `2 * υ_perp` is a
finite number. -/
lemma tail_zero (M : ArithModel) (L : ArithLibsV5) (hL : OutsideFactsV5 M L) (x : CellBounds) (f : FreeNumbers)
    (no_perp : x.pS = float64Zero ∧ x.pG = float64Zero ∧ x.pW = float64Zero ∧ x.pO = float64Zero)
    (two_ups : ((2 * FloatExpr.held f.upsilonPerp).eval M L).IsFin)
    (beta : ∀ b ∈ [f.beta1, f.beta2, f.beta3], flt float64Zero b) :
    tail_perp M L x f = (float64Zero, float64Zero, float64Zero) := by
  obtain ⟨pS, pG, pW, pO⟩ := no_perp
  have b1 := beta f.beta1 (by simp)
  have b2 := beta f.beta2 (by simp)
  have b3 := beta f.beta3 (by simp)
  have k9 : (kappa9.eval M L).IsFin := (NSOrbit.LapRnd219Aux1.kappa9_props M L hL).1
  have up : ∀ X : FloatExpr, X.eval M L = float64Zero → (NSOrbit.Rnd3a.upward X).eval M L = float64Zero :=
    fun X h => by rw [old_upward, h, upward_zero]
  have sqW : (2 * FloatExpr.held f.upsilonPerp * FloatExpr.sq (FloatExpr.held float64Zero)).eval M L =
      float64Zero := by
    change M.mul_rn ((2 * FloatExpr.held f.upsilonPerp).eval M L)
      ((FloatExpr.sq (FloatExpr.held float64Zero)).eval M L) = float64Zero
    rw [sq_zero M L hL]
    exact mul_zero_right M two_ups
  have kz : (kappa9 * FloatExpr.held float64Zero).eval M L = float64Zero := by
    change M.mul_rn (kappa9.eval M L) float64Zero = float64Zero
    exact mul_zero_right M k9
  unfold tail_perp tailPerp
  rw [pS, pG, pW, pO]
  refine Prod.ext (up _ ?_) (Prod.ext (up _ ?_) (up _ ?_))
  · change M.add_rn (M.div_rn float64Zero f.beta1)
      ((2 * FloatExpr.held f.upsilonPerp * FloatExpr.sq (FloatExpr.held float64Zero)).eval M L) = float64Zero
    rw [sqW, zero_div_pos M b1]
    exact add_rn_zero_zero M
  · change M.div_rn ((kappa9 * FloatExpr.held float64Zero).eval M L) f.beta2 = float64Zero
    rw [kz, zero_div_pos M b2]
  · change M.add_rn (M.div_rn ((kappa9 * FloatExpr.held float64Zero).eval M L) f.beta3)
      ((2 * FloatExpr.held f.upsilonPerp * FloatExpr.sq (FloatExpr.held float64Zero)).eval M L) = float64Zero
    rw [sqW, kz, zero_div_pos M b3]
    exact add_rn_zero_zero M

/-- `tail_perp`: in a certified run the four bounds `p` are 0 (data check, `count/count.py:123-126`), `υ_perp = 0`
and the three `beta` pass the test `> 0` of `free_numbers`. -/
theorem tail_perp.contract (M : ArithModel) (L : ArithLibsV5) (hL : OutsideFactsV5 M L)
    (x : CellBounds) (f : FreeNumbers)
    (no_perp : x.pS = float64Zero ∧ x.pG = float64Zero ∧ x.pW = float64Zero ∧ x.pO = float64Zero)
    (ups_perp : f.upsilonPerp = float64Zero)
    (beta : ∀ b ∈ [f.beta1, f.beta2, f.beta3], flt float64Zero b) :
    tail_perp M L x f = (float64Zero, float64Zero, float64Zero) := by
  refine tail_zero M L hL x f no_perp ?_ beta
  have two : ((2 : FloatExpr).eval M L).IsFin := by
    change (toFloat M ((2 : ℕ) : ℝ)).IsFin
    rw [Nat.cast_ofNat, show toFloat M 2 = .finite 2 NSOrbit.LapRnd219Aux1.isFloat64_two from roundRNVal_eq_self M NSOrbit.LapRnd219Aux1.isFloat64_two]
    trivial
  have q : (2 * FloatExpr.held f.upsilonPerp).eval M L = float64Zero := by
    change M.mul_rn ((2 : FloatExpr).eval M L) f.upsilonPerp = float64Zero
    rw [ups_perp]
    exact mul_zero_right M two
  rw [q]
  exact isFin_float64Zero

/-! ### One rounded operation between two bounds -/

/-- A stored number between `0` and `2 ^ e`. -/
private def Upto (e : ℤ) (v : Float64Val) : Prop := v.IsFin ∧ 0 ≤ v.val ∧ v.val ≤ 2 ^ e

private lemma Upto.mono {e e' : ℤ} {v : Float64Val} (h : Upto e v) (le : e ≤ e') : Upto e' v :=
  ⟨h.1, h.2.1, h.2.2.trans (zpow_le_zpow_right₀ one_le_two le)⟩

/-- The rounding of a number between `0` and `2 ^ e` is finite and lies there too. -/
private lemma rnd_le (M : ArithModel) {x : ℝ} {e : ℤ} (x0 : 0 ≤ x) (h : x ≤ 2 ^ e) (h1 : -1074 ≤ e) (h2 : e ≤ 1023) :
    Upto e (toFloat M x) ∧ (toFloat M x).val = M.rn x := by
  have f := NSOrbit.KitFloat.isFloat64_zpow h1 h2
  have r0 : 0 ≤ M.rn x := NSOrbit.KitFloat.rn_nonneg M x0
  have r1 : M.rn x ≤ 2 ^ e := rn_le_of_le M f.1 h
  have fin : (toFloat M x).IsFin := (roundRNVal_isFin_iff M).2 (by
    rw [abs_of_nonneg r0]
    exact r1.trans ((le_abs_self _).trans f.2))
  have v : (toFloat M x).val = M.rn x := roundRNVal_val M fin
  exact ⟨⟨fin, v.symm ▸ r0, v.symm ▸ r1⟩, v⟩

/-- Rounding loses at most the factor `1 - u` above the normal limit, and nothing at 0. -/
private lemma rn_low (M : ArithModel) {x : ℝ} (h : x = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ x) : (1 - u) * x ≤ M.rn x := by
  rcases h with rfl | h
  · simp [NSOrbit.KitFloat.rn_zero]
  · exact rn_ge_of_normal M h

private lemma normal_of {x : ℝ} {p : ℤ} (hp : -1022 ≤ p) (h : (2 : ℝ) ^ p ≤ x) : (2 : ℝ) ^ (-1022 : ℤ) ≤ x :=
  (zpow_le_zpow_right₀ one_le_two hp).trans h

private lemma prod_le {a b : ℝ} {p q : ℤ} (b0 : 0 ≤ b) (ha : a ≤ 2 ^ p) (hb : b ≤ 2 ^ q) : a * b ≤ 2 ^ (p + q) := by
  rw [zpow_add₀ (two_ne_zero)]
  exact mul_le_mul ha hb b0 (zpow_nonneg zero_le_two _)

private lemma prod_ge {a b : ℝ} {p q : ℤ} (ha : (2 : ℝ) ^ p ≤ a) (hb : (2 : ℝ) ^ q ≤ b) : (2 : ℝ) ^ (p + q) ≤ a * b := by
  rw [zpow_add₀ (two_ne_zero)]
  exact mul_le_mul ha hb (zpow_nonneg zero_le_two _) (le_trans (zpow_nonneg zero_le_two _) ha)

private lemma mul_step (M : ArithModel) {a b : Float64Val} {p q : ℤ} (ha : Upto p a) (hb : Upto q b)
    (h1 : -1074 ≤ p + q) (h2 : p + q ≤ 1023) :
    Upto (p + q) (M.mul_rn a b) ∧ (M.mul_rn a b).val = M.rn (a.val * b.val) := by
  rw [mul_rn_finite M ha.1 hb.1]
  exact rnd_le M (mul_nonneg ha.2.1 hb.2.1) (prod_le hb.2.1 ha.2.2 hb.2.2) h1 h2

private lemma zero_add_rn (M : ArithModel) {a : Float64Val} (ha : a.IsFin) : M.add_rn float64Zero a = a := by
  have h : IsFloat64 (float64Zero.val + a.val) := by
    rw [val_float64Zero, zero_add]; exact NSOrbit.KitFloat.isFloat64_val ha
  rw [add_rn_of_exact M isFin_float64Zero ha h]
  exact eq_of_isFin_val trivial ha (show float64Zero.val + a.val = a.val by rw [val_float64Zero, zero_add])

private lemma add_zero_rn (M : ArithModel) {a : Float64Val} (ha : a.IsFin) : M.add_rn a float64Zero = a := by
  have h : IsFloat64 (a.val + float64Zero.val) := by
    rw [val_float64Zero, add_zero]; exact NSOrbit.KitFloat.isFloat64_val ha
  rw [add_rn_of_exact M ha isFin_float64Zero h]
  exact eq_of_isFin_val trivial ha (show a.val + float64Zero.val = a.val by rw [val_float64Zero, add_zero])

private lemma flt_val {a b : Float64Val} (h : flt a b) (ha : a.IsFin) (hb : b.IsFin) : a.val < b.val := by
  obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin ha
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin hb
  exact h

/-- An admissible number of `__init__` (line 55) is 0 or lies between `2 ^ -333` and `2 ^ 333`. -/
private lemma adm_range (M : ArithModel) {v : Float64Val} (h : Admissible M v) :
    Upto 333 v ∧ (v.val = 0 ∨ (2 : ℝ) ^ (-333 : ℤ) ≤ v.val) := by
  obtain ⟨f, n⟩ := NSOrbit.LapRnd219Aux1.val_nonneg_of_admissible h
  rcases h with rfl | ⟨lo, hi⟩
  · exact ⟨⟨f, n, by rw [val_float64Zero]; exact zpow_nonneg zero_le_two _⟩, Or.inl val_float64Zero⟩
  have big : (10 : ℝ) ^ 100 ≤ 2 ^ (333 : ℤ) := by
    rw [zpow_ofNat, show (333 : ℕ) = 111 * 3 from rfl, pow_mul]; norm_num
  have small : (2 : ℝ) ^ (-333 : ℤ) ≤ 1 / 10 ^ 100 := by
    rw [zpow_neg, one_div]; exact inv_anti₀ (by positivity) big
  have one : (1 : ℝ) / 10 ^ 100 ≤ 2 ^ (0 : ℤ) := by
    rw [zpow_zero]; exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  obtain ⟨a, av⟩ := rnd_le M (x := 1 / 10 ^ 100) (e := 0) (by positivity) one (by norm_num) (by norm_num)
  obtain ⟨b, -⟩ := rnd_le M (x := 10 ^ 100) (e := 333) (by positivity) big (by norm_num) (by norm_num)
  have low : (2 : ℝ) ^ (-333 : ℤ) ≤ (toFloat M (1 / 10 ^ 100)).val := by
    rw [av]
    exact le_rn_of_le M (NSOrbit.KitFloat.isFloat64_zpow (by norm_num) (by norm_num)).1 small
  have l := flt_val lo a.1 f
  have r := flt_val hi f b.1
  exact ⟨⟨f, n, r.le.trans b.2.2⟩, Or.inr (low.trans l.le)⟩

private lemma small_const (M : ArithModel) {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) : Upto 0 (toFloat M x) :=
  (rnd_le M x0 (by rwa [zpow_zero]) (by norm_num) (by norm_num)).1

/-- `upward` of a number up to `2 ^ e` is finite, at most `2 ^ (e + 2)`, and at least the number. -/
private lemma up_step (M : ArithModel) {v : Float64Val} {e : ℤ} (h : Upto e v) (e0 : 0 ≤ e) (e1 : e ≤ 1020) :
    Upto (e + 2) (upward M v) ∧ v.val ≤ (upward M v).val := by
  classical
  obtain ⟨Uf, Uv⟩ := UP_val M
  have hu := u_nonneg
  have U2 : Upto 1 (UP M) := ⟨Uf, by rw [Uv]; positivity, by rw [Uv, zpow_one]; unfold u; norm_num⟩
  obtain ⟨m, mv⟩ := mul_step M h U2 (by omega) (by omega)
  have H : Upto 0 (if truthy v then lit M (1 / 10 ^ 300) else float64Zero) := by
    split_ifs
    · exact small_const M (by positivity) (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))
    · exact ⟨isFin_float64Zero, val_float64Zero.ge, by rw [val_float64Zero, zpow_zero]; exact zero_le_one⟩
  have two : (2 : ℝ) ^ (e + 2) = 2 ^ (e + 1) + 2 ^ (e + 1) := by
    rw [show e + 2 = (e + 1) + 1 by ring, zpow_add_one₀ (two_ne_zero)]; ring
  have one : (1 : ℝ) ≤ 2 ^ (e + 1) := one_le_zpow₀ one_le_two (by omega)
  have sum : (M.mul_rn v (UP M)).val + (if truthy v then lit M (1 / 10 ^ 300) else float64Zero).val ≤ 2 ^ (e + 2) := by
    have h0 := H.2.2
    rw [zpow_zero] at h0
    have h1 := m.2.2
    linarith
  obtain ⟨a, -⟩ := rnd_le M (add_nonneg m.2.1 H.2.1) sum (by omega) (by omega)
  have ea : upward M v = toFloat M ((M.mul_rn v (UP M)).val +
      (if truthy v then lit M (1 / 10 ^ 300) else float64Zero).val) := by
    unfold upward
    exact add_rn_finite M m.1 H.1
  have r : Upto (e + 2) (upward M v) := ea ▸ a
  refine ⟨r, ?_⟩
  rcases (upward.contract M v (nonNegOrInf_of_fin h.1 h.2.1)).2.1 h.1 with t | ⟨-, t⟩
  · have f := r.1
    rw [t] at f
    exact False.elim f
  · exact le_trans (le_mul_of_one_le_left h.2.1 (by linarith)) t

/-- A finite result of `upward` is at least any number of which the argument is within `k <= 5000` roundings. -/
private lemma up_ge (M : ArithModel) {v : Float64Val} (vf : v.IsFin) (v0 : 0 ≤ v.val) (uf : (upward M v).IsFin)
    {k : ℕ} (hk : k ≤ 5000) {z : ℝ} (z0 : 0 ≤ z) (c : (1 - u) ^ k * z ≤ v.val) : z ≤ (upward M v).val := by
  rcases (upward.contract M v (nonNegOrInf_of_fin vf v0)).2.2.1 k z hk z0 vf c with t | ⟨-, -, t⟩
  · rw [t] at uf
    exact False.elim uf
  · exact t

/-! ### `KAPPA_9` -/

lemma noted_small (M : ArithModel) {v : Float64Val} {P : Prop} (f : v.IsFin) (h1 : 1 / 2 ≤ v.val) (h2 : v.val ≤ 10) :
    Noted M v P := by
  have v0 : 0 < v.val := lt_of_lt_of_le (by norm_num) h1
  refine ⟨f, ?_, fun h => absurd h v0.ne', fun _ => ?_⟩
  · have om : (10 : ℝ) ^ 300 ≤ omegaMax := ten_pow_le_omegaMax (by norm_num)
    have tf : (toFloat M ((10 : ℝ) ^ 300)).IsFin :=
      (roundRNVal_isFin_iff M).2 (abs_rn_le_omegaMax M (by rw [abs_of_nonneg (by positivity)]; exact om))
    have l : (16 : ℝ) ≤ (toFloat M ((10 : ℝ) ^ 300)).val := by
      change 16 ≤ (roundRNVal M.rn M.rn_mem _).val
      rw [roundRNVal_val M tf]
      exact le_rn_of_le M ⟨1, 4, by norm_num, by norm_num, by norm_num⟩
        (le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (show 2 ≤ 300 by norm_num)))
    obtain ⟨y, hy, e⟩ := exists_finite_of_isFin tf
    obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin f
    rw [e] at l ⊢
    change |x| < y
    change 16 ≤ y at l
    change 0 < x at v0
    change x ≤ 10 at h2
    rw [abs_of_pos v0]
    linarith
  · rw [abs_of_pos v0]
    refine le_trans ?_ h1
    have h := zpow_le_zpow_right₀ (one_le_two : (1 : ℝ) ≤ 2) (show (-1022 : ℤ) ≤ -1 by norm_num)
    exact h.trans (by norm_num)

private lemma between (M : ArithModel) {x a b : ℝ} (ha : IsFloat64Unbounded a) (hb : IsFloat64Unbounded b)
    (h1 : a ≤ x) (h2 : x ≤ b) (a0 : 0 ≤ a) (b10 : b ≤ 10) :
    (toFloat M x).IsFin ∧ a ≤ (toFloat M x).val ∧ (toFloat M x).val ≤ b := by
  have r1 := le_rn_of_le M ha h1
  have r2 := rn_le_of_le M hb h2
  have om : (10 : ℝ) ≤ omegaMax := le_trans (le_self_pow₀ (by norm_num) (by norm_num)) ten_pow_100_le_omegaMax
  have f : (toFloat M x).IsFin := (roundRNVal_isFin_iff M).2 (by
    rw [abs_of_nonneg (a0.trans r1)]
    exact r2.trans (b10.trans om))
  have v : (toFloat M x).val = M.rn x := roundRNVal_val M f
  exact ⟨f, v.symm ▸ r1, v.symm ▸ r2⟩

lemma lit_fin (M : ArithModel) (q : ℝ) (h : |q| ≤ 10) : (toFloat M q).IsFin :=
  (roundRNVal_isFin_iff M).2 (abs_rn_le_omegaMax M
    (h.trans (le_trans (le_self_pow₀ (by norm_num) (by norm_num)) ten_pow_100_le_omegaMax)))

lemma UP_inRange (M : ArithModel) (L : ArithLibsV5) :
    NSOrbit.Rnd3a.UP.InRange M L ∧ (NSOrbit.Rnd3a.UP.eval M L).IsFin := by
  have f : (NSOrbit.Rnd3a.UP.eval M L).IsFin := by rw [old_UP]; exact (UP_val M).1
  refine ⟨?_, f⟩
  change (toFloat M ((1 : ℕ) : ℝ)).IsFin ∧
    (toFloat M ((OfScientific.ofScientific 1 true 12 : ℚ) : ℝ)).IsFin ∧ (NSOrbit.Rnd3a.UP.eval M L).IsFin
  exact ⟨lit_fin M _ (by norm_num), lit_fin M _ (by norm_num), f⟩

/-- `KAPPA_9` passes the rerun. -/
lemma kappa9_inRange (M : ArithModel) (L : ArithLibsV5) (hL : OutsideFactsV5 M L) :
    kappa9.InRange M L ∧ (kappa9.eval M L).IsFin ∧ (kappa9.eval M L).val ≤ 8 := by
  have s2 : 2 ≤ Real.sqrt 8 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have s3 : Real.sqrt 8 ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have rel := hL.out10_lib_funcs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pySite 8 (1 / 2) (by norm_num)
  rw [show (8 : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt 8 from (Real.sqrt_eq_rpow 8).symm] at rel
  have s0 : 0 ≤ Real.sqrt 8 := Real.sqrt_nonneg _
  have om : (3 : ℝ) ≤ omegaMax :=
    le_trans (le_trans (by norm_num) (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 100 ≠ 0)))
      ten_pow_100_le_omegaMax
  have err : |L.powHost pySite 8 (1 / 2) - Real.sqrt 8| ≤ 8 * u * Real.sqrt 8 := by
    have h := rel.2.1
      (by rw [abs_of_nonneg s0]
          exact (zpow_le_zpow_right₀ (one_le_two : (1 : ℝ) ≤ 2) (show (-1022 : ℤ) ≤ 1 by norm_num)).trans
            (by rw [zpow_one]; exact s2))
      (by rw [abs_of_nonneg s0]; exact s3.trans om)
    rwa [abs_of_nonneg s0] at h
  have small : 8 * u * Real.sqrt 8 ≤ 1 / 2 := by
    have h : 8 * u ≤ 1 / 100 := by unfold u; norm_num
    have := mul_le_mul h s3 s0 (by norm_num : (0 : ℝ) ≤ 1 / 100)
    linarith
  obtain ⟨e1, e2⟩ := abs_le.1 err
  have one : IsFloat64Unbounded 1 := isFloat64Unbounded_one
  have four : IsFloat64Unbounded 4 := ⟨1, 2, by norm_num, by norm_num, by norm_num⟩
  have half : IsFloat64Unbounded (1 / 2) := ⟨1, -1, by norm_num, by norm_num, by norm_num⟩
  have eight : IsFloat64Unbounded 8 := ⟨1, 3, by norm_num, by norm_num, by norm_num⟩
  obtain ⟨pf, p1, p4⟩ := between M (x := L.powHost pySite 8 (1 / 2)) one four (by linarith) (by linarith)
    (by norm_num) (by norm_num)
  have e8 : toFloat M ((8 : ℕ) : ℝ) = .finite 8 isFloat64_eight := by
    rw [Nat.cast_ofNat]; exact roundRNVal_eq_self M isFloat64_eight
  have e3 : toFloat M ((3 : ℕ) : ℝ) = .finite 3 isFloat64_three := by
    rw [Nat.cast_ofNat]; exact roundRNVal_eq_self M isFloat64_three
  have pe : (FloatExpr.pow 8 (1 / 2)).eval M L = toFloat M (L.powHost pySite 8 (1 / 2)) := by
    change libValue M (fun x => L.powHost pySite x (1 / 2)) (toFloat M ((8 : ℕ) : ℝ)) = _
    rw [e8]
    rfl
  have p : (FloatExpr.pow 8 (1 / 2)).InRange M L := by
    refine ⟨?_, ?_⟩
    · change (toFloat M ((8 : ℕ) : ℝ)).IsFin
      rw [e8]; trivial
    · change Noted M ((FloatExpr.pow 8 (1 / 2)).eval M L) _
      rw [pe]
      exact noted_small M pf (le_trans (by norm_num) p1) (p4.trans (by norm_num))
  have three : (toFloat M ((3 : ℕ) : ℝ)).IsFin := by rw [e3]; trivial
  have pv0 : (toFloat M (L.powHost pySite 8 (1 / 2))).val ≠ 0 := by linarith
  have de : (FloatExpr.div 3 (FloatExpr.pow 8 (1 / 2))).eval M L =
      toFloat M (3 / (toFloat M (L.powHost pySite 8 (1 / 2))).val) := by
    change M.div_rn (toFloat M ((3 : ℕ) : ℝ)) ((FloatExpr.pow 8 (1 / 2)).eval M L) = _
    rw [pe, div_rn_finite M three pf pv0]
    rw [e3]
    rfl
  have q1 : 1 / 2 ≤ 3 / (toFloat M (L.powHost pySite 8 (1 / 2))).val := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  have q2 : 3 / (toFloat M (L.powHost pySite 8 (1 / 2))).val ≤ 4 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  obtain ⟨df, d1, d4⟩ := between M half four q1 q2 (by norm_num) (by norm_num)
  have d : (FloatExpr.div 3 (FloatExpr.pow 8 (1 / 2))).InRange M L := by
    refine ⟨three, p, ?_⟩
    change Noted M ((FloatExpr.div 3 (FloatExpr.pow 8 (1 / 2))).eval M L) _
    rw [de]
    exact noted_small M df d1 (d4.trans (by norm_num))
  obtain ⟨Uf, Uv⟩ := UP_val M
  have ke : kappa9.eval M L = toFloat M ((toFloat M (3 / (toFloat M (L.powHost pySite 8 (1 / 2))).val)).val *
      (1 + 9008 * u)) := by
    change M.mul_rn ((FloatExpr.div 3 (FloatExpr.pow 8 (1 / 2))).eval M L) (NSOrbit.Rnd3a.UP.eval M L) = _
    rw [de, old_UP, mul_rn_finite M df Uf, Uv]
    rfl
  have U1 : 1 ≤ 1 + 9008 * u := by linarith [u_nonneg]
  have U2 : 1 + 9008 * u ≤ 2 := by unfold u; norm_num
  have k1 := le_trans d1 (le_mul_of_one_le_right (le_trans (by norm_num) d1) U1)
  have k2 := mul_le_mul d4 U2 (le_trans zero_le_one U1) (by norm_num : (0 : ℝ) ≤ 4)
  obtain ⟨kf, kl, ku⟩ := between M half eight k1 (k2.trans (by norm_num)) (by norm_num) (by norm_num)
  have kf' : (kappa9.eval M L).IsFin := by rw [ke]; exact kf
  refine ⟨⟨d, (UP_inRange M L).1, ?_⟩, kf', ke.symm ▸ ku⟩
  change Noted M (kappa9.eval M L) _
  rw [ke]
  exact noted_small M kf kl (ku.trans (by norm_num))

/-! ### The long harmonics: the exact numbers `H_0, ..., H_4`

`Rnd3aB.longHExact (some j) x` is the tuple `(H_0(j), ..., H_4(j))` of the page (supporting definition): sums over the long
parts of the cell, at most one in a certified run. -/

/-- What one long part adds to the exact numbers. -/
private noncomputable def term (n : Option ℤ) (y : LongPart) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  letI := Classical.propDecidable (longHigh n y)
  let f0 : ℝ := if longHigh n y then 1 + 1 / y.beta.val else y.beta.val
  let f : ℝ := if n = none then max f0 y.beta.val else f0
  let uSrc : ℝ := if longHigh n y then y.upL.val + y.upH.val else y.upH.val
  let uRow : ℝ := if longHigh n y then y.upH.val else y.upL.val
  (f * y.eS.val, f * (3 / Real.sqrt 8) * y.eG.val, 2 * uSrc * y.eW.val ^ 2, 2 * uSrc * y.eO.val ^ 2, 1 / uRow)

private lemma longHExact_eq (n : Option ℤ) (x : CellBounds) :
    Rnd3aB.longHExact n x = x.hi.foldl (fun o y => o + term n y) 0 := by
  unfold Rnd3aB.longHExact
  congr 1

private lemma foldl_le {α β : Type} [AddCommMonoid β] (π : β →+ ℝ) (t t' : α → β) : ∀ (l : List α) (a a' : β),
    (∀ y ∈ l, π (t y) ≤ π (t' y)) → π a ≤ π a' →
    π (l.foldl (fun o y => o + t y) a) ≤ π (l.foldl (fun o y => o + t' y) a')
  | [], _, _, _, h => h
  | y :: l, a, a', ht, h => by
    refine foldl_le π t t' l _ _ (fun z hz => ht z (List.mem_cons_of_mem _ hz)) ?_
    rw [map_add, map_add]
    exact add_le_add h (ht y (List.mem_cons_self ..))

/-- The numbers computed for `n` also count for the mode number `j`: `n` is `None`, or each long part is on the same
side of `|.| > N` for both. For `n = 0` these are the `j` with `|j| ≤ N`. -/
def Covers (n : Option ℤ) (x : CellBounds) (j : ℤ) : Prop :=
  ∀ m, n = some m → ∀ y ∈ x.hi, ((y.N : ℤ) < |m| ↔ (y.N : ℤ) < |j|)

private lemma high_some (m : ℤ) (y : LongPart) : longHigh (some m) y ↔ (y.N : ℤ) < |m| :=
  ⟨fun h => h m rfl, fun h j e => by cases e; exact h⟩

private lemma high_none (y : LongPart) : longHigh none y := fun _ e => nomatch e

private lemma part_pos (M : ArithModel) {x : CellBounds} (tested : x.Tested M) {y : LongPart} (hy : y ∈ x.hi) :
    0 ≤ y.eS.val ∧ 0 ≤ y.eG.val ∧ 0 < y.beta.val ∧ 0 < y.upL.val ∧ 0 < y.upH.val := by
  have h := tested.2 y hy
  have a := fun v hv => NSOrbit.LapRnd219Aux1.val_nonneg_of_admissible (h.1 v hv)
  have p : ∀ v ∈ [y.beta, y.upL, y.upH], 0 < v.val := fun v hv => by
    refine NSOrbit.LapRnd219Aux1.val_of_flt_zero (a v ?_).1 (h.2 v hv)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
    tauto
  exact ⟨(a y.eS (by simp)).2, (a y.eG (by simp)).2, p _ (by simp), p _ (by simp), p _ (by simp)⟩

/-- The exact numbers of a covered mode number are at most those of `n` (`H_4` apart). -/
private lemma H_le (M : ArithModel) (x : CellBounds) (tested : x.Tested M) (n : Option ℤ) (j : ℤ)
    (cov : Covers n x j) :
    (Rnd3aB.longHExact (some j) x).1 ≤ (Rnd3aB.longHExact n x).1 ∧
    (Rnd3aB.longHExact (some j) x).2.1 ≤ (Rnd3aB.longHExact n x).2.1 ∧
    (Rnd3aB.longHExact (some j) x).2.2.1 ≤ (Rnd3aB.longHExact n x).2.2.1 ∧
    (Rnd3aB.longHExact (some j) x).2.2.2.1 ≤ (Rnd3aB.longHExact n x).2.2.2.1 := by
  have key : ∀ y ∈ x.hi, (term (some j) y).1 ≤ (term n y).1 ∧ (term (some j) y).2.1 ≤ (term n y).2.1 ∧
      (term (some j) y).2.2.1 ≤ (term n y).2.2.1 ∧ (term (some j) y).2.2.2.1 ≤ (term n y).2.2.2.1 := by
    intro y hy
    obtain ⟨eS0, eG0, b0, L0, H0⟩ := part_pos M tested hy
    have k9 : (0 : ℝ) ≤ 3 / Real.sqrt 8 := div_nonneg (by norm_num) (Real.sqrt_nonneg _)
    have main : ∀ f f' s s' : ℝ, f ≤ f' → s ≤ s' →
        f * y.eS.val ≤ f' * y.eS.val ∧ f * (3 / Real.sqrt 8) * y.eG.val ≤ f' * (3 / Real.sqrt 8) * y.eG.val ∧
        2 * s * y.eW.val ^ 2 ≤ 2 * s' * y.eW.val ^ 2 ∧ 2 * s * y.eO.val ^ 2 ≤ 2 * s' * y.eO.val ^ 2 :=
      fun f f' s s' h h' => ⟨mul_le_mul_of_nonneg_right h eS0,
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h k9) eG0,
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _),
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)⟩
    unfold term
    refine main _ _ _ _ ?_ ?_
    all_goals rcases n with _ | m
    · by_cases h : longHigh (some j) y
      · simp [h, high_none y]
      · simp [h, high_none y]
    · have e : longHigh (some m) y ↔ longHigh (some j) y := by
        rw [high_some, high_some]; exact cov m rfl y hy
      by_cases h : longHigh (some j) y
      · simp [h, e.2 h]
      · simp [h, mt e.1 h]
    · by_cases h : longHigh (some j) y
      · simp [h, high_none y]
      · simp [h, high_none y, L0.le]
    · have e : longHigh (some m) y ↔ longHigh (some j) y := by
        rw [high_some, high_some]; exact cov m rfl y hy
      by_cases h : longHigh (some j) y
      · simp [h, e.2 h]
      · simp [h, mt e.1 h]
  simp only [longHExact_eq]
  let π₁ : (ℝ × ℝ × ℝ × ℝ × ℝ) →+ ℝ := AddMonoidHom.fst ℝ _
  let π₂ : (ℝ × ℝ × ℝ × ℝ × ℝ) →+ ℝ := (AddMonoidHom.fst ℝ _).comp (AddMonoidHom.snd ℝ _)
  let π₃ : (ℝ × ℝ × ℝ × ℝ × ℝ) →+ ℝ := ((AddMonoidHom.fst ℝ _).comp (AddMonoidHom.snd ℝ _)).comp
    (AddMonoidHom.snd ℝ _)
  let π₄ : (ℝ × ℝ × ℝ × ℝ × ℝ) →+ ℝ := (((AddMonoidHom.fst ℝ _).comp (AddMonoidHom.snd ℝ _)).comp
    (AddMonoidHom.snd ℝ _)).comp (AddMonoidHom.snd ℝ _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact foldl_le π₁ (term (some j)) (term n) x.hi 0 0 (fun y hy => (key y hy).1) le_rfl
  · exact foldl_le π₂ (term (some j)) (term n) x.hi 0 0 (fun y hy => (key y hy).2.1) le_rfl
  · exact foldl_le π₃ (term (some j)) (term n) x.hi 0 0 (fun y hy => (key y hy).2.2.1) le_rfl
  · exact foldl_le π₄ (term (some j)) (term n) x.hi 0 0 (fun y hy => (key y hy).2.2.2) le_rfl

/-! ### `RemainderCharges.field_constants` -/

/-- `RemainderCharges.field_constants`, lines 240-258. `x` holds the bounds of the cell (`x.hi` the long parts),
`harmonics` the labels of the model, `W` all harmonics, `folded` those of the cell that are folded, and `classed`
those that lie in a class (`covered`, line 244). `C` is the dictionary; its entry `lambda_prime` is not touched and
is not in the record. The sorted harmonics that lines 246-247 store are read by `in_class_region` only (glue,
`Assumptions.md` N27). `cs` says whether Python's `sum` compensates (3.12 and later). -/
noncomputable def RemainderCharges.field_constants (M : ArithModel) (L : ArithLibsV5) (cs : Bool) (x : CellBounds)
    (W folded classed harmonics : Finset (ℤ × ℤ)) (C : FieldConstants) : Prog FieldConstants := do
  Prog.require (harmonics ⊆ W ∧ Disjoint harmonics folded ∧ (W \ harmonics) \ folded ⊆ classed)
  pure { C with
    lam := (fieldLambda cs x C.lam).eval M L
    g0 := (fieldG0 x C.g0).eval M L
    gPrime := (fieldGPrime cs x C.gPrime).eval M L }

/-- What the rerun says of the product in one `upward(v)`: `v * RAISE` is finite and below `1e300`
(`checks/underflow.py:104-171`, the test of line 206). -/
def Watched (M : ArithModel) (v : Float64Val) : Prop :=
  (M.mul_rn v (UP M)).IsFin ∧ flt (M.mul_rn v (UP M)).abs (toFloat M ((10 : ℝ) ^ 300))

/-- Python's `sum` of no number is 0, of one finite number it is that number, with and without the compensation. -/
private lemma sum_le_one (M : ArithModel) (L : ArithLibsV5) (cs : Bool) (l : List Float64Val) (h : l.length ≤ 1)
    (f : ∀ v ∈ l, v.IsFin) : (pySum cs (l.map FloatExpr.held)).eval M L = l.headD float64Zero := by
  classical
  have z : (0 : FloatExpr).eval M L = float64Zero := toFloat_zero M
  have nz : ¬ truthy float64Zero := fun c => c rfl
  rcases l with _ | ⟨a, l⟩
  · change _ = float64Zero
    cases cs
    · exact z
    · change (FloatExpr.ifNonzero 0 (0 + 0) 0).eval M L = float64Zero
      rw [FloatExpr.eval, z, if_neg nz]
  have nil : l = [] := by
    rw [List.length_cons] at h
    exact List.eq_nil_of_length_eq_zero (by omega)
  subst nil
  have af : a.IsFin := f a (List.mem_singleton_self a)
  have first : M.add_rn float64Zero a = a := zero_add_rn M af
  change _ = a
  cases cs
  · change M.add_rn ((0 : FloatExpr).eval M L) a = a
    rw [z, first]
  have t : ((0 : FloatExpr) + .held a).eval M L = a := by
    change M.add_rn ((0 : FloatExpr).eval M L) a = a
    rw [z, first]
  have self : M.sub_rn a a = float64Zero := by
    rw [sub_rn_finite M af af, sub_self]
    exact roundRNVal_eq_self M NSOrbit.KitFloat.isFloat64_zero
  have back : M.add_rn (M.sub_rn float64Zero a) a = float64Zero := by
    have n : IsFloat64 (-a.val) := NSOrbit.KitFloat.isFloat64_neg (NSOrbit.KitFloat.isFloat64_val af)
    have e : M.sub_rn float64Zero a = .finite (-a.val) n := by
      rw [sub_rn_finite M isFin_float64Zero af, val_float64Zero, zero_sub]
      exact roundRNVal_eq_self M n
    rw [e, add_rn_finite M (a := .finite _ n) trivial af]
    change roundRNVal M.rn M.rn_mem (-a.val + a.val) = float64Zero
    rw [neg_add_cancel]
    exact roundRNVal_eq_self M NSOrbit.KitFloat.isFloat64_zero
  have comp : ((0 : FloatExpr) + .ifAbsGe 0 (.held a) (0 - (0 + .held a) + .held a)
      (.held a - (0 + .held a) + 0)).eval M L = float64Zero := by
    have inner : (FloatExpr.ifAbsGe 0 (.held a) (0 - (0 + .held a) + .held a)
        (.held a - (0 + .held a) + 0)).eval M L = float64Zero := by
      rw [FloatExpr.eval]
      split_ifs
      · change M.add_rn (M.sub_rn ((0 : FloatExpr).eval M L) (((0 : FloatExpr) + .held a).eval M L)) a = float64Zero
        rw [t, z, back]
      · change M.add_rn (M.sub_rn a (((0 : FloatExpr) + .held a).eval M L)) ((0 : FloatExpr).eval M L) = float64Zero
        rw [t, z, self, add_rn_zero_zero M]
    change M.add_rn ((0 : FloatExpr).eval M L) ((FloatExpr.ifAbsGe 0 (.held a) (0 - (0 + .held a) + .held a)
      (.held a - (0 + .held a) + 0)).eval M L) = float64Zero
    rw [z, inner, add_rn_zero_zero M]
  change (FloatExpr.ifNonzero (0 + .ifAbsGe 0 (.held a) (0 - (0 + .held a) + .held a) (.held a - (0 + .held a) + 0))
    _ (0 + .held a)).eval M L = a
  rw [FloatExpr.eval, comp, if_neg nz, t]

/-- Under the rerun a number `>= 0` and its `upward` are finite. -/
private lemma watched_up (M : ArithModel) {v : Float64Val} (v0 : v.IsFin → 0 ≤ v.val) (w : Watched M v) :
    v.IsFin ∧ (upward M v).IsFin := by
  classical
  obtain ⟨wf, wlt⟩ := w
  have vf : v.IsFin := (mul_rn_isFin_args M wf).1
  refine ⟨vf, ?_⟩
  obtain ⟨Uf, Uv⟩ := UP_val M
  have hu := u_nonneg
  have big : (10 : ℝ) ^ 300 ≤ 2 ^ (999 : ℤ) := by
    have h : (10 : ℝ) ^ 100 ≤ 2 ^ (111 * 3) := by rw [pow_mul]; norm_num
    rw [zpow_ofNat, show (300 : ℕ) = 100 * 3 from rfl, show (999 : ℕ) = 111 * 3 * 3 from rfl, pow_mul (10 : ℝ),
      pow_mul (2 : ℝ) (111 * 3)]
    exact pow_le_pow_left₀ (by positivity) h 3
  obtain ⟨T, -⟩ := rnd_le M (x := (10 : ℝ) ^ 300) (e := 999) (by positivity) big (by norm_num) (by norm_num)
  have lt := flt_val wlt (NSOrbit.KitFloat.isFin_abs_iff.2 wf) T.1
  rw [NSOrbit.KitFloat.val_abs] at lt
  have top : (M.mul_rn v (UP M)).val ≤ 2 ^ (999 : ℤ) := (le_abs_self _).trans (lt.le.trans T.2.2)
  have m0 : 0 ≤ (M.mul_rn v (UP M)).val := by
    rw [mul_rn_val M wf]
    exact NSOrbit.KitFloat.rn_nonneg M (mul_nonneg (v0 vf) (by rw [Uv]; positivity))
  have H : Upto 0 (if truthy v then lit M (1 / 10 ^ 300) else float64Zero) := by
    split_ifs
    · exact small_const M (by positivity) (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))
    · exact ⟨isFin_float64Zero, val_float64Zero.ge, by rw [val_float64Zero, zpow_zero]; exact zero_le_one⟩
  have sum : (M.mul_rn v (UP M)).val + (if truthy v then lit M (1 / 10 ^ 300) else float64Zero).val
      ≤ 2 ^ (1000 : ℤ) := by
    have h0 := H.2.2
    rw [zpow_zero] at h0
    have one : (1 : ℝ) ≤ 2 ^ (999 : ℤ) := one_le_zpow₀ one_le_two (by norm_num)
    rw [show (1000 : ℤ) = 999 + 1 by norm_num, zpow_add_one₀ (two_ne_zero)]
    generalize (2 : ℝ) ^ (999 : ℤ) = B at top one ⊢
    linarith
  obtain ⟨a, -⟩ := rnd_le M (add_nonneg m0 H.2.1) sum (by norm_num) (by norm_num)
  unfold upward
  rw [add_rn_finite M wf H.1]
  exact a.1

/-- The arguments of a finite sum of numbers `>= 0` are finite, and the sum loses at most the factor `1 - u`. -/
private lemma add_low (M : ArithModel) {a b : Float64Val} (h : (M.add_rn a b).IsFin) (a0 : 0 ≤ a.val)
    (b0 : 0 ≤ b.val) : a.IsFin ∧ b.IsFin ∧ (1 - u) * (a.val + b.val) ≤ (M.add_rn a b).val ∧
      0 ≤ (M.add_rn a b).val := by
  obtain ⟨af, bf⟩ := add_rn_isFin_args M h
  refine ⟨af, bf, ?_, ?_⟩
  · rw [add_rn_val M h]
    exact NSOrbit.KitFloat.rn_add_ge M (NSOrbit.KitFloat.isFloat64Unbounded_val af)
      (NSOrbit.KitFloat.isFloat64Unbounded_val bf) (add_nonneg a0 b0)
  · rw [add_rn_val M h]
    exact NSOrbit.KitFloat.rn_nonneg M (add_nonneg a0 b0)

/-- `upward(upward(a) + s)`, lines 252-257: finite under the rerun and at least `z + s` if `a` is within one
rounding of `z`. -/
private lemma two_up (M : ArithModel) {a s : Float64Val} (a0 : a.IsFin → 0 ≤ a.val) (s0 : 0 ≤ s.val)
    (w : Watched M (M.add_rn (upward M a) s)) {z : ℝ} (z0 : 0 ≤ z) (c : a.IsFin → (1 - u) * z ≤ a.val) :
    (upward M (M.add_rn (upward M a) s)).IsFin ∧ z + s.val ≤ (upward M (M.add_rn (upward M a) s)).val := by
  classical
  have vf : (M.add_rn (upward M a) s).IsFin := (mul_rn_isFin_args M w.1).1
  have uf : (upward M a).IsFin := (add_rn_isFin_args M vf).1
  have af : a.IsFin := by
    have h := uf
    unfold upward at h
    exact (mul_rn_isFin_args M (add_rn_isFin_args M h).1).1
  have za : z ≤ (upward M a).val :=
    up_ge M af (a0 af) uf (by norm_num : 1 ≤ 5000) z0 (by rw [pow_one]; exact c af)
  have ua : 0 ≤ (upward M a).val := z0.trans za
  obtain ⟨-, -, low, v0⟩ := add_low M vf ua s0
  obtain ⟨-, f⟩ := watched_up M (fun _ => v0) w
  refine ⟨f, up_ge M vf v0 f (by norm_num : 1 ≤ 5000) (add_nonneg z0 s0) ?_⟩
  rw [pow_one]
  exact le_trans (mul_le_mul_of_nonneg_left (add_le_add za le_rfl) one_sub_u_nonneg) low

theorem RemainderCharges.field_constants.exists_result (M : ArithModel) (L : ArithLibsV5) (cs : Bool) (x : CellBounds)
    (W folded classed harmonics : Finset (ℤ × ℤ)) (C : FieldConstants)
    (covered : harmonics ⊆ W ∧ Disjoint harmonics folded ∧ (W \ harmonics) \ folded ⊆ classed) :
    ∃ r, r ∈ RemainderCharges.field_constants M L cs x W folded classed harmonics C :=
  ⟨_, (), covered, rfl⟩

theorem RemainderCharges.field_constants.contract (M : ArithModel) (L : ArithLibsV5) (cs : Bool) (x : CellBounds)
    (W folded classed harmonics : Finset (ℤ × ℤ)) (C : FieldConstants)
    -- the callers: `cell_suprema` returns finite numbers `>= 0` (page, section `field_constants`, first item)
    (model : (C.lam.IsFin ∧ 0 ≤ C.lam.val) ∧ (C.g0.IsFin ∧ 0 ≤ C.g0.val) ∧
      (C.gPrime.IsFin ∧ 0 ≤ C.gPrime.val))
    -- tests of `RemainderCharges.__init__`, lines 129-145
    (tested : x.Tested M)
    -- the errors beyond the models are 0: data check, `count/count.py:123-126`
    (no_perp : x.NoPerp)
    -- data check: at most one long part, `count/models_check.py:128, 306`, `checks/clauses.py:917-923`
    (one_part : x.hi.length ≤ 1)
    -- data check: no classes, the same lines
    (no_classes : classed = ∅)
    -- the rerun, `checks/underflow.py:104-171`: the products in the three last `upward`
    (rerun :
      Watched M ((NSOrbit.Rnd3a.upward (.held C.lam + (.held x.eS + .held x.pS))
        + pySum cs (x.hi.map fun y => .held y.eS)).eval M L) ∧
      Watched M ((FloatExpr.held C.g0 + (.held x.eG + .held x.pG)).eval M L) ∧
      Watched M ((NSOrbit.Rnd3a.upward (.held C.gPrime + 2 * (.held x.eG + .held x.pG))
        + pySum cs (x.hi.map fun y => .held y.eG)).eval M L))
    {out : FieldConstants} (h : out ∈ RemainderCharges.field_constants M L cs x W folded classed harmonics C) :
    (out.lam.IsFin ∧ out.g0.IsFin ∧ out.gPrime.IsFin) ∧
    (0 ≤ out.lam.val ∧ 0 ≤ out.g0.val ∧ 0 ≤ out.gPrime.val) ∧
    C.lam.val + x.eS.val + (x.hi.map fun y => y.eS.val).sum ≤ out.lam.val ∧
    C.g0.val + x.eG.val ≤ out.g0.val ∧
    C.gPrime.val + 2 * x.eG.val + (x.hi.map fun y => y.eG.val).sum ≤ out.gPrime.val ∧
    (harmonics ⊆ W ∧ ∀ a ∈ W, (a ∈ harmonics ∨ a ∈ folded) ∧ ¬ (a ∈ harmonics ∧ a ∈ folded)) ∧
    out.kappa = C.kappa := by
  classical
  obtain ⟨_, ⟨sub, disj, cover⟩, rfl⟩ := h
  obtain ⟨⟨lf, l0⟩, ⟨gf, g00⟩, ⟨pf, p0⟩⟩ := model
  obtain ⟨wl, wg, wp⟩ := rerun
  obtain ⟨pS, pG, -, -, -⟩ := no_perp
  have hu := u_nonneg
  have o0 := one_sub_u_nonneg
  obtain ⟨eSU, eSlo⟩ := adm_range M (tested.1 x.eS (by simp))
  obtain ⟨eGU, eGlo⟩ := adm_range M (tested.1 x.eG (by simp))
  have sS : (FloatExpr.held x.eS + .held x.pS).eval M L = x.eS := by
    change M.add_rn x.eS x.pS = _
    rw [pS]; exact add_zero_rn M eSU.1
  have sG : (FloatExpr.held x.eG + .held x.pG).eval M L = x.eG := by
    change M.add_rn x.eG x.pG = _
    rw [pG]; exact add_zero_rn M eGU.1
  -- the sums over the long parts
  have part : ∀ g : LongPart → Float64Val, (∀ y ∈ x.hi, (g y).IsFin ∧ 0 ≤ (g y).val) →
      0 ≤ ((pySum cs (x.hi.map fun y => .held (g y))).eval M L).val ∧
      (x.hi.map fun y => (g y).val).sum = ((pySum cs (x.hi.map fun y => .held (g y))).eval M L).val := by
    intro g hg
    have e : (x.hi.map fun y => FloatExpr.held (g y)) = (x.hi.map g).map FloatExpr.held := by
      rw [List.map_map]; rfl
    have s := sum_le_one M L cs (x.hi.map g) (by rwa [List.length_map]) (fun v hv => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hv
      exact (hg y hy).1)
    rw [e, s]
    rcases l : x.hi with _ | ⟨y, t⟩
    · exact ⟨val_float64Zero.ge, val_float64Zero.symm⟩
    have nil : t = [] := by
      rw [l, List.length_cons] at one_part
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst nil
    have hy : y ∈ x.hi := by rw [l]; exact List.mem_singleton_self y
    exact ⟨(hg y hy).2, by simp⟩
  have long : ∀ y ∈ x.hi, (y.eS.IsFin ∧ 0 ≤ y.eS.val) ∧ (y.eG.IsFin ∧ 0 ≤ y.eG.val) := by
    intro y hy
    have a := (adm_range M ((tested.2 y hy).1 y.eS (by simp))).1
    have b := (adm_range M ((tested.2 y hy).1 y.eG (by simp))).1
    exact ⟨⟨a.1, a.2.1⟩, ⟨b.1, b.2.1⟩⟩
  obtain ⟨S0, Sv⟩ := part (fun y => y.eS) (fun y hy => (long y hy).1)
  obtain ⟨G0, Gv⟩ := part (fun y => y.eG) (fun y hy => (long y hy).2)
  -- `lambda`
  have la : ((FloatExpr.held C.lam + (.held x.eS + .held x.pS)).eval M L) = M.add_rn C.lam x.eS := by
    change M.add_rn C.lam ((FloatExpr.held x.eS + .held x.pS).eval M L) = _
    rw [sS]
  have lam : ((fieldLambda cs x C.lam).eval M L).IsFin ∧
      C.lam.val + x.eS.val + (x.hi.map fun y => y.eS.val).sum ≤ ((fieldLambda cs x C.lam).eval M L).val := by
    have e1 : (NSOrbit.Rnd3a.upward (.held C.lam + (.held x.eS + .held x.pS))
        + pySum cs (x.hi.map fun y => .held y.eS)).eval M L
        = M.add_rn (upward M (M.add_rn C.lam x.eS)) ((pySum cs (x.hi.map fun y => .held y.eS)).eval M L) := by
      change M.add_rn ((NSOrbit.Rnd3a.upward _).eval M L) _ = _
      rw [old_upward, la]
    have e2 : (fieldLambda cs x C.lam).eval M L = upward M (M.add_rn (upward M (M.add_rn C.lam x.eS))
        ((pySum cs (x.hi.map fun y => .held y.eS)).eval M L)) := by
      unfold fieldLambda
      rw [old_upward, e1]
    rw [e1] at wl
    rw [e2, Sv]
    refine two_up M (fun f => (add_low M f l0 eSU.2.1).2.2.2) S0 wl (add_nonneg l0 eSU.2.1) (fun f => ?_)
    exact (add_low M f l0 eSU.2.1).2.2.1
  -- `g0`
  have g0 : ((fieldG0 x C.g0).eval M L).IsFin ∧ C.g0.val + x.eG.val ≤ ((fieldG0 x C.g0).eval M L).val := by
    have e1 : (FloatExpr.held C.g0 + (.held x.eG + .held x.pG)).eval M L = M.add_rn C.g0 x.eG := by
      change M.add_rn C.g0 ((FloatExpr.held x.eG + .held x.pG).eval M L) = _
      rw [sG]
    have e2 : (fieldG0 x C.g0).eval M L = upward M (M.add_rn C.g0 x.eG) := by
      unfold fieldG0
      rw [old_upward, e1]
    rw [e1] at wg
    have vf : (M.add_rn C.g0 x.eG).IsFin := (mul_rn_isFin_args M wg.1).1
    obtain ⟨-, -, low, v0⟩ := add_low M vf g00 eGU.2.1
    obtain ⟨-, f⟩ := watched_up M (fun _ => v0) wg
    rw [e2]
    refine ⟨f, up_ge M vf v0 f (by norm_num : 1 ≤ 5000) (add_nonneg g00 eGU.2.1) ?_⟩
    rwa [pow_one]
  -- `g_prime`
  have gp : ((fieldGPrime cs x C.gPrime).eval M L).IsFin ∧
      C.gPrime.val + 2 * x.eG.val + (x.hi.map fun y => y.eG.val).sum ≤ ((fieldGPrime cs x C.gPrime).eval M L).val := by
    have two : (2 : FloatExpr).eval M L = .finite 2 NSOrbit.KitFloat.isFloat64_two := by
      change toFloat M ((2 : ℕ) : ℝ) = _
      rw [Nat.cast_ofNat]
      exact roundRNVal_eq_self M NSOrbit.KitFloat.isFloat64_two
    set d := M.mul_rn ((2 : FloatExpr).eval M L) x.eG with hd
    have T2 : Upto 1 ((2 : FloatExpr).eval M L) := by
      rw [two]
      exact ⟨trivial, show (0 : ℝ) ≤ 2 by norm_num, show (2 : ℝ) ≤ 2 ^ (1 : ℤ) by norm_num⟩
    obtain ⟨m, mv⟩ := mul_step M T2 eGU (by norm_num) (by norm_num)
    rw [← hd] at m mv
    rw [show ((2 : FloatExpr).eval M L).val = 2 by rw [two]; rfl] at mv
    have dlo : (1 - u) * (2 * x.eG.val) ≤ d.val := by
      rw [mv]
      refine rn_low M ?_
      rcases eGlo with z | lo
      · exact Or.inl (by rw [z, mul_zero])
      · refine Or.inr (normal_of (p := -333) (by norm_num) (le_trans lo ?_))
        linarith [eGU.2.1]
    have e0 : (FloatExpr.held C.gPrime + 2 * (.held x.eG + .held x.pG)).eval M L = M.add_rn C.gPrime d := by
      change M.add_rn C.gPrime (M.mul_rn ((2 : FloatExpr).eval M L) ((FloatExpr.held x.eG + .held x.pG).eval M L)) = _
      rw [sG]
    have e1 : (NSOrbit.Rnd3a.upward (.held C.gPrime + 2 * (.held x.eG + .held x.pG))
        + pySum cs (x.hi.map fun y => .held y.eG)).eval M L
        = M.add_rn (upward M (M.add_rn C.gPrime d)) ((pySum cs (x.hi.map fun y => .held y.eG)).eval M L) := by
      change M.add_rn ((NSOrbit.Rnd3a.upward _).eval M L) _ = _
      rw [old_upward, e0]
    have e2 : (fieldGPrime cs x C.gPrime).eval M L = upward M (M.add_rn (upward M (M.add_rn C.gPrime d))
        ((pySum cs (x.hi.map fun y => .held y.eG)).eval M L)) := by
      unfold fieldGPrime
      rw [old_upward, e1]
    rw [e1] at wp
    rw [e2, Gv]
    -- two roundings stand before the inner `upward`
    have w := wp
    have vf : (M.add_rn (upward M (M.add_rn C.gPrime d)) ((pySum cs (x.hi.map fun y => .held y.eG)).eval M L)).IsFin :=
      (mul_rn_isFin_args M w.1).1
    have uf : (upward M (M.add_rn C.gPrime d)).IsFin := (add_rn_isFin_args M vf).1
    have af : (M.add_rn C.gPrime d).IsFin := by
      classical
      have h := uf
      unfold upward at h
      exact (mul_rn_isFin_args M (add_rn_isFin_args M h).1).1
    have d0 : 0 ≤ d.val := m.2.1
    obtain ⟨-, -, low, a0⟩ := add_low M af p0 d0
    have z0 : 0 ≤ C.gPrime.val + 2 * x.eG.val := add_nonneg p0 (mul_nonneg zero_le_two eGU.2.1)
    have count : (1 - u) ^ 2 * (C.gPrime.val + 2 * x.eG.val) ≤ (M.add_rn C.gPrime d).val := by
      refine le_trans ?_ low
      have h1 : (1 - u) * (C.gPrime.val + 2 * x.eG.val) ≤ C.gPrime.val + d.val := by
        rw [mul_add]
        exact add_le_add (mul_le_of_le_one_left p0 (by linarith)) dlo
      rw [sq, mul_assoc]
      exact mul_le_mul_of_nonneg_left h1 o0
    have za := up_ge M af a0 uf (by norm_num : 2 ≤ 5000) z0 count
    obtain ⟨-, -, low2, v0⟩ := add_low M vf (z0.trans za) G0
    obtain ⟨-, f⟩ := watched_up M (fun _ => v0) w
    refine ⟨f, up_ge M vf v0 f (by norm_num : 1 ≤ 5000) (add_nonneg z0 G0) ?_⟩
    rw [pow_one]
    exact le_trans (mul_le_mul_of_nonneg_left (add_le_add za le_rfl) o0) low2
  have lam0 : 0 ≤ C.lam.val + x.eS.val + (x.hi.map fun y => y.eS.val).sum := by
    rw [Sv]; exact add_nonneg (add_nonneg l0 eSU.2.1) S0
  have gp0 : 0 ≤ C.gPrime.val + 2 * x.eG.val + (x.hi.map fun y => y.eG.val).sum := by
    rw [Gv]; exact add_nonneg (add_nonneg p0 (mul_nonneg zero_le_two eGU.2.1)) G0
  refine ⟨⟨lam.1, g0.1, gp.1⟩, ⟨lam0.trans lam.2, (add_nonneg g00 eGU.2.1).trans g0.2, gp0.trans gp.2⟩,
    lam.2, g0.2, gp.2, ⟨sub, fun a ha => ⟨?_, fun c => Finset.disjoint_left.1 disj c.1 c.2⟩⟩, rfl⟩
  by_contra n
  obtain ⟨n1, n2⟩ := not_or.1 n
  have m := cover (Finset.mem_sdiff.2 ⟨Finset.mem_sdiff.2 ⟨ha, n1⟩, n2⟩)
  rw [no_classes] at m
  exact Finset.notMem_empty a m

/-- Conclusion 2 of the page for `lambda`: a bound `lam` of the model strain, raised by the errors of the model and
of the long part, bounds the true strain. -/
theorem RemainderCharges.field_constants.true_strain {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (model err long : E →L[ℝ] E) {lam eS eL lam' : ℝ} (bound : ∀ v, inner ℝ v (model v) ≤ lam * ‖v‖ ^ 2)
    (herr : ‖err‖ ≤ eS) (hlong : ‖long‖ ≤ eL) (out : lam + eS + eL ≤ lam') :
    ∀ v, inner ℝ v ((model + err + long) v) ≤ lam' * ‖v‖ ^ 2 := by
  intro v
  have part : ∀ (A : E →L[ℝ] E) (e : ℝ), ‖A‖ ≤ e → inner ℝ v (A v) ≤ e * ‖v‖ ^ 2 := by
    intro A e h
    refine (real_inner_le_norm v (A v)).trans ?_
    have a := mul_le_mul_of_nonneg_left (A.le_of_opNorm_le h v) (norm_nonneg v)
    refine a.trans (le_of_eq ?_)
    ring
  have a := part err eS herr
  have b := part long eL hlong
  have c := mul_le_mul_of_nonneg_right out (sq_nonneg ‖v‖)
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply, inner_add_right, inner_add_right]
  linarith [bound v]

/-- Conclusion 2 of the page for `g0` and `g_prime`, at one point of the cell: `μ` is the mean over the angles,
`model + err + long` the true gradient; the long part has mean 0. -/
theorem RemainderCharges.field_constants.true_gradient {α E : Type*} [MeasurableSpace α]
    (μ : MeasureTheory.Measure α) [MeasureTheory.IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (model err long : α → E) (hm : MeasureTheory.Integrable model μ) (he : MeasureTheory.Integrable err μ)
    (hl : MeasureTheory.Integrable long μ) (mean0 : ∫ a, long a ∂μ = 0) {g0 g1 eG eL g0' g1' : ℝ}
    (h0 : ‖∫ a, model a ∂μ‖ ≤ g0) (h1 : ∀ a, ‖model a - ∫ b, model b ∂μ‖ ≤ g1) (herr : ∀ a, ‖err a‖ ≤ eG)
    (hlong : ∀ a, ‖long a‖ ≤ eL) (out0 : g0 + eG ≤ g0') (out1 : g1 + 2 * eG + eL ≤ g1') :
    ‖∫ a, (model a + err a + long a) ∂μ‖ ≤ g0' ∧
    ∀ a, ‖(model a + err a + long a) - ∫ b, (model b + err b + long b) ∂μ‖ ≤ g1' := by
  have mean : ∫ a, (model a + err a + long a) ∂μ = (∫ a, model a ∂μ) + ∫ a, err a ∂μ := by
    have h : MeasureTheory.Integrable (fun a => model a + err a) μ := hm.add he
    rw [MeasureTheory.integral_add h hl, MeasureTheory.integral_add hm he, mean0, add_zero]
  have small : ‖∫ a, err a ∂μ‖ ≤ eG := by
    have h := MeasureTheory.norm_integral_le_of_norm_le_const (μ := μ) (f := err) (C := eG)
      (Filter.Eventually.of_forall herr)
    simpa using h
  rw [mean]
  refine ⟨le_trans (norm_add_le _ _) (le_trans (add_le_add h0 small) out0), fun a => ?_⟩
  have e : (model a + err a + long a) - ((∫ b, model b ∂μ) + ∫ b, err b ∂μ)
      = (model a - ∫ b, model b ∂μ) + err a + (-(∫ b, err b ∂μ)) + long a := by abel
  rw [e]
  have t1 := norm_add_le ((model a - ∫ b, model b ∂μ) + err a + (-(∫ b, err b ∂μ))) (long a)
  have t2 := norm_add_le ((model a - ∫ b, model b ∂μ) + err a) (-(∫ b, err b ∂μ))
  have t3 := norm_add_le (model a - ∫ b, model b ∂μ) (err a)
  rw [norm_neg] at t2
  linarith [h1 a, herr a, hlong a]

/-! ### `RemainderCharges._row_numbers` (one step) -/

/-- `RemainderCharges._row_numbers`, lines 294-309, one step: line 298, the entry `eps_1`. The other 16 entries are
copies of bounds and free numbers, and the proposal `upsilon_freq` (line 303). -/
noncomputable def RemainderCharges._row_numbers (M : ArithModel) (L : ArithLibsV5) (eps_a : Float64Val) : Float64Val :=
  upward M (M.div_rn eps_a ((2 * mathPi).eval M L))

/-- `mode_charges` uses this number (the tree `eps1` of the supporting definitions). -/
lemma row_numbers_eq (M : ArithModel) (L : ArithLibsV5) (e : Float64Val) :
    (eps1 e).eval M L = RemainderCharges._row_numbers M L e := by
  change (NSOrbit.Rnd3a.upward (.held e / (2 * mathPi))).eval M L = _
  rw [old_upward]
  rfl

theorem RemainderCharges._row_numbers.contract (M : ArithModel) (L : ArithLibsV5) (eps_a : Float64Val)
    -- test, `RemainderCharges.__init__`, line 123
    (tested : Admissible M eps_a) :
    let eps_1 := RemainderCharges._row_numbers M L eps_a
    eps_1.IsFin ∧ 0 ≤ eps_1.val ∧ (1 + 8900 * u) * eps_a.val ≤ 2 * piDouble * eps_1.val ∧
    eps_a.val / (2 * Real.pi) ≤ eps_1.val ∧ (eps_1.val = 0 ↔ eps_a.val = 0) := by
  intro eps_1
  have hu := u_nonneg
  obtain ⟨eU, elo⟩ := adm_range M tested
  have two : (2 : FloatExpr).eval M L = .finite 2 NSOrbit.KitFloat.isFloat64_two := by
    change toFloat M ((2 : ℕ) : ℝ) = _
    rw [Nat.cast_ofNat]
    exact roundRNVal_eq_self M NSOrbit.KitFloat.isFloat64_two
  have pif : IsFloat64 piDouble := by
    refine ⟨⟨884279719003555, -48, by norm_num, by norm_num, ?_⟩, ?_⟩
    · unfold piDouble
      rw [zpow_neg, ← div_eq_mul_inv]
      norm_num
    · refine le_trans ?_ (ten_pow_le_omegaMax (n := 1) (by norm_num))
      unfold piDouble
      rw [abs_of_nonneg (by positivity)]
      norm_num
  have P : ((2 * mathPi).eval M L).IsFin ∧ ((2 * mathPi).eval M L).val = 2 * piDouble := by
    have pv : mathPi.eval M L = .finite piDouble pif := roundRNVal_eq_self M pif
    have h : IsFloat64 (2 * piDouble) := by
      refine ⟨⟨884279719003555, -47, by norm_num, by norm_num, ?_⟩, ?_⟩
      · unfold piDouble
        rw [zpow_neg, ← div_eq_mul_inv]
        norm_num
      · refine le_trans ?_ (ten_pow_le_omegaMax (n := 1) (by norm_num))
        unfold piDouble
        rw [abs_of_nonneg (by positivity)]
        norm_num
    have e : (2 * mathPi).eval M L = M.mul_rn (.finite 2 NSOrbit.KitFloat.isFloat64_two) (.finite piDouble pif) := by
      change M.mul_rn ((2 : FloatExpr).eval M L) (mathPi.eval M L) = _
      rw [two, pv]
    rw [e, mul_rn_of_exact M (a := .finite 2 _) (b := .finite piDouble pif) trivial trivial h]
    exact ⟨trivial, rfl⟩
  set p := 2 * piDouble with hp
  have p1 : 1 ≤ p := by rw [hp]; unfold piDouble; norm_num
  have p7 : p ≤ 2 ^ (3 : ℤ) := by rw [hp]; unfold piDouble; norm_num
  have p0 : 0 < p := lt_of_lt_of_le one_pos p1
  have ppi : p ≤ 2 * Real.pi := by
    have h : piDouble ≤ 3.14159265358979323846 := by unfold piDouble; norm_num
    rw [hp]
    linarith [Real.pi_gt_d20]
  have x0 : 0 ≤ eps_a.val / p := div_nonneg eU.2.1 p0.le
  have xtop : eps_a.val / p ≤ 2 ^ (333 : ℤ) := (div_le_self eU.2.1 p1).trans eU.2.2
  have eq : M.div_rn eps_a ((2 * mathPi).eval M L) = toFloat M (eps_a.val / p) := by
    rw [div_rn_finite M eU.1 P.1 (by rw [P.2]; exact p0.ne'), P.2]
    rfl
  obtain ⟨q, qv⟩ := rnd_le M x0 xtop (by norm_num) (by norm_num)
  have qlo : (1 - u) * (eps_a.val / p) ≤ (toFloat M (eps_a.val / p)).val := by
    rw [qv]
    refine rn_low M ?_
    rcases elo with z | lo
    · exact Or.inl (by rw [z, _root_.zero_div])
    · refine Or.inr (normal_of (p := -336) (by norm_num) ?_)
      rw [le_div_iff₀ p0]
      refine le_trans (mul_le_mul_of_nonneg_left p7 (zpow_nonneg zero_le_two _)) ?_
      rw [← zpow_add₀ (two_ne_zero)]
      exact lo
  have e1 : eps_1 = upward M (toFloat M (eps_a.val / p)) := by
    change upward M (M.div_rn eps_a ((2 * mathPi).eval M L)) = _
    rw [eq]
  have U := up_step M q (by norm_num) (by norm_num)
  rw [← e1] at U
  have big : (1 + 9000 * u) * (toFloat M (eps_a.val / p)).val ≤ eps_1.val := by
    rcases (upward.contract M (toFloat M (eps_a.val / p)) (nonNegOrInf_of_fin q.1 q.2.1)).2.1 q.1 with t | ⟨-, t⟩
    · have f := U.1.1
      rw [e1, t] at f
      exact False.elim f
    · rw [e1]; exact t
  have key : (1 + 8900 * u) * eps_a.val ≤ p * eps_1.val := by
    have a := le_trans (mul_le_mul_of_nonneg_left qlo (show (0 : ℝ) ≤ 1 + 9000 * u by positivity)) big
    have b := mul_le_mul_of_nonneg_left a p0.le
    refine le_trans ?_ b
    have e : p * ((1 + 9000 * u) * ((1 - u) * (eps_a.val / p))) = (1 + 9000 * u) * (1 - u) * eps_a.val := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right (show 1 + 8900 * u ≤ (1 + 9000 * u) * (1 - u) by unfold u; norm_num) eU.2.1
  have n0 : 0 ≤ eps_1.val := U.1.2.1
  have ge : eps_a.val ≤ p * eps_1.val :=
    le_trans (le_mul_of_one_le_left eU.2.1 (by linarith)) key
  refine ⟨U.1.1, n0, key, ?_, fun z => ?_, fun z => ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    refine ge.trans (le_trans (mul_le_mul_of_nonneg_right ppi n0) (le_of_eq ?_))
    ring
  · rw [z, mul_zero] at ge
    exact le_antisymm ge eU.2.1
  · have qz : toFloat M (eps_a.val / p) = float64Zero := by
      rw [z, _root_.zero_div]
      exact roundRNVal_eq_self M NSOrbit.KitFloat.isFloat64_zero
    rw [e1, qz, upward_zero, val_float64Zero]

/-! ### `RemainderCharges.long_harmonic_terms` -/

/-- `RemainderCharges.long_harmonic_terms`, lines 279-292: the list of five numbers. `x.hi` is the list of long parts
of the cell, `n = none` is Python's `None`. -/
noncomputable def RemainderCharges.long_harmonic_terms (M : ArithModel) (L : ArithLibsV5) (n : Option ℤ)
    (x : CellBounds) : Fin 5 → Float64Val :=
  ![(longHarmonicTerms n x).h0.eval M L, (longHarmonicTerms n x).h1.eval M L, (longHarmonicTerms n x).h2.eval M L,
    (longHarmonicTerms n x).h3.eval M L, (longHarmonicTerms n x).h4.eval M L]

/-- A square `v ** 2` of lines 290: finite, not much below `v ^ 2`, and a normal number if `v` is not 0. -/
private lemma sq_step (M : ArithModel) (L : ArithLibsV5) (hL : OutsideFactsV5 M L) {v : Float64Val}
    (hv : Upto 333 v) (vlo : v.val = 0 ∨ (2 : ℝ) ^ (-333 : ℤ) ≤ v.val) :
    Upto 667 ((FloatExpr.sq (.held v)).eval M L) ∧
    (1 - u) ^ 10 * v.val ^ 2 ≤ ((FloatExpr.sq (.held v)).eval M L).val ∧
    (((FloatExpr.sq (.held v)).eval M L).val = 0 ∨ (2 : ℝ) ^ (-667 : ℤ) ≤ ((FloatExpr.sq (.held v)).eval M L).val) := by
  rcases vlo with z | lo
  · have ez : v = float64Zero := eq_of_isFin_val hv.1 isFin_float64Zero (by rw [z, val_float64Zero])
    subst ez
    rw [sq_zero M L hL, val_float64Zero]
    exact ⟨⟨isFin_float64Zero, val_float64Zero.ge, by rw [val_float64Zero]; exact zpow_nonneg zero_le_two _⟩,
      by simp, Or.inl rfl⟩
  have lib := hL.out10_lib_funcs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pySite v.val 2 (Or.inr (by norm_num))
    (by norm_num)
  have zq : v.val ^ (2 : ℤ) = v.val ^ (2 : ℕ) := by norm_num
  rw [zq] at lib
  have se : (FloatExpr.sq (.held v)).eval M L = toFloat M (L.powIntHost pySite v.val 2) := by
    obtain ⟨x, hx, e⟩ := exists_finite_of_isFin hv.1
    change libValue M _ v = _
    rw [e]
    rfl
  have v0 : 0 ≤ v.val := hv.2.1
  have zlo : (2 : ℝ) ^ (-666 : ℤ) ≤ v.val ^ 2 := by
    rw [sq]; exact prod_ge lo lo
  have zhi : v.val ^ 2 ≤ 2 ^ (666 : ℤ) := by
    rw [sq]; exact prod_le v0 hv.2.2 hv.2.2
  have z0 : 0 ≤ v.val ^ 2 := sq_nonneg _
  have top : (2 : ℝ) ^ (666 : ℤ) ≤ omegaMax :=
    le_trans (le_abs_self _) (NSOrbit.KitFloat.isFloat64_zpow (by norm_num) (by norm_num)).2
  have err := lib.2.1 (by rw [abs_of_nonneg z0]; exact normal_of (by norm_num) zlo)
    (by rw [abs_of_nonneg z0]; exact zhi.trans top)
  rw [abs_of_nonneg z0] at err
  obtain ⟨e1, e2⟩ := abs_le.1 err
  set p := L.powIntHost pySite v.val 2 with hp
  have plo : (1 - 8 * u) * v.val ^ 2 ≤ p := by linarith
  have phi : p ≤ 2 ^ (667 : ℤ) := by
    have k := mul_le_mul_of_nonneg_right (show 8 * u ≤ 1 by unfold u; norm_num) z0
    rw [show (667 : ℤ) = 666 + 1 by norm_num, zpow_add_one₀ (two_ne_zero)]
    linarith
  have p0 : 0 ≤ p := le_trans (mul_nonneg (by unfold u; norm_num) z0) plo
  obtain ⟨s, sv⟩ := rnd_le M p0 phi (by norm_num) (by norm_num)
  have big : (2 : ℝ) ^ (-667 : ℤ) ≤ p := by
    have h := mul_le_mul (show (1 : ℝ) / 2 ≤ 1 - 8 * u by unfold u; norm_num) zlo (zpow_nonneg zero_le_two _)
      (show (0 : ℝ) ≤ 1 - 8 * u by unfold u; norm_num)
    rw [show (-666 : ℤ) = -667 + 1 by norm_num, zpow_add_one₀ (two_ne_zero)] at h
    linarith
  have low : (1 - u) * p ≤ M.rn p := rn_low M (Or.inr (normal_of (by norm_num) big))
  have res : (1 - u) ^ 10 * v.val ^ 2 ≤ M.rn p := by
    refine le_trans ?_ low
    have k : (1 - u) ^ 10 ≤ (1 - u) * (1 - 8 * u) := by unfold u; norm_num
    have a := mul_le_mul_of_nonneg_right k z0
    have b := mul_le_mul_of_nonneg_left plo one_sub_u_nonneg
    linarith
  have normal : (2 : ℝ) ^ (-667 : ℤ) ≤ M.rn p :=
    le_rn_of_le M (NSOrbit.KitFloat.isFloat64_zpow (by norm_num) (by norm_num)).1 big
  rw [se]
  exact ⟨s, sv.symm ▸ res, Or.inr (sv.symm ▸ normal)⟩

/-- One line of 290: `upward(0 + p)`. -/
private lemma term_up (M : ArithModel) {p : Float64Val} {e : ℤ} (P : Upto e p) (e0 : 0 ≤ e) (e1 : e ≤ 1020)
    {k : ℕ} (hk : k ≤ 5000) {z : ℝ} (z0 : 0 ≤ z) (c : (1 - u) ^ k * z ≤ p.val) :
    (upward M (M.add_rn (toFloat M ((0 : ℕ) : ℝ)) p)).IsFin ∧ z ≤ (upward M (M.add_rn (toFloat M ((0 : ℕ) : ℝ)) p)).val := by
  rw [toFloat_zero, zero_add_rn M P.1]
  have h := (up_step M P e0 e1).1.1
  exact ⟨h, up_ge M P.1 P.2.1 h hk z0 c⟩

open Classical in
/-- The loop of lines 282-291 for one long part: each of the five numbers is finite and at least the exact one. -/
private lemma long_one (M : ArithModel) (L : ArithLibsV5) (hL : OutsideFactsV5 M L) (n : Option ℤ) (y : LongPart)
    (S : ∀ v ∈ [y.eS, y.eG, y.eW, y.eO, y.beta, y.upL, y.upH], Admissible M v)
    (P : ∀ v ∈ [y.beta, y.upL, y.upH], flt float64Zero v) :
    let g : FloatExpr → ℝ → Prop := fun X z => (X.eval M L).IsFin ∧ z ≤ (X.eval M L).val
    g (NSOrbit.Rnd3a.upward (0 + longF n y * .held y.eS)) (term n y).1 ∧
    g (NSOrbit.Rnd3a.upward (0 + longF n y * kappa9 * .held y.eG)) (term n y).2.1 ∧
    g (NSOrbit.Rnd3a.upward (0 + 2 * longU n y * .sq (.held y.eW))) (term n y).2.2.1 ∧
    g (NSOrbit.Rnd3a.upward (0 + 2 * longU n y * .sq (.held y.eO))) (term n y).2.2.2.1 ∧
    g (NSOrbit.Rnd3a.upward (0 + 1 / (if longHigh n y then .held y.upH else .held y.upL))) (term n y).2.2.2.2 := by
  intro g
  classical
  have hu := u_nonneg
  have o0 := one_sub_u_nonneg
  have o1 : 1 - u ≤ 1 := by linarith
  have tiny : (0 : ℝ) < 2 ^ (-333 : ℤ) := zpow_pos two_pos _
  have tiny1 : (2 : ℝ) ^ (-333 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ one_le_two (by norm_num)
  have half : (1 : ℝ) / 2 ≤ 1 - u := by unfold u; norm_num
  have down : (2 : ℝ) ^ (-333 : ℤ) = 2 ^ (-334 : ℤ) * 2 := by
    rw [show (-333 : ℤ) = -334 + 1 by norm_num, zpow_add_one₀ (two_ne_zero)]
  -- the weights
  have pos : ∀ v ∈ [y.beta, y.upL, y.upH], Upto 333 v ∧ (2 : ℝ) ^ (-333 : ℤ) ≤ v.val := by
    intro v hv
    have a := adm_range M (S v (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
      tauto))
    have p := flt_val (P v hv) isFin_float64Zero a.1.1
    rw [val_float64Zero] at p
    exact ⟨a.1, a.2.resolve_left p.ne'⟩
  obtain ⟨bU, bl⟩ := pos y.beta (by simp)
  obtain ⟨lU, ll⟩ := pos y.upL (by simp)
  obtain ⟨hU, hl⟩ := pos y.upH (by simp)
  have b0 : 0 < y.beta.val := lt_of_lt_of_le tiny bl
  have one : toFloat M ((1 : ℕ) : ℝ) = .finite 1 NSOrbit.KitFloat.isFloat64_one := by
    rw [Nat.cast_one]; exact roundRNVal_eq_self M NSOrbit.KitFloat.isFloat64_one
  have inv_le : ∀ r : ℝ, (2 : ℝ) ^ (-333 : ℤ) ≤ r → 1 / r ≤ 2 ^ (333 : ℤ) ∧ (2 : ℝ) ^ (-333 : ℤ) ≤ 2 ^ (333 : ℤ) := by
    intro r h
    refine ⟨?_, zpow_le_zpow_right₀ one_le_two (by norm_num)⟩
    refine (one_div_le_one_div_of_le tiny h).trans (le_of_eq ?_)
    rw [zpow_neg, one_div, inv_inv]
  have inv_ge : ∀ r : ℝ, 0 < r → r ≤ (2 : ℝ) ^ (333 : ℤ) → (2 : ℝ) ^ (-333 : ℤ) ≤ 1 / r := by
    intro r r0 h
    rw [zpow_neg, one_div]
    exact inv_anti₀ r0 h
  -- `1 / r`
  have recip : ∀ r : Float64Val, Upto 333 r → (2 : ℝ) ^ (-333 : ℤ) ≤ r.val →
      Upto 333 ((1 / FloatExpr.held r).eval M L) ∧ (1 - u) * (1 / r.val) ≤ ((1 / FloatExpr.held r).eval M L).val := by
    intro r rU rl
    have r0 : 0 < r.val := lt_of_lt_of_le tiny rl
    have e : (1 / FloatExpr.held r).eval M L = toFloat M (1 / r.val) := by
      change M.div_rn (toFloat M ((1 : ℕ) : ℝ)) r = _
      rw [one, div_rn_finite M (a := .finite 1 _) trivial rU.1 r0.ne']
      rfl
    obtain ⟨q, qv⟩ := rnd_le M (x := 1 / r.val) (e := 333) (by positivity) (inv_le _ rl).1 (by norm_num)
      (by norm_num)
    rw [e]
    exact ⟨q, qv.symm ▸ rn_low M (Or.inr (normal_of (by norm_num) (inv_ge _ r0 rU.2.2)))⟩
  -- `f`
  set β := y.beta.val with hβ
  set f0 : ℝ := if longHigh n y then 1 + 1 / β else β with hf0
  set f : ℝ := if n = none then max f0 β else f0 with hf
  have F : Upto 336 ((longF n y).eval M L) ∧ f ≤ ((longF n y).eval M L).val ∧ (2 : ℝ) ^ (-333 : ℤ) ≤ f := by
    set X : FloatExpr := if longHigh n y then NSOrbit.Rnd3a.upward (1 + 1 / .held y.beta) else .held y.beta with hX
    have X' : Upto 336 (X.eval M L) ∧ f0 ≤ (X.eval M L).val ∧ (2 : ℝ) ^ (-333 : ℤ) ≤ f0 := by
      by_cases high : longHigh n y
      · rw [hX, hf0, if_pos high, if_pos high]
        obtain ⟨q, qlo⟩ := recip y.beta bU bl
        have ea : (1 + 1 / FloatExpr.held y.beta).eval M L = toFloat M (1 + ((1 / FloatExpr.held y.beta).eval M L).val) := by
          change M.add_rn (toFloat M ((1 : ℕ) : ℝ)) ((1 / FloatExpr.held y.beta).eval M L) = _
          rw [one, add_rn_finite M (a := .finite 1 _) trivial q.1]
          rfl
        set qv := ((1 / FloatExpr.held y.beta).eval M L).val with hqv
        have top : 1 + qv ≤ 2 ^ (334 : ℤ) := by
          have h1 : (1 : ℝ) ≤ 2 ^ (333 : ℤ) := one_le_zpow₀ one_le_two (by norm_num)
          have q2 : qv ≤ 2 ^ (333 : ℤ) := q.2.2
          rw [show (334 : ℤ) = 333 + 1 by norm_num, zpow_add_one₀ (two_ne_zero)]
          generalize (2 : ℝ) ^ (333 : ℤ) = B at h1 q2 ⊢
          linarith
        have q0 : 0 ≤ qv := q.2.1
        obtain ⟨a, av⟩ := rnd_le M (x := 1 + qv) (e := 334) (by positivity) top (by norm_num) (by norm_num)
        rw [← ea] at a av
        have low : (1 - u) * (1 + qv) ≤ ((1 + 1 / FloatExpr.held y.beta).eval M L).val := by
          rw [av]
          refine rn_low M (Or.inr (le_trans ?_ (le_add_of_nonneg_right q0)))
          exact zpow_le_one_of_nonpos₀ one_le_two (by norm_num)
        have count : (1 - u) ^ 2 * (1 + 1 / β) ≤ ((1 + 1 / FloatExpr.held y.beta).eval M L).val := by
          refine le_trans ?_ low
          have h1 : (1 - u) * (1 + 1 / β) ≤ 1 + qv := by
            have e : (1 - u) * (1 + 1 / β) = (1 - u) + (1 - u) * (1 / β) := by ring
            rw [e]
            exact add_le_add o1 qlo
          rw [sq, mul_assoc]
          exact mul_le_mul_of_nonneg_left h1 o0
        have U := up_step M a (by norm_num) (by norm_num)
        have b1 : 0 ≤ 1 / β := by positivity
        rw [old_upward]
        refine ⟨U.1, up_ge M a.1 a.2.1 U.1.1 (by norm_num : 2 ≤ 5000) (by positivity) count, ?_⟩
        exact tiny1.trans (le_add_of_nonneg_right b1)
      · rw [hX, hf0, if_neg high, if_neg high]
        exact ⟨bU.mono (by norm_num), le_rfl, bl⟩
    have E : longF n y = if n = none then .maxPy X (.held y.beta) else X := rfl
    by_cases hn : n = none
    · rw [E, hf, if_pos hn, if_pos hn]
      have m := cells.budgets.pyMax_fin X'.1.1 bU.1
      change Upto 336 (pyMax (X.eval M L) y.beta) ∧ max f0 β ≤ (pyMax (X.eval M L) y.beta).val ∧ _
      refine ⟨⟨m.1, ?_, ?_⟩, ?_, X'.2.2.trans (le_max_left _ _)⟩
      · rw [m.2]; exact X'.1.2.1.trans (le_max_left _ _)
      · rw [m.2]; exact max_le X'.1.2.2 (bU.mono (by norm_num)).2.2
      · rw [m.2]; exact max_le_max X'.2.1 le_rfl
    · rw [E, hf, if_neg hn, if_neg hn]
      exact X'
  -- `u`
  set s : ℝ := if longHigh n y then y.upL.val + y.upH.val else y.upH.val with hs
  have U : Upto 336 ((longU n y).eval M L) ∧ s ≤ ((longU n y).eval M L).val ∧ (2 : ℝ) ^ (-333 : ℤ) ≤ s := by
    unfold longU
    by_cases high : longHigh n y
    · rw [hs, if_pos high, if_pos high]
      have ea : (FloatExpr.held y.upL + .held y.upH).eval M L = toFloat M (y.upL.val + y.upH.val) :=
        add_rn_finite M lU.1 hU.1
      have top : y.upL.val + y.upH.val ≤ 2 ^ (334 : ℤ) := by
        rw [show (334 : ℤ) = 333 + 1 by norm_num, zpow_add_one₀ (two_ne_zero)]
        linarith [lU.2.2, hU.2.2]
      have ge : (2 : ℝ) ^ (-333 : ℤ) ≤ y.upL.val + y.upH.val := ll.trans (le_add_of_nonneg_right hU.2.1)
      have s0 : 0 ≤ y.upL.val + y.upH.val := tiny.le.trans ge
      obtain ⟨a, av⟩ := rnd_le M (e := 334) s0 top (by norm_num) (by norm_num)
      rw [← ea] at a av
      have low : (1 - u) ^ 1 * (y.upL.val + y.upH.val) ≤ ((FloatExpr.held y.upL + .held y.upH).eval M L).val := by
        rw [pow_one, av]
        exact rn_low M (Or.inr (normal_of (by norm_num) ge))
      have W := up_step M a (by norm_num) (by norm_num)
      rw [old_upward]
      exact ⟨W.1, up_ge M a.1 a.2.1 W.1.1 (by norm_num : 1 ≤ 5000) s0 low, ge⟩
    · rw [hs, if_neg high, if_neg high]
      exact ⟨hU.mono (by norm_num), le_rfl, hl⟩
  -- the row weight
  set R : Float64Val := if longHigh n y then y.upH else y.upL with hR
  have Rf : Upto 333 R ∧ (2 : ℝ) ^ (-333 : ℤ) ≤ R.val := by
    rw [hR]; split_ifs
    · exact ⟨hU, hl⟩
    · exact ⟨lU, ll⟩
  have Re : (if longHigh n y then FloatExpr.held y.upH else .held y.upL) = .held R := by
    rw [hR]; split_ifs <;> rfl
  have Rv : (if longHigh n y then y.upH.val else y.upL.val) = R.val := by
    rw [hR]; split_ifs <;> rfl
  -- the exact numbers
  have T : term n y = (f * y.eS.val, f * (3 / Real.sqrt 8) * y.eG.val, 2 * s * y.eW.val ^ 2, 2 * s * y.eO.val ^ 2,
      1 / R.val) := by
    rw [← Rv]
    rfl
  obtain ⟨FU, Fge, flo⟩ := F
  obtain ⟨UU, Uge, slo⟩ := U
  have f0' : 0 ≤ f := tiny.le.trans flo
  have s0' : 0 ≤ s := tiny.le.trans slo
  have Fv : (2 : ℝ) ^ (-333 : ℤ) ≤ ((longF n y).eval M L).val := flo.trans Fge
  have F0 : 0 ≤ ((longF n y).eval M L).val := tiny.le.trans Fv
  have go : ∀ (X : FloatExpr) (z : ℝ) {e : ℤ}, Upto e (X.eval M L) → 0 ≤ e → e ≤ 1020 → ∀ k : ℕ, k ≤ 5000 → 0 ≤ z →
      (1 - u) ^ k * z ≤ (X.eval M L).val → g (NSOrbit.Rnd3a.upward (0 + X)) z := by
    intro X z e hX e0 e1 k hk z0 c
    have h := term_up M hX e0 e1 hk z0 c
    change ((NSOrbit.Rnd3a.upward (0 + X)).eval M L).IsFin ∧ z ≤ ((NSOrbit.Rnd3a.upward (0 + X)).eval M L).val
    rw [old_upward]
    exact h
  -- `eps_S`
  have h0 : g (NSOrbit.Rnd3a.upward (0 + longF n y * .held y.eS)) (f * y.eS.val) := by
    obtain ⟨eU, elo⟩ := adm_range M (S y.eS (by simp))
    obtain ⟨m, mv⟩ := mul_step M FU eU (by norm_num) (by norm_num)
    have c : (1 - u) ^ 1 * (f * y.eS.val) ≤ (M.mul_rn ((longF n y).eval M L) y.eS).val := by
      rw [pow_one, mv]
      refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right Fge eU.2.1) o0) (rn_low M ?_)
      rcases elo with z | lo
      · exact Or.inl (by rw [z, mul_zero])
      · exact Or.inr (normal_of (by norm_num) (prod_ge Fv lo))
    exact go (longF n y * FloatExpr.held y.eS) _ m (by norm_num) (by norm_num) 1 (by norm_num) (mul_nonneg f0' eU.2.1) c
  -- `eps_G`
  have h1 : g (NSOrbit.Rnd3a.upward (0 + longF n y * kappa9 * .held y.eG)) (f * (3 / Real.sqrt 8) * y.eG.val) := by
    obtain ⟨eU, elo⟩ := adm_range M (S y.eG (by simp))
    have k1 : (1 : ℝ) ≤ 3 / Real.sqrt 8 := by
      rw [one_le_div (Real.sqrt_pos.2 (by norm_num)), Real.sqrt_le_left (by norm_num)]; norm_num
    have k9 := (NSOrbit.LapRnd219Aux1.kappa9_props M L hL).2
    have K : Upto 3 (kappa9.eval M L) :=
      ⟨(kappa9_inRange M L hL).2.1, le_trans (zero_le_one.trans k1) k9,
        (kappa9_inRange M L hL).2.2.trans (by norm_num)⟩
    obtain ⟨m, mv⟩ := mul_step M FU K (by norm_num) (by norm_num)
    have FK : (2 : ℝ) ^ (-333 : ℤ) ≤ ((longF n y).eval M L).val * (kappa9.eval M L).val :=
      Fv.trans (le_mul_of_one_le_right F0 (k1.trans k9))
    have mlo : (1 - u) * (f * (3 / Real.sqrt 8)) ≤ (M.mul_rn ((longF n y).eval M L) (kappa9.eval M L)).val := by
      rw [mv]
      exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul Fge k9 (zero_le_one.trans k1) F0) o0)
        (rn_low M (Or.inr (normal_of (by norm_num) FK)))
    have msmall : (2 : ℝ) ^ (-334 : ℤ) ≤ (M.mul_rn ((longF n y).eval M L) (kappa9.eval M L)).val := by
      rw [mv]
      refine le_trans ?_ (rn_low M (Or.inr (normal_of (by norm_num) FK)))
      have h := mul_le_mul half FK tiny.le o0
      rw [down] at h
      linarith
    obtain ⟨m2, m2v⟩ := mul_step M m eU (by norm_num) (by norm_num)
    have k0 : (0 : ℝ) ≤ 3 / Real.sqrt 8 := zero_le_one.trans k1
    have c : (1 - u) ^ 2 * (f * (3 / Real.sqrt 8) * y.eG.val) ≤
        (M.mul_rn (M.mul_rn ((longF n y).eval M L) (kappa9.eval M L)) y.eG).val := by
      have a : (1 - u) * ((M.mul_rn ((longF n y).eval M L) (kappa9.eval M L)).val * y.eG.val) ≤
          (M.mul_rn (M.mul_rn ((longF n y).eval M L) (kappa9.eval M L)) y.eG).val := by
        rw [m2v]
        refine rn_low M ?_
        rcases elo with z | lo
        · exact Or.inl (by rw [z, mul_zero])
        · exact Or.inr (normal_of (by norm_num) (prod_ge msmall lo))
      refine le_trans ?_ a
      have b := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right mlo eU.2.1) o0
      refine le_trans (le_of_eq ?_) b
      ring
    exact go (longF n y * kappa9 * FloatExpr.held y.eG) _ m2 (by norm_num) (by norm_num) 2 (by norm_num)
      (mul_nonneg (mul_nonneg f0' k0) eU.2.1) c
  -- the two row fields
  have rows : ∀ v : Float64Val, Admissible M v →
      g (NSOrbit.Rnd3a.upward (0 + 2 * longU n y * .sq (.held v))) (2 * s * v.val ^ 2) := by
    intro v hv
    obtain ⟨vU, vlo⟩ := adm_range M hv
    obtain ⟨qU, qge, qlo⟩ := sq_step M L hL vU vlo
    have two : (2 : FloatExpr).eval M L = .finite 2 NSOrbit.KitFloat.isFloat64_two := by
      change toFloat M ((2 : ℕ) : ℝ) = _
      rw [Nat.cast_ofNat]
      exact roundRNVal_eq_self M NSOrbit.KitFloat.isFloat64_two
    have T2 : Upto 1 ((2 : FloatExpr).eval M L) := by
      rw [two]
      exact ⟨trivial, show (0 : ℝ) ≤ 2 by norm_num, show (2 : ℝ) ≤ 2 ^ (1 : ℤ) by norm_num⟩
    have tv : ((2 : FloatExpr).eval M L).val = 2 := by rw [two]; rfl
    obtain ⟨m, mv⟩ := mul_step M T2 UU (by norm_num) (by norm_num)
    rw [tv] at mv
    have Uv : (2 : ℝ) ^ (-333 : ℤ) ≤ ((longU n y).eval M L).val := slo.trans Uge
    have U0 : 0 ≤ ((longU n y).eval M L).val := tiny.le.trans Uv
    have big : (2 : ℝ) ^ (-333 : ℤ) ≤ 2 * ((longU n y).eval M L).val := by linarith
    have low : (1 - u) * (2 * ((longU n y).eval M L).val) ≤ (M.mul_rn ((2 : FloatExpr).eval M L)
        ((longU n y).eval M L)).val := by
      rw [mv]
      exact rn_low M (Or.inr (normal_of (by norm_num) big))
    have mbig : (2 : ℝ) ^ (-333 : ℤ) ≤ (M.mul_rn ((2 : FloatExpr).eval M L) ((longU n y).eval M L)).val := by
      refine le_trans ?_ low
      have h := mul_le_mul half (show (2 : ℝ) ^ (-333 : ℤ) * 2 ≤ 2 * ((longU n y).eval M L).val by linarith)
        (mul_nonneg tiny.le zero_le_two) o0
      linarith
    obtain ⟨m2, m2v⟩ := mul_step M m qU (by norm_num) (by norm_num)
    have c : (1 - u) ^ 12 * (2 * s * v.val ^ 2) ≤ (M.mul_rn (M.mul_rn ((2 : FloatExpr).eval M L)
        ((longU n y).eval M L)) ((FloatExpr.sq (.held v)).eval M L)).val := by
      have a : (1 - u) * ((M.mul_rn ((2 : FloatExpr).eval M L) ((longU n y).eval M L)).val *
          ((FloatExpr.sq (.held v)).eval M L).val) ≤ (M.mul_rn (M.mul_rn ((2 : FloatExpr).eval M L)
          ((longU n y).eval M L)) ((FloatExpr.sq (.held v)).eval M L)).val := by
        rw [m2v]
        refine rn_low M ?_
        rcases qlo with z | lo
        · exact Or.inl (by rw [z, mul_zero])
        · exact Or.inr (normal_of (by norm_num) (prod_ge mbig lo))
      refine le_trans ?_ a
      have low' : (1 - u) * (2 * s) ≤ (M.mul_rn ((2 : FloatExpr).eval M L) ((longU n y).eval M L)).val :=
        le_trans (mul_le_mul_of_nonneg_left (by linarith) o0) low
      have b := mul_le_mul_of_nonneg_left (mul_le_mul low' qge
        (mul_nonneg (pow_nonneg o0 10) (sq_nonneg v.val)) m.2.1) o0
      refine le_trans (le_of_eq ?_) b
      ring
    exact go (2 * longU n y * .sq (.held v)) _ m2 (by norm_num) (by norm_num) 12 (by norm_num)
      (mul_nonneg (mul_nonneg zero_le_two s0') (sq_nonneg _)) c
  -- the reciprocal
  have h4 : g (NSOrbit.Rnd3a.upward (0 + 1 / (if longHigh n y then .held y.upH else .held y.upL))) (1 / R.val) := by
    rw [Re]
    obtain ⟨q, qlo⟩ := recip R Rf.1 Rf.2
    have r0 : 0 < R.val := lt_of_lt_of_le tiny Rf.2
    exact go (1 / FloatExpr.held R) (1 / R.val) q (by norm_num) (by norm_num) 1 (by norm_num)
      (div_nonneg zero_le_one r0.le) (by rw [pow_one]; exact qlo)
  rw [T]
  exact ⟨h0, h1, rows y.eW (S y.eW (by simp)), rows y.eO (S y.eO (by simp)), h4⟩

theorem RemainderCharges.long_harmonic_terms.contract (M : ArithModel) (L : ArithLibsV5) (hL : OutsideFactsV5 M L)
    (n : Option ℤ) (x : CellBounds)
    -- tests of `RemainderCharges.__init__`, lines 129-145
    (tested : x.Tested M)
    -- data check: `count/models_check.py:128, 306`, `checks/clauses.py:917-923`
    (one_part : x.hi.length ≤ 1) :
    let h := RemainderCharges.long_harmonic_terms M L n x
    (∀ i, (h i).IsFin ∧ 0 ≤ (h i).val) ∧
    (x.hi = [] → ∀ i, h i = float64Zero) ∧
    (∀ j, Covers n x j →
      (Rnd3aB.longHExact (some j) x).1 ≤ (h 0).val ∧ (Rnd3aB.longHExact (some j) x).2.1 ≤ (h 1).val ∧
      (Rnd3aB.longHExact (some j) x).2.2.1 ≤ (h 2).val ∧ (Rnd3aB.longHExact (some j) x).2.2.2.1 ≤ (h 3).val) ∧
    (∀ j : ℤ, (n = some j ∨ n = none ∧ ∀ y ∈ x.hi, (y.N : ℤ) < |j|) →
      (Rnd3aB.longHExact (some j) x).2.2.2.2 ≤ (h 4).val) ∧
    (∀ y, x.hi = [y] → (y.eS.val ≠ 0 → 0 < (h 0).val) ∧ (y.eG.val ≠ 0 → 0 < (h 1).val) ∧
      (y.eW.val ≠ 0 → 0 < (h 2).val) ∧ (y.eO.val ≠ 0 → 0 < (h 3).val) ∧ 0 < (h 4).val) := by
  classical
  intro h
  have empty : x.hi = [] → ∀ i, h i = float64Zero := by
    intro e i
    have t : longHarmonicTerms n x = ⟨0, 0, 0, 0, 0⟩ := by
      unfold longHarmonicTerms; rw [e]; rfl
    have z : (0 : FloatExpr).eval M L = float64Zero := toFloat_zero M
    simp only [h, RemainderCharges.long_harmonic_terms, t, z]
    fin_cases i <;> rfl
  -- the exact numbers of `n` are reached
  have main : (∀ i, (h i).IsFin) ∧
      (Rnd3aB.longHExact n x).1 ≤ (h 0).val ∧ (Rnd3aB.longHExact n x).2.1 ≤ (h 1).val ∧
      (Rnd3aB.longHExact n x).2.2.1 ≤ (h 2).val ∧ (Rnd3aB.longHExact n x).2.2.2.1 ≤ (h 3).val ∧
      (Rnd3aB.longHExact n x).2.2.2.2 ≤ (h 4).val := by
    rcases e : x.hi with _ | ⟨y, l⟩
    · have z : Rnd3aB.longHExact n x = 0 := by rw [longHExact_eq, e]; rfl
      rw [z]
      refine ⟨fun i => ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [empty e]; exact isFin_float64Zero
      all_goals (rw [empty e]; exact le_of_eq val_float64Zero.symm)
    have nil : l = [] := by
      rw [e, List.length_cons] at one_part
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst nil
    have hy : y ∈ x.hi := by rw [e]; exact List.mem_singleton_self y
    have P := tested.2 y hy
    obtain ⟨a0, a1, a2, a3, a4⟩ := long_one M L hL n y P.1 P.2
    have one : Rnd3aB.longHExact n x = term n y := by rw [longHExact_eq, e]; exact zero_add _
    have t : longHarmonicTerms n x = ⟨NSOrbit.Rnd3a.upward (0 + longF n y * .held y.eS),
        NSOrbit.Rnd3a.upward (0 + longF n y * kappa9 * .held y.eG),
        NSOrbit.Rnd3a.upward (0 + 2 * longU n y * .sq (.held y.eW)),
        NSOrbit.Rnd3a.upward (0 + 2 * longU n y * .sq (.held y.eO)),
        NSOrbit.Rnd3a.upward (0 + 1 / (if longHigh n y then .held y.upH else .held y.upL))⟩ := by
      unfold longHarmonicTerms; rw [e]; rfl
    have g : h = ![(NSOrbit.Rnd3a.upward (0 + longF n y * .held y.eS)).eval M L,
        (NSOrbit.Rnd3a.upward (0 + longF n y * kappa9 * .held y.eG)).eval M L,
        (NSOrbit.Rnd3a.upward (0 + 2 * longU n y * .sq (.held y.eW))).eval M L,
        (NSOrbit.Rnd3a.upward (0 + 2 * longU n y * .sq (.held y.eO))).eval M L,
        (NSOrbit.Rnd3a.upward (0 + 1 / (if longHigh n y then .held y.upH else .held y.upL))).eval M L] := by
      simp only [h, RemainderCharges.long_harmonic_terms, t]
    rw [one, g]
    refine ⟨fun i => ?_, a0.2, a1.2, a2.2, a3.2, a4.2⟩
    fin_cases i
    · exact a0.1
    · exact a1.1
    · exact a2.1
    · exact a3.1
    · exact a4.1
  obtain ⟨fin, o0, o1, o2, o3, o4⟩ := main
  obtain ⟨n0, n1, n2, n3, n4⟩ := NSOrbit.LapRnd219Main.longHExact_nonneg M n x tested
  refine ⟨?_, empty, ?_, ?_, ?_⟩
  · intro i
    refine ⟨fin i, ?_⟩
    fin_cases i
    · exact n0.trans o0
    · exact n1.trans o1
    · exact n2.trans o2
    · exact n3.trans o3
    · exact n4.trans o4
  · intro j cov
    obtain ⟨a, b, c, d⟩ := H_le M x tested n j cov
    exact ⟨a.trans o0, b.trans o1, c.trans o2, d.trans o3⟩
  · intro j hj
    refine le_trans (le_of_eq ?_) o4
    rcases hj with rfl | ⟨rfl, high⟩
    · rfl
    · have t : ∀ y ∈ x.hi, (term (some j) y).2.2.2.2 = (term none y).2.2.2.2 := by
        intro y hy
        have e : longHigh (some j) y := (high_some j y).2 (high y hy)
        simp [term, e, high_none y]
      let π : (ℝ × ℝ × ℝ × ℝ × ℝ) →+ ℝ := (((AddMonoidHom.snd ℝ ℝ).comp (AddMonoidHom.snd ℝ _)).comp
        (AddMonoidHom.snd ℝ _)).comp (AddMonoidHom.snd ℝ _)
      have a := foldl_le π (term (some j)) (term none) x.hi 0 0 (fun y hy => (t y hy).le) le_rfl
      have b := foldl_le π (term none) (term (some j)) x.hi 0 0 (fun y hy => (t y hy).ge) le_rfl
      rw [longHExact_eq, longHExact_eq]
      exact le_antisymm a b
  · intro y e
    have hy : y ∈ x.hi := by rw [e]; exact List.mem_singleton_self y
    obtain ⟨eS0, eG0, b0, L0, H0⟩ := part_pos M tested hy
    have one : Rnd3aB.longHExact n x = term n y := by
      rw [longHExact_eq, e]
      exact zero_add _
    have k9 : (0 : ℝ) < 3 / Real.sqrt 8 := div_pos (by norm_num) (Real.sqrt_pos.2 (by norm_num))
    have i1 : (0 : ℝ) < 1 + 1 / y.beta.val := by positivity
    have f0 : (0 : ℝ) < (term n y).1 / y.eS.val ∨ y.eS.val = 0 := by
      by_cases z : y.eS.val = 0
      · exact Or.inr z
      left
      unfold term
      simp only
      rw [mul_div_assoc, div_self z, mul_one]
      split_ifs <;> first | exact i1 | exact b0 | exact lt_max_of_lt_right b0
    have pos : ∃ f s r : ℝ, 0 < f ∧ 0 < s ∧ 0 < r ∧ term n y = (f * y.eS.val, f * (3 / Real.sqrt 8) * y.eG.val,
        2 * s * y.eW.val ^ 2, 2 * s * y.eO.val ^ 2, 1 / r) := by
      refine ⟨_, _, _, ?_, ?_, ?_, rfl⟩
      · split_ifs <;> first | exact i1 | exact b0 | exact lt_max_of_lt_right b0
      · split_ifs <;> first | exact add_pos L0 H0 | exact H0
      · split_ifs <;> first | exact H0 | exact L0
    obtain ⟨f, s, r, f0', s0, r0', eq⟩ := pos
    rw [one, eq] at o0 o1 o2 o3 o4
    refine ⟨fun z => ?_, fun z => ?_, fun z => ?_, fun z => ?_, ?_⟩
    · exact lt_of_lt_of_le (mul_pos f0' (lt_of_le_of_ne eS0 (Ne.symm z))) o0
    · exact lt_of_lt_of_le (mul_pos (mul_pos f0' k9) (lt_of_le_of_ne eG0 (Ne.symm z))) o1
    · exact lt_of_lt_of_le (mul_pos (mul_pos two_pos s0) (by positivity)) o2
    · exact lt_of_lt_of_le (mul_pos (mul_pos two_pos s0) (by positivity)) o3
    · exact lt_of_lt_of_le (div_pos one_pos r0') o4

/-! ### `RemainderCharges.band_charges` -/

/-- `RemainderCharges.band_charges`, lines 365-376, for the mode `(n, l)`; `low` says `|l| ≤ l_b`, `f` is the result of
`free_numbers` and `x` the bounds of the cell (both looked up: glue, `Assumptions.md` N27). -/
noncomputable def RemainderCharges.band_charges (M : ArithModel) (L : ArithLibsV5) (x : CellBounds) (f : FreeNumbers)
    (low : Prop) (n : ℤ) (ell : Float64Val) : Prog (Float64Val × Float64Val × Float64Val) := do
  Prog.require (ell = f.ell)
  pure ((bandCharges x f low n).1.eval M L, (bandCharges x f low n).2.1.eval M L, (bandCharges x f low n).2.2.eval M L)

theorem RemainderCharges.band_charges.exists_result (M : ArithModel) (L : ArithLibsV5) (x : CellBounds)
    (f : FreeNumbers) (low : Prop) (n : ℤ) : ∃ r, r ∈ RemainderCharges.band_charges M L x f low n f.ell :=
  ⟨_, (), rfl, rfl⟩

/-- The bounds of a cell and its weights, as far as the charges use them. -/
structure ChargeInput (M : ArithModel) (x : CellBounds) (f : FreeNumbers) : Prop where
  /-- tests of `RemainderCharges.__init__`, lines 129-145 -/
  tested : x.Tested M
  /-- the errors beyond the models are 0: data check, `count/count.py:123-126` -/
  no_perp : x.NoPerp
  /-- tests of `free_numbers`, lines 224-236 -/
  weights_tested : f.Tested x
  /-- `free_numbers` returns finite numbers `≥ 0` (`charges.md`, section of `free_numbers`) -/
  weights_nonneg : Rnd3aB.FreeNumbersFinNN f

private lemma free_nonneg {f : FreeNumbers} (h : Rnd3aB.FreeNumbersFinNN f) :
    0 ≤ f.upsilon.val ∧ 0 ≤ f.gammaO.val ∧ 0 ≤ f.L.val ∧ 0 ≤ f.ell.val :=
  ⟨(h _ (by simp)).2, (h _ (by simp)).2, (h _ (by simp)).2, (h _ (by simp)).2⟩

open Classical in
theorem RemainderCharges.band_charges.contract (M : ArithModel) (L : ArithLibsV5) (hL : OutsideFactsV5 M L)
    (x : CellBounds) (f : FreeNumbers) (low : Prop) (n : ℤ) (ell : Float64Val) (input : ChargeInput M x f)
    -- the rerun, `checks/underflow.py:104-171`
    (long_in_range : Rnd3aB.longHInRange M L (some n) x)
    (in_range : (bandCharges x f low n).1.InRange M L ∧ (bandCharges x f low n).2.1.InRange M L ∧
      (bandCharges x f low n).2.2.InRange M L)
    {c : Float64Val × Float64Val × Float64Val} (hc : c ∈ RemainderCharges.band_charges M L x f low n ell) :
    let H := Rnd3aB.longHExact (some n) x
    let k9 : ℝ := 3 / Real.sqrt 8
    (c.1.IsFin ∧ c.2.1.IsFin ∧ c.2.2.IsFin) ∧ (0 ≤ c.1.val ∧ 0 ≤ c.2.1.val ∧ 0 ≤ c.2.2.val) ∧
    x.eS.val + 2 * f.upsilon.val * x.eW.val ^ 2 + H.1 + H.2.2.1 ≤ c.1.val ∧
    (k9 * x.eG.val + H.2.1) * f.L.val + (if low then f.gammaO.val else 0) ≤ c.2.1.val ∧
    (k9 * x.eG.val + H.2.1) / ell.val + 2 * f.upsilon.val * x.eO.val ^ 2 + H.2.2.2.1 ≤ c.2.2.val := by
  intro H k9
  obtain ⟨_, e, rfl⟩ := hc
  obtain rfl : ell = f.ell := e
  obtain ⟨r1, r2, r3⟩ := in_range
  have old := NSOrbit.rnd_218 M L x f low n hL input.tested input.no_perp input.weights_tested
    input.weights_nonneg long_in_range r1 r2 r3
  obtain ⟨o1, o2, o3⟩ := old
  obtain ⟨n0, n1, n2, n3, -⟩ := NSOrbit.LapRnd219Main.longHExact_nonneg M (some n) x input.tested
  obtain ⟨up, go, fL, fell⟩ := free_nonneg input.weights_nonneg
  have eS := (NSOrbit.LapRnd219Aux1.val_nonneg_of_admissible (input.tested.1 x.eS (by simp))).2
  have eG := (NSOrbit.LapRnd219Aux1.val_nonneg_of_admissible (input.tested.1 x.eG (by simp))).2
  have k0 : (0 : ℝ) ≤ k9 := div_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have kg : 0 ≤ k9 * x.eG.val + H.2.1 := add_nonneg (mul_nonneg k0 eG) n1
  have g0 : 0 ≤ if low then f.gammaO.val else 0 := by split_ifs <;> linarith
  have a : 0 ≤ 2 * f.upsilon.val * x.eW.val ^ 2 := mul_nonneg (mul_nonneg two_pos.le up) (sq_nonneg _)
  have b : 0 ≤ 2 * f.upsilon.val * x.eO.val ^ 2 := mul_nonneg (mul_nonneg two_pos.le up) (sq_nonneg _)
  refine ⟨⟨NSOrbit.LapRnd219Aux1.eval_isFin_of_inRange r1, NSOrbit.LapRnd219Aux1.eval_isFin_of_inRange r2,
    NSOrbit.LapRnd219Aux1.eval_isFin_of_inRange r3⟩, ⟨le_trans ?_ o1, le_trans ?_ o2, le_trans ?_ o3⟩, o1, o2, o3⟩
  · exact add_nonneg (add_nonneg (add_nonneg eS a) n0) n2
  · exact add_nonneg (mul_nonneg kg fL) g0
  · exact add_nonneg (add_nonneg (div_nonneg kg fell) b) n3

/-! ### `RemainderCharges.deactivated_charges` -/

/-- `RemainderCharges.deactivated_charges`, lines 392-406, for a cell without classes (data check,
`count/models_check.py:128, 306`; so the loop of lines 396-399 does nothing): the three entries and `gamma_D`. -/
noncomputable def RemainderCharges.deactivated_charges (M : ArithModel) (L : ArithLibsV5) (x : CellBounds)
    (f : FreeNumbers) (n : Option ℤ) : (Float64Val × Float64Val × Float64Val) × Float64Val :=
  (((deactivatedCharges x f n).1.eval M L, (deactivatedCharges x f n).2.1.eval M L,
    (deactivatedCharges x f n).2.2.eval M L), f.gammaD)

/-- The first scalar sum of line 402, before the two factors `RAISE`. -/
noncomputable def sum1 (x : CellBounds) (f : FreeNumbers) (n : Option ℤ) : FloatExpr :=
  .held x.eS + 2 * .held f.upsilon * .sq (.held x.eW) + (tailPerp x f).1 + (longHarmonicTerms n x).h0
    + (longHarmonicTerms n x).h2

/-- The second sum, line 404. -/
noncomputable def sum2 (x : CellBounds) (f : FreeNumbers) (n : Option ℤ) : FloatExpr :=
  (kappa9 * .held x.eG + (longHarmonicTerms n x).h1) * .held f.L + (tailPerp x f).2.1

/-- The third sum, line 405. -/
noncomputable def sum3 (x : CellBounds) (f : FreeNumbers) (n : Option ℤ) : FloatExpr :=
  (kappa9 * .held x.eG + (longHarmonicTerms n x).h1) / .held f.ell + 2 * .held f.upsilon * .sq (.held x.eO)
    + (tailPerp x f).2.2 + (longHarmonicTerms n x).h3

/-! #### The size of the three sums, from the rerun -/

/-- `x` is 0 or a normal number, between 0 and `B`. -/
private def Small (B : ℝ) (v : Float64Val) : Prop :=
  v.IsFin ∧ 0 ≤ v.val ∧ (v.val = 0 ∨ 2 ^ (-1022 : ℤ) ≤ v.val) ∧ v.val ≤ B

private lemma small_mono {A B : ℝ} {v : Float64Val} (h : Small A v) (ab : A ≤ B) : Small B v :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans ab⟩

private lemma small_zero {B : ℝ} (b : 0 ≤ B) : Small B float64Zero :=
  ⟨isFin_float64Zero, val_float64Zero.ge, Or.inl val_float64Zero, val_float64Zero.le.trans b⟩

/-- A finite rounded sum of two such numbers is again one. -/
private lemma small_add (M : ArithModel) {A B : ℝ} {a b : Float64Val} (ha : Small A a) (hb : Small B b)
    (f : (M.add_rn a b).IsFin) : Small ((1 + u) * (A + B)) (M.add_rn a b) := by
  obtain ⟨af, a0, an, aA⟩ := ha
  obtain ⟨bf, b0, bn, bB⟩ := hb
  have v := add_rn_val M f
  have s0 : 0 ≤ a.val + b.val := add_nonneg a0 b0
  refine ⟨f, v ▸ NSOrbit.KitFloat.rn_nonneg M s0, ?_, ?_⟩
  · have two : (2 : ℝ) ^ (-1022 : ℤ) ≤ a.val + b.val → (2 : ℝ) ^ (-1022 : ℤ) ≤ (M.add_rn a b).val := by
      intro h
      rw [v]
      refine le_rn_of_le M ⟨1, -1022, by norm_num, by norm_num, ?_⟩ h
      rw [Int.cast_one, one_mul]
    rcases an with z | n
    · rcases bn with z' | n'
      · exact Or.inl (by rw [v, z, z', add_zero, rn_zero])
      · exact Or.inr (two (n'.trans (le_add_of_nonneg_left a0)))
    · exact Or.inr (two (n.trans (le_add_of_nonneg_right b0)))
  · have e := rn_add_err M (isFloat64Unbounded_val af) (isFloat64Unbounded_val bf)
    rw [← v, abs_of_nonneg s0] at e
    have h := (abs_le.1 e).2
    have k := mul_le_mul_of_nonneg_left (add_le_add aA bB) one_add_u_pos.le
    linarith

/-- A product, quotient or square that passed the rerun and is `≥ 0`. -/
private lemma small_noted (M : ArithModel) {v : Float64Val} {P : Prop} (h : Noted M v P) (v0 : 0 ≤ v.val) :
    Small ((1 + u) * 10 ^ 300) v := by
  obtain ⟨f, lt, -, normal⟩ := h
  refine ⟨f, v0, ?_, ?_⟩
  · by_cases z : v.val = 0
    · exact Or.inl z
    · have := normal z
      rw [abs_of_nonneg v0] at this
      exact Or.inr this
  · have om : (10 : ℝ) ^ 300 ≤ omegaMax := ten_pow_le_omegaMax (by norm_num)
    have tf : (toFloat M ((10 : ℝ) ^ 300)).IsFin :=
      (roundRNVal_isFin_iff M).2 (abs_rn_le_omegaMax M (by rw [abs_of_nonneg (by positivity)]; exact om))
    have tv : (toFloat M ((10 : ℝ) ^ 300)).val = M.rn (10 ^ 300) := roundRNVal_val M tf
    have n : (2 : ℝ) ^ (-1022 : ℤ) ≤ (10 : ℝ) ^ 300 :=
      le_trans (zpow_le_one_of_nonpos₀ one_le_two (by norm_num)) (one_le_pow₀ (by norm_num))
    have up := rn_le_of_normal M n
    obtain ⟨x, hx, e⟩ := exists_finite_of_isFin f
    obtain ⟨y, hy, e'⟩ := exists_finite_of_isFin tf
    have xy : |x| < y := by
      rw [e, e'] at lt
      exact lt
    rw [e] at v0 ⊢
    rw [e'] at tv
    change y = _ at tv
    change x ≤ _
    change (0 : ℝ) ≤ x at v0
    rw [abs_of_nonneg v0] at xy
    linarith

private lemma small_lit_admissible (M : ArithModel) {v : Float64Val} (h : Admissible M v) :
    Small ((1 + u) * 10 ^ 300) v := by
  have vv := NSOrbit.LapRnd219Aux1.val_nonneg_of_admissible h
  rcases h with rfl | ⟨lo, hi⟩
  · exact small_zero (mul_nonneg one_add_u_pos.le (by positivity))
  have l0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 10 ^ 100 := by
    refine le_trans tiny_le (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have s1 : (1 : ℝ) / 10 ^ 100 ≤ 2 := le_trans (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)) one_le_two
  obtain ⟨cf, cv⟩ := lit_small M (x := 1 / 10 ^ 100) (by positivity) s1
  have om : (10 : ℝ) ^ 100 ≤ omegaMax := ten_pow_le_omegaMax (by norm_num)
  have tf : (toFloat M ((10 : ℝ) ^ 100)).IsFin :=
    (roundRNVal_isFin_iff M).2 (abs_rn_le_omegaMax M (by rw [abs_of_nonneg (by positivity)]; exact om))
  have tv : (toFloat M ((10 : ℝ) ^ 100)).val = M.rn (10 ^ 100) := roundRNVal_val M tf
  have n : (2 : ℝ) ^ (-1022 : ℤ) ≤ (10 : ℝ) ^ 100 :=
    le_trans (zpow_le_one_of_nonpos₀ one_le_two (by norm_num)) (one_le_pow₀ (by norm_num))
  have up := rn_le_of_normal M n
  obtain ⟨x, hx, e⟩ := exists_finite_of_isFin vv.1
  obtain ⟨y, hy, e'⟩ := exists_finite_of_isFin tf
  obtain ⟨z, hz, e''⟩ := exists_finite_of_isFin (show (toFloat M (1 / 10 ^ 100)).IsFin from cf)
  have xy : x < y := by
    rw [e, e'] at hi
    exact hi
  have zx : z < x := by
    rw [e, e''] at lo
    exact lo
  have zn : (2 : ℝ) ^ (-1022 : ℤ) ≤ z := by
    have h : z = M.rn (1 / 10 ^ 100) := by
      have h := cv
      change (toFloat M (1 / 10 ^ 100)).val = _ at h
      rw [e''] at h
      exact h
    rw [h]
    refine le_rn_of_le M ⟨1, -1022, by norm_num, by norm_num, ?_⟩ l0
    rw [Int.cast_one, one_mul]
  have xn : (2 : ℝ) ^ (-1022 : ℤ) ≤ x := zn.trans zx.le
  rw [e'] at tv
  change y = _ at tv
  have x0 : 0 ≤ x := le_trans (zpow_pos two_pos _).le xn
  have bound : x ≤ (1 + u) * 10 ^ 300 := by
    have k : (10 : ℝ) ^ 100 ≤ 10 ^ 300 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    rw [tv] at xy
    exact xy.le.trans (up.trans (mul_le_mul_of_nonneg_left k one_add_u_pos.le))
  rw [e]
  exact ⟨trivial, x0, Or.inr xn, bound⟩

/-- The constant of `upward`. -/
private lemma small_tiny (M : ArithModel) : Small ((1 + u) * 10 ^ 300) (lit M (1 / 10 ^ 300)) := by
  obtain ⟨f, -, hi, pos⟩ := lit_pos M (x := 1 / 10 ^ 300) le_rfl
    (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))
  obtain ⟨-, v⟩ := lit_small M (x := 1 / 10 ^ 300) (by positivity)
    (le_trans (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)) one_le_two)
  refine ⟨f, pos.le, Or.inr ?_, hi.trans (mul_le_mul_of_nonneg_left ?_ one_add_u_pos.le)⟩
  · rw [v]
    refine le_rn_of_le M ⟨1, -1022, by norm_num, by norm_num, ?_⟩ tiny_le
    rw [Int.cast_one, one_mul]
  · exact le_trans (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)) (one_le_pow₀ (by norm_num))

/-- `upward(X)` with `X >= 0`, after the rerun. -/
private lemma small_upward (M : ArithModel) (L : ArithLibsV5) (X : FloatExpr) (r : (NSOrbit.Rnd3a.upward X).InRange M L)
    (X0 : 0 ≤ (X.eval M L).val) : Small (2 * 10 ^ 300 * (1 + u) ^ 2) ((NSOrbit.Rnd3a.upward X).eval M L) := by
  have f : ((NSOrbit.Rnd3a.upward X).eval M L).IsFin := NSOrbit.LapRnd219Aux1.eval_isFin_of_inRange r
  have m : Noted M ((X * NSOrbit.Rnd3a.UP).eval M L)
      ((X.eval M L).val ≠ 0 ∧ (NSOrbit.Rnd3a.UP.eval M L).val ≠ 0) := r.1.2.2
  have mv : (X * NSOrbit.Rnd3a.UP).eval M L = M.mul_rn (X.eval M L) (UP M) := by
    change M.mul_rn (X.eval M L) (NSOrbit.Rnd3a.UP.eval M L) = _
    rw [old_UP]
  have m0 : 0 ≤ ((X * NSOrbit.Rnd3a.UP).eval M L).val := by
    have mf := m.1
    rw [mv] at mf ⊢
    rw [mul_rn_val M mf, (UP_val M).2]
    exact NSOrbit.KitFloat.rn_nonneg M (mul_nonneg X0 (by have := u_nonneg; positivity))
  have c : Small ((1 + u) * 10 ^ 300) ((FloatExpr.ifNonzero X 1e-300 0).eval M L) := by
    classical
    have h300 : ((OfScientific.ofScientific 1 true 300 : ℚ) : ℝ) = 1 / 10 ^ 300 := by
      rw [Rat.cast_ofScientific, Lean.Grind.LawfulOfScientific.ofScientific_def]
      simp
    have a : (1e-300 : FloatExpr).eval M L = lit M (1 / 10 ^ 300) := by
      change toFloat M ((OfScientific.ofScientific 1 true 300 : ℚ) : ℝ) = _
      rw [h300]
      rfl
    have z : (0 : FloatExpr).eval M L = float64Zero := toFloat_zero M
    change Small _ (if truthy (X.eval M L) then (1e-300 : FloatExpr).eval M L else (0 : FloatExpr).eval M L)
    rw [a, z]
    split_ifs
    · exact small_tiny M
    · exact small_zero (mul_nonneg one_add_u_pos.le (by positivity))
  have h := small_add M (small_noted M m m0) c f
  change Small _ ((NSOrbit.Rnd3a.upward X).eval M L) at h
  refine small_mono h (le_of_eq ?_)
  ring

private lemma val_mul_nonneg (M : ArithModel) {a b : Float64Val} (f : (M.mul_rn a b).IsFin) (a0 : 0 ≤ a.val)
    (b0 : 0 ≤ b.val) : 0 ≤ (M.mul_rn a b).val := mul_rn_val M f ▸ NSOrbit.KitFloat.rn_nonneg M (mul_nonneg a0 b0)

private lemma val_add_nonneg (M : ArithModel) {a b : Float64Val} (f : (M.add_rn a b).IsFin) (a0 : 0 ≤ a.val)
    (b0 : 0 ≤ b.val) : 0 ≤ (M.add_rn a b).val := add_rn_val M f ▸ NSOrbit.KitFloat.rn_nonneg M (add_nonneg a0 b0)

/-- The numbers `f` and `u` of one long part are `≥ 0`. -/
private lemma long_factors (M : ArithModel) (L : ArithLibsV5) (n : Option ℤ) (y : LongPart)
    (beta : y.beta.IsFin ∧ 0 ≤ y.beta.val) (upL : y.upL.IsFin ∧ 0 ≤ y.upL.val) (upH : y.upH.IsFin ∧ 0 ≤ y.upH.val) :
    ((longF n y).InRange M L → 0 ≤ ((longF n y).eval M L).val) ∧
    ((longU n y).InRange M L → 0 ≤ ((longU n y).eval M L).val) := by
  classical
  have pm : ∀ a b : Float64Val, 0 ≤ a.val → 0 ≤ b.val → 0 ≤ (pyMax a b).val := by
    intro a b ha hb
    unfold pyMax
    split_ifs
    exacts [hb, ha]
  have up : ∀ X : FloatExpr, (NSOrbit.Rnd3a.upward X).InRange M L → 0 ≤ (X.eval M L).val →
      0 ≤ ((NSOrbit.Rnd3a.upward X).eval M L).val := fun X r X0 => (small_upward M L X r X0).2.1
  have one : (1 : FloatExpr).eval M L = float64One := by
    change toFloat M ((1 : ℕ) : ℝ) = _
    rw [Nat.cast_one]
    exact roundRNVal_eq_self M isFloat64_one
  constructor
  · intro r
    have main : ∀ g : FloatExpr, g = (if longHigh n y then NSOrbit.Rnd3a.upward (1 + 1 / .held y.beta)
        else .held y.beta) → g.InRange M L → 0 ≤ (g.eval M L).val := by
      intro g e rg
      by_cases h : longHigh n y
      · rw [if_pos h] at e
        subst e
        refine up _ rg ?_
        have rx : ((1 : FloatExpr) + 1 / .held y.beta).InRange M L := rg.1.1
        have q : Noted M ((1 / FloatExpr.held y.beta).eval M L) (((1 : FloatExpr).eval M L).val ≠ 0) := rx.2.1.2.2
        have qf := q.1
        have qv : (1 / FloatExpr.held y.beta).eval M L = M.div_rn float64One y.beta := by
          change M.div_rn ((1 : FloatExpr).eval M L) y.beta = _
          rw [one]
        have q0 : 0 ≤ ((1 / FloatExpr.held y.beta).eval M L).val := by
          rw [qv] at qf ⊢
          rw [div_rn_val M isFin_float64One beta.1 qf]
          exact NSOrbit.KitFloat.rn_nonneg M (div_nonneg (show (0 : ℝ) ≤ 1 from zero_le_one) beta.2)
        have sf : ((1 : FloatExpr) + 1 / .held y.beta).eval M L |>.IsFin := rx.2.2
        change 0 ≤ (M.add_rn ((1 : FloatExpr).eval M L) ((1 / FloatExpr.held y.beta).eval M L)).val
        refine val_add_nonneg M sf ?_ q0
        rw [one]
        exact show (0 : ℝ) ≤ 1 from zero_le_one
      · rw [if_neg h] at e
        subst e
        exact beta.2
    unfold longF at r ⊢
    by_cases hn : n = none
    · simp only [if_pos hn] at r ⊢
      have r1 := main _ rfl r.1
      change 0 ≤ (pyMax (FloatExpr.eval M L _) y.beta).val
      exact pm _ _ r1 beta.2
    · simp only [if_neg hn] at r ⊢
      exact main _ rfl r
  · intro r
    unfold longU at r ⊢
    by_cases h : longHigh n y
    · rw [if_pos h] at r ⊢
      refine up _ r ?_
      have sf : ((FloatExpr.held y.upL + .held y.upH).eval M L).IsFin := r.1.1.2.2
      exact val_add_nonneg M sf upL.2 upH.2
    · rw [if_neg h]
      exact upH.2

open NSOrbit.LapRnd219Aux1 in
/-- The four numbers `H_0, ..., H_3` of `long_harmonic_terms`, after the rerun, are 0 or normal and not large. -/
private lemma long_small (M : ArithModel) (L : ArithLibsV5) (hL : OutsideFactsV5 M L) (x : CellBounds)
    (tested : x.Tested M) (n : Option ℤ) :
    let B : ℝ := 2 * 10 ^ 300 * (1 + u) ^ 2
    let H := longHarmonicTerms n x
    (H.h0.InRange M L → Small B (H.h0.eval M L)) ∧ (H.h1.InRange M L → Small B (H.h1.eval M L)) ∧
    (H.h2.InRange M L → Small B (H.h2.eval M L)) ∧ (H.h3.InRange M L → Small B (H.h3.eval M L)) := by
  intro B
  have B0 : 0 ≤ B := mul_nonneg (by positivity) (pow_nonneg one_add_u_pos.le 2)
  unfold longHarmonicTerms
  refine List.foldlRecOn (motive := fun out : LongTerms =>
    (out.h0.InRange M L → Small B (out.h0.eval M L)) ∧ (out.h1.InRange M L → Small B (out.h1.eval M L)) ∧
    (out.h2.InRange M L → Small B (out.h2.eval M L)) ∧ (out.h3.InRange M L → Small B (out.h3.eval M L)))
    x.hi _ ?_ ?_
  · have z : (0 : FloatExpr).eval M L = float64Zero := toFloat_zero M
    refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩ <;>
      · change Small B ((0 : FloatExpr).eval M L)
        rw [z]
        exact small_zero B0
  · rintro out ⟨p0, p1, p2, p3⟩ y hy
    have h := tested.2 y hy
    have a := fun v hv => val_nonneg_of_admissible (h.1 v hv)
    have eS := a y.eS (by simp)
    have eG := a y.eG (by simp)
    have eW := a y.eW (by simp)
    have eO := a y.eO (by simp)
    obtain ⟨fF, fU⟩ := long_factors M L n y (a y.beta (by simp)) (a y.upL (by simp)) (a y.upH (by simp))
    have k9 : (kappa9.eval M L).IsFin ∧ 0 ≤ (kappa9.eval M L).val :=
      ⟨(kappa9_props M L hL).1, le_trans (div_nonneg (by norm_num) (Real.sqrt_nonneg _)) (kappa9_props M L hL).2⟩
    have two : 0 ≤ ((2 : FloatExpr).eval M L).val := by
      have e : (2 : FloatExpr).eval M L = .finite 2 NSOrbit.LapRnd219Aux1.isFloat64_two := by
        change toFloat M ((2 : ℕ) : ℝ) = _
        rw [Nat.cast_ofNat]
        exact roundRNVal_eq_self M NSOrbit.LapRnd219Aux1.isFloat64_two
      rw [e]
      exact show (0 : ℝ) ≤ 2 from zero_le_two
    have sq0 : ∀ w : Float64Val, Admissible M w → (FloatExpr.sq (.held w)).InRange M L →
        0 ≤ ((FloatExpr.sq (.held w)).eval M L).val := by
      intro w hw r
      exact hasLower_nonneg (sq_nonneg _)
        (hasLower_sq_of_sqInDomain M L hL (val_nonneg_of_admissible hw).1 (sqInDomain_of_admissible hw) r)
    refine ⟨fun r => ?_, fun r => ?_, fun r => ?_, fun r => ?_⟩
    · have rx : (out.h0 + longF n y * .held y.eS).InRange M L := r.1.1
      refine small_upward M L _ r ?_
      exact val_add_nonneg M rx.2.2 (p0 rx.1).2.1 (val_mul_nonneg M rx.2.1.2.2.1 (fF rx.2.1.1) eS.2)
    · have rx : (out.h1 + longF n y * kappa9 * .held y.eG).InRange M L := r.1.1
      refine small_upward M L _ r ?_
      refine val_add_nonneg M rx.2.2 (p1 rx.1).2.1 (val_mul_nonneg M rx.2.1.2.2.1 ?_ eG.2)
      exact val_mul_nonneg M rx.2.1.1.2.2.1 (fF rx.2.1.1.1) k9.2
    · have rx : (out.h2 + 2 * longU n y * .sq (.held y.eW)).InRange M L := r.1.1
      refine small_upward M L _ r ?_
      refine val_add_nonneg M rx.2.2 (p2 rx.1).2.1 (val_mul_nonneg M rx.2.1.2.2.1 ?_ (sq0 _ (h.1 y.eW (by simp)) rx.2.1.2.1))
      exact val_mul_nonneg M rx.2.1.1.2.2.1 two (fU rx.2.1.1.2.1)
    · have rx : (out.h3 + 2 * longU n y * .sq (.held y.eO)).InRange M L := r.1.1
      refine small_upward M L _ r ?_
      refine val_add_nonneg M rx.2.2 (p3 rx.1).2.1 (val_mul_nonneg M rx.2.1.2.2.1 ?_ (sq0 _ (h.1 y.eO (by simp)) rx.2.1.2.1))
      exact val_mul_nonneg M rx.2.1.1.2.2.1 two (fU rx.2.1.1.2.1)

open NSOrbit.LapRnd219Aux1 in
/-- After the rerun each of the three sums is 0 or a normal number, and at most `10^301`. -/
private lemma sums_small (M : ArithModel) (L : ArithLibsV5) (hL : OutsideFactsV5 M L) (x : CellBounds)
    (f : FreeNumbers) (n : Option ℤ) (input : ChargeInput M x f) (long_in_range : Rnd3aB.longHInRange M L n x)
    (r1 : (sum1 x f n).InRange M L) (r2 : (sum2 x f n).InRange M L) (r3 : (sum3 x f n).InRange M L) :
    Small (10 ^ 301) ((sum1 x f n).eval M L) ∧ Small (10 ^ 301) ((sum2 x f n).eval M L) ∧
    Small (10 ^ 301) ((sum3 x f n).eval M L) := by
  obtain ⟨hx, hperp, hf, hfnn⟩ := input
  obtain ⟨hb1, hb2, hb3, hell, -⟩ := hf.positive
  have hp := hperp
  obtain ⟨pS, pG, pW, pO, -⟩ := hp
  have T1 : (tailPerp x f).1.InRange M L := r1.1.1.2.1
  have two_ups : ((2 * FloatExpr.held f.upsilonPerp).eval M L).IsFin := T1.1.1.2.1.1.2.2.1
  have tz := tail_zero M L hL x f ⟨pS, pG, pW, pO⟩ two_ups (by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;> assumption)
  have t1 : (tailPerp x f).1.eval M L = float64Zero := congrArg Prod.fst tz
  have t2 : (tailPerp x f).2.1.eval M L = float64Zero := congrArg (fun q => q.2.1) tz
  have t3 : (tailPerp x f).2.2.eval M L = float64Zero := congrArg (fun q => q.2.2) tz
  obtain ⟨H0, H1, H2, H3⟩ := long_small M L hL x hx n
  have eS := hx.1 x.eS (by simp)
  have eG := val_nonneg_of_admissible (hx.1 x.eG (by simp))
  have ups := hfnn f.upsilon (by simp)
  have ellf := hfnn f.ell (by simp)
  have ell0 : 0 < f.ell.val := val_of_flt_zero ellf.1 hell
  have k9 : 0 ≤ (kappa9.eval M L).val :=
    le_trans (div_nonneg (by norm_num) (Real.sqrt_nonneg _)) (kappa9_props M L hL).2
  have two : 0 ≤ ((2 : FloatExpr).eval M L).val := by
    have e : (2 : FloatExpr).eval M L = .finite 2 NSOrbit.LapRnd219Aux1.isFloat64_two := by
      change toFloat M ((2 : ℕ) : ℝ) = _
      rw [Nat.cast_ofNat]
      exact roundRNVal_eq_self M NSOrbit.LapRnd219Aux1.isFloat64_two
    rw [e]
    exact show (0 : ℝ) ≤ 2 from zero_le_two
  have m : ∀ w : Float64Val, Admissible M w → (2 * FloatExpr.held f.upsilon * .sq (.held w)).InRange M L →
      Small ((1 + u) * 10 ^ 300) ((2 * FloatExpr.held f.upsilon * .sq (.held w)).eval M L) := by
    intro w hw r
    refine small_noted M r.2.2 (val_mul_nonneg M r.2.2.1 ?_ ?_)
    · exact val_mul_nonneg M r.1.2.2.1 two ups.2
    · exact hasLower_nonneg (sq_nonneg _)
        (hasLower_sq_of_sqInDomain M L hL (val_nonneg_of_admissible hw).1 (sqInDomain_of_admissible hw) r.2.1)
  have kg : (kappa9 * FloatExpr.held x.eG + (longHarmonicTerms n x).h1).InRange M L →
      0 ≤ ((kappa9 * FloatExpr.held x.eG + (longHarmonicTerms n x).h1).eval M L).val := by
    intro r
    exact val_add_nonneg M r.2.2 (val_mul_nonneg M r.1.2.2.1 k9 eG.2) (H1 r.2.1).2.1
  have big : ∀ c : ℝ, c ≤ 10 → c * 10 ^ 300 ≤ 10 ^ 301 := fun c hc =>
    (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (pow_succ' (10 : ℝ) 300).symm
  refine ⟨?_, ?_, ?_⟩
  · have s1 := small_add M (small_lit_admissible M eS) (m x.eW (hx.1 x.eW (by simp)) r1.1.1.1.2.1) r1.1.1.1.2.2
    have s2 := small_add M s1 (show Small 0 ((tailPerp x f).1.eval M L) by rw [t1]; exact small_zero le_rfl)
      r1.1.1.2.2
    have s3 := small_add M s2 (H0 r1.1.2.1) r1.1.2.2
    have s4 := small_add M s3 (H2 r1.2.1) r1.2.2
    refine small_mono s4 (le_trans (le_of_eq (show _ = ((1 + u) * ((1 + u) * ((1 + u) * ((1 + u) * ((1 + u) + (1 + u))
      + 0) + 2 * (1 + u) ^ 2) + 2 * (1 + u) ^ 2)) * 10 ^ 300 by ring)) (big _ (by unfold u; norm_num)))
  · have r := r2.1
    have q : Small ((1 + u) * 10 ^ 300)
        (((kappa9 * FloatExpr.held x.eG + (longHarmonicTerms n x).h1) * .held f.L).eval M L) := by
      refine small_noted M r.2.2 (val_mul_nonneg M r.2.2.1 (kg r.1) (hfnn f.L (by simp)).2)
    have s1 := small_add M q (show Small 0 ((tailPerp x f).2.1.eval M L) by rw [t2]; exact small_zero le_rfl)
      r2.2.2
    refine small_mono s1 (le_trans (le_of_eq (show _ = ((1 + u) * (1 + u)) * 10 ^ 300 by ring))
      (big _ (by unfold u; norm_num)))
  · have r := r3.1.1.1
    have q : Small ((1 + u) * 10 ^ 300)
        (((kappa9 * FloatExpr.held x.eG + (longHarmonicTerms n x).h1) / .held f.ell).eval M L) := by
      refine small_noted M r.2.2 ?_
      have qf : (M.div_rn ((kappa9 * FloatExpr.held x.eG + (longHarmonicTerms n x).h1).eval M L) f.ell).IsFin :=
        r.2.2.1
      exact le_of_le_of_eq (NSOrbit.KitFloat.rn_nonneg M (div_nonneg (kg r.1) ell0.le)) (div_rn_val M r.1.2.2 ellf.1 qf).symm
    have s1 := small_add M q (m x.eO (hx.1 x.eO (by simp)) r3.1.1.2.1) r3.1.1.2.2
    have s2 := small_add M s1 (show Small 0 ((tailPerp x f).2.2.eval M L) by rw [t3]; exact small_zero le_rfl)
      r3.1.2.2
    have s3 := small_add M s2 (H3 r3.2.1) r3.2.2
    refine small_mono s3 (le_trans (le_of_eq (show _ = ((1 + u) * ((1 + u) * ((1 + u) * ((1 + u) + (1 + u))
      + 0) + 2 * (1 + u) ^ 2)) * 10 ^ 300 by ring)) (big _ (by unfold u; norm_num)))

/-- `v` raised twice by the factor `RAISE` (with 0 added in between) is finite for `0 ≤ v ≤ 10^301`. -/
private lemma twice_up_fin (M : ArithModel) {v : Float64Val} (vf : v.IsFin) (v0 : 0 ≤ v.val) (v1 : v.val ≤ 10 ^ 301) :
    (M.mul_rn (M.add_rn float64Zero (M.mul_rn v (UP M))) (UP M)).IsFin := by
  obtain ⟨Uf, Uv⟩ := UP_val M
  have hu := u_nonneg
  have U0 : (0 : ℝ) ≤ 1 + 9008 * u := by positivity
  have U2 : 1 + 9008 * u ≤ 2 := by unfold u; norm_num
  have om : (10 : ℝ) ^ 302 ≤ omegaMax := ten_pow_le_omegaMax (by norm_num)
  have fin : ∀ y : ℝ, 0 ≤ y → y ≤ 10 ^ 302 → (roundRNVal M.rn M.rn_mem y).IsFin := fun y y0 y1 =>
    (roundRNVal_isFin_iff M).2 (abs_rn_le_omegaMax M (by rw [abs_of_nonneg y0]; exact y1.trans om))
  have big : ∀ c : ℝ, c ≤ 10 → c * 10 ^ 301 ≤ 10 ^ 302 := fun c hc =>
    (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (pow_succ' (10 : ℝ) 301).symm
  have x0 : 0 ≤ v.val * (1 + 9008 * u) := mul_nonneg v0 U0
  have x1 : v.val * (1 + 9008 * u) ≤ 2 * 10 ^ 301 := by
    have := mul_le_mul v1 U2 U0 (by positivity : (0 : ℝ) ≤ 10 ^ 301)
    linarith
  have af : (M.mul_rn v (UP M)).IsFin := by
    rw [mul_rn_finite M vf Uf, Uv]
    exact fin _ x0 (x1.trans (big 2 (by norm_num)))
  have av : (M.mul_rn v (UP M)).val = M.rn (v.val * (1 + 9008 * u)) := by rw [mul_rn_val M af, Uv]
  have a0 : 0 ≤ (M.mul_rn v (UP M)).val := av ▸ NSOrbit.KitFloat.rn_nonneg M x0
  have a1 : (M.mul_rn v (UP M)).val ≤ 4 * 10 ^ 301 := by
    rw [av]
    by_cases n : (2 : ℝ) ^ (-1022 : ℤ) ≤ v.val * (1 + 9008 * u)
    · refine (rn_le_of_normal M n).trans ?_
      have h := mul_le_mul (show 1 + u ≤ 2 by unfold u; norm_num) x1 x0 (by norm_num : (0 : ℝ) ≤ 2)
      linarith
    · have h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ one_le_two (by norm_num)
      have h2 := rn_le_of_le M isFloat64Unbounded_one ((not_le.1 n).le.trans h1)
      exact h2.trans (le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (n := 301))
        (le_mul_of_one_le_left (by positivity) (by norm_num)))
  have bf : (M.add_rn float64Zero (M.mul_rn v (UP M))).IsFin := by
    rw [add_rn_finite M isFin_float64Zero af, val_float64Zero, zero_add, av]
    exact fin _ (NSOrbit.KitFloat.rn_nonneg M x0) (by rw [← av]; exact a1.trans (big 4 (by norm_num)))
  have bv : (M.add_rn float64Zero (M.mul_rn v (UP M))).val = (M.mul_rn v (UP M)).val := by
    rw [add_rn_val M bf, val_float64Zero, zero_add, av, rn_rn]
  rw [mul_rn_finite M bf Uf, bv, Uv]
  refine fin _ (mul_nonneg a0 U0) ?_
  have h := mul_le_mul a1 U2 U0 (by positivity : (0 : ℝ) ≤ 4 * 10 ^ 301)
  have h8 := big 8 (by norm_num)
  generalize (10 : ℝ) ^ 302 = B at h8 ⊢
  generalize (10 : ℝ) ^ 301 = A at h h8
  linarith

/-- `v` raised twice by the factor `RAISE` is at least the exact number below `v`. -/
private lemma twice_up (M : ArithModel) {v : Float64Val} {k : ℕ} {base : ℝ} (hk : k ≤ 5000) (b0 : 0 ≤ base)
    (vf : v.IsFin) (low : (1 - u) ^ k * base ≤ v.val) (normal : v.val = 0 ∨ 2 ^ (-1022 : ℤ) ≤ v.val)
    (fin : (M.mul_rn (M.add_rn float64Zero (M.mul_rn v (UP M))) (UP M)).IsFin) :
    base ≤ (M.mul_rn (M.add_rn float64Zero (M.mul_rn v (UP M))) (UP M)).val := by
  have hu := u_nonneg
  obtain ⟨Uf, Uv⟩ := UP_val M
  have f1 := (mul_rn_isFin_args M fin).1
  have f2 := (add_rn_isFin_args M f1).2
  have pv : (M.mul_rn v (UP M)).val = M.rn (v.val * (1 + 9008 * u)) := by rw [mul_rn_val M f2, Uv]
  have s : (M.add_rn float64Zero (M.mul_rn v (UP M))).val = M.rn (v.val * (1 + 9008 * u)) := by
    rw [add_rn_val M f1, val_float64Zero, zero_add, pv, rn_rn]
  have r : (M.mul_rn (M.add_rn float64Zero (M.mul_rn v (UP M))) (UP M)).val =
      M.rn (M.rn (v.val * (1 + 9008 * u)) * (1 + 9008 * u)) := by rw [mul_rn_val M fin, s, Uv]
  rw [r]
  have pk : 0 < (1 - u) ^ k := pow_pos one_sub_u_pos k
  rcases normal with z | big
  · have b00 : base = 0 := le_antisymm (nonpos_of_mul_nonpos_right (z ▸ low) pk) b0
    rw [b00, z, zero_mul, rn_zero, zero_mul, rn_zero]
  have v0 : 0 ≤ v.val := le_trans (by positivity) big
  have U1 : (1 : ℝ) ≤ 1 + 9008 * u := by linarith
  have n1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ v.val * (1 + 9008 * u) := big.trans (le_mul_of_one_le_right v0 U1)
  set p := M.rn (v.val * (1 + 9008 * u)) with hp
  have p1 : (1 - u) * (v.val * (1 + 9008 * u)) ≤ p := rn_ge_of_normal M n1
  have p2 : v.val ≤ p := le_rn_of_le M (isFloat64Unbounded_val vf) (le_mul_of_one_le_right v0 U1)
  have p0 : 0 ≤ p := v0.trans p2
  have n2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ p * (1 + 9008 * u) := (big.trans p2).trans (le_mul_of_one_le_right p0 U1)
  refine le_trans ?_ (rn_ge_of_normal M n2)
  have bern : 1 - (k : ℝ) * u ≤ (1 - u) ^ k := by
    have h := one_add_mul_le_pow (a := -u) (by linarith [u_lt_one]) k
    rw [← sub_eq_add_neg] at h
    linarith
  have k5 : (k : ℝ) ≤ 5000 := by exact_mod_cast hk
  have lo : 1 - 5000 * u ≤ (1 - u) ^ k :=
    le_trans (by have := mul_le_mul_of_nonneg_right k5 hu; linarith) bern
  have c : 1 ≤ (1 - 5000 * u) * ((1 - u) * ((1 - u) * (1 + 9008 * u)) * (1 + 9008 * u)) := by unfold u; norm_num
  have h1 := (mul_le_mul_of_nonneg_right lo b0).trans low
  have U0 : (0 : ℝ) ≤ 1 + 9008 * u := zero_le_one.trans U1
  have w : 0 ≤ (1 - u) * ((1 - u) * (1 + 9008 * u)) * (1 + 9008 * u) :=
    mul_nonneg (mul_nonneg one_sub_u_nonneg (mul_nonneg one_sub_u_nonneg U0)) U0
  have h2 := mul_le_mul_of_nonneg_left h1 w
  have h3 := mul_le_mul_of_nonneg_right c b0
  have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p1 one_sub_u_nonneg) U0
  nlinarith

open NSOrbit.LapRnd219Aux1 NSOrbit.LapRnd219Aux2 NSOrbit.LapRnd219Main in
/-- The three sums are at least the exact numbers, up to a few roundings. -/
private lemma sums_low (M : ArithModel) (L : ArithLibsV5) (hL : OutsideFactsV5 M L) (x : CellBounds)
    (f : FreeNumbers) (n : Option ℤ) (input : ChargeInput M x f) (long_in_range : Rnd3aB.longHInRange M L n x)
    (r1 : (sum1 x f n).InRange M L) (r2 : (sum2 x f n).InRange M L) (r3 : (sum3 x f n).InRange M L) :
    let H := Rnd3aB.longHExact n x
    let k9 : ℝ := 3 / Real.sqrt 8
    (∃ k ≤ 100, (1 - u) ^ k * (x.eS.val + 2 * f.upsilon.val * x.eW.val ^ 2 + H.1 + H.2.2.1) ≤
      (sum1 x f n).num M L) ∧
    (∃ k ≤ 100, (1 - u) ^ k * ((k9 * x.eG.val + H.2.1) * f.L.val) ≤ (sum2 x f n).num M L) ∧
    (∃ k ≤ 100, (1 - u) ^ k * ((k9 * x.eG.val + H.2.1) / f.ell.val + 2 * f.upsilon.val * x.eO.val ^ 2
      + H.2.2.2.1) ≤ (sum3 x f n).num M L) := by
  intro H k9
  obtain ⟨hx, hperp, hf, hfnn⟩ := input
  obtain ⟨hH0, hH1, hH2, hH3, _⟩ := NSOrbit.rnd_217.1 M L n x hL hx long_in_range
  obtain ⟨hn0, hn1, hn2, hn3, _⟩ := longHExact_nonneg M n x hx
  obtain ⟨hb1, hb2, hb3, hell, hLL⟩ := hf.positive
  have hb1' : 0 < f.beta1.val := val_of_flt_zero (hfnn f.beta1 (by simp)).1 hb1
  have hb2' : 0 < f.beta2.val := val_of_flt_zero (hfnn f.beta2 (by simp)).1 hb2
  have hb3' : 0 < f.beta3.val := val_of_flt_zero (hfnn f.beta3 (by simp)).1 hb3
  have hell' : 0 < f.ell.val := val_of_flt_zero (hfnn f.ell (by simp)).1 hell
  have hL' : 0 < f.L.val := val_of_flt_zero (hfnn f.L (by simp)).1 hLL
  have hup := (hfnn f.upsilon (by simp)).2
  have htail := tail_nonneg M L hL x f hperp hfnn hb1' hb2' hb3'
  have heS := val_nonneg_of_admissible (hx.1 x.eS (by simp))
  have heG := val_nonneg_of_admissible (hx.1 x.eG (by simp))
  have heW := val_nonneg_of_admissible (hx.1 x.eW (by simp))
  have heO := val_nonneg_of_admissible (hx.1 x.eO (by simp))
  have hdW := sqInDomain_of_admissible (hx.1 x.eW (by simp))
  have hdO := sqInDomain_of_admissible (hx.1 x.eO (by simp))
  have hk := kappa9_props M L hL
  have hk9 : (0 : ℝ) ≤ 3 / Real.sqrt 8 := div_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hkl : HasLower 0 (3 / Real.sqrt 8) (kappa9.num M L) := by
    unfold HasLower; rw [pow_zero, one_mul]; exact hk.2
  have hl0 : HasLower 0 H.1 ((longHarmonicTerms n x).h0.num M L) := by
    unfold HasLower; rw [pow_zero, one_mul]; exact hH0
  have hl1 : HasLower 0 H.2.1 ((longHarmonicTerms n x).h1.num M L) := by
    unfold HasLower; rw [pow_zero, one_mul]; exact hH1
  have hl2 : HasLower 0 H.2.2.1 ((longHarmonicTerms n x).h2.num M L) := by
    unfold HasLower; rw [pow_zero, one_mul]; exact hH2
  have hl3 : HasLower 0 H.2.2.2.1 ((longHarmonicTerms n x).h3.num M L) := by
    unfold HasLower; rw [pow_zero, one_mul]; exact hH3
  have hzero : ∀ t : FloatExpr, 0 ≤ t.num M L → HasLower 0 0 (t.num M L) := by
    intro t ht; unfold HasLower; rw [mul_zero]; exact ht
  have nA : 0 ≤ 2 * f.upsilon.val * x.eW.val ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) hup) (sq_nonneg _)
  have nB : 0 ≤ 2 * f.upsilon.val * x.eO.val ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) hup) (sq_nonneg _)
  have nk : 0 ≤ 3 / Real.sqrt 8 * x.eG.val + H.2.1 := add_nonneg (mul_nonneg hk9 heG.2) hn1
  refine ⟨?_, ?_, ?_⟩
  · have hX : (FloatExpr.held x.eS + 2 * FloatExpr.held f.upsilon * FloatExpr.sq (FloatExpr.held x.eW)
        + (tailPerp x f).1 + (longHarmonicTerms n x).h0 + (longHarmonicTerms n x).h2).InRange M L := r1
    have hX4 := hX.1
    have hX3 := hX4.1
    have hX2 := hX3.1
    have hT := htail.1 hX3.2.1
    have c1 := fe_two_sq M L hL hup heW.1 hdW hX2.2.1
    have c2 := fe_add M L heS.2 nA (fe_held M L x.eS) c1 hX2
    have c3 := fe_add M L (add_nonneg heS.2 nA) le_rfl c2 (hzero _ hT) hX3
    have c4 := fe_add M L (add_nonneg (add_nonneg heS.2 nA) le_rfl) hn0 c3 hl0 hX4
    have c5 := fe_add M L (add_nonneg (add_nonneg (add_nonneg heS.2 nA) le_rfl) hn0) hn2 c4 hl2 hX
    simp only [add_zero] at c5
    exact ⟨_, by norm_num, c5⟩
  · have hX : ((kappa9 * FloatExpr.held x.eG + (longHarmonicTerms n x).h1) * FloatExpr.held f.L
        + (tailPerp x f).2.1).InRange M L := r2
    have hX2 := hX.1
    have hX1 := hX2.1
    have hT := htail.2.1 hX.2.1
    have c1 := fe_mul M L hk9 heG.2 hkl (fe_held M L x.eG) hX1.1
    have c2 := fe_add M L (mul_nonneg hk9 heG.2) hn1 c1 hl1 hX1
    have c3 := fe_mul M L nk hL'.le c2 (fe_held M L f.L) hX2
    have c4 := fe_add M L (mul_nonneg nk hL'.le) le_rfl c3 (hzero _ hT) hX
    simp only [add_zero] at c4
    exact ⟨_, by norm_num, c4⟩
  · have hX : ((kappa9 * FloatExpr.held x.eG + (longHarmonicTerms n x).h1) / FloatExpr.held f.ell
        + 2 * FloatExpr.held f.upsilon * FloatExpr.sq (FloatExpr.held x.eO)
        + (tailPerp x f).2.2 + (longHarmonicTerms n x).h3).InRange M L := r3
    have hX4 := hX.1
    have hX3 := hX4.1
    have hX2 := hX3.1
    have hX1 := hX2.1
    have hT := htail.2.2 hX4.2.1
    have c1 := fe_mul M L hk9 heG.2 hkl (fe_held M L x.eG) hX1.1
    have c2 := fe_add M L (mul_nonneg hk9 heG.2) hn1 c1 hl1 hX1
    have c3 := fe_div M L nk hell' c2 hX2
    have c4 := fe_two_sq M L hL hup heO.1 hdO hX3.2.1
    have c5 := fe_add M L (div_nonneg nk hell'.le) nB c3 c4 hX3
    have c6 := fe_add M L (add_nonneg (div_nonneg nk hell'.le) nB) le_rfl c5 (hzero _ hT) hX4
    have c7 := fe_add M L (add_nonneg (add_nonneg (div_nonneg nk hell'.le) nB) le_rfl) hn3 c6 hl3 hX
    simp only [add_zero] at c7
    exact ⟨_, by norm_num, c7⟩

theorem RemainderCharges.deactivated_charges.contract (M : ArithModel) (L : ArithLibsV5) (hL : OutsideFactsV5 M L)
    (x : CellBounds) (f : FreeNumbers) (n : Option ℤ) (input : ChargeInput M x f)
    -- the rerun, `checks/underflow.py:104-171` (it sees the three scalar sums, not the two NumPy products)
    (long_in_range : Rnd3aB.longHInRange M L n x)
    (in_range : (sum1 x f n).InRange M L ∧ (sum2 x f n).InRange M L ∧ (sum3 x f n).InRange M L) :
    let d := (RemainderCharges.deactivated_charges M L x f n).1
    (d.1.IsFin ∧ d.2.1.IsFin ∧ d.2.2.IsFin) ∧ (0 ≤ d.1.val ∧ 0 ≤ d.2.1.val ∧ 0 ≤ d.2.2.val) ∧
    (RemainderCharges.deactivated_charges M L x f n).2 = f.gammaD ∧
    ∀ j, Covers n x j →
      let H := Rnd3aB.longHExact (some j) x
      let k9 : ℝ := 3 / Real.sqrt 8
      x.eS.val + 2 * f.upsilon.val * x.eW.val ^ 2 + H.1 + H.2.2.1 ≤ d.1.val ∧
      (k9 * x.eG.val + H.2.1) * f.L.val ≤ d.2.1.val ∧
      (k9 * x.eG.val + H.2.1) / f.ell.val + 2 * f.upsilon.val * x.eO.val ^ 2 + H.2.2.2.1 ≤ d.2.2.val := by
  intro d
  obtain ⟨r1, r2, r3⟩ := in_range
  obtain ⟨⟨k1, h1, c1⟩, ⟨k2, h2, c2⟩, ⟨k3, h3, c3⟩⟩ := sums_low M L hL x f n input long_in_range r1 r2 r3
  obtain ⟨sm1, sm2, sm3⟩ := sums_small M L hL x f n input long_in_range r1 r2 r3
  obtain ⟨n0, n1, n2, n3, -⟩ := NSOrbit.LapRnd219Main.longHExact_nonneg M n x input.tested
  obtain ⟨up, -, fL, fell⟩ := free_nonneg input.weights_nonneg
  have eS := (NSOrbit.LapRnd219Aux1.val_nonneg_of_admissible (input.tested.1 x.eS (by simp))).2
  have eG := (NSOrbit.LapRnd219Aux1.val_nonneg_of_admissible (input.tested.1 x.eG (by simp))).2
  have k0 : (0 : ℝ) ≤ 3 / Real.sqrt 8 := div_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have a : 0 ≤ 2 * f.upsilon.val * x.eW.val ^ 2 := mul_nonneg (mul_nonneg two_pos.le up) (sq_nonneg _)
  have b : 0 ≤ 2 * f.upsilon.val * x.eO.val ^ 2 := mul_nonneg (mul_nonneg two_pos.le up) (sq_nonneg _)
  have kg : 0 ≤ 3 / Real.sqrt 8 * x.eG.val + (Rnd3aB.longHExact n x).2.1 := add_nonneg (mul_nonneg k0 eG) n1
  have z : (0 : FloatExpr).eval M L = float64Zero := toFloat_zero M
  have value : ∀ s : FloatExpr, ((0 + s * NSOrbit.Rnd3a.UP) * NSOrbit.Rnd3a.UP).eval M L =
      M.mul_rn (M.add_rn float64Zero (M.mul_rn (s.eval M L) (UP M))) (UP M) := by
    intro s
    change M.mul_rn (M.add_rn ((0 : FloatExpr).eval M L) (M.mul_rn (s.eval M L) (NSOrbit.Rnd3a.UP.eval M L)))
      (NSOrbit.Rnd3a.UP.eval M L) = _
    rw [z, old_UP]
  have entry : ∀ (s : FloatExpr) (k : ℕ) (base : ℝ), k ≤ 100 → 0 ≤ base → s.InRange M L →
      (1 - u) ^ k * base ≤ s.num M L → Small (10 ^ 301) (s.eval M L) →
      (((0 + s * NSOrbit.Rnd3a.UP) * NSOrbit.Rnd3a.UP).eval M L).IsFin ∧
      base ≤ (((0 + s * NSOrbit.Rnd3a.UP) * NSOrbit.Rnd3a.UP).eval M L).val := by
    intro s k base hk b0 rs low sm
    obtain ⟨sf, s0, normal, top⟩ := sm
    have fin := twice_up_fin M sf s0 top
    rw [value]
    exact ⟨fin, twice_up M (by omega) b0 sf low normal fin⟩
  have e1 : d.1 = ((0 + sum1 x f n * NSOrbit.Rnd3a.UP) * NSOrbit.Rnd3a.UP).eval M L := rfl
  have e2 : d.2.1 = ((0 + sum2 x f n * NSOrbit.Rnd3a.UP) * NSOrbit.Rnd3a.UP).eval M L := rfl
  have e3 : d.2.2 = ((0 + sum3 x f n * NSOrbit.Rnd3a.UP) * NSOrbit.Rnd3a.UP).eval M L := rfl
  obtain ⟨f1, b1⟩ := entry _ k1 _ h1 (add_nonneg (add_nonneg (add_nonneg eS a) n0) n2) r1 c1 sm1
  obtain ⟨f2, b2⟩ := entry _ k2 _ h2 (mul_nonneg kg fL) r2 c2 sm2
  obtain ⟨f3, b3⟩ := entry _ k3 _ h3 (add_nonneg (add_nonneg (div_nonneg kg fell) b) n3) r3 c3 sm3
  rw [← e1] at b1 f1
  rw [← e2] at b2 f2
  rw [← e3] at b3 f3
  refine ⟨⟨f1, f2, f3⟩, ⟨le_trans (add_nonneg (add_nonneg (add_nonneg eS a) n0) n2) b1,
    le_trans (mul_nonneg kg fL) b2, le_trans (add_nonneg (add_nonneg (div_nonneg kg fell) b) n3) b3⟩, rfl, ?_⟩
  intro j cov H k9
  obtain ⟨m0, m1, m2, m3⟩ := H_le M x input.tested n j cov
  have kk : k9 * x.eG.val + H.2.1 ≤ 3 / Real.sqrt 8 * x.eG.val + (Rnd3aB.longHExact n x).2.1 := by
    exact add_le_add le_rfl m1
  refine ⟨le_trans ?_ b1, le_trans (mul_le_mul_of_nonneg_right kk fL) b2, le_trans ?_ b3⟩
  · exact add_le_add (add_le_add le_rfl m0) m2
  · exact add_le_add (add_le_add (div_le_div_of_nonneg_right kk fell) le_rfl) m3

/-! ### The hypotheses of the contracts can all hold

`Z M L X`: the expression `X` evaluates to `0` and passes the rerun. With bounds that are all `0`, no long part and
all weights `1`, every expression of this file is of this kind. -/

def Z (M : ArithModel) (L : ArithLibsV5) (X : FloatExpr) : Prop := X.InRange M L ∧ X.eval M L = float64Zero

lemma noted_zero (M : ArithModel) {P : Prop} (h : ¬ P) : Noted M float64Zero P := by
  refine ⟨isFin_float64Zero, ?_, fun _ => h, fun c => absurd val_float64Zero c⟩
  have om : (10 : ℝ) ^ 300 ≤ omegaMax := ten_pow_le_omegaMax (by norm_num)
  have f : (toFloat M ((10 : ℝ) ^ 300)).IsFin :=
    (roundRNVal_isFin_iff M).2 (abs_rn_le_omegaMax M (by rw [abs_of_nonneg (by positivity)]; exact om))
  have l : (16 : ℝ) ≤ (toFloat M ((10 : ℝ) ^ 300)).val := by
    change 16 ≤ (roundRNVal M.rn M.rn_mem _).val
    rw [roundRNVal_val M f]
    exact le_rn_of_le M ⟨1, 4, by norm_num, by norm_num, by norm_num⟩
      (le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (show 2 ≤ 300 by norm_num)))
  obtain ⟨y, hy, e⟩ := exists_finite_of_isFin f
  rw [e] at l ⊢
  change |(0 : ℝ)| < y
  change 16 ≤ y at l
  rw [abs_zero]
  linarith

lemma Z_held (M : ArithModel) (L : ArithLibsV5) (v : Float64Val) (h : v = float64Zero) : Z M L (.held v) := by
  subst h
  exact ⟨isFin_float64Zero, rfl⟩

lemma Z_zero (M : ArithModel) (L : ArithLibsV5) : Z M L 0 := by
  refine ⟨?_, toFloat_zero M⟩
  change (toFloat M ((0 : ℕ) : ℝ)).IsFin
  rw [toFloat_zero]
  trivial

lemma Z_add {M : ArithModel} {L : ArithLibsV5} {a b : FloatExpr} (ha : Z M L a) (hb : Z M L b) : Z M L (a + b) := by
  have e : (a + b).eval M L = float64Zero := by
    change M.add_rn (a.eval M L) (b.eval M L) = _
    rw [ha.2, hb.2]
    exact add_rn_zero_zero M
  have f : ((a + b).eval M L).IsFin := by rw [e]; trivial
  exact ⟨⟨ha.1, hb.1, f⟩, e⟩

lemma Z_sub {M : ArithModel} {L : ArithLibsV5} {a b : FloatExpr} (ha : Z M L a) (hb : Z M L b) : Z M L (a - b) := by
  have e : (a - b).eval M L = float64Zero := by
    change M.sub_rn (a.eval M L) (b.eval M L) = _
    rw [ha.2, hb.2, sub_rn_finite M isFin_float64Zero isFin_float64Zero, val_float64Zero, sub_zero]
    exact roundRNVal_eq_self M isFloat64_zero
  have f : ((a - b).eval M L).IsFin := by rw [e]; trivial
  exact ⟨⟨ha.1, hb.1, f⟩, e⟩

lemma Z_mul_left {M : ArithModel} {L : ArithLibsV5} {a b : FloatExpr} (ha : Z M L a) (hb : b.InRange M L)
    (bf : (b.eval M L).IsFin) : Z M L (a * b) := by
  have e : (a * b).eval M L = float64Zero := by
    change M.mul_rn (a.eval M L) (b.eval M L) = _
    rw [ha.2]
    exact mul_rn_zero_left M bf
  refine ⟨⟨ha.1, hb, ?_⟩, e⟩
  change Noted M ((a * b).eval M L) _
  rw [e]
  refine noted_zero M (fun h => h.1 ?_)
  rw [ha.2, val_float64Zero]

lemma Z_mul_right {M : ArithModel} {L : ArithLibsV5} {a b : FloatExpr} (hb : Z M L b) (ha : a.InRange M L)
    (af : (a.eval M L).IsFin) : Z M L (a * b) := by
  have e : (a * b).eval M L = float64Zero := by
    change M.mul_rn (a.eval M L) (b.eval M L) = _
    rw [hb.2]
    exact mul_rn_zero_right M af
  refine ⟨⟨ha, hb.1, ?_⟩, e⟩
  change Noted M ((a * b).eval M L) _
  rw [e]
  refine noted_zero M (fun h => h.2 ?_)
  rw [hb.2, val_float64Zero]

lemma Z_div {M : ArithModel} {L : ArithLibsV5} {a b : FloatExpr} (ha : Z M L a) (hb : b.InRange M L)
    (bf : (b.eval M L).IsFin) (b0 : (b.eval M L).val ≠ 0) : Z M L (a / b) := by
  have e : (a / b).eval M L = float64Zero := by
    change M.div_rn (a.eval M L) (b.eval M L) = _
    rw [ha.2]
    exact zero_div M bf b0
  refine ⟨⟨ha.1, hb, ?_⟩, e⟩
  change Noted M ((a / b).eval M L) _
  rw [e]
  refine noted_zero M (fun h => h ?_)
  rw [ha.2, val_float64Zero]

lemma Z_sq (M : ArithModel) (L : ArithLibsV5) (hL : OutsideFactsV5 M L) :
    Z M L (FloatExpr.sq (FloatExpr.held float64Zero)) := by
  have e := sq_zero M L hL
  refine ⟨⟨isFin_float64Zero, ?_⟩, e⟩
  change Noted M ((FloatExpr.sq (FloatExpr.held float64Zero)).eval M L) _
  rw [e]
  exact noted_zero M (fun h => h val_float64Zero)

lemma Z_ifNonzero {M : ArithModel} {L : ArithLibsV5} {c a b : FloatExpr} (hc : Z M L c) (hb : Z M L b) :
    Z M L (.ifNonzero c a b) := by
  have t : ¬ truthy (c.eval M L) := by rw [hc.2]; exact fun h => h rfl
  refine ⟨⟨hc.1, ?_⟩, ?_⟩
  · rw [if_neg t]; exact hb.1
  · rw [FloatExpr.eval, if_neg t]; exact hb.2

lemma Z_upward {M : ArithModel} {L : ArithLibsV5} {a : FloatExpr} (ha : Z M L a) : Z M L (NSOrbit.Rnd3a.upward a) :=
  Z_add (Z_mul_left ha (UP_inRange M L).1 (UP_inRange M L).2) (Z_ifNonzero ha (Z_zero M L))

private def zx : CellBounds :=
  ⟨float64Zero, float64Zero, float64Zero, float64Zero, float64Zero, float64Zero, float64Zero, float64Zero,
   float64Zero, float64Zero, float64Zero, float64Zero, []⟩

private def zf : FreeNumbers :=
  ⟨float64Zero, float64Zero, float64Zero, float64Zero, float64Zero, float64Zero, float64One, float64One, float64One,
   float64One, float64One⟩

private lemma zx_tested (M : ArithModel) : zx.Tested M := by
  refine ⟨fun v hv => Or.inl ?_, fun y hy => absurd hy List.not_mem_nil⟩
  simpa [zx] using hv

private lemma z_input (M : ArithModel) : ChargeInput M zx zf := by
  refine ⟨zx_tested M, ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
  · constructor <;> simp [zf, zx, flt, truthy, float64One, float64Zero]
  · intro v hv
    simp only [zf, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact ⟨isFin_float64Zero, val_float64Zero.ge⟩
      | exact ⟨isFin_float64One, show (0 : ℝ) ≤ 1 from zero_le_one⟩

/-- `below`: the hypotheses hold for `a = b = 0`. -/
example (M : ArithModel) : below M float64Zero float64Zero = .negInf ∨
    ((below M float64Zero float64Zero).IsFin ∧ (below M float64Zero float64Zero).val ≤ float64Zero.val - 0) :=
  below.contract M isFin_float64Zero isFin_float64Zero val_float64Zero.ge (Or.inl val_float64Zero) (k := 0) (b₀ := 0)
    (Nat.zero_le _) le_rfl (by rw [mul_zero, val_float64Zero])

/-- `tail_perp`, `long_harmonic_terms`, `band_charges`, `deactivated_charges`: there are a model, a library, bounds
and weights that satisfy all the hypotheses. -/
example : ∃ (M : ArithModel) (L : ArithLibsV5) (x : CellBounds) (f : FreeNumbers), OutsideFactsV5 M L ∧
    ChargeInput M x f ∧ f.upsilonPerp = float64Zero ∧ (∀ b ∈ [f.beta1, f.beta2, f.beta3], flt float64Zero b) ∧
    (∀ n, Rnd3aB.longHInRange M L n x) ∧
    (∀ (low : Prop) (n : ℤ), (bandCharges x f low n).1.InRange M L ∧ (bandCharges x f low n).2.1.InRange M L ∧
      (bandCharges x f low n).2.2.InRange M L) ∧
    (∀ n, (sum1 x f n).InRange M L ∧ (sum2 x f n).InRange M L ∧ (sum3 x f n).InRange M L) := by
  obtain ⟨M, L, hL⟩ := NSOrbit.outside_v5_witness
  have z0 := Z_zero M L
  have zh := Z_held M L float64Zero rfl
  have one : (FloatExpr.held float64One).InRange M L ∧ ((FloatExpr.held float64One).eval M L).IsFin ∧
      ((FloatExpr.held float64One).eval M L).val ≠ 0 :=
    ⟨isFin_float64One, isFin_float64One, show (1 : ℝ) ≠ 0 from one_ne_zero⟩
  have two : (2 : FloatExpr).InRange M L ∧ ((2 : FloatExpr).eval M L).IsFin := by
    have h : (toFloat M ((2 : ℕ) : ℝ)).IsFin := lit_fin M _ (by norm_num)
    exact ⟨h, h⟩
  have two0 : Z M L (2 * FloatExpr.held float64Zero) := Z_mul_right zh two.1 two.2
  have sq0 := Z_sq M L hL
  have w0 : Z M L (2 * FloatExpr.held float64Zero * FloatExpr.sq (FloatExpr.held float64Zero)) :=
    Z_mul_left two0 sq0.1 (by rw [sq0.2]; exact isFin_float64Zero)
  have k := kappa9_inRange M L hL
  have kg : Z M L (kappa9 * FloatExpr.held float64Zero) := Z_mul_right zh k.1 k.2.1
  have t1 : Z M L (tailPerp zx zf).1 := Z_upward (Z_add (Z_div zh one.1 one.2.1 one.2.2) w0)
  have t2 : Z M L (tailPerp zx zf).2.1 := Z_upward (Z_div kg one.1 one.2.1 one.2.2)
  have t3 : Z M L (tailPerp zx zf).2.2 := Z_upward (Z_add (Z_div kg one.1 one.2.1 one.2.2) w0)
  have H : ∀ n, longHarmonicTerms n zx = ⟨0, 0, 0, 0, 0⟩ := fun _ => rfl
  have s1 : Z M L (.held zx.eS + 2 * .held zf.upsilon * .sq (.held zx.eW) + (tailPerp zx zf).1) :=
    Z_add (Z_add zh w0) t1
  have kgH : Z M L (kappa9 * .held zx.eG + 0) := Z_add kg z0
  refine ⟨M, L, zx, zf, hL, z_input M, rfl, ?_, ?_, ?_, ?_⟩
  · intro b hb
    have : b = float64One := by simpa [zf] using hb
    subst this
    exact show (0 : ℝ) < 1 from one_pos
  · intro n
    unfold Rnd3aB.longHInRange
    rw [H]
    exact ⟨z0.1, z0.1, z0.1, z0.1, z0.1⟩
  · intro low n
    refine ⟨?_, ?_, ?_⟩
    · unfold bandCharges
      rw [H]
      exact (Z_upward (Z_add (Z_add s1 z0) z0)).1
    · unfold bandCharges
      rw [H]
      refine (Z_upward (Z_add (Z_add (Z_mul_left kgH one.1 one.2.1) (Z_held M L _ ?_)) t2)).1
      split_ifs <;> rfl
    · unfold bandCharges
      rw [H]
      exact (Z_upward (Z_add (Z_add (Z_add (Z_div kgH one.1 one.2.1 one.2.2) w0) t3) z0)).1
  · intro n
    have a : Z M L (sum1 zx zf n) := by
      unfold sum1; rw [H]; exact Z_add (Z_add s1 z0) z0
    have b : Z M L (sum2 zx zf n) := by
      unfold sum2; rw [H]; exact Z_add (Z_mul_left kgH one.1 one.2.1) t2
    have c : Z M L (sum3 zx zf n) := by
      unfold sum3; rw [H]; exact Z_add (Z_add (Z_add (Z_div kgH one.1 one.2.1 one.2.2) w0) t3) z0
    exact ⟨a.1, b.1, c.1⟩

/-! ### `RemainderCharges._row_numbers` (one step) and `RemainderCharges.mode_charges` -/

/-- The arguments of `mode_charges`: the mode `(n, l)` of a block with `m` harmonics, `l_b`, the degrees, the box, the
five weights, the field constants (`lambda_prime` apart), `ell`, the six shares, `tau`; then what the object holds:
the blocks `run` of the run of `l`, `eps_a`, the two options, the bounds `x` of the cell and its free numbers `f`. -/
structure ModeInput where
  n : ℤ
  l : ℤ
  m : ℕ
  l_b : ℕ
  Q : ℕ
  box : CellBox
  e : Float64Val
  e_omega : Float64Val
  a_omega : Float64Val
  a_s : Float64Val
  a_v : Float64Val
  C : FieldConstants
  lambda_prime : Float64Val
  ell : Float64Val
  shares : Fin 6 → Float64Val
  tau : Float64Val
  run : List ℤ
  eps_a : Float64Val
  upsilon_cap : Float64Val
  frequency_share : Float64Val
  x : CellBounds
  f : FreeNumbers

/-- The seven numbers of the second dictionary, lines 362-363. -/
structure ModeX where
  a_om : Float64Val
  a_s : Float64Val
  a_v : Float64Val
  x_om : Float64Val
  x_s : Float64Val
  x_v : Float64Val
  ups : Float64Val

namespace ModeInput

variable (M : ArithModel) (L : ArithLibsV5) (cs : Bool) (p : ModeInput)

/-- `abs(l) <= l_b`. -/
def low : Prop := p.l.natAbs ≤ p.l_b

/-- `max(abs(2 * x - n) for x in block_run(l))`, line 316. -/
def nu : ℕ := modeNu p.run p.n

/-- `upsilon_freq` after lines 303 and 322-326. -/
noncomputable def upsF : Float64Val :=
  (upsilonFreq p.eps_a p.upsilon_cap p.frequency_share p.tau p.box p.nu (p.n.natAbs * p.m)).eval M L

/-- The trees of lines 317-353 (supporting definition), with the weights as given. -/
noncomputable def mc : Rnd3a.ModeCharges :=
  haveI := Classical.propDecidable p.low
  modeCharges cs p.eps_a p.box p.x p.f p.low p.n p.nu (p.upsF M L)
    ⟨p.e.val, p.e_omega.val, p.a_omega.val, p.a_s.val, p.a_v.val⟩

/-- The arguments of the call of `tail_budgets`, lines 336-341. -/
noncomputable def tail : TailInput where
  box := p.box
  k := p.n * p.m
  Q := p.Q
  e := cells.leaf_setup.shade_down M p.e.val
  e_omega := cells.leaf_setup.shade_down M p.e_omega.val
  a_omega := (p.mc M L cs).tailOmega.eval M L
  a_s := (p.mc M L cs).tailS.eval M L
  a_v := (p.mc M L cs).tailV.eval M L
  C := p.C
  lambda_prime := p.lambda_prime
  ell := some p.ell
  shares := p.shares
  extra := ((p.mc M L cs).extraS.eval M L, (p.mc M L cs).extraV.eval M L)

noncomputable def out_x : ModeX where
  a_om := (p.mc M L cs).aOmega.eval M L
  a_s := (p.mc M L cs).aS.eval M L
  a_v := (p.mc M L cs).aV.eval M L
  x_om := (p.mc M L cs).xOm.eval M L
  x_s := (p.mc M L cs).xS.eval M L
  x_v := (p.mc M L cs).xV.eval M L
  ups := (p.mc M L cs).ups.eval M L

/-- `gamma_T` of line 318. -/
noncomputable def gammaT : Float64Val :=
  haveI := Classical.propDecidable p.low
  if p.low then p.f.gammaT else float64Zero

/-- Lines 360-361. -/
noncomputable def adjust (b : TailTable) : TailTable :=
  haveI := Classical.propDecidable (truthy p.gammaT)
  if truthy p.gammaT then
    { b with gamma_s := M.div_rn (M.div_rn (M.add_rn b.gamma_s p.gammaT) (lit M 2)) (UP M) }
  else b

end ModeInput

open ModeInput in
/-- `RemainderCharges.mode_charges`, lines 311-363, with `_row_numbers`, for a cell without classes (data check,
`count/models_check.py:128, 306`: the loop of lines 354-359 does nothing). `none` is `(None, {})`. The test of line
315 is `ell == f.ell`. -/
noncomputable def RemainderCharges.mode_charges (M : ArithModel) (L : ArithLibsV5) (cs : Bool) (p : ModeInput) :
    Prog (Option (TailTable × ModeX)) := do
  Prog.require (p.ell = p.f.ell ∧ p.ell ≠ .nan)
  let b ← tail_budgets M L cs (p.tail M L cs)
  match b with
  | none => pure none
  | some b => pure (some (p.adjust M b, p.out_x M L cs))

/-- `below` of two expressions that passed the rerun: the result is finite and at most the exact difference. -/
private lemma below_step (M : ArithModel) (L : ArithLibsV5) {A B : FloatExpr} {k : ℕ} {base : ℝ}
    (r : (NSOrbit.Rnd3a.below A B).InRange M L) (B0 : 0 ≤ (B.eval M L).val)
    (normal : (B.eval M L).val = 0 ∨ 2 ^ (-1022 : ℤ) ≤ (B.eval M L).val) (hk : k ≤ 5000) (base0 : 0 ≤ base)
    (count : (1 - u) ^ k * base ≤ (B.eval M L).val) :
    A.InRange M L ∧ B.InRange M L ∧ (A.eval M L).IsFin ∧ ((NSOrbit.Rnd3a.below A B).eval M L).IsFin ∧
      ((NSOrbit.Rnd3a.below A B).eval M L).val ≤ (A.eval M L).val - base := by
  have f : ((NSOrbit.Rnd3a.below A B).eval M L).IsFin := NSOrbit.LapRnd219Aux1.eval_isFin_of_inRange r
  have rA : A.InRange M L := r.1.1
  have rB : B.InRange M L := r.1.2.1.1
  have fA := NSOrbit.LapRnd219Aux1.eval_isFin_of_inRange rA
  have fB := NSOrbit.LapRnd219Aux1.eval_isFin_of_inRange rB
  refine ⟨rA, rB, fA, f, ?_⟩
  rw [old_below] at f ⊢
  rcases below.contract M fA fB B0 normal hk base0 count with h | ⟨-, h⟩
  · rw [h] at f
    exact False.elim f
  · exact h

private lemma lit_of_fin (M : ArithModel) {v : Float64Val} (vf : v.IsFin) : (lit M v.val).IsFin := by
  have h : IsFloat64 v.val := NSOrbit.KitFloat.isFloat64_val vf
  rw [show lit M v.val = .finite v.val h from roundRNVal_eq_self M h]
  trivial

private lemma shade_eval (M : ArithModel) (L : ArithLibsV5) (x : ℝ) :
    (shadeDown x).eval M L = cells.leaf_setup.shade_down M x := by
  have h15 : ((OfScientific.ofScientific 1 true 15 : ℚ) : ℝ) = 1 / 10 ^ 15 := by norm_num
  change M.sub_rn (toFloat M x) (M.mul_rn (toFloat M ((OfScientific.ofScientific 1 true 15 : ℚ) : ℝ))
    (toFloat M x).abs) = _
  rw [h15]
  rfl

private lemma shade_le (M : ArithModel) {v : Float64Val} (vf : v.IsFin)
    (f : (cells.leaf_setup.shade_down M v.val).IsFin) : (cells.leaf_setup.shade_down M v.val).val ≤ v.val := by
  have h := (cells.leaf_setup.shade_down.contract M (x := v.val)
    (lit_of_fin M vf) (Or.inl (NSOrbit.KitFloat.isFloat64_val vf))).1
  rcases h with h | ⟨-, h⟩
  · rw [h] at f
    exact False.elim f
  · exact h

/-- `lower_weight` of a weight `>= 0` is finite and lies between 0 and the weight. -/
private lemma shade_nonneg (M : ArithModel) {v : Float64Val} (vf : v.IsFin) (v0 : 0 ≤ v.val) :
    (cells.leaf_setup.shade_down M v.val).IsFin ∧ 0 ≤ (cells.leaf_setup.shade_down M v.val).val ∧
      (cells.leaf_setup.shade_down M v.val).val ≤ v.val := by
  have c := cells.leaf_setup.shade_down.contract M (x := v.val)
    (lit_of_fin M vf) (Or.inl (NSOrbit.KitFloat.isFloat64_val vf))
  have big : -(1797 * 10 ^ 305) ≤ v.val := le_trans (by norm_num) v0
  have f := c.2.2.2 big
  refine ⟨f, ?_, shade_le M vf f⟩
  rcases v0.lt_or_eq with h | h
  · exact (c.2.1 h).2.le
  · rw [c.2.2.1 h.symm, val_float64Zero]

/-! #### The frequency, line 330 -/

private lemma pi_float : IsFloat64 piDouble := by
  refine ⟨⟨884279719003555, -48, by norm_num, by norm_num, ?_⟩, ?_⟩
  · unfold piDouble
    rw [zpow_neg, ← div_eq_mul_inv]
    norm_num
  · refine le_trans ?_ (ten_pow_le_omegaMax (n := 1) (by norm_num))
    unfold piDouble
    rw [abs_of_nonneg (by positivity)]
    norm_num

private lemma two_pi_eval (M : ArithModel) (L : ArithLibsV5) :
    ((2 * mathPi).eval M L).IsFin ∧ ((2 * mathPi).eval M L).val = 2 * piDouble := by
  have two : (2 : FloatExpr).eval M L = .finite 2 NSOrbit.LapRnd219Aux1.isFloat64_two := by
    change toFloat M ((2 : ℕ) : ℝ) = _
    rw [Nat.cast_ofNat]
    exact roundRNVal_eq_self M NSOrbit.LapRnd219Aux1.isFloat64_two
  have pv : mathPi.eval M L = .finite piDouble pi_float := roundRNVal_eq_self M pi_float
  have h : IsFloat64 (2 * piDouble) := by
    refine ⟨⟨884279719003555, -47, by norm_num, by norm_num, ?_⟩, ?_⟩
    · unfold piDouble
      rw [zpow_neg, ← div_eq_mul_inv]
      norm_num
    · refine le_trans ?_ (ten_pow_le_omegaMax (n := 1) (by norm_num))
      unfold piDouble
      rw [abs_of_nonneg (by positivity)]
      norm_num
  have e : (2 * mathPi).eval M L = M.mul_rn (.finite 2 NSOrbit.LapRnd219Aux1.isFloat64_two)
      (.finite piDouble pi_float) := by
    change M.mul_rn ((2 : FloatExpr).eval M L) (mathPi.eval M L) = _
    rw [two, pv]
  rw [e, mul_rn_of_exact M (a := .finite 2 _) (b := .finite piDouble pi_float) trivial trivial h]
  exact ⟨trivial, rfl⟩

private lemma two_pi_pos (M : ArithModel) (L : ArithLibsV5) :
    0 < ((2 * mathPi).eval M L).val ∧ ((2 * mathPi).eval M L).IsFin := by
  obtain ⟨f, v⟩ := two_pi_eval M L
  refine ⟨?_, f⟩
  rw [v]; unfold piDouble; positivity

private lemma admissible_low (M : ArithModel) {v : Float64Val} (h : Admissible M v) (n : v.val ≠ 0) :
    1 / 10 ^ 101 ≤ v.val := by
  have vv := NSOrbit.LapRnd219Aux1.val_nonneg_of_admissible h
  rcases h with rfl | ⟨lo, -⟩
  · exact absurd val_float64Zero n
  obtain ⟨cf, clo, -, -⟩ := lit_pos M (x := 1 / 10 ^ 100)
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))
  obtain ⟨x, hx, e⟩ := exists_finite_of_isFin vv.1
  obtain ⟨z, hz, e'⟩ := exists_finite_of_isFin (show (toFloat M (1 / 10 ^ 100)).IsFin from cf)
  have zx : z < x := by
    rw [e, e'] at lo
    exact lo
  change _ ≤ (toFloat M (1 / 10 ^ 100)).val at clo
  rw [e'] at clo
  change _ ≤ z at clo
  rw [e]
  change _ ≤ x
  have k : (1 : ℝ) / 10 ^ 101 ≤ (1 - u) * (1 / 10 ^ 100) := by
    have e : (1 : ℝ) / 10 ^ 101 = 1 / 10 * (1 / 10 ^ 100) := by rw [one_div_mul_one_div, ← pow_succ']
    rw [e]
    exact mul_le_mul_of_nonneg_right (by unfold u; norm_num) (by positivity)
  linarith

/-- The values along line 330: `2 pi nu eps_1 RAISE` is at least `nu * eps_a`, and it is 0 if that product is 0. -/
private lemma frequency (M : ArithModel) (L : ArithLibsV5) (e : Float64Val) (he : Admissible M e) (ν : ℕ)
    (r : (2 * mathPi * .lit (ν : ℝ) * eps1 e * NSOrbit.Rnd3a.UP).InRange M L) :
    (ν : ℝ) * e.val ≤ ((2 * mathPi * .lit (ν : ℝ) * eps1 e * NSOrbit.Rnd3a.UP).eval M L).val ∧
    ((ν : ℝ) * e.val = 0 → ((2 * mathPi * .lit (ν : ℝ) * eps1 e * NSOrbit.Rnd3a.UP).eval M L).val = 0) := by
  have hu := u_nonneg
  have ev := NSOrbit.LapRnd219Aux1.val_nonneg_of_admissible he
  have rb : (2 * mathPi * .lit (ν : ℝ) * eps1 e).InRange M L := r.1
  have ra : (2 * mathPi * .lit (ν : ℝ)).InRange M L := rb.1
  have re : (eps1 e).InRange M L := rb.2.1
  have nf : (lit M (ν : ℝ)).IsFin := ra.2.1
  have af : (M.mul_rn ((2 * mathPi).eval M L) (lit M (ν : ℝ))).IsFin := ra.2.2.1
  have bf : (M.mul_rn (M.mul_rn ((2 * mathPi).eval M L) (lit M (ν : ℝ))) ((eps1 e).eval M L)).IsFin := rb.2.2.1
  have wf : (M.mul_rn (M.mul_rn (M.mul_rn ((2 * mathPi).eval M L) (lit M (ν : ℝ))) ((eps1 e).eval M L))
      (NSOrbit.Rnd3a.UP.eval M L)).IsFin := r.2.2.1
  have wv : (2 * mathPi * .lit (ν : ℝ) * eps1 e * NSOrbit.Rnd3a.UP).eval M L =
      M.mul_rn (M.mul_rn (M.mul_rn ((2 * mathPi).eval M L) (lit M (ν : ℝ))) ((eps1 e).eval M L)) (UP M) := by
    change M.mul_rn (M.mul_rn (M.mul_rn ((2 * mathPi).eval M L) (lit M (ν : ℝ))) ((eps1 e).eval M L))
      (NSOrbit.Rnd3a.UP.eval M L) = _
    rw [old_UP]
  rw [old_UP] at wf
  obtain ⟨Uf, Uv⟩ := UP_val M
  obtain ⟨pf, pv⟩ := two_pi_eval M L
  have pi3 : 6 ≤ 2 * piDouble := by unfold piDouble; norm_num
  have pi4 : 2 * piDouble ≤ 7 := by unfold piDouble; norm_num
  have n0 : 0 ≤ (lit M (ν : ℝ)).val := by
    rw [show (lit M (ν : ℝ)).val = M.rn ν from roundRNVal_val M nf]
    exact NSOrbit.KitFloat.rn_nonneg M (Nat.cast_nonneg _)
  -- `eps_1`
  have e1v : (eps1 e).eval M L = upward M (M.div_rn e ((2 * mathPi).eval M L)) := by
    change (NSOrbit.Rnd3a.upward (.held e / (2 * mathPi))).eval M L = _
    rw [old_upward]
    rfl
  have rq : (FloatExpr.held e / (2 * mathPi)).InRange M L := re.1.1
  have qn : Noted M (M.div_rn e ((2 * mathPi).eval M L)) (e.val ≠ 0) := rq.2.2
  have p0 : 0 < ((2 * mathPi).eval M L).val := (two_pi_pos M L).1
  have qv := div_rn_val M ev.1 pf qn.1
  have q0 : 0 ≤ (M.div_rn e ((2 * mathPi).eval M L)).val := qv ▸ NSOrbit.KitFloat.rn_nonneg M (div_nonneg ev.2 p0.le)
  have ef : ((eps1 e).eval M L).IsFin := NSOrbit.LapRnd219Aux1.eval_isFin_of_inRange re
  have up := (upward.contract M (M.div_rn e ((2 * mathPi).eval M L))
    ⟨fun c => by rw [c] at qn; exact qn.1, fun _ => q0⟩).2.1 qn.1
  rw [← e1v] at up
  have e1 : (1 + 9000 * u) * (M.div_rn e ((2 * mathPi).eval M L)).val ≤ ((eps1 e).eval M L).val := by
    rcases up with c | ⟨-, c⟩
    · rw [c] at ef; exact False.elim ef
    · exact c
  have e10 : 0 ≤ ((eps1 e).eval M L).val := le_trans (mul_nonneg (by positivity) q0) e1
  have a0 : 0 ≤ (M.mul_rn ((2 * mathPi).eval M L) (lit M (ν : ℝ))).val :=
    mul_rn_val M af ▸ NSOrbit.KitFloat.rn_nonneg M (mul_nonneg p0.le n0)
  have b0 : 0 ≤ (M.mul_rn (M.mul_rn ((2 * mathPi).eval M L) (lit M (ν : ℝ))) ((eps1 e).eval M L)).val :=
    mul_rn_val M bf ▸ NSOrbit.KitFloat.rn_nonneg M (mul_nonneg a0 e10)
  have U0 : (0 : ℝ) ≤ (UP M).val := by rw [Uv]; positivity
  have w0 : 0 ≤ ((2 * mathPi * .lit (ν : ℝ) * eps1 e * NSOrbit.Rnd3a.UP).eval M L).val := by
    rw [wv, mul_rn_val M wf]
    exact NSOrbit.KitFloat.rn_nonneg M (mul_nonneg b0 U0)
  have zero : (ν : ℝ) * e.val = 0 → ((2 * mathPi * .lit (ν : ℝ) * eps1 e * NSOrbit.Rnd3a.UP).eval M L).val = 0 := by
    intro h
    rw [wv, mul_rn_val M wf, mul_rn_val M bf]
    rcases mul_eq_zero.1 h with h | h
    · have nz : (lit M (ν : ℝ)).val = 0 := by
        rw [show (lit M (ν : ℝ)).val = M.rn ν from roundRNVal_val M nf, h, rn_zero]
      rw [mul_rn_val M af, nz, mul_zero, rn_zero, zero_mul, rn_zero, zero_mul, rn_zero]
    · have ee : e = float64Zero := eq_of_isFin_val ev.1 isFin_float64Zero (by rw [h, val_float64Zero])
      have qz : M.div_rn e ((2 * mathPi).eval M L) = float64Zero := by
        have pf' : flt float64Zero ((2 * mathPi).eval M L) := by
          obtain ⟨z, hz, c⟩ := exists_finite_of_isFin pf
          rw [c] at p0 ⊢
          exact p0
        rw [ee]
        exact zero_div_pos M pf'
      have ez : ((eps1 e).eval M L).val = 0 := by rw [e1v, qz, upward_zero, val_float64Zero]
      rw [ez, mul_zero, rn_zero, zero_mul, rn_zero]
  refine ⟨?_, zero⟩
  by_cases h : (ν : ℝ) * e.val = 0
  · rw [h]; exact w0
  obtain ⟨hν, he0⟩ := mul_ne_zero_iff.1 h
  have ν1 : (1 : ℝ) ≤ ν := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by exact_mod_cast hν)
  have e101 := admissible_low M he he0
  have normal1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 10 ^ 110 :=
    le_trans tiny_le (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have one : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ one_le_two (by norm_num)
  have nlo : (1 - u) * ν ≤ (lit M (ν : ℝ)).val := by
    rw [show (lit M (ν : ℝ)).val = M.rn ν from roundRNVal_val M nf]
    exact rn_ge_of_normal M (one.trans ν1)
  have o0 := one_sub_u_nonneg
  have half : (1 : ℝ) / 2 ≤ 1 - u := by unfold u; norm_num
  have nh : (1 : ℝ) / 2 ≤ (lit M (ν : ℝ)).val := by
    refine le_trans ?_ nlo
    have := mul_le_mul half ν1 zero_le_one o0
    linarith
  set P := ((2 * mathPi).eval M L).val with hP
  have P6 : 6 ≤ P := by rw [pv]; exact pi3
  have P7 : P ≤ 7 := by rw [pv]; exact pi4
  set N := (lit M (ν : ℝ)).val with hN
  have an : 3 ≤ P * N := by
    have := mul_le_mul P6 nh (by norm_num) p0.le
    linarith
  have av : (M.mul_rn ((2 * mathPi).eval M L) (lit M (ν : ℝ))).val = M.rn (P * N) := mul_rn_val M af
  have alo : (1 - u) * (P * N) ≤ (M.mul_rn ((2 * mathPi).eval M L) (lit M (ν : ℝ))).val :=
    av ▸ rn_ge_of_normal M (le_trans one (le_trans (by norm_num) an))
  set A := (M.mul_rn ((2 * mathPi).eval M L) (lit M (ν : ℝ))).val with hA
  have A1 : 1 ≤ A := by
    refine le_trans ?_ alo
    have := mul_le_mul half an (by norm_num) o0
    linarith
  -- the quotient
  have quo : (2 : ℝ) ^ (-1022 : ℤ) ≤ e.val / P := by
    refine normal1.trans ?_
    rw [le_div_iff₀ p0]
    refine le_trans ?_ e101
    have h1 : (1 : ℝ) / 10 ^ 110 = 1 / 10 ^ 9 * (1 / 10 ^ 101) := by rw [one_div_mul_one_div, ← pow_add]
    rw [h1, mul_right_comm]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) (one_mul _).le
    have := mul_le_mul_of_nonneg_left P7 (show (0 : ℝ) ≤ 1 / 10 ^ 9 by positivity)
    exact this.trans (by norm_num)
  have qlo : (1 - u) * (e.val / P) ≤ (M.div_rn e ((2 * mathPi).eval M L)).val := qv ▸ rn_ge_of_normal M quo
  have elo : (1 + 9000 * u) * ((1 - u) * (e.val / P)) ≤ ((eps1 e).eval M L).val :=
    le_trans (mul_le_mul_of_nonneg_left qlo (by positivity)) e1
  set E := ((eps1 e).eval M L).val with hE
  have E110 : 1 / 10 ^ 110 ≤ E := by
    refine le_trans ?_ elo
    have h1 : 1 / 10 ^ 109 ≤ e.val / P := by
      rw [le_div_iff₀ p0]
      refine le_trans ?_ e101
      have h2 : (1 : ℝ) / 10 ^ 109 = 1 / 10 ^ 8 * (1 / 10 ^ 101) := by rw [one_div_mul_one_div, ← pow_add]
      rw [h2, mul_right_comm]
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) (one_mul _).le
      have := mul_le_mul_of_nonneg_left P7 (show (0 : ℝ) ≤ 1 / 10 ^ 8 by positivity)
      exact this.trans (by norm_num)
    have k : (1 : ℝ) / 10 ≤ (1 + 9000 * u) * (1 - u) := by unfold u; norm_num
    have h3 := mul_le_mul k h1 (by positivity) (mul_nonneg (by positivity) o0)
    have h4 : (1 : ℝ) / 10 ^ 110 = 1 / 10 * (1 / 10 ^ 109) := by rw [one_div_mul_one_div, ← pow_succ']
    rw [h4, ← mul_assoc]
    exact h3
  have E0 : 0 ≤ E := e10
  have AE : 1 / 10 ^ 110 ≤ A * E := E110.trans (le_mul_of_one_le_left E0 A1)
  have blo : (1 - u) * (A * E) ≤
      (M.mul_rn (M.mul_rn ((2 * mathPi).eval M L) (lit M (ν : ℝ))) ((eps1 e).eval M L)).val :=
    mul_rn_val M bf ▸ rn_ge_of_normal M (normal1.trans AE)
  set B := (M.mul_rn (M.mul_rn ((2 * mathPi).eval M L) (lit M (ν : ℝ))) ((eps1 e).eval M L)).val with hB
  have U1 : (1 : ℝ) ≤ (UP M).val := by rw [Uv]; linarith
  have BU : (2 : ℝ) ^ (-1022 : ℤ) ≤ B * (UP M).val := by
    have k : 1 / 10 ^ 111 ≤ (1 - u) * (1 / 10 ^ 110) := by
      have h4 : (1 : ℝ) / 10 ^ 111 = 1 / 10 * (1 / 10 ^ 110) := by rw [one_div_mul_one_div, ← pow_succ']
      rw [h4]
      exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) half) (by positivity)
    have n2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 10 ^ 111 :=
      le_trans tiny_le (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    exact n2.trans (k.trans (le_trans (mul_le_mul_of_nonneg_left AE o0) (blo.trans (le_mul_of_one_le_right b0 U1))))
  have wlo : (1 - u) * (B * (UP M).val) ≤ ((2 * mathPi * .lit (ν : ℝ) * eps1 e * NSOrbit.Rnd3a.UP).eval M L).val := by
    rw [wv, mul_rn_val M wf]
    exact rn_ge_of_normal M BU
  refine le_trans ?_ wlo
  -- the product of the four lower bounds
  have step1 : (1 - u) * (P * ((1 - u) * ν)) ≤ A :=
    le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left nlo p0.le) o0) alo
  have step2 : (1 - u) * (((1 - u) * (P * ((1 - u) * ν))) * ((1 + 9000 * u) * ((1 - u) * (e.val / P)))) ≤ B := by
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul step1 elo ?_ a0) o0) blo
    exact mul_nonneg (by positivity) (mul_nonneg o0 (div_nonneg ev.2 p0.le))
  have eq1 : (1 - u) * (((1 - u) * (P * ((1 - u) * ν))) * ((1 + 9000 * u) * ((1 - u) * (e.val / P)))) =
      (1 - u) ^ 4 * (1 + 9000 * u) * ((ν : ℝ) * e.val) := by
    field_simp
  rw [eq1] at step2
  have step3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right step2 U0) o0
  refine le_trans ?_ step3
  have k : 1 ≤ (1 - u) * ((1 - u) ^ 4 * (1 + 9000 * u) * (UP M).val) := by rw [Uv]; unfold u; norm_num
  have h5 := mul_le_mul_of_nonneg_right k (mul_nonneg (Nat.cast_nonneg ν) ev.2)
  rw [one_mul] at h5
  refine h5.trans (le_of_eq ?_)
  ring

/-! #### Parts of the proof of the contract of `mode_charges` -/

/-- The frequency of line 330: `2 pi nu eps_1 RAISE`. -/
private noncomputable def freqW (p : ModeInput) : FloatExpr :=
  2 * mathPi * .lit (p.nu : ℝ) * eps1 p.eps_a * NSOrbit.Rnd3a.UP

open NSOrbit.LapRnd219Aux1 NSOrbit.LapRnd219Main in
/-- If no number of the long parts is true, the tree of an `any(H)` is its other branch, and the exact numbers are 0. -/
private lemma long_none (M : ArithModel) (L : ArithLibsV5) (x : CellBounds) (n : Option ℤ) (hx : x.Tested M)
    (L0 : (longHarmonicTerms n x).h0.InRange M L) (L1 : (longHarmonicTerms n x).h1.InRange M L)
    (L2 : (longHarmonicTerms n x).h2.InRange M L) (L3 : (longHarmonicTerms n x).h3.InRange M L)
    (hH0 : (Rnd3aB.longHExact n x).1 ≤ ((longHarmonicTerms n x).h0.eval M L).val)
    (hH1 : (Rnd3aB.longHExact n x).2.1 ≤ ((longHarmonicTerms n x).h1.eval M L).val)
    (hH2 : (Rnd3aB.longHExact n x).2.2.1 ≤ ((longHarmonicTerms n x).h2.eval M L).val)
    (hH3 : (Rnd3aB.longHExact n x).2.2.2.1 ≤ ((longHarmonicTerms n x).h3.eval M L).val) :
    let T := longHarmonicTerms n x
    let H := Rnd3aB.longHExact n x
    ∀ (a b : FloatExpr), ¬ (truthy (T.h0.eval M L) ∨ truthy (T.h1.eval M L) ∨ truthy (T.h2.eval M L) ∨
      truthy (T.h3.eval M L) ∨ truthy (T.h4.eval M L)) → (T.ifAnyOf a b).eval M L = b.eval M L ∧
      ((T.ifAnyOf a b).InRange M L → b.InRange M L) ∧ H.1 = 0 ∧ H.2.1 = 0 ∧ H.2.2.1 = 0 ∧ H.2.2.2.1 = 0 := by
  intro T H
  obtain ⟨hn0, hn1, hn2, hn3, -⟩ := longHExact_nonneg M n x hx
  intro a c n
  simp only [not_or] at n
  obtain ⟨n0, n1, n2, n3, n4⟩ := n
  have zero : ∀ (X : FloatExpr) (z : ℝ), X.InRange M L → 0 ≤ z → z ≤ (X.eval M L).val →
      ¬ truthy (X.eval M L) → z = 0 := by
    intro X z r z0 le nt
    have f := eval_isFin_of_inRange r
    have v0 : (X.eval M L).val = 0 := by
      by_contra c
      exact nt ((truthy_iff_ne_zero f).2 c)
    exact le_antisymm (v0 ▸ le) z0
  refine ⟨?_, ?_, zero _ _ L0 hn0 hH0 n0, zero _ _ L1 hn1 hH1 n1, zero _ _ L2 hn2 hH2 n2, zero _ _ L3 hn3 hH3 n3⟩
  · simp only [LongTerms.ifAnyOf, ifAny, List.foldr_cons, List.foldr_nil, FloatExpr.eval, if_neg n0, if_neg n1,
      if_neg n2, if_neg n3, if_neg n4]
  · intro r
    simp only [LongTerms.ifAnyOf, ifAny, List.foldr_cons, List.foldr_nil, FloatExpr.InRange, if_neg n0, if_neg n1,
      if_neg n2, if_neg n3, if_neg n4] at r
    exact r.2.2.2.2.2

private lemma long_some (M : ArithModel) (L : ArithLibsV5) (x : CellBounds) (n : Option ℤ) :
    let T := longHarmonicTerms n x
    ∀ (a b : FloatExpr), (truthy (T.h0.eval M L) ∨ truthy (T.h1.eval M L) ∨ truthy (T.h2.eval M L) ∨
      truthy (T.h3.eval M L) ∨ truthy (T.h4.eval M L)) → (T.ifAnyOf a b).eval M L = a.eval M L ∧
      ((T.ifAnyOf a b).InRange M L → a.InRange M L) := by
  intro T
  classical
  intro a c any
  by_cases n0 : truthy (T.h0.eval M L)
  · simp only [LongTerms.ifAnyOf, ifAny, List.foldr_cons, List.foldr_nil, FloatExpr.eval, FloatExpr.InRange,
      if_pos n0, true_and]
    exact fun r => r.2
  by_cases n1 : truthy (T.h1.eval M L)
  · simp only [LongTerms.ifAnyOf, ifAny, List.foldr_cons, List.foldr_nil, FloatExpr.eval, FloatExpr.InRange,
      if_neg n0, if_pos n1, true_and]
    exact fun r => r.2.2
  by_cases n2 : truthy (T.h2.eval M L)
  · simp only [LongTerms.ifAnyOf, ifAny, List.foldr_cons, List.foldr_nil, FloatExpr.eval, FloatExpr.InRange,
      if_neg n0, if_neg n1, if_pos n2, true_and]
    exact fun r => r.2.2.2
  by_cases n3 : truthy (T.h3.eval M L)
  · simp only [LongTerms.ifAnyOf, ifAny, List.foldr_cons, List.foldr_nil, FloatExpr.eval, FloatExpr.InRange,
      if_neg n0, if_neg n1, if_neg n2, if_pos n3, true_and]
    exact fun r => r.2.2.2.2
  have n4 : truthy (T.h4.eval M L) := (((any.resolve_left n0).resolve_left n1).resolve_left n2).resolve_left n3
  simp only [LongTerms.ifAnyOf, ifAny, List.foldr_cons, List.foldr_nil, FloatExpr.eval, FloatExpr.InRange,
    if_neg n0, if_neg n1, if_neg n2, if_neg n3, if_pos n4, true_and]
  exact fun r => r.2.2.2.2.2

open ModeInput NSOrbit.LapRnd219Aux1 NSOrbit.LapRnd219Main in
/-- The chosen weight `v_f` is positive if `delta = nu * eps_a` is not 0, and it is 0 if `delta` is 0 (line 303). -/
private lemma ups_weight (M : ArithModel) (L : ArithLibsV5) (p : ModeInput) (eps_a : Admissible M p.eps_a)
    (ups_f : (p.upsF M L).IsFin ∧ 0 ≤ (p.upsF M L).val ∧ (p.nu ≠ 0 → p.eps_a.val ≠ 0 → (p.upsF M L).val ≠ 0)) :
    ((p.nu : ℝ) * p.eps_a.val ≠ 0 → 0 < (p.upsF M L).val) ∧
    ((p.nu : ℝ) * p.eps_a.val = 0 → (p.upsF M L).val = 0) := by
  classical
  set δ : ℝ := p.nu * p.eps_a.val with hδ
  set υf := (p.upsF M L).val with hυf
  have eps := val_nonneg_of_admissible eps_a
  have ev0 : (0 : FloatExpr).eval M L = float64Zero := toFloat_zero M
  have upsF0 : p.nu = 0 ∨ p.eps_a.val = 0 → υf = 0 := by
    intro c
    have z : (FloatExpr.eval M L (if p.nu = 0 then (0 : FloatExpr) else
        .ifNonzero (eps1 p.eps_a) (.single (.held p.upsilon_cap * .held p.tau)) 0)) = float64Zero := by
      split_ifs with n0
      · exact ev0
      have ez : p.eps_a.val = 0 := c.resolve_left n0
      have ee : p.eps_a = float64Zero := eq_of_isFin_val eps.1 isFin_float64Zero (by rw [ez, val_float64Zero])
      have m : (eps1 p.eps_a).eval M L = float64Zero := by
        have q0 : (FloatExpr.held p.eps_a / (2 * mathPi)).eval M L = float64Zero := by
          change M.div_rn p.eps_a ((2 * mathPi).eval M L) = float64Zero
          rw [ee]
          have pf : flt float64Zero ((2 * mathPi).eval M L) := by
            have pos : 0 < ((2 * mathPi).eval M L).val ∧ ((2 * mathPi).eval M L).IsFin :=
              two_pi_pos M L
            obtain ⟨z, hz, e⟩ := exists_finite_of_isFin pos.2
            have h := pos.1
            rw [e] at h ⊢
            exact h
          exact zero_div_pos M pf
        change (NSOrbit.Rnd3a.upward (FloatExpr.held p.eps_a / (2 * mathPi))).eval M L = _
        rw [old_upward, q0, upward_zero]
      change (if truthy ((eps1 p.eps_a).eval M L) then _ else (0 : FloatExpr).eval M L) = _
      rw [m, if_neg (fun c => (truthy_iff_ne_zero isFin_float64Zero).1 c val_float64Zero), ev0]
    have r0 : p.upsF M L = float64Zero := by
      unfold ModeInput.upsF upsilonFreq
      change (if truthy (FloatExpr.eval M L _) then _ else (0 : FloatExpr).eval M L) = _
      rw [z, if_neg (fun c => (truthy_iff_ne_zero isFin_float64Zero).1 c val_float64Zero), ev0]
    change (p.upsF M L).val = 0
    rw [r0, val_float64Zero]
  have υf1 : δ ≠ 0 → 0 < υf := by
    intro d
    have a : p.nu ≠ 0 := fun c => d (by change (p.nu : ℝ) * p.eps_a.val = 0; rw [c, Nat.cast_zero, zero_mul])
    have b0 : p.eps_a.val ≠ 0 := fun c => d (by change (p.nu : ℝ) * p.eps_a.val = 0; rw [c, mul_zero])
    exact lt_of_le_of_ne ups_f.2.1 (Ne.symm (ups_f.2.2 a b0))
  have υf2 : δ = 0 → υf = 0 := by
    intro d
    refine upsF0 ?_
    rcases mul_eq_zero.1 (show (p.nu : ℝ) * p.eps_a.val = 0 from d) with h | h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr h
  exact ⟨υf1, υf2⟩

open NSOrbit.LapRnd219Aux1 NSOrbit.LapRnd219Main in
/-- A term `2 v * e ** 2` of lines 329-330, after the rerun. -/
private lemma two_sq_term (M : ArithModel) (L : ArithLibsV5) (hL : OutsideFactsV5 M L) {w v : Float64Val}
    (ups : w.IsFin ∧ 0 ≤ w.val) (hv : Admissible M v)
    (r : (2 * FloatExpr.held w * .sq (.held v)).InRange M L) :
    Small ((1 + u) * 10 ^ 300) ((2 * FloatExpr.held w * .sq (.held v)).eval M L) ∧
    HasLower 12 (2 * w.val * v.val ^ 2) ((2 * FloatExpr.held w * .sq (.held v)).num M L) := by
  have vv := val_nonneg_of_admissible hv
  have cnt := fe_two_sq M L hL ups.2 vv.1 (sqInDomain_of_admissible hv) r
  exact ⟨small_noted M r.2.2 (hasLower_nonneg (mul_nonneg (mul_nonneg two_pos.le ups.2) (sq_nonneg _)) cnt), cnt⟩

open ModeInput NSOrbit.LapRnd219Aux1 NSOrbit.LapRnd219Main in
/-- Lines 329-330: the sum that is subtracted from `a_v` is small and at least `(1 - u) ^ 13` times the exact
`2 v e_O ^ 2 + v_f delta ^ 2`. -/
private lemma freq_sum (M : ArithModel) (L : ArithLibsV5) (hL : OutsideFactsV5 M L) (p : ModeInput)
    (hx : p.x.Tested M) (ups : p.f.upsilon.IsFin ∧ 0 ≤ p.f.upsilon.val) (eps_a : Admissible M p.eps_a)
    (ups_f : (p.upsF M L).IsFin ∧ 0 ≤ (p.upsF M L).val ∧ (p.nu ≠ 0 → p.eps_a.val ≠ 0 → (p.upsF M L).val ≠ 0))
    (square : ((freqW p).eval M L).val ^ 2 ≤ omegaMax)
    (rV : (2 * FloatExpr.held p.f.upsilon * .sq (.held p.x.eO) + .held (p.upsF M L) * .sq (freqW p)).InRange M L) :
    Small ((1 + u) * (2 * ((1 + u) * 10 ^ 300)))
      ((2 * FloatExpr.held p.f.upsilon * .sq (.held p.x.eO) + .held (p.upsF M L) * .sq (freqW p)).eval M L) ∧
    HasLower 13 (2 * p.f.upsilon.val * p.x.eO.val ^ 2 + (p.upsF M L).val * ((p.nu : ℝ) * p.eps_a.val) ^ 2)
      ((2 * FloatExpr.held p.f.upsilon * .sq (.held p.x.eO) + .held (p.upsF M L) * .sq (freqW p)).num M L) := by
  classical
  set δ : ℝ := p.nu * p.eps_a.val with hδ
  set υf := (p.upsF M L).val with hυf
  set υ := p.f.upsilon.val with hυ
  set w := freqW p with hw
  have eps := val_nonneg_of_admissible eps_a
  have δ0 : 0 ≤ δ := mul_nonneg (Nat.cast_nonneg _) eps.2
  have m2 : ∀ v : Float64Val, Admissible M v → (2 * FloatExpr.held p.f.upsilon * .sq (.held v)).InRange M L →
      Small ((1 + u) * 10 ^ 300) ((2 * FloatExpr.held p.f.upsilon * .sq (.held v)).eval M L) ∧
      HasLower 12 (2 * υ * v.val ^ 2) ((2 * FloatExpr.held p.f.upsilon * .sq (.held v)).num M L) :=
    fun v hv r => two_sq_term M L hL ups hv r
  obtain ⟨sm1, cnt1⟩ := m2 p.x.eO (hx.1 p.x.eO (by simp)) rV.1
  have rm : (FloatExpr.held (p.upsF M L) * .sq w).InRange M L := rV.2.1
  have rsq : (FloatExpr.sq w).InRange M L := rm.2.1
  have fsq : ((FloatExpr.sq w).eval M L).IsFin := rsq.2.1
  -- the square of the frequency
  have sq_part : 0 ≤ ((FloatExpr.sq w).eval M L).val ∧ (δ ≠ 0 → (1 - u) ^ 11 * δ ^ 2 ≤ ((FloatExpr.sq w).eval M L).val) := by
    have fw := eval_isFin_of_inRange rsq.1
    have lib := hL.out10_lib_funcs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pySite (w.eval M L).val 2
      (Or.inr (by norm_num)) (by norm_num)
    have zq : (w.eval M L).val ^ (2 : ℤ) = (w.eval M L).val ^ (2 : ℕ) := zpow_natCast _ 2
    rw [zq] at lib
    have se : (FloatExpr.sq w).eval M L = toFloat M (L.powIntHost pySite (w.eval M L).val 2) := by
      obtain ⟨z, hz, e⟩ := exists_finite_of_isFin fw
      change libValue M _ (w.eval M L) = _
      rw [e]
      rfl
    have val : ((FloatExpr.sq w).eval M L).val = M.rn (L.powIntHost pySite (w.eval M L).val 2) := by
      rw [se] at fsq ⊢
      exact roundRNVal_val M fsq
    set z := (w.eval M L).val with hz
    have big : δ ≠ 0 → (2 : ℝ) ^ (-1022 : ℤ) ≤ δ ^ 2 ∧ δ ≤ z := by
      intro d
      have n0 : p.nu ≠ 0 := fun c => d (by change (p.nu : ℝ) * p.eps_a.val = 0; rw [c, Nat.cast_zero, zero_mul])
      have e0 : p.eps_a.val ≠ 0 := fun c => d (by change (p.nu : ℝ) * p.eps_a.val = 0; rw [c, mul_zero])
      refine ⟨?_, (frequency M L p.eps_a eps_a p.nu rsq.1).1⟩
      have e1 : (1 : ℝ) / 10 ^ 101 ≤ p.eps_a.val := admissible_low M eps_a e0
      have n1 : (1 : ℝ) ≤ p.nu := by exact_mod_cast Nat.one_le_iff_ne_zero.2 n0
      have d1 : (1 : ℝ) / 10 ^ 101 ≤ δ := e1.trans (le_mul_of_one_le_left eps.2 n1)
      have h2 := pow_le_pow_left₀ (by positivity) d1 2
      refine le_trans ?_ h2
      have e : ((1 : ℝ) / 10 ^ 101) ^ 2 = 1 / 10 ^ 202 := by rw [div_pow, one_pow, ← pow_mul]
      rw [e]
      exact le_trans tiny_le (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    have nonneg : 0 ≤ L.powIntHost pySite z 2 := by
      rcases eq_or_lt_of_le (sq_nonneg z) with h | h
      · exact (lib.1 h.symm).ge
      have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ z ^ 2 := by
        by_cases d : δ = 0
        · have z0 : z = 0 := hz ▸ (frequency M L p.eps_a eps_a p.nu rsq.1).2 d
          rw [z0] at h
          simp at h
        · obtain ⟨b1, b2⟩ := big d
          exact b1.trans (pow_le_pow_left₀ δ0 b2 2)
      have h2 := lib.2.1 (by rwa [abs_of_nonneg (sq_nonneg z)]) (by rw [abs_of_nonneg (sq_nonneg z)]; exact square)
      rw [abs_of_nonneg (sq_nonneg z)] at h2
      have h3 := (abs_le.1 h2).1
      have h4 := mul_le_mul_of_nonneg_right (show 8 * u ≤ 1 by unfold u; norm_num) (sq_nonneg z)
      linarith
    constructor
    · rw [val]
      exact NSOrbit.KitFloat.rn_nonneg M nonneg
    · intro d
      obtain ⟨b1, b2⟩ := big d
      have z2 : δ ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ δ0 b2 2
      have s : (2 : ℝ) ^ (-1022 : ℤ) ≤ z ^ 2 := b1.trans z2
      have h2 := lib.2.1 (by rwa [abs_of_nonneg (sq_nonneg z)]) (by rw [abs_of_nonneg (sq_nonneg z)]; exact square)
      rw [abs_of_nonneg (sq_nonneg z)] at h2
      have h3 := (abs_le.1 h2).1
      have lo : (1 - 8 * u) * z ^ 2 ≤ L.powIntHost pySite z 2 := by linarith
      have r1 : (1 - u) * L.powIntHost pySite z 2 - etaMin / 2 ≤ M.rn (L.powIntHost pySite z 2) :=
        rn_ge M (le_trans (mul_nonneg (by unfold u; norm_num) (sq_nonneg z)) lo)
      rw [val]
      refine le_trans ?_ r1
      have eta : etaMin / 2 ≤ u * δ ^ 2 := by
        have h4 := mul_le_mul_of_nonneg_left b1 u_nonneg
        refine le_trans (le_of_eq ?_) h4
        rw [etaMin_half_eq_u_mul]
      have h5 := mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left z2
        (show 0 ≤ 1 - 8 * u by unfold u; norm_num)) lo) one_sub_u_nonneg
      have k : (1 - u) ^ 11 + u ≤ (1 - u) * (1 - 8 * u) := by unfold u; norm_num
      have h6 := mul_le_mul_of_nonneg_right k (sq_nonneg δ)
      nlinarith
  have υf0 : 0 ≤ (p.upsF M L).val := ups_f.2.1
  have v0 : 0 ≤ ((FloatExpr.held (p.upsF M L) * .sq w).eval M L).val :=
    val_mul_nonneg M rm.2.2.1 υf0 sq_part.1
  have sm2 := small_noted M rm.2.2 v0
  have cnt2 : HasLower 12 (υf * δ ^ 2) ((FloatExpr.held (p.upsF M L) * .sq w).num M L) := by
    by_cases d : δ = 0
    · have e : υf * δ ^ 2 = 0 := by rw [d]; ring
      rw [e]
      unfold HasLower; rw [mul_zero]; exact v0
    · have c : HasLower 11 (δ ^ 2) ((FloatExpr.sq w).num M L) := sq_part.2 d
      have h := fe_mul M L υf0 (sq_nonneg δ) (fe_held M L (p.upsF M L)) c rm
      simpa using h
  have sm := small_add M sm1 sm2 rV.2.2
  refine ⟨small_mono sm (le_of_eq (by ring)), ?_⟩
  have h := fe_add M L (mul_nonneg (mul_nonneg two_pos.le ups.2) (sq_nonneg _))
    (mul_nonneg υf0 (sq_nonneg δ)) cnt1 cnt2 rV
  simpa using h

open ModeInput NSOrbit.LapRnd219Aux1 NSOrbit.LapRnd219Main in
/-- Line 340: with `p = 0` the two extras are 0. -/
private lemma extras_zero (M : ArithModel) (L : ArithLibsV5) (hL : OutsideFactsV5 M L) (cs : Bool) (p : ModeInput)
    (no_perp : p.x.pS = float64Zero ∧ p.x.pG = float64Zero ∧ p.x.pW = float64Zero ∧ p.x.pO = float64Zero)
    (upsP : p.f.upsilonPerp = float64Zero) (gT0 : p.f.gammaT = float64Zero) (box : p.box.r2.IsFin)
    (hf : p.f.Tested p.x) : (p.tail M L cs).extra = (float64Zero, float64Zero) := by
  classical
  obtain ⟨pS, pG, pW, pO⟩ := no_perp
  obtain ⟨hb1, hb2, hb3, -, -⟩ := hf.positive
  have ev2 : (2 : FloatExpr).eval M L = .finite 2 NSOrbit.LapRnd219Aux1.isFloat64_two := by
    change toFloat M ((2 : ℕ) : ℝ) = _
    rw [Nat.cast_ofNat]
    exact roundRNVal_eq_self M NSOrbit.LapRnd219Aux1.isFloat64_two
  have two_ups : ((2 * FloatExpr.held p.f.upsilonPerp).eval M L).IsFin := by
    change (M.mul_rn ((2 : FloatExpr).eval M L) p.f.upsilonPerp).IsFin
    have two : ((2 : FloatExpr).eval M L).IsFin := by rw [ev2]; trivial
    rw [upsP, mul_zero_right M two]
    exact isFin_float64Zero
  have tz := tail_zero M L hL p.x p.f ⟨pS, pG, pW, pO⟩ two_ups (by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> assumption)
  have t1 : (tailPerp p.x p.f).1.eval M L = float64Zero := congrArg Prod.fst tz
  have t2 : (tailPerp p.x p.f).2.1.eval M L = float64Zero := congrArg (fun q => q.2.1) tz
  have t3 : (tailPerp p.x p.f).2.2.eval M L = float64Zero := congrArg (fun q => q.2.2) tz
  have r2f : (radialFactors p.box).2.IsFin := by
    unfold radialFactors
    split_ifs
    · exact box
    · exact isFin_float64One
  have zero_add' : M.add_rn float64Zero float64Zero = float64Zero := add_rn_zero_zero M
  have two : ((2 : FloatExpr).eval M L).IsFin := by rw [ev2]; trivial
  have gz : (if p.low then p.f.gammaT else float64Zero) = float64Zero := by
    split_ifs
    · exact gT0
    · rfl
  refine Prod.ext ?_ ?_
  · change (NSOrbit.Rnd3a.upward (.held (radialFactors p.box).2 * (2 * (tailPerp p.x p.f).1 + (tailPerp p.x p.f).2.1)
      + .held (if p.low then p.f.gammaT else float64Zero))).eval M L = float64Zero
    rw [old_upward]
    change upward M (M.add_rn (M.mul_rn (radialFactors p.box).2 (M.add_rn (M.mul_rn ((2 : FloatExpr).eval M L)
      ((tailPerp p.x p.f).1.eval M L)) ((tailPerp p.x p.f).2.1.eval M L)))
      (if p.low then p.f.gammaT else float64Zero)) = float64Zero
    rw [t1, t2, gz, mul_zero_right M two, zero_add', mul_zero_right M r2f, zero_add', upward_zero]
  · change (NSOrbit.Rnd3a.upward (.held (radialFactors p.box).2 * (tailPerp p.x p.f).2.2)).eval M L = float64Zero
    rw [old_upward]
    change upward M (M.mul_rn (radialFactors p.box).2 ((tailPerp p.x p.f).2.2.eval M L)) = float64Zero
    rw [t3, mul_zero_right M r2f, upward_zero]

open ModeInput NSOrbit.LapRnd219Aux1 NSOrbit.LapRnd219Main in
/-- `charges.md`, section `mode_charges`. `v_f` is the number `upsF`, `delta = nu * eps_a`, `g = 3/sqrt 8 * e_G`,
`H` the exact numbers of the long parts. Conclusion 2 of the page; conclusion 1 claims nothing. -/
theorem RemainderCharges.mode_charges.contract (M : ArithModel) (L : ArithLibsV5) (hL : OutsideFactsV5 M L)
    (cs : Bool) (p : ModeInput)
    -- the tests of `__init__` and `free_numbers`
    (input : ChargeInput M p.x p.f)
    -- `free_numbers`: `gamma_o` is a single-precision number, so 0 or far above the normal limit
    (gamma_o : p.f.gammaO.val = 0 ∨ 2 ^ (-1022 : ℤ) ≤ p.f.gammaO.val)
    -- test, line 123
    (eps_a : Admissible M p.eps_a)
    -- data check, `checks/mode_rule.py:46-52`
    (weights : p.e.IsFin ∧ p.e_omega.IsFin ∧ p.a_omega.IsFin ∧ p.a_s.IsFin ∧ p.a_v.IsFin)
    (energies : 0 ≤ p.e.val ∧ 0 ≤ p.e_omega.val)
    -- the chosen weight `v_f`: finite and not 0 if `delta` is not 0 (rerun, `checks/underflow.py:166`); `>= 0` by
    -- `single`, conclusion 2 (lines 303, 326)
    (ups_f : (p.upsF M L).IsFin ∧ 0 ≤ (p.upsF M L).val ∧
      (p.nu ≠ 0 → p.eps_a.val ≠ 0 → (p.upsF M L).val ≠ 0))
    -- data check of the box (`tail_budgets`)
    (box : p.box.r2.IsFin)
    -- the square of line 330 does not run over: Python raises `OverflowError` there
    (square : ((2 * mathPi * .lit (p.nu : ℝ) * eps1 p.eps_a * NSOrbit.Rnd3a.UP).eval M L).val ^ 2 ≤ omegaMax)
    -- the rerun, `checks/underflow.py:104-171`
    (long_in_range : Rnd3aB.longHInRange M L (some p.n) p.x)
    (in_range : (p.mc M L cs).tailOmega.InRange M L ∧ (p.mc M L cs).tailS.InRange M L ∧
      (p.mc M L cs).tailV.InRange M L)
    (in_range_x : (p.mc M L cs).xOm.InRange M L ∧ (p.mc M L cs).xS.InRange M L ∧ (p.mc M L cs).xV.InRange M L ∧
      (p.mc M L cs).ups.InRange M L)
    {b : TailTable} {q : ModeX} (h : some (b, q) ∈ RemainderCharges.mode_charges M L cs p) :
    let y := p.tail M L cs
    let H := Rnd3aB.longHExact (some p.n) p.x
    let g : ℝ := 3 / Real.sqrt 8 * p.x.eG.val
    let υ := p.f.upsilon.val
    let υf := (p.upsF M L).val
    let δ : ℝ := p.nu * p.eps_a.val
    let ℓ := p.f.ell.val
    let Lc := p.f.L.val
    let γo : ℝ := if p.l.natAbs ≤ p.l_b then p.f.gammaO.val else 0
    -- `b` comes from `tail_budgets`, for `C`, `ell`, the extras `(0, 0)` and lowered weights
    (some b ∈ tail_budgets M L cs y ∧ y.C = p.C ∧ y.ell = some p.f.ell ∧ y.k = p.n * p.m ∧
      y.extra = (float64Zero, float64Zero)) ∧
    -- `v_f`
    ((δ ≠ 0 → 0 < υf) ∧ (δ = 0 → υf = 0)) ∧
    -- the five weights of the call
    ((y.e.IsFin ∧ 0 ≤ y.e.val ∧ y.e.val ≤ p.e.val) ∧
      (y.e_omega.IsFin ∧ 0 ≤ y.e_omega.val ∧ y.e_omega.val ≤ p.e_omega.val) ∧
      y.a_omega.IsFin ∧ y.a_s.IsFin ∧ y.a_v.IsFin) ∧
    (y.a_omega.val ≤ p.a_omega.val - 2 * υ * p.x.eW.val ^ 2 - H.2.2.1 - (p.x.eS.val + H.1) ∧
      y.a_s.val ≤ p.a_s.val - γo - (g + H.2.1) * Lc ∧
      y.a_v.val ≤ p.a_v.val - 2 * υ * p.x.eO.val ^ 2 - υf * δ ^ 2 - H.2.2.2.1 - (g + H.2.1) / ℓ) ∧
    -- the finer form
    (y.a_omega.val ≤ q.a_om.val - (p.x.eS.val + H.1) ∧ y.a_s.val ≤ q.a_s.val - (g + H.2.1) * Lc ∧
      y.a_v.val ≤ q.a_v.val - (g + H.2.1) / ℓ) ∧
    -- the seven numbers
    (q.a_om.IsFin ∧ q.a_s.IsFin ∧ q.a_v.IsFin ∧ q.x_om.IsFin ∧ q.x_s.IsFin ∧ q.x_v.IsFin ∧ q.ups.IsFin) ∧
    (q.a_om.val ≤ p.a_omega.val - 2 * υ * p.x.eW.val ^ 2 - H.2.2.1 ∧ q.a_s.val ≤ p.a_s.val - γo ∧
      q.a_v.val ≤ p.a_v.val - 2 * υ * p.x.eO.val ^ 2 - υf * δ ^ 2 - H.2.2.2.1) ∧
    (2 * p.x.eS.val + 2 * H.1 ≤ q.x_om.val ∧ (g + H.2.1) * (Lc + ℓ) ≤ q.x_s.val ∧
      2 * (g + H.2.1) / Lc ≤ q.x_v.val ∧
      (if υ ≠ 0 then 1 / υ else 0) + (if υf ≠ 0 then 1 / υf else 0) +
        (if p.l.natAbs ≤ p.l_b ∧ p.f.upsilonB.val ≠ 0 then 1 / p.f.upsilonB.val else 0) + H.2.2.2.2 ≤ q.ups.val) := by
  intro y H g υ υf δ ℓ Lc γo
  classical
  obtain ⟨hx, hperp, hf, hfnn⟩ := input
  have lir := long_in_range
  -- the call
  obtain ⟨_, ⟨elle, -⟩, b', hb', h⟩ := h
  rcases b' with _ | b'
  · exact absurd (Prog.mem_pure.1 h) (by simp)
  have h' := Option.some.inj (Prog.mem_pure.1 h)
  have bq := Prod.mk.inj h'
  -- the terms with `p` are zero
  obtain ⟨pS, pG, pW, pO, pX⟩ := hperp
  have hu := u_nonneg
  have gT0 : p.f.gammaT = float64Zero := by
    have t : ¬ flt float64Zero p.f.gammaT := by
      intro c
      have h1 := hf.gammaT.1 c
      rw [pX] at h1
      exact (truthy_iff_ne_zero isFin_float64Zero).1 h1 val_float64Zero
    have nn := hfnn p.f.gammaT (by simp)
    refine eq_of_isFin_val nn.1 isFin_float64Zero ?_
    rw [val_float64Zero]
    refine le_antisymm (not_lt.1 fun c => t ?_) nn.2
    obtain ⟨z, hz, e⟩ := exists_finite_of_isFin nn.1
    rw [e] at c ⊢
    exact c
  have gT : p.gammaT = float64Zero := by
    unfold ModeInput.gammaT
    split_ifs
    · exact gT0
    · rfl
  have adj : p.adjust M b' = b' := by
    unfold ModeInput.adjust
    rw [gT]
    exact if_neg (fun c => (truthy_iff_ne_zero isFin_float64Zero).1 c val_float64Zero)
  have be : b = b' := bq.1.trans adj
  have qe : q = p.out_x M L cs := bq.2
  have upsP : p.f.upsilonPerp = float64Zero := by
    have t : ¬ flt float64Zero p.f.upsilonPerp := by
      intro c
      rcases hf.upsilonPerp.1 c with h1 | h1
      · rw [pW] at h1
        exact (truthy_iff_ne_zero isFin_float64Zero).1 h1 val_float64Zero
      · rw [pO] at h1
        exact (truthy_iff_ne_zero isFin_float64Zero).1 h1 val_float64Zero
    have nn := hfnn p.f.upsilonPerp (by simp)
    refine eq_of_isFin_val nn.1 isFin_float64Zero ?_
    rw [val_float64Zero]
    refine le_antisymm (not_lt.1 fun c => t ?_) nn.2
    obtain ⟨z, hz, e⟩ := exists_finite_of_isFin nn.1
    rw [e] at c ⊢
    exact c
  -- numbers of the cell
  have eS := val_nonneg_of_admissible (hx.1 p.x.eS (by simp))
  have eG := val_nonneg_of_admissible (hx.1 p.x.eG (by simp))
  have eW := val_nonneg_of_admissible (hx.1 p.x.eW (by simp))
  have eO := val_nonneg_of_admissible (hx.1 p.x.eO (by simp))
  have ups := hfnn p.f.upsilon (by simp)
  have ellf := hfnn p.f.ell (by simp)
  have Lf := hfnn p.f.L (by simp)
  have go := hfnn p.f.gammaO (by simp)
  obtain ⟨hb1, hb2, hb3, hell, hLL⟩ := hf.positive
  have ell0 : 0 < p.f.ell.val := val_of_flt_zero ellf.1 hell
  have k9p := kappa9_props M L hL
  have k90 : (0 : ℝ) ≤ 3 / Real.sqrt 8 := div_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have kl : HasLower 0 (3 / Real.sqrt 8) (kappa9.num M L) := by
    unfold HasLower; rw [pow_zero, one_mul]; exact k9p.2
  have ev0 : (0 : FloatExpr).eval M L = float64Zero := toFloat_zero M
  have ev2 : (2 : FloatExpr).eval M L = .finite 2 NSOrbit.LapRnd219Aux1.isFloat64_two := by
    change toFloat M ((2 : ℕ) : ℝ) = _
    rw [Nat.cast_ofNat]
    exact roundRNVal_eq_self M NSOrbit.LapRnd219Aux1.isFloat64_two
  -- the long parts
  obtain ⟨hH0, hH1, hH2, hH3, -⟩ := NSOrbit.rnd_217.1 M L (some p.n) p.x hL hx long_in_range
  obtain ⟨hn0, hn1, hn2, hn3, -⟩ := longHExact_nonneg M (some p.n) p.x hx
  obtain ⟨S0, S1, S2, S3⟩ := long_small M L hL p.x hx (some p.n)
  obtain ⟨L0, L1, L2, L3, -⟩ := long_in_range
  set T := longHarmonicTerms (some p.n) p.x with hT
  have low0 : ∀ (X : FloatExpr) (z : ℝ), z ≤ (X.eval M L).val → HasLower 0 z (X.num M L) := by
    intro X z h
    unfold HasLower; rw [pow_zero, one_mul]; exact h
  have none0 := long_none M L p.x (some p.n) hx L0 L1 L2 L3 hH0 hH1 hH2 hH3
  have some1 := long_some M L p.x (some p.n)
  rw [← hT] at none0 some1
  -- the chosen weight `v_f`
  set w := freqW p with hw
  have eps := val_nonneg_of_admissible eps_a
  have δ0 : 0 ≤ δ := mul_nonneg (Nat.cast_nonneg _) eps.2
  obtain ⟨υf1, υf2⟩ : (δ ≠ 0 → 0 < υf) ∧ (δ = 0 → υf = 0) := ups_weight M L p eps_a ups_f
  -- the parts of the trees
  obtain ⟨r1, r2, r3⟩ := in_range
  have low_iff : (if p.low then p.f.gammaO else float64Zero).val = γo := by
    change _ = (if p.l.natAbs ≤ p.l_b then p.f.gammaO.val else 0)
    unfold ModeInput.low
    split_ifs
    · rfl
    · exact val_float64Zero
  set gO : Float64Val := if p.low then p.f.gammaO else float64Zero with hgO
  have gOf : gO.IsFin ∧ 0 ≤ gO.val ∧ (gO.val = 0 ∨ 2 ^ (-1022 : ℤ) ≤ gO.val) := by
    rw [hgO]
    split_ifs
    · exact ⟨go.1, go.2, gamma_o⟩
    · exact ⟨isFin_float64Zero, val_float64Zero.ge, Or.inl val_float64Zero⟩
  -- the three trees before the long parts
  set A1 := NSOrbit.Rnd3a.below (shadeDown p.a_omega.val) (2 * .held p.f.upsilon * .sq (.held p.x.eW)) with hA1
  set S1' := NSOrbit.Rnd3a.below (shadeDown p.a_s.val) (.held gO) with hS1
  set V1 := NSOrbit.Rnd3a.below (shadeDown p.a_v.val)
    (2 * .held p.f.upsilon * .sq (.held p.x.eO) + .held (p.upsF M L) * .sq w) with hV1
  set A2 := T.ifAnyOf (NSOrbit.Rnd3a.below A1 T.h2) A1 with hA2
  set V2 := T.ifAnyOf (NSOrbit.Rnd3a.below V1 T.h3) V1 with hV2
  have eO' : (p.mc M L cs).aOmega = A2 := rfl
  have eS' : (p.mc M L cs).aS = S1' := rfl
  have eV' : (p.mc M L cs).aV = V2 := rfl
  have tO : (p.mc M L cs).tailOmega = NSOrbit.Rnd3a.below A2 (.held p.x.eS + T.h0) := rfl
  have tS : (p.mc M L cs).tailS = NSOrbit.Rnd3a.below S1' ((kappa9 * .held p.x.eG + T.h1) * .held p.f.L) := rfl
  have tV : (p.mc M L cs).tailV = NSOrbit.Rnd3a.below V2 ((kappa9 * .held p.x.eG + T.h1) / .held p.f.ell) := rfl
  rw [tO] at r1
  rw [tS] at r2
  rw [tV] at r3
  -- the last `below` of `a_omega`
  have rh0 : T.h0.InRange M L := L0
  have rh1 : T.h1.InRange M L := L1
  -- `a_omega`: the last step
  have finer_o : A2.InRange M L ∧ ((NSOrbit.Rnd3a.below A2 (.held p.x.eS + T.h0)).eval M L).IsFin ∧
      (A2.eval M L).IsFin ∧
      ((NSOrbit.Rnd3a.below A2 (.held p.x.eS + T.h0)).eval M L).val ≤ (A2.eval M L).val - (p.x.eS.val + H.1) := by
    have rY : (FloatExpr.held p.x.eS + T.h0).InRange M L := r1.1.2.1.1
    have sm := small_add M (small_lit_admissible M (hx.1 p.x.eS (by simp))) (S0 rh0) rY.2.2
    have cnt := fe_add M L eS.2 hn0 (fe_held M L p.x.eS) (low0 _ _ hH0) rY
    have s := below_step M L r1 sm.2.1 sm.2.2.1 (by norm_num : 0 + 1 ≤ 5000) (add_nonneg eS.2 hn0)
      (by unfold HasLower at cnt; simpa [FloatExpr.num] using cnt)
    exact ⟨s.1, s.2.2.2.1, s.2.2.1, s.2.2.2.2⟩
  obtain ⟨rA2, fTo, fA2, lTo⟩ := finer_o
  -- `a_s`
  have gk : 0 ≤ g + H.2.1 := add_nonneg (mul_nonneg k90 eG.2) hn1
  have kg : (kappa9 * FloatExpr.held p.x.eG + T.h1).InRange M L →
      0 ≤ ((kappa9 * FloatExpr.held p.x.eG + T.h1).eval M L).val ∧
      HasLower 2 (g + H.2.1) ((kappa9 * FloatExpr.held p.x.eG + T.h1).num M L) := by
    intro r
    have c1 := fe_mul M L k90 eG.2 kl (fe_held M L p.x.eG) r.1
    have c2 := fe_add M L (mul_nonneg k90 eG.2) hn1 c1 (low0 _ _ hH1) r
    exact ⟨hasLower_nonneg gk c2, c2⟩
  have finer_s : S1'.InRange M L ∧ ((NSOrbit.Rnd3a.below S1' ((kappa9 * .held p.x.eG + T.h1) * .held p.f.L)).eval M L).IsFin
      ∧ (S1'.eval M L).IsFin ∧
      ((NSOrbit.Rnd3a.below S1' ((kappa9 * .held p.x.eG + T.h1) * .held p.f.L)).eval M L).val ≤
        (S1'.eval M L).val - (g + H.2.1) * Lc := by
    have rY : ((kappa9 * FloatExpr.held p.x.eG + T.h1) * .held p.f.L).InRange M L := r2.1.2.1.1
    have v0 := val_mul_nonneg M rY.2.2.1 (kg rY.1).1 Lf.2
    have sm := small_noted M rY.2.2 v0
    have cnt := fe_mul M L gk Lf.2 (kg rY.1).2 (fe_held M L p.f.L) rY
    have s := below_step M L r2 sm.2.1 sm.2.2.1 (by norm_num : 2 + 0 + 1 ≤ 5000) (mul_nonneg gk Lf.2) cnt
    exact ⟨s.1, s.2.2.2.1, s.2.2.1, s.2.2.2.2⟩
  obtain ⟨rS1, fTs, fS1, lTs⟩ := finer_s
  -- `a_v`
  have finer_v : V2.InRange M L ∧ ((NSOrbit.Rnd3a.below V2 ((kappa9 * .held p.x.eG + T.h1) / .held p.f.ell)).eval M L).IsFin
      ∧ (V2.eval M L).IsFin ∧
      ((NSOrbit.Rnd3a.below V2 ((kappa9 * .held p.x.eG + T.h1) / .held p.f.ell)).eval M L).val ≤
        (V2.eval M L).val - (g + H.2.1) / ℓ := by
    have rY : ((kappa9 * FloatExpr.held p.x.eG + T.h1) / .held p.f.ell).InRange M L := r3.1.2.1.1
    have qf : (M.div_rn ((kappa9 * FloatExpr.held p.x.eG + T.h1).eval M L) p.f.ell).IsFin := rY.2.2.1
    have v0 : 0 ≤ (((kappa9 * FloatExpr.held p.x.eG + T.h1) / .held p.f.ell).eval M L).val := by
      exact le_of_le_of_eq (NSOrbit.KitFloat.rn_nonneg M (div_nonneg (kg rY.1).1 ell0.le))
        (div_rn_val M (eval_isFin_of_inRange rY.1) ellf.1 qf).symm
    have sm := small_noted M rY.2.2 v0
    have cnt := fe_div M L gk ell0 (kg rY.1).2 rY
    have s := below_step M L r3 sm.2.1 sm.2.2.1 (by norm_num : 2 + 1 ≤ 5000) (div_nonneg gk ell0.le) cnt
    exact ⟨s.1, s.2.2.2.1, s.2.2.1, s.2.2.2.2⟩
  obtain ⟨rV2, fTv, fV2, lTv⟩ := finer_v
  -- the first step of `a_s`
  have first_s : (S1'.eval M L).val ≤ p.a_s.val - γo := by
    have s := below_step M L rS1 (k := 0) (base := gO.val) gOf.2.1 gOf.2.2 (Nat.zero_le _) gOf.2.1
      (by rw [pow_zero, one_mul]; exact le_rfl)
    have sh : ((shadeDown p.a_s.val).eval M L).val ≤ p.a_s.val := by
      have f := s.2.2.1
      rw [shade_eval] at f ⊢
      exact shade_le M weights.2.2.2.1 f
    have h := s.2.2.2.2
    rw [low_iff] at h
    linarith [show (S1'.eval M L).val ≤ ((shadeDown p.a_s.val).eval M L).val - γo from h]
  -- the first step of `a_omega`
  have m2 : ∀ v : Float64Val, Admissible M v → (2 * FloatExpr.held p.f.upsilon * .sq (.held v)).InRange M L →
      Small ((1 + u) * 10 ^ 300) ((2 * FloatExpr.held p.f.upsilon * .sq (.held v)).eval M L) ∧
      HasLower 12 (2 * υ * v.val ^ 2) ((2 * FloatExpr.held p.f.upsilon * .sq (.held v)).num M L) :=
    fun v hv r => two_sq_term M L hL ups hv r
  have a_first : A1.InRange M L → (A1.eval M L).IsFin ∧ (A1.eval M L).val ≤ p.a_omega.val - 2 * υ * p.x.eW.val ^ 2 := by
    intro r
    have rY : (2 * FloatExpr.held p.f.upsilon * .sq (.held p.x.eW)).InRange M L := r.1.2.1.1
    obtain ⟨sm, cnt⟩ := m2 p.x.eW (hx.1 p.x.eW (by simp)) rY
    have s := below_step M L r sm.2.1 sm.2.2.1 (by norm_num : 12 ≤ 5000)
      (mul_nonneg (mul_nonneg two_pos.le ups.2) (sq_nonneg _)) cnt
    have sh : ((shadeDown p.a_omega.val).eval M L).val ≤ p.a_omega.val := by
      have f := s.2.2.1
      rw [shade_eval] at f ⊢
      exact shade_le M weights.2.2.1 f
    exact ⟨s.2.2.2.1, by linarith [show (A1.eval M L).val ≤
      ((shadeDown p.a_omega.val).eval M L).val - 2 * υ * p.x.eW.val ^ 2 from s.2.2.2.2]⟩
  have a_second : (A2.eval M L).val ≤ p.a_omega.val - 2 * υ * p.x.eW.val ^ 2 - H.2.2.1 := by
    by_cases any : truthy (T.h0.eval M L) ∨ truthy (T.h1.eval M L) ∨ truthy (T.h2.eval M L) ∨
        truthy (T.h3.eval M L) ∨ truthy (T.h4.eval M L)
    · obtain ⟨e, r⟩ := some1 (NSOrbit.Rnd3a.below A1 T.h2) A1 any
      have rb := r rA2
      have sm := S2 L2
      have s := below_step M L rb sm.2.1 sm.2.2.1 (k := 0) (base := H.2.2.1) (Nat.zero_le _) hn2
        (by rw [pow_zero, one_mul]; exact hH2)
      rw [hA2, e]
      linarith [s.2.2.2.2, (a_first s.1).2]
    · obtain ⟨e, r, -, -, z, -⟩ := none0 (NSOrbit.Rnd3a.below A1 T.h2) A1 any
      rw [hA2, e, z, sub_zero]
      exact (a_first (r rA2)).2
  -- the frequency
  have freq : ∀ (rV : (2 * FloatExpr.held p.f.upsilon * .sq (.held p.x.eO) + .held (p.upsF M L) * .sq w).InRange M L),
      Small ((1 + u) * (2 * ((1 + u) * 10 ^ 300)))
        ((2 * FloatExpr.held p.f.upsilon * .sq (.held p.x.eO) + .held (p.upsF M L) * .sq w).eval M L) ∧
      HasLower 13 (2 * υ * p.x.eO.val ^ 2 + υf * δ ^ 2)
        ((2 * FloatExpr.held p.f.upsilon * .sq (.held p.x.eO) + .held (p.upsF M L) * .sq w).num M L) :=
    freq_sum M L hL p hx ups eps_a ups_f square
  have v_first : V1.InRange M L → (V1.eval M L).IsFin ∧
      (V1.eval M L).val ≤ p.a_v.val - 2 * υ * p.x.eO.val ^ 2 - υf * δ ^ 2 := by
    intro r
    have rY : (2 * FloatExpr.held p.f.upsilon * .sq (.held p.x.eO) + .held (p.upsF M L) * .sq w).InRange M L := r.1.2.1.1
    obtain ⟨sm, cnt⟩ := freq rY
    have s := below_step M L r sm.2.1 sm.2.2.1 (by norm_num : 13 ≤ 5000)
      (add_nonneg (mul_nonneg (mul_nonneg two_pos.le ups.2) (sq_nonneg _)) (mul_nonneg ups_f.2.1 (sq_nonneg δ))) cnt
    have sh : ((shadeDown p.a_v.val).eval M L).val ≤ p.a_v.val := by
      have f := s.2.2.1
      rw [shade_eval] at f ⊢
      exact shade_le M weights.2.2.2.2 f
    exact ⟨s.2.2.2.1, by linarith [show (V1.eval M L).val ≤ ((shadeDown p.a_v.val).eval M L).val -
      (2 * υ * p.x.eO.val ^ 2 + υf * δ ^ 2) from s.2.2.2.2]⟩
  have v_second : (V2.eval M L).val ≤ p.a_v.val - 2 * υ * p.x.eO.val ^ 2 - υf * δ ^ 2 - H.2.2.2.1 := by
    by_cases any : truthy (T.h0.eval M L) ∨ truthy (T.h1.eval M L) ∨ truthy (T.h2.eval M L) ∨
        truthy (T.h3.eval M L) ∨ truthy (T.h4.eval M L)
    · obtain ⟨e, r⟩ := some1 (NSOrbit.Rnd3a.below V1 T.h3) V1 any
      have rb := r rV2
      have sm := S3 L3
      have s := below_step M L rb sm.2.1 sm.2.2.1 (k := 0) (base := H.2.2.2.1) (Nat.zero_le _) hn3
        (by rw [pow_zero, one_mul]; exact hH3)
      rw [hV2, e]
      linarith [s.2.2.2.2, (v_first s.1).2]
    · obtain ⟨e, r, -, -, -, z⟩ := none0 (NSOrbit.Rnd3a.below V1 T.h3) V1 any
      rw [hV2, e, z, sub_zero]
      exact (v_first (r rV2)).2
  -- `x_om`, `x_s`, `x_v`, `ups`
  have xs := NSOrbit.rnd_217.2 M L cs p.eps_a (p.upsF M L) float64One float64One p.box p.x p.f p.low p.n p.nu
    ⟨p.e.val, p.e_omega.val, p.a_omega.val, p.a_s.val, p.a_v.val⟩ [] hL hx ⟨pS, pG, pW, pO, pX⟩ hf hfnn eps.1 eps.2
    ups_f.1 ups_f.2.1 isFin_float64One (show (0 : ℝ) < 1 from one_pos) isFin_float64One
    (show (0 : ℝ) < 1 from one_pos) (by simp) (by simp) lir
  have X := xs in_range_x.1 in_range_x.2.1 in_range_x.2.2.1 in_range_x.2.2.2
  simp only [offAdded, if_true, List.map_nil, List.sum_nil, add_zero, List.length_nil, Nat.cast_zero] at X
  obtain ⟨X1, X2, X3, X4⟩ := X
  -- the extras are 0
  have extras : y.extra = (float64Zero, float64Zero) :=
    extras_zero M L hL cs p ⟨pS, pG, pW, pO⟩ upsP gT0 box hf
  -- assembly
  obtain ⟨rO, rS, rV⟩ := And.intro r1 (And.intro r2 r3)
  have yo : y.a_omega = (NSOrbit.Rnd3a.below A2 (.held p.x.eS + T.h0)).eval M L := rfl
  have ys : y.a_s = (NSOrbit.Rnd3a.below S1' ((kappa9 * .held p.x.eG + T.h1) * .held p.f.L)).eval M L := rfl
  have yv : y.a_v = (NSOrbit.Rnd3a.below V2 ((kappa9 * .held p.x.eG + T.h1) / .held p.f.ell)).eval M L := rfl
  have qo : q.a_om = A2.eval M L := by rw [qe]; rfl
  have qs : q.a_s = S1'.eval M L := by rw [qe]; rfl
  have qv : q.a_v = V2.eval M L := by rw [qe]; rfl
  have qx : q.x_om = (p.mc M L cs).xOm.eval M L ∧ q.x_s = (p.mc M L cs).xS.eval M L ∧
      q.x_v = (p.mc M L cs).xV.eval M L ∧ q.ups = (p.mc M L cs).ups.eval M L := by
    rw [qe]; exact ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨⟨be ▸ hb', rfl, by change some p.ell = some p.f.ell; rw [elle], rfl, extras⟩, ⟨υf1, υf2⟩,
    ⟨shade_nonneg M weights.1 energies.1, shade_nonneg M weights.2.1 energies.2, yo ▸ fTo, ys ▸ fTs, yv ▸ fTv⟩,
    ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [yo]; linarith
  · rw [ys]; linarith
  · rw [yv]; linarith
  · rw [yo, qo]; exact lTo
  · rw [ys, qs]; exact lTs
  · rw [yv, qv]; exact lTv
  · rw [qo, qs, qv, qx.1, qx.2.1, qx.2.2.1, qx.2.2.2]
    exact ⟨fA2, fS1, fV2, eval_isFin_of_inRange in_range_x.1, eval_isFin_of_inRange in_range_x.2.1,
      eval_isFin_of_inRange in_range_x.2.2.1, eval_isFin_of_inRange in_range_x.2.2.2⟩
  · rw [qo]; exact a_second
  · rw [qs]; exact first_s
  · rw [qv]; exact v_second
  · rw [qx.1, qx.2.1, qx.2.2.1, qx.2.2.2]
    refine ⟨X1, X2, X3, ?_⟩
    have h := le_trans (le_add_of_nonneg_right (le_of_eq (_root_.zero_div float64One.val).symm)) X4
    refine le_trans (le_of_eq ?_) h
    by_cases c : p.l.natAbs ≤ p.l_b ∧ p.f.upsilonB.val ≠ 0
    · have c' : p.low ∧ p.f.upsilonB.val ≠ 0 := c
      rw [if_pos c, if_pos c']
    · have c' : ¬ (p.low ∧ p.f.upsilonB.val ≠ 0) := c
      rw [if_neg c, if_neg c']

/-! #### Conclusion 3: what the result depends on -/

/-- `l` enters only by the test `|l| <= l_b`, once the run of `l` is given. -/
theorem RemainderCharges.mode_charges.on_l (M : ArithModel) (L : ArithLibsV5) (cs : Bool) (p : ModeInput) (l' : ℤ)
    (same : l'.natAbs ≤ p.l_b ↔ p.l.natAbs ≤ p.l_b) :
    RemainderCharges.mode_charges M L cs { p with l := l' } = RemainderCharges.mode_charges M L cs p := by
  classical
  have e : (l'.natAbs ≤ p.l_b) = (p.l.natAbs ≤ p.l_b) := propext same
  unfold RemainderCharges.mode_charges ModeInput.tail ModeInput.out_x ModeInput.adjust ModeInput.gammaT
    ModeInput.mc ModeInput.upsF ModeInput.nu ModeInput.low
  simp only [e]
  congr!

/-- The table of `tail_budgets` sees `k` only by `|k|`. -/
private lemma tail_budgets_neg (M : ArithModel) (L : ArithLibsV5) (cs : Bool) (t : TailInput) :
    tail_budgets M L cs { t with k := -t.k } = tail_budgets M L cs t := by
  obtain ⟨box, k, Q, e, eω, aω, aS, aV, C, lp, ell, sh, ex⟩ := t
  rcases k with (_ | m) | m <;> rfl

/-- `nu` of line 316 is taken from the two blocks that `block_run` returns; it covers every block between them. -/
theorem RemainderCharges.mode_charges.nu_run (r0 r1 l' n : ℤ) (h : l' ∈ Set.uIcc r0 r1) :
    (2 * l' - n).natAbs ≤ modeNu [r0, r1] n := by
  have e : modeNu [r0, r1] n = max (2 * r0 - n).natAbs (max (2 * r1 - n).natAbs 0) := rfl
  rw [e]
  rcases Set.mem_uIcc.1 h with h | h <;> omega

private lemma modeNu_mirror (run run' : List ℤ) (negated : run'.Perm (run.map Neg.neg)) (n : ℤ) :
    modeNu run' (-n) = modeNu run n := by
  have e : ((fun x : ℤ => (2 * x - -n).natAbs) ∘ Neg.neg) = fun x => (2 * x - n).natAbs := by
    funext x
    simp only [Function.comp]
    rw [← Int.natAbs_neg]
    congr 1
    ring
  unfold modeNu
  rw [(negated.map _).foldr_eq 0, List.map_map, e]

private lemma longTerms_neg (n : ℤ) (x : CellBounds) :
    longHarmonicTerms (some (-n)) x = longHarmonicTerms (some n) x := by
  classical
  have h : ∀ y : LongPart, longHigh (some (-n)) y = longHigh (some n) y := by
    intro y
    refine propext ?_
    simp [longHigh]
  have f : ∀ y : LongPart, longF (some (-n)) y = longF (some n) y := by
    intro y
    unfold longF
    simp only [h y, reduceCtorEq, if_false]
  have g : ∀ y : LongPart, longU (some (-n)) y = longU (some n) y := by
    intro y
    unfold longU
    simp only [h y]
  unfold longHarmonicTerms
  simp only [f, g, h]

/-- At `(-n, -l)` the run holds the negative blocks, and the result is the same. `run_of` returns `(-r0, -r1)` for
`l < 0` against `(r0, r1)` for `l > 0` (`cells/leaf_setup.py:196-209`); for `l = 0` it returns `(-r1, r1)`, the same two
blocks in the other order. -/
theorem RemainderCharges.mode_charges.mirror (M : ArithModel) (L : ArithLibsV5) (cs : Bool) (p : ModeInput)
    (run' : List ℤ) (negated : run'.Perm (p.run.map Neg.neg)) :
    RemainderCharges.mode_charges M L cs { p with n := -p.n, l := -p.l, run := run' } =
      RemainderCharges.mode_charges M L cs p := by
  classical
  set q : ModeInput := { p with n := -p.n, l := -p.l, run := run' } with hq
  have nu : q.nu = p.nu := modeNu_mirror p.run run' negated p.n
  have low : q.low = p.low := by
    change ((-p.l).natAbs ≤ p.l_b) = (p.l.natAbs ≤ p.l_b)
    rw [Int.natAbs_neg]
  have ups : q.upsF M L = p.upsF M L := by
    unfold ModeInput.upsF
    rw [nu]
    change (upsilonFreq p.eps_a p.upsilon_cap p.frequency_share p.tau p.box p.nu ((-p.n).natAbs * p.m)).eval M L = _
    rw [Int.natAbs_neg]
  have modes : ∀ (low : Prop) (nu : ℕ) (w : Float64Val) (v : ModeWeights),
      modeCharges cs p.eps_a p.box p.x p.f low (-p.n) nu w v =
        modeCharges cs p.eps_a p.box p.x p.f low p.n nu w v := by
    intro low nu w v
    unfold modeCharges
    simp only [longTerms_neg]
  have mc : q.mc M L cs = p.mc M L cs := by
    unfold ModeInput.mc
    rw [nu, ups]
    change (haveI := Classical.propDecidable q.low
      modeCharges cs p.eps_a p.box p.x p.f q.low (-p.n) p.nu (p.upsF M L)
        ⟨p.e.val, p.e_omega.val, p.a_omega.val, p.a_s.val, p.a_v.val⟩) = _
    rw [modes]
    simp only [low]
  have tail : q.tail M L cs = { p.tail M L cs with k := -(p.tail M L cs).k } := by
    unfold ModeInput.tail
    rw [mc]
    have k : (-p.n) * (p.m : ℤ) = -(p.n * p.m) := neg_mul _ _
    change ({ box := p.box, k := (-p.n) * (p.m : ℤ), .. } : TailInput) = _
    rw [k]
  have out : q.out_x M L cs = p.out_x M L cs := by
    unfold ModeInput.out_x
    rw [mc]
  have adj : ∀ b, q.adjust M b = p.adjust M b := by
    intro b
    unfold ModeInput.adjust ModeInput.gammaT
    simp only [low]
    rfl
  unfold RemainderCharges.mode_charges
  rw [tail, tail_budgets_neg, out]
  simp only [adj]
  rfl

/-! #### `field_constants`, `_row_numbers`, `long_harmonic_terms` -/

private lemma one_admissible (M : ArithModel) : Admissible M float64One ∧ flt float64Zero float64One := by
  have big : (10 : ℝ) ^ 100 ≤ 2 ^ (333 : ℤ) := by
    rw [zpow_ofNat, show (333 : ℕ) = 111 * 3 from rfl, pow_mul]; norm_num
  have low : (1 : ℝ) / 10 ^ 100 ≤ 2 ^ (-1 : ℤ) := by
    rw [show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num]
    exact one_div_le_one_div_of_le two_pos
      (le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (show 1 ≤ 100 by norm_num)))
  obtain ⟨a, -⟩ := rnd_le M (x := 1 / 10 ^ 100) (e := -1) (by positivity) low (by norm_num) (by norm_num)
  obtain ⟨b, bv⟩ := rnd_le M (x := 10 ^ 100) (e := 333) (by positivity) big (by norm_num) (by norm_num)
  have two : (2 : ℝ) ≤ (toFloat M (10 ^ 100)).val := by
    rw [bv]
    exact le_rn_of_le M NSOrbit.KitFloat.isFloat64_two.1
      (le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (show 1 ≤ 100 by norm_num)))
  refine ⟨Or.inr ⟨?_, ?_⟩, show (0 : ℝ) < 1 from one_pos⟩
  · have h := a.2.2
    rw [show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num] at h
    obtain ⟨x, hx, e⟩ := exists_finite_of_isFin a.1
    rw [e] at h ⊢
    change x < 1
    change x ≤ 1 / 2 at h
    linarith
  · obtain ⟨x, hx, e⟩ := exists_finite_of_isFin b.1
    rw [e] at two ⊢
    change 1 < x
    change 2 ≤ x at two
    linarith

/-- `long_harmonic_terms`: a cell with one long part (all its bounds and weights 1) passes the tests. -/
theorem RemainderCharges.long_harmonic_terms.exists_example : ∃ (M : ArithModel) (L : ArithLibsV5) (x : CellBounds),
    OutsideFactsV5 M L ∧ x.Tested M ∧ x.hi.length ≤ 1 ∧ x.hi ≠ [] := by
  obtain ⟨M, L, hL⟩ := NSOrbit.outside_v5_witness
  refine ⟨M, L, { zx with hi := [⟨0, float64One, float64One, float64One, float64One, float64One, float64One,
    float64One⟩] }, hL, ⟨(zx_tested M).1, fun y hy => ?_⟩, le_rfl, List.cons_ne_nil _ _⟩
  obtain rfl := List.mem_singleton.1 hy
  obtain ⟨a, p⟩ := one_admissible M
  constructor
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact a
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> exact p

/-- `_row_numbers`: `eps_a = 1` passes the test. -/
theorem RemainderCharges._row_numbers.exists_example :
    ∃ (M : ArithModel) (_ : ArithLibsV5) (eps_a : Float64Val), Admissible M eps_a ∧ eps_a.val = 1 := by
  obtain ⟨M, L, -⟩ := NSOrbit.outside_v5_witness
  exact ⟨M, L, float64One, (one_admissible M).1, val_float64One⟩

private lemma Z_watched (M : ArithModel) (L : ArithLibsV5) {X : FloatExpr} (h : Z M L X) : Watched M (X.eval M L) := by
  have m : M.mul_rn (X.eval M L) (UP M) = float64Zero := by
    rw [h.2]; exact mul_rn_zero_left M (UP_val M).1
  refine ⟨by rw [m]; exact isFin_float64Zero, ?_⟩
  rw [m]
  have n := (noted_zero M (P := False) id).2.1
  exact n

/-- `field_constants`: there are a model, a library and arguments that satisfy all the hypotheses. -/
theorem RemainderCharges.field_constants.exists_example : ∃ (M : ArithModel) (L : ArithLibsV5) (x : CellBounds) (C : FieldConstants),
    ((C.lam.IsFin ∧ 0 ≤ C.lam.val) ∧ (C.g0.IsFin ∧ 0 ≤ C.g0.val) ∧ (C.gPrime.IsFin ∧ 0 ≤ C.gPrime.val)) ∧
    x.Tested M ∧ x.NoPerp ∧ x.hi.length ≤ 1 ∧
    (Watched M ((NSOrbit.Rnd3a.upward (.held C.lam + (.held x.eS + .held x.pS))
        + pySum false (x.hi.map fun y => .held y.eS)).eval M L) ∧
      Watched M ((FloatExpr.held C.g0 + (.held x.eG + .held x.pG)).eval M L) ∧
      Watched M ((NSOrbit.Rnd3a.upward (.held C.gPrime + 2 * (.held x.eG + .held x.pG))
        + pySum false (x.hi.map fun y => .held y.eG)).eval M L)) ∧
    ∃ out, out ∈ RemainderCharges.field_constants M L false x ∅ ∅ ∅ ∅ C := by
  obtain ⟨M, L, hL⟩ := NSOrbit.outside_v5_witness
  have zh := Z_held M L float64Zero rfl
  have z0 := Z_zero M L
  have two : (2 : FloatExpr).InRange M L ∧ ((2 : FloatExpr).eval M L).IsFin := by
    have h : (toFloat M ((2 : ℕ) : ℝ)).IsFin := lit_fin M _ (by norm_num)
    exact ⟨h, h⟩
  have zz := Z_add zh zh
  have s : Z M L (pySum false (zx.hi.map fun y => .held y.eS)) := z0
  have s' : Z M L (pySum false (zx.hi.map fun y => .held y.eG)) := z0
  have zero : float64Zero.IsFin ∧ 0 ≤ float64Zero.val := ⟨isFin_float64Zero, val_float64Zero.ge⟩
  refine ⟨M, L, zx, ⟨float64Zero, float64Zero, float64Zero, float64Zero⟩, ⟨zero, zero, zero⟩, zx_tested M,
    ⟨rfl, rfl, rfl, rfl, rfl⟩, Nat.zero_le _, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact Z_watched M L (Z_add (Z_upward (Z_add zh zz)) s)
  · exact Z_watched M L (Z_add zh zz)
  · exact Z_watched M L (Z_add (Z_upward (Z_add zh (Z_mul_right zz two.1 two.2))) s')
  · exact RemainderCharges.field_constants.exists_result M L false zx ∅ ∅ ∅ ∅ _
      ⟨Finset.empty_subset _, Finset.disjoint_empty_left _, by simp⟩

/-! #### `mode_charges`

The mode `(0, 0)` of a cell with `r = (0, 1)`, `z = (0, 1)`, `Q = 1`, all bounds, fields, shares and weights of the
errors 0, `e = 1`, `ell = L = 1`. `tail_budgets` finds room, so the call returns budgets. -/

private def Within (p q : ℤ) (v : Float64Val) : Prop := v.IsFin ∧ (2 : ℝ) ^ p ≤ v.val ∧ v.val ≤ 2 ^ q

private lemma Within.upto {p q : ℤ} {v : Float64Val} (h : Within p q v) : Upto q v :=
  ⟨h.1, le_trans (zpow_nonneg zero_le_two _) h.2.1, h.2.2⟩

private lemma rnd_within (M : ArithModel) {x : ℝ} {p q : ℤ} (h1 : (2 : ℝ) ^ p ≤ x) (h2 : x ≤ 2 ^ q)
    (hp : -1074 ≤ p ∧ p ≤ 1023) (hq : -1074 ≤ q ∧ q ≤ 1023) : Within p q (toFloat M x) := by
  obtain ⟨a, av⟩ := rnd_le M (le_trans (zpow_nonneg zero_le_two _) h1) h2 hq.1 hq.2
  refine ⟨a.1, ?_, a.2.2⟩
  rw [av]
  exact le_rn_of_le M (NSOrbit.KitFloat.isFloat64_zpow hp.1 hp.2).1 h1

private lemma within_mul (M : ArithModel) {a b : Float64Val} {p q r s : ℤ} (ha : Within p q a) (hb : Within r s b)
    (h1 : -1074 ≤ p + r ∧ p + r ≤ 1023) (h2 : -1074 ≤ q + s ∧ q + s ≤ 1023) :
    Within (p + r) (q + s) (M.mul_rn a b) := by
  rw [mul_rn_finite M ha.1 hb.1]
  exact rnd_within M (prod_ge ha.2.1 hb.2.1) (prod_le hb.upto.2.1 ha.2.2 hb.2.2) h1 h2

private lemma upto_add (M : ArithModel) {a b : Float64Val} {e : ℤ} (ha : Upto e a) (hb : Upto e b)
    (h : -1075 ≤ e ∧ e ≤ 1022) : Upto (e + 1) (M.add_rn a b) := by
  rw [add_rn_finite M ha.1 hb.1]
  refine (rnd_le M (add_nonneg ha.2.1 hb.2.1) ?_ (by omega) (by omega)).1
  rw [zpow_add_one₀ (two_ne_zero)]
  linarith [ha.2.2, hb.2.2]

private lemma upto_div (M : ArithModel) {a b : Float64Val} {e : ℤ} (ha : Upto e a) (hb : b.IsFin) (b1 : 1 ≤ b.val)
    (h : -1074 ≤ e ∧ e ≤ 1023) : Upto e (M.div_rn a b) := by
  have b0 : 0 < b.val := lt_of_lt_of_le one_pos b1
  rw [div_rn_finite M ha.1 hb b0.ne']
  exact (rnd_le M (div_nonneg ha.2.1 b0.le) ((div_le_self ha.2.1 b1).trans ha.2.2) h.1 h.2).1

private lemma upto_pyMax {a b : Float64Val} {e : ℤ} (ha : Upto e a) (hb : Upto e b) : Upto e (pyMax a b) := by
  have m := cells.budgets.pyMax_fin ha.1 hb.1
  refine ⟨m.1, ?_, ?_⟩
  · rw [m.2]; exact ha.2.1.trans (le_max_left _ _)
  · rw [m.2]; exact max_le ha.2.2 hb.2.2

private lemma upto_zero (e : ℤ) : Upto e float64Zero :=
  ⟨isFin_float64Zero, val_float64Zero.ge, by rw [val_float64Zero]; exact zpow_nonneg zero_le_two _⟩

private lemma abs_zero_float : float64Zero.abs = float64Zero :=
  eq_of_isFin_val (NSOrbit.KitFloat.isFin_abs_iff.2 isFin_float64Zero) isFin_float64Zero
    (by rw [NSOrbit.KitFloat.val_abs, val_float64Zero, abs_zero])

private lemma sub_zero_rn (M : ArithModel) {a : Float64Val} (ha : a.IsFin) : M.sub_rn a float64Zero = a := by
  have h : IsFloat64 (a.val - float64Zero.val) := by
    rw [val_float64Zero, sub_zero]; exact NSOrbit.KitFloat.isFloat64_val ha
  rw [sub_rn_finite M ha isFin_float64Zero, roundRNVal_eq_self M h]
  exact eq_of_isFin_val trivial ha (show a.val - float64Zero.val = a.val by rw [val_float64Zero, sub_zero])

private lemma one_mul_rn (M : ArithModel) {a : Float64Val} (ha : a.IsFin) : M.mul_rn float64One a = a := by
  have h : IsFloat64 (float64One.val * a.val) := by
    rw [val_float64One, one_mul]; exact NSOrbit.KitFloat.isFloat64_val ha
  rw [mul_rn_of_exact M isFin_float64One ha h]
  exact eq_of_isFin_val trivial ha (show float64One.val * a.val = a.val by rw [val_float64One, one_mul])

private def ex_box : CellBox := ⟨float64Zero, float64One, float64Zero, float64One⟩

private lemma ex_radial : radialFactors ex_box = (float64One, float64One) := by
  unfold radialFactors
  exact if_neg (fun c => c rfl)

private noncomputable def ex_tail (e : Float64Val) : TailInput :=
  ⟨ex_box, 0, 1, e, float64Zero, float64Zero, float64Zero, float64Zero,
   ⟨float64Zero, float64Zero, float64Zero, float64Zero⟩, float64Zero, some float64One, fun _ => float64Zero,
   (float64Zero, float64Zero)⟩

/-- `tail_budgets` returns a table for these arguments. -/
private lemma ex_budgets (M : ArithModel) (L : ArithLibsV5) (hL : OutsideFactsV5 M L) {se : Float64Val}
    (hse : Within (-1) 0 se) : ∃ t, some t ∈ tail_budgets M L false (ex_tail se) := by
  classical
  set p := ex_tail se with hp
  have rn : p.r_near = float64One := by
    change (radialFactors ex_box).1 = _
    rw [ex_radial]
  have rf : p.r_far = float64One := by
    change (radialFactors ex_box).2 = _
    rw [ex_radial]
  have dr : p.dr M = float64One := sub_zero_rn M isFin_float64One
  have dz : p.dz M = float64One := sub_zero_rn M isFin_float64One
  -- the square of 1
  have s : Within (-1) 1 (sqr M L float64One) := by
    have lib := hL.out10_lib_funcs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pySite 1 2 (Or.inr (by norm_num))
      (by norm_num)
    rw [one_zpow] at lib
    have err := lib.2.1 (by rw [abs_one]; exact zpow_le_one_of_nonpos₀ one_le_two (by norm_num))
      (by rw [abs_one]; exact one_le_omegaMax)
    rw [abs_one] at err
    obtain ⟨e1, e2⟩ := abs_le.1 err
    have small : 8 * u ≤ 1 / 2 := by unfold u; norm_num
    exact rnd_within M (x := L.powIntHost pySite 1 2) (p := -1) (q := 1)
      (by rw [show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num]; linarith) (by rw [zpow_one]; linarith)
      (by norm_num) (by norm_num)
  -- the whole numbers and the eigenvalues
  have nat : ∀ N : ℕ, 8 ≤ N → N ≤ 32 → Within 3 5 (lit M ((N : ℕ) : ℝ)) := by
    intro N a b
    exact rnd_within M (by rw [show (2 : ℝ) ^ (3 : ℤ) = 8 by norm_num]; exact_mod_cast a)
      (by rw [show (2 : ℝ) ^ (5 : ℤ) = 32 by norm_num]; exact_mod_cast b) (by norm_num) (by norm_num)
  have numr : ∀ j ∈ [2, 1], Within 3 5 (p.num_r M j) := by
    intro j hj
    have r1 : ¬ truthy p.box.r1 := fun c => c rfl
    unfold TailInput.num_r
    simp only [if_neg r1]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl
    · exact nat _ (by norm_num) (by norm_num)
    · exact nat _ (by norm_num) (by norm_num)
  have numz : ∀ j ∈ [2, 1], Within 3 5 (TailInput.num_z M j) := by
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl
    · exact nat _ (by norm_num) (by norm_num)
    · exact nat _ (by norm_num) (by norm_num)
  have quot : ∀ a : Float64Val, Within 3 5 a → Within 2 6 (M.div_rn a (sqr M L float64One)) := by
    intro a ha
    have s0 : 0 < (sqr M L float64One).val := lt_of_lt_of_le (zpow_pos two_pos _) s.2.1
    have s1 := s.2.1
    have s2 := s.2.2
    rw [show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num] at s1
    rw [zpow_one] at s2
    have a1 := ha.2.1
    have a2 := ha.2.2
    rw [show (2 : ℝ) ^ (3 : ℤ) = 8 by norm_num] at a1
    rw [show (2 : ℝ) ^ (5 : ℤ) = 32 by norm_num] at a2
    rw [div_rn_finite M ha.1 s.1 s0.ne']
    refine rnd_within M ?_ ?_ (by norm_num) (by norm_num)
    · rw [show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num, le_div_iff₀ s0]; linarith
    · rw [show (2 : ℝ) ^ (6 : ℤ) = 64 by norm_num, div_le_iff₀ s0]; linarith
  have eig : ∀ j ∈ [2, 1], Within 2 6 (p.eig_r M L j) ∧ Within 2 6 (p.eig_z M L j) := by
    intro j hj
    unfold TailInput.eig_r TailInput.eig_z
    rw [dr, dz]
    exact ⟨quot _ (numr j hj), quot _ (numz j hj)⟩
  have low : ∀ j ∈ [2, 1], Within 2 6 (pyMin (p.eig_r M L j) (p.eig_z M L j)) := by
    intro j hj
    obtain ⟨a, b⟩ := eig j hj
    have m := cells.budgets.pyMin_fin a.1 b.1
    refine ⟨m.1, ?_, ?_⟩
    · rw [m.2]; exact le_min a.2.1 b.2.1
    · rw [m.2]; exact (min_le_left _ _).trans a.2.2
  have ln : Within 2 6 (p.low_next M L) := low 2 (by simp)
  have lo : Within 2 6 (p.low_own M L) := low 1 (by simp)
  have mu : Within 2 6 (p.mu M L) := by
    unfold TailInput.mu
    rw [rn, one_mul_rn M ln.1]
    exact ln
  have nk : ∀ d : ℤ, 0 ≤ d → p.k_term M d = float64Zero := by
    intro d d0
    have n : p.num_k M d = float64Zero := by
      have e : ((max (((0 : ℤ).natAbs : ℤ) - d) 0) ^ 2 : ℤ) = 0 := by
        rw [Int.natAbs_zero, Nat.cast_zero, zero_sub, max_eq_right (neg_nonpos.2 d0)]
        rfl
      change lit M ((((max (((0 : ℤ).natAbs : ℤ) - d) 0) ^ 2 : ℤ)) : ℝ) = float64Zero
      rw [e, Int.cast_zero]
      exact roundRNVal_eq_self M NSOrbit.KitFloat.isFloat64_zero
    unfold TailInput.k_term
    rw [n]
    exact zero_div M (b := float64One) isFin_float64One (show (1 : ℝ) ≠ 0 from one_ne_zero)
  obtain ⟨Df, Dlo, Dhi⟩ := DOWN_bounds M
  have down : Within (-1) 0 (DOWN M) := by
    refine ⟨Df, le_trans ?_ Dlo, Dhi.trans ?_⟩
    · rw [show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num]; unfold u; norm_num
    · rw [zpow_zero]; unfold u; norm_num
  have times : ∀ a : Float64Val, Within 2 6 a → Within 1 6 (M.mul_rn a (DOWN M)) := fun a ha =>
    within_mul M ha down (by norm_num) (by norm_num)
  have La : Within 1 6 (p.Lambda M L) := by
    unfold TailInput.Lambda
    rw [nk 2 (by norm_num), add_zero_rn M mu.1]
    exact times _ mu
  have Lo : Within 1 6 (p.Lambda_omega M L) := by
    unfold TailInput.Lambda_omega
    rw [nk 1 (by norm_num), add_zero_rn M mu.1]
    exact times _ mu
  have Lv : Within 1 6 (p.Lambda_v M L) := times _ lo
  have Lv1 : 1 ≤ (p.Lambda_v M L).val := le_trans (one_le_zpow₀ one_le_two (by norm_num)) Lv.2.1
  have len : p.length M L = float64One := if_pos (show truthy float64One from one_ne_zero)
  -- the fields are 0
  have z1 : M.mul_rn float64One float64Zero = float64Zero := mul_rn_zero_right M isFin_float64One
  have zz : M.add_rn float64Zero float64Zero = float64Zero := add_rn_zero_zero M
  have subz : M.sub_rn float64Zero float64Zero = float64Zero := sub_zero_rn M isFin_float64Zero
  have gt : p.g_total M = float64Zero := zz
  have half : (lit M (1 / 2)).IsFin :=
    (small_const M (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).1
  have hk : p.half_kappa M = float64Zero := mul_rn_zero_right M half
  have kg : p.kg M = float64Zero := by
    unfold TailInput.kg
    rw [hk, gt]
    exact mul_rn_zero_left M isFin_float64Zero
  have tv : p.t_v M L = float64Zero := by
    unfold TailInput.t_v
    rw [kg, len]
    exact zero_div M (b := float64One) isFin_float64One (show (1 : ℝ) ≠ 0 from one_ne_zero)
  have ts : p.t_s M L = float64Zero := by
    unfold TailInput.t_s
    rw [kg, len]
    exact mul_rn_zero_left M isFin_float64One
  have cv : p.c_v M L = float64Zero := by
    unfold TailInput.c_v
    rw [tv]
    exact subz
  have co : p.c_om M = float64Zero := subz
  have cs : p.c_s M L = float64Zero := by
    unfold TailInput.c_s
    rw [ts]
    exact subz
  have mods : p.moduli M = float64Zero := by
    change M.add_rn (M.add_rn (M.add_rn float64Zero.abs float64Zero.abs) float64Zero.abs) float64Zero.abs = _
    rw [abs_zero_float, zz, zz, zz]
  have allow : p.allowance M = float64Zero := by
    unfold TailInput.allowance
    rw [rf, mods, z1]
    exact mul_rn_zero_left M
      (small_const M (x := 1 / 10 ^ 13) (by positivity)
        (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))).1
  -- `raise_`
  set tiny : Float64Val := lit M (1 / 10 ^ 300) with htiny
  have tU : Upto (-996) tiny := by
    have h : (1 : ℝ) / 10 ^ 300 ≤ 2 ^ (-996 : ℤ) := by
      rw [zpow_neg, one_div]
      have p : (2 : ℝ) ^ (996 : ℕ) ≤ 10 ^ (300 : ℕ) := by
        rw [show (996 : ℕ) = 166 * 6 from rfl, show (300 : ℕ) = 50 * 6 from rfl, pow_mul, pow_mul]
        exact pow_le_pow_left₀ (by positivity) (by norm_num) 6
      exact inv_anti₀ (zpow_pos two_pos _) (by rw [zpow_ofNat]; exact p)
    exact (rnd_le M (x := 1 / 10 ^ 300) (by positivity) h (by norm_num) (by norm_num)).1
  have c12 : Upto 0 (lit M (1 / 10 ^ 12)) :=
    small_const M (by positivity) (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))
  have r0 : raise_ M float64Zero = tiny := by
    unfold raise_
    rw [abs_zero_float, mul_rn_zero_right M c12.1, zz]
    exact zero_add_rn M tU.1
  have rU : ∀ (a : Float64Val) (e : ℤ), Upto e a → -996 ≤ e → e ≤ 0 → Upto (e + 2) (raise_ M a) := by
    intro a e ha e1 e2
    have ab : a.abs = a := eq_of_isFin_val (NSOrbit.KitFloat.isFin_abs_iff.2 ha.1) ha.1
      (by rw [NSOrbit.KitFloat.val_abs, abs_of_nonneg ha.2.1])
    unfold raise_
    rw [ab]
    obtain ⟨m, -⟩ := mul_step M c12 ha (by omega) (by omega)
    rw [zero_add] at m
    have a1 := upto_add M ha m (by omega)
    have a2 := upto_add M a1 (tU.mono (by omega)) (by omega)
    rw [show e + 1 + 1 = e + 2 by ring] at a2
    exact a2
  have av : p.A_v M L = tiny := by
    unfold TailInput.A_v
    rw [rn, rf, cv, z1, allow]
    have m : pyMax float64Zero float64Zero = float64Zero := ite_self _
    rw [m, r0]
    exact add_zero_rn M tU.1
  have ao : p.A_omega M = tiny := by
    unfold TailInput.A_omega
    rw [rn, rf, co, z1, allow]
    have m : pyMax float64Zero float64Zero = float64Zero := ite_self _
    rw [m, r0]
    exact add_zero_rn M tU.1
  have as' : p.A_s M L = tiny := by
    unfold TailInput.A_s
    rw [rn, rf, cs, allow]
    have n : M.mul_rn float64One.neg float64Zero = float64Zero :=
      mul_rn_zero_right M (NSOrbit.KitFloat.isFin_neg_iff.2 isFin_float64One)
    have m : pyMax float64Zero float64Zero = float64Zero := ite_self _
    rw [n, m, r0]
    exact add_zero_rn M tU.1
  have qom : p.q_om M L = float64Zero := mul_rn_zero_left M Lo.1
  have ta : p.T_arg M L = tiny := by
    unfold TailInput.T_arg
    rw [ao, qom]
    exact sub_zero_rn M tU.1
  have TU : Upto (-996) (p.T M L) := by
    unfold TailInput.T
    rw [ta]
    exact upto_pyMax (upto_zero _) tU
  have two : Upto 1 (lit M 2) :=
    (rnd_le M (x := 2) (e := 1) zero_le_two (by rw [zpow_one]) (by norm_num) (by norm_num)).1
  have tT : Upto (-995) (p.two_T M L) := (mul_step M two TU (by norm_num) (by norm_num)).1
  have als : Upto (-992) (p.alpha_s M L) := by
    have a := upto_add M (tU.mono (show (-996 : ℤ) ≤ -995 by norm_num)) tT (by norm_num)
    unfold TailInput.alpha_s
    rw [as']
    change Upto (-992) (raise_ M (M.add_rn (M.add_rn tiny (p.two_T M L)) float64Zero))
    rw [add_zero_rn M a.1]
    exact rU _ _ a (by norm_num) (by norm_num)
  have alv : Upto (-994) (p.alpha_v M L) := by
    unfold TailInput.alpha_v
    rw [av]
    change Upto (-994) (raise_ M (M.add_rn tiny float64Zero))
    rw [add_zero_rn M tU.1]
    exact rU _ _ tU le_rfl (by norm_num)
  -- the room
  have E : Within 0 6 (p.E M L) := within_mul M hse La (by norm_num) (by norm_num)
  have qr : Upto (-994) (p.q_room M L) :=
    upto_div M (upto_pyMax alv (upto_zero _)) Lv.1 Lv1 (by norm_num)
  have small : ∀ a : Float64Val, ∀ e : ℤ, Upto e a → e ≤ -2 → 0 ≤ a.val ∧ a.val ≤ 1 / 4 := by
    intro a e ha le
    refine ⟨ha.2.1, (ha.mono le).2.2.trans (le_of_eq ?_)⟩
    norm_num
  have E1 := E.2.1
  have E2 := E.2.2
  rw [zpow_zero] at E1
  rw [show (2 : ℝ) ^ (6 : ℤ) = 64 by norm_num] at E2
  have D1 : Within (-1) 6 (M.sub_rn (p.E M L) (p.alpha_s M L)) := by
    obtain ⟨a0, a4⟩ := small _ _ als (by norm_num)
    rw [sub_rn_finite M E.1 als.1]
    refine rnd_within M ?_ ?_ (by norm_num) (by norm_num)
    · rw [show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num]; linarith
    · rw [show (2 : ℝ) ^ (6 : ℤ) = 64 by norm_num]; linarith
  have D : Within (-2) 6 (p.D M L) := by
    obtain ⟨a0, a4⟩ := small _ _ qr (by norm_num)
    have d1 := D1.2.1
    have d2 := D1.2.2
    rw [show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num] at d1
    rw [show (2 : ℝ) ^ (6 : ℤ) = 64 by norm_num] at d2
    unfold TailInput.D
    rw [sub_rn_finite M D1.1 qr.1]
    refine rnd_within M ?_ ?_ (by norm_num) (by norm_num)
    · rw [show (2 : ℝ) ^ (-2 : ℤ) = 1 / 4 by norm_num]; linarith
    · rw [show (2 : ℝ) ^ (6 : ℤ) = 64 by norm_num]; linarith
  have shr : Within (-1) 0 (TailInput.shrink M) := by
    have one : lit M 1 = float64One := roundRNVal_eq_self M NSOrbit.KitFloat.isFloat64_one
    have h : (1 : ℝ) / 10 ^ 9 ≤ 2 ^ (-29 : ℤ) := by
      rw [zpow_neg, one_div]
      exact inv_anti₀ (zpow_pos two_pos _) (by norm_num)
    have c := (rnd_le M (x := 1 / 10 ^ 9) (by positivity) h (by norm_num) (by norm_num)).1
    obtain ⟨a0, a4⟩ := small _ _ c (by norm_num)
    unfold TailInput.shrink
    rw [one, sub_rn_finite M isFin_float64One (show (lit M (1 / 10 ^ 9)).IsFin from c.1), val_float64One]
    change Within (-1) 0 (toFloat M (1 - (toFloat M (1 / 10 ^ 9)).val))
    refine rnd_within M ?_ ?_ (by norm_num) (by norm_num)
    · rw [show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num]; linarith
    · rw [zpow_zero]; linarith
  have room : Within (-3) 6 (p.room M L) := within_mul M D shr (by norm_num) (by norm_num)
  have room0 : 0 < (p.room M L).val := lt_of_lt_of_le (zpow_pos two_pos _) room.2.1
  -- the shares are 0
  have nh : p.neg_half M L = float64Zero := by
    have m : pyMax (p.alpha_v M L).neg float64Zero = float64Zero := by
      have nf : (p.alpha_v M L).neg.IsFin := NSOrbit.KitFloat.isFin_neg_iff.2 alv.1
      have h := cells.budgets.pyMax_fin nf isFin_float64Zero
      refine eq_of_isFin_val h.1 isFin_float64Zero ?_
      rw [h.2, NSOrbit.KitFloat.val_neg, val_float64Zero]
      exact max_eq_right (neg_nonpos.2 alv.2.1)
    unfold TailInput.neg_half
    rw [m]
    have t : (lit M 2).val = 2 := by
      rw [show lit M 2 = .finite 2 NSOrbit.KitFloat.isFloat64_two from
        roundRNVal_eq_self M NSOrbit.KitFloat.isFloat64_two]
      rfl
    exact zero_div M two.1 (by rw [t]; exact two_ne_zero)
  have pp : p.positive_part M L = float64Zero := by
    unfold TailInput.positive_part
    rw [nh]
    exact mul_rn_zero_left M Df
  have sh : ∀ i, p.share M L i = float64Zero := fun _ => mul_rn_zero_left M room.1
  have shv : ∀ i, p.share_v M L i = float64Zero := by
    intro i
    unfold TailInput.share_v
    rw [sh i]
    exact mul_rn_zero_left M Lv.1
  have vs : p.v_sum M L = p.alpha_v M L := by
    unfold TailInput.v_sum TailInput.beta_v TailInput.lambda_v
    rw [shv 2, shv 3, shv 5, pp, zz, add_zero_rn M alv.1, add_zero_rn M alv.1, add_zero_rn M alv.1]
  have avk : Upto (-992) (p.a_v_K M L) := by
    unfold TailInput.a_v_K
    rw [vs]
    exact rU _ _ (upto_pyMax alv (upto_zero _)) (by norm_num) (by norm_num)
  have qav : Upto (-992) (p.q_av M L) := upto_div M avk Lv.1 Lv1 (by norm_num)
  have mar : Upto (-30) (p.margin M L) := by
    have h : (1 : ℝ) / 10 ^ 11 ≤ 2 ^ (-36 : ℤ) := by
      rw [zpow_neg, one_div]
      exact inv_anti₀ (zpow_pos two_pos _) (by norm_num)
    have c : Upto (-36) (lit M (1 / 10 ^ 11)) :=
      (rnd_le M (x := 1 / 10 ^ 11) (by positivity) h (by norm_num) (by norm_num)).1
    exact (mul_step M c room.upto (by norm_num) (by norm_num)).1
  have rhs : Upto (-29) (p.rhs M L) := by
    have a := upto_add M als qav (by norm_num)
    unfold TailInput.rhs
    rw [sh 0, sh 1, sh 4, add_zero_rn M als.1, add_zero_rn M als.1, add_zero_rn M als.1]
    exact upto_add M (a.mono (show (-992 + 1 : ℤ) ≤ -30 by norm_num)) mar (by norm_num)
  -- the four tests
  have ne : ∀ a : Float64Val, a.IsFin → a ≠ .nan := by
    intro a f e
    rw [e] at f
    exact f
  have sum : p.share_sum M L false = float64Zero := by
    have e : (List.ofFn p.shares).map FloatExpr.held = List.replicate 6 (FloatExpr.held float64Zero) := rfl
    have z : (0 : FloatExpr).eval M L = float64Zero := toFloat_zero M
    unfold TailInput.share_sum
    rw [e]
    change M.add_rn (M.add_rn (M.add_rn (M.add_rn (M.add_rn (M.add_rn ((0 : FloatExpr).eval M L) float64Zero)
      float64Zero) float64Zero) float64Zero) float64Zero) float64Zero = float64Zero
    rw [z, zz, zz, zz, zz, zz, zz]
  have flt_of : ∀ a b : Float64Val, a.IsFin → b.IsFin → a.val < b.val → flt a b := by
    intro a b fa fb h
    obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin fa
    obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin fb
    exact h
  have t1 : ∀ j ∈ [p.Q + 1, p.Q], p.eig_r M L j ≠ .nan ∧ p.eig_z M L j ≠ .nan := by
    intro j hj
    have h := eig j hj
    exact ⟨ne _ h.1.1, ne _ h.2.1⟩
  have t2 : p.T_arg M L ≠ .nan := ne _ (by rw [ta]; exact tU.1)
  have t3 : fle (p.share_sum M L false) (M.add_rn (lit M 1) (lit M (1 / 10 ^ 15))) := by
    have one : lit M 1 = float64One := roundRNVal_eq_self M NSOrbit.KitFloat.isFloat64_one
    have c : Upto 0 (lit M (1 / 10 ^ 15)) :=
      small_const M (by positivity) (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))
    have v : Within 0 1 (M.add_rn (lit M 1) (lit M (1 / 10 ^ 15))) := by
      have h := c.2.2
      rw [zpow_zero] at h
      rw [one, add_rn_finite M isFin_float64One c.1, val_float64One]
      refine rnd_within M ?_ ?_ (by norm_num) (by norm_num)
      · rw [zpow_zero]; linarith [c.2.1]
      · rw [zpow_one]; linarith
    refine Or.inl (flt_of _ _ (by rw [sum]; exact isFin_float64Zero) v.1 ?_)
    rw [sum, val_float64Zero]
    exact lt_of_lt_of_le (zpow_pos two_pos _) v.2.1
  have t4 : flt float64Zero (p.room M L) :=
    flt_of _ _ isFin_float64Zero room.1 (by rw [val_float64Zero]; exact room0)
  have t5 : fle (p.rhs M L) (p.E M L) := by
    refine Or.inl (flt_of _ _ rhs.1 E.1 (lt_of_le_of_lt rhs.2.2 (lt_of_lt_of_le ?_ E1)))
    exact zpow_lt_one_of_neg₀ one_lt_two (by norm_num)
  refine ⟨p.table M L, ?_⟩
  unfold tail_budgets
  refine ⟨(), t1, (), t2, (), t3, ?_⟩
  rw [if_pos t4]
  exact ⟨(), t5, rfl⟩

private lemma Z_abs {M : ArithModel} {L : ArithLibsV5} {a : FloatExpr} (ha : Z M L a) : Z M L (.absv a) :=
  ⟨ha.1, by change (a.eval M L).abs = _; rw [ha.2]; exact abs_zero_float⟩

private lemma Z_below {M : ArithModel} {L : ArithLibsV5} {a b : FloatExpr} (ha : Z M L a) (hb : Z M L b) :
    Z M L (NSOrbit.Rnd3a.below a b) := by
  have c : (toFloat M ((OfScientific.ofScientific 1 true 13 : ℚ) : ℝ)).IsFin := lit_fin M _ (by norm_num)
  exact Z_sub (Z_sub ha (Z_mul_left hb (UP_inRange M L).1 (UP_inRange M L).2))
    (Z_mul_right (Z_add (Z_abs ha) (Z_abs hb)) c c)

private lemma Z_shade (M : ArithModel) (L : ArithLibsV5) {x : ℝ} (hx : x = 0) : Z M L (shadeDown x) := by
  subst hx
  have l : Z M L (.lit 0) := by
    have h : toFloat M 0 = float64Zero := roundRNVal_eq_self M NSOrbit.KitFloat.isFloat64_zero
    refine ⟨?_, h⟩
    change (toFloat M 0).IsFin
    rw [h]
    exact isFin_float64Zero
  have c : (toFloat M ((OfScientific.ofScientific 1 true 15 : ℚ) : ℝ)).IsFin := lit_fin M _ (by norm_num)
  exact Z_sub l (Z_mul_right (Z_abs l) c c)

private lemma Z_ifAny {M : ArithModel} {L : ArithLibsV5} (a : FloatExpr) {b : FloatExpr} (hb : Z M L b) :
    Z M L ((⟨0, 0, 0, 0, 0⟩ : LongTerms).ifAnyOf a b) := by
  have z0 := Z_zero M L
  exact Z_ifNonzero z0 (Z_ifNonzero z0 (Z_ifNonzero z0 (Z_ifNonzero z0 (Z_ifNonzero z0 hb))))

private lemma Z_sq' (M : ArithModel) (L : ArithLibsV5) (hL : OutsideFactsV5 M L) {a : FloatExpr} (ha : Z M L a) :
    Z M L (.sq a) := by
  have e : (FloatExpr.sq a).eval M L = float64Zero := by
    change libValue M _ (a.eval M L) = _
    rw [ha.2]
    exact sq_zero M L hL
  refine ⟨⟨ha.1, ?_⟩, e⟩
  change Noted M ((FloatExpr.sq a).eval M L) _
  rw [e]
  refine noted_zero M (fun h => h ?_)
  rw [ha.2, val_float64Zero]

private noncomputable def ex_mode : ModeInput where
  n := 0
  l := 0
  m := 1
  l_b := 0
  Q := 1
  box := ex_box
  e := float64One
  e_omega := float64Zero
  a_omega := float64Zero
  a_s := float64Zero
  a_v := float64Zero
  C := ⟨float64Zero, float64Zero, float64Zero, float64Zero⟩
  lambda_prime := float64Zero
  ell := float64One
  shares := fun _ => float64Zero
  tau := float64One
  run := [0, 0]
  eps_a := float64Zero
  upsilon_cap := float64One
  frequency_share := float64One
  x := zx
  f := zf

/-- `mode_charges`: there are a model, a library and arguments that satisfy all the hypotheses of its contract at once,
with a call that returns budgets. -/
theorem RemainderCharges.mode_charges.exists_example : ∃ (M : ArithModel) (L : ArithLibsV5) (p : ModeInput) (b : TailTable) (q : ModeX), OutsideFactsV5 M L ∧
    ChargeInput M p.x p.f ∧ (p.f.gammaO.val = 0 ∨ 2 ^ (-1022 : ℤ) ≤ p.f.gammaO.val) ∧ Admissible M p.eps_a ∧
    (p.e.IsFin ∧ p.e_omega.IsFin ∧ p.a_omega.IsFin ∧ p.a_s.IsFin ∧ p.a_v.IsFin) ∧
    (0 ≤ p.e.val ∧ 0 ≤ p.e_omega.val) ∧
    ((p.upsF M L).IsFin ∧ 0 ≤ (p.upsF M L).val ∧ (p.nu ≠ 0 → p.eps_a.val ≠ 0 → (p.upsF M L).val ≠ 0)) ∧
    p.box.r2.IsFin ∧
    ((2 * mathPi * .lit (p.nu : ℝ) * eps1 p.eps_a * NSOrbit.Rnd3a.UP).eval M L).val ^ 2 ≤ omegaMax ∧
    Rnd3aB.longHInRange M L (some p.n) p.x ∧
    ((p.mc M L false).tailOmega.InRange M L ∧ (p.mc M L false).tailS.InRange M L ∧
      (p.mc M L false).tailV.InRange M L) ∧
    ((p.mc M L false).xOm.InRange M L ∧ (p.mc M L false).xS.InRange M L ∧ (p.mc M L false).xV.InRange M L ∧
      (p.mc M L false).ups.InRange M L) ∧
    some (b, q) ∈ RemainderCharges.mode_charges M L false p := by
  classical
  obtain ⟨M, L, hL⟩ := NSOrbit.outside_v5_witness
  have z0 := Z_zero M L
  have zh := Z_held M L float64Zero rfl
  have one : (FloatExpr.held float64One).InRange M L ∧ ((FloatExpr.held float64One).eval M L).IsFin ∧
      ((FloatExpr.held float64One).eval M L).val ≠ 0 :=
    ⟨isFin_float64One, isFin_float64One, show (1 : ℝ) ≠ 0 from one_ne_zero⟩
  have two : (2 : FloatExpr).InRange M L ∧ ((2 : FloatExpr).eval M L).IsFin := by
    have h : (toFloat M ((2 : ℕ) : ℝ)).IsFin := lit_fin M _ (by norm_num)
    exact ⟨h, h⟩
  have k := kappa9_inRange M L hL
  have kg : Z M L (kappa9 * FloatExpr.held float64Zero) := Z_mul_right zh k.1 k.2.1
  -- `2 pi` and `eps_1`
  have tp := two_pi_eval M L
  have pir : mathPi.InRange M L := lit_fin M piDouble (by unfold piDouble; rw [abs_of_nonneg (by positivity)]; norm_num)
  have tpr : (2 * mathPi).InRange M L := by
    refine ⟨two.1, pir, ?_⟩
    change Noted M ((2 * mathPi).eval M L) _
    refine noted_small M tp.1 ?_ ?_
    · rw [tp.2]; unfold piDouble; norm_num
    · rw [tp.2]; unfold piDouble; norm_num
  have tp0 : ((2 * mathPi).eval M L).val ≠ 0 := (two_pi_pos M L).1.ne'
  have e1 : Z M L (eps1 float64Zero) := Z_upward (Z_div zh tpr tp.1 tp0)
  have e1f : ((eps1 float64Zero).eval M L).IsFin := by rw [e1.2]; exact isFin_float64Zero
  have freq : Z M L (2 * mathPi * .lit ((0 : ℕ) : ℝ) * eps1 float64Zero * NSOrbit.Rnd3a.UP) :=
    Z_mul_left (Z_mul_left (Z_mul_right z0 tpr tp.1) e1.1 e1f) (UP_inRange M L).1 (UP_inRange M L).2
  -- the chosen weight is 0
  have upsF : ex_mode.upsF M L = float64Zero := by
    have z : (0 : FloatExpr).eval M L = float64Zero := toFloat_zero M
    have nz : ¬ truthy float64Zero := fun c => c rfl
    change (if truthy ((0 : FloatExpr).eval M L) then _ else (0 : FloatExpr).eval M L) = float64Zero
    rw [z, if_neg nz]
  have tail0 : ∀ v : Float64Val, v = float64Zero → Z M L (.held v) := fun v h => Z_held M L v h
  have sqv : Z M L (.sq (.held float64Zero)) := Z_sq M L hL
  have m2 : Z M L (2 * FloatExpr.held float64Zero * .sq (.held float64Zero)) :=
    Z_mul_left (Z_mul_right zh two.1 two.2) sqv.1 (by rw [sqv.2]; exact isFin_float64Zero)
  have sqf := Z_sq' M L hL freq
  have vsum : Z M L (2 * FloatExpr.held float64Zero * .sq (.held float64Zero)
      + .held (ex_mode.upsF M L) * .sq (2 * mathPi * .lit ((0 : ℕ) : ℝ) * eps1 float64Zero * NSOrbit.Rnd3a.UP)) :=
    Z_add m2 (Z_mul_left (tail0 _ upsF) sqf.1 (by rw [sqf.2]; exact isFin_float64Zero))
  have sv : float64Zero.val = 0 := val_float64Zero
  -- the trees
  have a1 := Z_below (Z_shade M L sv) m2
  have s1 := Z_below (Z_shade M L sv) (tail0 (if ex_mode.low then zf.gammaO else float64Zero)
    (by split_ifs <;> rfl))
  have v1 := Z_below (Z_shade M L sv) vsum
  have a2 := Z_ifAny (NSOrbit.Rnd3a.below (NSOrbit.Rnd3a.below (shadeDown float64Zero.val)
    (2 * .held float64Zero * .sq (.held float64Zero))) 0) a1
  have v2 := Z_ifAny (NSOrbit.Rnd3a.below (NSOrbit.Rnd3a.below (shadeDown float64Zero.val)
    (2 * FloatExpr.held float64Zero * .sq (.held float64Zero)
      + .held (ex_mode.upsF M L) * .sq (2 * mathPi * .lit ((0 : ℕ) : ℝ) * eps1 float64Zero * NSOrbit.Rnd3a.UP))) 0) v1
  have kg0 : Z M L (kappa9 * FloatExpr.held float64Zero + 0) := Z_add kg z0
  have tO : Z M L (ex_mode.mc M L false).tailOmega := Z_below a2 (Z_add zh z0)
  have tS : Z M L (ex_mode.mc M L false).tailS := Z_below s1 (Z_mul_left kg0 one.1 one.2.1)
  have tV : Z M L (ex_mode.mc M L false).tailV := Z_below v2 (Z_div kg0 one.1 one.2.1 one.2.2)
  have aO : Z M L (ex_mode.mc M L false).aOmega := a2
  have aS : Z M L (ex_mode.mc M L false).aS := s1
  have aV : Z M L (ex_mode.mc M L false).aV := v2
  have l1 : (FloatExpr.held float64One + .held float64One).InRange M L ∧
      ((FloatExpr.held float64One + .held float64One).eval M L).IsFin := by
    have f : (M.add_rn float64One float64One).IsFin := by
      have h : IsFloat64 (float64One.val + float64One.val) := by
        rw [val_float64One, show (1 : ℝ) + 1 = 2 by norm_num]; exact NSOrbit.KitFloat.isFloat64_two
      rw [add_rn_of_exact M isFin_float64One isFin_float64One h]
      trivial
    exact ⟨⟨one.1, one.1, f⟩, f⟩
  have xo : Z M L (NSOrbit.Rnd3a.upward (2 * .held float64Zero + .held float64One * .held float64Zero)) :=
    Z_upward (Z_add (Z_mul_right zh two.1 two.2) (Z_mul_right zh one.1 one.2.1))
  have xs : Z M L (NSOrbit.Rnd3a.upward (kappa9 * .held float64Zero * (.held float64One + .held float64One)
      + kappa9 * .held float64Zero * .held float64One)) :=
    Z_upward (Z_add (Z_mul_left kg l1.1 l1.2) (Z_mul_left kg one.1 one.2.1))
  have xv : Z M L (NSOrbit.Rnd3a.upward (2 * (kappa9 * .held float64Zero) / .held float64One
      + kappa9 * .held float64Zero * .held float64One)) :=
    Z_upward (Z_add (Z_div (Z_mul_right kg two.1 two.2) one.1 one.2.1 one.2.2) (Z_mul_left kg one.1 one.2.1))
  have xO : Z M L (ex_mode.mc M L false).xOm := Z_ifAny _ xo
  have xS : Z M L (ex_mode.mc M L false).xS := Z_ifAny _ xs
  have xV : Z M L (ex_mode.mc M L false).xV := Z_ifAny _ xv
  have nz : ¬ truthy float64Zero := fun c => c rfl
  have fl : ([float64Zero, float64Zero, ex_mode.upsF M L, if ex_mode.low then zf.upsilonB else float64Zero].filter
      fun v => decide (truthy v)) = [] := by
    have b : (if ex_mode.low then zf.upsilonB else float64Zero) = float64Zero := by split_ifs <;> rfl
    rw [upsF, b]
    simp [nz]
  have ups0 : Z M L (NSOrbit.Rnd3a.upward (pySum false
      (([float64Zero, float64Zero, ex_mode.upsF M L, if ex_mode.low then zf.upsilonB else float64Zero].filter
        fun v => decide (truthy v)).map fun v => 1 / FloatExpr.held v))) := by
    rw [fl]
    exact Z_upward z0
  have uP : Z M L (ex_mode.mc M L false).ups := Z_ifAny _ ups0
  -- the extras
  have tperp : ∀ X : FloatExpr, Z M L X → Z M L (NSOrbit.Rnd3a.upward X) := fun X h => Z_upward h
  have w0 := m2
  have t1 : Z M L (tailPerp zx zf).1 := Z_upward (Z_add (Z_div zh one.1 one.2.1 one.2.2) w0)
  have t2 : Z M L (tailPerp zx zf).2.1 := Z_upward (Z_div kg one.1 one.2.1 one.2.2)
  have t3 : Z M L (tailPerp zx zf).2.2 := Z_upward (Z_add (Z_div kg one.1 one.2.1 one.2.2) w0)
  have r2 : (FloatExpr.held (radialFactors ex_box).2).InRange M L ∧
      ((FloatExpr.held (radialFactors ex_box).2).eval M L).IsFin := by
    rw [ex_radial]
    exact ⟨one.1, one.2.1⟩
  have eS : Z M L (ex_mode.mc M L false).extraS :=
    Z_upward (Z_add (Z_mul_right (Z_add (Z_mul_right t1 two.1 two.2) t2) r2.1 r2.2)
      (tail0 (if ex_mode.low then zf.gammaT else float64Zero) (by split_ifs <;> rfl)))
  have eV : Z M L (ex_mode.mc M L false).extraV := Z_upward (Z_mul_right t3 r2.1 r2.2)
  -- the call of `tail_budgets`
  have se : Within (-1) 0 (cells.leaf_setup.shade_down M float64One.val) := by
    have l1 : lit M float64One.val = float64One := roundRNVal_eq_self M NSOrbit.KitFloat.isFloat64_one
    have h : (1 : ℝ) / 10 ^ 15 ≤ 2 ^ (-49 : ℤ) := by
      rw [zpow_neg, one_div]
      exact inv_anti₀ (zpow_pos two_pos _) (by norm_num)
    have c : Upto (-49) (lit M (1 / 10 ^ 15)) :=
      (rnd_le M (x := 1 / 10 ^ 15) (by positivity) h (by norm_num) (by norm_num)).1
    have ab : float64One.abs = float64One := eq_of_isFin_val (NSOrbit.KitFloat.isFin_abs_iff.2 isFin_float64One)
      isFin_float64One (by rw [NSOrbit.KitFloat.val_abs, val_float64One, abs_one])
    have one1 : Upto 0 float64One := ⟨isFin_float64One, show (0 : ℝ) ≤ 1 from zero_le_one,
      show (1 : ℝ) ≤ 2 ^ (0 : ℤ) by rw [zpow_zero]⟩
    have m := (mul_step M c one1 (by norm_num) (by norm_num)).1
    have m4 : (M.mul_rn (lit M (1 / 10 ^ 15)) float64One).val ≤ 1 / 4 :=
      (m.mono (show (-49 + 0 : ℤ) ≤ -2 by norm_num)).2.2.trans (le_of_eq (by norm_num))
    have m0 := m.2.1
    unfold cells.leaf_setup.shade_down
    rw [l1, ab, sub_rn_finite M isFin_float64One m.1, val_float64One]
    refine rnd_within M ?_ ?_ (by norm_num) (by norm_num)
    · rw [show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num]; linarith
    · rw [zpow_zero]; linarith
  obtain ⟨b, hb⟩ := ex_budgets M L hL se
  have tail : ex_mode.tail M L false = ex_tail (cells.leaf_setup.shade_down M float64One.val) := by
    have zo : cells.leaf_setup.shade_down M float64Zero.val = float64Zero := by
      have c : (lit M float64Zero.val).IsFin := lit_of_fin M isFin_float64Zero
      exact (cells.leaf_setup.shade_down.contract M float64Zero.val c (Or.inr (Or.inl sv))).2.2.1 sv
    unfold ModeInput.tail
    rw [tO.2, tS.2, tV.2, eS.2, eV.2]
    change (⟨ex_box, (0 : ℤ) * ((1 : ℕ) : ℤ), 1, cells.leaf_setup.shade_down M float64One.val,
      cells.leaf_setup.shade_down M float64Zero.val, float64Zero, float64Zero, float64Zero, _, float64Zero,
      some float64One, _, (float64Zero, float64Zero)⟩ : TailInput) = _
    rw [zo, zero_mul]
    rfl
  have adj : ex_mode.adjust M b = b := by
    have g : ex_mode.gammaT = float64Zero := by
      unfold ModeInput.gammaT
      split_ifs <;> rfl
    unfold ModeInput.adjust
    rw [g]
    exact if_neg nz
  refine ⟨M, L, ex_mode, b, ex_mode.out_x M L false, hL, z_input M, Or.inl val_float64Zero, Or.inl rfl,
    ⟨isFin_float64One, isFin_float64Zero, isFin_float64Zero, isFin_float64Zero, isFin_float64Zero⟩,
    ⟨show (0 : ℝ) ≤ 1 from zero_le_one, val_float64Zero.ge⟩,
    ⟨by rw [upsF]; exact isFin_float64Zero, by rw [upsF, val_float64Zero], fun h => absurd rfl h⟩,
    isFin_float64One, ?_, ⟨z0.1, z0.1, z0.1, z0.1, z0.1⟩, ⟨tO.1, tS.1, tV.1⟩, ⟨xO.1, xS.1, xV.1, uP.1⟩, ?_⟩
  · change ((2 * mathPi * .lit ((0 : ℕ) : ℝ) * eps1 float64Zero * NSOrbit.Rnd3a.UP).eval M L).val ^ 2 ≤ omegaMax
    rw [freq.2, val_float64Zero, zero_pow two_ne_zero]
    exact omegaMax_nonneg
  · unfold RemainderCharges.mode_charges
    refine ⟨(), ⟨rfl, fun c => by cases c⟩, some b, by rw [tail]; exact hb, ?_⟩
    change some (b, ex_mode.out_x M L false) = some (ex_mode.adjust M b, ex_mode.out_x M L false)
    rw [adj]

end cells.charges
