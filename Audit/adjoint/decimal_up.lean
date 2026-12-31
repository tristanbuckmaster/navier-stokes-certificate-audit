import Audit.defect.defect
import Audit.Common.Sum

/-!
# The last step of `_decimal_up`, for `adjoint/adjoint_stage.py` and `adjoint/norms_stage.py`

Both files have a function `_decimal_up` whose last line is `Fraction('%.17e' % (v * (1 + 1e-14) + 1e-300))`. Here is
that line once.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace adjoint.decimal_up

/-- `v * (1 + 1e-14) + 1e-300` in doubles. -/
noncomputable def raised (M : ArithModel) (v : Float64Val) : Float64Val :=
  M.add_rn (M.mul_rn v (M.add_rn (lit M 1) (lit M (1 / 10 ^ 14)))) (lit M (1 / 10 ^ 300))

/-- The `%.17e` text of `raised` read as an exact fraction. The text `inf` or `nan` gives no result. -/
def written (M : ArithModel) (v : Float64Val) : Prog ℚ := do
  let t ← defect.defect.format17e (raised M v)
  Prog.any fun D => t = some D

private lemma eta_le_u2 : etaMin ≤ u ^ 2 := by
  have e : u ^ 2 = (2 : ℝ) ^ (-106 : ℤ) := by
    rw [u_eq, ← zpow_natCast, ← zpow_mul]; norm_num
  rw [e, etaMin_eq]
  exact zpow_le_zpow_right₀ one_le_two (by norm_num)

lemma eta_tiny : etaMin ≤ 1 / 10 ^ 300 / 1000 := by
  have h : etaMin ≤ (2 : ℝ) ^ (-1010 : ℤ) := by
    rw [etaMin_eq]; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
  have p : (10 : ℝ) ^ 303 ≤ 2 ^ 1010 :=
    calc (10 : ℝ) ^ 303 = (10 ^ 3) ^ 101 := by rw [← pow_mul]
      _ ≤ (2 ^ 10) ^ 101 := pow_le_pow_left₀ (by positivity) (by norm_num) _
      _ = 2 ^ 1010 := by rw [← pow_mul]
  have e : (1 : ℝ) / 10 ^ 300 / 1000 = 1 / 10 ^ 303 := by
    rw [show (303 : ℕ) = 300 + 3 from rfl, pow_add, div_div, show (10 : ℝ) ^ 3 = 1000 by norm_num1]
  have z : (2 : ℝ) ^ (-1010 : ℤ) = 1 / 2 ^ 1010 := by
    rw [show (-1010 : ℤ) = -((1010 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, one_div]
  rw [e]
  rw [z] at h
  refine le_trans h (one_div_le_one_div_of_le (pow_pos (by norm_num) _) p)

private lemma small_pos : (0 : ℝ) < 1 / 10 ^ 300 := one_div_pos.2 (pow_pos (by norm_num) _)

private lemma small_one : (1 : ℝ) / 10 ^ 300 ≤ 1 := by
  rw [div_le_one (pow_pos (by norm_num) _)]
  exact one_le_pow₀ (by norm_num)

private lemma small_le_omega {x : ℝ} (h : |x| ≤ (2 : ℝ) ^ (1023 : ℤ)) : |x| ≤ omegaMax :=
  h.trans (two_zpow_le_omegaMax le_rfl)

private lemma two_le : (2 : ℝ) ≤ (2 : ℝ) ^ (1023 : ℤ) := by
  have h : (2 : ℝ) ^ (1 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
  simpa using h

/-- The factor held for `1 + 1e-14`, and the summand held for `1e-300`. -/
lemma constants (M : ArithModel) :
    (M.add_rn (lit M 1) (lit M (1 / 10 ^ 14))).IsFin ∧
    1 + 88 * u ≤ (M.add_rn (lit M 1) (lit M (1 / 10 ^ 14))).val ∧
    (M.add_rn (lit M 1) (lit M (1 / 10 ^ 14))).val ≤ 2 ∧
    (lit M (1 / 10 ^ 300)).IsFin ∧ 1 / 10 ^ 300 / 2 ≤ (lit M (1 / 10 ^ 300)).val ∧
    (lit M (1 / 10 ^ 300)).val ≤ 1 := by
  have T0 := small_pos
  have T1 := small_one
  have t := eta_tiny
  generalize (1 : ℝ) / 10 ^ 300 = T at T0 T1 t ⊢
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  have u2 := eta_le_u2
  have om := one_le_omegaMax
  have small : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → (lit M x).IsFin ∧ (lit M x).val = M.rn x ∧ 0 ≤ M.rn x ∧ M.rn x ≤ 1 := by
    intro x x0 x1
    have h : |x| ≤ omegaMax := by rw [abs_of_nonneg x0]; exact x1.trans om
    have l := lit_val M h
    refine ⟨l.1, l.2, rn_nonneg M x0, ?_⟩
    have one : IsFloat64Unbounded (1 : ℝ) := by simpa using isFloat64Unbounded_zpow (e := 0) (by norm_num)
    exact (le_abs_self _).trans (abs_rn_le_of_abs_le M one (by rwa [abs_of_nonneg x0]))
  obtain ⟨f1, v1, -, -⟩ := small 1 zero_le_one le_rfl
  have one : M.rn 1 = 1 := rn_one M
  obtain ⟨f2, v2, p2, l2⟩ := small (1 / 10 ^ 14) (by norm_num) (by norm_num)
  obtain ⟨f3, v3, -, l3⟩ := small T T0.le T1
  have low : 90 * u ≤ M.rn (1 / 10 ^ 14) := by
    have h := rn_ge M (x := 1 / 10 ^ 14) (by norm_num)
    have : u ^ 2 ≤ u / 2 ^ 20 := by rw [u_eq]; norm_num
    have : 90 * u + u / 2 ^ 20 ≤ (1 - u) * (1 / 10 ^ 14) := by rw [u_eq]; norm_num
    linarith
  have sum : |(lit M 1).val + (lit M (1 / 10 ^ 14)).val| ≤ omegaMax := by
    rw [v1, v2, one]
    refine small_le_omega (le_trans ?_ two_le)
    rw [abs_of_nonneg (by linarith)]; linarith
  have fin : (M.add_rn (lit M 1) (lit M (1 / 10 ^ 14))).IsFin :=
    (add_rn_isFin_iff M).2 ⟨f1, f2, abs_rn_le_omegaMax M sum⟩
  have val : (M.add_rn (lit M 1) (lit M (1 / 10 ^ 14))).val = M.rn (1 + M.rn (1 / 10 ^ 14)) := by
    rw [add_rn_val M fin, v1, v2, one]
  refine ⟨fin, ?_, ?_, f3, ?_, by rw [v3]; exact l3⟩
  · rw [val]
    have h := rn_ge_of_normal M (x := 1 + M.rn (1 / 10 ^ 14)) (by
      have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (0 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
      rw [zpow_zero] at this; linarith)
    have a : 1 + 88 * u ≤ (1 - u) * (1 + 90 * u) := by rw [u_eq]; norm_num
    have b := mul_le_mul_of_nonneg_left (show 1 + 90 * u ≤ 1 + M.rn (1 / 10 ^ 14) by linarith)
      (one_sub_u_nonneg)
    linarith
  · rw [val]
    have two : IsFloat64Unbounded (2 : ℝ) := by simpa using isFloat64Unbounded_zpow (e := 1) (by norm_num)
    refine (le_abs_self _).trans (abs_rn_le_of_abs_le M two ?_)
    rw [abs_of_nonneg (by linarith)]; linarith
  · rw [v3]
    have h := rn_ge M (x := T) T0.le
    have k : (999 / 1000 : ℝ) ≤ 1 - u := by rw [u_eq]; norm_num
    have := mul_le_mul_of_nonneg_right k T0.le
    linarith

/-- A result of `written` means that the number was finite; and it is not below `(1 + 84 u) v + 1e-300 / 4`. -/
theorem written_bound (M : ArithModel) {v : Float64Val} {D : ℚ} (out : D ∈ written M v) :
    v.IsFin ∧ (0 ≤ v.val → (1 + 84 * u) * v.val + 1 / 10 ^ 300 / 4 ≤ (D : ℝ)) := by
  obtain ⟨t, ht, hD⟩ := out
  change t = some D at hD
  subst hD
  obtain ⟨c1, c2, c3, e1, e2, e3⟩ := constants M
  have T0 := small_pos
  have t := eta_tiny
  have fin : (raised M v).IsFin := by
    by_contra h
    have := ht.2 h
    simp at this
  obtain ⟨D', hD', err⟩ := ht.1 fin
  obtain rfl : D = D' := Option.some.inj hD'
  have fin' := fin
  unfold raised at fin'
  obtain ⟨fm, -⟩ := add_rn_isFin_args M fin'
  have fv := (mul_rn_isFin_args M fm).1
  refine ⟨fv, fun v0 => ?_⟩
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  have u1 : (0 : ℝ) ≤ 1 - u := one_sub_u_nonneg
  have sval : (raised M v).val = (M.add_rn (M.mul_rn v (M.add_rn (lit M 1) (lit M (1 / 10 ^ 14))))
      (lit M (1 / 10 ^ 300))).val := rfl
  set c := M.add_rn (lit M 1) (lit M (1 / 10 ^ 14)) with hc
  set e := lit M (1 / 10 ^ 300) with he
  clear_value c e
  generalize (1 : ℝ) / 10 ^ 300 = T at T0 t e2 ⊢
  have c0 : 0 ≤ c.val := le_trans (by linarith) c2
  have p0 : 0 ≤ v.val * c.val := mul_nonneg v0 c0
  have e0' : 0 ≤ e.val := le_trans (by linarith) e2
  have p := mul_rn_val M fm
  have pn : 0 ≤ (M.mul_rn v c).val := by rw [p]; exact rn_nonneg M p0
  have pl : (1 - u) * (v.val * c.val) - etaMin / 2 ≤ (M.mul_rn v c).val := by rw [p]; exact rn_ge M p0
  have s := one_sub_mul_le_add_rn M fin' (add_nonneg pn e0')
  rw [← sval] at s
  have sn : 0 ≤ (raised M v).val := le_trans (mul_nonneg u1 (add_nonneg pn e0')) s
  have dl : (1 - 5 / 10 ^ 18) * (raised M v).val ≤ (D : ℝ) := by
    rw [abs_of_nonneg sn] at err
    have := (abs_le.1 err).1
    linarith
  have low : (1 - u) * (v.val * (1 + 88 * u)) + T * (2 / 5) ≤ (M.mul_rn v c).val + e.val := by
    have a := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left c2 v0) u1
    linarith
  have m := mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left low u1) s)
    (show (0 : ℝ) ≤ 1 - 5 / 10 ^ 18 by norm_num)
  refine le_trans ?_ (m.trans dl)
  have k1 : 1 + 84 * u ≤ (1 - 5 / 10 ^ 18) * ((1 - u) * ((1 - u) * (1 + 88 * u))) := by rw [u_eq]; norm_num
  have k2 : (1 : ℝ) / 4 ≤ (1 - 5 / 10 ^ 18) * ((1 - u) * (2 / 5)) := by rw [u_eq]; norm_num
  have a := mul_le_mul_of_nonneg_right k1 v0
  have b := mul_le_mul_of_nonneg_left k2 T0.le
  have l : (1 + 84 * u) * v.val + T / 4 = (1 + 84 * u) * v.val + T * (1 / 4) := by ring
  have r : (1 - 5 / 10 ^ 18) * ((1 - u) * ((1 - u) * (v.val * (1 + 88 * u)) + T * (2 / 5))) =
      (1 - 5 / 10 ^ 18) * ((1 - u) * ((1 - u) * (1 + 88 * u))) * v.val
        + T * ((1 - 5 / 10 ^ 18) * ((1 - u) * (2 / 5))) := by ring
  rw [l, r]; exact add_le_add a b

/-- For a number that is not too large there is a result. -/
theorem written.exists_result (M : ArithModel) {v : Float64Val} (fv : v.IsFin)
    (size : |v.val| ≤ (2 : ℝ) ^ (1000 : ℤ)) : ∃ D, D ∈ written M v := by
  obtain ⟨c1, c2, c3, e1, e2, e3⟩ := constants M
  have u0 := u_nonneg
  have T0 := small_pos
  have rr : raised M v = M.add_rn (M.mul_rn v (M.add_rn (lit M 1) (lit M (1 / 10 ^ 14)))) (lit M (1 / 10 ^ 300)) := rfl
  set c := M.add_rn (lit M 1) (lit M (1 / 10 ^ 14)) with hc
  set e := lit M (1 / 10 ^ 300) with he
  clear_value c e
  have c0 : 0 ≤ c.val := le_trans (by linarith) c2
  have big : IsFloat64Unbounded ((2 : ℝ) ^ (1001 : ℤ)) := isFloat64Unbounded_zpow (by norm_num)
  have two : (2 : ℝ) ^ (1001 : ℤ) = 2 ^ (1000 : ℤ) * 2 := by
    rw [show (1001 : ℤ) = 1000 + 1 by norm_num, zpow_add₀ (two_ne_zero' ℝ), zpow_one]
  have prod : |v.val * c.val| ≤ (2 : ℝ) ^ (1001 : ℤ) := by
    rw [abs_mul, abs_of_nonneg c0, two]
    exact mul_le_mul size c3 c0 (by positivity)
  have le : (2 : ℝ) ^ (1001 : ℤ) ≤ (2 : ℝ) ^ (1023 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
  have fm : (M.mul_rn v c).IsFin :=
    (mul_rn_isFin_iff M).2 ⟨fv, c1, abs_rn_le_omegaMax M (small_le_omega (prod.trans le))⟩
  have pm : |(M.mul_rn v c).val| ≤ (2 : ℝ) ^ (1001 : ℤ) := by
    rw [mul_rn_val M fm]; exact abs_rn_le_of_abs_le M big prod
  have sum : |(M.mul_rn v c).val + e.val| ≤ (2 : ℝ) ^ (1023 : ℤ) := by
    have e0' : 0 ≤ e.val := le_trans (by linarith) e2
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg e0']
    refine (add_le_add pm e3).trans ?_
    have one : (1 : ℝ) ≤ 2 ^ (1001 : ℤ) := one_le_zpow₀ one_le_two (by norm_num)
    have d : (2 : ℝ) ^ (1001 : ℤ) * 2 = 2 ^ (1002 : ℤ) := by
      rw [show (1002 : ℤ) = 1001 + 1 by norm_num, zpow_add₀ (two_ne_zero' ℝ), zpow_one]
    have f : (2 : ℝ) ^ (1002 : ℤ) ≤ (2 : ℝ) ^ (1023 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
    exact ((add_le_add le_rfl one).trans (le_of_eq ((mul_two _).symm.trans d))).trans f
  have fs : (raised M v).IsFin := by
    rw [rr]
    exact (add_rn_isFin_iff M).2 ⟨fm, e1, abs_rn_le_omegaMax M (small_le_omega sum)⟩
  obtain ⟨t, ht⟩ := defect.defect.format17e.exists_result (raised M v)
  obtain ⟨D, hD, -⟩ := ht.1 fs
  exact ⟨D, t, ht, hD⟩

end adjoint.decimal_up
