import Audit.cells.budgets

/-!
# `cells/leaf_setup.py`: the shade-down of a weight

Page: `leaf_setup.md`. Here: `shade_down` (the only function of the file in the Lean list).

`M` is the rounded arithmetic. `x` is the exact input, a fraction or a 64-bit number; `lit M x` is `float(x)`.
The supporting theorem `RND-206` covers only `|x|` between `2^-1022 * 10^16` and `10^300`, so it is not used:
the contract is proved directly.
-/

open NSOrbit NSOrbit.KitFloat Common cells.budgets

namespace cells.leaf_setup

/-- `shade_down`, lines 29-31. -/
noncomputable def shade_down (M : ArithModel) (x : ℝ) : Float64Val :=
  M.sub_rn (lit M x) (M.mul_rn (lit M (1 / 10 ^ 15)) (lit M x).abs)

/-- `converts`: Python's `float(x)` returns (it stops if `x` is too large). `input`: `leaf_setup.md`, the caller. -/
theorem shade_down.contract (M : ArithModel) (x : ℝ) (converts : (lit M x).IsFin)
    (input : IsFloat64 x ∨ x = 0 ∨ 1 / 10 ^ 200 ≤ |x|) :
    (shade_down M x = .negInf ∨ ((shade_down M x).IsFin ∧ (shade_down M x).val ≤ x)) ∧
    (0 < x → (shade_down M x).IsFin ∧ 0 < (shade_down M x).val) ∧
    (x = 0 → shade_down M x = float64Zero) ∧
    (-(1797 * 10 ^ 305) ≤ x → (shade_down M x).IsFin) := by
  have hu := u_nonneg
  have u1 : u ≤ 1 / 10 ^ 15 := u_le
  obtain ⟨gf, glo, ghi, g0⟩ := lit_pos M (x := 1 / 10 ^ 15)
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))
  have Yv : (lit M x).val = M.rn x := roundRNVal_val M converts
  have Yf := isFloat64Unbounded_val converts
  have Yom := abs_val_le_omegaMax converts
  set γ := lit M (1 / 10 ^ 15) with hγ
  set Y := (lit M x).val with hY
  have ay : (lit M x).abs.IsFin := isFin_abs_iff.2 converts
  have ayv : (lit M x).abs.val = |Y| := val_abs _
  have g1 : γ.val ≤ 1 := ghi.trans (by unfold u; norm_num)
  have gy0 : 0 ≤ γ.val * |Y| := mul_nonneg g0.le (abs_nonneg _)
  have gy : γ.val * |Y| ≤ |Y| := mul_le_of_le_one_left (abs_nonneg _) g1
  have tfin : (M.mul_rn γ (lit M x).abs).IsFin := (mul_rn_isFin_iff M).2 ⟨gf, ay, by
    rw [ayv]; exact abs_rn_le_omegaMax M (by rw [abs_of_nonneg gy0]; exact gy.trans Yom)⟩
  have tv : (M.mul_rn γ (lit M x).abs).val = M.rn (γ.val * |Y|) := by rw [mul_rn_val M tfin, ayv]
  set t := (M.mul_rn γ (lit M x).abs).val with ht
  have t0 : 0 ≤ t := tv ▸ rn_nonneg M gy0
  have t1 : t ≤ |Y| := tv ▸ rn_le_of_le M (isFloat64Unbounded_abs Yf) gy
  have e : shade_down M x = roundRNVal M.rn M.rn_mem (Y - t) := by
    unfold shade_down
    rw [← hγ, sub_rn_finite M converts tfin]
  have Ytom : Y - t ≤ omegaMax := by
    have := (abs_le.1 Yom).2
    linarith
  have tiny : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 10 ^ 250 := tiny_le'
  -- a fraction of size at least `10^-200`
  have big : 1 / 10 ^ 200 ≤ |x| → (1 - u) * |x| ≤ |Y| ∧ |Y| ≤ (1 + u) * |x| ∧ (1 - u) * (1 / 10 ^ 200) ≤ |Y| := by
    intro h
    have n : (2 : ℝ) ^ (-1022 : ℤ) ≤ |x| :=
      tiny.trans ((one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans h)
    rw [Yv, ← rn_abs]
    have a := rn_ge_of_normal M n
    exact ⟨a, rn_le_of_normal M n, le_trans (mul_le_mul_of_nonneg_left h one_sub_u_nonneg) a⟩
  have t9 : 1 / 10 ^ 200 ≤ |x| → 9 * u * |Y| ≤ t := by
    intro h
    obtain ⟨-, -, yl⟩ := big h
    have gl : (1 - u) * (1 / 10 ^ 15) * ((1 - u) * (1 / 10 ^ 200)) ≤ γ.val * |Y| :=
      mul_le_mul glo yl (mul_nonneg one_sub_u_nonneg (by positivity)) g0.le
    have n : (2 : ℝ) ^ (-1022 : ℤ) ≤ γ.val * |Y| := by
      refine tiny.trans (le_trans ?_ gl)
      unfold u; norm_num
    have a := rn_ge_of_normal M n
    rw [← tv] at a
    have b : (1 - u) * (1 / 10 ^ 15) * |Y| ≤ γ.val * |Y| := mul_le_mul_of_nonneg_right glo (abs_nonneg _)
    have c := mul_le_mul_of_nonneg_left b (one_sub_u_nonneg)
    have k : 9 * u ≤ (1 - u) * ((1 - u) * (1 / 10 ^ 15)) := by unfold u; norm_num
    have d := mul_le_mul_of_nonneg_right k (abs_nonneg Y)
    linarith
  have zero : x = 0 → Y - t = 0 := by
    intro h
    have y0 : Y = 0 := by rw [Yv, h, rn_zero]
    have : t = 0 := le_antisymm (by simpa [y0] using t1) t0
    rw [y0, this, sub_zero]
  -- conclusion 1, before the look at overflow
  have below : M.rn (Y - t) ≤ x := by
    rcases input with h | h | h
    · have ex : Y = x := by rw [Yv]; exact rn_of_isFloat64 M h
      exact rn_le_of_le M h.1 (by linarith)
    · rw [zero h, rn_zero, h]
    · have t9' := t9 h
      obtain ⟨lo, hi, yl⟩ := big h
      have yn : (2 : ℝ) ^ (-1022 : ℤ) ≤ |Y| * (1 - 9 * u) := by
        refine tiny.trans (le_trans ?_ (mul_le_mul_of_nonneg_right yl (by unfold u; norm_num)))
        unfold u; norm_num
      have x0 : x ≠ 0 := fun z => by
        rw [z, abs_zero] at h
        have : (0 : ℝ) < 1 / 10 ^ 200 := by positivity
        linarith
      rcases lt_or_gt_of_ne x0 with neg | pos
      · have Yn : Y ≤ 0 := Yv ▸ rn_nonpos M neg.le
        rw [abs_of_nonpos Yn] at lo yn t9'
        rw [abs_of_neg neg] at lo
        have a : Y - t ≤ -(-Y * (1 + 9 * u)) := by linarith
        have n : (2 : ℝ) ^ (-1022 : ℤ) ≤ -Y * (1 + 9 * u) := by
          refine yn.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
        have b := rn_mono M a
        rw [rn_neg] at b
        have c := rn_ge_of_normal M n
        have d := mul_le_mul_of_nonneg_right lo (show 0 ≤ 1 + 9 * u by positivity)
        have d' := mul_le_mul_of_nonneg_left d one_sub_u_nonneg
        have k : 1 ≤ (1 - u) * ((1 - u) * (1 + 9 * u)) := by unfold u; norm_num
        have f := mul_le_mul_of_nonneg_right k (show 0 ≤ -x by linarith)
        nlinarith
      · have Yp : 0 ≤ Y := Yv ▸ rn_nonneg M pos.le
        rw [abs_of_nonneg Yp] at hi yn t9'
        rw [abs_of_pos pos] at hi
        have a : Y - t ≤ Y * (1 - 9 * u) := by linarith
        have b := rn_mono M a
        have c := rn_le_of_normal M yn
        have d := mul_le_mul_of_nonneg_right hi (show 0 ≤ 1 - 9 * u by unfold u; norm_num)
        have d' := mul_le_mul_of_nonneg_left d (one_add_u_pos.le)
        have k : (1 + u) * ((1 + u) * (1 - 9 * u)) ≤ 1 := by unfold u; norm_num
        have f := mul_le_mul_of_nonneg_right k pos.le
        nlinarith
  -- conclusion 2
  have positive : 0 < x → (shade_down M x).IsFin ∧ 0 < (shade_down M x).val := by
    intro pos
    have Yp : 0 < Y := by
      rcases input with h | h | h
      · rw [Yv, rn_of_isFloat64 M h]; exact pos
      · exact absurd h pos.ne'
      · obtain ⟨-, -, yl⟩ := big h
        have a : 0 ≤ Y := Yv ▸ rn_nonneg M pos.le
        rw [abs_of_nonneg a] at yl
        exact lt_of_lt_of_le (mul_pos one_sub_u_pos (by positivity)) yl
    have eta : etaMin ≤ Y := by
      obtain ⟨n, hn⟩ := exists_int_mul_etaMin Yf
      have n0 : (0 : ℝ) < n := pos_of_mul_pos_left (hn ▸ Yp) etaMin_pos.le
      have n1 : (1 : ℝ) ≤ n := by
        have : 0 < n := by exact_mod_cast n0
        exact_mod_cast this
      rw [hn]
      exact le_mul_of_one_le_left etaMin_pos.le n1
    have tY : t < Y := by
      have a := rn_le M gy0
      rw [← tv, abs_of_pos Yp] at a
      have k : (1 + u) * γ.val ≤ 1 / 4 := by
        have := mul_le_mul_of_nonneg_left ghi (one_add_u_pos.le)
        refine this.trans ?_
        unfold u; norm_num
      have b := mul_le_mul_of_nonneg_right k Yp.le
      linarith
    have r0 : 0 < M.rn (Y - t) := by
      have tf : IsFloat64Unbounded t := tv ▸ M.rn_mem _
      by_cases n : (2 : ℝ) ^ (-1022 : ℤ) ≤ Y - t
      · exact lt_of_lt_of_le (mul_pos one_sub_u_pos (by linarith)) (rn_ge_of_normal M n)
      · have ex := isFloat64Unbounded_add_of_small Yf (isFloat64Unbounded_neg tf) (by
          rw [← sub_eq_add_neg, abs_of_pos (by linarith)]
          exact not_le.1 n)
        rw [← sub_eq_add_neg] at ex
        rw [rn_of_unbounded M ex]
        linarith
    have rf : (roundRNVal M.rn M.rn_mem (Y - t)).IsFin :=
      (roundRNVal_isFin_iff M).2 (abs_rn_le_omegaMax M (by
        rw [abs_of_nonneg (by linarith)]; exact Ytom))
    rw [e]
    exact ⟨rf, by rw [roundRNVal_val M rf]; exact r0⟩
  have at_zero : x = 0 → shade_down M x = float64Zero := by
    intro h
    rw [e, zero h]
    exact roundRNVal_eq_self M isFloat64_zero
  refine ⟨?_, positive, at_zero, fun low => ?_⟩
  · rw [e]
    rcases rn_or_bot M Ytom with h | ⟨f, v⟩
    · exact Or.inl h
    · exact Or.inr ⟨f, v ▸ below⟩
  · rcases lt_trichotomy x 0 with neg | z | pos
    swap
    · rw [at_zero z]; exact isFin_float64Zero
    swap
    · exact (positive pos).1
    rw [e]
    refine (roundRNVal_isFin_iff M).2 (abs_rn_le_omegaMax M ?_)
    refine le_trans ?_ big_le_omegaMax
    have n : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1797 * 10 ^ 305 :=
      tiny.trans (le_trans (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))
        (le_trans (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 10 ^ 305) (by
          exact le_mul_of_one_le_left (by positivity) (by norm_num))))
    have Ya : |Y| ≤ (1 + u) * (1797 * 10 ^ 305) := by
      rw [Yv, ← rn_abs]
      refine le_trans (rn_mono M ?_) (rn_le_of_normal M n)
      rw [abs_of_neg neg]; linarith
    have ta : t ≤ (1 + u) * (2 / 10 ^ 15 * |Y|) + etaMin / 2 := by
      have a := rn_le M gy0
      rw [← tv] at a
      refine a.trans (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
        one_add_u_pos.le) le_rfl)
      refine ghi.trans ?_
      unfold u; norm_num
    have eta1 : etaMin / 2 ≤ 1 := by
      rw [etaMin_half_eq_u_mul]
      have h := tiny.trans (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))
      exact mul_le_one₀ (u1.trans (by norm_num)) (by positivity) h
    have ab : |Y - t| ≤ |Y| + t := by
      have h := abs_sub Y t
      rwa [abs_of_nonneg t0] at h
    have k : (1 + u) * (2 / 10 ^ 15) ≤ 3 / 10 ^ 15 := by unfold u; norm_num
    have s : (1 + u) * (2 / 10 ^ 15 * |Y|) ≤ 3 / 10 ^ 15 * |Y| := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right k (abs_nonneg _)
    have f : |Y - t| ≤ (1 + 3 / 10 ^ 15) * |Y| + 1 := by linarith
    refine f.trans (le_trans (add_le_add (mul_le_mul_of_nonneg_left Ya (by positivity)) le_rfl) ?_)
    have B : (10 : ℝ) ≤ 10 ^ 304 := le_self_pow₀ (by norm_num) (by norm_num)
    have p5 : (10 : ℝ) ^ 305 = 10 ^ 304 * 10 := pow_succ (10 : ℝ) 304
    rw [p5]
    generalize (10 : ℝ) ^ 304 = b at B ⊢
    unfold u
    norm_num
    linarith

end cells.leaf_setup
